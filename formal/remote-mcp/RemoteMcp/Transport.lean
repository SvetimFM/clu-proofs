/-
  Transport.lean — who can end up as the TLS peer of a device's connector
  host (spec v2 §8.1). Everything the AS model says about "only the requester
  sees the response" (A-TLS, and so H1) rests on this.

  The model: one device label, its `_acme-challenge` TXT record, the zone's
  CAA policy, the certificates a CA has issued for the label, and who holds
  the relay link. Three kinds of actor:

  * `device`   — holds its certificate key, its ACME account, and
                 `signingPriv` (the REMOTE_EXEC signing key, which never leaves
                 it);
  * `adv`      — the §5 adversary: the terminal relay (Railway) and the
                 connector relay (Fly), a thief of the device relay JWT, and
                 cluterm.com WITHOUT the power to change DNS. It HOLDS the
                 device JWT: it can call the ACME route as the device, and it
                 can dial the relay link and supersede the device's. It also
                 answers ports 80 and 443 of every label, because the
                 connector relay does;
  * `zone`     — whoever can write the DNS zone. That is the owner of the
                 zone, and ALSO whoever controls the production cluterm.com
                 deployment: its server code writes the zone (Google Cloud DNS,
                 with short-lived tokens minted inside a production deployment,
                 no stored key). Strictly stronger than `adv`, and outside
                 A1/A2. What is left against it is detection: every certificate
                 a public CA issues shows up in certificate transparency logs,
                 which the device watches for its own name.

  A CA issues for the label in one of two ways:

  * DNS-01 (`caIssue`) — the TXT record holds the orderer's key authorization;
  * any challenge answered on the label's own ports (`caPort`: HTTP-01 on port
    80, TLS-ALPN-01 on port 443). Those ports are the relay's, so a
    compromised relay could pass one for ANY label without touching DNS. The
    one thing that stops it is the zone's CAA record,
    `issue "letsencrypt.org; validationmethods=dns-01"`: a premise (A-CAA in
    Axioms.lean), carried in the state as `caaDnsOnly`. `A4_relay_without_caa`
    shows that A1 and A2 are false without it.

  The ACME route (`POST /api/devices/connector-acme`) accepts a TXT write only
  with a device signature (`verify`, the server's check against the device
  row's cosigned `signing_pub`). The one cryptographic hypothesis is
  `SigUnforgeable`: whatever verifies was signed by the device. The device
  signs only writes of its OWN key authorization (or clears).
-/
namespace RemoteMcp.Transport

inductive Actor where
  | device
  | adv
  | zone
  deriving DecidableEq, Repr

/-- A body the ACME route accepts: set the TXT to `value`, or clear it
    (`value = none`). `nonce`/`ts` only make each signed body distinct;
    freshness is not needed for any theorem below (a replay re-writes the
    device's own value or clears it — denial of service at worst). -/
structure AcmeMsg where
  value : Option Nat
  nonce : Nat
  deriving DecidableEq, Repr

structure Params where
  /-- Each actor's ACME key authorization digest (what the TXT must equal
      for the CA to issue to that actor's account and key). -/
  ka : Actor → Nat
  /-- The server's check of `sig` over the body, under the device's
      cosigned `signing_pub`. -/
  verify : AcmeMsg → Nat → Bool

structure TState where
  txt : Option Nat
  /-- The zone's CAA policy as a CA reads it: `true` = only DNS-01 may
      validate a device label (and no wildcard may be issued). -/
  caaDnsOnly : Bool
  /-- Actors holding a CA-issued certificate (and its key) for the label. -/
  certs : List Actor
  /-- Who holds the relay link for the label (the newest dialer). -/
  link : Actor
  /-- ghost: every body the device signed. -/
  signed : List AcmeMsg
  deriving DecidableEq, Repr

/-- A label nobody has a certificate for yet, under CAA policy `caa`. The
    deployment is `init true`. -/
def init (caa : Bool) : TState :=
  { txt := none, caaDnsOnly := caa, certs := [], link := .device, signed := [] }

inductive TAct where
  /-- The device signs a body for its own key authorization (or a clear)
      and posts it. -/
  | deviceAcme (set : Bool) (nonce sig : Nat)
  /-- Anyone holding the device JWT posts a body with a signature. -/
  | acmeRoute (m : AcmeMsg) (sig : Nat)
  /-- Whoever can write the zone sets the TXT directly. -/
  | zoneWrite (v : Option Nat)
  /-- Whoever can write the zone changes its CAA policy. -/
  | zoneCaa (dnsOnly : Bool)
  /-- A CA validates DNS-01 for `who`'s order and issues iff the TXT holds
      `who`'s key authorization. -/
  | caIssue (who : Actor)
  /-- A CA validates `who`'s order on the label's own ports (HTTP-01 on 80,
      TLS-ALPN-01 on 443). The relay owns both, so it can answer (`adv`); so
      can whoever holds the link, which port 443 is piped to. A CA that honours
      CAA refuses this challenge while the policy says DNS-01 only. -/
  | caPort (who : Actor)
  /-- A JWT holder dials the relay link (a newer link supersedes). -/
  | dial (who : Actor)
  deriving DecidableEq, Repr

def applyMsg (s : TState) (m : AcmeMsg) : TState := { s with txt := m.value }

/-- The body the device signs: its own key authorization, or a clear. -/
def devMsg (P : Params) (set : Bool) (nonce : Nat) : AcmeMsg :=
  { value := if set then some (P.ka .device) else none, nonce := nonce }

theorem devMsg_value (P : Params) (set : Bool) (n : Nat) :
    (devMsg P set n).value = none ∨ (devMsg P set n).value = some (P.ka .device) := by
  cases set <;> simp [devMsg]

def step (P : Params) (s : TState) : TAct → TState
  | .deviceAcme set nonce sig =>
    if P.verify (devMsg P set nonce) sig then
      { s with signed := s.signed ++ [devMsg P set nonce], txt := (devMsg P set nonce).value }
    else { s with signed := s.signed ++ [devMsg P set nonce] }
  | .acmeRoute m sig => if P.verify m sig then applyMsg s m else s
  | .zoneWrite v => { s with txt := v }
  | .zoneCaa b => { s with caaDnsOnly := b }
  | .caIssue who => if s.txt == some (P.ka who) then { s with certs := s.certs ++ [who] } else s
  | .caPort who =>
    if !s.caaDnsOnly && (who == .adv || who == s.link) then { s with certs := s.certs ++ [who] } else s
  | .dial who => if who == .zone then s else { s with link := who }

def run (P : Params) : TState → List TAct → TState
  | s, [] => s
  | s, a :: as => run P (step P s a) as

/-- A chatbot opening a TLS connection to the label: the relay pipes it to
    the link holder, and the handshake completes iff that holder has a
    certificate for the label (and its key). `none` = no TLS peer. -/
def connect (s : TState) : Option Actor := if s.certs.contains s.link then some s.link else none

/-- **H2.** Whatever the ACME route accepts was signed by the device: EUF-CMA
    for Ed25519 plus custody of `signingPriv` (it never leaves the device),
    plus the server checking the signature under the device row's
    `signing_pub` whose cosignature by the account root it verifies. -/
def SigUnforgeable (P : Params) (signed : List AcmeMsg) : Prop :=
  ∀ m sig, P.verify m sig = true → m ∈ signed

/-- Nobody with write access to the zone acts against the label: no direct
    TXT write, and nobody lifts the DNS-01-only CAA policy. The §5 adversary
    can do neither. (Production cluterm.com can do both: it is `zone`.) -/
def NoZone (acts : List TAct) : Prop := (∀ v, TAct.zoneWrite v ∉ acts) ∧ TAct.zoneCaa false ∉ acts

def Safe (P : Params) (s : TState) : Prop :=
  s.caaDnsOnly = true ∧ (s.txt = none ∨ s.txt = some (P.ka .device)) ∧ (∀ a ∈ s.certs, a = .device) ∧
  (∀ m ∈ s.signed, m.value = none ∨ m.value = some (P.ka .device))

theorem signed_mono (P : Params) (s : TState) (a : TAct) : ∀ m ∈ s.signed, m ∈ (step P s a).signed := by
  intro m hm
  cases a with
  | deviceAcme set n sig => simp only [step]; split <;> simp [hm]
  | acmeRoute m' sig => simp only [step]; split <;> simp [applyMsg, hm]
  | zoneWrite v => exact hm
  | zoneCaa b => exact hm
  | caIssue w => simp only [step]; split <;> simp [hm]
  | caPort w => simp only [step]; split <;> simp [hm]
  | dial w => simp only [step]; split <;> simp [hm]

theorem run_signed_mono (P : Params) (s : TState) (acts : List TAct) :
    ∀ m ∈ s.signed, m ∈ (run P s acts).signed := by
  induction acts generalizing s with
  | nil => intro m hm; exact hm
  | cons a as ih => intro m hm; exact ih _ m (signed_mono P s a m hm)

/-- One step keeps `Safe`, given that every accepted body is one the device
    signed by the end of the trace (`final`). -/
theorem safe_step (P : Params) (hka : P.ka .adv ≠ P.ka .device) (hkz : P.ka .zone ≠ P.ka .device)
    (s : TState) (a : TAct) (final : List AcmeMsg) (hs : Safe P s)
    (hfin : ∀ m ∈ (step P s a).signed, m ∈ final)
    (hsig : SigUnforgeable P final)
    (hfinal : ∀ m ∈ final, m.value = none ∨ m.value = some (P.ka .device))
    (hz : ∀ v, a ≠ .zoneWrite v) (hcaa : a ≠ .zoneCaa false) : Safe P (step P s a) := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  cases a with
  | deviceAcme set n sig =>
    have hm : ∀ m ∈ s.signed ++ [devMsg P set n], m.value = none ∨ m.value = some (P.ka .device) := by
      intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h3 m hm
      · exact devMsg_value P set n
    simp only [step]
    split
    · exact ⟨h0, devMsg_value P set n, h2, hm⟩
    · exact ⟨h0, h1, h2, hm⟩
  | acmeRoute m sig =>
    simp only [step]
    split
    · rename_i hv
      exact ⟨h0, hfinal m (hsig m sig hv), h2, h3⟩
    · exact ⟨h0, h1, h2, h3⟩
  | zoneWrite v => exact absurd rfl (hz v)
  | zoneCaa b =>
    cases b
    · exact absurd rfl hcaa
    · exact ⟨rfl, h1, h2, h3⟩
  | caIssue w =>
    simp only [step]
    split
    · rename_i he
      refine ⟨h0, h1, ?_, h3⟩
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx
      · have htx : s.txt = some (P.ka x) := by simpa using he
        rcases h1 with h | h <;> rw [h] at htx
        · cases htx
        · cases x
          · rfl
          · exact absurd (Option.some.inj htx).symm hka
          · exact absurd (Option.some.inj htx).symm hkz
    · exact ⟨h0, h1, h2, h3⟩
  | caPort w =>
    have : step P s (.caPort w) = s := by simp [step, h0]
    rw [this]; exact ⟨h0, h1, h2, h3⟩
  | dial w => simp only [step]; split <;> exact ⟨h0, h1, h2, h3⟩

theorem safe_run (P : Params) (hka : P.ka .adv ≠ P.ka .device) (hkz : P.ka .zone ≠ P.ka .device)
    (acts : List TAct) (s : TState) (hs : Safe P s) (hz : NoZone acts)
    (hsig : SigUnforgeable P (run P s acts).signed) : Safe P (run P s acts) := by
  induction acts generalizing s with
  | nil => exact hs
  | cons a as ih =>
    have hz' : NoZone as := ⟨fun v hv => hz.1 v (List.mem_cons_of_mem _ hv),
      fun h => hz.2 (List.mem_cons_of_mem _ h)⟩
    have ha : ∀ v, a ≠ .zoneWrite v := fun v he => hz.1 v (by rw [he]; exact List.mem_cons_self ..)
    have hc : a ≠ .zoneCaa false := fun he => hz.2 (by rw [he]; exact List.mem_cons_self ..)
    -- every body the device ever signs is its own value or a clear
    have hdev : ∀ m ∈ (run P s (a :: as)).signed, m.value = none ∨ m.value = some (P.ka .device) :=
      (ih_signed P hka hkz (a :: as) s hs.2.2.2)
    exact ih (step P s a) (safe_step P hka hkz s a (run P s (a :: as)).signed hs
      (fun m hm => run_signed_mono P _ as m hm) hsig hdev ha hc) hz' hsig
where
  /-- The device signs only its own key authorization or a clear. -/
  ih_signed (P : Params) (hka : P.ka .adv ≠ P.ka .device) (hkz : P.ka .zone ≠ P.ka .device) :
      ∀ (acts : List TAct) (s : TState), (∀ m ∈ s.signed, m.value = none ∨ m.value = some (P.ka .device)) →
        ∀ m ∈ (run P s acts).signed, m.value = none ∨ m.value = some (P.ka .device) := by
    intro acts
    induction acts with
    | nil => intro s h; exact h
    | cons a as ih =>
      intro s h
      apply ih
      intro m hm
      cases a with
      | deviceAcme set n sig =>
        simp only [step] at hm
        have : m ∈ s.signed ++ [devMsg P set n] := by
          split at hm <;> simpa using hm
        simp only [List.mem_append, List.mem_singleton] at this
        rcases this with hm | rfl
        · exact h m hm
        · exact devMsg_value P set n
      | acmeRoute m' sig => simp only [step] at hm; split at hm <;> exact h m (by simpa [applyMsg] using hm)
      | zoneWrite v => exact h m hm
      | zoneCaa b => exact h m hm
      | caPort w => simp only [step] at hm; split at hm <;> exact h m (by simpa using hm)
      | caIssue w => simp only [step] at hm; split at hm <;> exact h m (by simpa using hm)
      | dial w => simp only [step] at hm; split at hm <;> exact h m (by simpa using hm)

/-- **A1 (no certificate for the §5 adversary).** Premises: H2, and CAA —
    the zone lets a CA validate device labels by DNS-01 only (`init true`).
    On any trace in which nobody writes the zone, the relays, a holder of the
    device JWT and cluterm.com's routes may call the ACME route and the CA as
    often as they like, answer on the label's ports, and replay anything they
    saw: the TXT only ever holds the device's own key authorization (or
    nothing), and every certificate for the label is the device's. -/
theorem A1_no_cert_for_the_adversary (P : Params) (hka : P.ka .adv ≠ P.ka .device)
    (hkz : P.ka .zone ≠ P.ka .device) (acts : List TAct) (hz : NoZone acts)
    (hsig : SigUnforgeable P (run P (init true) acts).signed) :
    Actor.adv ∉ (run P (init true) acts).certs ∧
    ∀ a ∈ (run P (init true) acts).certs, a = .device := by
  have h0 : Safe P (Transport.init true) := by
    unfold Safe; refine ⟨rfl, Or.inl rfl, ?_, ?_⟩ <;> simp [Transport.init]
  have h := safe_run P hka hkz acts (Transport.init true) h0 hz hsig
  refine ⟨fun hm => ?_, h.2.2.1⟩
  have := h.2.2.1 _ hm
  cases this

/-- **A2 (a link hijack is denial of service only).** Under the same
    premises: if a connection completes TLS, its peer is the device. When
    the adversary holds the link (it dialed with the JWT and superseded the
    device), no chatbot completes TLS at all. -/
theorem A2_link_hijack_is_dos (P : Params) (hka : P.ka .adv ≠ P.ka .device)
    (hkz : P.ka .zone ≠ P.ka .device) (acts : List TAct) (hz : NoZone acts)
    (hsig : SigUnforgeable P (run P (init true) acts).signed) :
    (∀ w, connect (run P (init true) acts) = some w → w = .device) ∧
    ((run P (init true) acts).link = .adv → connect (run P (init true) acts) = none) := by
  obtain ⟨hadv, hall⟩ := A1_no_cert_for_the_adversary P hka hkz acts hz hsig
  constructor
  · intro w hw
    unfold connect at hw
    split at hw
    · rename_i hc; cases hw; exact hall _ (by simpa using hc)
    · cases hw
  · intro hl
    unfold connect
    rw [hl]
    simpa using hadv

/-- **A3a (whoever writes the zone can).** The zone's owner, or whoever
    controls the production cluterm.com deployment, can obtain a certificate
    for any label and, by dialing the link, become the TLS peer. (Detectable:
    the certificate is in the public transparency logs; spec §5, §8.1.) -/
theorem A3_zone_owner_can (P : Params) :
    let acts := [TAct.zoneWrite (some (P.ka .adv)), .caIssue .adv, .dial .adv]
    Actor.adv ∈ (run P (init true) acts).certs ∧ connect (run P (init true) acts) = some .adv := by
  simp [run, step, init, connect]

/-- **A3b (and nobody else).** From a zone whose CAA policy is DNS-01 only: in
    every trace where the adversary holds a certificate for the label, somebody
    with write access to the zone wrote its TXT record or lifted the CAA
    policy. (Without the CAA premise a zone write is NOT the only way:
    `A4_relay_without_caa`.) -/
theorem A3_only_the_zone_owner (P : Params) (hka : P.ka .adv ≠ P.ka .device)
    (hkz : P.ka .zone ≠ P.ka .device) (acts : List TAct)
    (hsig : SigUnforgeable P (run P (init true) acts).signed)
    (h : Actor.adv ∈ (run P (init true) acts).certs) :
    (∃ v, TAct.zoneWrite v ∈ acts) ∨ TAct.zoneCaa false ∈ acts := by
  refine Classical.byContradiction fun hn => ?_
  have hz : NoZone acts := ⟨fun v hv => hn (Or.inl ⟨v, hv⟩), fun hc => hn (Or.inr hc)⟩
  exact (A1_no_cert_for_the_adversary P hka hkz acts hz hsig).1 h

/-- **A4 (what the CAA record is for).** Without a DNS-01-only CAA policy the
    relay needs nothing else: it answers a port-80 challenge for the label,
    gets the certificate, holds the link and is the TLS peer. Nobody wrote the
    zone, and nothing was signed or replayed, so H2 is not even touched. -/
theorem A4_relay_without_caa (P : Params) :
    let acts := [TAct.caPort .adv, .dial .adv]
    NoZone acts ∧ (run P (init false) acts).signed = [] ∧
    Actor.adv ∈ (run P (init false) acts).certs ∧ connect (run P (init false) acts) = some .adv := by
  refine ⟨⟨by simp, by simp⟩, ?_, ?_, ?_⟩ <;> simp [run, step, init, connect]

/-- With the policy in place the same challenge does nothing, whoever
    answers it. -/
theorem A4_caa_refuses_port_challenges (P : Params) (s : TState) (h : s.caaDnsOnly = true) (w : Actor) :
    step P s (.caPort w) = s := by
  simp [step, h]

/-! ## H2's custody premises, as a model obligation

H2 says "whatever the ACME route accepts was signed by the device". The
route verifies under `devices.signing_pub` if `signing_pub_signature`
verifies under `user_keys.root_pub`. So H2 holds only if the key on file,
cosigned, IS the device's. That rests on four things in this code:

* P1 first-set — `devices_signing_pub_update_once` (migration
  `20260504000000_mesh_cosign.sql`) lets an authenticated client set the
  column only from NULL; changing it needs a signature under the account's
  CURRENT root (`rotate-signing-pub`, `set-signing-pub-signature`,
  `app/src/lib/cosign-column.ts`) — or the service role, which bypasses the
  trigger.
* P2 the owner approves each key — the root device signs a key only when the
  owner approved exactly that key for exactly that device, on the root device.
  Its automatic pass (`clud-peer-cosign` `backfill_pending_peer_cosigns`,
  `AutoCosign::Resign`, the default) re-signs an already approved key after a
  root change and reports every other key as waiting for the owner. Signing
  every published key unasked is an explicit opt-in on the root device
  (`CLUDCODE_AUTO_COSIGN=1`), modelled as `auto = true`.
* P3 custody — `signingPriv` lives only in the device's config/keystore;
  the root private key only on the root device.
* P4 no service role — nobody writes the rows with the database service key.
  The production cluterm.com deployment holds that key, so this is the same
  party as `zone` above.

The machine below makes the consequence exact. By default the route admits a
key only after the owner approved it (`KA4`), whoever published first; what
is left is the owner approving the wrong key (`KA5`), the opt-in (`KA2`) and
the service role (`KA3`). -/

/-- The signing-key rows: whose key is on file, whether it is cosigned under
    the current root, and which keys the owner approved for this device. -/
structure KState where
  onFile : Option Actor
  cosigned : Bool
  approved : List Actor := []
  deriving DecidableEq, Repr

inductive KAct where
  /-- First set of `signing_pub` by an authenticated client (P1). -/
  | publish (who : Actor)
  /-- The owner approves `who`'s key for this device on the root device. The
      signature is bound to that key: if the row holds another one, nothing is
      signed. -/
  | ownerApprove (who : Actor)
  /-- The root device's automatic pass over the device list (P2). -/
  | rootBackfill
  /-- `rotate-signing-pub` with `rootSigned` = the signature verifies under
      the current root. -/
  | rotate (who : Actor) (rootSigned : Bool)
  /-- A write with the Supabase service role (bypasses trigger and check). -/
  | serviceRoleWrite (who : Actor)
  deriving DecidableEq, Repr

/-- One step. `auto` = the root device opted into signing every published key
    unasked (`AutoCosign::All`); the default is `false` (`AutoCosign::Resign`). -/
def kstep (auto : Bool) (s : KState) : KAct → KState
  | .publish who => if s.onFile.isNone then { s with onFile := some who, cosigned := false } else s
  | .ownerApprove who =>
    if s.onFile == some who then { s with cosigned := true, approved := who :: s.approved } else s
  | .rootBackfill =>
    match s.onFile with
    | some who => if auto || s.approved.contains who then { s with cosigned := true } else s
    | none => s
  | .rotate who rs => if rs then { s with onFile := some who, cosigned := true } else s
  | .serviceRoleWrite who => { s with onFile := some who, cosigned := true }

def krun (auto : Bool) : KState → List KAct → KState
  | s, [] => s
  | s, a :: as => krun auto (kstep auto s a) as

/-- The key the ACME route accepts signatures under. -/
def admitted (s : KState) : Option Actor := if s.cosigned then s.onFile else none

/-- A freshly registered device: no key on file, nothing approved. -/
def KState.fresh : KState := { onFile := none, cosigned := false }

/-- **KA1.** If the device published its own key first, then — whatever else
    is published (first-set refuses it), whatever the owner approves, however
    often the automatic pass runs and whether or not it is opted into signing
    everything, with rotations only by the owner's root (a root signature for
    any other key is P3-impossible) and no service-role writes — the only key
    the route ever admits is the device's. With P3 for `signingPriv`, that is
    H2. -/
theorem KA1_admitted_key_is_the_devices (auto : Bool) (acts : List KAct)
    (hrot : ∀ w, KAct.rotate w true ∈ acts → w = .device)
    (hsr : ∀ w, KAct.serviceRoleWrite w ∉ acts) (c : Bool) (ap : List Actor) :
    (krun auto { onFile := some .device, cosigned := c, approved := ap } acts).onFile = some .device ∧
    (admitted (krun auto { onFile := some .device, cosigned := c, approved := ap } acts) = none ∨
     admitted (krun auto { onFile := some .device, cosigned := c, approved := ap } acts) = some .device) := by
  induction acts generalizing c ap with
  | nil => cases c <;> simp [krun, admitted]
  | cons a as ih =>
    have hrot' : ∀ w, KAct.rotate w true ∈ as → w = .device :=
      fun w h => hrot w (List.mem_cons_of_mem _ h)
    have hsr' : ∀ w, KAct.serviceRoleWrite w ∉ as := fun w h => hsr w (List.mem_cons_of_mem _ h)
    cases a with
    | publish w => simpa [krun, kstep] using ih hrot' hsr' c ap
    | ownerApprove w =>
      cases w
      · simpa [krun, kstep] using ih hrot' hsr' true (.device :: ap)
      · simpa [krun, kstep] using ih hrot' hsr' c ap
      · simpa [krun, kstep] using ih hrot' hsr' c ap
    | rootBackfill =>
      by_cases h : (auto || ap.contains Actor.device) = true
      · simp only [krun, kstep, h, ite_true]; exact ih hrot' hsr' true ap
      · simp only [krun, kstep, h]; exact ih hrot' hsr' c ap
    | rotate w rs =>
      cases rs
      · simpa [krun, kstep] using ih hrot' hsr' c ap
      · have := hrot w (List.mem_cons_self ..); subst this
        simpa [krun, kstep] using ih hrot' hsr' true ap
    | serviceRoleWrite w => exact absurd (List.mem_cons_self ..) (hsr w)

/-- What the default keeps true: a cosigned row, and every approved key, got
    there by an owner approval, a root-signed rotation or the service role. -/
def Vouched (seen : List KAct) (s : KState) : Prop :=
  (∀ w ∈ s.approved, KAct.ownerApprove w ∈ seen) ∧
  (∀ w, admitted s = some w → KAct.ownerApprove w ∈ seen ∨ KAct.rotate w true ∈ seen ∨
    KAct.serviceRoleWrite w ∈ seen)

theorem vouched_step (seen : List KAct) (s : KState) (a : KAct) (h : Vouched seen s) :
    Vouched (seen ++ [a]) (kstep false s a) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : ∀ w ∈ s.approved, KAct.ownerApprove w ∈ seen ++ [a] :=
    fun w hw => List.mem_append_left _ (h1 w hw)
  have h2' : ∀ w, admitted s = some w → KAct.ownerApprove w ∈ seen ++ [a] ∨
      KAct.rotate w true ∈ seen ++ [a] ∨ KAct.serviceRoleWrite w ∈ seen ++ [a] := fun w hw =>
    (h2 w hw).imp (List.mem_append_left _) (Or.imp (List.mem_append_left _) (List.mem_append_left _))
  cases a with
  | publish w =>
    simp only [kstep]
    split
    · exact ⟨h1', fun x hx => by simp [admitted] at hx⟩
    · exact ⟨h1', h2'⟩
  | ownerApprove w =>
    simp only [kstep]
    split
    · rename_i hf
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp
        · exact h1' x hx
      · have : s.onFile = some x := by simpa [admitted] using hx
        rw [this] at hf
        have : x = w := by simpa using hf
        subst this; exact Or.inl (by simp)
    · exact ⟨h1', h2'⟩
  | rootBackfill =>
    simp only [kstep]
    split
    · rename_i who hf
      split
      · rename_i hc
        refine ⟨h1', fun x hx => ?_⟩
        have : who = x := by simpa [admitted, hf] using hx
        subst this
        exact Or.inl (h1' _ (by simpa using hc))
      · exact ⟨h1', h2'⟩
    · exact ⟨h1', h2'⟩
  | rotate w rs =>
    cases rs
    · exact ⟨h1', h2'⟩
    · refine ⟨h1', fun x hx => ?_⟩
      have : w = x := by simpa [kstep, admitted] using hx
      subst this; exact Or.inr (Or.inl (by simp))
  | serviceRoleWrite w =>
    refine ⟨h1', fun x hx => ?_⟩
    have : w = x := by simpa [kstep, admitted] using hx
    subst this; exact Or.inr (Or.inr (by simp))

theorem vouched_run (seen : List KAct) (s : KState) (acts : List KAct) (h : Vouched seen s) :
    Vouched (seen ++ acts) (krun false s acts) := by
  induction acts generalizing s seen with
  | nil => simpa [krun] using h
  | cons a as ih =>
    have := ih (seen ++ [a]) (kstep false s a) (vouched_step seen s a h)
    simpa [krun] using this

/-- **KA4 (the shipped default).** Starting from a freshly registered device,
    and whoever publishes first: the ACME route admits `w`'s key only if the
    owner approved `w`'s key, or the owner's root signed a rotation to it, or
    the service role wrote it. A JWT thief who wins the first-set race gets a
    key on file that nothing signs. -/
theorem KA4_default_needs_the_owner (acts : List KAct) (w : Actor)
    (h : admitted (krun false KState.fresh acts) = some w) :
    KAct.ownerApprove w ∈ acts ∨ KAct.rotate w true ∈ acts ∨ KAct.serviceRoleWrite w ∈ acts := by
  have h0 : Vouched [] KState.fresh := by simp [Vouched, KState.fresh, admitted]
  simpa using (vouched_run [] _ acts h0).2 w h

/-- **KA4 (the race, by default).** The same race as `KA2`, without the
    opt-in: the thief's key is on file, the automatic pass leaves it for the
    owner, and the route admits nobody. -/
theorem KA4_first_set_race_admits_nobody :
    admitted (krun false KState.fresh [.publish .adv, .rootBackfill, .publish .device]) = none := by
  decide

/-- **KA2 (the race, opted in).** With `CLUDCODE_AUTO_COSIGN=1` on the root
    device, a JWT holder who sets `signing_pub` before the device does gets it
    cosigned unasked and admitted: H2 then fails. That is why it is an opt-in
    and not the default. -/
theorem KA2_first_set_race :
    admitted (krun true KState.fresh [.publish .adv, .rootBackfill, .publish .device]) = some .adv := by
  decide

/-- **KA5 (the residual).** An owner who approves the wrong key — the thief
    published first and the owner did not compare the fingerprint — admits it. -/
theorem KA5_owner_approves_the_wrong_key :
    admitted (krun false KState.fresh [.publish .adv, .ownerApprove .adv]) = some .adv := by
  decide

/-- **KA3 (the service role).** A holder of the Supabase service-role key
    writes the rows directly and the route admits its key. The production
    cluterm.com deployment holds that key: it is outside the §5 adversary of
    A1 and belongs with whoever writes the zone. -/
theorem KA3_service_role :
    admitted (krun false { onFile := some .device, cosigned := true } [.serviceRoleWrite .adv]) =
      some .adv := by
  decide

end RemoteMcp.Transport
