/-
  Axioms.lean — EVERY assumption the remote-MCP proofs rest on, in one place.

  There is not a single Lean `axiom` declaration in this project (CI greps for
  one). A formal assumption here is an ordinary `def … : Prop` or a named
  field of a state, and each theorem that needs one takes it as an explicit
  hypothesis. So a false assumption cannot leak into other theorems, and every
  statement shows what it needs. `#print axioms` on every headline theorem
  (`Audit.lean`) lists only Lean's own foundations (`propext`, `Quot.sound`,
  `Classical.choice`) or nothing.

  ## Formal: hypotheses of theorems

  v2 has no token-signing key anywhere: tokens and codes are opaque random
  values the device stores (as hashes) and looks up.

  * **H1 `Unguessable`** (`RemoteMcp.Dev.Unguessable`, per step;
    `RemoteMcp.Dev.TraceUnguessable`, per trace) — a party presents a secret
    the device minted (a pending-request id, an authorization code, an access
    or refresh token) only if that party OBSERVED it, and a secret is observed
    only by the party the device returned it to (the model's `knows` ghost:
    the HTTP caller that received it, over a TLS stream that ends on the
    device). Presenting a value the device never minted is always allowed —
    that is a guess, and the store refuses it. Instantiated: 128/256-bit
    random values from the OS CSPRNG are not guessed, a relay sees only TLS
    ciphertext (A-TLS below), and an honest chatbot client does not hand its
    tokens to anyone. Only the theorems about WHO can use a token need it
    (`V2_adversary_tokens_are_its_own`, `V1_adversary`); the store-level
    theorems (V1, V3–V9) hold for every trace, guessable or not.

  * **H2 `Transport.SigUnforgeable`** (`Transport.lean`, A1, A2, A3b) —
    whatever the ACME route accepts was signed by the device's `signingPriv`
    (EUF-CMA for Ed25519 + custody: the key never leaves the device; the
    server verifies under the device row's cosigned `signing_pub`). The
    adversary HOLDS the device relay JWT; it does not hold `signingPriv`.

    H2's CUSTODY PREMISES in this code, made exact by the `KA` theorems:
    - P1 first-set: `devices.signing_pub` can be set by an authenticated
      client only from NULL (trigger `devices_signing_pub_update_once`,
      migration `20260504000000_mesh_cosign.sql`); changing it needs a
      signature under the account's CURRENT root (`rotate-signing-pub`,
      `set-signing-pub-signature` in `app/src/lib/cosign-column.ts`).
    - P2 owner approval: the root device signs a key only when the owner
      approved exactly that key for that device. Its automatic pass
      (`AutoCosign::Resign`, the default) re-signs already approved keys and
      leaves every other one waiting (`KA4`). So a JWT thief who publishes a
      key first has published a key nothing signs — unless the owner approves
      the wrong fingerprint (`KA5`), or has opted the root device into signing
      every published key (`CLUDCODE_AUTO_COSIGN=1`, `KA2`).
    - P3 custody: `signingPriv` lives only in the device's config/keystore
      and never leaves it; the root private key only on the root device.
    - P4 no service role: nobody writes those rows with the Supabase service
      role, which bypasses the trigger and every check (`KA3`). The production
      cluterm.com deployment holds that role, so it is NOT in A1's adversary;
      it sits with whoever writes the zone.

  * **A-CAA** (`TState.caaDnsOnly`; A1, A2, A3b start from `init true`) — the
    zone's CAA record lets a public CA validate a device label by DNS-01 only,
    and CAs obey it. The connector relay owns ports 80 and 443 of every label,
    so without this it could answer an HTTP-01 or TLS-ALPN-01 challenge itself
    and get a certificate with no DNS write at all (`A4_relay_without_caa`).
    The records, read from public DNS on 2026-12-23:

        mcp.cluterm.com       CAA 0 issue "letsencrypt.org; validationmethods=dns-01"
        mcp.cluterm.com       CAA 0 issuewild ";"

    `link.mcp.cluterm.com` (the relay's own name, never a device label) has
    its own record allowing HTTP-01 for one pinned ACME account. What this
    premise leans on: every public CA must check CAA before issuing (CA/Browser
    Forum baseline requirements), and Let's Encrypt, the one CA the record
    names, honours `validationmethods` (RFC 8657). NOT covered: a CA that
    misbehaves or is compromised. The record is configuration, not code: check
    it yourself with `dig CAA mcp.cluterm.com`.

  ## Documented, not formal (they bound what the model says about the system)

  * A-TLS — TLS ends on the device with a key only the device holds, for a
    certificate only the device obtained. This is DERIVED for the §5 adversary
    (the terminal relay, the connector relay, cluterm.com without the power to
    change DNS, any holder of the device JWT) under H2 and A-CAA:
    `A1_no_cert_for_the_adversary` and `A2_link_hijack_is_dos`. They can drop,
    delay or misroute a stream (a trace may simply omit a step) but not read,
    alter or replay one. It FAILS against whoever can write the DNS zone
    (`A3_zone_owner_can`): the zone's owner, and whoever controls the
    PRODUCTION cluterm.com deployment, whose server code writes device labels'
    TXT records in Google Cloud DNS with tokens it mints on the spot. With a
    certificate they are a TLS peer and H1 fails. What remains is detection:
    the certificate is in the public transparency logs, and the device checks
    those for its own name about every six hours while the connector is on and
    tells its owner about any certificate it did not obtain. That is after the
    fact, and it needs the log mirror (crt.sh) to answer.
  * A-CONSENT — the owner's yes comes from the owner. Three things are assumed:
    (i) the owner's app runs honest code. The dashboard's code is SERVED by
    cluterm.com, so a cluterm.com that serves changed code to a signed-in owner
    could press Allow for them; the model gives the server no such power, and
    nothing here proves it has none. (ii) The machine still asks for an owner
    proof (`OwnerProofMode`; the default accepts only a session that proved
    this machine's own sync PIN). Under that, a session cluterm.com or a relay
    merely LABELS as the owner's is nobody — that part IS proved
    (`Consent.T17_server_attached_session_is_nobody`), and so is the
    loosening if the owner turns it off (`T17_opted_out_takes_the_servers_word`).
    (iii) The end-to-end channel the answer travels on (0xEA/0xEB) authenticates
    the session. What the model then proves is narrower than "cluterm.com
    cannot answer": an answer that does not come from an owner client changes
    nothing (C1, C4, C5).
  * A-HASH — the store keys codes and tokens by SHA-256; the model keys them
    by value (256-bit random secrets do not collide).
  * A-ATOMIC — each route invocation is one atomic step. The store is one
    SQLite database behind one connection. A code exchange (burn the code AND
    issue the token pair) is one transaction, and the two places a race would
    matter (code burn, refresh-token retire) are single conditional UPDATEs.
    A tool call is one step here too; in the program it takes time, and the
    device re-checks the grant while it runs (V7 in README.md).
  * Availability mechanisms not modelled — the per-connection request budget
    with the refusal-charged per-device token bucket (§8.4), and the consent
    cookie's `SameSite` attribute (`Lax` vs `Strict` only decides whether a
    top-level navigation carries it). Both can only REFUSE a request the
    model would serve (a 429, or a status poll without its cookie reading
    `expired`), never serve one it would refuse, and never change state; so
    every V/B/K/W/G theorem — each a statement about what served requests
    and their state changes can be — is unaffected, the same argument as
    B2/B3 for the prompt limits.
  * A-ACL — a grant's permissions are four bits here. The program's ACL also
    has memory category scopes and an expiry date of its own; both only refuse
    more. How the owner proves it is them before widening a grant (an
    on-machine confirmation, or a step-up on the dashboard) is not modelled:
    `Act.ownerSetAcl` IS the owner's step.
  * A-PKCE — `Params.s256` is an arbitrary function; V5's conclusion
    `s256 verifier = challenge` is literally the check the code runs. The
    vectors use symbolic verifiers `vK` / challenges `S256(vK)` that the
    harness maps to real random verifiers and their real SHA-256.
  * A-CLOCK — one clock: the device's. Every TTL (pending 5 min, code 60 s,
    access 1 h, refresh 30 d) is read against it.
  * A7 / A8 (approval bridge) — Claude Code honours the consent gate; each ask
    parks a fresh one-shot waiter. See Consent.lean.
-/
namespace RemoteMcp
end RemoteMcp
