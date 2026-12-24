# The remote MCP connector, modelled and checked in Lean 4

CluTerm can let a chatbot such as Claude or ChatGPT reach one of your own
computers: to read and save its memories, and to ask Clu, the assistant that
runs there. The computer itself is the sign-in server. It shows you the
request, hands out the tokens, and checks them on every call. No server of ours
issues or stores a token.

This folder is a model of that sign-in server and of what surrounds it, with
machine-checked proofs, and test vectors that the shipped program replays.

**Who the attacker is.** All of these at once, working together:

* the relay servers your traffic passes through. We run them, and the model
  treats them as hostile: they can read every byte they forward, drop it, delay
  it, or send it to the wrong place;
* someone who stole the token your computer uses to reach a relay;
* any stranger on the internet;
* cluterm.com, **without the power to change DNS**.

**Who the attacker is not.** Whoever controls the *production* cluterm.com can
do more than that, and these proofs do not hold against them:

* It can change our DNS (Google Cloud DNS; our production servers hold that
  right, with no stored key), and so can get a certificate for your computer's
  connector address and stand in the middle (`A3_zone_owner_can`). Nothing here
  prevents that. It can be noticed: such a certificate appears in the public
  certificate logs, and your computer looks there for its own name about every
  six hours while the connector is on, and tells you about any certificate it
  did not ask for.
* It serves the dashboard's code. Changed code in your browser could press
  Allow for you.

**What is proved**, given the assumptions further down

* A token works only if it is live, was issued by this computer, and belongs to
  a grant that an owner session approved within five minutes of the request
  (V1).
* The attacker above creates no grant, no code and no token, and never uses a
  grant that somebody else asked for (V1, V2).
* Codes work once. Reusing a code or an old refresh token ends the whole grant
  (V3, V4). A code is tied to the exact redirect address and to a secret only
  the app that asked holds (V5).
* A grant can do what its permissions say and nothing else. They start as what
  you approved, and only you can change them (V6).
* Revoking takes effect on the next request (V7). A call already running is
  stopped within about two seconds; tests check that part, not a proof.
* The attacker above gets no certificate for your computer's address, so it
  cannot read or change the traffic. All it can do is block it (A1, A2).
* An owner label from our site or a relay is worth nothing by itself: unless
  you turned the check off, a remote session is the owner only after an owner
  proof, by default this computer's own PIN (T17).

**What is assumed**, in full in `RemoteMcp/Axioms.lean`

* Random 128- and 256-bit values are not guessed (H1); signatures are not
  forged, and the computer's keys stay on it (H2).
* Certificate authorities obey the DNS record that lets them check our names by
  DNS only (A-CAA). Without that record a hostile relay could get a certificate
  by itself: `A4_relay_without_caa`. See it with `dig CAA mcp.cluterm.com`.
* **Your Allow is yours** (A-CONSENT): the app you press it in runs honest code,
  and this computer still asks for an owner proof. That cluterm.com cannot press
  it is assumed here, not proved.

**What is not covered**

* You approving the wrong request. Names are self-declared: anyone can call
  itself "Claude". Compare the code on the page with the one in the prompt.
* What a chatbot you approved does with what you gave it.
* What happens inside a Clu turn, TLS itself, side channels, and denial of
  service.
* A certificate authority that breaks the rules, or malware on your computer.

More detail, and every smaller gap we know of, is under
[What is not covered, in detail](#what-is-not-covered-in-detail).

## Check it yourself

Lean 4 (the version in `lean-toolchain`, core only, no Mathlib) and Python 3.

```bash
export PATH=$HOME/.elan/bin:$PATH
cd formal/remote-mcp
lake build                                          # every proof
lake env lean RemoteMcp/Audit.lean > axioms.txt     # what each theorem rests on
python3 scripts/readme-counts.py axioms.txt         # this page against the audit and the vectors
lake exe gen-vectors && git diff --exit-code -- vectors/
```

There is no `sorry`, `admit`, `native_decide` or project `axiom`, and every
audited theorem rests only on Lean's own `propext`, `Classical.choice` and
`Quot.sound`, or on nothing. CI runs the same steps.

<!-- counts: written by scripts/readme-counts.py -->
**132 theorems** are audited.

| Vector file | What is in it |
|---|---|
| `device_as_traces.json` | 619 traces, 6468 steps: 107 written scenarios (29 of them edit a grant's permissions) and 512 traces that try every 3-step sequence over 8 operations |
| `device_consent_vectors.json` | 112 cases, 644 steps: who may answer a consent prompt, and when |
| `device_scope_vectors.json` | 13 cases, 208 steps: each `scope` through the whole sign-in, then every tool call |
| `agent_vectors.json` | asker 96, calls 228, local_asker 18, switch 60 (114 of the calls on an edited grant) |
| `consent_vectors.json` | bearer 8, confinement 6, delivery 2, gate_check 32, gate_flags 4, registry 91, route 16, verdict 3 |
| `assistant_vectors.json` | asker 40, refusing 16, route 8, sessions 17, well_formed 13 |
<!-- /counts -->

The vectors are what ties the model to the program: the Rust tests replay them
against the real store, the real sign-in server and the real tool list, and a
step they cannot map is a failure. Those tests live with the program
(`agent-rs/`). If this copy came without `agent-rs/`, you can check the proofs
and the vectors here, but not the replay.

Paths under `docs/` and section numbers such as §8.1 refer to CluTerm's
internal design documents. They are labels; nothing here depends on them.

---

# Reference

## Files

| File | What it is |
|---|---|
| `RemoteMcp/Axioms.lean` | Every assumption, in one place. |
| `RemoteMcp/Basic.lean` | Scopes, permissions (`Acl`), the `Grant` the surface works from, Rust's whitespace and control-character classes. |
| `RemoteMcp/DeviceAS.lean` | The sign-in server as one state machine: clients, pending requests, grants, permission edits, codes, tokens, the consent channel, the entitlement answer, `/mcp` behind the store, and the attacker as an explicit set of actions (`AdvAct`, `PrivAct`), plus H1. |
| `RemoteMcp/Surface.lean` | `/mcp` over any token authority, which tools a grant lists, tool dispatch, the on/off switch. |
| `RemoteMcp/Asker.lean` | The name and thread a connector's `ask_clu` runs under. |
| `RemoteMcp/Consent.lean` | The approval bridge: who may answer a prompt, what makes a session the owner's, what comes back, the single-use approval token. |
| `RemoteMcp/Transport.lean` | Certificates: the ACME record, CAA, the relay link, and which signing key the ACME route trusts. |
| `RemoteMcp/Assistant.lean` | The `POST /v1/chat/completions` endpoint and its keys. |
| `RemoteMcp/Proofs/*.lean` | The proofs. `Nonvacuous.lean` holds the concrete runs that show the hypotheses can be met. |
| `RemoteMcp/Audit.lean` | `#print axioms` for every headline theorem. |
| `RemoteMcp/Vectors/*.lean`, `Main.lean`, `vectors/*.json` | The vector generator and what it wrote (CI fails if they differ). |

## The model in one page

One `Act` is one route call or one channel event, and it is atomic. HTTP
requests are made by a `Party`: an honest chatbot `client n`, or `adv`, the
attacker above, which holds the computer's relay token. A response is seen only
by the party that made the request (the ghost field `knows`), the property TLS
gives. The consent page gives its secrets (the request id and the
`__Host-cc_consent` cookie) to the requester only; the owner's prompt carries a
separate correlation id; polling needs the request id AND the cookie.

New prompts are raised only inside a window the owner opened (`allowNew` /
`closeWindow`: from the command line, or from the dashboard after a
confirmation), 1 to 60 minutes long. A consent answer carries the `Responder`
the channel authenticated; only `ownerClient` is admitted, and `server` /
`relay` are there so the attacker can try. Every `authorize` and `tokenRefresh`
carries an `entitled` bit that cluterm.com chooses, on honest requests too.

A grant has scopes, which the owner consented to and which never change, and
permissions: read memory, write memory, ask Clu. A new grant's permissions are
its scopes; `ownerSetAcl` is the owner editing them, narrower or wider.
(A fourth permission, the chat tier, exists only for assistant keys; the store
refuses it on a grant, and so does the model.) What a grant lists and runs is
decided by its permissions as they stand at that request.

`/oauth/authorize` has admission limits (`Params.limits`): at most 8 requests
waiting for the owner, and at most 10 new prompts per rolling hour on the
computer and 3 per `client_id`. Every theorem is proved with the limits on and
off. Every id and secret is a fresh counter value; the ghosts `owners` and
`answers` record whom each secret was minted for and every admitted answer.

## Theorems

The store-level theorems hold over **every** trace: the attacker may present
any value at any step. Only the theorems about *who* can use a token assume H1.
"By definition" marks statements that hold because of how the model is written;
for those the evidence about the program is the vectors, not the proof.

| | Statement | Lean names | Rests on |
|---|---|---|---|
| **V1** token soundness | a bearer `/mcp` accepts is an unexpired, unretired access token this computer issued, for a grant whose client and scopes are those of a pending request an owner client approved inside its 5-minute window; what the surface sees is that grant, with its permissions as they stand now | `V1_live`; `V1_token_soundness` is the same without the liveness | — |
| V1, the caller | whoever is served rides a grant from an authorization request **that same party** made, so the attacker never uses an honest client's grant | `V1_caller_owns_the_grant`, `V1_adversary` | H1 |
| **V2** the attacker creates nothing | no attacker action creates a grant or a code; its privileged actions (answering a prompt, routing, observing, the ACME record) leave the state identical; an HTTP step mints tokens only for a grant the requester asked for; only HTTP steps mint | `V2_no_adversary_grant_or_code`, `V2_privileged_capabilities_inert`, `V2_adversary_tokens_are_its_own`, `V2_only_http_mints` | H1 for the third |
| **V3** codes work once | presenting a code a second time deletes its grant with everything under it; after a successful exchange no later presentation, by anyone with anything, yields tokens | `V3_reuse_revokes`, `V3_code_single_use` | — |
| **V4** refresh rotation | success retires the presented token and returns a different live one; presenting a retired token deletes the grant; a rotated token never yields tokens again | `V4_rotation`, `V4_reuse_revokes`, `V4_refresh_single_use` | — |
| **V5** binding | an exchange succeeds only for a live unused code, its own client, its exact redirect, this resource or none, and a verifier whose S256 is the code's challenge, all of them those of the request the owner approved | `V5_pkce_binding` | — |
| **V6** permissions | what runs is what the grant's current permissions allow (`save` needs write; `search`, `list`, `get` need read; `ask_clu` needs ask), and `tools/list` is exactly those tools; what they leave out is neither listed nor callable; no attacker action changes them; if they differ from the approved scopes, an owner edit put them there | `V6_acl_confinement`, `V6_unpermitted_tool_unreachable`, `V6_only_the_owner_edits`, `V6_edits_come_from_the_owner`; reached on a real grant: `V6_edit_reachable` | — |
| V6, unedited grants | while the owner has not edited a grant, its permissions are the approved scopes: `memory` only under `mcp:memory`, `ask_clu` only under `mcp:ask` | `V6_scope_confinement`, `V6_unscoped_tool_unreachable` | — |
| **V7** revocation | the owner's revoke, or RFC 7009 with any token of the grant, leaves the grant gone; from then on no request is accepted as that grant, in any later state. A call that was **already running** is outside this theorem: the program re-reads the grant and the on/off switch every two seconds while a call runs and once more before it answers, and stops the call. Tests cover that | `V7_owner_revoke_gone`, `V7_rfc7009_gone`, `V7_revocation_immediate` | — |
| **V8** threads | two connector asks share a thread only on the same grant; a local asker cannot take a connector's name | `V8_thread_namespacing`, `V8_local_refused` | — |
| **V9** entitlement only refuses | a NO from cluterm.com either changes nothing about a step or turns it into a refusal that changes nothing and issues nothing; every trace has an all-YES subsequence that reaches the **same** state. (Flipping NO to YES in place is not monotone: a refused refresh leaves its token unspent.) | `V9_entitlement_only_refuses`, `V9_entitlement_monotone`, `V9_in_place_flip_is_not_monotone` | — |
| **V10** the premises can be met | a concrete run satisfies H1 and goes from registration to a served `tools/list`, with the attacker's tries in between; another satisfies H2, CAA and "nobody writes the zone" while the computer gets its certificate, and shows that without CAA the same run is lost | `nonvacuous`, `served`, `adversary_refused`, `certificates_nonvacuous`, `certificates_need_caa` | — |
| **C1–C5** consent | an answer the channel attributes to anyone but an owner client changes nothing; after 5 minutes answers are ignored and the page says `expired`; deny creates nothing; the rule is the approval bridge's own | `C1_non_owner_answer_ignored`, `C2_timeout`, `C3_deny_creates_nothing`, `C4_same_rule_as_the_bridge`, `C5_unadmitted_and_unverified_answer_nothing` | A-CONSENT, for what "owner client" means |
| **B** admission limits | an authorize that shows no consent page leaves the state untouched; a prompt is raised only within the limits; turning the limits on only ever refuses, so the other theorems hold with them on | `B1_authorize_refusal_inert`, `B1_over_limit_changes_nothing`, `B1_prompt_only_within_limits`, `B1_reachable`, `B2_limits_only_refuse`, `B3_limits_monotone` | — |
| **W** window | outside the window an authorize raises no prompt and changes nothing; only the owner moves the window | `W1_window_closed_inert`, `W2_only_the_owner_opens_the_window` | — |
| **K** page secrets | polling teaches nothing without the page's cookie; among HTTP parties, only the requester ever sees the request id and the cookie; the prompt's correlation id is a different value from both. The model does **not** say what a prompt or a push contains, nor does it have the comparison code: tests cover those | `K1_status_needs_the_cookie`, `K2_page_secrets_stay_with_the_requester`, `K3_prompt_carries_no_page_secret` | — |
| **E** eviction | a request that can still be answered belongs to a client that still exists, so approving it always creates the grant | `E1_no_eviction_under_a_live_request`, `E2_live_approval_creates_the_grant` | — |
| **R**, **S** | refresh without `client_id` is refused and changes nothing; the sweep keeps exactly the grants with a live refresh token or a live unused code | `R1_refresh_needs_client_id`, `S1_sweep` | — |
| **G** grace | a decided request stays readable to its own page until `max(created + 300, decided + 60)`; polling changes nothing but who has seen the code | `G1_status_changes_only_knowledge`, `G2_decision_readable_in_grace`, `G3_grace_ends` | — |
| **A** certificates | an attacker that holds the relay token, calls the ACME route and the CA at will, answers on ports 80 and 443 and replays anything never gets a certificate for the address; taking the relay link is denial of service only | `A1_no_cert_for_the_adversary`, `A2_link_hijack_is_dos` | H2, A-CAA |
| A, who can | whoever can write the zone can get one; and, given CAA, somebody with that power must have written the record or lifted the CAA policy. Without CAA a relay needs neither | `A3_zone_owner_can`, `A3_only_the_zone_owner`, `A4_relay_without_caa`, `A4_caa_refuses_port_challenges` | H2, A-CAA for the second |
| **KA** whose signing key counts | by default the ACME route trusts a key only after the owner approved that key, or the owner's root signed a rotation to it, or the database's service role wrote it, whoever published first. If the computer published first, the only key ever trusted is its own. What is left: an owner approving the wrong key, a head node opted into signing every key (`CLUDCODE_AUTO_COSIGN=1`, off by default), and the service role | `KA1_admitted_key_is_the_devices`, `KA4_default_needs_the_owner`, `KA4_first_set_race_admits_nobody`, `KA5_owner_approves_the_wrong_key`, `KA2_first_set_race`, `KA3_service_role` | P1–P4 in Axioms.lean |
| **T2** cross-device | a bearer one store accepts was minted by that store | `T2_cross_device_isolation` | the two computers' random values do not collide |
| **T3** surface | what ran was allowed by the grant the token authority returned, for any token authority; there are only two tools (by definition: the type has two) | `T3_surface_confinement`, `T3_only_two_tools` | — |
| **T4** principals | a connector token is never the loopback bearer, nor the reverse | `T4_principal_separation`, `T4_principal_separation'` | — |
| **T5** sessions | a session belongs to the grant that opened it, and is no credential by itself | `T5_session_binding`, `T5_session_alone_never_authorizes` | — |
| **T6** asker | name and thread come from the token alone; threads are injective in the grant id; local askers cannot collide with them; and the finding that the first version (8 characters of the id) did collide | `T6_asker_fixed_by_token`, `T6_threads_injective_in_grant`, `T6_local_disjoint`, `T6_orig_not_injective`, `T6_orig_threads_collide` | — |
| **T12** off by default | absent or `false` is off; off serves nothing | `T12_default_off`, `T12_off_serves_nothing`, `T12_served_implies_on` | — |
| **T13** approval | a tool call is allowed only on an owner's yes; a timeout or a malformed request is a no | `T13_allow_only_on_approval`, `T13_approved_needs_owner_allow`, `T13_timeout_denies_and_late_answers_resolve_nothing`, `T13_malformed_denied` | A7, A8 |
| **T14** binding | a prompt is answered only by, and shown only to, the party it is bound to. (The program has a third binding, one owner connection, for the owner's own chat cards. It is narrower, no connector prompt uses it, and it is not modelled.) | `T14_binding_rule`, `T14_no_resolution_outside_the_binding`, `T14_delivery_within_binding`, `T14_only_owner_client_answers` | — |
| **T15** arms | a connector turn that runs with the owner's tools runs on Claude Code with the approval gate and never skips permissions; on any other backend it gets the smaller tool set or is refused | `T15_tier_coupling`, `T15_gate_flags` | — |
| **T16** approval token | it opens at most one session; discovery does not spend it. Observed: the rule bounds sessions, not calls, so two requests that both authenticate before either finishes both run | `T16_at_most_one_session`, `T16_fresh_inv`, `T16_discover_does_not_spend`, `T16_race_dispatches_twice` | — |
| **T17** who is the owner | a session that carries everything a server can attach (a relay session token, the owner label) but no owner proof is nobody, in every mode but the stated opt-out; under the default the only remote owner proved this computer's PIN; with the check turned off, the server's word is enough. An unadmitted client, a client that proved it is a device, and a peer whose id is not verified answer nothing and are shown nothing | `T17_server_attached_session_is_nobody`, `T17_default_owner_proved_the_pin`, `T17_opted_out_takes_the_servers_word`, `T17_unadmitted_client_answers_nothing`, `T17_device_bound_client_is_not_the_owner`, `T17_unverified_peer_answers_nothing`, `T17_unverified_peer_never_addressed`, `T17_registry_ignores_them`, `T17_unverified_requester_falls_to_nobody`, `T17_unverified_requester_denied_at_once_and_never_shown` | — |

T1 and T7 to T11 belonged to a first version that signed its tokens; V1, V3, V4,
V5, V7 and V9 replaced them.

### The assistant endpoint

`RemoteMcp/Assistant.lean` models `POST /v1/chat/completions`: the `cak_` keys
and their store, the arm a key's turn runs on, its gate, its thread, and one
key's turns and deliveries. The attacker is anyone who opens a TLS stream to the
computer with any string. **It models a key that may use memory only**, the
default. The owner can allow a key to ask Clu, or put it on the chat tier; then
the turn has more tools and can prompt the owner, and AK5–AK7 do not describe
it. Tests cover those keys.

| | Statement | Lean names |
|---|---|---|
| **AK1** classes never cross | an assistant key is never a connector token, nor the reverse, nor the loopback bearer | `AK1_key_is_not_a_connector_token`, `AK1_connector_token_is_not_a_key`, `AK1_loopback_bearer_is_not_a_key` |
| **AK3** key soundness | an accepted call presented a string whose hash is that of a key the store minted for that row; only the owner's creates mint; a revoked key is refused from then on | `AK3_key_soundness`, `AK3_only_gated_creates_mint`, `AK3_revocation_immediate`, `AK3_presented_the_minted_key` (assumes the hash is injective on keys) |
| **AK4** threads | a key's thread is its own: never another key's, a connector grant's or a local asker's | `AK4_threads_injective_in_key`, `AK4_not_a_connector_thread`, `AK4_local_disjoint` |
| **AK5** arm | the turn never skips permissions, never runs on a direct API or another machine, and on a harness with tools runs only on Claude Code with the gate | `AK5_assistant_turn` |
| **AK6, AK7** gate and surface, memory-only keys | the gate asks nobody (by definition), allows the memory tool and refuses the rest (the listed built-ins: by definition); the turn's tools are the prompt tool and `memory` (by definition), and no built-in is offered | `AK6_asks_nobody`, `AK6_allows_only_its_surface`, `AK6_builtins_refused`, `AK6_allow_only_the_surface`, `AK7_surface`, `AK7b_only_memory_is_offered` |
| **AK8** turns | one turn per key; nothing is lost, delivered twice, or delivered after it was withdrawn; a change to the thread, a revoke or switching off withdraws what was running | `AK8_starts_only_when_idle`, `AK8_nothing_lost`, `AK8_none_delivered_twice`, `AK8_withdrawn_never_delivered`, `AK8_mutation_withdraws`, `AK8_stop_withdraws`, `AK8_marked_stays_withdrawn` |

Not modelled for the endpoint: HTTP parsing and reply shaping, the rate limit
and the plan check, the deadline as a clock, and what happens inside the turn.

## Who can do what

| Party | Holds | Can | Cannot |
|---|---|---|---|
| a chatbot you approved | its own tokens | use its own grant | reach another grant (V1, the caller) |
| the attacker, `adv`: the terminal relay, the connector relay (Fly), a relay-token thief, cluterm.com without DNS power | the relay token, every ciphertext, metadata, the entitlement answer | refuse, delay, misroute; take over the link (denial of service); answer entitlement NO; call the ACME route; start a sign-in as any client | **proved:** get a certificate or be a TLS peer (A1, A2; given H2 and CAA); create a grant or code (V2); open the window (W2); learn a page secret (K2, given TLS); edit permissions (V6); gain anything from the limits or entitlement (B3, V9). **Given A-CONSENT:** answer a prompt (C1, T17) |
| whoever holds the database's service role | the above, plus direct writes to the device rows | put its own signing key on file (KA3) and use the ACME route as the computer | — |
| whoever can write the DNS zone | the above, plus the zone | get a certificate for any address and become the TLS peer (A3). The public certificate logs show it | nothing the model can bound: H1 fails once it is a TLS peer |

Whoever controls the production cluterm.com deployment is in **both** of the
last two rows.

## Modelling decisions worth knowing

* **Admission limits.** Check order on `/oauth/authorize`: every validation
  refusal, then entitlement (`access_denied` / `plan`), then the limits —
  waiting requests `≥ 8`, device prompts in the window `≥ 10`, this client's
  `≥ 3`, any of them ⇒ `temporarily_unavailable` (all three give the same
  answer, so their relative order is not observable). A prompt raised at `t`
  counts toward the window while `now < t + 3600`; a request waits while
  `now < created + 300` and it is undecided. Prompts count whether they were
  later approved, denied or expired; refused requests count for nothing.

* **Consent binds to the request, not to who is at the browser**
  (`residual: an owner who approves a request they did not start`,
  `V1_caller_owns_the_grant`). Anyone can start `/oauth/authorize` with an
  honest client's public `client_id` and its registered redirect; if the
  owner approves that prompt, the starter polls the code and redeems it with
  its own verifier. An owner's yes to a request it started itself is the only
  way the attacker gets a token (V1, the caller). The prompt shows the client's
  name, the redirect host and the scopes, but the name is whatever the client
  registered: anyone can register as "Claude". The mitigations are the owner-opened window and the
  comparison code shown on the requester's page and in the prompt. The code is
  not modelled; tests cover it.
* **A leaked request id is not enough** (§8.2). The prompt carries a
  correlation id, never the request id, and the poll needs the page's cookie: a
  leaked id alone yields `expired` (trace `H1 broken on purpose: a leaked
  request id alone…`); with id AND cookie leaked the code comes back but PKCE
  still refuses it (and burning it makes the honest exchange revoke).
* **The relay token is not enough for a certificate** (§8.1). The ACME route
  also needs a signature by the computer's own key. A1–A3 are about an attacker
  that holds the relay token and replays every signed write it saw.
* **Window order.** `/oauth/authorize`: every validation refusal, then the
  window (`access_denied` / `not_accepting_new_connections`), then
  entitlement, then the limits. `allow-new` accepts 1–60 minutes (anything
  else is refused and changes nothing); a window opened at `t` for `m`
  minutes admits while `now < t + 60m`; `--close` shuts it at `now`.
* **Redirects are compared as strings**, at sign-in and again at the exchange.
  A longer path, a trailing slash, an added query, another port or another
  letter case is another address; the vectors try each.
* **Atomic steps.** A code exchange (burn and issue) is one database
  transaction in the program, as it is one step here.
* **Not modelled, and why it cannot matter.** The per-connection request
  budget with the refusal-charged device bucket (§8.4) and the consent
  cookie's `SameSite` attribute. Both only refuse (429 / `expired`) and
  change no state, so no V/B/K/W/G theorem — all about what served requests
  can do — is affected.
* **Decision grace.** A decided (approved / denied) request is readable by
  its status poll until `max(created + 300, decided + 60)` — strictly
  `now <` that bound; an undecided one until `created + 300`, and answers
  after that are still ignored. The code minted at approval keeps its own
  60 s TTL from minting.
* **Eviction.** The cap evicts the oldest client with no grant AND no
  request that is undecided and inside its 5 minutes.
* **Sweep.** Keeps a grant iff it has a live refresh token (unretired,
  unexpired) or a live unused code (unexpired); every other grant is deleted
  with its codes, tokens and sessions. An approved grant is therefore safe for
  the code's 60 s, and one whose code was burned by a failed exchange goes at
  the next sweep.
* **Order of refresh checks is load-bearing for V9**: the retired-token check
  (which revokes) must come BEFORE the entitlement check, and an entitlement
  NO must not retire the token. With that order a NO never changes state; the
  vectors pin it.
* RFC 7009 with **any** token (access or refresh, live or retired) ends the
  whole grant. Refresh rotation retires only the refresh token; earlier
  access tokens stay valid until their 1 h expiry.
* An approval whose client was evicted in the meantime would be recorded as
  a denial; with §8.3's eviction protection that branch is unreachable for a
  live request (E1/E2).
* Sweeping expired rows other than grants is not modelled; it only deletes
  rows every check already refuses (the one visible difference — a swept
  retired refresh token is `invalid_grant` without revoking — only revokes
  less).

## Conformance vectors

| File | Replayed by (in `agent-rs/`) |
|---|---|
| `device_as_traces.json`, `device_consent_vectors.json`, `device_scope_vectors.json` | `clud-bin` `connector_conformance.rs`: the real store, sign-in server, `/mcp` server and tool list, the real approval registry, and a stub entitlement answer |
| `agent_vectors.json` | `clud-bin` `mcp_connector.rs`, `lean_conformance` |
| `consent_vectors.json` | `clud-bin`, `clud-repl-manager`, `clud-broadcast` and `clud-mcp-server-core` tests |
| `assistant_vectors.json` | `clud-bin` `assistant_endpoint.rs`, `approval_bridge.rs` |

What the vectors do not reach, and other tests do: which session counts as the
owner (the harness builds the responder's shape itself; the decision has its own
tests in `trust_gate.rs` and `client_cosign.rs`), a browser that already holds a
consent cookie (the program reuses it, the model mints a new one), the integrity
seal on stored rows, and a call that is running when its grant is revoked. The
comparison code is not in the vectors either, but the replay checks at every
consent page that the page and the prompt show the same one.

### Schema of the three `device_*` files

All three share one trace format. `device_as_traces.json` is
`{version: 2, deployment, traces: [trace]}`; the other two are
`{version: 2, cases: [{…case keys…, trace}]}` (consent case keys:
`responder`, `late`, `approve`, `request_state`; scope case key: `scope`).

`deployment`: `base` (`https://77fb2ff5259b14e7fbb1e95c0a548383.mcp.cluterm.com`,
the spec §1 label vector), `resource` (`<base>/mcp`), `label`, `device_id`,
`ttl` `{pending: 300, code: 60, access: 3600, refresh: 2592000}`,
`max_clients: 100`, `limits` `{max_pending: 8, prompt_window: 3600,
device_prompts: 10, client_prompts: 3}`. Every trace starts from an empty
store at time 0 with the new-connection window CLOSED, so most begin with
`cli_allow_new {minutes: 60}` (and reopen it where they tick past the hour).

`trace`: `{name, h1: bool, steps: [step]}`. `h1` is true iff every step
respects H1 (only the two traces named `H1 broken on purpose…` do not).

`step`: `{actor, request, expect, store}`.

* `actor`: `client:<n>` (an honest chatbot), `adversary`, `owner_client` (an
  ADMITTED client session), `peer:<device id>` (a peer whose id is VERIFIED:
  paired, or a membership cert binding id ↔ identity_pub),
  `unadmitted_client` (a client session the admission floor refuses),
  `unverified_peer:<device id>` (a peer CLAIMING that id on a key it is not
  bound to), `device_bound_client` (a client session with a verified 0xDF
  DEVICE bind — never the owner), `server`, `relay`, `clock`, `owner_cli` (the machine's
  CLI), `sweep_timer`. The actor of an
  HTTP request is informational (the device cannot tell them apart); for a
  `consent` request it IS the responder the control channel authenticated.
* **References.** `$client[k]`, `$request[k]`, `$cookie[k]`, `$corr[k]`,
  `$code[k]`, `$access[k]`, `$refresh[k]`, `$grant[k]`, `$session[k]` = the
  k-th value of that kind the device minted in this trace (a client id from a
  201, a request id and the `__Host-cc_consent` cookie from a consent page,
  the correlation id from the owner-client prompt that page raised, a code
  from a status poll, tokens from a 200 token response,
  a grant as `cluterm connector grants` lists them, in creation order, an
  `Mcp-Session-Id` from an `initialize` without a session). `$memory` = the id
  of a memory the device holds (the harness stores one first). The harness
  records the real values as they are returned and substitutes them.
  `$unknown` = a value the device never minted (any fresh random string of
  the right shape). A reference to an ordinal the trace has not minted
  (e.g. `$request[5]` when only 4 exist) means the same as `$unknown`. A reference may appear in a slot of another kind (e.g.
  `refresh_token: "$access[0]"`) — send that value there.
* **PKCE is symbolic.** `code_challenge` `S256(vK)` = base64url(SHA-256(the
  harness's verifier for `vK`)); `code_verifier` `vK` = that verifier;
  `short` = a syntactically invalid verifier; `badchallenge` = an invalid
  challenge.
* `request.kind`:
  * `http` — `method`, `path`, then per route: `json` (register body),
    `query` (authorize / status), `cookie` (status: the
    `__Host-cc_consent` value to send; absent = no cookie), `form` (token /
    revoke, form-encoded; refresh without `client_id` is a test of §8.5),
    `bearer` (`/mcp` `Authorization: Bearer`; absent = no header), `session`
    (`Mcp-Session-Id`; `bogus` = an id never issued), `rpc` (the JSON-RPC
    body for `POST /mcp`: `{method}` or `{method:"tools/call", params:{name,
    arguments}}`). Absent keys are absent parameters. `entitlement: bool` on
    authorize / refresh = what the stubbed `GET /api/devices/connector-entitlement`
    answers for THIS request (no caching across steps is assumed).
  * `consent` — `{correlation, approve}`: the owner-approval prompt carrying
    that correlation id answered by `actor` (`$request[k]` in this slot = an
    answer naming the request id, which matches no prompt).
  * `tick` — `{seconds}`: advance the AS clock.
  * `cli_revoke` — `{grant}`: `cluterm connector revoke <grant_id>`.
  * `set_permissions` — `{grant, acl: {memory_read, memory_write, ask_clu,
    clu_chat}}`: the owner sets what the grant may do. Effect `written`,
    `refused` (the chat tier does not exist for a grant; nothing changes) or
    `not_found`.
  * `cli_allow_new` — `{minutes}`: `cluterm connector allow-new --minutes N`
    (1–60; anything else is refused, effect `not_found`, window unchanged).
  * `cli_close_window` — `cluterm connector allow-new --close`.
  * `sweep` — run the sweep now.
  * `relay`, `acme` — nothing reaches the AS; the store must be unchanged.
* `expect`:
  * register: `{status: 201, client_id}` | `{status: 400|429, error}`
    (`invalid_redirect_uri`, `invalid_client_metadata`, `too_many_clients`).
  * authorize: `{status: 400, redirect: false}` (HTML error, no redirect) |
    `{status: 302, location: {base, error, error_description?, state?}}`
    (`error_description` is compared only when present: the model leaves it
    free for `temporarily_unavailable`) |
    `{status: 200, request, set_cookie, prompt: {to: "owner_clients",
    correlation, push: {title, body}, client_name, redirect_host, scopes}}` —
    a consent page that sets the cookie, and a prompt with those fields
    raised to owner clients over E2E. The prompt must NOT contain the request
    id or the cookie; `push` is the generic APNs text (`<device name>` = the
    device's name) and carries no client name, host, scopes or code.
  * status: `{status: 200, state: "pending"|"expired"}` |
    `{…, state: "approved", redirect: {base, code, state?}}` |
    `{…, state: "denied", redirect: {base, error: "access_denied", state?}}`.
  * token: `{status: 200, access_token, refresh_token, token_type: "Bearer",
    expires_in: 3600, scope}` | `{status: 400, error}` (`invalid_grant`,
    `invalid_request`, `invalid_target`).
  * revoke: `{status: 200}`.
  * `/mcp`: `{status}` plus `www_authenticate: true` on 401 and, on 200,
    `kind` ∈ `initialized`, `listed` (+ `tools`), `served_memory` (+
    `action`), `served_ask` (+ `from`, `thread`, where `$grant[k]` inside the
    thread stands for that grant's UUID), `unknown_tool`,
    `tool_refused`, `deleted`, `other`.
  * consent / cli / relay / tick: `{effect}` ∈ `approved`, `denied`,
    `ignored`, `written`, `refused`, `not_found`, `none`.
* `store` (after the step): `grants` (how many), `access_ok` (every access
  token minted so far that `/mcp` accepts now), `refresh_live` (every refresh
  token that is unretired, unexpired and whose grant exists).

`agent_vectors.json` `calls`: each case has the grant's `scope`, `acl` (its
permissions) and `edited` (whether they are the owner's edit or what the scope
gives), then the `tools` it lists and what one call does.

## What is not covered, in detail

* TLS itself, the relay's parsing and framing, and the ACME client. The model
  knows a certificate as "issued to X" and a relay as the actions it can take.
* A certificate authority that ignores CAA or is compromised. The device's watch
  on the public certificate logs would show the certificate, afterwards, if the
  log mirror it asks answers.
* The chatbot vendor, the user's browser, how the owner decides, and the
  comparison code the owner is asked to check.
* A connector permission's memory categories and its expiry date. Both only
  refuse more. How the owner confirms a widening is not modelled either.
* A call in flight. One step here is one whole call (see V7).
* Entitlement caching: the model gives every authorize and refresh a fresh
  answer, which covers any cache that returns only answers the server gave. An
  unreachable entitlement endpoint is a NO that changes nothing; only its status
  and error text differ, and the vectors do not exercise it.
* What happens inside an `ask_clu` turn. T13–T16 cover the approval bridge; the
  harness's own tools are out of scope.
* Side channels, denial of service, memory safety, parsing below the modelled
  level (redirect, verifier and challenge syntax and client-name cleaning are
  pinned only by the vectors), registration rate limits, session idle expiry.
* The up to 5 seconds before switching the connector off closes the link.
