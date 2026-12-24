/-
  Audit.lean — `#print axioms` for every headline theorem. CI runs this file
  and fails if any theorem depends on `sorryAx`, on `Lean.ofReduceBool`
  (the compiler-trusting decision oracle), or on anything beyond Lean's own
  `propext`, `Classical.choice`, `Quot.sound`. (The project declares no
  `axiom`s; its assumptions are explicit hypotheses — see Axioms.lean.)
  `scripts/readme-counts.py` holds the README to this list.
-/
import RemoteMcp.Proofs.Nonvacuous
import RemoteMcp.Proofs.Limits
import RemoteMcp.Proofs.Hardening
import RemoteMcp.Transport
import RemoteMcp.Proofs.Consent
import RemoteMcp.Proofs.Assistant

open RemoteMcp RemoteMcp.Dev

-- v2 device AS (Proofs/DeviceAS.lean, Proofs/Nonvacuous.lean)
#print axioms V1_live
#print axioms V1_token_soundness
#print axioms V1_caller_owns_the_grant
#print axioms V1_adversary
#print axioms V2_no_adversary_grant_or_code
#print axioms V2_privileged_capabilities_inert
#print axioms V2_adversary_tokens_are_its_own
#print axioms V2_only_http_mints
#print axioms V3_reuse_revokes
#print axioms V3_code_single_use
#print axioms V4_rotation
#print axioms V4_reuse_revokes
#print axioms V4_refresh_single_use
#print axioms V5_pkce_binding
#print axioms V6_acl_confinement
#print axioms V6_unpermitted_tool_unreachable
#print axioms V6_only_the_owner_edits
#print axioms V6_edits_come_from_the_owner
#print axioms V6_scope_confinement
#print axioms V6_unscoped_tool_unreachable
#print axioms RemoteMcp.Nonvacuous.V6_edit_reachable
#print axioms V7_owner_revoke_gone
#print axioms V7_rfc7009_gone
#print axioms V7_revocation_immediate
#print axioms RemoteMcp.Nonvacuous.V8_thread_namespacing
#print axioms RemoteMcp.Nonvacuous.V8_local_refused
#print axioms V9_entitlement_only_refuses
#print axioms V9_entitlement_monotone
#print axioms RemoteMcp.Nonvacuous.V9_in_place_flip_is_not_monotone
#print axioms RemoteMcp.Nonvacuous.nonvacuous
#print axioms RemoteMcp.Nonvacuous.served
#print axioms RemoteMcp.Nonvacuous.adversary_refused
#print axioms RemoteMcp.Nonvacuous.certificates_nonvacuous
#print axioms RemoteMcp.Nonvacuous.certificates_need_caa
#print axioms C1_non_owner_answer_ignored
#print axioms C2_timeout
#print axioms C3_deny_creates_nothing
#print axioms C4_same_rule_as_the_bridge
#print axioms C5_unadmitted_and_unverified_answer_nothing
#print axioms T2_cross_device_isolation
-- admission limits (Proofs/Limits.lean)
#print axioms B1_authorize_refusal_inert
#print axioms B1_over_limit_changes_nothing
#print axioms B1_prompt_only_within_limits
#print axioms B2_limits_only_refuse
#print axioms B3_limits_monotone
#print axioms RemoteMcp.Nonvacuous.B1_reachable
-- round-2 hardening, spec §8 (Proofs/Hardening.lean, Transport.lean)
#print axioms W1_window_closed_inert
#print axioms W2_only_the_owner_opens_the_window
#print axioms K1_status_needs_the_cookie
#print axioms K2_page_secrets_stay_with_the_requester
#print axioms K3_prompt_carries_no_page_secret
#print axioms E1_no_eviction_under_a_live_request
#print axioms E2_live_approval_creates_the_grant
#print axioms R1_refresh_needs_client_id
#print axioms S1_sweep
#print axioms G1_status_changes_only_knowledge
#print axioms G2_decision_readable_in_grace
#print axioms G3_grace_ends
#print axioms RemoteMcp.Transport.A1_no_cert_for_the_adversary
#print axioms RemoteMcp.Transport.A2_link_hijack_is_dos
#print axioms RemoteMcp.Transport.A3_zone_owner_can
#print axioms RemoteMcp.Transport.A3_only_the_zone_owner
#print axioms RemoteMcp.Transport.A4_relay_without_caa
#print axioms RemoteMcp.Transport.A4_caa_refuses_port_challenges
#print axioms RemoteMcp.Transport.KA1_admitted_key_is_the_devices
#print axioms RemoteMcp.Transport.KA2_first_set_race
#print axioms RemoteMcp.Transport.KA3_service_role
#print axioms RemoteMcp.Transport.KA4_default_needs_the_owner
#print axioms RemoteMcp.Transport.KA4_first_set_race_admits_nobody
#print axioms RemoteMcp.Transport.KA5_owner_approves_the_wrong_key
-- carried over from v1 (surface / asker / switch: Proofs/Agent.lean)
#print axioms T3_surface_confinement
#print axioms T3_only_two_tools
#print axioms T4_principal_separation
#print axioms T4_principal_separation'
#print axioms T5_session_binding
#print axioms T5_session_alone_never_authorizes
#print axioms T6_asker_fixed_by_token
#print axioms T6_threads_injective_in_grant
#print axioms T6_orig_not_injective
#print axioms T6_orig_threads_collide
#print axioms T6_local_disjoint
#print axioms T12_default_off
#print axioms T12_off_serves_nothing
#print axioms T12_served_implies_on
-- carried over from v1 (approval bridge: Proofs/Consent.lean)
#print axioms RemoteMcp.Consent.T13_allow_only_on_approval
#print axioms RemoteMcp.Consent.T13_approved_needs_owner_allow
#print axioms RemoteMcp.Consent.T13_timeout_denies_and_late_answers_resolve_nothing
#print axioms RemoteMcp.Consent.T13_malformed_denied
#print axioms RemoteMcp.Consent.T14_binding_rule
#print axioms RemoteMcp.Consent.T14_no_resolution_outside_the_binding
#print axioms RemoteMcp.Consent.T14_delivery_within_binding
#print axioms RemoteMcp.Consent.T14_only_owner_client_answers
#print axioms RemoteMcp.Consent.T15_tier_coupling
#print axioms RemoteMcp.Consent.T15_gate_flags
#print axioms RemoteMcp.Consent.T16_at_most_one_session
#print axioms RemoteMcp.Consent.T16_fresh_inv
#print axioms RemoteMcp.Consent.T16_discover_does_not_spend
#print axioms RemoteMcp.Consent.T16_race_dispatches_twice
#print axioms RemoteMcp.Consent.T17_unadmitted_client_answers_nothing
#print axioms RemoteMcp.Consent.T17_unverified_peer_answers_nothing
#print axioms RemoteMcp.Consent.T17_unverified_peer_never_addressed
#print axioms RemoteMcp.Consent.T17_registry_ignores_them
#print axioms RemoteMcp.Consent.T17_unverified_requester_falls_to_nobody
#print axioms RemoteMcp.Consent.T17_device_bound_client_is_not_the_owner
#print axioms RemoteMcp.Consent.T17_unverified_requester_denied_at_once_and_never_shown
#print axioms RemoteMcp.Consent.T17_server_attached_session_is_nobody
#print axioms RemoteMcp.Consent.T17_default_owner_proved_the_pin
#print axioms RemoteMcp.Consent.T17_opted_out_takes_the_servers_word

-- Assistant endpoint (Proofs/Assistant.lean, 2026-10-02)
#print axioms RemoteMcp.Assistant.AK1_key_is_not_a_connector_token
#print axioms RemoteMcp.Assistant.AK1_connector_token_is_not_a_key
#print axioms RemoteMcp.Assistant.AK1_loopback_bearer_is_not_a_key
#print axioms RemoteMcp.Assistant.AK3_key_soundness
#print axioms RemoteMcp.Assistant.AK3_presented_the_minted_key
#print axioms RemoteMcp.Assistant.AK3_only_gated_creates_mint
#print axioms RemoteMcp.Assistant.AK3_revocation_immediate
#print axioms RemoteMcp.Assistant.AK4_threads_injective_in_key
#print axioms RemoteMcp.Assistant.AK4_not_a_connector_thread
#print axioms RemoteMcp.Assistant.AK4_local_disjoint
#print axioms RemoteMcp.Assistant.AK5_assistant_turn
#print axioms RemoteMcp.Assistant.AK6_asks_nobody
#print axioms RemoteMcp.Assistant.AK6_allows_only_its_surface
#print axioms RemoteMcp.Assistant.AK6_builtins_refused
#print axioms RemoteMcp.Assistant.AK6_allow_only_the_surface
#print axioms RemoteMcp.Assistant.AK7_surface
#print axioms RemoteMcp.Assistant.AK7b_only_memory_is_offered
#print axioms RemoteMcp.Assistant.AK8_starts_only_when_idle
#print axioms RemoteMcp.Assistant.AK8_nothing_lost
#print axioms RemoteMcp.Assistant.AK8_none_delivered_twice
#print axioms RemoteMcp.Assistant.AK8_withdrawn_never_delivered
#print axioms RemoteMcp.Assistant.AK8_mutation_withdraws
#print axioms RemoteMcp.Assistant.AK8_stop_withdraws
#print axioms RemoteMcp.Assistant.AK8_marked_stays_withdrawn
