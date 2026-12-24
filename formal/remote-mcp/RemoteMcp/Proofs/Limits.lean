/-
  Limits.lean — the admission limits on `/oauth/authorize`: at most
  `MAX_PENDING` requests waiting for the owner, at most `DEVICE_PROMPTS` new
  consent prompts per rolling `PROMPT_WINDOW` on the device and at most
  `CLIENT_PROMPTS` per `client_id`.

  Every theorem V1–V10 is stated for ANY `Params`, so it holds with the
  limits on (`limits := true`, the deployment) and off. The theorems here say
  what the limits themselves can do: refuse, and nothing else (the same shape
  as V9 for the entitlement answer).
-/
import RemoteMcp.Proofs.DeviceAS

namespace RemoteMcp.Dev

open RemoteMcp

/-- **B1a.** Every `/oauth/authorize` that does not render a consent page —
    every refusal, the over-limit one included — leaves the device's state
    exactly as it was: no pending request, no prompt, no counter moved. -/
theorem B1_authorize_refusal_inert (P : Params) (s : State) (p : Party) (a : AuthzReq) (e : Bool)
    (h : ∀ id, (step P s (.http p (.authorize a e))).2 ≠ .consentPage id) :
    (step P s (.http p (.authorize a e))).1 = s := by
  revert h
  simp only [step, stepHttp, authorize]
  repeat' split
  all_goals first
    | (intro _; rfl)
    | (intro h; exact absurd rfl (h _))

/-- **B1b.** Over a limit, an authorize raises no prompt and changes nothing:
    whatever else it fails first, it does not render a consent page, and the
    state is untouched. When everything else passes it answers
    `temporarily_unavailable` (state echoed by the redirect). -/
theorem B1_over_limit_changes_nothing (P : Params) (s : State) (p : Party) (a : AuthzReq) (e : Bool)
    (cid : Nat) (hl : P.limits = true) (hc : a.client = some cid) (ho : overLimit s cid = true) :
    (step P s (.http p (.authorize a e))).1 = s ∧
    (∀ id, (step P s (.http p (.authorize a e))).2 ≠ .consentPage id) := by
  have hnp : ∀ id, (step P s (.http p (.authorize a e))).2 ≠ .consentPage id := by
    simp only [step, stepHttp, authorize, hc]
    repeat' split
    all_goals simp_all
  exact ⟨B1_authorize_refusal_inert P s p a e hnp, hnp⟩

/-- **B1c.** A new prompt is raised only when every limit has room: the
    owner is asked at most `MAX_PENDING` things at once, at most
    `DEVICE_PROMPTS` new prompts per window, and a single client at most
    `CLIENT_PROMPTS`. -/
theorem B1_prompt_only_within_limits (P : Params) (s : State) (p : Party) (a : AuthzReq) (e : Bool)
    (id : Nat) (hl : P.limits = true) (h : (step P s (.http p (.authorize a e))).2 = .consentPage id) :
    ∃ cid, a.client = some cid ∧ waitingCount s < MAX_PENDING ∧
      promptsInWindow s none < DEVICE_PROMPTS ∧ promptsInWindow s (some cid) < CLIENT_PROMPTS := by
  revert h
  simp only [step, stepHttp, authorize]
  repeat' split
  all_goals (intro h; (try simp at h))
  rename_i hov
  refine ⟨_, ‹a.client = some _›, ?_⟩
  simp only [hl, overLimit, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hov
  omega

/-- **B2 (step).** Turning the limits on changes a step only by turning it
    into a no-op `temporarily_unavailable` refusal. -/
theorem B2_limits_only_refuse (P : Params) (s : State) (act : Act) :
    step { P with limits := true } s act = step { P with limits := false } s act ∨
    ((step { P with limits := true } s act).1 = s ∧
      (step { P with limits := true } s act).2 = .redirectError "temporarily_unavailable" none) := by
  cases act with
  | http p hh =>
    cases hh with
    | authorize a e =>
      simp only [step, stepHttp, authorize, Params.resource]
      repeat' split
      all_goals simp_all
    | _ => left; rfl
  | _ => left; rfl

/-- The requests the limited device admitted (drop the refused ones). -/
def admitted (P : Params) : State → List Act → List Act
  | _, [] => []
  | s, a :: as =>
    if step { P with limits := true } s a = step { P with limits := false } s a then
      a :: admitted P (step { P with limits := true } s a).1 as
    else admitted P (step { P with limits := true } s a).1 as

/-- **B3 (trace).** A device WITH the limits reaches exactly the state a
    device WITHOUT them reaches on the subsequence of requests the limits let
    through. So every grant, code and live token of a limited device is one
    the unlimited model also produces — the limits never add anything, and
    V1–V10 (proved for every `Params`) transfer either way. -/
theorem B3_limits_monotone (P : Params) (s : State) (acts : List Act) :
    run { P with limits := true } s acts = run { P with limits := false } s (admitted P s acts) ∧
    (admitted P s acts).Sublist acts := by
  induction acts generalizing s with
  | nil => exact ⟨rfl, List.Sublist.slnil⟩
  | cons a as ih =>
    obtain ⟨ih1, ih2⟩ := ih (step { P with limits := true } s a).1
    by_cases heq : step { P with limits := true } s a = step { P with limits := false } s a
    · rw [admitted, if_pos heq]
      simp only [run]
      refine ⟨?_, List.Sublist.cons₂ _ ih2⟩
      rw [← heq]; exact ih1
    · rw [admitted, if_neg heq]
      rcases B2_limits_only_refuse P s a with h | ⟨hs, -⟩
      · exact absurd h heq
      · simp only [run]
        rw [hs] at ih1 ih2 ⊢
        exact ⟨ih1, List.Sublist.cons _ ih2⟩

end RemoteMcp.Dev
