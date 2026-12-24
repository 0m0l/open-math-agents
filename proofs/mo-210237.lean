import OMAStatements.S_mo_210237

-- Problem: Type theory: can multiple elimination rules be defined, in principle?
-- Upstream: formal-conjectures statements/mo-210237.lean:0 (declaration OMA.S_mo_210237.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_210237 in
theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  refine ⟨fun α z step => ?_, fun α z step n => ?_⟩
  · have key : ∀ n, (stepPair step)^[n] (0, z) = (n, Nat.rec (motive := fun _ => α) z step n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    refine ⟨rfl, fun n => by rw [key], fun n => by rw [key, key], fun n => by rw [key]⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
