import OMAStatements.S_mo_233402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233402.main := by
  intro f hf
  have h : ∀ x, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f x) x := fun x =>
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine ⟨fun x => ![∫ s in (0:ℝ)..x, f s, -∫ s in (0:ℝ)..x, f s, 0], fun x => by simp, fun x => ?_⟩
  refine ⟨by simpa using h x, by simpa using (h x).fun_neg, by simpa using hasDerivAt_const x (0:ℝ)⟩
