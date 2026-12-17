import OMAStatements.S_mo_251895
import Mathlib

/-!
# Proof of OMA.S_mo_251895.main

The distinct constant functions `u₁ = 0` and `u₂ = 1` on `ℝ` have zero derivative
everywhere, so their weak gradient integrals against every test function `v : ℝ → ℝ`
over `Set.Ioo (0 : ℝ) 1` vanish identically.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrFun h 0)
  · intro x
    simp
  · intro v
    simp
