import Mathlib

/-!
Source: https://mathoverflow.net/questions/356680
Credit: @Kay0k1

Product foliation for a manifold factor F times a one-manifold B given by open real charts. Construct open saturated neighborhoods homeomorphic to F times an open real interval, with horizontal slices exactly the fibers. No assertion about arbitrary Euler-zero manifolds.
-/

namespace OMA.S_mo_356680

theorem main :
  ∀ (F B : Type) [TopologicalSpace F] [TopologicalSpace B]
    (U : Set B) (a b : ℝ) (e : U ≃ₜ Set.Ioo a b), IsOpen U →
    IsOpen {q : F × B | q.2 ∈ U} ∧
    ∃ h : {q : F × B | q.2 ∈ U} ≃ₜ F × Set.Ioo a b,
      (∀ q, (h q).1 = q.val.1) ∧ ∀ q r, (h q).2 = (h r).2 ↔ q.val.2 = r.val.2 := by
  sorry

end OMA.S_mo_356680
