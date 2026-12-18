import OMAStatements.S_mo_328754
import Mathlib

/-!
`tensor a b` sends `v` to `⟪b, v⟫ a`. Hence `(a ⊗ a) ∘ (a ⊗ b)` sends `v` to
`⟪a, ⟪b, v⟫ a⟫ a = ⟪b, v⟫ ‖a‖² a = ⟪b, v⟫ a`, because `‖a‖ = 1`. The two integrands are thus the
same function, so the integrals agree and the differences vanish.
-/

open OMA.S_mo_328754 in
theorem OMA.solution : type_of% @OMA.S_mo_328754.main := by
  intro N μ a b ha _
  have key : ∀ x, (tensor (a x) (a x)).comp (tensor (a x) (b x)) = tensor (a x) (b x) := by
    intro x
    refine ContinuousLinearMap.ext fun v => ?_
    show inner ℝ (a x) (inner ℝ (b x) v • a x) • a x = inner ℝ (b x) v • a x
    rw [inner_smul_right, real_inner_self_eq_norm_sq, ha x, one_pow, mul_one]
  have hfun : (fun x => (tensor (a x) (a x)).comp (tensor (a x) (b x))) =
      fun x => tensor (a x) (b x) := funext key
  refine ⟨fun x => ⟨key x, ?_⟩, fun s => ?_⟩
  · rw [key x, sub_self, norm_zero]
  · rw [hfun]
    exact ⟨rfl, by rw [sub_self, norm_zero]⟩
