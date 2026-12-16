import OMAStatements.S_mo_371247

open MeasureTheory
open OMA.S_mo_371247

namespace OMA.P_mo_371247

lemma kernel_zero (γ : Kernel) (h : ∀ y x, x ∈ fiber y → (γ x y).2 = 0)
    (u : ℝ → ℝ) (y : ℝ) : applyKernel γ u y = 0 := by
  have hmeas : MeasurableSet (fiber y) := measurableSet_Ioo
  unfold applyKernel
  calc
    (∫ x in fiber y, -(γ x y).2 * u x) = ∫ _ in fiber y, (0 : ℝ) := by
      apply setIntegral_congr_fun hmeas
      intro x hx
      simp only [h y x hx, neg_zero, zero_mul]
    _ = 0 := integral_zero _ _

lemma sin_eigenform (x : ℝ) : laplace (deriv Real.sin) x = 1 * deriv Real.sin x := by
  rw [laplace, Real.deriv_sin, Real.deriv_cos']
  change -deriv (-Real.sin) x = 1 * Real.cos x
  rw [deriv.neg, Real.deriv_sin, neg_neg, one_mul]

end OMA.P_mo_371247

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371247.main) := by
  rintro ⟨γ, hbidegree, haction⟩
  have h := haction Real.sin 1 Real.contDiff_sin Real.sin_periodic zero_lt_one
    OMA.P_mo_371247.sin_eigenform 0
  rw [OMA.P_mo_371247.kernel_zero γ hbidegree, Real.deriv_sin, Real.cos_zero,
    inv_one, one_mul] at h
  exact zero_ne_one h
