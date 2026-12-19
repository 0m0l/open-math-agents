import OMAStatements.S_mo_157293
import Mathlib

open MeasureTheory OMA.S_mo_157293 in
theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq hq0 hqm
    have hinv : ∀ x, q x * q (-x) = 1 := fun x => by rw [← hqm, add_neg_cancel, hq0]
    have hne : ∀ x, q x ≠ 0 := fun x h => by
      have := hinv x; rw [h, zero_mul] at this; exact zero_ne_one this
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := fun f hf hfs =>
      (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport (hfs.mul_right)
    refine ⟨hne, hint, fun f g hf hfs hg hgs a b => ?_, fun hn f => ?_⟩
    · unfold laplace
      have e : (fun x => (a * f x + b * g x) * q (-x)) =
          fun x => a * (f x * q (-x)) + b * (g x * q (-x)) := by
        funext x; ring
      rw [e, integral_add ((hint f hf hfs).const_mul a) ((hint g hg hgs).const_mul b),
        integral_const_mul, integral_const_mul]
    · unfold laplace
      congr 1
      funext x
      congr 1
      have h1 := hinv x
      have h2 : q x * star (q x) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn x]; simp
      have : q (-x) = star (q x) := by
        have := hne x
        calc q (-x) = (q x)⁻¹ * (q x * q (-x)) := by field_simp
          _ = (q x)⁻¹ * (q x * star (q x)) := by rw [h1, h2]
          _ = star (q x) := by field_simp
      exact this
  · intro n z
    refine ⟨by unfold weight; fun_prop, by simp [weight], fun x y => ?_, fun f => ?_⟩
    · simp only [weight, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
        Complex.exp_add]
    · unfold laplace weight
      congr 1
      funext x
      congr 2
      simp [Finset.sum_neg_distrib]
  · intro s f
    unfold laplace
    congr 1
    funext x
    congr 2
    push_cast
    ring
