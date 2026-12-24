import OMAStatements.S_mo_157293
import Mathlib
open MeasureTheory OMA.S_mo_157293

theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hm
    have hn : ∀ x, q x ≠ 0 := by
      intro x hx
      have h := hm x (-x)
      simp [hx, h0] at h
    have hi : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := by
      intro f hf hs
      exact (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport
        hs.mul_right
    refine ⟨hn, hi, ?_, ?_⟩
    · intro f g hf hfs hg hgs a b
      unfold laplace
      simp_rw [add_mul, mul_assoc]
      rw [integral_add ((hi f hf hfs).const_mul a) ((hi g hg hgs).const_mul b),
        integral_const_mul, integral_const_mul]
    · intro hu f
      have he : ∀ x, q (-x) = star (q x) := by
        intro x
        have h := hm x (-x)
        have hc : q x * star (q x) = 1 := by
          change q x * (starRingEnd ℂ) (q x) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu x]
          norm_num
        apply mul_left_cancel₀ (hn x)
        simpa [← h, h0] using hc.symm
      unfold laplace
      simp_rw [he]
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weight
      fun_prop
    · simp [weight]
    · intro x y
      simp [weight, mul_add, Finset.sum_add_distrib, Complex.exp_add]
    · intro f
      simp [laplace, weight, Finset.sum_neg_distrib]
  · intro s f
    simp [laplace]
