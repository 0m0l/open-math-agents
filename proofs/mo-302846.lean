import OMAStatements.S_mo_302846
import Mathlib

/-!
The first two parts are a.e. congruence and translation invariance of the Lebesgue integral.
For the third, testing u = 0 forces f (0, 0) = 0. Take two smooth bumps with disjoint supports,
with integrals a, b > 0. Off the support of a bump, the bump and its derivative vanish, so the
integrand of the sum splits as the sum of the integrands. The representation would then give
(a + b)^2 = a^2 + b^2, which is false.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    have h' : (fun x => |u x|) =ᵐ[volume] fun x => |v x| := h.mono fun _ hx => congrArg abs hx
    simp only [OMA.S_mo_302846.functional]
    rw [integral_congr_ae h']
  · intro u z
    simp only [OMA.S_mo_302846.functional]
    rw [show (∫ x, |u (x - z)|) = ∫ x, |u x| from
      integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hf, hrep⟩
    have h00 : f (0, 0) = 0 := by
      have h0 := hrep (fun _ => 0) contDiff_const HasCompactSupport.zero
      have e1 : OMA.S_mo_302846.functional (fun _ : ℝ => (0:ℝ)) = 0 := by
        simp [OMA.S_mo_302846.functional]
      have e2 : (∫⁻ x, f ((fun _ : ℝ => (0:ℝ)) x, deriv (fun _ : ℝ => (0:ℝ)) x)) =
          ∫⁻ _ : ℝ, f (0, 0) := by
        simp only [deriv_const']
      rw [e1, e2, lintegral_const, Real.volume_univ] at h0
      exact (mul_eq_zero.1 h0.symm).resolve_right ENNReal.top_ne_zero
    let φ₀ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    let φ₁ : ContDiffBump (10:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    have hdisj : ∀ x : ℝ, x ∉ tsupport φ₀ ∨ x ∉ tsupport φ₁ := by
      intro x
      rw [φ₀.tsupport_eq, φ₁.tsupport_eq, Metric.mem_closedBall, Metric.mem_closedBall,
        Real.dist_eq, Real.dist_eq]
      by_cases hx : x ≤ 5
      · right
        intro h
        have h1 := neg_abs_le (x - 10)
        have h2 : φ₁.rOut = 2 := rfl
        linarith
      · left
        intro h
        have h1 := le_abs_self (x - 0)
        have h2 : φ₀.rOut = 2 := rfl
        linarith
    have hc0 : ContDiff ℝ (↑(⊤ : ℕ∞)) φ₀ := φ₀.contDiff
    have hc1 : ContDiff ℝ (↑(⊤ : ℕ∞)) φ₁ := φ₁.contDiff
    have hd0 : Differentiable ℝ φ₀ := hc0.differentiable (by simp)
    have hd1 : Differentiable ℝ φ₁ := hc1.differentiable (by simp)
    have hpt : ∀ x, f ((⇑φ₀ + ⇑φ₁) x, deriv (⇑φ₀ + ⇑φ₁) x) =
        f (φ₀ x, deriv φ₀ x) + f (φ₁ x, deriv φ₁ x) := by
      intro x
      rw [Pi.add_apply, deriv_add (hd0 x) (hd1 x)]
      rcases hdisj x with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h, zero_add, zero_add,
          h00, zero_add]
      · rw [image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h, add_zero, add_zero,
          h00, add_zero]
    have hm0 : Measurable fun x => f (φ₀ x, deriv φ₀ x) :=
      hf.comp (φ₀.continuous.measurable.prodMk (measurable_deriv _))
    have hA := hrep φ₀ hc0 φ₀.hasCompactSupport
    have hB := hrep φ₁ hc1 φ₁.hasCompactSupport
    have hC := hrep (⇑φ₀ + ⇑φ₁) (hc0.add hc1) (φ₀.hasCompactSupport.add φ₁.hasCompactSupport)
    rw [lintegral_congr hpt, lintegral_add_left hm0, ← hA, ← hB] at hC
    have ha : ∫ x, |φ₀ x| = ∫ x, φ₀ x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (φ₀.nonneg' x))
    have hb : ∫ x, |φ₁ x| = ∫ x, φ₁ x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (φ₁.nonneg' x))
    have hab : ∫ x, |(⇑φ₀ + ⇑φ₁) x| = (∫ x, φ₀ x) + ∫ x, φ₁ x := by
      rw [← integral_add φ₀.integrable φ₁.integrable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        abs_of_nonneg (add_nonneg (φ₀.nonneg' x) (φ₁.nonneg' x)))
    have pa : 0 < ∫ x, φ₀ x := φ₀.integral_pos
    have pb : 0 < ∫ x, φ₁ x := φ₁.integral_pos
    unfold OMA.S_mo_302846.functional at hC
    rw [hab, ha, hb, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hC
    nlinarith [mul_pos pa pb]
