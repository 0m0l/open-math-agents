import OMAStatements.S_arxiv_2403_03158
import Mathlib

namespace OMA.P_arxiv_2403_03158

open Set intervalIntegral

/-- The antiderivative-type function. -/
noncomputable def G (α r : ℝ) : ℝ :=
  (α * r ^ (α - 1)) ^ 2 - (1 - r ^ α) * (α * (α - 1) * r ^ (α - 2))

/-- The integrand. -/
noncomputable def g (α r : ℝ) : ℝ :=
  3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
    (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))

lemma hasDerivAt_rpow' (p x : ℝ) (hx : x ≠ 0) (q : ℝ) (hq : q = p - 1) :
    HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ q) x := by
  have h := (hasDerivAt_id x).rpow_const (p := p) (Or.inl hx)
  subst hq
  simpa using h

lemma hasDerivAt_G (α x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun r => G α r * (2 - r) ^ 2)
      (g α x * (2 - x) ^ 2 - 2 * G α x * (2 - x)) x := by
  have h1 := hasDerivAt_rpow' (α - 1) x hx (α - 2) (by ring)
  have h2 := hasDerivAt_rpow' (α - 2) x hx (α - 3) (by ring)
  have h0 := hasDerivAt_rpow' α x hx (α - 1) rfl
  have hG : HasDerivAt (fun r => G α r)
      ((2 * (α * x ^ (α - 1))) * (α * ((α - 1) * x ^ (α - 2))) -
        ((-(α * x ^ (α - 1))) * (α * (α - 1) * x ^ (α - 2)) +
          (1 - x ^ α) * (α * (α - 1) * ((α - 2) * x ^ (α - 3))))) x := by
    have := ((h1.const_mul α).pow 2).sub ((h0.const_sub 1).mul (h2.const_mul (α * (α - 1))))
    exact this.congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun r : ℝ => (2 - r) ^ 2) (2 * (2 - x) * (-1)) x := by
    have := ((hasDerivAt_id x).const_sub 2).pow 2
    exact this.congr_deriv (by norm_num)
  exact (hG.mul h3).congr_deriv (by unfold g; ring)

lemma contOn_G (α : ℝ) : ContinuousOn (fun r => G α r) (uIcc 1 2) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rw [uIcc_of_le (by norm_num)] at hx
    linarith [hx.1]
  apply ContinuousAt.continuousWithinAt
  unfold G
  fun_prop (disch := exact Or.inl hx0)

lemma contOn_g (α : ℝ) : ContinuousOn (fun r => g α r) (uIcc 1 2) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rw [uIcc_of_le (by norm_num)] at hx
    linarith [hx.1]
  apply ContinuousAt.continuousWithinAt
  unfold g
  fun_prop (disch := exact Or.inl hx0)

lemma G_pos (α r : ℝ) (h0 : 0 < α) (hr1 : 1 < r) (hr2 : r < 2) : 0 < G α r := by
  have hr : 0 < r := by linarith
  set a := r ^ α with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hr1.le h0.le
  have e1 : r ^ (α - 1) = a / r := by rw [Real.rpow_sub hr, Real.rpow_one]
  have e2 : r ^ (α - 2) = a / r ^ 2 := by
    rw [Real.rpow_sub hr]
    norm_cast
  have hG : G α r = α * a / r ^ 2 * (α * a + (α - 1) * (a - 1)) := by
    unfold G
    rw [e1, e2]
    field_simp
    ring
  rw [hG]
  have hpos : 0 < α * a / r ^ 2 := by positivity
  apply mul_pos hpos
  rcases le_or_gt 1 α with h | h
  · nlinarith
  · have hb : a ≤ 1 + α * (r - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) h0.le h.le
      simpa [ha] using this
    nlinarith

theorem solution_main : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α h0 h2
  have hint1 : IntervalIntegrable (fun r => g α r * (2 - r) ^ 2) MeasureTheory.volume 1 2 :=
    ((contOn_g α).mul (by fun_prop)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun r => 2 * G α r * (2 - r)) MeasureTheory.volume 1 2 :=
    (((contOn_G α).const_smul (2 : ℝ)).mul (by fun_prop)).intervalIntegrable
  have hFTC := integral_eq_sub_of_hasDerivAt (f := fun r => G α r * (2 - r) ^ 2)
    (fun x hx => hasDerivAt_G α x (by
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1])) (hint1.sub hint2)
  rw [integral_sub hint1 hint2] at hFTC
  have hG1 : G α 1 = α ^ 2 := by unfold G; simp
  simp only [hG1] at hFTC
  have hpos : 0 < ∫ r in (1 : ℝ)..2, 2 * G α r * (2 - r) := by
    apply intervalIntegral_pos_of_pos_on hint2 _ (by norm_num)
    intro x hx
    have := G_pos α x h0 hx.1 hx.2
    have : 0 < 2 - x := by linarith [hx.2]
    positivity
  have : (∫ r in (1 : ℝ)..2,
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) =
      ∫ r in (1 : ℝ)..2, g α r * (2 - r) ^ 2 := rfl
  rw [this]
  norm_num at hFTC
  linarith

end OMA.P_arxiv_2403_03158

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main :=
  OMA.P_arxiv_2403_03158.solution_main
