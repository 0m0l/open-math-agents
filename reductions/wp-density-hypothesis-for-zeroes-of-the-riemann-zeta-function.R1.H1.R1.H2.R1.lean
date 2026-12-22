import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1

/-!
# A vertical mean criterion in the strip (3/4, 25/32]

Multiply zeta by the truncated inverse series of length floor T. On the
vertical line at σ, log ((1 + ‖F‖²)/2) majorizes log ‖F‖ off its zeros
and stays continuous even at zeros. The first input is a rectangle
estimate with this regularized boundary term. The other inputs concern
only the signed mean and the mean square of F - 1 on one vertical line.

Move the line left by δ/4. Each zero in the target rectangle then
contributes at least δ/4 per unit of multiplicity. This shift costs
δ/2 in the exponent, leaving δ/2 for the two mean estimates.
-/

namespace OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1

open MeasureTheory
open OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1

private noncomputable def productOnLine (σ T t : ℝ) : ℂ :=
  let s := (σ : ℂ) + (t : ℂ) * Complex.I
  riemannZeta s * ∑ n ∈ Finset.range ⌊T⌋₊,
    (ArithmeticFunction.moebius (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s)

private lemma line_continuous (σ T : ℝ) :
    ContinuousOn (productOnLine σ T) (Set.Icc 1 T) := by
  let s : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : Continuous s := by unfold s; fun_prop
  have hz : ContinuousOn (fun t => riemannZeta (s t)) (Set.Icc 1 T) := by
    intro t ht
    have hn : s t ≠ 1 := by
      intro he
      have h := congrArg Complex.im he
      simp [s] at h
      linarith [ht.1]
    exact ((differentiableAt_riemannZeta hn).continuousAt.comp hs.continuousAt).continuousWithinAt
  apply hz.mul
  apply Continuous.continuousOn
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (hs.neg.const_cpow (.inl (by
    exact_mod_cast (show n + 1 ≠ 0 by omega))))

private lemma log_majorant (z : ℂ) :
    Real.log ((1 + ‖z‖ ^ 2) / 2) ≤ (z - 1).re + (1 / 2 : ℝ) * ‖z - 1‖ ^ 2 := by
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + ‖z‖ ^ 2) / 2)).trans
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  exact le_of_eq (by ring)

private lemma integral_bound (σ T : ℝ) :
    (∫ t in Set.Icc 1 T, Real.log ((1 + ‖productOnLine σ T t‖ ^ 2) / 2)) ≤
      (∫ t in Set.Icc 1 T, (productOnLine σ T t - 1).re) +
      (1 / 2 : ℝ) * ∫ t in Set.Icc 1 T, ‖productOnLine σ T t - 1‖ ^ 2 := by
  have hf := line_continuous σ T
  have he : ContinuousOn (fun t => productOnLine σ T t - 1) (Set.Icc 1 T) :=
    hf.sub continuousOn_const
  have hr : IntegrableOn (fun t => (productOnLine σ T t - 1).re) (Set.Icc 1 T) :=
    (Complex.continuous_re.comp_continuousOn he).integrableOn_Icc
  have hi : IntegrableOn (fun t => ‖productOnLine σ T t - 1‖ ^ 2) (Set.Icc 1 T) :=
    (he.norm.pow 2).integrableOn_Icc
  have hl : ContinuousOn (fun t => Real.log ((1 + ‖productOnLine σ T t‖ ^ 2) / 2))
      (Set.Icc 1 T) :=
    ((continuousOn_const.add (hf.norm.pow 2)).div_const 2).log (fun t _ => by
      change (1 + ‖productOnLine σ T t‖ ^ 2) / 2 ≠ 0
      positivity)
  rw [← integral_const_mul, ← integral_add hr (hi.const_mul (1 / 2 : ℝ))]
  exact integral_mono hl.integrableOn_Icc (hr.add (hi.const_mul _)) (fun t => log_majorant _)

/-- Weighted rectangle estimate with logarithmic boundary loss. -/
def H1 : Prop :=
  ∀ σ : ℝ, 5 / 8 < σ → σ < 25 / 32 → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 2 ≤ T →
    let F : ℝ → ℂ := fun t =>
      let s := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s * ∑ n ∈ Finset.range ⌊T⌋₊,
        (ArithmeticFunction.moebius (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s)
    ∀ S : Finset ℂ,
      (∀ z ∈ S, σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0) →
      2 * Real.pi * (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (z.re - σ)) ≤
        A * Real.log T +
          ∫ t in Set.Icc 1 T, Real.log ((1 + ‖F t‖ ^ 2) / 2)

/-- Cancellation in the real part of the error, without absolute values inside the integral. -/
def H2 : Prop :=
  ∀ σ η : ℝ, 5 / 8 < σ → σ < 25 / 32 → 0 < η → ∃ B : ℝ, 0 < B ∧
    ∀ T : ℝ, 2 ≤ T →
    let F : ℝ → ℂ := fun t =>
      let s := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s * ∑ n ∈ Finset.range ⌊T⌋₊,
        (ArithmeticFunction.moebius (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s)
    (∫ t in Set.Icc 1 T, (F t - 1).re) ≤ B * T ^ (2 * (1 - σ) + η)

/-- The mean square estimate for the truncated inverse series times zeta. -/
def H3 : Prop :=
  ∀ σ η : ℝ, 5 / 8 < σ → σ < 25 / 32 → 0 < η → ∃ D : ℝ, 0 < D ∧
    ∀ T : ℝ, 2 ≤ T →
    let F : ℝ → ℂ := fun t =>
      let s := (σ : ℂ) + (t : ℂ) * Complex.I
      riemannZeta s * ∑ n ∈ Finset.range ⌊T⌋₊,
        (ArithmeticFunction.moebius (n + 1) : ℂ) * ((n : ℂ) + 1) ^ (-s)
    (∫ t in Set.Icc 1 T, ‖F t - 1‖ ^ 2) ≤ D * T ^ (2 * (1 - σ) + η)

lemma weighted_bound (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (σ η : ℝ) (hs : 5 / 8 < σ) (hu : σ < 25 / 32) (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T → ∀ S : Finset ℂ,
      (∀ z ∈ S, σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * (z.re - σ)) ≤
        K * T ^ (2 * (1 - σ) + η) := by
  obtain ⟨A, ha, hA⟩ := h₁ σ hs hu
  obtain ⟨B, hb, hB⟩ := h₂ σ η hs hu he
  obtain ⟨D, hd, hD⟩ := h₃ σ η hs hu he
  let α := 2 * (1 - σ) + η
  have hα : 0 < α := by unfold α; linarith
  refine ⟨(A / α + B + D / 2) / (2 * Real.pi), by positivity, ?_⟩
  intro T hT S hS
  have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ T) hα
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm _ (2 * Real.pi)]
  apply (hA T hT S hS).trans
  calc
    _ ≤ A * (T ^ α / α) + (B * T ^ α + 1 / 2 * (D * T ^ α)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hlog ha.le)
      exact (integral_bound σ T).trans (add_le_add (hB T hT)
        (mul_le_mul_of_nonneg_left (hD T hT) (by norm_num)))
    _ = (A / α + B + D / 2) * T ^ α := by ring

theorem main : H1 → H2 → H3 → OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ q δ hq hq' hd hd'
  have hq₀ : (3 : ℝ) / 4 < q := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hq
  have hq₁ : (q : ℝ) ≤ 25 / 32 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hq'
  have hd₀ : 0 < (δ : ℝ) := by exact_mod_cast hd
  have hd₁ : (δ : ℝ) ≤ 2 * q - 1 := by exact_mod_cast hd'
  let σ := (q : ℝ) - δ / 4
  have hs : 5 / 8 < σ := by unfold σ; linarith
  have hu : σ < 25 / 32 := by unfold σ; linarith
  have hgap : 0 < (q : ℝ) - σ := by unfold σ; linarith
  obtain ⟨K, hK, hbound⟩ := weighted_bound h₁ h₂ h₃ σ (δ / 2) hs hu (by positivity)
  refine ⟨K / ((q : ℝ) - σ), div_pos hK hgap, ?_⟩
  intro T hT
  let S := {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  have hf := dh_finite_zero_support (σ := (q : ℝ)) (T := T) (S := S) Set.Subset.rfl
  have hS : ∀ z ∈ hf.toFinset, σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T ∧
      riemannZeta z = 0 := by
    intro z hz
    obtain ⟨⟨hzq, hz₁, hz₂, hz₃⟩, hn⟩ := hf.mem_toFinset.mp hz
    refine ⟨le_trans (sub_pos.mp hgap).le hzq, hz₁, hz₂, hz₃, ?_⟩
    by_contra h
    exact hn (analyticOrderNatAt_eq_zero_of_ne_zero h)
  have hexp : 2 * (1 - σ) + (δ : ℝ) / 2 = 2 * (1 - (q : ℝ)) + δ := by
    unfold σ
    ring
  rw [finsum_mem_eq_sum _ hf, Nat.cast_sum, div_mul_eq_mul_div, le_div_iff₀ hgap,
    Finset.sum_mul, ← hexp]
  apply le_trans _ (hbound T hT hf.toFinset hS)
  apply Finset.sum_le_sum
  intro z hz
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hf.mem_toFinset.mp hz).1.1 (le_refl σ))
    (by positivity)

end OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H2_R1
