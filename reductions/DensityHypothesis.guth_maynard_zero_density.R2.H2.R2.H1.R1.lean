import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Type I / residual split of Ingham's dyadic-band zero-density estimate.

Decomposes `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2.H1`
(`17/30 < q ≤ 7/10`, exponent `3(1-q)/(2-q) + δ`) into:
1. `H1`: the Ingham Type I bound for zeros at which some admissible dyadic smoothed
   truncated Moebius detector polynomial is large (`≥ 1/(3 log 2^k)`).
2. `H2`: the residual bound, exponent `2 - 2q + δ`, for zeros at which every such
   detector polynomial is small.

Each band is the disjoint union of its Type I and residual zeros. Since
`2 - 2q ≤ 3(1-q)/(2-q)` for `q ≥ 1/2`, the two bounds add to the target.
The hypotheses are stated for `1/2 < q ≤ 7/10`, matching the Ingham route
`R1.H1.R1.H2` / `R1.H1.R1.H3` of the same root.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1

open DensityHypothesis

private theorem band_zeroCount_split (σ T : ℝ) (hT : 0 < T) :
    Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} =
      Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
          ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
            1 / (3 * Real.log T) ≤
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-z)‖} +
      Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
          ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)} := by
  let P : ℂ → Prop := fun z =>
    ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
      1 / (3 * Real.log T) ≤
        ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
          ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
            (ArithmeticFunction.moebius d : ℂ)) *
            (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
          (n : ℂ) ^ (-z)‖
  let Q : ℂ → Prop := fun z =>
    ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
      (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
      ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
        ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
          (ArithmeticFunction.moebius d : ℂ)) *
          (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
        (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ P z}
  let B := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧ Q z}
  have hFinC : (C ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
    refine (zetaZeroSet_finite σ (2 * T)).subset fun z hz => ?_
    have hzero : riemannZeta z = 0 := by
      by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hz.1.1, hz.1.2.1, hT.trans hz.1.2.2.1, hz.1.2.2.2, hzero⟩
  have hAC : A ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hBC : B ⊆ C := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hPz : P z
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hPz⟩
      · refine Or.inr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
        intro j hj1 hj2
        exact lt_of_not_ge (fun hge => hPz ⟨j, hj1, hj2, hge⟩)
    · rintro (hz | hz)
      · exact hAC hz
      · exact hBC hz
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb => by
    rcases ha.2.2.2.2 with ⟨j, hj1, hj2, hjGe⟩
    exact (not_lt_of_ge hjGe) (hb.2.2.2.2 j hj1 hj2)
  change Complex.zeroCountOn riemannZeta C =
    Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [hC, finsum_mem_union' hAB
    (hFinC.subset (Set.inter_subset_inter_left _ hAC))
    (hFinC.subset (Set.inter_subset_inter_left _ hBC))]

/-- Ingham-regime Type I zero-density bound on dyadic height bands for `1/2 < q ≤ 7/10`. -/
def H1 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
          ∃ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
            (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 ∧
            1 / (3 * Real.log ((2 : ℝ) ^ k)) ≤
              ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
                ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                  (ArithmeticFunction.moebius d : ℂ)) *
                  (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
                (n : ℂ) ^ (-z)‖} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ)

/-- Residual non-Type-I zero-density bound on dyadic height bands for `1/2 < q ≤ 7/10`,
with the fourth-moment exponent `2 - 2q + δ`. -/
def H2 : Prop :=
  ∀ q : ℚ, 1 / 2 < q → q ≤ 7 / 10 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1) ∧
          ∀ j : ℕ, ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
            (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * (Real.log ((2 : ℝ) ^ k)) ^ 2 →
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log ((2 : ℝ) ^ k))} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 - 2 * (q : ℝ) + δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2.H1 := by
  classical
  intro hTypeI hResidual q hqLo17 hqHi δ hδ
  have hqLo : (1 / 2 : ℚ) < q := lt_trans (by norm_num) hqLo17
  obtain ⟨C₁, hC₁, K₁, hB₁⟩ := hTypeI q hqLo hqHi δ hδ
  obtain ⟨C₂, hC₂, K₂, hB₂⟩ := hResidual q hqLo hqHi δ hδ
  have hqLoR : (1 / 2 : ℝ) < (q : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hqLo
  have hqHiR : (q : ℝ) ≤ 7 / 10 := by simpa using (Rat.cast_le (K := ℝ)).mpr hqHi
  have hqDen : 0 < 2 - (q : ℝ) := by linarith
  have hExpR : 2 - 2 * (q : ℝ) + δ ≤ 3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ := by
    have hcore : 2 - 2 * (q : ℝ) ≤ 3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) := by
      rw [le_div_iff₀ hqDen]
      have hsub : 0 ≤ (2 * (q : ℝ) - 1) * (1 - (q : ℝ)) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max K₁ K₂, ?_⟩
  intro k hk
  let T : ℝ := (2 : ℝ) ^ k
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTone : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hTwoSucc : (2 : ℝ) ^ (k + 1) = 2 * T := by dsimp [T]; rw [pow_succ]; ring
  rw [hTwoSucc, band_zeroCount_split (q : ℝ) T hTpos, Nat.cast_add]
  have h1 : (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
        ∃ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j ∧
          (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 ∧
          1 / (3 * Real.log T) ≤
            ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
              ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
                (ArithmeticFunction.moebius d : ℂ)) *
                (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
              (n : ℂ) ^ (-z)‖} : ℝ) ≤
      C₁ * T ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ) := by
    simpa [T, hTwoSucc] using hB₁ k ((le_max_left _ _).trans hk)
  have h2 : (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
        ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
          (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
          ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
            ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
              (ArithmeticFunction.moebius d : ℂ)) *
              (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
            (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)} : ℝ) ≤
      C₂ * T ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ) := by
    have hRaw : (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T ∧
        ∀ j : ℕ, T ^ (1 / 100 : ℝ) ≤ (2 : ℝ) ^ j →
          (2 : ℝ) ^ j ≤ T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2 →
          ‖∑ n ∈ Finset.Ioc ((2 : ℕ) ^ j) (2 * (2 : ℕ) ^ j),
            ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ 2 * T ^ (1 / 100 : ℝ)),
              (ArithmeticFunction.moebius d : ℂ)) *
              (Real.exp (-(n : ℝ) / T ^ (1 / 2 : ℝ)) : ℂ)) *
            (n : ℂ) ^ (-z)‖ < 1 / (3 * Real.log T)} : ℝ) ≤
        C₂ * T ^ (2 - 2 * (q : ℝ) + δ) := by
      simpa [T, hTwoSucc] using hB₂ k ((le_max_right _ _).trans hk)
    exact hRaw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTone hExpR) hC₂.le)
  calc
    _ ≤ C₁ * T ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ) +
        C₂ * T ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ) := add_le_add h1 h2
    _ = (C₁ + C₂) * T ^ (3 * (1 - (q : ℝ)) / (2 - (q : ℝ)) + δ) := (add_mul _ _ _).symm

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1
