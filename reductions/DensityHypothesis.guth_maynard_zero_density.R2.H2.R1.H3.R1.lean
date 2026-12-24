import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1

/-!
# Guth–Maynard Theorem 1.1 — Layer 1: Montgomery `L²` & Regime Reduction

Peels the outer parameter regimes off the Guth–Maynard large-values theorem for
Dirichlet polynomials (`arXiv:2405.20552`, Theorem 1.1):
1. **Large-threshold emptiness (`V > N`):** Every coefficient satisfies `‖b_n‖ ≤ 1`,
   so on `Ioc N (2 * N)` (`card = N`) the triangle inequality forces `‖D(t)‖ ≤ N < V`
   and hence `W = ∅`.
2. **Small-height (`T ≤ N`) and subcritical-threshold (`V² ≤ 2 * N^(7/5)`, including `N = 1`)
   regimes:** Closed unconditionally from Montgomery's discrete `L²` mean-value theorem (`H1`),
   since `T * N * V^(-2) ≤ N² * V^(-2)` when `T ≤ N`, and
   `T * N * V^(-2) ≤ 2 * T * N^(12/5) * V^(-4)` when `V² ≤ 2 * N^(7/5)`.
3. **Strict Guth–Maynard core (`H2`):** Isolates `2 ≤ N`, `N < T`, `2 * N^(7/5) < V²`,
   and `V ≤ N`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1

private lemma norm_nat_cpow_mul_I (n : ℕ) (t : ℝ) (hn : 0 < n) :
    ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.natCast_log,
    Complex.norm_exp]
  have hre : ((Real.log (n : ℝ) : ℂ) * ((t : ℂ) * Complex.I)).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero]

private lemma dirichlet_poly_norm_le_N (N : ℕ) (t : ℝ) (b : ℕ → ℂ)
    (hN : 0 < N) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ Finset.Ioc N (2 * N), ‖b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
      rw [norm_mul, norm_nat_cpow_mul_I n t hnPos, mul_one]
      exact hb n
    _ = (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]

private lemma sum_norm_sq_le_N (N : ℕ) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) ≤ (N : ℝ) := by
  calc
    (∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2) ≤ ∑ _n ∈ Finset.Ioc N (2 * N), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _hn
      have hbn := hb n
      nlinarith [norm_nonneg (b n)]
    _ = (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]

/-- Montgomery's discrete `L²` mean-value theorem for `1`-separated ordinates `W ⊆ [0, T]`
and dyadic Dirichlet polynomials on `Ioc N (2 * N)`. -/
def H1 : Prop :=
  ∃ C_M : ℝ, 0 < C_M ∧
    ∀ (N : ℕ) (T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
      0 < N → 1 ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
      (∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
        C_M * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2

/-- Guth–Maynard Theorem 1.1 restricted to the nontrivial high-threshold, large-height window
`2 ≤ N`, `N < T`, `2 * N^(7/5) < V²`, and `V ≤ N`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (N : ℝ) < T → 0 < V →
        2 * (N : ℝ) ^ (7 / 5 : ℝ) < V ^ 2 → V ≤ (N : ℝ) →
        (∀ n, ‖b n‖ ≤ 1) →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1.H3 := by
  intro h1 h2 ε hε
  obtain ⟨C_M, hCM, hMean⟩ := h1
  obtain ⟨C_G, T₀, hCG, hT0, hCore⟩ := h2 ε hε
  refine ⟨C_G + 2 * C_M, T₀, by positivity, hT0, ?_⟩
  intro N V T b W hN hT hV hb hSep hBase hLarge
  have hT1 : 1 ≤ T := hT0.trans hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hTeps : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  let R : ℝ := (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
    (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
    T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  change (W.card : ℝ) ≤ (C_G + 2 * C_M) * T ^ ε * R
  by_cases hVN : (N : ℝ) < V
  · have hEmpty : W = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      have hLow := hLarge t ht
      have hUp := dirichlet_poly_norm_le_N N t b hN hb
      linarith
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hVN
    have hL2Bound : (W.card : ℝ) ≤
        C_M * ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) + T * (N : ℝ) * V ^ (-2 : ℝ)) := by
      have hSq : (W.card : ℝ) * V ^ 2 ≤
          ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
        calc
          (W.card : ℝ) * V ^ 2 = ∑ _t ∈ W, V ^ 2 := by simp [nsmul_eq_mul]
          _ ≤ ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro t ht
            have htL := hLarge t ht
            nlinarith [hV.le]
      have hM := (hSq.trans (hMean N T b W hN hT1 hSep hBase)).trans
        (mul_le_mul_of_nonneg_left (sum_norm_sq_le_N N b hb) (by positivity))
      have hInvPos : 0 < V ^ (-2 : ℝ) := Real.rpow_pos_of_pos hV (-2)
      have hMul := mul_le_mul_of_nonneg_right hM hInvPos.le
      have hCancel : V ^ 2 * V ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_two, ← Real.rpow_add hV]
        norm_num
      rw [mul_assoc, hCancel, mul_one] at hMul
      calc
        (W.card : ℝ) ≤ C_M * (T + (N : ℝ)) * (N : ℝ) * V ^ (-2 : ℝ) := hMul
        _ = C_M * ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) + T * (N : ℝ) * V ^ (-2 : ℝ)) := by ring
    by_cases hTN : T ≤ (N : ℝ)
    · have hTerm : T * (N : ℝ) * V ^ (-2 : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) := by
        have h1 : T * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hV.le (-2))
      have hStep : (W.card : ℝ) ≤ 2 * C_M * R := by
        have hR1 : (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) ≤ R := by
          dsimp [R]
          have hA : 0 ≤ (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
          have hB : 0 ≤ T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
          linarith
        nlinarith [hL2Bound, hTerm, hR1]
      calc
        (W.card : ℝ) ≤ 2 * C_M * R := hStep
        _ ≤ 2 * C_M * (T ^ ε * R) := by
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hRnonneg hTeps) (by positivity)
        _ ≤ (C_G + 2 * C_M) * T ^ ε * R := by
          nlinarith [mul_nonneg (Real.rpow_nonneg hTpos.le ε) hRnonneg]
    · push Not at hTN
      by_cases hVsub : V ^ 2 ≤ 2 * (N : ℝ) ^ (7 / 5 : ℝ)
      · have hVsplit : V ^ (-2 : ℝ) = V ^ 2 * V ^ (-4 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hV]
          norm_num
        have hNsplit : (N : ℝ) * (N : ℝ) ^ (7 / 5 : ℝ) = (N : ℝ) ^ (12 / 5 : ℝ) := by
          rw [show (12 / 5 : ℝ) = 1 + 7 / 5 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
        have hTerm : T * (N : ℝ) * V ^ (-2 : ℝ) ≤
            2 * (T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
          rw [hVsplit]
          calc
            T * (N : ℝ) * (V ^ 2 * V ^ (-4 : ℝ)) =
                (T * (N : ℝ) * V ^ (-4 : ℝ)) * V ^ 2 := by ring
            _ ≤ (T * (N : ℝ) * V ^ (-4 : ℝ)) * (2 * (N : ℝ) ^ (7 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hVsub (by positivity)
            _ = 2 * T * ((N : ℝ) * (N : ℝ) ^ (7 / 5 : ℝ)) * V ^ (-4 : ℝ) := by ring
            _ = 2 * (T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by rw [hNsplit]; ring
        have hStep : (W.card : ℝ) ≤ 2 * C_M * R := by
          have hMid : 0 ≤ (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
          have hFirst : 0 ≤ (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) := by positivity
          dsimp [R]
          nlinarith [hL2Bound, hTerm]
        calc
          (W.card : ℝ) ≤ 2 * C_M * R := hStep
          _ ≤ 2 * C_M * (T ^ ε * R) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hRnonneg hTeps) (by positivity)
          _ ≤ (C_G + 2 * C_M) * T ^ ε * R := by
            nlinarith [mul_nonneg (Real.rpow_nonneg hTpos.le ε) hRnonneg]
      · push Not at hVsub
        have hN2 : 2 ≤ N := by
          by_contra hlt2
          have hN1 : N = 1 := by omega
          subst hN1
          norm_num at hVN hVsub
          nlinarith [hV.le]
        have hG := hCore N V T b W hN2 hT hTN hV hVsub hVN hb hSep hBase hLarge
        calc
          (W.card : ℝ) ≤ C_G * T ^ ε * R := hG
          _ ≤ (C_G + 2 * C_M) * T ^ ε * R := by
            nlinarith [mul_nonneg (Real.rpow_nonneg hTpos.le ε) hRnonneg]

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1
