import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1
import Mathlib

/-!
# Formal Ingham (1940) Zero-Density Bridge via `(3, 3/2)` Hölder & Critical-Line Fourth Moment

Reduces Ingham's dyadic-band zero-density theorem `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1`
(`17/30 < q ≤ 7/10`, exponent `3(1 - q)/(2 - q) + δ`) to three analytic pillars:
* `H1`: Critical-line discrete Montgomery `L²` mean-value estimate for the truncated Möbius
  mollifier `M_X(1/2 + it) = ∑_{1 ≤ n ≤ X} μ(n) n^{-1/2 - it}` on `1`-separated sets `W ⊆ [0, 4T]`.
* `H2`: Discrete critical-line fourth moment of `ζ(1/2 + it)` on `1`-separated sets `W ⊆ [0, 4T]`,
  `∑_{t ∈ W} ‖ζ(1/2 + it)‖⁴ ≤ C₄ T (log T)⁵` (the discrete counterpart of `RiemannZetaMoments.moment_isEquiv₂`).
* `H3`: Mellin zero-detector & `1`-separated Class-I / Class-II decomposition at Ingham's exact
  scales `X = ⌊T^{1/(2 - q)}⌋₊` (`X ≤ T^{10/13} < T`) and `Y = T^{3/(2(2 - q))}`.

Inside `main`, we prove unconditionally:
1. The discrete `(3, 3/2)` Hölder inequality `(∑_{t ∈ W} u_t w_t²)³ ≤ (∑ u_t³)(∑ w_t³)²` via the
   exact polynomial AM-GM identity `u³ + 2w³ - 3uw² = (u - w)²(u + 2w) ≥ 0`.
2. Simultaneous three-regime Ingham exponent balance:
   * `T · X^{1 - 2q} ≤ 2 · T^{3(1 - q)/(2 - q)}`,
   * `Y^{2 - 2q} = T^{3(1 - q)/(2 - q)}`,
   * `(T³ · Y^{2 - 4q})^{1/3} = T^{3(1 - q)/(2 - q)}`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1

open Complex Finset Filter Asymptotics
open scoped BigOperators

private lemma cubic_holder_three_two {ι : Type*} (s : Finset ι) (u w : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, u i * (w i) ^ 2) ^ 3 ≤
      (∑ i ∈ s, (u i) ^ 3) * (∑ i ∈ s, (w i) ^ 3) ^ 2 := by
  let A : ℝ := ∑ i ∈ s, (u i) ^ 3
  let B : ℝ := ∑ i ∈ s, (w i) ^ 3
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => pow_nonneg (hu i hi) 3
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i hi => pow_nonneg (hw i hi) 3
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have huZero : ∀ i ∈ s, u i = 0 := by
      intro i hi
      have hterm0 : (u i) ^ 3 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j hj => pow_nonneg (hu j hj) 3) hi).trans hAeq.symm.le)
          (pow_nonneg (hu i hi) 3)
      exact eq_zero_of_pow_eq_zero hterm0
    have hLHS : ∑ i ∈ s, u i * (w i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [huZero i hi, zero_mul]
    rw [hLHS, zero_pow (by decide)]; exact mul_nonneg hA0 (sq_nonneg B)
  · rcases eq_or_lt_of_le hB0 with hBeq | hBpos
    · have hwZero : ∀ i ∈ s, w i = 0 := by
        intro i hi
        have hterm0 : (w i) ^ 3 = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun j hj => pow_nonneg (hw j hj) 3) hi).trans hBeq.symm.le)
            (pow_nonneg (hw i hi) 3)
        exact eq_zero_of_pow_eq_zero hterm0
      have hLHS : ∑ i ∈ s, u i * (w i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hwZero i hi]; ring
      rw [hLHS, zero_pow (by decide)]; exact mul_nonneg hA0 (sq_nonneg B)
    · let α : ℝ := A ^ (1 / 3 : ℝ)
      let β : ℝ := B ^ (1 / 3 : ℝ)
      have hαPos : 0 < α := Real.rpow_pos_of_pos hApos _
      have hβPos : 0 < β := Real.rpow_pos_of_pos hBpos _
      have hα3 : α ^ (3 : ℕ) = A := by
        dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]; norm_num
      have hβ3 : β ^ (3 : ℕ) = B := by
        dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
      have hPoint : ∀ i ∈ s,
          3 * (u i / α) * (w i / β) ^ 2 ≤ (u i / α) ^ 3 + 2 * (w i / β) ^ 3 := by
        intro i hi
        have hx : 0 ≤ u i / α := div_nonneg (hu i hi) hαPos.le
        have hy : 0 ≤ w i / β := div_nonneg (hw i hi) hβPos.le
        have hsq : 0 ≤ (u i / α - w i / β) ^ 2 * (u i / α + 2 * (w i / β)) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      have hSumNorm :
          3 * ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 ≤ 3 := by
        calc
          3 * ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 =
              ∑ i ∈ s, 3 * (u i / α) * (w i / β) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ ∑ i ∈ s, ((u i / α) ^ 3 + 2 * (w i / β) ^ 3) := Finset.sum_le_sum hPoint
          _ = (∑ i ∈ s, (u i) ^ 3) / α ^ 3 + 2 * ((∑ i ∈ s, (w i) ^ 3) / β ^ 3) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div, Finset.sum_div]
            congr 1
            · apply Finset.sum_congr rfl; intro i _; rw [div_pow]
            · congr 1; apply Finset.sum_congr rfl; intro i _; rw [div_pow]
          _ = A / A + 2 * (B / B) := by rw [hα3, hβ3]
          _ = 3 := by field_simp [hApos.ne', hBpos.ne']; ring
      have hSumLe1 : ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 ≤ 1 := by linarith
      have hFactor :
          (∑ i ∈ s, u i * (w i) ^ 2) / (α * β ^ 2) =
            ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [div_pow]
        field_simp [hαPos.ne', hβPos.ne']
      have hSumLe : ∑ i ∈ s, u i * (w i) ^ 2 ≤ α * β ^ 2 := by
        rw [← div_le_one (mul_pos hαPos (pow_pos hβPos 2)), hFactor]
        exact hSumLe1
      have hSumNonneg : 0 ≤ ∑ i ∈ s, u i * (w i) ^ 2 :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
      calc
        (∑ i ∈ s, u i * (w i) ^ 2) ^ 3 ≤ (α * β ^ 2) ^ 3 :=
          pow_le_pow_left₀ hSumNonneg hSumLe 3
        _ = α ^ 3 * (β ^ 3) ^ 2 := by ring
        _ = A * B ^ 2 := by rw [hα3, hβ3]

private lemma eventually_log_two_mul_pow9_le (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, (Real.log (2 * T)) ^ (9 : ℕ) ≤ ((2 : ℝ) ^ (9 : ℕ)) * T ^ (2 * η) := by
  have hLittle := isLittleO_log_rpow_rpow_atTop (9 : ℝ) hη
  filter_upwards [hLittle.eventuallyLE, eventually_ge_atTop (2 : ℝ)] with T hLog hT2
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hT1) _),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hTpos.le _)] at hLog
  have hLogNat : (Real.log T) ^ (9 : ℕ) ≤ T ^ η := by simpa [Real.rpow_natCast] using hLog
  have hLog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
    have h2leT : 2 * T ≤ T ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity) h2leT
    simpa [Real.log_pow] using h1
  calc
    (Real.log (2 * T)) ^ (9 : ℕ) ≤ (2 * Real.log T) ^ (9 : ℕ) :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLog2T 9
    _ = ((2 : ℝ) ^ (9 : ℕ)) * (Real.log T) ^ (9 : ℕ) := mul_pow 2 (Real.log T) 9
    _ ≤ ((2 : ℝ) ^ (9 : ℕ)) * T ^ η :=
      mul_le_mul_of_nonneg_left hLogNat (by positivity)
    _ ≤ ((2 : ℝ) ^ (9 : ℕ)) * T ^ (2 * η) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) (by positivity)

/-- Critical-line discrete Montgomery `L²` mean-value estimate for the truncated Möbius
mollifier `M_X(1/2 + it) = ∑_{1 ≤ n ≤ X} μ(n) n^{-1/2 - it}` on `1`-separated sets `W ⊆ [0, 4T]`. -/
def H1 : Prop :=
  ∃ CM : ℝ, 0 < CM ∧
    ∀ (X : ℕ) (T : ℝ) (W : Finset ℝ),
      1 ≤ X → 1 ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) →
      (∑ t ∈ W,
        ‖∑ n ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius n : ℂ) *
            (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ^ 2) ≤
        CM * (T + (X : ℝ)) * (Real.log ((X : ℝ) + 2)) ^ 2

/-- Discrete critical-line Ingham fourth-moment bound for `ζ(1/2 + it)` on `1`-separated sets
`W ⊆ [0, 4T]` (discrete Sobolev form of `RiemannZetaMoments.moment_isEquiv₂`). -/
def H2 : Prop :=
  ∃ C4 : ℝ, 0 < C4 ∧
    ∀ (T : ℝ) (W : Finset ℝ),
      2 ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) →
      (∑ t ∈ W, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4) ≤
        C4 * T * (Real.log T) ^ 5

/-- Shifted Mellin zero-detector & `1`-separated Class-I / Class-II decomposition in the Ingham
range `17/30 < q ≤ 7/10` at scales `X = ⌊T^{1/(2 - q)}⌋₊` and `Y = T^{3/(2(2 - q))}`. -/
def H3 : Prop :=
  ∀ q : ℚ, 17 / 30 < q → q ≤ 7 / 10 → ∀ η : ℝ, 0 < η →
    ∃ C_I C_II : ℝ, 0 < C_I ∧ 0 < C_II ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      let T : ℝ := (2 : ℝ) ^ k
      let X : ℕ := ⌊T ^ (1 / (2 - (q : ℝ)))⌋₊
      let Y : ℝ := T ^ (3 / (2 * (2 - (q : ℝ))))
      ∃ W : Finset ℝ,
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) ∧
        (∀ t ∈ W,
          1 ≤ T ^ η * Y ^ ((1 / 2 : ℝ) - (q : ℝ)) *
            ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ *
            ‖∑ n ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius n : ℂ) *
                (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖) ∧
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
          C_I * T ^ η * (T * (X : ℝ) ^ (1 - 2 * (q : ℝ)) + Y ^ (2 - 2 * (q : ℝ))) +
            C_II * T ^ η * (W.card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1.H1 := by
  rintro ⟨CM, hCM, hMoll⟩ ⟨C4, hC4, hFourth⟩ hDecomp q hqLow hqHigh δ hδ
  let qR : ℝ := (q : ℝ)
  have hqRLow : (17 / 30 : ℝ) < qR := by simpa [qR] using (Rat.cast_lt (K := ℝ)).mpr hqLow
  have hqRHigh : qR ≤ 7 / 10 := by simpa [qR] using (Rat.cast_le (K := ℝ)).mpr hqHigh
  have hDenPos : 0 < 2 - qR := by linarith
  let α : ℝ := 1 / (2 - qR)
  let β : ℝ := 3 / (2 * (2 - qR))
  let gExp : ℝ := 3 * (1 - qR) / (2 - qR)
  let η : ℝ := δ / 10
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C_I, C_II, hCI, hCII, K₀, hK₀⟩ := hDecomp q hqLow hqHigh η hη
  have hLittle := eventually_atTop.mp (eventually_log_two_mul_pow9_le η hη)
  obtain ⟨TLog, hTLog⟩ := hLittle
  obtain ⟨KLog, hKLog⟩ := pow_unbounded_of_one_lt (max TLog 16) (by norm_num : (1 : ℝ) < 2)
  let C_W : ℝ := 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) + 1
  have hCW1 : 1 ≤ C_W := by dsimp [C_W]; linarith [mul_nonneg (mul_nonneg hC4.le (sq_nonneg CM)) (show (0 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) by positivity)]
  have hCWPos : 0 < C_W := lt_of_lt_of_le zero_lt_one hCW1
  refine ⟨3 * C_I + C_II * C_W, by positivity, max (max K₀ KLog) 4, ?_⟩
  intro k hk
  have hk0 : K₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkL : KLog ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hk
  let T : ℝ := (2 : ℝ) ^ k
  have hT16 : 16 ≤ T := by
    have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) hk4
  have hT2 : 2 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hTL : TLog ≤ T := (le_max_left _ _).trans
    (hKLog.le.trans (pow_le_pow_right₀ (by norm_num) hkL))
  have hLog9 : (Real.log (2 * T)) ^ (9 : ℕ) ≤ ((2 : ℝ) ^ (9 : ℕ)) * T ^ (2 * η) :=
    hTLog T hTL
  let X : ℕ := ⌊T ^ α⌋₊
  let Y : ℝ := T ^ β
  have hαHalf : (1 / 2 : ℝ) ≤ α := by
    dsimp [α]; rw [div_le_div_iff₀ (by norm_num) hDenPos]; linarith
  have hαLe1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hDenPos]; linarith
  have hTαGe4 : 4 ≤ T ^ α := by
    have h4 : (4 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      have h16sq : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [← h16sq]
      exact Real.rpow_le_rpow (by norm_num) hT16 (by norm_num)
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hαHalf)
  have hX1 : 1 ≤ X := Nat.le_floor (by norm_num; linarith)
  have hXPos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hXLeTα : (X : ℝ) ≤ T ^ α := Nat.floor_le (by positivity)
  have hXLeT : (X : ℝ) ≤ T :=
    hXLeTα.trans ((Real.rpow_le_rpow_of_exponent_le hT1 hαLe1).trans_eq (Real.rpow_one T))
  have hHalfTαLeX : (1 / 2 : ℝ) * T ^ α ≤ (X : ℝ) := by
    have hfl : T ^ α ≤ (X : ℝ) + 1 := (Nat.lt_floor_add_one (T ^ α)).le
    linarith
  obtain ⟨W, hWSep, hWBase, hWPt, hCount⟩ := hK₀ k hk0
  -- 1. Class-I terms bound
  have hTermX : T * (X : ℝ) ^ (1 - 2 * qR) ≤ 2 * T ^ gExp := by
    have hNegExp : 1 - 2 * qR ≤ 0 := by linarith
    have hPowX : (X : ℝ) ^ (1 - 2 * qR) ≤ ((1 / 2 : ℝ) * T ^ α) ^ (1 - 2 * qR) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hHalfTαLeX hNegExp
    have hHalfPow : ((1 / 2 : ℝ)) ^ (1 - 2 * qR) ≤ 2 := by
      have hEq : ((1 / 2 : ℝ)) ^ (1 - 2 * qR) = (2 : ℝ) ^ (2 * qR - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [hEq]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * qR - 1 ≤ 1)).trans_eq
        (Real.rpow_one 2)
    calc
      T * (X : ℝ) ^ (1 - 2 * qR) ≤ T * (((1 / 2 : ℝ) * T ^ α) ^ (1 - 2 * qR)) :=
        mul_le_mul_of_nonneg_left hPowX hTpos.le
      _ = ((1 / 2 : ℝ) ^ (1 - 2 * qR)) * (T * (T ^ α) ^ (1 - 2 * qR)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ ≤ 2 * (T * (T ^ α) ^ (1 - 2 * qR)) :=
        mul_le_mul_of_nonneg_right hHalfPow (by positivity)
      _ = 2 * T ^ gExp := by
        congr 1
        rw [← Real.rpow_mul hTpos.le]
        nth_rewrite 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hTpos]
        congr 1; dsimp [α, gExp]; field_simp [hDenPos.ne']; ring
  have hTermY : Y ^ (2 - 2 * qR) = T ^ gExp := by
    dsimp [Y, β, gExp]
    rw [← Real.rpow_mul hTpos.le]
    congr 1; field_simp [hDenPos.ne']
  -- 2. Class-II `(3, 3/2)` Hölder bound on `W`
  let zN (t : ℝ) : ℝ := ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖
  let mN (t : ℝ) : ℝ :=
    ‖∑ n ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius n : ℂ) *
        (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖
  let u (t : ℝ) : ℝ := (zN t) ^ (4 / 3 : ℝ)
  let w (t : ℝ) : ℝ := (mN t) ^ (2 / 3 : ℝ)
  have hu3 : ∀ t : ℝ, (u t) ^ (3 : ℕ) = (zN t) ^ (4 : ℕ) := by
    intro t
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hw3 : ∀ t : ℝ, (w t) ^ (3 : ℕ) = (mN t) ^ (2 : ℕ) := by
    intro t
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have huw2 : ∀ t : ℝ, (zN t * mN t) ^ (4 / 3 : ℝ) = u t * (w t) ^ (2 : ℕ) := by
    intro t
    dsimp [u, w]
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; norm_num
  have hYPos : 0 < Y := by dsimp [Y]; positivity
  let S_scale : ℝ := T ^ η * Y ^ ((1 / 2 : ℝ) - qR)
  have hSPos : 0 < S_scale := by dsimp [S_scale]; positivity
  have hPointUW : ∀ t ∈ W, 1 ≤ S_scale ^ (4 / 3 : ℝ) * (u t * (w t) ^ 2) := by
    intro t ht
    have hraw : 1 ≤ S_scale * (zN t * mN t) := by
      have h := hWPt t ht
      simpa [S_scale, T, X, Y, α, β, qR, zN, mN, mul_assoc] using h
    have hpow := Real.one_le_rpow hraw (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rwa [Real.mul_rpow hSPos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)), huw2 t] at hpow
  have hSumUW : (W.card : ℝ) ≤ S_scale ^ (4 / 3 : ℝ) * ∑ t ∈ W, u t * (w t) ^ 2 := by
    calc
      (W.card : ℝ) = ∑ _t ∈ W, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ W, S_scale ^ (4 / 3 : ℝ) * (u t * (w t) ^ 2) := Finset.sum_le_sum hPointUW
      _ = S_scale ^ (4 / 3 : ℝ) * ∑ t ∈ W, u t * (w t) ^ 2 := (Finset.mul_sum _ _ _).symm
  have hS3 : (S_scale ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = T ^ (4 * η) * Y ^ (2 - 4 * qR) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hSPos.le,
      show (4 / 3 : ℝ) * (3 : ℕ) = 4 by norm_num]
    dsimp [S_scale]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hTpos.le,
      ← Real.rpow_mul hYPos.le]
    congr 1 <;> (congr 1; ring)
  have hLog2TNN : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hZeta4 : ∑ t ∈ W, (u t) ^ 3 ≤ C4 * T * (Real.log (2 * T)) ^ 5 := by
    simp_rw [hu3]
    have h4 := hFourth T W hT2 hWSep hWBase
    have hlogLe : Real.log T ≤ Real.log (2 * T) := Real.log_le_log hTpos (by linarith)
    exact h4.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hT1) hlogLe 5) (mul_nonneg hC4.le hTpos.le))
  have hMoll2 : ∑ t ∈ W, (w t) ^ 3 ≤ 2 * CM * T * (Real.log (2 * T)) ^ 2 := by
    simp_rw [hw3]
    have hm := hMoll X T W hX1 hT1 hWSep hWBase
    have hTX : T + (X : ℝ) ≤ 2 * T := by linarith
    have hX2 : (X : ℝ) + 2 ≤ 2 * T := by linarith
    have hlogX : Real.log ((X : ℝ) + 2) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) hX2
    calc
      ∑ t ∈ W, (mN t) ^ 2 ≤ CM * (T + (X : ℝ)) * (Real.log ((X : ℝ) + 2)) ^ 2 := hm
      _ ≤ CM * (2 * T) * (Real.log (2 * T)) ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hTX hCM.le)
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogX 2)
          (sq_nonneg _) (by positivity)
      _ = 2 * CM * T * (Real.log (2 * T)) ^ 2 := by ring
  have hHolder := cubic_holder_three_two W u w
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hY3T3 : Y ^ (2 - 4 * qR) * T ^ (3 : ℕ) = (T ^ gExp) ^ (3 : ℕ) := by
    dsimp [Y, β, gExp]
    rw [← Real.rpow_mul hTpos.le, ← Real.rpow_natCast T 3, ← Real.rpow_add hTpos,
      ← Real.rpow_natCast (T ^ _) 3, ← Real.rpow_mul hTpos.le]
    congr 1; field_simp [hDenPos.ne']; ring
  have hWCard3 : (W.card : ℝ) ^ 3 ≤ (C_W * T ^ (gExp + 2 * η)) ^ 3 := by
    have hSumNN : 0 ≤ ∑ t ∈ W, u t * (w t) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    have hProd3 :
        (∑ t ∈ W, (u t) ^ 3) * (∑ t ∈ W, (w t) ^ 3) ^ 2 ≤
          4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) * T ^ (3 : ℕ) * T ^ (2 * η) := by
      have hSqMoll : (∑ t ∈ W, (w t) ^ 3) ^ 2 ≤ (2 * CM * T * (Real.log (2 * T)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) 3) hMoll2 2
      calc
        (∑ t ∈ W, (u t) ^ 3) * (∑ t ∈ W, (w t) ^ 3) ^ 2
          ≤ (C4 * T * (Real.log (2 * T)) ^ 5) * (2 * CM * T * (Real.log (2 * T)) ^ 2) ^ 2 :=
            mul_le_mul hZeta4 hSqMoll (sq_nonneg _)
              (mul_nonneg (mul_nonneg hC4.le hTpos.le) (pow_nonneg hLog2TNN 5))
        _ = 4 * C4 * CM ^ 2 * T ^ (3 : ℕ) * (Real.log (2 * T)) ^ (9 : ℕ) := by ring
        _ ≤ 4 * C4 * CM ^ 2 * T ^ (3 : ℕ) * (((2 : ℝ) ^ (9 : ℕ)) * T ^ (2 * η)) :=
            mul_le_mul_of_nonneg_left hLog9 (by positivity)
        _ = 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) * T ^ (3 : ℕ) * T ^ (2 * η) := by ring
    have hCW_le3 : 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) ≤ C_W ^ 3 := by
      have h1 : 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) ≤ C_W := by dsimp [C_W]; linarith
      exact h1.trans (by simpa using pow_le_pow_right₀ hCW1 (by norm_num : 1 ≤ 3))
    calc
      (W.card : ℝ) ^ 3 ≤ (S_scale ^ (4 / 3 : ℝ) * ∑ t ∈ W, u t * (w t) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hSumUW 3
      _ = (S_scale ^ (4 / 3 : ℝ)) ^ 3 * (∑ t ∈ W, u t * (w t) ^ 2) ^ 3 := mul_pow _ _ 3
      _ ≤ (T ^ (4 * η) * Y ^ (2 - 4 * qR)) *
          ((∑ t ∈ W, (u t) ^ 3) * (∑ t ∈ W, (w t) ^ 3) ^ 2) := by
        rw [hS3]; exact mul_le_mul_of_nonneg_left hHolder (by positivity)
      _ ≤ (T ^ (4 * η) * Y ^ (2 - 4 * qR)) *
          (4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) * T ^ (3 : ℕ) * T ^ (2 * η)) :=
        mul_le_mul_of_nonneg_left hProd3 (by positivity)
      _ = 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) *
          (Y ^ (2 - 4 * qR) * T ^ (3 : ℕ)) * (T ^ (4 * η) * T ^ (2 * η)) := by ring
      _ = 4 * C4 * CM ^ 2 * ((2 : ℝ) ^ (9 : ℕ)) * (T ^ gExp) ^ 3 * T ^ (6 * η) := by
        rw [hY3T3, ← Real.rpow_add hTpos]; congr 2; ring
      _ ≤ C_W ^ 3 * (T ^ gExp) ^ 3 * (T ^ (2 * η)) ^ 3 := by
        have h6 : T ^ (6 * η) = (T ^ (2 * η)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; ring
        rw [h6]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCW_le3 (by positivity)) (by positivity)
      _ = (C_W * T ^ (gExp + 2 * η)) ^ 3 := by
        rw [Real.rpow_add hTpos]; ring
  have hWCard : (W.card : ℝ) ≤ C_W * T ^ (gExp + 2 * η) :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp hWCard3
  -- 3. Final assembly
  have hExp1 : gExp + η ≤ gExp + δ := by dsimp [η]; linarith
  have hExp2 : gExp + 3 * η ≤ gExp + δ := by dsimp [η]; linarith
  have hPow1 : T ^ (gExp + η) ≤ T ^ (gExp + δ) := Real.rpow_le_rpow_of_exponent_le hT1 hExp1
  have hPow2 : T ^ (gExp + 3 * η) ≤ T ^ (gExp + δ) := Real.rpow_le_rpow_of_exponent_le hT1 hExp2
  calc
    (Complex.zeroCountOn riemannZeta
        {z : ℂ | qR ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ)
      ≤ C_I * T ^ η * (T * (X : ℝ) ^ (1 - 2 * qR) + Y ^ (2 - 2 * qR)) +
          C_II * T ^ η * (W.card : ℝ) := by
        simpa [T, X, Y, α, β, qR] using hCount
    _ ≤ C_I * T ^ η * (2 * T ^ gExp + T ^ gExp) +
          C_II * T ^ η * (C_W * T ^ (gExp + 2 * η)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hTermX (le_of_eq hTermY)) (by positivity))
          (mul_le_mul_of_nonneg_left hWCard (by positivity))
    _ = 3 * C_I * T ^ (gExp + η) + C_II * C_W * T ^ (gExp + 3 * η) := by
        have hA1 : T ^ η * T ^ gExp = T ^ (gExp + η) := by
          rw [← Real.rpow_add hTpos]; congr 1; ring
        have hA2 : T ^ η * T ^ (gExp + 2 * η) = T ^ (gExp + 3 * η) := by
          rw [← Real.rpow_add hTpos]; congr 1; ring
        calc
          C_I * T ^ η * (2 * T ^ gExp + T ^ gExp) + C_II * T ^ η * (C_W * T ^ (gExp + 2 * η))
            = 3 * C_I * (T ^ η * T ^ gExp) + C_II * C_W * (T ^ η * T ^ (gExp + 2 * η)) := by ring
          _ = 3 * C_I * T ^ (gExp + η) + C_II * C_W * T ^ (gExp + 3 * η) := by rw [hA1, hA2]
    _ ≤ 3 * C_I * T ^ (gExp + δ) + C_II * C_W * T ^ (gExp + δ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hPow1 (by positivity))
          (mul_le_mul_of_nonneg_left hPow2 (by positivity))
    _ = (3 * C_I + C_II * C_W) * T ^ (gExp + δ) := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1
