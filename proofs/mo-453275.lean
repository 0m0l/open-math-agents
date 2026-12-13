import OMAStatements.S_mo_453275
import Mathlib

/-!
Proof of mo-453275 (average mean squared error of the pooling estimator
`(1 - w) * own sample mean + w * pooled mean`, and its optimal weight). Classical computation.

Route.
* `second_moment`: for independent square integrable real variables `Y t` with means `ν t` and
  common variance `σ²`, and real coefficients `a t`, `b`:
  `E[(∑ a t * Y t - b)²] = σ² ∑ (a t)² + (∑ a t * ν t - b)²` (variance plus squared bias).
  Variance of a sum of independent variables is the sum of the variances
  (`IndepFun.variance_sum`), `variance_const_mul`, and `variance_eq_sub`.
* `sum_coef`, `sum_coef_sq`: the pooling estimator of group `m`, coordinate `j`, is the linear
  combination of the `M N` variables `X k i j` with coefficient `(1 - w)/N + w/(M N)` when
  `k = m` and `w/(M N)` otherwise; these two lemmas evaluate the sums of the coefficients
  against a family and of their squares.
* `term`: the mean squared error of one coordinate of one group,
  `σ²/N (1 - 2 c w + c w²) + w² (μ m j - μ̄ j)²`.
* `amse_formula`: linearity of the integral over `m` and `j`.
* `quad_min`: the quadratic `V (1 - 2 c w + c w²) + w² z` exceeds its value at
  `w* = c V / (c V + z)` by `(c V + z) (w - w*)²`; the case `c V + z = 0` is treated apart.
-/

namespace OMA.P_mo_453275

open MeasureTheory ProbabilityTheory

theorem second_moment {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ι → Ω → ℝ) (hind : iIndepFun Y P)
    (hL2 : ∀ t, MemLp (Y t) 2 P) (ν : ι → ℝ) (hmean : ∀ t, ∫ ω, Y t ω ∂P = ν t)
    (σ : ℝ) (hvar : ∀ t, variance (Y t) P = σ ^ 2) (a : ι → ℝ) (b : ℝ) :
    Integrable (fun ω => (∑ t, a t * Y t ω - b) ^ 2) P ∧
    ∫ ω, (∑ t, a t * Y t ω - b) ^ 2 ∂P
      = σ ^ 2 * ∑ t, a t ^ 2 + (∑ t, a t * ν t - b) ^ 2 := by
  have hZL2 : ∀ t, MemLp (fun ω => a t * Y t ω) 2 P := fun t => (hL2 t).const_mul (a t)
  have hWL2 : MemLp (fun ω => ∑ t, a t * Y t ω) 2 P :=
    memLp_finsetSum _ (fun t _ => hZL2 t)
  have hUL2 : MemLp (fun ω => ∑ t, a t * Y t ω - b) 2 P := hWL2.sub (memLp_const b)
  have hint : Integrable (fun ω => (∑ t, a t * Y t ω - b) ^ 2) P := hUL2.integrable_sq
  refine ⟨hint, ?_⟩
  have hvarW : variance (fun ω => ∑ t, a t * Y t ω) P = σ ^ 2 * ∑ t, a t ^ 2 := by
    have h1 : (fun ω => ∑ t, a t * Y t ω) = ∑ t, (fun ω => a t * Y t ω) := by
      funext ω
      rw [Finset.sum_apply]
    rw [h1, IndepFun.variance_sum (fun t _ => hZL2 t)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [variance_const_mul, hvar]
      ring
    · intro s _ t _ hst
      exact (hind.indepFun hst).comp (measurable_const_mul (a s)) (measurable_const_mul (a t))
  have hmeanW : ∫ ω, (∑ t, a t * Y t ω) ∂P = ∑ t, a t * ν t := by
    rw [integral_finsetSum _ (fun t _ => ((hL2 t).integrable one_le_two).const_mul (a t))]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [integral_const_mul, hmean]
  have hmeanU : ∫ ω, (∑ t, a t * Y t ω - b) ∂P = ∑ t, a t * ν t - b := by
    rw [integral_sub (hWL2.integrable one_le_two) (integrable_const b), hmeanW]
    simp
  have hvarU : variance (fun ω => ∑ t, a t * Y t ω - b) P = σ ^ 2 * ∑ t, a t ^ 2 := by
    rw [variance_sub_const hWL2.aestronglyMeasurable, hvarW]
  have h2 := variance_eq_sub hUL2
  rw [hvarU, hmeanU] at h2
  have h3 : (∫ ω, ((fun ω => ∑ t, a t * Y t ω - b) ^ 2) ω ∂P)
      = ∫ ω, (∑ t, a t * Y t ω - b) ^ 2 ∂P := rfl
  linarith

theorem sum_coef {M N : ℕ} (m : Fin M) (A B : ℝ) (f : Fin M → Fin N → ℝ) :
    ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * f t.1 t.2
      = A * ∑ i, f m i + B * ∑ k, ∑ i, f k i := by
  rw [Fintype.sum_prod_type]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single m (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp [Finset.mul_sum]
  · simp [Finset.mul_sum]

theorem sum_coef_sq {M N : ℕ} (m : Fin M) (A B : ℝ) :
    ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) ^ 2
      = N * (A ^ 2 + 2 * A * B + M * B ^ 2) := by
  have h : ∀ k : Fin M, ∑ _i : Fin N, ((if k = m then A else 0) + B) ^ 2
      = (if k = m then (N : ℝ) * (A ^ 2 + 2 * A * B) else 0) + N * B ^ 2 := by
    intro k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem term {M N d : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (σ : ℝ) (μ : Fin M → Fin d → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (hind : ∀ j : Fin d, iIndepFun (fun t : Fin M × Fin N => X t.1 t.2 j) P)
    (hL2 : ∀ m i j, MemLp (X m i j) 2 P)
    (hmean : ∀ m i j, ∫ ω, X m i j ω ∂P = μ m j)
    (hvar : ∀ m i j, variance (X m i j) P = σ ^ 2) (w : ℝ) (m : Fin M) (j : Fin d) :
    Integrable (fun ω => (OMA.S_mo_453275.poolEst w X m j ω - μ m j) ^ 2) P ∧
    ∫ ω, (OMA.S_mo_453275.poolEst w X m j ω - μ m j) ^ 2 ∂P =
      σ ^ 2 / N * (1 - 2 * (1 - 1 / (M : ℝ)) * w + (1 - 1 / (M : ℝ)) * w ^ 2)
        + w ^ 2 * (μ m j - (∑ k, μ k j) / M) ^ 2 := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - w) / N := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = w / (M * N) := ⟨_, rfl⟩
  have hpt : ∀ ω, OMA.S_mo_453275.poolEst w X m j ω
      = ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * X t.1 t.2 j ω := by
    intro ω
    rw [sum_coef m A B (fun k i => X k i j ω)]
    unfold OMA.S_mo_453275.poolEst OMA.S_mo_453275.grandMean OMA.S_mo_453275.sampleMean
    rw [← Finset.sum_div, hA, hB]
    field_simp
  have hfun : (fun ω => (OMA.S_mo_453275.poolEst w X m j ω - μ m j) ^ 2)
      = fun ω => (∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * X t.1 t.2 j ω
          - μ m j) ^ 2 := by
    funext ω
    rw [hpt ω]
  have hsm := second_moment (fun t : Fin M × Fin N => X t.1 t.2 j) (hind j)
    (fun t => hL2 t.1 t.2 j) (fun t => μ t.1 j) (fun t => hmean t.1 t.2 j) σ
    (fun t => hvar t.1 t.2 j) (fun t => (if t.1 = m then A else 0) + B) (μ m j)
  have key : ∫ ω, (∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * X t.1 t.2 j ω
        - μ m j) ^ 2 ∂P
      = σ ^ 2 * ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) ^ 2
        + (∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * μ t.1 j - μ m j) ^ 2 :=
    hsm.2
  have hs1 : ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) ^ 2
      = N * (A ^ 2 + 2 * A * B + M * B ^ 2) := sum_coef_sq m A B
  have hs2 : ∑ t : Fin M × Fin N, ((if t.1 = m then A else 0) + B) * μ t.1 j
      = A * (N * μ m j) + B * (N * ∑ k, μ k j) := by
    have h := sum_coef (N := N) m A B (fun k _ => μ k j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    exact h
  rw [hfun]
  refine ⟨hsm.1, ?_⟩
  rw [key, hs1, hs2, hA, hB]
  field_simp
  ring

theorem amse_formula {M N d : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (σ : ℝ) (μ : Fin M → Fin d → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin M → Fin N → Fin d → Ω → ℝ)
    (hind : ∀ j : Fin d, iIndepFun (fun t : Fin M × Fin N => X t.1 t.2 j) P)
    (hL2 : ∀ m i j, MemLp (X m i j) 2 P)
    (hmean : ∀ m i j, ∫ ω, X m i j ω ∂P = μ m j)
    (hvar : ∀ m i j, variance (X m i j) P = σ ^ 2) (w : ℝ) :
    OMA.S_mo_453275.amse P μ X w =
      OMA.S_mo_453275.noiseVar d N σ *
          (1 - 2 * OMA.S_mo_453275.poolFrac M * w + OMA.S_mo_453275.poolFrac M * w ^ 2)
        + w ^ 2 * OMA.S_mo_453275.zetaSq μ := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm := fun m j => term hM hN σ μ X hind hL2 hmean hvar w m j
  have e1 : ∫ ω, ∑ m : Fin M, ∑ j : Fin d, (OMA.S_mo_453275.poolEst w X m j ω - μ m j) ^ 2 ∂P
      = ∑ m : Fin M, ∑ j : Fin d,
          (σ ^ 2 / N * (1 - 2 * (1 - 1 / (M : ℝ)) * w + (1 - 1 / (M : ℝ)) * w ^ 2)
            + w ^ 2 * (μ m j - (∑ k, μ k j) / M) ^ 2) := by
    rw [integral_finsetSum _
      (fun m _ => integrable_finsetSum _ (fun j _ => (hterm m j).1))]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum _ (fun j _ => (hterm m j).1)]
    exact Finset.sum_congr rfl (fun j _ => (hterm m j).2)
  unfold OMA.S_mo_453275.amse
  rw [integral_div, e1]
  unfold OMA.S_mo_453275.zetaSq OMA.S_mo_453275.noiseVar OMA.S_mo_453275.poolFrac
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

theorem quad_aux (V K z w : ℝ) (hK : 0 ≤ K) (hz : 0 ≤ z) :
    V - 2 * K * (K / (K + z)) + (K + z) * (K / (K + z)) ^ 2 = V - K ^ 2 / (K + z) ∧
    V - K ^ 2 / (K + z) ≤ V - 2 * K * w + (K + z) * w ^ 2 := by
  rcases eq_or_lt_of_le (add_nonneg hK hz) with h | h
  · have h1 : K = 0 := by linarith
    have h2 : z = 0 := by linarith
    rw [h1, h2]
    simp
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = K + z := ⟨_, rfl⟩
    rw [← hD] at h ⊢
    have hne : D ≠ 0 := ne_of_gt h
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · have hkey : V - 2 * K * w + D * w ^ 2 - (V - K ^ 2 / D) = (D * w - K) ^ 2 / D := by
        field_simp
        ring
      have hpos : 0 ≤ (D * w - K) ^ 2 / D := div_nonneg (sq_nonneg _) h.le
      linarith

theorem quad_min (V c z w : ℝ) (hcV : 0 ≤ c * V) (hz : 0 ≤ z) :
    V * (1 - 2 * c * (c * V / (c * V + z)) + c * (c * V / (c * V + z)) ^ 2)
        + (c * V / (c * V + z)) ^ 2 * z = V - (c * V) ^ 2 / (c * V + z) ∧
    V - (c * V) ^ 2 / (c * V + z) ≤ V * (1 - 2 * c * w + c * w ^ 2) + w ^ 2 * z := by
  have hexp : ∀ u : ℝ, V * (1 - 2 * c * u + c * u ^ 2) + u ^ 2 * z
      = V - 2 * (c * V) * u + (c * V + z) * u ^ 2 := fun u => by ring
  have haux := quad_aux V (c * V) z w hcV hz
  rw [hexp, hexp]
  exact haux

end OMA.P_mo_453275

theorem OMA.solution : type_of% @OMA.S_mo_453275.main := by
  intro M N d hM hN σ μ Ω _ P _ X hind hL2 hmean hvar
  have hf := fun w => OMA.P_mo_453275.amse_formula hM hN σ μ X hind hL2 hmean hvar w
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hc : 0 ≤ OMA.S_mo_453275.poolFrac M := by
    unfold OMA.S_mo_453275.poolFrac
    have : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hM1
    linarith
  have hV : 0 ≤ OMA.S_mo_453275.noiseVar d N σ := by
    unfold OMA.S_mo_453275.noiseVar
    positivity
  have hz : 0 ≤ OMA.S_mo_453275.zetaSq μ := by
    unfold OMA.S_mo_453275.zetaSq
    exact div_nonneg (Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      (Nat.cast_nonneg M)
  have hq := fun w => OMA.P_mo_453275.quad_min (OMA.S_mo_453275.noiseVar d N σ)
    (OMA.S_mo_453275.poolFrac M) (OMA.S_mo_453275.zetaSq μ) w (mul_nonneg hc hV) hz
  refine ⟨hf, fun w => ?_, ?_⟩
  · rw [hf, hf]
    unfold OMA.S_mo_453275.optWeight
    linarith [(hq w).1, (hq w).2]
  · rw [hf]
    unfold OMA.S_mo_453275.optWeight
    exact (hq 0).1
