import OMAStatements.S_mo_443885
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Proof of Balakrishnan spectral scaling and `H^s → H^{s - 2α}` boundedness for `(-Δ_g)^α`:
1. For `lam = 0`, both sides vanish; for `lam > 0`, substituting `u = lam * t` via
   `MeasureTheory.integral_comp_mul_left_Ioi` pulls out `lam^α`.
2. For every `ω`, `0 ≤ lam ω ≤ 1 + lam ω` gives `(lam ω)^(2α) ≤ (1 + lam ω)^(2α)`, hence
   `(1 + lam ω)^(s - 2α) * ((lam ω)^α * u ω)² ≤ (1 + lam ω)^s * (u ω)²`; integrating via
   `MeasureTheory.integral_mono` yields the `H^s → H^{s - 2α}` norm bound `≤ 1`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_443885.main := by
  refine ⟨?_, ?_⟩
  · intro α lam hα0 hα1 hlam
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp [Real.zero_rpow (ne_of_gt hα0)]
    · have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => u ^ (-α - 1) * (Real.exp (-u) - 1)) 0 hlam_pos
      rw [mul_zero] at hsub
      have hpull : (∫ t in Set.Ioi (0 : ℝ), (lam * t) ^ (-α - 1) * (Real.exp (-(lam * t)) - 1)) =
          lam ^ (-α - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * lam) - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt ht)]
        have hexp : -(lam * t) = -t * lam := by ring
        rw [hexp]
        ring
      rw [hpull] at hsub
      have hmul := congrArg (fun x => lam ^ (α + 1) * x) hsub
      have hlhs_pow : lam ^ (α + 1) * lam ^ (-α - 1) = 1 := by
        rw [← Real.rpow_add hlam_pos]
        have : (α + 1) + (-α - 1) = 0 := by ring
        rw [this, Real.rpow_zero]
      have hrhs_pow : lam ^ (α + 1) * lam⁻¹ = lam ^ α := by
        calc lam ^ (α + 1) * lam⁻¹
            = lam ^ (α + 1) * lam ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
          _ = lam ^ ((α + 1) + (-1 : ℝ)) := (Real.rpow_add hlam_pos _ _).symm
          _ = lam ^ α := by congr 1; ring
      rw [smul_eq_mul, ← mul_assoc, hlhs_pow, one_mul, ← mul_assoc, hrhs_pow] at hmul
      exact hmul
  · intro Ω _ μ α s lam u hα0 _ hlam hI1 hI2
    refine integral_mono hI1 hI2 fun ω => ?_
    have h1pos : 0 < 1 + lam ω := by linarith [hlam ω]
    have hpow_le : (lam ω ^ α) ^ 2 ≤ (1 + lam ω) ^ (2 * α) := by
      have hsq : (lam ω ^ α) ^ 2 = lam ω ^ (2 * α) := by
        rw [sq, ← Real.rpow_add' (hlam ω) (by linarith)]
        congr 1; ring
      rw [hsq]
      exact Real.rpow_le_rpow (hlam ω) (by linarith) (by linarith)
    have hmul_le : (1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α) ^ 2 ≤ (1 + lam ω) ^ s := by
      calc (1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α) ^ 2
          ≤ (1 + lam ω) ^ (s - 2 * α) * (1 + lam ω) ^ (2 * α) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (le_of_lt h1pos) _)
        _ = (1 + lam ω) ^ ((s - 2 * α) + 2 * α) := (Real.rpow_add h1pos _ _).symm
        _ = (1 + lam ω) ^ s := by congr 1; ring
    have heq : (1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α * u ω) ^ 2 =
        ((1 + lam ω) ^ (s - 2 * α) * (lam ω ^ α) ^ 2) * (u ω) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hmul_le (sq_nonneg (u ω))
