import OMAStatements.S_arxiv_2304_08367
import Mathlib

open OMA.S_arxiv_2304_08367

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08367.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p N hp1 hp2 hN
    have hp_pos : 0 < p := by linarith
    have hN_pos : 0 < N := by linarith
    have h12 : 1 - 2 / p ≤ 0 := by
      have : 1 ≤ 2 / p := (one_le_div hp_pos).mpr hp2
      linarith
    have hmax : max (0 : ℝ) (1 - 2 / p) = 0 := max_eq_left h12
    refine ⟨hmax, ?_, ?_⟩
    · dsimp only
      rw [hmax, sub_zero]
      have hpow1 : (2 / N) ^ (-1 : ℝ) = N / 2 := by
        rw [Real.rpow_neg_one, inv_div]
      refine ⟨by norm_num, by norm_num, by positivity, by ring, hpow1, by rw [hpow1]; linarith⟩
    · dsimp only
      rw [hmax, sub_zero]
      have hpow2 : (2 / N) ^ (-(1 / 2 : ℝ)) = Real.sqrt (N / 2) := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
      have hle_sq : Real.sqrt (N / 2) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
      refine ⟨by norm_num, by norm_num, by positivity, by ring,
        by have h1 : 0 < 1 / N := div_pos one_pos hN_pos; linarith,
        hpow2, by rw [hpow2]; exact hle_sq⟩
  · intro E _ _ _ B M R a g hM hR hB hK hg
    let Φ : E → E := fun w => g + B a w + B w a + B w w
    let S : Set E := Metric.closedBall (0 : E) R
    have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
    have hclosed : IsClosed S := Metric.isClosed_closedBall
    have hcomplete : IsComplete S := hclosed.isComplete
    have hmaps : Set.MapsTo Φ S S := by
      intro w hw
      have hwn : ‖w‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw
      have h1 : ‖B a w‖ ≤ M * ‖a‖ * R :=
        (hB a w).trans (mul_le_mul_of_nonneg_left hwn (mul_nonneg hM (norm_nonneg a)))
      have h2 : ‖B w a‖ ≤ M * R * ‖a‖ :=
        (hB w a).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwn hM) (norm_nonneg a))
      have h3 : ‖B w w‖ ≤ M * R * R :=
        (hB w w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hwn hM) hwn (norm_nonneg w)
          (mul_nonneg hM hR.le))
      have hquad : M * ‖a‖ * R + M * R * ‖a‖ + M * R * R ≤ R / 2 := by
        have hstep : M * ‖a‖ * R + M * R * ‖a‖ + M * R * R ≤ 2 * M * (‖a‖ + R) * R := by
          have : 0 ≤ M * R * R := by positivity
          nlinarith
        nlinarith
      have hnorm : ‖Φ w‖ ≤ R := by
        calc ‖g + B a w + B w a + B w w‖
            ≤ ‖g + B a w + B w a‖ + ‖B w w‖ := norm_add_le _ _
          _ ≤ (‖g + B a w‖ + ‖B w a‖) + ‖B w w‖ := by linarith [norm_add_le (g + B a w) (B w a)]
          _ ≤ (‖g‖ + ‖B a w‖ + ‖B w a‖) + ‖B w w‖ := by linarith [norm_add_le g (B a w)]
          _ ≤ R / 2 + (M * ‖a‖ * R + M * R * ‖a‖ + M * R * R) := by linarith
          _ ≤ R := by linarith
      simpa [S, Metric.mem_closedBall, dist_zero_right] using hnorm
    have hdiff : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ‖Φ w₁ - Φ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂
      have h1n : ‖w₁‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw₁
      have h2n : ‖w₂‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw₂
      have heq : Φ w₁ - Φ w₂ =
          B a (w₁ - w₂) + B (w₁ - w₂) a + B w₁ (w₁ - w₂) + B (w₁ - w₂) w₂ := by
        simp only [Φ, map_sub, ContinuousLinearMap.sub_apply]
        abel
      have hb1 : ‖B a (w₁ - w₂)‖ ≤ M * ‖a‖ * ‖w₁ - w₂‖ := hB a (w₁ - w₂)
      have hb2 : ‖B (w₁ - w₂) a‖ ≤ M * ‖a‖ * ‖w₁ - w₂‖ := by
        calc ‖B (w₁ - w₂) a‖ ≤ M * ‖w₁ - w₂‖ * ‖a‖ := hB (w₁ - w₂) a
          _ = M * ‖a‖ * ‖w₁ - w₂‖ := by ring
      have hb3 : ‖B w₁ (w₁ - w₂)‖ ≤ M * R * ‖w₁ - w₂‖ :=
        (hB w₁ (w₁ - w₂)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1n hM) (norm_nonneg _))
      have hb4 : ‖B (w₁ - w₂) w₂‖ ≤ M * R * ‖w₁ - w₂‖ := by
        calc ‖B (w₁ - w₂) w₂‖ ≤ M * ‖w₁ - w₂‖ * ‖w₂‖ := hB (w₁ - w₂) w₂
          _ ≤ M * ‖w₁ - w₂‖ * R :=
              mul_le_mul_of_nonneg_left h2n (mul_nonneg hM (norm_nonneg _))
          _ = M * R * ‖w₁ - w₂‖ := by ring
      rw [heq]
      calc ‖B a (w₁ - w₂) + B (w₁ - w₂) a + B w₁ (w₁ - w₂) + B (w₁ - w₂) w₂‖
          ≤ ‖B a (w₁ - w₂) + B (w₁ - w₂) a + B w₁ (w₁ - w₂)‖ + ‖B (w₁ - w₂) w₂‖ := norm_add_le _ _
        _ ≤ (‖B a (w₁ - w₂) + B (w₁ - w₂) a‖ + ‖B w₁ (w₁ - w₂)‖) + ‖B (w₁ - w₂) w₂‖ := by
            linarith [norm_add_le (B a (w₁ - w₂) + B (w₁ - w₂) a) (B w₁ (w₁ - w₂))]
        _ ≤ (‖B a (w₁ - w₂)‖ + ‖B (w₁ - w₂) a‖ + ‖B w₁ (w₁ - w₂)‖) + ‖B (w₁ - w₂) w₂‖ := by
            linarith [norm_add_le (B a (w₁ - w₂)) (B (w₁ - w₂) a)]
        _ ≤ (2 * M * (‖a‖ + R)) * ‖w₁ - w₂‖ := by linarith
        _ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    let f : S → S := hmaps.restrict Φ S S
    have hcontr : ContractingWith (1 / 2 : NNReal) f := by
      refine ⟨by norm_num, ?_⟩
      intro x y
      have hx : (x : E) ∈ S := x.2
      have hy : (y : E) ∈ S := y.2
      have hd := hdiff x hx y hy
      rw [edist_dist, edist_dist]
      calc ENNReal.ofReal (dist (f x) (f y))
          = ENNReal.ofReal ‖Φ x - Φ y‖ := by simp [f, Subtype.dist_eq, dist_eq_norm]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖(x : E) - y‖) := ENNReal.ofReal_le_ofReal hd
        _ = (1 / 2 : NNReal) * ENNReal.ofReal (dist x y) := by
            rw [ENNReal.ofReal_mul (by norm_num), Subtype.dist_eq, dist_eq_norm]
            congr 1
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num
    let w₀ : S := ⟨0, Metric.mem_closedBall_self hR.le⟩
    have : Nonempty S := ⟨w₀⟩
    have : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr hcomplete
    let wfix : S := hcontr.fixedPoint f
    have hfix_eq : Φ wfix = wfix := congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
    refine ⟨wfix.1, ⟨wfix.2, hfix_eq.symm⟩, ?_⟩
    rintro w ⟨hwS, hweq⟩
    have hfp : Function.IsFixedPt f ⟨w, hwS⟩ := Subtype.ext hweq.symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hfp)
  · intro δ c C hδ hc hC
    let B : ℝ := max (2 * (C * δ + C * δ ^ 3) / (c * δ ^ 2)) ((C * δ + C * δ ^ 3) / (C * δ ^ 2))
    refine ⟨Nat.ceil (B ^ 2) + 1, fun N hN u1 u2 w hu1_0 hu1 hu2_lo hu2_hi hw_0 hw => ?_⟩
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hN_real : B ^ 2 < (N : ℝ) := by
      have h1 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hsqrt_gt : B < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq hB_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) hN_real
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := lt_trans hB_pos hsqrt_gt
    have h1_lt : C * δ / Real.sqrt N + C * δ ^ 3 / Real.sqrt N < c * δ ^ 2 / 2 := by
      have hB1 : 2 * (C * δ + C * δ ^ 3) / (c * δ ^ 2) < Real.sqrt (N : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hsqrt_gt
      have hmul : 2 * (C * δ + C * δ ^ 3) < c * δ ^ 2 * Real.sqrt (N : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < c * δ ^ 2)).mp hB1
        linarith
      rw [← add_div, div_lt_iff₀ hsqrt_pos]
      linarith
    have h2_lt : C * δ / Real.sqrt N + C * δ ^ 3 / Real.sqrt N < C * δ ^ 2 := by
      have hB2 : (C * δ + C * δ ^ 3) / (C * δ ^ 2) < Real.sqrt (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hsqrt_gt
      have hmul : C * δ + C * δ ^ 3 < C * δ ^ 2 * Real.sqrt (N : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < C * δ ^ 2)).mp hB2
        linarith
      rw [← add_div, div_lt_iff₀ hsqrt_pos]
      linarith
    constructor <;> linarith
