import OMAStatements.S_arxiv_2304_08367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08367.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p N hp1 hp2 hN
    have hm : max (0 : ℝ) (1 - 2 / p) = 0 := by
      apply max_eq_left
      have : 1 ≤ 2 / p := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hN0 : 0 < N := by linarith
    have h2 : (0:ℝ) < 2 / N := by positivity
    have e : (2 / N : ℝ) = 1/N + 1/N := by ring
    have a1 : (2 / N : ℝ) ^ (-(1:ℝ)) = N / 2 := by
      rw [Real.rpow_neg_one, inv_div]
    have a2 : (2 / N : ℝ) ^ (-(1/2:ℝ)) = Real.sqrt (N/2) := by
      rw [Real.rpow_neg h2.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
    refine ⟨hm, ?_, ?_⟩
    · dsimp only
      rw [hm, sub_zero, a1]
      exact ⟨by norm_num, by norm_num, h2, e, rfl, by linarith⟩
    · dsimp only
      rw [hm, sub_zero, a2]
      exact ⟨by norm_num, by norm_num, h2, e, by rw [le_add_iff_nonneg_right]; positivity, rfl, Real.sqrt_le_sqrt (by linarith)⟩
  · intro E _ _ _ B M R a g hM hR hB hs hg
    set f : E → E := fun w => g + B a w + B w a + B w w with hf
    have hmaps : Set.MapsTo f (Metric.closedBall (0:E) R) (Metric.closedBall (0:E) R) := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw ⊢
      have h1 : ‖B a w‖ ≤ M * ‖a‖ * R :=
        (hB a w).trans (mul_le_mul_of_nonneg_left hw (by positivity))
      have h2 : ‖B w a‖ ≤ M * R * ‖a‖ :=
        (hB w a).trans (by gcongr)
      have h3 : ‖B w w‖ ≤ M * R * R :=
        (hB w w).trans (by gcongr)
      have h4 := norm_add_le (g + B a w + B w a) (B w w)
      have h5 := norm_add_le (g + B a w) (B w a)
      have h6 := norm_add_le g (B a w)
      have h7 := mul_le_mul_of_nonneg_right hs hR.le
      have h8 : 0 ≤ M * R * R := by positivity
      simp only [hf]
      nlinarith
    have hc : ContractingWith (1/2) (hmaps.restrict f _ _) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      rw [mem_closedBall_zero_iff] at hu hv
      change dist (f u) (f v) ≤ ((1/2 : NNReal) : ℝ) * dist u v
      rw [dist_eq_norm, dist_eq_norm]
      have e : f u - f v = B a (u - v) + B (u - v) a + B u (u - v) + B (u - v) v := by
        simp only [hf, map_sub, ContinuousLinearMap.sub_apply]
        abel
      rw [e]
      have h1 := hB a (u-v)
      have h2 := hB (u-v) a
      have h3 : ‖B u (u-v)‖ ≤ M * R * ‖u-v‖ := (hB _ _).trans (by gcongr)
      have h4 : ‖B (u-v) v‖ ≤ M * ‖u-v‖ * R := (hB _ _).trans (by gcongr)
      have h5 := norm_add_le (B a (u - v) + B (u - v) a + B u (u - v)) (B (u - v) v)
      have h6 := norm_add_le (B a (u - v) + B (u - v) a) (B u (u - v))
      have h7 := norm_add_le (B a (u - v)) (B (u - v) a)
      have h8 := mul_le_mul_of_nonneg_right hs (norm_nonneg (u-v))
      push_cast
      nlinarith
    have h0 : (0:E) ∈ Metric.closedBall (0:E) R := Metric.mem_closedBall_self hR.le
    obtain ⟨y, hy, hfy, -⟩ := ContractingWith.exists_fixedPoint' (f := f)
      Metric.isClosed_closedBall.isComplete hmaps hc h0 (edist_ne_top _ _)
    refine ⟨y, ⟨hy, hfy.symm⟩, ?_⟩
    rintro z ⟨hz, hze⟩
    have hz' : Function.IsFixedPt (hmaps.restrict f _ _) ⟨z, hz⟩ := Subtype.ext hze.symm
    have hy' : Function.IsFixedPt (hmaps.restrict f _ _) ⟨y, hy⟩ := Subtype.ext hfy
    exact congrArg Subtype.val (hc.fixedPoint_unique' hz' hy')
  · intro δ c C hδ hc hC
    set K := 2 * (C * δ + C * δ^3) / (c * δ^2) with hK
    have hK0 : 0 < K := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K^2)
    refine ⟨N₀, fun N hN u1 u2 w h1 h2 h3 h4 h5 h6 => ?_⟩
    have hNK : K^2 < (N:ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    have hs : K < Real.sqrt N := by
      rw [Real.lt_sqrt hK0.le]; exact hNK
    have hs0 : 0 < Real.sqrt N := hK0.trans hs
    have key : C * δ / Real.sqrt N + C * δ^3 / Real.sqrt N < c * δ^2 / 2 := by
      rw [← add_div, div_lt_iff₀ hs0]
      rw [hK, div_lt_iff₀ (by positivity)] at hs
      nlinarith
    have : c * δ^2 ≤ C * δ^2 := h3.trans h4
    have : 0 < c * δ^2 := by positivity
    constructor <;> linarith
