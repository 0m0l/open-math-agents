import OMAStatements.S_mo_196411
import Mathlib

open scoped Pointwise

namespace OMA_Helpers

theorem ball_vol (n : ℕ) (t : ℝ) (ht : 0 < t) :
    MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) t) =
      t ^ n * MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) 1) := by
  have h := MeasureTheory.Measure.addHaar_ball_of_pos
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)) 0 ht
  simp only [MeasureTheory.Measure.real]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

theorem part1 (n : ℕ) (E F G : Set (Fin n → ℝ)) (lam : ℝ) (hl : 0 < lam) :
      MeasureTheory.volume (symmDiff E F) = MeasureTheory.volume (symmDiff F E) ∧
      MeasureTheory.volume (symmDiff E G) ≤
        MeasureTheory.volume (symmDiff E F) + MeasureTheory.volume (symmDiff F G) ∧
      MeasureTheory.volume (symmDiff (lam • E) (lam • F)) =
        ENNReal.ofReal (lam ^ n) * MeasureTheory.volume (symmDiff E F) := by
  refine ⟨by rw [symmDiff_comm], ?_, ?_⟩
  · exact MeasureTheory.measure_symmDiff_le E F G
  · rw [← Set.smul_set_symmDiff₀ hl.ne', MeasureTheory.Measure.addHaar_smul]
    simp [abs_of_pos hl]

theorem part3 (n : ℕ) (r : ℝ) (hn : 1 ≤ n) (hr : 0 < r) :
      let w : ℝ := MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) 1)
      MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) r) = r ^ n * w ∧
      HasDerivAt (fun t : ℝ => MeasureTheory.volume.real (Metric.ball (0 : Fin n → ℝ) t))
        ((n : ℝ) * r ^ (n - 1) * w) r ∧
      ((n : ℝ) * r ^ (n - 1) * w) / (r ^ n * w) ^ (((n : ℝ) - 1) / (n : ℝ)) =
        (n : ℝ) * w ^ (1 / (n : ℝ)) := by
  intro w
  have hw : 0 < w := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (Metric.measure_ball_pos _ _ one_pos).ne'
    · exact MeasureTheory.measure_ball_lt_top.ne
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨ball_vol n r hr, ?_, ?_⟩
  · refine ((hasDerivAt_pow n r).mul_const w).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with t ht
    exact ball_vol n t ht
  · have h1 : (r ^ n * w) ^ (((n : ℝ) - 1) / (n : ℝ)) =
        r ^ (n - 1) * w ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hw.le, ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le,
        ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn]
      congr 2
      field_simp
      simp
    have h2 : w ^ (1 / (n : ℝ)) * w ^ (((n : ℝ) - 1) / (n : ℝ)) = w := by
      rw [← Real.rpow_add hw]
      have : 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) = 1 := by field_simp; ring
      rw [this, Real.rpow_one]
    rw [h1, div_eq_iff (by positivity)]
    calc (n : ℝ) * r ^ (n - 1) * w
        = (n : ℝ) * r ^ (n - 1) * (w ^ (1 / (n : ℝ)) * w ^ (((n : ℝ) - 1) / (n : ℝ))) := by rw [h2]
      _ = _ := by ring

theorem part4 (n : ℕ) (C r0 : ℝ) (V : ℝ → ℝ) (hn : 1 ≤ n) (hC : 0 < C)
      (hc : ContinuousOn V (Set.Icc 0 r0))
      (hd : ∀ r ∈ Set.Ioo 0 r0, DifferentiableAt ℝ V r)
      (hp : ∀ r ∈ Set.Ioo 0 r0, 0 < V r)
      (h0 : 0 ≤ V 0)
      (hi : ∀ r ∈ Set.Ioo 0 r0, (V r) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ C * deriv V r) :
      ∀ r ∈ Set.Ioo 0 r0, (r / ((n : ℝ) * C)) ^ n ≤ V r := by
  intro r hr
  have hn0 : (0 : ℝ) < n := by positivity
  have hder : ∀ x ∈ Set.Ioo 0 r0, HasDerivAt (fun t => V t ^ (1 / (n : ℝ)) - t / ((n : ℝ) * C))
      (deriv V x * (1 / (n : ℝ)) * V x ^ (1 / (n : ℝ) - 1) - 1 / ((n : ℝ) * C)) x := by
    intro x hx
    exact ((hd x hx).hasDerivAt.rpow_const (Or.inl (hp x hx).ne')).sub
      ((hasDerivAt_id x).div_const _)
  have hsub : Set.Icc 0 r ⊆ Set.Icc 0 r0 := Set.Icc_subset_Icc_right hr.2.le
  have hmono : MonotoneOn (fun t => V t ^ (1 / (n : ℝ)) - t / ((n : ℝ) * C)) (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
    · refine ((hc.mono hsub).rpow_const (fun x _ => Or.inr (by positivity))).sub ?_
      exact (continuous_id.div_const _).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hder x ⟨hx.1, hx.2.trans hr.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioo 0 r0 := ⟨hx.1, hx.2.trans hr.2⟩
      rw [(hder x hx').deriv]
      have hv := hp x hx'
      have h1 : V x ^ (((n : ℝ) - 1) / (n : ℝ)) * V x ^ (1 / (n : ℝ) - 1) = 1 := by
        rw [← Real.rpow_add hv]
        have : ((n : ℝ) - 1) / (n : ℝ) + (1 / (n : ℝ) - 1) = 0 := by field_simp; ring
        rw [this, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_right (hi x hx') (Real.rpow_nonneg hv.le (1 / (n : ℝ) - 1))
      rw [h1] at h2
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ _ := h2
        _ = _ := by field_simp
  have h := hmono (Set.left_mem_Icc.2 hr.1.le) (Set.right_mem_Icc.2 hr.1.le) hr.1.le
  have h00 : 0 ≤ V 0 ^ (1 / (n : ℝ)) := Real.rpow_nonneg h0 _
  have h3 : r / ((n : ℝ) * C) ≤ V r ^ (1 / (n : ℝ)) := by
    simp only [zero_div, sub_zero] at h
    linarith
  have hr1 := hr.1
  calc (r / ((n : ℝ) * C)) ^ n ≤ (V r ^ (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) h3 n
    _ = V r := by
        rw [one_div]
        exact Real.rpow_inv_natCast_pow (hp r hr).le (by omega)

theorem part5 (C B alpha : ℝ) (U : ℕ → ℝ) (hC : 0 < C) (hB : 1 < B) (ha : 0 < alpha)
      (hU : ∀ k : ℕ, 0 ≤ U k)
      (hs : ∀ k : ℕ, U (k + 1) ≤ C * B ^ k * (U k) ^ (1 + alpha))
      (h0 : U 0 ≤ C ^ (-1 / alpha) * B ^ (-1 / alpha ^ 2)) :
      (∀ k : ℕ, U k ≤ B ^ (-(k : ℝ) / alpha) * U 0) ∧
      Filter.Tendsto U Filter.atTop (nhds 0) := by
  have hB0 : 0 < B := by linarith
  have key : U 0 ^ alpha ≤ C⁻¹ * B ^ (-1 / alpha) := by
    refine (Real.rpow_le_rpow (hU 0) h0 ha.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
      ← Real.rpow_mul hB0.le, ← Real.rpow_neg_one C]
    congr 2 <;> field_simp
  have hb : ∀ k : ℕ, U k ≤ B ^ (-(k : ℝ) / alpha) * U 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : (B ^ (-(k : ℝ) / alpha) * U 0) ^ (1 + alpha) =
          B ^ (-(k : ℝ) / alpha - k) * (U 0 * U 0 ^ alpha) := by
        rw [Real.mul_rpow (by positivity) (hU 0), ← Real.rpow_mul hB0.le,
          Real.rpow_add' (hU 0) (by positivity), Real.rpow_one]
        congr 2
        field_simp
        ring
      have e2 : B ^ k * B ^ (-(k : ℝ) / alpha - k) = B ^ (-(k : ℝ) / alpha) := by
        rw [← Real.rpow_natCast B k, ← Real.rpow_add hB0]
        congr 1
        ring
      have e3 : B ^ (-((k + 1 : ℕ) : ℝ) / alpha) = B ^ (-(k : ℝ) / alpha) * B ^ (-1 / alpha) := by
        rw [← Real.rpow_add hB0]
        congr 1
        push_cast
        ring
      have hU0 := hU 0
      calc U (k + 1) ≤ C * B ^ k * (U k) ^ (1 + alpha) := hs k
        _ ≤ C * B ^ k * (B ^ (-(k : ℝ) / alpha) * U 0) ^ (1 + alpha) := by
            have := Real.rpow_le_rpow (hU k) ih (by positivity : 0 ≤ 1 + alpha)
            gcongr
        _ = C * (B ^ k * B ^ (-(k : ℝ) / alpha - k)) * U 0 * U 0 ^ alpha := by rw [e1]; ring
        _ = C * B ^ (-(k : ℝ) / alpha) * U 0 * U 0 ^ alpha := by rw [e2]
        _ ≤ C * B ^ (-(k : ℝ) / alpha) * U 0 * (C⁻¹ * B ^ (-1 / alpha)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by rw [e3]; field_simp
  refine ⟨hb, squeeze_zero hU hb ?_⟩
  have hq : ∀ k : ℕ, B ^ (-(k : ℝ) / alpha) = (B ^ (-1 / alpha)) ^ k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    congr 1
    ring
  simp only [hq]
  have hlt : B ^ (-1 / alpha) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hB (div_neg_of_neg_of_pos (by norm_num) ha)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const (U 0)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_196411.main := by
  refine ⟨OMA_Helpers.part1, ?_, OMA_Helpers.part3, ?_, OMA_Helpers.part5, ?_⟩
  · intro n Lam r0 rho P_E P_F v hn hr hv h
    refine ⟨?_, fun r => by rw [lt_div_iff₀ hr, mul_comm]⟩
    have e : rho ^ (1 - (n : ℤ)) = rho * rho ^ (-(n : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ hr.ne', zpow_one]
    have hp : 0 ≤ rho ^ (1 - (n : ℤ)) := by positivity
    have := mul_le_mul_of_nonneg_left h hp
    refine this.trans_eq ?_
    rw [e]
    ring
  · intro n C r0 V hn hC _ hc hd hp h0 hi
    exact OMA_Helpers.part4 n C r0 V hn hC hc hd hp h0 hi
  · intro a b Lam hab
    have h : MeasureTheory.volume.real (symmDiff (Set.Ioo a b) ∅) = b - a := by
      rw [← Set.bot_eq_empty, symmDiff_bot, Real.volume_real_Ioo_of_le hab.le]
    rw [h, zero_add, div_le_iff₀ (sub_pos.2 hab)]
