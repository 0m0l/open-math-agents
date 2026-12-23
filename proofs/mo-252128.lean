import OMAStatements.S_mo_252128
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: Decay, boundedness, and expectation of the GBM time change (MathOverflow 252128)
-- Credit: @yhay81

open OMA.S_mo_252128 in
theorem OMA.solution : type_of% @OMA.S_mo_252128.main := by
  intro v₀ α ρ B hα hρ1 hρ2 hBcont hBslln
  let v : ℝ → ℝ := fun t => v₀ * Real.exp (-α ^ 2 * t / 2 + α * B t)
  let τ : ℝ → ℝ := fun t => (1 - ρ ^ 2) * ∫ s in (0 : ℝ)..t, (v s) ^ 2
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hv_cont : Continuous v :=
    continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul continuous_id).div_const 2).add (continuous_const.mul hBcont)))
  have hev : ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → -α ^ 2 * t / 2 + α * B t ≤ -(α ^ 2 / 4) * t := by
    have hε : 0 < |α| / 4 := by positivity
    rw [Metric.tendsto_atTop] at hBslln
    rcases hBslln (|α| / 4) hε with ⟨T₀, hT₀⟩
    refine ⟨max T₀ 1, by positivity, fun t ht => ?_⟩
    have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht_pos : 0 < t := by linarith
    have h1 : |B t| / t < |α| / 4 := by
      have := hT₀ t htT₀
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos] at this
      exact this
    have hmul : |α * B t| ≤ (α ^ 2 / 4) * t := by
      have h2 : |B t| ≤ (|α| / 4) * t := by
        have := (div_lt_iff₀ ht_pos).mp h1
        linarith
      calc |α * B t| = |α| * |B t| := abs_mul α (B t)
        _ ≤ |α| * ((|α| / 4) * t) := mul_le_mul_of_nonneg_left h2 (abs_nonneg α)
        _ = (α ^ 2 / 4) * t := by rw [← mul_assoc, mul_div_assoc', ← sq, sq_abs]
    have hBt_le : α * B t ≤ (α ^ 2 / 4) * t := le_trans (le_abs_self _) hmul
    linarith
  rcases hev with ⟨T, hT0, hT⟩
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds 0) := by
    have hbound_tendsto : Filter.Tendsto (fun t : ℝ => |v₀| * Real.exp (-(α ^ 2 / 4) * t))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ => -(α ^ 2 / 4) * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(α ^ 2 / 4) * t))
          Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul |v₀|
    refine squeeze_zero_norm' ?_ hbound_tendsto
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    simp only [v, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hT t ht)) (abs_nonneg v₀)
  have hτ_bdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → τ t ≤ M := by
    have hTail : ∀ t : ℝ, T ≤ t →
        ∫ s in T..t, (v s) ^ 2 ≤ 2 * v₀ ^ 2 / α ^ 2 := by
      intro t ht
      have hle_int : ∫ s in T..t, (v s) ^ 2 ≤
          ∫ s in T..t, v₀ ^ 2 * Real.exp (-(α ^ 2 / 2) * s) := by
        refine intervalIntegral.integral_mono_on ht
          ((hv_cont.pow 2).intervalIntegrable T t)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable T t)
          fun s hs => ?_
        have hTs : T ≤ s := hs.1
        have hsq : (v s) ^ 2 = v₀ ^ 2 * Real.exp (2 * (-α ^ 2 * s / 2 + α * B s)) := by
          simp only [v, mul_pow, ← Real.exp_nat_mul]
          norm_num
        rw [hsq]
        have hexp_le : 2 * (-α ^ 2 * s / 2 + α * B s) ≤ -(α ^ 2 / 2) * s := by
          linarith [hT s hTs]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (sq_nonneg v₀)
      have hFTC : ∫ s in T..t, v₀ ^ 2 * Real.exp (-(α ^ 2 / 2) * s) =
          (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) -
          (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * T) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * s))
          (fun s _ => ?_)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable T t)
        have hlin : HasDerivAt (fun s : ℝ => -(α ^ 2 / 2) * s) (-(α ^ 2 / 2)) s := by
          simpa using (hasDerivAt_id' s).const_mul (-(α ^ 2 / 2))
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(α ^ 2 / 2) * s))
            (Real.exp (-(α ^ 2 / 2) * s) * -(α ^ 2 / 2)) s := hlin.exp
        have hmul := hexp.const_mul (-2 * v₀ ^ 2 / α ^ 2)
        have hval : (-2 * v₀ ^ 2 / α ^ 2) * (Real.exp (-(α ^ 2 / 2) * s) * -(α ^ 2 / 2)) =
            v₀ ^ 2 * Real.exp (-(α ^ 2 / 2) * s) := by
          field_simp [hα2.ne']
        simpa only [hval] using hmul
      have hexpT : Real.exp (-(α ^ 2 / 2) * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hexpt : 0 ≤ Real.exp (-(α ^ 2 / 2) * t) := (Real.exp_pos _).le
      have hbound : (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) -
          (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * T) ≤ 2 * v₀ ^ 2 / α ^ 2 := by
        have hcoeff : 0 ≤ 2 * v₀ ^ 2 / α ^ 2 := by positivity
        have h1 : (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) ≤ 0 := by
          have : -(2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) ≤ 0 := by nlinarith
          have heq : (-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) =
              -(2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * t) := by ring
          linarith
        have h2 : (2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * T) ≤ 2 * v₀ ^ 2 / α ^ 2 := by
          nlinarith
        have h3 : -((-2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * T)) =
            (2 * v₀ ^ 2 / α ^ 2) * Real.exp (-(α ^ 2 / 2) * T) := by ring
        linarith
      linarith
    refine ⟨(1 - ρ ^ 2) * ((∫ s in (0 : ℝ)..T, (v s) ^ 2) + 2 * v₀ ^ 2 / α ^ 2), fun t ht0 => ?_⟩
    simp only [τ]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt h1ρ)
    by_cases htT : t ≤ T
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hv_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := t))
        ((hv_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) (a := t) (b := T))
      simp only [Pi.pow_apply] at hsplit
      have hnonneg : 0 ≤ ∫ s in t..T, (v s) ^ 2 :=
        intervalIntegral.integral_nonneg htT fun s _ => sq_nonneg (v s)
      have hpos2 : 0 ≤ 2 * v₀ ^ 2 / α ^ 2 := by positivity
      linarith
    · push Not at htT
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hv_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := T))
        ((hv_cont.pow 2).intervalIntegrable (μ := MeasureTheory.volume) (a := T) (b := t))
      simp only [Pi.pow_apply] at hsplit
      linarith [hTail t (le_of_lt htT)]
  refine ⟨hv_tendsto, hτ_bdd, ?_⟩
  intro t
  have hsimp : (fun s : ℝ => v₀ ^ 2 * Real.exp (-α ^ 2 * s) * Real.exp (2 * α ^ 2 * s)) =
      (fun s : ℝ => v₀ ^ 2 * Real.exp (α ^ 2 * s)) := by
    funext s
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hsimp]
  have hFTC : ∫ s in (0 : ℝ)..t, v₀ ^ 2 * Real.exp (α ^ 2 * s) =
      (v₀ ^ 2 / α ^ 2) * Real.exp (α ^ 2 * t) - (v₀ ^ 2 / α ^ 2) * Real.exp (α ^ 2 * 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (v₀ ^ 2 / α ^ 2) * Real.exp (α ^ 2 * s))
      (fun s _ => ?_)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
    have hlin : HasDerivAt (fun s : ℝ => α ^ 2 * s) (α ^ 2) s := by
      simpa using (hasDerivAt_id' s).const_mul (α ^ 2)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (α ^ 2 * s))
        (Real.exp (α ^ 2 * s) * α ^ 2) s := hlin.exp
    have hmul := hexp.const_mul (v₀ ^ 2 / α ^ 2)
    have hval : (v₀ ^ 2 / α ^ 2) * (Real.exp (α ^ 2 * s) * α ^ 2) =
        v₀ ^ 2 * Real.exp (α ^ 2 * s) := by
      field_simp [hα2.ne']
    simpa only [hval] using hmul
  rw [hFTC]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring
