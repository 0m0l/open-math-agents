import OMAStatements.S_mo_398305
import Mathlib

-- Problem: two measure computations for parametrised semialgebraic sets (MathOverflow 398305)
-- Credit: @yhay81
-- Example 1: {x ∈ [0,1] : x^q ≤ t^p} = [0, t^(p/q)]. Example 2: by Tonelli, |S_t| is the integral
-- over x ∈ (0,1] of the slice length min 1 (t/x); it is t on (0,t] and ∫_t^1 t/x = t log (1/t).

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_398305.main := by
  refine ⟨?_, ?_⟩
  · intro p q t hq ht ht1
    set s := t ^ ((p : ℝ) / q) with hs
    have hs0 : 0 ≤ s := Real.rpow_nonneg ht.le _
    have hs1 : s ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
    have hsq : s ^ q = t ^ p := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
        div_mul_cancel₀ _ (by exact_mod_cast hq.ne'), Real.rpow_natCast]
    have hset : {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} = Set.Icc 0 s := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg]
      constructor
      · rintro ⟨⟨hx0, _⟩, hx⟩
        refine ⟨hx0, ?_⟩
        rw [← hsq] at hx
        exact (pow_le_pow_iff_left₀ hx0 hs0 hq.ne').1 hx
      · rintro ⟨hx0, hxs⟩
        refine ⟨⟨hx0, hxs.trans hs1⟩, ?_⟩
        rw [← hsq]
        exact pow_le_pow_left₀ hx0 hxs q
    rw [hset, Real.volume_Icc, sub_zero]
  · intro t ht ht1
    set S := {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} with hSdef
    have hS : MeasurableSet S := by
      have h1 : MeasurableSet {z : ℝ × ℝ | z.1 * z.2 ≤ t} :=
        measurableSet_le (by fun_prop) measurable_const
      have h2 : MeasurableSet ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
        measurableSet_Icc.prod measurableSet_Icc
      convert h2.inter h1 using 1
      ext z
      simp only [hSdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, and_assoc]
    have hsupp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → volume (Prod.mk x ⁻¹' S) = 0 := by
      intro x hx
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hx h.1
      rw [this, measure_empty]
    have hslice : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (min 1 (t / x)) := by
      intro x hx
      have : Prod.mk x ⁻¹' S = Set.Icc 0 (min 1 (t / x)) := by
        ext y
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
        rw [le_div_iff₀ hx.1, mul_comm y x]
        constructor
        · rintro ⟨_, ⟨h0, h1⟩, h2⟩
          exact ⟨h0, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩
          exact ⟨⟨hx.1.le, hx.2⟩, ⟨h0, h1⟩, h2⟩
      rw [this, Real.volume_Icc, sub_zero]
    rw [Measure.volume_eq_prod, Measure.prod_apply hS]
    rw [← setLIntegral_eq_of_support_subset (s := Set.Icc 0 1) ?_]
    swap
    · intro x hx
      by_contra hx'
      exact hx (hsupp x hx')
    rw [← setLIntegral_congr Ioc_ae_eq_Icc,
      setLIntegral_congr_fun measurableSet_Ioc (fun x hx => hslice x hx),
      ← Set.Ioc_union_Ioc_eq_Ioc ht.le ht1,
      lintegral_union measurableSet_Ioc
        (Set.disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2))]
    have e1 : ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (min 1 (t / x)) = ENNReal.ofReal t := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 1) (fun x hx => by
        rw [min_eq_left ((one_le_div hx.1).2 hx.2), ENNReal.ofReal_one])]
      simp [Real.volume_Ioc]
    have e2 : ∫⁻ x in Set.Ioc t 1, ENNReal.ofReal (min 1 (t / x)) =
        ENNReal.ofReal (t * Real.log (1 / t)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun x => ENNReal.ofReal (t / x))
        (fun x hx => by rw [min_eq_right ((div_le_one (ht.trans hx.1)).2 hx.1.le)])]
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← intervalIntegral.integral_of_le ht1]
        congr 1
        simp only [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht one_pos, one_div, one_mul]
      · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
        exact continuousOn_const.div continuousOn_id fun x hx => (ht.trans_le hx.1).ne'
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          div_nonneg ht.le (ht.le.trans hx.1.le)
    rw [e1, e2, ENNReal.ofReal_add ht.le
      (mul_nonneg ht.le (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ ht).2 ht1)))]
