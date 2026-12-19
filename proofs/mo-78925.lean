import OMAStatements.S_mo_78925
import Mathlib

-- Problem: mo-78925
-- Upstream: https://mathoverflow.net/questions/78925
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_78925
open Real MeasureTheory Filter Topology OMA.S_mo_78925

noncomputable def d (t : ℝ) (n : ℕ) := exp (-((n : ℝ) + 1)^2 * t)

lemma ds {t : ℝ} (ht : 0 < t) : Summable (d t) := by
  apply Summable.of_nonneg_of_le (fun n => (exp_pos _).le) _
    (summable_geometric_of_lt_one (exp_pos (-t)).le (by simpa using ht))
  intro n
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  rw [mul_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) ht.le

noncomputable def a (t : ℝ) (k : ℕ) := d t (2*k) / (2*(k : ℝ)+1)

noncomputable def mass (t : ℝ) := ∫ y in (0:ℝ)..π, kernel π t (π/2) y

lemma asum {t : ℝ} (ht : 0 < t) : Summable (a t) := by
    refine Summable.of_nonneg_of_le (fun k => by unfold a d; positivity) ?_
      ((ds ht).comp_injective (show Function.Injective (fun k : ℕ => 2*k) by
        intro i j h; dsimp at h; omega))
    intro k
    exact div_le_self (exp_pos _).le (by simp)

lemma series {t : ℝ} (ht : 0 < t) :
    mass t = 2 / π * (2 * ∑' k : ℕ, (-1 : ℝ)^k * a t k) := by
  let F := fun (n : ℕ) (y : ℝ) =>
    d t n * sin ((n+1 : ℝ)*(π/2)) * sin ((n+1 : ℝ)*y)
  let μ := volume.restrict (Set.Ioc (0:ℝ) π)
  have hi : ∀ n, Integrable (F n) μ := fun n =>
    (show Continuous (F n) by unfold F; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable (fun n => ∫ y, ‖F n y‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) ?_
      ((ds ht).mul_right (volume.real (Set.Ioc 0 π)))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (μ := μ) (f := fun y => ‖F n y‖)
      (fun y => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    intro y _
    unfold F
    simp only [abs_abs, norm_mul, Real.norm_eq_abs, abs_of_pos (show 0 < d t n from exp_pos _)]
    refine le_trans (mul_le_of_le_one_right ?_ (abs_sin_le_one _)) ?_
    · exact mul_nonneg (exp_pos _).le (abs_nonneg _)
    exact
      (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _))
  unfold mass kernel
  simp only [if_pos ht, div_self pi_ne_zero, mul_one]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le]
  change 2 / π * (∫ y, ∑' n, F n y ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  congr 1
  have calcF (n : ℕ) : (∫ y, F n y ∂μ) =
      d t n * sin ((n+1 : ℝ)*(π/2)) * ((n+1 : ℝ)⁻¹ * (1 - (-1 : ℝ)^(n+1))) := by
    unfold μ F
    rw [← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left sin (by positivity), integral_sin,
      mul_zero, cos_zero, smul_eq_mul, ← Nat.cast_succ, cos_nat_mul_pi]
  have ha := asum ht
  have he : HasSum (fun k : ℕ => ∫ y, F (2*k) y ∂μ)
      (2 * ∑' k : ℕ, (-1 : ℝ)^k * a t k) := by
    refine (ha.alternating.hasSum.mul_left 2).congr_fun ?_
    intro k
    rw [calcF, pow_succ, pow_mul]
    push_cast
    rw [show (2*(k:ℝ)+1)*(π/2) = k*π + π/2 by ring, sin_add, cos_nat_mul_pi,
      sin_pi_div_two, cos_pi_div_two]
    unfold a
    norm_num
    ring
  have ho : HasSum (fun k : ℕ => ∫ y, F (2*k+1) y ∂μ) 0 := by
    refine (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).congr_fun ?_
    intro k
    rw [calcF, pow_succ, pow_succ, pow_mul]
    norm_num
  simpa using (HasSum.even_add_odd (f := fun n => ∫ y, F n y ∂μ) he ho).tsum_eq

lemma bounds {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    2 / π * (2 * (1/6)) ≤ mass t ∧ mass t ≤ 2 / π * (2 * 1) := by
  have anti : Antitone (a t) := by
    intro i j hij
    unfold a d
    push_cast
    gcongr
  have h := (asum ht).tendsto_alternating_series_tsum
  have lo := anti.alternating_series_le_tendsto h 1
  have up := anti.tendsto_le_alternating_series h 0
  norm_num [Finset.sum_range_succ, show a t 0 = exp (-t) by norm_num [a,d], show a t 1 = exp (-(9*t)) / 3 by norm_num [a,d] ] at lo up
  rw [series ht]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith [add_one_le_exp (-t), exp_le_one_iff.mpr (show -(9*t) ≤ 0 by linarith)]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact up.trans (exp_le_one_iff.mpr (by linarith))

lemma compare {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/2) :
    ‖mass u‖ ≤ 6 * ‖mass v‖ := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [mass, kernel]
  have h := bounds hu (huv.trans hv)
  have g := bounds (hu.trans_le huv) hv
  have hp : 0 ≤ 2 / π * (2 * (1/6)) := by positivity
  rw [Real.norm_of_nonneg (hp.trans h.1), Real.norm_of_nonneg (hp.trans g.1)]
  linarith [h.2, g.1]

end OMA.Aux_mo_78925

open OMA.Aux_mo_78925 Real MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78925.main) := by
  intro h
  obtain ⟨f, hf⟩ := h π pi_pos (π/2) (by positivity) (by linarith [pi_pos])
  let G := fun t s : ℝ => f s * mass (t-s)
  have eq (t : ℝ) (ht : 0 < t) : (∫ s in (0:ℝ)..t, G t s) = 1 := by
    simpa only [G, mass, intervalIntegral.integral_const_mul] using hf t ht
  have hi (t : ℝ) (ht : 0 < t) : IntervalIntegrable (G t) volume 0 t :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [eq t ht]; norm_num)
  let B := fun s => 6 * ‖G (1/2) s‖
  have hb : IntervalIntegrable B volume 0 (1/2) :=
    (hi (1/2) (by norm_num)).norm.const_mul 6
  have hc : ContinuousWithinAt (fun t => ∫ s in (0:ℝ)..t, B s) (Set.Icc 0 (1/2)) 0 :=
    intervalIntegral.continuousWithinAt_primitive (by simp) (by norm_num; exact hb)
  have lim : Tendsto (fun t => ∫ s in (0:ℝ)..t, B s) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_of_mem
      (show Set.Icc (0:ℝ) (1/2) ∈ 𝓝[>] 0 from
        mem_of_superset (Ioc_mem_nhdsGT (by norm_num)) Set.Ioc_subset_Icc_self))
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) (1/2) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, ht'⟩ := (ev.and (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hbt : IntervalIntegrable B volume 0 t := hb.mono_set (by
    rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact Set.Icc_subset_Icc_right ht.2)
  have hh : ‖∫ s in (0:ℝ)..t, G t s‖ ≤ ∫ s in (0:ℝ)..t, B s := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans
      (intervalIntegral.integral_mono_on ht.1.le (hi t ht.1).norm hbt ?_)
    intro s hs
    unfold B G
    rw [norm_mul, norm_mul, mul_left_comm (6:ℝ)]
    exact mul_le_mul_of_nonneg_left (compare (sub_nonneg.mpr hs.2)
      (by linarith [ht.2]) (sub_le_self _ hs.1)) (norm_nonneg _)
  rw [eq t ht.1, norm_one] at hh
  exact ht'.not_ge hh
