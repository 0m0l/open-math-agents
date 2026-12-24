-- Agent: codex
-- Model: gpt-6.2-astra
-- Adapted from public batch PR #295812; original credit @bdolan02.
import OMAReductions.R_mo_224253_R1
import Mathlib

/-!
# Finite part of the two-dimensional Euler logarithm

This file proves `OMA.R_mo_224253_R1.H2`, the existence of the finite constant term in the
two-dimensional Euler logarithm expansion after subtracting the leading term and adding
`log n / 36`, following the saddle-point reduction in `reductions/mo-224253.R1.lean`
(outline by `@tewald2024`).

Using the Mercator series for `-log (1 - exp (-t))` and `t = amplitude 2 / n ^ (1 / 3)`,
the target expression decomposes into a Riemann sum `t * ∑' k, h ((k + 1) * t)` plus
`log ((1 - exp (-t)) / t) / 12 + log (amplitude 2) / 12`, where
`h u = 1 / (u * (2 * sinh u) ^ 2) - 1 / (4 * u ^ 3) + exp (-u) / (12 * u)` extends
continuously to `h 0 = -1 / 12` and satisfies `|h u| ≤ 1 / u ^ 3` for `u > 0`.
Hence the Riemann sum converges to `∫ u in Set.Ioi 0, h u` as `t → 0⁺`.
-/

section

open Filter MeasureTheory Set
open scoped Topology

private noncomputable def h (u : ℝ) : ℝ :=
  if u = 0 then -(1 / 12 : ℝ)
  else 1 / (u * (2 * Real.sinh u) ^ 2) - 1 / (4 * u ^ 3) + Real.exp (-u) / (12 * u)

private lemma h_of_pos {u : ℝ} (hu : 0 < u) :
    h u = 1 / (u * (2 * Real.sinh u) ^ 2) - 1 / (4 * u ^ 3) + Real.exp (-u) / (12 * u) := by
  simp [h, hu.ne']

private lemma h_abs_le {u : ℝ} (hu : 0 < u) : |h u| ≤ 1 / u ^ 3 := by
  rw [h_of_pos hu]
  have hs_ge : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu.le
  have hs_pos : 0 < Real.sinh u := lt_of_lt_of_le hu hs_ge
  have h1_pos : 0 < 1 / (u * (2 * Real.sinh u) ^ 2) := by positivity
  have h1_le : 1 / (u * (2 * Real.sinh u) ^ 2) ≤ 1 / (4 * u ^ 3) := by
    have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := by nlinarith
    have hden : 4 * u ^ 3 ≤ u * (2 * Real.sinh u) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hden
  have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h2_pos : 0 < Real.exp (-u) / (12 * u) := by positivity
  have h2_le : Real.exp (-u) / (12 * u) ≤ 1 / (6 * u ^ 3) := by
    rw [Real.exp_neg, div_eq_mul_inv, inv_mul_eq_div, div_eq_mul_inv,
      ← mul_inv, ← one_div]
    have hden : 6 * u ^ 3 ≤ 12 * u * Real.exp u := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hden
  have h4 : 1 / (4 * u ^ 3) ≤ 1 / u ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hu 3])
  have h6 : 1 / (6 * u ^ 3) ≤ 1 / u ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hu 3])
  rw [abs_le]
  constructor <;> linarith

private lemma sinh_approx {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.sinh u - (u + u ^ 3 / 6)| ≤ u ^ 5 / 100 := by
  have hpos := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1) (n := 5) (by norm_num)
  have hneg := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, abs_neg, abs_of_nonneg hu0] at hpos hneg
  norm_num at hpos hneg
  have hdiff : Real.sinh u - (u + u ^ 3 / 6) =
      ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)) -
       (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]
    ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub
    (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24))
    (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24))
  have hpos' : |Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)| ≤ u ^ 5 / 100 :=
    (congrArg abs (by ring)).le.trans (hpos.trans_eq (by ring))
  have hneg' : |Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24)| ≤ u ^ 5 / 100 :=
    (congrArg abs (by ring)).le.trans (hneg.trans_eq (by ring))
  linarith

private lemma h_sub_zero_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |h u - (-(1 / 12 : ℝ))| ≤ u := by
  rw [h_of_pos hu0]
  have hs_ge : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu0.le
  have hs_pos : 0 < Real.sinh u := lt_of_lt_of_le hu0 hs_ge
  have hsplit :
      (1 / (u * (2 * Real.sinh u) ^ 2) - 1 / (4 * u ^ 3) + Real.exp (-u) / (12 * u)) -
        (-(1 / 12 : ℝ)) =
      (3 * u ^ 2 - (3 - u ^ 2) * Real.sinh u ^ 2) / (12 * u ^ 3 * Real.sinh u ^ 2) +
        (Real.exp (-u) - (1 - u)) / (12 * u) := by
    field_simp
    ring
  rw [hsplit]
  have hexp := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0.le]; exact hu1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, abs_neg, abs_of_nonneg hu0.le] at hexp
  norm_num at hexp
  have hexp' : |Real.exp (-u) - (1 - u)| ≤ 3 / 4 * u ^ 2 :=
    (congrArg abs (by ring)).le.trans (hexp.trans_eq (by ring))
  have hpart2 : |(Real.exp (-u) - (1 - u)) / (12 * u)| ≤ u / 16 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * u)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 12 * u)]
    nlinarith
  set p := u + u ^ 3 / 6
  have hsp : |Real.sinh u - p| ≤ u ^ 5 / 100 := sinh_approx hu0.le hu1
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 2 * u := by
    dsimp [p]
    have : u ^ 3 ≤ u := by nlinarith
    linarith
  have hs_le : Real.sinh u ≤ 3 * u := by
    have h1 : Real.sinh u - p ≤ u ^ 5 / 100 := (abs_le.mp hsp).2
    have h2 : u ^ 5 ≤ u := by
      simpa using pow_le_pow_of_le_one hu0.le hu1 (by omega : 1 ≤ 5)
    linarith
  have hnum_split :
      3 * u ^ 2 - (3 - u ^ 2) * Real.sinh u ^ 2 =
      (u ^ 6 / 4 + u ^ 8 / 36) - (3 - u ^ 2) * (Real.sinh u - p) * (Real.sinh u + p) := by
    dsimp [p]
    ring
  have hnum_le : |3 * u ^ 2 - (3 - u ^ 2) * Real.sinh u ^ 2| ≤ 2 * u ^ 6 := by
    rw [hnum_split]
    have h1 : |u ^ 6 / 4 + u ^ 8 / 36| ≤ u ^ 6 := by
      rw [abs_of_nonneg (by positivity)]
      have : u ^ 8 ≤ u ^ 6 := pow_le_pow_of_le_one hu0.le hu1 (by omega : 6 ≤ 8)
      linarith [pow_nonneg hu0.le 6]
    have h2 : |(3 - u ^ 2) * (Real.sinh u - p) * (Real.sinh u + p)| ≤ u ^ 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 3 - u ^ 2),
        abs_of_nonneg (by linarith : 0 ≤ Real.sinh u + p)]
      have h3 : (3 - u ^ 2) * |Real.sinh u - p| ≤ 3 * (u ^ 5 / 100) := by
        have h3a : 3 - u ^ 2 ≤ 3 := by nlinarith
        nlinarith [abs_nonneg (Real.sinh u - p)]
      have h4 : Real.sinh u + p ≤ 5 * u := by linarith
      nlinarith [pow_nonneg hu0.le 5]
    exact (abs_sub _ _).trans (by linarith)
  have hpart1 : |(3 * u ^ 2 - (3 - u ^ 2) * Real.sinh u ^ 2) / (12 * u ^ 3 * Real.sinh u ^ 2)| ≤
      u / 6 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * u ^ 3 * Real.sinh u ^ 2)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 12 * u ^ 3 * Real.sinh u ^ 2)]
    have hden : 12 * u ^ 5 ≤ 12 * u ^ 3 * Real.sinh u ^ 2 := by
      have : u ^ 2 ≤ Real.sinh u ^ 2 := by nlinarith
      nlinarith [pow_nonneg hu0.le 3]
    nlinarith [pow_nonneg hu0.le 5]
  exact (abs_add_le _ _).trans (by linarith)

private lemma h_continuousOn : ContinuousOn h (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hx_pos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
    intro u hu hdist
    rw [Real.dist_eq, sub_zero] at hdist
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ u from hu) with rfl | hu_pos
    · simpa using hε
    · rw [abs_of_pos hu_pos] at hdist
      have hu1 : u ≤ 1 := (lt_of_lt_of_le hdist (min_le_right _ _)).le
      have huε : u < ε := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [Real.dist_eq]
      have h0 : h 0 = -(1 / 12 : ℝ) := by simp [h]
      rw [h0]
      exact (h_sub_zero_bound hu_pos hu1).trans_lt huε
  · have hcont : ContinuousAt
        (fun u : ℝ => 1 / (u * (2 * Real.sinh u) ^ 2) - 1 / (4 * u ^ 3) +
          Real.exp (-u) / (12 * u)) x := by
      have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
      fun_prop (disch := positivity)
    have heq : h =ᶠ[𝓝 x] (fun u : ℝ => 1 / (u * (2 * Real.sinh u) ^ 2) - 1 / (4 * u ^ 3) +
        Real.exp (-u) / (12 * u)) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with u hu
      exact h_of_pos hu
    exact (hcont.congr heq.symm).continuousWithinAt

private lemma integrableOn_inv_cube {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => 1 / u ^ 3) (Ioi a) := by
  have hpow : IntegrableOn (fun u : ℝ => u ^ (-3 : ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  refine hpow.congr_fun ?_ measurableSet_Ioi
  intro u hu
  dsimp only
  have hu_pos : 0 < u := lt_trans ha hu
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
    Real.rpow_natCast, one_div]

private lemma integral_Ioi_inv_cube {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi a, (1 / u ^ 3 : ℝ) = 1 / (2 * a ^ 2) := by
  let F : ℝ → ℝ := fun u => -(1 / (2 * u ^ 2))
  have hderiv : ∀ u ∈ Ici a, HasDerivAt F (1 / u ^ 3) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have hd2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u :=
      hd1.inv (by positivity)
    have hd3 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2)⁻¹)
        (-(1 / 2 : ℝ) * (-(2 * u) / (u ^ 2) ^ 2)) u :=
      hd2.const_mul (-(1 / 2 : ℝ))
    have hFeq : (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2)⁻¹) = F := by
      ext x
      dsimp only [F]
      ring
    rw [hFeq] at hd3
    convert hd3 using 1
    field_simp
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ => 2 * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have hinv : Tendsto (fun u : ℝ => (2 * u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq
    simpa [F, one_div] using hinv.const_mul (-1 : ℝ)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_inv_cube ha) htend
  rw [hint]
  dsimp [F]
  ring

private lemma h_integrableOn : IntegrableOn h (Ioi 0) := by
  have h1 : IntegrableOn h (Ioc 0 1) :=
    (h_continuousOn.mono (Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn h (Ioi 1) := by
    have hcont1 : ContinuousOn h (Ioi (1 : ℝ)) :=
      h_continuousOn.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ioi 1)) :=
      hcont1.aestronglyMeasurable measurableSet_Ioi
    refine (integrableOn_inv_cube zero_lt_one).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact h_abs_le (lt_trans zero_lt_one hu)
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

private lemma integral_tail_le {a : ℝ} (ha : 0 < a) :
    |∫ u in Ioi a, h u| ≤ 1 / (2 * a ^ 2) := by
  have hint_h : IntegrableOn h (Ioi a) :=
    h_integrableOn.mono_set (Ioi_subset_Ioi ha.le)
  have h1 : |∫ u in Ioi a, h u| ≤ ∫ u in Ioi a, |h u| := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (f := h) (μ := volume.restrict (Ioi a))
  have h2 : ∫ u in Ioi a, |h u| ≤ ∫ u in Ioi a, (1 / u ^ 3 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on hint_h.norm (integrableOn_inv_cube ha)
      measurableSet_Ioi ?_
    intro u hu
    exact h_abs_le (lt_trans ha hu)
  linarith [integral_Ioi_inv_cube ha]

private lemma sum_tail_le {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 1 ≤ K) :
    |∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤ 1 / (((K : ℝ) * t) ^ 2) := by
  let g : ℕ → ℝ := fun j =>
    (1 / t ^ 2) * (1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2)
  have hg_nonneg : ∀ j : ℕ, 0 ≤ g j := by
    intro j
    have h1 : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + j)
    have h2 : ((K + j : ℕ) : ℝ) ≤ ((K + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + j ≤ K + j + 1)
    have h3 : 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((K + j : ℕ) : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h3)
  have hg_hasSum : HasSum g (1 / (((K : ℝ) * t) ^ 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
    have hsum_eq : ∀ N : ℕ, ∑ j ∈ Finset.range N, g j =
        (1 / t ^ 2) * (1 / (K : ℝ) ^ 2 - 1 / ((K + N : ℕ) : ℝ) ^ 2) := by
      intro N
      dsimp only [g]
      rw [← Finset.mul_sum]
      congr 1
      have htel := Finset.sum_range_sub' (fun n : ℕ => 1 / ((K + n : ℕ) : ℝ) ^ 2) N
      simpa [add_assoc] using htel
    simp_rw [hsum_eq]
    have htend_inv : Tendsto (fun N : ℕ => 1 / ((K + N : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((K + N : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp
          ((tendsto_add_atTop_nat K).congr (fun N => add_comm N K))
      have h2 : Tendsto (fun N : ℕ => ((K + N : ℕ) : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h2
    have hlim : Tendsto (fun N : ℕ => (1 / t ^ 2) * (1 / (K : ℝ) ^ 2 - 1 / ((K + N : ℕ) : ℝ) ^ 2))
        atTop (𝓝 ((1 / t ^ 2) * (1 / (K : ℝ) ^ 2 - 0))) :=
      (tendsto_const_nhds.sub htend_inv).const_mul (1 / t ^ 2)
    convert hlim using 2
    field_simp
    ring
  have hle : ∀ j : ℕ, |t * h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤ g j := by
    intro j
    have hm : (1 : ℝ) ≤ ((K + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + j)
    have hu : 0 < (((K + j : ℕ) : ℝ) + 1) * t := by positivity
    have hb := h_abs_le hu
    rw [abs_mul, abs_of_pos ht]
    have h1 : t * |h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤
        (1 / t ^ 2) * (1 / (((K + j : ℕ) : ℝ) + 1) ^ 3) := by
      calc t * |h ((((K + j : ℕ) : ℝ) + 1) * t)|
          ≤ t * (1 / ((((K + j : ℕ) : ℝ) + 1) * t) ^ 3) :=
            mul_le_mul_of_nonneg_left hb ht.le
        _ = (1 / t ^ 2) * (1 / (((K + j : ℕ) : ℝ) + 1) ^ 3) := by field_simp
    have h2 : 1 / (((K + j : ℕ) : ℝ) + 1) ^ 3 ≤
        1 / ((K + j : ℕ) : ℝ) ^ 2 - 1 / ((K + j + 1 : ℕ) : ℝ) ^ 2 := by
      have hcast : ((K + j + 1 : ℕ) : ℝ) = ((K + j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      set m : ℝ := ((K + j : ℕ) : ℝ)
      have hm0 : 0 < m := by linarith
      have hm1 : 0 < m + 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hsum_norm : Summable (fun j : ℕ => ‖t * h ((((K + j : ℕ) : ℝ) + 1) * t)‖) :=
    hg_hasSum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      simpa [Real.norm_eq_abs] using hle j)
  have hnorm_le : |∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤
      ∑' j : ℕ, |t * h ((((K + j : ℕ) : ℝ) + 1) * t)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  have htsum_le : ∑' j : ℕ, |t * h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤ ∑' j : ℕ, g j :=
    Summable.tsum_le_tsum hle (by simpa [Real.norm_eq_abs] using hsum_norm) hg_hasSum.summable
  linarith [hg_hasSum.tsum_eq]

private lemma summable_h_scaled {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => t * h (((k : ℝ) + 1) * t)) := by
  have hp : Summable (fun k : ℕ => (1 / t ^ 2) * (1 / ((k : ℝ) + 1) ^ 3)) := by
    have hbase : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
    exact hbase.mul_left (1 / t ^ 2)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / t ^ 2) * (1 / ((k : ℝ) + 1) ^ 3)) hp ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
  have hu : 0 < ((k : ℝ) + 1) * t := by positivity
  calc t * |h (((k : ℝ) + 1) * t)|
      ≤ t * (1 / (((k : ℝ) + 1) * t) ^ 3) := mul_le_mul_of_nonneg_left (h_abs_le hu) ht.le
    _ = (1 / t ^ 2) * (1 / ((k : ℝ) + 1) ^ 3) := by field_simp

private lemma riemann_sum_tendsto :
    Tendsto (fun t : ℝ => ∑' k : ℕ, t * h (((k : ℝ) + 1) * t)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), h u)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M : ℝ := max 2 (Real.sqrt (24 / ε) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_sq : 24 / ε < M ^ 2 := by
    have h1 : Real.sqrt (24 / ε) + 1 ≤ M := le_max_right _ _
    have h2 : 0 ≤ Real.sqrt (24 / ε) := Real.sqrt_nonneg _
    have h3 : Real.sqrt (24 / ε) < M := by linarith
    have h4 : (Real.sqrt (24 / ε)) ^ 2 < M ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h4
  have hM_tail : 6 / M ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < M ^ 2)]
    rw [div_lt_iff₀ hε] at hM_sq
    linarith
  have huc : UniformContinuousOn h (Icc 0 (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (h_continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (M + 1))) (by positivity)
  refine ⟨min (min δ 1) (M / 2), lt_min (lt_min hδ_pos zero_lt_one) (by positivity), ?_⟩
  intro t ht_mem ht_dist
  have ht : 0 < t := ht_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos ht] at ht_dist
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht_dist (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_lt_1 : t < 1 := lt_of_lt_of_le ht_dist (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_lt_M2 : t < M / 2 := lt_of_lt_of_le ht_dist (min_le_right _ _)
  set K : ℕ := ⌊M / t⌋₊
  have hKt_le : (K : ℝ) * t ≤ M := by
    have h := Nat.floor_le (show 0 ≤ M / t by positivity)
    exact (le_div_iff₀ ht).mp h
  have hKt_gt : M - t < (K : ℝ) * t := by
    have h := Nat.lt_floor_add_one (M / t)
    have h' : M < ((K : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h
    linarith
  have hKt_ge : M / 2 < (K : ℝ) * t := by linarith
  have hK_ge1 : 1 ≤ K := by
    by_contra hK0
    have hK_eq : K = 0 := by omega
    rw [hK_eq] at hKt_ge
    simp at hKt_ge
    linarith
  have hKt_pos : 0 < (K : ℝ) * t := lt_trans (by positivity) hKt_ge
  have hsum_split : ∑' k : ℕ, t * h (((k : ℝ) + 1) * t) =
      (∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) +
      ∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t) := by
    have hsplit := (summable_h_scaled ht).sum_add_tsum_nat_add K
    simpa [Nat.cast_add, add_comm] using hsplit.symm
  have hint_split : ∫ u in Ioi (0 : ℝ), h u =
      (∫ u in Ioc 0 ((K : ℝ) * t), h u) + ∫ u in Ioi ((K : ℝ) * t), h u := by
    have hunion : Ioc (0 : ℝ) ((K : ℝ) * t) ∪ Ioi ((K : ℝ) * t) = Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi hKt_pos.le
    rw [← hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h_integrableOn.mono_set (Ioc_subset_Ioi_self))
      (h_integrableOn.mono_set (Ioi_subset_Ioi hKt_pos.le))]
  have hmain_err : |(∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) -
      ∫ u in Ioc 0 ((K : ℝ) * t), h u| ≤ (K : ℝ) * t * (ε / (2 * (M + 1))) := by
    rw [← intervalIntegral.integral_of_le hKt_pos.le]
    have h_adj : ∫ u in (0 : ℝ)..((K : ℝ) * t), h u =
        ∑ k ∈ Finset.range K, ∫ u in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), h u := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := h) (a := fun k : ℕ => (k : ℝ) * t) (n := K) (μ := volume) (by
          intro k _
          apply ContinuousOn.intervalIntegrable
          refine h_continuousOn.mono ?_
          intro u hu
          have hle : (k : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * t := by
            push_cast
            nlinarith
          rw [Set.uIcc_of_le hle] at hu
          exact le_trans (by positivity) hu.1)
      simpa using hadj.symm
    have h_const : ∀ k ∈ Finset.range K,
        t * h (((k : ℝ) + 1) * t) =
        ∫ _ in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), h (((k : ℝ) + 1) * t) := by
      intro k _
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast
      ring
    rw [h_adj, Finset.sum_congr rfl h_const, ← Finset.sum_sub_distrib]
    have h_sub : ∀ k ∈ Finset.range K,
        (∫ _ in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), h (((k : ℝ) + 1) * t)) -
          (∫ u in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), h u) =
        ∫ u in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), (h (((k : ℝ) + 1) * t) - h u) := by
      intro k _
      refine (intervalIntegral.integral_sub intervalIntegrable_const ?_).symm
      apply ContinuousOn.intervalIntegrable
      refine h_continuousOn.mono ?_
      intro u hu
      have hle : (k : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
      rw [Set.uIcc_of_le hle] at hu
      exact le_trans (by positivity) hu.1
    rw [Finset.sum_congr rfl h_sub]
    calc |∑ k ∈ Finset.range K,
            ∫ u in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), (h (((k : ℝ) + 1) * t) - h u)|
        ≤ ∑ k ∈ Finset.range K,
            |∫ u in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), (h (((k : ℝ) + 1) * t) - h u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K, (ε / (2 * (M + 1))) * t := by
          refine Finset.sum_le_sum ?_
          intro k hk
          have hk_lt : k < K := Finset.mem_range.mp hk
          have hle : (k : ℝ) * t ≤ ((k + 1 : ℕ) : ℝ) * t := by push_cast; nlinarith
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (k : ℝ) * t) (b := ((k + 1 : ℕ) : ℝ) * t)
            (f := fun u => h (((k : ℝ) + 1) * t) - h u) (C := ε / (2 * (M + 1))) (by
              intro u hu
              rw [Set.uIoc_of_le hle] at hu
              have hu0 : 0 ≤ u := le_trans (by positivity) hu.1.le
              have hk1_le : ((k : ℝ) + 1) * t ≤ (K : ℝ) * t := by
                have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt
                push_cast at hk1
                exact mul_le_mul_of_nonneg_right hk1 ht.le
              have hu_le : u ≤ M + 1 := by
                have hu' : u ≤ ((k : ℝ) + 1) * t := by simpa [Nat.cast_add, Nat.cast_one] using hu.2
                linarith
              have hpt_le : ((k : ℝ) + 1) * t ≤ M + 1 := by linarith
              have hdist_u : dist (((k : ℝ) + 1) * t) u < δ := by
                rw [Real.dist_eq]
                have hu' : u ≤ ((k : ℝ) + 1) * t := by simpa [Nat.cast_add, Nat.cast_one] using hu.2
                rw [abs_of_nonneg (by linarith)]
                linarith [hu.1]
              have huc_val := hδ (((k : ℝ) + 1) * t) ⟨by positivity, hpt_le⟩ u ⟨hu0, hu_le⟩ hdist_u
              rw [Real.norm_eq_abs]
              exact (by simpa [Real.dist_eq] using huc_val.le))
          have hlen : |((k + 1 : ℕ) : ℝ) * t - (k : ℝ) * t| = t := by
            push_cast
            rw [show ((k : ℝ) + 1) * t - (k : ℝ) * t = t by ring, abs_of_pos ht]
          rw [Real.norm_eq_abs, hlen] at hnorm
          exact hnorm
      _ = (K : ℝ) * t * (ε / (2 * (M + 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hmain_lt : (K : ℝ) * t * (ε / (2 * (M + 1))) < ε / 2 := by
    have h1 : (K : ℝ) * t < M + 1 := by linarith
    have h2 : (K : ℝ) * t * (ε / (2 * (M + 1))) < (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
    linarith
  have htail1 : |∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)| ≤ 4 / M ^ 2 := by
    have h1 := sum_tail_le ht hK_ge1
    have h2 : (M / 2) ^ 2 ≤ ((K : ℝ) * t) ^ 2 := by nlinarith
    have h3 : 1 / ((K : ℝ) * t) ^ 2 ≤ 1 / (M / 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / (M / 2) ^ 2 = 4 / M ^ 2 := by field_simp; ring
    linarith
  have htail2 : |∫ u in Ioi ((K : ℝ) * t), h u| ≤ 2 / M ^ 2 := by
    have h1 := integral_tail_le hKt_pos
    have h2 : (M / 2) ^ 2 ≤ ((K : ℝ) * t) ^ 2 := by nlinarith
    have h3 : 1 / (2 * ((K : ℝ) * t) ^ 2) ≤ 1 / (2 * (M / 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : 1 / (2 * (M / 2) ^ 2) = 2 / M ^ 2 := by field_simp
    linarith
  rw [Real.dist_eq, hsum_split, hint_split]
  have hrearr :
      ((∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) +
        ∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)) -
      ((∫ u in Ioc 0 ((K : ℝ) * t), h u) + ∫ u in Ioi ((K : ℝ) * t), h u) =
      ((∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) - ∫ u in Ioc 0 ((K : ℝ) * t), h u) +
      (∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)) -
      (∫ u in Ioi ((K : ℝ) * t), h u) := by ring
  rw [hrearr]
  have htri1 := abs_sub
    (((∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) - ∫ u in Ioc 0 ((K : ℝ) * t), h u) +
      (∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t)))
    (∫ u in Ioi ((K : ℝ) * t), h u)
  have htri2 := abs_add_le
    ((∑ k ∈ Finset.range K, t * h (((k : ℝ) + 1) * t)) - ∫ u in Ioc 0 ((K : ℝ) * t), h u)
    (∑' j : ℕ, t * h ((((K + j : ℕ) : ℝ) + 1) * t))
  have htail_sum : 4 / M ^ 2 + 2 / M ^ 2 = 6 / M ^ 2 := by ring
  linarith

private lemma log_one_sub_exp_div_tendsto :
    Tendsto (fun t : ℝ => Real.log ((1 - Real.exp (-t)) / t) / 12) (𝓝[>] 0) (𝓝 0) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      convert (hasDerivAt_neg (0 : ℝ)).exp using 1
      norm_num
    simpa using h1.const_sub (1 : ℝ)
  have hslope : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero_right
  have hlog : Tendsto (fun t : ℝ => Real.log ((1 - Real.exp (-t)) / t)) (𝓝[>] 0) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hslope
  simpa [Real.log_one] using hlog.div_const 12

private lemma mercator_exp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => Real.exp (-(((k : ℝ) + 1) * t)) / ((k : ℝ) + 1))
      (-Real.log (1 - Real.exp (-t))) := by
  have hx_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx_lt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have habs : |Real.exp (-t)| < 1 := by rwa [abs_of_pos hx_pos]
  have hmerc := Real.hasSum_pow_div_log_of_abs_lt_one habs
  refine hmerc.congr_fun ?_
  intro k
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show ((k : ℝ) + 1) * -t = -(((k : ℝ) + 1) * t) by ring]

private lemma eulerLog_decomp {t : ℝ} (ht : 0 < t) :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2)) -
      OMA.S_mo_224253.coefficient 2 / t ^ 2 - Real.log t / 12 =
    (∑' k : ℕ, t * h (((k : ℝ) + 1) * t)) + Real.log ((1 - Real.exp (-t)) / t) / 12 := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 3) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  have hs1 : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2)) := by
    refine Summable.of_nonneg_of_le (f := fun k : ℕ => (1 / (4 * t ^ 2)) * (1 / ((k : ℝ) + 1) ^ 3))
      (fun k => by positivity) ?_ (hbase.mul_left _)
    intro k
    have hu : 0 < ((k : ℝ) + 1) * t := by positivity
    have hge : ((k : ℝ) + 1) * t ≤ Real.sinh (((k : ℝ) + 1) * t) :=
      Real.self_le_sinh_iff.mpr hu.le
    have hden : 4 * t ^ 2 * ((k : ℝ) + 1) ^ 3 ≤
        ((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2 := by
      have hsq : (((k : ℝ) + 1) * t) ^ 2 ≤ Real.sinh (((k : ℝ) + 1) * t) ^ 2 := by nlinarith
      nlinarith
    have hle := one_div_le_one_div_of_le (by positivity) hden
    exact hle.trans_eq (one_div_mul_one_div _ _).symm
  have hs2 : Summable (fun k : ℕ => 1 / (4 * ((k : ℝ) + 1) ^ 3 * t ^ 2)) :=
    (hbase.mul_left (1 / (4 * t ^ 2))).congr (fun k => by rw [one_div_mul_one_div]; congr 1; ring)
  have hmerc := (mercator_exp_neg ht).div_const 12
  have hs3 : Summable (fun k : ℕ => Real.exp (-(((k : ℝ) + 1) * t)) / (12 * ((k : ℝ) + 1))) :=
    hmerc.summable.congr (fun k => by rw [div_div, mul_comm ((k : ℝ) + 1) 12])
  have htsum_eq :
      ∑' k : ℕ, t * h (((k : ℝ) + 1) * t) =
      (∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ 2)) -
        (∑' k : ℕ, 1 / (4 * ((k : ℝ) + 1) ^ 3 * t ^ 2)) +
        (∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) * t)) / (12 * ((k : ℝ) + 1))) := by
    rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_add hs3]
    refine tsum_congr ?_
    intro k
    have hu : 0 < ((k : ℝ) + 1) * t := by positivity
    rw [h_of_pos hu]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs_pos : 0 < Real.sinh (((k : ℝ) + 1) * t) := Real.sinh_pos_iff.mpr hu
    field_simp
  have hcoeff_eq : ∑' k : ℕ, 1 / (4 * ((k : ℝ) + 1) ^ 3 * t ^ 2) =
      OMA.S_mo_224253.coefficient 2 / t ^ 2 := by
    unfold OMA.S_mo_224253.coefficient
    rw [div_div, ← tsum_div_const]
    refine tsum_congr ?_
    intro k
    field_simp
    ring
  have hmerc_eq : ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) * t)) / (12 * ((k : ℝ) + 1)) =
      -Real.log (1 - Real.exp (-t)) / 12 := by
    have heq : (fun k : ℕ => Real.exp (-(((k : ℝ) + 1) * t)) / (12 * ((k : ℝ) + 1))) =
        (fun k : ℕ => Real.exp (-(((k : ℝ) + 1) * t)) / ((k : ℝ) + 1) / 12) := by
      ext k
      rw [div_div, mul_comm ((k : ℝ) + 1) 12]
    rw [heq, hmerc.tsum_eq]
  have h1m : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [htsum_eq, hcoeff_eq, hmerc_eq, Real.log_div h1m.ne' ht.ne']
  ring

end

open Filter MeasureTheory Set in
open scoped Topology in
theorem OMA.solution : OMA.R_mo_224253_R1.H2 := by
  dsimp only [OMA.R_mo_224253_R1.H2]
  let amplitude (r : ℕ) : ℝ := OMA.S_mo_224253.coefficient r ^ (1 / ((r : ℝ) + 1))
  let scale (r n : ℕ) : ℝ := (n : ℝ) ^ ((r : ℝ) / (r + 1))
  let temperature (r n : ℕ) : ℝ := amplitude r / (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let eulerLog (r : ℕ) (t : ℝ) : ℝ :=
    ∑' k : ℕ, 1 / (((k : ℝ) + 1) * (2 * Real.sinh (((k : ℝ) + 1) * t)) ^ r)
  have hc_pos : 0 < OMA.S_mo_224253.coefficient 2 := OMA.R_mo_224253_R1.coefficient_pos (by norm_num)
  have ha_pos : 0 < amplitude 2 := Real.rpow_pos_of_pos hc_pos _
  have ha_cube : amplitude 2 ^ 3 = OMA.S_mo_224253.coefficient 2 := by
    dsimp only [amplitude]
    rw [← Real.rpow_mul_natCast hc_pos.le]
    norm_num
  have htemp : Tendsto (temperature 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / ((2 : ℝ) + 1) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [temperature, div_eq_mul_inv, Function.comp_def] using
        (tendsto_const_nhds (x := amplitude 2)).mul hpow.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos ha_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  refine ⟨(∫ u in Ioi (0 : ℝ), h u) + Real.log (amplitude 2) / 12, ?_⟩
  have hlim_t : Tendsto
      (fun t : ℝ => (∑' k : ℕ, t * h (((k : ℝ) + 1) * t)) +
        Real.log ((1 - Real.exp (-t)) / t) / 12 + Real.log (amplitude 2) / 12)
      (𝓝[>] 0) (𝓝 ((∫ u in Ioi (0 : ℝ), h u) + Real.log (amplitude 2) / 12)) := by
    simpa using (riemann_sum_tendsto.add log_one_sub_exp_div_tendsto).add_const
      (Real.log (amplitude 2) / 12)
  refine (hlim_t.comp htemp).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_pos : 0 < temperature 2 n := div_pos ha_pos (Real.rpow_pos_of_pos hn_pos _)
  have hscale_eq : OMA.S_mo_224253.coefficient 2 / (temperature 2 n) ^ 2 =
      amplitude 2 * scale 2 n := by
    dsimp only [temperature, scale]
    rw [div_pow, ← Real.rpow_mul_natCast hn_pos.le, ← ha_cube]
    have hexp : (1 / (((2 : ℕ) : ℝ) + 1)) * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) := by
      norm_num
    rw [hexp]
    have hpow_pos : 0 < (n : ℝ) ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) :=
      Real.rpow_pos_of_pos hn_pos _
    field_simp
  have hlog_eq : -Real.log (temperature 2 n) / 12 + Real.log (amplitude 2) / 12 =
      Real.log (n : ℝ) / 36 := by
    dsimp only [temperature]
    rw [Real.log_div ha_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos]
    push_cast
    ring
  change (∑' k : ℕ, temperature 2 n * h (((k : ℝ) + 1) * temperature 2 n)) +
      Real.log ((1 - Real.exp (-temperature 2 n)) / temperature 2 n) / 12 +
      Real.log (amplitude 2) / 12 =
    eulerLog 2 (temperature 2 n) - amplitude 2 * scale 2 n + Real.log (n : ℝ) / 36
  rw [← eulerLog_decomp ht_pos, hscale_eq]
  dsimp only [eulerLog]
  linarith
