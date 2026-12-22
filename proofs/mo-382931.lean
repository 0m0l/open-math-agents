import OMAStatements.S_mo_382931
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

open OMA.S_mo_382931 Set Filter Topology

private lemma hasDerivAt_max_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 3 / 6) ((max (x - 1) 0) ^ 2 / 2) x := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ 3 / 6) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [max_eq_right (by linarith)]
      norm_num
    have h0 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
    rw [h0]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => t ^ 2 / 6) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ 2 / 6) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hval : (1 + t) - 1 = t := by ring
    simp only [hval, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_div]
    by_cases htp : 0 ≤ t
    · rw [max_eq_left htp, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg htp]
      have htne : t ≠ 0 := ht
      field_simp [htne]
      exact le_rfl
    · rw [max_eq_right (le_of_not_ge htp)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, abs_zero,
        mul_zero]
      positivity
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ 3 / 6) =ᶠ[𝓝 x] fun t => (t - 1) ^ 3 / 6 := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [max_eq_left (by linarith)]
    have hpos : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
    rw [hpos]
    have h1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 3 / 6)
        (((3 : ℕ) : ℝ) * (x - 1) ^ (3 - 1) * 1 / 6) x :=
      (((hasDerivAt_id x).sub_const 1).pow 3).div_const 6
    have hv : (x - 1) ^ 2 / 2 = ((3 : ℕ) : ℝ) * (x - 1) ^ (3 - 1) * 1 / 6 := by
      norm_num; ring
    rw [hv]
    exact h1.congr_of_eventuallyEq hev

private lemma hasDerivAt_max_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2) (max (x - 1) 0) x := by
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [max_eq_right (by linarith)]
      norm_num
    have h0 : max (x - 1) 0 = 0 := max_eq_right (by linarith)
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => |t| / 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hval : (1 + t) - 1 = t := by ring
    simp only [hval, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_div]
    by_cases htp : 0 ≤ t
    · rw [max_eq_left htp, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg htp]
      have htne : t ≠ 0 := ht
      field_simp [htne]
      exact le_rfl
    · rw [max_eq_right (le_of_not_ge htp)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, abs_zero,
        mul_zero]
      positivity
  · have hev : (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2) =ᶠ[𝓝 x] fun t => (t - 1) ^ 2 / 2 := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [max_eq_left (by linarith)]
    have hpos : max (x - 1) 0 = x - 1 := max_eq_left (by linarith)
    rw [hpos]
    have h1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2 / 2)
        (((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1 / 2) x :=
      (((hasDerivAt_id x).sub_const 1).pow 2).div_const 2
    have hv : x - 1 = ((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1 / 2 := by
      norm_num
    rw [hv]
    exact h1.congr_of_eventuallyEq hev

theorem OMA.solution : type_of% @OMA.S_mo_382931.main := by
  have hd1 : ∀ x : ℝ, HasDerivAt modelSol ((max (x - 1) 0) ^ 2 / 2 - 1 / 12) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t / 12) (1 / 12) x := (hasDerivAt_id x).div_const 12
    exact (hasDerivAt_max_cube x).sub hlin
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12)
      (max (x - 1) 0) x := fun x => (hasDerivAt_max_sq x).sub_const (1 / 12 : ℝ)
  have hderiv1 : deriv modelSol = fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12 :=
    funext fun x => (hd1 x).deriv
  have hderiv2 : deriv (deriv modelSol) = fun t : ℝ => max (t - 1) 0 := by
    rw [hderiv1]
    exact funext fun x => (hd2 x).deriv
  refine ⟨?_, ?_, hd1, hd2, ?_, ?_⟩
  · unfold modelSol; norm_num
  · unfold modelSol; norm_num
  · intro x
    rw [hderiv2]
    ring
  · rw [hderiv2]
    intro hdiff
    have hd : HasDerivAt (fun t : ℝ => max (t - 1) 0) (deriv (fun t : ℝ => max (t - 1) 0) 1) 1 :=
      hdiff.hasDerivAt
    have hleft : HasDerivWithinAt (fun t : ℝ => max (t - 1) 0) 0 (Iic (1 : ℝ)) 1 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Iic (1 : ℝ)) 1 :=
        hasDerivWithinAt_const 1 (Iic (1 : ℝ)) 0
      refine hconst.congr (fun t ht => ?_) (by simp)
      exact max_eq_right (by linarith [Set.mem_Iic.mp ht])
    have hright : HasDerivWithinAt (fun t : ℝ => max (t - 1) 0) 1 (Ici (1 : ℝ)) 1 := by
      have hlin : HasDerivWithinAt (fun t : ℝ => t - 1) 1 (Ici (1 : ℝ)) 1 :=
        ((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt
      refine hlin.congr (fun t ht => ?_) (by simp)
      exact max_eq_left (by linarith [Set.mem_Ici.mp ht])
    have hd0 : deriv (fun t : ℝ => max (t - 1) 0) 1 = 0 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iic 1))
    have hd1' : deriv (fun t : ℝ => max (t - 1) 0) 1 = 1 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
    linarith
