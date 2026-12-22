import OMAStatements.S_mo_303857

open Filter Set OMA.S_mo_303857
open scoped Topology

namespace SpatialMartingales

theorem deriv_positiveSquare (x : ℝ) :
    HasDerivAt positiveSquare (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [max_eq_right hneg.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with z hz
    exact by simp [positiveSquare, max_eq_right (show z < 0 from hz).le]
  · simp only [max_self, mul_zero]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have heq : (fun t : ℝ => t⁻¹ • (positiveSquare (0 + t) - positiveSquare 0)) =
        (fun t : ℝ => max t 0) := by
      funext t
      by_cases ht : 0 < t
      · simp [positiveSquare, max_eq_left ht.le, smul_eq_mul]
        field_simp
      · simp [positiveSquare, max_eq_right (not_lt.mp ht), smul_eq_mul]
    rw [heq]
    have hc : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
    exact (by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  · rw [max_eq_left hpos.le]
    have h := (hasDerivAt_id x).pow 2
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with z hz
    exact by simp [positiveSquare, max_eq_left (show 0 < z from hz).le]

theorem deriv_bump (x : ℝ) :
    HasDerivAt bump (-4 * x * max (1 - x ^ 2) 0) x := by
  have hin := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
  have h := (deriv_positiveSquare (1 - x ^ 2)).comp x hin
  convert h using 1 <;> first | rfl | (norm_num [Pi.sub_apply]; ring)

theorem deriv_bump_bound (x : ℝ) :
    |-4 * x * max (1 - x ^ 2) 0| ≤ 4 := by
  have hb0 : 0 ≤ max (1 - x ^ 2) 0 := le_max_right _ _
  have hb1 : max (1 - x ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg x]) (by norm_num)
  rw [abs_mul, abs_mul, abs_of_nonneg hb0]
  norm_num
  by_cases hx : |x| ≤ 1
  · have hprod : |x| * max (1 - x ^ 2) 0 ≤ 1 := by
      simpa using mul_le_mul hx hb1 hb0 (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  · have hs : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, lt_of_not_ge hx]
    simp [max_eq_right (sub_nonpos.mpr hs)]

theorem bump_center : bump 0 = 1 := by norm_num [bump, positiveSquare]

theorem bump_vanish (x : ℝ) (h : 1 ≤ |x|) : bump x = 0 := by
  have hx : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  simp [bump, positiveSquare, max_eq_right (sub_nonpos.mpr hx)]

theorem center_pos (n : ℕ) : 0 < dyadicCenter n := by
  unfold dyadicCenter
  positivity

theorem center_limit : Tendsto dyadicCenter atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem shrinking_gaps (n m : ℕ) (hn : n < m) :
    (9 / 8 : ℝ) * dyadicCenter m < (7 / 8 : ℝ) * dyadicCenter n := by
  have hp : dyadicCenter m ≤ (1 / 2 : ℝ) * dyadicCenter n := by
    have h := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (show n + 1 ≤ m by omega)
    simpa [dyadicCenter, pow_succ, mul_comm] using h
  have hc := center_pos n
  linarith

theorem scaledBump_at_center (n : ℕ) : scaledBump n (dyadicCenter n) = 1 := by
  simp [scaledBump, (center_pos n).ne', bump_center]

theorem scaledBump_outside (n : ℕ) (x : ℝ)
    (hx : x ≤ (7 / 8 : ℝ) * dyadicCenter n ∨ (9 / 8 : ℝ) * dyadicCenter n ≤ x) :
    scaledBump n x = 0 := by
  unfold scaledBump
  apply bump_vanish
  rcases hx with hlow | hhigh
  · have hdiv := (div_le_iff₀ (center_pos n)).2 hlow
    have harg : 8 * (x / dyadicCenter n - 1) ≤ -1 := by linarith
    rw [abs_of_nonpos (by linarith : 8 * (x / dyadicCenter n - 1) ≤ 0)]
    linarith
  · have hdiv := (le_div_iff₀ (center_pos n)).2 hhigh
    have harg : 1 ≤ 8 * (x / dyadicCenter n - 1) := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ 8 * (x / dyadicCenter n - 1))]
    exact harg

theorem gap_vanish (n m : ℕ) :
    scaledBump m ((3 / 4 : ℝ) * dyadicCenter n) = 0 := by
  apply scaledBump_outside
  by_cases hm : m ≤ n
  · left
    have hmono : dyadicCenter n ≤ dyadicCenter m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hpos := center_pos m
    linarith
  · right
    have hp : dyadicCenter m ≤ (1 / 2 : ℝ) * dyadicCenter n := by
      have hl := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (show n + 1 ≤ m by omega)
      simpa [dyadicCenter, pow_succ, mul_comm] using hl
    have hpos := center_pos n
    linarith

theorem scaled_bump_derivative (a : ℝ) (n : ℕ) (x : ℝ) :
    let z := 8 * (x / dyadicCenter n - 1)
    let d := (8 * a) * (-4 * z * max (1 - z ^ 2) 0)
    HasDerivAt (fun y => a * dyadicCenter n * scaledBump n y) d x ∧ |d| ≤ 32 * |a| := by
  dsimp only
  have hArg : HasDerivAt (fun y : ℝ => 8 * (y / dyadicCenter n - 1)) (8 / dyadicCenter n) x := by
    have h := (((hasDerivAt_id x).div_const (dyadicCenter n)).sub_const 1).const_mul 8
    simpa only [id_eq, ← mul_div_assoc, mul_one] using h
  refine ⟨?_, ?_⟩
  · let z : ℝ := 8 * (x / dyadicCenter n - 1)
    let η : ℝ := -4 * z * max (1 - z ^ 2) 0
    have hD := ((deriv_bump z).comp x hArg).const_mul (a * dyadicCenter n)
    have hEq : (a * dyadicCenter n) * (η * (8 / dyadicCenter n)) = (8 * a) * η := by
      field_simp [(center_pos n).ne']
    change HasDerivAt (fun y => a * dyadicCenter n * scaledBump n y)
      ((a * dyadicCenter n) * (η * (8 / dyadicCenter n))) x at hD
    rw [hEq] at hD
    exact hD
  · let z : ℝ := 8 * (x / dyadicCenter n - 1)
    let η : ℝ := -4 * z * max (1 - z ^ 2) 0
    change |(8 * a) * η| ≤ 32 * |a|
    have hAbs : |8 * a| = 8 * |a| := by simp [abs_mul]
    rw [abs_mul, hAbs]
    calc
      _ ≤ (8 * |a|) * 4 := mul_le_mul_of_nonneg_left (deriv_bump_bound z) (by positivity)
      _ = _ := by ring

theorem no_derivative (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hGap : ∀ n, f ((3 / 4 : ℝ) * dyadicCenter n) = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hFreq : ∃ᶠ n in atTop, ε ≤ |f (dyadicCenter n) / dyadicCenter n|) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro h
  let d := deriv f 0
  have hd : HasDerivAt f d 0 := h.hasDerivAt
  have hAt := hd.tendsto_slope_zero_right
  have hCenter : Tendsto dyadicCenter atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨center_limit, Eventually.of_forall center_pos⟩
  have hgLimit : Tendsto (fun n => (3 / 4 : ℝ) * dyadicCenter n) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => mul_pos (by norm_num) (center_pos n)⟩
    simpa using tendsto_const_nhds.mul center_limit
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 d) := by
    simpa [Function.comp_def, h0, hGap] using hAt.comp hgLimit
  have hd0 : d = 0 := tendsto_nhds_unique hzero tendsto_const_nhds
  have hRatio : Tendsto (fun n => f (dyadicCenter n) / dyadicCenter n) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0, hd0, div_eq_mul_inv, mul_comm, smul_eq_mul] using
      hAt.comp hCenter
  have hEventually : ∀ᶠ n in atTop, |f (dyadicCenter n) / dyadicCenter n| < ε := by
    have hAbs : Tendsto (fun n => |f (dyadicCenter n) / dyadicCenter n|) atTop (𝓝 0) := by
      simpa using hRatio.abs
    exact (tendsto_order.1 hAbs).2 ε hε
  exact hFreq (hEventually.mono fun _ hn => not_le.mpr hn)


end SpatialMartingales

open SpatialMartingales

theorem OMA.solution : type_of% @OMA.S_mo_303857.main := by
  exact ⟨deriv_bump, scaledBump_at_center, shrinking_gaps, gap_vanish,
    scaled_bump_derivative, no_derivative⟩
