import OMAStatements.S_mo_62582
import Mathlib

open OMA.S_mo_62582 Filter Topology

/-- value = k * D whenever the radicands are positive. -/
theorem value_eq_62582 (k : ℝ) (hk : 1 < k) :
    value k = k * (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) := by
  have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
  have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
  have h2 : 0 < Real.sqrt 2 := by positivity
  have e1 : Real.sqrt (2 / (k ^ 2 - 1)) = Real.sqrt 2 / u k := by
    rw [Real.sqrt_div (by norm_num)]; rfl
  have e2 : Real.sqrt (1 / (2 * k ^ 2 - 1)) = 1 / v k := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; rfl
  simp only [value, radius, e1, e2, add_sub_cancel_right]
  have hN : 0 < Real.sqrt 2 / u k + 1 / v k := by positivity
  have hD : 0 < Real.sqrt 2 / u k ^ 3 + 1 / v k ^ 3 := by positivity
  field_simp

theorem part1_62582 : Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
  set W : ℝ → ℝ := fun k => 1 + (k + 1) / k *
    ((Real.sqrt 2 + u k / v k) / (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) with hW
  set G : ℝ → ℝ := fun k => k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) * W k * Real.sqrt (W k) /
    ((k + 1) * Real.sqrt (k + 1)) with hG
  have hu1 : u 1 = 0 := by simp [u]
  have hv1 : v 1 = 1 := by norm_num [v]
  have hW1 : W 1 = 3 := by
    simp only [hW, hu1, hv1]; norm_num
  have hcu : Continuous u := by unfold u; fun_prop
  have hcv : Continuous v := by unfold v; fun_prop
  have hG1 : G 1 = Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2) := by
    simp only [hG, hW1, hu1, hv1]
    rw [Real.sqrt_div (by norm_num)]
    have h2 : 0 < Real.sqrt 2 := by positivity
    norm_num
    field_simp
  have hR : ∀ k, 1 < k → radius k - 1 = (k - 1) * W k := by
    intro k hk
    have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hs2 : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hk0 : 0 < k := by linarith
    have key : radius k = (u k) ^ 2 * ((Real.sqrt 2 + u k / v k) /
        (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) / k + k := by
      simp only [radius]
      have : 0 < Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3 := by positivity
      field_simp
    rw [key, hs2]
    simp only [hW]
    field_simp
    ring
  have hexpr : ∀ k, 1 < k →
      value k * (radius k - 1) * Real.sqrt (radius k - 1) = G k := by
    intro k hk
    have hk0 : 0 < k := by linarith
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hWpos : 0 < W k := by
      simp only [hW]
      have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
      positivity
    set a := Real.sqrt (k - 1) with ha
    set b := Real.sqrt (k + 1) with hb
    have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = k - 1 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = k + 1 := Real.sq_sqrt (by linarith)
    have hs : u k = a * b := by
      simp only [u, ha, hb]
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; ring
    rw [value_eq_62582 k hk, hR k hk, Real.sqrt_mul (by linarith) (W k)]
    simp only [hG]
    rw [← ha, ← hb, hs, ← ha2, ← hb2]
    field_simp
  have hv0 : v 1 ≠ 0 := by rw [hv1]; norm_num
  have hq : ContinuousAt (fun k => Real.sqrt 2 + u k / v k) 1 :=
    continuousAt_const.add (hcu.continuousAt.div hcv.continuousAt hv0)
  have hr : ContinuousAt (fun k => Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) 1 :=
    continuousAt_const.add ((hcu.continuousAt.pow 3).div (hcv.continuousAt.pow 3) (pow_ne_zero 3 hv0))
  have hr0 : Real.sqrt 2 + (u 1) ^ 3 / (v 1) ^ 3 ≠ 0 := by simp [hu1, hv1]
  have hWc : ContinuousAt W 1 :=
    continuousAt_const.add (((continuousAt_id.add continuousAt_const).div continuousAt_id
      one_ne_zero).mul (hq.div hr hr0))
  have hGc : ContinuousAt G 1 :=
    (((continuousAt_id.mul hr).mul hWc).mul (Real.continuous_sqrt.continuousAt.comp hWc)).div
      ((continuousAt_id.add continuousAt_const).mul
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.add continuousAt_const)))
      (by norm_num)
  have := hGc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  rw [hG1] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (hexpr k hk).symm

theorem part2_62582 : Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
  set A : ℝ → ℝ := fun s => Real.sqrt (1 - s ^ 2) with hA
  set B : ℝ → ℝ := fun s => Real.sqrt (2 - s ^ 2) with hB
  set H : ℝ → ℝ := fun s => (Real.sqrt 2 / (A s) ^ 3 + 1 / (B s) ^ 3) *
    (1 + (Real.sqrt 2 / A s + 1 / B s) / (Real.sqrt 2 / (A s) ^ 3 + 1 / (B s) ^ 3)) ^ 2 with hH
  have hA0 : A 0 = 1 := by simp [hA]
  have hB0 : B 0 = Real.sqrt 2 := by simp [hB]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hH0 : H 0 = 121 / (10 * Real.sqrt 2) := by
    simp only [hH, hA0, hB0]
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hr]
    rw [h3]
    field_simp
    ring_nf
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hr]
    norm_num
  have hcA : Continuous A := by simp only [hA]; fun_prop
  have hcB : Continuous B := by simp only [hB]; fun_prop
  have hA0' : A 0 ≠ 0 := by rw [hA0]; norm_num
  have hB0' : B 0 ≠ 0 := by rw [hB0]; exact h2.ne'
  have hD : ContinuousAt (fun s => Real.sqrt 2 / (A s) ^ 3 + 1 / (B s) ^ 3) 0 :=
    (continuousAt_const.div (hcA.continuousAt.pow 3) (pow_ne_zero 3 hA0')).add
      (continuousAt_const.div (hcB.continuousAt.pow 3) (pow_ne_zero 3 hB0'))
  have hN : ContinuousAt (fun s => Real.sqrt 2 / A s + 1 / B s) 0 :=
    (continuousAt_const.div hcA.continuousAt hA0').add (continuousAt_const.div hcB.continuousAt hB0')
  have hD0 : Real.sqrt 2 / (A 0) ^ 3 + 1 / (B 0) ^ 3 ≠ 0 := by
    rw [hA0, hB0]; positivity
  have hHc : ContinuousAt H 0 :=
    hD.mul ((continuousAt_const.add (hN.div hD hD0)).pow 2)
  have hlim := hHc.tendsto.comp tendsto_inv_atTop_zero
  rw [hH0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hk0 : 0 < k := by linarith
  have hku : u k = k * A k⁻¹ := by
    simp only [u, hA]
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    congr 1; field_simp
  have hkv : v k = k * B k⁻¹ := by
    simp only [v, hB]
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    congr 1; field_simp
  have hAp : 0 < A k⁻¹ := Real.sqrt_pos.mpr (by
    have : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
    have : 0 < k⁻¹ := by positivity
    nlinarith)
  have hBp : 0 < B k⁻¹ := Real.sqrt_pos.mpr (by
    have : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
    have : 0 < k⁻¹ := by positivity
    nlinarith)
  simp only [Function.comp, hH]
  rw [value_eq_62582 k hk]
  simp only [radius]
  rw [hku, hkv]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_62582.main := ⟨part1_62582, part2_62582⟩
