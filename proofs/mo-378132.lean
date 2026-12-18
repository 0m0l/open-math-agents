import OMAStatements.S_mo_378132
import Mathlib

open OMA.S_mo_378132 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_378132.main := by
  intro c h
  let f := fun x : ℝ => Real.pi / 4 * x - Real.sqrt x + c
  have he := (Metric.tendsto_nhds.mp h) (1/4 : ℝ) (by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  obtain ⟨n,hn⟩ := exists_nat_gt (max a 1)
  have hn1 : (1:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hna : a < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  obtain ⟨k,hk⟩ := exists_nat_gt (|c| + n + 4)
  have hp := Real.pi_gt_three
  have hab := neg_abs_le c
  have hab' := le_abs_self c
  let b : ℝ := (8 * ((k:ℝ)+1))^2
  have hb0 : 0 ≤ 8*((k:ℝ)+1) := by positivity
  have hbig : f n < f b - 2 := by
    dsimp [f,b]
    rw [Real.sqrt_sq hb0]
    have hn0 := Real.sqrt_nonneg (n:ℝ)
    have hpi := Real.pi_lt_four
    have hnk : (n:ℝ) < k := by linarith [abs_nonneg c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg (8*((k:ℝ)+1))), mul_nonneg (sub_nonneg.mpr hpi.le) (Nat.cast_nonneg (α := ℝ) n), sq_nonneg ((k:ℝ)+1)]
  let m : ℤ := ⌊f n⌋ + 1
  have hm : f n ≤ (m:ℝ) + 1/2 := by dsimp [m]; push_cast; linarith [Int.lt_floor_add_one (f n)]
  have hm' : (m:ℝ) + 1/2 ≤ f b := by dsimp [m]; push_cast; linarith [Int.floor_le (f n)]
  have hnb : (n:ℝ) ≤ b := by dsimp [b]; nlinarith [abs_nonneg c, sq_nonneg ((k:ℝ)+1), Nat.cast_nonneg (α := ℝ) k]
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x,hx,hval⟩ := intermediate_value_Icc hnb hc.continuousOn ⟨hm,hm'⟩
  have herr := ha x (hna.le.trans hx.1)
  change dist ((count x : ℝ) - f x) 0 < 1/4 at herr
  rw [Real.dist_eq, sub_zero, hval, abs_lt] at herr
  have lo : m < (count x : ℤ) := by exact_mod_cast (show (m:ℝ) < (count x : ℝ) by linarith [herr.1])
  have hi : (count x : ℤ) < m + 1 := by exact_mod_cast (show (count x : ℝ) < (m:ℝ)+1 by linarith [herr.2])
  omega
