import OMAStatements.S_mo_289423

open OMA.S_mo_289423
open Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289423.main) := by
  intro h
  let v : Plane := direction 0
  have hv : ‖v‖ = 1 := by simp [v, direction]
  have hv2 : ‖(2 : ℝ) • v‖ = 2 := by rw [norm_smul, hv]; norm_num
  have hn : (0 : Plane) ≠ v := by
    intro e
    rw [← e, norm_zero] at hv
    norm_num at hv
  have hn2 : (0 : Plane) ≠ (2 : ℝ) • v := by
    intro e
    rw [← e, norm_zero] at hv2
    norm_num at hv2
  have ht : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  have h1 := (h 0 v hn 0 0).comp ht
  have he : (fun r : ℝ => sphereGreen (r / 2) 0 v 0 0) =
      (fun r : ℝ => sphereGreen r 0 ((2 : ℝ) • v) 0 0) := by
    funext r
    simp [sphereGreen, smul_smul, div_eq_mul_inv, mul_comm]
  change Tendsto (fun r : ℝ => sphereGreen (r / 2) 0 v 0 0) atTop _ at h1
  rw [he] at h1
  have eq := tendsto_nhds_unique h1 (h 0 ((2 : ℝ) • v) hn2 0 0)
  have hflat : flatGreen 0 v 0 0 = 0 := by simp [flatGreen, hv]
  have hflat2 : flatGreen 0 ((2 : ℝ) • v) 0 0 =
      -(1 / (2 * Real.pi)) * Real.log 2 := by simp [flatGreen, hv2]
  rw [hflat, hflat2] at eq
  have hp : 0 < Real.pi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 < 1 / (2 * Real.pi) := by positivity
  have hh := mul_pos hz hl
  nlinarith
