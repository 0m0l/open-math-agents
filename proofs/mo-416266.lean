import OMAStatements.S_mo_416266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have h1 := Subgroup.card_subgroup_dvd_card H
  have h2 := Subgroup.card_subgroup_dvd_card K
  rw [hH] at h1
  rw [hK] at h2
  have h3 := Nat.lcm_dvd h1 h2
  have hl : Nat.lcm 696729600 10321920 = 1393459200 := by norm_num
  rw [hl] at h3
  exact Nat.le_of_dvd Nat.card_pos h3
