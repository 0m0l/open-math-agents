import OMAStatements.S_mo_416694

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hc, h0, h1, hinj⟩
  have hcont : ContinuousOn (fun t => H t 0 - H t 1) (Set.Icc 0 1) := (hc 0).sub (hc 1)
  have hz : (0:ℝ) ∈ Set.Icc ((fun t => H t 0 - H t 1) 0) ((fun t => H t 0 - H t 1) 1) := by
    simp [h0, h1]
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (zero_le_one) hcont hz
  have : H t 0 = H t 1 := sub_eq_zero.mp hzt
  exact absurd (hinj t ht this) (by decide)
