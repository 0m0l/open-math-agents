import OMAReductions.R_oeis_a096659_R1

-- Step oeis-a096659.R1.H1: hypothesis H1 of reduction oeis-a096659.R1
-- Credit: @eraZnus
-- For each n = 1..20 an explicit constant C (the least one) makes x^2 + (2n-1)x + C prime for all
-- x <= n; every value is below 1700 and is checked prime by norm_num.

theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n hn1 hn20
  interval_cases n
  · exact ⟨3, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨3, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨5, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨23, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨31, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨47, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨59, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨13, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨29, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨17, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨37, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨23, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨47, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨73, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨251, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨281, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨313, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨347, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨383, fun x hx => by interval_cases x <;> norm_num⟩
  · exact ⟨421, fun x hx => by interval_cases x <;> norm_num⟩
