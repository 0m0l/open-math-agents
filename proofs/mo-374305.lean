import OMAStatements.S_mo_374305

-- Problem: MO 374305 (among k ≤ 8, (k!)² + 1 is prime exactly for k ≤ 5; a finite check)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k h1 h2
  interval_cases k <;> norm_num
