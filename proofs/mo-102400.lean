import OMAStatements.S_mo_102400

open OMA.S_mo_102400

theorem OMA.solution : type_of% @OMA.S_mo_102400.main := by
  -- In one-based order the signed indices are
  -- 1, 1, 3, 2, 1, 4, 5, 4, 3, −6, −5, 4, −2, −3, 2, 1.
  refine ⟨[(0, true), (0, true), (2, true), (1, true),
    (0, true), (3, true), (4, true), (3, true),
    (2, true), (5, false), (4, false), (3, true),
    (1, false), (2, false), (1, true), (0, true)], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> decide
