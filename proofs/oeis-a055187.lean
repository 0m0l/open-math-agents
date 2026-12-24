import OMAStatements.S_oeis_a055187

/- The original disproof of Cloitre's conjecture in #71481 used the upper
   bound at term 240. The fifth term already violates the lower bound. -/

open OMA.S_oeis_a055187

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055187.main) := by
  intro h
  have bound := (h.2.1 5 (by decide)).1
  have value : a 5 = 1 := by decide +kernel
  rw [value, Nat.cast_one] at bound
  push_cast at bound
  have hs : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith
