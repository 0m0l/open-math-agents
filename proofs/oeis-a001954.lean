import OMAStatements.S_oeis_a001954

open OMA.S_oeis_a001954 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001954.main) := by
  intro h
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_nonneg 2
  have a12 : a 1 = 5 ∧ a 2 = 8 := by
    constructor <;> apply (Nat.floor_eq_iff' (by decide)).2 <;>
      norm_num <;> constructor <;> nlinarith
  have lower := (h 1 (by decide)).2
  have upper := (h 2 (by decide)).1
  norm_num [a12.1, a12.2, s, show Finset.Icc 1 4 = {1,2,3,4} by decide,
    show Finset.Icc 1 8 = {1,2,3,4,5,6,7,8} by decide] at lower upper
  linarith

