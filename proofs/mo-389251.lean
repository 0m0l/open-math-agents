import OMAStatements.S_mo_389251
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k hk
  dsimp [q]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast +zetaDelta <;> 
  ring
