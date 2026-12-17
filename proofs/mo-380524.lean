import OMAStatements.S_mo_380524
import Mathlib

open OMA.S_mo_380524


theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq, ha])
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← sq, hb])
  have hn : ¬ (a * b) ^ 2 ^ 1 = 1 := by
    intro h2
    apply hab
    have : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right (by rw [← sq]; simpa using h2)
    rw [mul_inv_rev, ha', hb'] at this
    exact this.symm
  have := orderOf_eq_prime_pow (p := 2) (n := 1) hn (by simpa using h4)
  simpa using this
