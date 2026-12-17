import OMAStatements.S_mo_483445

open Complex OMA.S_mo_483445

theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  have hp : ∀ j : Fin 2, Nat.Prime (![3, 2] j) ∧ 0 < (![2, 1] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j <;> decide
  have hi : Function.Injective (![3, 2] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hij
  have he := h 2 ![3, 2] ![2, 1] ![1, 0] 1 hp hi
  have hdiff := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he
  norm_num [Fin.prod_univ_two, Fin.sum_univ_two, localC, localD, primePower] at hdiff
  have hperiod : Complex.exp (2 * Real.pi * I * (↑(1 : ℕ) : ℂ) / ↑(3 : ℕ)) = 1 := by
    convert hdiff using 2
    push_cast
    ring
  have hdiv : (3 : ℕ) ∣ 1 :=
    (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide)).mp hperiod
  exact (by decide : ¬ (3 : ℕ) ∣ 1) hdiv
