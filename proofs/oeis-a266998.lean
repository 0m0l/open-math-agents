import OMAStatements.S_oeis_a266998

open OMA.S_oeis_a266998

-- Kernel decide on f itself for small n; strong induction with the one-digit recursion of f for the rest.
theorem OMA.solution : type_of% @OMA.S_oeis_a266998.main := by
  have Q (n) : 0 < n → 0 < f n ∧ f n < max n 61 := by
    refine Nat.strong_induction_on n fun n ih h => if c : n < 200 then (by decide +kernel : ∀ n < 200, 0 < n → 0 < f n ∧ f n < max n 61) n c h else ?_
    have := ih (n / 10) (by omega) (by omega)
    have := n.mod_lt (by norm_num : 10 > 0)
    rw [show f n = n % 10 * (n % 10 + 1) / 2 + f (n / 10) by simp [f, h]]
    interval_cases n % 10 <;> omega
  refine fun n => Nat.strong_induction_on n fun n ih h => if c : n < 61 then ((by decide +kernel : ∀ n < 61, 0 < n → ∃ k < 16, f^[k] n = 1) n c h).imp fun _ => And.right else ?_
  have ⟨a, b⟩ := Q n h
  have ⟨k, e⟩ := ih _ (by omega) a
  exact ⟨k + 1, e⟩
