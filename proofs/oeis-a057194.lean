import OMAStatements.S_oeis_a057194

-- Strong recursion on n: termwise a ≤ b with b positive and a 2 < b 2 gives the strict product-times-sum bound.
open OMA.S_oeis_a057194 Finset in
lemma K : ∀ n, (0 < n → 0 < b n) ∧ a n ≤ b n ∧ (1 < n → a n < b n)
  | 0 | 1 | 2 => by simp [a, b]
  | n+3 => by
    rw [a, b]
    refine (fun L => ⟨by omega, L.le, fun _ => L⟩) ?_
    exact mul_lt_mul' (prod_le_prod' fun _ _ => (K _).2.1) (sum_lt_sum (fun _ _ => (K _).2.1) ⟨1, by simp [a, b]⟩) (by simp) (prod_pos fun _ _ => (K _).1 (by simp))

theorem OMA.solution : type_of% @OMA.S_oeis_a057194.main := fun n => (K n).2.2
