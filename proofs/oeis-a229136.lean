import OMAStatements.S_oeis_a229136
-- Source: https://oeis.org/A229136
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572e11ebc6349f1d0ab3fb223f0230b1ab861326/proofs/oeis-a229136.lean
-- The four residue counts follow the same transition. Strong induction
-- uses its scalar recurrence once the first three values are checked.
open OMA.S_oeis_a229136

theorem e (n : ℕ) (r : ZMod 4) :
    count n r = ∑ y : Fin n → Fin 4, if ∑ i, digitSquare (y i) = r then 1 else 0 := by
  unfold count solutions
  rw [Fintype.card_subtype, Finset.card_filter]

theorem c (n : ℕ) (r : ZMod 4) :
    count (n + 1) r = 2 * count n r + 2 * count n (r - 1) := by
  simp only [e]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 4).sum_comp]
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four]
  simp only [show digitSquare 0 = 0 by decide, show digitSquare 1 = 1 by decide,
    show digitSquare 2 = 0 by decide, show digitSquare 3 = 1 by decide, zero_add]
  simp only [add_comm (1 : ZMod 4), ← eq_sub_iff_add_eq]
  ring

theorem d (n : ℕ) (r : ZMod 4) :
    (count (n + 4) r : ℤ) = 8 * count (n + 3) r - 24 * count (n + 2) r + 32 * count (n + 1) r := by
  simp only [c]
  push_cast
  have e : ∀ s : ZMod 4, s - 1 - 1 - 1 - 1 = s := by decide
  simp only [e]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a229136.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n < 4
    · interval_cases n <;> decide +kernel
    obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
    unfold a at *
    rw [d m,ih (m+3) (by omega) (by omega),ih (m+2) (by omega) (by omega),
      ih (m+1) (by omega) (by omega),b]
    simp
    ring
