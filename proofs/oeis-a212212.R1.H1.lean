import OMAReductions.R_oeis_a212212_R1

namespace OMA_A212212_H1

def piTable : List ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10,
   10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
   16, 16, 16, 16, 16, 16, 17, 17]

theorem pi_step (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 :=
  Nat.count_succ (p := Nat.Prime) (n + 1)

theorem pi_key : ∀ n : ℕ, n ≤ 60 → Nat.primeCounting n = piTable.getD n 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [Nat.primeCounting_zero]
    rfl
  | succ n ih =>
    intro h
    rw [pi_step, ih (by omega)]
    have hn : n < 60 := by omega
    interval_cases n <;> (norm_num <;> decide)

end OMA_A212212_H1

theorem OMA.solution : OMA.R_oeis_a212212_R1.H1 := by
  intro x y hy hyx hx
  rw [OMA_A212212_H1.pi_key x (by omega), OMA_A212212_H1.pi_key y (by omega),
    OMA_A212212_H1.pi_key (x + y) (by omega)]
  have hx2 : 2 ≤ x := by omega
  interval_cases x <;> interval_cases y <;> decide
