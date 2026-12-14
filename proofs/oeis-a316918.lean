import OMAStatements.S_oeis_a316918

-- Problem: A316918: no infinite decimal-prefix sequence can start below 61 (Angelini, Falcoz).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

-- DISPROOF. With running sums S 0 = 60, S (n+1) = S n + S n / 9, take f 0 = 60 and
-- f (n+1) = S n / 9: S n + S n / 9 = 10 (S n / 9) + S n % 9, so f (n+1) is a decimal prefix.
-- The terms S n / 9 are strictly increasing and jump from 58 (n = 21) to 64 (n = 22), so skip 60.

def S : ℕ → ℕ
  | 0 => 60
  | n + 1 => S n + S n / 9

def f : ℕ → ℕ
  | 0 => 60
  | n + 1 => S n / 9

open OMA.S_oeis_a316918 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316918.main) := fun h => by
  have E (n) : ∑ i ∈ Finset.range (n + 1), f i = S n := by
    induction n <;> simp [Finset.sum_range_succ, *] <;> rfl
  have L (n) : S n = 60 ∨ S n = 66 ∨ S n = 73 ∨ 81 ≤ S n := by
    induction n <;> simp [S] <;> omega
  have M : StrictMono fun n => S n / 9 :=
    strictMono_nat_of_lt_succ fun n => by have := L n; simp only [S]; omega
  have Q (n) : S n / 9 ≠ 60 := by
    have : S 21 / 9 = 58 ∧ S 22 / 9 = 64 := by decide
    have := M.le_iff_le (a := n) (b := 21)
    have := M.le_iff_le (a := 22) (b := n)
    omega
  refine absurd (h f ⟨?_, ?_, ?_⟩) (by decide)
  · rintro (_ | n) <;> simp [f] <;> have := L ‹_› <;> omega
  · rintro (_ | a) (_ | b) e
    exacts [rfl, (Q b e.symm).elim, (Q a e).elim, congrArg _ (M.injective e)]
  · rintro (_ | n) <;> rw [E]
    · rfl
    · have := L n
      simp [f, S, dec, Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < S n + S n / 9), show (S n + S n / 9) / 10 = S n / 9 by omega]
