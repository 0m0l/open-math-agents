import OMAStatements.S_oeis_a274318

-- Reduction oeis-a274318.R1 of A274318: main diagonal of the greedy Sudoku-type array A269526.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves injectivity: diagonal cells (n,n), (m,m) lie on a common diagonal and the earlier
-- one precedes the later, so the greedy value at the later cell avoids the earlier value (the
-- defining set is nonempty since only finitely many cells precede a given cell).
-- H1, H2: every odd / even value v >= 1 occurs on the diagonal (the open surjectivity part).

namespace OMA.R_oeis_a274318_R1

open OMA.S_oeis_a274318

def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T →
  ∀ v : ℕ, Odd v → ∃ n : ℕ, 1 ≤ n ∧ T n n = v

def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T →
  ∀ v : ℕ, 1 ≤ v → Even v → ∃ n : ℕ, 1 ≤ n ∧ T n n = v

lemma mem (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 ≤ T n k ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ T n k := by
  rw [hT n k hn hk]
  apply Nat.sInf_mem (s := {v : ℕ | 1 ≤ v ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ v})
  refine ⟨1 + ∑ i ∈ Finset.range (n + k + 1), ∑ j ∈ Finset.range (n + k + 1), T i j, by omega, ?_⟩
  intro n' k' _ _ hp _
  have hb : n' + k' ≤ n + k := by unfold Precedes at hp; omega
  have h1 : T n' k' ≤ ∑ j ∈ Finset.range (n + k + 1), T n' j :=
    Finset.single_le_sum (f := fun j => T n' j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h2 : ∑ j ∈ Finset.range (n + k + 1), T n' j ≤
      ∑ i ∈ Finset.range (n + k + 1), ∑ j ∈ Finset.range (n + k + 1), T i j :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (n + k + 1), T i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  omega

lemma diag_ne (T : ℕ → ℕ → ℕ) (hT : IsSudokuArray T) (n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) :
    T n n ≠ T m m := by
  have := (mem T hT m m (by omega) (by omega)).2 n n hn hn
    (Or.inl (by omega)) (Or.inr (Or.inr (Or.inr (by omega))))
  exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274318.main := by
  intro h1 h2 T hT
  refine ⟨fun n m hn hm he => ?_, fun v hv => ?_⟩
  · rcases lt_trichotomy n m with h | h | h
    · exact absurd he (diag_ne T hT n m hn h)
    · exact h
    · exact absurd he.symm (diag_ne T hT m n hm h)
  · rcases Nat.even_or_odd v with he | ho
    · exact h2 T hT v hv he
    · exact h1 T hT v ho

end OMA.R_oeis_a274318_R1
