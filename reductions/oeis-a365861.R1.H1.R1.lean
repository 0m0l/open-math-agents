import OMAReductions.R_oeis_a365861_R1

/-!
# Reduction oeis-a365861.R1.H1.R1: injectivity from well-definedness

Each new term is the least element of the candidate set, and every candidate avoids the
earlier terms. So, as long as the candidate set is nonempty at every step, the sequence
never repeats. We prove this, which leaves only the nonemptiness. That is split by the
parity of the last term: an even last term versus an odd one, which need different
arguments since both `k - L` and `k + L` must be semiprimes.
-/

namespace OMA.R_oeis_a365861_R1_H1_R1

open OMA.S_oeis_a365861

-- Credit: @josephabickel

/-- When the last term is even, the candidate set is nonempty. -/
def H1 : Prop := ∀ n : ℕ, Even ((terms n).getLastD 0) →
  {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
    IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)}.Nonempty

/-- When the last term is odd, the candidate set is nonempty. -/
def H2 : Prop := ∀ n : ℕ, ¬ Even ((terms n).getLastD 0) →
  {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
    IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)}.Nonempty

theorem last_succ (n : ℕ) : (terms (n + 1)).getLastD 0 =
    sInf {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧ IsSemi (k + (terms n).getLastD 0)} := by
  simp [terms]

theorem last_mem (n : ℕ) : (terms n).getLastD 0 ∈ terms n := by
  cases n with
  | zero => simp [terms]
  | succ n => rw [last_succ]; simp [terms]

theorem terms_mono {m n : ℕ} (h : m ≤ n) : ∀ x ∈ terms m, x ∈ terms n := by
  induction n, h using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ n _ ih =>
    intro x hx
    simp only [terms, List.mem_append]
    exact Or.inl (ih x hx)

theorem last_not_mem (hne : ∀ n : ℕ, {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧
      IsSemi (k + (terms n).getLastD 0)}.Nonempty) (n : ℕ) :
    (terms (n + 1)).getLastD 0 ∉ terms n := by
  rw [last_succ]
  exact (Nat.sInf_mem (hne n)).2.1

theorem main : H1 → H2 → OMA.R_oeis_a365861_R1.H1 := by
  intro h1 h2
  have hne : ∀ n : ℕ, {k : ℕ | IsSemi k ∧ k ∉ terms n ∧
      IsSemi (Nat.dist k ((terms n).getLastD 0)) ∧
      IsSemi (k + (terms n).getLastD 0)}.Nonempty := by
    intro n
    by_cases he : Even ((terms n).getLastD 0)
    · exact h1 n he
    · exact h2 n he
  have key : ∀ i j : ℕ, i < j → (terms i).getLastD 0 ≠ (terms j).getLastD 0 := by
    intro i j hij heq
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    apply last_not_mem hne j'
    rw [← heq]
    exact terms_mono (by omega) _ (last_mem i)
  intro i hi j hj hij
  simp only [Set.mem_Ici] at hi hj
  unfold a at hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key _ _ (by omega))
  · exact h
  · exact absurd hij.symm (key _ _ (by omega))

end OMA.R_oeis_a365861_R1_H1_R1
