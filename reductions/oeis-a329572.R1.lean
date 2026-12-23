import OMAStatements.S_oeis_a329572

/-!
# Reduction of `oeis-a329572`

The first hypothesis is the infinite-continuation condition for every finite greedy prefix.  It
implies that `a` itself is valid: every finite collection of entries and every seven-term window
can be viewed inside one sufficiently long prefix, where a valid extension is available.  The
second hypothesis is the remaining permutation assertion, surjectivity.
-/

namespace OMA.R_oeis_a329572_R1

open OMA.S_oeis_a329572

/-- Every finite greedy prefix admits an infinite valid continuation. -/
def H1 : Prop := ∀ n, Extendable (terms n)

/-- Every nonnegative integer occurs in the sequence. -/
def H2 : Prop := Function.Surjective a

lemma terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma terms_getD_stable {m n : ℕ} (hmn : m ≤ n) {i : ℕ} (hi : i < m) :
    (terms n).getD i 0 = (terms m).getD i 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [terms, List.getD_append _ _ _ _ (by simp only [terms_length]; omega)]
      exact ih

lemma prefix_valid (h1 : H1) (n : ℕ) : ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i := by
  obtain ⟨f, hf, hprefix⟩ := h1 n
  refine ⟨f, hf, ?_⟩
  intro i hi
  rw [hprefix i (by simpa only [terms_length] using hi)]
  exact terms_getD_stable (m := i + 1) (n := n) (by omega) (by omega)

lemma valid_of_prefixes_extendable (h1 : H1) : Valid a := by
  constructor
  · intro i j hij
    obtain ⟨f, hf, hp⟩ := prefix_valid h1 (max i j + 1)
    apply hf.1
    calc
      f i = a i := hp i (by omega)
      _ = a j := hij
      _ = f j := (hp j (by omega)).symm
  · intro n
    obtain ⟨f, hf, hp⟩ := prefix_valid h1 (n + 7)
    have ha (j : Fin 7) : a (n + (j : ℕ)) = f (n + (j : ℕ)) := by
      have hj := j.isLt
      exact (hp (n + (j : ℕ)) (by omega)).symm
    calc
      primeSums a n = primeSums f n := by
        unfold primeSums
        simp only [ha]
      _ = 12 := hf.2 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329572.main := by
  intro h1 h2
  exact ⟨(valid_of_prefixes_extendable h1).1, h2⟩

end OMA.R_oeis_a329572_R1
