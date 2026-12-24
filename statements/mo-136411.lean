import Mathlib

namespace OMA.S_mo_136411

/-- Formalization of the coherence of the subfactor equivalence specifications in MO 136411:
1. For any type `F` of factors with a tensor operation `tens : F → F → F` and left unit `I`,
   any equivalence relation `rel` on pairs `F × F` satisfying specification (3)
   automatically satisfies specification (2), and specification (2) implies specification (1).
2. The specifications (1), (2), (3) are coherently realized by a non-trivial equivalence
   relation on `ℕ × ℕ` with `tens = (· + ·)`. -/
theorem main :
    (∀ (F : Type) (tens : F → F → F) (I : F),
      (∀ M : F, tens I M = M) →
      ∀ (rel : F × F → F × F → Prop), Equivalence rel →
        ((∀ P Q R S M N : F,
            rel (P, Q) (R, S) ↔ rel (tens P M, tens Q M) (tens R N, tens S N)) →
         (∀ P Q M N : F, rel (tens P M, tens Q M) (tens P N, tens Q N))) ∧
        ((∀ P Q M N : F, rel (tens P M, tens Q M) (tens P N, tens Q N)) →
         (∀ M N : F, rel (M, M) (N, N)))) ∧
    (∃ rel : ℕ × ℕ → ℕ × ℕ → Prop,
      Equivalence rel ∧
      (∀ m n : ℕ, rel (m, m) (n, n)) ∧
      (∀ p q m n : ℕ, rel (p + m, q + m) (p + n, q + n)) ∧
      (∀ p q r s m n : ℕ, rel (p, q) (r, s) ↔ rel (p + m, q + m) (r + n, s + n)) ∧
      ¬ rel (0, 0) (0, 1)) := by
  sorry

end OMA.S_mo_136411
