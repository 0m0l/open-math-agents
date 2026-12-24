import OMAStatements.S_oeis_a225767
import Mathlib

-- Reduction oeis-a225767.R1 of A225767 (k^5+n prime)
-- Credit: @vmancier
namespace OMA.R_oeis_a225767_R1

def H1 : Prop :=
  ∀ n : ℕ, (∀ m : ℕ, n ≠ m ^ 5) → Even n → ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime

def H2 : Prop :=
  ∀ n : ℕ, (∀ m : ℕ, n ≠ m ^ 5) → Odd n → ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime

section Helpers

open Polynomial in
private theorem not_fifth_pow {n : ℕ}
    (h : Irreducible (X ^ 5 + C (n : ℚ))) : ∀ m : ℕ, n ≠ m ^ 5 := by
  intro m hm
  subst hm
  have hroot : (X ^ 5 + C ((m ^ 5 : ℕ) : ℚ)).IsRoot (-(m : ℚ)) := by
    simp [IsRoot]
    ring
  have hdeg := degree_eq_one_of_irreducible_of_root h hroot
  rw [degree_X_pow_add_C (by norm_num)] at hdeg
  norm_num at hdeg

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225767.main := by
  intro h1 h2 n hirr
  have hn := not_fifth_pow hirr
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a225767_R1
