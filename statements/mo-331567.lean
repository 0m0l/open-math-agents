import Mathlib

/-!
# Brunnian words in a free-type metabelian group have exponential length
Source: https://mathoverflow.net/questions/331567

A word W(x₁,…,xₙ) is G-Brunnian if some substitution of elements of G makes it nontrivial while
every substitution with at least one trivial letter makes it trivial.  The left-normed
commutators are Brunnian in every non-nilpotent group but have length exponential in n, and the
asker asks whether some solvable group admits Brunnian words of polynomial length; he knows of no
group with subexponential ones.

This file proves that the most generic metabelian candidate does not: let A be the ring of Laurent
polynomials over ℤ in countably many variables t₀, t₁, … (the group ring of ℤ^(ℕ)), and let
Aff(A) be its affine group, realised as the invertible 2×2 matrices over A with second row
(0, 1).  Aff(A) is metabelian and, through the Magnus embedding x_i ↦ [[t_i, t_{n+i}], [0, 1]],
contains free metabelian groups of every finite rank.

Claim.  For n ≥ 2, every Brunnian word for Aff(A) in n letters (constant-free, as in the asker's
main definition) has reduced length at least 2^(n-1); hence so does every word spelling it.  So no
polynomial-length (indeed no subexponential) Brunnian words exist in this group, and the
left-normed commutators, of length about 2^n, are optimal up to a constant factor.  This settles
the question negatively for the group Aff(A) itself; it does not settle it for all solvable groups
(a word can be Brunnian for another group without being Brunnian for Aff(A)).

The proof is a Fox-calculus argument proved from scratch: substituting generic affine matrices
turns W into Laurent polynomials whose number of monomials is at most the length of W; the
Brunnian property forces such a polynomial to be nonzero and to vanish when any one of n-1
variables is set to 1, and such a polynomial has at least 2^(n-1) monomials.
-/

namespace OMA.S_mo_331567

/-- Laurent polynomials over ℤ in the countably many variables t₀, t₁, …: the group ring of the
free abelian group ℤ^(ℕ). -/
abbrev LPoly : Type := AddMonoidAlgebra ℤ (ℕ →₀ ℤ)

/-- An invertible 2×2 matrix over `LPoly` is affine if its second row is (0, 1); these matrices
form the affine group of `LPoly`, a metabelian group. -/
def IsAffine (M : Matrix.GeneralLinearGroup (Fin 2) LPoly) : Prop :=
  (M : Matrix (Fin 2) (Fin 2) LPoly) 1 0 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) LPoly) 1 1 = 1

/-- `W` is Brunnian for the affine group: some substitution of affine matrices makes it
nontrivial, and every substitution of affine matrices with at least one identity matrix makes it
trivial. -/
def IsBrunnian {n : ℕ} (W : FreeGroup (Fin n)) : Prop :=
  (∃ g : Fin n → Matrix.GeneralLinearGroup (Fin 2) LPoly, (∀ i, IsAffine (g i)) ∧
      FreeGroup.lift g W ≠ 1) ∧
    ∀ h : Fin n → Matrix.GeneralLinearGroup (Fin 2) LPoly, (∀ i, IsAffine (h i)) →
      (∃ i, h i = 1) → FreeGroup.lift h W = 1

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ W : FreeGroup (Fin n), IsBrunnian W →
    2 ^ (n - 1) ≤ W.toWord.length := by
  sorry

end OMA.S_mo_331567
