import Mathlib

/-!
# Atomic range of a normal completely positive idempotent

Source: https://mathoverflow.net/questions/299503
Credit: @mjkang-estrella

The question: L is a completely positive contraction of B(H) into itself, idempotent, with
range a von Neumann algebra; L is normal, "so L(A) = sum of S_i A S_i^*". Is the range a
type I factor when it is a factor? The asker also believes that a von Neumann range is atomic.

Encoding. H is an arbitrary nontrivial complex Hilbert space (not assumed separable).
Normality of L is encoded by the Kraus form the question displays, with an index set of
arbitrary size: by Kraus' theorem (via Stinespring and the structure of normal
representations of B(H)) a completely positive map on B(H) is normal exactly when it has
such a Kraus decomposition, possibly uncountable; the countable index in the question is the
separable case. The sum is written on matrix coefficients and is unconditional (a sum over an
arbitrary index set), with the Kraus operators below denoting the adjoints of the displayed
operators. A factor has scalar center and is of type I precisely when it has a nonzero
minimal projection. Atomicity means that every nonzero projection dominates a minimal one.
For orthogonal projections, p q = q means q is below p.

Answer: yes to both. The statement proves atomicity of the range, and type I when the range
is a factor. Nik Weaver answered the question on MathOverflow by citing Blackadar's theorem
(the range of a normal conditional expectation from a type I algebra is type I and atomic).
-/

universe u

namespace OMA.S_mo_299503

open scoped CStarAlgebra

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Minimal (M : VonNeumannAlgebra H) (q : Op H) : Prop :=
  q ∈ M ∧ IsStarProjection q ∧ q ≠ 0 ∧
  ∀ r ∈ M, IsStarProjection r → q * r = r → r = 0 ∨ r = q

def Factor (M : VonNeumannAlgebra H) : Prop :=
  ∀ a ∈ M, a ∈ M.commutant → ∃ c : ℂ, a = c • (1 : Op H)

theorem main : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (M : VonNeumannAlgebra H) (L : Op H →CP Op H),
    (∀ a, ‖L a‖ ≤ ‖a‖) → (∀ a, L (L a) = L a) → Set.range L = (M : Set (Op H)) →
    (∃ (ι : Type u) (K : ι → Op H), ∀ (a : Op H) (x y : H),
      HasSum (fun i => inner ℂ (K i x) (a (K i y))) (inner ℂ x (L a y))) →
    (Factor M → ∃ q, Minimal M q) ∧
    ∀ p ∈ M, IsStarProjection p → p ≠ 0 → ∃ q, Minimal M q ∧ p * q = q := by
  sorry

end OMA.S_mo_299503
