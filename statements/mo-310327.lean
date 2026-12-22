import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Equational Noetherianity of affine algebraic universal algebras

Source: arsmath, MathOverflow 310327, "Is there a theory of algebraic
universal algebra?"
https://mathoverflow.net/questions/310327/is-there-a-theory-of-algebraic-universal-algebra

The question asks for results that genuinely use algebraic geometry.
Here is a uniform theorem for affine varieties with regular operations,
including affine algebraic groups and monoids and arbitrary systems of
algebraic operations. Embed the variety in affine d-space. Each coordinate
of each operation on its powers is represented by a polynomial. Terms can
then be evaluated in ambient coordinates, and hence also on the variety.
For example, inversion on GL is polynomial after adjoining the coordinate
for the inverse determinant. Nullary operations allow named parameters.

For arbitrary finitary signatures and any family of term equations in
finitely many variables, a finite subfamily generates the same ideal of
coordinate differences. It therefore defines the same solutions uniformly
over every commutative base algebra, even with nilpotents. The result
holds already on the ambient space, hence on every affine subvariety
preserved by the operations, with no dependence on its defining equations.
We allow every Noetherian coefficient ring, in particular every field.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_310327

open MvPolynomial

inductive Term {Op : Type} (ar : Op → ℕ) (V : Type) where
  | var (v : V)
  | app (o : Op) (args : Fin (ar o) → Term ar V)

variable {Op V D I K : Type} {ar : Op → ℕ} [CommRing K]

abbrev Operations (K D : Type) [CommRing K] (ar : Op → ℕ) :=
  (o : Op) → D → MvPolynomial (Fin (ar o) × D) K

noncomputable def coord (p : Operations K D ar) : Term ar V → D → MvPolynomial (V × D) K
  | .var v, j => X (v, j)
  | .app o args, j => bind₁ (fun u => coord p (args u.1) u.2) (p o j)

noncomputable def interpret {B : Type} [CommRing B] [Algebra K B]
    (p : Operations K D ar) (x : V → D → B) : Term ar V → D → B
  | .var v, j => x v j
  | .app o args, j => aeval (fun u => interpret p x (args u.1) u.2) (p o j)

noncomputable def equationIdeal (p : Operations K D ar) (s t : I → Term ar V) (J : Set I) :
    Ideal (MvPolynomial (V × D) K) :=
  Ideal.span {q | ∃ i ∈ J, ∃ j, coord p (s i) j - coord p (t i) j = q}

theorem main :
    ∀ (K : Type) [CommRing K] [IsNoetherianRing K]
      {Op V D I : Type} [Finite V] [Finite D] (ar : Op → ℕ)
      (p : Operations K D ar) (s t : I → Term ar V),
    ∃ F : Finset I,
      equationIdeal p s t F = equationIdeal p s t Set.univ ∧
      ∀ (B : Type) [CommRing B] [Algebra K B] (x : V → D → B),
        (∀ i ∈ F, interpret p x (s i) = interpret p x (t i)) ↔
        ∀ i, interpret p x (s i) = interpret p x (t i) := by
  sorry

end OMA.S_mo_310327
