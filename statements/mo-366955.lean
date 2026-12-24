import Mathlib

/-!
# Algebras with a simple preserving duality and finite global dimension

Source: https://mathoverflow.net/questions/366955

Question: Is there a (natural) example of an algebra with a simple preserving duality
(an anti-automorphism preserving pointwise a primitive full set of orthogonal idempotents)
and finite global dimension that is not quasi-hereditary?

We formalize the affirmative answer over every field `k`: for every field `k`, there exists
a finite-dimensional associative unital `k`-algebra `A` that admits an involutive
simple-preserving duality and has finite left global dimension, yet is not quasi-hereditary
(in the standard Cline-Parshall-Scott / Dlab-Ringel sense via heredity chains).
-/

namespace OMA.S_mo_366955

/-- An element `e` of a ring `A` is a primitive idempotent if it is a nonzero idempotent
that cannot be written as a sum of two nonzero orthogonal idempotents. -/
def IsPrimitiveIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ x y : A, IsIdempotentElem x → IsIdempotentElem y →
      x * y = 0 → y * x = 0 → e = x + y → x = 0 ∨ y = 0

/-- A `k`-algebra `A` has a simple-preserving duality if there is an involutive `k`-algebra
anti-automorphism `τ : A ≃ₐ[k] Aᵐᵒᵖ` fixing pointwise a complete set of primitive
orthogonal idempotents. -/
def HasSimplePreservingDuality (k A : Type*) [CommRing k] [Ring A] [Algebra k A] : Prop :=
  ∃ (τ : A ≃ₐ[k] Aᵐᵒᵖ) (n : ℕ) (e : Fin n → A),
    (∀ x, (τ (τ x).unop).unop = x) ∧
    (∀ i, IsPrimitiveIdempotent (e i)) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∑ i, e i = 1) ∧
    (∀ i, τ (e i) = MulOpposite.op (e i))

/-- A ring `A` has finite global dimension if there is a uniform finite bound `n` on the
projective dimension of all left `A`-modules. -/
def HasFiniteGlobalDimension (A : Type) [Ring A] : Prop :=
  ∃ n : ℕ, ∀ M : ModuleCat.{0} A, CategoryTheory.HasProjectiveDimensionLE M n

/-- A two-sided ideal `J` of a ring `A` is a heredity ideal if `J ^ 2 = J`,
`J * rad(A) * J = 0`, and `J` is projective as a left `A`-module. -/
def IsHeredityIdeal {A : Type*} [Ring A] (J : Ideal A) : Prop :=
  J.IsTwoSided ∧
    J * J = J ∧
    J * Ring.jacobson A * J = ⊥ ∧
    Module.Projective A J

/-- A ring `A` is quasi-hereditary (Cline-Parshall-Scott / Dlab-Ringel) if it admits
a finite heredity chain `0 = J_0 ≤ J_1 ≤ ... ≤ J_m = A` of two-sided ideals such that
each quotient `J_{i+1} / J_i` is a heredity ideal in `A / J_i`. -/
def IsQuasiHereditary (A : Type*) [Ring A] : Prop :=
  ∃ (m : ℕ) (J : Fin (m + 1) → Ideal A) (hJ : ∀ i, (J i).IsTwoSided),
    J 0 = ⊥ ∧
    J (Fin.last m) = ⊤ ∧
    Monotone J ∧
    ∀ i : Fin m,
      letI := hJ i.castSucc
      IsHeredityIdeal (Ideal.map (Ideal.Quotient.mk (J i.castSucc)) (J i.succ))

/-- **MathOverflow #366955**: Over every field `k`, there exists a finite-dimensional
`k`-algebra admitting a simple-preserving duality and having finite global dimension
that is not quasi-hereditary. -/
theorem main :
    ∀ (k : Type) [Field k],
      ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
        Module.Finite k A ∧
        HasSimplePreservingDuality k A ∧
        HasFiniteGlobalDimension A ∧
        ¬ IsQuasiHereditary A := by
  sorry

end OMA.S_mo_366955
