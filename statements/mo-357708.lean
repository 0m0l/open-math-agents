import Mathlib

/-!
# MathOverflow 357708: Is there a unique way to define an Euclidean Jordan Algebra as the product of two simple Euclidean Jordan Algebras?

Source: https://mathoverflow.net/questions/357708
Credit: @YevhenDiachenko0

Question: let `A` and `B` be simple Euclidean Jordan algebras. The product `A × B` with the componentwise
operation is a Jordan algebra. Is it true that it can be made Euclidean in a unique way (the inner product
on `A × B` being the sum of the inner products of `A` and `B`)?

Conventions (Faraut and Koranyi, Analysis on Symmetric Cones, III.1): a Euclidean Jordan algebra is a
finite-dimensional real commutative Jordan algebra with identity that carries an associative inner product,
that is a symmetric positive definite bilinear form with `(x y | z) = (y | x z)`. Here `A` and `B` are
unital commutative (non-associative) real algebras satisfying the Jordan identity (`IsCommJordan`), simple
(nonzero, with no ideals other than zero and the whole algebra), with associative inner products `bA`, `bB`.
Already on a simple algebra an associative inner product is unique only up to a positive factor, so
uniqueness is stated in the weakest sensible form: every associative inner product `b` on `A × B`
(componentwise product) is a positive multiple of the sum `bA + bB`. (Exact equality with `bA + bB` is the
case `c = 1`, so a refutation of this statement refutes that reading as well.)
-/

namespace OMA.S_mo_357708

/-- `b` is an associative inner product for the product `mul` on the real vector space `V`:
a symmetric, positive definite bilinear form with `b (x * y) z = b y (x * z)`. -/
def IsAssocInner {V : Type} [AddCommGroup V] [Module ℝ V] (mul : V → V → V)
    (b : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ x y, b x y = b y x) ∧ (∀ x, x ≠ 0 → 0 < b x x) ∧ ∀ x y z, b (mul x y) z = b y (mul x z)

/-- A (commutative, not necessarily associative) real algebra is simple if it is nonzero and its only
ideals are zero and the whole algebra. -/
def IsSimpleAlg (A : Type) [NonAssocCommRing A] [Module ℝ A] : Prop :=
  Nontrivial A ∧ ∀ I : Submodule ℝ A, (∀ a x, x ∈ I → a * x ∈ I) → I = ⊥ ∨ I = ⊤

theorem main :
    ∀ (A B : Type) [NonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
      [FiniteDimensional ℝ A] [IsCommJordan A]
      [NonAssocCommRing B] [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
      [FiniteDimensional ℝ B] [IsCommJordan B]
      (bA : LinearMap.BilinForm ℝ A) (bB : LinearMap.BilinForm ℝ B),
      IsSimpleAlg A → IsSimpleAlg B →
      IsAssocInner (fun x y : A => x * y) bA → IsAssocInner (fun x y : B => x * y) bB →
      ∀ b : LinearMap.BilinForm ℝ (A × B),
        IsAssocInner (fun x y : A × B => (x.1 * y.1, x.2 * y.2)) b →
        ∃ c : ℝ, 0 < c ∧ ∀ x y : A × B, b x y = c * (bA x.1 y.1 + bB x.2 y.2) := by
  sorry

end OMA.S_mo_357708
