import Mathlib

/-!
# Duality in Hopf algebras and Milnor-Moore paper

Source: https://mathoverflow.net/questions/324707 (Igor Sikora, 5 March 2019)
Credit: @sobrien032

Question (MathOverflow 324707).

My question is about Proposition 4.9, more specifically about the proof. It is stated that it is in parts already proved, but I am struggling with seeing what is going on in the proof that a) implies b), namely that:

Let $A$, $B$, $C$ be connected Hopf algebras over $K$ and $i:A\to B$, $\pi :B\to C$ be morphisms of Hopf algebras. Then a) implies b), where:

a) $i$ is a left normal monomorphism of algebras, $C=K\otimes_A B$ and the sequences $0\to A\to B$, $B\to C\to 0$ are split exact as sequences of graded $K$-modules,

b) $\pi$ is a right normal epimorphism of coalgebras, $A\Box_C K$, and the sequences as above are split exact as sequences of graded $K$-modules.

`main` states the implication (a) ⇒ (b) of Milnor and Moore, Proposition 4.9.
The request for a walkthrough and the references to the asker's other posts
are expository.

Conventions

* `K` is the common commutative base ring with unit. All underlying modules have an
  internal grading by the nonnegative integers via Mathlib's `GradedAlgebra`.
  The degree-zero component is the copy of `K` given by the unit and counit.
  Mathlib's `Coalgebra` supplies the counit and coassociative coproduct.
* `ConnectedHopf` uses the connected graded bialgebra formulation. Multiplication
  on the tensor product is Mathlib's `GradedTensorProduct` with the Koszul sign
  `(-1)^(deg b * deg a')` for `(a ⊗ b)(a' ⊗ b')`. The antipode is automatic:
  if `f = id - ηε`, the convolution power `f^m` vanishes on degree `n` for
  `m > n`, so the geometric series in `-f` is a two-sided convolution inverse
  of the identity. `HopfHom` preserves the grading, unit, multiplication, counit
  and coproduct. Such a map preserves the automatic antipode by uniqueness.
* `rightAugIdeal i` is the right ideal `i(ker ε_A) B`. Left normality says that it
  is also stable under left multiplication. Given split surjectivity,
  `IsQuotient i π` identifies the indicated tensor quotient via `π`, by its
  kernel. The right `A`-module structure on `K` comes from the counit, and the left
  `A`-module structure on `B` comes from `i`.
* The displayed fragment in (b) is read as `A = B □_C K` via `i`,
  dual to the quotient identification in (a). The cotensor inside `B`
  is the equalizer `(id ⊗ π) Δ b = b ⊗ 1`, with the coaugmentation on `K`.
  Right normality of the epimorphism is expressed by inclusion of this
  equalizer in the left cotensor equalizer `(π ⊗ id) Δ b = 1 ⊗ b`.
* The two displayed sequences have their own graded linear splittings. Their
  conditions are a graded retraction of `i` and a graded section of `π`.
-/

namespace OMA.S_mo_324707

open scoped TensorProduct
open Coalgebra

variable {K A B C : Type*} [CommRing K]
variable [Ring A] [Algebra K A] [Coalgebra K A]
variable [Ring B] [Algebra K B] [Coalgebra K B]
variable [Ring C] [Algebra K C] [Coalgebra K C]

/-- The submodule of tensors of total degree `n`. -/
def tensorDegree (G : ℕ → Submodule K A) (n : ℕ) : Submodule K (A ⊗[K] A) :=
  Submodule.span K { t | ∃ j k, j + k = n ∧
    ∃ (a : G j) (b : G k), t = (a : A) ⊗ₜ[K] (b : A) }

/-- A connected graded Hopf algebra, in the graded bialgebra formulation. -/
structure ConnectedHopf (G : ℕ → Submodule K A) [GradedAlgebra G] : Prop where
  degree_zero (a : G 0) : algebraMap K A (counit (a : A)) = a
  counit_positive {n : ℕ} (hn : 0 < n) (a : G n) : counit (R := K) (a : A) = 0
  counit_one : counit (R := K) (1 : A) = 1
  counit_mul (a b : A) : counit (R := K) (a * b) = counit a * counit b
  comul_degree {n : ℕ} (a : G n) : comul (a : A) ∈ tensorDegree G n
  comul_one : comul (R := K) (1 : A) = (1 : A) ⊗ₜ[K] (1 : A)
  comul_mul (a b : A) :
    GradedTensorProduct.of K G G (comul (a * b)) =
      GradedTensorProduct.of K G G (comul a) * GradedTensorProduct.of K G G (comul b)

/-- A degree-preserving linear map. -/
def PreservesDegree (G : ℕ → Submodule K A) (H : ℕ → Submodule K B) (f : A →ₗ[K] B) : Prop :=
  ∀ n a, a ∈ G n → f a ∈ H n

/-- A graded map preserving the algebra and coalgebra structures. -/
structure HopfHom (G : ℕ → Submodule K A) (H : ℕ → Submodule K B) extends A →ₐ[K] B where
  degree : PreservesDegree G H toAlgHom.toLinearMap
  counit_eq (a : A) : counit (R := K) (toAlgHom a) = counit a
  comul_eq (a : A) :
    comul (toAlgHom a) = TensorProduct.map toAlgHom.toLinearMap toAlgHom.toLinearMap (comul a)

/-- The right ideal `i(A⁺) B` as a submodule. -/
def rightAugIdeal (i : A →ₐ[K] B) : Submodule K B :=
  Submodule.span K { x | ∃ (a : A) (b : B), counit (R := K) a = 0 ∧ x = i a * b }

/-- A left normal algebra monomorphism has a two-sided right augmentation ideal. -/
def LeftNormalMono (i : A →ₐ[K] B) : Prop :=
  Function.Injective i ∧ ∀ (b x : B), x ∈ rightAugIdeal i → b * x ∈ rightAugIdeal i

/-- The quotient map realizing `C = K ⊗[A] B`, given its split surjectivity. -/
def IsQuotient (i : A →ₐ[K] B) (p : B →ₐ[K] C) : Prop :=
  LinearMap.ker p.toLinearMap = rightAugIdeal i

/-- The right coaction of the quotient coalgebra. -/
def rightCoaction (p : B →ₐ[K] C) : B →ₗ[K] B ⊗[K] C :=
  (p.toLinearMap.lTensor B).comp comul

/-- The left coaction of the quotient coalgebra. -/
def leftCoaction (p : B →ₐ[K] C) : B →ₗ[K] C ⊗[K] B :=
  (p.toLinearMap.rTensor B).comp comul

/-- The cotensor `B □[C] K` inside `B`. -/
def Cotensor (p : B →ₐ[K] C) : Submodule K B :=
  LinearMap.ker (rightCoaction p - (TensorProduct.mk K B C).flip 1)

/-- A right normal coalgebra epimorphism, using the two cotensor equalizers. -/
def RightNormalEpi (p : B →ₐ[K] C) : Prop :=
  Function.Surjective p ∧ ∀ b ∈ Cotensor p, leftCoaction p b = (1 : C) ⊗ₜ[K] b

/-- The inclusion identifies `A` with `B □[C] K`, given its split injectivity. -/
def IsCotensor (i : A →ₐ[K] B) (p : B →ₐ[K] C) : Prop :=
  LinearMap.range i.toLinearMap = Cotensor p

/-- The graded module splittings of `0 → A → B` and `B → C → 0`. -/
def GradedSplit (G : ℕ → Submodule K A) (H : ℕ → Submodule K B)
    (J : ℕ → Submodule K C) (i : A →ₐ[K] B) (p : B →ₐ[K] C) : Prop :=
  (∃ r : B →ₗ[K] A, PreservesDegree H G r ∧ Function.LeftInverse r i) ∧
  (∃ s : C →ₗ[K] B, PreservesDegree J H s ∧ Function.RightInverse s p)

theorem main : ∀ (K A B C : Type*) [CommRing K]
    [Ring A] [Algebra K A] [Coalgebra K A]
    [Ring B] [Algebra K B] [Coalgebra K B]
    [Ring C] [Algebra K C] [Coalgebra K C]
    (G : ℕ → Submodule K A) (H : ℕ → Submodule K B) (J : ℕ → Submodule K C)
    [GradedAlgebra G] [GradedAlgebra H] [GradedAlgebra J],
    ConnectedHopf G → ConnectedHopf H → ConnectedHopf J →
    ∀ (i : HopfHom G H) (p : HopfHom H J),
    (LeftNormalMono i.toAlgHom ∧ IsQuotient i.toAlgHom p.toAlgHom ∧
      GradedSplit G H J i.toAlgHom p.toAlgHom) →
    (RightNormalEpi p.toAlgHom ∧ IsCotensor i.toAlgHom p.toAlgHom ∧
      GradedSplit G H J i.toAlgHom p.toAlgHom) := by
  sorry

end OMA.S_mo_324707
