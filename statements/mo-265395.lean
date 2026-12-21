import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Injective
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.SetTheory.Cardinal.Basic

namespace OMA.S_mo_265395

/-- Arrows of the double quiver `Q_n` of Dynkin type `A_n` on `n` vertices `Fin n`: for each
`i` with `i + 1 < n`, one forward arrow `i -> i + 1` and one backward arrow `i + 1 -> i`. -/
inductive DoubleTypeAArrow {n : ℕ} : Fin n → Fin n → Type
  | fwd (i j : Fin n) (h : j.val = i.val + 1) : DoubleTypeAArrow i j
  | bwd (i j : Fin n) (h : i.val = j.val + 1) : DoubleTypeAArrow i j

/-- The `Quiver` structure on `Fin n` for the double type-`A_n` quiver `Q_n`. -/
instance doubleTypeAQuiver (n : ℕ) : Quiver (Fin n) where
  Hom := DoubleTypeAArrow

/-- Evaluation of a directed path in `Q_n` inside a ring `A`, given vertex elements `e` and
arrow elements `arr`. -/
def evalPath {n : ℕ} {A : Type} [Ring A] (e : Fin n → A)
    (arr : ∀ {u v : Fin n}, (u ⟶ v) → A) {u v : Fin n} (p : Quiver.Path u v) : A :=
  Quiver.Path.rec (motive := fun _ _ => A) (e u) (fun _ a acc => acc * arr a) p

/-- A `K`-algebra `A` is an admissible bound-quiver algebra `K Q_n / I` on the double type-`A_n`
quiver `Q_n` (with `R^r <= I <= R^2` for some `r >= 2`, where `R` is the arrow ideal of `K Q_n`)
if `A` carries complete pairwise orthogonal vertex idempotents `e` and compatible arrow generators
`arr` whose path evaluations span `A`, vanish in length at least `r`, and have no vertex idempotent
or arrow lying in the `K`-span of paths of length at least `2`. -/
def IsAdmissibleDoubleTypeAAlgebra (K : Type) [Field K] (n : ℕ) (A : Type) [Ring A]
    [Algebra K A] : Prop :=
  ∃ (e : Fin n → A) (arr : ∀ {u v : Fin n}, (u ⟶ v) → A),
    (∀ v : Fin n, e v * e v = e v) ∧
    (∀ u v : Fin n, u ≠ v → e u * e v = 0) ∧
    (∑ v : Fin n, e v = 1) ∧
    (∀ {u v : Fin n} (a : u ⟶ v), e u * arr a = arr a ∧ arr a * e v = arr a) ∧
    (∃ r : ℕ, 2 ≤ r ∧
      ∀ (u v : Fin n) (p : Quiver.Path u v), r ≤ p.length → evalPath e arr p = 0) ∧
    (Submodule.span K
      {x : A | ∃ (u v : Fin n) (p : Quiver.Path u v), x = evalPath e arr p} = ⊤) ∧
    (let radSq : Submodule K A := Submodule.span K
        {x : A | ∃ (u v : Fin n) (p : Quiver.Path u v), 2 ≤ p.length ∧ x = evalPath e arr p};
      (∀ v : Fin n, e v ∉ radSq) ∧
      (∀ {u v : Fin n} (a : u ⟶ v), arr a ∉ radSq))

/-- Bundled self-injective admissible bound-quiver algebra `K Q_n / I` over `K` of Loewy length
at most `m` (that is, the `m`-th power of the Jacobson radical `Ring.jacobson A` is zero). -/
structure SelfInjectiveDoubleTypeAAlgebra (K : Type) [Field K] (n m : ℕ) : Type 1 where
  carrier : Type
  instRing : Ring carrier
  instAlgebra : Algebra K carrier
  admissible : @IsAdmissibleDoubleTypeAAlgebra K _ n carrier instRing instAlgebra
  selfInjective : @Module.Injective carrier instRing carrier instRing.toAddCommGroup
    (@Semiring.toModule carrier instRing.toSemiring)
  loewyLengthLE : (@Ring.jacobson carrier instRing) ^ m = ⊥

/-- Equivalence relation of `K`-algebra isomorphism on `SelfInjectiveDoubleTypeAAlgebra K n m`. -/
def selfInjectiveIsoSetoid (K : Type) [Field K] (n m : ℕ) :
    Setoid (SelfInjectiveDoubleTypeAAlgebra K n m) where
  r A B := Nonempty (@AlgEquiv K A.carrier B.carrier _ A.instRing.toSemiring
    B.instRing.toSemiring A.instAlgebra B.instAlgebra)
  iseqv :=
    ⟨fun A => ⟨@AlgEquiv.refl K A.carrier _ A.instRing.toSemiring A.instAlgebra⟩,
     fun {A B} ⟨f⟩ => ⟨@AlgEquiv.symm K A.carrier B.carrier _ A.instRing.toSemiring
       B.instRing.toSemiring A.instAlgebra B.instAlgebra f⟩,
     fun {A B C} ⟨f⟩ ⟨g⟩ => ⟨@AlgEquiv.trans K A.carrier B.carrier C.carrier _
       A.instRing.toSemiring B.instRing.toSemiring C.instRing.toSemiring
       A.instAlgebra B.instAlgebra C.instAlgebra f g⟩⟩

/-- Cardinality `a_{n, m}(K)` of `K`-algebra isomorphism classes of self-injective admissible
bound-quiver algebras `K Q_n / I` of Loewy length at most `m` on the double type-`A_n` quiver. -/
noncomputable def selfInjectiveIsoCount (K : Type) [Field K] (n m : ℕ) : Cardinal.{1} :=
  Cardinal.mk (Quotient (selfInjectiveIsoSetoid K n m))

/-- For every `n >= 2` and `m >= 2`, is the number `a_{n, m}(K)` of `K`-algebra isomorphism
classes of self-injective admissible bound-quiver algebras `K Q_n / I` of Loewy length at most `m`
on the double type-`A_n` quiver `Q_n` independent of the ground field `K`? -/
theorem main :
    ∀ (n m : ℕ), 2 ≤ n → 2 ≤ m →
      ∀ (K L : Type) [Field K] [Field L],
        selfInjectiveIsoCount K n m = selfInjectiveIsoCount L n m := by
  sorry

end OMA.S_mo_265395
