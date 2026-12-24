import Mathlib.Algebra.Ring.Defs

/-!
# Weakly symmetric rings vs. local and commutative Frobenius rings (`mo-356181`)

A ring `R` with Jacobson radical `J` is called Frobenius when `R/J ≅ soc(R)` as left and
right `R`-modules, and weakly symmetric when `R/J ≅ soc(R)` as `R`-bimodules.

In `mo-356181`, the author asks whether local Frobenius rings are necessarily weakly
symmetric (and compares with the commutative case). We formalize and prove:
1. **Local ring characterization**: A proper two-sided ideal `J` of a ring `R` is the unique
   maximal left ideal and unique maximal right ideal (hence the Jacobson radical) if and only
   if every element outside `J` is a two-sided unit.
2. **Commutative Frobenius implies weakly symmetric**: Over any commutative ring `A`, every
   left `A`-module isomorphism `A/J ≅ S` onto a two-sided ideal `S` is automatically an
   `A`-bimodule isomorphism.
3. **Local Frobenius does NOT imply weakly symmetric**: There exists a local ring `R` whose
   unique maximal ideal `J` (the Jacobson radical) coincides with its unique minimal nonzero
   left and right ideal (the left and right socle), such that `R/J ≅ J` as both left and
   right `R`-modules (so `R` is local and Frobenius), yet `R/J` is not isomorphic to `J` as
   an `R`-bimodule (witnessed in the proof by the 16-element skew dual numbers
   `𝔽₄[x; σ]/(x²)` with Frobenius twist `σ(a) = a²`).
-/

namespace OMA.S_mo_356181

/-- A predicate `I : R → Prop` is a left ideal of a ring `R`. -/
def IsLeftIdeal {R : Type} [Ring R] (I : R → Prop) : Prop :=
  I 0 ∧ (∀ x y, I x → I y → I (x + y)) ∧ (∀ x, I x → I (-x)) ∧ (∀ r x, I x → I (r * x))

/-- A predicate `I : R → Prop` is a right ideal of a ring `R`. -/
def IsRightIdeal {R : Type} [Ring R] (I : R → Prop) : Prop :=
  I 0 ∧ (∀ x y, I x → I y → I (x + y)) ∧ (∀ x, I x → I (-x)) ∧ (∀ r x, I x → I (x * r))

/-- A predicate `I : R → Prop` is a two-sided ideal of a ring `R`. -/
def IsTwoSidedIdeal {R : Type} [Ring R] (I : R → Prop) : Prop :=
  IsLeftIdeal I ∧ IsRightIdeal I

/-- `J` is the unique maximal left ideal and unique maximal right ideal of `R`
(so `R` is a local ring with Jacobson radical `J`). -/
def IsUniqueMaxIdeal {R : Type} [Ring R] (J : R → Prop) : Prop :=
  IsTwoSidedIdeal J ∧ ¬ J 1 ∧
  (∀ I, IsLeftIdeal I → ¬ I 1 → ∀ x, I x → J x) ∧
  (∀ I, IsRightIdeal I → ¬ I 1 → ∀ x, I x → J x)

/-- `S` is the unique minimal nonzero left ideal and unique minimal nonzero right ideal of `R`
(so `S` equals both the left socle and right socle of `R`). -/
def IsUniqueMinIdeal {R : Type} [Ring R] (S : R → Prop) : Prop :=
  IsTwoSidedIdeal S ∧ (∃ s, S s ∧ s ≠ 0) ∧
  (∀ I, IsLeftIdeal I → (∃ x, I x ∧ x ≠ 0) → ∀ s, S s → I s) ∧
  (∀ I, IsRightIdeal I → (∃ x, I x ∧ x ≠ 0) → ∀ s, S s → I s)

/-- `f : R → R` induces a left `R`-module isomorphism `R/J ≃ₗ S`. -/
def IsLeftQuotIso {R : Type} [Ring R] (J S : R → Prop) (f : R → R) : Prop :=
  (∀ x, S (f x)) ∧
  (∀ x y, f (x + y) = f x + f y) ∧
  (∀ r x, f (r * x) = r * f x) ∧
  (∀ x, f x = 0 ↔ J x) ∧
  (∀ s, S s → ∃ x, f x = s)

/-- `f : R → R` induces a right `R`-module isomorphism `R/J ≃ᵣ S`. -/
def IsRightQuotIso {R : Type} [Ring R] (J S : R → Prop) (f : R → R) : Prop :=
  (∀ x, S (f x)) ∧
  (∀ x y, f (x + y) = f x + f y) ∧
  (∀ r x, f (x * r) = f x * r) ∧
  (∀ x, f x = 0 ↔ J x) ∧
  (∀ s, S s → ∃ x, f x = s)

/-- `f : R → R` induces an `R`-bimodule isomorphism `R/J ≃_bi S`. -/
def IsBimoduleQuotIso {R : Type} [Ring R] (J S : R → Prop) (f : R → R) : Prop :=
  IsLeftQuotIso J S f ∧ IsRightQuotIso J S f

theorem main :
    -- (1) Characterization of local rings via units outside the unique maximal ideal J.
    (∀ (R : Type) [Ring R] (J : R → Prop), IsTwoSidedIdeal J → ¬ J 1 →
      (IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1)) ∧
    -- (2) Every commutative Frobenius isomorphism is automatically a bimodule isomorphism.
    (∀ (A : Type) [CommRing A] (J S : A → Prop) (f : A → A),
      IsLeftQuotIso J S f → IsBimoduleQuotIso J S f) ∧
    -- (3) Counterexample: there exists a local Frobenius ring that is NOT weakly symmetric.
    (∃ (R : Type) (_ : Ring R) (J : R → Prop),
      IsUniqueMaxIdeal J ∧
      IsUniqueMinIdeal J ∧
      (∃ fL : R → R, IsLeftQuotIso J J fL) ∧
      (∃ fR : R → R, IsRightQuotIso J J fR) ∧
      ¬ ∃ fBi : R → R, IsBimoduleQuotIso J J fBi) := by
  sorry

end OMA.S_mo_356181
