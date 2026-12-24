import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# First cohomology of the complement of an infinite complex hyperplane arrangement

Source: https://mathoverflow.net/questions/37379
Credit: @thatoneguy006

We use the period description of first complex de Rham cohomology.
By de Rham integration and the degree-one Hurewicz and universal coefficient
theorems, a class is a complex-valued additive character of the fundamental
group of each path component. For the logarithmic form dL/L its character is
the increment of a lifted logarithm along the image of a loop under L.
Dividing L by its value at the basepoint leaves dL/L unchanged.
-/

namespace OMA.S_mo_37379

open Set

abbrev Ambient (n : ℕ) := Fin n → ℂ

def evaluate {n : ℕ} (a z : Ambient n) : ℂ :=
  ∑ i, a i * z i

def hyperplane {n : ℕ} (a : Ambient n) : Set (Ambient n) :=
  {z | evaluate a z = 0}

def complement {n : ℕ} (A : Set (Ambient n)) : Set (Ambient n) :=
  {z | ∀ a ∈ A, evaluate a z ≠ 0}

abbrev Punctured := {z : ℂ // z ≠ 0}

def unitPoint : Punctured := ⟨1, one_ne_zero⟩

noncomputable abbrev Deck := AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I)

noncomputable abbrev covering : ℂ → Punctured := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩

noncomputable def liftPoint : covering ⁻¹' {unitPoint} :=
  ⟨0, by apply Subtype.ext; exact Complex.exp_zero⟩

noncomputable def incrementHom : FundamentalGroup Punctured unitPoint →*
    (Multiplicative Deck)ᵐᵒᵖ :=
  Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite liftPoint

noncomputable def loopIncrement : Additive (FundamentalGroup Punctured unitPoint) →+ ℂ where
  toFun g := ((incrementHom g.toMul).unop.toAdd : Deck).val
  map_zero' := by
    change ((incrementHom 1).unop.toAdd : Deck).val = 0
    rw [map_one]
    rfl
  map_add' g h := by
    change ((incrementHom (g.toMul * h.toMul)).unop.toAdd : Deck).val = _
    rw [map_mul]
    exact add_comm _ _

/-- The period coordinates for first cohomology, with one point in each component. -/
abbrev FirstCohomology {X B : Type} [TopologicalSpace X] (base : B → X) :=
  ∀ i, Additive (FundamentalGroup X (base i)) →+ ℂ

/-- Pointed map to the punctured plane associated to a nonvanishing linear form. -/
noncomputable def normalized {n : ℕ} {A : Set (Ambient n)}
    (a : A) (x : complement A) : C(complement A, Punctured) :=
  ⟨fun z => ⟨evaluate a.val z.val / evaluate a.val x.val,
    div_ne_zero (z.property a.val a.property) (x.property a.val a.property)⟩,
    Continuous.subtype_mk
      (by
        apply Continuous.div_const
        unfold evaluate
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- The cohomology class of the logarithmic form corresponding to a hyperplane. -/
noncomputable def logClass {n : ℕ} {A : Set (Ambient n)} {B : Type}
    (base : B → complement A) (a : A) : FirstCohomology base :=
  fun i => loopIncrement.comp
    ((FundamentalGroup.mapOfEq (y := unitPoint) (normalized a (base i))
      (Subtype.ext (div_self ((base i).property a.val a.property)))).toAdditive)

theorem main : ∀ (n : ℕ) (A : Set (Ambient n)),
    (∀ a ∈ A, a ≠ 0) →
    (hyperplane '' A).Infinite →
    IsOpen (complement A) →
    ∀ (B : Type) (base : B → complement A),
      (∀ x, ∃! i, Joined (base i) x) →
      Module.Finite ℂ (FirstCohomology base) →
      Submodule.span ℂ (Set.range (logClass base)) = ⊤ := by
  sorry

end OMA.S_mo_37379


