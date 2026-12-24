import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Monotonicity of the relative Noether number

Source: https://mathoverflow.net/questions/36369
Question by darij grinberg. Formalization by @deepqntm.

For a finite group `G` over a field of characteristic zero, the question asks
whether `β(G, H) ≤ β(G, H')` whenever `H' ≤ H`. The statement compares the
admissible integer degree bounds whose least elements give these numbers.
-/

namespace OMA.S_mo_36369

abbrev CoordinateRing (K : Type*) [Field K] (n : ℕ) :=
  SymmetricAlgebra K (Module.Dual K (Fin n → K))

/-- The action on polynomial functions induced by the dual representation. -/
noncomputable def coordinateAction {K : Type*} [Field K] {G : Type*} [Group G]
    {n : ℕ} (ρ : Representation K G (Fin n → K)) (g : G) :
    CoordinateRing K n →ₐ[K] CoordinateRing K n :=
  SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι K (Module.Dual K (Fin n → K))).comp (ρ g⁻¹).dualMap)

def invariants {K : Type*} [Field K] {G : Type*} [Group G] {n : ℕ}
    (ρ : Representation K G (Fin n → K)) (H : Subgroup G) :
    Set (CoordinateRing K n) :=
  {f | ∀ g ∈ H, coordinateAction ρ g f = f}

/-- Values of polynomials of total degree at most `d` in the given generators. -/
def degreeAtMost (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    (generators : Set A) (d : ℕ) : Submodule K A :=
  Submodule.span K {f | ∃ factors : List A,
    factors.length ≤ d ∧ (∀ x ∈ factors, x ∈ generators) ∧ factors.prod = f}

/-- Every system of generators of the subgroup invariants gives the stated
relative degree bound for generating the full group invariants. -/
def IsRelativeNoetherBound (K : Type*) [Field K] {G : Type*} [Group G]
    (H : Subgroup G) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (ρ : Representation K G (Fin n → K)) (generators : Set (CoordinateRing K n)),
    (Algebra.adjoin K generators : Set (CoordinateRing K n)) = invariants ρ H →
      let translates : Set (CoordinateRing K n) :=
        {f | ∃ (g : G) (x : CoordinateRing K n), x ∈ generators ∧ coordinateAction ρ g x = f}
      (Algebra.adjoin K
        (invariants ρ (⊤ : Subgroup G) ∩ ↑(degreeAtMost K (CoordinateRing K n) translates d)) :
          Set (CoordinateRing K n)) = invariants ρ (⊤ : Subgroup G)

theorem main :
    ∀ (K : Type*) [Field K] [CharZero K] (G : Type*) [Group G] [Finite G]
      (H' H : Subgroup G), H' ≤ H →
      ∀ d : ℕ, IsRelativeNoetherBound K H' d → IsRelativeNoetherBound K H d := by
  sorry

end OMA.S_mo_36369
