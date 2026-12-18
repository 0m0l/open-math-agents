import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Single conjugacy class sums distinguishing irreducibles of the symmetric group
Source: https://mathoverflow.net/questions/343742/which-irreducible-representations-of-the-symmetric-group-are-eigenspaces-of-clas

The post asks which irreducibles have the property, and reports that every
irreducible does for n at most 8.  The theorem below is its natural universal
positive formulation.  The class may depend on the irreducible.
-/
namespace OMA.S_mo_343742

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
abbrev MatRep (n d : ℕ) := Sym n →* (Matrix (Fin d) (Fin d) ℂ)ˣ

def character {n d : ℕ} (ρ : MatRep n d) (g : Sym n) : ℂ :=
  Matrix.trace ((ρ g).val)

/-- A nonzero representation with no proper nonzero invariant subspace. -/
def IrreducibleRep {n d : ℕ} (ρ : MatRep n d) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ (g : Sym n) (x : Fin d → ℂ), x ∈ W → (ρ g).val.mulVec x ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- The common class-size multiplier in the two class-sum eigenvalues
is omitted.  Distinct irreducibles over ℂ have different characters. -/
def DistinguishingClass {n d : ℕ} (ρ : MatRep n d) (g : Sym n) : Prop :=
  ∀ (e : ℕ) (σ : MatRep n e), IrreducibleRep σ →
    character σ ≠ character ρ →
    character σ g / (e : ℂ) ≠ character ρ g / (d : ℂ)

theorem main :
    ∀ (n d : ℕ) (ρ : MatRep n d) (hρ : IrreducibleRep ρ),
      ∃ g : Sym n, DistinguishingClass ρ g := by
  sorry

end OMA.S_mo_343742
