import Mathlib

open Matrix
open scoped MatrixGroups
namespace LP

/-- Integral representations via the functor of points. Pull back to GL
and kill scalars over every commutative ring (descent along GL → PGL).
Over fields this quotient is precisely the group of PGL points. -/
structure Rep (d n : ℕ) where
  act (R : Type) [CommRing R] : PGL(d,R) →* GL (Fin n) R
  natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin d) R) :
    GeneralLinearGroup.map f (act R (ProjGenLinGroup.mk A)) =
      act S (ProjGenLinGroup.mk (GeneralLinearGroup.map f A))

variable {d n : ℕ} {K : Type} [Field K]

/-- Type A Frobenius fixed groups, in standard coordinates up to conjugacy.
Use rational representatives in the split case and unitary ones for the graph twist. -/
def FrobeniusPoints (D : Subgroup (PGL(d,K))) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (twisted : Bool) (z : PGL(d,K)),
    let q := ringChar K ^ r
    ∀ g, g ∈ D ↔ ∃ A : GL (Fin d) K,
      (if twisted then (A.val.map (fun x => x^q))ᵀ * A.val = 1
       else ∀ i j, A.val i j ^ q = A.val i j) ∧ g = z * ProjGenLinGroup.mk A * z⁻¹

def Stable (ρ : Rep d n) (D : Subgroup (PGL(d,K))) (V : Submodule K (Fin n → K)) : Prop :=
  ∀ g ∈ D, ∀ v ∈ V, (ρ.act K g).val *ᵥ v ∈ V

def NoFixed (ρ : Rep d n) (D : Subgroup (PGL(d,K))) : Prop :=
  ∀ v : Fin n → K, (∀ g ∈ D, (ρ.act K g).val *ᵥ v = v) → v = 0

def LarsenPink (ρ : Rep d n) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (Γ : Subgroup (PGL(d,L))), Finite Γ →
    (∀ V, Stable ρ Γ V → Stable ρ ⊤ V) →
    0 < ringChar L ∧ ∃ D, FrobeniusPoints D ∧ ⁅D,D⁆ ≤ Γ ∧ Γ ≤ D

def Converse (ρ : Rep d n) : Prop :=
  ∃ N : ℕ, ∀ (L : Type) [Field L] [IsAlgClosed L], N < ringChar L →
    ∀ D : Subgroup (PGL(d,L)), FrobeniusPoints D →
      ∀ V, Stable ρ ⁅D,D⁆ V → Stable ρ ⊤ V

end LP

namespace OMA.S_mo_513088
open LP

/-- The converse for every integral representation, hence in particular for
the representation supplied by the quoted theorem, and the proposed lemma. -/
theorem main : ∀ d : ℕ, 2 ≤ d →
    (∀ n (ρ : Rep d n), Converse ρ) ∧
    ((∃ n, ∃ ρ : Rep d n, LarsenPink ρ) →
      ∃ n, ∃ ρ : Rep d n, LarsenPink ρ ∧ Converse ρ) ∧
    (∀ n (ρ : Rep d n), NoFixed ρ (⊤ : Subgroup (PGL(d,ℚ))) →
      ∃ N : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K], N < ringChar K →
        ∀ D : Subgroup (PGL(d,K)), FrobeniusPoints D → NoFixed ρ ⁅D,D⁆) := by sorry

end OMA.S_mo_513088
