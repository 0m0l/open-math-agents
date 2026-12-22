import Mathlib

/-!
# Flat Maurer–Cartan connection iff flat Berry connection for `G = SO(3)`

Source: https://mathoverflow.net/questions/461220

The question asks whether, for a Lie group `G`, a closed subgroup `H ≤ G`, and
an irreducible representation `Γ` of `H`, flatness of both the canonical
`H`-connection (projection of the Maurer–Cartan form) and the Berry connection
on `Ind_H^G Γ` is equivalent to the existence of an irreducible representation
`ρ` of `π₁(G / H)` such that `H / ker Γ ≅ π₁(G / H) / ker ρ`.

The accepted answer (Theorem 1 of arXiv:2403.04572) establishes that this
equivalence **fails for general `G`**, and **holds for `G = SO(3)` and every
proper closed subgroup `H < SO(3)`**: for every finite-dimensional continuous
complex irreducible representation `Γ` of `H`, the following are equivalent:
1. the Berry connection vanishes;
2. its curvature vanishes;
3. `Γ` is trivial on the identity component `H₀` of `H`;
4. there exists a finite-dimensional complex irreducible representation `ρ` of
   `π₁(SO(3) / H)` such that `H / ker Γ ≅ π₁(SO(3) / H) / ker ρ`.

`main` formalizes the core group-theoretic / topological equivalence `(3) ↔ (4)`
from Theorem 1 for `G = SO(3)` and every proper closed subgroup `H < SO(3)`.
-/

open scoped Topology MatrixGroups

namespace OMA.S_mo_461220

/-- The special orthogonal group `SO(3)`. -/
abbrev SO3 : Type := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- A finite-dimensional complex representation is irreducible if the space is
nontrivial and the only invariant subspaces are `⊥` and `⊤`. -/
def IsIrrep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ Module.Finite ℂ V ∧
    ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- A representation of a topological group is continuous if the map `(g, v) ↦ ρ g v`
is continuous. -/
def IsContinuousRep {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : Representation ℂ G V) : Prop :=
  Continuous (fun p : G × V => ρ p.1 p.2)

/-- The identity component of a subgroup `H` of `SO(3)`. -/
def identityComponent (H : Subgroup SO3) : Set H :=
  connectedComponent (1 : H)

/-- For every proper closed subgroup `H < SO(3)` and every finite-dimensional
continuous complex irreducible representation `Γ` of `H`, `Γ` is trivial on
the identity component `H₀` if and only if there exists a finite-dimensional
complex irreducible representation `ρ` of `π₁(SO(3) / H)` such that
`H / ker Γ ≃* π₁(SO(3) / H) / ker ρ`. -/
theorem main :
    ∀ (H : Subgroup SO3), IsClosed (H : Set SO3) → H ≠ ⊤ →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
        [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
        (Γ : Representation ℂ H V),
        IsIrrep Γ → IsContinuousRep Γ →
          ((∀ h : H, h ∈ identityComponent H → Γ h = 1) ↔
            ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
              (ρ : Representation ℂ (FundamentalGroup (SO3 ⧸ H) (QuotientGroup.mk 1)) W),
              IsIrrep ρ ∧
              Nonempty ((H ⧸ MonoidHom.ker Γ) ≃*
                (FundamentalGroup (SO3 ⧸ H) (QuotientGroup.mk 1) ⧸ MonoidHom.ker ρ))) := by
  sorry

end OMA.S_mo_461220
