import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.Torsion
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Torsion in the first cohomology of a lattice in a semisimple Lie group

Source: https://mathoverflow.net/questions/442466

Let `Γ` be a cocompact lattice in a connected complex semisimple Lie group `G` of complex
dimension `n`, and let `M` be a `ℤ[Γ]`-module that is finitely generated as an abelian group with
minimal number of generators `r`. Then `H¹(Γ, M)` is a finitely generated abelian group. The
question asks whether the order of the torsion subgroup of `H¹(Γ, M)` can be bounded by a function
of `n` and `r`, or by a function of `n`, `r`, and some numerical invariants of `Γ`.

Formalization notes:
* A connected complex semisimple Lie group of complex dimension `n` is a connected,
  second-countable, Hausdorff group `G` charted on `Fin n → ℂ` with complex-analytic (`C^ω`)
  manifold and Lie group structure (`IsManifold (complexModel n) ω G` and
  `LieGroup (complexModel n) ω G`) whose Lie algebra `GroupLieAlgebra (complexModel n) G` is
  semisimple over `ℂ` (`LieAlgebra.IsSemisimple ℂ`).
* A subgroup `Γ : Subgroup G` is a cocompact lattice (`IsCocompactLattice Γ`) when `Γ` carries the
  discrete subspace topology and the coset space `G ⧸ Γ` is compact.
* `minAbelianGen A` is the least cardinality of a finite subset generating `A` as an abelian group,
  and `h1TorsionOrder M` is `Nat.card` of the torsion subgroup `AddCommGroup.torsion` of
  `groupCohomology.H1 M` (which is finite whenever `Γ` is finitely generated and `M` is finitely
  generated as an abelian group).
* Any bound in terms of `n`, `r`, and numerical invariants of `Γ` gives, for each fixed
  `(n, G, Γ, r)`, a finite bound `B` across all `ℤ[Γ]`-modules `M` finitely generated as an abelian
  group with `minAbelianGen M.V = r`. Both forms of the question are formalized as a disjunction.
-/

namespace OMA.S_mo_442466

open scoped ContDiff

/-- The canonical complex model with corners on `ℂⁿ = Fin n → ℂ`. -/
noncomputable abbrev complexModel (n : ℕ) : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ) :=
  modelWithCornersSelf ℂ (Fin n → ℂ)

/-- A subgroup `Γ` of a topological group `G` is a cocompact lattice if `Γ` is discrete and the
coset quotient `G ⧸ Γ` is compact. -/
def IsCocompactLattice {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ)

/-- The minimal number of generators of an abelian group `A`. -/
noncomputable def minAbelianGen (A : Type*) [AddCommGroup A] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset A, S.card = k ∧ AddSubgroup.closure (S : Set A) = ⊤}

/-- The order of the torsion subgroup of the first group cohomology `H¹(Γ, M)`. -/
noncomputable def h1TorsionOrder {Γ : Type} [Group Γ] (M : Rep.{0, 0, 0} ℤ Γ) : ℕ :=
  Nat.card (AddCommGroup.torsion (groupCohomology.H1 M))

/-- Whether the order of the torsion subgroup of `H¹(Γ, M)` can be bounded by a function of `n`
and `r`, or more generally admits a finite bound for each fixed `(n, G, Γ)` (hence for fixed values
of any numerical invariants of `Γ`) and each fixed `r`. -/
theorem main :
    (∃ B : ℕ → ℕ → ℕ,
      ∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
        [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (Fin n → ℂ) G]
        [IsManifold (complexModel n) ω G] [LieGroup (complexModel n) ω G],
        LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra (complexModel n) G) →
        ∀ (Γ : Subgroup G), IsCocompactLattice Γ →
        ∀ (M : Rep.{0, 0, 0} ℤ Γ), AddGroup.FG M.V →
          h1TorsionOrder M ≤ B n (minAbelianGen M.V)) ∨
    (∀ (n : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (Fin n → ℂ) G]
      [IsManifold (complexModel n) ω G] [LieGroup (complexModel n) ω G],
      LieAlgebra.IsSemisimple ℂ (GroupLieAlgebra (complexModel n) G) →
      ∀ (Γ : Subgroup G), IsCocompactLattice Γ →
      ∀ (r : ℕ), ∃ B : ℕ,
        ∀ (M : Rep.{0, 0, 0} ℤ Γ), AddGroup.FG M.V → minAbelianGen M.V = r →
          h1TorsionOrder M ≤ B) := by
  sorry

end OMA.S_mo_442466
