import Mathlib.Data.ENat.Lattice
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.UnitInterval

/-!
# LS category of the quotient of a manifold by its involution

Source: https://mathoverflow.net/questions/474480

We formalize Proposition 1.3(viii) of Marzantowicz (1989) cited in the answer:
for any topological space `X` equipped with a continuous group action of `G`
(in particular `G = C_2` acting by an involution on a manifold), the normalized
Lusternik-Schnirelmann category of the orbit space `X / G` is bounded above by
the `G`-equivariant Lusternik-Schnirelmann category `cat_G(X)`.
-/

open Set

namespace OMA.S_mo_474480

/-- An open subset `U` of `Y` is categorical if its inclusion into `Y` is
nullhomotopic in `Y`. -/
def IsCategorical {Y : Type*} [TopologicalSpace Y] (U : Set Y) : Prop :=
  IsOpen U ∧
  ∃ (y₀ : Y) (H : unitInterval × U → Y),
    Continuous H ∧
    (∀ x : U, H (0, x) = x.1) ∧
    (∀ x : U, H (1, x) = y₀)

/-- The normalized Lusternik-Schnirelmann category `cat(Y)` in `ℕ∞`: the minimal
`n` such that `Y` is covered by `n + 1` categorical open subsets. -/
noncomputable def lsCategory (Y : Type*) [TopologicalSpace Y] : ENat :=
  sInf {k : ENat | ∃ (n : ℕ) (U : Fin (n + 1) → Set Y),
    k = n ∧ (∀ i, IsCategorical (U i)) ∧ (⋃ i, U i) = univ}

/-- A `G`-invariant open subset `U` of `X` is `G`-categorical if its inclusion
into `X` is `G`-equivariantly homotopic to a map taking values in a single
`G`-orbit. -/
def IsEquivariantCategorical (G : Type*) [Group G] {X : Type*}
    [TopologicalSpace X] [MulAction G X] (U : Set X) : Prop :=
  IsOpen U ∧
  (∀ (g : G) (x : X), x ∈ U → g • x ∈ U) ∧
  ∃ (x₀ : X) (H : unitInterval × U → X),
    Continuous H ∧
    (∀ (g : G) (t : unitInterval) (x : U) (hx : g • x.1 ∈ U),
      H (t, ⟨g • x.1, hx⟩) = g • H (t, x)) ∧
    (∀ x : U, H (0, x) = x.1) ∧
    (∀ x : U, ∃ g : G, H (1, x) = g • x₀)

/-- The normalized `G`-equivariant Lusternik-Schnirelmann category `cat_G(X)`
in `ℕ∞`: the minimal `n` such that `X` is covered by `n + 1` `G`-categorical
open subsets. -/
noncomputable def equivariantLSCategory (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] : ENat :=
  sInf {k : ENat | ∃ (n : ℕ) (U : Fin (n + 1) → Set X),
    k = n ∧ (∀ i, IsEquivariantCategorical G (U i)) ∧ (⋃ i, U i) = univ}

theorem main :
    ∀ (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X]
      [ContinuousConstSMul G X],
      lsCategory (MulAction.orbitRel.Quotient G X) ≤ equivariantLSCategory G X := by
  sorry

end OMA.S_mo_474480
