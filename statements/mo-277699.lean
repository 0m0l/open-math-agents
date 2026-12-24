import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Constructions

/-!
# Injections between graph braid groups

Source: https://mathoverflow.net/questions/277699
Question by Seirios (2017), CC BY-SA 3.0.
Formalization: @momiji555 using Codex (gpt-6.1-sol).

A graph is its topological CW realization, with no cells above dimension one.
The graph is connected and Hausdorff. No finiteness, local finiteness, leaf,
or tree hypothesis is imposed. In particular loops and multiple edges are
permitted. This states the full m<=n question, including its m<=2 subcase.

Ordered configurations are injective tuples with the subspace topology from
the finite Cartesian product. Two tuples are identified exactly when a
permutation relabels their coordinates. The quotient inherits Mathlib's
quotient topology. The braid group is the actual fundamental group of this
unordered configuration space, rather than the ordered (pure braid) group.

Base configurations are explicit, as needed to define fundamental groups.
For a connected graph with an edge, all finite particle counts are available
and the unordered configuration spaces are path connected, so the abstract
embedding question is independent of the chosen base configurations. The
single-vertex graph is also allowed wherever configurations exist.

The author confirms in the comments that embedding means existence of an
injective group homomorphism. No map obtained by adding stationary particles,
or naturality under graph embeddings, is required. The answer treating
graphs with a leaf is a special case, not an assumption of this statement.
-/

namespace OMA.S_mo_277699

/-- The complement of all pairwise diagonals in M^n. -/
abbrev OrderedConfig (n : ℕ) (M : Type*) :=
  {v : Fin n → M // Function.Injective v}

/-- Orbits of the symmetric group, expressed directly as coordinate relabeling. -/
def relabelSetoid (n : ℕ) (M : Type*) : Setoid (OrderedConfig n M) where
  r a b := ∃ σ : Equiv.Perm (Fin n), ∀ j, a.1 j = b.1 (σ j)
  iseqv := {
    refl := by
      intro a
      exact ⟨Equiv.refl _, fun _ => rfl⟩
    symm := by
      intro a b h
      rcases h with ⟨σ, h⟩
      refine ⟨σ.symm, ?_⟩
      intro j
      simpa using (h (σ.symm j)).symm
    trans := by
      intro a b c hab hbc
      rcases hab with ⟨σ, hab⟩
      rcases hbc with ⟨τ, hbc⟩
      exact ⟨σ.trans τ, fun j => (hab j).trans (hbc (σ j))⟩ }

/-- Unordered configurations, with the inherited quotient topology. -/
abbrev UnorderedConfig (n : ℕ) (M : Type*) :=
  Quotient (relabelSetoid n M)

/-- The graph braid group at a chosen unordered configuration. -/
abbrev GraphBraidGroup (n : ℕ) (M : Type*) [TopologicalSpace M]
    (b : UnorderedConfig n M) :=
  FundamentalGroup (UnorderedConfig n M) b

theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [Topology.CWComplex (Set.univ : Set M)],
      (∀ d : ℕ, 1 < d →
        IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) d)) →
      ∀ (m n : ℕ), m ≤ n →
        ∀ (a : UnorderedConfig m M) (b : UnorderedConfig n M),
          ∃ φ : GraphBraidGroup m M a →* GraphBraidGroup n M b,
            Function.Injective φ := by
  sorry

end OMA.S_mo_277699
