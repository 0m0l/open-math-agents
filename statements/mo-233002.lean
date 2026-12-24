import Mathlib

/-!
# Quasi-isometry and real Malcev completions

The two groups are finitely generated, torsion-free and nilpotent. Their word
metrics are the graph distances of connected Cayley graphs from finite
sets of generators. Adjacency allows each generator and its inverse. A
quasi-isometry distorts distances by uniform multiplicative and additive
constants and has coarsely dense image. Connectedness ensures that every
graph distance is between reachable vertices.

The Malcev completion in this question is the real Lie group completion.
Having isomorphic completions is expressed by admitting lattice embeddings
into a common simply connected nilpotent real Lie group. A lattice embedding
is injective with discrete image and compact coset space. Such ambient
groups can be presented on Euclidean space by exponential coordinates.

Source question on [MathOverflow](https://mathoverflow.net/questions/233002).
-/

namespace OMA.S_mo_233002

open scoped ContDiff Manifold

universe u v

def wordGraph {G : Type u} [Group G] (generators : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ generators ∨ y⁻¹ * x ∈ generators)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def QuasiIsometric (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ (S : Finset G) (T : Finset H),
    (wordGraph S).Connected ∧ (wordGraph T).Connected ∧
      ∃ (f : G → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
        (∀ x y : G,
          ((wordGraph S).dist x y : ℝ) / A - B ≤ ((wordGraph T).dist (f x) (f y) : ℝ) ∧
          ((wordGraph T).dist (f x) (f y) : ℝ) ≤ A * ((wordGraph S).dist x y : ℝ) + B) ∧
        ∀ z : H, ∃ x : G, ((wordGraph T).dist z (f x) : ℝ) ≤ B

def HasUniformLatticeEmbedding (G L : Type*) [Group G] [Group L]
    [TopologicalSpace L] : Prop :=
  ∃ f : G →* L, Function.Injective f ∧ DiscreteTopology f.range ∧ CompactSpace (L ⧸ f.range)

def CommonMalcevCompletion (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ (d : ℕ) (operations : Group (EuclideanSpace ℝ (Fin d))),
    let L := EuclideanSpace ℝ (Fin d)
    letI : Group L := operations
    LieGroup (modelWithCornersSelf ℝ L) ∞ L ∧ Group.IsNilpotent L ∧
      HasUniformLatticeEmbedding G L ∧ HasUniformLatticeEmbedding H L

theorem main :
    ∀ (G : Type u) (H : Type v) [Group G] [Group H] [Group.FG G] [Group.FG H]
      [Group.IsNilpotent G] [Group.IsNilpotent H] [IsMulTorsionFree G] [IsMulTorsionFree H],
      QuasiIsometric G H ↔ CommonMalcevCompletion G H := by
  sorry

end OMA.S_mo_233002
