import Mathlib

/-!
# Functorial extension of equivariant maps

Source: https://mathoverflow.net/questions/220468 (Megan, 2015-10-09; CC BY-SA).
Credit: @Toolbloxindex

For a compact Lie group $K$ and a $K$-space $Y$ whose proper closed subgroup fixed spaces are
contractible and whose $K$-fixed space is empty, the question asks for continuous and strictly
functorial choices of extensions. “I wonder whether there is any specific construction of the extension $\widetilde{f}$ such that we have a covariant functor from $C_K$ to the category of topological spaces, sending $G$ to $Map_K(G, Y)$, and a morphism $H\hookrightarrow G$ to $f\mapsto \widetilde{f}$.”

Conventions: Groups have carriers in a fixed universe of Mathlib `ZFSet`s so the category uses
literal subgroup inclusions with the subgroup topology. Compact Lie groups are compact Hausdorff
groups admitting a smooth real manifold structure without boundary, modelled on `EuclideanSpace ℝ
(Fin n)` for some `n : ℕ`, with Mathlib's `IsManifold` and `LieGroup` conditions. The domains carry
the left translation action of $K$. The target has a `MulAction` and `ContinuousSMul`, and its
fixed spaces are the subtypes of `MulAction.fixedPoints`. Equivariant mapping spaces are subspaces
of Mathlib's compact-open `ContinuousMap` spaces. The object assignment of the functor is fixed,
so the statement gives its continuous arrow maps and their identity and composition laws directly.

Not stated here: The contextual obstruction-theory claims about individual extensions and uniqueness
up to homotopy relative to $H$, and the contravariant restriction functor.
-/

namespace OMA.S_mo_220468

open scoped Manifold ContDiff Topology

universe u v

/-- A compact real Lie group whose carrier is a set in the chosen set-theoretic universe. -/
structure CompactLieGroup where
  carrier : ZFSet.{u}
  group : Group carrier.toSet
  topology : TopologicalSpace carrier.toSet
  compact : @CompactSpace carrier.toSet topology
  hausdorff : @T2Space carrier.toSet topology
  smooth :
    ∃ (n : ℕ) (charts : @ChartedSpace (EuclideanSpace ℝ (Fin n)) _ carrier.toSet topology),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ carrier.toSet topology charts ∧
        @LieGroup ℝ _ _ _ _ _ _ (𝓡 n) ∞ carrier.toSet group topology charts

/-- The group law on the carrier of a bundled compact Lie group. -/
instance (G : CompactLieGroup.{u}) : Group G.carrier.toSet := G.group

/-- The topology on the carrier of a bundled compact Lie group. -/
instance (G : CompactLieGroup.{u}) : TopologicalSpace G.carrier.toSet := G.topology

/-- A literal inclusion of compact Lie groups, respecting multiplication and the subgroup topology. -/
structure Inclusion (H G : CompactLieGroup.{u}) : Prop where
  subset : H.carrier.toSet ⊆ G.carrier.toSet
  map_mul : ∀ x y : H.carrier.toSet,
    Set.inclusion subset (x * y) = Set.inclusion subset x * Set.inclusion subset y
  embedding : Topology.IsEmbedding (Set.inclusion subset)

/-- Continuous equivariant maps for the left translation action, with the compact-open subspace topology. -/
abbrev EquivariantMaps {K G : CompactLieGroup.{u}} (i : Inclusion K G)
    (Y : Type v) [TopologicalSpace Y] [MulAction K.carrier.toSet Y] :=
  {f : C(G.carrier.toSet, Y) // ∀ (k : K.carrier.toSet) (g : G.carrier.toSet),
    f (Set.inclusion i.subset k * g) = k • f g}

theorem main :
    ∀ (K : CompactLieGroup.{u}) (Y : Type v) [TopologicalSpace Y]
      [MulAction K.carrier.toSet Y] [ContinuousSMul K.carrier.toSet Y],
      ((∀ L : Subgroup K.carrier.toSet,
        ((IsClosed (L : Set K.carrier.toSet) ∧ L ≠ ⊤) →
          ContractibleSpace (MulAction.fixedPoints L Y))) →
      (IsEmpty (MulAction.fixedPoints K.carrier.toSet Y) →
        ∃ (extend : ∀ (H G : {A : CompactLieGroup.{u} // Inclusion K A}),
            Inclusion H.val G.val → C(EquivariantMaps H.property Y, EquivariantMaps G.property Y)),
          (∀ H G (i : Inclusion H.val G.val) (f : EquivariantMaps H.property Y)
            (x : H.val.carrier.toSet),
              (extend H G i f).val (Set.inclusion i.subset x) = f.val x) ∧
          (∀ H (i : Inclusion H.val H.val), extend H H i = ContinuousMap.id _) ∧
          (∀ H G J (i : Inclusion H.val G.val) (j : Inclusion G.val J.val)
            (k : Inclusion H.val J.val),
              extend H J k = (extend G J j).comp (extend H G i)))) := by
  sorry

end OMA.S_mo_220468
