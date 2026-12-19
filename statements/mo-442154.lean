import Mathlib

/-!
# Homological restrictions on certain 4-manifolds

Source: https://mathoverflow.net/questions/442154, asked by piper1967.
Credit: @evnsnclr
-/

namespace OMA.S_mo_442154

open AlgebraicTopology CategoryTheory CategoryTheory.Limits

universe u v

abbrev SphereTwo := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

noncomputable def sphereBasepoint : SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def wedgeSetoid (ι : Type u) : Setoid (Σ _ : ι, SphereTwo) where
  r a b := a = b ∨ (a.2 = sphereBasepoint ∧ b.2 = sphereBasepoint)
  iseqv := by
    constructor
    · intro a
      exact Or.inl rfl
    · intro a b h
      rcases h with h | ⟨ha, hb⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hb, ha⟩
    · intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      · rcases hbc with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩

abbrev WedgeOfSpheres (ι : Type u) := Quotient (wedgeSetoid ι)

noncomputable abbrev integralChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))

def subspaceInclusion {X : Type u} [TopologicalSpace X] (A : Set X) :
    TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def relativeChains {X : Type u} [TopologicalSpace X] (A : Set X) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralChains.map (subspaceInclusion A))

noncomputable def relativeHomology {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X) :
    ModuleCat.{u} ℤ :=
  (relativeChains A).homology n

noncomputable def relativeHomologyMap {X : Type u} [TopologicalSpace X]
    (n : ℕ) {A B : Set X} (h : A ⊆ B) :
    relativeHomology n A ⟶ relativeHomology n B :=
  let inclusion : TopCat.of A ⟶ TopCat.of B :=
    TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩
  (HomologicalComplex.homologyFunctor _ _ n).map
    (cokernel.map _ _ (integralChains.map inclusion) (𝟙 _) (by
      rw [Category.comp_id, ← Functor.map_comp]
      rfl))

def TopologicallyOrientable4 (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ orientation : ∀ x : X, ℤ ≃ₗ[ℤ] relativeHomology 4 ({x} : Set X)ᶜ,
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : relativeHomology 4 Uᶜ, ∀ (y : X) (hy : y ∈ U),
        relativeHomologyMap 4 (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy)) c =
          orientation y 1

def IsNoncompactOrientableFourManifold (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) ∧
    ¬ CompactSpace X ∧ TopologicallyOrientable4 X

noncomputable def integralThirdHomology (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ :=
  (integralChains.obj (TopCat.of X)).homology 3

/--
MathOverflow 442154, asked by piper1967.
https://mathoverflow.net/questions/442154

If a finitely generated group acts freely on a noncompact orientable four-manifold X
homotopy equivalent to an infinite wedge of two-spheres, with X the universal cover of
the noncompact orientable orbit manifold, then the orbit manifold has free abelian
third integral homology of finite rank.

The sentence beginning ‘Let X be a non-compact, orientable 4 manifold’ is read with
the usual Hausdorff, second-countable, boundaryless topological manifold convention.
The comment by Igor Belegradek likewise treats the quotient as an open manifold.
Orientability means a locally compatible choice of generators of fourth integral
local homology. Homotopic to an infinite wedge means homotopy equivalent to the
quotient of an infinite disjoint union of two-spheres identifying their basepoints,
with the quotient topology.

The sentence beginning ‘Let G be a finitely generated group acting freely’ uses an
action by homeomorphisms and the orbit space with the quotient topology. Universal
covering means that the orbit projection is a covering map and X is simply connected.
In ‘Can we show that H_3(X/G; Z) is a free group of finite rank?’, free group means
free abelian group, as in the comment, and finite rank allows rank zero.

Not stated here: the follow-up asking for additional conditions, since the first
question already specifies a precise claim.

Controls: For k = 0, 1, 2 punctures in three-space, the translation action of the
integers on the extra real factor gives the product of a circle with the punctured
space as quotient. Counting product cells using a circle and a wedge of k
two-spheres gives third homology ranks 0, 1, 2, respectively, since the cellular
differentials vanish. These agree with the integral Künneth calculation and check
the degree and rank convention with finite wedges. Taking the punctures
to be the integer points on an axis gives an infinite wedge of two-spheres
in the cover and infinite-rank third homology in the quotient.
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (G : Type v) [Group G] [MulAction G X],
    let Y := Quotient (MulAction.orbitRel G X)
    IsNoncompactOrientableFourManifold X →
    (∃ ι : Type u, Infinite ι ∧ Nonempty (ContinuousMap.HomotopyEquiv X (WedgeOfSpheres ι))) →
    Group.FG G → ContinuousConstSMul G X → IsCancelSMul G X →
    SimplyConnectedSpace X →
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G X) : X → Y) →
    IsNoncompactOrientableFourManifold Y →
    ∃ r : ℕ, Nonempty (integralThirdHomology Y ≃ₗ[ℤ] (Fin r → ℤ)) := by
  sorry

end OMA.S_mo_442154
