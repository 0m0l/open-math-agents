import Mathlib

/-!
# Extending good covers of `∂M` to `M`

Source: https://mathoverflow.net/questions/417629

Let `M` be a smooth `n`-dimensional manifold with boundary equipped with a free continuous action
of a finite group `G`, and let `c : ∂M × [0, 1) → M` be a `G`-equivariant collar neighborhood of
`∂M`. An open cover is equivariant if it is closed under the `G`-action, and good if every
nonempty finite intersection of members is homeomorphic to `ℝ^n` or the closed half-space `ℍ^n`
(the model space for open subsets meeting `∂M`). The problem asks whether every equivariant good
cover of `im(c)` can be extended to an equivariant good cover of `M`, possibly after cutting the
collar in half to `c(∂M × [0, 1/2))`.
-/

namespace OMA.S_mo_417629

open scoped Manifold

/-- A group action of `G` on `M` is free if only the identity element fixes any point. -/
def IsFreeAction (G M : Type*) [Group G] [MulAction G M] : Prop :=
  ∀ (g : G) (x : M), g • x = x → g = 1

/-- A `G`-equivariant collar `c : ∂M × [0, 1) → M`: an open embedding restricting to the inclusion
`∂M ↪ M` at `t = 0` and commuting with the `G`-action. -/
def IsEquivariantCollar (n : ℕ) [NeZero n] (G M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [Group G] [MulAction G M]
    (c : (𝓡∂ n).boundary M × Set.Ico (0 : ℝ) 1 → M) : Prop :=
  Topology.IsOpenEmbedding c ∧
  (∀ x : (𝓡∂ n).boundary M, c (x, ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩) = x.1) ∧
  (∀ (g : G) (x : (𝓡∂ n).boundary M) (t : Set.Ico (0 : ℝ) 1),
    ∃ hx : g • x.1 ∈ (𝓡∂ n).boundary M, c (⟨g • x.1, hx⟩, t) = g • c (x, t))

/-- The half-collar image `c(∂M × [0, 1/2)) ⊆ M`. -/
def halfCollar {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (c : (𝓡∂ n).boundary M × Set.Ico (0 : ℝ) 1 → M) : Set M :=
  c '' {p | p.2.1 < (1 : ℝ) / 2}

/-- A collection of subsets of `M` is `G`-equivariant if it is closed under the `G`-action. -/
def IsEquivariantCover (G : Type*) {M : Type*} [Group G] [MulAction G M]
    (𝒰 : Set (Set M)) : Prop :=
  ∀ g : G, ∀ U ∈ 𝒰, (fun x : M => g • x) '' U ∈ 𝒰

/-- An open cover `𝒰` of a subset of an `n`-manifold with boundary is good if every nonempty
finite intersection of members of `𝒰` is homeomorphic to `ℝ^n` or `ℍ^n`. -/
def IsGoodCover (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    (𝒰 : Set (Set M)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧
  ∀ F : Finset (Set M), F.Nonempty → (↑F : Set (Set M)) ⊆ 𝒰 →
    (⋂ U ∈ F, U).Nonempty →
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
    Nonempty (↥(⋂ U ∈ F, U) ≃ₜ EuclideanHalfSpace n)

/-- Every equivariant good open cover of an equivariant collar `im(c)` on a smooth compact
connected `n`-manifold with boundary `M` with a free finite group action extends to an equivariant
good open cover of `M`, either directly, after restricting each member to the half-collar, or
after keeping all members meeting the half-collar. -/
theorem main :
    ∀ (n : ℕ) [NeZero n]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M]
      (G : Type) [Group G] [Fintype G] [MulAction G M] [ContinuousConstSMul G M],
      IsFreeAction G M →
      ∀ (c : (𝓡∂ n).boundary M × Set.Ico (0 : ℝ) 1 → M),
        IsEquivariantCollar n G M c →
        ∀ (𝒰 : Set (Set M)),
          IsEquivariantCover G 𝒰 →
          IsGoodCover n 𝒰 →
          ⋃₀ 𝒰 = Set.range c →
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧ 𝒰 ⊆ 𝒱) ∨
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧
            {W : Set M | ∃ U ∈ 𝒰, W = U ∩ halfCollar c ∧ W.Nonempty} ⊆ 𝒱) ∨
          (∃ 𝒱 : Set (Set M), IsEquivariantCover G 𝒱 ∧ IsGoodCover n 𝒱 ∧
            ⋃₀ 𝒱 = Set.univ ∧
            {U ∈ 𝒰 | (U ∩ halfCollar c).Nonempty} ⊆ 𝒱) := by
  sorry

end OMA.S_mo_417629
