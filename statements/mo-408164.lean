import Mathlib

/-!
# Induced representations of Lie groups in case of compact quotient

Source: https://mathoverflow.net/questions/408164

The question asks:
Suppose you are given a split exact sequence of Lie groups
`1 → N → G → K → 1`, where `K` is compact abelian.
If `(σ, V_σ)` is an irreducible unitary representation of `N`, is it true that the induced
representation `Ind(σ)` is a direct sum of irreducibles, each occurring with finite multiplicity?

Here `Ind(σ)` is the right-translation representation on the space of measurable functions
`f : G → V_σ` with `f (n * x) = σ n (f x)` and `∫ k : K, ‖f k‖ ^ 2 < ∞` modulo null functions.

## Formalization notes
* `N`, `G`, `K` are real finite-dimensional Hausdorff second-countable smooth Lie groups
  (`LieGroup 𝓘(ℝ, E) ∞`) equipped with their Borel measurable structures, with `K` compact abelian.
* A split exact sequence of Lie groups `1 → N →[ι] G →[π] K → 1` consists of smooth group
  homomorphisms `ι : N →* G`, `π : G →* K`, and a smooth splitting section `η : K →* G` such that
  `ι` is injective, `π` is surjective, `ker π = range ι`, and `π ∘ η = id`.
* A unitary representation `UnitaryRep G V` is a strongly continuous group homomorphism
  `G →* (V ≃ₗᵢ[ℂ] V)` on a complex Hilbert space `V`.
* Using the splitting `η : K →* G`, restricting `N`-equivariant functions to `η(K)` identifies the
  induced representation space modulo null functions with `L²(K, V)` with respect to Haar measure
  `MeasureTheory.Measure.haar` on `K`. `IsInducedRep` characterizes the induced right-translation
  action on `L²(K, V)` by `(ρ g [f ∘ η])(k) = f (η k * g)` a.e. for every strongly measurable
  `N`-equivariant `f : G → V` with `f ∘ η ∈ L²(K, V)`.
* A Hilbert-space orthogonal direct sum of irreducibles with finite multiplicity is a family
  `(W_i)_{i ∈ I}` of pairwise orthogonal closed `G`-invariant subspaces whose linear span is dense
  in `H`, each irreducible as a subrepresentation, such that each isomorphism class appears only
  finitely many times.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_408164

/-- A strongly continuous unitary representation of a topological group `G` on a complex
Hilbert space `V`. -/
structure UnitaryRep (G : Type) [Group G] [TopologicalSpace G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] where
  toHom : G →* (V ≃ₗᵢ[ℂ] V)
  continuous_apply : ∀ v : V, Continuous (fun g => toHom g v)

/-- A subspace `W` is invariant under a unitary representation `ρ`. -/
def UnitaryRep.IsInvariant {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRep G V) (W : Submodule ℂ V) : Prop :=
  ∀ (g : G), ∀ v ∈ W, ρ.toHom g v ∈ W

/-- A unitary representation is irreducible if the space is nontrivial and has no proper
nonzero closed invariant subspaces. -/
def UnitaryRep.IsIrreducible {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRep G V) : Prop :=
  Nontrivial V ∧
  ∀ W : Submodule ℂ V, IsClosed (W : Set V) → ρ.IsInvariant W → W = ⊥ ∨ W = ⊤

/-- A closed invariant subspace `W` is irreducible as a subrepresentation of `ρ`. -/
def UnitaryRep.IsIrreducibleSubspace {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRep G V) (W : Submodule ℂ V) : Prop :=
  IsClosed (W : Set V) ∧ ρ.IsInvariant W ∧ W ≠ ⊥ ∧
  ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) → ρ.IsInvariant U → U = ⊥ ∨ U = W

/-- Two invariant subspaces `W₁` and `W₂` carry unitarily equivalent subrepresentations of `ρ`. -/
def UnitaryRep.SubspaceEquiv {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRep G V) (W₁ W₂ : Submodule ℂ V) : Prop :=
  ∃ U : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : G) (v : W₁) (hv : ρ.toHom g v.1 ∈ W₁),
    (U ⟨ρ.toHom g v.1, hv⟩ : V) = ρ.toHom g (U v : V)

/-- A unitary representation decomposes as an orthogonal direct sum of irreducibles, each
occurring with finite multiplicity. -/
def UnitaryRep.IsFiniteMultiplicityDirectSumOfIrreducibles {G V : Type}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRep G V) : Prop :=
  ∃ (ι : Type) (W : ι → Submodule ℂ V),
    (∀ i, ρ.IsIrreducibleSubspace (W i)) ∧
    Pairwise (fun i j => Submodule.IsOrtho (W i) (W j)) ∧
    (⨆ i, W i).topologicalClosure = ⊤ ∧
    ∀ i, Set.Finite { j : ι | ρ.SubspaceEquiv (W i) (W j) }

/-- A split exact sequence of smooth real Lie groups `1 → N →[ι] G →[π] K → 1` with smooth
splitting homomorphism `η : K →* G`. -/
def IsSplitExactLieSeq
    (EN EG EK : Type)
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    {N G K : Type}
    [Group N] [TopologicalSpace N] [ChartedSpace EN N] [LieGroup 𝓘(ℝ, EN) ∞ N]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [CommGroup K] [TopologicalSpace K] [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (ι : N →* G) (π : G →* K) (η : K →* G) : Prop :=
  ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EG) ∞ ι ∧
  ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ π ∧
  ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ η ∧
  Function.Injective ι ∧
  Function.Surjective π ∧
  (∀ g : G, π g = 1 ↔ ∃ n : N, ι n = g) ∧
  (∀ k : K, π (η k) = k)

/-- A strongly measurable `N`-equivariant function `f : G → V` whose restriction along the
section `η : K →* G` lies in `L²(K, V)` with respect to Haar measure on `K`. -/
def IsInducedSection
    {N G K V : Type}
    [Group N] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ι : N →* G) (η : K →* G) (σ : UnitaryRep N V) (f : G → V) : Prop :=
  MeasureTheory.StronglyMeasurable f ∧
  (∀ n x, f (ι n * x) = σ.toHom n (f x)) ∧
  MeasureTheory.MemLp (fun k => f (η k)) 2 (MeasureTheory.Measure.haar : MeasureTheory.Measure K)

/-- `ρ` is the induced representation `Ind_N^G(σ)` acting by right translation on the space
`L²(K, V)` of `N`-equivariant square-integrable measurable sections modulo null functions. -/
def IsInducedRep
    {N G K V : Type}
    [Group N] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ι : N →* G) (η : K →* G) (σ : UnitaryRep N V)
    (ρ : UnitaryRep G (MeasureTheory.Lp V 2 (MeasureTheory.Measure.haar : MeasureTheory.Measure K))) :
    Prop :=
  ∀ (g : G) (f : G → V) (hf : IsInducedSection ι η σ f),
    ((ρ.toHom g (hf.2.2.toLp (fun k => f (η k))) :
        MeasureTheory.Lp V 2 (MeasureTheory.Measure.haar : MeasureTheory.Measure K)) : K → V)
      =ᵐ[MeasureTheory.Measure.haar] fun k => f (η k * g)

/-- **MathOverflow #408164**: Given a split exact sequence of Lie groups `1 → N → G → K → 1`
with `K` compact abelian and an irreducible unitary representation `(σ, V)` of `N`, is the
induced representation `Ind_N^G(σ)` always an orthogonal direct sum of irreducibles, each
occurring with finite multiplicity? -/
theorem main :
    ∀ (EN EG EK : Type)
      [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
      [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
      (N G K : Type)
      [Group N] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N]
      [ChartedSpace EN N] [LieGroup 𝓘(ℝ, EN) ∞ N]
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
      [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [SecondCountableTopology K]
      [CompactSpace K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
      [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
      (ι : N →* G) (π : G →* K) (η : K →* G),
      IsSplitExactLieSeq EN EG EK ι π η →
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (σ : UnitaryRep N V),
        σ.IsIrreducible →
        ∀ (ρ : UnitaryRep G
            (MeasureTheory.Lp V 2 (MeasureTheory.Measure.haar : MeasureTheory.Measure K))),
          IsInducedRep ι η σ ρ →
          ρ.IsFiniteMultiplicityDirectSumOfIrreducibles := by
  sorry

end OMA.S_mo_408164
