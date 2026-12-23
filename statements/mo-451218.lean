import Mathlib

/-!
# Properties of smooth vectors for Banach representations of Lie groups

Source — https://mathoverflow.net/questions/451218, asked by JaSch.
Credit — @evnsnclr.

Part 1 asks whether an infinite-dimensional Banach representation of a Lie group is
topologically irreducible exactly when its smooth vectors, with their natural
Fréchet topology, are topologically irreducible. JaSch's edit gives Warner,
Harmonic Analysis on Semi-Simple Lie Groups I, Chapter 4, p. 254, as a reference.

The opening sentence gives the infinite-dimensional Banach hypothesis. A Banach
representation means a jointly continuous action by bounded linear operators,
equivalently a strongly continuous representation by such operators on a Banach
space. The scalar field is left implicit in the question. We allow both real and
complex Banach spaces, and take smoothness in the real sense. The opening
paragraph asks about general Lie groups and singles out GL(2, ℝ) as a case of
interest. We use Hausdorff finite-dimensional real Lie groups, allowing
disconnected groups as in that example.

The first bullet specifies closed subrepresentations, so irreducibility tests
closed invariant linear subspaces. The opening paragraph specifies the natural
Fréchet topology on smooth vectors. We use its description by the norms of all
derivatives of the orbit map in a chart at the identity, including order zero.
By translating the identity chart, the chain rule and local uniform bounds on
the action give the equivalent topology of uniform convergence of all orbit-map
derivatives on compact sets in charts.

Not stated here: the quotient comparison in part 2 and the exactness question
in part 3, since this statement addresses only the first precise part.

For a numerical check, we sampled four coordinates of vectors in ℓ² under the
trivial ℝ-action and under the diagonal ℝ-action with factors exp(t) and
exp(−t) on alternating coordinates. At the identity, finite differences with
step 10⁻⁴ matched the corresponding analytic derivatives through order two
within 10⁻⁷ in each coordinate. The even-coordinate subspace was preserved in
both examples, and its derivative seminorms agreed with the ℓ² norm at order
zero. In the diagonal example they agreed with that norm at every tested order.
-/

namespace OMA.S_mo_451218

open scoped Manifold ContDiff

section

variable {𝕜 E G V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

/-- The subspace of vectors whose orbit maps are smooth. -/
def smoothVectors (ρ : G →* V →L[𝕜] V) : Submodule 𝕜 V where
  carrier := {v | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v)}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, map_zero] using
      (contMDiff_const : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun _ : G => (0 : V)))
  add_mem' := by
    intro v w hv hw
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v) at hv
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g w) at hw
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g (v + w))
    simp_rw [map_add]
    exact hv.add hw
  smul_mem' := by
    intro c v hv
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v) at hv
    have h := ((c • ContinuousLinearMap.id 𝕜 V).restrictScalars ℝ).contMDiff.comp hv
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g (c • v))
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => c • ρ g v) at h
    simpa only [map_smul] using h

/-- The coarsest topology making every orbit-map derivative at the identity continuous. -/
noncomputable abbrev smoothTopology (ρ : G →* V →L[𝕜] V) :
    TopologicalSpace ↥(smoothVectors (E := E) ρ) :=
  ⨅ n : ℕ, TopologicalSpace.induced
    (fun v : smoothVectors (E := E) ρ =>
      iteratedFDeriv ℝ n (fun x : E => ρ ((chartAt E (1 : G)).symm x) (v : V))
        (chartAt E (1 : G) (1 : G)))
    inferInstance

/-- Every invariant subspace contained in S and closed relative to S is zero or all of S. -/
def irreducibleOn (ρ : G →* V →L[𝕜] V) (S : Submodule 𝕜 V)
    (t : TopologicalSpace S) : Prop :=
  ∀ W : Submodule 𝕜 V, W ≤ S →
    (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) →
    @IsClosed S t ((Subtype.val : S → V) ⁻¹' (W : Set V)) →
    W = ⊥ ∨ W = S

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space G]
      [LieGroup 𝓘(ℝ, E) ∞ G] [CompleteSpace V],
      ¬ FiniteDimensional 𝕜 V →
      ∀ ρ : G →* V →L[𝕜] V, Continuous (fun p : G × V => ρ p.1 p.2) →
        (irreducibleOn ρ ⊤ inferInstance ↔
          irreducibleOn ρ (smoothVectors (E := E) ρ) (smoothTopology (E := E) ρ)) := by
  sorry

end

end OMA.S_mo_451218
