import Mathlib

/-!
# Amenability of the group of outer automorphisms of a connected compact Lie group

Source: https://mathoverflow.net/questions/334904 (Hua Wang, 27 June 2019)
Credit: @sobrien032

Question A. When $\operatorname{Out}(G)$ is countable, is $\operatorname{Inn}(G)$ always open in $\operatorname{Aut}(G)$?
Question B. Is $\operatorname{Inn}(G)$ always open in $\operatorname{Aut}(G)$?
Question C. When $\operatorname{Inn}(G)$ is open in $\operatorname{Aut}(G)$, is $\operatorname{Out}(G)$ (which now a countable discrete group) always amenable as a locally compact group?

`main` states the affirmative answers to all three questions.

Conventions:
* `G` is a compact, connected real smooth Lie group modeled on a finite-dimensional real
  normed vector space with its self model, so there is no boundary. Its topology is Hausdorff
  and second countable. The smoothness index `∞` means C∞. Types can be taken in universe zero:
  the model has finite real dimension and a compact manifold admits a finite atlas.
* `SmoothAut I` consists of the group automorphisms whose forward and inverse maps are smooth.
  Its compact-open topology is induced by the forward map into `C(G, G)`. On a compact
  connected Lie group this is the usual topology, equivalently the one induced by taking
  the differential at the identity as in the question.
* `innerSubgroup I` is the image of conjugation and `Outer I` is the quotient group. When the inner
  subgroup is open the quotient topology is discrete. For this discrete group, locally
  compact amenability is expressed by a left-invariant finitely additive probability on all
  subsets. This is equivalent to a left-invariant mean on bounded functions.
* Countable includes finite. The surrounding motivation and examples do not give further
  claims to formalize. The equivalence mentioned after B follows from A and the countability
  of the discrete quotient of a second-countable Lie group by an open subgroup.
-/

namespace OMA.S_mo_334904

open scoped Manifold ContDiff

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace H G]

/-- The subgroup of group automorphisms smooth in both directions. -/
def smoothSubgroup (I : ModelWithCorners ℝ E H) : Subgroup (MulAut G) where
  carrier := {f | ContMDiff I I ∞ f ∧ ContMDiff I I ∞ f.symm}
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' hf := ⟨hf.2, hf.1⟩

/-- Smooth automorphisms of the given Lie group. -/
abbrev SmoothAut (I : ModelWithCorners ℝ E H) := smoothSubgroup (G := G) I

/-- The forward map of a smooth automorphism as a continuous map. -/
def autMap (I : ModelWithCorners ℝ E H) (f : SmoothAut (G := G) I) : C(G, G) :=
  ⟨f.val, f.property.1.continuous⟩

/-- The usual compact-open topology on the group of smooth automorphisms. -/
instance (I : ModelWithCorners ℝ E H) : TopologicalSpace (SmoothAut (G := G) I) :=
  TopologicalSpace.induced (autMap I) inferInstance

/-- Conjugation by a group element, as a smooth automorphism. -/
def innerAut (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] :
    G →* SmoothAut (G := G) I :=
  (MulAut.conj : G →* MulAut G).codRestrict (smoothSubgroup I) fun _g =>
    ⟨(contMDiff_const.mul contMDiff_id).mul contMDiff_const,
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const⟩

/-- The subgroup of inner automorphisms. -/
def innerSubgroup (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] :
    Subgroup (SmoothAut (G := G) I) :=
  (innerAut I).range

instance (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] : (innerSubgroup (G := G) I).Normal where
  conj_mem x hx f := by
    obtain ⟨g, rfl⟩ := hx
    refine ⟨f.val g, ?_⟩
    apply Subtype.ext
    ext y
    change f.val g * y * (f.val g)⁻¹ =
      f.val (g * f.val.symm y * g⁻¹)
    simp

/-- The group of outer automorphisms, given by the quotient by inner automorphisms. -/
abbrev Outer (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] :=
  SmoothAut (G := G) I ⧸ innerSubgroup I

/-- Amenability for a discrete group, by a left-invariant finitely additive probability. -/
def DiscreteAmenable (K : Type*) [Group K] : Prop :=
  ∃ μ : Set K → ℝ,
    μ Set.univ = 1 ∧
    (∀ s, 0 ≤ μ s) ∧
    (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
    ∀ (g : K) (s : Set K), μ ((fun x => g * x) ⁻¹' s) = μ s

/-- Questions A, B and C for every compact connected real Lie group. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [LieGroup (𝓘(ℝ, E)) ∞ G],
    let I := 𝓘(ℝ, E)
    let inn := (innerSubgroup (G := G) I).carrier
    let Out := Outer (G := G) I
    (Countable Out → IsOpen inn) ∧ IsOpen inn ∧ (IsOpen inn → DiscreteAmenable Out) := by
  sorry

end OMA.S_mo_334904
