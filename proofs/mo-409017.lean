import OMAStatements.S_mo_409017
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Union
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic
open Bool renaming and_eq_true → 𝒹,not_eq_true' → 𝓔,and_self → 𝓽,xor_assoc → 𝔬,or_eq_true → 𝔭,not → 𝔮
open Finset renaming mem_of_mem_erase → 𝒜,mem_erase → 𝒞,mem_image → 𝒢,card_erase_of_mem → 𝒥,card_insert_of_notMem → 𝒦,mem_biUnion → 𝒩,mem_insert → 𝒪,card_pos → 𝒬,mem_singleton → 𝒯,disjoint_left → 𝒰,mem_image_of_mem → 𝒱,mem_union → 𝒴,eq_of_subset_of_card_le → 𝒷,mem_insert_of_mem → 𝒸,sum_congr → 𝒾,sum_add_distrib → 𝒿,mem_union_right → 𝓀,card_singleton → 𝓁,card_image_of_injOn → 𝓃,inf'_le → 𝓈,mem_insert_self → 𝓉,mem_union_left → 𝓊,card_sdiff_of_subset → 𝓌,mem_filter → 𝓏,disjoint_right → 𝓐,mul_sum → 𝓑,mem_sdiff → 𝓓,le_inf' → 𝓛,range → 𝓢,filter_subset → 𝓣,add_sum_erase → 𝓥,notMem_erase → 𝓦,sum_eq_zero → 𝓪,lt_inf'_iff → 𝓫,card_attach → 𝓬,sum_subset → 𝓭,sum_nonpos → 𝓮,sum_insert → 𝓯,sum_attach → 𝓰,mem_attach → 𝓱,sum_image → 𝓳,sum_const → 𝓴,mem_range → 𝓵,univ → 𝔇,sum_sub_distrib → 𝔈,sum_range_sub → 𝔉,subset_union_right → 𝔊,subset_union_left → 𝔍,single_le_sum → 𝔎,not_nonempty_empty → 𝔏,notMem_empty → 𝔐,nonempty_of_ne_empty → 𝔑,mem_univ → 𝔒,inf'_insert → 𝔓,induction_on → 𝔔,image_subset_image → 𝔖,finite_toSet → 𝔗,ext_iff → 𝔘,exists_mem_eq_inf' → 𝔙,erase_subset → 𝔚,erase_eq_of_notMem → 𝔛
open Function renaming comp_apply → 𝒽,Surjective → 𝔃,Involutive → 𝔄
open List renaming mem_toFinset → 𝒲,all_eq_true → 𝒵,mem_map → 𝒶,not_mem_nil → 𝓘,lookup_cons → 𝓙,elem_eq_mem → 𝓚,mem_cons → 𝓠,mem_of_getElem? → 𝓨,mem_append_left → 𝓩,range → 𝓲,append_assoc → 𝓷,mem_filter → 𝓹,all_append → 𝓺,mem_range → 𝓻,toFinset_nil → 𝔡,toFinset_cons → 𝔢,toFinset_append → 𝔣,mem_filterMap → 𝔤,mem_cons_self → 𝔥,mem_cons_of_mem → 𝔦,mem_append_right → 𝔧,mem_append → 𝔨,map_append → 𝔩,map → 𝔪,getElem?_eq_none → 𝔫
open Nat renaming cast_nonneg → 𝓇,cast_zero → 𝓿,blt_eq → 𝔁
open Option.some renaming injEq → 𝒻
open Real renaming dist_eq → 𝓍
open Set renaming mem_iUnion → 𝒳,right_mem_Icc → 𝓂,ext_iff → 𝓅,left_mem_Icc → 𝓆,mem_preimage → 𝓋,inter_comm → 𝓎,univ → 𝓒,mem_ofPred_eq → 𝓖,mem_inter_iff → 𝓗,mk_mem_prod → 𝓜,inter_subset_left → 𝓧,InjOn → 𝓸,mem_image → 𝓾,mem_univ → 𝔀


/-!
# Disproof of MathOverflow 409017 (Question 2)

Gil Kalai (MathOverflow 409017, *3-manifolds with stacked links*, Question 2) asked
whether every connected closed triangulated 3-manifold whose vertex links are stacked
2-spheres is homeomorphic to a complex obtained from a stacked 3-sphere by finitely
many admissible handle additions (`FromStackedSphere`).

We disprove this classification:

1. **Topological dichotomy for `FromStackedSphere`**:
   - Every stacked sphere of dimension `d ≥ 2` has no nontrivial (section-free)
     free double cover (homotopy lifting over contractible closed hemispheres plus
     invariance under stellar subdivision `subdivideHomeomorph`).
   - Every admissible handle addition on a connected pure 3-dimensional closed
     pseudomanifold admits an essential continuous map to `AddCircle (1 : ℝ)`
     (one with no continuous lift to `ℝ`), constructed by descending the total
     barycentric weight on the removed facet `b` across the handle quotient.
   Hence every `L` with `FromStackedSphere L` satisfies
   `¬ HasNontrivialDoubleCover (Realization L) ∨ HasEssentialCircleMap (Realization L)`,
   and both properties are topological invariants under homeomorphism.

2. **Explicit 18-vertex locally stacked triangulation `K18` of `ℝP³`**:
   - `K18` has `f`-vector `(18, 151, 266, 133)`, is nonempty, pure of facet size `4`,
     and has path-connected geometric realization (full star at vertex `0`).
   - Every one of its 18 vertex links is explicitly certified to satisfy
     `StackedSphere 2 (linkFacets K18 v)` by a sequence of facet stackings from a
     4-vertex tetrahedron boundary (230 stackings in total).
   - An explicit `ℤ/2ℤ` 1-cocycle `sigma18` on `K18` with odd 3-walk `(0, 1, 4)` yields
     a nontrivial free double cover of `Realization K18`.
   - Exact unit-propagation elimination proves `H¹(K18; ℤ) = 0` (`HasTrivialZ1 K18`),
     so every continuous map `Realization K18 → AddCircle (1 : ℝ)` lifts to `ℝ`,
     giving `¬ HasEssentialCircleMap (Realization K18)`.
-/

namespace MO409017Disproof

open scoped Classical
open OMA.S_mo_409017

lemma continuousWithinAt_open {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s : Set α} {x : α} {V : Set β}
    (hf : ContinuousWithinAt f s x) (hV : V ∈ nhds (f x)) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ s ⊆ f ⁻¹' V := mem_nhdsWithin.mp (hf hV)

structure DoubleCover (X : Type*) [TopologicalSpace X] (E : Type*) [TopologicalSpace E] where
  proj : E → X
  flip : E → E
  continuous_proj : Continuous proj
  continuous_flip : Continuous flip
  flip_invol : 𝔄                   flip
  flip_ne : ∀ e, flip e ≠ e
  proj_flip : ∀ e, proj (flip e) = proj e
  proj_eq_iff : ∀ e₁ e₂, proj e₁ = proj e₂ ↔ e₁ = e₂ ∨ e₁ = flip e₂
  locally_trivial : ∀ x : X, ∃ (U : Set X) (s : X → E),
    IsOpen U ∧ x ∈ U ∧ ContinuousOn s U ∧ IsOpen (s '' U) ∧ ∀ y ∈ U, proj (s y) = y

def HasNontrivialDoubleCover (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (E : Type) (tE : TopologicalSpace E) (C : @DoubleCover X _ E tE),
    ¬ ∃ s : X → E, @Continuous X E _ tE s ∧ ∀ x, C.proj (s x) = x

lemma HasNontrivialDoubleCover.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (hX : HasNontrivialDoubleCover X) :
    HasNontrivialDoubleCover Y := by
  rcases hX with ⟨E, tE, C, hno⟩
  let _ : TopologicalSpace E := tE
  refine ⟨E, tE,
    { proj := h ∘ C.proj
      flip := C.flip
      continuous_proj := h.continuous.comp C.continuous_proj
      continuous_flip := C.continuous_flip
      flip_invol := C.flip_invol
      flip_ne := C.flip_ne
      proj_flip := fun e => congrArg h (C.proj_flip e)
      proj_eq_iff := fun e₁ e₂ => h.injective.eq_iff.trans (C.proj_eq_iff e₁ e₂)
      locally_trivial := fun y => by
        obtain ⟨U, s, hU, hxU, hs, hsO, hps⟩ := C.locally_trivial (h.symm y)
        refine ⟨h.symm ⁻¹' U, s ∘ h.symm, hU.preimage h.symm.continuous, hxU,
          hs.comp h.symm.continuous.continuousOn (fun _ hz => hz), ?_,
          fun z hz => by simp [hps (h.symm z) hz]⟩
        have : (s ∘ h.symm) '' (h.symm ⁻¹' U) = s '' U := by
          ext e; simp only [𝓾            , 𝓋               , 𝒽                  ]
          exact ⟨fun ⟨z, hz, he⟩ => ⟨h.symm z, hz, he⟩,
            fun ⟨x, hx, he⟩ => ⟨h x, by simpa using hx, by simpa using he⟩⟩
        rw [this]; exact hsO }, ?_⟩
  rintro ⟨s, hs, hps⟩
  exact hno ⟨s ∘ h, hs.comp h.continuous, fun x => h.injective (by simpa using hps (h x))⟩

lemma DoubleCover.open_eq_of_sections {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (C : DoubleCover X E) {S : Set X} {s₁ s₂ : X → E}
    (hs₁ : ContinuousOn s₁ S) (hs₂ : ContinuousOn s₂ S)
    (hp₁ : ∀ x ∈ S, C.proj (s₁ x) = x) (hp₂ : ∀ x ∈ S, C.proj (s₂ x) = x) :
    ∃ W : Set X, IsOpen W ∧ S ∩ W = {x ∈ S | s₁ x = s₂ x} := by
  refine ⟨{x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S ∩ W, s₁ y = s₂ y}, ?_, ?_⟩
  · rw [isOpen_iff_forall_mem_open]
    rintro x ⟨W, hW, hxW, hsub⟩
    exact ⟨W, fun z hz => ⟨W, hW, hz, hsub⟩, hW, hxW⟩
  · ext x
    simp only [𝓗                , 𝓖                ]
    refine ⟨fun ⟨hxS, W, _, hxW, h⟩ => ⟨hxS, h x ⟨hxS, hxW⟩⟩, ?_⟩
    rintro ⟨hxS, hxeq⟩
    refine ⟨hxS, ?_⟩
    obtain ⟨U, t, _, hxU, _, htOpen, hpt⟩ := C.locally_trivial x
    have hfib : s₁ x = t x ∨ s₁ x = C.flip (t x) :=
      (C.proj_eq_iff _ _).mp ((hp₁ x hxS).trans (hpt x hxU).symm)
    classical
    let V : Set E := if s₁ x = t x then t '' U else C.flip ⁻¹' (t '' U)
    have hVopen : IsOpen V := by
      dsimp only [V]; split_ifs
      · exact htOpen
      · exact htOpen.preimage C.continuous_flip
    have hxV : s₁ x ∈ V := by
      dsimp only [V]; split_ifs with h
      · exact h ▸ ⟨x, hxU, rfl⟩
      · have h' := hfib.resolve_left h
        show C.flip (s₁ x) ∈ t '' U
        rw [h', C.flip_invol]; exact ⟨x, hxU, rfl⟩
    have hVin : ∀ e₁ ∈ V, ∀ e₂ ∈ V, C.proj e₁ = C.proj e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hpe
      dsimp only [V] at he₁ he₂; split_ifs at he₁ he₂
      · rcases he₁ with ⟨y₁, hy₁, rfl⟩; rcases he₂ with ⟨y₂, hy₂, rfl⟩
        rw [show y₁ = y₂ by rw [← hpt y₁ hy₁, hpe, hpt y₂ hy₂]]
      · rcases he₁ with ⟨y₁, hy₁, hy₁eq⟩; rcases he₂ with ⟨y₂, hy₂, hy₂eq⟩
        have hy : y₁ = y₂ := by
          rw [← hpt y₁ hy₁, hy₁eq, C.proj_flip, hpe, ← C.proj_flip e₂, ← hy₂eq, hpt y₂ hy₂]
        subst hy
        have := congrArg C.flip (hy₁eq.symm.trans hy₂eq)
        simpa [C.flip_invol _] using this
    obtain ⟨W₁, hW₁, hxW₁, hsub₁⟩ := continuousWithinAt_open (hs₁ x hxS) (hVopen.mem_nhds hxV)
    obtain ⟨W₂, hW₂, hxW₂, hsub₂⟩ :=
      continuousWithinAt_open (hs₂ x hxS) (hVopen.mem_nhds (hxeq ▸ hxV))
    exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hxW₁, hxW₂⟩, fun y ⟨hyS, hy₁, hy₂⟩ =>
      hVin _ (hsub₁ ⟨hy₁, hyS⟩) _ (hsub₂ ⟨hy₂, hyS⟩) ((hp₁ y hyS).trans (hp₂ y hyS).symm)⟩

lemma DoubleCover.sections_eq_of_preconnected {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace E] (C : DoubleCover X E) {S : Set Y}
    (hS : IsPreconnected S) {f : Y → X} {s₁ s₂ : Y → E}
    (hs₁ : ContinuousOn s₁ S) (hs₂ : ContinuousOn s₂ S)
    (hp₁ : ∀ y ∈ S, C.proj (s₁ y) = f y) (hp₂ : ∀ y ∈ S, C.proj (s₂ y) = f y)
    {y₀ : Y} (hy₀ : y₀ ∈ S) (heq : s₁ y₀ = s₂ y₀) :
    ∀ y ∈ S, s₁ y = s₂ y := by
  have openEq : ∀ {a b : Y → E}, ContinuousOn a S → ContinuousOn b S →
      (∀ y ∈ S, C.proj (a y) = f y) → (∀ y ∈ S, C.proj (b y) = f y) →
      ∃ W : Set Y, IsOpen W ∧ S ∩ W = {y ∈ S | a y = b y} := by
    intro a b ha hb hpa hpb
    refine ⟨{y | ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∀ z ∈ S ∩ W, a z = b z}, ?_, ?_⟩
    · rw [isOpen_iff_forall_mem_open]
      rintro y ⟨W, hW, hyW, hsub⟩
      exact ⟨W, fun z hz => ⟨W, hW, hz, hsub⟩, hW, hyW⟩
    · ext y; simp only [𝓗                , 𝓖                ]
      refine ⟨fun ⟨hyS, W, _, hyW, h⟩ => ⟨hyS, h y ⟨hyS, hyW⟩⟩, ?_⟩
      rintro ⟨hyS, hyeq⟩; refine ⟨hyS, ?_⟩
      obtain ⟨U, t, _, hxU, _, htOpen, hpt⟩ := C.locally_trivial (f y)
      have hfib := (C.proj_eq_iff _ _).mp ((hpa y hyS).trans (hpt _ hxU).symm)
      classical
      let V : Set E := if a y = t (f y) then t '' U else C.flip ⁻¹' (t '' U)
      have hVo : IsOpen V := by
        dsimp only [V]; split_ifs
        · exact htOpen
        · exact htOpen.preimage C.continuous_flip
      have hyV : a y ∈ V := by
        dsimp only [V]; split_ifs with h
        · exact h ▸ ⟨f y, hxU, rfl⟩
        · show C.flip (a y) ∈ t '' U
          rw [hfib.resolve_left h, C.flip_invol]; exact ⟨f y, hxU, rfl⟩
      obtain ⟨W₁, hW₁, hy₁, h₁⟩ := continuousWithinAt_open (ha y hyS) (hVo.mem_nhds hyV)
      obtain ⟨W₂, hW₂, hy₂, h₂⟩ :=
        continuousWithinAt_open (hb y hyS) (hVo.mem_nhds (hyeq ▸ hyV))
      refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hy₁, hy₂⟩, fun z ⟨hzS, hz₁, hz₂⟩ => ?_⟩
      have he₁ := h₁ ⟨hz₁, hzS⟩; have he₂ := h₂ ⟨hz₂, hzS⟩
      have hpe : C.proj (a z) = C.proj (b z) := (hpa z hzS).trans (hpb z hzS).symm
      dsimp only [V] at he₁ he₂; split_ifs at he₁ he₂
      · rcases he₁ with ⟨x₁, hx₁, hax⟩; rcases he₂ with ⟨x₂, hx₂, hbx⟩
        rw [← hax, ← hbx, show x₁ = x₂ by rw [← hpt x₁ hx₁, hax, hpe, ← hbx, hpt x₂ hx₂]]
      · rcases he₁ with ⟨x₁, hx₁, hax⟩; rcases he₂ with ⟨x₂, hx₂, hbx⟩
        have hx : x₁ = x₂ := by
          rw [← hpt x₁ hx₁, hax, C.proj_flip, hpe, ← C.proj_flip (b z), ← hbx, hpt x₂ hx₂]
        subst hx
        have := congrArg C.flip (hax.symm.trans hbx)
        simpa [C.flip_invol _] using this
  obtain ⟨W₁, hW₁, hSW₁⟩ := openEq hs₁ hs₂ hp₁ hp₂
  obtain ⟨W₂, hW₂, hSW₂⟩ := openEq hs₁ (C.continuous_flip.comp_continuousOn hs₂)
    hp₁ (fun y hy => (C.proj_flip _).trans (hp₂ y hy))
  have hcov : S ⊆ W₁ ∪ W₂ := fun y hy => by
    rcases (C.proj_eq_iff _ _).mp ((hp₁ y hy).trans (hp₂ y hy).symm) with h | h
    · exact Or.inl ((𝓅.mp           hSW₁ y).mpr ⟨hy, h⟩).2
    · exact Or.inr ((𝓅.mp           hSW₂ y).mpr ⟨hy, h⟩).2
  by_contra hnot
  push Not at hnot
  obtain ⟨y₁, hy₁S, hne⟩ := hnot
  have hy₁W₂ : y₁ ∈ W₂ := (hcov hy₁S).resolve_left fun h =>
    hne ((𝓅.mp           hSW₁ y₁).mp ⟨hy₁S, h⟩).2
  have hy₀W₁ : y₀ ∈ W₁ := ((𝓅.mp           hSW₁ y₀).mpr ⟨hy₀, heq⟩).2
  obtain ⟨z, hzS, hz₁, hz₂⟩ := hS W₁ W₂ hW₁ hW₂ hcov ⟨y₀, hy₀, hy₀W₁⟩ ⟨y₁, hy₁S, hy₁W₂⟩
  have e1 : s₁ z = s₂ z := ((𝓅.mp           hSW₁ z).mp ⟨hzS, hz₁⟩).2
  have e2 : s₁ z = C.flip (s₂ z) := ((𝓅.mp           hSW₂ z).mp ⟨hzS, hz₂⟩).2
  exact C.flip_ne (s₂ z) (e2.symm.trans e1)

lemma DoubleCover.section_of_contractible {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (C : DoubleCover X E) {A : Set X} {a₀ : X} (_ha₀ : a₀ ∈ A)
    {H : ℝ × X → X} (hH : ContinuousOn H (Set.Icc 0 1 ×ˢ A))
    (hH0 : ∀ x ∈ A, H (0, x) = a₀) (hH1 : ∀ x ∈ A, H (1, x) = x) :
    ∃ s : X → E, ContinuousOn s A ∧ ∀ x ∈ A, C.proj (s x) = x := by
  obtain ⟨U₀, s₀, _, ha₀U, _, _, hps₀⟩ := C.locally_trivial a₀
  let e₀ : E := s₀ a₀
  have hpe₀ : C.proj e₀ = a₀ := hps₀ a₀ ha₀U
  have hloc : ∀ y₀ ∈ A, ∃ (V : Set X) (G : ℝ × X → E), IsOpen V ∧ y₀ ∈ V ∧
      ContinuousOn G (Set.Icc 0 1 ×ˢ (A ∩ V)) ∧
      (∀ y ∈ A ∩ V, G (0, y) = e₀) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A ∩ V, C.proj (G (t, y)) = H (t, y) := by
    intro y₀ hy₀
    have hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > (0 : ℝ), ∃ (Vy U : Set X) (s : X → E),
        IsOpen Vy ∧ y₀ ∈ Vy ∧ IsOpen U ∧ ContinuousOn s U ∧ (∀ x ∈ U, C.proj (s x) = x) ∧
        ∀ t' ∈ Set.Icc (0 : ℝ) 1, |t' - t| < δ → ∀ y ∈ A ∩ Vy, H (t', y) ∈ U := by
      intro t ht
      obtain ⟨U, s, hU, hHU, hs, _, hps⟩ := C.locally_trivial (H (t, y₀))
      obtain ⟨W, hW, hmW, hsub⟩ :=
        continuousWithinAt_open (hH (t, y₀) ⟨ht, hy₀⟩) (hU.mem_nhds hHU)
      rw [isOpen_prod_iff] at hW
      obtain ⟨Wt, Wy, hWt, hWy, htWt, hyWy, hprod⟩ := hW t y₀ hmW
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWt t htWt
      exact ⟨δ, hδ, Wy, U, s, hWy, hyWy, hU, hs, hps, fun t' ht' hd y ⟨hyA, hyV⟩ =>
        hsub ⟨hprod ⟨hball (by simpa [𝓍           ] using hd), hyV⟩, ht', hyA⟩⟩
    choose δ hδ Vy U s hVy hyVy _ hs hps hmap using hstep
    obtain ⟨pts, hpts⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball (t : ℝ) (δ t t.2 / 2))
      (fun _ => Metric.isOpen_ball)
      (fun t ht => 𝒳.mpr              ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hδ t ht))⟩)
    have hne : pts.Nonempty := by
      have h0 := hpts (𝓆.mpr                zero_le_one)
      rw [Set.mem_iUnion₂] at h0; rcases h0 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
    let ε : ℝ := pts.inf' hne (fun p => δ p p.2 / 2)
    have hε : 0 < ε := (𝓫                  hne).mpr fun p _ => half_pos (hδ p p.2)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hNpos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
    have hNstep : (1 : ℝ) / N < ε := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hε).mp hN
      linarith [mul_comm (N : ℝ) ε]
    let V : Set X := ⋂ p ∈ pts, Vy p p.2
    have hVo : IsOpen V := isOpen_biInter_finset fun p _ => hVy p p.2
    have hy₀V : y₀ ∈ V := Set.mem_iInter₂.mpr fun p _ => hyVy p p.2
    have hpiece : ∀ k : ℕ, k ≤ N → ∃ G : ℝ × X → E,
        ContinuousOn G (Set.Icc 0 ((k : ℝ) / N) ×ˢ (A ∩ V)) ∧
        (∀ y ∈ A ∩ V, G (0, y) = e₀) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / N), ∀ y ∈ A ∩ V, C.proj (G (t, y)) = H (t, y) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun _ => e₀, continuousOn_const, fun _ _ => rfl, fun t ht y hy => ?_⟩
        simp only [𝓿            , zero_div] at ht
        rw [le_antisymm ht.2 ht.1, hpe₀, hH0 y hy.1]
      | succ k ih =>
        obtain ⟨G₀, hG₀, hG₀0, hG₀p⟩ := ih (Nat.le_of_succ_le hk)
        let a : ℝ := (k : ℝ) / N
        let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
        have ha0 : 0 ≤ a := div_nonneg (𝓇               k) hNpos.le
        have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNpos.le
        have hb1 : b ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
        have hmem := hpts ⟨ha0, hab.trans hb1⟩
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨p, hp, hap⟩ := hmem
        have hsubU : ∀ t' ∈ Set.Icc a b, ∀ y ∈ A ∩ V, H (t', y) ∈ U p p.2 := by
          intro t' ht' y ⟨hyA, hyV⟩
          have hba : t' - a ≤ 1 / N := by
            have : b - a = 1 / N := by dsimp only [a, b]; push_cast; ring
            linarith [ht'.2]
          have h1 : |t' - a| < δ p p.2 / 2 := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
            exact lt_of_le_of_lt hba (lt_of_lt_of_le hNstep (𝓈              _ hp))
          have h2 : |a - (p : ℝ)| < δ p p.2 / 2 := by simpa [𝓍           ] using hap
          exact hmap p p.2 t' ⟨ha0.trans ht'.1, ht'.2.trans hb1⟩
            (by have h3 := abs_add_le (t' - a) (a - (p : ℝ)); rw [show t' - a + (a - (p : ℝ)) = t' - (p : ℝ) by ring] at h3; linarith)
            y ⟨hyA, (Set.mem_iInter₂.mp hyV) p hp⟩
        let sLoc : ℝ × X → E := fun q => s p p.2 (H q)
        have hsCont : ContinuousOn sLoc (Set.Icc a b ×ˢ (A ∩ V)) :=
          (hs p p.2).comp (hH.mono (Set.prod_mono
            (fun _ ht => ⟨ha0.trans ht.1, ht.2.trans hb1⟩) 𝓧                    ))
            (fun q hq => hsubU q.1 hq.1 q.2 hq.2)
        have hsP : ∀ t' ∈ Set.Icc a b, ∀ y ∈ A ∩ V, C.proj (sLoc (t', y)) = H (t', y) :=
          fun t' ht' y hy => hps p p.2 _ (hsubU t' ht' y hy)
        have hslG : ContinuousOn (fun y => G₀ (a, y)) (A ∩ V) :=
          hG₀.comp (Continuous.prodMk_right a).continuousOn (fun _ hy => ⟨⟨ha0, le_rfl⟩, hy⟩)
        have hslS : ContinuousOn (fun y => sLoc (a, y)) (A ∩ V) :=
          hsCont.comp (Continuous.prodMk_right a).continuousOn (fun _ hy => ⟨⟨le_rfl, hab⟩, hy⟩)
        -- Open sets separating the two branch matches on A ∩ V
        have hfb : ∀ y ∈ A ∩ V,
            G₀ (a, y) = sLoc (a, y) ∨ G₀ (a, y) = C.flip (sLoc (a, y)) :=
          fun y hy => (C.proj_eq_iff _ _).mp
            ((hG₀p a ⟨ha0, le_rfl⟩ y hy).trans (hsP a ⟨le_rfl, hab⟩ y hy).symm)
        have hlocEq : ∀ y ∈ A ∩ V, ∃ W : Set X, IsOpen W ∧ y ∈ W ∧
            ((∀ z ∈ (A ∩ V) ∩ W, G₀ (a, z) = sLoc (a, z)) ∨
             (∀ z ∈ (A ∩ V) ∩ W, G₀ (a, z) = C.flip (sLoc (a, z)))) := by
          intro y hy
          have hya : H (a, y) ∈ U p p.2 := hsubU a ⟨le_rfl, hab⟩ y hy
          obtain ⟨Ut, t, _, hUt, _, htO, hpt⟩ := C.locally_trivial (H (a, y))
          rcases hfb y hy with heq | heq
          · have hfib := (C.proj_eq_iff _ _).mp
              ((hG₀p a ⟨ha0, le_rfl⟩ y hy).trans (hpt _ hUt).symm)
            classical
            let O : Set E := if G₀ (a, y) = t (H (a, y)) then t '' Ut else C.flip ⁻¹' (t '' Ut)
            have hOo : IsOpen O := by
              dsimp only [O]; split_ifs
              · exact htO
              · exact htO.preimage C.continuous_flip
            have hmO : G₀ (a, y) ∈ O := by
              dsimp only [O]; split_ifs with h
              · exact h ▸ ⟨_, hUt, rfl⟩
              · show C.flip (G₀ (a, y)) ∈ t '' Ut
                rw [hfib.resolve_left h, C.flip_invol]; exact ⟨_, hUt, rfl⟩
            obtain ⟨W₁, hW₁, hy₁, h₁⟩ := continuousWithinAt_open (hslG y hy) (hOo.mem_nhds hmO)
            obtain ⟨W₂, hW₂, hy₂, h₂⟩ :=
              continuousWithinAt_open (hslS y hy) (hOo.mem_nhds (show sLoc (a, y) ∈ O from heq ▸ hmO))
            refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hy₁, hy₂⟩, Or.inl fun z ⟨hz, hz₁, hz₂⟩ => ?_⟩
            have e1 := h₁ ⟨hz₁, hz⟩; have e2 := h₂ ⟨hz₂, hz⟩
            have hpe := (hG₀p a ⟨ha0, le_rfl⟩ z hz).trans (hsP a ⟨le_rfl, hab⟩ z hz).symm
            dsimp only [O] at e1 e2; split_ifs at e1 e2
            · rcases e1 with ⟨x₁, hx₁, hx₁e⟩; rcases e2 with ⟨x₂, hx₂, hx₂e⟩
              dsimp only at hx₁e hx₂e
              rw [← hx₁e, ← hx₂e,
                show x₁ = x₂ by rw [← hpt x₁ hx₁, hx₁e, hpe, ← hx₂e, hpt x₂ hx₂]]
            · rcases e1 with ⟨x₁, hx₁, hx₁e⟩; rcases e2 with ⟨x₂, hx₂, hx₂e⟩
              dsimp only [𝓋               ] at hx₁e hx₂e
              have hx : x₁ = x₂ := by
                rw [← hpt x₁ hx₁, hx₁e, C.proj_flip, hpe, ← C.proj_flip (sLoc (a, z)),
                  ← hx₂e, hpt x₂ hx₂]
              subst hx
              simpa [C.flip_invol _] using congrArg C.flip (hx₁e.symm.trans hx₂e)
          · have hfib := (C.proj_eq_iff _ _).mp
              ((hG₀p a ⟨ha0, le_rfl⟩ y hy).trans (hpt _ hUt).symm)
            classical
            let O : Set E := if G₀ (a, y) = t (H (a, y)) then t '' Ut else C.flip ⁻¹' (t '' Ut)
            have hOo : IsOpen O := by
              dsimp only [O]; split_ifs
              · exact htO
              · exact htO.preimage C.continuous_flip
            have hmO : G₀ (a, y) ∈ O := by
              dsimp only [O]; split_ifs with h
              · exact h ▸ ⟨_, hUt, rfl⟩
              · show C.flip (G₀ (a, y)) ∈ t '' Ut
                rw [hfib.resolve_left h, C.flip_invol]; exact ⟨_, hUt, rfl⟩
            have hslFS := C.continuous_flip.comp_continuousOn hslS
            obtain ⟨W₁, hW₁, hy₁, h₁⟩ := continuousWithinAt_open (hslG y hy) (hOo.mem_nhds hmO)
            obtain ⟨W₂, hW₂, hy₂, h₂⟩ :=
              continuousWithinAt_open (hslFS y hy) (hOo.mem_nhds (show C.flip (sLoc (a, y)) ∈ O from heq ▸ hmO))
            refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hy₁, hy₂⟩, Or.inr fun z ⟨hz, hz₁, hz₂⟩ => ?_⟩
            have e1 := h₁ ⟨hz₁, hz⟩; have e2 := h₂ ⟨hz₂, hz⟩
            have hpe : C.proj (G₀ (a, z)) = C.proj (C.flip (sLoc (a, z))) :=
              (hG₀p a ⟨ha0, le_rfl⟩ z hz).trans
                ((C.proj_flip _).trans (hsP a ⟨le_rfl, hab⟩ z hz)).symm
            dsimp only [O] at e1 e2; split_ifs at e1 e2
            · rcases e1 with ⟨x₁, hx₁, hx₁e⟩; rcases e2 with ⟨x₂, hx₂, hx₂e⟩
              dsimp only [𝒽                  ] at hx₁e hx₂e
              rw [← hx₁e, ← hx₂e,
                show x₁ = x₂ by rw [← hpt x₁ hx₁, hx₁e, hpe, ← hx₂e, hpt x₂ hx₂]]
            · rcases e1 with ⟨x₁, hx₁, hx₁e⟩; rcases e2 with ⟨x₂, hx₂, hx₂e⟩
              dsimp only [𝓋               , 𝒽                  ] at hx₁e hx₂e
              have hx : x₁ = x₂ := by
                rw [← hpt x₁ hx₁, hx₁e, C.proj_flip, hpe, ← C.proj_flip (C.flip (sLoc (a, z))),
                  ← hx₂e, hpt x₂ hx₂]
              subst hx
              simpa [C.flip_invol _] using congrArg C.flip (hx₁e.symm.trans hx₂e)
        classical
        let G₁ : ℝ × X → E := fun q =>
          if G₀ (a, q.2) = sLoc (a, q.2) then sLoc q else C.flip (sLoc q)
        have hG₁c : ContinuousOn G₁ (Set.Icc a b ×ˢ (A ∩ V)) := by
          intro q hq
          obtain ⟨W, hW, hqW, hbr⟩ := hlocEq q.2 hq.2
          have hmem : 𝓒        ×ˢ W ∈ nhdsWithin q (Set.Icc a b ×ˢ (A ∩ V)) :=
            nhdsWithin_le_nhds ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hqW⟩)
          rcases hbr with hbr | hbr
          · refine (hsCont q hq).congr_of_eventuallyEq ?_ (by simp only [G₁, hbr q.2 ⟨hq.2, hqW⟩, ↓reduceIte])
            filter_upwards [self_mem_nhdsWithin, hmem] with q' hq' hq'W
            simp only [G₁, hbr q'.2 ⟨hq'.2, hq'W.2⟩, ↓reduceIte]
          · refine ((C.continuous_flip.comp_continuousOn hsCont) q hq).congr_of_eventuallyEq ?_ (by have hne' : G₀ (a, q.2) ≠ sLoc (a, q.2) := fun h => C.flip_ne (sLoc (a, q.2)) (h.symm.trans (hbr q.2 ⟨hq.2, hqW⟩)).symm; simp only [G₁, hne', ↓reduceIte, 𝒽                  ])
            filter_upwards [self_mem_nhdsWithin, hmem] with q' hq' hq'W
            have hne' : G₀ (a, q'.2) ≠ sLoc (a, q'.2) := fun h =>
              C.flip_ne (sLoc (a, q'.2)) ((hbr q'.2 ⟨hq'.2, hq'W.2⟩).symm.trans h)
            simp only [G₁, hne', ↓reduceIte, 𝒽                  ]
        have hG₁a : ∀ y ∈ A ∩ V, G₁ (a, y) = G₀ (a, y) := fun y hy => by
          dsimp only [G₁]; split_ifs with h
          · exact h.symm
          · exact (hfb y hy).resolve_left h |>.symm
        let G : ℝ × X → E := fun q => if q.1 ≤ a then G₀ q else G₁ q
        refine ⟨G, ?_, fun y hy => by simp [G, ha0, hG₀0 y hy], fun t ht y hy => ?_⟩
        · have hsub0 : (Set.Icc 0 b ×ˢ (A ∩ V)) ∩ {q : ℝ × X | q.1 ≤ a} ⊆
              Set.Icc 0 a ×ˢ (A ∩ V) := fun q ⟨⟨ht, hy⟩, hle⟩ => ⟨⟨ht.1, hle⟩, hy⟩
          have hsub1 : (Set.Icc 0 b ×ˢ (A ∩ V)) ∩ {q : ℝ × X | ¬ q.1 ≤ a} ⊆
              Set.Icc a b ×ˢ (A ∩ V) := fun q ⟨⟨ht, hy⟩, hgt⟩ =>
            ⟨⟨le_of_not_ge hgt, ht.2⟩, hy⟩
          refine ContinuousOn.if (s := Set.Icc 0 b ×ˢ (A ∩ V)) (p := fun q : ℝ × X => q.1 ≤ a) ?_ (hG₀.mono fun q ⟨⟨ht, hy⟩, hcl⟩ => ⟨⟨ht.1, (isClosed_le (f := fun r : ℝ × X => r.1) (g := fun _ => a) continuous_fst continuous_const).closure_subset_iff.mpr (fun _ h => h) hcl⟩, hy⟩) (hG₁c.mono (fun q ⟨⟨ht, hy⟩, hcl⟩ => ?_))
          · rintro q ⟨⟨_, hy⟩, hfr⟩
            have hqa : q.1 = a := by
              have : frontier {q : ℝ × X | q.1 ≤ a} ⊆ {q | q.1 = a} := by
                intro r hr
                have h1 : r.1 ≤ a := (isClosed_le (f := fun q : ℝ × X => q.1) (g := fun _ => a) continuous_fst continuous_const).closure_subset_iff.mpr (fun _ h => h) hr.1
                have h2 : ¬ r.1 < a := fun hlt =>
                  hr.2 (mem_interior_iff_mem_nhds.mpr
                    (Filter.mem_of_superset ((isOpen_lt (f := fun q : ℝ × X => q.1) (g := fun _ => a) continuous_fst continuous_const).mem_nhds hlt) fun _ (h : _ < a) => h.le))
                exact le_antisymm h1 (le_of_not_gt h2)
              exact this hfr
            cases q with | mk t y => dsimp only at hqa hy; subst hqa; exact (hG₁a y hy).symm
          · have hge : a ≤ q.1 := by
              have : closure {r : ℝ × X | a < r.1} ⊆ {r | a ≤ r.1} :=
                closure_minimal (fun _ (h : a < _) => h.le) (isClosed_le continuous_const continuous_fst)
              exact this (by simpa [not_le] using hcl)
            exact ⟨⟨hge, ht.2⟩, hy⟩
        · dsimp only [G]; split_ifs with h
          · exact hG₀p t ⟨ht.1, h⟩ y hy
          · dsimp only [G₁]; split_ifs
            · exact hsP t ⟨le_of_not_ge h, ht.2⟩ y hy
            · rw [C.proj_flip]; exact hsP t ⟨le_of_not_ge h, ht.2⟩ y hy
    obtain ⟨G, hG, hG0, hGp⟩ := hpiece N le_rfl
    rw [div_self hNpos.ne'] at hG hGp
    exact ⟨V, G, hVo, hy₀V, hG, hG0, hGp⟩
  classical
  choose V G hVo hyV hGc hG0 hGp using fun y : A => hloc y.1 y.2
  refine ⟨fun x => if hx : x ∈ A then G ⟨x, hx⟩ (1, x) else e₀, ?_, fun x hx => ?_⟩
  · intro x hx
    have huniq : ∀ y (hy : y ∈ A), y ∈ V ⟨x, hx⟩ → G ⟨y, hy⟩ (1, y) = G ⟨x, hx⟩ (1, y) := by
      intro y hy hyVx
      exact C.sections_eq_of_preconnected isPreconnected_Icc (f := fun t => H (t, y))
        (hGc ⟨y, hy⟩ |>.comp (Continuous.prodMk_left y).continuousOn
          (fun t ht => ⟨ht, hy, hyV ⟨y, hy⟩⟩))
        (hGc ⟨x, hx⟩ |>.comp (Continuous.prodMk_left y).continuousOn
          (fun t ht => ⟨ht, hy, hyVx⟩))
        (fun t ht => hGp ⟨y, hy⟩ t ht y ⟨hy, hyV ⟨y, hy⟩⟩)
        (fun t ht => hGp ⟨x, hx⟩ t ht y ⟨hy, hyVx⟩)
        (𝓆.mpr                zero_le_one)
        ((hG0 ⟨y, hy⟩ y ⟨hy, hyV ⟨y, hy⟩⟩).trans (hG0 ⟨x, hx⟩ y ⟨hy, hyVx⟩).symm)
        1 (𝓂.mpr                 zero_le_one)
    have hc1 : ContinuousOn (fun y => G ⟨x, hx⟩ (1, y)) (A ∩ V ⟨x, hx⟩) :=
      (hGc ⟨x, hx⟩).comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
        (fun _ hy => ⟨𝓂.mpr                 zero_le_one, hy⟩)
    have hc2 : ContinuousWithinAt (fun y => G ⟨x, hx⟩ (1, y)) A x :=
      (hc1 x ⟨hx, hyV ⟨x, hx⟩⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds ((hVo ⟨x, hx⟩).mem_nhds (hyV ⟨x, hx⟩))))
    refine hc2.congr_of_eventuallyEq ?_ (dif_pos hx)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hVo ⟨x, hx⟩).mem_nhds (hyV ⟨x, hx⟩))] with y hy hyVx
    simp only [hy, ↓reduceDIte, huniq y hy hyVx]
  · simp only [hx, ↓reduceDIte]
    exact (hGp ⟨x, hx⟩ 1 (𝓂.mpr                 zero_le_one) x ⟨hx, hyV ⟨x, hx⟩⟩).trans (hH1 x hx)

lemma not_hasNontrivialDoubleCover_of_union {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = 𝓒       )
    {a₀ b₀ : X} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    {HA HB : ℝ × X → X}
    (hHA : ContinuousOn HA (Set.Icc 0 1 ×ˢ A))
    (hHA0 : ∀ x ∈ A, HA (0, x) = a₀) (hHA1 : ∀ x ∈ A, HA (1, x) = x)
    (hHB : ContinuousOn HB (Set.Icc 0 1 ×ˢ B))
    (hHB0 : ∀ x ∈ B, HB (0, x) = b₀) (hHB1 : ∀ x ∈ B, HB (1, x) = x)
    (hne : (A ∩ B).Nonempty) (hconn : IsPreconnected (A ∩ B)) :
    ¬ HasNontrivialDoubleCover X := by
  rintro ⟨E, tE, C, hno⟩
  let _ : TopologicalSpace E := tE
  obtain ⟨sA, hsA, hpA⟩ := C.section_of_contractible ha₀ hHA hHA0 hHA1
  obtain ⟨sB, hsB, hpB⟩ := C.section_of_contractible hb₀ hHB hHB0 hHB1
  rcases hne with ⟨x₀, hx₀A, hx₀B⟩
  classical
  let sB' : X → E := if sA x₀ = sB x₀ then sB else C.flip ∘ sB
  have hsB' : ContinuousOn sB' B := by
    dsimp only [sB']; split_ifs
    · exact hsB
    · exact C.continuous_flip.comp_continuousOn hsB
  have hpB' : ∀ x ∈ B, C.proj (sB' x) = x := fun x hx => by
    dsimp only [sB']; split_ifs
    · exact hpB x hx
    · exact (C.proj_flip _).trans (hpB x hx)
  have hx₀eq : sA x₀ = sB' x₀ := by
    dsimp only [sB']; split_ifs with h
    · exact h
    · exact ((C.proj_eq_iff _ _).mp ((hpA x₀ hx₀A).trans (hpB x₀ hx₀B).symm)).resolve_left h
  have hag : ∀ x ∈ A ∩ B, sA x = sB' x :=
    C.sections_eq_of_preconnected hconn (f := id)
      (hsA.mono 𝓧                    ) (hsB'.mono Set.inter_subset_right)
      (fun x hx => hpA x hx.1) (fun x hx => hpB' x hx.2) ⟨hx₀A, hx₀B⟩ hx₀eq
  let s : X → E := fun x => if x ∈ A then sA x else sB' x
  have hs : Continuous s := by
    rw [← continuousOn_univ]
    refine ContinuousOn.if (s := 𝓒       ) (p := fun x => x ∈ A) ?_ (hsA.mono fun x ⟨_, hx⟩ => hA.closure_subset_iff.mpr (fun _ h => h) hx)
      (hsB'.mono fun x ⟨_, hx⟩ => ?_)
    · intro x ⟨_, hfr⟩
      have hxA : x ∈ A := hA.closure_eq ▸ hfr.1
      have hxB : x ∈ B := by
        have : x ∈ closure Aᶜ := by
          rw [closure_compl]; exact hfr.2
        have hsub : Aᶜ ⊆ B := fun y hy =>
          ((𝓅.mp           hcov y).mpr trivial).resolve_left hy
        exact hB.closure_eq ▸ closure_mono hsub (by
          rw [closure_compl]; exact hfr.2)
      exact hag x ⟨hxA, hxB⟩
    · have hsub : Aᶜ ⊆ B := fun y hy =>
        ((𝓅.mp           hcov y).mpr trivial).resolve_left hy
      exact hB.closure_eq ▸ closure_mono hsub hx
  exact hno ⟨s, hs, fun x => by
    dsimp only [s]; split_ifs with hx
    · exact hpA x hx
    · exact hpB' x (((𝓅.mp           hcov x).mpr trivial).resolve_left hx)⟩

/-! ### Essential maps to the circle `AddCircle (1 : ℝ)` -/

def HasEssentialCircleMap (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : X → AddCircle (1 : ℝ), Continuous f ∧
    ¬ ∃ g : X → ℝ, Continuous g ∧ ∀ x, (g x : AddCircle (1 : ℝ)) = f x

lemma HasEssentialCircleMap.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (hX : HasEssentialCircleMap X) :
    HasEssentialCircleMap Y := by
  rcases hX with ⟨f, hf, hno⟩
  refine ⟨f ∘ h.symm, hf.comp h.symm.continuous, ?_⟩
  rintro ⟨g, hg, hgf⟩
  exact hno ⟨g ∘ h, hg.comp h.continuous, fun x => by simpa using hgf (h x)⟩

lemma coe_addCircle_one_eq_zero_iff (t : ℝ) :
    (t : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, t = k := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

lemma real_const_of_coe_zero_of_preconnected {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) {u : Y → ℝ} (hu : ContinuousOn u S)
    (hz : ∀ y ∈ S, (u y : AddCircle (1 : ℝ)) = 0) {y₀ y₁ : Y} (h0 : y₀ ∈ S) (h1 : y₁ ∈ S) :
    u y₀ = u y₁ := by
  let W₁ : Set Y := Metric.ball (u y₀) (1 / 2) |> (u ⁻¹' ·)
  have hdiff : ∀ y ∈ S, u y = u y₀ ∨ 1 ≤ |u y - u y₀| := by
    intro y hy
    obtain ⟨k, hk⟩ := (coe_addCircle_one_eq_zero_iff _).mp (hz y hy)
    obtain ⟨k₀, hk₀⟩ := (coe_addCircle_one_eq_zero_iff _).mp (hz y₀ h0)
    by_cases he : k = k₀
    · left; rw [hk, hk₀, he]
    · right
      have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.mpr he)
      have hcast : (1 : ℝ) ≤ |(k : ℝ) - k₀| := by exact_mod_cast this
      rwa [← hk, ← hk₀] at hcast
  obtain ⟨U₁, hU₁, hSU₁⟩ : ∃ U₁, IsOpen U₁ ∧ S ∩ U₁ = S ∩ u ⁻¹' Metric.ball (u y₀) (1 / 2) := by
    obtain ⟨U₁, hU₁, h⟩ := continuousOn_iff'.mp hu _ Metric.isOpen_ball
    exact ⟨U₁, hU₁, by rw [𝓎              S U₁, ← h, 𝓎             ]⟩
  obtain ⟨U₂, hU₂, hSU₂⟩ :
      ∃ U₂, IsOpen U₂ ∧ S ∩ U₂ = S ∩ u ⁻¹' {r : ℝ | 1 / 2 < |r - u y₀|} := by
    have ho : IsOpen {r : ℝ | (1 / 2 : ℝ) < |r - u y₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    obtain ⟨U₂, hU₂, h⟩ := continuousOn_iff'.mp hu _ ho
    exact ⟨U₂, hU₂, by rw [𝓎              S U₂, ← h, 𝓎             ]⟩
  have hcov : S ⊆ U₁ ∪ U₂ := fun y hy => by
    rcases hdiff y hy with he | hge
    · left
      have : y ∈ S ∩ u ⁻¹' Metric.ball (u y₀) (1 / 2) :=
        ⟨hy, by simp [Metric.mem_ball, he]⟩
      exact (hSU₁.symm ▸ this).2
    · right
      have : y ∈ S ∩ u ⁻¹' {r : ℝ | 1 / 2 < |r - u y₀|} := ⟨hy, by dsimp; linarith⟩
      exact (hSU₂.symm ▸ this).2
  by_contra hne
  have h1ge : 1 ≤ |u y₁ - u y₀| := (hdiff y₁ h1).resolve_left (Ne.symm hne)
  have hy₀U₁ : y₀ ∈ S ∩ U₁ := hSU₁.symm ▸ ⟨h0, by simp⟩
  have hy₁U₂ : y₁ ∈ S ∩ U₂ := by rw [hSU₂]; exact ⟨h1, by dsimp; linarith⟩
  obtain ⟨z, hzS, hz₁, hz₂⟩ := hS U₁ U₂ hU₁ hU₂ hcov ⟨y₀, hy₀U₁⟩ ⟨y₁, hy₁U₂⟩
  have a1 : |u z - u y₀| < 1 / 2 := by
    have : z ∈ S ∩ u ⁻¹' Metric.ball (u y₀) (1 / 2) := hSU₁ ▸ ⟨hzS, hz₁⟩
    simpa [Metric.mem_ball, 𝓍           ] using this.2
  have a2 : 1 / 2 < |u z - u y₀| := by have hz : z ∈ S ∩ U₂ := ⟨hzS, hz₂⟩; rw [hSU₂] at hz; exact hz.2
  linarith

lemma addCircle_small_section :
    ∃ (U : Set (AddCircle (1 : ℝ))) (σ : AddCircle (1 : ℝ) → ℝ),
      IsOpen U ∧ (0 : AddCircle (1 : ℝ)) ∈ U ∧ ContinuousOn σ U ∧ σ 0 = 0 ∧
      ∀ z ∈ U, (σ z : AddCircle (1 : ℝ)) = z := by
  let I : Set ℝ := Set.Ioo (-1 / 3 : ℝ) (1 / 3)
  let π : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hπo : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hπc : Continuous π := continuous_quotient_mk'
  have hinj : 𝓸         π I := by
    intro a ha b hb hab
    have h0 : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, show ((a : ℝ) : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) from hab, sub_self]
    obtain ⟨k, hk⟩ := (coe_addCircle_one_eq_zero_iff _).mp h0
    have hlt : |(k : ℝ)| < 1 := by
      rw [← hk, abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := abs_lt.mp hlt
      have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    linarith [show (k : ℝ) = 0 by simp [hk0]]
  let U : Set (AddCircle (1 : ℝ)) := π '' I
  have hUo : IsOpen U := hπo _ isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have h0U : (0 : AddCircle (1 : ℝ)) ∈ U := ⟨0, h0I, rfl⟩
  classical
  let σ : AddCircle (1 : ℝ) → ℝ := fun z =>
    if hz : z ∈ U then Classical.choose hz else 0
  have hσspec : ∀ z (hz : z ∈ U), σ z ∈ I ∧ π (σ z) = z := by
    intro z hz; simp only [σ, hz, ↓reduceDIte]; exact Classical.choose_spec hz
  have hσeq : ∀ t ∈ I, σ (π t) = t := fun t ht =>
    hinj (hσspec (π t) ⟨t, ht, rfl⟩).1 ht (hσspec (π t) ⟨t, ht, rfl⟩).2
  refine ⟨U, σ, hUo, h0U, ?_, hσeq 0 h0I, fun z hz => (hσspec z hz).2⟩
  intro z hz W hW
  rw [Filter.mem_map, mem_nhdsWithin]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo (σ z) (hσspec z hz).1
  obtain ⟨O, hOW, hOo, hzO⟩ := mem_nhds_iff.mp hW
  obtain ⟨δ, hδ, hOball⟩ := Metric.isOpen_iff.mp hOo (σ z) hzO
  have hWball : Metric.ball (σ z) δ ⊆ W := hOball.trans hOW
  let r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  refine ⟨π '' Metric.ball (σ z) r, hπo _ Metric.isOpen_ball,
    ⟨σ z, Metric.mem_ball_self hr, (hσspec z hz).2⟩, ?_⟩
  rintro w ⟨⟨t, ht, rfl⟩, _⟩
  change σ (π t) ∈ W
  rw [hσeq t (hball (Metric.ball_subset_ball (min_le_left _ _) ht))]
  exact hWball (Metric.ball_subset_ball (min_le_right _ _) ht)

lemma lift_addCircle_of_contractible {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAc : IsCompact A) {a₀ : X} (ha₀ : a₀ ∈ A)
    {H : ℝ × X → X} (hH : ContinuousOn H (Set.Icc 0 1 ×ˢ A))
    (hH0 : ∀ x ∈ A, H (0, x) = a₀) (hH1 : ∀ x ∈ A, H (1, x) = x)
    {f : X → AddCircle (1 : ℝ)} (hf : ContinuousOn f A)
    (hHA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, H (t, x) ∈ A) :
    ∃ g : X → ℝ, ContinuousOn g A ∧ ∀ x ∈ A, (g x : AddCircle (1 : ℝ)) = f x := by
  obtain ⟨U, σ, hUo, h0U, hσc, _, hσp⟩ := addCircle_small_section
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (f a₀)
  let F : ℝ × X → AddCircle (1 : ℝ) := f ∘ H
  have hFc : ContinuousOn F (Set.Icc 0 1 ×ˢ A) :=
    hf.comp hH (fun q hq => hHA q.1 hq.1 q.2 hq.2)
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ A) := isCompact_Icc.prod hAc
  -- Uniform step in t via compactness of [0,1] × A
  have hstep : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ A, ∃ δ > (0 : ℝ), ∃ Vx : Set X,
      IsOpen Vx ∧ q.2 ∈ Vx ∧
      ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - q.1| < δ → |t₂ - q.1| < δ → ∀ x ∈ A ∩ Vx, F (t₂, x) - F (t₁, x) ∈ U := by
    rintro ⟨t, x⟩ hq
    have hsub : ContinuousAt (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => p.1 - p.2)
        (F (t, x), F (t, x)) := continuous_sub.continuousAt
    have hmem : (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => p.1 - p.2) ⁻¹' U ∈
        nhds (F (t, x), F (t, x)) := hsub (hUo.mem_nhds (by simp [h0U]))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨O₁, hO₁, O₂, hO₂, hOsub⟩ := hmem
    obtain ⟨W, hW, hqW, hWsub⟩ :=
      continuousWithinAt_open (hFc (t, x) hq) (Filter.inter_mem hO₁ hO₂)
    rw [isOpen_prod_iff] at hW
    obtain ⟨Wt, Wx, hWt, hWx, htWt, hxWx, hprod⟩ := hW t x hqW
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWt t htWt
    refine ⟨δ, hδ, Wx, hWx, hxWx, fun t₁ ht₁ t₂ ht₂ hd₁ hd₂ y ⟨hyA, hyV⟩ => ?_⟩
    have m1 := hWsub ⟨hprod (𝓜               (hball (by simpa [𝓍           ] using hd₁)) hyV), ht₁, hyA⟩
    have m2 := hWsub ⟨hprod (𝓜               (hball (by simpa [𝓍           ] using hd₂)) hyV), ht₂, hyA⟩
    exact hOsub (𝓜               m2.1 m1.2)
  choose δ hδ Vx hVx hxVx hdiff using hstep
  obtain ⟨pts, hpts⟩ := hK.elim_finite_subcover
    (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ A) => Metric.ball q.1.1 (δ q.1 q.2 / 2) ×ˢ Vx q.1 q.2)
    (fun q => Metric.isOpen_ball.prod (hVx q.1 q.2))
    (fun q hq => 𝒳.mpr             
      ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hδ q hq)), hxVx q hq⟩)
  have hne : pts.Nonempty := by
    have h0 := hpts (show ((0 : ℝ), a₀) ∈ Set.Icc 0 1 ×ˢ A from ⟨𝓆.mpr                zero_le_one, ha₀⟩)
    rw [Set.mem_iUnion₂] at h0; rcases h0 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
  let ε : ℝ := pts.inf' hne (fun p => δ p.1 p.2 / 2)
  have hε : 0 < ε := (𝓫                  hne).mpr fun p _ => half_pos (hδ p.1 p.2)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
  have hNstep : (1 : ℝ) / N < ε := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hN
    linarith [mul_comm (N : ℝ) ε]
  have hinc : ∀ k < N, ∀ x ∈ A,
      F (((k + 1 : ℕ) : ℝ) / N, x) - F ((k : ℝ) / N, x) ∈ U := by
    intro k hk x hx
    let a : ℝ := (k : ℝ) / N
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have haI : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (𝓇               k) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk.le)⟩
    have hbI : b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (𝓇               _) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
    have hm := hpts (show (a, x) ∈ Set.Icc 0 1 ×ˢ A from ⟨haI, hx⟩)
    rw [Set.mem_iUnion₂] at hm
    obtain ⟨p, hp, hap, hxp⟩ := hm
    have h1 : |a - p.1.1| < δ p.1 p.2 / 2 := by simpa [𝓍           ] using hap
    have hba : b - a = 1 / N := by dsimp only [a, b]; push_cast; ring
    have h2 : |b - a| < δ p.1 p.2 / 2 := by
      rw [hba, abs_of_pos (one_div_pos.mpr hNpos)]
      exact lt_of_lt_of_le hNstep (𝓈              _ hp)
    exact hdiff p.1 p.2 a haI b hbI (by linarith [hδ p.1 p.2])
      (by have h3 := abs_add_le (b - a) (a - p.1.1); rw [show b - a + (a - p.1.1) = b - p.1.1 by ring] at h3; linarith) x ⟨hx, hxp⟩
  let g : X → ℝ := fun x =>
    t₀ + ∑ k ∈ 𝓢            N, σ (F (((k + 1 : ℕ) : ℝ) / N, x) - F ((k : ℝ) / N, x))
  refine ⟨g, continuousOn_const.add (continuousOn_finsetSum _ fun k hk => ?_), fun x hx => ?_⟩
  · have hkN : k < N := 𝓵.mp                hk
    have hc1 : ContinuousOn (fun x => F (((k + 1 : ℕ) : ℝ) / N, x)) A :=
      hFc.comp (Continuous.prodMk_right _).continuousOn fun _ hx =>
        ⟨⟨div_nonneg (𝓇               _) hNpos.le,
          (div_le_one hNpos).mpr (by exact_mod_cast hkN)⟩, hx⟩
    have hc0 : ContinuousOn (fun x => F ((k : ℝ) / N, x)) A :=
      hFc.comp (Continuous.prodMk_right _).continuousOn fun _ hx =>
        ⟨⟨div_nonneg (𝓇               _) hNpos.le,
          (div_le_one hNpos).mpr (by exact_mod_cast hkN.le)⟩, hx⟩
    exact hσc.comp (hc1.sub hc0) (fun x hx => hinc k hkN x hx)
  · simp only [g, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum]
    have hsum : ∑ k ∈ 𝓢            N,
        (σ (F (((k + 1 : ℕ) : ℝ) / N, x) - F ((k : ℝ) / N, x)) : AddCircle (1 : ℝ)) =
        F (((N : ℕ) : ℝ) / N, x) - F (((0 : ℕ) : ℝ) / N, x) := by
      have : ∀ k ∈ 𝓢            N,
          (σ (F (((k + 1 : ℕ) : ℝ) / N, x) - F ((k : ℝ) / N, x)) : AddCircle (1 : ℝ)) =
          F (((k + 1 : ℕ) : ℝ) / N, x) - F ((k : ℝ) / N, x) :=
        fun k hk => hσp _ (hinc k (𝓵.mp                hk) x hx)
      rw [𝒾                rfl this]
      exact 𝔉                    (fun k : ℕ => F ((k : ℝ) / N, x)) N
    rw [hsum, div_self hNpos.ne', 𝓿            , zero_div]
    have h0 : F (0, x) = (t₀ : AddCircle (1 : ℝ)) := by
      show f (H (0, x)) = _; rw [hH0 x hx]; exact ht₀.symm
    have h1 : F (1, x) = f x := by show f (H (1, x)) = _; rw [hH1 x hx]
    rw [h0, h1]; abel

/-! ### Section 2: Geometric realization and the `FromStackedSphere` dichotomy -/

lemma coord_continuous (K : Facets) (v : ℕ) :
    Continuous (fun p : Realization K => p.1 v) :=
  (continuous_apply v).comp continuous_subtype_val

lemma coord_nonneg {K : Facets} (p : Realization K) (v : ℕ) : 0 ≤ p.1 v := by
  rcases p.2 with ⟨_, _, h, _, _⟩; exact h v

lemma coord_eq_zero_of_not_mem_vertices {K : Facets} (p : Realization K) {v : ℕ}
    (hv : v ∉ vertices K) : p.1 v = 0 := by
  rcases p.2 with ⟨F, hF, _, h0, _⟩
  exact h0 v fun hvF => hv (𝒩.mpr                  ⟨F, hF, hvF⟩)

noncomputable def vertexPt (K : Facets) (v : ℕ) {F : Finset ℕ} (hF : F ∈ K) (hv : v ∈ F) :
    Realization K :=
  ⟨fun w => if w = v then 1 else 0, F, hF,
    fun w => by dsimp only; split_ifs <;> norm_num,
    fun w hw => if_neg (fun (h : w = v) => hw (h ▸ hv)),
    by simp [hv]⟩

def simplexSet (K : Facets) (F : Finset ℕ) : Set (Realization K) :=
  {p | ∀ v ∉ F, p.1 v = 0}

lemma isClosed_simplexSet (K : Facets) (F : Finset ℕ) : IsClosed (simplexSet K F) := by
  have : simplexSet K F = ⋂ v ∈ {w : ℕ | w ∉ F}, {p : Realization K | p.1 v = 0} := by
    ext p; simp [simplexSet]
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_eq (coord_continuous K v) continuous_const

lemma sum_on_simplexSet {K : Facets} {F : Finset ℕ} {p : Realization K}
    (hp : p ∈ simplexSet K F) : ∑ v ∈ F, p.1 v = 1 := by
  rcases p.2 with ⟨G, _, _, hG0, hGsum⟩
  have h1 : ∑ v ∈ F, p.1 v = ∑ v ∈ F ∪ G, p.1 v :=
    𝓭                 𝔍                        fun v _ hv => hp v hv
  have h2 : ∑ v ∈ G, p.1 v = ∑ v ∈ F ∪ G, p.1 v :=
    𝓭                 𝔊                         fun v _ hv => hG0 v hv
  linarith

noncomputable def segPt {K : Facets} {F : Finset ℕ} (hF : F ∈ K)
    (p q : Realization K) (hp : p ∈ simplexSet K F) (hq : q ∈ simplexSet K F)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Realization K :=
  ⟨fun v => (1 - t) * p.1 v + t * q.1 v, F, hF,
    fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (coord_nonneg p v))
      (mul_nonneg ht.1 (coord_nonneg q v)),
    fun v hv => by simp [hp v hv, hq v hv],
    by
      simp_rw [𝒿                     , ← 𝓑             , sum_on_simplexSet hp,
        sum_on_simplexSet hq]; ring⟩

noncomputable def simplexContract (K : Facets) {F : Finset ℕ} (hF : F ∈ K)
    {v₀ : ℕ} (hv₀ : v₀ ∈ F) (q : ℝ × Realization K) : Realization K :=
  if hq : q.2 ∈ simplexSet K F then
    let t := max 0 (min 1 q.1)
    ⟨fun w => (1 - t) * (if w = v₀ then 1 else 0) + t * q.2.1 w,
      F, hF, fun w =>
        add_nonneg (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
            (by split_ifs <;> norm_num))
          (mul_nonneg (le_max_left _ _) (coord_nonneg q.2 w)),
      fun w hw => by simp [hq w hw, show w ≠ v₀ from fun h => hw (h ▸ hv₀)],
      by
        simp_rw [𝒿                     , ← 𝓑             , sum_on_simplexSet hq]
        have : ∑ w ∈ F, (if w = v₀ then (1 : ℝ) else 0) = 1 := by simp [hv₀]
        rw [this]; ring⟩
  else vertexPt K v₀ hF hv₀

lemma continuousOn_simplexContract (K : Facets) {F : Finset ℕ} (hF : F ∈ K)
    {v₀ : ℕ} (hv₀ : v₀ ∈ F) :
    ContinuousOn (simplexContract K hF hv₀) (Set.Icc 0 1 ×ˢ simplexSet K F) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
  have heq : (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ simplexSet K F) =>
      (simplexContract K hF hv₀ q.1).1 w) =
      fun q => (1 - q.1.1) * (if w = v₀ then 1 else 0) + q.1.1 * q.1.2.1 w := by
    ext ⟨⟨t, p⟩, ht, hp⟩
    have htm : max (0 : ℝ) (min 1 t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    unfold simplexContract; dsimp only; rw [dif_pos hp]; dsimp only; rw [htm]
  have ht : Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ simplexSet K F) => q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hp : Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ simplexSet K F) => q.1.2.1 w) :=
    (coord_continuous K w).comp (continuous_snd.comp continuous_subtype_val)
  exact (((continuous_const.sub ht).mul continuous_const).add (ht.mul hp)).congr fun q => (congrFun heq q).symm

lemma isCompact_simplexSet (K : Facets) {F : Finset ℕ} (hF : F ∈ K) :
    IsCompact (simplexSet K F) := by
  let S : Set (F → ℝ) := {x | (∀ i : F, 0 ≤ x i) ∧ ∑ i : F, x i = 1}
  have hSsub : S ⊆ Set.pi 𝓒        (fun _ : F => Set.Icc (0 : ℝ) 1) := by
    rintro x ⟨h0, h1⟩ i -
    refine ⟨h0 i, ?_⟩
    have : x i ≤ ∑ j : F, x j := 𝔎                    (fun j _ => h0 j) (𝔒               i)
    linarith
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {x : F → ℝ | ∀ i, 0 ≤ x i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i : F => isClosed_le (f := fun _ : F → ℝ => (0 : ℝ)) continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq (continuous_finsetSum 𝔇           fun i _ => continuous_apply i) continuous_const)
  have hScomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hSclosed hSsub
  classical
  let φ : S → Realization K := fun x =>
    ⟨fun v => if hv : v ∈ F then x.1 ⟨v, hv⟩ else 0, F, hF,
      fun v => by dsimp only; split_ifs with hv; exacts [x.2.1 ⟨v, hv⟩, le_rfl],
      fun v hv => dif_neg hv,
      by
        have : ∑ v ∈ F, (if hv : v ∈ F then x.1 ⟨v, hv⟩ else 0) = ∑ i : F, x.1 i :=
          𝓰                 F (fun v => if hv : v ∈ F then x.1 ⟨v, hv⟩ else 0) ▸
            𝒾                rfl fun i _ => dif_pos i.2
        rw [this, x.2.2]⟩
  have hφc : Continuous φ := Continuous.subtype_mk (continuous_pi fun v => by
    by_cases hv : v ∈ F
    · exact ((continuous_apply (⟨v, hv⟩ : F)).comp continuous_subtype_val).congr fun x => by change x.1 ⟨v, hv⟩ = dite (v ∈ F) _ _; rw [dif_pos hv]
    · exact continuous_const.congr fun x => by exact (dif_neg hv).symm) _
  have himg : Set.range φ = simplexSet K F := by
    ext p; constructor
    · rintro ⟨x, rfl⟩ v hv; exact dif_neg hv
    · intro hp
      refine ⟨⟨fun i => p.1 i.1, fun i => coord_nonneg p i.1, ?_⟩, ?_⟩
      · have := sum_on_simplexSet hp
        rwa [← 𝓰                 F (fun v => p.1 v)] at this
      · ext v; dsimp only [φ]; split_ifs with hv
        · rfl
        · exact (hp v hv).symm
  rw [← himg]
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  exact isCompact_range hφc

lemma isCompact_univ_realization (K : Facets) : IsCompact (𝓒        : Set (Realization K)) := by
  have : (𝓒        : Set (Realization K)) = ⋃ F ∈ K, simplexSet K F := by
    ext p; simp only [𝔀           , 𝒳             , true_iff]
    rcases p.2 with ⟨F, hF, _, h0, _⟩
    exact ⟨F, hF, h0⟩
  rw [this]
  exact K.isCompact_biUnion fun F hF => isCompact_simplexSet K hF

/-! ### Subdivision preserves `Realization` up to homeomorphism -/

noncomputable def subdivideHomeomorph {K : Facets} {face : Finset ℕ} {v : ℕ} {m : ℕ}
    (hFace : face ∈ K) (hFresh : v ∉ vertices K) (hm : 0 < m)
    (hpure : ∀ G ∈ K, G.card = m) :
    Realization K ≃ₜ Realization (subdivideFacet K face v) := by
  have hfc : face.card = m := hpure face hFace
  have hne : face.Nonempty := 𝒬.mp               (hfc ▸ hm)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_not : ∀ x ∈ face, x ≠ v := fun x hx h =>
    hFresh (𝒩.mpr                  ⟨face, hFace, h ▸ hx⟩)
  let μ : Realization K → ℝ := fun p => face.inf' hne (fun x => p.1 x)
  have hμ_cont : Continuous μ := by
    -- Finset.inf' on nonempty finset is continuous
    revert hne; refine 𝔔                   face (fun h => (𝔏                         h).elim) ?_
    intro a s _ ih _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using coord_continuous K a
    · simp_rw [𝔓                  hs]
      exact (coord_continuous K a).min (ih hs)
  classical
  let toFun : Realization K → Realization (subdivideFacet K face v) := fun p =>
    ⟨fun w => if w = v then (m : ℝ) * μ p else if w ∈ face then p.1 w - μ p else p.1 w, by
      rcases p.2 with ⟨G, hG, hp0, hG0, hGsum⟩
      by_cases hGf : G = face
      · rw [hGf] at hG hG0 hGsum
        obtain ⟨x₀, hx₀, hx₀eq⟩ := 𝔙                         hne (fun x => p.1 x)
        refine ⟨insert v (face.erase x₀),
          𝓀                      _ (𝒢.mpr                ⟨x₀, hx₀, rfl⟩),
          fun w => ?_, fun w hw => ?_, ?_⟩
        · dsimp only; split_ifs with h1 h2
          · exact mul_nonneg (𝓇               m) (𝓛              hne _ fun x _ => hp0 x)
          · exact sub_nonneg.mpr (𝓈              (fun x => p.1 x) h2)
          · exact hp0 w
        · dsimp only; simp only [𝒪                , 𝒞               , not_or, not_and] at hw
          rw [if_neg hw.1]
          by_cases hwf : w ∈ face
          · have hwx : w = x₀ := by_contra fun hne' => hw.2 hne' hwf
            rw [if_pos hwf, hwx, ← hx₀eq, sub_self]
          · rw [if_neg hwf]; exact hG0 w hwf
        · have hv_ne : v ∉ face.erase x₀ := fun h => hv_not v (𝒜                       h) rfl
          rw [𝓯                 hv_ne, if_pos rfl]
          have hse : ∑ w ∈ face.erase x₀,
              (if w = v then (m : ℝ) * μ p else if w ∈ face then p.1 w - μ p else p.1 w) =
              ∑ w ∈ face.erase x₀, (p.1 w - μ p) :=
            𝒾                rfl fun w hw => by
              have hwf := 𝒜                       hw
              rw [if_neg (hv_not w hwf), if_pos hwf]
          rw [hse]
          have htot : ∑ w ∈ face, (p.1 w - μ p) = 1 - (m : ℝ) * μ p := by
            rw [𝔈                     , hGsum, 𝓴               , hfc, nsmul_eq_mul]
          rw [← 𝓥                    _ _ hx₀] at htot
          have h0' : p.1 x₀ - μ p = 0 := by simp [μ, hx₀eq]
          linarith
      · have hex : ∃ x ∈ face, x ∉ G := by
          by_contra hall; push Not at hall
          exact hGf (𝒷                              hall (by rw [hfc, hpure G hG])).symm
        obtain ⟨x, hxf, hxG⟩ := hex
        have hμ0 : μ p = 0 := le_antisymm
          (hG0 x hxG ▸ 𝓈              (fun y => p.1 y) hxf)
          (𝓛              hne _ fun y _ => hp0 y)
        have hsame : ∀ w, (if w = v then (m : ℝ) * μ p
            else if w ∈ face then p.1 w - μ p else p.1 w) = p.1 w := fun w => by
          simp only [hμ0, mul_zero, sub_zero]
          split_ifs with h1
          · subst h1; exact (coord_eq_zero_of_not_mem_vertices p hFresh).symm
          · rfl
          · rfl
        simp_rw [hsame]
        exact ⟨G, 𝓊                     _ (𝒞.mpr                ⟨hGf, hG⟩), hp0, hG0, hGsum⟩⟩
  let invFun : Realization (subdivideFacet K face v) → Realization K := fun q =>
    ⟨fun w => if w = v then 0 else if w ∈ face then q.1 w + q.1 v / m else q.1 w, by
      rcases q.2 with ⟨H, hH, hq0, hH0, hHsum⟩
      rcases 𝒴.mp                hH with hHe | hHi
      · have hHK := 𝒜                       hHe
        have hqv : q.1 v = 0 := hH0 v fun hvH =>
          hFresh (𝒩.mpr                  ⟨H, hHK, hvH⟩)
        have hsame : ∀ w, (if w = v then (0 : ℝ)
            else if w ∈ face then q.1 w + q.1 v / m else q.1 w) = q.1 w := fun w => by
          simp only [hqv, zero_div, add_zero]
          split_ifs with h1
          · subst h1; exact hqv.symm
          · rfl
          · rfl
        simp_rw [hsame]; exact ⟨H, hHK, hq0, hH0, hHsum⟩
      · obtain ⟨x₀, hx₀, rfl⟩ := 𝒢.mp                hHi
        refine ⟨face, hFace, fun w => ?_, fun w hw => ?_, ?_⟩
        · dsimp only; split_ifs
          · exact le_rfl
          · exact add_nonneg (hq0 w) (div_nonneg (hq0 v) hmR.le)
          · exact hq0 w
        · dsimp only; split_ifs with h1
          · rfl
          · exact hH0 w (by simp [h1, hw])
        · have hs : ∑ w ∈ face,
              (if w = v then (0 : ℝ) else if w ∈ face then q.1 w + q.1 v / m else q.1 w) =
              (∑ w ∈ face, q.1 w) + q.1 v := by
            have hc : ∀ w ∈ face,
                (if w = v then (0 : ℝ) else if w ∈ face then q.1 w + q.1 v / m else q.1 w) =
                q.1 w + q.1 v / m := fun w hw => by rw [if_neg (hv_not w hw), if_pos hw]
            rw [𝒾                rfl hc, 𝒿                     , 𝓴               , hfc,
              nsmul_eq_mul, mul_div_cancel₀ _ hmR.ne']
          have hqx₀ : q.1 x₀ = 0 := hH0 x₀ (by simp [hv_not x₀ hx₀])
          have hv_ne : v ∉ face.erase x₀ := fun h => hv_not v (𝒜                       h) rfl
          rw [𝓯                 hv_ne] at hHsum
          rw [hs, ← 𝓥                    _ _ hx₀, hqx₀]; linarith⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun p => by
        ext w; dsimp only [toFun, invFun]
        by_cases hwv : w = v
        · subst hwv; simp [coord_eq_zero_of_not_mem_vertices p hFresh]
        · rw [if_neg hwv, if_pos rfl]
          by_cases hwf : w ∈ face
          · simp [hwv, hwf, mul_div_cancel_left₀ _ hmR.ne']
          · simp [hwv, hwf]
      right_inv := fun q => by
        have hμinv : μ (invFun q) = q.1 v / m := by
          rcases q.2 with ⟨H, hH, hq0, hH0, _⟩
          have hle : q.1 v / m ≤ μ (invFun q) := 𝓛              hne _ fun x hx => by
            dsimp only [invFun]; rw [if_neg (hv_not x hx), if_pos hx]; linarith [hq0 x]
          rcases 𝒴.mp                hH with hHe | hHi
          · have hHK := 𝒜                       hHe
            have hqv : q.1 v = 0 := hH0 v fun hvH =>
              hFresh (𝒩.mpr                  ⟨H, hHK, hvH⟩)
            have hex : ∃ x ∈ face, x ∉ H := by
              by_contra hall; push Not at hall
              exact (𝒞.mp                hHe).1
                (𝒷                              hall (by rw [hfc, hpure H hHK])).symm
            obtain ⟨x, hxf, hxH⟩ := hex
            have hge : μ (invFun q) ≤ q.1 v / m :=
              (𝓈              (fun y => (invFun q).1 y) hxf).trans (by
                dsimp only [invFun]; rw [if_neg (hv_not x hxf), if_pos hxf, hH0 x hxH, zero_add])
            exact le_antisymm hge hle
          · obtain ⟨x₀, hx₀, rfl⟩ := 𝒢.mp                hHi
            have hqx₀ : q.1 x₀ = 0 := hH0 x₀ (by simp [hv_not x₀ hx₀])
            have hge : μ (invFun q) ≤ q.1 v / m :=
              (𝓈              (fun y => (invFun q).1 y) hx₀).trans (by
                dsimp only [invFun]; rw [if_neg (hv_not x₀ hx₀), if_pos hx₀, hqx₀, zero_add])
            exact le_antisymm hge hle
        ext w; dsimp only [toFun]; rw [hμinv]; dsimp only [invFun]
        by_cases hwv : w = v
        · subst hwv; simp [mul_div_cancel₀ _ hmR.ne']
        · by_cases hwf : w ∈ face
          · simp [hwv, hwf]
          · simp [hwv, hwf]
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun w => by
        by_cases hwv : w = v
        · exact ((continuous_const (y := (m : ℝ))).mul hμ_cont).congr fun p => (if_pos hwv).symm
        · by_cases hwf : w ∈ face
          · exact ((coord_continuous K w).sub hμ_cont).congr fun p => by change p.1 w - μ p = _; rw [if_neg hwv, if_pos hwf]
          · exact (coord_continuous K w).congr fun p => by rw [if_neg hwv, if_neg hwf]) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun w => by
        by_cases hwv : w = v
        · exact (continuous_const (y := (0 : ℝ))).congr fun q => (if_pos hwv).symm
        · by_cases hwf : w ∈ face
          · exact ((coord_continuous _ w).add ((coord_continuous _ v).div_const (m : ℝ))).congr fun q => by change q.1 w + q.1 v / m = _; rw [if_neg hwv, if_pos hwf]
          · exact (coord_continuous _ w).congr fun q => by rw [if_neg hwv, if_neg hwf]) _ }

lemma stackedSphere_pure {d : ℕ} {K : Facets} (hK : StackedSphere d K) :
    ∀ F ∈ K, F.card = d + 1 := by
  induction hK with
  | boundary s hs =>
    intro F hF
    obtain ⟨v, hv, rfl⟩ := 𝒢.mp                hF
    rw [𝒥                        hv, hs]; omega
  | stack K face v _ hFace hFresh ih =>
    intro F hF
    rcases 𝒴.mp                hF with hFe | hFi
    · exact ih F (𝒜                       hFe)
    · obtain ⟨x, hx, rfl⟩ := 𝒢.mp                hFi
      have hv : v ∉ face.erase x := fun h =>
        hFresh (𝒩.mpr                  ⟨face, hFace, 𝒜                       h⟩)
      have hfc := ih face hFace
      rw [𝒦                            hv, 𝒥                        hx]; omega

lemma not_hasNontrivialDoubleCover_simplexBoundary {s : Finset ℕ} (hs : 4 ≤ s.card) :
    ¬ HasNontrivialDoubleCover (Realization (simplexBoundary s)) := by
  let K := simplexBoundary s
  obtain ⟨v₀, hv₀⟩ : s.Nonempty := 𝒬.mp               (by omega)
  let F₀ := s.erase v₀
  have hF₀K : F₀ ∈ K := 𝒢.mpr                ⟨v₀, hv₀, rfl⟩
  have hF₀c : 3 ≤ F₀.card := by rw [𝒥                        hv₀]; omega
  obtain ⟨u₀, hu₀⟩ : F₀.Nonempty := 𝒬.mp               (by omega)
  let A : Set (Realization K) := simplexSet K F₀
  let B : Set (Realization K) := ⋃ x ∈ F₀, simplexSet K (s.erase x)
  have hAc : IsClosed A := isClosed_simplexSet K F₀
  have hBc : IsClosed B := F₀.finite_toSet.isClosed_biUnion fun x _ => isClosed_simplexSet K (s.erase x)
  have hcov : A ∪ B = 𝓒        := by
    ext p; simp only [Set.mem_union, 𝔀           , iff_true]
    rcases p.2 with ⟨G, hG, _, hG0, _⟩
    obtain ⟨w, hw, rfl⟩ := 𝒢.mp                hG
    by_cases hwv : w = v₀
    · left; subst hwv; exact hG0
    · right; exact Set.mem_iUnion₂.mpr ⟨w, 𝒞.mpr                ⟨hwv, hw⟩, hG0⟩
  have hv₀_mem : ∀ x ∈ F₀, v₀ ∈ s.erase x := fun x hx =>
    𝒞.mpr                ⟨(𝒞.mp                hx).1.symm, hv₀⟩
  let b₀ : Realization K := vertexPt K v₀ (𝒢.mpr                ⟨u₀, 𝒜                       hu₀, rfl⟩)
    (hv₀_mem u₀ hu₀)
  have hb₀ : b₀ ∈ B := Set.mem_iUnion₂.mpr ⟨u₀, hu₀, fun w hw => by
    dsimp only [b₀, vertexPt]; exact if_neg fun (h : w = v₀) => hw (h ▸ hv₀_mem u₀ hu₀)⟩
  let HB : ℝ × Realization K → Realization K := fun q =>
    if hq : q.2 ∈ B then
      let t := max 0 (min 1 q.1)
      ⟨fun w => (1 - t) * (if w = v₀ then 1 else 0) + t * q.2.1 w, by
        obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hq
        refine ⟨s.erase x, 𝒢.mpr                ⟨x, 𝒜                       hx, rfl⟩,
          fun w => add_nonneg
            (mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
              (by split_ifs <;> norm_num))
            (mul_nonneg (le_max_left _ _) (coord_nonneg q.2 w)),
          fun w hw => by
            simp [hpx w hw, show w ≠ v₀ from fun h => hw (h ▸ hv₀_mem x hx)],
          by
            simp_rw [𝒿                     , ← 𝓑             , sum_on_simplexSet hpx]
            have : ∑ w ∈ s.erase x, (if w = v₀ then (1 : ℝ) else 0) = 1 := by
              simp [hv₀_mem x hx]
            rw [this]; ring⟩⟩
    else b₀
  have hHBc : ContinuousOn HB (Set.Icc 0 1 ×ˢ B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    have heq : (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ B) => (HB q.1).1 w) =
        fun q => (1 - q.1.1) * (if w = v₀ then 1 else 0) + q.1.1 * q.1.2.1 w := by
      ext ⟨⟨t, p⟩, ht, hp⟩
      change (if hq : p ∈ B then _ else b₀).1 w = _; rw [dif_pos hp]; dsimp only; rw [min_eq_right ht.2, max_eq_right ht.1]
    have ht : Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ B) => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hp : Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ B) => q.1.2.1 w) :=
      (coord_continuous K w).comp (continuous_snd.comp continuous_subtype_val)
    exact (((continuous_const.sub ht).mul continuous_const).add (ht.mul hp)).congr fun q => (congrFun heq q).symm
  have hu₀AB : vertexPt K u₀ hF₀K hu₀ ∈ A ∩ B := by
    obtain ⟨x₁, hx₁⟩ : (F₀.erase u₀).Nonempty := 𝒬.mp               (by
      rw [𝒥                        hu₀]; omega)
    refine ⟨fun w hw => if_neg fun (h : w = u₀) => hw (h ▸ hu₀),
      Set.mem_iUnion₂.mpr ⟨x₁, 𝒜                       hx₁, fun w hw => if_neg fun h => hw ?_⟩⟩
    rw [h]; exact 𝒞.mpr                ⟨(𝒞.mp                hx₁).1.symm,
      𝒜                       hu₀⟩
  have hpath : IsPathConnected (A ∩ B) := by
    refine ⟨vertexPt K u₀ hF₀K hu₀, hu₀AB, fun p ⟨hpA, hpB⟩ => ?_⟩
    obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hpB
    have segJoin : ∀ (q₁ q₂ : Realization K) (y : ℕ), y ∈ F₀ →
        q₁ ∈ A → q₂ ∈ A → q₁ ∈ simplexSet K (s.erase y) → q₂ ∈ simplexSet K (s.erase y) →
        JoinedIn (A ∩ B) q₁ q₂ := by
      intro q₁ q₂ y hy hq₁A hq₂A hq₁y hq₂y
      let γ : unitInterval → Realization K := fun t => segPt hF₀K q₁ q₂ hq₁A hq₂A t.1 t.2
      have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun w =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _
      refine ⟨{ toFun := γ, continuous_toFun := hγc,
                source' := by ext w; simp [γ, segPt],
                target' := by ext w; simp [γ, segPt] }, fun t => ?_⟩
      refine ⟨fun w hw => by simp [γ, segPt, hq₁A w hw, hq₂A w hw],
        Set.mem_iUnion₂.mpr ⟨y, hy, fun w hw => by simp [γ, segPt, hq₁y w hw, hq₂y w hw]⟩⟩
    obtain ⟨z, hz⟩ : ((F₀.erase u₀).erase x).Nonempty := 𝒬.mp               (by
      have c1 : 2 ≤ (F₀.erase u₀).card := by rw [𝒥                        hu₀]; omega
      by_cases hxm : x ∈ F₀.erase u₀
      · rw [𝒥                        hxm]; omega
      · rw [𝔛                         hxm]; omega)
    have hzx : z ≠ x := (𝒞.mp                hz).1
    have hzu : z ≠ u₀ := (𝒞.mp                (𝒜                       hz)).1
    have hzF : z ∈ F₀ := 𝒜                       (𝒜                       hz)
    by_cases hux : u₀ = x
    · obtain ⟨w₀, hw₀⟩ : ((F₀.erase u₀).erase z).Nonempty := 𝒬.mp               (by
        rw [𝒥                        (𝒞.mpr                ⟨hzu, hzF⟩),
          𝒥                        hu₀]; omega)
      have hw₀z : w₀ ≠ z := (𝒞.mp                hw₀).1
      have hw₀u : w₀ ≠ u₀ := (𝒞.mp                (𝒜                       hw₀)).1
      have hw₀F : w₀ ∈ F₀ := 𝒜                       (𝒜                       hw₀)
      have j1 := segJoin (vertexPt K u₀ hF₀K hu₀) (vertexPt K z hF₀K hzF) w₀ hw₀F
        (fun w hw => if_neg fun (h : w = u₀) => hw (h ▸ hu₀)) (fun w hw => if_neg fun (h : w = z) => hw (h ▸ hzF))
        (fun w hw => if_neg fun h => hw (by rw [h]; exact 𝒞.mpr                ⟨hw₀u.symm,
          𝒜                       hu₀⟩))
        (fun w hw => if_neg fun h => hw (by rw [h]; exact 𝒞.mpr                ⟨hw₀z.symm,
          𝒜                       hzF⟩))
      have j2 := segJoin (vertexPt K z hF₀K hzF) p x hx
        (fun w hw => if_neg fun (h : w = z) => hw (h ▸ hzF)) hpA
        (fun w hw => if_neg fun h => hw (by rw [h]; exact 𝒞.mpr                ⟨hzx,
          𝒜                       hzF⟩)) hpx
      exact j1.trans j2
    · exact segJoin (vertexPt K u₀ hF₀K hu₀) p x hx
        (fun w hw => if_neg fun (h : w = u₀) => hw (h ▸ hu₀)) hpA
        (fun w hw => if_neg fun (h : w = u₀) => hw (h ▸ 𝒞.mpr                ⟨hux,
          𝒜                       hu₀⟩)) hpx
  refine not_hasNontrivialDoubleCover_of_union hAc hBc hcov
    (a₀ := vertexPt K u₀ hF₀K hu₀) (fun w hw => if_neg fun (h : w = u₀) => hw (h ▸ hu₀)) hb₀
    (continuousOn_simplexContract K hF₀K hu₀)
    (fun p hp => by ext w; dsimp only [simplexContract, vertexPt]; rw [dif_pos hp]; simp)
    (fun p hp => by ext w; dsimp only [simplexContract]; rw [dif_pos hp]; simp)
    hHBc
    (fun p hp => by ext w; dsimp only [HB, b₀, vertexPt]; rw [dif_pos hp]; simp)
    (fun p hp => by ext w; dsimp only [HB]; rw [dif_pos hp]; simp)
    ⟨_, hu₀AB⟩ hpath.isConnected.isPreconnected

theorem not_hasNontrivialDoubleCover_stackedSphere {d : ℕ} (hd : 2 ≤ d) {K : Facets}
    (hK : StackedSphere d K) : ¬ HasNontrivialDoubleCover (Realization K) := by
  induction hK with
  | boundary s hs => exact not_hasNontrivialDoubleCover_simplexBoundary (by omega)
  | stack K face v hKs hFace hFresh ih =>
    intro h
    exact ih (h.of_homeomorph (subdivideHomeomorph hFace hFresh (show 0 < d + 1 by omega)
      (stackedSphere_pure hKs)).symm)

/-! ### `FromStackedSphere` invariants and essential circle map on `addHandle` -/

def IsClosedPseudo3 (K : Facets) : Prop :=
  (∀ F ∈ K, F.card = 4) ∧
  (∀ F ∈ K, ∀ T : Finset ℕ, T ⊆ F → T.card = 3 → ∃ G ∈ K, G ≠ F ∧ T ⊆ G) ∧
  (∀ u ∈ vertices K, ∀ v ∈ vertices K, Relation.ReflTransGen (Adjacent K) u v)

lemma isClosedPseudo3_simplexBoundary {s : Finset ℕ} (hs : s.card = 5) :
    IsClosedPseudo3 (simplexBoundary s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF; obtain ⟨v, hv, rfl⟩ := 𝒢.mp                hF
    rw [𝒥                        hv, hs]
  · intro F hF T hTF hTc
    obtain ⟨v, hv, rfl⟩ := 𝒢.mp                hF
    obtain ⟨w, hw⟩ : ((s.erase v) \ T).Nonempty := 𝒬.mp               (by
      rw [𝓌                           hTF, 𝒥                        hv, hs, hTc]; omega)
    rw [𝓓               ] at hw
    have hws : w ∈ s := 𝒜                       hw.1
    have hwv : w ≠ v := (𝒞.mp                hw.1).1
    refine ⟨s.erase w, 𝒢.mpr                ⟨w, hws, rfl⟩, fun heq => ?_,
      fun x hx => 𝒞.mpr                ⟨fun hxw => hw.2 (hxw ▸ hx),
        𝒜                       (hTF hx)⟩⟩
    have : w ∈ s.erase w := heq ▸ hw.1
    exact (𝓦                   w s) this
  · intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact .refl
    · obtain ⟨F₁, hF₁, huF⟩ := 𝒩.mp                  hu
      obtain ⟨F₂, hF₂, hvF⟩ := 𝒩.mp                  hv
      obtain ⟨x₁, _, rfl⟩ := 𝒢.mp                hF₁
      obtain ⟨x₂, _, rfl⟩ := 𝒢.mp                hF₂
      have hus : u ∈ s := 𝒜                       huF
      have hvs : v ∈ s := 𝒜                       hvF
      obtain ⟨z, hz⟩ : ((s.erase u).erase v).Nonempty := 𝒬.mp               (by
        rw [𝒥                        (𝒞.mpr                ⟨Ne.symm huv, hvs⟩),
          𝒥                        hus, hs]; omega)
      have hzv : z ≠ v := (𝒞.mp                hz).1
      have hzu : z ≠ u := (𝒞.mp                (𝒜                       hz)).1
      have hzs : z ∈ s := 𝒜                       (𝒜                       hz)
      exact .single ⟨huv, s.erase z, 𝒢.mpr                ⟨z, hzs, rfl⟩,
        𝒞.mpr                ⟨hzu.symm, hus⟩, 𝒞.mpr                ⟨hzv.symm, hvs⟩⟩

lemma isClosedPseudo3_subdivide {K : Facets} {face : Finset ℕ} {v : ℕ}
    (hK : IsClosedPseudo3 K) (hFace : face ∈ K) (hFresh : v ∉ vertices K) :
    IsClosedPseudo3 (subdivideFacet K face v) := by
  rcases hK with ⟨hpure, hpseudo, hconn⟩
  have hv_not : ∀ G ∈ K, v ∉ G := fun G hG hvG =>
    hFresh (𝒩.mpr                  ⟨G, hG, hvG⟩)
  have hfc : face.card = 4 := hpure face hFace
  let K' := subdivideFacet K face v
  have hpure' : ∀ F ∈ K', F.card = 4 := by
    intro F hF; rcases 𝒴.mp                hF with hFe | hFi
    · exact hpure F (𝒜                       hFe)
    · obtain ⟨x, hx, rfl⟩ := 𝒢.mp                hFi
      rw [𝒦                            (fun h => hv_not face hFace (𝒜                       h)),
        𝒥                        hx, hfc]
  refine ⟨hpure', ?_, ?_⟩
  · intro F hF T hTF hTc
    rcases 𝒴.mp                hF with hFe | hFi
    · obtain ⟨G, hG, hGF, hTG⟩ := hpseudo F (𝒜                       hFe) T hTF hTc
      by_cases hGface : G = face
      · rw [hGface] at hTG
        obtain ⟨x, hx⟩ : (face \ T).Nonempty := 𝒬.mp               (by
          rw [𝓌                           hTG, hfc, hTc]; omega)
        rw [𝓓               ] at hx
        refine ⟨insert v (face.erase x),
          𝓀                      _ (𝒢.mpr                ⟨x, hx.1, rfl⟩),
          fun heq => hv_not F (𝒜                       hFe) (heq ▸ 𝓉                      v _),
          fun w hw => 𝒸                       
            (𝒞.mpr                ⟨fun hwx => hx.2 (hwx.symm ▸ hw), hTG hw⟩)⟩
      · exact ⟨G, 𝓊                     _ (𝒞.mpr                ⟨hGface, hG⟩), hGF, hTG⟩
    · obtain ⟨x, hx, rfl⟩ := 𝒢.mp                hFi
      by_cases hvT : v ∈ T
      · have hsub : T.erase v ⊆ face.erase x := fun w hw => by
          have := 𝒪.mp                 (hTF (𝒜                       hw))
          exact this.resolve_left (𝒞.mp                hw).1
        obtain ⟨y, hy⟩ : ((face.erase x) \ (T.erase v)).Nonempty := 𝒬.mp               (by
          rw [𝓌                           hsub, 𝒥                        hx,
            𝒥                        hvT, hfc, hTc]; omega)
        rw [𝓓               ] at hy
        have hyx : y ≠ x := (𝒞.mp                hy.1).1
        have hyf : y ∈ face := 𝒜                       hy.1
        refine ⟨insert v (face.erase y),
          𝓀                      _ (𝒢.mpr                ⟨y, hyf, rfl⟩),
          fun heq => ?_, fun w hw => ?_⟩
        · have : y ∈ insert v (face.erase y) :=
            heq ▸ 𝒸                        (𝒞.mpr                ⟨hyx, hyf⟩)
          rcases 𝒪.mp                 this with rfl | h
          · exact hv_not face hFace hyf
          · exact (𝓦                   y face) h
        · by_cases hwv : w = v
          · exact hwv.symm ▸ 𝓉                      v _
          · have hwe : w ∈ T.erase v := 𝒞.mpr                ⟨hwv, hw⟩
            exact 𝒸                        (𝒞.mpr               
              ⟨fun hwy => hy.2 (hwy ▸ hwe), 𝒜                       (hsub hwe)⟩)
      · have hTfx : T ⊆ face.erase x := fun w hw =>
          (𝒪.mp                 (hTF hw)).resolve_left fun h => hvT (h ▸ hw)
        have hTf : T ⊆ face := hTfx.trans (𝔚                   x face)
        obtain ⟨G, hG, hGf, hTG⟩ := hpseudo face hFace T hTf hTc
        exact ⟨G, 𝓊                     _ (𝒞.mpr                ⟨hGf, hG⟩),
          fun heq => hv_not G hG (heq ▸ 𝓉                      v _), hTG⟩
  · have hadj : ∀ x y, Adjacent K x y → Adjacent K' x y := by
      rintro x y ⟨hxy, G, hG, hxG, hyG⟩
      by_cases hGf : G = face
      · rw [hGf] at hxG hyG
        obtain ⟨z, hz⟩ : ((face.erase x).erase y).Nonempty := 𝒬.mp               (by
          rw [𝒥                        (𝒞.mpr                ⟨hxy.symm, hyG⟩),
            𝒥                        hxG, hfc]; omega)
        have hzy : z ≠ y := (𝒞.mp                hz).1
        have hzx : z ≠ x := (𝒞.mp                (𝒜                       hz)).1
        have hzf : z ∈ face := 𝒜                       (𝒜                       hz)
        exact ⟨hxy, insert v (face.erase z),
          𝓀                      _ (𝒢.mpr                ⟨z, hzf, rfl⟩),
          𝒸                        (𝒞.mpr                ⟨hzx.symm, hxG⟩),
          𝒸                        (𝒞.mpr                ⟨hzy.symm, hyG⟩)⟩
      · exact ⟨hxy, G, 𝓊                     _ (𝒞.mpr                ⟨hGf, hG⟩), hxG, hyG⟩
    have hlift : ∀ x y, Relation.ReflTransGen (Adjacent K) x y →
        Relation.ReflTransGen (Adjacent K') x y := fun _ _ h => Relation.ReflTransGen.head_induction_on h .refl fun h1 _ ih => .head (hadj _ _ h1) ih
    obtain ⟨x₀, hx₀⟩ : face.Nonempty := 𝒬.mp               (by omega)
    obtain ⟨x₁, hx₁⟩ : (face.erase x₀).Nonempty := 𝒬.mp               (by
      rw [𝒥                        hx₀, hfc]; omega)
    have hvx₀ : Adjacent K' v x₀ :=
      ⟨fun h => hv_not face hFace (h ▸ hx₀), insert v (face.erase x₁),
        𝓀                      _ (𝒢.mpr                ⟨x₁, 𝒜                       hx₁, rfl⟩),
        𝓉                      v _,
        𝒸                        (𝒞.mpr                ⟨(𝒞.mp                hx₁).1.symm, hx₀⟩)⟩
    have hx₀V : x₀ ∈ vertices K := 𝒩.mpr                  ⟨face, hFace, hx₀⟩
    have toOld : ∀ u ∈ vertices K', u = v ∨ u ∈ vertices K := by
      intro u hu
      obtain ⟨F, hF, huF⟩ := 𝒩.mp                  hu
      rcases 𝒴.mp                hF with hFe | hFi
      · exact Or.inr (𝒩.mpr                  ⟨F, 𝒜                       hFe, huF⟩)
      · obtain ⟨z, _, rfl⟩ := 𝒢.mp                hFi
        rcases 𝒪.mp                 huF with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (𝒩.mpr                  ⟨face, hFace, 𝒜                       h⟩)
    have sym : ∀ x y, Adjacent K' x y → Adjacent K' y x :=
      fun x y ⟨h, F, hF, hx, hy⟩ => ⟨h.symm, F, hF, hy, hx⟩
    have connX₀ : ∀ u ∈ vertices K', Relation.ReflTransGen (Adjacent K') x₀ u := by
      intro u hu; rcases toOld u hu with huv | huK
      · exact huv ▸ .single (sym v x₀ hvx₀)
      · exact hlift x₀ u (hconn x₀ hx₀V u huK)
    have symRT : ∀ x y, Relation.ReflTransGen (Adjacent K') x y →
        Relation.ReflTransGen (Adjacent K') y x := by
      intro x y h; induction h with
      | refl => exact .refl
      | tail _ hxy ih => exact (Relation.ReflTransGen.single (sym _ _ hxy)).trans ih
    exact fun u hu w hw => (symRT x₀ u (connX₀ u hu)).trans (connX₀ w hw)

lemma no_cross_edge_of_admissible {K : Facets} {a b : Finset ℕ} {e : a ≃ b}
    (hadm : IsAdmissible K e) {x y : ℕ} (hx : x ∈ a) (hy : y ∈ b) :
    ¬ ∃ F ∈ K, x ∈ F ∧ y ∈ F := by
  rintro ⟨F, hF, hxF, hyF⟩
  rcases hadm with ⟨ha, _, hdisj, hcond⟩
  let x' : a := e.symm ⟨y, hy⟩
  have hex' : (e x').1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  have hxy : x ≠ y := fun h => 𝒰.mp                    hdisj hx (h ▸ hy)
  by_cases hxx' : x = x'.1
  · exact (hcond x').1 ⟨by rw [← hxx', hex']; exact hxy, F, hF, hxx' ▸ hxF, hex' ▸ hyF⟩
  · exact (hcond x').2 x ⟨⟨Ne.symm hxx', a, ha, x'.2, hx⟩,
      ⟨by rw [hex']; exact hxy.symm, F, hF, hex' ▸ hyF, hxF⟩⟩

lemma isClosedPseudo3_addHandle {K : Facets} {a b : Finset ℕ} {e : a ≃ b}
    (hK : IsClosedPseudo3 K) (hadm : IsAdmissible K e) :
    IsClosedPseudo3 (addHandle K e) := by
  rcases hK with ⟨hpure, hpseudo, hconn⟩
  have ⟨ha, hb, hdisj, hcond⟩ := hadm
  let K' : Facets := (K.erase a).erase b
  let φ : ℕ → ℕ := fun y => if hy : y ∈ b then (e.symm ⟨y, hy⟩).val else y
  have hφ_inj : ∀ F ∈ K, 𝓸         φ F := by
    intro F hF u hu v hv huv
    dsimp only [φ] at huv
    split_ifs at huv with hub hvb hvb
    · have : (⟨u, hub⟩ : b) = ⟨v, hvb⟩ := e.symm.injective (Subtype.ext huv)
      exact congrArg Subtype.val this
    · exfalso; refine no_cross_edge_of_admissible hadm ?_ hub ⟨F, hF, hv, hu⟩
      rw [← huv]; exact (e.symm ⟨u, hub⟩).2
    · exfalso; refine no_cross_edge_of_admissible hadm ?_ hvb ⟨F, hF, hu, hv⟩
      rw [huv]; exact (e.symm ⟨v, hvb⟩).2
    · exact huv
  have hK'sub : ∀ F ∈ K', F ∈ K := fun F hF =>
    𝒜                       (𝒜                       hF)
  have hadjK' : ∀ u v, Adjacent K u v → Adjacent K' u v := by
    rintro u v ⟨huv, F, hF, huF, hvF⟩
    by_cases hFa : F = a
    · rw [hFa] at huF hvF
      obtain ⟨w, hw⟩ : ((a.erase u).erase v).Nonempty := 𝒬.mp               (by
        rw [𝒥                        (𝒞.mpr                ⟨huv.symm, hvF⟩),
          𝒥                        huF, hpure a ha]; omega)
      have hwv : w ≠ v := (𝒞.mp                hw).1
      have hwu : w ≠ u := (𝒞.mp                (𝒜                       hw)).1
      have hwa : w ∈ a := 𝒜                       (𝒜                       hw)
      have hTsub : ({u, v, w} : Finset ℕ) ⊆ a := by
        intro z hz; simp only [𝒪                , 𝒯                   ] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hTc : ({u, v, w} : Finset ℕ).card = 3 := by
        rw [𝒦                            (by simp [huv, hwu.symm]),
          𝒦                            (by simp [hwv.symm]), 𝓁                    ]
      obtain ⟨G, hG, hGa, hTG⟩ := hpseudo a ha _ hTsub hTc
      have huG : u ∈ G := hTG (by simp)
      have hGb : G ≠ b := fun h => 𝒰.mp                    hdisj huF (h ▸ huG)
      exact ⟨huv, G, 𝒞.mpr                ⟨hGb, 𝒞.mpr                ⟨hGa, hG⟩⟩,
        huG, hTG (by simp)⟩
    · by_cases hFb : F = b
      · rw [hFb] at huF hvF
        obtain ⟨w, hw⟩ : ((b.erase u).erase v).Nonempty := 𝒬.mp               (by
          rw [𝒥                        (𝒞.mpr                ⟨huv.symm, hvF⟩),
            𝒥                        huF, hpure b hb]; omega)
        have hwv : w ≠ v := (𝒞.mp                hw).1
        have hwu : w ≠ u := (𝒞.mp                (𝒜                       hw)).1
        have hwb : w ∈ b := 𝒜                       (𝒜                       hw)
        have hTsub : ({u, v, w} : Finset ℕ) ⊆ b := by
          intro z hz; simp only [𝒪                , 𝒯                   ] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hTc : ({u, v, w} : Finset ℕ).card = 3 := by
          rw [𝒦                            (by simp [huv, hwu.symm]),
            𝒦                            (by simp [hwv.symm]), 𝓁                    ]
        obtain ⟨G, hG, hGb, hTG⟩ := hpseudo b hb _ hTsub hTc
        have huG : u ∈ G := hTG (by simp)
        have hGa : G ≠ a := fun h => 𝓐.mp                     hdisj huF (h ▸ huG)
        exact ⟨huv, G, 𝒞.mpr                ⟨hGb, 𝒞.mpr                ⟨hGa, hG⟩⟩,
          huG, hTG (by simp)⟩
      · exact ⟨huv, F, 𝒞.mpr                ⟨hFb, 𝒞.mpr                ⟨hFa, hF⟩⟩, huF, hvF⟩
  have himg_eq : ∀ F₁ ∈ K', ∀ F₂ ∈ K', F₁.image φ = F₂.image φ → F₁ = F₂ := by
    intro F₁ hF₁ F₂ hF₂ heq
    have hsub : ∀ u ∈ F₁, u ∈ F₂ := by
      intro u hu
      have : φ u ∈ F₂.image φ := heq ▸ 𝒱                       φ hu
      obtain ⟨v, hv, hvu⟩ := 𝒢.mp                this
      by_cases he : u = v
      · exact he ▸ hv
      · exfalso
        -- One of u, v is in b and the other is e.symm of it in a; find a 3rd vertex z!
        have hpair : (∃ x : a, (u = x.1 ∧ v = (e x).1) ∨ (v = x.1 ∧ u = (e x).1)) := by
          dsimp only [φ] at hvu
          split_ifs at hvu with hvb hub hub
          · exact absurd (congrArg Subtype.val (e.symm.injective (Subtype.ext hvu))).symm he
          · refine ⟨e.symm ⟨v, hvb⟩, Or.inl ⟨hvu.symm, by simp⟩⟩
          · refine ⟨e.symm ⟨u, hub⟩, Or.inr ⟨hvu, by simp⟩⟩
          · exact absurd hvu.symm he
        -- Cannot have F₁ ⊆ a (since |F₁| = |a| = 4 and F₁ ≠ a), nor F₁ ⊆ b, nor cross edge!
        have notSub : ∀ G ∈ K', ¬ (G ⊆ a ∪ b) := by
          intro G hG hGab
          by_cases hGa : ∃ x ∈ G, x ∈ a
          · rcases hGa with ⟨x, hxG, hxa⟩
            have hGsub : G ⊆ a := fun w hw => (𝒴.mp                (hGab hw)).resolve_right
              fun hwb => no_cross_edge_of_admissible hadm hxa hwb ⟨G, hK'sub G hG, hxG, hw⟩
            have := 𝒷                              hGsub
              (by rw [hpure G (hK'sub G hG), hpure a ha])
            exact (𝒞.mp                (𝒜                       hG)).1 this
          · have hGsub : G ⊆ b := fun w hw => (𝒴.mp                (hGab hw)).resolve_left
              fun hwa => hGa ⟨w, hw, hwa⟩
            have := 𝒷                              hGsub
              (by rw [hpure G (hK'sub G hG), hpure b hb])
            exact (𝒞.mp                hG).1 this
        obtain ⟨z, hzF₁, hzab⟩ : ∃ z ∈ F₁, z ∉ a ∪ b := by
          by_contra hall; push Not at hall; exact notSub F₁ hF₁ hall
        rw [𝒴               , not_or] at hzab
        have hzφ : φ z = z := dif_neg hzab.2
        obtain ⟨z', hz'F₂, hz'eq⟩ := 𝒢.mp                (heq ▸ 𝒱                       φ hzF₁)
        have hzz' : z' = z := by
          rw [hzφ] at hz'eq; dsimp only [φ] at hz'eq
          split_ifs at hz'eq with hzb
          · exact absurd (hz'eq ▸ (e.symm ⟨z', hzb⟩).2) hzab.1
          · exact hz'eq
        have hzF₂ : z ∈ F₂ := hzz' ▸ hz'F₂
        rcases hpair with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hcond x).2 z ⟨⟨fun h => hzab.1 (h ▸ x.2), F₁, hK'sub F₁ hF₁, hu, hzF₁⟩,
            ⟨fun h => hzab.2 (h ▸ (e x).2), F₂, hK'sub F₂ hF₂, hv, hzF₂⟩⟩
        · exact (hcond x).2 z ⟨⟨fun h => hzab.1 (h ▸ x.2), F₂, hK'sub F₂ hF₂, hv, hzF₂⟩,
            ⟨fun h => hzab.2 (h ▸ (e x).2), F₁, hK'sub F₁ hF₁, hu, hzF₁⟩⟩
    exact 𝒷                              hsub
      (by rw [hpure F₁ (hK'sub F₁ hF₁), hpure F₂ (hK'sub F₂ hF₂)])
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨F, hF, rfl⟩ := 𝒢.mp                hH
    rw [𝓃                          (hφ_inj F (hK'sub F hF)), hpure F (hK'sub F hF)]
  · intro H hH T hTH hTc
    obtain ⟨F, hF, rfl⟩ := 𝒢.mp                hH
    let T₀ := F.filter (fun w => φ w ∈ T)
    have hT₀img : T₀.image φ = T := by
      ext z; simp only [T₀, 𝒢               , 𝓏                ]
      refine ⟨fun ⟨w, ⟨_, hwT⟩, hφw⟩ => hφw ▸ hwT, fun hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := 𝒢.mp                (hTH hz)
      exact ⟨w, ⟨hw, hz⟩, rfl⟩
    have hT₀c : T₀.card = 3 := by
      have := 𝓃                         
        ((hφ_inj F (hK'sub F hF)).mono (show (T₀ : Set ℕ) ⊆ F from 𝓣                    _ F))
      rw [hT₀img, hTc] at this; exact this.symm
    obtain ⟨G, hG, hGF, hT₀G⟩ := hpseudo F (hK'sub F hF) T₀ (𝓣                    _ F) hT₀c
    by_cases hGa : G = a
    · rw [hGa] at hT₀G
      -- Map T₀ ⊆ a via e to T₁ ⊆ b, and pick G' ≠ b in K containing T₁!
      let T₁ : Finset ℕ := T₀.attach.image (fun x => (e ⟨x.1, hT₀G x.2⟩).1)
      have hT₁b : T₁ ⊆ b := fun z hz => by
        obtain ⟨x, _, rfl⟩ := 𝒢.mp                hz; exact (e _).2
      have hT₁c : T₁.card = 3 := by
        rw [𝓃                          (fun x _ y _ h => by
          have h1 := congrArg Subtype.val (e.injective (Subtype.ext h))
          exact Subtype.ext h1), 𝓬                 , hT₀c]
      obtain ⟨G', hG', hG'b, hT₁G'⟩ := hpseudo b hb T₁ hT₁b hT₁c
      have hG'a : G' ≠ a := fun h => by
        obtain ⟨z, hz⟩ : T₁.Nonempty := 𝒬.mp               (by omega)
        exact 𝓐.mp                     hdisj (hT₁b hz) (h ▸ hT₁G' hz)
      have hG'K' : G' ∈ K' := 𝒞.mpr                ⟨hG'b, 𝒞.mpr                ⟨hG'a, hG'⟩⟩
      have hG'F : G' ≠ F := fun h => by
        obtain ⟨x, hx⟩ : T₀.Nonempty := 𝒬.mp               (by omega)
        have hy : (e ⟨x, hT₀G hx⟩).1 ∈ T₁ :=
          𝒢.mpr                ⟨⟨x, hx⟩, 𝓱                 _ _, rfl⟩
        exact no_cross_edge_of_admissible hadm (hT₀G hx) (hT₁b hy)
          ⟨F, hK'sub F hF, (𝓏.mp                 hx).1, h ▸ hT₁G' hy⟩
      refine ⟨G'.image φ, 𝒱                       _ hG'K',
        fun heq => hG'F (himg_eq G' hG'K' F hF heq), fun z hz => ?_⟩
      rw [← hT₀img] at hz
      obtain ⟨w, hw, rfl⟩ := 𝒢.mp                hz
      have hwa : w ∈ a := hT₀G hw
      have hφw : φ w = w := dif_neg (𝒰.mp                    hdisj hwa)
      rw [hφw]
      have hy : (e ⟨w, hwa⟩).1 ∈ G' := hT₁G' (𝒢.mpr                ⟨⟨w, hw⟩, by simp, rfl⟩)
      refine 𝒢.mpr                ⟨(e ⟨w, hwa⟩).1, hy, ?_⟩
      dsimp only [φ]; rw [dif_pos (e ⟨w, hwa⟩).2]; simp
    · by_cases hGb : G = b
      · rw [hGb] at hT₀G
        let T₁ : Finset ℕ := T₀.attach.image (fun y => (e.symm ⟨y.1, hT₀G y.2⟩).1)
        have hT₁a : T₁ ⊆ a := fun z hz => by
          obtain ⟨y, _, rfl⟩ := 𝒢.mp                hz; exact (e.symm _).2
        have hT₁c : T₁.card = 3 := by
          rw [𝓃                          (fun x _ y _ h => by
            have h1 := congrArg Subtype.val (e.symm.injective (Subtype.ext h))
            exact Subtype.ext h1), 𝓬                 , hT₀c]
        obtain ⟨G', hG', hG'a, hT₁G'⟩ := hpseudo a ha T₁ hT₁a hT₁c
        have hG'b : G' ≠ b := fun h => by
          obtain ⟨z, hz⟩ : T₁.Nonempty := 𝒬.mp               (by omega)
          exact 𝒰.mp                    hdisj (hT₁a hz) (h ▸ hT₁G' hz)
        have hG'K' : G' ∈ K' := 𝒞.mpr                ⟨hG'b, 𝒞.mpr                ⟨hG'a, hG'⟩⟩
        have hG'F : G' ≠ F := fun h => by
          obtain ⟨y, hy⟩ : T₀.Nonempty := 𝒬.mp               (by omega)
          have hx : (e.symm ⟨y, hT₀G hy⟩).1 ∈ T₁ :=
            𝒢.mpr                ⟨⟨y, hy⟩, 𝓱                 _ _, rfl⟩
          exact no_cross_edge_of_admissible hadm (hT₁a hx) (hT₀G hy)
            ⟨F, hK'sub F hF, h ▸ hT₁G' hx, (𝓏.mp                 hy).1⟩
        refine ⟨G'.image φ, 𝒱                       _ hG'K',
          fun heq => hG'F (himg_eq G' hG'K' F hF heq), fun z hz => ?_⟩
        rw [← hT₀img] at hz
        obtain ⟨w, hw, rfl⟩ := 𝒢.mp                hz
        have hwb : w ∈ b := hT₀G hw
        have hx : (e.symm ⟨w, hwb⟩).1 ∈ G' :=
          hT₁G' (𝒢.mpr                ⟨⟨w, hw⟩, by simp, rfl⟩)
        refine 𝒢.mpr                ⟨(e.symm ⟨w, hwb⟩).1, hx, ?_⟩
        dsimp only [φ]; rw [dif_pos hwb,
          dif_neg (𝒰.mp                    hdisj (e.symm ⟨w, hwb⟩).2)]
      · have hGK' : G ∈ K' := 𝒞.mpr                ⟨hGb, 𝒞.mpr                ⟨hGa, hG⟩⟩
        exact ⟨G.image φ, 𝒱                       _ hGK',
          fun heq => hGF (himg_eq G hGK' F hF heq),
          hT₀img ▸ 𝔖                         hT₀G⟩
  · intro u hu v hv
    obtain ⟨H₁, hH₁, huH⟩ := 𝒩.mp                  hu
    obtain ⟨H₂, hH₂, hvH⟩ := 𝒩.mp                  hv
    obtain ⟨F₁, hF₁, rfl⟩ := 𝒢.mp                hH₁
    obtain ⟨F₂, hF₂, rfl⟩ := 𝒢.mp                hH₂
    obtain ⟨u₀, hu₀, rfl⟩ := 𝒢.mp                huH
    obtain ⟨v₀, hv₀, rfl⟩ := 𝒢.mp                hvH
    have step : ∀ x y, Adjacent K x y → Relation.ReflTransGen (Adjacent (addHandle K e)) (φ x) (φ y) := by
      intro x y hxy
      obtain ⟨hne, F, hF, hxF, hyF⟩ := hadjK' x y hxy
      exact .single ⟨fun h => hne (hφ_inj F (hK'sub F hF) hxF hyF h),
        F.image φ, 𝒱                       _ hF,
        𝒱                       φ hxF, 𝒱                       φ hyF⟩
    have hrt := hconn u₀ (𝒩.mpr                  ⟨F₁, hK'sub F₁ hF₁, hu₀⟩)
      v₀ (𝒩.mpr                  ⟨F₂, hK'sub F₂ hF₂, hv₀⟩)
    exact Relation.ReflTransGen.head_induction_on hrt .refl fun hxy _ ih => (step _ _ hxy).trans ih

lemma isClosedPseudo3_fromStackedSphere {K : Facets} (hK : FromStackedSphere K) :
    IsClosedPseudo3 K := by
  induction hK with
  | sphere K hs =>
    induction hs with
    | boundary s h => exact isClosedPseudo3_simplexBoundary h
    | stack K face v _ hFace hFresh ih => exact isClosedPseudo3_subdivide ih hFace hFresh
  | handle K a b e _ hadm ih => exact isClosedPseudo3_addHandle ih hadm

theorem hasEssentialCircleMap_addHandle {K : Facets} {a b : Finset ℕ} {e : a ≃ b}
    (hK : IsClosedPseudo3 K) (hadm : IsAdmissible K e) :
    HasEssentialCircleMap (Realization (addHandle K e)) := by
  rcases hK with ⟨hpure, hpseudo, hconn⟩
  have ⟨ha, hb, hdisj, hcond⟩ := hadm
  let K' : Facets := (K.erase a).erase b
  let L : Facets := addHandle K e
  let φ : ℕ → ℕ := fun y => if hy : y ∈ b then (e.symm ⟨y, hy⟩).val else y
  have hK'sub : ∀ F ∈ K', F ∈ K := fun F hF =>
    𝒜                       (𝒜                       hF)
  have hφ_inj : ∀ F ∈ K, 𝓸         φ F := by
    intro F hF u hu v hv huv
    dsimp only [φ] at huv; split_ifs at huv with hub hvb hvb
    · exact congrArg Subtype.val (e.symm.injective (Subtype.ext huv))
    · exfalso; refine no_cross_edge_of_admissible hadm ?_ hub ⟨F, hF, hv, hu⟩
      rw [← huv]; exact (e.symm ⟨u, hub⟩).2
    · exfalso; refine no_cross_edge_of_admissible hadm ?_ hvb ⟨F, hF, hu, hv⟩
      rw [huv]; exact (e.symm ⟨v, hvb⟩).2
    · exact huv
  classical
  let q : Realization K' → Realization L := fun p =>
    ⟨fun w => if hw : w ∈ a then p.1 w + p.1 (e ⟨w, hw⟩).1 else if w ∈ b then 0 else p.1 w, by
      rcases p.2 with ⟨F, hF, hp0, hF0, hFsum⟩
      have hφw : ∀ y ∈ F,
          (if hw : φ y ∈ a then p.1 (φ y) + p.1 (e ⟨φ y, hw⟩).1
           else if φ y ∈ b then 0 else p.1 (φ y)) = p.1 y := by
        intro y hy
        by_cases hyb : y ∈ b
        · have hφy : φ y = (e.symm ⟨y, hyb⟩).1 := dif_pos hyb
          have hmem : φ y ∈ a := hφy ▸ (e.symm ⟨y, hyb⟩).2
          rw [dif_pos hmem]
          have heq : (e ⟨φ y, hmem⟩).1 = y := by
            have : (⟨φ y, hmem⟩ : a) = e.symm ⟨y, hyb⟩ := Subtype.ext hφy
            rw [this]; exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyb⟩)
          have h0 : p.1 (φ y) = 0 := hF0 (φ y) fun hφF =>
            no_cross_edge_of_admissible hadm hmem hyb ⟨F, hK'sub F hF, hφF, hy⟩
          rw [heq, h0, zero_add]
        · have hφy : φ y = y := dif_neg hyb
          simp only [hφy]
          by_cases hya : y ∈ a
          · rw [dif_pos hya]
            have h0 : p.1 (e ⟨y, hya⟩).1 = 0 := hF0 _ fun heF =>
              no_cross_edge_of_admissible hadm hya (e ⟨y, hya⟩).2 ⟨F, hK'sub F hF, hy, heF⟩
            rw [h0, add_zero]
          · rw [dif_neg hya, if_neg hyb]
      refine ⟨F.image φ, 𝒱                       _ hF, fun w => ?_, fun w hw => ?_, ?_⟩
      · dsimp only; split_ifs
        · exact add_nonneg (hp0 w) (hp0 _)
        · exact le_rfl
        · exact hp0 w
      · dsimp only; split_ifs with hwa hwb
        · have h1 : p.1 w = 0 := hF0 w fun hwF => hw (𝒢.mpr               
            ⟨w, hwF, dif_neg (𝒰.mp                    hdisj hwa)⟩)
          have h2 : p.1 (e ⟨w, hwa⟩).1 = 0 := hF0 _ fun heF => hw (𝒢.mpr               
            ⟨(e ⟨w, hwa⟩).1, heF, by dsimp only [φ]; rw [dif_pos (e ⟨w, hwa⟩).2]; simp⟩)
          rw [h1, h2, add_zero]
        · rfl
        · exact hF0 w fun hwF => hw (𝒢.mpr                ⟨w, hwF, dif_neg hwb⟩)
      · rw [𝓳                (hφ_inj F (hK'sub F hF)), 𝒾                rfl hφw, hFsum]⟩
  have hqc : Continuous q := Continuous.subtype_mk (continuous_pi fun w => by
    by_cases hwa : w ∈ a
    · exact ((coord_continuous K' w).add (coord_continuous K' (e ⟨w, hwa⟩).1)).congr fun p => by change p.1 w + p.1 (e ⟨w, hwa⟩).1 = dite (w ∈ a) _ _; rw [dif_pos hwa]
    · by_cases hwb : w ∈ b
      · simpa [hwa, hwb] using continuous_const
      · simpa [hwa, hwb] using coord_continuous K' w) _
  have hqsurj : 𝔃                   q := by
    intro r
    rcases r.2 with ⟨H, hH, hr0, hH0, hHsum⟩
    obtain ⟨F, hF, rfl⟩ := 𝒢.mp                hH
    let p : Realization K' :=
      ⟨fun y => if y ∈ F then r.1 (φ y) else 0, F, hF,
        fun y => by dsimp only; split_ifs; exacts [hr0 _, le_rfl],
        fun y hy => if_neg hy,
        by
          rw [𝒾                rfl fun y hy => if_pos hy,
            ← 𝓳                (hφ_inj F (hK'sub F hF)), hHsum]⟩
    refine ⟨p, ?_⟩
    ext w; dsimp only [q, p]
    by_cases hwa : w ∈ a
    · rw [dif_pos hwa]
      have hwab : ¬ (w ∈ F ∧ (e ⟨w, hwa⟩).1 ∈ F) := fun ⟨h1, h2⟩ =>
        no_cross_edge_of_admissible hadm hwa (e ⟨w, hwa⟩).2 ⟨F, hK'sub F hF, h1, h2⟩
      by_cases hwF : w ∈ F
      · have heF : (e ⟨w, hwa⟩).1 ∉ F := fun h => hwab ⟨hwF, h⟩
        rw [if_pos hwF, if_neg heF, add_zero]; dsimp only [φ]; rw [dif_neg (𝒰.mp                    hdisj hwa)]
      · rw [if_neg hwF, zero_add]
        by_cases heF : (e ⟨w, hwa⟩).1 ∈ F
        · rw [if_pos heF]; dsimp only [φ]; rw [dif_pos (e ⟨w, hwa⟩).2]; simp
        · rw [if_neg heF]; refine (hH0 w fun hmem => ?_).symm
          obtain ⟨y, hy, hyw⟩ := 𝒢.mp                hmem
          change (if hy : y ∈ b then (e.symm ⟨y, hy⟩).1 else y) = w at hyw; split_ifs at hyw with hyb
          · have : y = (e ⟨w, hwa⟩).1 := by
              have : (⟨w, hwa⟩ : a) = e.symm ⟨y, hyb⟩ := Subtype.ext hyw.symm
              simpa using (congrArg (fun z => (e z).1) this).symm
            exact heF (this ▸ hy)
          · exact hwF (hyw ▸ hy)
    · rw [dif_neg hwa]
      by_cases hwb : w ∈ b
      · rw [if_pos hwb]
        refine (hH0 w fun hmem => ?_).symm
        obtain ⟨y, _, hyw⟩ := 𝒢.mp                hmem
        change (if hy : y ∈ b then (e.symm ⟨y, hy⟩).1 else y) = w at hyw; split_ifs at hyw with hyb
        · exact 𝒰.mp                    hdisj (e.symm ⟨y, hyb⟩).2 (hyw.symm ▸ hwb)
        · exact hyb (hyw.symm ▸ hwb)
      · rw [if_neg hwb]
        by_cases hwF : w ∈ F
        · rw [if_pos hwF]; dsimp only [φ]; rw [dif_neg hwb]
        · rw [if_neg hwF]; refine (hH0 w fun hmem => ?_).symm
          obtain ⟨y, hy, hyw⟩ := 𝒢.mp                hmem
          change (if hy : y ∈ b then (e.symm ⟨y, hy⟩).1 else y) = w at hyw; split_ifs at hyw with hyb
          · exact hwa (hyw ▸ (e.symm ⟨y, hyb⟩).2)
          · exact hwF (hyw ▸ hy)
  have : CompactSpace (Realization K') :=
    isCompact_univ_iff.mp (isCompact_univ_realization K')
  have hquot : Topology.IsQuotientMap q := (hqc.isClosedMap).isQuotientMap hqc hqsurj
  let τ : Realization K' → ℝ := fun p => ∑ y ∈ b, p.1 y
  have hτc : Continuous τ := continuous_finsetSum b fun y _ => coord_continuous K' y
  let Φ : Realization K' → AddCircle (1 : ℝ) := fun p => (τ p : AddCircle (1 : ℝ))
  have hΦc : Continuous Φ := continuous_quotient_mk'.comp hτc
  have hcompat : ∀ p₁ p₂, q p₁ = q p₂ → Φ p₁ = Φ p₂ := by
    intro p₁ p₂ hqp
    rcases p₁.2 with ⟨F₁, hF₁, hp₁0, hF₁0, hF₁s⟩
    rcases p₂.2 with ⟨F₂, hF₂, hp₂0, hF₂0, hF₂s⟩
    by_cases hz : ∃ z, z ∉ a ∧ z ∉ b ∧ 0 < p₁.1 z
    · obtain ⟨z, hza, hzb, hzp₁⟩ := hz
      have hzp₂ : 0 < p₂.1 z := by
        have := congrArg (fun r : Realization L => r.1 z) hqp
        dsimp only [q] at this; rw [dif_neg hza, if_neg hzb, dif_neg hza, if_neg hzb] at this
        linarith
      have hzF₁ : z ∈ F₁ := by_contra fun h => (hF₁0 z h ▸ hzp₁).false
      have hzF₂ : z ∈ F₂ := by_contra fun h => (hF₂0 z h ▸ hzp₂).false
      have heqb : ∀ y ∈ b, p₁.1 y = p₂.1 y := by
        intro y hy
        let x : a := e.symm ⟨y, hy⟩
        have hex : y = (e x).1 := (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)).symm
        have hsum := congrArg (fun r : Realization L => r.1 x.1) hqp
        dsimp only [q] at hsum; rw [dif_pos x.2, dif_pos x.2, show (e ⟨x.1, x.2⟩).1 = y from hex.symm] at hsum
        have hnot : ¬ (x.1 ∈ F₁ ∧ y ∈ F₂) := fun ⟨h1, h2⟩ =>
          (hcond x).2 z ⟨⟨fun h => hza (h ▸ x.2), F₁, hK'sub F₁ hF₁, h1, hzF₁⟩,
            ⟨fun h => hzb (h ▸ (e x).2), F₂, hK'sub F₂ hF₂, hex ▸ h2, hzF₂⟩⟩
        have hnot' : ¬ (x.1 ∈ F₂ ∧ y ∈ F₁) := fun ⟨h2, h1⟩ =>
          (hcond x).2 z ⟨⟨fun h => hza (h ▸ x.2), F₂, hK'sub F₂ hF₂, h2, hzF₂⟩,
            ⟨fun h => hzb (h ▸ (e x).2), F₁, hK'sub F₁ hF₁, hex ▸ h1, hzF₁⟩⟩
        have hcross₁ : ¬ (x.1 ∈ F₁ ∧ y ∈ F₁) := fun ⟨h1, h2⟩ =>
          no_cross_edge_of_admissible hadm x.2 hy ⟨F₁, hK'sub F₁ hF₁, h1, h2⟩
        have hcross₂ : ¬ (x.1 ∈ F₂ ∧ y ∈ F₂) := fun ⟨h1, h2⟩ =>
          no_cross_edge_of_admissible hadm x.2 hy ⟨F₂, hK'sub F₂ hF₂, h1, h2⟩
        by_cases hy₁ : y ∈ F₁
        · have hx₁ : p₁.1 x.1 = 0 := hF₁0 x.1 fun h => hcross₁ ⟨h, hy₁⟩
          have hx₂ : p₂.1 x.1 = 0 := hF₂0 x.1 fun h => hnot' ⟨h, hy₁⟩
          linarith
        · have hy₁0 : p₁.1 y = 0 := hF₁0 y hy₁
          by_cases hy₂ : y ∈ F₂
          · have hx₂ : p₂.1 x.1 = 0 := hF₂0 x.1 fun h => hcross₂ ⟨h, hy₂⟩
            have hx₁ : p₁.1 x.1 = 0 := hF₁0 x.1 fun h => hnot ⟨h, hy₂⟩
            linarith
          · linarith [hF₂0 y hy₂]
      exact congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) (𝒾                rfl heqb)
    · have zeroOne : ∀ (p : Realization K') (F : Finset ℕ), F ∈ K' →
          (∀ v, 0 ≤ p.1 v) → (∀ v ∉ F, p.1 v = 0) → ∑ v ∈ F, p.1 v = 1 →
          (∀ z, z ∉ a → z ∉ b → p.1 z = 0) → (τ p : AddCircle (1 : ℝ)) = 0 := by
        intro p F hF hp0 hF0 hFs hsupp
        by_cases hex : ∃ y ∈ b, 0 < p.1 y
        · obtain ⟨y₀, hy₀, hpy₀⟩ := hex
          have hy₀F : y₀ ∈ F := by_contra fun h => (hF0 y₀ h ▸ hpy₀).false
          have hsub : ∀ v, v ∉ b → p.1 v = 0 := fun v hvb => by
            by_cases hva : v ∈ a
            · exact hF0 v fun hvF =>
                no_cross_edge_of_admissible hadm hva hy₀ ⟨F, hK'sub F hF, hvF, hy₀F⟩
            · exact hsupp v hva hvb
          have hτ1 : τ p = 1 := by
            have := sum_on_simplexSet (K := K') (F := b) (p := p) hsub
            exact this
          show (τ p : AddCircle (1 : ℝ)) = 0
          rw [hτ1]; exact (coe_addCircle_one_eq_zero_iff 1).mpr ⟨1, by norm_num⟩
        · have hτ0 : τ p = 0 := 𝓪                  fun y hy =>
            le_antisymm (le_of_not_gt fun h => hex ⟨y, hy, h⟩) (hp0 y)
          show (τ p : AddCircle (1 : ℝ)) = 0
          rw [hτ0]; simp
      have h1 : ∀ z, z ∉ a → z ∉ b → p₁.1 z = 0 := fun z hza hzb =>
        le_antisymm (le_of_not_gt fun h => hz ⟨z, hza, hzb, h⟩) (hp₁0 z)
      have h2 : ∀ z, z ∉ a → z ∉ b → p₂.1 z = 0 := fun z hza hzb => by
        have := congrArg (fun r : Realization L => r.1 z) hqp
        dsimp only [q] at this; rw [dif_neg hza, if_neg hzb, dif_neg hza, if_neg hzb] at this
        exact this ▸ h1 z hza hzb
      exact (zeroOne p₁ F₁ hF₁ hp₁0 hF₁0 hF₁s h1).trans
        (zeroOne p₂ F₂ hF₂ hp₂0 hF₂0 hF₂s h2).symm
  let f : Realization L → AddCircle (1 : ℝ) := fun r => Φ (Classical.choose (hqsurj r))
  have hfq : ∀ p, f (q p) = Φ p := fun p =>
    hcompat _ p (Classical.choose_spec (hqsurj (q p)))
  have hfc : Continuous f := hquot.continuous_iff.mpr (by
    have : f ∘ q = Φ := funext hfq; rwa [this])
  refine ⟨f, hfc, ?_⟩
  rintro ⟨g, hgc, hgf⟩
  let u : Realization K' → ℝ := fun p => g (q p) - τ p
  have huc : Continuous u := (hgc.comp hqc).sub hτc
  have huz : ∀ p, (u p : AddCircle (1 : ℝ)) = 0 := fun p => by
    show ((g (q p) - τ p : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [QuotientAddGroup.mk_sub, hgf (q p), hfq p, sub_self]
  -- Every vertex in K with a facet has a facet in K', and every K-edge is a K'-edge!
  have hadjK' : ∀ x y, Adjacent K x y → ∃ F ∈ K', x ∈ F ∧ y ∈ F := by
    rintro x y ⟨hxy, F, hF, hxF, hyF⟩
    have fromAB : ∀ (c : Finset ℕ), c ∈ K → (c = a ∨ c = b) → x ∈ c → y ∈ c →
        ∃ G ∈ K', x ∈ G ∧ y ∈ G := by
      intro c hc hcab hxc hyc
      obtain ⟨w, hw⟩ : ((c.erase x).erase y).Nonempty := 𝒬.mp               (by
        rw [𝒥                        (𝒞.mpr                ⟨hxy.symm, hyc⟩),
          𝒥                        hxc, hpure c hc]; omega)
      have hwv := (𝒞.mp                hw).1
      have hwu := (𝒞.mp                (𝒜                       hw)).1
      have hwc := 𝒜                       (𝒜                       hw)
      obtain ⟨G, hG, hGc, hTG⟩ := hpseudo c hc {x, y, w}
        (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [𝒦                            (by simp [hxy, hwu.symm]),
              𝒦                            (by simp [hwv.symm]), 𝓁                    ])
      have hxG : x ∈ G := hTG (by simp)
      rcases hcab with rfl | rfl
      · exact ⟨G, 𝒞.mpr               
          ⟨fun h => 𝒰.mp                    hdisj hxc (h ▸ hxG),
           𝒞.mpr                ⟨hGc, hG⟩⟩, hxG, hTG (by simp)⟩
      · exact ⟨G, 𝒞.mpr                ⟨hGc, 𝒞.mpr               
          ⟨fun h => 𝓐.mp                     hdisj hxc (h ▸ hxG), hG⟩⟩, hxG, hTG (by simp)⟩
    by_cases hFa : F = a
    · exact fromAB a ha (Or.inl rfl) (hFa ▸ hxF) (hFa ▸ hyF)
    · by_cases hFb : F = b
      · exact fromAB b hb (Or.inr rfl) (hFb ▸ hxF) (hFb ▸ hyF)
      · exact ⟨F, 𝒞.mpr                ⟨hFb, 𝒞.mpr                ⟨hFa, hF⟩⟩, hxF, hyF⟩
  have edgeEq : ∀ {x y F₁ F₂} (hF₁ : F₁ ∈ K') (hx₁ : x ∈ F₁)
      (hF₂ : F₂ ∈ K') (hy₂ : y ∈ F₂), Adjacent K x y →
      u (vertexPt K' x hF₁ hx₁) = u (vertexPt K' y hF₂ hy₂) := by
    intro x y F₁ F₂ hF₁ hx₁ hF₂ hy₂ hxy
    obtain ⟨F, hF, hxF, hyF⟩ := hadjK' x y hxy
    have hpx : vertexPt K' x hF₁ hx₁ = vertexPt K' x hF hxF := by ext; rfl
    have hpy : vertexPt K' y hF₂ hy₂ = vertexPt K' y hF hyF := by ext; rfl
    rw [hpx, hpy]
    let px := vertexPt K' x hF hxF
    let py := vertexPt K' y hF hyF
    have hxS : px ∈ simplexSet K' F := fun w hw => if_neg fun (h : w = x) => hw (h ▸ hxF)
    have hyS : py ∈ simplexSet K' F := fun w hw => if_neg fun (h : w = y) => hw (h ▸ hyF)
    let γ : ℝ → Realization K' := fun t =>
      segPt hF px py hxS hyS (max 0 (min 1 t))
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun w => by
      have ht : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)) _
    have h01 := real_const_of_coe_zero_of_preconnected isPreconnected_Icc
      (huc.comp hγc).continuousOn (fun t _ => huz (γ t))
      (𝓆.mpr                zero_le_one) (𝓂.mpr                 zero_le_one)
    have hγ0 : γ 0 = px := by ext w; simp [γ, segPt]
    have hγ1 : γ 1 = py := by ext w; simp [γ, segPt]
    dsimp only [𝒽                  ] at h01; rwa [hγ0, hγ1] at h01
  have pathEq : ∀ {x y}, Relation.ReflTransGen (Adjacent K) x y →
      ∀ {F₁ F₂} (hF₁ : F₁ ∈ K') (hx₁ : x ∈ F₁) (hF₂ : F₂ ∈ K') (hy₂ : y ∈ F₂),
      u (vertexPt K' x hF₁ hx₁) = u (vertexPt K' y hF₂ hy₂) := by
    intro x y h
    induction h with
    | refl => intro _ _ _ _ _ _; congr 1
    | tail _ hzw ih =>
      intro F₁ F₂ hF₁ hx₁ hF₂ hw₂
      obtain ⟨Fm, hFm, hzFm, _⟩ := hadjK' _ _ hzw
      exact (ih hF₁ hx₁ hFm hzFm).trans (edgeEq hFm hzFm hF₂ hw₂ hzw)
  obtain ⟨x₀, hx₀⟩ : a.Nonempty := 𝒬.mp               (by rw [hpure a ha]; omega)
  obtain ⟨x₁, hx₁⟩ : (a.erase x₀).Nonempty := 𝒬.mp               (by
    rw [𝒥                        hx₀, hpure a ha]; omega)
  let y₀ : ℕ := (e ⟨x₀, hx₀⟩).1
  let y₁ : ℕ := (e ⟨x₁, 𝒜                       hx₁⟩).1
  have hy₀ : y₀ ∈ b := (e _).2
  obtain ⟨Fa, hFa, hx₀Fa, _⟩ := hadjK' x₀ x₁
    ⟨(𝒞.mp                hx₁).1.symm, a, ha, hx₀, 𝒜                       hx₁⟩
  obtain ⟨Fb, hFb, hy₀Fb, _⟩ := hadjK' y₀ y₁
    ⟨fun h => (𝒞.mp                hx₁).1 (congrArg Subtype.val (e.injective (Subtype.ext h.symm))),
     b, hb, hy₀, (e _).2⟩
  have hequ := pathEq (hconn x₀ (𝒩.mpr                  ⟨a, ha, hx₀⟩)
    y₀ (𝒩.mpr                  ⟨b, hb, hy₀⟩)) hFa hx₀Fa hFb hy₀Fb
  have hqeq : q (vertexPt K' x₀ hFa hx₀Fa) = q (vertexPt K' y₀ hFb hy₀Fb) := by
    ext w
    have hx₀y₀ : y₀ ≠ x₀ := fun h => 𝒰.mp                    hdisj hx₀ (h ▸ hy₀)
    by_cases hwa : w ∈ a
    · simp only [q, dif_pos hwa, vertexPt]
      have hwx' : (e ⟨w, hwa⟩).1 ≠ x₀ := fun h =>
        𝒰.mp                    hdisj hx₀ (h ▸ (e ⟨w, hwa⟩).2)
      have hwy' : w ≠ y₀ := fun h => 𝒰.mp                    hdisj hwa (h ▸ hy₀)
      by_cases hwx : w = x₀
      · subst hwx; have heq : (e ⟨w, hwa⟩).1 = y₀ := rfl
        rw [if_pos rfl, if_neg hwx', if_neg hwy', heq, if_pos rfl]; ring
      · have hwy : (e ⟨w, hwa⟩).1 ≠ y₀ := fun h =>
          hwx (congrArg Subtype.val (e.injective (Subtype.ext h)))
        rw [if_neg hwx, if_neg hwx', if_neg hwy', if_neg hwy]
    · by_cases hwb : w ∈ b
      · simp only [q, dif_neg hwa, if_pos hwb]
      · simp only [q, dif_neg hwa, if_neg hwb, vertexPt]
        rw [if_neg (fun (h : w = x₀) => hwa (h ▸ hx₀)), if_neg (fun (h : w = y₀) => hwb (h ▸ hy₀))]
  have hτx : τ (vertexPt K' x₀ hFa hx₀Fa) = 0 := 𝓪                  fun y hy =>
    if_neg fun (h : y = x₀) => 𝒰.mp                    hdisj hx₀ (h ▸ hy)
  have hτy : τ (vertexPt K' y₀ hFb hy₀Fb) = 1 := by simp [τ, vertexPt, hy₀]
  dsimp only [u] at hequ
  rw [hqeq, hτx, hτy] at hequ
  linarith

theorem fromStackedSphere_dichotomy {L : Facets} (hL : FromStackedSphere L) :
    ¬ HasNontrivialDoubleCover (Realization L) ∨ HasEssentialCircleMap (Realization L) := by
  cases hL with
  | sphere K hs => exact Or.inl (not_hasNontrivialDoubleCover_stackedSphere (by omega) hs)
  | handle K a b e hK hadm =>
    exact Or.inr (hasEssentialCircleMap_addHandle (isClosedPseudo3_fromStackedSphere hK) hadm)

/-! ### Section 3: Simplicial criteria for double covers and circle-map lifting -/

theorem hasNontrivialDoubleCover_of_z2Cocycle (K : Facets) (σ : ℕ → ℕ → Bool)
    (hrefl : ∀ u, σ u u = false)
    (hcoc : ∀ F ∈ K, ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, xor (σ u v) (σ v w) = σ u w)
    {v₀ v₁ v₂ : ℕ} {F₀₁ F₁₂ F₀₂ : Finset ℕ}
    (hF₀₁ : F₀₁ ∈ K) (hv₀a : v₀ ∈ F₀₁) (hv₁a : v₁ ∈ F₀₁)
    (hF₁₂ : F₁₂ ∈ K) (hv₁b : v₁ ∈ F₁₂) (hv₂b : v₂ ∈ F₁₂)
    (hF₀₂ : F₀₂ ∈ K) (hv₀c : v₀ ∈ F₀₂) (hv₂c : v₂ ∈ F₀₂)
    (hodd : xor (xor (σ v₀ v₁) (σ v₁ v₂)) (σ v₀ v₂) = true) :
    HasNontrivialDoubleCover (Realization K) := by
  have hsym : ∀ F ∈ K, ∀ u ∈ F, ∀ v ∈ F, σ u v = σ v u := by
    intro F hF u hu v hv
    have := hcoc F hF u hu v hv u hu
    rw [hrefl] at this
    revert this; cases σ u v <;> cases σ v u <;> simp
  let Raw := {x : Realization K × ℕ × Bool // 0 < x.1.1 x.2.1}
  let rel : Raw → Raw → Prop := fun x y =>
    x.1.1 = y.1.1 ∧ y.1.2.2 = xor x.1.2.2 (σ x.1.2.1 y.1.2.1)
  let hsetoid : Setoid Raw :=
    { r := rel
      iseqv :=
        { refl := fun x => ⟨rfl, by simp [hrefl]⟩
          symm := fun {x y} ⟨hp, hb⟩ => by
            rcases x.1.1.2 with ⟨F, hF, _, hF0, _⟩
            have hxF : x.1.2.1 ∈ F := by_contra fun h => (hF0 _ h ▸ x.2).false
            have hyF : y.1.2.1 ∈ F := by_contra fun h => (hF0 _ h ▸ (hp ▸ y.2)).false
            refine ⟨hp.symm, ?_⟩
            rw [hb, hsym F hF y.1.2.1 hyF x.1.2.1 hxF]
            cases x.1.2.2 <;> cases σ x.1.2.1 y.1.2.1 <;> rfl
          trans := fun {x y z} ⟨hp₁, hb₁⟩ ⟨hp₂, hb₂⟩ => by
            rcases x.1.1.2 with ⟨F, hF, _, hF0, _⟩
            have hxF : x.1.2.1 ∈ F := by_contra fun h => (hF0 _ h ▸ x.2).false
            have hyF : y.1.2.1 ∈ F := by_contra fun h => (hF0 _ h ▸ (hp₁ ▸ y.2)).false
            have hzF : z.1.2.1 ∈ F := by_contra fun h => (hF0 _ h ▸ (hp₁ ▸ hp₂ ▸ z.2)).false
            refine ⟨hp₁.trans hp₂, ?_⟩
            rw [hb₂, hb₁, 𝔬             , hcoc F hF _ hxF _ hyF _ hzF] } }
  let E := Quotient hsetoid
  let proj : E → Realization K := Quotient.lift (fun x : Raw => x.1.1) fun _ _ h => h.1
  let flpRaw : Raw → Raw := fun x => ⟨(x.1.1, x.1.2.1, !x.1.2.2), x.2⟩
  have hflpC : Continuous flpRaw := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_of_discreteTopology (f := 𝔮       )).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _
  let flp : E → E := Quotient.map flpRaw fun x y ⟨hp, hb⟩ =>
    ⟨hp, by dsimp only [flpRaw]; rw [hb]; cases x.1.2.2 <;> cases σ x.1.2.1 y.1.2.1 <;> rfl⟩
  let C : DoubleCover (Realization K) E :=
    { proj := proj
      flip := flp
      continuous_proj := continuous_quot_lift _ (continuous_fst.comp continuous_subtype_val)
      continuous_flip := continuous_quot_lift _ (continuous_quotient_mk'.comp hflpC)
      flip_invol := Quotient.ind fun x => Quotient.sound ⟨rfl, by simp [flpRaw, hrefl]⟩
      flip_ne := Quotient.ind fun x h => by
        have ⟨_, hb⟩ := Quotient.exact h
        simp [flpRaw, hrefl] at hb
      proj_flip := Quotient.ind fun _ => rfl
      proj_eq_iff := Quotient.ind₂ fun x y => by
        refine ⟨fun hp => ?_, fun h => by rcases h with h | h <;> rw [h] <;> rfl⟩
        change x.1.1 = y.1.1 at hp
        rcases x.1.1.2 with ⟨F, hF, _, hF0, _⟩
        have hxF : x.1.2.1 ∈ F := by_contra fun h => by linarith [hF0 x.1.2.1 h, x.2]
        have hyF : y.1.2.1 ∈ F := by_contra fun h => by
          have hpos : 0 < x.1.1.1 y.1.2.1 := by
            rw [congrArg (fun p : Realization K => p.1 y.1.2.1) hp]; exact y.2
          linarith [hF0 y.1.2.1 h]
        by_cases hb : y.1.2.2 = xor x.1.2.2 (σ x.1.2.1 y.1.2.1)
        · exact Or.inl (Quotient.sound (show rel x y from ⟨hp, hb⟩))
        · refine Or.inr (Quotient.sound (show rel x (flpRaw y) from ⟨hp, ?_⟩))
          dsimp only [flpRaw]
          revert hb; cases x.1.2.2 <;> cases y.1.2.2 <;> cases σ x.1.2.1 y.1.2.1 <;> simp
      locally_trivial := fun p => by
        have hex : ∃ v, 0 < p.1 v := by
          rcases p.2 with ⟨F, _, _, _, hFs⟩
          by_contra hall; push Not at hall
          have : ∑ v ∈ F, p.1 v ≤ 0 := 𝓮                 fun v _ => hall v
          linarith
        obtain ⟨v, hpv⟩ := hex
        let U : Set (Realization K) := {q | 0 < q.1 v}
        have hUo : IsOpen U := isOpen_lt continuous_const (coord_continuous K v)
        classical
        let sv : Realization K → E := fun q =>
          if hq : 0 < q.1 v then Quotient.mk hsetoid ⟨(q, v, false), hq⟩
          else Quotient.mk hsetoid ⟨(p, v, false), hpv⟩
        have hsvc : ContinuousOn sv U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : Set.domRestrict U sv = fun q : U => Quotient.mk hsetoid ⟨(q.1, v, false), q.2⟩ := by
            ext q; exact dif_pos q.2
          rw [this]
          exact continuous_quotient_mk'.comp (Continuous.subtype_mk
            (continuous_subtype_val.prodMk continuous_const) _)
        have hsvO : IsOpen (sv '' U) := by
          rw [isOpen_coinduced]
          have hpre : Quotient.mk hsetoid ⁻¹' (sv '' U) =
              {x : Raw | 0 < x.1.1.1 v ∧ x.1.2.2 = σ v x.1.2.1} := by
            ext x; simp only [𝓋               , 𝓾            , 𝓖                ]
            constructor
            · rintro ⟨q, hq, heq⟩
              rw [show sv q = Quotient.mk hsetoid ⟨(q, v, false), hq⟩ from dif_pos hq] at heq
              obtain ⟨hpq, hb⟩ := Quotient.exact heq
              exact ⟨hpq ▸ hq, by simpa using hb⟩
            · rintro ⟨hx, hb⟩
              refine ⟨x.1.1, hx, ?_⟩
              rw [show sv x.1.1 = Quotient.mk hsetoid ⟨(x.1.1, v, false), hx⟩ from dif_pos hx]
              exact Quotient.sound ⟨rfl, by simpa using hb⟩
          change IsOpen (Quotient.mk hsetoid ⁻¹' (sv '' U))
          rw [hpre]
          exact (isOpen_lt (f := fun _ : Raw => (0 : ℝ)) continuous_const
              ((coord_continuous K v).comp (continuous_fst.comp continuous_subtype_val))).inter
            ((isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage
              ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
                ((continuous_of_discreteTopology (f := fun w : ℕ => σ v w)).comp
                  (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))))
        exact ⟨U, sv, hUo, hpv, hsvc, hsvO, fun q hq => by dsimp only [sv]; rw [dif_pos (show 0 < q.1 v from hq)]; rfl⟩ }
  refine ⟨E, inferInstance, C, ?_⟩
  rintro ⟨s, hsc, hps⟩
  let mkE : ∀ (p : Realization K) (v : ℕ), 0 < p.1 v → Bool → E :=
    fun p v h b => Quotient.mk hsetoid ⟨(p, v, b), h⟩
  have vpos : ∀ {v F} (hF : F ∈ K) (hv : v ∈ F), 0 < (vertexPt K v hF hv).1 v := by
    intro v F _ _; simp [vertexPt]
  have bOf : ∀ {v F} (hF : F ∈ K) (hv : v ∈ F),
      ∃ b : Bool, s (vertexPt K v hF hv) = mkE (vertexPt K v hF hv) v (vpos hF hv) b := by
    intro v F hF hv
    rcases (C.proj_eq_iff (s (vertexPt K v hF hv))
      (mkE (vertexPt K v hF hv) v (vpos hF hv) false)).mp (hps _) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have edgeRel : ∀ {u v F} (hF : F ∈ K) (hu : u ∈ F) (hv : v ∈ F) {bu bv : Bool},
      s (vertexPt K u hF hu) = mkE _ u (vpos hF hu) bu →
      s (vertexPt K v hF hv) = mkE _ v (vpos hF hv) bv →
      bv = xor bu (σ u v) := by
    intro u v F hF hu hv bu bv hbu hbv
    by_cases huv : u = v
    · subst huv
      have : mkE _ u (vpos hF hu) bu = mkE _ u (vpos hF hv) bv := hbu.symm.trans hbv
      obtain ⟨_, hb⟩ := Quotient.exact this
      simpa [hrefl] using hb
    · let pu := vertexPt K u hF hu
      let pv := vertexPt K v hF hv
      have huS : pu ∈ simplexSet K F := fun w hw => if_neg fun (h : w = u) => hw (h ▸ hu)
      have hvS : pv ∈ simplexSet K F := fun w hw => if_neg fun (h : w = v) => hw (h ▸ hv)
      let γ : ℝ → Realization K := fun t =>
        segPt hF pu pv huS hvS (max 0 (min 1 t))
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun w => by
        have ht : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
          continuous_const.max (continuous_const.min continuous_id)
        exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)) _
      have huPos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (γ t).1 u := fun t ht => by
        have hm : max (0 : ℝ) (min 1 t) = t := by
          rw [min_eq_right (by linarith [ht.2]), max_eq_right ht.1]
        change (1 - max 0 (min 1 t)) * (if u = u then (1 : ℝ) else 0) + max 0 (min 1 t) * (if u = v then 1 else 0) > 0
        rw [hm, if_pos rfl, if_neg huv]; linarith [ht.2]
      have hvPos : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < (γ t).1 v := fun t ht => by
        have hm : max (0 : ℝ) (min 1 t) = t := by
          rw [min_eq_right ht.2, max_eq_right (by linarith [ht.1])]
        change (1 - max 0 (min 1 t)) * (if v = u then (1 : ℝ) else 0) + max 0 (min 1 t) * (if v = v then 1 else 0) > 0
        rw [hm, if_neg (Ne.symm huv), if_pos rfl]; linarith [ht.1]
      classical
      let su : ℝ → E := fun t =>
        if h : t ∈ Set.Icc (0 : ℝ) (1 / 2) then mkE (γ t) u (huPos t h) bu
        else mkE pu u (vpos hF hu) bu
      have hsuc : ContinuousOn su (Set.Icc 0 (1 / 2)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Set.Icc (0 : ℝ) (1 / 2)).domRestrict su =
            fun t => Quotient.mk hsetoid ⟨(γ t.1, u, bu), huPos t.1 t.2⟩ := by
          ext t; exact dif_pos t.2
        rw [this]
        exact continuous_quotient_mk'.comp (Continuous.subtype_mk
          ((hγc.comp continuous_subtype_val).prodMk continuous_const) _)
      have heqU := C.sections_eq_of_preconnected isPreconnected_Icc (f := γ)
        (hsc.comp hγc).continuousOn hsuc
        (fun t _ => hps (γ t)) (fun t ht => by dsimp only [su]; rw [dif_pos ht]; rfl)
        (y₀ := 0) ⟨le_rfl, by norm_num⟩ (by
          have hγ0 : γ 0 = pu := by ext w; simp [γ, segPt]
          dsimp only [su]; rw [dif_pos ⟨le_rfl, by norm_num⟩]
          simpa [hγ0] using hbu) (1 / 2) ⟨by norm_num, le_rfl⟩
      let sv : ℝ → E := fun t =>
        if h : t ∈ Set.Icc (1 / 2 : ℝ) 1 then mkE (γ t) v (hvPos t h) bv
        else mkE pv v (vpos hF hv) bv
      have hsvc : ContinuousOn sv (Set.Icc (1 / 2) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Set.Icc (1 / 2 : ℝ) 1).domRestrict sv =
            fun t => Quotient.mk hsetoid ⟨(γ t.1, v, bv), hvPos t.1 t.2⟩ := by
          ext t; exact dif_pos t.2
        rw [this]
        exact continuous_quotient_mk'.comp (Continuous.subtype_mk
          ((hγc.comp continuous_subtype_val).prodMk continuous_const) _)
      have heqV := C.sections_eq_of_preconnected isPreconnected_Icc (f := γ)
        (hsc.comp hγc).continuousOn hsvc
        (fun t _ => hps (γ t)) (fun t ht => by dsimp only [sv]; rw [dif_pos ht]; rfl)
        (y₀ := 1) ⟨by norm_num, le_rfl⟩ (by
          have hγ1 : γ 1 = pv := by ext w; simp [γ, segPt]
          dsimp only [sv]; rw [dif_pos ⟨by norm_num, le_rfl⟩]
          simpa [hγ1] using hbv) (1 / 2) ⟨le_rfl, by norm_num⟩
      dsimp only [su] at heqU; rw [dif_pos ⟨by norm_num, le_rfl⟩] at heqU
      dsimp only [sv] at heqV; rw [dif_pos ⟨le_rfl, by norm_num⟩] at heqV
      exact (Quotient.exact (heqU.symm.trans heqV)).2
  obtain ⟨b₀, hb₀⟩ := bOf hF₀₁ hv₀a
  obtain ⟨b₁, hb₁⟩ := bOf hF₀₁ hv₁a
  obtain ⟨b₂, hb₂⟩ := bOf hF₁₂ hv₂b
  have samePt : ∀ {v Fa Fb} (hFa : Fa ∈ K) (hva : v ∈ Fa) (hFb : Fb ∈ K) (hvb : v ∈ Fb) (b : Bool),
      s (vertexPt K v hFa hva) = mkE _ v (vpos hFa hva) b →
      s (vertexPt K v hFb hvb) = mkE _ v (vpos hFb hvb) b := by
    intro v Fa Fb hFa hva hFb hvb b h
    have hp : vertexPt K v hFa hva = vertexPt K v hFb hvb := by ext; rfl
    simpa [hp] using h
  have r01 := edgeRel hF₀₁ hv₀a hv₁a hb₀ hb₁
  have r12 := edgeRel hF₁₂ hv₁b hv₂b (samePt hF₀₁ hv₁a hF₁₂ hv₁b b₁ hb₁) hb₂
  have r02 := edgeRel hF₀₂ hv₀c hv₂c (samePt hF₀₁ hv₀a hF₀₂ hv₀c b₀ hb₀)
    (samePt hF₁₂ hv₂b hF₀₂ hv₂c b₂ hb₂)
  revert r01 r12 r02 hodd
  cases b₀ <;> cases b₁ <;> cases b₂ <;>
    cases σ v₀ v₁ <;> cases σ v₁ v₂ <;> cases σ v₀ v₂ <;> simp

def HasTrivialZ1 (K : Facets) : Prop :=
  ∀ z : ℕ → ℕ → ℤ,
    (∀ F ∈ K, ∀ u ∈ F, ∀ v ∈ F, z u v = - z v u) →
    (∀ F ∈ K, ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F, z u v + z v w = z u w) →
    ∃ φ : ℕ → ℤ, ∀ F ∈ K, ∀ u ∈ F, ∀ v ∈ F, z u v = φ v - φ u

theorem not_hasEssentialCircleMap_of_hasTrivialZ1 (K : Facets) (hK : HasTrivialZ1 K) :
    ¬ HasEssentialCircleMap (Realization K) := by
  rintro ⟨f, hfc, hno⟩
  classical
  have hlift : ∀ F ∈ K, ∃ g : Realization K → ℝ,
      ContinuousOn g (simplexSet K F) ∧
      ∀ p ∈ simplexSet K F, (g p : AddCircle (1 : ℝ)) = f p := by
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · refine ⟨fun _ => 0, continuousOn_const, fun p hp => ?_⟩
      have := sum_on_simplexSet hp; simp at this
    · refine lift_addCircle_of_contractible (isCompact_simplexSet K hF)
        (a₀ := vertexPt K v₀ hF hv₀) (fun w hw => if_neg fun (h : w = v₀) => hw (h ▸ hv₀))
        (continuousOn_simplexContract K hF hv₀)
        (fun p hp => by ext w; unfold simplexContract; dsimp only [vertexPt]; rw [dif_pos hp]; simp)
        (fun p hp => by ext w; unfold simplexContract; dsimp only; rw [dif_pos hp]; simp)
        hfc.continuousOn (fun t _ p hp w hw => by
          unfold simplexContract; dsimp only; rw [dif_pos hp]; dsimp only
          rw [if_neg (fun (h : w = v₀) => hw (h ▸ hv₀)), hp w hw]; ring)
  choose gF hgFc hgFp using fun F : {F // F ∈ K} => hlift F.1 F.2
  -- Choose base real lift c(v) for each vertex v
  let c : ℕ → ℝ := fun v =>
    if hv : ∃ F ∈ K, v ∈ F then
      Classical.choose (QuotientAddGroup.mk_surjective
        (f (vertexPt K v hv.choose_spec.1 hv.choose_spec.2)))
    else 0
  have hc : ∀ {F} (hF : F ∈ K) {v} (hv : v ∈ F),
      (c v : AddCircle (1 : ℝ)) = f (vertexPt K v hF hv) := by
    intro F hF v hv
    have hex : ∃ G ∈ K, v ∈ G := ⟨F, hF, hv⟩
    have hp : vertexPt K v hex.choose_spec.1 hex.choose_spec.2 =
        vertexPt K v hF hv := by ext; rfl
    dsimp only [c]; rw [dif_pos hex, ← hp]
    exact Classical.choose_spec (QuotientAddGroup.mk_surjective _)
  have hdiffInt : ∀ (F : {F // F ∈ K}) {u} (hu : u ∈ F.1),
      ∃ k : ℤ, gF F (vertexPt K u F.2 hu) - c u = k := by
    intro F u hu
    refine (coe_addCircle_one_eq_zero_iff _).mp ?_
    rw [QuotientAddGroup.mk_sub,
      hgFp F _ (fun w hw => if_neg fun h => hw (by rw [h]; exact hu)), hc F.2 hu, sub_self]
  have hedgeIndep : ∀ (F₁ F₂ : {F // F ∈ K}) {u v}
      (hu₁ : u ∈ F₁.1) (hv₁ : v ∈ F₁.1) (hu₂ : u ∈ F₂.1) (hv₂ : v ∈ F₂.1),
      gF F₁ (vertexPt K v F₁.2 hv₁) - gF F₁ (vertexPt K u F₁.2 hu₁) =
      gF F₂ (vertexPt K v F₂.2 hv₂) - gF F₂ (vertexPt K u F₂.2 hu₂) := by
    intro F₁ F₂ u v hu₁ hv₁ hu₂ hv₂
    let pu := vertexPt K u F₁.2 hu₁
    let pv := vertexPt K v F₁.2 hv₁
    have huS₁ : pu ∈ simplexSet K F₁.1 := fun w hw => if_neg fun h => hw (by rw [h]; exact hu₁)
    have hvS₁ : pv ∈ simplexSet K F₁.1 := fun w hw => if_neg fun h => hw (by rw [h]; exact hv₁)
    let γ : ℝ → Realization K := fun t =>
      segPt F₁.2 pu pv huS₁ hvS₁ (max 0 (min 1 t))
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun w => by
      have ht : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)) _
    have hγS₁ : ∀ t : ℝ, γ t ∈ simplexSet K F₁.1 := fun t w hw => by
      simp [γ, segPt, huS₁ w hw, hvS₁ w hw]
    have hγS₂ : ∀ t : ℝ, γ t ∈ simplexSet K F₂.1 := fun t w hw => by
      have h1 : pu.1 w = 0 := if_neg fun (h : w = u) => hw (h ▸ hu₂)
      have h2 : pv.1 w = 0 := if_neg fun (h : w = v) => hw (h ▸ hv₂)
      simp [γ, segPt, h1, h2]
    have heq := real_const_of_coe_zero_of_preconnected isPreconnected_Icc
      (u := fun t => gF F₁ (γ t) - gF F₂ (γ t))
      (((hgFc F₁).comp hγc.continuousOn fun t _ => hγS₁ t).sub
        ((hgFc F₂).comp hγc.continuousOn fun t _ => hγS₂ t))
      (fun t _ => by
        show ((gF F₁ (γ t) - gF F₂ (γ t) : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [QuotientAddGroup.mk_sub, hgFp F₁ _ (hγS₁ t), hgFp F₂ _ (hγS₂ t), sub_self])
      (𝓆.mpr                zero_le_one) (𝓂.mpr                 zero_le_one)
    have hγ0 : γ 0 = pu := by ext w; simp [γ, segPt]
    have hγ1 : γ 1 = pv := by ext w; simp [γ, segPt]
    have hpu₂ : vertexPt K u F₂.2 hu₂ = pu := by ext; rfl
    have hpv₂ : vertexPt K v F₂.2 hv₂ = pv := by ext; rfl
    rw [hγ0, hγ1] at heq; rw [hpu₂, hpv₂]; linarith
  let z : ℕ → ℕ → ℤ := fun u v =>
    if h : ∃ F : {F // F ∈ K}, u ∈ F.1 ∧ v ∈ F.1 then
      let F := Classical.choose h
      have hspec := Classical.choose_spec h
      Classical.choose (hdiffInt F hspec.2) - Classical.choose (hdiffInt F hspec.1)
    else 0
  have hz_eq : ∀ (F : {F // F ∈ K}) {u v} (hu : u ∈ F.1) (hv : v ∈ F.1),
      (z u v : ℝ) = (gF F (vertexPt K v F.2 hv) - c v) -
        (gF F (vertexPt K u F.2 hu) - c u) := by
    intro F u v hu hv
    have hex : ∃ G : {G // G ∈ K}, u ∈ G.1 ∧ v ∈ G.1 := ⟨F, hu, hv⟩
    let G := Classical.choose hex
    have hG := Classical.choose_spec hex
    have h1 := Classical.choose_spec (hdiffInt G hG.2)
    have h2 := Classical.choose_spec (hdiffInt G hG.1)
    have hind := hedgeIndep G F hG.1 hG.2 hu hv
    have hcast : (z u v : ℝ) =
        ((Classical.choose (hdiffInt G hG.2) : ℤ) : ℝ) - ((Classical.choose (hdiffInt G hG.1) : ℤ) : ℝ) := by
      dsimp only [z]; rw [dif_pos hex]; push_cast; rfl
    linarith
  obtain ⟨φ, hφ⟩ := hK z
    (fun F hF u hu v hv => by
      have : (z u v : ℝ) = -(z v u : ℝ) := by
        rw [hz_eq ⟨F, hF⟩ hu hv, hz_eq ⟨F, hF⟩ hv hu]; ring
      exact_mod_cast this)
    (fun F hF u hu v hv w hw => by
      have : (z u v : ℝ) + z v w = z u w := by
        rw [hz_eq ⟨F, hF⟩ hu hv, hz_eq ⟨F, hF⟩ hv hw, hz_eq ⟨F, hF⟩ hu hw]; ring
      exact_mod_cast this)
  let c' : ℕ → ℝ := fun v => c v + φ v
  let gHat : ∀ F : {F // F ∈ K}, Realization K → ℝ := fun F p =>
    if hne : F.1.Nonempty then
      let v₀ := Classical.choose hne
      gF F p - (gF F (vertexPt K v₀ F.2 (Classical.choose_spec hne)) - c' v₀)
    else 0
  have hgHat_v : ∀ (F : {F // F ∈ K}) {v} (hv : v ∈ F.1),
      gHat F (vertexPt K v F.2 hv) = c' v := by
    intro F v hv
    have hne : F.1.Nonempty := ⟨v, hv⟩
    let v₀ := Classical.choose hne
    have hv₀ : v₀ ∈ F.1 := Classical.choose_spec hne
    have hz0 := hz_eq F hv₀ hv
    have hφ0 : (z v₀ v : ℝ) = (φ v : ℝ) - φ v₀ := by exact_mod_cast hφ F.1 F.2 v₀ hv₀ v hv
    dsimp only [gHat, c']; rw [dif_pos hne]; change gF F _ - (gF F (vertexPt K v₀ F.2 hv₀) - _) = _
    linarith
  have hgHat_p : ∀ (F : {F // F ∈ K}) {p}, p ∈ simplexSet K F.1 →
      (gHat F p : AddCircle (1 : ℝ)) = f p := by
    intro F p hp
    rcases F.1.eq_empty_or_nonempty with he | hne
    · exfalso; have := sum_on_simplexSet hp; simp [he] at this
    · let v₀ := Classical.choose hne
      have hv₀ : v₀ ∈ F.1 := Classical.choose_spec hne
      obtain ⟨k, hk⟩ := hdiffInt F hv₀
      dsimp only [gHat]; rw [dif_pos hne]
      have hshift : gF F (vertexPt K v₀ F.2 hv₀) - c' v₀ = ((k - φ v₀ : ℤ) : ℝ) := by
        dsimp only [c']; push_cast; linarith
      change ((gF F p - (gF F (vertexPt K v₀ F.2 hv₀) - c' v₀) : ℝ) : AddCircle (1 : ℝ)) = f p
      rw [hshift, QuotientAddGroup.mk_sub, hgFp F p hp,
        (coe_addCircle_one_eq_zero_iff _).mpr ⟨k - φ v₀, rfl⟩, sub_zero]
  have hgHat_ag : ∀ (F₁ F₂ : {F // F ∈ K}) {p},
      p ∈ simplexSet K F₁.1 → p ∈ simplexSet K F₂.1 → gHat F₁ p = gHat F₂ p := by
    intro F₁ F₂ p hp₁ hp₂
    have hex : ∃ v, 0 < p.1 v := by
      by_contra hall; push Not at hall
      have := sum_on_simplexSet hp₁
      linarith [𝓮                 (s := F₁.1) fun v _ => hall v]
    obtain ⟨v, hpv⟩ := hex
    have hv₁ : v ∈ F₁.1 := by_contra fun h => (hp₁ v h ▸ hpv).false
    have hv₂ : v ∈ F₂.1 := by_contra fun h => (hp₂ v h ▸ hpv).false
    let pv := vertexPt K v F₁.2 hv₁
    have hvS₁ : pv ∈ simplexSet K F₁.1 := fun w hw => if_neg fun h => hw (by rw [h]; exact hv₁)
    let γ : ℝ → Realization K := fun t =>
      segPt F₁.2 pv p hvS₁ hp₁ (max 0 (min 1 t))
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun w => by
      have ht : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)) _
    have hγS₁ : ∀ t, γ t ∈ simplexSet K F₁.1 := fun t w hw => by
      simp [γ, segPt, hvS₁ w hw, hp₁ w hw]
    have hγS₂ : ∀ t, γ t ∈ simplexSet K F₂.1 := fun t w hw => by
      have : pv.1 w = 0 := if_neg fun (h : w = v) => hw (h ▸ hv₂)
      simp [γ, segPt, this, hp₂ w hw]
    have hFc : ∀ F : {F // F ∈ K}, ContinuousOn (gHat F) (simplexSet K F.1) := fun F => by
      dsimp only [gHat]; split_ifs
      · exact (hgFc F).sub continuousOn_const
      · exact continuousOn_const
    have h01 := real_const_of_coe_zero_of_preconnected isPreconnected_Icc
      (u := fun t => gHat F₁ (γ t) - gHat F₂ (γ t))
      (((hFc F₁).comp hγc.continuousOn fun t _ => hγS₁ t).sub
        ((hFc F₂).comp hγc.continuousOn fun t _ => hγS₂ t))
      (fun t _ => by
        show ((gHat F₁ (γ t) - gHat F₂ (γ t) : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [QuotientAddGroup.mk_sub, hgHat_p F₁ (hγS₁ t), hgHat_p F₂ (hγS₂ t), sub_self])
      (𝓆.mpr                zero_le_one) (𝓂.mpr                 zero_le_one)
    have hγ0 : γ 0 = pv := by ext w; simp [γ, segPt]
    have hγ1 : γ 1 = p := by ext w; simp [γ, segPt]
    have hpv₂ : pv = vertexPt K v F₂.2 hv₂ := by ext; rfl
    rw [hγ0, hγ1, hgHat_v F₁ hv₁] at h01
    rw [hpv₂, hgHat_v F₂ hv₂, sub_self] at h01
    linarith
  have hmemF : ∀ p : Realization K, ∃ F : {F // F ∈ K}, p ∈ simplexSet K F.1 := fun p => by
    rcases p.2 with ⟨F, hF, _, h0, _⟩; exact ⟨⟨F, hF⟩, h0⟩
  let g : Realization K → ℝ := fun p => gHat (Classical.choose (hmemF p)) p
  have hgeq : ∀ (F : {F // F ∈ K}) {p}, p ∈ simplexSet K F.1 → g p = gHat F p :=
    fun F {p} hp => hgHat_ag _ F (Classical.choose_spec (hmemF p)) hp
  have hgc : Continuous g := by
    rw [continuous_iff_isClosed]
    intro C hC
    have : g ⁻¹' C = ⋃ F : {F // F ∈ K}, simplexSet K F.1 ∩ gHat F ⁻¹' C := by
      ext p; simp only [𝓋               , 𝒳             , 𝓗                ]
      refine ⟨fun hp => ?_, fun ⟨F, hpF, hpC⟩ => by rwa [hgeq F hpF]⟩
      obtain ⟨F, hpF⟩ := hmemF p
      exact ⟨F, hpF, by rwa [← hgeq F hpF]⟩
    rw [this]
    have : Finite {F // F ∈ K} := 𝔗                   K
    refine isClosed_iUnion_of_finite fun F => ?_
    have hFc : ContinuousOn (gHat F) (simplexSet K F.1) := by
      dsimp only [gHat]; split_ifs
      · exact (hgFc F).sub continuousOn_const
      · exact continuousOn_const
    obtain ⟨Z, hZ, hSZ⟩ := continuousOn_iff_isClosed.mp hFc C hC
    rw [𝓎             , hSZ]
    exact hZ.inter (isClosed_simplexSet K F.1)
  exact hno ⟨g, hgc, fun p => hgHat_p _ (Classical.choose_spec (hmemF p))⟩


-- ============================================================================
-- Section 4. The 18-vertex locally stacked triangulation K18 of RP^3
-- ============================================================================

lemma connectedSpace_of_star (K : Facets) (v₀ : ℕ) {F₀ : Finset ℕ}
    (hF₀ : F₀ ∈ K) (hv₀ : v₀ ∈ F₀)
    (hstar : ∀ v ∈ vertices K, v = v₀ ∨ ∃ F ∈ K, v₀ ∈ F ∧ v ∈ F) :
    ConnectedSpace (Realization K) := by
  let p₀ : Realization K := vertexPt K v₀ hF₀ hv₀
  have joinIn : ∀ {F : Finset ℕ} (hF : F ∈ K) {p q : Realization K},
      p ∈ simplexSet K F → q ∈ simplexSet K F → Joined p q := by
    intro F hF p q hp hq
    let f : unitInterval → Realization K := fun t =>
      ⟨fun w => (1 - (t : ℝ)) * p.1 w + (t : ℝ) * q.1 w, F, hF,
        fun w => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (coord_nonneg p w))
          (mul_nonneg t.2.1 (coord_nonneg q w)),
        fun w hw => by simp [hp w hw, hq w hw],
        by
          simp only [𝒿                     , ← 𝓑             ,
            sum_on_simplexSet hp, sum_on_simplexSet hq]; ring⟩
    refine ⟨{ toFun := f
              continuous_toFun := Continuous.subtype_mk (continuous_pi fun w =>
                ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  (continuous_subtype_val.mul continuous_const)) _
              source' := by ext w; change (1 - (0 : ℝ)) * p.1 w + (0 : ℝ) * q.1 w = p.1 w; ring
              target' := by ext w; change (1 - (1 : ℝ)) * p.1 w + (1 : ℝ) * q.1 w = q.1 w; ring }⟩
  have hpc : PathConnectedSpace (Realization K) :=
    { nonempty := ⟨p₀⟩
      joined := by
        have toBase : ∀ p : Realization K, Joined p₀ p := fun p => by
          rcases p.2 with ⟨F, hF, _, hF0, hFs⟩
          obtain ⟨v, hvF⟩ : F.Nonempty := 𝔑                           fun he => by
            simp [he] at hFs
          have hpv : Joined (vertexPt K v hF hvF) p :=
            joinIn hF (fun w hw => if_neg fun (h : w = v) => hw (h ▸ hvF)) hF0
          rcases hstar v (𝒩.mpr                  ⟨F, hF, hvF⟩) with rfl | ⟨G, hG, h0G, hvG⟩
          · have heq : p₀ = vertexPt K v hF hvF := by ext w; rfl
            exact heq ▸ hpv
          · have h1 : Joined (vertexPt K v₀ hG h0G) (vertexPt K v hG hvG) :=
              joinIn hG (fun w hw => if_neg fun (h : w = v₀) => hw (h ▸ h0G))
                (fun w hw => if_neg fun (h : w = v) => hw (h ▸ hvG))
            have he1 : vertexPt K v₀ hG h0G = p₀ := by ext w; rfl
            have he2 : vertexPt K v hG hvG = vertexPt K v hF hvF := by ext w; rfl
            exact (he1 ▸ he2 ▸ h1).trans hpv
        exact fun p q => (toBase p).symm.trans (toBase q) }
  infer_instance

abbrev Tri := ℕ × ℕ × ℕ
abbrev Tet := ℕ × ℕ × ℕ × ℕ

def mkTri (t : Tri) : Finset ℕ := {t.1, t.2.1, t.2.2}
def mkTet (t : Tet) : Finset ℕ := {t.1, t.2.1, t.2.2.1, t.2.2.2}

def okTri (t : Tri) : Bool := decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)
def okTet (t : Tet) : Bool :=
  Nat.blt t.1 t.2.1 && Nat.blt t.2.1 t.2.2.1 && Nat.blt t.2.2.1 t.2.2.2 && Nat.blt t.2.2.2 18

lemma okTet_iff (t : Tet) : okTet t = true ↔
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.2.2.2 < 18 := by
  simp only [okTet, 𝒹               , 𝔁         , and_assoc]

def sort3 (a b c : ℕ) : Tri :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

lemma mkTri_sort3 (a b c : ℕ) : mkTri (sort3 a b c) = {a, b, c} := by
  unfold sort3 mkTri
  split_ifs <;> (ext x; simp only [𝒪                , 𝒯                   ]; try omega)

lemma okTri_sort3 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    okTri (sort3 a b c) = true := by
  unfold sort3 okTri
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

lemma mkTri_inj {s t : Tri} (hs : okTri s = true) (ht : okTri t = true)
    (heq : mkTri s = mkTri t) : s = t := by
  rcases s with ⟨a₁, b₁, c₁⟩; rcases t with ⟨a₂, b₂, c₂⟩
  simp only [okTri, decide_eq_true_eq] at hs ht
  have mem : ∀ x, x = a₁ ∨ x = b₁ ∨ x = c₁ ↔ x = a₂ ∨ x = b₂ ∨ x = c₂ := fun x => by
    simpa [mkTri, 𝒪                , 𝒯                   ] using 𝔘.mp              heq x
  have h1 := (mem a₁).mp (Or.inl rfl)
  have h2 := (mem b₁).mp (Or.inr (Or.inl rfl))
  have h3 := (mem c₁).mp (Or.inr (Or.inr rfl))
  have h4 := (mem a₂).mpr (Or.inl rfl)
  have h5 := (mem b₂).mpr (Or.inr (Or.inl rfl))
  have h6 := (mem c₂).mpr (Or.inr (Or.inr rfl))
  have ea : a₁ = a₂ := by omega
  have eb : b₁ = b₂ := by omega
  have ec : c₁ = c₂ := by omega
  simp [ea, eb, ec]

def trisToFacets (ts : List Tri) : Facets := (ts.map mkTri).toFinset

def subdivList (ts : List Tri) (f : Tri) (w : ℕ) : List Tri :=
  ts.filter (fun t => !(t == f)) ++
    [sort3 w f.2.1 f.2.2, sort3 w f.1 f.2.2, sort3 w f.1 f.2.1]

def runStack : List Tri → List (Tri × ℕ) → Option (List Tri)
  | cur, [] => some cur
  | cur, (f, w) :: rest =>
    if cur.elem f && cur.all (fun t => !(w == t.1) && !(w == t.2.1) && !(w == t.2.2)) then
      runStack (subdivList cur f w) rest
    else none

def checkStack (b : Tet) (ops : List (Tri × ℕ)) (target : List Tri) : Bool :=
  if Nat.blt b.1 b.2.1 && Nat.blt b.2.1 b.2.2.1 && Nat.blt b.2.2.1 b.2.2.2 then
    let init : List Tri :=
      [(b.2.1, b.2.2.1, b.2.2.2), (b.1, b.2.2.1, b.2.2.2),
       (b.1, b.2.1, b.2.2.2), (b.1, b.2.1, b.2.2.1)]
    match runStack init ops with
    | none => false
    | some fin => fin.all (fun t => target.elem t) && target.all (fun t => fin.elem t)
  else false

lemma stackedSphere_runStack :
    ∀ (ops : List (Tri × ℕ)) (cur fin : List Tri),
      (∀ t ∈ cur, okTri t = true) →
      StackedSphere 2 (trisToFacets cur) →
      runStack cur ops = some fin →
      StackedSphere 2 (trisToFacets fin)
  | [], cur, fin, _, hst, hrun => by
    simp only [runStack, 𝒻                ] at hrun; exact hrun ▸ hst
  | (f, w) :: rest, cur, fin, hok, hst, hrun => by
    simp only [runStack] at hrun
    split_ifs at hrun with hcond
    · simp only [𝒹               , 𝓚               , decide_eq_true_eq, 𝒵               ,
        𝓔                , beq_eq_false_iff_ne, ne_eq] at hcond
      rcases hcond with ⟨hfmem, hfresh⟩
      have hfok : okTri f = true := hok f hfmem
      have hfok' : f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
        simpa [okTri, decide_eq_true_eq] using hfok
      have ⟨⟨hwf1, hwf2⟩, hwf3⟩ := hfresh f hfmem
      have hok' : ∀ t ∈ subdivList cur f w, okTri t = true := by
        intro t ht
        simp only [subdivList, 𝔨              , 𝓹              , 𝓔                ,
          beq_eq_false_iff_ne, ne_eq, 𝓠            , 𝓘               , or_false] at ht
        rcases ht with ⟨htc, _⟩ | rfl | rfl | rfl
        · exact hok t htc
        · exact okTri_sort3 hwf2 hwf3 (by omega)
        · exact okTri_sort3 hwf1 hwf3 (by omega)
        · exact okTri_sort3 hwf1 hwf2 (by omega)
      have hFace : mkTri f ∈ trisToFacets cur :=
        𝒲.mpr                 (𝒶.mpr            ⟨f, hfmem, rfl⟩)
      have hNotVert : w ∉ vertices (trisToFacets cur) := by
        intro hw
        rcases 𝒩.mp                  hw with ⟨F, hF, hwF⟩
        rcases 𝒶.mp            (𝒲.mp                 hF) with ⟨t, htc, rfl⟩
        have ⟨⟨hwt1, hwt2⟩, hwt3⟩ := hfresh t htc
        simp only [id, mkTri, 𝒪                , 𝒯                   ] at hwF
        rcases hwF with rfl | rfl | rfl
        · exact hwt1 rfl
        · exact hwt2 rfl
        · exact hwt3 rfl
      have hEq : trisToFacets (subdivList cur f w) =
          subdivideFacet (trisToFacets cur) (mkTri f) w := by
        ext F
        simp only [trisToFacets, subdivList, subdivideFacet, 𝔩              , 𝔣                   ,
          𝒴               , 𝒞               , 𝒲                , 𝒶           , 𝓹              ,
          𝓔                , beq_eq_false_iff_ne, ne_eq, 𝒢               ]
        constructor
        · rintro (⟨t, ⟨htc, htf⟩, rfl⟩ | hnew)
          · left
            exact ⟨fun he => htf (mkTri_inj (hok t htc) hfok he), t, htc, rfl⟩
          · right
            rcases f with ⟨a, b, c⟩
            dsimp only at hfok' hnew
            simp only [𝓠            , 𝓘               , or_false] at hnew
            rcases hnew with ⟨_, rfl | rfl | rfl, rfl⟩
            · refine ⟨a, by simp [mkTri], ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
            · refine ⟨b, by simp [mkTri], ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
            · refine ⟨c, by simp [mkTri], ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
        · rintro (⟨hFne, t, htc, rfl⟩ | ⟨u, hu, rfl⟩)
          · left; exact ⟨t, ⟨htc, fun he => hFne (he ▸ rfl)⟩, rfl⟩
          · right
            rcases f with ⟨a, b, c⟩; dsimp only at hfok'
            simp only [mkTri, 𝒪                , 𝒯                   ] at hu
            rcases hu with rfl | rfl | rfl
            · refine ⟨sort3 w b c, by simp, ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
            · refine ⟨sort3 w a c, by simp, ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
            · refine ⟨sort3 w a b, by simp, ?_⟩; rw [mkTri_sort3]; ext x
              simp only [mkTri, 𝒪                , 𝒞               , 𝒯                   ]; omega
      have hst' : StackedSphere 2 (trisToFacets (subdivList cur f w)) :=
        by rw [hEq]; exact StackedSphere.stack _ _ _ hst hFace hNotVert
      exact stackedSphere_runStack rest _ fin hok' hst' hrun

lemma stackedSphere_of_checkStack {b : Tet} {ops : List (Tri × ℕ)} {target : List Tri}
    (h : checkStack b ops target = true) :
    StackedSphere 2 (trisToFacets target) := by
  rcases b with ⟨a, c, d, e⟩
  unfold checkStack at h; dsimp only at h
  split_ifs at h with hlt
  · simp only [𝒹               , 𝔁         ] at hlt
    let init : List Tri := [(c, d, e), (a, d, e), (a, c, e), (a, c, d)]
    have hok0 : ∀ t ∈ init, okTri t = true := by
      intro t ht
      simp only [init, 𝓠            , 𝓘               , or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> (simp only [okTri, decide_eq_true_eq]; omega)
    have hcard : ({a, c, d, e} : Finset ℕ).card = 2 + 2 := by
      rw [𝒦                            (by simp; omega),
        𝒦                            (by simp; omega),
        𝒦                            (by simp; omega), 𝓁                    ]
    have hinit : trisToFacets init = simplexBoundary {a, c, d, e} := by
      ext F
      simp only [init, trisToFacets, simplexBoundary, 𝔪       , 𝔢                 ,
        𝔡                , 𝒪                , 𝔐                  , or_false, 𝒢               ]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨a, by simp, ?_⟩; ext x; simp [mkTri]; omega
        · refine ⟨c, by simp, ?_⟩; ext x; simp [mkTri]; omega
        · refine ⟨d, by simp, ?_⟩; ext x; simp [mkTri]; omega
        · refine ⟨e, by simp, ?_⟩; ext x; simp [mkTri]; omega
      · rintro ⟨u, hu, rfl⟩
        simp only [𝒯                   ] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · left; ext x; simp [mkTri]; omega
        · right; left; ext x; simp [mkTri]; omega
        · right; right; left; ext x; simp [mkTri]; omega
        · right; right; right; ext x; simp [mkTri]; omega
    have hst0 : StackedSphere 2 (trisToFacets init) :=
      by rw [hinit]; exact StackedSphere.boundary _ hcard
    cases hrun : runStack init ops with
    | none => simp [init, hrun] at h
    | some fin =>
      simp only [init, hrun, 𝒹               , 𝒵               , 𝓚               , decide_eq_true_eq] at h
      have hstFin := stackedSphere_runStack ops init fin hok0 hst0 hrun
      have heq : trisToFacets target = trisToFacets fin := by
        ext F; simp only [trisToFacets, 𝒲                , 𝒶           ]
        exact ⟨fun ⟨t, ht, hF⟩ => ⟨t, h.2 t ht, hF⟩, fun ⟨t, ht, hF⟩ => ⟨t, h.1 t ht, hF⟩⟩
      exact heq ▸ hstFin

def linkList (ts : List Tet) (v : ℕ) : List Tri :=
  ts.filterMap fun t =>
    if v = t.1 then some (t.2.1, t.2.2.1, t.2.2.2)
    else if v = t.2.1 then some (t.1, t.2.2.1, t.2.2.2)
    else if v = t.2.2.1 then some (t.1, t.2.1, t.2.2.2)
    else if v = t.2.2.2 then some (t.1, t.2.1, t.2.2.1)
    else none

lemma linkFacets_eq_trisToFacets (ts : List Tet) (hok : ts.all okTet = true) (v : ℕ) :
    linkFacets (ts.map mkTet).toFinset v = trisToFacets (linkList ts v) := by
  rw [𝒵               ] at hok
  ext F
  simp only [linkFacets, trisToFacets, linkList, 𝒢               , 𝓏                ,
    𝒲                , 𝒶           , 𝔤                 ]
  constructor
  · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hv⟩, rfl⟩
    rcases t with ⟨a, b, c, d⟩
    have hlt : a < b ∧ b < c ∧ c < d ∧ d < 18 := (okTet_iff _).mp (hok _ ht)
    simp only [mkTet, 𝒪                , 𝒯                   ] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨(b, c, d), ⟨(v, b, c, d), ht, by simp⟩, ?_⟩; ext x; simp [mkTri, mkTet]; omega
    · refine ⟨(a, c, d), ⟨(a, v, c, d), ht, by dsimp only; rw [if_neg (by omega), if_pos rfl]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
    · refine ⟨(a, b, d), ⟨(a, b, v, d), ht, by
        dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
    · refine ⟨(a, b, c), ⟨(a, b, c, v), ht, by
        dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
  · rintro ⟨r, ⟨⟨a, b, c, d⟩, ht, hfm⟩, rfl⟩
    have hlt : a < b ∧ b < c ∧ c < d ∧ d < 18 := (okTet_iff _).mp (hok _ ht)
    dsimp only at hfm
    split_ifs at hfm with h1 h2 h3 h4 <;> simp only [𝒻                ] at hfm <;> rw [← hfm]
    · refine ⟨mkTet (a, b, c, d), ⟨⟨(a, b, c, d), ht, rfl⟩, by simp [mkTet, h1]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
    · refine ⟨mkTet (a, b, c, d), ⟨⟨(a, b, c, d), ht, rfl⟩, by simp [mkTet, h2]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
    · refine ⟨mkTet (a, b, c, d), ⟨⟨(a, b, c, d), ht, rfl⟩, by simp [mkTet, h3]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega
    · refine ⟨mkTet (a, b, c, d), ⟨⟨(a, b, c, d), ht, rfl⟩, by simp [mkTet, h4]⟩, ?_⟩
      ext x; simp [mkTri, mkTet]; omega

def k18C0 : List Tet := [
  (0, 1, 5, 9), (0, 1, 5, 16), (0, 1, 9, 13), (0, 1, 13, 16), (0, 2, 7, 13),
  (0, 2, 7, 15), (0, 2, 9, 13), (0, 2, 9, 15), (0, 3, 12, 16), (0, 3, 12, 17),
  (0, 3, 16, 17), (0, 4, 6, 9), (0, 4, 6, 17), (0, 4, 9, 10), (0, 4, 10, 17),
  (0, 5, 9, 16), (0, 6, 8, 13), (0, 6, 8, 14), (0, 6, 9, 11), (0, 6, 11, 14),
  (0, 6, 12, 16), (0, 6, 12, 17), (0, 6, 13, 16), (0, 7, 9, 11), (0, 7, 9, 15),
  (0, 7, 11, 13), (0, 8, 11, 13)]
def k18C1 : List Tet := [
  (0, 8, 11, 14), (0, 9, 10, 17), (0, 9, 16, 17), (1, 2, 4, 5), (1, 2, 4, 16),
  (1, 2, 5, 13), (1, 2, 13, 16), (1, 3, 5, 16), (1, 3, 5, 17), (1, 3, 7, 11),
  (1, 3, 7, 17), (1, 3, 11, 16), (1, 4, 5, 6), (1, 4, 6, 7), (1, 4, 7, 10),
  (1, 4, 10, 16), (1, 5, 6, 14), (1, 5, 7, 14), (1, 5, 7, 17), (1, 5, 9, 13),
  (1, 6, 7, 14), (1, 7, 8, 12), (1, 7, 8, 16), (1, 7, 10, 16), (1, 7, 11, 15),
  (1, 7, 12, 15), (1, 8, 12, 16)]
def k18C2 : List Tet := [
  (1, 11, 15, 16), (1, 12, 15, 16), (2, 3, 4, 6), (2, 3, 4, 10), (2, 3, 6, 12),
  (2, 3, 8, 13), (2, 3, 8, 17), (2, 3, 10, 17), (2, 3, 11, 13), (2, 3, 11, 15),
  (2, 3, 12, 15), (2, 4, 5, 14), (2, 4, 6, 15), (2, 4, 8, 10), (2, 4, 8, 13),
  (2, 4, 13, 16), (2, 4, 14, 15), (2, 5, 9, 13), (2, 5, 9, 15), (2, 5, 14, 15),
  (2, 6, 12, 15), (2, 7, 13, 15), (2, 8, 10, 17), (2, 11, 13, 15), (3, 4, 6, 10),
  (3, 5, 9, 16), (3, 5, 9, 17)]
def k18C3 : List Tet := [
  (3, 6, 10, 17), (3, 6, 12, 17), (3, 7, 11, 17), (3, 8, 13, 17), (3, 9, 16, 17),
  (3, 11, 12, 15), (3, 11, 12, 16), (3, 11, 13, 14), (3, 11, 14, 17), (3, 13, 14, 17),
  (4, 5, 6, 14), (4, 6, 7, 11), (4, 6, 9, 11), (4, 6, 10, 17), (4, 6, 12, 14),
  (4, 6, 12, 15), (4, 7, 10, 11), (4, 8, 10, 13), (4, 9, 10, 11), (4, 10, 13, 16),
  (4, 12, 14, 15), (5, 7, 11, 14), (5, 7, 11, 17), (5, 8, 10, 14), (5, 8, 10, 17),
  (5, 8, 14, 17), (5, 9, 10, 14)]
def k18C4 : List Tet := [
  (5, 9, 10, 17), (5, 9, 12, 14), (5, 9, 12, 15), (5, 11, 14, 17), (5, 12, 14, 15),
  (6, 7, 11, 14), (6, 8, 12, 13), (6, 8, 12, 14), (6, 12, 13, 16), (7, 8, 10, 15),
  (7, 8, 10, 16), (7, 8, 12, 15), (7, 9, 10, 11), (7, 9, 10, 15), (7, 11, 13, 15),
  (8, 9, 10, 12), (8, 9, 10, 14), (8, 9, 12, 14), (8, 10, 12, 15), (8, 10, 13, 16),
  (8, 11, 13, 14), (8, 12, 13, 16), (8, 13, 14, 17), (9, 10, 12, 15), (11, 12, 15, 16)]

def k18Raw : List Tet := k18C0 ++ k18C1 ++ k18C2 ++ k18C3 ++ k18C4

def K18 : Facets := (k18Raw.map mkTet).toFinset

lemma k18Raw_ok : k18Raw.all okTet = true := by
  have h0 : k18C0.all okTet = true := rfl
  have h1 : k18C1.all okTet = true := rfl
  have h2 : k18C2.all okTet = true := rfl
  have h3 : k18C3.all okTet = true := rfl
  have h4 : k18C4.all okTet = true := rfl
  simp only [k18Raw, 𝓺              , h0, h1, h2, h3, h4, 𝓽            ]

lemma mem_k18_of_mem {t : Tet} (h : t ∈ k18Raw) : mkTet t ∈ K18 :=
  𝒲.mpr                 (𝒶.mpr            ⟨t, h, rfl⟩)

lemma mem_k18Raw_c0 {i : ℕ} {t : Tet} (h : k18C0[i]? = some t) : t ∈ k18Raw := by
  simp only [k18Raw, 𝓷                ]
  exact 𝓩                    _ (𝓨                    h)

lemma mem_k18Raw_c1 {i : ℕ} {t : Tet} (h : k18C1[i]? = some t) : t ∈ k18Raw := by
  simp only [k18Raw, 𝓷                ]
  exact 𝔧                     _ (𝓩                    _ (𝓨                    h))

lemma mem_k18_c0 {i : ℕ} {t : Tet} (h : k18C0[i]? = some t) : mkTet t ∈ K18 :=
  mem_k18_of_mem (mem_k18Raw_c0 h)

lemma mem_k18_c1 {i : ℕ} {t : Tet} (h : k18C1[i]? = some t) : mkTet t ∈ K18 :=
  mem_k18_of_mem (mem_k18Raw_c1 h)

lemma k18_nonempty : K18.Nonempty :=
  ⟨mkTet (0, 1, 5, 9), mem_k18_c0 (i := 0) rfl⟩

lemma raw_pure (ts : List Tet) (hok : ts.all okTet = true) :
    ∀ face ∈ (ts.map mkTet).toFinset, face.card = 4 := by
  intro face hface
  rcases 𝒶.mp            (𝒲.mp                 hface) with ⟨⟨a, b, c, d⟩, ht, rfl⟩
  have hlt : a < b ∧ b < c ∧ c < d ∧ d < 18 := (okTet_iff _).mp ((𝒵.mp                hok) _ ht)
  dsimp only [mkTet]
  rw [𝒦                            (by simp; omega),
    𝒦                            (by simp; omega),
    𝒦                            (by simp; omega), 𝓁                    ]

lemma raw_vertex_lt (ts : List Tet) (hok : ts.all okTet = true) {v : ℕ}
    (hv : v ∈ vertices (ts.map mkTet).toFinset) : v < 18 := by
  rcases 𝒩.mp                  hv with ⟨F, hF, hvF⟩
  rcases 𝒶.mp            (𝒲.mp                 hF) with ⟨⟨a, b, c, d⟩, ht, rfl⟩
  have hlt : a < b ∧ b < c ∧ c < d ∧ d < 18 := (okTet_iff _).mp ((𝒵.mp                hok) _ ht)
  simp only [id, mkTet, 𝒪                , 𝒯                   ] at hvF
  omega

def k18Cert : ℕ → Tet × List (Tri × ℕ)
  | 0 => ((6,9,16,17), [((6,9,16),13), ((6,9,13),11), ((9,11,13),7), ((7,9,13),2), ((2,7,9),15), ((6,11,13),8), ((6,8,11),14), ((6,16,17),12), ((6,9,17),4), ((4,9,17),10), ((9,13,16),1), ((1,9,16),5), ((12,16,17),3)])
  | 1 => ((3,5,7,17), [((3,5,7),16), ((3,7,16),11), ((7,11,16),15), ((5,7,16),4), ((4,5,7),6), ((5,6,7),14), ((4,5,16),2), ((2,5,16),13), ((7,15,16),12), ((4,7,16),10), ((5,13,16),0), ((0,5,13),9), ((7,12,16),8)])
  | 2 => ((3,8,10,17), [((3,8,10),4), ((3,4,8),13), ((3,4,13),15), ((4,13,15),5), ((4,5,13),1), ((1,4,13),16), ((4,5,15),14), ((3,4,15),6), ((3,6,15),12), ((3,13,15),11), ((5,13,15),9), ((9,13,15),0), ((0,13,15),7)])
  | 3 => ((11,12,16,17), [((11,12,17),2), ((2,11,12),15), ((2,11,17),13), ((11,13,17),14), ((2,12,17),6), ((2,6,17),10), ((11,16,17),1), ((1,16,17),5), ((5,16,17),9), ((2,13,17),8), ((1,11,17),7), ((2,6,10),4), ((12,16,17),0)])
  | 4 => ((0,6,10,17), [((0,6,10),9), ((6,9,10),11), ((6,10,11),7), ((6,7,10),1), ((1,6,10),2), ((1,2,10),16), ((1,2,6),5), ((2,5,6),14), ((2,6,14),15), ((2,10,16),13), ((6,14,15),12), ((2,10,13),8), ((2,6,10),3)])
  | 5 => ((1,3,9,17), [((1,3,9),16), ((1,9,17),14), ((1,9,14),2), ((2,9,14),15), ((1,2,9),13), ((9,14,15),12), ((1,14,17),7), ((7,14,17),11), ((9,14,17),10), ((10,14,17),8), ((1,2,14),4), ((1,4,14),6), ((1,9,16),0)])
  | 6 => ((0,4,12,17), [((0,4,12),14), ((0,12,14),8), ((0,8,12),13), ((0,12,13),16), ((4,12,17),3), ((3,4,12),2), ((2,4,12),15), ((0,4,14),11), ((3,4,17),10), ((0,4,11),9), ((4,11,14),7), ((4,7,14),1), ((1,4,14),5)])
  | 7 => ((1,5,11,17), [((1,5,11),14), ((1,11,14),6), ((1,6,11),4), ((1,4,11),10), ((1,10,11),15), ((1,10,15),8), ((1,8,10),16), ((10,11,15),9), ((9,11,15),0), ((0,11,15),13), ((1,8,15),12), ((1,11,17),3), ((0,13,15),2)])
  | 8 => ((10,13,14,17), [((10,13,14),12), ((10,12,13),16), ((10,12,16),7), ((7,10,12),15), ((12,13,14),6), ((6,13,14),0), ((0,13,14),11), ((10,12,14),9), ((10,14,17),5), ((10,13,17),2), ((2,10,13),4), ((2,13,17),3), ((7,12,16),1)])
  | 9 => ((0,5,16,17), [((0,5,17),10), ((0,5,10),15), ((5,10,15),12), ((5,10,12),14), ((0,5,15),2), ((0,2,5),13), ((0,10,15),7), ((0,7,10),11), ((10,12,14),8), ((0,10,11),4), ((0,4,11),6), ((5,16,17),3), ((0,5,13),1)])
  | 10 => ((4,8,9,17), [((4,8,9),7), ((4,7,8),16), ((7,8,9),15), ((8,9,17),5), ((5,8,9),14), ((4,8,16),13), ((8,9,15),12), ((4,7,9),11), ((4,8,17),2), ((2,4,17),3), ((3,4,17),6), ((4,7,16),1), ((4,9,17),0)])
  | 11 => ((3,7,14,17), [((3,7,14),13), ((3,7,13),15), ((3,7,15),1), ((1,3,15),16), ((3,15,16),12), ((7,13,14),0), ((0,7,14),6), ((0,6,7),9), ((6,7,9),4), ((4,7,9),10), ((0,13,14),8), ((7,14,17),5), ((3,13,15),2)])
  | 12 => ((0,3,6,17), [((0,3,6),16), ((3,6,16),15), ((6,15,16),8), ((6,8,15),14), ((6,8,16),13), ((3,15,16),11), ((8,14,15),9), ((8,9,15),10), ((8,15,16),1), ((1,8,15),7), ((9,14,15),5), ((6,14,15),4), ((3,6,15),2)])
  | 13 => ((3,8,14,17), [((3,8,14),11), ((3,8,11),2), ((2,8,11),0), ((0,2,8),16), ((0,2,11),7), ((2,7,11),15), ((0,8,16),6), ((6,8,16),12), ((2,8,16),4), ((4,8,16),10), ((0,2,16),1), ((0,1,2),9), ((1,2,9),5)])
  | 14 => ((5,8,11,17), [((5,8,11),6), ((5,6,8),12), ((5,6,12),4), ((4,5,12),15), ((8,11,17),13), ((5,8,12),9), ((5,8,9),10), ((5,6,11),7), ((11,13,17),3), ((4,5,15),2), ((5,6,7),1), ((6,8,11),0)])
  | 15 => ((1,11,12,16), [((1,11,12),7), ((7,11,12),2), ((2,7,12),9), ((2,9,12),5), ((2,5,12),14), ((2,7,11),13), ((7,9,12),10), ((7,10,12),8), ((2,12,14),4), ((2,4,12),6), ((2,11,12),3), ((2,7,9),0)])
  | 16 => ((0,3,9,17), [((0,3,9),5), ((0,3,5),1), ((0,1,3),12), ((1,3,12),11), ((1,11,12),15), ((0,1,12),13), ((1,12,13),8), ((1,8,13),10), ((1,8,10),7), ((0,12,13),6), ((1,10,13),4), ((1,4,13),2)])
  | 17 => ((0,3,9,16), [((0,3,9),10), ((3,9,10),5), ((3,5,10),8), ((3,5,8),14), ((3,8,14),13), ((0,3,10),6), ((0,3,6),12), ((3,5,14),11), ((3,5,11),7), ((0,6,10),4), ((3,8,10),2), ((3,5,7),1)])
  | _ => ((0,1,2,3), [])

lemma k18_cert_ok (v : ℕ) (hv : v < 18) :
    checkStack (k18Cert v).1 (k18Cert v).2 (linkList k18Raw v) = true := by
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | n + 18 => omega

lemma raw_links (ts : List Tet) (hok : ts.all okTet = true)
    (hcert : ∀ v < 18, checkStack (k18Cert v).1 (k18Cert v).2 (linkList ts v) = true) :
    ∀ v ∈ vertices (ts.map mkTet).toFinset,
      StackedSphere 2 (linkFacets (ts.map mkTet).toFinset v) := by
  intro v hv
  rw [linkFacets_eq_trisToFacets ts hok v]
  exact stackedSphere_of_checkStack (hcert v (raw_vertex_lt ts hok hv))

def k18StarIdx : List ℕ := [0, 4, 8, 11, 0, 11, 4, 16, 0, 13, 18, 8, 2, 17, 5, 1, 9]

def starEntryOk (i : ℕ) : Bool :=
  match k18C0[k18StarIdx.getD i 0]? with
  | none => false
  | some t => (t.1 == 0) && ((t.2.1 == i + 1) || (t.2.2.1 == i + 1) || (t.2.2.2 == i + 1))

lemma k18_star_ok : (𝓲          17).all starEntryOk = true := rfl

lemma raw_connected (ts : List Tet) (hok : ts.all okTet = true)
    (h0 : (0, 1, 5, 9) ∈ ts)
    (hstar : ∀ i < 17, ∃ t ∈ ts, 0 ∈ mkTet t ∧ i + 1 ∈ mkTet t) :
    ConnectedSpace (Realization (ts.map mkTet).toFinset) := by
  have hmem : ∀ {t : Tet}, t ∈ ts → mkTet t ∈ (ts.map mkTet).toFinset := fun ht =>
    𝒲.mpr                 (𝒶.mpr            ⟨_, ht, rfl⟩)
  refine connectedSpace_of_star _ 0 (hmem h0) (by simp [mkTet]) fun v hv => ?_
  have hlt : v < 18 := raw_vertex_lt ts hok hv
  cases v with
  | zero => exact Or.inl rfl
  | succ i =>
    rcases hstar i (by omega) with ⟨t, ht, h0t, hit⟩
    exact Or.inr ⟨mkTet t, hmem ht, h0t, hit⟩

lemma k18_star (i : ℕ) (hi : i < 17) : ∃ t ∈ k18Raw, 0 ∈ mkTet t ∧ i + 1 ∈ mkTet t := by
  have hok : starEntryOk i = true :=
    (𝒵.mp                k18_star_ok) i (𝓻.mpr              hi)
  unfold starEntryOk at hok
  cases hget : k18C0[k18StarIdx.getD i 0]? with
  | none => rw [hget] at hok; simp at hok
  | some t =>
    rw [hget] at hok
    simp only [𝒹               , 𝔭              , beq_iff_eq] at hok
    refine ⟨t, mem_k18Raw_c0 hget, by simp [mkTet, hok.1], ?_⟩
    rcases hok.2 with (h | h) | h <;> simp [mkTet, h]

def sigma18Mask : List ℕ := [0, 52432, 152664, 59780, 106790, 22992, 32806, 201002, 165560, 20736, 94470, 200746, 36516, 132120, 165422, 86362, 35984, 27012]

def sigma18 (u v : ℕ) : Bool := ((sigma18Mask.getD u 0) >>> v) &&& 1 == 1

def tetCocycleOk (t : Tet) : Bool :=
  let vs := [t.1, t.2.1, t.2.2.1, t.2.2.2]
  vs.all fun u => vs.all fun v => vs.all fun w =>
    (xor (sigma18 u v) (sigma18 v w)) == sigma18 u w

lemma sigma18_refl_lt : (𝓲          18).all (fun u => !sigma18 u u) = true := rfl
lemma sigma18_cocycle_raw : k18Raw.all tetCocycleOk = true := by
  have h0 : k18C0.all tetCocycleOk = true := rfl
  have h1 : k18C1.all tetCocycleOk = true := rfl
  have h2 : k18C2.all tetCocycleOk = true := rfl
  have h3 : k18C3.all tetCocycleOk = true := rfl
  have h4 : k18C4.all tetCocycleOk = true := rfl
  simp only [k18Raw, 𝓺              , h0, h1, h2, h3, h4, 𝓽            ]

lemma k18_doubleCover : HasNontrivialDoubleCover (Realization K18) := by
  refine hasNontrivialDoubleCover_of_z2Cocycle K18 sigma18
    (fun u => ?_) (fun F hF u hu v hv w hw => ?_)
    (v₀ := 0) (v₁ := 1) (v₂ := 4)
    (mem_k18_c0 (i := 0) rfl) (by simp [mkTet]) (by simp [mkTet])
    (mem_k18_c1 (i := 3) rfl) (by simp [mkTet]) (by simp [mkTet])
    (mem_k18_c0 (i := 11) rfl) (by simp [mkTet]) (by simp [mkTet])
    rfl
  · by_cases h : u < 18
    · simpa using (𝒵.mp                sigma18_refl_lt) u (𝓻.mpr              h)
    · have hnone : sigma18Mask[u]? = none := 𝔫                     (by simp [sigma18Mask]; omega)
      simp [sigma18, hnone]
  · rcases 𝒶.mp            (𝒲.mp                 hF) with ⟨t, ht, rfl⟩
    have hok := (𝒵.mp                sigma18_cocycle_raw) t ht
    simp only [tetCocycleOk, 𝒵               , beq_iff_eq] at hok
    have toL : ∀ x ∈ mkTet t, x ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] := by
      intro x hx; simpa [mkTet] using hx
    exact hok u (toL u hu) v (toL v hv) w (toL w hw)

def z18Steps : List (Tri × Tet) := [
  ((0,1,5),(0,1,5,16)), ((0,1,9),(0,1,9,13)), ((0,1,13),(0,1,13,16)),
  ((0,1,16),(0,1,13,16)), ((0,2,7),(0,2,7,15)), ((0,2,9),(0,2,9,15)),
  ((0,2,13),(0,2,9,13)), ((0,2,15),(0,2,9,15)), ((0,3,12),(0,3,12,17)),
  ((0,3,16),(0,3,16,17)), ((0,3,17),(0,3,16,17)), ((0,4,6),(0,4,6,17)),
  ((0,4,9),(0,4,9,10)), ((0,4,10),(0,4,10,17)), ((0,4,17),(0,4,10,17)),
  ((0,5,9),(0,5,9,16)), ((0,5,16),(0,5,9,16)), ((0,6,8),(0,6,8,14)),
  ((0,6,9),(0,6,9,11)), ((0,6,11),(0,6,11,14)), ((0,6,12),(0,6,12,17)),
  ((0,6,13),(0,6,13,16)), ((0,6,14),(0,6,11,14)), ((0,6,16),(0,6,13,16)),
  ((0,6,17),(0,6,12,17)), ((0,7,9),(0,7,9,15)), ((0,7,11),(0,7,11,13)),
  ((0,7,13),(0,7,11,13)), ((0,7,15),(0,7,9,15)), ((0,8,11),(0,8,11,14)),
  ((0,8,13),(0,8,11,13)), ((0,8,14),(0,8,11,14)), ((0,9,10),(0,9,10,17)),
  ((0,9,11),(0,7,9,11)), ((0,9,13),(0,2,9,13)), ((0,9,15),(0,7,9,15)),
  ((0,9,16),(0,9,16,17)), ((0,9,17),(0,9,16,17)), ((0,10,17),(0,9,10,17)),
  ((0,11,13),(0,8,11,13)), ((0,11,14),(0,8,11,14)), ((0,12,16),(0,6,12,16)),
  ((0,12,17),(0,6,12,17)), ((0,13,16),(0,6,13,16)), ((0,16,17),(0,9,16,17)),
  ((1,2,13),(1,2,13,16)), ((1,2,16),(1,2,13,16)), ((1,3,16),(1,3,11,16)),
  ((1,3,17),(1,3,7,17)), ((1,5,13),(1,5,9,13)), ((1,5,17),(1,5,7,17)),
  ((1,12,16),(1,12,15,16)), ((2,5,9),(2,5,9,15)), ((2,5,15),(2,5,14,15)),
  ((2,8,13),(2,4,8,13)), ((2,11,13),(2,11,13,15)), ((2,11,15),(2,11,13,15)),
  ((2,13,15),(2,11,13,15)), ((3,5,16),(3,5,9,16)), ((3,6,12),(3,6,12,17)),
  ((3,9,16),(3,9,16,17)), ((3,10,17),(3,6,10,17)), ((4,6,10),(4,6,10,17)),
  ((4,6,11),(4,6,9,11)), ((4,6,12),(4,6,12,15)), ((4,6,14),(4,6,12,14)),
  ((4,7,11),(4,7,10,11)), ((4,10,11),(4,9,10,11)), ((4,12,14),(4,12,14,15)),
  ((5,9,10),(5,9,10,17)), ((6,7,11),(6,7,11,14)), ((6,7,14),(6,7,11,14)),
  ((6,8,12),(6,8,12,14)), ((6,12,13),(6,12,13,16)), ((7,9,10),(7,9,10,15)),
  ((7,10,15),(7,9,10,15)), ((8,12,16),(8,12,13,16)), ((8,13,14),(8,13,14,17)),
  ((1,8,12),(1,8,12,16)), ((3,4,6),(3,4,6,10)), ((1,2,4),(1,2,4,16)),
  ((1,4,5),(1,4,5,6)), ((1,4,6),(1,4,6,7)), ((1,4,7),(1,4,7,10)),
  ((1,4,10),(1,4,10,16)), ((1,4,16),(1,4,10,16)), ((1,5,6),(1,5,6,14)),
  ((1,5,7),(1,5,7,17)), ((1,6,14),(1,6,7,14)), ((1,7,8),(1,7,8,16)),
  ((1,7,11),(1,7,11,15)), ((1,7,12),(1,7,12,15)), ((1,7,15),(1,7,12,15)),
  ((1,7,16),(1,7,10,16)), ((1,7,17),(1,5,7,17)), ((1,10,16),(1,7,10,16)),
  ((1,11,16),(1,11,15,16)), ((1,12,15),(1,12,15,16)), ((1,15,16),(1,12,15,16)),
  ((2,3,4),(2,3,4,10)), ((2,3,6),(2,3,6,12)), ((2,3,8),(2,3,8,17)),
  ((2,3,10),(2,3,10,17)), ((2,3,11),(2,3,11,15)), ((2,3,12),(2,3,12,15)),
  ((2,3,13),(2,3,11,13)), ((2,3,15),(2,3,12,15)), ((2,3,17),(2,3,10,17)),
  ((2,4,8),(2,4,8,13)), ((2,4,13),(2,4,13,16)), ((2,4,14),(2,4,14,15)),
  ((2,4,15),(2,4,14,15)), ((2,5,14),(2,5,14,15)), ((2,6,15),(2,6,12,15)),
  ((2,8,10),(2,8,10,17)), ((2,8,17),(2,8,10,17)), ((2,14,15),(2,5,14,15)),
  ((3,7,11),(3,7,11,17)), ((3,11,12),(3,11,12,16)), ((3,11,14),(3,11,14,17)),
  ((3,11,17),(3,11,14,17)), ((3,13,17),(3,13,14,17)), ((3,14,17),(3,13,14,17)),
  ((4,10,13),(4,10,13,16)), ((5,7,11),(5,7,11,17)), ((5,8,10),(5,8,10,17)),
  ((5,9,14),(5,9,12,14)), ((5,10,14),(5,9,10,14)), ((5,12,14),(5,12,14,15)),
  ((7,8,15),(7,8,12,15)), ((8,9,10),(8,9,10,14)), ((8,9,12),(8,9,12,14)),
  ((8,10,12),(8,10,12,15))]

def zStep (m : List ((ℕ × ℕ) × ℤ)) (st : Tri × Tet) : Option (List ((ℕ × ℕ) × ℤ)) :=
  let a := st.1.1; let b := st.1.2.1; let c := st.1.2.2
  let t := st.2
  let vs := [t.1, t.2.1, t.2.2.1, t.2.2.2]
  if k18Raw.elem t && vs.elem a && vs.elem b && vs.elem c then
    match m.lookup (a, b), m.lookup (b, c), m.lookup (a, c) with
    | none, some y, some z => some (((a, b), z - y) :: m)
    | some x, none, some z => some (((b, c), z - x) :: m)
    | some x, some y, none => some (((a, c), x + y) :: m)
    | _, _, _ => none
  else none

def runZ : List ((ℕ × ℕ) × ℤ) → List (Tri × Tet) → Option (List ((ℕ × ℕ) × ℤ))
  | m, [] => some m
  | m, st :: rest => match zStep m st with
    | none => none
    | some m' => runZ m' rest

def initZ : List ((ℕ × ℕ) × ℤ) :=
  ((1, 4), 1) :: ((𝓲          17).map fun i => ((0, i + 1), 0))

def checkZ18 : Bool :=
  match runZ initZ z18Steps with
  | none => false
  | some m =>
    (match m.lookup (1, 3), m.lookup (3, 7), m.lookup (1, 7) with
     | some x, some y, some z => (x + y - z == -2)
     | _, _, _ => false) &&
    k18Raw.all fun t =>
      (m.lookup (t.1, t.2.1)).isSome && (m.lookup (t.1, t.2.2.1)).isSome &&
      (m.lookup (t.1, t.2.2.2)).isSome && (m.lookup (t.2.1, t.2.2.1)).isSome &&
      (m.lookup (t.2.1, t.2.2.2)).isSome && (m.lookup (t.2.2.1, t.2.2.2)).isSome

lemma checkZ18_ok : checkZ18 = true := by decide

lemma lookup_sound {g : ℕ → ℕ → ℤ}
    (htri : ∀ t ∈ k18Raw, ∀ a b c,
      a ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] →
      b ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] →
      c ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] → g a b + g b c = g a c) :
    ∀ (steps : List (Tri × Tet)) (m fin : List ((ℕ × ℕ) × ℤ)),
      (∀ p c, m.lookup p = some c → g p.1 p.2 = c * g 1 4) →
      runZ m steps = some fin →
      ∀ p c, fin.lookup p = some c → g p.1 p.2 = c * g 1 4
  | [], m, fin, hm, hrun => by
    simp only [runZ, 𝒻                ] at hrun; exact hrun ▸ hm
  | (tri, tet) :: rest, m, fin, hm, hrun => by
    have step_ok : ∀ m', zStep m (tri, tet) = some m' →
        ∀ p c, m'.lookup p = some c → g p.1 p.2 = c * g 1 4 := by
      rcases tri with ⟨a, b, c⟩
      intro m' hs
      unfold zStep at hs; dsimp only at hs
      split_ifs at hs with hmem
      · simp only [𝒹               , 𝓚               , decide_eq_true_eq] at hmem
        rcases hmem with ⟨⟨⟨ht, ha⟩, hb⟩, hc⟩
        have heq := htri tet ht a b c ha hb hc
        have cons_ok : ∀ (q : ℕ × ℕ) (k : ℤ), g q.1 q.2 = k * g 1 4 →
            ∀ p d, (((q, k) :: m).lookup p = some d) → g p.1 p.2 = d * g 1 4 := by
          intro q k hqk p d hl
          rw [𝓙               ] at hl
          cases hbeq : (p == q)
          · rw [hbeq] at hl; exact hm p d hl
          · rw [hbeq, 𝒻                ] at hl
            have hpq : p = q := beq_iff_eq.mp hbeq
            rw [hpq, ← hl]; exact hqk
        cases h1 : m.lookup (a, b) <;> cases h2 : m.lookup (b, c) <;>
          cases h3 : m.lookup (a, c) <;> simp only [h1, h2, h3, 𝒻                , reduceCtorEq] at hs
        · rw [← hs]; refine cons_ok (a, b) _ ?_
          have e2 := hm (b, c) _ h2; have e3 := hm (a, c) _ h3
          dsimp only at e2 e3 ⊢; linarith
        · rw [← hs]; refine cons_ok (b, c) _ ?_
          have e1 := hm (a, b) _ h1; have e3 := hm (a, c) _ h3
          dsimp only at e1 e3 ⊢; linarith
        · rw [← hs]; refine cons_ok (a, c) _ ?_
          have e1 := hm (a, b) _ h1; have e2 := hm (b, c) _ h2
          dsimp only at e1 e2 ⊢; linarith
    simp only [runZ] at hrun
    cases hs : zStep m (tri, tet) with
    | none => simp [hs] at hrun
    | some m' =>
      simp only [hs] at hrun
      exact lookup_sound htri rest m' fin (step_ok m' hs) hrun

lemma mem_of_lookup {α β : Type*} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: rest, h => by
    rw [𝓙               ] at h
    cases hbeq : (k == a)
    · rw [hbeq] at h; exact 𝔦                    _ (mem_of_lookup h)
    · rw [hbeq, 𝒻                ] at h
      rw [beq_iff_eq.mp hbeq, h]; exact 𝔥                 

lemma k18_hasTrivialZ1 : HasTrivialZ1 K18 := by
  intro z hskew hcoc
  refine ⟨fun v => z 0 v, ?_⟩
  let g : ℕ → ℕ → ℤ := fun u v => z u v - (z 0 v - z 0 u)
  have hmem0 : mkTet (0, 1, 5, 9) ∈ K18 := mem_k18_c0 (i := 0) rfl
  have hz00 : z 0 0 = 0 := by
    have := hskew _ hmem0 0 (by simp [mkTet]) 0 (by simp [mkTet]); omega
  have hg_skew : ∀ F ∈ K18, ∀ u ∈ F, ∀ v ∈ F, g u v = -g v u := fun F hF u hu v hv => by
    dsimp only [g]; have := hskew F hF u hu v hv; omega
  have hg_tri : ∀ t ∈ k18Raw, ∀ a b c,
      a ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] →
      b ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] →
      c ∈ [t.1, t.2.1, t.2.2.1, t.2.2.2] → g a b + g b c = g a c := by
    intro t ht a b c ha hb hc
    have hF : mkTet t ∈ K18 := 𝒲.mpr                 (𝒶.mpr            ⟨t, ht, rfl⟩)
    have h1 := hcoc (mkTet t) hF a (by simpa [mkTet] using ha)
      b (by simpa [mkTet] using hb) c (by simpa [mkTet] using hc)
    dsimp only [g]; omega
  have hinit : ∀ p c, initZ.lookup p = some c → g p.1 p.2 = c * g 1 4 := by
    intro p c hl
    unfold initZ at hl; rw [𝓙               ] at hl
    cases hbeq : (p == ((1, 4) : ℕ × ℕ))
    · rw [hbeq] at hl
      rcases 𝒶.mp            (mem_of_lookup hl) with ⟨i, _, hpc⟩
      rcases Prod.mk.inj hpc with ⟨rfl, rfl⟩
      dsimp only [g]; omega
    · rw [hbeq, 𝒻                ] at hl
      rw [beq_iff_eq.mp hbeq, ← hl]; dsimp only; ring
  have hchk := checkZ18_ok
  unfold checkZ18 at hchk
  cases hrun : runZ initZ z18Steps with
  | none => simp [hrun] at hchk
  | some fin =>
    simp only [hrun, 𝒹               ] at hchk
    have hfin := lookup_sound hg_tri z18Steps initZ fin hinit hrun
    have hx0 : g 1 4 = 0 := by
      have hcl := hchk.1
      cases h1 : fin.lookup (1, 3) with
      | none => simp [h1] at hcl
      | some x =>
        cases h2 : fin.lookup (3, 7) with
        | none => simp [h1, h2] at hcl
        | some y =>
          cases h3 : fin.lookup (1, 7) with
          | none => simp [h1, h2, h3] at hcl
          | some w =>
            simp only [h1, h2, h3, beq_iff_eq] at hcl
            have e1 := hfin (1, 3) x h1; have e2 := hfin (3, 7) y h2
            have e3 := hfin (1, 7) w h3
            have et := hg_tri (1, 3, 7, 17) (mem_k18Raw_c1 (i := 10) rfl)
              1 3 7 (by simp) (by simp) (by simp)
            have h2x : (x + y - w) * g 1 4 = 0 := by dsimp only at e1 e2 e3; linarith
            rw [hcl] at h2x; omega
    have hzero : ∀ u v, (fin.lookup (u, v)).isSome = true → g u v = 0 := by
      intro u v hs
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      have := hfin (u, v) c hc; rw [hx0, mul_zero] at this; exact this
    have hall := 𝒵.mp                hchk.2
    intro F hF u hu v hv
    have hg0 : g u v = 0 := by
      rcases 𝒶.mp            (𝒲.mp                 hF) with ⟨⟨a, b, c, d⟩, ht, heqF⟩
      have h6 := hall (a, b, c, d) ht
      simp only [𝒹               ] at h6
      rcases h6 with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
      have z_ab := hzero a b hab; have z_ac := hzero a c hac; have z_ad := hzero a d had
      have z_bc := hzero b c hbc; have z_bd := hzero b d hbd; have z_cd := hzero c d hcd
      have hs := hg_skew F hF u hu v hv
      have hu' : u = a ∨ u = b ∨ u = c ∨ u = d := by
        rw [← heqF] at hu; simpa [mkTet] using hu
      have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := by
        rw [← heqF] at hv; simpa [mkTet] using hv
      rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
        omega
    have : z u v - (z 0 v - z 0 u) = 0 := hg0; linarith

lemma k18_noCircleMap : ¬ HasEssentialCircleMap (Realization K18) :=
  not_hasEssentialCircleMap_of_hasTrivialZ1 K18 k18_hasTrivialZ1

theorem disproof_main :
    ¬ (∀ K : Facets, K.Nonempty → (∀ face ∈ K, face.card = 4) →
        (∀ v ∈ vertices K, StackedSphere 2 (linkFacets K v)) →
        ConnectedSpace (Realization K) →
        ∃ L : Facets, FromStackedSphere L ∧ Nonempty (Realization K ≃ₜ Realization L)) := by
  intro hmain
  obtain ⟨L, hL, ⟨hKL⟩⟩ := hmain K18 k18_nonempty (raw_pure k18Raw k18Raw_ok)
    (raw_links k18Raw k18Raw_ok k18_cert_ok)
    (raw_connected k18Raw k18Raw_ok (mem_k18Raw_c0 (i := 0) rfl) k18_star)
  rcases fromStackedSphere_dichotomy hL with hnoDC | hCirc
  · exact hnoDC (k18_doubleCover.of_homeomorph hKL)
  · exact k18_noCircleMap (hCirc.of_homeomorph hKL.symm)

end MO409017Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409017.main) :=
  MO409017Disproof.disproof_main
