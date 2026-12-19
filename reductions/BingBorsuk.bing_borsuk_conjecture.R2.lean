import FormalConjectures.Wikipedia.BingBorsuk
import Mathlib

/-! Extracting manifold charts from countable injective parametrizations. -/

open Set Topology TopologicalSpace

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2

def H1 : Prop :=
  ∀ n : ℕ, ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X],
    HasLebesgueCoveringDimensionEq X n → BaireSpace X

def H2 : Prop :=
  ∀ n : ℕ, ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

/-- Exhaust the parameter spaces before applying category in the open patch. -/
lemma patch {X E : Type} [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [MetricSpace E] [ProperSpace E] [Zero E] (f : ℕ → E → X)
    (hc : ∀ i, Continuous (f i)) (hw : (interior (⋃ i, range (f i))).Nonempty) :
    ∃ (i : ℕ) (K : Set E), IsCompact K ∧ (interior (f i '' K)).Nonempty := by
  let W := interior (⋃ i, range (f i))
  have wo : IsOpen W := isOpen_interior
  let : Nonempty W := hw.to_subtype
  let : BaireSpace W := wo.baireSpace
  let K (m : ℕ) := Metric.closedBall (0 : E) (m : ℝ)
  have ck (m : ℕ) : IsCompact (K m) := isCompact_closedBall _ _
  let S (p : ℕ × ℕ) := (Subtype.val : W → X) ⁻¹' (f p.1 '' K p.2)
  have cs (p) : IsClosed (S p) :=
    ((ck p.2).image (hc p.1)).isClosed.preimage continuous_subtype_val
  have cover : ⋃ p, S p = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp (interior_subset x.property)
    obtain ⟨m, hm⟩ := exists_nat_gt (dist y 0)
    exact mem_iUnion.mpr ⟨(i, m), y, Metric.mem_closedBall.mpr hm.le, hy⟩
  obtain ⟨p, x, hx⟩ := nonempty_interior_of_iUnion_of_closed cs cover
  refine ⟨p.1, K p.2, ck _, x.val, ?_⟩
  apply interior_maximal (show Subtype.val '' interior (S p) ⊆ f p.1 '' K p.2 from ?_)
    (wo.isOpenMap_subtype_val _ isOpen_interior) (mem_image_of_mem _ hx)
  rintro _ ⟨z, hz, rfl⟩
  exact (show z ∈ S p from interior_subset hz)

/-- Injectivity forces the entire inverse image of the patch into the compact set. -/
lemma chart {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]
    {f : E → X} (hc : Continuous f) (hi : Function.Injective f)
    {K : Set E} (hk : IsCompact K) (hu : (interior (f '' K)).Nonempty) :
    ∃ e : OpenPartialHomeomorph X E, e.source.Nonempty := by
  let U := interior (f '' K)
  let V := f ⁻¹' U
  have vo : IsOpen V := isOpen_interior.preimage hc
  have vk : V ⊆ K := by
    intro x hx
    obtain ⟨y, hy, he⟩ := interior_subset (show f x ∈ U from hx)
    exact hi he ▸ hy
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let g : V → X := fun x => f x.val
  have ge : IsEmbedding g := by
    have emb : IsEmbedding (fun x : K => f x.val) :=
      ((hc.comp continuous_subtype_val).isClosedEmbedding
        (hi.comp Subtype.val_injective)).isEmbedding
    exact emb.comp (IsEmbedding.inclusion vk)
  have gr : range g = U := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact x.property
    · intro x hx
      obtain ⟨y, _, rfl⟩ := interior_subset hx
      exact ⟨⟨y, hx⟩, rfl⟩
  have go : IsOpenEmbedding g := ⟨ge, gr.symm ▸ (show IsOpen U from isOpen_interior)⟩
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := (show x ∈ range g by rw [gr]; exact hx)
  let : Nonempty V := ⟨y⟩
  let a := go.toOpenPartialHomeomorph g
  let b := vo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  refine ⟨a.symm.trans b, x, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by change x ∈ a.target; rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨y, hy⟩,
    by simp [b]⟩

theorem main : H1 → H2 → type_of% @BingBorsuk.bing_borsuk_conjecture := by
  classical
  intro hb hp n X _ _ _ _ hd
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨{ atlas := ∅, chartAt := isEmptyElim, mem_chart_source := isEmptyElim,
             chart_mem_atlas := isEmptyElim }⟩
  | inr h =>
    let := hb n X hd
    obtain ⟨f, hc, hi, hw⟩ := hp n X hd
    obtain ⟨i, K, hk, hu⟩ := patch f hc hw
    obtain ⟨e, y, hy⟩ := chart (hc i) (hi i) hk hu
    choose t ht using fun x : X => HomogeneousSpace.is_transitive x y
    let c := fun x => (t x).toOpenPartialHomeomorph.trans e
    exact ⟨{ atlas := range c, chartAt := c
             mem_chart_source := fun x => by simp [c, ht x, hy]
             chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2
