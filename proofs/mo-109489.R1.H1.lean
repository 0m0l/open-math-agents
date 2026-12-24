import OMAReductions.R_mo_109489_R1
import Mathlib

/-! Finite canonical completion for the well-covered Shannon capacity question.
The old and private vertices have distinct types. Each independent set of old
vertices gets enough private vertices to complete it to the independence number.
An edge in the confusability graph means that two distinct vertices cannot
belong to any one of these blocks. -/

namespace WellCoveredCompletion
open OMA.S_mo_109489

variable {V W : Type*} [Finite V] [Finite W]

abbrev Face (G : SimpleGraph V) := {s : Set V // G.IsIndepSet s}

abbrev Vertex (G : SimpleGraph V) :=
  V ⊕ ((s : Face G) × Fin (G.indepNum - s.val.ncard))

def block (G : SimpleGraph V) (s : Face G) : Set (Vertex G)
  | .inl x => x ∈ s.val
  | .inr p => p.1 = s

def completion (G : SimpleGraph V) : SimpleGraph (Vertex G) where
  Adj x y := x ≠ y ∧ ¬ ∃ s : Face G, x ∈ block G s ∧ y ∈ block G s
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨s, h₁, h₂⟩ => h.2 ⟨s,h₂,h₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem block_independent (G : SimpleGraph V) (s : Face G) :
    (completion G).IsIndepSet (block G s) :=
  fun _ hx _ hy _ h => h.2 ⟨s,hx,hy⟩

theorem face_size (G : SimpleGraph V) (s : Face G) : s.val.ncard ≤ G.indepNum := by
  classical
  rw [Set.ncard_eq_toFinset_card _ s.val.toFinite]
  exact (SimpleGraph.IsIndepSet.card_le_indepNum
    (t := s.val.toFinite.toFinset) (by simpa using s.property))

theorem block_size (G : SimpleGraph V) (s : Face G) :
    (block G s).ncard = G.indepNum := by
  classical
  let e : (↥s.val ⊕ Fin (G.indepNum - s.val.ncard)) ≃ ↥(block G s) := {
    toFun := fun x => match x with
      | .inl v => ⟨.inl v.val, v.property⟩
      | .inr i => ⟨.inr ⟨s,i⟩, rfl⟩
    invFun := fun ⟨x,h⟩ => match x with
      | .inl v => .inl ⟨v,h⟩
      | .inr ⟨t,i⟩ => .inr (cast (by change t = s at h; rw [h]) i)
    left_inv := by rintro (v|i) <;> rfl
    right_inv := by
      rintro ⟨v,h⟩
      rcases v with v | ⟨t,i⟩
      · rfl
      · change t = s at h
        subst t
        rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sum, Nat.card_fin,
    Nat.card_coe_set_eq]
  have := face_size G s
  omega

theorem contained_in_block (G : SimpleGraph V) {t : Set (Vertex G)}
    (ht : (completion G).IsIndepSet t) : ∃ s : Face G, t ⊆ block G s := by
  classical
  by_cases hp : ∃ p, Sum.inr p ∈ t
  · obtain ⟨p,hp⟩ := hp
    refine ⟨p.1, ?_⟩
    intro x hx
    by_cases he : Sum.inr p = x
    · subst x
      rfl
    · have nh := ht hp hx he
      change ¬ (_ ∧ ¬ ∃ s : Face G, Sum.inr p ∈ block G s ∧ x ∈ block G s) at nh
      obtain ⟨s,hs,hx'⟩ := Classical.byContradiction (fun hn => nh ⟨he,hn⟩)
      exact (show p.1 = s from hs) ▸ hx'
  · let s : Set V := Sum.inl ⁻¹' t
    have hs : G.IsIndepSet s := by
      intro x hx y hy hxy adj
      have he : (Sum.inl x : Vertex G) ≠ Sum.inl y := fun e => hxy (Sum.inl.inj e)
      apply ht hx hy he
      refine ⟨he, ?_⟩
      rintro ⟨b,h₁,h₂⟩
      exact b.property h₁ h₂ hxy adj
    refine ⟨⟨s,hs⟩, ?_⟩
    rintro (x|p) hx
    · exact hx
    · exact (hp ⟨p,hx⟩).elim

theorem indepNum_completion (G : SimpleGraph V) : (completion G).indepNum = G.indepNum := by
  classical
  obtain ⟨t, ht⟩ := (completion G).exists_isNIndepSet_indepNum
  obtain ⟨s, hs⟩ := contained_in_block G ht.isIndepSet
  have upper := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset, ht.card_eq, block_size] at upper
  let b : Face G := ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩
  have lower := face_size (completion G) ⟨block G b,block_independent G b⟩
  exact le_antisymm upper (by simpa [block_size] using lower)

theorem completion_wellCovered (G : SimpleGraph V) : WellCovered (completion G) := by
  intro t ht
  obtain ⟨s, hs⟩ := contained_in_block G ht.1
  rw [Set.Subset.antisymm hs (ht.2 (block_independent G s) hs), block_size, indepNum_completion]

def inclusion (G : SimpleGraph V) : G ↪g completion G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      by_contra hn
      have pair : G.IsIndepSet ({x,y} : Set V) := by
        intro u hu v hv huv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact (huv rfl).elim | exact hn | exact fun h => hn h.symm
      exact h.2 ⟨⟨{x,y},pair⟩, by change x ∈ ({x,y} : Set V); simp,
        by change y ∈ ({x,y} : Set V); simp⟩
    · intro h
      refine ⟨fun e => h.ne (Sum.inl.inj e), ?_⟩
      rintro ⟨s,hx,hy⟩
      exact s.property hx hy h.ne h


/-- A map of distinguishable pairs preserves the size of every finite zero-error code. -/
theorem independent_map_bound {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Gᶜ →g Hᶜ) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
      Hᶜ.Adj (f x) (f y) := f.map_rel ⟨ne,hs.isIndepSet hx hy ne⟩
  have inj : Set.InjOn f (s : Set V) := fun _ hx _ hy eq => by
    by_contra ne
    exact (edge hx hy ne).ne eq
  have independent : H.IsIndepSet (s.image f : Finset W) := by
    intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (edge hu hv (fun h => ne (congrArg f h))).2
  have upper := independent.card_le_indepNum
  rwa [Finset.card_image_of_injOn inj, hs.card_eq] at upper

theorem relabel_covered {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (covered : WellCovered G) : WellCovered H := by
  classical
  have same : H.indepNum = G.indepNum := le_antisymm
    (independent_map_bound (SimpleGraph.Embedding.complEquiv e.symm.toRelEmbedding).toRelHom)
    (independent_map_bound (SimpleGraph.Embedding.complEquiv e.toRelEmbedding).toRelHom)
  intro s hs
  let pre := e ⁻¹' s
  have hp : G.IsIndepSet pre := by
    intro x hx y hy hxy adj
    exact hs.1 hx hy (fun eq => hxy (e.injective eq)) (e.map_rel_iff.mpr adj)
  have hm : Maximal G.IsIndepSet pre := by
    refine ⟨hp,?_⟩
    intro b hb sub x hx
    have im : H.IsIndepSet (e '' b) := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ne adj
      exact hb hu hv (fun eq => ne (congrArg e eq)) (e.map_rel_iff.mp adj)
    have back : s ⊆ e '' b := by
      intro w hw
      refine ⟨e.symm w, sub ?_,e.apply_symm_apply w⟩
      simpa [pre] using hw
    exact hs.2 im back ⟨x,hx,rfl⟩
  have hi : e '' pre = s := Set.image_preimage_eq _ e.surjective
  rw [same, ← covered _ hm, ← hi, e.injective.injOn.ncard_image]


theorem private_neighbors (G : SimpleGraph V) (v : Vertex G) (fresh : v ∉ Set.range (inclusion G)) :
    (completion G).IsIndepSet ((completion G)ᶜ.neighborSet v) := by
  rcases v with x | ⟨s,i⟩
  · exact (fresh ⟨x,rfl⟩).elim
  · have inBlock {w} (h : w ∈ (completion G)ᶜ.neighborSet (.inr ⟨s,i⟩)) : w ∈ block G s := by
      obtain ⟨t,ht,hw⟩ := Classical.byContradiction (fun hn => h.2 ⟨h.1,hn⟩)
      exact (show s = t from ht) ▸ hw
    intro x hx y hy ne
    exact block_independent G s (inBlock hx) (inBlock hy) ne

theorem finite_construction (G : SimpleGraph V) :
    ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (e : G ↪g K),
      WellCovered K ∧ K.indepNum = G.indepNum ∧
      ∀ v ∉ Set.range e, K.IsIndepSet (Kᶜ.neighborSet v) := by
  classical
  let := Fintype.ofFinite (Vertex G)
  let eqv := Fintype.equivFin (Vertex G)
  let K := (completion G).map eqv
  let r : completion G ≃g K := SimpleGraph.Iso.map eqv _
  let e := SimpleGraph.Embedding.comp r.toRelEmbedding (inclusion G)
  refine ⟨_,K,e,relabel_covered r (completion_wellCovered G),?_,?_⟩
  · rw [← indepNum_completion G]
    exact le_antisymm
      (independent_map_bound (SimpleGraph.Embedding.complEquiv r.symm.toRelEmbedding).toRelHom)
      (independent_map_bound (SimpleGraph.Embedding.complEquiv r.toRelEmbedding).toRelHom)
  · intro v fresh
    let u := r.symm v
    have outside : u ∉ Set.range (inclusion G) := by
      rintro ⟨x,hx⟩
      exact fresh ⟨x,(congrArg r hx).trans (r.apply_symm_apply v)⟩
    have tip := private_neighbors G u outside
    have lift {x} (hx : x ∈ Kᶜ.neighborSet v) : r.symm x ∈ (completion G)ᶜ.neighborSet u :=
      ⟨fun eq => hx.1 (r.symm.injective eq),fun adj => hx.2 (r.symm.map_rel_iff.mp adj)⟩
    intro x hx y hy ne adj
    exact tip (lift hx) (lift hy) (fun eq => ne (r.symm.injective eq)) (r.symm.map_rel_iff.mpr adj)

end WellCoveredCompletion

theorem OMA.solution : OMA.R_mo_109489_R1.H1 := by
  intro n G
  exact WellCoveredCompletion.finite_construction G
