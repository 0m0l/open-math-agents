import OMAReductions.R_Erdos640_erdos_640_R1_H1_R2

namespace OMA.R_Erdos640_erdos_640_R1_H1_R2_H2_R1

open SimpleGraph

/-- A non-bipartite neighborhood gives an odd wheel. Traversing the rim
without its closing edge and then visiting the hub gives the required path. -/
def H1 : Prop :=
  ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (∀ (u v : V) (p : G.Walk u v), p.IsPath →
      (G.induce {x | x ∈ p.support}).Colorable 3) →
    ∀ x : V, (G.induce (G.neighborSet x)).Colorable 2

/-- Exclude minimal obstructions to m-colorability among locally bipartite
graphs whose path spans are all 3-colorable. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    (∀ x : V, (G.induce (G.neighborSet x)).Colorable 2) →
    (∀ S : Set V, S ⊂ Set.univ → (G.induce S).Colorable m) →
    (∀ (u v : V) (p : G.Walk u v), p.IsPath →
      (G.induce {x | x ∈ p.support}).Colorable 3) →
    G.Colorable m

theorem main : H1 → H2 → OMA.R_Erdos640_erdos_640_R1_H1_R2.H2 := by
  classical
  rintro localLemma ⟨m, bound⟩ k rfl
  refine ⟨m + 1, ?_⟩
  intro V inst G high
  by_contra! bad
  have spans (S : Set V) (u v : S) (p : (G.induce S).Walk u v) (hp : p.IsPath) :
      ((G.induce S).induce {x | x ∈ p.support}).Colorable 3 := by
    let f : G.induce S →g G := (Embedding.induce S).toHom
    have hi : Function.Injective f := Subtype.val_injective
    have h := bad _ _ (p.map f) ((Walk.isPath_map_iff_of_injective hi).mpr hp)
    have hc : (G.induce {x | x ∈ (p.map f).support}).Colorable 3 := by
      apply chromaticNumber_le_iff_colorable.mp
      exact Order.le_of_lt_add_one (by norm_num at h ⊢; exact h)
    apply Colorable.of_hom _ hc
    apply induceHom f
    intro x hx
    change f x ∈ (p.map f).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem hx
  let A := {S : Set V | ¬ (G.induce S).Colorable m}
  have ne : A.Nonempty := by
    refine ⟨Set.univ, ?_⟩
    intro hc
    let f : G →g G.induce Set.univ :=
      ⟨fun x => ⟨x, Set.mem_univ x⟩, fun {_ _} h => h⟩
    have h := high.trans (Colorable.of_hom f hc).chromaticNumber_le
    norm_cast at h
    omega
  obtain ⟨S, hs, minimal⟩ := Set.exists_min_image A Set.ncard (Set.toFinite _) ne
  apply hs
  apply bound S inferInstance (G.induce S) (localLemma S inferInstance _ (spans S)) _ (spans S)
  intro T ht
  let U : Set V := Subtype.val '' T
  have proper : U ⊂ S := by
    refine ⟨Set.image_subset_iff.mpr (fun x _ => x.property), ?_⟩
    intro sub
    apply ht.2
    intro x _
    obtain ⟨y, hy, e⟩ := sub x.property
    exact (Subtype.ext e : y = x) ▸ hy
  have hu : (G.induce U).Colorable m := by
    by_contra h
    exact (Set.ncard_lt_ncard proper).not_ge (minimal U h)
  exact Colorable.of_hom (induceHom (Embedding.induce S).toHom
    (show Set.MapsTo _ T U from fun x hx => ⟨x, hx, rfl⟩)) hu

end OMA.R_Erdos640_erdos_640_R1_H1_R2_H2_R1
