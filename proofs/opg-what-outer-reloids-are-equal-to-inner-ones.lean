import OMAStatements.S_opg_what_outer_reloids_are_equal_to_inner_ones
import Mathlib
open OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones Filter Set
namespace ReloidProof
variable {A B : Type*} (f : Funcoid A B)
private lemma monoC {X U : Set A} {Y V : Set B} (hx : X ⊆ U) (hy : Y ⊆ V) (h : f.contact X Y) : f.contact U V := by
  have h' := (f.union_left X U Y).2 (Or.inl h)
  rw [union_eq_right.mpr hx] at h'
  simpa [union_eq_right.mpr hy] using (f.union_right U Y V).2 (Or.inl h')

private lemma trim {X : Set A} {Y : Set B} (h : f.contact X Y) (s : Finset (Set A × Set B)) (hs : ∀ i ∈ s, ¬ f.contact i.1 i.2) : ∃ U ⊆ X, ∃ V ⊆ Y, f.contact U V ∧ Disjoint (U ×ˢ V) (rectangles s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, Subset.rfl, Y, Subset.rfl, h, by simp [rectangles]⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,V,hV,hc,hd⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have hx : (U \ i.1) ∪ (U ∩ i.1) = U := by ext; simp
    have hy : (V \ i.2) ∪ (V ∩ i.2) = V := by ext; simp
    rw [← hx, f.union_left] at hc
    rw [Set.disjoint_left] at hd
    rcases hc with hc|hc
    · refine ⟨_, (sdiff_subset.trans hU), _, hV, hc, Set.disjoint_left.mpr ?_⟩
      rintro ⟨a,b⟩ ⟨⟨ha,hn⟩,hb⟩ ⟨j,hj,hh⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hn hh.1
      · exact hd ⟨ha,hb⟩ ⟨j,hj,hh⟩
    · rw [← hy, f.union_right] at hc
      rcases hc with hc|hc
      · refine ⟨_, inter_subset_left.trans hU, _, sdiff_subset.trans hV, hc, Set.disjoint_left.mpr ?_⟩
        rintro ⟨a,b⟩ ⟨⟨ha,_⟩,hb,hn⟩ ⟨j,hj,hh⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hn hh.2
        · exact hd ⟨ha,hb⟩ ⟨j,hj,hh⟩
      · exact False.elim (hs i (by simp) (monoC f inter_subset_right inter_subset_right hc))

private lemma cover {R : Set (A × B)} (hr : R ∈ OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.inner f) : ∃ s : Finset (Set A × Set B), rectangles s ⊆ R ∧ Majorizes f (rectangles s) := by
  classical
  let D (i : Set A × Set B) := ¬ f.contact i.1 i.2 ∨ i.1 ×ˢ i.2 ⊆ R
  have hex : ∃ s : Finset (Set A × Set B), (∀ i ∈ s, D i) ∧ ∀ p, p ∈ rectangles s := by
    by_contra! hn
    let S : Set (Set (A × B)) := {t | ∃ i, D i ∧ t = (i.1 ×ˢ i.2)ᶜ}
    obtain ⟨w,hw⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S (by
      intro T hT
      have ht : ∀ t : T, ∃ i, D i ∧ t.val = (i.1 ×ˢ i.2)ᶜ := fun t => hT t.property
      choose g hg he using ht
      obtain ⟨p,hp⟩ := hn (T.attach.image g) (by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨t,_,rfl⟩
        exact hg t)
      refine ⟨p, ?_⟩
      intro t ht
      have ht' : t = _ := he ⟨t,ht⟩
      rw [ht']
      intro hh
      exact hp ⟨_, Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_attach ..,rfl⟩,hh⟩)
    let u := w.map Prod.fst
    let v := w.map Prod.snd
    have avoid (X : Set A) (hx : X ∈ (u : Filter A)) (Y : Set B) (hy : Y ∈ (v : Filter B)) : ¬ D (X,Y) := by
      intro hd
      have hh : (X ×ˢ Y)ᶜ ∈ w := hw ⟨(X,Y),hd,rfl⟩
      exact (Ultrafilter.compl_mem_iff_notMem.mp hh) (inter_mem (Ultrafilter.mem_map.mp hx) (Ultrafilter.mem_map.mp hy))
    have hl : Linked f u v := fun X hx Y hy => by by_contra hn'; exact avoid X hx Y hy (Or.inl hn')
    obtain ⟨X,hx,Y,hy,hsub⟩ := mem_prod_iff.mp (mem_iSup.mp hr ⟨(u,v),hl⟩)
    exact avoid X hx Y hy (Or.inr hsub)
  obtain ⟨s,hs,hcov⟩ := hex
  let g := s.filter (fun i => i.1 ×ˢ i.2 ⊆ R)
  refine ⟨g, ?_, ?_⟩
  · rintro p ⟨i,hi,hp⟩
    exact (Finset.mem_filter.mp hi).2 hp
  · intro X Y hc
    obtain ⟨U,hU,V,hV,hc',hd⟩ := trim f hc (s \ g) (by
      intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
      exact (hs i h1).resolve_right (fun h => h2 (Finset.mem_filter.mpr ⟨h1,h⟩)))
    have hu : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => f.empty_left V (he ▸ hc'))
    have hv : V.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => f.empty_right U (he ▸ hc'))
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    obtain ⟨i,hi,hh⟩ := hcov (a,b)
    refine ⟨a,hU ha,b,hV hb,i,?_,hh⟩
    by_contra hn
    exact Set.disjoint_left.mp hd ⟨ha,hb⟩ ⟨i,Finset.mem_sdiff.mpr ⟨hi,hn⟩,hh⟩

private lemma good (s : Finset (Set A × Set B)) (hm : Majorizes f (rectangles s)) : rectangles s ∈ OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.inner f := by
  classical
  apply mem_iSup.mpr
  rintro ⟨⟨u,v⟩,hl⟩
  apply mem_prod_iff.mpr
  change ∃ X ∈ (u : Filter A), ∃ Y ∈ (v : Filter B), X ×ˢ Y ⊆ rectangles s
  by_contra! hn
  have aux : ∀ t ⊆ s, ∃ X ∈ (u : Filter A), ∃ Y ∈ (v : Filter B), Disjoint (X ×ˢ Y) (rectangles t) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨_,univ_mem,_,univ_mem,by simp [rectangles]⟩
    | @insert i t hi ih =>
      intro hsub
      obtain ⟨X,hx,Y,hy,hd⟩ := ih (Finset.Subset.trans (Finset.subset_insert ..) hsub)
      have hii := hsub (Finset.mem_insert_self i t)
      rw [Set.disjoint_left] at hd
      by_cases h : i.1 ∈ u
      · have h' : i.2 ∉ v := fun h' => (hn i.1 h i.2 h') (fun p hp => ⟨i,hii,hp⟩)
        refine ⟨_,hx,_, inter_mem hy (Ultrafilter.compl_mem_iff_notMem.mpr h'), Set.disjoint_left.mpr ?_⟩
        rintro p ⟨ha,hb,hnot⟩ ⟨j,hj,hh⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hnot hh.2
        · exact hd ⟨ha,hb⟩ ⟨j,hj,hh⟩
      · refine ⟨_,inter_mem hx (Ultrafilter.compl_mem_iff_notMem.mpr h),_,hy,Set.disjoint_left.mpr ?_⟩
        rintro p ⟨⟨ha,hnot⟩,hb⟩ ⟨j,hj,hh⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hnot hh.1
        · exact hd ⟨ha,hb⟩ ⟨j,hj,hh⟩
  obtain ⟨X,hx,Y,hy,hd⟩ := aux s Subset.rfl
  obtain ⟨a,ha,b,hb,hp⟩ := hm X Y (hl X hx Y hy)
  exact Set.disjoint_left.mp hd ⟨ha,hb⟩ hp
end ReloidProof
open ReloidProof
theorem OMA.solution : type_of% @OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones.main := by
  intro A B f
  have hout (R) (hm : Majorizes f R) : R ∈ outer f := le_principal_iff.mp (iInf_le _ (⟨R,hm⟩ : {R // Majorizes f R}))
  constructor
  · intro he R hm
    exact cover f (he.symm ▸ hout R hm)
  · intro h
    apply le_antisymm
    · apply le_iInf
      intro R
      obtain ⟨s,hs,hm⟩ := h R.val R.property
      exact le_principal_iff.mpr (mem_of_superset (good f s hm) hs)
    · intro R hr
      obtain ⟨s,hs,hm⟩ := cover f hr
      exact mem_of_superset (hout _ hm) hs
