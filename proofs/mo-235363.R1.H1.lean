import OMAReductions.R_mo_235363_R1

noncomputable section

namespace Ranks

open OMA.S_mo_235363 CantorBendixson Set Topology

/-- Indices code finite lists of sentences. A move splits every
listed cell into two disjoint nonempty subcells. -/
structure Presentation (X : Type) [TopologicalSpace X] where
  cells : ℕ → Set (Set X)
  finite : ∀ i, (cells i).Finite
  clopen : ∀ i U, U ∈ cells i → IsClopen U
  basis : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ i U, cells i = {U} ∧ x ∈ U ∧ U ⊆ V
  move : ℕ → ℕ → Prop
  effective : CoRE move
  divides : ∀ i j, move j i → ∀ U ∈ cells i,
    ∃ V ∈ cells j, ∃ W ∈ cells j,
      V ⊆ U ∧ W ⊆ U ∧ Disjoint V W ∧ V.Nonempty ∧ W.Nonempty
  choose : ∀ i (D : Set X), (∀ U ∈ cells i,
    ∃ x ∈ U ∩ D, ∃ y ∈ U ∩ D, x ≠ y) →
    ∃ j, move j i ∧ ∀ V ∈ cells j, (V ∩ D).Nonempty

variable {X : Type} [TopologicalSpace X]
abbrev D (X : Type) [TopologicalSpace X] (a : Ordinal.{0}) :=
  iteratedDerivedSet (univ : Set X) a

lemma down {a b : Ordinal.{0}} (h : a ≤ b) : D X b ⊆ D X a :=
  iteratedDerivedSet_antitone _ h

lemma closedD (a : Ordinal.{0}) : IsClosed (D X a) :=
  isClosed_iteratedDerivedSet isClosed_univ a

variable (P : Presentation X)

lemma bound {i : ℕ} (h : Acc P.move i) (a : Ordinal.{0})
    (meets : ∀ U ∈ P.cells i, (U ∩ D X a).Nonempty) : a ≤ h.rank := by
  induction h generalizing a with
  | intro i f ih =>
    by_contra! hlt
    let h : Acc P.move i := .intro i f
    have hs : h.rank + 1 ≤ a := Order.succ_le_iff.mpr hlt
    obtain ⟨j,hj,hits⟩ := P.choose i (D X h.rank) (by
      intro U hu
      obtain ⟨x,hx,hxa⟩ := meets U hu
      have hh := down hs hxa
      rw [D,iteratedDerivedSet_succ] at hh
      obtain ⟨y,⟨hy,hyd⟩,hne⟩ := accPt_iff_nhds.mp hh.1 U ((P.clopen _ _ hu).isOpen.mem_nhds hx)
      exact ⟨x,⟨hx,hh.2⟩,y,⟨hy,hyd⟩,hne.symm⟩)
    exact (h.rank_lt_of_rel hj).not_ge (ih j hj _ hits)

lemma moveOfBad {i : ℕ} (hi : ¬ Acc P.move i) :
    ∃ j, P.move j i ∧ ¬ Acc P.move j := by
  by_contra! hn
  exact hi (.intro _ hn)

lemma infinitelyMany (A : Set X)
    (meets : ∀ i, ¬ Acc P.move i → ∀ U ∈ P.cells i, (U ∩ A).Nonempty)
    {i : ℕ} (hi : ¬ Acc P.move i) {U : Set X} (hu : U ∈ P.cells i) :
    (U ∩ A).Infinite := by
  intro hf
  suffices hh : ∀ n : ℕ, ∀ k, ¬ Acc P.move k → ∀ V ∈ P.cells k,
      (V ∩ A).Finite → (V ∩ A).ncard = n → False from
    hh _ _ hi _ hu hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro k hk V hv hfin rfl
    obtain ⟨j,hj,hbad⟩ := moveOfBad P hk
    obtain ⟨W,hw,Z,hz,hsub,hsubz,hd,_,_⟩ := P.divides k j hj V hv
    have he : W ∩ A ⊂ V ∩ A := by
      refine ⟨Set.inter_subset_inter hsub (Set.Subset.refl _),?_⟩
      intro h
      obtain ⟨x,hx,ha⟩ := meets j hbad Z hz
      exact disjoint_left.mp hd (h ⟨hsubz hx,ha⟩).1 hx
    exact ih _ (Set.ncard_lt_ncard he hfin) _ hbad W hw (hfin.subset he.1) rfl

section
variable [CompactSpace X]

lemma hitsAll (a : Ordinal.{0}) :
    ∀ i, ¬ Acc P.move i → ∀ U ∈ P.cells i, (U ∩ D X a).Nonempty := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro i hi U hu
    obtain ⟨j,hj,_⟩ := moveOfBad P hi
    obtain ⟨V,_,_,_,hs,_,_,⟨x,hx⟩,_⟩ := P.divides _ _ hj _ hu
    exact ⟨x,hs hx,by simp [D]⟩
  | add_one a ih =>
    intro i hi U hu
    have hInf := infinitelyMany P _ ih hi hu
    have hC := ((P.clopen _ _ hu).isClosed.inter (closedD a)).isCompact
    obtain ⟨x,⟨hx,hxa⟩,hacc⟩ := hC.isCountablyCompact.exists_accPt_of_infinite
      (Set.Subset.refl _) hInf
    refine ⟨x,hx,?_⟩
    rw [D,iteratedDerivedSet_succ]
    exact ⟨derivedSet_mono _ _ inter_subset_right hacc,hxa⟩
  | limit a ha ih =>
    intro i hi U hu
    rw [D,iteratedDerivedSet_limit ha]
    apply (P.clopen _ _ hu).isClosed.isCompact.inter_iInter_nonempty _ (fun b => closedD _)
    intro s
    by_cases h : s.Nonempty
    · obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => b.val) h
      obtain ⟨x,hx,hd⟩ := ih _ b.property i hi U hu
      exact ⟨x,hx,mem_iInter.mpr fun c => mem_iInter.mpr fun hc => down (hmax c hc) hd⟩
    · obtain ⟨x,hx,_⟩ := ih 0 ha.bot_lt i hi U hu
      exact ⟨x,hx,mem_iInter.mpr fun c => mem_iInter.mpr fun hc => (h ⟨c,hc⟩).elim⟩

include P in
lemma upper : Perfect (D X CK) := by
  refine ⟨closedD _,preperfect_iff_nhds.mpr ?_⟩
  intro x hx V hv
  obtain ⟨i,U,hi,hxu,hs⟩ := P.basis x V hv
  have hu : U ∈ P.cells i := by rw [hi]; exact mem_singleton _
  have bad : ¬ Acc P.move i := by
    intro ha
    have hb : CK ≤ ha.rank := bound P ha CK (by
      rw [hi]
      rintro s (rfl : s = U)
      exact ⟨x,hxu,hx⟩)
    let t : Root := ⟨_,P.effective,i,ha⟩
    exact (Order.lt_succ ha.rank).not_ge ((Ordinal.le_iSup (fun t : Root =>
      Order.succ t.acc.rank) t).trans hb)
  obtain ⟨j,hj,hbad⟩ := moveOfBad P bad
  obtain ⟨A,ha,B,hb,has,hbs,hd,_,_⟩ := P.divides _ _ hj _ hu
  obtain ⟨y,hy,hya⟩ := hitsAll P CK j hbad A ha
  obtain ⟨z,hz,hza⟩ := hitsAll P CK j hbad B hb
  by_cases e : y = x
  · exact ⟨z,⟨hs (hbs hz),hza⟩,fun h => disjoint_left.mp hd hy ((h.trans e.symm) ▸ hz)⟩
  · exact ⟨y,⟨hs (has hy),hya⟩,e⟩

end

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open FirstOrder.Language.Theory.CompleteType
open _root_.CompleteType

lemma sep {x y : Space} (h : x ≠ y) : ∃ p, x ∈ cell p ∧ y ∉ cell p := by
  simp only [ne_eq, SetLike.ext_iff, not_forall, not_iff] at h
  obtain ⟨p,hp⟩ := h
  rcases mem_or_not_mem x p with h|h
  · exact ⟨p,h,by change p ∉ y; rwa [← hp,not_not]⟩
  · rw [not_mem_iff] at h
    refine ⟨∼p,?_,?_⟩
    · simpa only [cell,typesWith_not,mem_compl_iff,mem_typesWith_iff] using h
    · simp only [cell,typesWith_not,mem_compl_iff,not_not,mem_typesWith_iff]
      rwa [← hp]

lemma presented (h : EffectiveSyntax) : Nonempty (Presentation Space) := by
  classical
  obtain ⟨e,he,hre⟩ := h
  let c : ℕ → Set (Set Space) := fun i => cell '' {p | p ∈ e i}
  refine ⟨⟨c,fun i => (e i).finite_toSet.image _,?_,?_,_,hre,?_,?_⟩⟩
  · rintro i _ ⟨p,_,rfl⟩
    exact isClopen_typesWith _
  · intro x V hv
    obtain ⟨_,⟨p,rfl⟩,hx,hs⟩ :=
      isTopologicalBasis_range_typesWith.mem_nhds_iff.mp hv
    obtain ⟨i,hi⟩ := he [p]
    exact ⟨i,cell p,by ext U; simp [c,hi,eq_comm],hx,hs⟩
  · rintro i j ⟨⟨f,hf⟩,good⟩ _ ⟨p,hp,rfl⟩
    have hl : p ⊓ f p ∈ e j := by rw [hf]; exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
    have hr : p ⊓ ∼(f p) ∈ e j := by rw [hf]; exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩
    refine ⟨_,⟨_,hl,rfl⟩,_,⟨_,hr,rfl⟩,?_,?_,?_,good _ hl,good _ hr⟩
    · simp only [cell,typesWith_inf]; exact inter_subset_left
    · simp only [cell,typesWith_inf]; exact inter_subset_left
    · simp only [cell,typesWith_inf,typesWith_not]
      exact disjoint_left.mpr fun _ hl hr => hr.2 hl.2
  · intro i D hD
    have hh : ∀ p, ∃ q, p ∈ e i →
        (cell (p ⊓ q) ∩ D).Nonempty ∧ (cell (p ⊓ ∼q) ∩ D).Nonempty := by
      intro p
      by_cases hp : p ∈ e i
      · obtain ⟨x,hx,y,hy,hxy⟩ := hD _ ⟨p,hp,rfl⟩
        obtain ⟨q,hq,hn⟩ := sep hxy
        refine ⟨q,fun _ => ?_⟩
        simp only [cell,typesWith_inf,typesWith_not]
        exact ⟨⟨x,⟨hx.1,hq⟩,hx.2⟩,⟨y,⟨hy.1,hn⟩,hy.2⟩⟩
      exact ⟨p,fun h => (hp h).elim⟩
    choose f hf using hh
    obtain ⟨j,hj⟩ := he ((e i).flatMap (fun p => [p ⊓ f p, p ⊓ ∼(f p)]))
    have hne : ∀ p ∈ e j, (cell p ∩ D).Nonempty := by
      intro p hp
      rw [hj] at hp
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with rfl|rfl
      · exact (hf _ hq).1
      · exact (hf _ hq).2
    refine ⟨j,⟨⟨f,hj⟩,fun p hp => (hne _ hp).mono inter_subset_left⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hne _ hp

end Ranks

theorem OMA.solution : OMA.R_mo_235363_R1.H1 := by
  intro h
  obtain ⟨P⟩ := Ranks.presented h
  exact Ranks.upper P
