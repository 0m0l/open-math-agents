import OMAStatements.S_mo_203476

namespace OMA.S_mo_203476
variable {A B : Type} {R : A → B → Prop} {S : Finset A} {T : Finset B}

private theorem swapCover (h : cover R S T) : cover (flip R) T S := by
  rintro Y X ⟨hn,hy,hx⟩
  exact (h X Y ⟨hn.symm,hx,hy⟩).symm

private theorem small [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : cover R S T) : Sᶜ.card ≤ 1 ∨ Tᶜ.card ≤ 1 := by
  by_contra! hbig
  obtain ⟨hx,hy⟩ := hbig
  have block {C D : Type} (P : C → D → Prop) (X : Finset C) (Y : Finset D)
      (hh : 1 < X.card) : ∀ a ∉ X, ¬ seesOne P X Y a := by
    rintro a _ (⟨he,_⟩|⟨he,_⟩)
    · omega
    · simp [he] at hh
  rcases h Sᶜ Tᶜ ⟨.inl (Finset.card_pos.mp (by omega)),block _ _ _ hx,block _ _ _ hy⟩ with
    ⟨a,ha,ha'⟩ | ⟨a,ha,ha'⟩
  · exact Finset.mem_compl.mp ha ha'
  · exact Finset.mem_compl.mp ha ha'

private theorem extractSide [Fintype A] [DecidableEq A] (h : cover R S T) :
    ∃ U, peel R U ∧ Sᶜ.card ≤ U.card + 1 := by
  classical
  let U := Sᶜ.filter fun a => ∃ b, R a b
  have many (X : Finset A) (hs : X ⊆ Sᶜ) (hc : 1 < X.card) : ∃ b, one R X b := by
    by_contra hn
    have crit : critical R X ∅ := by
      refine ⟨.inl (Finset.card_pos.mp (by omega)),?_,?_⟩
      · rintro a _ (⟨he,_⟩|⟨he,_⟩)
        · omega
        · simp [he] at hc
      · rintro b _ (⟨he,_⟩|⟨_,hw⟩)
        · simp at he
        · exact hn ⟨b,hw⟩
    rcases h X ∅ crit with ⟨a,ha,ha'⟩ | ⟨b,hb,_⟩
    · exact Finset.mem_compl.mp (hs ha) ha'
    · simp at hb
  have sub : U ⊆ Sᶜ := Finset.filter_subset _ _
  refine ⟨U,?_,?_⟩
  · intro X hs hx
    by_cases hc : 1 < X.card
    · exact many X (Finset.Subset.trans hs sub) hc
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp (hs ha)).2
    exact ⟨b,a,ha,hb,fun z hz _ => Finset.card_le_one.mp (by omega) z hz a ha⟩
  · have he := Finset.card_sdiff_add_card_eq_card sub
    by_contra! hc
    obtain ⟨b,a,ha,hb,_⟩ := many (Sᶜ \ U) Finset.sdiff_subset (by omega)
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp ha
    exact hn (Finset.mem_filter.mpr ⟨hs,b,hb⟩)

private theorem constructSide [Fintype A] [Fintype B] (pl : padded R) (pr : padded (flip R))
    (U : Finset A) (hp : peel R U) :
    ∃ S T, cover R S T ∧ S.card + T.card + U.card + 2 ≤ Fintype.card A + Fintype.card B := by
  classical
  obtain ⟨a,a',hne,ha,ha'⟩ := pl
  obtain ⟨b,b',hne',hb,hb'⟩ := pr
  have notin (z : A) (hz : ∀ y, ¬ R z y) : z ∉ U := by
    intro hu
    obtain ⟨y,x,hx,hxy,_⟩ := hp {z} (Finset.singleton_subset_iff.mpr hu)
      (Finset.singleton_nonempty _)
    rw [Finset.mem_singleton.mp hx] at hxy
    exact hz y hxy
  refine ⟨(insert a U)ᶜ,({b} : Finset B)ᶜ,?_,?_⟩
  · rintro X Y ⟨hn,hx,hy⟩
    by_contra miss
    have subx : X ⊆ insert a U := by
      intro z hz
      by_contra h
      exact miss (.inl ⟨z,hz,Finset.mem_compl.mpr h⟩)
    have suby : Y ⊆ {b} := by
      intro z hz
      by_contra h
      exact miss (.inr ⟨z,hz,Finset.mem_compl.mpr h⟩)
    have empty : Y = ∅ := by
      by_contra h
      obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have he := Finset.mem_singleton.mp (suby hz)
      have eq : Y = {b} := Finset.Subset.antisymm suby
        (Finset.singleton_subset_iff.mpr (he ▸ hz))
      exact hy b' (fun e => hne' (Finset.mem_singleton.mp (suby e)).symm)
        (.inl ⟨by simp [eq],fun z _ => hb' z⟩)
    subst Y
    have non : X.Nonempty := hn.resolve_right (by simp)
    have xu : X \ {a} ⊆ U := by
      intro z hz
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hz
      exact (Finset.mem_insert.mp (subx h1)).resolve_left
        (fun he => h2 (Finset.mem_singleton.mpr he))
    by_cases h : (X \ {a}).Nonempty
    · obtain ⟨y,z,hz,hzy,unique⟩ := hp _ xu h
      apply hy y (by simp)
      refine .inr ⟨rfl,z,(Finset.mem_sdiff.mp hz).1,hzy,?_⟩
      intro w hw hwy
      apply unique w _ hwy
      exact Finset.mem_sdiff.mpr ⟨hw,fun h => ha y ((Finset.mem_singleton.mp h) ▸ hwy)⟩
    · have eq : X = {a} := by
        have sub : X ⊆ {a} := fun z hz => by
          by_contra hh
          exact h ⟨z,Finset.mem_sdiff.mpr ⟨hz,hh⟩⟩
        obtain ⟨z,hz⟩ := non
        exact Finset.Subset.antisymm sub
          (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (sub hz)) ▸ hz))
      exact hx a' (by simp [eq,hne.symm]) (.inl ⟨by simp [eq],by simp⟩)
  · have h1 := Finset.card_le_univ (insert a U)
    have h2 := Finset.card_le_univ ({b} : Finset B)
    rw [Finset.card_insert_of_notMem (notin a ha)] at h1
    rw [Finset.card_singleton] at h2
    rw [Finset.card_compl,Finset.card_compl,Finset.card_insert_of_notMem (notin a ha),
      Finset.card_singleton]
    omega

end OMA.S_mo_203476
open OMA.S_mo_203476

theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  intro A B _ _ R pl pr k
  classical
  constructor
  · rintro ⟨S,T,h,hs⟩
    rcases small h with h1 | h1
    · obtain ⟨W,hw,hc⟩ := extractSide (swapCover h)
      rw [Finset.card_compl] at h1 hc
      exact .inr ⟨W,hw,by omega⟩
    · obtain ⟨U,hu,hc⟩ := extractSide h
      rw [Finset.card_compl] at h1 hc
      exact .inl ⟨U,hu,by omega⟩
  · rintro (⟨U,hp,hk⟩|⟨W,hp,hk⟩)
    · obtain ⟨S,T,h,hs⟩ := constructSide pl pr U hp
      exact ⟨S,T,h,by omega⟩
    · obtain ⟨T,S,h,hs⟩ := constructSide pr pl W hp
      exact ⟨S,T,swapCover h,by omega⟩
