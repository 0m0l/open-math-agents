import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Cone all-triples 34-block 16-triple proof for H1. -/

open Finset
open scoped Classical

namespace E19ConeTriples

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

-- When two disjoint point sets both meet a block, their cross pair identifies it.
private lemma crossBound (F : Space) (X Y : Block) (hXY : Disjoint X Y)
    (hl : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hm : ∀ a ∈ F, (X ∩ a).Nonempty ∧ (Y ∩ a).Nonempty) :
    F.card ≤ X.card * Y.card := by
  have hpick : ∀ a ∈ F, ∃ p ∈ X ×ˢ Y, p.1 ∈ a ∧ p.2 ∈ a := by
    intro a ha
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hm a ha
    exact ⟨(x,y), mem_product.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩,
      (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩
  choose f hf hf₁ hf₂ using hpick
  rw [← card_product]
  refine card_le_card_of_injOn (fun a => if h : a ∈ F then f a h else (0,0)) ?_ ?_
  · intro a ha
    have ha' : a ∈ F := Finset.mem_coe.mp ha
    exact Finset.mem_coe.mpr (by simpa only [dif_pos ha'] using hf a ha')
  · intro a ha b hb heq
    change a ∈ F at ha
    change b ∈ F at hb
    simp only [dif_pos ha, dif_pos hb] at heq
    by_contra hab
    obtain ⟨hx,hy⟩ := mem_product.mp (hf a ha)
    have hxy : (f a ha).1 ≠ (f a ha).2 := by
      intro h
      exact disjoint_left.mp hXY hx (h ▸ hy)
    have hsub : ({(f a ha).1, (f a ha).2} : Block) ⊆ a ∩ b := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_inter.mpr ⟨hf₁ a ha, heq ▸ hf₁ b hb⟩
      · exact mem_inter.mpr ⟨hf₂ a ha, heq ▸ hf₂ b hb⟩
    have hcard := card_le_card hsub
    rw [card_pair hxy] at hcard
    have := hl a ha b hb hab
    omega

-- No two blocks outside a family can both meet all of its 13 or more blocks.
private lemma commonBound {H F : Space} (hFH : F ⊆ H)
    (hl : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (hd : ∀ x : Fin 12, (H.filter fun b => x ∈ b).card ≤ 10)
    {a b : Block} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (ha3 : a.card ≤ 3) (hb3 : b.card ≤ 3) (haF : a ∉ F) (hbF : b ∉ F)
    (hm : ∀ e ∈ F, (a ∩ e).Nonempty ∧ (b ∩ e).Nonempty) :
    F.card ≤ 12 := by
  by_cases hdab : Disjoint a b
  · exact (crossBound F a b hdab (fun e he f hf => hl e (hFH he) f (hFH hf)) hm).trans
      ((Nat.mul_le_mul ha3 hb3).trans (by decide))
  have hne : (a ∩ b).Nonempty := by
    by_contra h
    exact hdab (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
  have hi : (a ∩ b).card = 1 := by
    have := card_pos.mpr hne
    have := hl a ha b hb hab
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hi
  have hxab : x ∈ a ∩ b := by rw [hx]; simp
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hxab
  let Fx := F.filter (fun e => x ∈ e)
  let Fo := F.filter (fun e => x ∉ e)
  have hs : Fx.card + Fo.card = F.card :=
    card_filter_add_card_filter_not (s := F) (fun e => x ∈ e)
  have hAx : insert a (insert b Fx) ⊆ H.filter (fun e => x ∈ e) := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨ha,hxa⟩, insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hb,hxb⟩, ?_⟩⟩
    intro e he
    exact mem_filter.mpr ⟨hFH (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hx8 : Fx.card ≤ 8 := by
    have hc := (card_le_card hAx).trans (hd x)
    rw [card_insert_of_notMem (show a ∉ insert b Fx by
      simp only [mem_insert, not_or]
      exact ⟨hab, fun he => haF (mem_filter.mp he).1⟩),
      card_insert_of_notMem (show b ∉ Fx from fun he => hbF (mem_filter.mp he).1)] at hc
    omega
  have hexy : Disjoint (a.erase x) (b.erase x) := by
    rw [disjoint_left]
    intro v hv hw
    have hvab := mem_inter.mpr ⟨(mem_erase.mp hv).2, (mem_erase.mp hw).2⟩
    rw [hx, mem_singleton] at hvab
    exact (mem_erase.mp hv).1 hvab
  have ho : Fo.card ≤ (a.erase x).card * (b.erase x).card := by
    apply crossBound Fo _ _ hexy
    · exact fun e he f hf => hl e (hFH (mem_filter.mp he).1) f (hFH (mem_filter.mp hf).1)
    · intro e he
      obtain ⟨heF,hex⟩ := mem_filter.mp he
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hm e heF
      obtain ⟨hua,hue⟩ := mem_inter.mp hu
      obtain ⟨hvb,hve⟩ := mem_inter.mp hv
      exact ⟨⟨u,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => hex (h ▸ hue),hua⟩,hue⟩⟩,
        ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => hex (h ▸ hve),hvb⟩,hve⟩⟩⟩
  rw [card_erase_of_mem hxa, card_erase_of_mem hxb] at ho
  have ho4 := ho.trans (Nat.mul_le_mul (show a.card - 1 ≤ 2 by omega)
    (show b.card - 1 ≤ 2 by omega))
  omega

-- A Tutte violator would have a component of size at least 13 and at least
-- two outside blocks. Each outside block must meet every block of the component.
private lemma pairColor (K : Space) (hk : K.card ≤ 23)
    (hs : ∀ a ∈ K, 2 ≤ a.card) (h3 : ∀ a ∈ K, a.card ≤ 3)
    (hl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hd : ∀ x : Fin 12, (K.filter fun b => x ∈ b).card ≤ 10) :
    ∃ c : K → Fin 12,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
      (∀ γ, (K.attach.filter (fun A => c A = γ)).card ≤ 2) := by
  have hk24 : K.card ≤ 2 * 12 := by omega
  obtain ⟨P,Q,hP,hQ,hiP,hiQ,hne,hdisj⟩ := E19Wave5.tutte_matching_or_violator K hk24 (by
    intro H hHK
    by_contra! hv
    have hviol : 2 * 12 + 1 ≤ _ := Nat.succ_le_of_lt hv
    have hh := (card_le_card hHK).trans hk
    have hls : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb => hl a (hHK ha) b (hHK hb)
    obtain ⟨C,hadd,hRlt,_,hp,_,_,_,hupper,_⟩ :=
      E19Wave5.violator_lower_bounds H (r := 2) (by decide) (fun a ha => hs a (hHK ha)) hls hviol
    let V := {A : Block // A ∈ H}
    let k := Fintype.card C.supp
    let R := H.card - k
    change k + R = H.card at hadd
    change R < 12 at hRlt
    change 2 * (12 - R) + 1 ≤ k at hp
    change 4 * R ≤ 2 * (2 * (12 - R) + 1) at hupper
    have hk13 : 13 ≤ k := by omega
    have hR2 : 2 ≤ R := by omega
    let F : Space := H.filter (fun A => ∃ hA : A ∈ H, (⟨A,hA⟩ : V) ∈ C.supp)
    have hFH : F ⊆ H := filter_subset _ _
    have hFk : F.card = k := by
      refine card_bij (t := (univ : Finset C.supp)) (fun A hA =>
        ⟨⟨A,hFH hA⟩, (mem_filter.mp hA).2.choose_spec⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : C.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, mem_filter.mpr ⟨e.1.2,⟨e.1.2,e.2⟩⟩,
          Subtype.ext (Subtype.ext rfl)⟩) |>.trans (by simp [k])
    have hRem : (H \ F).card = R := by rw [card_sdiff_of_subset hFH, hFk]
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (H \ F).card by omega)
    have hmeet (e : Block) (he : e ∈ H \ F) (f : Block) (hf : f ∈ F) :
        (e ∩ f).Nonempty := by
      obtain ⟨heH, heF⟩ := mem_sdiff.mp he
      have heC : (⟨e,heH⟩ : V) ∉ C.supp :=
        fun h => heF (mem_filter.mpr ⟨heH,⟨heH,h⟩⟩)
      have hfC : (⟨f,hFH hf⟩ : V) ∈ C.supp := (mem_filter.mp hf).2.choose_spec
      by_contra h
      apply heC
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr
      refine (SimpleGraph.ConnectedComponent.eq.mpr ?_).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp hfC)
      apply SimpleGraph.Adj.reachable
      exact ⟨fun heq => by have hef : e = f := congrArg Subtype.val heq; rw [hef] at heF; exact heF hf,
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
    have haH := (mem_sdiff.mp ha).1
    have hbH := (mem_sdiff.mp hb).1
    have hbound := commonBound hFH hls
      (fun x => (card_le_card (filter_subset_filter _ hHK)).trans (hd x))
      haH hbH hab (h3 a (hHK haH)) (h3 b (hHK hbH)) (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
      (fun f hf => ⟨hmeet a ha f hf, hmeet b hb f hf⟩)
    omega)
  exact E19Wave5.coloring_of_disjoint_matching_card_le_two K hk24 P Q hP hQ hiP hiQ hne hdisj

private lemma pair_eq {b : Block} {u v : Fin 12} (huv : u ≠ v)
    (hb : b.card = 2) (hu : u ∈ b) (hv : v ∈ b) : b = {u, v} := by
  apply (eq_of_subset_of_card_le _ _).symm
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [card_pair huv, hb]

private lemma coneEdges (L : Space) (z : Fin 12)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hz : ∀ a ∈ L, z ∈ a → a.card = 2) :
    (L.filter fun e => e.card = 2 ∧ z ∈ e).card = 11 := by
  have heq : (L.filter fun e => e.card = 2 ∧ z ∈ e) = (univ.erase z).image (fun x => ({z,x} : Block)) := by
    apply Finset.ext
    intro e
    constructor
    · intro he
      obtain ⟨heL, he2, hze⟩ := mem_filter.mp he
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hze, he2]; decide :
        0 < (e.erase z).card)
      obtain ⟨hxz, hxe⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x, by simp [hxz], (pair_eq hxz.symm he2 hze hxe).symm⟩
    · rintro he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      have hxz := (mem_erase.mp hx).1
      obtain ⟨e, heL, hze, hxe⟩ := hcov z x hxz.symm
      rw [pair_eq hxz.symm (hz e heL hze) hze hxe] at heL
      exact mem_filter.mpr ⟨heL, card_pair hxz.symm, by simp⟩
  rw [heq, card_image_of_injOn, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
  intro x hx y _ h
  change ({z,x} : Block) = {z,y} at h
  have hxy : x ∈ ({z,y} : Block) := by
    rw [← h]
    exact mem_insert_of_mem (mem_singleton_self x)
  simpa [(mem_erase.mp hx).1] using hxy

end E19ConeTriples

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro L hs hl hc h3 h34 _ hw _ _
  let W := (L.filter fun b => 3 ≤ b.card).biUnion id
  obtain ⟨z, _, hzW⟩ := not_subset.mp (show ¬ univ ⊆ W from fun h => by
    have hle := card_le_card h
    rw [card_univ, Fintype.card_fin] at hle
    change W.card = 11 at hw
    omega)
  have hz : ∀ a ∈ L, z ∈ a → a.card = 2 := by
    intro a ha hza
    have := hs a ha
    by_contra h
    exact hzW (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,by omega⟩,hza⟩)
  let K := L.filter (fun a => z ∉ a)
  have hkL : K ⊆ L := filter_subset _ _
  have hstar := E19ConeTriples.coneEdges L z hc hz
  have heq : L.filter (fun a => z ∈ a) = L.filter (fun a => a.card = 2 ∧ z ∈ a) := by
    ext a
    simp only [mem_filter]
    exact ⟨fun ⟨ha,hza⟩ => ⟨ha,hz a ha hza,hza⟩, fun ⟨ha,_,hza⟩ => ⟨ha,hza⟩⟩
  have hsplit := card_filter_add_card_filter_not (s := L) (p := fun a => z ∈ a)
  rw [heq, hstar] at hsplit
  change 11 + K.card = L.card at hsplit
  have hd (x : Fin 12) : (K.filter fun a => x ∈ a).card ≤ 10 := by
    by_cases hx : x = z
    · subst x
      simp [K, filter_filter]
    · obtain ⟨e,he,hze,hxe⟩ := hc z x (Ne.symm hx)
      have hnot : e ∉ K.filter (fun a => x ∈ a) := fun h =>
        (mem_filter.mp (mem_filter.mp h).1).2 hze
      have hins : insert e (K.filter fun a => x ∈ a) ⊆ L.filter (fun a => x ∈ a) :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨he,hxe⟩,filter_subset_filter _ hkL⟩
      have hle := card_le_card hins
      rw [card_insert_of_notMem hnot] at hle
      have := E19Wave5.vertex_deg_le (r := 2) L hs hl x
      omega
  apply E19ConeLow.extendCone L hs hl hc (fun a ha => (h3 a ha).trans (by decide)) z hz
  exact E19ConeTriples.pairColor K (by omega) (fun a ha => hs a (hkL ha))
    (fun a ha => h3 a (hkL ha)) (fun a ha b hb => hl a (hkL ha) b (hkL hb)) hd
