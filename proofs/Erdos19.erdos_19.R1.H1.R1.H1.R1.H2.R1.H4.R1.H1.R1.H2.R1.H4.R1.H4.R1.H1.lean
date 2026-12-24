import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-! Three high points are resolved by Kempe degree bounds and 3-star Hall extension. -/

open private Space IsProper Colorable inc deg E2 L3
  IsLinSpace IsLinSpace.mk sum_inc_card_sub_one_eq_11 kempe_color_hits_partner_12
  identities_12 space_card_eq_E2_add_L3 deg_eq_E2_add_L3 deg_E2_add_two_L3_le_11
  inc_star1_card_le_one g2_card_lower_bounds H8
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open private E19H1H2H4.Setup
  E19H1H2H4.Setup.size E19H1H2H4.Setup.linear E19H1H2H4.Setup.covers
  E19H1H2H4.Setup.upper E19H1H2H4.Setup.five_lower E19H1H2H4.Setup.lines_upper
  E19H1H2H4.Setup.support
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

open private E19HighPairs.Frame E19HighPairs.Frame.mk E19HighPairs.Frame.size
  E19HighPairs.Frame.linear E19HighPairs.Frame.cover E19HighPairs.Frame.upper
  E19HighPairs.Frame.pentad E19HighPairs.Frame.card_upper E19HighPairs.Frame.full
  E19HighPairs.MinCritical E19HighPairs.high E19HighPairs.degree
  E19HighPairs.pairDegree E19HighPairs.largeDegree E19HighPairs.Big E19HighPairs.Small
  E19HighPairs.Block E19HighPairs.volume
  E19HighPairs.pair_lower E19HighPairs.pentad_budget E19HighPairs.high_incidence
  E19HighPairs.sum_degree E19HighPairs.volume_upper E19HighPairs.degree_split
  E19HighPairs.degree_upper E19HighPairs.degree_budget
  E19HighPairs.fiber E19HighPairs.pairing E19HighPairs.pair_surplus
  E19HighPairs.pair_of_inc E19HighPairs.pair_endpoint E19HighPairs.inc_union_card
  E19HighPairs.neighbors E19HighPairs.neighbors_card
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1

namespace E19PentadFiveHigh

open Finset

open E19HighPairs (Frame)

private abbrev Block := E19HighPairs.Block
private abbrev volume := E19HighPairs.volume

private structure CriticalCore (L S : Space) : Prop where
  sub : S ⊆ L
  uncolorable : ¬ Colorable S
  erase_colorable : ∀ e ∈ S, Colorable (S.erase e)
  volume_le : volume S ≤ 85

private def neighbors (S : Space) (v : Fin 12) : Block :=
  univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S

private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩

private lemma neighbors_card_eq_pairDegree (S : Space) (v : Fin 12) :
    (neighbors S v).card = E19HighPairs.pairDegree S v := by
  apply card_bij (fun w _ => ({v, w} : Block))
  · intro w hw
    obtain ⟨_, hne, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨he, by simp⟩
  · intro w hw z hz heq
    have hne := (mem_filter.mp hw).2.1
    have hm : w ∈ ({v, z} : Block) := heq ▸ (by simp : w ∈ ({v, w} : Block))
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_left hne
  · intro e he
    obtain ⟨he2, hve⟩ := mem_filter.mp he
    obtain ⟨heS, hcard⟩ := mem_filter.mp he2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    simp only [mem_insert, mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨b, mem_filter.mpr ⟨mem_univ _, hab.symm, mem_filter.mpr ⟨heS, card_pair hab⟩⟩, rfl⟩
    · rw [pair_comm] at heS
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, hab, mem_filter.mpr ⟨heS, card_pair hab.symm⟩⟩, pair_comm _ _⟩

private def used (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  (inc M v).image c

private def free (M : Space) (c : Block → Fin 12) (v : Fin 12) : Block :=
  univ \ used M c v

private lemma used_inj {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : Set.InjOn c (inc M x : Set Block) := by
  intro a ha b hb heq
  by_contra hne
  obtain ⟨haM, hxa⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM, hxb⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hne ⟨x, mem_inter.mpr ⟨hxa, hxb⟩⟩ heq

private lemma card_used {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (x : Fin 12) : (used M c x).card = deg M x :=
  card_image_of_injOn (used_inj hp x)

private lemma mem_used {M : Space} {c : Block → Fin 12} {x : Fin 12}
    {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ∈ used M c x :=
  mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, rfl⟩

private lemma free_spec {M : Space} {c : Block → Fin 12} {x i : Fin 12}
    (hi : i ∈ free M c x) {b : Block} (hb : b ∈ M) (hxb : x ∈ b) : c b ≠ i := by
  intro h
  exact (mem_sdiff.mp hi).2 (h ▸ mem_used hb hxb)


private lemma free_size {M : Space} {c : Block → Fin 12} (hp : IsProper M c) (x : Fin 12) :
    (free M c x).card + deg M x = 12 := by
  change (univ \ used M c x).card + deg M x = 12
  rw [← card_used hp, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]

private lemma erase_degree {S : Space} {e : Block} (he : e ∈ S) {x : Fin 12} (hx : x ∈ e) :
    deg (S.erase e) x + 1 = deg S x := by
  have heq : inc (S.erase e) x = (inc S x).erase e := by
    ext b
    simp only [inc, mem_erase, mem_filter]
    tauto
  unfold deg
  rw [heq]
  exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)

private lemma used_cover {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) :
    used (S.erase {x,y}) c x ∪ used (S.erase {x,y}) c y = univ := by
  let e : Block := {x,y}
  let M := S.erase e
  have he : e ∈ S := (pair_mem_of_neighbor hy).2
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert e M) f := by
    rw [show insert e M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  ext i
  simp only [mem_union,mem_univ,iff_true]
  by_contra! h
  have hx' : i ∈ free M c x := mem_sdiff.mpr ⟨mem_univ _,h.1⟩
  have hy' : i ∈ free M c y := mem_sdiff.mpr ⟨mem_univ _,h.2⟩
  exact (kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm
    (notMem_erase _ _) hn hp (fun _ => free_spec hx') (fun _ => free_spec hy')).1 rfl

private lemma one_shared {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    ∃ k : Fin 12, used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k} := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  have hh := card_union_add_card_inter (used M c x) (used M c y)
  rw [used_cover hc hy hp,card_univ,Fintype.card_fin,card_used hp,card_used hp] at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  change 12 + (used M c x ∩ used M c y).card = deg M x + deg M y at hh
  apply card_eq_one.mp
  change (used M c x ∩ used M c y).card = 1
  omega

private def support (M : Space) (c : Block → Fin 12) (i : Fin 12) : Block :=
  (M.filter fun b => c b = i).biUnion id

private lemma support_iff {M : Space} {c : Block → Fin 12} {z i : Fin 12} :
    z ∈ support M c i ↔ i ∈ used M c z := by
  simp only [support,mem_biUnion,mem_filter,id_eq,used,mem_image,inc]
  tauto

private lemma support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    (i : Fin 12) : (support M c i).card = ∑ b ∈ M.filter (fun b => c b = i), b.card := by
  apply card_biUnion
  intro a ha b hb hab
  rw [Function.onFun,disjoint_left]
  intro z hza hzb
  obtain ⟨haM,hai⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hbM,hbi⟩ := mem_filter.mp (mem_coe.mp hb)
  exact hp a haM b hbM hab ⟨z,mem_inter.mpr ⟨hza,hzb⟩⟩ (hai.trans hbi.symm)

private lemma sum_support_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c) :
    ∑ i : Fin 12, (support M c i).card = ∑ b ∈ M, b.card := by
  simp only [support_card hp]
  exact sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) _

private lemma frame_unique {L : Space} (h : Frame L) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) {x z : Fin 12} (hxz : x ≠ z)
    (hxa : x ∈ a) (hza : z ∈ a) (hxb : x ∈ b) (hzb : z ∈ b) : a = b := by
  by_contra hn
  have hs : ({x,z} : Block) ⊆ a ∩ b := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · obtain rfl := mem_singleton.mp hw
      exact mem_inter.mpr ⟨hza,hzb⟩
  have hc := card_le_card hs
  rw [card_pair hxz] at hc
  have hl := Frame.linear h a ha b hb hn
  omega

set_option maxHeartbeats 800000 in
/-- A color needs a distinct point for every block it hits through the
center, in addition to its point at the other endpoint. -/
theorem support_load {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (P : Space) (hP : P ⊆ inc (S.erase {x,y}) x)
    (hHit : ∀ b ∈ P, ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z) :
    P.card + 1 ≤ (support (S.erase {x,y}) c i).card := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hyU : y ∈ U := support_iff.mpr hi
  choose p hp hp' using hHit
  let f : Block → Fin 12 := fun b => if hb : b ∈ P then p b hb else x
  have hpt (b : Block) (hb : b ∈ P) :
      f b ∈ b.erase x ∧ f b ∈ U := by
    simpa only [f,dif_pos hb] using And.intro (hp b hb) (support_iff.mpr (hp' b hb))
  have hsub : P.image f ⊆ U.erase y := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb)
    obtain ⟨hzb,hzU⟩ := hpt b hb
    refine mem_erase.mpr ⟨fun heq => ?_,hzU⟩
    have he' : b = ({x,y} : Block) := frame_unique h
      (CriticalCore.sub hc (mem_of_mem_erase hbM)) (CriticalCore.sub hc he) hxy
      hxb (heq ▸ mem_of_mem_erase hzb) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _))
    exact (mem_erase.mp hbM).1 he'
  have hfi : Set.InjOn f (P : Set Block) := by
    intro b hb a ha hba
    have hb' := mem_coe.mp hb
    have ha' := mem_coe.mp ha
    obtain ⟨hbM,hxb⟩ := mem_filter.mp (hP hb')
    obtain ⟨haM,hxa⟩ := mem_filter.mp (hP ha')
    have hzb := (hpt b hb').1
    have hza := (hpt a ha').1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase hbM))
      (CriticalCore.sub hc (mem_of_mem_erase haM)) (mem_erase.mp hzb).1.symm hxb
      (mem_of_mem_erase hzb) hxa (hba.symm ▸ mem_of_mem_erase hza)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hfi] at hcard
  have heq := card_erase_add_one hyU
  change P.card + 1 ≤ U.card
  omega


private lemma neighbor_rev {S : Space} {x y : Fin 12} (h : y ∈ neighbors S x) :
    x ∈ neighbors S y := by
  obtain ⟨_,hyx,he⟩ := mem_filter.mp h
  rw [pair_comm x y] at he
  exact mem_filter.mpr ⟨mem_univ _,hyx.symm,he⟩

private lemma hit {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hj : c b ∈ free (S.erase {x,y}) c y) :
    ∃ z ∈ b.erase x, i ∈ used (S.erase {x,y}) c z := by
  have hn : ¬ ∃ f : Block → Fin 12, IsProper (insert {x,y} (S.erase {x,y})) f := by
    rw [insert_erase (pair_mem_of_neighbor hy).2]
    exact CriticalCore.uncolorable hc
  obtain ⟨_,X,hXM,hcX,hxX,_,_,_,_,z,hzX,Z,hZM,hcZ,hzZ⟩ :=
    kempe_color_hits_partner_12 (pair_mem_of_neighbor hy).1.symm (notMem_erase _ _) hn hp
      (fun _ => free_spec hi) (fun _ => free_spec hj)
  have hX : X = b := used_inj hp x
    (mem_coe.mpr (mem_filter.mpr ⟨hXM,hxX⟩))
    (mem_coe.mpr (mem_filter.mpr ⟨hb,hx⟩)) hcX
  exact ⟨z,hX ▸ hzX,hcZ ▸ mem_used hZM hzZ⟩

private lemma unique_shared {M : Space} {c : Block → Fin 12} {x y k : Fin 12}
    (hC : used M c x ∩ used M c y = {k}) {b : Block} (hb : b ∈ M)
    (hx : x ∈ b) (hn : c b ≠ k) : c b ∈ free M c y := by
  refine mem_sdiff.mpr ⟨mem_univ _,fun hy => ?_⟩
  exact hn (mem_singleton.mp (hC ▸ mem_inter.mpr ⟨mem_used hb hx,hy⟩))

private lemma mem_pair_other {x z w : Fin 12} (h : w ∈ ({x,z} : Block)) (hne : w ≠ x) :
    w = z := mem_singleton.mp ((mem_insert.mp h).resolve_left hne)

private def Hits (M : Space) (c : Block → Fin 12) (x : Fin 12)
    (b : Block) (i : Fin 12) : Prop :=
  ∃ z ∈ b.erase x, i ∈ used M c z

private lemma hits_reverse {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hyb : y ∈ b)
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c y)
    (hj : c b ∈ free (S.erase {x,y}) c x) :
    Hits (S.erase {x,y}) c y b i := by
  rw [← pair_comm y x] at hp hb hi hj ⊢
  exact hit hc (neighbor_rev hy) hp hb hyb hi hj

private lemma update_proper {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X : Block} {i : Fin 12} (hi : ∀ z ∈ X, i ∈ free M c z) :
    IsProper M (fun b => if b = X then i else c b) := by
  classical
  have havoid (b : Block) (hb : b ∈ M) (h : (X ∩ b).Nonempty) : c b ≠ i := by
    obtain ⟨v,hv⟩ := h
    exact free_spec (hi v (mem_inter.mp hv).1) hb (mem_inter.mp hv).2
  intro a ha b hb hab hint
  change (if a = X then i else c a) ≠ (if b = X then i else c b)
  by_cases haX : a = X
  · rw [if_pos haX, if_neg (haX ▸ hab).symm]
    exact (havoid b hb (haX ▸ hint)).symm
  · by_cases hbX : b = X
    · rw [if_neg haX, if_pos hbX]
      rw [inter_comm, hbX] at hint
      exact havoid a ha hint
    · simpa only [if_neg haX, if_neg hbX] using hp a ha b hb hab hint

private lemma endpoint_separate {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {b : Block}
    (hb : b ∈ S.erase {x,y}) (hx : x ∈ b) : y ∉ b := by
  intro hyb
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  exact (mem_erase.mp hb).1 (frame_unique h
    (CriticalCore.sub hc (mem_of_mem_erase hb)) (CriticalCore.sub hc he) hxy
    hx hyb (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))

/- If the shared block at the first endpoint can take a missing color, the
other shared block meets every color missing at its endpoint. The old shared
color also covers the first block in addition to its new first-step targets. -/
set_option maxHeartbeats 1000000 in
private lemma deficit_transfer {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {k : Fin 12} {X Y : Block} (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) :
    (∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) ∧
      deg (S.erase {x,y}) x + X.card ≤ (support (S.erase {x,y}) c k).card := by
  classical
  let M := S.erase ({x,y} : Block)
  have hik : i ≠ k := fun hh => free_spec hi hxM hxX (hxk.trans hh.symm)
  have hnY : Y ≠ X := fun hh => endpoint_separate h hc hy hxM hxX (hh ▸ hyY)
  let f : Block → Fin 12 := fun b => if b = X then i else c b
  have hfX : f X = i := if_pos rfl
  have hfY : f Y = k := (if_neg hnY).trans hyk
  have hf : IsProper M f := update_proper hp (fun z hz => by
    by_cases hzx : z = x
    · exact hzx.symm ▸ hi
    · exact mem_sdiff.mpr ⟨mem_univ _,fun hh => hmiss ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hh⟩⟩)
  have hkfree : k ∈ free M f x := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hused
    obtain ⟨b,hb,hbk⟩ := mem_image.mp hused
    by_cases hbX : b = X
    · exact hik (hfX.symm.trans (hbX ▸ hbk))
    · have hbc : c b = k := (if_neg hbX).symm.trans hbk
      exact hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
  have hjne (j : Fin 12) (hj : j ∈ free M c y) : j ≠ i ∧ j ≠ k := by
    refine ⟨fun hji => ?_, fun hjk => free_spec hj hyM hyY (hyk.trans hjk.symm)⟩
    rcases mem_union.mp (used_cover hc hy hp ▸ mem_univ i) with hu | hu
    · exact (mem_sdiff.mp hi).2 hu
    · exact (mem_sdiff.mp hj).2 (hji.symm ▸ hu)
  have hpres (z j : Fin 12) (hji : j ≠ i) (hjk : j ≠ k) :
      j ∈ used M f z ↔ j ∈ used M c z := by
    simp only [used,mem_image]
    constructor <;> rintro ⟨b,hb,hcol⟩ <;> refine ⟨b,hb,?_⟩
    · have hbX : b ≠ X := fun hh => hji ((hh ▸ hcol).symm.trans hfX)
      exact (if_neg hbX).symm.trans hcol
    · have hbX : b ≠ X := fun hh => hjk ((hh ▸ hcol).symm.trans hxk)
      exact (if_neg hbX).trans hcol
  constructor
  · intro j hj
    have hh := hjne j hj
    have hjf : j ∈ free M f y := mem_sdiff.mpr
      ⟨mem_univ _,fun hh' => (mem_sdiff.mp hj).2 ((hpres y j hh.1 hh.2).mp hh')⟩
    obtain ⟨z,hz,hu⟩ := hits_reverse hc hy hf hyM hyY hjf (hfY.symm ▸ hkfree)
    exact ⟨z,hz,(hpres z j hh.1 hh.2).mp hu⟩
  · let P := (inc M x).erase X
    have hhit (b : Block) (hb : b ∈ P) : Hits M f x b k := by
      obtain ⟨hbX,hb⟩ := mem_erase.mp hb
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hh => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hh.trans hxk.symm))
      have hbi : c b ≠ i := free_spec hi hbM hxb
      have hfree := unique_shared hk hbM hxb hbk
      have hfb : f b ∈ free M f y := by
        rw [show f b = c b from if_neg hbX]
        exact mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hfree).2
          ((hpres y (c b) hbi hbk).mp hh)⟩
      exact hit hc hy hf hbM hxb hkfree hfb
    have hload := support_load h hc hy (hfY ▸ mem_used (c := f) hyM hyY)
      P (erase_subset _ _) hhit
    have hPc : P.card + 1 = deg M x :=
      card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
    have hsub : support M f k ⊆ support M c k := by
      intro z hz
      obtain ⟨b,hb,hfbk⟩ := mem_image.mp (support_iff.mp hz)
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hfbk))
      exact support_iff.mpr (mem_image.mpr ⟨b,hb,(if_neg hbX).symm.trans hfbk⟩)
    have hXS : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    have hdis : Disjoint X (support M f k) := by
      rw [disjoint_left]
      intro z hz hs
      obtain ⟨b,hb,hbk⟩ := mem_image.mp (support_iff.mp hs)
      obtain ⟨hbM,hzb⟩ := mem_filter.mp hb
      have hbX : b ≠ X := fun hh => hik (hfX.symm.trans (hh ▸ hbk))
      exact hp b hbM X hxM hbX ⟨z,mem_inter.mpr ⟨hzb,hz⟩⟩
        ((if_neg hbX).symm.trans (hbk.trans hxk.symm))
    have hh := card_le_card (union_subset hXS hsub)
    rw [card_union_of_disjoint hdis] at hh
    change P.card + 1 ≤ (support M f k).card at hload
    change deg M x + X.card ≤ (support M c k).card
    omega

set_option maxHeartbeats 1200000 in
private lemma shared_volume {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hdeg : deg S x + deg S y = 15)
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    (extra : ℕ) (hext : extra ≤ 1)
    (hsatX : extra = 1 → ∀ i ∈ free (S.erase {x,y}) c x, Hits (S.erase {x,y}) c x X i)
    (hsatY : ∀ j ∈ free (S.erase {x,y}) c y, Hits (S.erase {x,y}) c y Y j) :
    let M := S.erase ({x,y} : Block)
    (free M c x).card * (deg M x + extra) +
      (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := free M c x
  let B := free M c y
  let K : Block := {k}
  let P := (inc M x).erase X
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  have hdx := erase_degree he (mem_insert_self x {y})
  have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have hxsize := free_size hp x
  have hysize := free_size hp y
  have hxk' := hxk ▸ mem_used (c := c) hxM hxX
  have hyk' := hyk ▸ mem_used (c := c) hyM hyY
  have hcov := used_cover hc hy hp
  have hAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    rcases mem_union.mp (hcov.symm ▸ mem_univ i) with hx | hy
    · exact (mem_sdiff.mp hi).2 hx
    · exact (mem_sdiff.mp hj).2 hy
  have hABK : Disjoint (A ∪ B) K := disjoint_left.mpr fun i hab hik => by
    obtain rfl := mem_singleton.mp hik
    rcases mem_union.mp hab with hx | hy
    · exact (mem_sdiff.mp hx).2 hxk'
    · exact (mem_sdiff.mp hy).2 hyk'
  have hall : A ∪ B ∪ K = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hABK,card_union_of_disjoint hAB,
      show K.card = 1 from card_singleton _,card_univ,Fintype.card_fin]
    change A.card + deg M x = 12 at hxsize
    change B.card + deg M y = 12 at hysize
    change deg M x + 1 = deg S x at hdx
    change deg M y + 1 = deg S y at hdy
    omega
  have hA (i : Fin 12) (hi : i ∈ A) : deg M x + extra ≤ (support M c i).card := by
    have hiY := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2
    have hh (b : Block) (hb : b ∈ inc M x) (hbX : b ≠ X) : Hits M c x b i := by
      obtain ⟨hbM,hxb⟩ := mem_filter.mp hb
      have hbk : c b ≠ k := fun hbc => hbX (used_inj hp x (mem_coe.mpr hb)
        (mem_coe.mpr (mem_filter.mpr ⟨hxM,hxX⟩)) (hbc.trans hxk.symm))
      exact hit hc hy hp hbM hxb hi (unique_shared hk hbM hxb hbk)
    by_cases hzero : extra = 0
    · rw [hzero,add_zero]
      have hload := support_load h hc hy hiY P (erase_subset _ _) (fun b hb =>
        hh b (mem_of_mem_erase hb) (mem_erase.mp hb).1)
      have hPc : P.card + 1 = deg M x := card_erase_add_one (mem_filter.mpr ⟨hxM,hxX⟩)
      change P.card + 1 ≤ (support M c i).card at hload
      rwa [hPc] at hload
    · have hone : extra = 1 := by omega
      rw [hone]
      exact support_load h hc hy hiY (inc M x) (Subset.rfl) (fun b hb => by
        by_cases heq : b = X
        · exact heq ▸ hsatX hone i hi
        · exact hh b hb heq)
  have hB (i : Fin 12) (hi : i ∈ B) : deg M y + 1 ≤ (support M c i).card := by
    have hiX := (mem_union.mp (hcov.symm ▸ mem_univ i)).resolve_right (mem_sdiff.mp hi).2
    have hrev := neighbor_rev hy
    rw [← pair_comm y x] at hiX
    have hload := support_load h hc hrev hiX (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      obtain ⟨hbM,hyb⟩ := mem_filter.mp hb
      by_cases hbk : c b = k
      · have heq := used_inj hp y (mem_coe.mpr hb)
          (mem_coe.mpr (mem_filter.mpr ⟨hyM,hyY⟩)) (hbk.trans hyk.symm)
        exact heq ▸ hsatY i hi
      · exact hits_reverse hc hy hp hbM hyb hi (unique_shared
          (show used M c y ∩ used M c x = {k} by rwa [inter_comm]) hbM hyb hbk))
    rwa [pair_comm y x] at hload
  have hAs := sum_le_sum (s := A) (fun i hi => hA i hi)
  have hBs := sum_le_sum (s := B) (fun i hi => hB i hi)
  rw [sum_const,smul_eq_mul] at hAs hBs
  have hs := sum_support_card hp
  rw [← hall,sum_union hABK,sum_union hAB,show K = {k} from rfl,sum_singleton] at hs
  have hvol := add_sum_erase S (fun b => b.card) he
  rw [card_pair hxy] at hvol
  change 2 + ∑ b ∈ M, b.card = volume S at hvol
  change (∑ i ∈ A, (support M c i).card) + (∑ i ∈ B, (support M c i).card) +
    (support M c k).card = ∑ b ∈ M, b.card at hs
  change A.card * (deg M x + extra) + B.card * (deg M y + 1) + (support M c k).card + 2 ≤ _
  omega

set_option maxHeartbeats 1000000 in
private lemma deficit_impossible {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x)
    (hdeg : (deg S x = 8 ∧ deg S y = 7) ∨ (deg S x = 7 ∧ deg S y = 8))
    {c : Block → Fin 12} {k : Fin 12} {X Y : Block}
    (hp : IsProper (S.erase {x,y}) c)
    (hxM : X ∈ S.erase {x,y}) (hyM : Y ∈ S.erase {x,y})
    (hxX : x ∈ X) (hyY : y ∈ Y) (hxk : c X = k) (hyk : c Y = k)
    (hk : used (S.erase {x,y}) c x ∩ used (S.erase {x,y}) c y = {k})
    {i : Fin 12} (hi : i ∈ free (S.erase {x,y}) c x)
    (hmiss : ¬ Hits (S.erase {x,y}) c x X i) : False := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨hsat,hload⟩ := deficit_transfer h hc hy hp hxM hyM hxX hyY hxk hyk hk hi hmiss
  have hsum : deg S x + deg S y = 15 := by rcases hdeg with hdeg | hdeg <;> omega
  have hvol := shared_volume h hc hy hsum hp hxM hyM hxX hyY hxk hyk hk 0 (by decide)
    (by omega) hsat
  have he := (pair_mem_of_neighbor hy).2
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have hX := Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 0) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  change deg M x + X.card ≤ (support M c k).card at hload
  rcases hdeg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have h1 : (free M c x).card = 5 := by omega
    have h2 : (free M c y).card = 6 := by omega
    rw [h1,h2] at hvol
    omega
  · have h1 : (free M c x).card = 6 := by omega
    have h2 : (free M c y).card = 5 := by omega
    rw [h1,h2] at hvol
    omega

set_option maxHeartbeats 1100000 in
theorem no_eight_seven {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx : deg S x = 8) (hy7 : deg S y = 7) :
    False := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc e he
  obtain ⟨k,hk⟩ := one_shared hc hy (by omega : deg S x + deg S y = 15) hp
  have hkm : k ∈ used M c x ∩ used M c y := hk.symm ▸ mem_singleton_self k
  obtain ⟨hkx,hky⟩ := mem_inter.mp hkm
  obtain ⟨X,hX,hxk⟩ := mem_image.mp hkx
  obtain ⟨Y,hY,hyk⟩ := mem_image.mp hky
  obtain ⟨hxM,hxX⟩ := mem_filter.mp hX
  obtain ⟨hyM,hyY⟩ := mem_filter.mp hY
  have hsatX (i : Fin 12) (hi : i ∈ free M c x) : Hits M c x X i := by
    by_contra hf
    exact deficit_impossible h hc hy (Or.inl ⟨hx,hy7⟩) hp hxM hyM hxX hyY hxk hyk hk hi hf
  have hsatY (i : Fin 12) (hi : i ∈ free M c y) : Hits M c y Y i := by
    by_contra hf
    have hrev := neighbor_rev hy
    refine deficit_impossible h hc hrev (Or.inr ⟨hy7,hx⟩) (by rwa [pair_comm y x])
      (by rwa [pair_comm y x]) (by rwa [pair_comm y x]) hyY hxX hyk hxk ?_ (i := i) ?_ ?_
    · rw [pair_comm y x, inter_comm]
      exact hk
    · rwa [pair_comm y x]
    · rwa [pair_comm y x]
  have hvol := shared_volume h hc hy (by omega : deg S x + deg S y = 15)
    hp hxM hyM hxX hyY hxk hyk hk 1 (by decide) (fun _ => hsatX) hsatY
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self x {y})
  have hdy : deg M y + 1 = deg S y :=
    erase_degree he (mem_insert_of_mem (mem_singleton_self y))
  have ha : (free M c x).card + deg M x = 12 := free_size hp x
  have hb : (free M c y).card + deg M y = 12 := free_size hp y
  have h1 : (free M c x).card = 5 := by omega
  have h2 : (free M c y).card = 6 := by omega
  have h3 : 2 ≤ (support M c k).card := by
    have hs : X ⊆ support M c k := fun z hz => support_iff.mpr (hxk ▸ mem_used hxM hz)
    exact (Frame.size h X (CriticalCore.sub hc (mem_of_mem_erase hxM))).trans (card_le_card hs)
  have hcap := CriticalCore.volume_le hc
  change (free M c x).card * (deg M x + 1) +
    (free M c y).card * (deg M y + 1) + (support M c k).card + 2 ≤ _ at hvol
  rw [h1,h2] at hvol
  omega


/-- A color with minimum support meets each required block at exactly one point
away from the first endpoint. -/
private lemma no_double_hit {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    {i : Fin 12} (hi : i ∈ used (S.erase {x,y}) c y)
    (hh : ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i)
    (hcard : (support (S.erase {x,y}) c i).card = deg (S.erase {x,y}) x + 1)
    {b : Block} (hb : b ∈ inc (S.erase {x,y}) x)
    {z w : Fin 12} (hz : z ∈ b.erase x) (hw : w ∈ b.erase x)
    (hzi : i ∈ used (S.erase {x,y}) c z) (hwi : i ∈ used (S.erase {x,y}) c w) : z = w := by
  classical
  let M := S.erase ({x,y} : Block)
  let U := support M c i
  let I := inc M x
  by_contra hne
  have hpt (a : Block) (ha : a ∈ I) : ∃ v ∈ a.erase x, v ∈ U ∧ v ≠ w := by
    by_cases hab : a = b
    · exact ⟨z,hab.symm ▸ hz,support_iff.mpr hzi,hne⟩
    · obtain ⟨v,hv,hvi⟩ := hh a ha
      refine ⟨v,hv,support_iff.mpr hvi,fun hvw => ?_⟩
      have ha' := mem_filter.mp ha
      have hb' := mem_filter.mp hb
      exact hab (frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
        (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hv).1.symm
        ha'.2 (mem_of_mem_erase hv) hb'.2 (hvw.symm ▸ mem_of_mem_erase hw))
  choose f hf hf' using hpt
  let g : Block → Fin 12 := fun a => if ha : a ∈ I then f a ha else x
  have hg (a : Block) (ha : a ∈ I) : g a ∈ a.erase x ∧ g a ∈ U ∧ g a ≠ w := by
    simpa only [g,dif_pos ha] using And.intro (hf a ha) (hf' a ha)
  have hfi : Set.InjOn g (I : Set Block) := by
    intro a ha b hb hab
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hga := (hg a (mem_coe.mp ha)).1
    have hgb := (hg b (mem_coe.mp hb)).1
    exact frame_unique h (CriticalCore.sub hc (mem_of_mem_erase ha'.1))
      (CriticalCore.sub hc (mem_of_mem_erase hb'.1)) (mem_erase.mp hga).1.symm
      ha'.2 (mem_of_mem_erase hga) hb'.2 (hab.symm ▸ mem_of_mem_erase hgb)
  have hwy : w ≠ y := fun heq => endpoint_separate h hc hy (mem_filter.mp hb).1
    (mem_filter.mp hb).2 (heq ▸ mem_of_mem_erase hw)
  have hsub : I.image g ⊆ (U.erase y).erase w := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨hga,hgu,hgw⟩ := hg a ha
    have ha' := mem_filter.mp ha
    exact mem_erase.mpr ⟨hgw,mem_erase.mpr ⟨fun heq =>
      endpoint_separate h hc hy ha'.1 ha'.2 (heq ▸ mem_of_mem_erase hga),hgu⟩⟩
  have hle := card_le_card hsub
  rw [card_image_of_injOn hfi,card_erase_of_mem
    (mem_erase.mpr ⟨hwy,support_iff.mpr hwi⟩),card_erase_of_mem (support_iff.mpr hi)] at hle
  change deg M x ≤ U.card - 1 - 1 at hle
  change U.card = deg M x + 1 at hcard
  have hi0 : 0 < deg M x := card_pos.mpr ⟨b,hb⟩
  omega

private lemma pair_swap {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {X Y : Block} (_hX : X ∈ M) (_hY : Y ∈ M) (hXY : X ≠ Y)
    (hcolor : c X ≠ c Y)
    (hAX : ∀ b ∈ M, c b = c Y → (X ∩ b).Nonempty → b = Y)
    (hBY : ∀ b ∈ M, c b = c X → (Y ∩ b).Nonempty → b = X) :
    IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b) := by
  classical
  intro a ha b hb hab hint
  change (if a = X then c Y else if a = Y then c X else c a) ≠
    (if b = X then c Y else if b = Y then c X else c b)
  by_cases haX : a = X
  · subst a
    rw [if_pos rfl,if_neg hab.symm]
    by_cases hbY : b = Y
    · rwa [if_pos hbY, ne_comm]
    · rw [if_neg hbY]
      exact fun heq => hbY (hAX b hb heq.symm hint)
  · by_cases haY : a = Y
    · subst a
      rw [if_neg hXY.symm,if_pos rfl]
      by_cases hbX : b = X
      · rwa [if_pos hbX]
      · rw [if_neg hbX,if_neg hab.symm]
        exact fun heq => hbX (hBY b hb heq.symm hint)
    · rw [if_neg haX,if_neg haY]
      by_cases hbX : b = X
      · subst b
        rw [if_pos rfl]
        exact fun heq => haY (hAX a ha heq (inter_comm a X ▸ hint))
      · by_cases hbY : b = Y
        · subst b
          rw [if_neg hXY.symm,if_pos rfl]
          exact fun heq => haX (hBY a ha heq (inter_comm a Y ▸ hint))
        · rw [if_neg hbX,if_neg hbY]
          exact hp a ha b hb hab hint

private lemma support_swap {M : Space} {c : Block → Fin 12} {X Y : Block}
    (hX : X ∈ M) (hY : Y ∈ M) (hXY : X ≠ Y) (hcolor : c X ≠ c Y)
    (hp : IsProper M c)
    (hf : IsProper M (fun b => if b = X then c Y else if b = Y then c X else c b)) :
    (support M (fun b => if b = X then c Y else if b = Y then c X else c b) (c X)).card +
      X.card = (support M c (c X)).card + Y.card := by
  classical
  let T := (M.filter fun b => c b = c X).erase X
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hfib : M.filter (fun b => f b = c X) = insert Y T := by
    ext b
    by_cases hbX : b = X
    · subst b
      simp [f,T,hXY,hcolor.symm]
    · by_cases hbY : b = Y
      · subst b
        simp [f,hY,hXY.symm]
      · simp [f,T,hbX,hbY]
  have hcold : M.filter (fun b => c b = c X) = insert X T :=
    (insert_erase (mem_filter.mpr ⟨hX,rfl⟩ : X ∈ M.filter (fun b => c b = c X))).symm
  change (support M f (c X)).card + X.card = _
  rw [support_card hp, support_card (show IsProper M f from hf), hcold, hfib,
    sum_insert (show X ∉ T from notMem_erase _ _),
    sum_insert (show Y ∉ T from fun hn => hcolor ((mem_filter.mp (mem_of_mem_erase hn)).2.symm))]
  omega

private lemma tight_palettes {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let B := used M c x
    A ∪ B = univ ∧ Disjoint A B ∧ A.card = 5 ∧ B.card = 7 ∧
      A = free M c x ∧ B = free M c y := by
  let M := S.erase ({x,y} : Block)
  let A := used M c y
  let B := used M c x
  have hcov : A ∪ B = univ := by rw [union_comm]; exact used_cover hc hy hp
  have he := (pair_mem_of_neighbor hy).2
  have ha : A.card = 5 := by
    have hd := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
    change deg M y + 1 = _ at hd
    rw [show A.card = deg M y from card_used hp y]
    omega
  have hb : B.card = 7 := by
    have hd := erase_degree he (mem_insert_self x {y})
    change deg M x + 1 = _ at hd
    rw [show B.card = deg M x from card_used hp x]
    omega
  have hdis : Disjoint A B := by
    have h := card_union_add_card_inter A B
    rw [hcov, card_univ,Fintype.card_fin,ha,hb] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨hcov,hdis,ha,hb,?_,?_⟩
  · ext j
    change j ∈ A ↔ j ∈ univ \ B
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis h hj,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_right h⟩
  · ext j
    change j ∈ B ↔ j ∈ univ \ A
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h => fun hj => disjoint_left.mp hdis hj h,
      fun h => (mem_union.mp (hcov.symm ▸ mem_univ j)).resolve_left h⟩

private lemma tight_hits {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) {c : Block → Fin 12}
    (hp : IsProper (S.erase {x,y}) c)
    (ha : used (S.erase {x,y}) c y = free (S.erase {x,y}) c x)
    (hb : used (S.erase {x,y}) c x = free (S.erase {x,y}) c y) :
    (∀ i ∈ used (S.erase {x,y}) c y, ∀ b ∈ inc (S.erase {x,y}) x, Hits (S.erase {x,y}) c x b i) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, ∀ b ∈ inc (S.erase {x,y}) y, Hits (S.erase {x,y}) c y b i) := by
  constructor
  · intro i hi b h
    exact hit hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (ha ▸ hi) (hb ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)
  · intro i hi b h
    exact hits_reverse hc hy hp (mem_filter.mp h).1 (mem_filter.mp h).2
      (hb ▸ hi) (ha ▸ mem_used (mem_filter.mp h).1 (mem_filter.mp h).2)

private lemma tight_loads {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    (∀ i ∈ used (S.erase {x,y}) c y, 8 ≤ (support (S.erase {x,y}) c i).card) ∧
    (∀ i ∈ used (S.erase {x,y}) c x, 6 ≤ (support (S.erase {x,y}) c i).card) := by
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,_,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  constructor
  · intro i hi
    have hl := support_load h hc hy hi (inc M x) (Subset.rfl) (hha i hi)
    exact hdx ▸ hl
  · intro i hi
    have hrev := neighbor_rev hy
    have hi' : i ∈ used (S.erase {y,x}) c x := by rwa [pair_comm y x]
    have hl := support_load h hc hrev hi' (inc M y) (by rw [pair_comm y x]) (fun b hb => by
      rw [pair_comm y x]
      exact hhb i hi b hb)
    rw [pair_comm y x] at hl
    exact hdy ▸ hl

/- Two minimum-support colors that meet on their endpoint blocks can exchange
colors on those blocks. The new support bound requires a size difference of two. -/
set_option maxHeartbeats 850000 in
private lemma tight_meeting {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) {X Y : Block}
    (hx : X ∈ inc (S.erase {x,y}) x) (hy' : Y ∈ inc (S.erase {x,y}) y)
    (hint : (X ∩ Y).Nonempty)
    (hXmass : (support (S.erase {x,y}) c (c X)).card = 6)
    (hYmass : (support (S.erase {x,y}) c (c Y)).card = 8) :
    X.card + 2 ≤ Y.card := by
  classical
  let M := S.erase ({x,y} : Block)
  obtain ⟨_,hd,ha,hb,heqa,heqb⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hha,hhb⟩ := tight_hits hc hy hp heqa heqb
  have hdx : deg M x + 1 = 8 := by rw [← card_used hp x, hb]
  have hdy : deg M y + 1 = 6 := by rw [← card_used hp y, ha]
  obtain ⟨hXM,hxX⟩ := mem_filter.mp hx
  obtain ⟨hYM,hyY⟩ := mem_filter.mp hy'
  have hyX := endpoint_separate h hc hy hXM hxX
  have hxY : x ∉ Y := endpoint_separate h hc (neighbor_rev hy)
    (by rwa [pair_comm y x]) hyY
  have hXY : X ≠ Y := fun he => hxY (he ▸ hxX)
  have hcX := mem_used (c := c) hXM hxX
  have hcY := mem_used (c := c) hYM hyY
  have hdif : c X ≠ c Y := fun he => disjoint_left.mp hd hcY (he ▸ hcX)
  obtain ⟨z,hz⟩ := hint
  obtain ⟨hzX,hzY⟩ := mem_inter.mp hz
  have hAX (b : Block) (hb : b ∈ M) (hbc : c b = c Y) (hm : (X ∩ b).Nonempty) : b = Y := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwX,hwb⟩ := mem_inter.mp hw
    have hwx : w ≠ x := fun he =>
      free_spec (heqa ▸ hcY) hb (he ▸ hwb) hbc
    have hwz := no_double_hit h hc hy hcY (hha _ hcY) (by rw [hYmass]; exact hdx.symm)
      hx (mem_erase.mpr ⟨hwx,hwX⟩) (mem_erase.mpr ⟨fun he => hxY (he ▸ hzY),hzX⟩)
      (hbc ▸ mem_used hb hwb) (mem_used hYM hzY)
    by_contra hn
    exact hp b hb Y hYM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzY⟩⟩ hbc
  have hBY (b : Block) (hb : b ∈ M) (hbc : c b = c X) (hm : (Y ∩ b).Nonempty) : b = X := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hwY,hwb⟩ := mem_inter.mp hw
    have hwy : w ≠ y := fun he => free_spec (heqb ▸ hcX) hb (he ▸ hwb) hbc
    have hrev := neighbor_rev hy
    have hrevM : S.erase ({y,x} : Block) = M := by rw [pair_comm y x]
    have hwz := no_double_hit (c := c) (i := c X) h hc hrev
      (hrevM.symm ▸ hcX) (hrevM.symm ▸ hhb _ hcX)
      (by rw [hrevM,hXmass]; exact hdy.symm)
      (hrevM.symm ▸ hy') (mem_erase.mpr ⟨hwy,hwY⟩)
      (mem_erase.mpr ⟨fun he => hyX (he ▸ hzX),hzY⟩)
      (hrevM.symm ▸ (hbc ▸ mem_used hb hwb)) (hrevM.symm ▸ mem_used hXM hzX)
    by_contra hn
    exact hp b hb X hXM hn ⟨z,mem_inter.mpr ⟨hwz ▸ hwb,hzX⟩⟩ hbc
  let f : Block → Fin 12 := fun b => if b = X then c Y else if b = Y then c X else c b
  have hf : IsProper M f := pair_swap hp hXM hYM hXY hdif hAX hBY
  have hfY : f Y = c X := by simp [f,hXY.symm]
  have hfload := (tight_loads h hc hy hx8 hy6 hf).1 (c X) (hfY ▸ mem_used (c := f) hYM hyY)
  have hmass := support_swap hXM hYM hXY hdif hp hf
  change (support M f (c X)).card + X.card = (support M c (c X)).card + Y.card at hmass
  change 8 ≤ (support M f (c X)).card at hfload
  change (support M c (c X)).card = 6 at hXmass
  omega

set_option maxHeartbeats 900000 in
private lemma tight_excess {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6)
    {c : Block → Fin 12} (hp : IsProper (S.erase {x,y}) c) :
    let M := S.erase ({x,y} : Block)
    let A := used M c y
    let D := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c i).card
    84 + D.card ≤ volume S := by
  classical
  let e : Block := {x,y}
  let M := S.erase e
  let A := used M c y
  let B := used M c x
  let base : Fin 12 → ℕ := fun i => if i ∈ A then 8 else 6
  let D : Block := univ.filter fun i => base i < (support M c i).card
  obtain ⟨hcovers,hdis,ha,hb,_,_⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla,hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hbase : ∑ i : Fin 12, base i = 82 := by
    rw [← hcovers,sum_union hdis]
    have h1 : ∑ i ∈ A, base i = 8 * A.card := by
      calc
        _ = ∑ _i ∈ A, 8 := sum_congr rfl fun i hi => if_pos hi
        _ = _ := by simp [Nat.mul_comm]
    have h2 : ∑ i ∈ B, base i = 6 * B.card := by
      calc
        _ = ∑ _i ∈ B, 6 :=
          sum_congr rfl fun i hi => if_neg fun hj => disjoint_left.mp hdis hj hi
        _ = _ := by simp [Nat.mul_comm]
    rw [h1,h2,ha,hb]
  have hpoint (i : Fin 12) : base i + (if i ∈ D then 1 else 0) ≤ (support M c i).card := by
    have hl : base i ≤ (support M c i).card := by
      by_cases ha' : i ∈ A
      · simpa only [base,if_pos ha'] using hla i ha'
      · have hb' := (mem_union.mp (hcovers.symm ▸ mem_univ i)).resolve_left ha'
        simpa only [base,if_neg ha'] using hlb i hb'
    by_cases hd : i ∈ D
    · rw [if_pos hd]
      exact (mem_filter.mp hd).2
    · simpa only [if_neg hd,add_zero] using hl
  have hsum := sum_le_sum (s := (univ : Block)) (fun i _ => hpoint i)
  rw [sum_add_distrib,hbase,sum_boole,sum_support_card hp] at hsum
  simp only [filter_mem_eq_inter,univ_inter,Nat.cast_id] at hsum
  have hvol := add_sum_erase S (fun b => b.card) (pair_mem_of_neighbor hy).2
  rw [card_pair (pair_mem_of_neighbor hy).1.symm] at hvol
  change 2 + (∑ i ∈ M, i.card) = volume S at hvol
  change 82 + D.card ≤ (∑ i ∈ M, i.card) at hsum
  change 84 + D.card ≤ volume S
  omega


private lemma edge_degree_sum {L S : Space} (hc : CriticalCore L S)
    {x y : Fin 12} (hy : y ∈ neighbors S x) : 14 ≤ deg S x + deg S y := by
  let M := S.erase ({x,y} : Block)
  have he := (pair_mem_of_neighbor hy).2
  obtain ⟨c,hp⟩ := CriticalCore.erase_colorable hc _ he
  have hh := card_union_le (used M c x) (used M c y)
  rw [used_cover hc hy hp, card_univ, Fintype.card_fin, card_used hp, card_used hp] at hh
  change 12 ≤ deg M x + deg M y at hh
  have hdx : deg M x + 1 = deg S x := erase_degree he (mem_insert_self _ _)
  have hdy : deg M y + 1 = deg S y := erase_degree he (mem_insert_of_mem (mem_singleton_self _))
  omega

set_option maxHeartbeats 1200000 in
theorem no_eight_six_le84 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84)
    {x y : Fin 12} (hy : y ∈ neighbors S x) (hx8 : deg S x = 8) (hy6 : deg S y = 6) :
    False := by
  classical
  let e : Block := {x, y}
  let M := S.erase e
  have he := (pair_mem_of_neighbor hy).2
  have hxy := (pair_mem_of_neighbor hy).1.symm
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc e he
  have hv := tight_excess h hc hy hx8 hy6 hp
  let A := used M c y
  let B := used M c x
  let D : Block := univ.filter fun i => (if i ∈ A then 8 else 6) < (support M c i).card
  change 84 + D.card ≤ volume S at hv
  have hD0 : D.card = 0 := by omega
  have hSL : S = L := by
    have hLv : volume L ≤ 84 := E19HighPairs.volume_upper h Subset.rfl
    by_contra hne
    obtain ⟨b, hbL, hbS⟩ := not_subset.mp fun hsub =>
      hne (Subset.antisymm (CriticalCore.sub hc) hsub)
    have hvol : (∑ a ∈ insert b S, a.card) ≤ volume L :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hbL (CriticalCore.sub hc))
        fun _ _ _ => Nat.zero_le _
    rw [sum_insert hbS] at hvol
    have hb2 := Frame.size h b hbL
    change b.card + volume S ≤ volume L at hvol
    omega
  subst S
  obtain ⟨_, hdis, _, _, _, _⟩ := tight_palettes hc hy hx8 hy6 hp
  obtain ⟨hla, hlb⟩ := tight_loads h hc hy hx8 hy6 hp
  have hnotD (i : Fin 12) : i ∉ D := fun hi => by
    have := card_pos.mpr ⟨i, hi⟩
    omega
  have hAmass (i : Fin 12) (hi : i ∈ A) : (support M c i).card = 8 := by
    have hle : ¬ 8 < (support M c i).card := fun hlt =>
      hnotD i (mem_filter.mpr ⟨mem_univ _, by simpa only [if_pos hi] using hlt⟩)
    exact le_antisymm (Nat.le_of_not_gt hle) (hla i hi)
  have hBmass (i : Fin 12) (hi : i ∈ B) : (support M c i).card = 6 := by
    have hnotA : i ∉ A := fun ha => disjoint_left.mp hdis ha hi
    have hle : ¬ 6 < (support M c i).card := fun hlt =>
      hnotD i (mem_filter.mpr ⟨mem_univ _, by simpa only [if_neg hnotA] using hlt⟩)
    exact le_antisymm (Nat.le_of_not_gt hle) (hlb i hi)
  have hY4 (Y : Block) (hY : Y ∈ inc M y) : 4 ≤ Y.card := by
    obtain ⟨hYM, hyY⟩ := mem_filter.mp hY
    have hYL : Y ∈ L := mem_of_mem_erase hYM
    have hY2 : 2 ≤ Y.card := Frame.size h Y hYL
    have hpos : 0 < (Y.erase y).card := by rw [card_erase_of_mem hyY]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    obtain ⟨hwy, hwY⟩ := mem_erase.mp hw
    have hwx : w ≠ x := fun hwx' =>
      (mem_erase.mp hYM).1 (frame_unique h hYL he hxy (hwx' ▸ hwY) hyY
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨X, hXL, hxX, hwX⟩ := Frame.cover h x w hwx.symm
    have hXne : X ≠ e := fun hXe => hwy (mem_pair_other (by simpa only [e, hXe] using hwX) hwx)
    have hXinc : X ∈ inc M x := mem_filter.mpr ⟨mem_erase.mpr ⟨hXne, hXL⟩, hxX⟩
    have hcX : c X ∈ B := mem_used (mem_filter.mp hXinc).1 hxX
    have hcY : c Y ∈ A := mem_used hYM hyY
    have hmeet := tight_meeting h hc hy hx8 hy6 hp hXinc hY
      ⟨w, mem_inter.mpr ⟨hwX, hwY⟩⟩ (hBmass _ hcX) (hAmass _ hcY)
    have hX2 : 2 ≤ X.card := Frame.size h X hXL
    omega
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have h11 : ∑ b ∈ inc L y, (b.card - 1) = 11 := sum_inc_card_sub_one_eq_11 hL y
  have he_inc : e ∈ inc L y := mem_filter.mpr ⟨he, mem_insert_of_mem (mem_singleton_self _)⟩
  have hinc_eq : inc M y = (inc L y).erase e := by
    ext b
    simp only [M, inc, mem_filter, mem_erase]
    tauto
  have hsplit := add_sum_erase (inc L y) (fun b => b.card - 1) he_inc
  rw [card_pair hxy, ← hinc_eq] at hsplit
  have hcardM : (inc M y).card = 5 := by
    have hdy := erase_degree he (mem_insert_of_mem (mem_singleton_self y))
    change (inc M y).card + 1 = deg L y at hdy
    omega
  have hlb15 : 15 ≤ ∑ Y ∈ inc M y, (Y.card - 1) := by
    calc
      15 = ∑ _Y ∈ inc M y, 3 := by simp [hcardM]
      _ ≤ _ := sum_le_sum fun Y hY => by have := hY4 Y hY; omega
  omega

private lemma deg_eight_neighbors_in_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84) {x : Fin 12} (hx8 : deg S x = 8) :
    neighbors S x ⊆ (E19HighPairs.high S).erase x := by
  intro y hy
  refine mem_erase.mpr ⟨(pair_mem_of_neighbor hy).1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change 8 ≤ deg S y
  have hh := edge_degree_sum hc hy
  by_contra hn
  have hc' : deg S y = 6 ∨ deg S y = 7 := by omega
  exact hc'.elim (no_eight_six_le84 h hc hv84 hy hx8) (no_eight_seven h hc hy hx8)

private lemma mk_frame {L : Space} (h : E19H1H2H4.Setup L) : Frame L := by
  obtain ⟨b, hb⟩ := card_pos.mp (E19H1H2H4.Setup.five_lower h)
  exact E19HighPairs.Frame.mk (E19H1H2H4.Setup.size h) (E19H1H2H4.Setup.linear h)
    (E19H1H2H4.Setup.covers h) (E19H1H2H4.Setup.upper h)
    ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    (E19H1H2H4.Setup.lines_upper h) (E19H1H2H4.Setup.support h)

private lemma mk_core {L M S : Space} (hmin : E19HighPairs.MinCritical L M S)
    (hv84 : volume S ≤ 84) : CriticalCore L S :=
  ⟨hmin.1.trans hmin.2.1, hmin.2.2.1, hmin.2.2.2, by omega⟩

private lemma pentad_disjoint_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : volume S ≤ 84) (hU6 : (E19HighPairs.high S).card ≤ 6)
    {P : Block} (hPL : P ∈ L) (hP5 : P.card = 5) :
    Disjoint P (E19HighPairs.high S) := by
  rw [disjoint_left]
  intro x hxP hxU
  have hbud := E19HighPairs.pentad_budget h Subset.rfl hPL hP5 hxP
  have hPbig : P ∈ E19HighPairs.Big L := mem_filter.mpr ⟨hPL, by omega⟩
  have hl1 : 1 ≤ E19HighPairs.largeDegree L x := card_pos.mpr ⟨P, mem_filter.mpr ⟨hPbig, hxP⟩⟩
  have hS_le_L : deg S x ≤ deg L x := card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have hx8_ge : 8 ≤ deg S x := (mem_filter.mp hxU).2
  change deg L x + E19HighPairs.largeDegree L x ≤ 9 at hbud
  have hx8 : deg S x = 8 := by omega
  have hlL1 : E19HighPairs.largeDegree L x = 1 := by omega
  have hlS_le : E19HighPairs.largeDegree S x ≤ E19HighPairs.largeDegree L x :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ (CriticalCore.sub hc)))
  have hsplit := E19HighPairs.degree_split (fun a ha => Frame.size h a (CriticalCore.sub hc ha)) x
  change deg S x = E19HighPairs.pairDegree S x + E19HighPairs.largeDegree S x at hsplit
  have hsub := deg_eight_neighbors_in_high h hc hv84 hx8
  have hcard := card_le_card hsub
  rw [neighbors_card_eq_pairDegree, card_erase_of_mem hxU] at hcard
  omega


end E19PentadFiveHigh

namespace E19ThreeHigh

open Finset
open E19HighPairs (Frame)
open E19PentadFiveHigh

private abbrev Block := E19HighPairs.Block

private lemma deg_ge_nine_of_three_high {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : E19HighPairs.volume S ≤ 84) (h3 : (E19HighPairs.high S).card = 3)
    {v : Fin 12} (hv : v ∈ E19HighPairs.high S) : 9 ≤ deg S v := by
  have h8 : 8 ≤ deg S v := (mem_filter.mp hv).2
  by_contra hlt
  have hv8 : deg S v = 8 := by omega
  have hsub := deg_eight_neighbors_in_high h hc hv84 hv8
  have hcard := card_le_card hsub
  rw [neighbors_card_eq_pairDegree, card_erase_of_mem hv, h3] at hcard
  have hpl := E19HighPairs.pair_lower h (CriticalCore.sub hc) v
  change 2 * deg S v ≤ 11 + E19HighPairs.pairDegree S v at hpl
  omega

private lemma l3_card_le_13 {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hv84 : E19HighPairs.volume S ≤ 84) (h3 : (E19HighPairs.high S).card = 3)
    (hvc : ∀ e ∈ E19HighPairs.Small S, ∃ v ∈ E19HighPairs.high S, v ∈ e) :
    (L3 S).card ≤ 13 ∧
    ((L3 S).card = 13 →
      (L.filter fun b => b.card = 4).card = 0 ∧
      (L.filter fun b => b.card = 5).card = 1) := by
  have hs := CriticalCore.sub hc
  have hL : IsLinSpace L := IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)
  have h7 : ∀ v ∈ H8 S, 7 ≤ deg (E2 S) v := by
    intro v hv
    have h9 := deg_ge_nine_of_three_high h hc hv84 h3 hv
    have hpl := E19HighPairs.pair_lower h hs v
    change 2 * deg S v ≤ 11 + deg (E2 S) v at hpl
    omega
  have hvc' : ∀ e ∈ E2 S, ∃ v ∈ H8 S, v ∈ e := fun e he => hvc e he
  have hgp := (g2_card_lower_bounds (fun a ha b hb => Frame.linear h a (hs ha) b (hs hb)) hvc').2
  have hsum : 21 ≤ ∑ v ∈ H8 S, deg (E2 S) v := by
    calc
      21 = ∑ _v ∈ H8 S, 7 := by simp [show (H8 S).card = 3 from h3]
      _ ≤ _ := sum_le_sum h7
  have hH3 : (H8 S).card = 3 := h3
  rw [hH3] at hgp
  have hE2_S : 18 ≤ (E2 S).card := by omega
  have hE2_L : (E2 S).card ≤ (E2 L).card :=
    card_le_card (filter_subset_filter _ hs)
  obtain ⟨hcount, hpair, _⟩ := identities_12 hL (Frame.upper h)
  have hl3 := space_card_eq_E2_add_L3 (Frame.size h)
  have h5 : 1 ≤ (L.filter fun b => b.card = 5).card := by
    obtain ⟨b, hb, hb5⟩ := Frame.pentad h
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb5⟩⟩
  have hsub := card_le_card (filter_subset_filter (fun b : Block => 3 ≤ b.card) hs)
  change (L3 S).card ≤ (L3 L).card at hsub
  change (E2 L).card + _ + _ + _ = _ at hcount
  change (E2 L).card + 3 * _ + 6 * _ + 10 * _ = _ at hpair
  constructor
  · omega
  · intro h13
    omega

private lemma nat_le_one_add_choose_two (t : ℕ) : t ≤ 1 + t.choose 2 := by
  rcases t with _ | _ | _ | t
  · decide
  · decide
  · decide
  · simp only [Nat.choose_two_right, Nat.add_sub_cancel]
    have h1 : t + 3 ≤ (t + 3) * (t + 2) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.mul_le_mul_left _ (by omega)
    exact h1.trans (Nat.le_add_left _ _)

private lemma double_choose_two_ge_four {d₁ d₂ : ℕ} (h : 5 ≤ d₁ + d₂) :
    4 ≤ d₁.choose 2 + d₂.choose 2 := by
  rcases lt_or_ge d₁ 5 with h1 | h1
  · rcases lt_or_ge d₂ 5 with h2 | h2
    · interval_cases d₁ <;> interval_cases d₂ <;> first | omega | decide
    · have : 10 ≤ d₂.choose 2 := by
        calc 10 = (5 : ℕ).choose 2 := by decide
          _ ≤ d₂.choose 2 := Nat.choose_le_choose 2 h2
      omega
  · have : 10 ≤ d₁.choose 2 := by
      calc 10 = (5 : ℕ).choose 2 := by decide
        _ ≤ d₁.choose 2 := Nat.choose_le_choose 2 h1
    omega

set_option maxHeartbeats 2400000 in
private lemma extend_star_multi {L S : Space} (h : Frame L) (hs : S ⊆ L)
    (v : Fin 12) (hv10 : deg S v = 10 ∨ deg S v = 9)
    (Q : Block) (hvQ : v ∉ Q) (hQ2 : Q.card ≤ 2)
    (c : Block → Fin 12) (hc : IsProper (L3 S ∪ Q.biUnion (fun u => inc (E2 S) u)) c)
    (hc_fib : ∀ i : Fin 12, (E19HighPairs.fiber (L3 S) c i).card ≤ 2)
    (h_one_dbl : ((univ : Block).filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c i).card).card ≤ 1)
    (h_no_dbl_if2 : deg (L3 S) v = 2 → Q.card = 2 →
      ∀ i : Fin 12, i ∉ (inc (L3 S) v).image c →
        (E19HighPairs.fiber (L3 S) c i).card ≤ 1) :
    ∃ c' : Block → Fin 12,
      IsProper ((L3 S ∪ Q.biUnion (fun u => inc (E2 S) u)) ∪ inc (E2 S) v) c' ∧
      ∀ b ∈ L3 S ∪ Q.biUnion (fun u => inc (E2 S) u), c' b = c b := by
  classical
  let P : Space := Q.biUnion (fun u => inc (E2 S) u)
  let M : Space := L3 S ∪ P
  let N : Block := univ.filter fun w => w ≠ v ∧ ({v, w} : Block) ∈ E2 S ∧
    ({v, w} : Block) ∉ P
  let k := (inc P v).card
  have h2S : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (hs hb)
  have hlinS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => Frame.linear h a (hs ha) b (hs hb) hne
  have hPsub : P ⊆ E2 S := by
    intro b hb
    obtain ⟨u, _, hbu⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hbu).1
  have hdis : Disjoint (L3 S) P := by
    rw [disjoint_left]
    intro b hbL hbP
    have h3 := (mem_filter.mp hbL).2
    have h2 := (mem_filter.mp (hPsub hbP)).2
    omega
  have hincP_card (w : Fin 12) (hw : w ∉ Q) : (inc P w).card ≤ Q.card := by
    have heq : inc P w = Q.biUnion (fun u => inc (inc (E2 S) u) w) := by
      ext b
      simp only [inc, P, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨u, huQ, hbu⟩, hwb⟩
        exact ⟨u, huQ, hbu, hwb⟩
      · rintro ⟨u, huQ, hbu, hwb⟩
        exact ⟨⟨u, huQ, hbu⟩, hwb⟩
    rw [heq]
    calc
      (Q.biUnion (fun u => inc (inc (E2 S) u) w)).card ≤
          ∑ u ∈ Q, (inc (inc (E2 S) u) w).card := card_biUnion_le
      _ ≤ ∑ _u ∈ Q, 1 := sum_le_sum fun u hu => by
          have hwu : w ≠ u := fun h => hw (h ▸ hu)
          exact inc_star1_card_le_one hwu
      _ = Q.card := by simp
  have hk : k ≤ Q.card := hincP_card v hvQ
  have hincP : inc P v ⊆ inc (E2 S) v := filter_subset_filter _ hPsub
  have hn : N.card + k = deg (E2 S) v := by
    have hcard : N.card = ((inc (E2 S) v) \ inc P v).card := by
      refine card_bij (fun w _ => ({v, w} : Block)) ?_ ?_ ?_
      · intro w hw
        have hw' := (mem_filter.mp hw).2
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'.2.1, mem_insert_self _ _⟩,
          fun hh => hw'.2.2 (mem_filter.mp hh).1⟩
      · intro w hw x _ he
        exact E19HighPairs.pair_endpoint (mem_filter.mp hw).2.1 he
      · intro b hb
        obtain ⟨w, hw, rfl⟩ := E19HighPairs.pair_of_inc (mem_sdiff.mp hb).1
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, hw, (mem_filter.mp (mem_sdiff.mp hb).1).1,
          fun hh => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hh, mem_insert_self _ _⟩)⟩, rfl⟩
    rw [hcard, card_sdiff_of_subset hincP]
    have hle := card_le_card hincP
    change k ≤ deg (E2 S) v at hle
    change deg (E2 S) v - k + k = deg (E2 S) v
    omega
  have hrepr : ∀ b ∈ inc (E2 S) v, b ∉ M → ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b := by
    intro b hb hnot
    obtain ⟨w, hw, rfl⟩ := E19HighPairs.pair_of_inc hb
    exact ⟨⟨w, mem_filter.mpr ⟨mem_univ w, hw, (mem_filter.mp hb).1,
      fun hh => hnot (mem_union_right _ hh)⟩⟩, rfl⟩
  have hnot (w : {w // w ∈ N}) : ({v, w.1} : Block) ∉ M := by
    intro hb
    have hw := (mem_filter.mp w.2).2
    rcases mem_union.mp hb with hh | hh
    · have := (mem_filter.mp hh).2
      have := card_pair hw.1.symm
      omega
    · exact hw.2.2 hh
  have hN_not_Q (w : Fin 12) (hw : w ∈ N) : w ∉ Q := by
    intro hwQ
    have hmem : ({v, w} : Block) ∈ E2 S := (mem_filter.mp hw).2.2.1
    have hmemP : ({v, w} : Block) ∈ P :=
      mem_biUnion.mpr ⟨w, hwQ, mem_filter.mpr ⟨hmem, mem_insert_of_mem (mem_singleton_self w)⟩⟩
    exact (mem_filter.mp hw).2.2.2 hmemP
  let C : Finset (Fin 12) := univ \ (inc M v).image c
  have hcCard : C.card + deg (L3 S) v + k = 12 := by
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro b hb d hd he
      have hb' := mem_filter.mp (mem_coe.mp hb)
      have hd' := mem_filter.mp (mem_coe.mp hd)
      by_contra hh
      exact hc b hb'.1 d hd'.1 hh ⟨v, mem_inter.mpr ⟨hb'.2, hd'.2⟩⟩ he
    dsimp only [C]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn hinj, ← deg, E19HighPairs.inc_union_card hdis]
    have hle := card_le_univ ((inc M v).image c)
    rw [Fintype.card_fin, card_image_of_injOn hinj, ← deg, E19HighPairs.inc_union_card hdis] at hle
    omega
  have hv_split := deg_eq_E2_add_L3 h2S v
  have hv_bud := deg_E2_add_two_L3_le_11 h2S hlinS v
  have hv_l2_9 : deg (E2 S) v ≤ 9 := by
    have hL9 := E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L
      (Frame.size h) (Frame.linear h) (Frame.cover h) (Frame.full h) v
    have hsub : inc (E2 S) v ⊆ L.filter (fun b => b.card = 2 ∧ v ∈ b) := by
      intro b hb
      obtain ⟨hbE, hvb⟩ := mem_filter.mp hb
      obtain ⟨hbS, hb2⟩ := mem_filter.mp hbE
      exact mem_filter.mpr ⟨hs hbS, hb2, hvb⟩
    exact (card_le_card hsub).trans hL9
  have hsmall (w : Fin 12) (hw : w ∈ N) :
      deg M w ≤ if Q.card ≤ 1 then 5 else 6 := by
    have hw' := (mem_filter.mp hw).2
    have he : ({v, w} : Block) ∈ inc (E2 S) w :=
      mem_filter.mpr ⟨hw'.2.1, mem_insert_of_mem (mem_singleton_self w)⟩
    have hnotP : ({v, w} : Block) ∉ inc P w := fun hh => hw'.2.2 (mem_filter.mp hh).1
    have hsubP : insert ({v, w} : Block) (inc P w) ⊆ inc (E2 S) w := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact he
      · exact mem_filter.mpr ⟨hPsub (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
    have hcard_le := card_le_card hsubP
    rw [card_insert_of_notMem hnotP] at hcard_le
    have hbud := deg_E2_add_two_L3_le_11 h2S hlinS w
    have hPw := hincP_card w (hN_not_Q w hw)
    rw [E19HighPairs.inc_union_card hdis]
    change (inc P w).card + 1 ≤ deg (E2 S) w at hcard_le
    split_ifs <;> omega
  let avail : {w // w ∈ N} → Finset (Fin 12) := fun w =>
    C \ (inc M w.1).image c
  have hhall : ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_cases hT : T = ∅
    · simp [hT]
    let A : Block := T.image Subtype.val
    let B : Finset (Fin 12) := C \ T.biUnion avail
    have hA : A.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hAsub : A ⊆ N := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      exact w.2
    have hAN := card_le_card hAsub
    have hApos : 0 < A.card := hA.symm ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
    have hBC : B.card = C.card - (T.biUnion avail).card := by
      apply card_sdiff_of_subset
      intro i hi
      obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
      exact (mem_sdiff.mp hw).1
    have hhit : ∀ i ∈ B, ∀ w ∈ A, i ∈ (inc M w).image c := by
      intro i hi w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      obtain ⟨hiC, hiNot⟩ := mem_sdiff.mp hi
      by_contra hh
      exact hiNot (mem_biUnion.mpr ⟨x, hx, mem_sdiff.mpr ⟨hiC, hh⟩⟩)
    have hB_le : B.card ≤ if Q.card ≤ 1 then 5 else 6 := by
      obtain ⟨w, hw⟩ := card_pos.mp hApos
      exact (card_le_card (fun i hi => hhit i hi w hw)).trans
        (card_image_le.trans (hsmall w (hAsub hw)))
    suffices hHall : A.card + B.card ≤ C.card by omega
    by_contra hlt
    have hC_lt : C.card < A.card + B.card := by omega
    have hP_fib_card (i : Fin 12) : (E19HighPairs.fiber P c i).card ≤ Q.card := by
      have hsub : E19HighPairs.fiber P c i ⊆
          Q.biUnion (fun u => (inc (E2 S) u).filter (fun e => c e = i)) := by
        intro e he
        obtain ⟨heP, hci⟩ := mem_filter.mp he
        obtain ⟨u, huQ, heu⟩ := mem_biUnion.mp heP
        exact mem_biUnion.mpr ⟨u, huQ, mem_filter.mpr ⟨heu, hci⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc
        ∑ u ∈ Q, ((inc (E2 S) u).filter (fun e => c e = i)).card ≤ ∑ _u ∈ Q, 1 := by
          refine sum_le_sum fun u huQ => card_le_one.mpr fun a ha b hb => ?_
          obtain ⟨haU, hai⟩ := mem_filter.mp ha
          obtain ⟨hbU, hbi⟩ := mem_filter.mp hb
          by_contra hab
          have haP : a ∈ P := mem_biUnion.mpr ⟨u, huQ, haU⟩
          have hbP : b ∈ P := mem_biUnion.mpr ⟨u, huQ, hbU⟩
          exact hc a (mem_union_right _ haP) b (mem_union_right _ hbP) hab
            ⟨u, mem_inter.mpr ⟨(mem_filter.mp haU).2, (mem_filter.mp hbU).2⟩⟩
            (hai.trans hbi.symm)
        _ = Q.card := by simp
    have hP_hit_le (i : Fin 12) :
        ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card ≤ Q.card := by
      calc
        ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card ≤
            ∑ e ∈ E19HighPairs.fiber P c i, (e ∩ A).card := card_biUnion_le
        _ ≤ ∑ _e ∈ E19HighPairs.fiber P c i, 1 := by
          refine sum_le_sum fun e he => ?_
          obtain ⟨u, huQ, heu⟩ := mem_biUnion.mp (mem_filter.mp he).1
          have huA : u ∉ A := fun hu => hN_not_Q u (hAsub hu) huQ
          have hsub : e ∩ A ⊆ e.erase u := by
            intro x hx
            exact mem_erase.mpr ⟨fun hx' => huA (hx' ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
          have he2 : e.card = 2 := (mem_filter.mp (hPsub (mem_filter.mp he).1)).2
          have := card_le_card hsub
          rw [card_erase_of_mem (mem_filter.mp heu).2, he2] at this
          exact this
        _ = (E19HighPairs.fiber P c i).card := by simp
        _ ≤ Q.card := hP_fib_card i
    have h_cover (i : Fin 12) (hi : i ∈ B) :
        A ⊆ (E19HighPairs.fiber (L3 S) c i).biUnion (fun b => b ∩ A) ∪
            (E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A) := by
      intro w hw
      obtain ⟨b, hb, hcb⟩ := mem_image.mp (hhit i hi w hw)
      obtain ⟨hbM, hwb⟩ := mem_filter.mp hb
      rcases mem_union.mp hbM with hbL | hbP
      · exact mem_union_left _ (mem_biUnion.mpr
          ⟨b, mem_filter.mpr ⟨hbL, hcb⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨b, mem_filter.mpr ⟨hbP, hcb⟩, mem_inter.mpr ⟨hwb, hw⟩⟩)
    have h_per_col (i : Fin 12) (hi : i ∈ B) :
        A.card ≤ (∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card) +
          ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card := by
      have h1 := (card_le_card (h_cover i hi)).trans (card_union_le _ _)
      have h2 : ((E19HighPairs.fiber (L3 S) c i).biUnion (fun b => b ∩ A)).card ≤
          ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card := card_biUnion_le
      omega
    have h_per_col_simple (i : Fin 12) (hi : i ∈ B) :
        A.card - Q.card ≤ ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card := by
      have := h_per_col i hi
      have := hP_hit_le i
      omega
    have h_sum_P_hit :
        ∑ i ∈ B, ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card ≤
          A.card * Q.card := by
      have h1 (i : Fin 12) :
          ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card ≤
            (A.filter (fun w => i ∈ (inc P w).image c)).card := by
        refine card_le_card fun w hw => ?_
        obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hw
        obtain ⟨heP, hci⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_inter.mp hwe).2,
          mem_image.mpr ⟨e, mem_filter.mpr ⟨heP, (mem_inter.mp hwe).1⟩, hci⟩⟩
      calc
        ∑ i ∈ B, ((E19HighPairs.fiber P c i).biUnion (fun e => e ∩ A)).card ≤
            ∑ i ∈ B, (A.filter (fun w => i ∈ (inc P w).image c)).card :=
          sum_le_sum fun i _ => h1 i
        _ = ∑ i ∈ B, ∑ w ∈ A, (if i ∈ (inc P w).image c then 1 else 0) := by
          refine sum_congr rfl fun i _ => ?_
          rw [card_filter]
        _ = ∑ w ∈ A, ∑ i ∈ B, (if i ∈ (inc P w).image c then 1 else 0) := sum_comm
        _ ≤ ∑ w ∈ A, ((inc P w).image c).card := by
          refine sum_le_sum fun w _ => ?_
          rw [← card_filter]
          exact card_le_card (fun i hi => (mem_filter.mp hi).2)
        _ ≤ ∑ w ∈ A, (inc P w).card := sum_le_sum fun _ _ => card_image_le
        _ ≤ ∑ _w ∈ A, Q.card := sum_le_sum fun w hw => hincP_card w (hN_not_Q w (hAsub hw))
        _ = A.card * Q.card := by simp
    let F_B : Space := B.biUnion (fun i => E19HighPairs.fiber (L3 S) c i)
    have hFB_disj : Set.PairwiseDisjoint (B : Set (Fin 12)) (fun i => E19HighPairs.fiber (L3 S) c i) := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro b hbi hbj
      exact hij ((mem_filter.mp hbi).2.symm.trans (mem_filter.mp hbj).2)
    have hFB_sub_L : F_B ⊆ L := by
      intro b hb
      obtain ⟨_, _, hbi⟩ := mem_biUnion.mp hb
      exact hs (mem_filter.mp (mem_filter.mp hbi).1).1
    have h_sum_L3 : A.card * B.card ≤ (∑ b ∈ F_B, (b ∩ A).card) + A.card * Q.card := by
      have h1 : A.card * B.card = ∑ _i ∈ B, A.card := by simp [Nat.mul_comm]
      have h2 := sum_le_sum (s := B) (fun i hi => h_per_col i hi)
      rw [sum_add_distrib] at h2
      have h3 : ∑ i ∈ B, ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card =
          ∑ b ∈ F_B, (b ∩ A).card := by
        dsimp only [F_B]
        rw [sum_biUnion hFB_disj]
      omega
    have hI : ∑ b ∈ F_B, (b ∩ A).card.choose 2 ≤ A.card.choose 2 :=
      E19HighPairs.high_incidence h hFB_sub_L A
    let D_B : Finset (Fin 12) := B.filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c i).card
    have hD_le1 : D_B.card ≤ 1 := by
      have hsub : D_B ⊆ univ.filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c i).card :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      exact (card_le_card hsub).trans h_one_dbl
    have hD_zero : deg (L3 S) v = 2 → Q.card = 2 → D_B.card = 0 := by
      intro hdl hq2
      rw [card_eq_zero]
      ext i
      simp only [notMem_empty, iff_false]
      intro hi
      obtain ⟨hiB, hi2⟩ := mem_filter.mp hi
      have hiC : i ∈ C := (mem_sdiff.mp hiB).1
      have hi_not : i ∉ (inc (L3 S) v).image c := by
        intro him
        obtain ⟨b, hb, rfl⟩ := mem_image.mp him
        have hbM : b ∈ inc M v := mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
        exact (mem_sdiff.mp hiC).2 (mem_image_of_mem _ hbM)
      have hle1 := h_no_dbl_if2 hdl hq2 i hi_not
      omega
    have hFB_card : F_B.card ≤ B.card + D_B.card := by
      dsimp only [F_B]
      rw [card_biUnion hFB_disj]
      have hstep : ∑ i ∈ B, (E19HighPairs.fiber (L3 S) c i).card ≤
          ∑ i ∈ B, (1 + if i ∈ D_B then 1 else 0) := by
        refine sum_le_sum fun i hi => ?_
        have hfib2 := hc_fib i
        by_cases h2 : i ∈ D_B
        · rw [if_pos h2]; omega
        · rw [if_neg h2]
          have hlt2 : ¬ 2 ≤ (E19HighPairs.fiber (L3 S) c i).card :=
            fun hm => h2 (mem_filter.mpr ⟨hi, hm⟩)
          omega
      have hsum_d : ∑ i ∈ B, (1 + if i ∈ D_B then 1 else 0) = B.card + D_B.card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole]
        have hfeq : B.filter (fun i => i ∈ D_B) = D_B := by
          ext i; simp only [D_B, mem_filter]; tauto
        rw [hfeq, Nat.cast_id]
      exact hstep.trans_eq hsum_d
    have h_upper_L3 : ∑ b ∈ F_B, (b ∩ A).card ≤ B.card + D_B.card + A.card.choose 2 := by
      calc
        ∑ b ∈ F_B, (b ∩ A).card ≤ ∑ b ∈ F_B, (1 + (b ∩ A).card.choose 2) :=
          sum_le_sum fun b _ => nat_le_one_add_choose_two _
        _ = F_B.card + ∑ b ∈ F_B, (b ∩ A).card.choose 2 := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        _ ≤ B.card + D_B.card + A.card.choose 2 := by omega
    have h_ineq1 : A.card * B.card ≤ B.card + D_B.card + A.card.choose 2 + A.card * Q.card := by
      omega
    have h_ineq2 : 3 ≤ A.card - Q.card →
        (B.card - D_B.card) * (A.card - Q.card).choose 2 +
          (if A.card - Q.card = 5 then 4 * D_B.card else 0) ≤ A.card.choose 2 := by
      intro h3
      have h_single (i : Fin 12) (hi : i ∈ B \ D_B) :
          (A.card - Q.card).choose 2 ≤ ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card.choose 2 := by
        obtain ⟨hiB, hiD⟩ := mem_sdiff.mp hi
        have hle1 : (E19HighPairs.fiber (L3 S) c i).card ≤ 1 := by
          by_contra hgt
          exact hiD (mem_filter.mpr ⟨hiB, by omega⟩)
        have hpos : 0 < (E19HighPairs.fiber (L3 S) c i).card := by
          by_contra h0
          have he : E19HighPairs.fiber (L3 S) c i = ∅ := card_eq_zero.mp (by omega)
          have := h_per_col_simple i hiB
          rw [he, sum_empty] at this
          omega
        obtain ⟨b, hb⟩ := card_eq_one.mp (by omega : (E19HighPairs.fiber (L3 S) c i).card = 1)
        have hba := h_per_col_simple i hiB
        rw [hb, sum_singleton] at hba ⊢
        exact Nat.choose_le_choose 2 hba
      have h_dbl (i : Fin 12) (hi : i ∈ D_B) (h5 : A.card - Q.card = 5) :
          4 ≤ ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card.choose 2 := by
        have hiB := (mem_filter.mp hi).1
        have hi2 := (mem_filter.mp hi).2
        have hcard2 : (E19HighPairs.fiber (L3 S) c i).card = 2 := by
          have := hc_fib i; omega
        obtain ⟨b₁, b₂, hbne, hbeq⟩ := card_eq_two.mp hcard2
        have hba := h_per_col_simple i hiB
        rw [hbeq, sum_pair hbne] at hba ⊢
        exact double_choose_two_ge_four (by omega)
      have hB_split : B = (B \ D_B) ∪ D_B := by
        ext i; simp only [D_B, mem_union, mem_sdiff, mem_filter]; tauto
      have hI_fib : ∑ i ∈ B, ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card.choose 2 ≤
          A.card.choose 2 := by
        dsimp only [F_B] at hI
        rwa [sum_biUnion hFB_disj] at hI
      have h1 : (B.card - D_B.card) * (A.card - Q.card).choose 2 ≤
          ∑ i ∈ B \ D_B, ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card.choose 2 := by
        have hsd : (B \ D_B).card = B.card - D_B.card := card_sdiff_of_subset (filter_subset _ _)
        calc
          (B.card - D_B.card) * (A.card - Q.card).choose 2 =
              ∑ _i ∈ B \ D_B, (A.card - Q.card).choose 2 := by simp [hsd, Nat.mul_comm]
          _ ≤ _ := sum_le_sum h_single
      have h2 : (if A.card - Q.card = 5 then 4 * D_B.card else 0) ≤
          ∑ i ∈ D_B, ∑ b ∈ E19HighPairs.fiber (L3 S) c i, (b ∩ A).card.choose 2 := by
        split_ifs with h5
        · calc
            4 * D_B.card = ∑ _i ∈ D_B, 4 := by simp [Nat.mul_comm]
            _ ≤ _ := sum_le_sum fun i hi => h_dbl i hi h5
        · exact Nat.zero_le _
      rw [hB_split, sum_union disjoint_sdiff_self_left] at hI_fib
      omega
    have h_eval1 : A.card * B.card ≤ B.card + D_B.card + A.card * (A.card - 1) / 2 + A.card * Q.card := by
      rwa [Nat.choose_two_right] at h_ineq1
    have h_eval2 : 3 ≤ A.card - Q.card →
        (B.card - D_B.card) * ((A.card - Q.card) * (A.card - Q.card - 1) / 2) +
          (if A.card - Q.card = 5 then 4 * D_B.card else 0) ≤ A.card * (A.card - 1) / 2 := by
      intro h3
      have h := h_ineq2 h3
      rwa [Nat.choose_two_right, Nat.choose_two_right] at h
    have hdl2 : deg (L3 S) v ≤ 2 := by omega
    have hA9 : A.card ≤ 9 := by omega
    have hB6 : B.card ≤ 6 := by split_ifs at hB_le <;> omega
    have hB3 : 3 ≤ B.card := by omega
    have hD1 : D_B.card ≤ 1 := hD_le1
    interval_cases hq : Q.card
    · have hB5 : B.card ≤ 5 := by simpa [hq] using hB_le
      interval_cases hb : B.card <;> interval_cases ha : A.card <;> try omega
      all_goals (
        have h2 := h_eval2 (by omega)
        interval_cases hd : D_B.card <;> omega)
    · have hB5 : B.card ≤ 5 := by simpa [hq] using hB_le
      interval_cases hb : B.card <;> interval_cases ha : A.card <;> try omega
      all_goals (
        have h2 := h_eval2 (by omega)
        interval_cases hd : D_B.card <;> omega)
    · interval_cases hb : B.card <;> interval_cases ha : A.card <;> try omega
      all_goals (
        by_cases hdl : deg (L3 S) v = 2
        · have hd0 := hD_zero hdl rfl
          have h2 := h_eval2 (by omega)
          norm_num [hd0] at h2
          try omega
        · have h2 := h_eval2 (by omega)
          interval_cases hd : D_B.card <;> norm_num at h2 <;> try omega)
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hhall
  let c' : Block → Fin 12 := fun b =>
    if b ∈ M then c b else
    if he : ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b then f he.choose else 0
  have hc'M : ∀ b ∈ M, c' b = c b := by
    intro b hb
    simp [c', hb]
  have hc'edge (w : {w // w ∈ N}) : c' ({v, w.1} : Block) = f w := by
    have he : ∃ z : {w // w ∈ N}, ({v, z.1} : Block) = {v, w.1} := ⟨w, rfl⟩
    have heq : he.choose = w := Subtype.ext
      (E19HighPairs.pair_endpoint (mem_filter.mp he.choose.2).2.1 he.choose_spec)
    dsimp only [c']
    rw [if_neg (hnot w), dif_pos he, heq]
  have hc_cross (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
      (hint : (a ∩ ({v, w.1} : Block)).Nonempty) : c a ≠ f w := by
    obtain ⟨x, hx⟩ := hint
    rw [mem_inter, mem_insert, mem_singleton] at hx
    have hw := mem_sdiff.mp (hf w)
    intro heq
    rcases hx.2 with rfl | rfl
    · exact (mem_sdiff.mp hw.1).2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
    · exact hw.2 (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hx.1⟩, heq⟩)
  refine ⟨c', ?_, hc'M⟩
  intro a ha b hb hab hint
  by_cases haM : a ∈ M <;> by_cases hbM : b ∈ M
  · rw [hc'M a haM, hc'M b hbM]
    exact hc a haM b hbM hab hint
  · obtain ⟨w, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'M a haM, hc'edge w]
    exact hc_cross a haM w hint
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    rw [hc'edge w, hc'M b hbM]
    exact (hc_cross b hbM w (by rwa [inter_comm])).symm
  · obtain ⟨w, rfl⟩ := hrepr a ((mem_union.mp ha).resolve_left haM) haM
    obtain ⟨z, rfl⟩ := hrepr b ((mem_union.mp hb).resolve_left hbM) hbM
    rw [hc'edge w, hc'edge z]
    exact fun hh => hab (congrArg (fun x : {w // w ∈ N} => ({v, x.1} : Block)) (hfinj hh))

set_option maxHeartbeats 1200000 in
theorem close_three {L M S : Space} (h : E19H1H2H4.Setup L)
    (hmin : E19HighPairs.MinCritical L M S) (hv84 : E19HighPairs.volume S ≤ 84)
    (hvc : ∀ e ∈ E19HighPairs.Small S, ∃ v ∈ E19HighPairs.high S, v ∈ e)
    (h3 : (E19HighPairs.high S).card = 3) : False := by
  classical
  have hF := mk_frame h
  have hc := mk_core hmin hv84
  have hs := CriticalCore.sub hc
  have h2S : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size hF b (hs hb)
  have hlinS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => Frame.linear hF a (hs ha) b (hs hb) hne
  obtain ⟨h13, h_when_13⟩ := l3_card_le_13 hF hc hv84 h3 hvc
  have h_deg (v : Fin 12) (hv : v ∈ E19HighPairs.high S) : deg S v = 10 ∨ deg S v = 9 := by
    have h9 := deg_ge_nine_of_three_high hF hc hv84 h3 hv
    have h10 := E19HighPairs.degree_upper hF hs v
    change deg S v ≤ 10 at h10
    omega
  have h_init : ∃ (u₃ : Fin 12) (hu₃ : u₃ ∈ E19HighPairs.high S) (c₀ : Block → Fin 12),
      IsProper (L3 S) c₀ ∧
      (∀ i : Fin 12, (E19HighPairs.fiber (L3 S) c₀ i).card ≤ 2) ∧
      ((univ : Block).filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card).card ≤ 1 ∧
      (deg (L3 S) u₃ = 2 → ∀ i : Fin 12, i ∉ (inc (L3 S) u₃).image c₀ →
        (E19HighPairs.fiber (L3 S) c₀ i).card ≤ 1) := by
    by_cases h12 : (L3 S).card ≤ 12
    · obtain ⟨u₃, hu₃⟩ := card_pos.mp (by omega : 0 < (E19HighPairs.high S).card)
      let e₃ : {b : Block // b ∈ L3 S} ≃ Fin (L3 S).card :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
      let c₀ : Block → Fin 12 := fun b =>
        if hb : b ∈ L3 S then ⟨(e₃ ⟨b, hb⟩).1, by have := (e₃ ⟨b, hb⟩).2; omega⟩ else 0
      have hinj : ∀ {a b : Block}, a ∈ L3 S → b ∈ L3 S → c₀ a = c₀ b → a = b := by
        intro a b ha hb heq
        dsimp only [c₀] at heq
        rw [dif_pos ha, dif_pos hb] at heq
        have hval : (e₃ ⟨a, ha⟩).1 = (e₃ ⟨b, hb⟩).1 := congrArg (fun x : Fin 12 => x.val) heq
        exact congrArg Subtype.val (e₃.injective (Fin.ext hval))
      have hfib1 : ∀ i : Fin 12, (E19HighPairs.fiber (L3 S) c₀ i).card ≤ 1 := by
        intro i
        refine card_le_one.mpr fun a ha b hb => ?_
        exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      refine ⟨u₃, hu₃, c₀, fun a ha b hb hne _ heq => hne (hinj ha hb heq),
        fun i => (hfib1 i).trans (by decide), ?_, fun _ i _ => hfib1 i⟩
      have hempty : (univ.filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i hi
        have := hfib1 i
        have := (mem_filter.mp hi).2
        omega
      rw [hempty, card_empty]
      exact Nat.zero_le 1
    · have hEq13 : (L3 S).card = 13 := by omega
      obtain ⟨hn4, hn5⟩ := h_when_13 hEq13
      by_cases hex : ∃ u ∈ E19HighPairs.high S, deg (L3 S) u ≤ 1
      · obtain ⟨u₃, hu₃, hdu⟩ := hex
        obtain ⟨c₀, hc₀, hc₀_fib, hc₀_pos⟩ := E19HighPairs.pairing (L3 S) (by omega)
          (fun _ hb => (mem_filter.mp hb).2)
          (fun a ha b hb => hlinS a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
        have hdbl : ((univ : Block).filter fun i =>
            2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card).card ≤ 1 := by
          have hsur := E19HighPairs.pair_surplus hc₀_pos
            (univ.filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card)
            (fun i hi => (mem_filter.mp hi).2)
          omega
        exact ⟨u₃, hu₃, c₀, hc₀, hc₀_fib, hdbl, fun h2 => by omega⟩
      · obtain ⟨u₃, hu₃⟩ := card_pos.mp (by omega : 0 < (E19HighPairs.high S).card)
        have hdu_ge : 2 ≤ deg (L3 S) u₃ := by
          by_contra hlt
          exact hex ⟨u₃, hu₃, by omega⟩
        have hpos_inc : 0 < (inc (L3 S) u₃).card := by
          change 0 < deg (L3 S) u₃; omega
        obtain ⟨T₁, hT₁⟩ := card_pos.mp hpos_inc
        obtain ⟨hT₁L3, hu₃T₁⟩ := mem_filter.mp hT₁
        have hT₁S : T₁ ∈ S := (mem_filter.mp hT₁L3).1
        have hT₁L : T₁ ∈ L := hs hT₁S
        have hT₁3 : 3 ≤ T₁.card := (mem_filter.mp hT₁L3).2
        have hT₁5 : T₁.card ≤ 5 := Frame.upper hF T₁ hT₁L
        have hT₁_ne4 : T₁.card ≠ 4 := by
          intro h4
          have : 0 < (L.filter fun b => b.card = 4).card :=
            card_pos.mpr ⟨T₁, mem_filter.mpr ⟨hT₁L, h4⟩⟩
          omega
        have hT₁_ne5 : T₁.card ≠ 5 := by
          intro h5
          have hdisj := pentad_disjoint_high hF hc hv84 (by omega) hT₁L h5
          exact disjoint_left.mp hdisj hu₃T₁ hu₃
        have hT₁_card : T₁.card = 3 := by omega
        have hT₁_disj : ∃ T₂ ∈ (L3 S).erase T₁, Disjoint T₁ T₂ := by
          by_contra! hmeet
          have hsum_ge : 12 ≤ ∑ T₂ ∈ (L3 S).erase T₁, (T₁ ∩ T₂).card := by
            calc
              12 = ((L3 S).erase T₁).card := by rw [← card_erase_add_one hT₁L3] at hEq13; omega
              _ = ∑ _T₂ ∈ (L3 S).erase T₁, 1 := by simp
              _ ≤ _ := sum_le_sum fun T₂ hT₂ => card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hmeet T₂ hT₂))
          have hsum_eq : ∑ T₂ ∈ (L3 S).erase T₁, (T₁ ∩ T₂).card =
              ∑ x ∈ T₁, (deg (L3 S) x - 1) := by
            calc
              _ = ∑ T₂ ∈ (L3 S).erase T₁, ∑ x ∈ T₁, (if x ∈ T₂ then 1 else 0) := by
                refine sum_congr rfl fun T₂ _ => ?_
                rw [← card_filter]
                rfl
              _ = ∑ x ∈ T₁, ∑ T₂ ∈ (L3 S).erase T₁, (if x ∈ T₂ then 1 else 0) := sum_comm
              _ = ∑ x ∈ T₁, (((L3 S).erase T₁).filter fun T₂ => x ∈ T₂).card := by
                refine sum_congr rfl fun x _ => ?_; rw [card_filter]
              _ = ∑ x ∈ T₁, (deg (L3 S) x - 1) := by
                refine sum_congr rfl fun x hx => ?_
                have hfeq : ((L3 S).erase T₁).filter (fun T₂ => x ∈ T₂) = (inc (L3 S) x).erase T₁ := by
                  ext b; simp only [inc, mem_filter, mem_erase]; tauto
                rw [hfeq]
                have hmx : T₁ ∈ inc (L3 S) x := mem_filter.mpr ⟨hT₁L3, hx⟩
                have hc1 := card_erase_add_one hmx
                change ((inc (L3 S) x).erase T₁).card + 1 = deg (L3 S) x at hc1
                omega
          have h_all_5 : ∀ x ∈ T₁, deg (L3 S) x ≤ 5 := by
            intro x _
            have hb := deg_E2_add_two_L3_le_11 h2S hlinS x
            omega
          have h_u3_2 : deg (L3 S) u₃ ≤ 2 := by
            have h9 := deg_ge_nine_of_three_high hF hc hv84 h3 hu₃
            have hpl := E19HighPairs.pair_lower hF hs u₃
            have hb := deg_E2_add_two_L3_le_11 h2S hlinS u₃
            change 2 * deg S u₃ ≤ 11 + deg (E2 S) u₃ at hpl
            omega
          have hsum_le : ∑ x ∈ T₁, (deg (L3 S) x - 1) ≤ 9 := by
            have hs1 := add_sum_erase T₁ (fun x => deg (L3 S) x - 1) hu₃T₁
            have hc2 : (T₁.erase u₃).card = 2 := by
              have := card_erase_add_one hu₃T₁; omega
            have hrest : ∑ x ∈ T₁.erase u₃, (deg (L3 S) x - 1) ≤ 8 := by
              calc
                _ ≤ ∑ _x ∈ T₁.erase u₃, 4 := sum_le_sum fun x hx => by
                  have := h_all_5 x (mem_of_mem_erase hx); omega
                _ = 8 := by simp [hc2]
            omega
          omega
        obtain ⟨T₂, hT₂er, hT₁₂_disj⟩ := hT₁_disj
        obtain ⟨hT₂_ne, hT₂L3⟩ := mem_erase.mp hT₂er
        let R : Space := ((L3 S).erase T₁).erase T₂
        have hR11 : R.card = 11 := by
          have h1 := card_erase_add_one hT₁L3
          have h2 := card_erase_add_one hT₂er
          change R.card + 1 = ((L3 S).erase T₁).card at h2
          omega
        let eR : {b : Block // b ∈ R} ≃ Fin 11 :=
          Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hR11])
        let c₀ : Block → Fin 12 := fun b =>
          if b = T₁ ∨ b = T₂ then 0
          else if hb : b ∈ R then (eR ⟨b, hb⟩).succ else 0
        have hc₀_T₁ : c₀ T₁ = 0 := by simp [c₀]
        have hc₀_T₂ : c₀ T₂ = 0 := by simp [c₀]
        have hc₀_R (b : Block) (hb : b ∈ R) : c₀ b = (eR ⟨b, hb⟩).succ := by
          have hn1 : b ≠ T₁ := (mem_erase.mp (mem_of_mem_erase hb)).1
          have hn2 : b ≠ T₂ := (mem_erase.mp hb).1
          simp [c₀, hn1, hn2, hb]
        have hc₀_R_ne0 (b : Block) (hb : b ∈ R) : c₀ b ≠ 0 := by
          rw [hc₀_R b hb]
          exact Fin.succ_ne_zero _
        have hc₀_prop : IsProper (L3 S) c₀ := by
          intro a ha b hb hab hint heq
          by_cases haR : a ∈ R
          · by_cases hbR : b ∈ R
            · rw [hc₀_R a haR, hc₀_R b hbR] at heq
              exact hab (congrArg Subtype.val (eR.injective (Fin.succ_injective _ heq)))
            · have hb0 : b = T₁ ∨ b = T₂ := by
                by_contra hn
                push Not at hn
                exact hbR (mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hb⟩⟩)
              have hc₀b : c₀ b = 0 := by rcases hb0 with rfl | rfl <;> simp [c₀]
              exact hc₀_R_ne0 a haR (heq.trans hc₀b)
          · have ha0 : a = T₁ ∨ a = T₂ := by
              by_contra hn
              push Not at hn
              exact haR (mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, ha⟩⟩)
            have hc₀a : c₀ a = 0 := by rcases ha0 with rfl | rfl <;> simp [c₀]
            by_cases hbR : b ∈ R
            · exact hc₀_R_ne0 b hbR (heq.symm.trans hc₀a)
            · have hb0 : b = T₁ ∨ b = T₂ := by
                by_contra hn
                push Not at hn
                exact hbR (mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hb⟩⟩)
              obtain ⟨x, hx⟩ := hint
              rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
              · exact (hab rfl).elim
              · exact disjoint_left.mp hT₁₂_disj (mem_inter.mp hx).1 (mem_inter.mp hx).2
              · exact disjoint_left.mp hT₁₂_disj.symm (mem_inter.mp hx).1 (mem_inter.mp hx).2
              · exact (hab rfl).elim
        have hfib_0 : E19HighPairs.fiber (L3 S) c₀ 0 = {T₁, T₂} := by
          ext b
          simp only [E19HighPairs.fiber, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hbL3, hcb⟩
            by_contra hn
            push Not at hn
            have hbR : b ∈ R := mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hbL3⟩⟩
            exact hc₀_R_ne0 b hbR hcb
          · rintro (rfl | rfl)
            · exact ⟨hT₁L3, hc₀_T₁⟩
            · exact ⟨hT₂L3, hc₀_T₂⟩
        have hfib_ne0 (i : Fin 12) (hi : i ≠ 0) :
            (E19HighPairs.fiber (L3 S) c₀ i).card ≤ 1 := by
          refine card_le_one.mpr fun a ha b hb => ?_
          obtain ⟨haL3, hca⟩ := mem_filter.mp ha
          obtain ⟨hbL3, hcb⟩ := mem_filter.mp hb
          have haR : a ∈ R := by
            refine mem_erase.mpr ⟨fun h => hi (hca ▸ h ▸ hc₀_T₂),
              mem_erase.mpr ⟨fun h => hi (hca ▸ h ▸ hc₀_T₁), haL3⟩⟩
          have hbR : b ∈ R := by
            refine mem_erase.mpr ⟨fun h => hi (hcb ▸ h ▸ hc₀_T₂),
              mem_erase.mpr ⟨fun h => hi (hcb ▸ h ▸ hc₀_T₁), hbL3⟩⟩
          rw [hc₀_R a haR] at hca
          rw [hc₀_R b hbR] at hcb
          exact congrArg Subtype.val (eR.injective (Fin.succ_injective _ (hca.trans hcb.symm)))
        have hfib_all (i : Fin 12) : (E19HighPairs.fiber (L3 S) c₀ i).card ≤ 2 := by
          by_cases hi : i = 0
          · rw [hi, hfib_0]; exact (card_pair hT₂_ne.symm).le
          · exact (hfib_ne0 i hi).trans (by decide)
        have hdbl : ((univ : Block).filter fun i =>
            2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card).card ≤ 1 := by
          have hsub : (univ.filter fun i => 2 ≤ (E19HighPairs.fiber (L3 S) c₀ i).card) ⊆ {0} := by
            intro i hi
            rw [mem_singleton]
            by_contra hi0
            have := hfib_ne0 i hi0
            have := (mem_filter.mp hi).2
            omega
          exact (card_le_card hsub).trans (by simp)
        have him0 : (0 : Fin 12) ∈ (inc (L3 S) u₃).image c₀ :=
          mem_image.mpr ⟨T₁, hT₁, hc₀_T₁⟩
        refine ⟨u₃, hu₃, c₀, hc₀_prop, hfib_all, hdbl, fun _ i hi => ?_⟩
        have hi0 : i ≠ 0 := fun h => hi (h ▸ him0)
        exact hfib_ne0 i hi0
  obtain ⟨u₃, hu₃, c₀, hc₀, hc₀_fib, hc₀_dbl, hc₀_no_dbl⟩ := h_init
  have her_card : ((E19HighPairs.high S).erase u₃).card = 2 := by
    have := card_erase_add_one hu₃
    omega
  obtain ⟨u₁, u₂, hu₁₂, h_er⟩ := card_eq_two.mp her_card
  have hu₁ : u₁ ∈ E19HighPairs.high S := mem_of_mem_erase (h_er.symm ▸ mem_insert_self u₁ {u₂})
  have hu₂ : u₂ ∈ E19HighPairs.high S :=
    mem_of_mem_erase (h_er.symm ▸ mem_insert_of_mem (mem_singleton_self u₂))
  have hu₁₃ : u₁ ≠ u₃ := (mem_erase.mp (h_er.symm ▸ mem_insert_self u₁ {u₂})).1
  have hu₂₃ : u₂ ≠ u₃ :=
    (mem_erase.mp (h_er.symm ▸ mem_insert_of_mem (mem_singleton_self u₂))).1
  have hU_eq : E19HighPairs.high S = {u₁, u₂, u₃} := by
    have := insert_erase hu₃
    rw [h_er] at this
    ext x
    rw [← this]
    simp only [mem_insert, mem_singleton]
    tauto
  have hP0 : (∅ : Block).biUnion (fun u => inc (E2 S) u) = ∅ := by simp
  have hc₀' : IsProper (L3 S ∪ (∅ : Block).biUnion (fun u => inc (E2 S) u)) c₀ := by
    simpa [hP0] using hc₀
  obtain ⟨c₁, hc₁, heq₁⟩ := extend_star_multi hF hs u₁ (h_deg u₁ hu₁) ∅ (notMem_empty u₁)
    (by decide) c₀ hc₀' hc₀_fib hc₀_dbl (fun _ h => by simp at h)
  have hfib₁ : ∀ i : Fin 12, E19HighPairs.fiber (L3 S) c₁ i = E19HighPairs.fiber (L3 S) c₀ i := by
    intro i; ext b
    by_cases hb : b ∈ L3 S
    · simp [E19HighPairs.fiber, hb, heq₁ b (mem_union_left _ hb)]
    · simp [E19HighPairs.fiber, hb]
  have hc₁' : IsProper (L3 S ∪ ({u₁} : Block).biUnion (fun u => inc (E2 S) u)) c₁ := by
    simpa [hP0] using hc₁
  have hu₂_not : u₂ ∉ ({u₁} : Block) := by simp [hu₁₂.symm]
  obtain ⟨c₂, hc₂, heq₂⟩ := extend_star_multi hF hs u₂ (h_deg u₂ hu₂) {u₁} hu₂_not (by simp)
    c₁ hc₁' (fun i => by rw [hfib₁]; exact hc₀_fib i)
    (by simp_rw [hfib₁]; exact hc₀_dbl) (fun _ h => by simp at h)
  have hfib₂ : ∀ i : Fin 12, E19HighPairs.fiber (L3 S) c₂ i = E19HighPairs.fiber (L3 S) c₀ i := by
    intro i; ext b
    by_cases hb : b ∈ L3 S
    · simp [E19HighPairs.fiber, hb, heq₂ b (mem_union_left _ hb), heq₁ b (mem_union_left _ hb)]
    · simp [E19HighPairs.fiber, hb]
  have him₂ : (inc (L3 S) u₃).image c₂ = (inc (L3 S) u₃).image c₀ := by
    ext i
    simp only [mem_image]
    constructor <;> rintro ⟨b, hb, rfl⟩ <;> refine ⟨b, hb, ?_⟩
    · have hbL : b ∈ L3 S := (mem_filter.mp hb).1
      rw [heq₂ b (mem_union_left _ hbL), heq₁ b (mem_union_left _ hbL)]
    · have hbL : b ∈ L3 S := (mem_filter.mp hb).1
      rw [heq₂ b (mem_union_left _ hbL), heq₁ b (mem_union_left _ hbL)]
  have hc₂' : IsProper (L3 S ∪ ({u₁, u₂} : Block).biUnion (fun u => inc (E2 S) u)) c₂ := by
    have hun : ({u₁, u₂} : Block).biUnion (fun u => inc (E2 S) u) =
        ({u₁} : Block).biUnion (fun u => inc (E2 S) u) ∪ inc (E2 S) u₂ := by
      ext b; simp
    rw [hun, ← union_assoc]
    exact hc₂
  have hu₃_not : u₃ ∉ ({u₁, u₂} : Block) := by simp [hu₁₃.symm, hu₂₃.symm]
  obtain ⟨c₃, hc₃, _⟩ := extend_star_multi hF hs u₃ (h_deg u₃ hu₃) {u₁, u₂} hu₃_not
    (card_pair hu₁₂).le c₂ hc₂'
    (fun i => by rw [hfib₂]; exact hc₀_fib i)
    (by simp_rw [hfib₂]; exact hc₀_dbl)
    (fun h2 _ i hi => by
      rw [hfib₂]
      exact hc₀_no_dbl h2 i (by rwa [← him₂]))
  have hcov_S : S = (L3 S ∪ ({u₁, u₂} : Block).biUnion (fun u => inc (E2 S) u)) ∪ inc (E2 S) u₃ := by
    ext b
    constructor
    · intro hb
      by_cases hb3 : 3 ≤ b.card
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb, hb3⟩))
      · have hb2 : b.card = 2 := by have := h2S b hb; omega
        have he : b ∈ E2 S := mem_filter.mpr ⟨hb, hb2⟩
        obtain ⟨w, hw, hwb⟩ := hvc b he
        rw [hU_eq, mem_insert, mem_insert, mem_singleton] at hw
        rcases hw with hw1 | hw2 | hw3
        · rw [hw1] at hwb
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨u₁, mem_insert_self _ _, mem_filter.mpr ⟨he, hwb⟩⟩))
        · rw [hw2] at hwb
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨u₂, mem_insert_of_mem (mem_singleton_self _), mem_filter.mpr ⟨he, hwb⟩⟩))
        · rw [hw3] at hwb
          exact mem_union_right _ (mem_filter.mpr ⟨he, hwb⟩)
    · intro hb
      rcases mem_union.mp hb with hb | hb
      · rcases mem_union.mp hb with hb | hb
        · exact (mem_filter.mp hb).1
        · obtain ⟨u, _, hu⟩ := mem_biUnion.mp hb
          exact (mem_filter.mp (mem_filter.mp hu).1).1
      · exact (mem_filter.mp (mem_filter.mp hb).1).1
  exact CriticalCore.uncolorable hc ⟨c₃, hcov_S.symm ▸ hc₃⟩

end E19ThreeHigh

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro L M S h _ _ _ hmin hv84 hvc h3
  exact E19ThreeHigh.close_three h hmin hv84 hvc h3
