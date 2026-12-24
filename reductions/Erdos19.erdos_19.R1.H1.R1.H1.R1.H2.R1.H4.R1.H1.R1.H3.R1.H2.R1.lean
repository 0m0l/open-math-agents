import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-!
A two-point block in a color-critical core restricts the colors on the other
two-point blocks at its endpoints. This gives an obstruction at common
neighbors, including when the deleted block has more than twelve neighbors.
-/

open private Block Space Frame CriticalCore E2 L3 highPoints neighbors
  deg inc volume Colorable IsProper
  Frame.size Frame.linear Frame.cover Frame.size_le
  CriticalCore.sub CriticalCore.uncolorable CriticalCore.erase_colorable CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.vertex_cover
  g2_nbr_card_eq_deg counts
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private kempe_color_hits_partner_12
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

namespace E19H4CommonKempe

open Finset
open scoped Classical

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

private lemma spoke {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {x y w : Fin 12} (hxy : x ≠ y)
    (he : ({x, y} : Block) ∉ M) (hn : ¬ Colorable (insert ({x, y} : Block) M))
    (hs : ({x, w} : Block) ∈ M)
    (hsfree : c {x, w} ∈ free M c y) :
    free M c x ⊆ used M c w := by
  intro i hi
  obtain ⟨_, X, hXM, hcX, hxX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
    kempe_color_hits_partner_12 hxy he hn hp (fun _ => free_spec hi) (fun _ => free_spec hsfree)
  have hX : X = ({x, w} : Block) :=
    used_inj hp x (mem_coe.mpr (mem_filter.mpr ⟨hXM, hxX⟩))
      (mem_coe.mpr (mem_filter.mpr ⟨hs, mem_insert_self x {w}⟩)) hcX
  rw [hX] at hzX
  obtain ⟨hzx, hz⟩ := mem_erase.mp hzX
  have hzw : z = w := by
    rcases mem_insert.mp hz with h | h
    · exact (hzx h).elim
    · exact mem_singleton.mp h
  rw [← hcZ]
  exact mem_used hZM (hzw ▸ hzZ)

private lemma pair_mem_of_neighbor {S : Space} {v w : Fin 12} (hw : w ∈ neighbors S v) :
    w ≠ v ∧ ({v, w} : Block) ∈ S :=
  ⟨(mem_filter.mp hw).2.1, (mem_filter.mp (mem_filter.mp hw).2.2).1⟩

private lemma spoke_mem {S : Space} {u v w : Fin 12}
    (hw : w ∈ neighbors S u) (hwv : w ≠ v) :
    ({u, w} : Block) ∈ S.erase ({u, v} : Block) := by
  refine mem_erase.mpr ⟨?_, (pair_mem_of_neighbor hw).2⟩
  intro heq
  have hm : w ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
  rcases mem_insert.mp hm with hu | hv
  · exact (pair_mem_of_neighbor hw).1 hu
  · exact hwv (mem_singleton.mp hv)

private lemma exceptions_card {M : Space} {c : Block → Fin 12} (hp : IsProper M c)
    {x y : Fin 12} {W : Block}
    (hW : ∀ w ∈ W, w ≠ x ∧ ({x, w} : Block) ∈ M) :
    (W.filter fun w => c {x, w} ∈ used M c y).card ≤
      (used M c x ∩ used M c y).card := by
  let F := W.filter fun w => c {x, w} ∈ used M c y
  refine card_le_card_of_injOn (fun w => c {x, w}) ?_ ?_
  · intro w hw
    obtain ⟨hwW, hwc⟩ := mem_filter.mp (show w ∈ F from hw)
    exact mem_inter.mpr ⟨mem_used (hW w hwW).2 (mem_insert_self x {w}), hwc⟩
  · intro w hw z hz hc
    have hwW : w ∈ W := (mem_filter.mp (show w ∈ F from hw)).1
    have hzW : z ∈ W := (mem_filter.mp (show z ∈ F from hz)).1
    have heq : ({x, w} : Block) = {x, z} :=
      used_inj hp x (mem_coe.mpr (mem_filter.mpr ⟨(hW w hwW).2, mem_insert_self x {w}⟩))
        (mem_coe.mpr (mem_filter.mpr ⟨(hW z hzW).2, mem_insert_self x {z}⟩)) hc
    have hm : w ∈ ({x, z} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
    rcases mem_insert.mp hm with h | h
    · exact ((hW w hwW).1 h).elim
    · exact mem_singleton.mp h

/-- Two common-neighbor spokes force both missing palettes unless one uses a color at both endpoints. -/
theorem common_bound {L S : Space} (hc : CriticalCore L S)
    {u v : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S) :
    ((neighbors S u ∩ neighbors S v).filter fun w => deg S w < 26 - (deg S u + deg S v)).card ≤
      2 * (deg S u + deg S v - 14) := by
  let M := S.erase ({u, v} : Block)
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc _ he
  change IsProper M c at hp
  let U := used M c u
  let V := used M c v
  let A := free M c u
  let B := free M c v
  have hne : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hn : ¬ Colorable (insert ({u, v} : Block) M) := by
    rw [show insert ({u, v} : Block) M = S from insert_erase he]
    exact CriticalCore.uncolorable hc
  have hn' : ¬ Colorable (insert ({v, u} : Block) M) := by rwa [pair_comm v u]
  have hne' : ({v, u} : Block) ∉ M := by rwa [pair_comm v u]
  have hdis : Disjoint A B := by
    rw [disjoint_left]
    intro i hi hj
    exact (kempe_color_hits_partner_12 huv hne hn hp (fun _ => free_spec hi) (fun _ => free_spec hj)).1 rfl
  have huvAll : U ∪ V = univ := by
    ext i
    simp only [mem_union, mem_univ, iff_true]
    by_contra hn
    push Not at hn
    exact (disjoint_left.mp hdis)
      (mem_sdiff.mpr ⟨mem_univ i, hn.1⟩) (mem_sdiff.mpr ⟨mem_univ i, hn.2⟩)
  have hsize (x : Fin 12) (hx : x ∈ ({u, v} : Block)) :
      (used M c x).card + 1 = deg S x := by
    have heq : inc M x = (inc S x).erase ({u, v} : Block) := by
      ext b
      simp only [M, inc, mem_erase, mem_filter]
      tauto
    rw [card_used hp, deg, heq]
    exact card_erase_add_one (mem_filter.mpr ⟨he, hx⟩)
  have hsU : U.card + 1 = deg S u := hsize u (mem_insert_self u {v})
  have hsV : V.card + 1 = deg S v := hsize v (mem_insert_of_mem (mem_singleton_self v))
  have hU12 : U.card ≤ 12 := (card_le_univ U).trans_eq (Fintype.card_fin 12)
  have hV12 : V.card ≤ 12 := (card_le_univ V).trans_eq (Fintype.card_fin 12)
  have hInt : (U ∩ V).card = deg S u + deg S v - 14 := by
    have h := card_union_add_card_inter U V
    rw [huvAll, card_univ, Fintype.card_fin] at h
    omega
  have hAB : (A ∪ B).card = 26 - (deg S u + deg S v) := by
    rw [card_union_of_disjoint hdis, show A = univ \ U from rfl,
      show B = univ \ V from rfl, card_sdiff_of_subset (subset_univ U),
      card_sdiff_of_subset (subset_univ V), card_univ, Fintype.card_fin]
    omega
  let W := (neighbors S u ∩ neighbors S v).filter fun w =>
    deg S w < 26 - (deg S u + deg S v)
  have hWu (w : Fin 12) (hw : w ∈ W) : w ≠ u ∧ ({u, w} : Block) ∈ M := by
    obtain ⟨hwu, hwv⟩ := mem_inter.mp (mem_filter.mp hw).1
    exact ⟨(pair_mem_of_neighbor hwu).1, spoke_mem hwu (pair_mem_of_neighbor hwv).1⟩
  have hWv (w : Fin 12) (hw : w ∈ W) : w ≠ v ∧ ({v, w} : Block) ∈ M := by
    obtain ⟨hwu, hwv⟩ := mem_inter.mp (mem_filter.mp hw).1
    have hv' : ({v, w} : Block) ∈ S.erase ({v, u} : Block) :=
      spoke_mem hwv (pair_mem_of_neighbor hwu).1
    rw [pair_comm v u] at hv'
    exact ⟨(pair_mem_of_neighbor hwv).1, hv'⟩
  let X := W.filter fun w => c {u, w} ∈ V
  let Y := W.filter fun w => c {v, w} ∈ U
  have hXY : W ⊆ X ∪ Y := by
    intro w hw
    by_contra hnXY
    simp only [X, Y, mem_union, mem_filter, hw, true_and, not_or] at hnXY
    have ha := spoke hp huv hne hn (hWu w hw).2 (mem_sdiff.mpr ⟨mem_univ _, hnXY.1⟩)
    have hb := spoke hp huv.symm hne' hn' (hWv w hw).2 (mem_sdiff.mpr ⟨mem_univ _, hnXY.2⟩)
    have hlow := (mem_filter.mp hw).2
    have hcard := card_le_card (union_subset ha hb)
    rw [hAB, card_used hp] at hcard
    have hmono : deg M w ≤ deg S w :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  have hX : X.card ≤ (U ∩ V).card := exceptions_card hp hWu
  have hY : Y.card ≤ (U ∩ V).card := by
    rw [inter_comm]
    exact exceptions_card hp hWv
  change W.card ≤ _
  have h1 := card_le_card hXY
  have h2 := card_union_le X Y
  omega

/-- For tight edges every common neighbor would have to see all twelve colors. -/
theorem tight_triangle {L S : Space} (hc : CriticalCore L S)
    {u v w : Fin 12} (huv : u ≠ v) (he : ({u, v} : Block) ∈ S)
    (hw : w ∈ neighbors S u ∩ neighbors S v) :
    deg S u + deg S v ≠ 14 := by
  intro heq
  have h := common_bound hc huv he
  rw [heq] at h
  have hw' : w ∈ (neighbors S u ∩ neighbors S v).filter
      (fun w => deg S w < 26 - 14) :=
    mem_filter.mpr ⟨hw, by have := CriticalCore.degree_le hc w; omega⟩
  have := card_pos.mpr ⟨w, hw'⟩
  omega

end E19H4CommonKempe

namespace E19H4CommonKempe

open Finset
open scoped Classical

private def starRest (S : Space) (v : Fin 12) : Space :=
  S \ inc (E2 S) v

/-- A coloring off a star can fail to extend only if some neighbors see the same missing colors. -/
private def StarObstruction (S : Space) (v : Fin 12) : Prop :=
  ∀ c : Block → Fin 12, IsProper (starRest S v) c →
    ∃ W ⊆ neighbors S v, W.Nonempty ∧ ∃ B : Block,
      12 < W.card + B.card + deg (starRest S v) v ∧
      3 ≤ B.card ∧
      (∀ i ∈ B, i ∈ free (starRest S v) c v) ∧
      (∀ w ∈ W, B ⊆ used (starRest S v) c w)

theorem star_obstruction {L S : Space} (hc : CriticalCore L S)
    (v : Fin 12) : StarObstruction S v := by
  intro c hp
  let M := starRest S v
  let N := neighbors S v
  let C := free M c v
  let avail (w : {w // w ∈ N}) := C \ used M c w.1
  have hM : M ⊆ S := sdiff_subset
  have repr {b : Block} (hb : b ∈ S) (hnb : b ∉ M) :
      ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b := by
    have hi : b ∈ inc (E2 S) v := by
      by_contra hn
      exact hnb (mem_sdiff.mpr ⟨hb, hn⟩)
    obtain ⟨hE, hv⟩ := mem_filter.mp hi
    obtain ⟨a, w, hne, rfl⟩ := card_eq_two.mp (mem_filter.mp hE).2
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨⟨w, mem_filter.mpr ⟨mem_univ _, hne.symm, hE⟩⟩, rfl⟩
    · have he := mem_singleton.mp hv
      subst w
      rw [pair_comm a v] at hE
      exact ⟨⟨a, mem_filter.mpr ⟨mem_univ _, hne, hE⟩⟩, pair_comm v a⟩
  have hnotM (w : {w // w ∈ N}) : ({v, w.1} : Block) ∉ M := by
    intro h
    exact (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_filter.mp w.2).2.2, mem_insert_self _ _⟩)
  have endpoint {w z : {w // w ∈ N}} (h : ({v, w.1} : Block) = {v, z.1}) : w = z := by
    apply Subtype.ext
    have hm : w.1 ∈ ({v, z.1} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hm with he | he
    · exact ((pair_mem_of_neighbor w.2).1 he).elim
    · exact mem_singleton.mp he
  have hfail : ¬ ∀ T : Finset {w // w ∈ N}, T.card ≤ (T.biUnion avail).card := by
    intro hall
    obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective avail).mp hall
    let c' : Block → Fin 12 := fun b =>
      if h : ∃ w : {w // w ∈ N}, ({v, w.1} : Block) = b then f h.choose else c b
    have old (b : Block) (hb : b ∈ M) : c' b = c b := by
      apply dif_neg
      rintro ⟨w, rfl⟩
      exact hnotM w hb
    have fresh (w : {w // w ∈ N}) : c' {v, w.1} = f w := by
      have h : ∃ z : {w // w ∈ N}, ({v, z.1} : Block) = {v, w.1} := ⟨w, rfl⟩
      dsimp only [c']
      rw [dif_pos h, endpoint h.choose_spec]
    have mixed (a : Block) (ha : a ∈ M) (w : {w // w ∈ N})
        (hi : (a ∩ ({v, w.1} : Block)).Nonempty) : c a ≠ f w := by
      obtain ⟨x, hx⟩ := hi
      obtain ⟨hxa, hxe⟩ := mem_inter.mp hx
      have hw := mem_sdiff.mp (hf w)
      rcases mem_insert.mp hxe with rfl | hxw
      · exact free_spec hw.1 ha hxa
      · have he := mem_singleton.mp hxw
        exact fun heq => hw.2 (heq ▸ mem_used ha (he ▸ hxa))
    apply CriticalCore.uncolorable hc
    refine ⟨c', ?_⟩
    intro a ha b hb hne hi
    by_cases haM : a ∈ M
    · by_cases hbM : b ∈ M
      · simpa only [old a haM, old b hbM] using hp a haM b hbM hne hi
      · obtain ⟨w, rfl⟩ := repr hb hbM
        simpa only [old a haM, fresh w] using mixed a haM w hi
    · obtain ⟨w, rfl⟩ := repr ha haM
      by_cases hbM : b ∈ M
      · rw [inter_comm] at hi
        simpa only [old b hbM, fresh w] using (mixed b hbM w hi).symm
      · obtain ⟨z, rfl⟩ := repr hb hbM
        rw [fresh, fresh]
        exact fun heq => hne (congrArg (fun t : {w // w ∈ N} => ({v, t.1} : Block)) (hfinj heq))
  push Not at hfail
  obtain ⟨T, hT⟩ := hfail
  let W : Block := T.image Subtype.val
  let B : Block := C \ T.biUnion avail
  have hWC : W.card = T.card := card_image_of_injective _ Subtype.val_injective
  have hsubC : T.biUnion avail ⊆ C := by
    intro i hi
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
    exact (mem_sdiff.mp hw).1
  have hB : B.card = C.card - (T.biUnion avail).card := card_sdiff_of_subset hsubC
  have hC : C.card = 12 - deg M v := by
    rw [show C = univ \ used M c v from rfl, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, card_used hp]
  have hD : deg M v ≤ 12 := by
    rw [← card_used hp]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 12)
  have hTC := card_le_card hsubC
  have hW : W ⊆ N := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := mem_image.mp hw
    exact z.2
  have hpart : deg M v + N.card = deg S v := by
    change (inc M v).card + N.card = (inc S v).card
    have hinc : inc (E2 S) v ⊆ inc S v := filter_subset_filter _ (filter_subset _ _)
    have heq : inc M v = inc S v \ inc (E2 S) v := by
      ext b
      simp only [M, starRest, inc, mem_filter, mem_sdiff]
      tauto
    rw [heq, card_sdiff_of_subset hinc,
      show N.card = deg (E2 S) v from g2_nbr_card_eq_deg v]
    exact Nat.sub_add_cancel (card_le_card hinc)
  have hWle := card_le_card hW
  have hv10 := CriticalCore.degree_le hc v
  have hWB : 12 < W.card + B.card + deg M v := by omega
  refine ⟨W, hW, card_pos.mp (by omega), B, hWB, by omega, ?_, ?_⟩
  · exact fun i hi => (mem_sdiff.mp hi).1
  · intro w hw i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    by_contra hn
    obtain ⟨hiC, hiT⟩ := mem_sdiff.mp hi
    exact hiT (mem_biUnion.mpr ⟨z, hz, mem_sdiff.mpr ⟨hiC, hn⟩⟩)

theorem star_rest_colorable {L S : Space} (hc : CriticalCore L S)
    (v : Fin 12) (hv : v ∈ highPoints S) : Colorable (starRest S v) := by
  have hd : 8 ≤ deg S v := (mem_filter.mp hv).2
  have he := CriticalCore.two_degree_lower hc v
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (inc (E2 S) v).card from by
    change 0 < deg (E2 S) v
    omega)
  obtain ⟨c, hp⟩ := CriticalCore.erase_colorable hc e (mem_filter.mp (mem_filter.mp he).1).1
  have hsub : starRest S v ⊆ S.erase e := by
    intro b hb
    obtain ⟨hbS, hbn⟩ := mem_sdiff.mp hb
    exact mem_erase.mpr ⟨fun h => hbn (h.symm ▸ he), hbS⟩
  exact ⟨c, fun a ha b hb => hp a (hsub ha) b (hsub hb)⟩

/-- Extra constraints common to the three remaining cover sizes. -/
private def RecoloringObstruction (S : Space) : Prop :=
  (∀ v ∈ highPoints S, Colorable (starRest S v) ∧ StarObstruction S v) ∧
  (∀ u v : Fin 12, u ≠ v → ({u, v} : Block) ∈ S →
    ((neighbors S u ∩ neighbors S v).filter fun w => deg S w < 26 - (deg S u + deg S v)).card ≤
      2 * (deg S u + deg S v - 14))

end E19H4CommonKempe

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

open E19H4CommonKempe

def H1 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 3 → RecoloringObstruction S → False

def H2 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 4 → RecoloringObstruction S → False

def H3 : Prop := ∀ (L S : Space), Frame L → CriticalCore L S →
  13 ≤ (E2 L).card → (highPoints S).card = 5 → RecoloringObstruction S → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h3 h4 h5 L S h hc he hlo hhi
  have hobs : RecoloringObstruction S :=
    ⟨fun v hv => ⟨star_rest_colorable hc v hv, star_obstruction hc v⟩,
      fun _ _ => common_bound hc⟩
  rcases (show (highPoints S).card = 3 ∨ (highPoints S).card = 4 ∨
      (highPoints S).card = 5 by omega) with hs | hs | hs
  · exact h3 L S h hc he hs hobs
  · exact h4 L S h hc he hs hobs
  · exact h5 L S h hc he hs hobs

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
