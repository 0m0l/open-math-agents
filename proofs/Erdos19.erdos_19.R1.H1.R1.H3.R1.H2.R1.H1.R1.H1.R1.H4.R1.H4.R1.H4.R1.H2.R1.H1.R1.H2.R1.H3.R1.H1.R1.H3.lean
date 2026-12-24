import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

private abbrev Block13 := Finset (Fin 13)

namespace E19H2NonStar

open Finset E19BatchAEngine
open scoped Classical

/-!
# H2 Non-3STAR Star-5 Coloring (`h2_color_7.lean`)

Universal Hall bounds for `Δ_3 = 5, ¬ K_7 ∧ ¬ 3STAR`, 3-clone universal disjointness,
and complete `(2,2,2,2,2,2)` / `(3,2,2,2,2,1)` coloring theorem for `|T| = 7` (`|L_3| = 12`).
-/




lemma avail5_card_ge2 (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (t : Block13) (htL : t ∈ L3) (htv0 : v0 ∉ t) :
    2 ≤ (Finset.univ.filter fun c : Fin 5 => Disjoint t (sOf c)).card := by
  let hit := Finset.univ.filter fun c : Fin 5 => ¬ Disjoint t (sOf c)
  have hsp : (Finset.univ.filter fun c : Fin 5 => Disjoint t (sOf c)).card + hit.card = 5 := by
    have := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (fun c => Disjoint t (sOf c))
    rw [card_univ, Fintype.card_fin] at this; exact this
  have hhit_le3 : hit.card ≤ 3 := by
    have hmap : ∀ c ∈ hit, ∃ x ∈ t, x ∈ sOf c := fun c hc =>
      not_disjoint_iff.mp (mem_filter.mp hc).2
    have hinj : Set.InjOn (fun c : Fin 5 => if h : c ∈ hit then (hmap c h).choose else v0) (hit : Set (Fin 5)) := by
      intro c1 h1 c2 h2 heq
      have h1' : c1 ∈ hit := mem_coe.mp h1; have h2' : c2 ∈ hit := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      let x := (hmap c1 h1').choose
      have hxt : x ∈ t := (hmap c1 h1').choose_spec.1
      have hxc1 : x ∈ sOf c1 := (hmap c1 h1').choose_spec.2
      have hxc2 : x ∈ sOf c2 := by rw [show x = (hmap c2 h2').choose from heq]; exact (hmap c2 h2').choose_spec.2
      have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc1, hxc2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair hxv0.symm] at this; omega
    have hle := card_le_card_of_injOn (fun c : Fin 5 => if h : c ∈ hit then (hmap c h).choose else v0)
      (fun c hc => by
        have hc' : c ∈ hit := mem_coe.mp hc
        dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (hmap c hc').choose_spec.1)
      hinj
    rw [hcard3 t htL] at hle; exact hle
  omega

lemma star5_NT1_ge1 (L3 : Finset Block13)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c)
    (hno3s : ∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b) (c : Fin 5) :
    1 ≤ (T.filter fun t => Disjoint t (sOf c)).card := by
  obtain ⟨t, htL, hdj⟩ := hno3s (sOf c) (hsOf_mem c)
  have htv0 : v0 ∉ t := fun h => Finset.disjoint_left.mp hdj h (hsOf_v0 c)
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨hT_def.symm ▸ mem_filter.mpr ⟨htL, htv0⟩, hdj⟩⟩

lemma star5_hit_pair_le4 (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (h12 : c1 ≠ c2) :
    (T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)).card ≤ 4 := by
  let H := T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)
  let P1 := (sOf c1).erase v0
  let P2 := (sOf c2).erase v0
  have hP1 : P1.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  have hP2 : P2.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)]
  have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
    rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hmap : ∀ t ∈ H, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
    have htT := (mem_filter.mp ht).1
    have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ htT)).2
    obtain ⟨x, hxt, hxs1⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2.1
    obtain ⟨y, hyt, hys2⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2.2
    exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxs1⟩,
      mem_erase.mpr ⟨fun h => htv0 (h ▸ hyt), hys2⟩⟩, hxt, hyt⟩
  have hinj : Set.InjOn (fun t : Block13 => if h : t ∈ H then (hmap t h).choose else (v0, v0)) (H : Set Block13) := by
    intro t1 h1 t2 h2 heq
    have h1' : t1 ∈ H := mem_coe.mp h1; have h2' : t2 ∈ H := mem_coe.mp h2
    dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
    by_contra hne
    let p := (hmap t1 h1').choose
    have hp_mem : p ∈ P1 ×ˢ P2 := (hmap t1 h1').choose_spec.1
    have hp1_t1 : p.1 ∈ t1 := (hmap t1 h1').choose_spec.2.1
    have hp2_t1 : p.2 ∈ t1 := (hmap t1 h1').choose_spec.2.2
    have hp1_t2 : p.1 ∈ t2 := (congrArg Prod.fst heq) ▸ (hmap t2 h2').choose_spec.2.1
    have hp2_t2 : p.2 ∈ t2 := (congrArg Prod.snd heq) ▸ (hmap t2 h2').choose_spec.2.2
    have hp_ne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hP12_disj (mem_product.mp hp_mem).1 (h ▸ (mem_product.mp hp_mem).2)
    have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
      insert_subset (mem_inter.mpr ⟨hp1_t1, hp1_t2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2_t1, hp2_t2⟩))
    have ht1L := (mem_filter.mp (hT_def ▸ (mem_filter.mp h1').1)).1
    have ht2L := (mem_filter.mp (hT_def ▸ (mem_filter.mp h2').1)).1
    have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
    rw [card_pair hp_ne] at this; omega
  have hle := card_le_card_of_injOn (fun t : Block13 => if h : t ∈ H then (hmap t h).choose else (v0, v0))
    (fun t ht => by
      have ht' : t ∈ H := mem_coe.mp ht
      dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1)
    hinj
  rw [card_product, hP1, hP2] at hle; exact hle

lemma star5_NT2_lb (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (h12 : c1 ≠ c2) :
    T.card - 4 ≤ (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)).card := by
  have hle := star5_hit_pair_le4 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12
  have hsp := card_filter_add_card_filter_not (s := T) (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))
  have hEq : (T.filter fun t => ¬ (Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))) =
      T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2) := by
    ext t; simp only [mem_filter, not_or]
  rw [hEq] at hsp; omega

/-- Any `≥ 3` triples in `T` all hitting the same 3 star triples `C` (`|C| = 3`) are pairwise intersecting! -/
lemma star5_hit3_pairwise_inter (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3)
    (K : Finset Block13) (hK_sub : K ⊆ T) (hK_hit : ∀ t ∈ K, ∀ c ∈ C, ¬ Disjoint t (sOf c))
    (hK_ge3 : 3 ≤ K.card) :
    ∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty := by
  let U6 : Finset (Fin 13) := C.biUnion fun c => (sOf c).erase v0
  have hpw_C : (C : Set (Fin 5)).PairwiseDisjoint (fun c => (sOf c).erase v0) := fun c1 _ c2 _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hU6_c : U6.card = 6 := by
    rw [card_biUnion hpw_C]
    calc _ = ∑ _c ∈ C, 2 := sum_congr rfl fun c _ => by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
      _ = 6 := by rw [sum_const, smul_eq_mul, hC3]
  have hK_sub_U6 : ∀ t ∈ K, t ⊆ U6 := fun t ht => by
    have htL := (mem_filter.mp (hT_def ▸ hK_sub ht)).1
    have htv0 := (mem_filter.mp (hT_def ▸ hK_sub ht)).2
    have hhit_ge3 : 3 ≤ (t ∩ U6).card := by
      have h1 : C.card ≤ (t ∩ U6).card := by
        have hmap : ∀ c ∈ C, ∃ x ∈ t ∩ U6, x ∈ (sOf c).erase v0 := fun c hc => by
          obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hK_hit t ht c hc)
          have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
          exact ⟨x, mem_inter.mpr ⟨hxt, mem_biUnion.mpr ⟨c, hc, mem_erase.mpr ⟨hxv0, hxsc⟩⟩⟩, mem_erase.mpr ⟨hxv0, hxsc⟩⟩
        exact card_le_card_of_injOn (fun c => if h : c ∈ C then (hmap c h).choose else v0)
          (fun c hc => by have hc' : c ∈ C := mem_coe.mp hc; dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (hmap c hc').choose_spec.1)
          (fun c1 h1 c2 h2 heq => by
            have h1' : c1 ∈ C := mem_coe.mp h1; have h2' : c2 ∈ C := mem_coe.mp h2
            dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hpw_C h1 h2 hne) (hmap c1 h1').choose_spec.2 (heq ▸ (hmap c2 h2').choose_spec.2))
      omega
    have hEq : t ∩ U6 = t := eq_of_subset_of_card_le inter_subset_left (by rw [hcard3 t htL]; exact hhit_ge3)
    exact hEq ▸ inter_subset_right
  intro a ha b hb
  by_contra hdj
  rw [not_nonempty_iff_eq_empty] at hdj
  have hab_disj : Disjoint a b := disjoint_iff_inter_eq_empty.mpr hdj
  have haL := (mem_filter.mp (hT_def ▸ hK_sub ha)).1
  have hbL := (mem_filter.mp (hT_def ▸ hK_sub hb)).1
  have hab_ne : a ≠ b := fun h => by
    rw [h, inter_self] at hdj
    have := hcard3 b hbL; rw [hdj, card_empty] at this; omega
  have hab_eq_U6 : a ∪ b = U6 := eq_of_subset_of_card_le (union_subset (hK_sub_U6 a ha) (hK_sub_U6 b hb))
    (by rw [card_union_of_disjoint hab_disj, hcard3 a haL, hcard3 b hbL, hU6_c])
  obtain ⟨c, hc⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hb⟩), card_erase_of_mem ha]; omega : 0 < ((K.erase a).erase b).card)
  have hcb := (mem_erase.mp hc).1; have hca := (mem_erase.mp (mem_erase.mp hc).2).1
  have hcK := (mem_erase.mp (mem_erase.mp hc).2).2
  have hcL := (mem_filter.mp (hT_def ▸ hK_sub hcK)).1
  have hsub : c ⊆ (c ∩ a) ∪ (c ∩ b) := fun x hx => by
    rcases mem_union.mp (hab_eq_U6.symm ▸ hK_sub_U6 c hcK hx) with hxa | hxb
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxa⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxb⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := hlin c hcL a haL hca
  have h3 := hlin c hcL b hbL hcb
  rw [hcard3 c hcL] at h1; omega

lemma star5_hit3_le3 (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3) :
    (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 3 := by
  by_contra hge4; push Not at hge4
  obtain ⟨P4, hP4_sub, hP4_c⟩ := exists_subset_card_eq (show 4 ≤ (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card by omega)
  have hP4_T : P4 ⊆ T := hP4_sub.trans (filter_subset _ _)
  have hP4_hit : ∀ t ∈ P4, ∀ c ∈ C, ¬ Disjoint t (sOf c) := fun t ht => (mem_filter.mp (hP4_sub ht)).2
  have hP4_pw := star5_hit3_pairwise_inter L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3 P4 hP4_T hP4_hit (by omega)
  let S3 := C.image sOf
  have hS3_c : S3.card = 3 := by rw [card_image_of_injective _ hsOf_inj, hC3]
  have hdisj : Disjoint P4 S3 := Finset.disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨c, _, rfl⟩ := mem_image.mp h2
    exact (mem_filter.mp (show sOf c ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hP4_T h1)).2 (hsOf_v0 c)
  have hK7_sub : P4 ∪ S3 ⊆ L3 := union_subset (fun t ht => (mem_filter.mp (hT_def ▸ hP4_T ht)).1)
    (fun t ht => by obtain ⟨c, _, rfl⟩ := mem_image.mp ht; exact hsOf_mem c)
  have hK7_c : (P4 ∪ S3).card = 7 := by rw [card_union_of_disjoint hdisj, hP4_c, hS3_c]
  refine hnoK7 (P4 ∪ S3) hK7_sub hK7_c fun a ha b hb => ?_
  rcases mem_union.mp ha with haP | haS <;> rcases mem_union.mp hb with hbP | hbS
  · exact hP4_pw a haP b hbP
  · obtain ⟨c, hcC, rfl⟩ := mem_image.mp hbS; obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp (hP4_hit a haP c hcC); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
  · obtain ⟨c, hcC, rfl⟩ := mem_image.mp haS; obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp (hP4_hit b hbP c hcC); exact ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩
  · obtain ⟨c1, _, rfl⟩ := mem_image.mp haS; obtain ⟨c2, _, rfl⟩ := mem_image.mp hbS; exact ⟨v0, mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩⟩

lemma star5_NT3_lb (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3) :
    T.card - 3 ≤ (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)).card := by
  have hle := star5_hit3_le3 L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3
  have hsp := card_filter_add_card_filter_not (s := T) (fun t => ∃ c ∈ C, Disjoint t (sOf c))
  have hEq : (T.filter fun t => ¬ ∃ c ∈ C, Disjoint t (sOf c)) =
      T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c) := by ext t; simp only [mem_filter, not_exists, not_and]
  rw [hEq] at hsp; omega

lemma star5_NT4_eq (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC4 : 4 ≤ C.card) :
    (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) = T := by
  ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
  have htL := (mem_filter.mp (hT_def ▸ ht)).1; have htv0 := (mem_filter.mp (hT_def ▸ ht)).2
  have hav := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj t htL htv0
  have h1 := card_union_add_card_inter C (Finset.univ.filter fun c : Fin 5 => Disjoint t (sOf c))
  have hle5 : (C ∪ Finset.univ.filter fun c : Fin 5 => Disjoint t (sOf c)).card ≤ 5 :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (C ∩ Finset.univ.filter fun c : Fin 5 => Disjoint t (sOf c)).card)
  exact ⟨c, (mem_inter.mp hc).1, (mem_filter.mp (mem_inter.mp hc).2).2⟩

/-- 3-clone universal disjointness: every `u ∈ T \ K` is disjoint from at least one `k ∈ K`. -/
lemma star5_3clone_disj (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3)
    (K : Finset Block13) (hK_def : K = T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c))
    (hK3 : K.card = 3) :
    ∀ u ∈ T \ K, ∃ k ∈ K, Disjoint u k := by
  have hK_sub : K ⊆ T := hK_def ▸ filter_subset _ _
  have hK_hit : ∀ t ∈ K, ∀ c ∈ C, ¬ Disjoint t (sOf c) := fun t ht => (mem_filter.mp (hK_def ▸ ht)).2
  have hK_pw := star5_hit3_pairwise_inter L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3 K hK_sub hK_hit (by omega)
  let U6 : Finset (Fin 13) := C.biUnion fun c => (sOf c).erase v0
  have hpw_C : (C : Set (Fin 5)).PairwiseDisjoint (fun c => (sOf c).erase v0) := fun c1 _ c2 _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
        insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => hne (hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hU6_c : U6.card = 6 := by
    rw [card_biUnion hpw_C]
    calc _ = ∑ _c ∈ C, 2 := sum_congr rfl fun c _ => by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
      _ = 6 := by rw [sum_const, smul_eq_mul, hC3]
  have hK_sub_U6 : ∀ t ∈ K, t ⊆ U6 := fun t ht => by
    have htL := (mem_filter.mp (hT_def ▸ hK_sub ht)).1; have htv0 := (mem_filter.mp (hT_def ▸ hK_sub ht)).2
    have hmap : ∀ c ∈ C, ∃ x ∈ t ∩ U6, x ∈ (sOf c).erase v0 := fun c hc => by
      obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hK_hit t ht c hc)
      have hxv0 : x ≠ v0 := fun h => htv0 (h ▸ hxt)
      exact ⟨x, mem_inter.mpr ⟨hxt, mem_biUnion.mpr ⟨c, hc, mem_erase.mpr ⟨hxv0, hxsc⟩⟩⟩, mem_erase.mpr ⟨hxv0, hxsc⟩⟩
    have h1 := card_le_card_of_injOn (fun c => if h : c ∈ C then (hmap c h).choose else v0)
      (fun c hc => by have hc' : c ∈ C := mem_coe.mp hc; dsimp only; rw [dif_pos hc']; exact mem_coe.mpr (hmap c hc').choose_spec.1)
      (fun c1 h1 c2 h2 heq => by
        have h1' : c1 ∈ C := mem_coe.mp h1; have h2' : c2 ∈ C := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hpw_C h1 h2 hne) (hmap c1 h1').choose_spec.2 (heq ▸ (hmap c2 h2').choose_spec.2))
    rw [hC3] at h1
    exact (eq_of_subset_of_card_le inter_subset_left (by rw [hcard3 t htL]; exact h1)) ▸ inter_subset_right
  obtain ⟨k1, k2, k3, hk12, hk13, hk23, hK_eq⟩ := card_eq_three.mp hK3
  have hk1K : k1 ∈ K := hK_eq ▸ mem_insert_self k1 {k2, k3}
  have hk2K : k2 ∈ K := hK_eq ▸ mem_insert_of_mem (mem_insert_self k2 {k3})
  have hk3K : k3 ∈ K := hK_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self k3))
  have hk1L := (mem_filter.mp (show k1 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk1K)).1
  have hk2L := (mem_filter.mp (show k2 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk2K)).1
  have hk3L := (mem_filter.mp (show k3 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk3K)).1
  have hk1v0 : v0 ∉ k1 := (mem_filter.mp (show k1 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk1K)).2
  have hk2v0 : v0 ∉ k2 := (mem_filter.mp (show k2 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk2K)).2
  have hk3v0 : v0 ∉ k3 := (mem_filter.mp (show k3 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk3K)).2
  -- Extract unique pairwise intersection points p12, p13, p23!
  obtain ⟨p12, hp12⟩ := hK_pw k1 hk1K k2 hk2K
  obtain ⟨p13, hp13⟩ := hK_pw k1 hk1K k3 hk3K
  obtain ⟨p23, hp23⟩ := hK_pw k2 hk2K k3 hk3K
  -- They MUST be pairwise distinct: if p12 = p13 then p12 ∈ k1 ∩ k2 ∩ k3, so on another c' ∈ C, 3 triples share a 2-set -> linearity!
  have hp_triple : ∀ x : Fin 13, ¬ (x ∈ k1 ∧ x ∈ k2 ∧ x ∈ k3) := fun x ⟨hx1, hx2, hx3⟩ => by
    obtain ⟨c0, hc0C, hxc0⟩ := mem_biUnion.mp (hK_sub_U6 k1 hk1K hx1)
    obtain ⟨c', hc'C⟩ := card_pos.mp (by rw [card_erase_of_mem hc0C, hC3]; decide : 0 < (C.erase c0).card)
    have hc'ne : c' ≠ c0 := (mem_erase.mp hc'C).1; have hc'm := (mem_erase.mp hc'C).2
    have hmap : ∀ k ∈ K, ∃ y ∈ (sOf c').erase v0, y ∈ k := fun k hk => by
      obtain ⟨y, hyk, hysc⟩ := not_disjoint_iff.mp (hK_hit k hk c' hc'm)
      exact ⟨y, mem_erase.mpr ⟨fun h => (mem_filter.mp (show k ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ hK_sub hk)).2 (h ▸ hyk), hysc⟩, hyk⟩
    have hlt : ((sOf c').erase v0).card < K.card := by rw [card_erase_of_mem (hsOf_v0 c'), hcard3 _ (hsOf_mem c'), hK3]; omega
    obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := fun k => if h : k ∈ K then (hmap k h).choose else v0)
      (fun k hk => by have hk' : k ∈ K := mem_coe.mp hk; dsimp only; rw [dif_pos hk']; exact mem_coe.mpr (hmap k hk').choose_spec.1)
    have ha' : a ∈ K := mem_coe.mp ha; have hb' : b ∈ K := mem_coe.mp hb
    rw [dif_pos ha', dif_pos hb'] at heq
    let y := (hmap a ha').choose
    have hyc' : y ∈ (sOf c').erase v0 := (hmap a ha').choose_spec.1
    have hya : y ∈ a := (hmap a ha').choose_spec.2
    have hyb : y ∈ b := by rw [show y = (hmap b hb').choose from heq]; exact (hmap b hb').choose_spec.2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hpw_C hc0C hc'm hc'ne.symm) hxc0 (h ▸ hyc')
    have hxa : x ∈ a := by rw [hK_eq] at ha'; simp only [mem_insert, mem_singleton] at ha'; rcases ha' with rfl | rfl | rfl <;> assumption
    have hxb : x ∈ b := by rw [hK_eq] at hb'; simp only [mem_insert, mem_singleton] at hb'; rcases hb' with rfl | rfl | rfl <;> assumption
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨hxa, hxb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hya, hyb⟩))
    have := (card_le_card hsub).trans (hlin a (mem_filter.mp (hT_def ▸ hK_sub ha')).1 b (mem_filter.mp (hT_def ▸ hK_sub hb')).1 hab)
    rw [card_pair hxy] at this; omega
  have hp12_ne13 : p12 ≠ p13 := fun h => hp_triple p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ (mem_inter.mp hp13).2⟩
  have hp12_ne23 : p12 ≠ p23 := fun h => hp_triple p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ (mem_inter.mp hp23).2⟩
  have hp13_ne23 : p13 ≠ p23 := fun h => hp_triple p13 ⟨(mem_inter.mp hp13).1, h ▸ (mem_inter.mp hp23).1, (mem_inter.mp hp13).2⟩
  -- Each k_i has a unique degree-1 vertex q_i in U6!
  obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp (show ((k1.erase p12).erase p13).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12_ne13.symm, (mem_inter.mp hp13).1⟩), card_erase_of_mem (mem_inter.mp hp12).1, hcard3 k1 hk1L])
  obtain ⟨q2, hq2_eq⟩ := card_eq_one.mp (show ((k2.erase p12).erase p23).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12_ne23.symm, (mem_inter.mp hp23).1⟩), card_erase_of_mem (mem_inter.mp hp12).2, hcard3 k2 hk2L])
  obtain ⟨q3, hq3_eq⟩ := card_eq_one.mp (show ((k3.erase p13).erase p23).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp13_ne23.symm, (mem_inter.mp hp23).2⟩), card_erase_of_mem (mem_inter.mp hp13).2, hcard3 k3 hk3L])
  have hq1m := hq1_eq ▸ mem_singleton_self q1
  have hq2m := hq2_eq ▸ mem_singleton_self q2
  have hq3m := hq3_eq ▸ mem_singleton_self q3
  have hq1_k1 : q1 ∈ k1 := (mem_erase.mp (mem_erase.mp hq1m).2).2
  have hq2_k2 : q2 ∈ k2 := (mem_erase.mp (mem_erase.mp hq2m).2).2
  have hq3_k3 : q3 ∈ k3 := (mem_erase.mp (mem_erase.mp hq3m).2).2
  have hk1_eq : k1 = {p12, p13, q1} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx; by_cases h1 : x = p12; exact Or.inl h1
      by_cases h2 : x = p13; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hq1_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    · rintro (rfl | rfl | rfl); exact (mem_inter.mp hp12).1; exact (mem_inter.mp hp13).1; exact hq1_k1
  have hk2_eq : k2 = {p12, p23, q2} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx; by_cases h1 : x = p12; exact Or.inl h1
      by_cases h2 : x = p23; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hq2_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    · rintro (rfl | rfl | rfl); exact (mem_inter.mp hp12).2; exact (mem_inter.mp hp23).1; exact hq2_k2
  have hk3_eq : k3 = {p13, p23, q3} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx; by_cases h1 : x = p13; exact Or.inl h1
      by_cases h2 : x = p23; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hq3_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    · rintro (rfl | rfl | rfl); exact (mem_inter.mp hp13).2; exact (mem_inter.mp hp23).2; exact hq3_k3
  -- Notice: {p12, q3}, {p13, q2}, {p23, q1} are the 3 star pairs (sOf c).erase v0 for c ∈ C!
  have h12_q3_star : ∃ c ∈ C, p12 ∈ sOf c ∧ q3 ∈ sOf c := by
    obtain ⟨c, hcC, hpc⟩ := mem_biUnion.mp (hK_sub_U6 k1 hk1K (mem_inter.mp hp12).1)
    obtain ⟨y, hyk3, hysc⟩ := not_disjoint_iff.mp (hK_hit k3 hk3K c hcC)
    have hyp13 : y ≠ p13 := fun h => by
      have hsub : ({p12, p13} : Finset (Fin 13)) ⊆ k1 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp12).1, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp13).1, h ▸ hysc⟩))
      have hne : k1 ≠ sOf c := fun h' => hk1v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k1 hk1L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp12_ne13] at this; omega
    have hyp23 : y ≠ p23 := fun h => by
      have hsub : ({p12, p23} : Finset (Fin 13)) ⊆ k2 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp12).2, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp23).1, h ▸ hysc⟩))
      have hne : k2 ≠ sOf c := fun h' => hk2v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k2 hk2L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp12_ne23] at this; omega
    have hyq3 : y = q3 := mem_singleton.mp (hq3_eq ▸ mem_erase.mpr ⟨hyp23, mem_erase.mpr ⟨hyp13, hyk3⟩⟩)
    exact ⟨c, hcC, (mem_erase.mp hpc).2, hyq3 ▸ hysc⟩
  have h13_q2_star : ∃ c ∈ C, p13 ∈ sOf c ∧ q2 ∈ sOf c := by
    obtain ⟨c, hcC, hpc⟩ := mem_biUnion.mp (hK_sub_U6 k1 hk1K (mem_inter.mp hp13).1)
    obtain ⟨y, hyk2, hysc⟩ := not_disjoint_iff.mp (hK_hit k2 hk2K c hcC)
    have hyp12 : y ≠ p12 := fun h => by
      have hsub : ({p13, p12} : Finset (Fin 13)) ⊆ k1 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp13).1, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp12).1, h ▸ hysc⟩))
      have hne : k1 ≠ sOf c := fun h' => hk1v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k1 hk1L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp12_ne13.symm] at this; omega
    have hyp23 : y ≠ p23 := fun h => by
      have hsub : ({p13, p23} : Finset (Fin 13)) ⊆ k3 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp13).2, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp23).2, h ▸ hysc⟩))
      have hne : k3 ≠ sOf c := fun h' => hk3v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k3 hk3L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp13_ne23] at this; omega
    have hyq2 : y = q2 := mem_singleton.mp (hq2_eq ▸ mem_erase.mpr ⟨hyp23, mem_erase.mpr ⟨hyp12, hyk2⟩⟩)
    exact ⟨c, hcC, (mem_erase.mp hpc).2, hyq2 ▸ hysc⟩
  have h23_q1_star : ∃ c ∈ C, p23 ∈ sOf c ∧ q1 ∈ sOf c := by
    obtain ⟨c, hcC, hpc⟩ := mem_biUnion.mp (hK_sub_U6 k2 hk2K (mem_inter.mp hp23).1)
    obtain ⟨y, hyk1, hysc⟩ := not_disjoint_iff.mp (hK_hit k1 hk1K c hcC)
    have hyp12 : y ≠ p12 := fun h => by
      have hsub : ({p23, p12} : Finset (Fin 13)) ⊆ k2 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp23).1, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp12).2, h ▸ hysc⟩))
      have hne : k2 ≠ sOf c := fun h' => hk2v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k2 hk2L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp12_ne23.symm] at this; omega
    have hyp13 : y ≠ p13 := fun h => by
      have hsub : ({p23, p13} : Finset (Fin 13)) ⊆ k3 ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp23).2, (mem_erase.mp hpc).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp13).2, h ▸ hysc⟩))
      have hne : k3 ≠ sOf c := fun h' => hk3v0 (h' ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin k3 hk3L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hp13_ne23.symm] at this; omega
    have hyq1 : y = q1 := mem_singleton.mp (hq1_eq ▸ mem_erase.mpr ⟨hyp13, mem_erase.mpr ⟨hyp12, hyk1⟩⟩)
    exact ⟨c, hcC, (mem_erase.mp hpc).2, hyq1 ▸ hysc⟩
  -- Now take u ∈ T \ K! If u hits k1, k2, k3 -> u avoids p12, p13, p23 -> u contains q1, q2, q3 -> u hits all c ∈ C -> u ∈ K, contra!
  intro u hu
  have huT := (mem_sdiff.mp hu).1; have hunK := (mem_sdiff.mp hu).2
  have huL := (mem_filter.mp (hT_def ▸ huT)).1; have huv0 := (mem_filter.mp (hT_def ▸ huT)).2
  by_contra hno; push Not at hno
  have hu_k1 := not_disjoint_iff.mp (hno k1 hk1K)
  have hu_k2 := not_disjoint_iff.mp (hno k2 hk2K)
  have hu_k3 := not_disjoint_iff.mp (hno k3 hk3K)
  have hun_p12 : p12 ∉ u := fun hp => by
    obtain ⟨y, hyu, hyk3⟩ := hu_k3
    rw [hk3_eq] at hyk3; simp only [mem_insert, mem_singleton] at hyk3
    rcases hyk3 with hy1 | hy2 | hy3
    · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, (mem_inter.mp hp12).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1 ▸ hyu, (mem_inter.mp hp13).1⟩)))).trans
        (hlin u huL k1 hk1L (fun h => hunK (h ▸ hk1K)))
      rw [card_pair hp12_ne13] at this; omega
    · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, (mem_inter.mp hp12).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2 ▸ hyu, (mem_inter.mp hp23).1⟩)))).trans
        (hlin u huL k2 hk2L (fun h => hunK (h ▸ hk2K)))
      rw [card_pair hp12_ne23] at this; omega
    · obtain ⟨c, _, hp12c, hq3c⟩ := h12_q3_star
      have hne : p12 ≠ q3 := fun h => hp_triple p12 ⟨(mem_inter.mp hp12).1, (mem_inter.mp hp12).2, h ▸ hq3_k3⟩
      have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, hp12c⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hq3c⟩)))).trans
        (hlin u huL (sOf c) (hsOf_mem c) (fun h => huv0 (h ▸ hsOf_v0 c)))
      rw [card_pair hne] at this; omega
  have hun_p13 : p13 ∉ u := fun hp => by
    obtain ⟨y, hyu, hyk2⟩ := hu_k2
    rw [hk2_eq] at hyk2; simp only [mem_insert, mem_singleton] at hyk2
    rcases hyk2 with hy1 | hy2 | hy3
    · exact hun_p12 (hy1 ▸ hyu)
    · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, (mem_inter.mp hp13).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2 ▸ hyu, (mem_inter.mp hp23).2⟩)))).trans
        (hlin u huL k3 hk3L (fun h => hunK (h ▸ hk3K)))
      rw [card_pair hp13_ne23] at this; omega
    · obtain ⟨c, _, hp13c, hq2c⟩ := h13_q2_star
      have hne : p13 ≠ q2 := fun h => hp_triple p13 ⟨(mem_inter.mp hp13).1, h ▸ hq2_k2, (mem_inter.mp hp13).2⟩
      have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, hp13c⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hq2c⟩)))).trans
        (hlin u huL (sOf c) (hsOf_mem c) (fun h => huv0 (h ▸ hsOf_v0 c)))
      rw [card_pair hne] at this; omega
  have hun_p23 : p23 ∉ u := fun hp => by
    obtain ⟨y, hyu, hyk1⟩ := hu_k1
    rw [hk1_eq] at hyk1; simp only [mem_insert, mem_singleton] at hyk1
    rcases hyk1 with hy1 | hy2 | hy3
    · exact hun_p12 (hy1 ▸ hyu)
    · exact hun_p13 (hy2 ▸ hyu)
    · obtain ⟨c, _, hp23c, hq1c⟩ := h23_q1_star
      have hne : p23 ≠ q1 := fun h => hp_triple p23 ⟨h ▸ hq1_k1, (mem_inter.mp hp23).1, (mem_inter.mp hp23).2⟩
      have := (card_le_card (insert_subset (mem_inter.mpr ⟨hp, hp23c⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hq1c⟩)))).trans
        (hlin u huL (sOf c) (hsOf_mem c) (fun h => huv0 (h ▸ hsOf_v0 c)))
      rw [card_pair hne] at this; omega
  have hq1u : q1 ∈ u := by
    obtain ⟨y, hyu, hyk1⟩ := hu_k1; rw [hk1_eq] at hyk1; simp only [mem_insert, mem_singleton] at hyk1
    rcases hyk1 with rfl | rfl | rfl; exact absurd hyu hun_p12; exact absurd hyu hun_p13; exact hyu
  have hq2u : q2 ∈ u := by
    obtain ⟨y, hyu, hyk2⟩ := hu_k2; rw [hk2_eq] at hyk2; simp only [mem_insert, mem_singleton] at hyk2
    rcases hyk2 with rfl | rfl | rfl; exact absurd hyu hun_p12; exact absurd hyu hun_p23; exact hyu
  have hq3u : q3 ∈ u := by
    obtain ⟨y, hyu, hyk3⟩ := hu_k3; rw [hk3_eq] at hyk3; simp only [mem_insert, mem_singleton] at hyk3
    rcases hyk3 with rfl | rfl | rfl; exact absurd hyu hun_p13; exact absurd hyu hun_p23; exact hyu
  -- Now q1, q2, q3 lie in the 3 distinct star triples of C -> u hits ALL c ∈ C -> u ∈ K, contradiction!
  obtain ⟨c1, hc1C, hp23_c1, hq1_c1⟩ := h23_q1_star
  obtain ⟨c2, hc2C, hp13_c2, hq2_c2⟩ := h13_q2_star
  obtain ⟨c3, hc3C, hp12_c3, hq3_c3⟩ := h12_q3_star
  have hc12 : c1 ≠ c2 := fun h => by
    have hsub : ({p23, p13} : Finset (Fin 13)) ⊆ k3 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp23).2, hp23_c1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp13).2, h ▸ hp13_c2⟩))
    have := (card_le_card hsub).trans (hlin k3 hk3L (sOf c1) (hsOf_mem c1) (fun h' => hk3v0 (h' ▸ hsOf_v0 c1)))
    rw [card_pair hp13_ne23.symm] at this; omega
  have hc13 : c1 ≠ c3 := fun h => by
    have hsub : ({p23, p12} : Finset (Fin 13)) ⊆ k2 ∩ sOf c1 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp23).1, hp23_c1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp12).2, h ▸ hp12_c3⟩))
    have := (card_le_card hsub).trans (hlin k2 hk2L (sOf c1) (hsOf_mem c1) (fun h' => hk2v0 (h' ▸ hsOf_v0 c1)))
    rw [card_pair hp12_ne23.symm] at this; omega
  have hc23 : c2 ≠ c3 := fun h => by
    have hsub : ({p13, p12} : Finset (Fin 13)) ⊆ k1 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hp13).1, hp13_c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hp12).1, h ▸ hp12_c3⟩))
    have := (card_le_card hsub).trans (hlin k1 hk1L (sOf c2) (hsOf_mem c2) (fun h' => hk1v0 (h' ▸ hsOf_v0 c2)))
    rw [card_pair hp12_ne13.symm] at this; omega
  have hC_eq : C = {c1, c2, c3} := (eq_of_subset_of_card_le
    (insert_subset hc1C (insert_subset hc2C (singleton_subset_iff.mpr hc3C)))
    (by rw [card_insert_of_notMem (by simp [hc12, hc13]), card_pair hc23, hC3])).symm
  refine hunK (hK_def.symm ▸ mem_filter.mpr ⟨huT, fun c hc => ?_⟩)
  rw [hC_eq] at hc; simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact not_disjoint_iff.mpr ⟨q1, hq1u, hq1_c1⟩
  · exact not_disjoint_iff.mpr ⟨q2, hq2u, hq2_c2⟩
  · exact not_disjoint_iff.mpr ⟨q3, hq3u, hq3_c3⟩

/-!
# H2 Non-3STAR Star-5 Coloring for `|T| = 7` (`h2_color_7b.lean`)

Proves `exists_star5_bal6_7`: every `|L_3| = 12` (`|T| = 7`) configuration with `d_3(v0) = 5`,
`¬ K_7`, `¬ 3STAR` admits a proper star-preserving 6-coloring that is either `(2,2,2,2,2,2)`
(`|S c| ≤ 6` for all `c`) or `(3,2,2,2,2,1)` (`|S 5| = 3`, one `c0 < 5` has `|S c0| ≤ 9`, all others `≤ 6`).
-/




/-- Helper: build `c3 : ↑L3 → Fin 6` and `S : Fin 6 → Finset (Fin 13)` from a color map on `T`
assigning each `t ∈ T` to a color `fT t : Fin 6` such that `fT t < 5 → Disjoint t (sOf ...)`
and same-color triples in `T` are pairwise disjoint. -/
lemma build_star5_coloring (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (fT : Block13 → Fin 6)
    (hfT_star : ∀ t ∈ T, ∀ c : Fin 5, fT t = ⟨c.1, by omega⟩ → Disjoint t (sOf c))
    (hfT_disj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → fT a = fT b → Disjoint a b) :
    ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 5, sOf c ⊆ S ⟨c.1, by omega⟩) ∧
      v0 ∉ S 5 ∧
      (∀ c : Fin 5, (S ⟨c.1, by omega⟩).card = 3 + 3 * (T.filter fun t => fT t = ⟨c.1, by omega⟩).card) ∧
      (S 5).card = 3 * (T.filter fun t => fT t = 5).card := by
  let c3 : ↑L3 → Fin 6 := fun A =>
    if h : ∃ c : Fin 5, sOf c = A.1 then ⟨h.choose.1, by omega⟩ else fT A.1
  have hc3_star : ∀ c : Fin 5, ∀ h : sOf c ∈ L3, c3 ⟨sOf c, h⟩ = ⟨c.1, by omega⟩ := fun c h => by
    dsimp only [c3]
    have hex : ∃ c' : Fin 5, sOf c' = sOf c := ⟨c, rfl⟩
    rw [dif_pos hex]; exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hsOf_inj hex.choose_spec))
  have hc3_T : ∀ t (ht : t ∈ L3), t ∈ T → c3 ⟨t, ht⟩ = fT t := fun t ht htT => by
    dsimp only [c3]
    have hno : ¬ ∃ c : Fin 5, sOf c = t := fun ⟨c, hc⟩ =>
      (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ htT)).2 (hc ▸ hsOf_v0 c)
    rw [dif_neg hno]
  let S : Fin 6 → Finset (Fin 13) := fun c =>
    (if h : c.1 < 5 then sOf ⟨c.1, h⟩ else ∅) ∪ (T.filter fun t => fT t = c).biUnion id
  refine ⟨c3, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hinter heq
    by_cases hA : v0 ∈ A.1 <;> by_cases hB : v0 ∈ B.1
    · obtain ⟨cA, _, hcA⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨A.2, hA⟩)
      obtain ⟨cB, _, hcB⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨B.2, hB⟩)
      have h1 : c3 A = ⟨cA.1, by omega⟩ := by cases A with | mk a ha => subst hcA; exact hc3_star cA ha
      have h2 : c3 B = ⟨cB.1, by omega⟩ := by cases B with | mk b hb => subst hcB; exact hc3_star cB hb
      rw [h1, h2] at heq
      exact hAB (Subtype.ext (by rw [← hcA, ← hcB, congrArg sOf (Fin.ext (Fin.mk.inj heq))]))
    · obtain ⟨cA, _, hcA⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨A.2, hA⟩)
      have hBT : B.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨B.2, hB⟩
      have h1 : c3 A = ⟨cA.1, by omega⟩ := by cases A with | mk a ha => subst hcA; exact hc3_star cA ha
      have h2 : c3 B = fT B.1 := hc3_T B.1 B.2 hBT
      rw [h1, h2] at heq
      have hdj := hfT_star B.1 hBT cA heq.symm
      obtain ⟨x, hx⟩ := hinter
      exact Finset.disjoint_left.mp hdj (mem_inter.mp hx).2 (hcA ▸ (mem_inter.mp hx).1)
    · obtain ⟨cB, _, hcB⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨B.2, hB⟩)
      have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA⟩
      have h1 : c3 A = fT A.1 := hc3_T A.1 A.2 hAT
      have h2 : c3 B = ⟨cB.1, by omega⟩ := by cases B with | mk b hb => subst hcB; exact hc3_star cB hb
      rw [h1, h2] at heq
      have hdj := hfT_star A.1 hAT cB heq
      obtain ⟨x, hx⟩ := hinter
      exact Finset.disjoint_left.mp hdj (mem_inter.mp hx).1 (hcB ▸ (mem_inter.mp hx).2)
    · have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA⟩
      have hBT : B.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨B.2, hB⟩
      rw [hc3_T A.1 A.2 hAT, hc3_T B.1 B.2 hBT] at heq
      have hdj := hfT_disj A.1 hAT B.1 hBT (fun h => hAB (Subtype.ext h)) heq
      obtain ⟨x, hx⟩ := hinter
      exact Finset.disjoint_left.mp hdj (mem_inter.mp hx).1 (mem_inter.mp hx).2
  · intro A
    by_cases hA : v0 ∈ A.1
    · obtain ⟨cA, _, hcA⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨A.2, hA⟩)
      have h1 : c3 A = ⟨cA.1, by omega⟩ := by cases A with | mk a ha => subst hcA; exact hc3_star cA ha
      rw [h1]; dsimp only [S]; rw [dif_pos cA.2]; exact hcA ▸ subset_union_left
    · have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA⟩
      rw [hc3_T A.1 A.2 hAT]
      intro x hx
      refine mem_union_right _ (mem_biUnion.mpr ⟨A.1, mem_filter.mpr ⟨hAT, rfl⟩, hx⟩)
  · intro c; dsimp only [S]; rw [dif_pos c.2]; exact subset_union_left
  · dsimp only [S]; rw [dif_neg (by decide), empty_union, mem_biUnion]
    rintro ⟨t, ht, hv0t⟩
    exact (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht).1)).2 hv0t
  · intro c
    dsimp only [S]; rw [dif_pos c.2]
    have hdj : Disjoint (sOf c) ((T.filter fun t => fT t = ⟨c.1, by omega⟩).biUnion id) :=
      Finset.disjoint_right.mpr fun x hx => by
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hfT_star t (mem_filter.mp ht).1 c (mem_filter.mp ht).2) hxt
    have hpw : ((T.filter fun t => fT t = ⟨c.1, by omega⟩) : Set Block13).PairwiseDisjoint id := fun a ha b hb hne =>
      hfT_disj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [card_union_of_disjoint hdj, hcard3 _ (hsOf_mem c), card_biUnion hpw]
    have hsum : ∑ t ∈ T.filter (fun t => fT t = ⟨c.1, by omega⟩), (id t).card =
        3 * (T.filter fun t => fT t = ⟨c.1, by omega⟩).card := by
      calc _ = ∑ _t ∈ T.filter (fun t => fT t = ⟨c.1, by omega⟩), 3 :=
              sum_congr rfl fun t ht => hcard3 t (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht).1)).1
        _ = 3 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hsum]
  · dsimp only [S]; rw [dif_neg (by decide), empty_union]
    have hpw : ((T.filter fun t => fT t = 5) : Set Block13).PairwiseDisjoint id := fun a ha b hb hne =>
      hfT_disj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [card_biUnion hpw]
    calc _ = ∑ _t ∈ T.filter (fun t => fT t = 5), 3 :=
            sum_congr rfl fun t ht => hcard3 t (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht).1)).1
      _ = 3 * _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- 4-line killer lemma: if `|T| = 7` and some `c0 : Fin 5` has `NT {c0} = {a, b}` disjoint,
then `c0` takes `{a, b}`, `Fin 5 \ {c0}` gets a 4-matching in `T \ {a, b}`, and color `5` gets 1 triple (`|S 5| = 3`). -/
lemma star5_coloring_of_c0_pair (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT7 : T.card = 7)
    (c0 : Fin 5) (a b : Block13) (hab : a ≠ b) (hdisj_ab : Disjoint a b)
    (hNT0 : (T.filter fun t => Disjoint t (sOf c0)) = {a, b}) :
    ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 5, sOf c ⊆ S ⟨c.1, by omega⟩) ∧
      v0 ∉ S 5 ∧
      (S 5).card = 3 ∧
      (∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6) ∧
      (S ⟨c0.1, by omega⟩).card ≤ 9 := by
  let B4 : Finset (Fin 5) := Finset.univ.erase c0
  let Rem5 : Finset Block13 := T \ {a, b}
  have haT : a ∈ T := (mem_filter.mp (show a ∈ T.filter (fun t => Disjoint t (sOf c0)) from hNT0.symm ▸ mem_insert_self a {b})).1
  have hbT : b ∈ T := (mem_filter.mp (show b ∈ T.filter (fun t => Disjoint t (sOf c0)) from hNT0.symm ▸ mem_insert_of_mem (mem_singleton_self b))).1
  have ha_c0 : Disjoint a (sOf c0) := (mem_filter.mp (show a ∈ T.filter (fun t => Disjoint t (sOf c0)) from hNT0.symm ▸ mem_insert_self a {b})).2
  have hb_c0 : Disjoint b (sOf c0) := (mem_filter.mp (show b ∈ T.filter (fun t => Disjoint t (sOf c0)) from hNT0.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
  have hRem5_c : Rem5.card = 5 := by
    rw [card_sdiff_of_subset (insert_subset haT (singleton_subset_iff.mpr hbT)), hT7, card_pair hab]
  let listOf : ↑B4 → Finset Block13 := fun c => Rem5.filter fun t => Disjoint t (sOf c.1)
  have hHall : ∀ A : Finset ↑B4, A.card ≤ (A.biUnion listOf).card := by
    intro A
    let C : Finset (Fin 5) := A.image Subtype.val
    have hC_card : C.card = A.card := card_image_of_injective _ Subtype.val_injective
    have hc0_nC : c0 ∉ C := fun h => by obtain ⟨c', _, hc'⟩ := mem_image.mp h; exact (mem_erase.mp c'.2).1 hc'
    have hbi_eq : A.biUnion listOf = (T.filter fun t => ∃ c ∈ insert c0 C, Disjoint t (sOf c)) \ {a, b} := by
      ext t; simp only [mem_biUnion, listOf, Rem5, mem_filter, mem_sdiff, mem_insert]; constructor
      · rintro ⟨c, hcA, ⟨htT, hnab⟩, hdj⟩
        exact ⟨⟨htT, c.1, Or.inr (mem_image_of_mem Subtype.val hcA), hdj⟩, hnab⟩
      · rintro ⟨⟨htT, c, rfl | hcC, hdj⟩, hnab⟩
        · have hm : t ∈ ({a, b} : Finset Block13) := hNT0 ▸ mem_filter.mpr ⟨htT, hdj⟩
          simp only [mem_insert, mem_singleton] at hm; simp only [mem_singleton] at hnab
          exact absurd hm hnab
        · obtain ⟨c', hc'A, rfl⟩ := mem_image.mp hcC
          exact ⟨c', hc'A, ⟨htT, hnab⟩, hdj⟩
    rw [hbi_eq]
    have hsub_ab : ({a, b} : Finset Block13) ⊆ T.filter fun t => ∃ c ∈ insert c0 C, Disjoint t (sOf c) :=
      insert_subset (mem_filter.mpr ⟨haT, c0, mem_insert_self _ _, ha_c0⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbT, c0, mem_insert_self _ _, hb_c0⟩))
    rw [card_sdiff_of_subset hsub_ab, card_pair hab]
    by_cases h0 : C.card = 0; omega
    by_cases h1 : C.card = 1
    · obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp h1
      have hc1_ne : c1 ≠ c0 := fun h => hc0_nC (hc1_eq.symm ▸ mem_singleton.mpr h.symm)
      have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c0 c1 hc1_ne.symm
      have hEq : (T.filter fun t => ∃ c ∈ insert c0 C, Disjoint t (sOf c)) =
          T.filter fun t => Disjoint t (sOf c0) ∨ Disjoint t (sOf c1) := by
        ext t; rw [hc1_eq]; simp only [mem_filter, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [hT7] at hlb; rw [hEq]
      have hlb' : 3 ≤ (T.filter fun t => Disjoint t (sOf c0) ∨ Disjoint t (sOf c1)).card := by convert hlb
      omega
    · by_cases h2 : C.card = 2
      · have h3 : (insert c0 C).card = 3 := by rw [card_insert_of_notMem hc0_nC, h2]
        have hlb := star5_NT3_lb L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def (insert c0 C) h3
        rw [hT7] at hlb
        have hlb' : 4 ≤ (T.filter fun t => ∃ c ∈ insert c0 C, Disjoint t (sOf c)).card := by convert hlb
        omega
      · have hge4 : 4 ≤ (insert c0 C).card := by rw [card_insert_of_notMem hc0_nC]; omega
        rw [star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def (insert c0 C) hge4, hT7]
        have hle4 : C.card ≤ 4 := (card_le_card (fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2)).trans
          (by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin])
        omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hHall
  let fT : Block13 → Fin 6 := fun t =>
    if t = a ∨ t = b then ⟨c0.1, by omega⟩
    else if h : ∃ c : ↑B4, g c = t then ⟨h.choose.1.1, by omega⟩
    else 5
  have hfT_eq_c0 : (T.filter fun t => fT t = ⟨c0.1, by omega⟩) = {a, b} := by
    ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨_, hf⟩; dsimp only [fT] at hf
      split_ifs at hf with h1 h2
      · exact h1
      · exact absurd (Fin.ext (Fin.mk.inj hf)) (mem_erase.mp h2.choose.2).1
      · have : (5 : ℕ) = c0.1 := Fin.mk.inj hf; omega
    · rintro (rfl | rfl)
      · exact ⟨haT, by dsimp only [fT]; rw [if_pos (Or.inl rfl)]⟩
      · exact ⟨hbT, by dsimp only [fT]; rw [if_pos (Or.inr rfl)]⟩
  have hfT_eq_other : ∀ (c : Fin 5) (hc : c ≠ c0),
      (T.filter fun t => fT t = ⟨c.1, by omega⟩) = {g ⟨c, mem_erase.mpr ⟨hc, mem_univ c⟩⟩} := fun c hc => by
    let cb : ↑B4 := ⟨c, mem_erase.mpr ⟨hc, mem_univ c⟩⟩
    have hgm := hg_mem cb; dsimp only [listOf, Rem5] at hgm
    have hgt : g cb ∈ T := (mem_sdiff.mp (mem_filter.mp hgm).1).1
    have hgnab : g cb ∉ ({a, b} : Finset Block13) := (mem_sdiff.mp (mem_filter.mp hgm).1).2
    ext t; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨_, hf⟩; dsimp only [fT] at hf
      split_ifs at hf with h1 h2
      · exact absurd (Fin.ext (Fin.mk.inj hf)) hc.symm
      · have hceq : h2.choose = cb := Subtype.ext (Fin.ext (Fin.mk.inj hf))
        exact h2.choose_spec.symm.trans (congrArg g hceq)
      · have : (5 : ℕ) = c.1 := Fin.mk.inj hf; omega
    · rintro rfl
      refine ⟨hgt, ?_⟩
      dsimp only [fT]
      have hnab' : ¬ (g cb = a ∨ g cb = b) := fun h => hgnab (by simp [h])
      rw [if_neg hnab']
      have hex : ∃ c' : ↑B4, g c' = g cb := ⟨cb, rfl⟩
      rw [dif_pos hex]; exact Fin.ext (congrArg (fun x : ↑B4 => x.1.1) (hg_inj hex.choose_spec))
  have hfT_5_c : (T.filter fun t => fT t = 5).card = 1 := by
    have himg_sub : Finset.univ.image g ⊆ Rem5 := fun t ht => by
      obtain ⟨cb, _, rfl⟩ := mem_image.mp ht; exact (mem_filter.mp (hg_mem cb)).1
    have hEq5 : (T.filter fun t => fT t = 5) = Rem5 \ Finset.univ.image g := by
      ext t; simp only [mem_filter, mem_sdiff, Rem5, mem_image, mem_univ, true_and, mem_insert, mem_singleton]; constructor
      · rintro ⟨htT, hf⟩; dsimp only [fT] at hf
        split_ifs at hf with h1 h2
        · have : c0.1 = 5 := Fin.mk.inj hf; omega
        · have : h2.choose.1.1 = 5 := Fin.mk.inj hf; omega
        · exact ⟨⟨htT, h1⟩, fun ⟨cb, hcb⟩ => h2 ⟨cb, hcb⟩⟩
      · rintro ⟨⟨htT, hnab⟩, hnimg⟩
        refine ⟨htT, ?_⟩; dsimp only [fT]; rw [if_neg hnab, dif_neg hnimg]
    rw [hEq5, card_sdiff_of_subset himg_sub, hRem5_c, card_image_of_injective _ hg_inj, card_univ, Fintype.card_coe,
      card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hScard, hS5⟩ := build_star5_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def fT
    (fun t htT c hfc => by
      by_cases hcc0 : c = c0
      · subst hcc0
        have hm : t ∈ ({a, b} : Finset Block13) := hfT_eq_c0 ▸ mem_filter.mpr ⟨htT, hfc⟩
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact ha_c0; exact hb_c0
      · have hm : t = g ⟨c, mem_erase.mpr ⟨hcc0, mem_univ c⟩⟩ :=
          mem_singleton.mp ((hfT_eq_other c hcc0) ▸ mem_filter.mpr ⟨htT, hfc⟩)
        rw [hm]; exact (mem_filter.mp (hg_mem ⟨c, mem_erase.mpr ⟨hcc0, mem_univ c⟩⟩)).2)
    (fun t1 ht1 t2 ht2 hne heq => by
      by_cases h5 : fT t1 = 5
      · have h1m : t1 ∈ T.filter (fun t => fT t = 5) := mem_filter.mpr ⟨ht1, h5⟩
        have h2m : t2 ∈ T.filter (fun t => fT t = 5) := mem_filter.mpr ⟨ht2, heq.symm.trans h5⟩
        exact absurd (card_le_one.mp (le_of_eq hfT_5_c) t1 h1m t2 h2m) hne
      · let c : Fin 5 := ⟨(fT t1).1, by have := (fT t1).2; by_contra hge; exact h5 (Fin.ext (by omega))⟩
        have h1 : fT t1 = ⟨c.1, by omega⟩ := Fin.ext rfl
        have h2 : fT t2 = ⟨c.1, by omega⟩ := heq.symm.trans h1
        by_cases hcc0 : c = c0
        · have h1' : fT t1 = ⟨c0.1, by omega⟩ := h1.trans (Fin.ext (congrArg (fun x : Fin 5 => x.1) hcc0))
          have h2' : fT t2 = ⟨c0.1, by omega⟩ := h2.trans (Fin.ext (congrArg (fun x : Fin 5 => x.1) hcc0))
          have hm1 : t1 ∈ ({a, b} : Finset Block13) := hfT_eq_c0 ▸ mem_filter.mpr ⟨ht1, h1'⟩
          have hm2 : t2 ∈ ({a, b} : Finset Block13) := hfT_eq_c0 ▸ mem_filter.mpr ⟨ht2, h2'⟩
          simp only [mem_insert, mem_singleton] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdisj_ab
          · exact hdisj_ab.symm
          · exact absurd rfl hne
        · have hm1 := mem_singleton.mp ((hfT_eq_other c hcc0) ▸ mem_filter.mpr ⟨ht1, h1⟩)
          have hm2 := mem_singleton.mp ((hfT_eq_other c hcc0) ▸ mem_filter.mpr ⟨ht2, h2⟩)
          exact absurd (hm1.trans hm2.symm) hne)
  refine ⟨c3, S, hc3, hScov, hSstar, hv0n5, by rw [hS5, hfT_5_c], fun c hc => ?_, ?_⟩
  · rw [hScard c, hfT_eq_other c hc, card_singleton]
  · rw [hScard c0, hfT_eq_c0, card_pair hab]

/-- Hall-5 bridge for `|T| = 7` with disjoint `{a, b}` in color `5`: builds `(2,2,2,2,2,2)` coloring. -/
lemma star5_bal6_of_pair (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT7 : T.card = 7)
    (a b : Block13) (haT : a ∈ T) (hbT : b ∈ T) (hab : a ≠ b) (hdisj_ab : Disjoint a b)
    (hbad1 : ∀ c : Fin 5, ¬ (T.filter fun t => Disjoint t (sOf c)) ⊆ {a, b})
    (hbad2 : ∀ c1 c2 : Fin 5, c1 ≠ c2 →
      (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)).card = 3 →
      ¬ ({a, b} ⊆ T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)))
    (hbad3 : ∀ C : Finset (Fin 5), C.card = 3 →
      (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)).card = 4 →
      ¬ ({a, b} ⊆ T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c))) :
    ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 5, sOf c ⊆ S ⟨c.1, by omega⟩) ∧
      v0 ∉ S 5 ∧
      (∀ c : Fin 6, (S c).card ≤ 6) := by
  let Rem5 : Finset Block13 := T \ {a, b}
  have hRem5_c : Rem5.card = 5 := by
    rw [card_sdiff_of_subset (insert_subset haT (singleton_subset_iff.mpr hbT)), hT7, card_pair hab]
  let listOf : Fin 5 → Finset Block13 := fun c => Rem5.filter fun t => Disjoint t (sOf c)
  have hHall : ∀ C : Finset (Fin 5), C.card ≤ (C.biUnion listOf).card := by
    intro C
    have hbi_eq : C.biUnion listOf = (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) \ {a, b} := by
      ext t; simp only [mem_biUnion, listOf, Rem5, mem_filter, mem_sdiff]; constructor
      · rintro ⟨c, hcC, ⟨htT, hnab⟩, hdj⟩; exact ⟨⟨htT, c, hcC, hdj⟩, hnab⟩
      · rintro ⟨⟨htT, c, hcC, hdj⟩, hnab⟩; exact ⟨c, hcC, ⟨htT, hnab⟩, hdj⟩
    rw [hbi_eq]
    by_cases h0 : C.card = 0; omega
    by_cases h1 : C.card = 1
    · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
      have hEq : (T.filter fun t => ∃ c' ∈ ({c} : Finset (Fin 5)), Disjoint t (sOf c')) =
          T.filter fun t => Disjoint t (sOf c) := by ext t; simp
      rw [hEq, card_singleton]
      by_contra hlt; push Not at hlt
      have hemp : (T.filter fun t => Disjoint t (sOf c)) \ {a, b} = ∅ := card_eq_zero.mp (by omega)
      exact hbad1 c (sdiff_eq_empty_iff_subset.mp hemp)
    · by_cases h2 : C.card = 2
      · obtain ⟨c1, c2, h12, rfl⟩ := card_eq_two.mp h2
        have hEq : (T.filter fun t => ∃ c' ∈ ({c1, c2} : Finset (Fin 5)), Disjoint t (sOf c')) =
            T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2) := by
          ext t; simp only [mem_filter, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
        rw [hEq, card_pair h12]
        have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12
        rw [hT7] at hlb
        have hlb' : 3 ≤ (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)).card := by convert hlb
        have hsd := card_sdiff_add_card_inter (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) {a, b}
        have hinter_le2 : ((T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ∩ {a, b}).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (by rw [card_pair hab])
        by_cases h3 : (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)).card = 3
        · have hlt2 : ((T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ∩ {a, b}).card < 2 := by
            by_contra hge2
            have heq : (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) ∩ {a, b} = {a, b} :=
              eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)
            exact hbad2 c1 c2 h12 h3 (heq ▸ inter_subset_left)
          omega
        · omega
      · by_cases h3 : C.card = 3
        · have hlb := star5_NT3_lb L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C h3
          rw [hT7] at hlb
          have hlb' : 4 ≤ (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)).card := by convert hlb
          have hsd := card_sdiff_add_card_inter (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) {a, b}
          have hinter_le2 : ((T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) ∩ {a, b}).card ≤ 2 :=
            (card_le_card inter_subset_right).trans (by rw [card_pair hab])
          by_cases h4 : (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)).card = 4
          · have hlt2 : ((T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) ∩ {a, b}).card < 2 := by
              by_contra hge2
              have heq : (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)) ∩ {a, b} = {a, b} :=
                eq_of_subset_of_card_le inter_subset_right (by rw [card_pair hab]; omega)
              exact hbad3 C h3 h4 (heq ▸ inter_subset_left)
            omega
          · omega
        · have hge4 : 4 ≤ C.card := by omega
          rw [star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hge4]
          have hle5 : C.card ≤ 5 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          change C.card ≤ Rem5.card; omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hHall
  have himg_eq : Finset.univ.image g = Rem5 := eq_of_subset_of_card_le
    (fun t ht => by obtain ⟨c, _, rfl⟩ := mem_image.mp ht; exact (mem_filter.mp (hg_mem c)).1)
    (by rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin, hRem5_c])
  let fT : Block13 → Fin 6 := fun t =>
    if h : ∃ c : Fin 5, g c = t then ⟨h.choose.1, by omega⟩ else 5
  have hfT_c : ∀ c : Fin 5, (T.filter fun t => fT t = ⟨c.1, by omega⟩) = {g c} := fun c => by
    have hgt : g c ∈ T := (mem_sdiff.mp (mem_filter.mp (hg_mem c)).1).1
    ext t; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨_, hf⟩; dsimp only [fT] at hf
      split_ifs at hf with hex
      · rw [← hex.choose_spec]; exact congrArg g (Fin.ext (Fin.mk.inj hf))
      · have : (5 : ℕ) = c.1 := Fin.mk.inj hf; omega
    · rintro rfl; refine ⟨hgt, ?_⟩; dsimp only [fT]
      have hex : ∃ c' : Fin 5, g c' = g c := ⟨c, rfl⟩
      rw [dif_pos hex]; exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hg_inj hex.choose_spec))
  have hfT_5 : (T.filter fun t => fT t = 5) = {a, b} := by
    ext t; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨htT, hf⟩; dsimp only [fT] at hf
      split_ifs at hf with hex
      · have : hex.choose.1 = 5 := Fin.mk.inj hf; omega
      · by_contra hnab
        have htR : t ∈ Rem5 := mem_sdiff.mpr ⟨htT, by simp [hnab]⟩
        obtain ⟨c, _, hgc⟩ := mem_image.mp (himg_eq.symm ▸ htR)
        exact hex ⟨c, hgc⟩
    · rintro (hta | htb)
      · rw [hta]; refine ⟨haT, ?_⟩; dsimp only [fT]
        have hno : ¬ ∃ c : Fin 5, g c = a := fun ⟨c, hc⟩ => (mem_sdiff.mp (mem_filter.mp (hg_mem c)).1).2 (hc.symm ▸ mem_insert_self a {b})
        rw [dif_neg hno]
      · rw [htb]; refine ⟨hbT, ?_⟩; dsimp only [fT]
        have hno : ¬ ∃ c : Fin 5, g c = b := fun ⟨c, hc⟩ => (mem_sdiff.mp (mem_filter.mp (hg_mem c)).1).2 (hc.symm ▸ mem_insert_of_mem (mem_singleton_self b))
        rw [dif_neg hno]
  obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hScard, hS5⟩ := build_star5_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def fT
    (fun t htT c hfc => by
      have hm := mem_singleton.mp ((hfT_c c) ▸ mem_filter.mpr ⟨htT, hfc⟩)
      rw [hm]; exact (mem_filter.mp (hg_mem c)).2)
    (fun t1 ht1 t2 ht2 hne heq => by
      by_cases h5 : fT t1 = 5
      · have hm1 : t1 ∈ ({a, b} : Finset Block13) := hfT_5 ▸ mem_filter.mpr ⟨ht1, h5⟩
        have hm2 : t2 ∈ ({a, b} : Finset Block13) := hfT_5 ▸ mem_filter.mpr ⟨ht2, heq.symm.trans h5⟩
        simp only [mem_insert, mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact absurd rfl hne
        · exact hdisj_ab
        · exact hdisj_ab.symm
        · exact absurd rfl hne
      · let c : Fin 5 := ⟨(fT t1).1, by have := (fT t1).2; by_contra hge; exact h5 (Fin.ext (by omega))⟩
        have h1 : fT t1 = ⟨c.1, by omega⟩ := Fin.ext rfl
        have h2 : fT t2 = ⟨c.1, by omega⟩ := heq.symm.trans h1
        have hm1 := mem_singleton.mp ((hfT_c c) ▸ mem_filter.mpr ⟨ht1, h1⟩)
        have hm2 := mem_singleton.mp ((hfT_c c) ▸ mem_filter.mpr ⟨ht2, h2⟩)
        exact absurd (hm1.trans hm2.symm) hne)
  refine ⟨c3, S, hc3, hScov, hSstar, hv0n5, fun c => ?_⟩
  by_cases h5 : c = 5
  · subst h5; rw [hS5, hfT_5, card_pair hab]
  · let c5 : Fin 5 := ⟨c.1, by have := c.2; by_contra hge; exact h5 (Fin.ext (by omega))⟩
    have hc_eq : c = ⟨c5.1, by omega⟩ := Fin.ext rfl
    rw [hc_eq, hScard c5, hfT_c c5, card_singleton]

/-!
# H2 Non-3STAR Star-5 Coloring for `|T| = 7` (`h2_color_7c.lean`)

Proves `star5_H4_cross_pair`, `star5_H4_pasch_hit_le1`, and the complete `|T| = 7`
theorem `exists_star5_bal6_7`.
-/




/-- When `H4 = {t ∈ T | hits c1 ∧ hits c2}` has size `4`, every cross-pair `(x, y) ∈ P1 × P2`
belongs to a unique `t ∈ H4`. -/
lemma star5_H4_cross_surj (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (h12 : c1 ≠ c2)
    (hH4_c : (T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)).card = 4) :
    ∀ x ∈ (sOf c1).erase v0, ∀ y ∈ (sOf c2).erase v0,
      ∃ t ∈ T.filter (fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)), x ∈ t ∧ y ∈ t := by
  let H := T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)
  let P1 := (sOf c1).erase v0
  let P2 := (sOf c2).erase v0
  have hP1 : P1.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  have hP2 : P2.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)]
  have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
    rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hmap : ∀ t ∈ H, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
    have htT := (mem_filter.mp ht).1
    have htv0 : v0 ∉ t := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ htT)).2
    obtain ⟨x, hxt, hxs1⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2.1
    obtain ⟨y, hyt, hys2⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2.2
    exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxs1⟩,
      mem_erase.mpr ⟨fun h => htv0 (h ▸ hyt), hys2⟩⟩, hxt, hyt⟩
  let f : Block13 → Fin 13 × Fin 13 := fun t => if h : t ∈ H then (hmap t h).choose else (v0, v0)
  have hf_inj : Set.InjOn f (H : Set Block13) := by
    intro t1 h1 t2 h2 heq
    have h1' : t1 ∈ H := mem_coe.mp h1; have h2' : t2 ∈ H := mem_coe.mp h2
    dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    by_contra hne
    let p := (hmap t1 h1').choose
    have hp_mem : p ∈ P1 ×ˢ P2 := (hmap t1 h1').choose_spec.1
    have hp1_t1 : p.1 ∈ t1 := (hmap t1 h1').choose_spec.2.1
    have hp2_t1 : p.2 ∈ t1 := (hmap t1 h1').choose_spec.2.2
    have hp1_t2 : p.1 ∈ t2 := by rw [show p.1 = (hmap t2 h2').choose.1 from congrArg Prod.fst heq]; exact (hmap t2 h2').choose_spec.2.1
    have hp2_t2 : p.2 ∈ t2 := by rw [show p.2 = (hmap t2 h2').choose.2 from congrArg Prod.snd heq]; exact (hmap t2 h2').choose_spec.2.2
    have hp_ne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hP12_disj (mem_product.mp hp_mem).1 (h ▸ (mem_product.mp hp_mem).2)
    have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
      insert_subset (mem_inter.mpr ⟨hp1_t1, hp1_t2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2_t1, hp2_t2⟩))
    have ht1L := (mem_filter.mp (show t1 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp h1').1)).1
    have ht2L := (mem_filter.mp (show t2 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp h2').1)).1
    have := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
    rw [card_pair hp_ne] at this; omega
  have himg_eq : H.image f = P1 ×ˢ P2 := eq_of_subset_of_card_le
    (fun p hp => by
      obtain ⟨t, htH, rfl⟩ := mem_image.mp hp
      dsimp only [f]; rw [dif_pos htH]; exact (hmap t htH).choose_spec.1)
    (by
      rw [card_image_of_injOn hf_inj, card_product, hP1, hP2]
      have hH4' : H.card = 4 := by convert hH4_c
      omega)
  intro x hx y hy
  obtain ⟨t, htH, hft⟩ := mem_image.mp (himg_eq.symm ▸ (show (x, y) ∈ P1 ×ˢ P2 from mem_product.mpr ⟨hx, hy⟩))
  dsimp only [f] at hft; rw [dif_pos htH] at hft
  have h1 : (hmap t htH).choose.1 = x := congrArg Prod.fst hft
  have h2 : (hmap t htH).choose.2 = y := congrArg Prod.snd hft
  exact ⟨t, htH, h1 ▸ (hmap t htH).choose_spec.2.1, h2 ▸ (hmap t htH).choose_spec.2.2⟩

/-- If `H4` (size 4, all cross-pairs of `c1 × c2`) is pairwise intersecting, then AT MOST ONE
`u ∈ T \ H4` intersects all 4 triples of `H4`. -/
lemma star5_H4_pasch_hit_le1 (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (h12 : c1 ≠ c2)
    (hH4_c : (T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)).card = 4)
    (hH4_pw : ∀ a ∈ T.filter (fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)),
      ∀ b ∈ T.filter (fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)), (a ∩ b).Nonempty) :
    ((T \ T.filter (fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2))).filter
      fun u => ∀ h ∈ T.filter (fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)), ¬ Disjoint u h).card ≤ 1 := by
  let H := T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)
  let P1 := (sOf c1).erase v0
  let P2 := (sOf c2).erase v0
  have hP1 : P1.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c1), hcard3 _ (hsOf_mem c1)]
  have hP2 : P2.card = 2 := by rw [card_erase_of_mem (hsOf_v0 c2), hcard3 _ (hsOf_mem c2)]
  have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hsub : ({v0, x} : Finset (Fin 13)) ⊆ sOf c1 ∩ sOf c2 :=
      insert_subset (mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have := (card_le_card hsub).trans (hlin _ (hsOf_mem c1) _ (hsOf_mem c2) (fun h => h12 (hsOf_inj h)))
    rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  obtain ⟨a1, a2, ha12, hP1_eq⟩ := card_eq_two.mp hP1
  obtain ⟨b1, b2, hb12, hP2_eq⟩ := card_eq_two.mp hP2
  have ha1P : a1 ∈ P1 := hP1_eq ▸ mem_insert_self a1 {a2}
  have ha2P : a2 ∈ P1 := hP1_eq ▸ mem_insert_of_mem (mem_singleton_self a2)
  have hb1P : b1 ∈ P2 := hP2_eq ▸ mem_insert_self b1 {b2}
  have hb2P : b2 ∈ P2 := hP2_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
  have hsurj := star5_H4_cross_surj L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12 hH4_c
  obtain ⟨t11, ht11H, ha1_11, hb1_11⟩ := hsurj a1 ha1P b1 hb1P
  obtain ⟨t12, ht12H, ha1_12, hb2_12⟩ := hsurj a1 ha1P b2 hb2P
  obtain ⟨t21, ht21H, ha2_21, hb1_21⟩ := hsurj a2 ha2P b1 hb1P
  obtain ⟨t22, ht22H, ha2_22, hb2_22⟩ := hsurj a2 ha2P b2 hb2P
  have ht11L := (mem_filter.mp (show t11 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht11H).1)).1
  have ht12L := (mem_filter.mp (show t12 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht12H).1)).1
  have ht21L := (mem_filter.mp (show t21 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht21H).1)).1
  have ht22L := (mem_filter.mp (show t22 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht22H).1)).1
  have hne_ab : ∀ x ∈ P1, ∀ y ∈ P2, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hP12_disj hx (h ▸ hy)
  obtain ⟨z1, hz1_eq⟩ := card_eq_one.mp (show ((t11.erase a1).erase b1).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(hne_ab a1 ha1P b1 hb1P).symm, hb1_11⟩), card_erase_of_mem ha1_11, hcard3 t11 ht11L])
  obtain ⟨z2, hz2_eq⟩ := card_eq_one.mp (show ((t12.erase a1).erase b2).card = 1 by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(hne_ab a1 ha1P b2 hb2P).symm, hb2_12⟩), card_erase_of_mem ha1_12, hcard3 t12 ht12L])
  have hz1_11 : z1 ∈ t11 := (mem_erase.mp (mem_erase.mp (hz1_eq ▸ mem_singleton_self z1)).2).2
  have hz2_12 : z2 ∈ t12 := (mem_erase.mp (mem_erase.mp (hz2_eq ▸ mem_singleton_self z2)).2).2
  have ht11_eq : t11 = {a1, b1, z1} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx; by_cases h1 : x = a1; exact Or.inl h1
      by_cases h2 : x = b1; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hz1_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    · rintro (rfl | rfl | rfl); exact ha1_11; exact hb1_11; exact hz1_11
  have ht12_eq : t12 = {a1, b2, z2} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx; by_cases h1 : x = a1; exact Or.inl h1
      by_cases h2 : x = b2; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (mem_singleton.mp (hz2_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    · rintro (rfl | rfl | rfl); exact ha1_12; exact hb2_12; exact hz2_12
  -- Show t22 = {a2, b2, z1} and t21 = {a2, b1, z2}!
  have ha1_n22 : a1 ∉ t22 := fun h => by
    have hne : t22 ≠ sOf c1 := fun h' => (mem_filter.mp (show t22 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht22H).1)).2 (h' ▸ hsOf_v0 c1)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨h, (mem_erase.mp ha1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2_22, (mem_erase.mp ha2P).2⟩)))).trans
      (hlin t22 ht22L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair ha12] at this; omega
  have hb1_n22 : b1 ∉ t22 := fun h => by
    have hne : t22 ≠ sOf c2 := fun h' => (mem_filter.mp (show t22 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht22H).1)).2 (h' ▸ hsOf_v0 c2)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨h, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb2_22, (mem_erase.mp hb2P).2⟩)))).trans
      (hlin t22 ht22L (sOf c2) (hsOf_mem c2) hne)
    rw [card_pair hb12] at this; omega
  have hz1_22 : z1 ∈ t22 := by
    obtain ⟨x, hx⟩ := hH4_pw t11 ht11H t22 ht22H
    have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
    rw [ht11_eq] at hx1; simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl | rfl; exact absurd hx2 ha1_n22; exact absurd hx2 hb1_n22; exact hx2
  have ha1_n21 : a1 ∉ t21 := fun h => by
    have hne : t21 ≠ sOf c1 := fun h' => (mem_filter.mp (show t21 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht21H).1)).2 (h' ▸ hsOf_v0 c1)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨h, (mem_erase.mp ha1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2_21, (mem_erase.mp ha2P).2⟩)))).trans
      (hlin t21 ht21L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair ha12] at this; omega
  have hb2_n21 : b2 ∉ t21 := fun h => by
    have hne : t21 ≠ sOf c2 := fun h' => (mem_filter.mp (show t21 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht21H).1)).2 (h' ▸ hsOf_v0 c2)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb1_21, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, (mem_erase.mp hb2P).2⟩)))).trans
      (hlin t21 ht21L (sOf c2) (hsOf_mem c2) hne)
    rw [card_pair hb12] at this; omega
  have hz2_21 : z2 ∈ t21 := by
    obtain ⟨x, hx⟩ := hH4_pw t12 ht12H t21 ht21H
    have hx1 := (mem_inter.mp hx).1; have hx2 := (mem_inter.mp hx).2
    rw [ht12_eq] at hx1; simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl | rfl; exact absurd hx2 ha1_n21; exact absurd hx2 hb2_n21; exact hx2
  have hz1_ne_a2 : z1 ≠ a2 := fun h => by rw [h] at hz1_11; exact ha1_n22 (by
    have hne : t11 ≠ sOf c1 := fun h' => (mem_filter.mp (show t11 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht11H).1)).2 (h' ▸ hsOf_v0 c1)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha1_11, (mem_erase.mp ha1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1_11, (mem_erase.mp ha2P).2⟩)))).trans
      (hlin t11 ht11L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair ha12] at this; omega)
  have hz1_ne_b2 : z1 ≠ b2 := fun h => by rw [h] at hz1_11; exact hb1_n22 (by
    have hne : t11 ≠ sOf c2 := fun h' => (mem_filter.mp (show t11 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht11H).1)).2 (h' ▸ hsOf_v0 c2)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb1_11, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1_11, (mem_erase.mp hb2P).2⟩)))).trans
      (hlin t11 ht11L (sOf c2) (hsOf_mem c2) hne)
    rw [card_pair hb12] at this; omega)
  have hz2_ne_a2 : z2 ≠ a2 := fun h => by rw [h] at hz2_12; exact ha1_n21 (by
    have hne : t12 ≠ sOf c1 := fun h' => (mem_filter.mp (show t12 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht12H).1)).2 (h' ▸ hsOf_v0 c1)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha1_12, (mem_erase.mp ha1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz2_12, (mem_erase.mp ha2P).2⟩)))).trans
      (hlin t12 ht12L (sOf c1) (hsOf_mem c1) hne)
    rw [card_pair ha12] at this; omega)
  have hz2_ne_b1 : z2 ≠ b1 := fun h => by rw [h] at hz2_12; exact hb2_n21 (by
    have hne : t12 ≠ sOf c2 := fun h' => (mem_filter.mp (show t12 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht12H).1)).2 (h' ▸ hsOf_v0 c2)
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨hz2_12, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb2_12, (mem_erase.mp hb2P).2⟩)))).trans
      (hlin t12 ht12L (sOf c2) (hsOf_mem c2) hne)
    rw [card_pair hb12] at this; omega)
  have ht22_eq : t22 = {a2, b2, z1} := (eq_of_subset_of_card_le
    (insert_subset ha2_22 (insert_subset hb2_22 (singleton_subset_iff.mpr hz1_22)))
    (by rw [card_insert_of_notMem (by simp [hne_ab a2 ha2P b2 hb2P, hz1_ne_a2.symm]), card_pair hz1_ne_b2.symm, hcard3 t22 ht22L])).symm
  have ht21_eq : t21 = {a2, b1, z2} := (eq_of_subset_of_card_le
    (insert_subset ha2_21 (insert_subset hb1_21 (singleton_subset_iff.mpr hz2_21)))
    (by rw [card_insert_of_notMem (by simp [hne_ab a2 ha2P b1 hb1P, hz2_ne_a2.symm]), card_pair hz2_ne_b1.symm, hcard3 t21 ht21L])).symm
  have hz12 : z1 ≠ z2 := fun h => by
    have ht11_ne12 : t11 ≠ t12 := fun h' => hb2_n21 (by
      have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb1_11, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h' ▸ hb2_12, (mem_erase.mp hb2P).2⟩)))).trans
        (hlin t11 ht11L (sOf c2) (hsOf_mem c2) (fun heq => (mem_filter.mp (show t11 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht11H).1)).2 (heq ▸ hsOf_v0 c2)))
      rw [card_pair hb12] at this; omega)
    have hz1_ne_a1 : z1 ≠ a1 := (mem_erase.mp (mem_erase.mp (hz1_eq ▸ mem_singleton_self z1)).2).1
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha1_11, ha1_12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1_11, h ▸ hz2_12⟩)))).trans
      (hlin t11 ht11L t12 ht12L ht11_ne12)
    rw [card_pair hz1_ne_a1.symm] at this; omega
  -- Now EVERY u ∈ (T \ H) hitting all 4 of H must avoid {a1, a2, b1, b2} -> contains {z1, z2}!
  have hz12_in_u : ∀ u ∈ (T \ H).filter (fun u => ∀ h ∈ H, ¬ Disjoint u h), z1 ∈ u ∧ z2 ∈ u := fun u hu => by
    have huT := (mem_sdiff.mp (mem_filter.mp hu).1).1
    have hunH := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have huL := (mem_filter.mp (show u ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ huT)).1
    have huv0 := (mem_filter.mp (show u ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ huT)).2
    have huhit := (mem_filter.mp hu).2
    have hu_na1 : a1 ∉ u := fun ha => by
      obtain ⟨y, hyu, hy22⟩ := not_disjoint_iff.mp (huhit t22 ht22H)
      rw [ht22_eq] at hy22; simp only [mem_insert, mem_singleton] at hy22
      rcases hy22 with hy1 | hy2 | hy3
      · have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha, (mem_erase.mp ha1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1 ▸ hyu, (mem_erase.mp ha2P).2⟩)))).trans
          (hlin u huL (sOf c1) (hsOf_mem c1) (fun h => huv0 (h ▸ hsOf_v0 c1)))
        rw [card_pair ha12] at this; omega
      · have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha, ha1_12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2 ▸ hyu, hb2_12⟩)))).trans
          (hlin u huL t12 ht12L (fun h => hunH (h ▸ ht12H)))
        rw [card_pair (hne_ab a1 ha1P b2 hb2P)] at this; omega
      · have hz1_ne_a1 : z1 ≠ a1 := (mem_erase.mp (mem_erase.mp (hz1_eq ▸ mem_singleton_self z1)).2).1
        have := (card_le_card (insert_subset (mem_inter.mpr ⟨ha, ha1_11⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hz1_11⟩)))).trans
          (hlin u huL t11 ht11L (fun h => hunH (h ▸ ht11H)))
        rw [card_pair hz1_ne_a1.symm] at this; omega
    have hu_nb1 : b1 ∉ u := fun hb => by
      obtain ⟨y, hyu, hy22⟩ := not_disjoint_iff.mp (huhit t22 ht22H)
      rw [ht22_eq] at hy22; simp only [mem_insert, mem_singleton] at hy22
      rcases hy22 with hy1 | hy2 | hy3
      · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb, hb1_21⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1 ▸ hyu, ha2_21⟩)))).trans
          (hlin u huL t21 ht21L (fun h => hunH (h ▸ ht21H)))
        rw [card_pair (hne_ab a2 ha2P b1 hb1P).symm] at this; omega
      · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb, (mem_erase.mp hb1P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy2 ▸ hyu, (mem_erase.mp hb2P).2⟩)))).trans
          (hlin u huL (sOf c2) (hsOf_mem c2) (fun h => huv0 (h ▸ hsOf_v0 c2)))
        rw [card_pair hb12] at this; omega
      · have hz1_ne_b1 : z1 ≠ b1 := (mem_erase.mp (hz1_eq ▸ mem_singleton_self z1)).1
        have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb, hb1_11⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hz1_11⟩)))).trans
          (hlin u huL t11 ht11L (fun h => hunH (h ▸ ht11H)))
        rw [card_pair hz1_ne_b1.symm] at this; omega
    have hu_nb2 : b2 ∉ u := fun hb => by
      obtain ⟨y, hyu, hy21⟩ := not_disjoint_iff.mp (huhit t21 ht21H)
      rw [ht21_eq] at hy21; simp only [mem_insert, mem_singleton] at hy21
      rcases hy21 with hy1 | hy2 | hy3
      · have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb, hb2_22⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1 ▸ hyu, ha2_22⟩)))).trans
          (hlin u huL t22 ht22L (fun h => hunH (h ▸ ht22H)))
        rw [card_pair (hne_ab a2 ha2P b2 hb2P).symm] at this; omega
      · exact hu_nb1 (hy2 ▸ hyu)
      · have hz2_ne_b2 : z2 ≠ b2 := (mem_erase.mp (hz2_eq ▸ mem_singleton_self z2)).1
        have := (card_le_card (insert_subset (mem_inter.mpr ⟨hb, hb2_12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy3 ▸ hyu, hz2_12⟩)))).trans
          (hlin u huL t12 ht12L (fun h => hunH (h ▸ ht12H)))
        rw [card_pair hz2_ne_b2.symm] at this; omega
    have hz1u : z1 ∈ u := by
      obtain ⟨y, hyu, hy11⟩ := not_disjoint_iff.mp (huhit t11 ht11H)
      rw [ht11_eq] at hy11; simp only [mem_insert, mem_singleton] at hy11
      rcases hy11 with rfl | rfl | rfl; exact absurd hyu hu_na1; exact absurd hyu hu_nb1; exact hyu
    have hz2u : z2 ∈ u := by
      obtain ⟨y, hyu, hy12⟩ := not_disjoint_iff.mp (huhit t12 ht12H)
      rw [ht12_eq] at hy12; simp only [mem_insert, mem_singleton] at hy12
      rcases hy12 with rfl | rfl | rfl; exact absurd hyu hu_na1; exact absurd hyu hu_nb2; exact hyu
    exact ⟨hz1u, hz2u⟩
  exact card_le_one.mpr fun u1 hu1 u2 hu2 => by
    by_contra hne
    have h1 := hz12_in_u u1 hu1; have h2 := hz12_in_u u2 hu2
    have hu1L := (mem_filter.mp (show u1 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_sdiff.mp (mem_filter.mp hu1).1).1)).1
    have hu2L := (mem_filter.mp (show u2 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_sdiff.mp (mem_filter.mp hu2).1).1)).1
    have := (card_le_card (insert_subset (mem_inter.mpr ⟨h1.1, h2.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1.2, h2.2⟩)))).trans
      (hlin u1 hu1L u2 hu2L hne)
    rw [card_pair hz12] at this; omega

/-!
# Complete `|T| = 7` Star-5 Coloring Theorem (`h2_color_7d.lean`)

Proves `exists_star5_bal6_7`: every `|L_3| = 12` (`|T| = 7`) configuration with `d_3(v0) = 5`,
`¬ K_7`, `¬ 3STAR` admits either a `(2,2,2,2,2,2)` or `(3,2,2,2,2,1)` star-preserving 6-coloring.
-/




set_option maxHeartbeats 1200000 in
lemma exists_star5_bal6_7 (L3 : Finset Block13)
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (hno3s : ∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (T : Finset Block13) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT7 : T.card = 7) :
    ∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 5, sOf c ⊆ S ⟨c.1, by omega⟩) ∧
      v0 ∉ S 5 ∧
      ((∀ c : Fin 6, (S c).card ≤ 6) ∨
        (∃ c0 : Fin 5, (S ⟨c0.1, by omega⟩).card ≤ 9 ∧ (S 5).card = 3 ∧
          ∀ c : Fin 5, c ≠ c0 → (S ⟨c.1, by omega⟩).card ≤ 6)) := by
  let NT1 : Fin 5 → Finset Block13 := fun c => T.filter fun t => Disjoint t (sOf c)
  let NT2 : Fin 5 → Fin 5 → Finset Block13 := fun c1 c2 => T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)
  let NT : Finset (Fin 5) → Finset Block13 := fun C => T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)
  let Hit3 : Finset (Fin 5) → Finset Block13 := fun C => T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)
  let Hit2 : Fin 5 → Fin 5 → Finset Block13 := fun c1 c2 => T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2)
  have hNT1_ge1 : ∀ c : Fin 5, 1 ≤ (NT1 c).card := fun c =>
    star5_NT1_ge1 L3 v0 sOf hsOf_mem hsOf_v0 hno3s T hT_def c
  have hNT2_ge3 : ∀ c1 c2 : Fin 5, c1 ≠ c2 → 3 ≤ (NT2 c1 c2).card := fun c1 c2 h12 => by
    have h := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12
    rw [hT7] at h; exact h
  have hHit2_sp : ∀ c1 c2 : Fin 5, (NT2 c1 c2).card + (Hit2 c1 c2).card = 7 := fun c1 c2 => by
    have hsp := card_filter_add_card_filter_not (s := T) (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))
    have hEq : (T.filter fun t => ¬ (Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))) = Hit2 c1 c2 := by
      ext t; simp only [Hit2, mem_filter, not_or]
    rw [hEq, hT7] at hsp; exact hsp
  have hHit3_sp : ∀ C : Finset (Fin 5), (NT C).card + (Hit3 C).card = 7 := fun C => by
    have hsp := card_filter_add_card_filter_not (s := T) (fun t => ∃ c ∈ C, Disjoint t (sOf c))
    have hEq : (T.filter fun t => ¬ ∃ c ∈ C, Disjoint t (sOf c)) = Hit3 C := by
      ext t; simp only [Hit3, mem_filter, not_exists, not_and]
    rw [hEq, hT7] at hsp; exact hsp
  have hHit3_le3 : ∀ C : Finset (Fin 5), C.card = 3 → (Hit3 C).card ≤ 3 := fun C hC3 =>
    star5_hit3_le3 L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3
  have hHit3_disj : ∀ C1 C2 : Finset (Fin 5), C1.card = 3 → C2.card = 3 → C1 ≠ C2 → Disjoint (Hit3 C1) (Hit3 C2) :=
    fun C1 C2 h1 h2 hne => Finset.disjoint_left.mpr fun t ht1 ht2 => by
      have htT := (mem_filter.mp ht1).1
      have hge4 : 4 ≤ (C1 ∪ C2).card := by
        by_contra hlt; push Not at hlt
        have hEq1 : C1 ∪ C2 = C1 := (eq_of_subset_of_card_le subset_union_left (by omega)).symm
        have hEq2 : C1 ∪ C2 = C2 := (eq_of_subset_of_card_le subset_union_right (by omega)).symm
        exact hne (hEq1.symm.trans hEq2)
      have hm := (star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def (C1 ∪ C2) hge4).symm ▸ htT
      obtain ⟨c, hcU, hdj⟩ := (mem_filter.mp hm).2
      rcases mem_union.mp hcU with hc1 | hc2
      · exact (mem_filter.mp ht1).2 c hc1 hdj
      · exact (mem_filter.mp ht2).2 c hc2 hdj
  -- Helper: if t ∈ Hit3 C (|C| = 3) and c ∉ C, then Hit3 C ⊆ NT1 c (since every t' ∈ Hit3 C has avail5 = univ \ C)!
  have hHit3_sub_NT1 : ∀ C : Finset (Fin 5), C.card = 3 → ∀ c ∉ C, Hit3 C ⊆ NT1 c := fun C hC3 c hc t ht => by
    have htT := (mem_filter.mp ht).1
    have htL := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ htT)).2
    have hav := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj t htL htv0
    have hsub : (Finset.univ.filter fun c' : Fin 5 => Disjoint t (sOf c')) ⊆ Finset.univ \ C := fun c' hc' =>
      mem_sdiff.mpr ⟨mem_univ c', fun hcC => (mem_filter.mp ht).2 c' hcC (mem_filter.mp hc').2⟩
    have hEq : (Finset.univ.filter fun c' : Fin 5 => Disjoint t (sOf c')) = Finset.univ \ C :=
      eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, hC3]; exact hav)
    exact mem_filter.mpr ⟨htT, (mem_filter.mp (show c ∈ Finset.univ.filter (fun c' : Fin 5 => Disjoint t (sOf c')) from
      hEq.symm ▸ mem_sdiff.mpr ⟨mem_univ c, hc⟩)).2⟩
  -- Branch 1 & 2: Does there exist a 3-clone C0 (|C0| = 3, |Hit3 C0| = 3)?
  by_cases h3cl : ∃ C0 : Finset (Fin 5), C0.card = 3 ∧ (Hit3 C0).card = 3
  · obtain ⟨C0, hC0_3, hK0_3⟩ := h3cl
    by_cases h2nd : ∃ C1 : Finset (Fin 5), C1.card = 3 ∧ C1 ≠ C0 ∧ (Hit3 C1).card = 3
    · -- Branch 1: TWO distinct 3-clones K0 = Hit3 C0, K1 = Hit3 C1 (pairwise disjoint)!
      obtain ⟨C1, hC1_3, hC10, hK1_3⟩ := h2nd
      have hK01_disj : Disjoint (Hit3 C0) (Hit3 C1) := hHit3_disj C0 C1 hC0_3 hC1_3 hC10.symm
      obtain ⟨k0, hk0⟩ := card_pos.mp (by omega : 0 < (Hit3 C0).card)
      have hk0_sd : k0 ∈ T \ Hit3 C1 := mem_sdiff.mpr ⟨(mem_filter.mp hk0).1, Finset.disjoint_left.mp hK01_disj hk0⟩
      obtain ⟨k1, hk1, hdj01⟩ := star5_3clone_disj L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C1 hC1_3 (Hit3 C1) rfl hK1_3 k0 hk0_sd
      have hk01 : k0 ≠ k1 := fun h => Finset.disjoint_left.mp hK01_disj hk0 (h ▸ hk1)
      have hk0T : k0 ∈ T := (mem_filter.mp hk0).1
      have hk1T : k1 ∈ T := (mem_filter.mp hk1).1
      obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
        k0 k1 hk0T hk1T hk01 hdj01
        (fun c hsub => by
          by_cases hc0 : c ∈ C0
          · by_cases hc1 : c ∈ C1
            · obtain ⟨t, ht⟩ := card_pos.mp (hNT1_ge1 c)
              have ht_ab := hsub ht; simp only [mem_insert, mem_singleton] at ht_ab
              rcases ht_ab with rfl | rfl
              · exact (mem_filter.mp hk0).2 c hc0 (mem_filter.mp ht).2
              · exact (mem_filter.mp hk1).2 c hc1 (mem_filter.mp ht).2
            · have := (card_le_card (hHit3_sub_NT1 C1 hC1_3 c hc1)).trans (card_le_card hsub)
              rw [hK1_3, card_pair hk01] at this; omega
          · have := (card_le_card (hHit3_sub_NT1 C0 hC0_3 c hc0)).trans (card_le_card hsub)
            rw [hK0_3, card_pair hk01] at this; omega)
        (fun c1 c2 _ h3 hsub => by
          have hk0_m : k0 ∈ NT2 c1 c2 := hsub (mem_insert_self k0 {k1})
          have hk1_m : k1 ∈ NT2 c1 c2 := hsub (mem_insert_of_mem (mem_singleton_self k1))
          have hsub0 : Hit3 C0 ⊆ NT2 c1 c2 := by
            rcases (mem_filter.mp hk0_m).2 with h1 | h2
            · exact (hHit3_sub_NT1 C0 hC0_3 c1 (fun hc => (mem_filter.mp hk0).2 c1 hc h1)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inl (mem_filter.mp ht).2⟩)
            · exact (hHit3_sub_NT1 C0 hC0_3 c2 (fun hc => (mem_filter.mp hk0).2 c2 hc h2)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inr (mem_filter.mp ht).2⟩)
          have hsub1 : Hit3 C1 ⊆ NT2 c1 c2 := by
            rcases (mem_filter.mp hk1_m).2 with h1 | h2
            · exact (hHit3_sub_NT1 C1 hC1_3 c1 (fun hc => (mem_filter.mp hk1).2 c1 hc h1)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inl (mem_filter.mp ht).2⟩)
            · exact (hHit3_sub_NT1 C1 hC1_3 c2 (fun hc => (mem_filter.mp hk1).2 c2 hc h2)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inr (mem_filter.mp ht).2⟩)
          have := card_le_card (union_subset hsub0 hsub1)
          rw [card_union_of_disjoint hK01_disj, hK0_3, hK1_3] at this
          change 6 ≤ (NT2 c1 c2).card at this; change (NT2 c1 c2).card = 3 at h3; omega)
        (fun C hC3 h4 hsub => by
          by_cases hCC0 : C = C0
          · subst hCC0; obtain ⟨c, hcC, hdj⟩ := (mem_filter.mp (hsub (mem_insert_self k0 {k1}))).2
            exact (mem_filter.mp hk0).2 c hcC hdj
          · by_cases hCC1 : C = C1
            · subst hCC1; obtain ⟨c, hcC, hdj⟩ := (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self k1)))).2
              exact (mem_filter.mp hk1).2 c hcC hdj
            · have hK_c3 : (Hit3 C).card = 3 := by have := hHit3_sp C; change (NT C).card = 4 at h4; omega
              have hd0 := hHit3_disj C C0 hC3 hC0_3 hCC0
              have hd1 := hHit3_disj C C1 hC3 hC1_3 hCC1
              have hle7 : (Hit3 C ∪ (Hit3 C0 ∪ Hit3 C1)).card ≤ 7 := (card_le_card (union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))).trans (le_of_eq hT7)
              rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd0, hd1⟩), card_union_of_disjoint hK01_disj, hK_c3, hK0_3, hK1_3] at hle7; omega)
      exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
    · -- Branch 2: UNIQUE 3-clone K0 = Hit3 C0! |T \ K0| = 4 > 3 = |C0|!
      push Not at h2nd
      let Rem4 := T \ Hit3 C0
      have hRem4_c : Rem4.card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hT7, hK0_3]
      let BadU := Rem4.filter fun u => ∃ c ∈ C0, NT1 c = {u}
      have hBadU_le3 : BadU.card ≤ 3 := by
        have hmap : ∀ u ∈ BadU, ∃ c ∈ C0, NT1 c = {u} := fun u hu => (mem_filter.mp hu).2
        have hle := card_le_card_of_injOn (fun u => if h : u ∈ BadU then (hmap u h).choose else 0)
          (fun u hu => by have hu' : u ∈ BadU := mem_coe.mp hu; dsimp only; rw [dif_pos hu']; exact mem_coe.mpr (hmap u hu').choose_spec.1)
          (fun u1 h1 u2 h2 heq => by
            have h1' : u1 ∈ BadU := mem_coe.mp h1; have h2' : u2 ∈ BadU := mem_coe.mp h2
            dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
            have h1e := (hmap u1 h1').choose_spec.2
            have h2e := (hmap u2 h2').choose_spec.2
            rw [← heq] at h2e
            exact mem_singleton.mp (h2e ▸ h1e.symm ▸ mem_singleton_self u1))
        rw [hC0_3] at hle; exact hle
      have hBadU_sub : BadU ⊆ Rem4 := filter_subset _ _
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_sdiff_of_subset hBadU_sub, hRem4_c]; omega : 0 < (Rem4 \ BadU).card)
      have huR : u ∈ Rem4 := (mem_sdiff.mp hu).1
      have huT : u ∈ T := (mem_sdiff.mp huR).1
      have hu_nK0 : u ∉ Hit3 C0 := (mem_sdiff.mp huR).2
      have hu_nBad : ∀ c ∈ C0, NT1 c ≠ {u} := fun c hc heq => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huR, c, hc, heq⟩)
      obtain ⟨k0, hk0, hdj_uk⟩ := star5_3clone_disj L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C0 hC0_3 (Hit3 C0) rfl hK0_3 u huR
      have hk0T : k0 ∈ T := (mem_filter.mp hk0).1
      have huk_ne : u ≠ k0 := fun h => hu_nK0 (h ▸ hk0)
      obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
        u k0 huT hk0T huk_ne hdj_uk
        (fun c hsub => by
          by_cases hc0 : c ∈ C0
          · have hsub_u : NT1 c ⊆ {u} := fun t ht => by
              have hm := hsub ht; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact mem_singleton_self t
              exact absurd (mem_filter.mp ht).2 ((mem_filter.mp hk0).2 c hc0)
            have hEq : NT1 c = {u} := eq_of_subset_of_card_le hsub_u (by rw [card_singleton]; exact hNT1_ge1 c)
            exact hu_nBad c hc0 hEq
          · have := (card_le_card (hHit3_sub_NT1 C0 hC0_3 c hc0)).trans (card_le_card hsub)
            rw [hK0_3, card_pair huk_ne] at this; omega)
        (fun c1 c2 _ h3 hsub => by
          have hk0_m : k0 ∈ NT2 c1 c2 := hsub (mem_insert_of_mem (mem_singleton_self k0))
          have hu_m : u ∈ NT2 c1 c2 := hsub (mem_insert_self u {k0})
          have hsub0 : Hit3 C0 ⊆ NT2 c1 c2 := by
            rcases (mem_filter.mp hk0_m).2 with h1 | h2
            · exact (hHit3_sub_NT1 C0 hC0_3 c1 (fun hc => (mem_filter.mp hk0).2 c1 hc h1)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inl (mem_filter.mp ht).2⟩)
            · exact (hHit3_sub_NT1 C0 hC0_3 c2 (fun hc => (mem_filter.mp hk0).2 c2 hc h2)).trans (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, Or.inr (mem_filter.mp ht).2⟩)
          have := card_le_card (insert_subset hu_m hsub0)
          rw [card_insert_of_notMem hu_nK0, hK0_3] at this
          change 4 ≤ (NT2 c1 c2).card at this; change (NT2 c1 c2).card = 3 at h3; omega)
        (fun C hC3 h4 hsub => by
          by_cases hCC0 : C = C0
          · subst hCC0; obtain ⟨c, hcC, hdj⟩ := (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self k0)))).2
            exact (mem_filter.mp hk0).2 c hcC hdj
          · have hK_c3 : (Hit3 C).card = 3 := by have := hHit3_sp C; change (NT C).card = 4 at h4; omega
            exact h2nd C hC3 hCC0 hK_c3)
      exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
  · -- NO 3-CLONES!
    push Not at h3cl
    have hno3cl : ∀ C : Finset (Fin 5), C.card = 3 → (Hit3 C).card ≤ 2 := fun C hC3 => by
      have hle := hHit3_le3 C hC3; have hne := h3cl C hC3; omega
    have hbad3_triv : ∀ a b : Block13, ∀ C : Finset (Fin 5), C.card = 3 → (NT C).card = 4 → ¬ ({a, b} ⊆ NT C) := fun _ _ C hC3 h4 _ => by
      have := hHit3_sp C; have := hno3cl C hC3; omega
    -- Branch 3: Does some c0 : Fin 5 have NT1 c0 = {a, b} disjoint?
    by_cases hc0p : ∃ c0 : Fin 5, ∃ a b : Block13, a ≠ b ∧ Disjoint a b ∧ NT1 c0 = {a, b}
    · obtain ⟨c0, a, b, hab, hdj, hNT0⟩ := hc0p
      obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS5, hSother, hSc0⟩ :=
        star5_coloring_of_c0_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7 c0 a b hab hdj hNT0
      exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inr ⟨c0, hSc0, hS5, hSother⟩⟩
    · -- Branch 4: No 3-clones AND no c0 with NT1 c0 = {a, b} disjoint!
      push Not at hc0p
      -- Forced set F = {t ∈ T | ∃ c, NT1 c = {t}} has card ≤ 1 (since |NT2 c1 c2| >= 3)!
      let F := T.filter fun t => ∃ c : Fin 5, NT1 c = {t}
      have hF_le1 : F.card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
        obtain ⟨c1, hc1⟩ := (mem_filter.mp h1).2
        obtain ⟨c2, hc2⟩ := (mem_filter.mp h2).2
        by_cases h12 : c1 = c2
        · subst h12; exact mem_singleton.mp (hc2 ▸ hc1.symm ▸ mem_singleton_self t1)
        · exfalso
          have hsub' : NT2 c1 c2 ⊆ {t1, t2} := fun t ht => by
            rcases (mem_filter.mp ht).2 with hd1 | hd2
            · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hc1 ▸ mem_filter.mpr ⟨(mem_filter.mp ht).1, hd1⟩)))
            · exact mem_insert.mpr (Or.inr (hc2 ▸ mem_filter.mpr ⟨(mem_filter.mp ht).1, hd2⟩))
          have := (hNT2_ge3 c1 c2 h12).trans (card_le_card hsub')
          have hle2 : ({t1, t2} : Finset Block13).card ≤ 2 := card_le_two
          omega
      have hbad1_of_nF : ∀ a b : Block13, a ∈ T \ F → b ∈ T \ F → a ≠ b → Disjoint a b →
          ∀ c : Fin 5, ¬ NT1 c ⊆ {a, b} := fun a b ha hb hab hdj c hsub => by
        have h1 := hNT1_ge1 c
        have hle2 : (NT1 c).card ≤ 2 := (card_le_card hsub).trans (by rw [card_pair hab])
        by_cases hc1 : (NT1 c).card = 1
        · obtain ⟨t, ht_eq⟩ := card_eq_one.mp hc1
          have htm := hsub (ht_eq.symm ▸ mem_singleton_self t)
          simp only [mem_insert, mem_singleton] at htm
          rcases htm with rfl | rfl
          · exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, c, ht_eq⟩)
          · exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, c, ht_eq⟩)
        · have hc2 : (NT1 c).card = 2 := by omega
          have hEq : NT1 c = {a, b} := eq_of_subset_of_card_le hsub (by rw [card_pair hab, hc2])
          exact hc0p c a b hab hdj hEq
      -- Crucial helper: for ANY Bad2 pair {c1, c2} (|NT2 c1 c2| = 3, |Hit2 c1 c2| = 4), F ⊆ NT2 c1 c2!
      have hF_sub_Bad2 : ∀ c1 c2 : Fin 5, c1 ≠ c2 → (NT2 c1 c2).card = 3 → F ⊆ NT2 c1 c2 := fun c1 c2 h12 h3 t ht => by
        obtain ⟨c0, hc0⟩ := (mem_filter.mp ht).2
        have hH4 : (Hit2 c1 c2).card = 4 := by have := hHit2_sp c1 c2; omega
        by_contra hnNT
        have htH : t ∈ Hit2 c1 c2 := by
          have htT := (mem_filter.mp ht).1
          have hnot : ¬ (Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)) := fun h => hnNT (mem_filter.mpr ⟨htT, h⟩)
          rw [not_or] at hnot; exact mem_filter.mpr ⟨htT, hnot⟩
        have hc0_ne1 : c0 ≠ c1 := fun h => (mem_filter.mp htH).2.1 (h ▸ (mem_filter.mp (show t ∈ NT1 c0 from hc0.symm ▸ mem_singleton_self t)).2)
        have hc0_ne2 : c0 ≠ c2 := fun h => (mem_filter.mp htH).2.2 (h ▸ (mem_filter.mp (show t ∈ NT1 c0 from hc0.symm ▸ mem_singleton_self t)).2)
        have hC3 : ({c0, c1, c2} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hc0_ne1, hc0_ne2]), card_pair h12]
        have hsub3 : (Hit2 c1 c2).erase t ⊆ Hit3 {c0, c1, c2} := fun x hx => by
          have hxne := (mem_erase.mp hx).1; have hxH := (mem_erase.mp hx).2
          refine mem_filter.mpr ⟨(mem_filter.mp hxH).1, fun c hc => ?_⟩
          simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · intro hdj; exact hxne (mem_singleton.mp (hc0 ▸ mem_filter.mpr ⟨(mem_filter.mp hxH).1, hdj⟩))
          · exact (mem_filter.mp hxH).2.1
          · exact (mem_filter.mp hxH).2.2
        have := (card_le_card hsub3).trans (hno3cl {c0, c1, c2} hC3)
        rw [card_erase_of_mem htH, hH4] at this; omega
      -- Now split on whether ANY Bad2 pair exists!
      by_cases hExBad2 : ∃ c1 c2 : Fin 5, c1 ≠ c2 ∧ (NT2 c1 c2).card = 3
      · obtain ⟨c1, c2, h12, hBad12⟩ := hExBad2
        have hH12_4 : (Hit2 c1 c2).card = 4 := by have := hHit2_sp c1 c2; omega
        -- Check whether a SECOND distinct Bad2 pair exists!
        by_cases hEx2nd : ∃ d1 d2 : Fin 5, d1 ≠ d2 ∧ ({d1, d2} : Finset (Fin 5)) ≠ {c1, c2} ∧ (NT2 d1 d2).card = 3
        · -- Subcase 4c: TWO distinct Bad2 pairs! They MUST share a color c0!
          obtain ⟨d1, d2, hd12, hne_pair, hBad_d⟩ := hEx2nd
          have hHd_4 : (Hit2 d1 d2).card = 4 := by have := hHit2_sp d1 d2; omega
          have hinter_ne : (({c1, c2} : Finset (Fin 5)) ∩ {d1, d2}).Nonempty := by
            by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
            have hdj : Disjoint ({c1, c2} : Finset (Fin 5)) {d1, d2} := disjoint_iff_inter_eq_empty.mpr hemp
            have h4 : ({c1, c2} ∪ {d1, d2} : Finset (Fin 5)).card = 4 := by rw [card_union_of_disjoint hdj, card_pair h12, card_pair hd12]
            have hdisjH : Disjoint (Hit2 c1 c2) (Hit2 d1 d2) := Finset.disjoint_left.mpr fun t h1 h2 => by
              have hm := (star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def ({c1, c2} ∪ {d1, d2}) (by omega)).symm ▸ (mem_filter.mp h1).1
              obtain ⟨c, hcU, hdj'⟩ := (mem_filter.mp hm).2
              simp only [mem_union, mem_insert, mem_singleton] at hcU
              rcases hcU with (rfl | rfl) | (rfl | rfl)
              · exact (mem_filter.mp h1).2.1 hdj'
              · exact (mem_filter.mp h1).2.2 hdj'
              · exact (mem_filter.mp h2).2.1 hdj'
              · exact (mem_filter.mp h2).2.2 hdj'
            have := card_le_card (union_subset (filter_subset _ _ : Hit2 c1 c2 ⊆ T) (filter_subset _ _ : Hit2 d1 d2 ⊆ T))
            rw [card_union_of_disjoint hdisjH, hH12_4, hHd_4, hT7] at this; omega
          -- Normalize to C1 = {c0, ca}, C2 = {c0, cb} with c0, ca, cb pairwise distinct!
          obtain ⟨c0, hc0_in⟩ := hinter_ne
          have hc0_12 := (mem_inter.mp hc0_in).1; have hc0_d := (mem_inter.mp hc0_in).2
          obtain ⟨ca, hca_eq⟩ := card_eq_one.mp (show (({c1, c2} : Finset (Fin 5)).erase c0).card = 1 by rw [card_erase_of_mem hc0_12, card_pair h12])
          obtain ⟨cb, hcb_eq⟩ := card_eq_one.mp (show (({d1, d2} : Finset (Fin 5)).erase c0).card = 1 by rw [card_erase_of_mem hc0_d, card_pair hd12])
          have hca_ne0 : ca ≠ c0 := (mem_erase.mp (hca_eq ▸ mem_singleton_self ca)).1
          have hcb_ne0 : cb ≠ c0 := (mem_erase.mp (hcb_eq ▸ mem_singleton_self cb)).1
          have hpair1_eq : ({c1, c2} : Finset (Fin 5)) = {c0, ca} := by
            rw [← insert_erase hc0_12, hca_eq]
          have hpair2_eq : ({d1, d2} : Finset (Fin 5)) = {c0, cb} := by
            rw [← insert_erase hc0_d, hcb_eq]
          have hcab : ca ≠ cb := fun h => hne_pair (hpair2_eq.trans (h.symm ▸ hpair1_eq.symm))
          have hNT_0a : (NT2 c0 ca).card = 3 := by
            have hEq : NT2 c0 ca = NT2 c1 c2 := by
              ext t; simp only [NT2, mem_filter]
              have hiff : ∀ x, (x = c0 ∨ x = ca) ↔ (x = c1 ∨ x = c2) := fun x => by
                simpa only [mem_insert, mem_singleton] using (Finset.ext_iff.mp hpair1_eq.symm x)
              constructor <;> rintro ⟨ht, h⟩ <;> refine ⟨ht, ?_⟩
              · rcases h with h' | h'; rcases (hiff c0).mp (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff ca).mp (Or.inr rfl) with rfl | rfl <;> simp [h']
              · rcases h with h' | h'; rcases (hiff c1).mpr (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff c2).mpr (Or.inr rfl) with rfl | rfl <;> simp [h']
            rw [hEq, hBad12]
          have hNT_0b : (NT2 c0 cb).card = 3 := by
            have hEq : NT2 c0 cb = NT2 d1 d2 := by
              ext t; simp only [NT2, mem_filter]
              have hiff : ∀ x, (x = c0 ∨ x = cb) ↔ (x = d1 ∨ x = d2) := fun x => by
                simpa only [mem_insert, mem_singleton] using (Finset.ext_iff.mp hpair2_eq.symm x)
              constructor <;> rintro ⟨ht, h⟩ <;> refine ⟨ht, ?_⟩
              · rcases h with h' | h'; rcases (hiff c0).mp (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff cb).mp (Or.inr rfl) with rfl | rfl <;> simp [h']
              · rcases h with h' | h'; rcases (hiff d1).mpr (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff d2).mpr (Or.inr rfl) with rfl | rfl <;> simp [h']
            rw [hEq, hBad_d]
          have hH0a_4 : (Hit2 c0 ca).card = 4 := by have := hHit2_sp c0 ca; omega
          have hH0b_4 : (Hit2 c0 cb).card = 4 := by have := hHit2_sp c0 cb; omega
          -- Helper: NO triangle of Bad2 pairs (3*(4-m) <= 7-m -> m >= 3, contra no 3-clone)!
          have hno_tri : (NT2 ca cb).card ≠ 3 := fun htri => by
            have hHab_4 : (Hit2 ca cb).card = 4 := by have := hHit2_sp ca cb; omega
            let M := Hit3 {c0, ca, cb}
            have hM_le2 : M.card ≤ 2 := hno3cl {c0, ca, cb} (by rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm]), card_pair hcab])
            have hM_sub1 : M ⊆ Hit2 c0 ca := fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2 c0 (by simp), (mem_filter.mp ht).2 ca (by simp)⟩
            have hM_sub2 : M ⊆ Hit2 c0 cb := fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2 c0 (by simp), (mem_filter.mp ht).2 cb (by simp)⟩
            have hM_sub3 : M ⊆ Hit2 ca cb := fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2 ca (by simp), (mem_filter.mp ht).2 cb (by simp)⟩
            have hd12' : Disjoint (Hit2 c0 ca \ M) (Hit2 c0 cb \ M) := Finset.disjoint_left.mpr fun t h1 h2 =>
              (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h1).1).1, fun c hc => by
                simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl
                exact (mem_filter.mp (mem_sdiff.mp h1).1).2.1; exact (mem_filter.mp (mem_sdiff.mp h1).1).2.2; exact (mem_filter.mp (mem_sdiff.mp h2).1).2.2⟩)
            have hd13' : Disjoint (Hit2 c0 ca \ M) (Hit2 ca cb \ M) := Finset.disjoint_left.mpr fun t h1 h2 =>
              (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h1).1).1, fun c hc => by
                simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl
                exact (mem_filter.mp (mem_sdiff.mp h1).1).2.1; exact (mem_filter.mp (mem_sdiff.mp h1).1).2.2; exact (mem_filter.mp (mem_sdiff.mp h2).1).2.2⟩)
            have hd23' : Disjoint (Hit2 c0 cb \ M) (Hit2 ca cb \ M) := Finset.disjoint_left.mpr fun t h1 h2 =>
              (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h1).1).1, fun c hc => by
                simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl
                exact (mem_filter.mp (mem_sdiff.mp h1).1).2.1; exact (mem_filter.mp (mem_sdiff.mp h2).1).2.1; exact (mem_filter.mp (mem_sdiff.mp h1).1).2.2⟩)
            have hsubT : (Hit2 c0 ca \ M) ∪ ((Hit2 c0 cb \ M) ∪ (Hit2 ca cb \ M)) ⊆ T \ M :=
              union_subset (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl)
                (union_subset (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl) (sdiff_subset_sdiff (filter_subset _ _) Subset.rfl))
            have hle := card_le_card hsubT
            have hM_subT : M ⊆ T := filter_subset _ _
            rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd12', hd13'⟩), card_union_of_disjoint hd23',
              card_sdiff_of_subset hM_sub1, card_sdiff_of_subset hM_sub2, card_sdiff_of_subset hM_sub3,
              card_sdiff_of_subset hM_subT, hH0a_4, hH0b_4, hHab_4, hT7] at hle
            omega
          -- Every Bad2 pair MUST contain c0 (since all Bad2 pairs pairwise intersect and no triangle)!
          have hall_Bad2_c0 : ∀ e1 e2 : Fin 5, e1 ≠ e2 → (NT2 e1 e2).card = 3 → c0 ∈ ({e1, e2} : Finset (Fin 5)) := fun e1 e2 he12 h3 => by
            by_contra hnc0
            have h1 : (({e1, e2} : Finset (Fin 5)) ∩ {c0, ca}).Nonempty := by
              by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
              have h4 : ({e1, e2} ∪ {c0, ca} : Finset (Fin 5)).card = 4 := by
                rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hemp), card_pair he12, card_pair hca_ne0.symm]
              have hdisjH : Disjoint (Hit2 e1 e2) (Hit2 c0 ca) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
                have hm := (star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def ({e1, e2} ∪ {c0, ca}) (by omega)).symm ▸ (mem_filter.mp ht1).1
                obtain ⟨c, hcU, hdj'⟩ := (mem_filter.mp hm).2
                simp only [mem_union, mem_insert, mem_singleton] at hcU
                rcases hcU with (rfl | rfl) | (rfl | rfl)
                exact (mem_filter.mp ht1).2.1 hdj'; exact (mem_filter.mp ht1).2.2 hdj'; exact (mem_filter.mp ht2).2.1 hdj'; exact (mem_filter.mp ht2).2.2 hdj'
              have hHe : (Hit2 e1 e2).card = 4 := by have := hHit2_sp e1 e2; omega
              have := card_le_card (union_subset (filter_subset _ _ : Hit2 e1 e2 ⊆ T) (filter_subset _ _ : Hit2 c0 ca ⊆ T))
              rw [card_union_of_disjoint hdisjH, hHe, hH0a_4, hT7] at this; omega
            have h2 : (({e1, e2} : Finset (Fin 5)) ∩ {c0, cb}).Nonempty := by
              by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
              have h4 : ({e1, e2} ∪ {c0, cb} : Finset (Fin 5)).card = 4 := by
                rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hemp), card_pair he12, card_pair hcb_ne0.symm]
              have hdisjH : Disjoint (Hit2 e1 e2) (Hit2 c0 cb) := Finset.disjoint_left.mpr fun t ht1 ht2 => by
                have hm := (star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def ({e1, e2} ∪ {c0, cb}) (by omega)).symm ▸ (mem_filter.mp ht1).1
                obtain ⟨c, hcU, hdj'⟩ := (mem_filter.mp hm).2
                simp only [mem_union, mem_insert, mem_singleton] at hcU
                rcases hcU with (rfl | rfl) | (rfl | rfl)
                exact (mem_filter.mp ht1).2.1 hdj'; exact (mem_filter.mp ht1).2.2 hdj'; exact (mem_filter.mp ht2).2.1 hdj'; exact (mem_filter.mp ht2).2.2 hdj'
              have hHe : (Hit2 e1 e2).card = 4 := by have := hHit2_sp e1 e2; omega
              have := card_le_card (union_subset (filter_subset _ _ : Hit2 e1 e2 ⊆ T) (filter_subset _ _ : Hit2 c0 cb ⊆ T))
              rw [card_union_of_disjoint hdisjH, hHe, hH0b_4, hT7] at this; omega
            obtain ⟨x1, hx1⟩ := h1; obtain ⟨x2, hx2⟩ := h2
            have hca_in : ca ∈ ({e1, e2} : Finset (Fin 5)) := by
              have hm := (mem_inter.mp hx1).2; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact absurd (mem_inter.mp hx1).1 hnc0; exact (mem_inter.mp hx1).1
            have hcb_in : cb ∈ ({e1, e2} : Finset (Fin 5)) := by
              have hm := (mem_inter.mp hx2).2; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact absurd (mem_inter.mp hx2).1 hnc0; exact (mem_inter.mp hx2).1
            have hEq : ({e1, e2} : Finset (Fin 5)) = {ca, cb} := (eq_of_subset_of_card_le
              (insert_subset hca_in (singleton_subset_iff.mpr hcb_in)) (by rw [card_pair he12, card_pair hcab])).symm
            have hNT_eq : NT2 ca cb = NT2 e1 e2 := by
              ext t; simp only [NT2, mem_filter]
              have hiff : ∀ x, (x = ca ∨ x = cb) ↔ (x = e1 ∨ x = e2) := fun x => by
                simpa only [mem_insert, mem_singleton] using (Finset.ext_iff.mp hEq.symm x)
              constructor <;> rintro ⟨ht, h⟩ <;> refine ⟨ht, ?_⟩
              · rcases h with h' | h'; rcases (hiff ca).mp (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff cb).mp (Or.inr rfl) with rfl | rfl <;> simp [h']
              · rcases h with h' | h'; rcases (hiff e1).mpr (Or.inl rfl) with rfl | rfl <;> simp [h']
                rcases (hiff e2).mpr (Or.inr rfl) with rfl | rfl <;> simp [h']
            exact hno_tri (hNT_eq.symm ▸ h3)
          -- Helper: if ANY 3rd Bad2 pair {c0, cc} exists (cc ≠ ca, cb), then EVERY t ∈ Hit2 c0 ca \ Hit2 c0 cb is in Hit2 c0 cc!
          have h3rd_star : ∀ cc : Fin 5, cc ≠ c0 → cc ≠ ca → cc ≠ cb → (NT2 c0 cc).card = 3 →
              (Hit2 c0 ca \ Hit2 c0 cb) ⊆ Hit2 c0 cc ∧ (Hit2 c0 cb \ Hit2 c0 ca) ⊆ Hit2 c0 cc ∧
              (Hit2 c0 ca ∩ Hit2 c0 cb).card = 2 ∧ (NT1 c0).card = 1 := fun cc hcc0 hcca hccb h3c => by
            have hH0c_4 : (Hit2 c0 cc).card = 4 := by have := hHit2_sp c0 cc; omega
            let Hit0 := T \ NT1 c0
            have hNT1_sub : NT1 c0 ⊆ T := filter_subset _ _
            have hHit0_le6 : Hit0.card ≤ 6 := by rw [card_sdiff_of_subset hNT1_sub, hT7]; have := hNT1_ge1 c0; omega
            have hsub0 : ∀ c' : Fin 5, Hit2 c0 c' ⊆ Hit0 := fun c' t ht =>
              mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hm => (mem_filter.mp ht).2.1 (mem_filter.mp hm).2⟩
            -- Double count ∑_{t ∈ Hit0} |{c' ∈ {ca, cb, cc} | hits t}| <= 2 * |Hit0| <= 12 = 4 + 4 + 4!
            have hsum_eq12 : ∑ t ∈ Hit0, ((if t ∈ Hit2 c0 ca then 1 else 0) + (if t ∈ Hit2 c0 cb then 1 else 0) + (if t ∈ Hit2 c0 cc then 1 else 0)) = 12 := by
              rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter]
              have hfa : Hit0.filter (· ∈ Hit2 c0 ca) = Hit2 c0 ca := by ext t; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub0 ca h
              have hfb : Hit0.filter (· ∈ Hit2 c0 cb) = Hit2 c0 cb := by ext t; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub0 cb h
              have hfc : Hit0.filter (· ∈ Hit2 c0 cc) = Hit2 c0 cc := by ext t; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub0 cc h
              rw [hfa, hfb, hfc, hH0a_4, hH0b_4, hH0c_4]
            have hle2_each : ∀ t ∈ Hit0, (if t ∈ Hit2 c0 ca then 1 else 0) + (if t ∈ Hit2 c0 cb then 1 else 0) + (if t ∈ Hit2 c0 cc then 1 else 0) ≤ 2 := fun t ht => by
              by_contra hgt; push Not at hgt
              have ha' : t ∈ Hit2 c0 ca := by by_contra hn; simp [hn] at hgt; split_ifs at hgt <;> omega
              have hb' : t ∈ Hit2 c0 cb := by by_contra hn; simp [hn] at hgt; split_ifs at hgt <;> omega
              have hc' : t ∈ Hit2 c0 cc := by by_contra hn; simp [hn] at hgt; split_ifs at hgt <;> omega
              have hC4 : ({c0, ca, cb, cc} : Finset (Fin 5)).card = 4 := by
                rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm, hcc0.symm]),
                  card_insert_of_notMem (by simp [hcab, hcca.symm]), card_pair hccb.symm]
              have hm := (star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def {c0, ca, cb, cc} (by omega)).symm ▸ (mem_sdiff.mp ht).1
              obtain ⟨c, hc4, hdj⟩ := (mem_filter.mp hm).2
              simp only [mem_insert, mem_singleton] at hc4
              rcases hc4 with rfl | rfl | rfl | rfl
              · exact (mem_filter.mp ha').2.1 hdj
              · exact (mem_filter.mp ha').2.2 hdj
              · exact (mem_filter.mp hb').2.2 hdj
              · exact (mem_filter.mp hc').2.2 hdj
            have heq2_all : ∀ t ∈ Hit0, (if t ∈ Hit2 c0 ca then 1 else 0) + (if t ∈ Hit2 c0 cb then 1 else 0) + (if t ∈ Hit2 c0 cc then 1 else 0) = 2 := by
              intro t ht; by_contra hne2
              have hlt2 : (if t ∈ Hit2 c0 ca then 1 else 0) + (if t ∈ Hit2 c0 cb then 1 else 0) + (if t ∈ Hit2 c0 cc then 1 else 0) ≤ 1 := by
                have := hle2_each t ht; omega
              rw [← add_sum_erase Hit0 _ ht] at hsum_eq12
              have hrest : ∑ x ∈ Hit0.erase t, ((if x ∈ Hit2 c0 ca then 1 else 0) + (if x ∈ Hit2 c0 cb then 1 else 0) + (if x ∈ Hit2 c0 cc then 1 else 0)) ≤ 2 * (Hit0.card - 1) := by
                calc _ ≤ ∑ _x ∈ Hit0.erase t, 2 := sum_le_sum fun x hx => hle2_each x (mem_of_mem_erase hx)
                  _ = 2 * (Hit0.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, mul_comm]
              omega
            have hHit0_6 : Hit0.card = 6 := by
              have hle12 : 12 ≤ 2 * Hit0.card := by
                rw [← hsum_eq12]
                calc _ ≤ ∑ _t ∈ Hit0, 2 := sum_le_sum hle2_each
                  _ = 2 * Hit0.card := by rw [sum_const, smul_eq_mul, mul_comm]
              omega
            have hNT1_0 : (NT1 c0).card = 1 := by rw [card_sdiff_of_subset hNT1_sub, hT7] at hHit0_6; omega
            have hab_2 : (Hit2 c0 ca ∩ Hit2 c0 cb).card = 2 := by
              have h1 := card_union_add_card_inter (Hit2 c0 ca) (Hit2 c0 cb)
              have hu6 : (Hit2 c0 ca ∪ Hit2 c0 cb).card ≤ 6 := (card_le_card (union_subset (hsub0 ca) (hsub0 cb))).trans (le_of_eq hHit0_6)
              have hle2 : (Hit2 c0 ca ∩ Hit2 c0 cb).card ≤ 2 := by
                have hsubM : Hit2 c0 ca ∩ Hit2 c0 cb ⊆ Hit3 {c0, ca, cb} := fun t ht =>
                  mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp ht).1).1, fun c hc => by
                    simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl
                    exact (mem_filter.mp (mem_inter.mp ht).1).2.1; exact (mem_filter.mp (mem_inter.mp ht).1).2.2; exact (mem_filter.mp (mem_inter.mp ht).2).2.2⟩
                exact (card_le_card hsubM).trans (hno3cl {c0, ca, cb} (by rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm]), card_pair hcab]))
              rw [hH0a_4, hH0b_4] at h1; omega
            refine ⟨fun t ht => ?_, fun t ht => ?_, hab_2, hNT1_0⟩
            · have h2 := heq2_all t (hsub0 ca (mem_sdiff.mp ht).1)
              rw [if_pos (mem_sdiff.mp ht).1, if_neg (mem_sdiff.mp ht).2] at h2
              by_contra hnc; rw [if_neg hnc] at h2; omega
            · have h2 := heq2_all t (hsub0 cb (mem_sdiff.mp ht).1)
              rw [if_neg (mem_sdiff.mp ht).2, if_pos (mem_sdiff.mp ht).1] at h2
              by_contra hnc; rw [if_neg hnc] at h2; omega
          -- Pick u ∈ Hit2 c0 ca ∩ Hit2 c0 cb (card >= 4 + 4 - 7 = 1)!
          have hM_pos : 1 ≤ (Hit2 c0 ca ∩ Hit2 c0 cb).card := by
            have h1 := card_union_add_card_inter (Hit2 c0 ca) (Hit2 c0 cb)
            have hu7 : (Hit2 c0 ca ∪ Hit2 c0 cb).card ≤ 7 := (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hT7)
            rw [hH0a_4, hH0b_4] at h1; omega
          obtain ⟨u, huM⟩ := card_pos.mp hM_pos
          have hu_0a := (mem_inter.mp huM).1; have hu_0b := (mem_inter.mp huM).2
          have huT := (mem_filter.mp hu_0a).1
          have huL := (mem_filter.mp (show u ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ huT)).1
          have huv0 := (mem_filter.mp (show u ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ huT)).2
          obtain ⟨x1, hx1u, hx1_0⟩ := not_disjoint_iff.mp (mem_filter.mp hu_0a).2.1
          obtain ⟨y1, hy1u, hy1_a⟩ := not_disjoint_iff.mp (mem_filter.mp hu_0a).2.2
          obtain ⟨z1, hz1u, hz1_b⟩ := not_disjoint_iff.mp (mem_filter.mp hu_0b).2.2
          have hx1P : x1 ∈ (sOf c0).erase v0 := mem_erase.mpr ⟨fun h => huv0 (h ▸ hx1u), hx1_0⟩
          have hy1P : y1 ∈ (sOf ca).erase v0 := mem_erase.mpr ⟨fun h => huv0 (h ▸ hy1u), hy1_a⟩
          have hz1P : z1 ∈ (sOf cb).erase v0 := mem_erase.mpr ⟨fun h => huv0 (h ▸ hz1u), hz1_b⟩
          have hP_disj : ∀ ci cj : Fin 5, ci ≠ cj → Disjoint ((sOf ci).erase v0) ((sOf cj).erase v0) := fun ci cj hij =>
            Finset.disjoint_left.mpr fun w h1 h2 => by
              have := (card_le_card (insert_subset (mem_inter.mpr ⟨hsOf_v0 ci, hsOf_v0 cj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩)))).trans
                (hlin _ (hsOf_mem ci) _ (hsOf_mem cj) (fun h => hij (hsOf_inj h)))
              rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
          have hxy1 : x1 ≠ y1 := fun h => Finset.disjoint_left.mp (hP_disj c0 ca hca_ne0.symm) hx1P (h ▸ hy1P)
          have hxz1 : x1 ≠ z1 := fun h => Finset.disjoint_left.mp (hP_disj c0 cb hcb_ne0.symm) hx1P (h ▸ hz1P)
          have hyz1 : y1 ≠ z1 := fun h => Finset.disjoint_left.mp (hP_disj ca cb hcab) hy1P (h ▸ hz1P)
          have hu_eq : u = {x1, y1, z1} := (eq_of_subset_of_card_le
            (insert_subset hx1u (insert_subset hy1u (singleton_subset_iff.mpr hz1u)))
            (by rw [card_insert_of_notMem (by simp [hxy1, hxz1]), card_pair hyz1, hcard3 u huL])).symm
          obtain ⟨x2, hx2_eq⟩ := card_eq_one.mp (show (((sOf c0).erase v0).erase x1).card = 1 by rw [card_erase_of_mem hx1P, card_erase_of_mem (hsOf_v0 c0), hcard3 _ (hsOf_mem c0)])
          obtain ⟨y2, hy2_eq⟩ := card_eq_one.mp (show (((sOf ca).erase v0).erase y1).card = 1 by rw [card_erase_of_mem hy1P, card_erase_of_mem (hsOf_v0 ca), hcard3 _ (hsOf_mem ca)])
          obtain ⟨z2, hz2_eq⟩ := card_eq_one.mp (show (((sOf cb).erase v0).erase z1).card = 1 by rw [card_erase_of_mem hz1P, card_erase_of_mem (hsOf_v0 cb), hcard3 _ (hsOf_mem cb)])
          have hx2m := hx2_eq ▸ mem_singleton_self x2; have hy2m := hy2_eq ▸ mem_singleton_self y2; have hz2m := hz2_eq ▸ mem_singleton_self z2
          have hx21 : x2 ≠ x1 := (mem_erase.mp hx2m).1; have hx2P := (mem_erase.mp hx2m).2
          have hy21 : y2 ≠ y1 := (mem_erase.mp hy2m).1; have hy2P := (mem_erase.mp hy2m).2
          have hz21 : z2 ≠ z1 := (mem_erase.mp hz2m).1; have hz2P := (mem_erase.mp hz2m).2
          obtain ⟨as, has_0a, hx2_as, hy2_as⟩ := star5_H4_cross_surj L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c0 ca hca_ne0.symm hH0a_4 x2 hx2P y2 hy2P
          obtain ⟨bs, hbs_0b, hx2_bs, hz2_bs⟩ := star5_H4_cross_surj L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c0 cb hcb_ne0.symm hH0b_4 x2 hx2P z2 hz2P
          have hno_x1 : ∀ t ∈ T, x2 ∈ t → x1 ∉ t := fun t ht hx2t hx1t => by
            have htL := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).1
            have htv0 := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).2
            have := (card_le_card (insert_subset (mem_inter.mpr ⟨hx2t, (mem_erase.mp hx2P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1t, hx1_0⟩)))).trans
              (hlin t htL (sOf c0) (hsOf_mem c0) (fun h => htv0 (h ▸ hsOf_v0 c0)))
            rw [card_pair hx21] at this; omega
          have hno_y1 : ∀ t ∈ T, y2 ∈ t → y1 ∉ t := fun t ht hy2t hy1t => by
            have htL := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).1
            have htv0 := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).2
            have := (card_le_card (insert_subset (mem_inter.mpr ⟨hy2t, (mem_erase.mp hy2P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1t, hy1_a⟩)))).trans
              (hlin t htL (sOf ca) (hsOf_mem ca) (fun h => htv0 (h ▸ hsOf_v0 ca)))
            rw [card_pair hy21] at this; omega
          have hno_z1 : ∀ t ∈ T, z2 ∈ t → z1 ∉ t := fun t ht hz2t hz1t => by
            have htL := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).1
            have htv0 := (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).2
            have := (card_le_card (insert_subset (mem_inter.mpr ⟨hz2t, (mem_erase.mp hz2P).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1t, hz1_b⟩)))).trans
              (hlin t htL (sOf cb) (hsOf_mem cb) (fun h => htv0 (h ▸ hsOf_v0 cb)))
            rw [card_pair hz21] at this; omega
          -- Helper: u ∉ F (since u ∈ Hit2 c0 ca, F ⊆ NT2 c0 ca)!
          have hu_nF : u ∈ T \ F := mem_sdiff.mpr ⟨huT, fun h => by
            have hm := hF_sub_Bad2 c0 ca hca_ne0.symm hNT_0a h
            rcases (mem_filter.mp hm).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.1 h1; exact (mem_filter.mp hu_0a).2.2 h2⟩
          -- Case 4c-i: as ∉ Hit2 c0 cb -> Disjoint u as AND {u, as} avoids ALL Bad2 pairs!
          by_cases has_0b : as ∈ Hit2 c0 cb
          · -- as ∈ Hit2 c0 ca ∩ Hit2 c0 cb! Since |Hit2 c0 ca ∩ Hit2 c0 cb| <= 2 and u ≠ as, Hit2 c0 ca ∩ Hit2 c0 cb = {u, as}!
            have hu_ne_as : u ≠ as := fun h => hno_x1 as (mem_filter.mp has_0a).1 hx2_as (h ▸ hx1u)
            by_cases hab_eq : as = bs
            · -- as = bs = {x2, y2, z2} -> Disjoint u as!
              have hdj_uas : Disjoint u as := Finset.disjoint_left.mpr fun w hwu hwas => by
                rw [hu_eq] at hwu; simp only [mem_insert, mem_singleton] at hwu
                rcases hwu with rfl | rfl | rfl
                · exact hno_x1 as (mem_filter.mp has_0a).1 hx2_as hwas
                · exact hno_y1 as (mem_filter.mp has_0a).1 hy2_as hwas
                · exact hno_z1 as (mem_filter.mp has_0a).1 (hab_eq ▸ hz2_bs) hwas
              have has_nF : as ∈ T \ F := mem_sdiff.mpr ⟨(mem_filter.mp has_0a).1, fun h => by
                have hm := hF_sub_Bad2 c0 ca hca_ne0.symm hNT_0a h
                rcases (mem_filter.mp hm).2 with h1 | h2; exact (mem_filter.mp has_0a).2.1 h1; exact (mem_filter.mp has_0a).2.2 h2⟩
              by_cases h3rd : ∃ cc : Fin 5, cc ≠ c0 ∧ cc ≠ ca ∧ cc ≠ cb ∧ (NT2 c0 cc).card = 3
              · -- Star of 3 Bad2 pairs {c0, ca}, {c0, cb}, {c0, cc} with u, as ∈ H0a ∩ H0b disjoint!
                -- Direct (3, 2, 2, 2, 2, 1) coloring: f ↦ c0, {u, as} ↦ cc, b1 ↦ cb, d1 ↦ ca, b2 ↦ c4, d2 ↦ 5!
                obtain ⟨cc, hcc0, hcca, hccb, h3c⟩ := h3rd
                obtain ⟨hsub_ac, hsub_bc, hM2, hNT1_0⟩ := h3rd_star cc hcc0 hcca hccb h3c
                obtain ⟨c4, hc4_eq⟩ := card_eq_one.mp (show (Finset.univ \ ({c0, ca, cb, cc} : Finset (Fin 5))).card = 1 by
                  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
                    card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm, hcc0.symm]),
                    card_insert_of_notMem (by simp [hcab, hcca.symm]), card_pair hccb.symm])
                have hc4_n : c4 ∉ ({c0, ca, cb, cc} : Finset (Fin 5)) := (mem_sdiff.mp (hc4_eq ▸ mem_singleton_self c4)).2
                simp only [mem_insert, mem_singleton, not_or] at hc4_n
                obtain ⟨f, hf_eq⟩ := card_eq_one.mp hNT1_0
                have hf_NT0 : f ∈ NT1 c0 := hf_eq ▸ mem_singleton_self f
                have hfT : f ∈ T := (mem_filter.mp hf_NT0).1; have hf_c0 : Disjoint f (sOf c0) := (mem_filter.mp hf_NT0).2
                have hM_eq : Hit2 c0 ca ∩ Hit2 c0 cb = {u, as} := (eq_of_subset_of_card_le
                  (insert_subset huM (singleton_subset_iff.mpr (mem_inter.mpr ⟨has_0a, has_0b⟩)))
                  (by rw [card_pair hu_ne_as, hM2])).symm
                have hA_c2 : (Hit2 c0 ca \ Hit2 c0 cb).card = 2 := by
                  rw [← card_sdiff_add_card_inter (Hit2 c0 ca) (Hit2 c0 cb)] at hH0a_4; omega
                have hB_c2 : (Hit2 c0 cb \ Hit2 c0 ca).card = 2 := by
                  rw [← card_sdiff_add_card_inter (Hit2 c0 cb) (Hit2 c0 ca), inter_comm] at hH0b_4; omega
                obtain ⟨b1, b2, hb12, hA_eq⟩ := card_eq_two.mp hA_c2
                obtain ⟨d1, d2, hd12, hB_eq⟩ := card_eq_two.mp hB_c2
                have hb1m := hA_eq ▸ mem_insert_self b1 {b2}; have hb2m := hA_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
                have hd1m := hB_eq ▸ mem_insert_self d1 {d2}; have hd2m := hB_eq ▸ mem_insert_of_mem (mem_singleton_self d2)
                -- Disjointness properties from avail5 = univ \ {3 hit colors}:
                have hdisj_of_hit3 : ∀ t ∈ T, ∀ ci cj ck cl : Fin 5,
                    ({ci, cj, ck} : Finset (Fin 5)).card = 3 → cl ∉ ({ci, cj, ck} : Finset (Fin 5)) →
                    ¬ Disjoint t (sOf ci) → ¬ Disjoint t (sOf cj) → ¬ Disjoint t (sOf ck) → Disjoint t (sOf cl) :=
                  fun t htT ci cj ck cl h3' hcl h1 h2 h3'' => by
                    have hm := hHit3_sub_NT1 {ci, cj, ck} h3' cl hcl (mem_filter.mpr ⟨htT, fun c hc => by
                      simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl; exact h1; exact h2; exact h3''⟩)
                    exact (mem_filter.mp hm).2
                have h3_0ab : ({c0, ca, cb} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm]), card_pair hcab]
                have h3_0ac : ({c0, ca, cc} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcc0.symm]), card_pair hcca.symm]
                have h3_0bc : ({c0, cb, cc} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem (by simp [hcb_ne0.symm, hcc0.symm]), card_pair hccb.symm]
                have hu_cc : Disjoint u (sOf cc) := hdisj_of_hit3 u huT c0 ca cb cc h3_0ab (by simp [hcc0, hcca, hccb]) (mem_filter.mp hu_0a).2.1 (mem_filter.mp hu_0a).2.2 (mem_filter.mp hu_0b).2.2
                have has_cc : Disjoint as (sOf cc) := hdisj_of_hit3 as (mem_filter.mp has_0a).1 c0 ca cb cc h3_0ab (by simp [hcc0, hcca, hccb]) (mem_filter.mp has_0a).2.1 (mem_filter.mp has_0a).2.2 (mem_filter.mp has_0b).2.2
                have hb1_cb : Disjoint b1 (sOf cb) := hdisj_of_hit3 b1 (mem_filter.mp (mem_sdiff.mp hb1m).1).1 c0 ca cc cb h3_0ac (by simp [hcb_ne0, hcab.symm, hccb.symm]) (mem_filter.mp (mem_sdiff.mp hb1m).1).2.1 (mem_filter.mp (mem_sdiff.mp hb1m).1).2.2 (mem_filter.mp (hsub_ac hb1m)).2.2
                have hb2_c4 : Disjoint b2 (sOf c4) := hdisj_of_hit3 b2 (mem_filter.mp (mem_sdiff.mp hb2m).1).1 c0 ca cc c4 h3_0ac (by simp [hc4_n.1, hc4_n.2.1, hc4_n.2.2.2]) (mem_filter.mp (mem_sdiff.mp hb2m).1).2.1 (mem_filter.mp (mem_sdiff.mp hb2m).1).2.2 (mem_filter.mp (hsub_ac hb2m)).2.2
                have hd1_ca : Disjoint d1 (sOf ca) := hdisj_of_hit3 d1 (mem_filter.mp (mem_sdiff.mp hd1m).1).1 c0 cb cc ca h3_0bc (by simp [hca_ne0, hcab, hcca.symm]) (mem_filter.mp (mem_sdiff.mp hd1m).1).2.1 (mem_filter.mp (mem_sdiff.mp hd1m).1).2.2 (mem_filter.mp (hsub_bc hd1m)).2.2
                -- Show T = {f, u, as, b1, b2, d1, d2} (all 7 pairwise distinct!)
                have hpart7 : ∀ t ∈ T, t = f ∨ t = u ∨ t = as ∨ t = b1 ∨ t = b2 ∨ t = d1 ∨ t = d2 := fun t htT => by
                  by_cases h0 : Disjoint t (sOf c0)
                  · exact Or.inl (mem_singleton.mp (hf_eq ▸ mem_filter.mpr ⟨htT, h0⟩))
                  · by_cases ha' : t ∈ Hit2 c0 ca
                    · by_cases hb' : t ∈ Hit2 c0 cb
                      · have hm := hM_eq ▸ mem_inter.mpr ⟨ha', hb'⟩; simp only [mem_insert, mem_singleton] at hm
                        rcases hm with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
                      · have hm := hA_eq ▸ mem_sdiff.mpr ⟨ha', hb'⟩; simp only [mem_insert, mem_singleton] at hm
                        rcases hm with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                    · by_cases hb' : t ∈ Hit2 c0 cb
                      · have hm := hB_eq ▸ mem_sdiff.mpr ⟨hb', ha'⟩; simp only [mem_insert, mem_singleton] at hm
                        rcases hm with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                      · exfalso
                        have h4 : ({c0, ca, cb, cc} : Finset (Fin 5)).card = 4 := by
                          rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm, hcc0.symm]), card_insert_of_notMem (by simp [hcab, hcca.symm]), card_pair hccb.symm]
                        have hsubU : Hit2 c0 ca ∪ Hit2 c0 cb ⊆ T \ NT1 c0 := union_subset (fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hm => (mem_filter.mp hx).2.1 (mem_filter.mp hm).2⟩)
                          (fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hm => (mem_filter.mp hx).2.1 (mem_filter.mp hm).2⟩)
                        have hU6 : (Hit2 c0 ca ∪ Hit2 c0 cb).card = 6 := by
                          have := card_union_add_card_inter (Hit2 c0 ca) (Hit2 c0 cb); rw [hH0a_4, hH0b_4, hM2] at this; omega
                        have hEqU : Hit2 c0 ca ∪ Hit2 c0 cb = T \ NT1 c0 := eq_of_subset_of_card_le hsubU (by rw [card_sdiff_of_subset (filter_subset _ _), hT7, hNT1_0, hU6])
                        have htU := hEqU.symm ▸ mem_sdiff.mpr ⟨htT, fun hm => h0 (mem_filter.mp hm).2⟩
                        rcases mem_union.mp htU with h1 | h2; exact ha' h1; exact hb' h2
                -- Assign fT directly!
                let fT : Block13 → Fin 6 := fun t =>
                  if t = f then ⟨c0.1, by omega⟩
                  else if t = u ∨ t = as then ⟨cc.1, by omega⟩
                  else if t = b1 then ⟨cb.1, by omega⟩
                  else if t = d1 then ⟨ca.1, by omega⟩
                  else if t = b2 then ⟨c4.1, by omega⟩
                  else 5
                have hfn : ∀ t ∈ Hit2 c0 ca ∪ Hit2 c0 cb, t ≠ f := fun t ht heq => by
                  rw [heq] at ht; rcases mem_union.mp ht with h1 | h2; exact (mem_filter.mp h1).2.1 hf_c0; exact (mem_filter.mp h2).2.1 hf_c0
                have hfb1 : b1 ≠ f := hfn b1 (mem_union_left _ (mem_sdiff.mp hb1m).1)
                have hfb2 : b2 ≠ f := hfn b2 (mem_union_left _ (mem_sdiff.mp hb2m).1)
                have hfd1 : d1 ≠ f := hfn d1 (mem_union_right _ (mem_sdiff.mp hd1m).1)
                have hfd2 : d2 ≠ f := hfn d2 (mem_union_right _ (mem_sdiff.mp hd2m).1)
                have hfu : u ≠ f := hfn u (mem_union_left _ hu_0a)
                have hfas : as ≠ f := hfn as (mem_union_left _ has_0a)
                have hne_MA : ∀ x ∈ ({u, as} : Finset Block13), ∀ y ∈ ({b1, b2} : Finset Block13), x ≠ y := fun x hx y hy heq =>
                  (mem_sdiff.mp (hA_eq.symm ▸ hy)).2 (heq ▸ (mem_inter.mp (hM_eq.symm ▸ hx)).2)
                have hne_MB : ∀ x ∈ ({u, as} : Finset Block13), ∀ y ∈ ({d1, d2} : Finset Block13), x ≠ y := fun x hx y hy heq =>
                  (mem_sdiff.mp (hB_eq.symm ▸ hy)).2 (heq ▸ (mem_inter.mp (hM_eq.symm ▸ hx)).1)
                have hne_AB : ∀ x ∈ ({b1, b2} : Finset Block13), ∀ y ∈ ({d1, d2} : Finset Block13), x ≠ y := fun x hx y hy heq =>
                  (mem_sdiff.mp (hA_eq.symm ▸ hx)).2 (heq ▸ (mem_sdiff.mp (hB_eq.symm ▸ hy)).1)
                have hf_val : fT f = ⟨c0.1, by omega⟩ := by dsimp only [fT]; rw [if_pos rfl]
                have hu_val : fT u = ⟨cc.1, by omega⟩ := by dsimp only [fT]; rw [if_neg hfu, if_pos (Or.inl rfl)]
                have has_val : fT as = ⟨cc.1, by omega⟩ := by dsimp only [fT]; rw [if_neg hfas, if_pos (Or.inr rfl)]
                have hb1_val : fT b1 = ⟨cb.1, by omega⟩ := by
                  dsimp only [fT]; rw [if_neg hfb1, if_neg (by rintro (h | h); exact hne_MA u (by simp) b1 (by simp) h.symm; exact hne_MA as (by simp) b1 (by simp) h.symm), if_pos rfl]
                have hd1_val : fT d1 = ⟨ca.1, by omega⟩ := by
                  dsimp only [fT]; rw [if_neg hfd1, if_neg (by rintro (h | h); exact hne_MB u (by simp) d1 (by simp) h.symm; exact hne_MB as (by simp) d1 (by simp) h.symm),
                    if_neg (hne_AB b1 (by simp) d1 (by simp)).symm, if_pos rfl]
                have hb2_val : fT b2 = ⟨c4.1, by omega⟩ := by
                  dsimp only [fT]; rw [if_neg hfb2, if_neg (by rintro (h | h); exact hne_MA u (by simp) b2 (by simp) h.symm; exact hne_MA as (by simp) b2 (by simp) h.symm),
                    if_neg hb12.symm, if_neg (hne_AB b2 (by simp) d1 (by simp)), if_pos rfl]
                have hd2_val : fT d2 = 5 := by
                  dsimp only [fT]; rw [if_neg hfd2, if_neg (by rintro (h | h); exact hne_MB u (by simp) d2 (by simp) h.symm; exact hne_MB as (by simp) d2 (by simp) h.symm),
                    if_neg (hne_AB b1 (by simp) d2 (by simp)).symm, if_neg hd12.symm, if_neg (hne_AB b2 (by simp) d2 (by simp)).symm]
                have hfin_ne : ∀ ci cj : Fin 5, ci ≠ cj → (⟨ci.1, by omega⟩ : Fin 6) ≠ ⟨cj.1, by omega⟩ := fun _ _ hij h => hij (Fin.ext (Fin.mk.inj h))
                have hfin_ne5 : ∀ ci : Fin 5, (⟨ci.1, by omega⟩ : Fin 6) ≠ 5 := fun ci h => by
                  have hval : ci.1 = 5 := congrArg Fin.val h
                  omega
                obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hScard, hS5⟩ := build_star5_coloring L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def fT
                  (fun t htT c hfc => by
                    rcases hpart7 t htT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · rw [hf_val] at hfc; rw [show c = c0 from Fin.ext (Fin.mk.inj hfc.symm)]; exact hf_c0
                    · rw [hu_val] at hfc; rw [show c = cc from Fin.ext (Fin.mk.inj hfc.symm)]; exact hu_cc
                    · rw [has_val] at hfc; rw [show c = cc from Fin.ext (Fin.mk.inj hfc.symm)]; exact has_cc
                    · rw [hb1_val] at hfc; rw [show c = cb from Fin.ext (Fin.mk.inj hfc.symm)]; exact hb1_cb
                    · rw [hb2_val] at hfc; rw [show c = c4 from Fin.ext (Fin.mk.inj hfc.symm)]; exact hb2_c4
                    · rw [hd1_val] at hfc; rw [show c = ca from Fin.ext (Fin.mk.inj hfc.symm)]; exact hd1_ca
                    · rw [hd2_val] at hfc; exact absurd hfc.symm (hfin_ne5 c))
                  (fun t1 ht1 t2 ht2 hne heq => by
                    rcases hpart7 t1 ht1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      rcases hpart7 t2 ht2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals try exact absurd rfl hne
                    all_goals try exact hdj_uas
                    all_goals try exact hdj_uas.symm
                    all_goals (
                      exfalso
                      try rw [hf_val] at heq
                      try rw [hu_val] at heq
                      try rw [has_val] at heq
                      try rw [hb1_val] at heq
                      try rw [hb2_val] at heq
                      try rw [hd1_val] at heq
                      try rw [hd2_val] at heq
                      first
                      | exact hfin_ne _ _ (by assumption) heq
                      | exact hfin_ne _ _ (Ne.symm (by assumption)) heq
                      | exact hfin_ne _ _ hc4_n.1 heq
                      | exact hfin_ne _ _ (Ne.symm hc4_n.1) heq
                      | exact hfin_ne _ _ hc4_n.2.1 heq
                      | exact hfin_ne _ _ (Ne.symm hc4_n.2.1) heq
                      | exact hfin_ne _ _ hc4_n.2.2.1 heq
                      | exact hfin_ne _ _ (Ne.symm hc4_n.2.2.1) heq
                      | exact hfin_ne _ _ hc4_n.2.2.2 heq
                      | exact hfin_ne _ _ (Ne.symm hc4_n.2.2.2) heq
                      | exact hfin_ne5 _ heq
                      | exact hfin_ne5 _ heq.symm))
                have hflt5 : (T.filter fun t => fT t = 5) = {d2} := by
                  ext t; simp only [mem_filter, mem_singleton]; constructor
                  · rintro ⟨htT, hf5⟩
                    rcases hpart7 t htT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd (hf_val.symm.trans hf5) (hfin_ne5 c0)
                    · exact absurd (hu_val.symm.trans hf5) (hfin_ne5 cc)
                    · exact absurd (has_val.symm.trans hf5) (hfin_ne5 cc)
                    · exact absurd (hb1_val.symm.trans hf5) (hfin_ne5 cb)
                    · exact absurd (hb2_val.symm.trans hf5) (hfin_ne5 c4)
                    · exact absurd (hd1_val.symm.trans hf5) (hfin_ne5 ca)
                    · rfl
                  · rintro rfl; exact ⟨(mem_filter.mp (mem_sdiff.mp hd2m).1).1, hd2_val⟩
                refine ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inr ⟨cc, ?_, by rw [hS5, hflt5, card_singleton], fun c hc => ?_⟩⟩
                · rw [hScard cc]
                  have hsub : (T.filter fun t => fT t = ⟨cc.1, by omega⟩) ⊆ {u, as} := fun t ht => by
                    rcases hpart7 t (mem_filter.mp ht).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd (hf_val.symm.trans (mem_filter.mp ht).2) (hfin_ne c0 cc hcc0.symm)
                    · exact mem_insert_self _ _
                    · exact mem_insert_of_mem (mem_singleton_self _)
                    · exact absurd (hb1_val.symm.trans (mem_filter.mp ht).2) (hfin_ne cb cc hccb.symm)
                    · exact absurd (hb2_val.symm.trans (mem_filter.mp ht).2) (hfin_ne c4 cc hc4_n.2.2.2)
                    · exact absurd (hd1_val.symm.trans (mem_filter.mp ht).2) (hfin_ne ca cc hcca.symm)
                    · exact absurd (hd2_val.symm.trans (mem_filter.mp ht).2).symm (hfin_ne5 cc)
                  have hle2 : (T.filter fun t => fT t = ⟨cc.1, by omega⟩).card ≤ 2 :=
                    (card_le_card hsub).trans (by rw [card_pair hu_ne_as])
                  calc 3 + 3 * _ ≤ 3 + 3 * 2 := by gcongr
                    _ = 9 := by norm_num
                · rw [hScard c]
                  have hle1 : (T.filter fun t => fT t = ⟨c.1, by omega⟩).card ≤ 1 := card_le_one.mpr fun t1 h1 t2 h2 => by
                    by_contra hne
                    have hdj : False := by
                      -- wait: only cc has 2 triples! Every other c has <= 1!
                      rcases hpart7 t1 (mem_filter.mp h1).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · rcases hpart7 t2 (mem_filter.mp h2).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact absurd rfl hne
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hu_val))) (hfin_ne c0 cc hcc0.symm)
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans has_val))) (hfin_ne c0 cc hcc0.symm)
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb1_val))) (hfin_ne c0 cb hcb_ne0.symm)
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb2_val))) (hfin_ne c0 c4 (Ne.symm hc4_n.1))
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd1_val))) (hfin_ne c0 ca hca_ne0.symm)
                        · exact absurd (hf_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd2_val))) (hfin_ne5 c0)
                      · exact absurd (hu_val.symm.trans (mem_filter.mp h1).2) (hfin_ne cc c hc.symm)
                      · exact absurd (has_val.symm.trans (mem_filter.mp h1).2) (hfin_ne cc c hc.symm)
                      · rcases hpart7 t2 (mem_filter.mp h2).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hf_val))) (hfin_ne cb c0 hcb_ne0)
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hu_val))) (hfin_ne cb cc hccb.symm)
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans has_val))) (hfin_ne cb cc hccb.symm)
                        · exact absurd rfl hne
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb2_val))) (hfin_ne cb c4 (Ne.symm hc4_n.2.2.1))
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd1_val))) (hfin_ne cb ca hcab.symm)
                        · exact absurd (hb1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd2_val))) (hfin_ne5 cb)
                      · rcases hpart7 t2 (mem_filter.mp h2).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hf_val))) (hfin_ne c4 c0 hc4_n.1)
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hu_val))) (hfin_ne c4 cc hc4_n.2.2.2)
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans has_val))) (hfin_ne c4 cc hc4_n.2.2.2)
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb1_val))) (hfin_ne c4 cb hc4_n.2.2.1)
                        · exact absurd rfl hne
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd1_val))) (hfin_ne c4 ca hc4_n.2.1)
                        · exact absurd (hb2_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd2_val))) (hfin_ne5 c4)
                      · rcases hpart7 t2 (mem_filter.mp h2).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hf_val))) (hfin_ne ca c0 hca_ne0)
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hu_val))) (hfin_ne ca cc hcca.symm)
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans has_val))) (hfin_ne ca cc hcca.symm)
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb1_val))) (hfin_ne ca cb hcab)
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hb2_val))) (hfin_ne ca c4 (Ne.symm hc4_n.2.1))
                        · exact absurd rfl hne
                        · exact absurd (hd1_val.symm.trans ((mem_filter.mp h1).2.trans ((mem_filter.mp h2).2.symm.trans hd2_val))) (hfin_ne5 ca)
                      · exact absurd (hd2_val.symm.trans (mem_filter.mp h1).2).symm (hfin_ne5 c)
                    exact hdj
                  calc 3 + 3 * _ ≤ 3 + 3 * 1 := by gcongr
                    _ = 6 := by norm_num
              · -- NO 3rd Bad2 pair! So {c0, ca} and {c0, cb} are the ONLY Bad2 pairs, and u avoids both!
                push Not at h3rd
                obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
                  u as huT (mem_filter.mp has_0a).1 hu_ne_as hdj_uas
                  (hbad1_of_nF u as hu_nF has_nF hu_ne_as hdj_uas)
                  (fun e1 e2 he12 h3 hsub => by
                    have hc0_in := hall_Bad2_c0 e1 e2 he12 h3
                    have hu_in := hsub (mem_insert_self u {as})
                    simp only [mem_insert, mem_singleton] at hc0_in
                    rcases hc0_in with rfl | rfl
                    · by_cases h2a : e2 = ca
                      · subst h2a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.1 h1; exact (mem_filter.mp hu_0a).2.2 h2
                      · by_cases h2b : e2 = cb
                        · subst h2b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.1 h1; exact (mem_filter.mp hu_0b).2.2 h2
                        · exact h3rd e2 he12.symm h2a h2b h3
                    · by_cases h1a : e1 = ca
                      · subst h1a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.2 h1; exact (mem_filter.mp hu_0a).2.1 h2
                      · by_cases h1b : e1 = cb
                        · subst h1b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.2 h1; exact (mem_filter.mp hu_0b).2.1 h2
                        · have hEq : NT2 c0 e1 = NT2 e1 c0 := by ext t; simp only [NT2, mem_filter, or_comm]
                          exact h3rd e1 he12 h1a h1b (hEq ▸ h3))
                  (hbad3_triv u as)
                exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
            · -- as ≠ bs -> bs ∉ Hit2 c0 ca -> Disjoint u bs AND {u, bs} avoids ALL Bad2 pairs!
              have hbs_n0a : bs ∉ Hit2 c0 ca := fun hbs0a => by
                have hM_le2 : (Hit2 c0 ca ∩ Hit2 c0 cb).card ≤ 2 := by
                  have hsubM : Hit2 c0 ca ∩ Hit2 c0 cb ⊆ Hit3 {c0, ca, cb} := fun t ht =>
                    mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp ht).1).1, fun c hc => by
                      simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl
                      exact (mem_filter.mp (mem_inter.mp ht).1).2.1; exact (mem_filter.mp (mem_inter.mp ht).1).2.2; exact (mem_filter.mp (mem_inter.mp ht).2).2.2⟩
                  exact (card_le_card hsubM).trans (hno3cl {c0, ca, cb} (by rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm]), card_pair hcab]))
                have hu_ne_bs : u ≠ bs := fun h => hno_x1 bs (mem_filter.mp hbs_0b).1 hx2_bs (h ▸ hx1u)
                have hsub3 : ({u, as, bs} : Finset Block13) ⊆ Hit2 c0 ca ∩ Hit2 c0 cb :=
                  insert_subset huM (insert_subset (mem_inter.mpr ⟨has_0a, has_0b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbs0a, hbs_0b⟩)))
                have := (card_le_card hsub3).trans hM_le2
                rw [card_insert_of_notMem (by simp [hu_ne_as, hu_ne_bs]), card_pair hab_eq] at this; omega
              have hbs_dj_ca : Disjoint bs (sOf ca) := by
                by_contra hnd; exact hbs_n0a (mem_filter.mpr ⟨(mem_filter.mp hbs_0b).1, (mem_filter.mp hbs_0b).2.1, hnd⟩)
              have hu_ne_bs : u ≠ bs := fun h => hno_x1 bs (mem_filter.mp hbs_0b).1 hx2_bs (h ▸ hx1u)
              have hdj_ubs : Disjoint u bs := Finset.disjoint_left.mpr fun w hwu hwbs => by
                rw [hu_eq] at hwu; simp only [mem_insert, mem_singleton] at hwu
                rcases hwu with rfl | rfl | rfl
                · exact hno_x1 bs (mem_filter.mp hbs_0b).1 hx2_bs hwbs
                · exact Finset.disjoint_left.mp hbs_dj_ca hwbs hy1_a
                · exact hno_z1 bs (mem_filter.mp hbs_0b).1 hz2_bs hwbs
              have hbs_nF : bs ∈ T \ F := mem_sdiff.mpr ⟨(mem_filter.mp hbs_0b).1, fun h => by
                have hm := hF_sub_Bad2 c0 cb hcb_ne0.symm hNT_0b h
                rcases (mem_filter.mp hm).2 with h1 | h2; exact (mem_filter.mp hbs_0b).2.1 h1; exact (mem_filter.mp hbs_0b).2.2 h2⟩
              obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
                u bs huT (mem_filter.mp hbs_0b).1 hu_ne_bs hdj_ubs
                (hbad1_of_nF u bs hu_nF hbs_nF hu_ne_bs hdj_ubs)
                (fun e1 e2 he12 h3 hsub => by
                  have hc0_in := hall_Bad2_c0 e1 e2 he12 h3
                  have hu_in := hsub (mem_insert_self u {bs})
                  have hbs_in := hsub (mem_insert_of_mem (mem_singleton_self bs))
                  simp only [mem_insert, mem_singleton] at hc0_in
                  rcases hc0_in with rfl | rfl
                  · by_cases h2a : e2 = ca
                    · subst h2a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.1 h1; exact (mem_filter.mp hu_0a).2.2 h2
                    · by_cases h2b : e2 = cb
                      · subst h2b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.1 h1; exact (mem_filter.mp hu_0b).2.2 h2
                      · have hbs_cc := (h3rd_star e2 he12.symm h2a h2b h3).2.1 (mem_sdiff.mpr ⟨hbs_0b, hbs_n0a⟩)
                        rcases (mem_filter.mp hbs_in).2 with h1 | h2; exact (mem_filter.mp hbs_cc).2.1 h1; exact (mem_filter.mp hbs_cc).2.2 h2
                  · by_cases h1a : e1 = ca
                    · subst h1a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.2 h1; exact (mem_filter.mp hu_0a).2.1 h2
                    · by_cases h1b : e1 = cb
                      · subst h1b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.2 h1; exact (mem_filter.mp hu_0b).2.1 h2
                      · have hEq : NT2 c0 e1 = NT2 e1 c0 := by ext t; simp only [NT2, mem_filter, or_comm]
                        have hbs_cc := (h3rd_star e1 he12 h1a h1b (hEq ▸ h3)).2.1 (mem_sdiff.mpr ⟨hbs_0b, hbs_n0a⟩)
                        rcases (mem_filter.mp hbs_in).2 with h1 | h2; exact (mem_filter.mp hbs_cc).2.2 h1; exact (mem_filter.mp hbs_cc).2.1 h2)
                (hbad3_triv u bs)
              exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
          · -- as ∉ Hit2 c0 cb -> Disjoint u as AND {u, as} avoids ALL Bad2 pairs!
            have has_dj_cb : Disjoint as (sOf cb) := by
              by_contra hnd; exact has_0b (mem_filter.mpr ⟨(mem_filter.mp has_0a).1, (mem_filter.mp has_0a).2.1, hnd⟩)
            have hu_ne_as : u ≠ as := fun h => hno_x1 as (mem_filter.mp has_0a).1 hx2_as (h ▸ hx1u)
            have hdj_uas : Disjoint u as := Finset.disjoint_left.mpr fun w hwu hwas => by
              rw [hu_eq] at hwu; simp only [mem_insert, mem_singleton] at hwu
              rcases hwu with rfl | rfl | rfl
              · exact hno_x1 as (mem_filter.mp has_0a).1 hx2_as hwas
              · exact hno_y1 as (mem_filter.mp has_0a).1 hy2_as hwas
              · exact Finset.disjoint_left.mp has_dj_cb hwas hz1_b
            have has_nF : as ∈ T \ F := mem_sdiff.mpr ⟨(mem_filter.mp has_0a).1, fun h => by
              have hm := hF_sub_Bad2 c0 ca hca_ne0.symm hNT_0a h
              rcases (mem_filter.mp hm).2 with h1 | h2; exact (mem_filter.mp has_0a).2.1 h1; exact (mem_filter.mp has_0a).2.2 h2⟩
            obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
              u as huT (mem_filter.mp has_0a).1 hu_ne_as hdj_uas
              (hbad1_of_nF u as hu_nF has_nF hu_ne_as hdj_uas)
              (fun e1 e2 he12 h3 hsub => by
                have hc0_in := hall_Bad2_c0 e1 e2 he12 h3
                have hu_in := hsub (mem_insert_self u {as})
                have has_in := hsub (mem_insert_of_mem (mem_singleton_self as))
                simp only [mem_insert, mem_singleton] at hc0_in
                rcases hc0_in with rfl | rfl
                · by_cases h2a : e2 = ca
                  · subst h2a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.1 h1; exact (mem_filter.mp hu_0a).2.2 h2
                  · by_cases h2b : e2 = cb
                    · subst h2b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.1 h1; exact (mem_filter.mp hu_0b).2.2 h2
                    · have has_cc := (h3rd_star e2 he12.symm h2a h2b h3).1 (mem_sdiff.mpr ⟨has_0a, has_0b⟩)
                      rcases (mem_filter.mp has_in).2 with h1 | h2; exact (mem_filter.mp has_cc).2.1 h1; exact (mem_filter.mp has_cc).2.2 h2
                · by_cases h1a : e1 = ca
                  · subst h1a; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0a).2.2 h1; exact (mem_filter.mp hu_0a).2.1 h2
                  · by_cases h1b : e1 = cb
                    · subst h1b; rcases (mem_filter.mp hu_in).2 with h1 | h2; exact (mem_filter.mp hu_0b).2.2 h1; exact (mem_filter.mp hu_0b).2.1 h2
                    · have hEq : NT2 c0 e1 = NT2 e1 c0 := by ext t; simp only [NT2, mem_filter, or_comm]
                      have has_cc := (h3rd_star e1 he12 h1a h1b (hEq ▸ h3)).1 (mem_sdiff.mpr ⟨has_0a, has_0b⟩)
                      rcases (mem_filter.mp has_in).2 with h1 | h2; exact (mem_filter.mp has_cc).2.2 h1; exact (mem_filter.mp has_cc).2.1 h2)
              (hbad3_triv u as)
            exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
        · -- Subcase 4b: UNIQUE Bad2 pair {c1, c2}!
          push Not at hEx2nd
          have hH12_nF : ∀ h ∈ Hit2 c1 c2, h ∈ T \ F := fun h hh => mem_sdiff.mpr ⟨(mem_filter.mp hh).1, fun hF => by
            have hm := hF_sub_Bad2 c1 c2 h12 hBad12 hF
            rcases (mem_filter.mp hm).2 with h1 | h2; exact (mem_filter.mp hh).2.1 h1; exact (mem_filter.mp hh).2.2 h2⟩
          have hbad2_of_hit : ∀ a b : Block13, a ∈ Hit2 c1 c2 →
              ∀ e1 e2 : Fin 5, e1 ≠ e2 → (NT2 e1 e2).card = 3 → ¬ ({a, b} ⊆ NT2 e1 e2) := fun a b ha e1 e2 he12 h3 hsub => by
            by_cases hEq : ({e1, e2} : Finset (Fin 5)) = {c1, c2}
            · have ha_in := hsub (mem_insert_self a {b})
              have hiff : ∀ x, (x = e1 ∨ x = e2) ↔ (x = c1 ∨ x = c2) := fun x => by
                simpa only [mem_insert, mem_singleton] using (Finset.ext_iff.mp hEq x)
              rcases (mem_filter.mp ha_in).2 with h' | h'
              · rcases (hiff e1).mp (Or.inl rfl) with rfl | rfl; exact (mem_filter.mp ha).2.1 h'; exact (mem_filter.mp ha).2.2 h'
              · rcases (hiff e2).mp (Or.inr rfl) with rfl | rfl; exact (mem_filter.mp ha).2.1 h'; exact (mem_filter.mp ha).2.2 h'
            · exact hEx2nd e1 e2 he12 hEq h3
          by_cases hH_disj : ∃ h1 ∈ Hit2 c1 c2, ∃ h2 ∈ Hit2 c1 c2, Disjoint h1 h2
          · obtain ⟨h1, hh1, h2, hh2, hdj⟩ := hH_disj
            have hh12 : h1 ≠ h2 := fun h => by
              rw [h, disjoint_self] at hdj
              have := hcard3 h2 (mem_filter.mp (show h2 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp hh2).1)).1
              rw [hdj] at this; simp at this
            obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
              h1 h2 (mem_filter.mp hh1).1 (mem_filter.mp hh2).1 hh12 hdj
              (hbad1_of_nF h1 h2 (hH12_nF h1 hh1) (hH12_nF h2 hh2) hh12 hdj)
              (hbad2_of_hit h1 h2 hh1) (hbad3_triv h1 h2)
            exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
          · push Not at hH_disj
            have hH_pw : ∀ a ∈ Hit2 c1 c2, ∀ b ∈ Hit2 c1 c2, (a ∩ b).Nonempty := fun a ha b hb =>
              not_disjoint_iff.mp (hH_disj a ha b hb) |> fun ⟨x, hx1, hx2⟩ => ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
            have hle1 := star5_H4_pasch_hit_le1 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12 hH12_4 hH_pw
            have hNT_eq_sd : NT2 c1 c2 = T \ Hit2 c1 c2 := by
              ext t; simp only [NT2, Hit2, mem_filter, mem_sdiff, not_and, not_not]; constructor
              · rintro ⟨ht, h1 | h2⟩; exact ⟨ht, fun _ h1' => absurd h1 h1'⟩; exact ⟨ht, fun _ _ => h2⟩
              · rintro ⟨ht, h⟩; refine ⟨ht, ?_⟩; by_cases h1 : Disjoint t (sOf c1); exact Or.inl h1; exact Or.inr (h ht h1)
            have hNT_nF_ge2 : 2 ≤ (NT2 c1 c2 \ F).card := by
              rw [card_sdiff_of_subset (hF_sub_Bad2 c1 c2 h12 hBad12), hBad12]; omega
            obtain ⟨x, hx⟩ := card_pos.mp (by
              have hle : ((NT2 c1 c2 \ F) ∩ ((T \ Hit2 c1 c2).filter fun u => ∀ h ∈ Hit2 c1 c2, ¬ Disjoint u h)).card ≤ 1 :=
                (card_le_card inter_subset_right).trans hle1
              have hsd := card_sdiff_add_card_inter (NT2 c1 c2 \ F) ((T \ Hit2 c1 c2).filter fun u => ∀ h ∈ Hit2 c1 c2, ¬ Disjoint u h)
              omega : 0 < ((NT2 c1 c2 \ F) \ ((T \ Hit2 c1 c2).filter fun u => ∀ h ∈ Hit2 c1 c2, ¬ Disjoint u h)).card)
            have hx_NT : x ∈ NT2 c1 c2 := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
            have hx_nF' : x ∉ F := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
            have hx_not_all : ¬ ∀ h ∈ Hit2 c1 c2, ¬ Disjoint x h := fun hall =>
              (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hNT_eq_sd ▸ hx_NT, hall⟩)
            push Not at hx_not_all
            obtain ⟨h1, hh1, hdj_xh⟩ := hx_not_all
            have hx_ne_h1 : h1 ≠ x := fun h => by
              subst h; rcases (mem_filter.mp hx_NT).2 with h1' | h2'; exact (mem_filter.mp hh1).2.1 h1'; exact (mem_filter.mp hh1).2.2 h2'
            obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
              h1 x (mem_filter.mp hh1).1 (mem_filter.mp hx_NT).1 hx_ne_h1 hdj_xh.symm
              (hbad1_of_nF h1 x (hH12_nF h1 hh1) (mem_sdiff.mpr ⟨(mem_filter.mp hx_NT).1, hx_nF'⟩) hx_ne_h1 hdj_xh.symm)
              (hbad2_of_hit h1 x hh1) (hbad3_triv h1 x)
            exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩
      · -- Subcase 4a: ZERO Bad2 pairs! Just find ANY disjoint pair {a, b} ⊆ T \ F!
        push Not at hExBad2
        have hExDisj : ∃ a ∈ T \ F, ∃ b ∈ T \ F, Disjoint a b := by
          by_contra hclq; push Not at hclq
          by_cases hF0 : F.card = 0
          · have hF_emp : F = ∅ := card_eq_zero.mp hF0
            refine hnoK7 T (fun t ht => (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ ht)).1) hT7 fun a ha b hb => ?_
            obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp (hclq a (by rw [hF_emp, sdiff_empty]; exact ha) b (by rw [hF_emp, sdiff_empty]; exact hb))
            exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
          · have hF1 : F.card = 1 := by omega
            obtain ⟨f, hf_eq⟩ := card_eq_one.mp hF1
            obtain ⟨c0, hc0_eq⟩ := (mem_filter.mp (hf_eq ▸ mem_singleton_self f)).2
            have hK7_sub : insert (sOf c0) (T \ F) ⊆ L3 := insert_subset (hsOf_mem c0)
              (fun t ht => (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_sdiff.mp ht).1)).1)
            have hs0_nTF : sOf c0 ∉ T \ F := fun h =>
              (mem_filter.mp (show sOf c0 ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_sdiff.mp h).1)).2 (hsOf_v0 c0)
            have hK7_c : (insert (sOf c0) (T \ F)).card = 7 := by
              have hF_sub : F ⊆ T := filter_subset _ _
              rw [card_insert_of_notMem hs0_nTF, card_sdiff_of_subset hF_sub, hT7, hF1]
            refine hnoK7 (insert (sOf c0) (T \ F)) hK7_sub hK7_c fun a ha b hb => ?_
            rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
            · exact ⟨v0, mem_inter.mpr ⟨hsOf_v0 c0, hsOf_v0 c0⟩⟩
            · have hnd : ¬ Disjoint b (sOf c0) := fun hdj =>
                (mem_sdiff.mp hb').2 (hf_eq.symm ▸ (hc0_eq ▸ mem_filter.mpr ⟨(mem_sdiff.mp hb').1, hdj⟩))
              obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hnd; exact ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩
            · have hnd : ¬ Disjoint a (sOf c0) := fun hdj =>
                (mem_sdiff.mp ha').2 (hf_eq.symm ▸ (hc0_eq ▸ mem_filter.mpr ⟨(mem_sdiff.mp ha').1, hdj⟩))
              obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hnd; exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
            · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp (hclq a ha' b hb'); exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
        obtain ⟨a, ha, b, hb, hdj⟩ := hExDisj
        have hab : a ≠ b := fun h => by
          rw [h, disjoint_self] at hdj
          have := hcard3 b (mem_filter.mp (show b ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_sdiff.mp hb).1)).1
          rw [hdj] at this; simp at this
        obtain ⟨c3, S, hc3, hScov, hSstar, hv0n5, hS6⟩ := star5_bal6_of_pair L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def hT7
          a b (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab hdj
          (hbad1_of_nF a b ha hb hab hdj)
          (fun e1 e2 he12 h3 _ => hExBad2 e1 e2 he12 h3) (hbad3_triv a b)
        exact ⟨c3, S, hc3, hScov, hSstar, hv0n5, Or.inl hS6⟩

/-- Shrink `S` to the exact union of blocks of each color: preserves `hS_cov`, `|S' c| ≤ |S c|`,
`v0 ∉ S' 5`, star-containment (up to `v0 ∈ S' c` for all `c : Fin 5`), and adds
`∀ v, (univ.filter (fun c => v ∈ S' c)).card ≤ d3 v` and `S' c` is a biUnion of disjoint triples. -/
lemma shrink_star5_S (L3 : Finset Block13)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A))
    (hv0_n5 : v0 ∉ S 5) :
    let S' : Fin 6 → Finset (Fin 13) := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    (∀ A : ↑L3, A.1 ⊆ S' (c3 A)) ∧
    (∀ c : Fin 6, S' c ⊆ S c) ∧
    (∀ c : Fin 6, (S' c).card ≤ (S c).card) ∧
    v0 ∉ S' 5 ∧
    (∀ c : Fin 5, v0 ∈ S' ⟨c.1, by omega⟩) ∧
    (∀ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ S' c).card ≤ (L3.filter fun b => v ∈ b).card) ∧
    (∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) := by
  intro S'
  have hcov' : ∀ A : ↑L3, A.1 ⊆ S' (c3 A) := fun A v hv =>
    mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv⟩
  have hsub' : ∀ c : Fin 6, S' c ⊆ S c := fun c v hv => by
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hA).2 ▸ hS_cov A hvA
  have hv0_n5' : v0 ∉ S' 5 := fun h => hv0_n5 (hsub' 5 h)
  -- The 5 star triples {sOf c} all contain v0 and get 5 distinct colors in Fin 5 (since v0 ∉ S 5)!
  have hstar_lt5 : ∀ c : Fin 5, (c3 ⟨sOf c, hsOf_mem c⟩).1 < 5 := fun c => by
    by_contra hge; push Not at hge
    have h5 : c3 ⟨sOf c, hsOf_mem c⟩ = 5 := Fin.ext (by omega)
    exact hv0_n5 (h5 ▸ hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c))
  have hstar_inj : Function.Injective (fun c : Fin 5 => (⟨(c3 ⟨sOf c, hsOf_mem c⟩).1, hstar_lt5 c⟩ : Fin 5)) := by
    intro c1 c2 heq
    by_contra hne
    have hneA : (⟨sOf c1, hsOf_mem c1⟩ : ↑L3) ≠ ⟨sOf c2, hsOf_mem c2⟩ := fun h =>
      hne (hsOf_inj (congrArg Subtype.val h))
    have hne_c := hc3 _ _ hneA ⟨v0, mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩⟩
    exact hne_c (Fin.ext (congrArg (fun x : Fin 5 => x.1) heq))
  have hstar_surj : Function.Surjective (fun c : Fin 5 => (⟨(c3 ⟨sOf c, hsOf_mem c⟩).1, hstar_lt5 c⟩ : Fin 5)) :=
    Finite.injective_iff_surjective.mp hstar_inj
  have hv0_mem5 : ∀ c : Fin 5, v0 ∈ S' ⟨c.1, by omega⟩ := fun c => by
    obtain ⟨c', hc'⟩ := hstar_surj c
    have heq : c3 ⟨sOf c', hsOf_mem c'⟩ = ⟨c.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hc')
    exact heq ▸ hcov' ⟨sOf c', hsOf_mem c'⟩ (hsOf_v0 c')
  have hvcnt : ∀ v : Fin 13, (Finset.univ.filter fun c : Fin 6 => v ∈ S' c).card ≤ (L3.filter fun b => v ∈ b).card := by
    intro v
    have hmap : ∀ c ∈ Finset.univ.filter (fun c : Fin 6 => v ∈ S' c), ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1 := fun c hc => by
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      exact ⟨A, (mem_filter.mp hA).2, hvA⟩
    refine card_le_card_of_injOn
      (fun c => if h : c ∈ Finset.univ.filter (fun c : Fin 6 => v ∈ S' c) then (hmap c h).choose.1 else ∅)
      (fun c hc => by
        have hc' : c ∈ Finset.univ.filter (fun c : Fin 6 => v ∈ S' c) := mem_coe.mp hc
        dsimp only; rw [dif_pos hc']
        exact mem_coe.mpr (mem_filter.mpr ⟨(hmap c hc').choose.2, (hmap c hc').choose_spec.2⟩))
      (fun c1 h1 c2 h2 heq => by
        have h1' : c1 ∈ Finset.univ.filter (fun c : Fin 6 => v ∈ S' c) := mem_coe.mp h1
        have h2' : c2 ∈ Finset.univ.filter (fun c : Fin 6 => v ∈ S' c) := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        have hAeq : (hmap c1 h1').choose = (hmap c2 h2').choose := Subtype.ext heq
        rw [← (hmap c1 h1').choose_spec.1, ← (hmap c2 h2').choose_spec.1, hAeq])
  refine ⟨hcov', hsub', fun c => card_le_card (hsub' c), hv0_n5', hv0_mem5, hvcnt, fun c v hv => ?_⟩
  obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
  exact ⟨A, (mem_filter.mp hA).2, hvA⟩

set_option maxHeartbeats 800000 in
/-- Helper: decompose a `(3,2,2,2,2,1)` shrunk coloring when `(S' c0).card > 6`:
`c0` has star triple `sOf cs0` plus two disjoint non-star triples `t_a, t_b` (`|S' c0| = 9`),
color `5` has a single non-star triple `t5` (`|S' 5| = 3`). If `Disjoint t_a t5` or `Disjoint t_b t5`,
recoloring that triple to color `5` yields a `bal6` coloring! -/
lemma recolor_322221_to_bal6_or_hits (L3 : Finset Block13)
    (hcard3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → Block13)
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S' : Fin 6 → Finset (Fin 13))
    (hS'_cov : ∀ A : ↑L3, A.1 ⊆ S' (c3 A))
    (hS'_mem : ∀ c : Fin 6, ∀ v ∈ S' c, ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (hv0_n5 : v0 ∉ S' 5)
    (c0 : Fin 5) (hS_c0_gt6 : 6 < (S' ⟨c0.1, by omega⟩).card)
    (hS_c0_le9 : (S' ⟨c0.1, by omega⟩).card ≤ 9)
    (hS_5_eq3 : (S' 5).card = 3)
    (hS_oth6 : ∀ c : Fin 5, c ≠ c0 → (S' ⟨c.1, by omega⟩).card ≤ 6) :
    (∃ (c3' : ↑L3 → Fin 6) (S'' : Fin 6 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) ∧
      (∀ A : ↑L3, A.1 ⊆ S'' (c3' A)) ∧
      v0 ∉ S'' 5 ∧
      (∀ c : Fin 6, (S'' c).card ≤ 6)) ∨
    (∃ (cs0 : Fin 5) (t_a t_b t5 : Block13),
      c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩ ∧
      ∃ (hta : t_a ∈ L3) (htb : t_b ∈ L3) (ht5 : t5 ∈ L3),
        v0 ∉ t_a ∧ v0 ∉ t_b ∧ v0 ∉ t5 ∧
        c3 ⟨t_a, hta⟩ = ⟨c0.1, by omega⟩ ∧
        c3 ⟨t_b, htb⟩ = ⟨c0.1, by omega⟩ ∧
        c3 ⟨t5, ht5⟩ = 5 ∧
        Disjoint (sOf cs0) t_a ∧ Disjoint (sOf cs0) t_b ∧ Disjoint t_a t_b ∧
        S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (t_a ∪ t_b) ∧
        (S' ⟨c0.1, by omega⟩).card = 9 ∧
        S' 5 = t5 ∧
        (t_a ∩ t5).Nonempty ∧ (t_b ∩ t5).Nonempty) := by
  -- Find the unique star triple of color c0
  have hstar_lt5 : ∀ c : Fin 5, (c3 ⟨sOf c, hsOf_mem c⟩).1 < 5 := fun c => by
    by_contra hge; push Not at hge
    exact hv0_n5 ((Fin.ext (by omega) : c3 ⟨sOf c, hsOf_mem c⟩ = 5) ▸ hS'_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c))
  have hstar_inj : Function.Injective (fun c : Fin 5 => (⟨(c3 ⟨sOf c, hsOf_mem c⟩).1, hstar_lt5 c⟩ : Fin 5)) := by
    intro a b heq; by_contra hne
    have hneA : (⟨sOf a, hsOf_mem a⟩ : ↑L3) ≠ ⟨sOf b, hsOf_mem b⟩ := fun h => hne (hsOf_inj (congrArg Subtype.val h))
    exact hc3 _ _ hneA ⟨v0, mem_inter.mpr ⟨hsOf_v0 a, hsOf_v0 b⟩⟩ (Fin.ext (congrArg (fun x : Fin 5 => x.1) heq))
  obtain ⟨cs0, hcs0⟩ := Finite.injective_iff_surjective.mp hstar_inj c0
  have hcs0_eq : c3 ⟨sOf cs0, hsOf_mem cs0⟩ = ⟨c0.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hcs0)
  -- Find the unique triple t5 of color 5
  have h5_ne : (S' 5).Nonempty := card_pos.mp (by omega)
  obtain ⟨v5, hv5⟩ := h5_ne
  obtain ⟨A5, hA5_c, hv5_A5⟩ := hS'_mem 5 v5 hv5
  have hS5_eq : S' 5 = A5.1 := (eq_of_subset_of_card_le (hA5_c ▸ hS'_cov A5) (by rw [hcard3 _ A5.2, hS_5_eq3])).symm
  have hA5_nv0 : v0 ∉ A5.1 := fun h => hv0_n5 (hS5_eq ▸ h)
  -- Find the non-star triples of color c0 (must be >= 2 since |S' c0| > 6, and <= 2 since |S' c0| <= 9!)
  let C0ns := L3.attach.filter fun A : ↑L3 => c3 A = ⟨c0.1, by omega⟩ ∧ v0 ∉ A.1
  have hC0_ge2 : 2 ≤ C0ns.card := by
    by_contra hlt; push Not at hlt
    have hsub_le6 : (S' ⟨c0.1, by omega⟩).card ≤ 6 := by
      by_cases h0 : C0ns.card = 0
      · have hsub : S' ⟨c0.1, by omega⟩ ⊆ sOf cs0 := fun v hv => by
          obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
          by_cases hv0A : v0 ∈ A.1
          · have hA_eq : A = ⟨sOf cs0, hsOf_mem cs0⟩ := by
              by_contra hne
              exact hc3 A ⟨sOf cs0, hsOf_mem cs0⟩ hne ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs0⟩⟩ (hAc.trans hcs0_eq.symm)
            have hAv : A.1 = sOf cs0 := congrArg Subtype.val hA_eq
            rw [← hAv]; exact hvA
          · exfalso
            have : A ∈ C0ns := mem_filter.mpr ⟨mem_attach _ _, hAc, hv0A⟩
            exact absurd (card_pos.mpr ⟨A, this⟩) (by omega)
        exact (card_le_card hsub).trans (by rw [hcard3 _ (hsOf_mem cs0)]; omega)
      · have h1 : C0ns.card = 1 := by omega
        obtain ⟨Aa, hAa_eq⟩ := card_eq_one.mp h1
        have hsub : S' ⟨c0.1, by omega⟩ ⊆ sOf cs0 ∪ Aa.1 := fun v hv => by
          obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
          by_cases hv0A : v0 ∈ A.1
          · have hA_eq : A = ⟨sOf cs0, hsOf_mem cs0⟩ := by
              by_contra hne
              exact hc3 A ⟨sOf cs0, hsOf_mem cs0⟩ hne ⟨v0, mem_inter.mpr ⟨hv0A, hsOf_v0 cs0⟩⟩ (hAc.trans hcs0_eq.symm)
            have hAv : A.1 = sOf cs0 := congrArg Subtype.val hA_eq
            exact mem_union_left _ (hAv ▸ hvA)
          · have hA_eq : A = Aa := mem_singleton.mp (hAa_eq ▸ mem_filter.mpr ⟨mem_attach _ _, hAc, hv0A⟩)
            exact mem_union_right _ (congrArg Subtype.val hA_eq ▸ hvA)
        calc (S' ⟨c0.1, by omega⟩).card ≤ (sOf cs0 ∪ Aa.1).card := card_le_card hsub
          _ ≤ (sOf cs0).card + Aa.1.card := card_union_le _ _
          _ = 6 := by rw [hcard3 _ (hsOf_mem cs0), hcard3 _ Aa.2]
    omega
  obtain ⟨Aa, hAa, Ab, hAb, hAab⟩ := one_lt_card.mp (by omega : 1 < C0ns.card)
  have hAa_c : c3 Aa = ⟨c0.1, by omega⟩ := (mem_filter.mp hAa).2.1
  have hAa_nv0 : v0 ∉ Aa.1 := (mem_filter.mp hAa).2.2
  have hAb_c : c3 Ab = ⟨c0.1, by omega⟩ := (mem_filter.mp hAb).2.1
  have hAb_nv0 : v0 ∉ Ab.1 := (mem_filter.mp hAb).2.2
  have hne_sa : (⟨sOf cs0, hsOf_mem cs0⟩ : ↑L3) ≠ Aa := fun h => hAa_nv0 (h ▸ hsOf_v0 cs0)
  have hne_sb : (⟨sOf cs0, hsOf_mem cs0⟩ : ↑L3) ≠ Ab := fun h => hAb_nv0 (h ▸ hsOf_v0 cs0)
  have hd_sa : Disjoint (sOf cs0) Aa.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 _ _ hne_sa (nonempty_iff_ne_empty.mpr hne) (hcs0_eq.trans hAa_c.symm))
  have hd_sb : Disjoint (sOf cs0) Ab.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 _ _ hne_sb (nonempty_iff_ne_empty.mpr hne) (hcs0_eq.trans hAb_c.symm))
  have hd_ab : Disjoint Aa.1 Ab.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 _ _ hAab (nonempty_iff_ne_empty.mpr hne) (hAa_c.trans hAb_c.symm))
  have hU_sub : sOf cs0 ∪ (Aa.1 ∪ Ab.1) ⊆ S' ⟨c0.1, by omega⟩ :=
    union_subset (hcs0_eq ▸ hS'_cov ⟨sOf cs0, hsOf_mem cs0⟩)
      (union_subset (hAa_c ▸ hS'_cov Aa) (hAb_c ▸ hS'_cov Ab))
  have hU_card : (sOf cs0 ∪ (Aa.1 ∪ Ab.1)).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd_sa, hd_sb⟩), card_union_of_disjoint hd_ab,
      hcard3 _ (hsOf_mem cs0), hcard3 _ Aa.2, hcard3 _ Ab.2]
  have hSc0_eq : S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (Aa.1 ∪ Ab.1) :=
    (eq_of_subset_of_card_le hU_sub (by omega)).symm
  have hSc0_9 : (S' ⟨c0.1, by omega⟩).card = 9 := by rw [hSc0_eq, hU_card]
  -- Helper: if a block X ∈ {Aa, Ab} is disjoint from A5, move X from c0 to 5 -> bal6!
  have hmove_bal6 : ∀ (X Y : ↑L3), X ≠ Y →
      c3 X = ⟨c0.1, by omega⟩ → c3 Y = ⟨c0.1, by omega⟩ →
      v0 ∉ X.1 → v0 ∉ Y.1 →
      S' ⟨c0.1, by omega⟩ = sOf cs0 ∪ (X.1 ∪ Y.1) →
      Disjoint (sOf cs0) X.1 → Disjoint (sOf cs0) Y.1 → Disjoint X.1 Y.1 →
      Disjoint X.1 A5.1 →
      ∃ (c3' : ↑L3 → Fin 6) (S'' : Fin 6 → Finset (Fin 13)),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) ∧
        (∀ A : ↑L3, A.1 ⊆ S'' (c3' A)) ∧
        v0 ∉ S'' 5 ∧ (∀ c : Fin 6, (S'' c).card ≤ 6) := by
    intro X Y hXY hXc hYc hXnv0 hYnv0 hSc0_XY hd_sX hd_sY hd_XY hdj_X5
    let c3' : ↑L3 → Fin 6 := fun A => if A = X then 5 else c3 A
    let S'' : Fin 6 → Finset (Fin 13) := fun c =>
      if c = 5 then A5.1 ∪ X.1
      else if c = ⟨c0.1, by omega⟩ then sOf cs0 ∪ Y.1
      else S' c
    have hc0_ne5 : (⟨c0.1, by omega⟩ : Fin 6) ≠ 5 := fun h => by
      have := congrArg (fun x : Fin 6 => x.1) h; dsimp only at this; omega
    refine ⟨c3', S'', ?_, ?_, ?_, ?_⟩
    · intro A B hAB hinter heq
      dsimp only [c3'] at heq
      by_cases hAX : A = X <;> by_cases hBX : B = X
      · exact hAB (hAX.trans hBX.symm)
      · rw [if_pos hAX, if_neg hBX] at heq
        have hB5 : c3 B = 5 := heq.symm
        have hB_eq : B.1 ⊆ A5.1 := hS5_eq ▸ (hB5 ▸ hS'_cov B)
        obtain ⟨w, hw⟩ := hinter
        exact Finset.disjoint_left.mp hdj_X5 (hAX ▸ (mem_inter.mp hw).1) (hB_eq (mem_inter.mp hw).2)
      · rw [if_neg hAX, if_pos hBX] at heq
        have hA5' : c3 A = 5 := heq
        have hA_eq : A.1 ⊆ A5.1 := hS5_eq ▸ (hA5' ▸ hS'_cov A)
        obtain ⟨w, hw⟩ := hinter
        exact Finset.disjoint_left.mp hdj_X5 (hBX ▸ (mem_inter.mp hw).2) (hA_eq (mem_inter.mp hw).1)
      · rw [if_neg hAX, if_neg hBX] at heq
        exact hc3 A B hAB hinter heq
    · intro A
      dsimp only [c3', S'']
      by_cases hAX : A = X
      · subst hAX; simp [subset_union_right]
      · rw [if_neg hAX]
        by_cases hA5c : c3 A = 5
        · rw [hA5c, if_pos rfl]
          exact (hS5_eq ▸ (hA5c ▸ hS'_cov A)).trans subset_union_left
        · rw [if_neg hA5c]
          by_cases hAc0 : c3 A = ⟨c0.1, by omega⟩
          · rw [hAc0, if_pos rfl]
            intro v hvA
            have hvSc0 : v ∈ S' ⟨c0.1, by omega⟩ := hAc0 ▸ hS'_cov A hvA
            rw [hSc0_XY] at hvSc0
            rcases mem_union.mp hvSc0 with hvs | hvXY
            · exact mem_union_left _ hvs
            · rcases mem_union.mp hvXY with hvX | hvY
              · exfalso
                exact hc3 A X hAX ⟨v, mem_inter.mpr ⟨hvA, hvX⟩⟩ (hAc0.trans hXc.symm)
              · exact mem_union_right _ hvY
          · rw [if_neg hAc0]; exact hS'_cov A
    · dsimp only [S'']; rw [if_pos rfl, mem_union]; push Not; exact ⟨hA5_nv0, hXnv0⟩
    · intro c
      dsimp only [S'']
      by_cases h5 : c = 5
      · rw [if_pos h5]
        exact (card_union_le _ _).trans (by rw [hcard3 _ A5.2, hcard3 _ X.2])
      · rw [if_neg h5]
        by_cases hc0' : c = ⟨c0.1, by omega⟩
        · rw [if_pos hc0']
          exact (card_union_le _ _).trans (by rw [hcard3 _ (hsOf_mem cs0), hcard3 _ Y.2])
        · rw [if_neg hc0']
          have hlt5 : c.1 < 5 := by
            have := c.2; by_contra hge; exact h5 (Fin.ext (by omega))
          have hne_c0 : (⟨c.1, hlt5⟩ : Fin 5) ≠ c0 := fun h => hc0' (Fin.ext (congrArg (fun x : Fin 5 => x.1) h))
          exact hS_oth6 ⟨c.1, hlt5⟩ hne_c0
  by_cases hdja : Disjoint Aa.1 A5.1
  · exact Or.inl (hmove_bal6 Aa Ab hAab hAa_c hAb_c hAa_nv0 hAb_nv0 hSc0_eq hd_sa hd_sb hd_ab hdja)
  · by_cases hdjb : Disjoint Ab.1 A5.1
    · exact Or.inl (hmove_bal6 Ab Aa hAab.symm hAb_c hAa_c hAb_nv0 hAa_nv0
        (by rw [hSc0_eq, union_comm Aa.1 Ab.1]) hd_sb hd_sa hd_ab.symm hdjb)
    · refine Or.inr ⟨cs0, Aa.1, Ab.1, A5.1, hcs0_eq, Aa.2, Ab.2, A5.2,
        hAa_nv0, hAb_nv0, hA5_nv0, hAa_c, hAb_c, hA5_c, hd_sa, hd_sb, hd_ab,
        hSc0_eq, hSc0_9, hS5_eq, ?_, ?_⟩
      · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hdja; exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      · obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hdjb; exact ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩

end E19H2NonStar

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hb3 hMcore hL12 hv5 hd5 hnoK7 hno3s hno_bal6 hno_322221
  open Finset in
  have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := hb3 b (mem_filter.mp hb).1; have h2 := (mem_filter.mp hb).2; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  obtain ⟨v0, hv0_5⟩ := hv5
  let eStar := (L3.filter fun b => v0 ∈ b).equivFinOfCardEq hv0_5
  let sOf : Fin 5 → Finset (Fin 13) := fun c => (eStar.symm c).1
  have hsOf_mem : ∀ c, sOf c ∈ L3 := fun c => (Finset.mem_filter.mp (eStar.symm c).2).1
  have hsOf_v0 : ∀ c, v0 ∈ sOf c := fun c => (Finset.mem_filter.mp (eStar.symm c).2).2
  have hsOf_inj : Function.Injective sOf := fun a b h => eStar.symm.injective (Subtype.ext h)
  have hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf := by
    ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hb => ⟨eStar ⟨b, hb⟩, by simp [sOf]⟩, fun ⟨c, hc⟩ => hc ▸ (eStar.symm c).2⟩
  let T := L3.filter fun b => v0 ∉ b
  have hT7 : T.card = 7 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := L3) (p := fun b => v0 ∈ b)
    rw [hv0_5, hL12] at hsp; change 5 + T.card = 12 at hsp; omega
  obtain ⟨c3, S, hc3, hS_cov, _, hv0_n5, hbal_or_32⟩ :=
    E19H2NonStar.exists_star5_bal6_7 L3 hcard3 hlin3 hnoK7 hno3s v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T rfl hT7
  rcases hbal_or_32 with hbal6 | ⟨c0, hS_c0_le9, hS_5_eq3, hS_oth6⟩
  · exact hno_bal6 ⟨v0, c3, S, hv0_5, hc3, hS_cov, hv0_n5, hbal6⟩
  · have hsh := E19H2NonStar.shrink_star5_S L3 v0 sOf hsOf_mem hsOf_v0 hsOf_inj c3 hc3 S hS_cov hv0_n5
    set S' : Fin 6 → Finset (Fin 13) := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    obtain ⟨hS'_cov, hS'_sub, hS'_card, hv0_n5', _, _, hS'_mem⟩ := hsh
    have hS'_oth6 : ∀ c : Fin 5, c ≠ c0 → (S' ⟨c.1, by omega⟩).card ≤ 6 := fun c hne =>
      (hS'_card ⟨c.1, by omega⟩).trans (hS_oth6 c hne)
    by_cases hle6 : (S' ⟨c0.1, by omega⟩).card ≤ 6
    · refine hno_bal6 ⟨v0, c3, S', hv0_5, hc3, hS'_cov, hv0_n5', fun c => ?_⟩
      by_cases h5 : c = 5
      · rw [h5]; exact (hS'_card 5).trans (by omega)
      · have hlt : c.1 < 5 := by omega
        by_cases hc0 : (⟨c.1, hlt⟩ : Fin 5) = c0
        · have heq : c = ⟨c0.1, by omega⟩ := Fin.ext (congrArg (fun x : Fin 5 => x.1) hc0)
          rw [heq]; exact hle6
        · exact hS'_oth6 ⟨c.1, hlt⟩ hc0
    · push Not at hle6
      have hS'_c0_le9 : (S' ⟨c0.1, by omega⟩).card ≤ 9 := (hS'_card ⟨c0.1, by omega⟩).trans hS_c0_le9
      have hS'_5_le3 : (S' 5).card ≤ 3 := (hS'_card 5).trans (by omega)
      by_cases h5ne : (S' 5).Nonempty
      · obtain ⟨v5, hv5'⟩ := h5ne
        obtain ⟨A5, hA5c, hv5A⟩ := hS'_mem 5 v5 hv5'
        have hS'_5_eq3 : (S' 5).card = 3 := by
          have hge3 : 3 ≤ (S' 5).card := by rw [← hcard3 A5.1 A5.2]; exact Finset.card_le_card (hA5c ▸ hS'_cov A5)
          omega
        rcases E19H2NonStar.recolor_322221_to_bal6_or_hits L3 hcard3 hlin3 v0 sOf hsOf_mem hsOf_v0 hsOf_inj
            c3 hc3 S' hS'_cov hS'_mem hv0_n5' c0 hle6 hS'_c0_le9 hS'_5_eq3 hS'_oth6 with
            ⟨c3', S'', hc3', hS''_cov, hv0_n5'', hS''_6⟩ |
            ⟨cs0, t_a, t_b, t5, hcs0_eq, hta, htb, ht5, hta_nv0, htb_nv0, ht5_nv0, hta_c, htb_c, ht5_c,
              hd_sa, hd_sb, hd_ab, hSc0_eq, hSc0_9, hS5_eq, hxa_ne, hxb_ne⟩
        · exact hno_bal6 ⟨v0, c3', S'', hv0_5, hc3', hS''_cov, hv0_n5'', hS''_6⟩
        · refine hno_322221 ⟨v0, c3, S', c0, hv0_5, hc3, hS'_cov, hS'_mem, hv0_n5', hSc0_9, hS'_5_eq3, hS'_oth6, ?_⟩
          intro A hAc hAnv0
          by_cases hAa : A = ⟨t_a, hta⟩
          · rw [hAa, hS5_eq]; exact hxa_ne
          · by_cases hAb : A = ⟨t_b, htb⟩
            · rw [hAb, hS5_eq]; exact hxb_ne
            · exfalso
              have hne_s : A ≠ ⟨sOf cs0, hsOf_mem cs0⟩ := fun h => hAnv0 (h ▸ hsOf_v0 cs0)
              have hdj_s : Disjoint A.1 (sOf cs0) := Finset.disjoint_iff_inter_eq_empty.mpr (by
                by_contra hne; exact hc3 _ _ hne_s (Finset.nonempty_iff_ne_empty.mpr hne) (hAc.trans hcs0_eq.symm))
              have hdj_a : Disjoint A.1 t_a := Finset.disjoint_iff_inter_eq_empty.mpr (by
                by_contra hne; exact hc3 _ _ hAa (Finset.nonempty_iff_ne_empty.mpr hne) (hAc.trans hta_c.symm))
              have hdj_b : Disjoint A.1 t_b := Finset.disjoint_iff_inter_eq_empty.mpr (by
                by_contra hne; exact hc3 _ _ hAb (Finset.nonempty_iff_ne_empty.mpr hne) (hAc.trans htb_c.symm))
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard3 A.1 A.2]; omega : 0 < A.1.card)
              have hxU : x ∈ sOf cs0 ∪ (t_a ∪ t_b) := hSc0_eq ▸ (hAc ▸ hS'_cov A hx)
              rcases Finset.mem_union.mp hxU with hs | hab
              · exact Finset.disjoint_left.mp hdj_s hx hs
              · rcases Finset.mem_union.mp hab with ha | hb
                · exact Finset.disjoint_left.mp hdj_a hx ha
                · exact Finset.disjoint_left.mp hdj_b hx hb
      · -- S' 5 = ∅: recolor one non-star triple of color c0 to color 5 to get bal6!
        rw [Finset.not_nonempty_iff_eq_empty] at h5ne
        have hex_ns : ∃ A : ↑L3, c3 A = ⟨c0.1, by omega⟩ ∧ v0 ∉ A.1 := by
          by_contra hnone; push Not at hnone
          have hsub : S' ⟨c0.1, by omega⟩ ⊆ Finset.univ.biUnion sOf := fun v hv => by
            obtain ⟨A, hAc, hvA⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
            have hv0A := hnone A hAc
            have hAm : A.1 ∈ L3.filter fun b => v0 ∈ b := Finset.mem_filter.mpr ⟨A.2, hv0A⟩
            rw [hStar_eq] at hAm
            obtain ⟨cs, _, hcs⟩ := Finset.mem_image.mp hAm
            exact Finset.mem_biUnion.mpr ⟨cs, Finset.mem_univ cs, hcs ▸ hvA⟩
          -- All triples of color c0 contain v0, so there is at most 1 of them (pairwise intersecting at v0)!
          obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (S' ⟨c0.1, by omega⟩).card)
          obtain ⟨A1, hA1c, _⟩ := hS'_mem ⟨c0.1, by omega⟩ v1 hv1
          have hsub1 : S' ⟨c0.1, by omega⟩ ⊆ A1.1 := fun v hv => by
            obtain ⟨A2, hA2c, hvA2⟩ := hS'_mem ⟨c0.1, by omega⟩ v hv
            have hEq : A2 = A1 := by
              by_contra hne
              exact hc3 A2 A1 hne ⟨v0, Finset.mem_inter.mpr ⟨hnone A2 hA2c, hnone A1 hA1c⟩⟩ (hA2c.trans hA1c.symm)
            exact hEq ▸ hvA2
          have := (Finset.card_le_card hsub1).trans (le_of_eq (hcard3 A1.1 A1.2)); omega
        obtain ⟨A0, hA0c, hA0nv0⟩ := hex_ns
        let c3' : ↑L3 → Fin 6 := fun A => if A = A0 then 5 else c3 A
        let S'' : Fin 6 → Finset (Fin 13) := fun c =>
          if c = 5 then A0.1 else if c = ⟨c0.1, by omega⟩ then S' ⟨c0.1, by omega⟩ \ A0.1 else S' c
        have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := fun A B hAB hne => by
          dsimp only [c3']
          by_cases hA : A = A0
          · by_cases hB : B = A0
            · exact absurd (hA.trans hB.symm) hAB
            · rw [if_pos hA, if_neg hB]
              intro h5eq
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard3 B.1 B.2]; omega : 0 < B.1.card)
              have hx5 : x ∈ S' 5 := h5eq.symm ▸ hS'_cov B hx
              rw [h5ne] at hx5; exact Finset.notMem_empty x hx5
          · by_cases hB : B = A0
            · rw [if_neg hA, if_pos hB]
              intro h5eq
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard3 A.1 A.2]; omega : 0 < A.1.card)
              have hx5 : x ∈ S' 5 := h5eq ▸ hS'_cov A hx
              rw [h5ne] at hx5; exact Finset.notMem_empty x hx5
            · rw [if_neg hA, if_neg hB]; exact hc3 A B hAB hne
        have hS''_cov : ∀ A : ↑L3, A.1 ⊆ S'' (c3' A) := fun A => by
          dsimp only [c3', S'']
          by_cases hA : A = A0
          · rw [if_pos hA, if_pos rfl, hA]
          · rw [if_neg hA]
            by_cases h5 : c3 A = 5
            · exfalso
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard3 A.1 A.2]; omega : 0 < A.1.card)
              have hx5 : x ∈ S' 5 := h5 ▸ hS'_cov A hx
              rw [h5ne] at hx5; exact Finset.notMem_empty x hx5
            · rw [if_neg h5]
              by_cases hc0' : c3 A = ⟨c0.1, by omega⟩
              · rw [if_pos hc0']
                intro x hx
                refine Finset.mem_sdiff.mpr ⟨hc0' ▸ hS'_cov A hx, fun hx0 => ?_⟩
                exact hc3 A A0 hA ⟨x, Finset.mem_inter.mpr ⟨hx, hx0⟩⟩ (hc0'.trans hA0c.symm)
              · rw [if_neg hc0']; exact hS'_cov A
        have hv0_n5'' : v0 ∉ S'' 5 := by dsimp only [S'']; rw [if_pos rfl]; exact hA0nv0
        have hS''_6 : ∀ c : Fin 6, (S'' c).card ≤ 6 := fun c => by
          dsimp only [S'']
          by_cases h5 : c = 5
          · rw [if_pos h5, hcard3 A0.1 A0.2]; omega
          · rw [if_neg h5]
            by_cases hc0' : c = ⟨c0.1, by omega⟩
            · rw [if_pos hc0', Finset.card_sdiff_of_subset (hA0c ▸ hS'_cov A0), hcard3 A0.1 A0.2]; omega
            · rw [if_neg hc0']
              have hlt : c.1 < 5 := by omega
              have hne5 : (⟨c.1, hlt⟩ : Fin 5) ≠ c0 := fun h => hc0' (Fin.ext (congrArg (fun x : Fin 5 => x.1) h))
              exact hS'_oth6 ⟨c.1, hlt⟩ hne5
        exact hno_bal6 ⟨v0, c3', S'', hv0_5, hc3', hS''_cov, hv0_n5'', hS''_6⟩
