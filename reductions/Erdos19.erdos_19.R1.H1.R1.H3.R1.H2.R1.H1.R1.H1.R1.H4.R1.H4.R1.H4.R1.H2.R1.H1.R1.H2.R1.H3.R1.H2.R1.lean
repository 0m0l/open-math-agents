import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open Finset Function E19BatchAEngine
open scoped Classical

lemma avail5_card_ge2 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (t : (Finset (Fin 13))) (htL : t ∈ L3) (htv0 : v0 ∉ t) :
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

lemma star5_NT1_ge1 (L3 : Finset (Finset (Fin 13)))
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c)
    (hno3s : ∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (c : Fin 5) :
    1 ≤ (T.filter fun t => Disjoint t (sOf c)).card := by
  obtain ⟨t, htL, hdj⟩ := hno3s (sOf c) (hsOf_mem c)
  have htv0 : v0 ∉ t := fun h => Finset.disjoint_left.mp hdj h (hsOf_v0 c)
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨hT_def.symm ▸ mem_filter.mpr ⟨htL, htv0⟩, hdj⟩⟩

lemma star5_hit_pair_le4 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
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
  have hinj : Set.InjOn (fun t : (Finset (Fin 13)) => if h : t ∈ H then (hmap t h).choose else (v0, v0)) (H : Set (Finset (Fin 13))) := by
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
  have hle := card_le_card_of_injOn (fun t : (Finset (Fin 13)) => if h : t ∈ H then (hmap t h).choose else (v0, v0))
    (fun t ht => by
      have ht' : t ∈ H := mem_coe.mp ht
      dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1)
    hinj
  rw [card_product, hP1, hP2] at hle; exact hle

lemma star5_NT2_lb (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c1 c2 : Fin 5) (h12 : c1 ≠ c2) :
    T.card - 4 ≤ (T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2)).card := by
  have hle := star5_hit_pair_le4 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12
  have hsp := card_filter_add_card_filter_not (s := T) (fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))
  have hEq : (T.filter fun t => ¬ (Disjoint t (sOf c1) ∨ Disjoint t (sOf c2))) =
      T.filter fun t => ¬ Disjoint t (sOf c1) ∧ ¬ Disjoint t (sOf c2) := by
    ext t; simp only [mem_filter, not_or]
  rw [hEq] at hsp; omega

/-- Any `≥ 3` triples in `T` all hitting the same 3 star triples `C` (`|C| = 3`) are pairwise intersecting! -/
lemma star5_hit3_pairwise_inter (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3)
    (K : Finset (Finset (Fin 13))) (hK_sub : K ⊆ T) (hK_hit : ∀ t ∈ K, ∀ c ∈ C, ¬ Disjoint t (sOf c))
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

lemma star5_hit3_le3 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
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

lemma star5_NT3_lb (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3) :
    T.card - 3 ≤ (T.filter fun t => ∃ c ∈ C, Disjoint t (sOf c)).card := by
  have hle := star5_hit3_le3 L3 hcard3 hlin hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3
  have hsp := card_filter_add_card_filter_not (s := T) (fun t => ∃ c ∈ C, Disjoint t (sOf c))
  have hEq : (T.filter fun t => ¬ ∃ c ∈ C, Disjoint t (sOf c)) =
      T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c) := by ext t; simp only [mem_filter, not_exists, not_and]
  rw [hEq] at hsp; omega

lemma star5_NT4_eq (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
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
lemma star5_3clone_disj (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hnoK7 : ∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (C : Finset (Fin 5)) (hC3 : C.card = 3)
    (K : Finset (Finset (Fin 13))) (hK_def : K = T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c))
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
lemma build_star5_coloring (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = Finset.univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (fT : (Finset (Fin 13)) → Fin 6)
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
    have hpw : ((T.filter fun t => fT t = ⟨c.1, by omega⟩) : Set (Finset (Fin 13))).PairwiseDisjoint id := fun a ha b hb hne =>
      hfT_disj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [card_union_of_disjoint hdj, hcard3 _ (hsOf_mem c), card_biUnion hpw]
    have hsum : ∑ t ∈ T.filter (fun t => fT t = ⟨c.1, by omega⟩), (id t).card =
        3 * (T.filter fun t => fT t = ⟨c.1, by omega⟩).card := by
      calc _ = ∑ _t ∈ T.filter (fun t => fT t = ⟨c.1, by omega⟩), 3 :=
              sum_congr rfl fun t ht => hcard3 t (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht).1)).1
        _ = 3 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hsum]
  · dsimp only [S]; rw [dif_neg (by decide), empty_union]
    have hpw : ((T.filter fun t => fT t = 5) : Set (Finset (Fin 13))).PairwiseDisjoint id := fun a ha b hb hne =>
      hfT_disj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [card_biUnion hpw]
    calc _ = ∑ _t ∈ T.filter (fun t => fT t = 5), 3 :=
            sum_congr rfl fun t ht => hcard3 t (mem_filter.mp (show t ∈ L3.filter (fun b => v0 ∉ b) from hT_def ▸ (mem_filter.mp ht).1)).1
      _ = 3 * _ := by rw [sum_const, smul_eq_mul, mul_comm]


/-- Nuclear 10-line lemma: NO star triple `sOf c` can intersect all 5 triples of any
    pairwise intersecting 5-set `K ⊆ T` when `Δ_3 ≤ 5`. -/
lemma star5_no_K5_in_Hit1 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hd5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (c : Fin 5) (K : Finset (Finset (Fin 13))) (hKT : K ⊆ T) (hK5 : 5 ≤ K.card)
    (hK_pw : ∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) :
    ∃ t ∈ K, Disjoint t (sOf c) := by
  by_contra hnone; push Not at hnone
  have hsc2 : ((sOf c).erase v0).card = 2 := by rw [card_erase_of_mem (hsOf_v0 c), hcard3 _ (hsOf_mem c)]
  obtain ⟨a, b, hab, hsc_eq⟩ := card_eq_two.mp hsc2
  have ha_sc : a ∈ sOf c := (mem_erase.mp (hsc_eq.symm ▸ mem_insert_self a {b})).2
  have hb_sc : b ∈ sOf c := (mem_erase.mp (hsc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
  let KA := K.filter fun t => a ∈ t
  let KB := K.filter fun t => b ∈ t
  have hKA_sub : KA ⊆ (L3.filter fun t => a ∈ t).erase (sOf c) := fun t ht => by
    have htT := hKT (mem_filter.mp ht).1
    have htL := (mem_filter.mp (hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (hT_def ▸ htT)).2
    exact mem_erase.mpr ⟨fun h => htv0 (h ▸ hsOf_v0 c), mem_filter.mpr ⟨htL, (mem_filter.mp ht).2⟩⟩
  have hKB_sub : KB ⊆ (L3.filter fun t => b ∈ t).erase (sOf c) := fun t ht => by
    have htT := hKT (mem_filter.mp ht).1
    have htL := (mem_filter.mp (hT_def ▸ htT)).1
    have htv0 := (mem_filter.mp (hT_def ▸ htT)).2
    exact mem_erase.mpr ⟨fun h => htv0 (h ▸ hsOf_v0 c), mem_filter.mpr ⟨htL, (mem_filter.mp ht).2⟩⟩
  have hKA_le4 : KA.card ≤ 4 := (card_le_card hKA_sub).trans (by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hsOf_mem c, ha_sc⟩)]; have := hd5 a; omega)
  have hKB_le4 : KB.card ≤ 4 := (card_le_card hKB_sub).trans (by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hsOf_mem c, hb_sc⟩)]; have := hd5 b; omega)
  have hK_cov : K ⊆ KA ∪ KB := fun t ht => by
    obtain ⟨x, hxt, hxsc⟩ := not_disjoint_iff.mp (hnone t ht)
    have htv0 := (mem_filter.mp (hT_def ▸ hKT ht)).2
    have hxer : x ∈ (sOf c).erase v0 := mem_erase.mpr ⟨fun h => htv0 (h ▸ hxt), hxsc⟩
    rw [hsc_eq] at hxer; rcases mem_insert.mp hxer with rfl | hxb
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hxt⟩)
    · rw [mem_singleton.mp hxb] at hxt; exact mem_union_right _ (mem_filter.mpr ⟨ht, hxt⟩)
  have hKA_pos : 0 < KA.card := by have := (card_le_card hK_cov).trans (card_union_le KA KB); omega
  have hKB_pos : 0 < KB.card := by have := (card_le_card hK_cov).trans (card_union_le KA KB); omega
  obtain ⟨tA, htA⟩ := card_pos.mp hKA_pos
  obtain ⟨tB, htB⟩ := card_pos.mp hKB_pos
  have hKB_le2 : KB.card ≤ 2 := by
    have htA_K := (mem_filter.mp htA).1; have ha_tA := (mem_filter.mp htA).2
    have htA_L := (mem_filter.mp (hT_def ▸ hKT htA_K)).1
    have hb_ntA : b ∉ tA := fun hbtA => by
      have hsub : ({a, b} : Finset (Fin 13)) ⊆ tA ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨ha_tA, ha_sc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbtA, hb_sc⟩))
      have htA_f : tA ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hKT htA_K
      have hne : tA ≠ sOf c := fun h => (mem_filter.mp htA_f).2 (h ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin tA htA_L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hab] at this; omega
    have hmap : ∀ t ∈ KB, ∃ x ∈ tA.erase a, x ∈ t := fun t ht => by
      obtain ⟨x, hx⟩ := hK_pw t (mem_filter.mp ht).1 tA htA_K
      have hxt := (mem_inter.mp hx).1; have hxtA := (mem_inter.mp hx).2
      have hxa : x ≠ a := fun h => by
        subst h
        have hsub : ({x, b} : Finset (Fin 13)) ⊆ t ∩ sOf c :=
          insert_subset (mem_inter.mpr ⟨hxt, ha_sc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp ht).2, hb_sc⟩))
        have ht_f : t ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hKT (mem_filter.mp ht).1
        have hne : t ≠ sOf c := fun h => (mem_filter.mp ht_f).2 (h ▸ hsOf_v0 c)
        have := (card_le_card hsub).trans (hlin t (mem_filter.mp ht_f).1 (sOf c) (hsOf_mem c) hne)
        rw [card_pair hab] at this; omega
      exact ⟨x, mem_erase.mpr ⟨hxa, hxtA⟩, hxt⟩
    have hle := card_le_card_of_injOn (fun t => if h : t ∈ KB then (hmap t h).choose else a)
      (fun t ht => by have ht' : t ∈ KB := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ KB := mem_coe.mp h1; have h2' : t2 ∈ KB := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        let x := (hmap t1 h1').choose
        have hxb : x ≠ b := fun h => hb_ntA (h ▸ (mem_erase.mp (hmap t1 h1').choose_spec.1).2)
        have hxt2 : x ∈ t2 := by show (hmap t1 h1').choose ∈ t2; rw [heq]; exact (hmap t2 h2').choose_spec.2
        have hsub : ({x, b} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(hmap t1 h1').choose_spec.2, hxt2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩))
        have := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (hT_def ▸ hKT (mem_filter.mp h1').1)).1
          t2 (mem_filter.mp (hT_def ▸ hKT (mem_filter.mp h2').1)).1 hne)
        rw [card_pair hxb] at this; omega)
    rw [card_erase_of_mem ha_tA, hcard3 tA htA_L] at hle; exact hle
  have hKA_le2 : KA.card ≤ 2 := by
    have htB_K := (mem_filter.mp htB).1; have hb_tB := (mem_filter.mp htB).2
    have htB_L := (mem_filter.mp (hT_def ▸ hKT htB_K)).1
    have ha_ntB : a ∉ tB := fun hatB => by
      have hsub : ({a, b} : Finset (Fin 13)) ⊆ tB ∩ sOf c :=
        insert_subset (mem_inter.mpr ⟨hatB, ha_sc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb_tB, hb_sc⟩))
      have htB_f : tB ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hKT htB_K
      have hne : tB ≠ sOf c := fun h => (mem_filter.mp htB_f).2 (h ▸ hsOf_v0 c)
      have := (card_le_card hsub).trans (hlin tB htB_L (sOf c) (hsOf_mem c) hne)
      rw [card_pair hab] at this; omega
    have hmap : ∀ t ∈ KA, ∃ x ∈ tB.erase b, x ∈ t := fun t ht => by
      obtain ⟨x, hx⟩ := hK_pw t (mem_filter.mp ht).1 tB htB_K
      have hxt := (mem_inter.mp hx).1; have hxtB := (mem_inter.mp hx).2
      have hxb : x ≠ b := fun h => by
        subst h
        have hsub : ({a, x} : Finset (Fin 13)) ⊆ t ∩ sOf c :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht).2, ha_sc⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hb_sc⟩))
        have ht_f : t ∈ L3.filter fun b => v0 ∉ b := hT_def ▸ hKT (mem_filter.mp ht).1
        have hne : t ≠ sOf c := fun h => (mem_filter.mp ht_f).2 (h ▸ hsOf_v0 c)
        have := (card_le_card hsub).trans (hlin t (mem_filter.mp ht_f).1 (sOf c) (hsOf_mem c) hne)
        rw [card_pair hab] at this; omega
      exact ⟨x, mem_erase.mpr ⟨hxb, hxtB⟩, hxt⟩
    have hle := card_le_card_of_injOn (fun t => if h : t ∈ KA then (hmap t h).choose else b)
      (fun t ht => by have ht' : t ∈ KA := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ KA := mem_coe.mp h1; have h2' : t2 ∈ KA := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        let x := (hmap t1 h1').choose
        have hxa : x ≠ a := fun h => ha_ntB (h ▸ (mem_erase.mp (hmap t1 h1').choose_spec.1).2)
        have hxt2 : x ∈ t2 := by show (hmap t1 h1').choose ∈ t2; rw [heq]; exact (hmap t2 h2').choose_spec.2
        have hsub : ({x, a} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(hmap t1 h1').choose_spec.2, hxt2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩))
        have := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (hT_def ▸ hKT (mem_filter.mp h1').1)).1
          t2 (mem_filter.mp (hT_def ▸ hKT (mem_filter.mp h2').1)).1 hne)
        rw [card_pair hxa] at this; omega)
    rw [card_erase_of_mem hb_tB, hcard3 tB htB_L] at hle; exact hle
  have := (card_le_card hK_cov).trans (card_union_le KA KB); omega

/-- From `α(L3) ≥ 3`, there exists `r : Fin 5` and disjoint `p, q ∈ D(r)`. -/
lemma exists_star_pair_of_alpha3 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b)
    (ha3 : ∃ a ∈ L3, ∃ b ∈ L3, ∃ c ∈ L3, Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :
    ∃ (r : Fin 5) (p q : (Finset (Fin 13))), p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ Disjoint p q ∧
      Disjoint p (sOf r) ∧ Disjoint q (sOf r) := by
  obtain ⟨a, haL, b, hbL, c, hcL, hab, hac, hbc⟩ := ha3
  have hne_of_disj : ∀ x y : (Finset (Fin 13)), x ∈ L3 → Disjoint x y → x ≠ y := fun x y hx hdj heq => by
    subst heq; have := hcard3 x hx; have hx0 : x = ∅ := disjoint_self.mp hdj; rw [hx0, card_empty] at this; omega
  by_cases hav0 : v0 ∈ a
  · obtain ⟨r, _, hreq⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨haL, hav0⟩)
    have hbv0 : v0 ∉ b := fun h => disjoint_left.mp hab hav0 h
    have hcv0 : v0 ∉ c := fun h => disjoint_left.mp hac hav0 h
    exact ⟨r, b, c, hT_def.symm ▸ mem_filter.mpr ⟨hbL, hbv0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hcL, hcv0⟩,
      hne_of_disj b c hbL hbc, hbc, hreq.symm ▸ hab.symm, hreq.symm ▸ hac.symm⟩
  · by_cases hbv0 : v0 ∈ b
    · obtain ⟨r, _, hreq⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨hbL, hbv0⟩)
      have hcv0 : v0 ∉ c := fun h => disjoint_left.mp hbc hbv0 h
      exact ⟨r, a, c, hT_def.symm ▸ mem_filter.mpr ⟨haL, hav0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hcL, hcv0⟩,
        hne_of_disj a c haL hac, hac, hreq.symm ▸ hab, hreq.symm ▸ hbc.symm⟩
    · by_cases hcv0 : v0 ∈ c
      · obtain ⟨r, _, hreq⟩ := mem_image.mp (hStar_eq ▸ mem_filter.mpr ⟨hcL, hcv0⟩)
        exact ⟨r, a, b, hT_def.symm ▸ mem_filter.mpr ⟨haL, hav0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hbL, hbv0⟩,
          hne_of_disj a b haL hab, hab, hreq.symm ▸ hac, hreq.symm ▸ hbc⟩
      · -- All three a, b, c are in T! Pigeonhole on avail5 (sum >= 6 > 5)!
        let Fa := univ.filter fun r : Fin 5 => Disjoint a (sOf r)
        let Fb := univ.filter fun r : Fin 5 => Disjoint b (sOf r)
        let Fc := univ.filter fun r : Fin 5 => Disjoint c (sOf r)
        have hFa := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj a haL hav0
        have hFb := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj b hbL hbv0
        have hFc := avail5_card_ge2 L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj c hcL hcv0
        by_cases h1 : (Fa ∩ Fb).Nonempty
        · obtain ⟨r, hr⟩ := h1
          exact ⟨r, a, b, hT_def.symm ▸ mem_filter.mpr ⟨haL, hav0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hbL, hbv0⟩,
            hne_of_disj a b haL hab, hab, (mem_filter.mp (mem_inter.mp hr).1).2, (mem_filter.mp (mem_inter.mp hr).2).2⟩
        · by_cases h2 : (Fa ∩ Fc).Nonempty
          · obtain ⟨r, hr⟩ := h2
            exact ⟨r, a, c, hT_def.symm ▸ mem_filter.mpr ⟨haL, hav0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hcL, hcv0⟩,
              hne_of_disj a c haL hac, hac, (mem_filter.mp (mem_inter.mp hr).1).2, (mem_filter.mp (mem_inter.mp hr).2).2⟩
          · by_cases h3 : (Fb ∩ Fc).Nonempty
            · obtain ⟨r, hr⟩ := h3
              exact ⟨r, b, c, hT_def.symm ▸ mem_filter.mpr ⟨hbL, hbv0⟩, hT_def.symm ▸ mem_filter.mpr ⟨hcL, hcv0⟩,
                hne_of_disj b c hbL hbc, hbc, (mem_filter.mp (mem_inter.mp hr).1).2, (mem_filter.mp (mem_inter.mp hr).2).2⟩
            · exfalso
              have hd12 : Disjoint Fa Fb := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h1)
              have hd13 : Disjoint Fa Fc := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h2)
              have hd23 : Disjoint Fb Fc := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h3)
              have hle5 : (Fa ∪ Fb ∪ Fc).card ≤ 5 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
              rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12] at hle5
              change 2 ≤ Fa.card at hFa; change 2 ≤ Fb.card at hFb; change 2 ≤ Fc.card at hFc
              omega


/-- Hall matching theorem on `Finset (Fin 5) → Finset (Finset (Fin 13))` via Mathlib's Hall theorem. -/
lemma exists_matching_of_hall (sOf : Fin 5 → (Finset (Fin 13)))
    (C : Finset (Fin 5)) (P : Finset (Finset (Fin 13)))
    (hHall : ∀ A ⊆ C, A.card ≤ (P.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card) :
    ∃ g : Fin 5 → (Finset (Fin 13)), (∀ c ∈ C, g c ∈ P ∧ Disjoint (g c) (sOf c)) ∧ Set.InjOn g C := by
  let t : {c : Fin 5 // c ∈ C} → Finset (Finset (Fin 13)) := fun c => P.filter fun x => Disjoint x (sOf c.1)
  have hcond : ∀ s : Finset {c : Fin 5 // c ∈ C}, s.card ≤ (s.biUnion t).card := fun s => by
    let A : Finset (Fin 5) := s.image Subtype.val
    have hAC : A ⊆ C := fun c hc => by obtain ⟨x, _, rfl⟩ := mem_image.mp hc; exact x.2
    have hAc : A.card = s.card := card_image_of_injective s Subtype.val_injective
    have heq : s.biUnion t = P.filter fun x => ∃ c ∈ A, Disjoint x (sOf c) := by
      ext x; simp only [t, A, mem_biUnion, mem_filter, mem_image]
      exact ⟨fun ⟨c, hcs, hxP, hdj⟩ => ⟨hxP, c.1, ⟨c, hcs, rfl⟩, hdj⟩,
             fun ⟨hxP, _, ⟨c, hcs, rfl⟩, hdj⟩ => ⟨c, hcs, hxP, hdj⟩⟩
    rw [heq, ← hAc]; exact hHall A hAC
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hcond
  refine ⟨fun c => if h : c ∈ C then f ⟨c, h⟩ else ∅, ?_, ?_⟩
  · intro c hc; dsimp only; rw [dif_pos hc]
    have h := mem_filter.mp (hfmem ⟨c, hc⟩)
    exact ⟨h.1, h.2⟩
  · intro c1 h1 c2 h2 heq
    have h1' : c1 ∈ C := mem_coe.mp h1; have h2' : c2 ∈ C := mem_coe.mp h2
    dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
    exact congrArg Subtype.val (hfinj heq)

/-- Helper: in any `|A| ≤ 4` subset of `Fin 5` under no-3-clone, neighborhood lower bounds in `T`. -/
lemma star5_NT_nocl3 (L3 : Finset (Finset (Fin 13)))
    (hcard3 : ∀ t ∈ L3, t.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13) (sOf : Fin 5 → (Finset (Fin 13)))
    (hsOf_mem : ∀ c, sOf c ∈ L3) (hsOf_v0 : ∀ c, v0 ∈ sOf c) (hsOf_inj : Function.Injective sOf)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => v0 ∉ b) (hT8 : T.card = 8)
    (hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2)
    (A : Finset (Fin 5)) :
    (A.card = 2 → 4 ≤ (T.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card) ∧
    (A.card = 3 → 6 ≤ (T.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card) ∧
    (4 ≤ A.card → (T.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card = 8) := by
  refine ⟨fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · obtain ⟨c1, c2, h12, rfl⟩ := card_eq_two.mp h2
    have hlb := star5_NT2_lb L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def c1 c2 h12
    have heq : (T.filter fun t => ∃ c ∈ ({c1, c2} : Finset (Fin 5)), Disjoint t (sOf c)) =
        T.filter fun t => Disjoint t (sOf c1) ∨ Disjoint t (sOf c2) := by
      ext t; simp only [mem_filter, mem_insert, mem_singleton]; exact ⟨fun ⟨ht, c, hc, hdj⟩ => ⟨ht, by rcases hc with rfl | rfl <;> [exact Or.inl hdj; exact Or.inr hdj]⟩,
        fun ⟨ht, h⟩ => ⟨ht, by rcases h with h | h <;> [exact ⟨c1, Or.inl rfl, h⟩; exact ⟨c2, Or.inr rfl, h⟩]⟩⟩
    rw [heq]; rw [hT8] at hlb; exact hlb
  · have hsp := card_filter_add_card_filter_not (s := T) (p := fun t => ∃ c ∈ A, Disjoint t (sOf c))
    have hnot : (T.filter fun t => ¬ ∃ c ∈ A, Disjoint t (sOf c)) =
        T.filter fun t => ∀ c ∈ A, ¬ Disjoint t (sOf c) := by
      ext t; simp only [mem_filter, not_exists, not_and]
    rw [hnot, hT8] at hsp
    have := hnocl3 A h3; omega
  · have h4' : ∃ B ⊆ A, B.card = 4 := exists_subset_card_eq h4
    obtain ⟨B, hBA, hB4⟩ := h4'
    have hsub : T.filter (fun t => ∃ c ∈ B, Disjoint t (sOf c)) ⊆ T.filter (fun t => ∃ c ∈ A, Disjoint t (sOf c)) :=
      fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, let ⟨c, hcB, hdj⟩ := (mem_filter.mp ht).2; ⟨c, hBA hcB, hdj⟩⟩
    have hB8 := star5_NT4_eq L3 hcard3 hlin v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def B (by omega)
    have hle8 : (T.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card ≤ 8 := (card_le_card (filter_subset _ _)).trans (le_of_eq hT8)
    have hge8 : 8 ≤ (T.filter fun t => ∃ c ∈ A, Disjoint t (sOf c)).card := by
      have := card_le_card hsub; rw [hB8, hT8] at this; exact this
    omega

/-- Part A Case 2 (no 3-clone, `∃ c0, D(c0) = {p, q}` with `p, q` disjoint):
    always yields a Type 2 or Type 3 star-5 6-coloring! -/

def H1 : Prop := ∀ (L3 : Finset (Finset (Fin 13))),
  (∀ t ∈ L3, t.card = 3) →
  (∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1) →
  L3.card = 13 →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ s0 ∈ L3, ∃ t ∈ L3, Disjoint t s0) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (v0 : Fin 13) (sOf : Fin 5 → Finset (Fin 13)),
  (∀ c, sOf c ∈ L3) → (∀ c, v0 ∈ sOf c) → Function.Injective sOf →
  L3.filter (fun b => v0 ∈ b) = univ.image sOf →
  let T := L3.filter fun b => v0 ∉ b
  ((∃ C0 : Finset (Fin 5), C0.card = 3 ∧ (T.filter fun t => ∀ c ∈ C0, ¬ Disjoint t (sOf c)).card = 3) ∨
   (∃ c0 : Fin 5, (T.filter fun t => Disjoint t (sOf c0)).card = 1) ∨
   (∃ c0 : Fin 5, (T.filter fun t => Disjoint t (sOf c0)).card = 2 ∧
     ∃ x ∈ T.filter fun t => Disjoint t (sOf c0), ∃ y ∈ T.filter fun t => Disjoint t (sOf c0), x ≠ y ∧ Disjoint x y)) →
  (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    ((∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6) ∨
     (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3)))

def H2 : Prop := ∀ (L3 : Finset (Finset (Fin 13))),
  (∀ t ∈ L3, t.card = 3) →
  (∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ K7 ⊆ L3, K7.card = 7 → ¬ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (v0 : Fin 13) (sOf : Fin 5 → Finset (Fin 13)),
  (∀ c, sOf c ∈ L3) → (∀ c, v0 ∈ sOf c) → Function.Injective sOf →
  L3.filter (fun b => v0 ∈ b) = univ.image sOf →
  let T := L3.filter fun b => v0 ∉ b
  T.card = 8 →
  (∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2) →
  (∀ c : Fin 5, 2 ≤ (T.filter fun t => Disjoint t (sOf c)).card) →
  (∀ c0 : Fin 5, (T.filter fun t => Disjoint t (sOf c0)).card = 2 →
    ∀ x ∈ T.filter fun t => Disjoint t (sOf c0), ∀ y ∈ T.filter fun t => Disjoint t (sOf c0), x ≠ y → ¬ Disjoint x y) →
  ∀ (r : Fin 5) (p q : Finset (Fin 13)), p ∈ T → q ∈ T → p ≠ q → Disjoint p q →
  Disjoint p (sOf r) → Disjoint q (sOf r) →
  (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    ((∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6) ∨
     (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3)))

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 13 →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∀ (v0 : Fin 13) (sOf : Fin 5 → Finset (Fin 13)),
  (∀ c, sOf c ∈ L3) → (∀ c, v0 ∈ sOf c) → Function.Injective sOf →
  L3.filter (fun b => v0 ∈ b) = univ.image sOf →
  (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    ((∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6) ∨
     (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3))) →
  False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hb3 hMcore hL13 hv5 hd5 hnoK7 hno3s halpha3
  have hcard3 : ∀ t ∈ L3, t.card = 3 := fun t ht => by
    have h1' := (mem_filter.mp ht).1; have h2' := (mem_filter.mp ht).2
    have h3' := hb3 t h1'; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  obtain ⟨v0, hv05⟩ := hv5
  let St := L3.filter fun b => v0 ∈ b
  let eSt := St.equivFin
  let sOf : Fin 5 → Finset (Fin 13) := fun c => (eSt.symm (Fin.cast hv05.symm c)).1
  have hsOf_mem : ∀ c, sOf c ∈ L3 := fun c => (mem_filter.mp (eSt.symm (Fin.cast hv05.symm c)).2).1
  have hsOf_v0 : ∀ c, v0 ∈ sOf c := fun c => (mem_filter.mp (eSt.symm (Fin.cast hv05.symm c)).2).2
  have hsOf_inj : Function.Injective sOf := fun c1 c2 h => by
    have h1' : eSt.symm (Fin.cast hv05.symm c1) = eSt.symm (Fin.cast hv05.symm c2) := Subtype.ext h
    have h2' := eSt.symm.injective h1'
    exact Fin.ext (by simpa using congrArg Fin.val h2')
  have hStar_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro b hb; obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨hsOf_mem c, hsOf_v0 c⟩
    · rw [card_image_of_injective _ hsOf_inj, card_univ, Fintype.card_fin, hv05]
  let T : Finset (Finset (Fin 13)) := L3.filter fun b => v0 ∉ b
  have hT_def : T = L3.filter fun b => v0 ∉ b := rfl
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := L3) (fun b => v0 ∈ b)
    change (L3.filter fun b => v0 ∈ b).card + T.card = L3.card at hsp; omega
  have hHas : (∃ (c3 : ↑L3 → Fin 6) (S : Fin 6 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, A.1 ⊆ S (c3 A)) ∧
    (∀ c : Fin 5, sOf c ⊆ S c.castSucc) ∧
    v0 ∉ S (Fin.last 5) ∧
    ((∃ r : Fin 5, (S r.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 6) ∨
     (∃ r1 r2 : Fin 5, r1 ≠ r2 ∧ (S r1.castSucc).card = 9 ∧ (S r2.castSucc).card = 9 ∧
        (∀ c : Fin 5, c ≠ r1 → c ≠ r2 → (S c.castSucc).card = 6) ∧
        (S (Fin.last 5)).card = 3))) := by
    by_cases hcl3 : ∃ C0 : Finset (Fin 5), C0.card = 3 ∧ (T.filter fun t => ∀ c ∈ C0, ¬ Disjoint t (sOf c)).card = 3
    · exact h1 L3 hcard3 hlin3 hL13 hnoK7 hno3s hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq (Or.inl hcl3)
    · by_cases hd1 : ∃ c0 : Fin 5, (T.filter fun t => Disjoint t (sOf c0)).card = 1
      · exact h1 L3 hcard3 hlin3 hL13 hnoK7 hno3s hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq (Or.inr (Or.inl hd1))
      · by_cases hd2 : ∃ c0 : Fin 5, (T.filter fun t => Disjoint t (sOf c0)).card = 2 ∧
            ∃ x ∈ T.filter fun t => Disjoint t (sOf c0), ∃ y ∈ T.filter fun t => Disjoint t (sOf c0), x ≠ y ∧ Disjoint x y
        · exact h1 L3 hcard3 hlin3 hL13 hnoK7 hno3s hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq (Or.inr (Or.inr hd2))
        · push Not at hcl3 hd1 hd2
          have hnocl3 : ∀ C : Finset (Fin 5), C.card = 3 → (T.filter fun t => ∀ c ∈ C, ¬ Disjoint t (sOf c)).card ≤ 2 := fun C hC3 => by
            have hle3 := star5_hit3_le3 L3 hcard3 hlin3 hnoK7 v0 sOf hsOf_mem hsOf_v0 hsOf_inj T hT_def C hC3
            have hne3 := hcl3 C hC3; omega
          have hD_ge2 : ∀ c : Fin 5, 2 ≤ (T.filter fun t => Disjoint t (sOf c)).card := fun c => by
            have h1' := star5_NT1_ge1 L3 v0 sOf hsOf_mem hsOf_v0 hno3s T hT_def c
            have hne1 := hd1 c; omega
          obtain ⟨r, p, q, hpT, hqT, hpq_ne, hpq, hp_r, hq_r⟩ :=
            exists_star_pair_of_alpha3 L3 hcard3 hlin3 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq T hT_def halpha3
          exact h2 L3 hcard3 hlin3 hnoK7 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hT8 hnocl3 hD_ge2 hd2
            r p q hpT hqT hpq_ne hpq hp_r hq_r
  exact h3 L hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hHas

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
