import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-!
Pair-color the blocks outside a cone vertex's star in `H2` using Tutte-Berge
and extend by `E19ConeLow.extendCone`.
-/

open Finset
open scoped Classical
open private E19Wave5.disjGraph from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1

namespace E19H4H1H2

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private lemma pair_eq {b : Block} {u v : Fin 12} (huv : u ≠ v)
    (hb : b.card = 2) (hu : u ∈ b) (hv : v ∈ b) : b = {u, v} := by
  apply (eq_of_subset_of_card_le _ _).symm
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [card_pair huv, hb]

private lemma star_card_of_cone (L : Space)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v₀ : Fin 12) (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2) :
    (L.filter fun a => v₀ ∈ a).card = 11 := by
  have heq : (L.filter fun a => v₀ ∈ a) = (univ.erase v₀).image (fun x => ({v₀, x} : Block)) := by
    apply Finset.ext
    intro e
    constructor
    · intro he
      obtain ⟨heL, hve⟩ := mem_filter.mp he
      have he2 := hcone e heL hve
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; decide :
        0 < (e.erase v₀).card)
      obtain ⟨hxv, hxe⟩ := mem_erase.mp hx
      exact mem_image.mpr ⟨x, by simp [hxv], (pair_eq hxv.symm he2 hve hxe).symm⟩
    · intro he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      have hxv := (mem_erase.mp hx).1
      obtain ⟨e, heL, hve, hxe⟩ := hcov v₀ x hxv.symm
      rw [pair_eq hxv.symm (hcone e heL hve) hve hxe] at heL
      exact mem_filter.mpr ⟨heL, by simp⟩
  rw [heq, card_image_of_injOn, card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  intro x hx y _ h
  change ({v₀, x} : Block) = {v₀, y} at h
  have hxy : x ∈ ({v₀, y} : Block) := by
    rw [← h]
    exact mem_insert_of_mem (mem_singleton_self x)
  simpa [(mem_erase.mp hx).1] using hxy

private lemma sum_inc_erase_le {LW S : Space} (hSLW : S ⊆ LW)
    (hlin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    {W : Block} (hW : ∀ a ∈ LW, a ⊆ W) (hWcard : W.card = 11)
    {v : Fin 12} (hv : v ∈ W) :
    ∑ b ∈ S.filter (fun b => v ∈ b), (b.card - 1) ≤ 10 := by
  have hpw : (S.filter (fun b => v ∈ b) : Set Block).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hwa' := mem_erase.mp hwa
    have hwb' := mem_erase.mp hwb
    have hsub : ({v, w} : Block) ⊆ a ∩ b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub
    have := hlin a (hSLW ha'.1) b (hSLW hb'.1) hab
    omega
  have hsub : (S.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v) ⊆ W.erase v := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
    have hb' := mem_filter.mp hb
    have hwb' := mem_erase.mp hwb
    exact mem_erase.mpr ⟨hwb'.1, hW b (hSLW hb'.1) hwb'.2⟩
  have hle := card_le_card hsub
  rw [card_biUnion hpw, card_erase_of_mem hv, hWcard] at hle
  have hcongr : ∑ b ∈ S.filter (fun b => v ∈ b), (b.erase v).card =
      ∑ b ∈ S.filter (fun b => v ∈ b), (b.card - 1) :=
    sum_congr rfl fun b hb => card_erase_of_mem (mem_filter.mp hb).2
  omega

private lemma sum_inc_erase_avoid_le {LW S : Space} {e₀ : Block}
    (he₀ : e₀ ∈ LW) (hSLW : S ⊆ LW.erase e₀)
    (hlin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    {W : Block} (hW : ∀ a ∈ LW, a ⊆ W) (hWcard : W.card = 11)
    {v : Fin 12} (hv : v ∈ e₀) :
    ∑ b ∈ S.filter (fun b => v ∈ b), (b.card - 1) ≤ 11 - e₀.card := by
  have hvW : v ∈ W := hW e₀ he₀ hv
  have hpw : (S.filter (fun b => v ∈ b) : Set Block).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have ha' := mem_filter.mp (mem_coe.mp ha)
    have hb' := mem_filter.mp (mem_coe.mp hb)
    have hwa' := mem_erase.mp hwa
    have hwb' := mem_erase.mp hwb
    have hsub : ({v, w} : Block) ⊆ a ∩ b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
      · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
    have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub
    have := hlin a (mem_of_mem_erase (hSLW ha'.1)) b (mem_of_mem_erase (hSLW hb'.1)) hab
    omega
  have hsub : (S.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v) ⊆ W.erase v \ e₀.erase v := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
    have hb' := mem_filter.mp hb
    have hbE := hSLW hb'.1
    have hne : b ≠ e₀ := (mem_erase.mp hbE).1
    have hbLW := (mem_erase.mp hbE).2
    have hwb' := mem_erase.mp hwb
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwb'.1, hW b hbLW hwb'.2⟩, fun hwe0 => ?_⟩
    have hwe0' := (mem_erase.mp hwe0).2
    have hsub2 : ({v, w} : Block) ⊆ b ∩ e₀ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hb'.2, hv⟩
      · exact mem_inter.mpr ⟨hwb'.2, hwe0'⟩
    have h2 : 2 ≤ (b ∩ e₀).card := (card_pair hwb'.1.symm).symm ▸ card_le_card hsub2
    have := hlin b hbLW e₀ he₀ hne
    omega
  have hle := card_le_card hsub
  have he0sub : e₀.erase v ⊆ W.erase v := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp hx).1, hW e₀ he₀ (mem_erase.mp hx).2⟩
  rw [card_biUnion hpw, card_sdiff_of_subset he0sub, card_erase_of_mem hvW, card_erase_of_mem hv, hWcard] at hle
  have hcongr : ∑ b ∈ S.filter (fun b => v ∈ b), (b.erase v).card =
      ∑ b ∈ S.filter (fun b => v ∈ b), (b.card - 1) :=
    sum_congr rfl fun b hb => card_erase_of_mem (mem_filter.mp hb).2
  omega

private lemma pair_meeting_bound {LW S : Space} {e₁ e₂ : Block}
    (he₁ : e₁ ∈ LW) (he₂ : e₂ ∈ LW) (hne : e₁ ≠ e₂)
    (hSLW : S ⊆ LW) (hS₁ : e₁ ∉ S) (hS₂ : e₂ ∉ S)
    (hsize : ∀ a ∈ LW, 2 ≤ a.card)
    (hlin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    {W : Block} (hW : ∀ a ∈ LW, a ⊆ W) (hWcard : W.card = 11)
    (hmeet : ∀ a ∈ S, (e₁ ∩ a).Nonempty ∧ (e₂ ∩ a).Nonempty) :
    (Disjoint e₁ e₂ → S.card ≤ e₁.card * e₂.card) ∧
    ((e₁ ∩ e₂).Nonempty → e₁.card + e₂.card ≤ 12 ∧
      S.card ≤ (12 - e₁.card - e₂.card) + (e₁.card - 1) * (e₂.card - 1)) := by
  constructor
  · intro hdisj
    have hpair : ∀ a ∈ S, ∃ p : Fin 12 × Fin 12, p ∈ e₁ ×ˢ e₂ ∧ p.1 ∈ a ∧ p.2 ∈ a := by
      intro a ha
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hmeet a ha
      exact ⟨(u, v), mem_product.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩,
        (mem_inter.mp hu).2, (mem_inter.mp hv).2⟩
    by_cases hS0 : S = ∅
    · simp [hS0]
    · obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr hS0
      let p₀ := (hpair a₀ ha₀).choose
      let f : Block → Fin 12 × Fin 12 := fun a => if h : a ∈ S then (hpair a h).choose else p₀
      have hle : S.card ≤ (e₁ ×ˢ e₂).card := by
        refine card_le_card_of_injOn f ?_ ?_
        · intro a ha
          change a ∈ S at ha
          dsimp only [f]
          rw [dif_pos ha]
          exact (hpair a ha).choose_spec.1
        · intro a ha b hb heq
          change a ∈ S at ha; change b ∈ S at hb
          dsimp only [f] at heq
          rw [dif_pos ha, dif_pos hb] at heq
          set p := (hpair a ha).choose
          have hp := (hpair a ha).choose_spec
          have hpb := (hpair b hb).choose_spec
          rw [← heq] at hpb
          have hpne : p.1 ≠ p.2 := fun h =>
            disjoint_left.mp hdisj (mem_product.mp hp.1).1 (h ▸ (mem_product.mp hp.1).2)
          by_contra hab
          have hsub : ({p.1, p.2} : Block) ⊆ a ∩ b := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_inter.mpr ⟨hp.2.1, hpb.2.1⟩
            · exact mem_inter.mpr ⟨hp.2.2, hpb.2.2⟩
          have h2 : 2 ≤ (a ∩ b).card := (card_pair hpne).symm ▸ card_le_card hsub
          have := hlin a (hSLW ha) b (hSLW hb) hab
          omega
      simpa [card_product] using hle
  · intro ⟨x, hxint⟩
    have hx1 : x ∈ e₁ := (mem_inter.mp hxint).1
    have hx2 : x ∈ e₂ := (mem_inter.mp hxint).2
    have hxW : x ∈ W := hW e₁ he₁ hx1
    have he_int : e₁ ∩ e₂ = {x} := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_singleton]; exact card_pos.mpr ⟨x, hxint⟩)
      intro z hz; simp only [mem_singleton]
      by_contra hzx
      have hsub : ({x, z} : Block) ⊆ e₁ ∩ e₂ := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have h2 : 2 ≤ (e₁ ∩ e₂).card := (card_pair (Ne.symm hzx)).symm ▸ card_le_card hsub
      have := hlin e₁ he₁ e₂ he₂ hne
      omega
    have hdisj_er : Disjoint (e₁.erase x) (e₂.erase x) := by
      rw [disjoint_left]
      intro z hz1 hz2
      have hzx := (mem_erase.mp hz1).1
      have hzin : z ∈ e₁ ∩ e₂ := mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
      rw [he_int, mem_singleton] at hzin
      exact hzx hzin
    have he1sub : e₁.erase x ⊆ W.erase x := fun z hz =>
      mem_erase.mpr ⟨(mem_erase.mp hz).1, hW e₁ he₁ (mem_erase.mp hz).2⟩
    have he2sub : e₂.erase x ⊆ W.erase x := fun z hz =>
      mem_erase.mpr ⟨(mem_erase.mp hz).1, hW e₂ he₂ (mem_erase.mp hz).2⟩
    have hun_sub : e₁.erase x ∪ e₂.erase x ⊆ W.erase x := union_subset he1sub he2sub
    have hle10 := card_le_card hun_sub
    rw [card_union_of_disjoint hdisj_er, card_erase_of_mem hx1, card_erase_of_mem hx2,
      card_erase_of_mem hxW, hWcard] at hle10
    have h12 : e₁.card + e₂.card ≤ 12 := by
      have := hsize e₁ he₁; have := hsize e₂ he₂; omega
    refine ⟨h12, ?_⟩
    let Sx := S.filter (fun a => x ∈ a)
    let Snx := S.filter (fun a => x ∉ a)
    have hsplit : Sx.card + Snx.card = S.card :=
      card_filter_add_card_filter_not (s := S) (p := fun a => x ∈ a)
    have hpw_x : (Sx : Set Block).PairwiseDisjoint (fun a => a.erase x) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro w hwa hwb
      have ha' := mem_filter.mp (mem_coe.mp ha)
      have hb' := mem_filter.mp (mem_coe.mp hb)
      have hwa' := mem_erase.mp hwa
      have hwb' := mem_erase.mp hwb
      have hsub : ({x, w} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
        · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
      have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub
      have := hlin a (hSLW ha'.1) b (hSLW hb'.1) hab
      omega
    have hsub_x : Sx.biUnion (fun a => a.erase x) ⊆ W.erase x \ (e₁.erase x ∪ e₂.erase x) := by
      intro w hw
      obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      have ha' := mem_filter.mp ha
      have hwa' := mem_erase.mp hwa
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwa'.1, hW a (hSLW ha'.1) hwa'.2⟩, fun hu => ?_⟩
      rcases mem_union.mp hu with h1 | h2
      · have hne1 : a ≠ e₁ := fun h => hS₁ (h ▸ ha'.1)
        have hsub2 : ({x, w} : Block) ⊆ a ∩ e₁ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨ha'.2, hx1⟩
          · exact mem_inter.mpr ⟨hwa'.2, (mem_erase.mp h1).2⟩
        have h2c : 2 ≤ (a ∩ e₁).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub2
        have := hlin a (hSLW ha'.1) e₁ he₁ hne1
        omega
      · have hne2 : a ≠ e₂ := fun h => hS₂ (h ▸ ha'.1)
        have hsub2 : ({x, w} : Block) ⊆ a ∩ e₂ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨ha'.2, hx2⟩
          · exact mem_inter.mpr ⟨hwa'.2, (mem_erase.mp h2).2⟩
        have h2c : 2 ≤ (a ∩ e₂).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub2
        have := hlin a (hSLW ha'.1) e₂ he₂ hne2
        omega
    have hle_x_card : Sx.card ≤ ∑ a ∈ Sx, (a.erase x).card := by
      calc Sx.card = ∑ _a ∈ Sx, 1 := by simp
        _ ≤ ∑ a ∈ Sx, (a.erase x).card := sum_le_sum fun a ha => by
            have := hsize a (hSLW (mem_filter.mp ha).1)
            rw [card_erase_of_mem (mem_filter.mp ha).2]; omega
    have hle_x_ub : ∑ a ∈ Sx, (a.erase x).card ≤ 12 - e₁.card - e₂.card := by
      rw [← card_biUnion hpw_x]
      have hc := card_le_card hsub_x
      rw [card_sdiff_of_subset hun_sub, card_union_of_disjoint hdisj_er,
        card_erase_of_mem hx1, card_erase_of_mem hx2, card_erase_of_mem hxW, hWcard] at hc
      omega
    have hSx_ub : Sx.card ≤ 12 - e₁.card - e₂.card := hle_x_card.trans hle_x_ub
    have hpair_nx : ∀ a ∈ Snx, ∃ p : Fin 12 × Fin 12, p ∈ (e₁.erase x) ×ˢ (e₂.erase x) ∧ p.1 ∈ a ∧ p.2 ∈ a := by
      intro a ha
      have ha' := mem_filter.mp ha
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hmeet a ha'.1
      have hue1 := (mem_inter.mp hu).1; have hua := (mem_inter.mp hu).2
      have hve2 := (mem_inter.mp hv).1; have hva := (mem_inter.mp hv).2
      have hux : u ≠ x := fun h => ha'.2 (h ▸ hua)
      have hvx : v ≠ x := fun h => ha'.2 (h ▸ hva)
      exact ⟨(u, v), mem_product.mpr ⟨mem_erase.mpr ⟨hux, hue1⟩, mem_erase.mpr ⟨hvx, hve2⟩⟩, hua, hva⟩
    have hSnx_ub : Snx.card ≤ (e₁.card - 1) * (e₂.card - 1) := by
      by_cases h0 : Snx = ∅
      · simp [h0]
      · obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr h0
        let p₀ := (hpair_nx a₀ ha₀).choose
        let f : Block → Fin 12 × Fin 12 := fun a => if h : a ∈ Snx then (hpair_nx a h).choose else p₀
        have hle : Snx.card ≤ ((e₁.erase x) ×ˢ (e₂.erase x)).card := by
          refine card_le_card_of_injOn f ?_ ?_
          · intro a ha
            change a ∈ Snx at ha
            dsimp only [f]
            rw [dif_pos ha]
            exact (hpair_nx a ha).choose_spec.1
          · intro a ha b hb heq
            change a ∈ Snx at ha; change b ∈ Snx at hb
            dsimp only [f] at heq
            rw [dif_pos ha, dif_pos hb] at heq
            set p := (hpair_nx a ha).choose
            have hp := (hpair_nx a ha).choose_spec
            have hpb := (hpair_nx b hb).choose_spec
            rw [← heq] at hpb
            have hpne : p.1 ≠ p.2 := fun h =>
              disjoint_left.mp hdisj_er (mem_product.mp hp.1).1 (h ▸ (mem_product.mp hp.1).2)
            by_contra hab
            have hsub : ({p.1, p.2} : Block) ⊆ a ∩ b := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_inter.mpr ⟨hp.2.1, hpb.2.1⟩
              · exact mem_inter.mpr ⟨hp.2.2, hpb.2.2⟩
            have h2 : 2 ≤ (a ∩ b).card := (card_pair hpne).symm ▸ card_le_card hsub
            have := hlin a (hSLW (mem_filter.mp ha).1) b (hSLW (mem_filter.mp hb).1) hab
            omega
        rw [card_product, card_erase_of_mem hx1, card_erase_of_mem hx2] at hle
        exact hle
    omega

private lemma identities (L : Space)
    (hs : ∀ a ∈ L, 2 ≤ a.card) (h5 : ∀ b ∈ L, b.card ≤ 5)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    let n2 := (L.filter fun a => a.card = 2).card
    let n3 := (L.filter fun a => a.card = 3).card
    let n4 := (L.filter fun a => a.card = 4).card
    let n5 := (L.filter fun a => a.card = 5).card
    n2 + n3 + n4 + n5 = L.card ∧
    n2 + 3 * n3 + 6 * n4 + 10 * n5 = 66 ∧
    2 * (∑ a ∈ L, a.card) + n4 + 3 * n5 = 3 * L.card + 66 := by
  intro n2 n3 n4 n5
  have hsum := E19H4Analytic.sum_choose_two_eq L hs hl hc
  change ∑ a ∈ L, a.card.choose 2 = 66 at hsum
  have hvol := E19H4Analytic.volume_identity_12 L hs h5 hl hc
  have hcnt : n2 + n3 + n4 + n5 = L.card := by
    have hpt : ∀ a ∈ L,
        (if a.card = 2 then 1 else 0) + (if a.card = 3 then 1 else 0) +
        (if a.card = 4 then 1 else 0) + (if a.card = 5 then 1 else 0) = 1 := by
      intro a ha; have := hs a ha; have := h5 a ha; interval_cases a.card <;> decide
    have ht := sum_congr rfl hpt
    simp only [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id] at ht
    exact ht
  have hpairs : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 66 := by
    have hpt : ∀ a ∈ L,
        (if a.card = 2 then 1 else 0) + 3 * (if a.card = 3 then 1 else 0) +
        6 * (if a.card = 4 then 1 else 0) + 10 * (if a.card = 5 then 1 else 0) = a.card.choose 2 := by
      intro a ha; have := hs a ha; have := h5 a ha; interval_cases a.card <;> decide
    have ht := sum_congr rfl hpt
    simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at ht
    rw [hsum] at ht
    exact ht
  exact ⟨hcnt, hpairs, hvol⟩

private lemma refute_R1 {L LW H Cfin Rset : Space} {W : Block} {v₀ : Fin 12}
    (hLW_def : LW = L.filter (fun a => v₀ ∉ a))
    (_hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2) (hstar_card : (L.filter fun a => v₀ ∈ a).card = 11)
    (hLW_card : LW.card + 11 = L.card) (h35 : L.card ≤ 35)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hcnt : (L.filter fun a => a.card = 2).card + (L.filter fun a => a.card = 3).card +
      (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card = L.card)
    (hpairs : (L.filter fun a => a.card = 2).card + 3 * (L.filter fun a => a.card = 3).card +
      6 * (L.filter fun a => a.card = 4).card + 10 * (L.filter fun a => a.card = 5).card = 66)
    (hvol : 2 * (∑ a ∈ L, a.card) + (L.filter fun a => a.card = 4).card +
      3 * (L.filter fun a => a.card = 5).card = 3 * L.card + 66)
    (hHLW : H ⊆ LW) (hCfin_sub : Cfin ⊆ H) (hRset_eq : Rset = H \ Cfin)
    (hCfin_card : Cfin.card = 23) (hRset_card : Rset.card = 1) (hH_card : H.card = 24)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  have hLW_le24 : LW.card ≤ 24 := by omega
  have hLW24 : LW.card = 24 := by
    have := card_le_card hHLW
    omega
  have hL35 : L.card = 35 := by omega
  obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp hRset_card
  have he₀_R : e₀ ∈ Rset := he₀_eq ▸ mem_singleton_self e₀
  have he₀_LW : e₀ ∈ LW := hHLW ((hRset_eq ▸ he₀_R |> mem_sdiff.mp).1)
  have he₀_notC : e₀ ∉ Cfin := (hRset_eq ▸ he₀_R |> mem_sdiff.mp).2
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hCfin_erase : Cfin ⊆ LW.erase e₀ := fun A hA =>
    mem_erase.mpr ⟨fun hEq => he₀_notC (hEq ▸ hA), hCfin_LW hA⟩
  have hCfin_sum_ub : ∑ A ∈ Cfin, (A.card - 1) ≤ 30 := by
    have h1 : ∑ A ∈ Cfin, (A.card - 1) ≤
        ∑ v ∈ e₀, ∑ A ∈ Cfin.filter (fun A => v ∈ A), (A.card - 1) := by
      calc ∑ A ∈ Cfin, (A.card - 1)
          ≤ ∑ A ∈ Cfin, (e₀ ∩ A).card * (A.card - 1) := sum_le_sum fun A hA => by
              have hpos : 1 ≤ (e₀ ∩ A).card := card_pos.mpr (hmeet e₀ he₀_R A hA)
              exact Nat.le_mul_of_pos_left _ hpos
        _ = ∑ A ∈ Cfin, ∑ v ∈ e₀, (if v ∈ A then A.card - 1 else 0) := by
            refine sum_congr rfl fun A _ => ?_
            rw [← sum_filter, sum_const, smul_eq_mul,
              show e₀.filter (fun v => v ∈ A) = e₀ ∩ A by ext v; simp]
        _ = ∑ v ∈ e₀, ∑ A ∈ Cfin, (if v ∈ A then A.card - 1 else 0) := sum_comm
        _ = ∑ v ∈ e₀, ∑ A ∈ Cfin.filter (fun A => v ∈ A), (A.card - 1) := by
            refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
    have h2 : ∑ v ∈ e₀, ∑ A ∈ Cfin.filter (fun A => v ∈ A), (A.card - 1) ≤
        ∑ _v ∈ e₀, (11 - e₀.card) :=
      sum_le_sum fun v hv => sum_inc_erase_avoid_le he₀_LW hCfin_erase hLW_lin hLW_subW hW_card hv
    rw [sum_const, smul_eq_mul] at h2
    have h2e := hLW_size e₀ he₀_LW
    have h5e := hLW_le5 e₀ he₀_LW
    have hmul : e₀.card * (11 - e₀.card) ≤ 30 := by interval_cases e₀.card <;> decide
    exact h1.trans (h2.trans hmul)
  have hn4_5 : (L.filter fun a => a.card = 4).card + 3 * (L.filter fun a => a.card = 5).card ≤ 7 := by
    omega
  have hvol82 : 82 ≤ ∑ a ∈ L, a.card := by omega
  have hstar_vol : ∑ a ∈ L.filter (fun a => v₀ ∈ a), a.card = 22 := by
    have hpt : ∀ a ∈ L.filter (fun a => v₀ ∈ a), a.card = 2 := fun a ha =>
      hcone a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hstar_card]
  have hLW_vol : 60 ≤ ∑ a ∈ LW, a.card := by
    have hsp := sum_filter_add_sum_filter_not L (fun a => v₀ ∈ a) (fun a => a.card)
    rw [← hLW_def] at hsp
    omega
  have hCfin_eq_er : Cfin = LW.erase e₀ := by
    refine eq_of_subset_of_card_le hCfin_erase ?_
    rw [card_erase_of_mem he₀_LW, hLW24, hCfin_card]
  have hLW_split : ∑ a ∈ LW, a.card = e₀.card + ∑ a ∈ Cfin, a.card := by
    rw [hCfin_eq_er, ← add_sum_erase LW (fun a => a.card) he₀_LW]
  have h5e := hLW_le5 e₀ he₀_LW
  have hCfin_vol : 55 ≤ ∑ a ∈ Cfin, a.card := by omega
  have hCfin_sum_lb : 32 ≤ ∑ A ∈ Cfin, (A.card - 1) := by
    have h1 : ∑ A ∈ Cfin, (A.card - 1) + Cfin.card = ∑ A ∈ Cfin, A.card := by
      calc ∑ A ∈ Cfin, (A.card - 1) + Cfin.card
          = ∑ A ∈ Cfin, (A.card - 1) + ∑ _A ∈ Cfin, 1 := by simp
        _ = ∑ A ∈ Cfin, ((A.card - 1) + 1) := sum_add_distrib.symm
        _ = ∑ A ∈ Cfin, A.card := sum_congr rfl fun A hA => by
            have := hLW_size A (hCfin_LW hA); omega
    omega
  omega

private lemma refute_R2 {L LW H Cfin Rset : Space} {W : Block} {v₀ : Fin 12}
    (hLW_def : LW = L.filter (fun a => v₀ ∉ a))
    (hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2) (h35 : L.card ≤ 35)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hcnt : (L.filter fun a => a.card = 2).card + (L.filter fun a => a.card = 3).card +
      (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card = L.card)
    (hpairs : (L.filter fun a => a.card = 2).card + 3 * (L.filter fun a => a.card = 3).card +
      6 * (L.filter fun a => a.card = 4).card + 10 * (L.filter fun a => a.card = 5).card = 66)
    (hHLW : H ⊆ LW) (hCfin_sub : Cfin ⊆ H) (hRset_eq : Rset = H \ Cfin)
    (hCfin_21 : 21 ≤ Cfin.card) (hRset_card : Rset.card = 2)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hRset_LW : Rset ⊆ LW := (hRset_eq ▸ sdiff_subset).trans hHLW
  obtain ⟨e₁, e₂, he12, hR_eq⟩ := card_eq_two.mp hRset_card
  have he1_R : e₁ ∈ Rset := hR_eq ▸ mem_insert_self e₁ {e₂}
  have he2_R : e₂ ∈ Rset := hR_eq ▸ mem_insert_of_mem (mem_singleton_self e₂)
  have he1_LW : e₁ ∈ LW := hRset_LW he1_R
  have he2_LW : e₂ ∈ LW := hRset_LW he2_R
  have he1_notC : e₁ ∉ Cfin := (mem_sdiff.mp (hRset_eq ▸ he1_R)).2
  have he2_notC : e₂ ∉ Cfin := (mem_sdiff.mp (hRset_eq ▸ he2_R)).2
  have hpb := pair_meeting_bound he1_LW he2_LW he12 hCfin_LW he1_notC he2_notC
    hLW_size hLW_lin hLW_subW hW_card (fun A hA => ⟨hmeet e₁ he1_R A hA, hmeet e₂ he2_R A hA⟩)
  have h2a := hLW_size e₁ he1_LW; have h5a := hLW_le5 e₁ he1_LW
  have h2b := hLW_size e₂ he2_LW; have h5b := hLW_le5 e₂ he2_LW
  have hdisj : Disjoint e₁ e₂ := by
    by_contra hnd
    rw [not_disjoint_iff_nonempty_inter] at hnd
    have hle := (hpb.2 hnd).2
    have hub : (12 - e₁.card - e₂.card) + (e₁.card - 1) * (e₂.card - 1) ≤ 18 := by
      interval_cases e₁.card <;> interval_cases e₂.card <;> decide
    omega
  have hmul := hpb.1 hdisj
  have he1_5 : e₁.card = 5 := by interval_cases e₁.card <;> interval_cases e₂.card <;> omega
  have he2_5 : e₂.card = 5 := by interval_cases e₂.card <;> omega
  have hun10 : (e₁ ∪ e₂).card = 10 := by rw [card_union_of_disjoint hdisj, he1_5, he2_5]
  have hsubW : e₁ ∪ e₂ ⊆ W := union_subset (hLW_subW e₁ he1_LW) (hLW_subW e₂ he2_LW)
  have hcomp1 : (W \ (e₁ ∪ e₂)).card = 1 := by rw [card_sdiff_of_subset hsubW, hW_card, hun10]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hcomp1
  have hzW : z ∈ W := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).1
  have hl3_sub : ∀ b ∈ L, 3 ≤ b.card → b ≠ e₁ → b ≠ e₂ → b.card = 3 ∧ z ∈ b := by
    intro b hbL hb3 hbne1 hbne2
    have hbv0 : v₀ ∉ b := fun h => by have := hcone b hbL h; omega
    have hbLW : b ∈ LW := by rw [hLW_def]; exact mem_filter.mpr ⟨hbL, hbv0⟩
    have hbW : b ⊆ W := hLW_subW b hbLW
    have hb1 : (b ∩ e₁).card ≤ 1 := hLW_lin b hbLW e₁ he1_LW hbne1
    have hb2 : (b ∩ e₂).card ≤ 1 := hLW_lin b hbLW e₂ he2_LW hbne2
    have hpart : b ⊆ (b ∩ e₁) ∪ (b ∩ e₂) ∪ (b ∩ (W \ (e₁ ∪ e₂))) := by
      intro x hxb
      by_cases hx1 : x ∈ e₁
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxb, hx1⟩))
      · by_cases hx2 : x ∈ e₂
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hxb, hx2⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨hbW hxb, fun h => by
            rcases mem_union.mp h with h1 | h2 <;> contradiction⟩⟩)
    have hc_le := (card_le_card hpart).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hcz : (b ∩ (W \ (e₁ ∪ e₂))).card ≤ 1 := by
      rw [hz_eq]; exact (card_le_card inter_subset_right).trans (by simp)
    have hb_eq3 : b.card = 3 := by omega
    have hcz1 : (b ∩ {z}).card = 1 := by rw [← hz_eq]; omega
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (b ∩ {z}).card)
    have hw' := mem_inter.mp hw
    rw [mem_singleton] at hw'
    exact ⟨hb_eq3, hw'.2 ▸ hw'.1⟩
  have hn4_0 : (L.filter fun a => a.card = 4).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbL, hb4⟩ := mem_filter.mp hb
    have := hl3_sub b hbL (by omega) (fun h => by subst h; omega) (fun h => by subst h; omega)
    omega
  have hn5_ge2 : 2 ≤ (L.filter fun a => a.card = 5).card := by
    have hsub : ({e₁, e₂} : Space) ⊆ L.filter fun a => a.card = 5 := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨hLW_sub he1_LW, he1_5⟩
      · exact mem_filter.mpr ⟨hLW_sub he2_LW, he2_5⟩
    exact (card_pair he12).symm.trans_le (card_le_card hsub)
  have hn3_sub : L.filter (fun a => a.card = 3) ⊆ LW.filter (fun a => z ∈ a) := by
    intro b hb
    obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
    have hbv0 : v₀ ∉ b := fun h => by have := hcone b hbL h; omega
    have hzb := (hl3_sub b hbL (by omega) (fun h => by subst h; omega) (fun h => by subst h; omega)).2
    rw [hLW_def]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hbL, hbv0⟩, hzb⟩
  have hn3_le5 : (L.filter fun a => a.card = 3).card ≤ 5 := by
    have h1 : 2 * (L.filter fun a => a.card = 3).card ≤
        ∑ b ∈ L.filter (fun a => a.card = 3), (b.card - 1) := by
      have hpt : ∀ b ∈ L.filter (fun a => a.card = 3), 2 = b.card - 1 := fun b hb => by
        rw [(mem_filter.mp hb).2]
      rw [← sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ b ∈ L.filter (fun a => a.card = 3), (b.card - 1) ≤
        ∑ b ∈ LW.filter (fun a => z ∈ a), (b.card - 1) :=
      sum_le_sum_of_subset_of_nonneg hn3_sub (fun _ _ _ => Nat.zero_le _)
    have h3 := sum_inc_erase_le Subset.rfl hLW_lin hLW_subW hW_card hzW
    omega
  omega

private lemma refute_R3 {L LW H Cfin Rset : Space} {W : Block}
    (hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hHLW : H ⊆ LW) (hCfin_sub : Cfin ⊆ H) (hRset_eq : Rset = H \ Cfin)
    (hCfin_19 : 19 ≤ Cfin.card) (hRset_card : Rset.card = 3)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hRset_LW : Rset ⊆ LW := (hRset_eq ▸ sdiff_subset).trans hHLW
  have h5_le2 : (Rset.filter fun e => e.card = 5).card ≤ 2 := by
    have hsub : Rset.filter (fun e => e.card = 5) ⊆ L.filter (fun e => e.card = 5) :=
      fun e he => mem_filter.mpr ⟨hLW_sub (hRset_LW (mem_filter.mp he).1), (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans hn5
  have hsp := card_filter_add_card_filter_not (s := Rset) (p := fun e => e.card ≤ 4)
  have heq : Rset.filter (fun e => ¬ e.card ≤ 4) = Rset.filter (fun e => e.card = 5) := by
    ext e; simp only [mem_filter]
    constructor <;> rintro ⟨he, hc⟩
    · have := hLW_le5 e (hRset_LW he); exact ⟨he, by omega⟩
    · exact ⟨he, by omega⟩
  rw [heq, hRset_card] at hsp
  have hle4_le1 : (Rset.filter fun e => e.card ≤ 4).card ≤ 1 := by
    by_contra hgt2
    obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq (by omega : 2 ≤ (Rset.filter fun e => e.card ≤ 4).card)
    obtain ⟨e₁, e₂, he12, hS2eq⟩ := card_eq_two.mp hS2card
    have he1f := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self e₁ {e₂}))
    have he2f := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self e₂)))
    have hpb := pair_meeting_bound (hRset_LW he1f.1) (hRset_LW he2f.1) he12
      hCfin_LW (mem_sdiff.mp (hRset_eq ▸ he1f.1)).2 (mem_sdiff.mp (hRset_eq ▸ he2f.1)).2
      hLW_size hLW_lin hLW_subW hW_card
      (fun A hA => ⟨hmeet e₁ he1f.1 A hA, hmeet e₂ he2f.1 A hA⟩)
    by_cases hd : Disjoint e₁ e₂
    · have := hpb.1 hd
      have : e₁.card * e₂.card ≤ 16 := Nat.mul_le_mul he1f.2 he2f.2
      omega
    · rw [not_disjoint_iff_nonempty_inter] at hd
      have hle := (hpb.2 hd).2
      have h2a := hLW_size e₁ (hRset_LW he1f.1)
      have h2b := hLW_size e₂ (hRset_LW he2f.1)
      have h4a := he1f.2; have h4b := he2f.2
      have hub : (12 - e₁.card - e₂.card) + (e₁.card - 1) * (e₂.card - 1) ≤ 13 := by
        interval_cases e₁.card <;> interval_cases e₂.card <;> decide
      omega
  have h5_eq2 : (Rset.filter fun e => e.card = 5).card = 2 := by omega
  have hle4_eq1 : (Rset.filter fun e => e.card ≤ 4).card = 1 := by omega
  obtain ⟨e₃, he3_eq⟩ := card_eq_one.mp hle4_eq1
  obtain ⟨e₁, e₂, he12, he12_eq⟩ := card_eq_two.mp h5_eq2
  have he3f := mem_filter.mp (he3_eq ▸ mem_singleton_self e₃)
  have he1f := mem_filter.mp (he12_eq ▸ mem_insert_self e₁ {e₂})
  have he2f := mem_filter.mp (he12_eq ▸ mem_insert_of_mem (mem_singleton_self e₂))
  have hd12 : Disjoint e₁ e₂ := by
    by_contra hnd
    rw [not_disjoint_iff_nonempty_inter] at hnd
    have hle := ((pair_meeting_bound (hRset_LW he1f.1) (hRset_LW he2f.1) he12
      hCfin_LW (mem_sdiff.mp (hRset_eq ▸ he1f.1)).2 (mem_sdiff.mp (hRset_eq ▸ he2f.1)).2
      hLW_size hLW_lin hLW_subW hW_card
      (fun A hA => ⟨hmeet e₁ he1f.1 A hA, hmeet e₂ he2f.1 A hA⟩)).2 hnd).2
    rw [he1f.2, he2f.2] at hle
    omega
  have hd_and_4 : ∀ e ∈ ({e₁, e₂} : Space), Disjoint e e₃ ∧ e₃.card = 4 := by
    intro e he
    have he_f : e ∈ Rset ∧ e.card = 5 := by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact he1f
      · exact he2f
    have hene : e ≠ e₃ := fun h => by rw [h] at he_f; exact absurd he_f.2 (by omega)
    have hpb := pair_meeting_bound (hRset_LW he_f.1) (hRset_LW he3f.1) hene
      hCfin_LW (mem_sdiff.mp (hRset_eq ▸ he_f.1)).2 (mem_sdiff.mp (hRset_eq ▸ he3f.1)).2
      hLW_size hLW_lin hLW_subW hW_card
      (fun A hA => ⟨hmeet e he_f.1 A hA, hmeet e₃ he3f.1 A hA⟩)
    have hd : Disjoint e e₃ := by
      by_contra hnd
      rw [not_disjoint_iff_nonempty_inter] at hnd
      have hle := (hpb.2 hnd).2
      rw [he_f.2] at hle
      have h2c := hLW_size e₃ (hRset_LW he3f.1)
      have h4c := he3f.2
      have hub : (12 - 5 - e₃.card) + (5 - 1) * (e₃.card - 1) ≤ 15 := by
        interval_cases e₃.card <;> decide
      omega
    have hmul := hpb.1 hd
    rw [he_f.2] at hmul
    have h4c := he3f.2
    exact ⟨hd, by omega⟩
  have hd13 := (hd_and_4 e₁ (mem_insert_self e₁ {e₂})).1
  have hd23 := (hd_and_4 e₂ (mem_insert_of_mem (mem_singleton_self e₂))).1
  have he3_4 := (hd_and_4 e₁ (mem_insert_self e₁ {e₂})).2
  have hun_sub : e₁ ∪ e₂ ∪ e₃ ⊆ W := union_subset
    (union_subset (hLW_subW e₁ (hRset_LW he1f.1)) (hLW_subW e₂ (hRset_LW he2f.1)))
    (hLW_subW e₃ (hRset_LW he3f.1))
  have hc_le := card_le_card hun_sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
    card_union_of_disjoint hd12, he1f.2, he2f.2, he3_4, hW_card] at hc_le
  omega

private lemma refute_R4 {L LW H Cfin Rset : Space} {W : Block}
    (hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hHLW : H ⊆ LW) (hCfin_sub : Cfin ⊆ H) (hRset_eq : Rset = H \ Cfin)
    (hCfin_17 : 17 ≤ Cfin.card) (hRset_card : Rset.card = 4)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hRset_LW : Rset ⊆ LW := (hRset_eq ▸ sdiff_subset).trans hHLW
  have h5_le2 : (Rset.filter fun e => e.card = 5).card ≤ 2 := by
    have hsub : Rset.filter (fun e => e.card = 5) ⊆ L.filter (fun e => e.card = 5) :=
      fun e he => mem_filter.mpr ⟨hLW_sub (hRset_LW (mem_filter.mp he).1), (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans hn5
  have hsp := card_filter_add_card_filter_not (s := Rset) (p := fun e => e.card ≤ 4)
  have heq : Rset.filter (fun e => ¬ e.card ≤ 4) = Rset.filter (fun e => e.card = 5) := by
    ext e; simp only [mem_filter]
    constructor <;> rintro ⟨he, hc⟩
    · have := hLW_le5 e (hRset_LW he); exact ⟨he, by omega⟩
    · exact ⟨he, by omega⟩
  rw [heq, hRset_card] at hsp
  obtain ⟨S2, hS2sub, hS2card⟩ := exists_subset_card_eq (by omega : 2 ≤ (Rset.filter fun e => e.card ≤ 4).card)
  obtain ⟨e₁, e₂, he12, hS2eq⟩ := card_eq_two.mp hS2card
  have he1f := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_self e₁ {e₂}))
  have he2f := mem_filter.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self e₂)))
  have hpb := pair_meeting_bound (hRset_LW he1f.1) (hRset_LW he2f.1) he12
    hCfin_LW (mem_sdiff.mp (hRset_eq ▸ he1f.1)).2 (mem_sdiff.mp (hRset_eq ▸ he2f.1)).2
    hLW_size hLW_lin hLW_subW hW_card
    (fun A hA => ⟨hmeet e₁ he1f.1 A hA, hmeet e₂ he2f.1 A hA⟩)
  by_cases hd : Disjoint e₁ e₂
  · have := hpb.1 hd
    have : e₁.card * e₂.card ≤ 16 := Nat.mul_le_mul he1f.2 he2f.2
    omega
  · rw [not_disjoint_iff_nonempty_inter] at hd
    have hle := (hpb.2 hd).2
    have h2a := hLW_size e₁ (hRset_LW he1f.1)
    have h2b := hLW_size e₂ (hRset_LW he2f.1)
    have h4a := he1f.2; have h4b := he2f.2
    have hub : (12 - e₁.card - e₂.card) + (e₁.card - 1) * (e₂.card - 1) ≤ 13 := by
      interval_cases e₁.card <;> interval_cases e₂.card <;> decide
    omega

private lemma refute_R5 {L LW H Cfin Rset : Space} {W : Block}
    (hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hHLW : H ⊆ LW) (hCfin_sub : Cfin ⊆ H) (hRset_eq : Rset = H \ Cfin)
    (hCfin_15 : 15 ≤ Cfin.card) (hRset_card : Rset.card = 5)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hRset_LW : Rset ⊆ LW := (hRset_eq ▸ sdiff_subset).trans hHLW
  have h5_le2 : (Rset.filter fun e => e.card = 5).card ≤ 2 := by
    have hsub : Rset.filter (fun e => e.card = 5) ⊆ L.filter (fun e => e.card = 5) :=
      fun e he => mem_filter.mpr ⟨hLW_sub (hRset_LW (mem_filter.mp he).1), (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans hn5
  have hsp := card_filter_add_card_filter_not (s := Rset) (p := fun e => e.card ≤ 4)
  have heq : Rset.filter (fun e => ¬ e.card ≤ 4) = Rset.filter (fun e => e.card = 5) := by
    ext e; simp only [mem_filter]
    constructor <;> rintro ⟨he, hc⟩
    · have := hLW_le5 e (hRset_LW he); exact ⟨he, by omega⟩
    · exact ⟨he, by omega⟩
  rw [heq, hRset_card] at hsp
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq (by omega : 3 ≤ (Rset.filter fun e => e.card ≤ 4).card)
  obtain ⟨e₁, S2, he1_not, hS3eq, hS2card⟩ := card_eq_succ.mp hS3card
  obtain ⟨e₂, e₃, he23, hS2eq⟩ := card_eq_two.mp hS2card
  have he1f := mem_filter.mp (hS3sub (hS3eq ▸ mem_insert_self e₁ S2))
  have he2f := mem_filter.mp (hS3sub (hS3eq ▸ mem_insert_of_mem (hS2eq ▸ mem_insert_self e₂ {e₃})))
  have he3f := mem_filter.mp (hS3sub (hS3eq ▸ mem_insert_of_mem (hS2eq ▸ mem_insert_of_mem (mem_singleton_self e₃))))
  have he12 : e₁ ≠ e₂ := fun h => he1_not (h ▸ hS2eq ▸ mem_insert_self e₂ {e₃})
  have he13 : e₁ ≠ e₃ := fun h => he1_not (h ▸ hS2eq ▸ mem_insert_of_mem (mem_singleton_self e₃))
  have hpair_force : ∀ a ∈ Rset, ∀ b ∈ Rset, a ≠ b → a.card ≤ 4 → b.card ≤ 4 →
      Disjoint a b ∧ a.card = 4 ∧ b.card = 4 := by
    intro a ha b hb hab ha4 hb4
    have hpb := pair_meeting_bound (hRset_LW ha) (hRset_LW hb) hab
      hCfin_LW (mem_sdiff.mp (hRset_eq ▸ ha)).2 (mem_sdiff.mp (hRset_eq ▸ hb)).2
      hLW_size hLW_lin hLW_subW hW_card
      (fun A hA => ⟨hmeet a ha A hA, hmeet b hb A hA⟩)
    have h2a := hLW_size a (hRset_LW ha); have h2b := hLW_size b (hRset_LW hb)
    have hd : Disjoint a b := by
      by_contra hnd
      rw [not_disjoint_iff_nonempty_inter] at hnd
      have hle := (hpb.2 hnd).2
      have hub : (12 - a.card - b.card) + (a.card - 1) * (b.card - 1) ≤ 13 := by
        interval_cases a.card <;> interval_cases b.card <;> decide
      omega
    have hmul := hpb.1 hd
    have ha4' : a.card = 4 := by interval_cases a.card <;> interval_cases b.card <;> omega
    have hb4' : b.card = 4 := by interval_cases b.card <;> omega
    exact ⟨hd, ha4', hb4'⟩
  obtain ⟨hd12, he1_4, he2_4⟩ := hpair_force e₁ he1f.1 e₂ he2f.1 he12 he1f.2 he2f.2
  obtain ⟨hd13, _, he3_4⟩ := hpair_force e₁ he1f.1 e₃ he3f.1 he13 he1f.2 he3f.2
  obtain ⟨hd23, _, _⟩ := hpair_force e₂ he2f.1 e₃ he3f.1 he23 he2f.2 he3f.2
  have hun_sub : e₁ ∪ e₂ ∪ e₃ ⊆ W := union_subset
    (union_subset (hLW_subW e₁ (hRset_LW he1f.1)) (hLW_subW e₂ (hRset_LW he2f.1)))
    (hLW_subW e₃ (hRset_LW he3f.1))
  have hc_le := card_le_card hun_sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
    card_union_of_disjoint hd12, he1_4, he2_4, he3_4, hW_card] at hc_le
  omega

private lemma refute_R6 {L LW H Cfin Rset : Space} {W : Block}
    (Cstar : (E19Wave5.disjGraph H).ConnectedComponent)
    (hLW_sub : LW ⊆ L) (hLW_subW : ∀ a ∈ LW, a ⊆ W) (hW_card : W.card = 11)
    (hLW_size : ∀ a ∈ LW, 2 ≤ a.card) (hLW_le5 : ∀ a ∈ LW, a.card ≤ 5)
    (hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1)
    (h30 : 30 ≤ L.card) (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card ≤ 2)
    (hcnt : (L.filter fun a => a.card = 2).card + (L.filter fun a => a.card = 3).card +
      (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card = L.card)
    (hpairs : (L.filter fun a => a.card = 2).card + 3 * (L.filter fun a => a.card = 3).card +
      6 * (L.filter fun a => a.card = 4).card + 10 * (L.filter fun a => a.card = 5).card = 66)
    (hHLW : H ⊆ LW)
    (hCfin_def : Cfin = H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : {X // X ∈ H}) ∈ Cstar.supp))
    (hRset_eq : Rset = H \ Cfin)
    (hCfin_card : Cfin.card = Fintype.card Cstar.supp)
    (hk13 : 13 ≤ Fintype.card Cstar.supp) (hRset_card : Rset.card = 6)
    (hH_sub : H.card - Fintype.card Cstar.supp = 6)
    (hEord_gt : 2 * (Fintype.card Cstar.supp : ℝ) * ((Fintype.card Cstar.supp : ℝ) - 6) <
      (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (E19Wave5.disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * 6)
    (hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty) : False := by
  let k := Fintype.card Cstar.supp
  let V := {X : Block // X ∈ H}
  have hCfin_sub : Cfin ⊆ H := by rw [hCfin_def]; exact filter_subset _ _
  have hCfin_LW : Cfin ⊆ LW := hCfin_sub.trans hHLW
  have hRset_LW : Rset ⊆ LW := (hRset_eq ▸ sdiff_subset).trans hHLW
  have hH_size : ∀ a ∈ H, 2 ≤ a.card := fun a ha => hLW_size a (hHLW ha)
  have hH_lin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hLW_lin a (hHLW ha) b (hHLW hb)
  -- Step 1: Every block in Rset has size ≥ 4
  have hRset_ge4 : ∀ e ∈ Rset, 4 ≤ e.card := by
    intro e he
    by_contra hlt4
    have he_le3 : e.card ≤ 3 := by omega
    have hother5 : ∀ e' ∈ Rset.erase e, e'.card = 5 := by
      intro e' he'
      obtain ⟨hne, he'R⟩ := mem_erase.mp he'
      have hpb := pair_meeting_bound (hRset_LW he) (hRset_LW he'R) hne.symm
        hCfin_LW (mem_sdiff.mp (hRset_eq ▸ he)).2 (mem_sdiff.mp (hRset_eq ▸ he'R)).2
        hLW_size hLW_lin hLW_subW hW_card
        (fun A hA => ⟨hmeet e he A hA, hmeet e' he'R A hA⟩)
      have h2e := hLW_size e (hRset_LW he)
      have h2e' := hLW_size e' (hRset_LW he'R)
      have h5e' := hLW_le5 e' (hRset_LW he'R)
      by_contra hne5
      have he'_le4 : e'.card ≤ 4 := by omega
      by_cases hd : Disjoint e e'
      · have hmul := hpb.1 hd
        have : e.card * e'.card ≤ 12 := Nat.mul_le_mul he_le3 he'_le4
        omega
      · rw [not_disjoint_iff_nonempty_inter] at hd
        have hle := (hpb.2 hd).2
        have hub : (12 - e.card - e'.card) + (e.card - 1) * (e'.card - 1) ≤ 11 := by
          interval_cases e.card <;> interval_cases e'.card <;> decide
        omega
    have hsub5 : Rset.erase e ⊆ L.filter (fun b => b.card = 5) := fun e' he' =>
      mem_filter.mpr ⟨hLW_sub (hRset_LW (mem_erase.mp he').2), hother5 e' he'⟩
    have hle5c := card_le_card hsub5
    rw [card_erase_of_mem he, hRset_card] at hle5c
    omega
  -- Step 2: Count edges in Cstar using C3 := Cfin.filter (3 ≤ ·.card)
  let C2 : Space := Cfin.filter (fun b => b.card = 2)
  let C3 : Space := Cfin.filter (fun b => 3 ≤ b.card)
  have hC_split : C2.card + C3.card = k := by
    have hsp := card_filter_add_card_filter_not (s := Cfin) (p := fun b => b.card = 2)
    have heq : Cfin.filter (fun b => ¬ b.card = 2) = C3 := by
      ext b; simp only [C3, mem_filter]
      constructor <;> rintro ⟨hb, hc⟩
      · exact ⟨hb, by have := hLW_size b (hCfin_LW hb); omega⟩
      · exact ⟨hb, by omega⟩
    rw [heq, hCfin_card] at hsp
    exact hsp
  have hEord_ub : (∑ A : Cstar.supp, ∑ B : Cstar.supp,
      if (E19Wave5.disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) ≤
      2 * (C3.card : ℝ) * ((k : ℝ) - 1) := by
    let C3sup : Finset Cstar.supp := Finset.univ.filter (fun A : Cstar.supp => A.1.1 ∈ C3)
    have hC3sup_card : C3sup.card = C3.card := by
      refine card_bij (fun A _ => A.1.1) ?_ ?_ ?_
      · intro A hA; exact (mem_filter.mp hA).2
      · intro A₁ _ A₂ _ h; exact Subtype.ext (Subtype.ext h)
      · intro b hb
        have hbCfin : b ∈ Cfin := (mem_filter.mp hb).1
        have hbCfin' := hbCfin
        rw [hCfin_def] at hbCfin'
        have hbH : b ∈ H := (mem_filter.mp hbCfin').1
        have hbC : (⟨b, hbH⟩ : V) ∈ Cstar.supp := (mem_filter.mp hbCfin').2.choose_spec
        exact ⟨⟨⟨b, hbH⟩, hbC⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
    have hpt : ∀ A B : Cstar.supp,
        (if (E19Wave5.disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) ≤
        (if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) + (if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) := by
      intro A B
      by_cases hadj : (E19Wave5.disjGraph H).Adj A.1 B.1
      · rw [if_pos hadj]
        have hne : A ≠ B := fun h => (E19Wave5.disjGraph H).ne_of_adj hadj (congrArg Subtype.val h)
        have hmul6 : 6 ≤ A.1.1.card * B.1.1.card := by
          have h1 := E19Wave5.adj_card_mul_ge_outside H hH_lin Cstar hadj
          omega
        have hA2 := hH_size A.1.1 A.1.2
        have hB2 := hH_size B.1.1 B.1.2
        have hAC : A.1.1 ∈ Cfin := by rw [hCfin_def]; exact mem_filter.mpr ⟨A.1.2, A.1.2, A.2⟩
        have hBC : B.1.1 ∈ Cfin := by rw [hCfin_def]; exact mem_filter.mpr ⟨B.1.2, B.1.2, B.2⟩
        by_cases hA3 : 3 ≤ A.1.1.card
        · have hAm : A ∈ C3sup := mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hAC, hA3⟩⟩
          have h1 : (1 : ℝ) ≤ (if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) := by rw [if_pos ⟨hne, hAm⟩]
          have h0 : (0 : ℝ) ≤ (if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · have hB3 : 3 ≤ B.1.1.card := by
            have hAeq2 : A.1.1.card = 2 := by omega
            rw [hAeq2] at hmul6
            omega
          have hBm : B ∈ C3sup := mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hBC, hB3⟩⟩
          have h1 : (1 : ℝ) ≤ (if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) := by rw [if_pos ⟨hne, hBm⟩]
          have h0 : (0 : ℝ) ≤ (if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
      · rw [if_neg hadj]
        have h0a : (0 : ℝ) ≤ (if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h0b : (0 : ℝ) ≤ (if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    have hsum_le : (∑ A : Cstar.supp, ∑ B : Cstar.supp,
        if (E19Wave5.disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) ≤
        (∑ A : Cstar.supp, ∑ B : Cstar.supp, if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) +
        (∑ A : Cstar.supp, ∑ B : Cstar.supp, if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun A _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun B _ => hpt A B
    have hk1 : 1 ≤ k := by omega
    have hs1 : (∑ A : Cstar.supp, ∑ B : Cstar.supp, if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) =
        (C3.card : ℝ) * ((k : ℝ) - 1) := by
      have hrow : ∀ A : Cstar.supp, (∑ B : Cstar.supp, if A ≠ B ∧ A ∈ C3sup then (1 : ℝ) else 0) =
          if A ∈ C3sup then (k : ℝ) - 1 else 0 := by
        intro A
        by_cases hA : A ∈ C3sup
        · simp only [hA, and_true, ↓reduceIte]
          have hc : (univ.filter (fun B : Cstar.supp => A ≠ B)).card = k - 1 := by
            rw [show univ.filter (fun B : Cstar.supp => A ≠ B) = univ.erase A by ext B; simp [ne_comm]]
            rw [card_erase_of_mem (mem_univ A), card_univ]
          rw [← sum_filter, sum_const, nsmul_eq_mul, hc, Nat.cast_sub hk1, Nat.cast_one, mul_one]
        · simp [hA]
      rw [sum_congr rfl fun A _ => hrow A, ← sum_filter, sum_const, nsmul_eq_mul,
        filter_mem_eq_inter, univ_inter, hC3sup_card]
    have hs2 : (∑ A : Cstar.supp, ∑ B : Cstar.supp, if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) =
        (C3.card : ℝ) * ((k : ℝ) - 1) := by
      rw [sum_comm]
      have hrow : ∀ B : Cstar.supp, (∑ A : Cstar.supp, if A ≠ B ∧ B ∈ C3sup then (1 : ℝ) else 0) =
          if B ∈ C3sup then (k : ℝ) - 1 else 0 := by
        intro B
        by_cases hB : B ∈ C3sup
        · simp only [hB, and_true, ↓reduceIte]
          have hc : (univ.filter (fun A : Cstar.supp => A ≠ B)).card = k - 1 := by
            rw [show univ.filter (fun A : Cstar.supp => A ≠ B) = univ.erase B by ext A; simp]
            rw [card_erase_of_mem (mem_univ B), card_univ]
          rw [← sum_filter, sum_const, nsmul_eq_mul, hc, Nat.cast_sub hk1, Nat.cast_one, mul_one]
        · simp [hB]
      rw [sum_congr rfl fun B _ => hrow B, ← sum_filter, sum_const, nsmul_eq_mul,
        filter_mem_eq_inter, univ_inter, hC3sup_card]
    linarith only [hsum_le, hs1, hs2]
  have hC3_ge2 : 2 ≤ C3.card := by
    have hstep : 2 * (k : ℝ) * ((k : ℝ) - 6) < 12 * (C3.card : ℝ) * ((k : ℝ) - 1) := by
      nlinarith only [hEord_gt, hEord_ub]
    have hk_cast : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk13
    by_contra hlt2
    have hm1 : C3.card ≤ 1 := by omega
    have hm1R : (C3.card : ℝ) ≤ 1 := by exact_mod_cast hm1
    have h1 : 12 * (C3.card : ℝ) * ((k : ℝ) - 1) ≤ 12 * ((k : ℝ) - 1) := by nlinarith only [hm1R, hk_cast]
    nlinarith only [hstep, h1, hk_cast]
  -- Step 3: Profile arithmetic forces n5 = 0, n4 = 6, n3 ≤ 3, C2.card ≥ 10
  have hdisj_C3_R : Disjoint C3 Rset := disjoint_left.mpr fun b hb1 hb2 =>
    (mem_sdiff.mp (hRset_eq ▸ hb2)).2 (mem_filter.mp hb1).1
  have hsub_L3 : C3 ∪ Rset ⊆ L.filter (fun b => 3 ≤ b.card) := by
    intro b hb
    rcases mem_union.mp hb with h1 | h2
    · exact mem_filter.mpr ⟨hLW_sub (hCfin_LW (mem_filter.mp h1).1), (mem_filter.mp h1).2⟩
    · have hb4 := hRset_ge4 b h2
      exact mem_filter.mpr ⟨hLW_sub (hRset_LW h2), by omega⟩
  have hR_sub_L4 : Rset ⊆ L.filter (fun b => 4 ≤ b.card) := fun b hb =>
    mem_filter.mpr ⟨hLW_sub (hRset_LW hb), hRset_ge4 b hb⟩
  have hL3_split : (L.filter fun b => 3 ≤ b.card).card =
      (L.filter fun a => a.card = 3).card + (L.filter fun b => 4 ≤ b.card).card := by
    have hsp := card_filter_add_card_filter_not (s := L.filter fun b => 3 ≤ b.card) (p := fun b => b.card = 3)
    have heq1 : (L.filter fun b => 3 ≤ b.card).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [mem_filter]; constructor
      · rintro ⟨⟨hb, _⟩, h3⟩; exact ⟨hb, h3⟩
      · rintro ⟨hb, h3⟩; exact ⟨⟨hb, by omega⟩, h3⟩
    have heq2 : (L.filter fun b => 3 ≤ b.card).filter (fun b => ¬ b.card = 3) = L.filter (fun b => 4 ≤ b.card) := by
      ext b; simp only [mem_filter]; constructor
      · rintro ⟨⟨hb, h3⟩, hne⟩; exact ⟨hb, by omega⟩
      · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, by omega⟩
    rw [heq1, heq2] at hsp
    exact hsp.symm
  have hL4_split : (L.filter fun b => 4 ≤ b.card).card =
      (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card := by
    have hsp := card_filter_add_card_filter_not (s := L.filter fun b => 4 ≤ b.card) (p := fun b => b.card = 4)
    have heq1 : (L.filter fun b => 4 ≤ b.card).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [mem_filter]; constructor
      · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
      · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    have heq2 : (L.filter fun b => 4 ≤ b.card).filter (fun b => ¬ b.card = 4) = L.filter (fun b => b.card = 5) := by
      ext b; simp only [mem_filter]; constructor
      · rintro ⟨⟨hb, h4⟩, hne⟩; have := hle5 b hb; exact ⟨hb, by omega⟩
      · rintro ⟨hb, h5⟩; exact ⟨⟨hb, by omega⟩, by omega⟩
    rw [heq1, heq2] at hsp
    exact hsp.symm
  have hC3_add_R : C3.card + 6 ≤ (L.filter fun a => a.card = 3).card +
      (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card := by
    have hc := card_le_card hsub_L3
    rw [card_union_of_disjoint hdisj_C3_R, hRset_card, hL3_split, hL4_split] at hc
    omega
  have h45_ge6 : 6 ≤ (L.filter fun a => a.card = 4).card + (L.filter fun a => a.card = 5).card := by
    have hc := card_le_card hR_sub_L4
    rw [hRset_card, hL4_split] at hc
    exact hc
  have hn5_0 : (L.filter fun a => a.card = 5).card = 0 := by omega
  have hn3_le3 : (L.filter fun a => a.card = 3).card ≤ 3 := by omega
  have hC3_le3 : C3.card ≤ 3 := by omega
  have hC2_ge10 : 10 ≤ C2.card := by omega
  have hRset_all4 : ∀ b ∈ Rset, b.card = 4 := fun b hb => by
    have h4 := hRset_ge4 b hb
    have h5 := hLW_le5 b (hRset_LW hb)
    by_contra hne4
    have h5b : b.card = 5 := by omega
    have hpos : 1 ≤ (L.filter fun a => a.card = 5).card :=
      card_pos.mpr ⟨b, mem_filter.mpr ⟨hLW_sub (hRset_LW hb), h5b⟩⟩
    omega
  -- Step 4: Each point in W lies in ≤ 3 blocks of Rset; each edge in C2 forces deg_R(u)=3, deg_R(v)=3
  have hdegR_le3 : ∀ v ∈ W, (Rset.filter (fun b => v ∈ b)).card ≤ 3 := by
    intro v hv
    have h1 : 3 * (Rset.filter (fun b => v ∈ b)).card ≤
        ∑ b ∈ Rset.filter (fun b => v ∈ b), (b.card - 1) := by
      have hpt : ∀ b ∈ Rset.filter (fun b => v ∈ b), 3 = b.card - 1 := fun b hb => by
        rw [hRset_all4 b (mem_filter.mp hb).1]
      rw [← sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have h2 := sum_inc_erase_le hRset_LW hLW_lin hLW_subW hW_card hv
    omega
  have hC2_pair : ∀ e ∈ C2, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      (Rset.filter (fun b => u ∈ b)).card = 3 ∧
      (Rset.filter (fun b => v ∈ b)).card = 3 ∧
      Disjoint (Rset.filter (fun b => u ∈ b)) (Rset.filter (fun b => v ∈ b)) := by
    intro e he u hu v hv huv
    have heC : e ∈ Cfin := (mem_filter.mp he).1
    have he2 : e.card = 2 := (mem_filter.mp he).2
    have heLW : e ∈ LW := hCfin_LW heC
    have he_eq : e = {u, v} := pair_eq huv he2 hu hv
    have huW : u ∈ W := hLW_subW e heLW hu
    have hvW : v ∈ W := hLW_subW e heLW hv
    have hdisj_uv : Disjoint (Rset.filter (fun b => u ∈ b)) (Rset.filter (fun b => v ∈ b)) := by
      rw [disjoint_left]
      intro b hbu hbv
      have hbR := (mem_filter.mp hbu).1
      have hbLW := hRset_LW hbR
      have hne : b ≠ e := fun h => (mem_sdiff.mp (hRset_eq ▸ hbR)).2 (h ▸ heC)
      have hsub : ({u, v} : Block) ⊆ b ∩ e := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp hbu).2, hu⟩
        · exact mem_inter.mpr ⟨(mem_filter.mp hbv).2, hv⟩
      have h2 : 2 ≤ (b ∩ e).card := (card_pair huv).symm ▸ card_le_card hsub
      have := hLW_lin b hbLW e heLW hne
      omega
    have hcov_R : Rset ⊆ Rset.filter (fun b => u ∈ b) ∪ Rset.filter (fun b => v ∈ b) := by
      intro b hb
      obtain ⟨z, hz⟩ := hmeet b hb e heC
      obtain ⟨hzb, hze⟩ := mem_inter.mp hz
      rw [he_eq, mem_insert, mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, hzb⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb, hzb⟩)
    have hle := card_le_card hcov_R
    rw [card_union_of_disjoint hdisj_uv, hRset_card] at hle
    have h3u := hdegR_le3 u huW
    have h3v := hdegR_le3 v hvW
    exact ⟨by omega, by omega, hdisj_uv⟩
  have hC2_disj : (C2 : Set Block).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, disjoint_left]
    intro u hu1 hu2
    change u ∈ e₁ at hu1
    change u ∈ e₂ at hu2
    have he₁' : e₁ ∈ C2 := mem_coe.mp he₁
    have he₂' : e₂ ∈ C2 := mem_coe.mp he₂
    have he₁_2 : e₁.card = 2 := (mem_filter.mp he₁').2
    have he₂_2 : e₂.card = 2 := (mem_filter.mp he₂').2
    obtain ⟨v₁, hv₁⟩ := card_pos.mp (by rw [card_erase_of_mem hu1, he₁_2]; decide : 0 < (e₁.erase u).card)
    obtain ⟨hv1u, hv1e⟩ := mem_erase.mp hv₁
    obtain ⟨v₂, hv₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu2, he₂_2]; decide : 0 < (e₂.erase u).card)
    obtain ⟨hv2u, hv2e⟩ := mem_erase.mp hv₂
    obtain ⟨hRu, _, hdisj1⟩ := hC2_pair e₁ he₁' u hu1 v₁ hv1e hv1u.symm
    obtain ⟨_, _, hdisj2⟩ := hC2_pair e₂ he₂' u hu2 v₂ hv2e hv2u.symm
    let Ru := Rset.filter (fun b => u ∈ b)
    have huW : u ∈ W := hLW_subW e₁ (hCfin_LW (mem_filter.mp he₁').1) hu1
    have hv1W : v₁ ∈ W := hLW_subW e₁ (hCfin_LW (mem_filter.mp he₁').1) hv1e
    have hv2W : v₂ ∈ W := hLW_subW e₂ (hCfin_LW (mem_filter.mp he₂').1) hv2e
    have hpw_Ru : (Ru : Set Block).PairwiseDisjoint (fun b => b.erase u) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro w hwa hwb
      have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
      have hwa' := mem_erase.mp hwa; have hwb' := mem_erase.mp hwb
      have hsub : ({u, w} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨ha'.2, hb'.2⟩
        · exact mem_inter.mpr ⟨hwa'.2, hwb'.2⟩
      have h2 : 2 ≤ (a ∩ b).card := (card_pair hwa'.1.symm).symm ▸ card_le_card hsub
      have := hLW_lin a (hRset_LW ha'.1) b (hRset_LW hb'.1) hab
      omega
    let U := Ru.biUnion (fun b => b.erase u)
    have hU_card : U.card = 9 := by
      rw [card_biUnion hpw_Ru]
      have hpt : ∀ b ∈ Ru, (b.erase u).card = 3 := fun b hb => by
        have hb' := mem_filter.mp hb
        rw [card_erase_of_mem hb'.2, hRset_all4 b hb'.1]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hRu]
    have hU_sub : U ⊆ W.erase u := by
      intro w hw
      obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, hLW_subW b (hRset_LW (mem_filter.mp hb).1) (mem_erase.mp hwb).2⟩
    have hcomp_card : (W.erase u \ U).card = 1 := by
      rw [card_sdiff_of_subset hU_sub, card_erase_of_mem huW, hW_card, hU_card]
    have hv1_in : v₁ ∈ W.erase u \ U := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv1u, hv1W⟩, fun hv1U => ?_⟩
      obtain ⟨b, hbR, hvb⟩ := mem_biUnion.mp hv1U
      exact disjoint_left.mp hdisj1 hbR (mem_filter.mpr ⟨(mem_filter.mp hbR).1, (mem_erase.mp hvb).2⟩)
    have hv2_in : v₂ ∈ W.erase u \ U := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv2u, hv2W⟩, fun hv2U => ?_⟩
      obtain ⟨b, hbR, hvb⟩ := mem_biUnion.mp hv2U
      exact disjoint_left.mp hdisj2 hbR (mem_filter.mpr ⟨(mem_filter.mp hbR).1, (mem_erase.mp hvb).2⟩)
    have hv12 : v₁ = v₂ := card_le_one.mp (le_of_eq hcomp_card) v₁ hv1_in v₂ hv2_in
    have he1_eq := pair_eq hv1u.symm he₁_2 hu1 hv1e
    have he2_eq := pair_eq hv2u.symm he₂_2 hu2 hv2e
    exact hne (he1_eq.trans (by rw [hv12, ← he2_eq]))
  have hbi_sub : C2.biUnion id ⊆ W := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact hLW_subW e (hCfin_LW (mem_filter.mp he).1) hxe
  have hle11 : (C2.biUnion id).card ≤ 11 := hW_card ▸ card_le_card hbi_sub
  rw [card_biUnion hC2_disj] at hle11
  have hpt2 : ∀ e ∈ C2, (id e).card = 2 := fun e he => (mem_filter.mp he).2
  rw [sum_congr rfl hpt2, sum_const, smul_eq_mul] at hle11
  omega

theorem solve_H2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro L hsize hlin hcov hle5 _hex4 hn5 h30 _h18 h35 _hlarge hw11 _hM _hcone2
  have hne_univ : (L.filter fun b => 3 ≤ b.card).biUnion id ≠ univ := by
    intro heq
    rw [heq, card_univ, Fintype.card_fin] at hw11
    omega
  obtain ⟨v₀, _, hv₀_not⟩ := not_subset.mp (show ¬ univ ⊆ (L.filter fun b => 3 ≤ b.card).biUnion id
    from fun hsub => hne_univ (Subset.antisymm (subset_univ _) hsub))
  have hcone : ∀ a ∈ L, v₀ ∈ a → a.card = 2 := by
    intro a ha hva
    have ha2 := hsize a ha
    by_contra hne2
    exact hv₀_not (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, by omega⟩, hva⟩)
  let W : Block := univ.erase v₀
  have hW_card : W.card = 11 := by
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  let LW : Space := L.filter (fun a => v₀ ∉ a)
  have hLW_sub : LW ⊆ L := filter_subset _ _
  have hLW_subW : ∀ a ∈ LW, a ⊆ W := fun a ha x hx =>
    mem_erase.mpr ⟨fun h => (mem_filter.mp ha).2 (h ▸ hx), mem_univ x⟩
  have hstar_card : (L.filter fun a => v₀ ∈ a).card = 11 :=
    star_card_of_cone L hlin hcov v₀ hcone
  have hLW_card : LW.card + 11 = L.card := by
    have hsp := card_filter_add_card_filter_not (s := L) (p := fun a => v₀ ∈ a)
    change (L.filter fun a => v₀ ∈ a).card + LW.card = L.card at hsp
    omega
  have hLW_le24 : LW.card ≤ 2 * 12 := by omega
  have hLW_size : ∀ a ∈ LW, 2 ≤ a.card := fun a ha => hsize a (hLW_sub ha)
  have hLW_le5 : ∀ a ∈ LW, a.card ≤ 5 := fun a ha => hle5 a (hLW_sub ha)
  have hLW_lin : ∀ a ∈ LW, ∀ b ∈ LW, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (hLW_sub ha) b (hLW_sub hb)
  have hno_viol : ∀ H : Space, H ⊆ LW →
      H.card + (E19Wave5.disjGraph H).oddComponents.ncard ≤ 2 * 12 := by
    intro H hHLW
    by_contra hgt
    have hviol : 2 * 12 + 1 ≤ H.card + (E19Wave5.disjGraph H).oddComponents.ncard := by omega
    have hH_size : ∀ a ∈ H, 2 ≤ a.card := fun a ha => hLW_size a (hHLW ha)
    have hH_lin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1 :=
      fun a ha b hb => hLW_lin a (hHLW ha) b (hHLW hb)
    obtain ⟨Cstar, hkR, hR12, hp4, hk_lb, hH17, hH_frac, hex_edge, hR_bound, hEord_gt⟩ :=
      E19Wave5.violator_lower_bounds H (r := 2) (by decide) hH_size hH_lin hviol
    let V := {A : Block // A ∈ H}
    let k : ℕ := Fintype.card Cstar.supp
    let R : ℕ := H.card - k
    let p : ℕ := 12 - R
    change k + R = H.card at hkR
    change R < 12 at hR12
    change 2 * 2 * (2 - 1) ≤ p at hp4
    change 2 * p + 1 ≤ k at hk_lb
    change (5 * 2 - 4) * 12 < (3 * 2 - 2) * H.card at hH_frac
    change 4 * (2 - 1) * R ≤ 2 * (2 * p + 1) at hR_bound
    let Cfin : Space := H.filter (fun A => ∃ hA : A ∈ H, (⟨A, hA⟩ : V) ∈ Cstar.supp)
    let Rset : Space := H \ Cfin
    have hCfin_card : Cfin.card = k := by
      refine card_bij (fun A hA =>
        (⟨⟨A, (mem_filter.mp hA).1⟩, (mem_filter.mp hA).2.choose_spec⟩ : Cstar.supp))
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg (fun e : Cstar.supp => e.1.1) h)
        (fun e _ => ⟨e.1.1, mem_filter.mpr ⟨e.1.2, ⟨e.1.2, e.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)
    have hCfin_sub : Cfin ⊆ H := filter_subset _ _
    have hRset_card : Rset.card = R := by
      rw [card_sdiff_of_subset hCfin_sub, hCfin_card]
    have hmeet : ∀ e ∈ Rset, ∀ A ∈ Cfin, (e ∩ A).Nonempty := by
      intro e he A hA
      have heH : e ∈ H := sdiff_subset he
      have he_notC : e ∉ Cfin := (mem_sdiff.mp he).2
      have hAH : A ∈ H := hCfin_sub hA
      have hAC : (⟨A, hAH⟩ : V) ∈ Cstar.supp := (mem_filter.mp hA).2.choose_spec
      have he_notC' : (⟨e, heH⟩ : V) ∉ Cstar.supp := fun h =>
        he_notC (mem_filter.mpr ⟨heH, ⟨heH, h⟩⟩)
      have hne : (⟨e, heH⟩ : V) ≠ ⟨A, hAH⟩ := fun h => he_notC' (h ▸ hAC)
      have hnadj : ¬ (E19Wave5.disjGraph H).Adj ⟨e, heH⟩ ⟨A, hAH⟩ := by
        intro hadj
        have hr1 := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        have hr2 := (SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨A, hAH⟩).mp hAC
        exact he_notC' ((SimpleGraph.ConnectedComponent.mem_supp_iff Cstar ⟨e, heH⟩).mpr (hr1.trans hr2))
      by_contra hnot
      exact hnadj ⟨hne, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩
    have hH_le24 : H.card ≤ 24 := (card_le_card hHLW).trans hLW_le24
    have hR_range : 1 ≤ R ∧ R ≤ 6 := by omega
    obtain ⟨hcnt, hpairs, hvol⟩ := identities L hsize hle5 hlin hcov
    have hR_cases : R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 ∨ R = 5 ∨ R = 6 := by omega
    rcases hR_cases with hR | hR | hR | hR | hR | hR
    · have hc23 : Cfin.card = 23 := by rw [hCfin_card]; omega
      have hr1 : Rset.card = 1 := by rw [hRset_card, hR]
      have hh24 : H.card = 24 := by omega
      exact refute_R1 rfl hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin hcone hstar_card
        hLW_card h35 hn5 hcnt hpairs hvol hHLW hCfin_sub rfl hc23 hr1 hh24 hmeet
    · have hc21 : 21 ≤ Cfin.card := by rw [hCfin_card]; omega
      have hr2 : Rset.card = 2 := by rw [hRset_card, hR]
      exact refute_R2 rfl hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin hcone h35 hn5 hcnt hpairs
        hHLW hCfin_sub rfl hc21 hr2 hmeet
    · have hc19 : 19 ≤ Cfin.card := by rw [hCfin_card]; omega
      have hr3 : Rset.card = 3 := by rw [hRset_card, hR]
      exact refute_R3 hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin hn5
        hHLW hCfin_sub rfl hc19 hr3 hmeet
    · have hc17 : 17 ≤ Cfin.card := by rw [hCfin_card]; omega
      have hr4 : Rset.card = 4 := by rw [hRset_card, hR]
      exact refute_R4 hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin hn5
        hHLW hCfin_sub rfl hc17 hr4 hmeet
    · have hc15 : 15 ≤ Cfin.card := by rw [hCfin_card]; omega
      have hr5 : Rset.card = 5 := by rw [hRset_card, hR]
      exact refute_R5 hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin hn5
        hHLW hCfin_sub rfl hc15 hr5 hmeet
    · have hk13 : 13 ≤ Fintype.card Cstar.supp := by change 13 ≤ k; omega
      have hr6 : Rset.card = 6 := by rw [hRset_card, hR]
      have hsub6 : H.card - Fintype.card Cstar.supp = 6 := by change R = 6; exact hR
      have hEord6 : 2 * (k : ℝ) * ((k : ℝ) - 6) <
          (∑ A : Cstar.supp, ∑ B : Cstar.supp,
            if (E19Wave5.disjGraph H).Adj A.1 B.1 then (1 : ℝ) else 0) * 6 := by
        have hR_real : (R : ℝ) = 6 := by exact_mod_cast hR
        have hp_real : (p : ℝ) = 6 := by
          have : p = 6 := by omega
          exact_mod_cast this
        change (((2 : ℝ) - 1) / (2 : ℝ) * (R : ℝ) - ((2 : ℝ) - 1)) * (k : ℝ) * ((k : ℝ) - (p : ℝ)) < _ at hEord_gt
        rw [hR_real, hp_real] at hEord_gt
        nlinarith only [hEord_gt]
      exact refute_R6 Cstar hLW_sub hLW_subW hW_card hLW_size hLW_le5 hLW_lin h30 hle5 hn5 hcnt hpairs
        hHLW rfl rfl hCfin_card hk13 hr6 hsub6 hEord6 hmeet
  obtain ⟨L_m, R_m, hLm, hRm, hLi, hRi, hLRne, hdisj⟩ :=
    E19Wave5.tutte_matching_or_violator LW hLW_le24 hno_viol
  obtain ⟨cW, hcW_prop, hcW_le2⟩ :=
    E19Wave5.coloring_of_disjoint_matching_card_le_two LW hLW_le24 L_m R_m hLm hRm hLi hRi hLRne hdisj
  exact E19ConeLow.extendCone L hsize hlin hcov hle5 v₀ hcone ⟨cW, hcW_prop, hcW_le2⟩

end E19H4H1H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  E19H4H1H2.solve_H2
