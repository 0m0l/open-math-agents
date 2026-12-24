import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, `m = 5` Coloring for `|T| = 7 ∧ 6 ≤ |P|`)
-/


namespace E19H1Infra

open Finset E19BatchAEngine
open scoped Classical

/-- Star structure for `H1` (`Δ_3 = 6`, `v0` in 6 triples covering all 13 vertices). -/
structure H1Star (L : Finset (Finset (Fin 13))) where
  v0 : Fin 13
  starTri : Fin 6 → (Finset (Fin 13))
  colOf : Fin 13 → Fin 6
  hstar_mem : ∀ c : Fin 6, starTri c ∈ L.filter fun b => 3 ≤ b.card
  hstar_v0 : ∀ c : Fin 6, v0 ∈ starTri c
  hstar_inj : Function.Injective starTri
  hstar_all : ∀ b ∈ L.filter fun b => 3 ≤ b.card, v0 ∈ b → ∃ c : Fin 6, starTri c = b
  hcol_mem : ∀ v : Fin 13, v ≠ v0 → v ∈ starTri (colOf v)
  hcol_unique : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c

lemma build_H1Star (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6) :
    Nonempty (H1Star L) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let starTri : Fin 6 → (Finset (Fin 13)) := fun c => (eqv c).1
  have hpw : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = univ.erase v0 := by
    refine eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩) ?_
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have h2 : ∑ b ∈ Star, (b.erase v0).card = 12 := by
      calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => by
              have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
              have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
        _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
    omega
  have hcov_v : ∀ v : Fin 13, v ≠ v0 → ∃ c : Fin 6, v ∈ starTri c := by
    intro v hne
    have hvmem : v ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ v⟩
    obtain ⟨b, hbStar, hvb⟩ := mem_biUnion.mp hvmem
    exact ⟨eqv.symm ⟨b, hbStar⟩, by dsimp only [starTri]; rw [Equiv.apply_symm_apply]; exact (mem_erase.mp hvb).2⟩
  let colOf : Fin 13 → Fin 6 := fun v => if h : v ≠ v0 then (hcov_v v h).choose else 0
  have huniq : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c := by
    intro v hne c hvc
    have h1 : v ∈ starTri (colOf v) := by dsimp only [colOf]; rw [dif_pos hne]; exact (hcov_v v hne).choose_spec
    by_contra hcne
    have hbne : starTri (colOf v) ≠ starTri c := fun h => hcne (eqv.injective (Subtype.ext h))
    have hdisj := hpw (eqv (colOf v)).2 (eqv c).2 hbne
    exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hne, h1⟩) (mem_erase.mpr ⟨hne, hvc⟩)
  exact ⟨⟨v0, starTri, colOf,
    fun c => (mem_filter.mp (eqv c).2).1,
    fun c => (mem_filter.mp (eqv c).2).2,
    fun a b h => eqv.injective (Subtype.ext h),
    fun b hb hv0b => ⟨eqv.symm ⟨b, mem_filter.mpr ⟨hb, hv0b⟩⟩, by dsimp only [starTri]; rw [Equiv.apply_symm_apply]⟩,
    fun v hne => by dsimp only [colOf]; rw [dif_pos hne]; exact (hcov_v v hne).choose_spec,
    huniq⟩⟩

def H1Star.hit {L : Finset (Finset (Fin 13))} (H : H1Star L) (t : (Finset (Fin 13))) : Finset (Fin 6) :=
  t.image H.colOf

def H1Star.avail {L : Finset (Finset (Fin 13))} (H : H1Star L) (t : (Finset (Fin 13))) : Finset (Fin 6) :=
  Finset.univ \ H.hit t

lemma H1Star.hit_card_eq_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (t : (Finset (Fin 13))) (ht : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.hit t).card = 3 := by
  have htL3 : t ∈ L.filter fun b => 3 ≤ b.card := (mem_filter.mp ht).1
  have htL : t ∈ L := (mem_filter.mp htL3).1
  have ht3 : t.card = 3 := by have := (mem_filter.mp htL3).2; have := hb3 t htL; omega
  have hv0not : H.v0 ∉ t := (mem_filter.mp ht).2
  rw [H1Star.hit, card_image_of_injOn]
  · exact ht3
  · intro x hx y hy hxy
    by_contra hne
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hx)
    have hyne : y ≠ H.v0 := fun h => hv0not (h ▸ hy)
    have hxS := H.hcol_mem x hxne
    have hyS : y ∈ H.starTri (H.colOf x) := hxy ▸ H.hcol_mem y hyne
    have hne_st : t ≠ H.starTri (H.colOf x) := fun h => hv0not (h ▸ H.hstar_v0 _)
    have hsub : ({x, y} : (Finset (Fin 13))) ⊆ t ∩ H.starTri (H.colOf x) :=
      insert_subset (mem_inter.mpr ⟨hx, hxS⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, hyS⟩))
    have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
    rw [card_pair hne] at hle; omega

lemma H1Star.avail_card_eq_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (t : (Finset (Fin 13))) (ht : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.avail t).card = 3 := by
  rw [H1Star.avail, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    H.hit_card_eq_three hlin hb3 t ht]

lemma H1Star.disjoint_starTri_iff {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0not : H.v0 ∉ t) (c : Fin 6) :
    Disjoint t (H.starTri c) ↔ c ∈ H.avail t := by
  simp only [H1Star.avail, H1Star.hit, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and]
  constructor
  · intro hdisj x hxt hcx
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hxt)
    exact disjoint_left.mp hdisj hxt (hcx ▸ H.hcol_mem x hxne)
  · intro hnot
    refine disjoint_left.mpr fun x hxt hxs => ?_
    have hxne : x ≠ H.v0 := fun h => hv0not (h ▸ hxt)
    exact hnot x hxt (H.hcol_unique x hxne c hxs)

/-- Linearity bound: at most 4 triples in `T` can hit two distinct star pairs `c₁ ≠ c₂`! -/
lemma H1Star.card_hit_two_le_four {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (c₁ c₂ : Fin 6) (hne : c₁ ≠ c₂) :
    (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
      fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t).card ≤ 4 := by
  let T := (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b
  let F := T.filter fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t
  let P1 := (H.starTri c₁).erase H.v0
  let P2 := (H.starTri c₂).erase H.v0
  have hP1 : P1.card = 2 := by
    have h1 := (mem_filter.mp (H.hstar_mem c₁)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c₁)).1
    rw [card_erase_of_mem (H.hstar_v0 c₁)]; omega
  have hP2 : P2.card = 2 := by
    have h1 := (mem_filter.mp (H.hstar_mem c₂)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c₂)).1
    rw [card_erase_of_mem (H.hstar_v0 c₂)]; omega
  have hpair : ∀ t ∈ F, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hv0not : H.v0 ∉ t := (mem_filter.mp htT).2
    obtain ⟨x1, hx1t, hx1c⟩ := mem_image.mp (mem_filter.mp ht).2.1
    obtain ⟨x2, hx2t, hx2c⟩ := mem_image.mp (mem_filter.mp ht).2.2
    have hx1ne : x1 ≠ H.v0 := fun h => hv0not (h ▸ hx1t)
    have hx2ne : x2 ≠ H.v0 := fun h => hv0not (h ▸ hx2t)
    exact ⟨(x1, x2), mem_product.mpr ⟨mem_erase.mpr ⟨hx1ne, hx1c ▸ H.hcol_mem x1 hx1ne⟩,
      mem_erase.mpr ⟨hx2ne, hx2c ▸ H.hcol_mem x2 hx2ne⟩⟩, hx1t, hx2t⟩
  have hle : F.card ≤ (P1 ×ˢ P2).card := by
    refine card_le_card_of_injOn (fun t => if h : t ∈ F then (hpair t h).choose else (H.v0, H.v0))
      (fun t ht => by
        have ht' : t ∈ F := mem_coe.mp ht
        dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpair t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ F := mem_coe.mp h1
        have h2' : t2 ∈ F := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra htne
        let p := (hpair t1 h1').choose
        have hp1 : p ∈ P1 ×ˢ P2 := (hpair t1 h1').choose_spec.1
        have hp_in1 : p.1 ∈ t1 ∧ p.2 ∈ t1 := (hpair t1 h1').choose_spec.2
        have hp_in2 : p.1 ∈ t2 ∧ p.2 ∈ t2 := by
          have h := (hpair t2 h2').choose_spec.2
          rwa [← heq] at h
        have hp_ne : p.1 ≠ p.2 := by
          intro hpeq
          have h1c := H.hcol_unique p.1 (mem_erase.mp (mem_product.mp hp1).1).1 c₁ (mem_erase.mp (mem_product.mp hp1).1).2
          have h2c := H.hcol_unique p.2 (mem_erase.mp (mem_product.mp hp1).2).1 c₂ (mem_erase.mp (mem_product.mp hp1).2).2
          exact hne (h1c.symm.trans (hpeq ▸ h2c))
        have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hp_in1.1, hp_in2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp_in1.2, hp_in2.2⟩))
        have hlin12 := hlin t1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1
          t2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2').1).1).1 htne
        have hc := (card_le_card hsub).trans hlin12
        rw [card_pair hp_ne] at hc; omega)
  rw [card_product, hP1, hP2] at hle
  exact hle

/-- 10-line Hall-6 Theorem for `H1`: ANY 6-subset `T6 ⊆ T` with no Pasch and no color hit by all 6
has a bijection `f : ↑T6 ≃ Fin 6` with `f t ∈ H.avail t`! -/
lemma H1Star.hall6_of_not_C2_not_C3 {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (T6 : Finset (Finset (Fin 13)))
    (hT6_sub : T6 ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT6_card : T6.card = 6)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T6, c ∈ H.avail t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T6.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ f : ↑T6 ≃ Fin 6, ∀ t : ↑T6, f t ∈ H.avail t.1 := by
  have hhall : ∀ A : Finset ↑T6, A.card ≤ (A.biUnion fun t => H.avail t.1).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hU_ge3 : 3 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := subset_biUnion_of_mem (fun t : ↑T6 => H.avail t.1) ht0A
      rw [← H.avail_card_eq_three hlin hb3 t0.1 (hT6_sub t0.2)]
      exact card_le_card hsub
    have hA_le6 : A.card ≤ 6 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hT6_card])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
    rcases hU_cases with hU3 | hU4 | hU5
    · -- |U| = 3, |A| >= 4: every t in A has avail t = U => hit t = univ \ U => Pasch (C3)!
      have hsub : A.image Subtype.val ⊆ T6.filter fun t => H.hit t = Finset.univ \ U := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav_eq : H.avail t'.1 = U := eq_of_subset_of_card_le
          (subset_biUnion_of_mem (fun x : ↑T6 => H.avail x.1) ht'A)
          (by rw [hU3, H.avail_card_eq_three hlin hb3 t'.1 (hT6_sub t'.2)])
        rw [← hav_eq, H1Star.avail, Finset.sdiff_sdiff_eq_self (subset_univ _)]
      have hc := (card_le_card hsub).trans (hnoC3 (Finset.univ \ U))
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 4, |A| >= 5: |univ \ U| = 2 => 5 triples hit 2 star pairs => contradiction!
      have hcomp2 : (Finset.univ \ U).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]
      obtain ⟨c₁, c₂, hcne, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := by
          intro c hc
          have hcnotU := (mem_sdiff.mp hc).2
          have hcnotav : c ∉ H.avail t'.1 := fun h => hcnotU (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [H1Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav
          exact hcnotav
        refine mem_filter.mpr ⟨hT6_sub t'.2,
          hnotU c₁ (hcomp_eq ▸ mem_insert_self c₁ {c₂}),
          hnotU c₂ (hcomp_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin hb3 c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 5, |A| = 6 => A = univ => single color c0 outside U is missed by ALL of T6 => C2!
      have hA6 : A.card = 6 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe, hT6_card, hA6])
      have hcomp1 : (Finset.univ \ U).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT6, hc0av⟩ := hnoC2 c0
      have hc0U : c0 ∈ U := mem_biUnion.mpr ⟨⟨t, htT6⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U := (mem_sdiff.mp (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun t : ↑T6 => H.avail t.1)).mp hhall
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, hT6_card, Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective f hbij, hfav⟩


/-- Build an `H1Star L` with a prescribed star bijection `starTri : Fin 6 → (Finset (Fin 13))` at `v0`. -/
lemma build_H1Star_from_star (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6)
    (star : Fin 6 → (Finset (Fin 13)))
    (hstar_inj : Function.Injective star)
    (hstar_mem : ∀ c : Fin 6, star c ∈ L.filter fun b => 3 ≤ b.card ∧ v0 ∈ b) :
    ∃ H : H1Star L, H.v0 = v0 ∧ H.starTri = star := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  have hstar_in : ∀ c : Fin 6, star c ∈ Star := fun c => by
    have hm := mem_filter.mp (hstar_mem c)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm.1, hm.2.1⟩, hm.2.2⟩
  have hstar_surj : Finset.univ.image star = Star := eq_of_subset_of_card_le
    (fun b hb => by obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact hstar_in c)
    (by rw [card_image_of_injective _ hstar_inj, card_univ, Fintype.card_fin, hStar6])
  have hpw : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = Finset.univ.erase v0 := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
    · rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
      have hsum : ∑ b ∈ Star, (b.erase v0).card = 12 := by
        calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => by
                have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
                have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
                rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
          _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
      omega
  have hcov_v : ∀ x : Fin 13, x ≠ v0 → ∃ c : Fin 6, x ∈ star c := fun x hxne => by
    have hxbi : x ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq ▸ mem_erase.mpr ⟨hxne, mem_univ x⟩
    obtain ⟨b, hbStar, hxb⟩ := mem_biUnion.mp hxbi
    obtain ⟨c, _, rfl⟩ := mem_image.mp (hstar_surj.symm ▸ hbStar)
    exact ⟨c, (mem_erase.mp hxb).2⟩
  let colOf : Fin 13 → Fin 6 := fun x => if h : x ≠ v0 then (hcov_v x h).choose else 0
  refine ⟨⟨v0, star, colOf,
    fun c => (mem_filter.mp (hstar_in c)).1,
    fun c => (mem_filter.mp (hstar_in c)).2,
    hstar_inj,
    fun b hb hv0b => by
      have hbStar : b ∈ Star := mem_filter.mpr ⟨hb, hv0b⟩
      obtain ⟨c, _, rfl⟩ := mem_image.mp (hstar_surj.symm ▸ hbStar)
      exact ⟨c, rfl⟩,
    fun x hxne => by dsimp only [colOf]; rw [dif_pos hxne]; exact (hcov_v x hxne).choose_spec,
    fun x hxne c hxc => by
      have hc1 : x ∈ star (colOf x) := by dsimp only [colOf]; rw [dif_pos hxne]; exact (hcov_v x hxne).choose_spec
      by_contra hne
      have hdisj := hpw (hstar_in (colOf x)) (hstar_in c) (fun h => hne (hstar_inj h))
      exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hxne, hc1⟩) (mem_erase.mpr ⟨hxne, hxc⟩)⟩,
    rfl, rfl⟩

/-- Bridge: for any `t ∈ T` (so `H.v0 ∉ t`), `H.hit t` corresponds bijectively via `H.starTri`
to `Star.filter (fun s => (t ∩ s).Nonempty)`. -/
lemma H1Star.star_hit_eq_image {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0t : H.v0 ∉ t) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).filter (fun s => (t ∩ s).Nonempty) =
      (H.hit t).image H.starTri := by
  ext s
  constructor
  · intro hs
    have hs1 := (mem_filter.mp hs).1
    obtain ⟨x, hx⟩ := (mem_filter.mp hs).2
    obtain ⟨c, rfl⟩ := H.hstar_all s (mem_filter.mp hs1).1 (mem_filter.mp hs1).2
    have hxt := (mem_inter.mp hx).1; have hxs := (mem_inter.mp hx).2
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact mem_image.mpr ⟨c, (H.hcol_unique x hxne c hxs) ▸ mem_image_of_mem H.colOf hxt, rfl⟩
  · intro hs
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩, ?_⟩
    obtain ⟨x, hxt, hxc⟩ := mem_image.mp hc
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact ⟨x, mem_inter.mpr ⟨hxt, hxc ▸ H.hcol_mem x hxne⟩⟩

lemma H1Star.hit_mem_iff_nonempty {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (t : (Finset (Fin 13))) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.hit t ↔ (t ∩ H.starTri c).Nonempty := by
  have h1 := H.disjoint_starTri_iff t hv0t c
  rw [H1Star.avail, mem_sdiff] at h1
  simp only [mem_univ, true_and] at h1
  rw [← not_disjoint_iff_nonempty_inter]
  tauto

end E19H1Infra

namespace E19H1Closers1

open Finset E19BatchAEngine E19H1Infra
open scoped Classical

lemma _root_.E19H1Infra.H1Star.hv0_star_prop {L : Finset (Finset (Fin 13))} (H : H1Star L) :
    ∃ b ∈ L, 3 ≤ b.card ∧ H.v0 ∈ b ∧ ∀ x : Fin 13, x ≠ H.v0 →
      ∃ s ∈ L, 3 ≤ s.card ∧ H.v0 ∈ s ∧ x ∈ s :=
  ⟨H.starTri 0, (mem_filter.mp (H.hstar_mem 0)).1, (mem_filter.mp (H.hstar_mem 0)).2, H.hstar_v0 0,
    fun x hx => ⟨H.starTri (H.colOf x), (mem_filter.mp (H.hstar_mem _)).1,
      (mem_filter.mp (H.hstar_mem _)).2, H.hstar_v0 _, H.hcol_mem x hx⟩⟩

lemma _root_.E19H1Infra.H1Star.d3_v0_eq_six {L : Finset (Finset (Fin 13))} (H : H1Star L) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card = 6 := by
  have heq : ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b) = Finset.univ.image H.starTri := by
    ext b; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hb, hv0⟩; exact H.hstar_all b (mem_filter.mpr hb) hv0
    · rintro ⟨c, rfl⟩; exact ⟨mem_filter.mp (H.hstar_mem c), H.hstar_v0 c⟩
  rw [heq, card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin]

lemma _root_.E19H1Infra.H1Star.d3_ge_one {L : Finset (Finset (Fin 13))} (H : H1Star L) (v : Fin 13) :
    1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  by_cases hv : v = H.v0
  · subst hv; rw [H.d3_v0_eq_six]; omega
  · exact card_pos.mpr ⟨H.starTri (H.colOf v), mem_filter.mpr ⟨H.hstar_mem _, H.hcol_mem v hv⟩⟩

lemma _root_.E19H1Infra.H1Star.card_inter_erase_v0_le_three {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c1 c2 : Fin 6) (hne : c1 ≠ c2)
    (t1 t2 : (Finset (Fin 13)))
    (ht1 : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (ht2 : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (htne : t1 ≠ t2) :
    (((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0).card ≤ 3 := by
  have ht1L : t1 ∈ L := (mem_filter.mp (mem_filter.mp ht1).1).1
  have ht2L : t2 ∈ L := (mem_filter.mp (mem_filter.mp ht2).1).1
  have hs1L : H.starTri c1 ∈ L := (mem_filter.mp (H.hstar_mem c1)).1
  have hs2L : H.starTri c2 ∈ L := (mem_filter.mp (H.hstar_mem c2)).1
  have hsub : ((H.starTri c1 ∪ t1) ∩ (H.starTri c2 ∪ t2)).erase H.v0 ⊆
      (H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) ∪ (t1 ∩ t2) := by
    intro x hx
    have hxne : x ≠ H.v0 := (mem_erase.mp hx).1
    obtain ⟨h1, h2⟩ := mem_inter.mp (mem_erase.mp hx).2
    rcases mem_union.mp h1 with h1s | h1t <;> rcases mem_union.mp h2 with h2s | h2t
    · exfalso
      exact hne ((H.hcol_unique x hxne c1 h1s).symm.trans (H.hcol_unique x hxne c2 h2s))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨h1s, h2t⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨h1t, h2s⟩))))
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨h1t, h2t⟩))
  have h12 : (H.starTri c1 ∩ t2).card ≤ 1 :=
    hlin _ hs1L t2 ht2L (fun h => (mem_filter.mp ht2).2 (h ▸ H.hstar_v0 c1))
  have h21 : (t1 ∩ H.starTri c2).card ≤ 1 :=
    hlin t1 ht1L _ hs2L (fun h => (mem_filter.mp ht1).2 (h.symm ▸ H.hstar_v0 c2))
  have htt : (t1 ∩ t2).card ≤ 1 := hlin t1 ht1L t2 ht2L htne
  calc _ ≤ ((H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) ∪ (t1 ∩ t2)).card := card_le_card hsub
    _ ≤ ((H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2)).card + (t1 ∩ t2).card := card_union_le _ _
    _ ≤ (H.starTri c1 ∩ t2).card + (t1 ∩ H.starTri c2).card + (t1 ∩ t2).card := by
        have := card_union_le (H.starTri c1 ∩ t2) (t1 ∩ H.starTri c2); omega
    _ ≤ 3 := by omega


end E19H1Closers1


/-
# H1 Case C2 Colorings and Closer (`h1_c2_color.lean`)

Surjective 5-colorings for `C2 ∧ ¬ C3` (`|T| = 6` and `|T| = 7`),
exact degree algebra, and top-level `close_of_H1_C2`.
-/

namespace E19H1C2Six

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical


/- ### Basic C2 star-pair partition and counting lemmas -/

lemma c2_star_pair {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (c0 : Fin 6) :
    ∃ a b : Fin 13, a ≠ b ∧ a ≠ H.v0 ∧ b ≠ H.v0 ∧ (H.starTri c0).erase H.v0 = {a, b} := by
  have h2 : ((H.starTri c0).erase H.v0).card = 2 := by
    have h1 := H.hstar_mem c0
    have hge := (mem_filter.mp h1).2
    have hle := hb3 _ (mem_filter.mp h1).1
    rw [card_erase_of_mem (H.hstar_v0 c0)]; omega
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp h2
  have ha : a ∈ (H.starTri c0).erase H.v0 := heq ▸ mem_insert_self a {b}
  have hb : b ∈ (H.starTri c0).erase H.v0 := heq ▸ mem_insert_of_mem (mem_singleton_self b)
  exact ⟨a, b, hab, (mem_erase.mp ha).1, (mem_erase.mp hb).1, heq⟩

lemma c2_hit_mem_pair {L : Finset (Finset (Fin 13))} (H : H1Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c0 : Fin 6) (a b : Fin 13) (hab : a ≠ b) (heq : (H.starTri c0).erase H.v0 = {a, b})
    (t : (Finset (Fin 13))) (htL : t ∈ L) (hv0 : H.v0 ∉ t) (hc0 : c0 ∈ H.hit t) :
    (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := by
  obtain ⟨x, hxt, hxc⟩ := mem_image.mp hc0
  have hxne : x ≠ H.v0 := fun h => hv0 (h ▸ hxt)
  have hxmem : x ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩
  rw [heq, mem_insert, mem_singleton] at hxmem
  have hnotboth : ¬ (a ∈ t ∧ b ∈ t) := fun ⟨hat, hbt⟩ => by
    have haS : a ∈ H.starTri c0 := (mem_erase.mp (heq ▸ mem_insert_self a {b})).2
    have hbS : b ∈ H.starTri c0 := (mem_erase.mp (heq ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have hsub : ({a, b} : (Finset (Fin 13))) ⊆ t ∩ H.starTri c0 :=
      insert_subset (mem_inter.mpr ⟨hat, haS⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbt, hbS⟩))
    have hne : t ≠ H.starTri c0 := fun h => hv0 (h ▸ H.hstar_v0 c0)
    have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem c0)).1 hne)
    rw [card_pair hab] at hle; omega
  rcases hxmem with rfl | rfl
  · exact Or.inl ⟨hxt, fun hb => hnotboth ⟨hxt, hb⟩⟩
  · exact Or.inr ⟨hxt, fun ha => hnotboth ⟨ha, hxt⟩⟩

lemma c2_side_disj_erase {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ L) (ht2 : t2 ∈ L)
    (hne : t1 ≠ t2) (hv1 : v ∈ t1) (hv2 : v ∈ t2) :
    Disjoint (t1.erase v) (t2.erase v) := by
  refine disjoint_left.mpr fun x hx1 hx2 => ?_
  have hsub : ({v, x} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
    insert_subset (mem_inter.mpr ⟨hv1, hv2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
  have hle := (card_le_card hsub).trans (hlin t1 ht1 t2 ht2 hne)
  rw [card_pair (mem_erase.mp hx1).1.symm] at hle; omega

lemma c2_side_hit_deg_le2 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (c : Fin 6) (hc_ne : c ≠ c0) :
    ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card ≤ 2 := by
  let S := (T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t
  let P := (H.starTri c).erase H.v0
  have hP2 : P.card = 2 := by
    have h1 := H.hstar_mem c; have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1
    rw [card_erase_of_mem (H.hstar_v0 c)]; omega
  have hpick : ∀ t ∈ S, ∃ x ∈ P, x ∈ t.erase a := by
    intro t ht
    have htT := (mem_filter.mp (mem_filter.mp ht).1).1
    have hv0 : H.v0 ∉ t := (mem_filter.mp (hT_sub htT)).2
    obtain ⟨x, hxt, hxc⟩ := mem_image.mp (mem_filter.mp ht).2
    have hxne : x ≠ H.v0 := fun h => hv0 (h ▸ hxt)
    have hxP : x ∈ P := mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩
    have hxne_a : x ≠ a := fun h => by
      have ha_c0 : H.colOf a = c0 := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
      exact hc_ne (hxc.symm.trans (h ▸ ha_c0))
    exact ⟨x, hxP, mem_erase.mpr ⟨hxne_a, hxt⟩⟩
  have hle : S.card ≤ P.card := card_le_card_of_injOn
    (fun t => if h : t ∈ S then (hpick t h).choose else H.v0)
    (fun t ht => by
      have ht' : t ∈ S := mem_coe.mp ht
      dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpick t ht').choose_spec.1)
    (fun t1 h1 t2 h2 heq => by
      have h1' : t1 ∈ S := mem_coe.mp h1; have h2' : t2 ∈ S := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h1').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h2').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
      exact disjoint_left.mp hdisj (hpick t1 h1').choose_spec.2 (heq ▸ (hpick t2 h2').choose_spec.2))
  change S.card ≤ 2; omega

lemma c2_side_sum_hit_deg {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0) :
    ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card =
      2 * (T.filter fun t => a ∈ t).card := by
  let Ta := T.filter fun t => a ∈ t
  calc ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, (Ta.filter fun t => c ∈ H.hit t).card
      = ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, ∑ t ∈ Ta, if c ∈ H.hit t then 1 else 0 :=
          sum_congr rfl fun _ _ => card_filter _ _
    _ = ∑ t ∈ Ta, ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0, if c ∈ H.hit t then 1 else 0 := sum_comm
    _ = ∑ t ∈ Ta, ((H.hit t).erase c0).card := sum_congr rfl fun t ht => by
          rw [← card_filter]
          congr 1; ext c; simp only [mem_filter, mem_erase, mem_univ, and_true]
    _ = ∑ _t ∈ Ta, 2 := sum_congr rfl fun t ht => by
          have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
            rw [← hL3]; exact hT_sub (mem_filter.mp ht).1
          have h3 := H.hit_card_eq_three hlin hb3 t ht'
          have hc0_hit : c0 ∈ H.hit t := mem_image.mpr ⟨a, (mem_filter.mp ht).2,
            H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2⟩
          rw [card_erase_of_mem hc0_hit, h3]
    _ = 2 * Ta.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma c2_side_card_le5 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0) :
    (T.filter fun t => a ∈ t).card ≤ 5 := by
  have hsum := c2_side_sum_hit_deg hL3 hlin hb3 H T hT_sub c0 a ha_mem
  have hle : ∑ c ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card ≤ 10 := by
    calc _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin 6)).erase c0, 2 :=
            sum_le_sum fun c hc => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c (mem_erase.mp hc).1
      _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  omega

lemma c2_side_exact_deg2_of_five {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (h5 : (T.filter fun t => a ∈ t).card = 5)
    (c : Fin 6) (hc_ne : c ≠ c0) :
    ((T.filter fun t => a ∈ t).filter fun t => c ∈ H.hit t).card = 2 := by
  have hsum := c2_side_sum_hit_deg hL3 hlin hb3 H T hT_sub c0 a ha_mem
  rw [h5] at hsum
  have hle_all : ∀ c' ∈ (Finset.univ : Finset (Fin 6)).erase c0,
      ((T.filter fun t => a ∈ t).filter fun t => c' ∈ H.hit t).card ≤ 2 :=
    fun c' hc' => c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c' (mem_erase.mp hc').1
  have hc_mem : c ∈ (Finset.univ : Finset (Fin 6)).erase c0 := mem_erase.mpr ⟨hc_ne, mem_univ c⟩
  rw [← add_sum_erase _ _ hc_mem] at hsum
  have hrest : ∑ c' ∈ ((Finset.univ : Finset (Fin 6)).erase c0).erase c,
      ((T.filter fun t => a ∈ t).filter fun t => c' ∈ H.hit t).card ≤ 8 := by
    calc _ ≤ ∑ _c' ∈ ((Finset.univ : Finset (Fin 6)).erase c0).erase c, 2 :=
            sum_le_sum fun c' hc' => hle_all c' (mem_of_mem_erase hc')
      _ = 8 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hc_mem, card_erase_of_mem (mem_univ c0),
              card_univ, Fintype.card_fin]
  have hc_le := hle_all c hc_mem
  omega

lemma c2_cross_inter_le2 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (a b : Fin 13) (hnotboth : ∀ ta ∈ T, a ∈ ta → b ∉ ta)
    (tb : (Finset (Fin 13))) (htbT : tb ∈ T) (hbtb : b ∈ tb) (hatb : a ∉ tb) :
    ((T.filter fun ta => a ∈ ta).filter fun ta => (ta ∩ tb).Nonempty).card ≤ 2 := by
  let S := (T.filter fun ta => a ∈ ta).filter fun ta => (ta ∩ tb).Nonempty
  have htb3 : tb.card = 3 := by
    have h := hT_sub htbT; rw [hL3, mem_filter, mem_filter] at h
    have := hb3 tb h.1.1; omega
  have hcard_er : (tb.erase b).card = 2 := by rw [card_erase_of_mem hbtb, htb3]
  have hpick : ∀ ta ∈ S, ∃ x ∈ tb.erase b, x ∈ ta.erase a := by
    intro ta hta
    obtain ⟨x, hx⟩ := (mem_filter.mp hta).2
    have hxta := (mem_inter.mp hx).1; have hxtb := (mem_inter.mp hx).2
    have hxne_a : x ≠ a := fun h => hatb (h ▸ hxtb)
    have htaT := (mem_filter.mp (mem_filter.mp hta).1).1
    have ha_ta := (mem_filter.mp (mem_filter.mp hta).1).2
    have hxne_b : x ≠ b := fun h => hnotboth ta htaT ha_ta (h ▸ hxta)
    exact ⟨x, mem_erase.mpr ⟨hxne_b, hxtb⟩, mem_erase.mpr ⟨hxne_a, hxta⟩⟩
  have hle : S.card ≤ (tb.erase b).card := card_le_card_of_injOn
    (fun ta => if h : ta ∈ S then (hpick ta h).choose else a)
    (fun ta hta => by
      have hta' : ta ∈ S := mem_coe.mp hta
      dsimp only; rw [dif_pos hta']; exact mem_coe.mpr (hpick ta hta').choose_spec.1)
    (fun t1 h1 t2 h2 heq => by
      have h1' : t1 ∈ S := mem_coe.mp h1; have h2' : t2 ∈ S := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have ht1L : t1 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h1').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have ht2L : t2 ∈ L := by
        have h := hT_sub (mem_filter.mp (mem_filter.mp h2').1).1
        rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
      have hdisj := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne
        (mem_filter.mp (mem_filter.mp h1').1).2 (mem_filter.mp (mem_filter.mp h2').1).2
      exact disjoint_left.mp hdisj (hpick t1 h1').choose_spec.2 (heq ▸ (hpick t2 h2').choose_spec.2))
  change S.card ≤ 2; omega

lemma c2_pair_avail_nonempty {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T)
    (hc1 : c0 ∈ H.hit t1) (hc2 : c0 ∈ H.hit t2) :
    (H.avail t1 ∩ H.avail t2).Nonempty := by
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht1
  have ht2' : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht2
  have h1 := H.hit_card_eq_three hlin hb3 t1 ht1'
  have h2 := H.hit_card_eq_three hlin hb3 t2 ht2'
  have hi : 1 ≤ (H.hit t1 ∩ H.hit t2).card := card_pos.mpr ⟨c0, mem_inter.mpr ⟨hc1, hc2⟩⟩
  have hu : (H.hit t1 ∪ H.hit t2).card ≤ 5 := by have := card_union_add_card_inter (H.hit t1) (H.hit t2); omega
  have heq : H.avail t1 ∩ H.avail t2 = Finset.univ \ (H.hit t1 ∪ H.hit t2) := by
    ext c; simp only [H1Star.avail, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]; tauto
  rw [heq]
  exact card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)

/-- In a side `Ta` (all through `a`), if `t1, t2 ∈ Ta` are distinct with `H.hit t1 = H.hit t2 = {c0, u, v}`,
then any `tb ∈ Tb` with `H.hit tb ≠ {c0, u, v}` intersects AT MOST ONE of `t1, t2`! -/
lemma c2_clone2_inter_le1 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b)
    (c0 : Fin 6) (a b : Fin 13) (ha_mem : a ∈ (H.starTri c0).erase H.v0)
    (hb_mem : b ∈ (H.starTri c0).erase H.v0) (_hab : a ≠ b)
    (hnotboth : ∀ ta ∈ T, a ∈ ta → b ∉ ta)
    (t1 t2 tb : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (htb : tb ∈ T)
    (ha1 : a ∈ t1) (ha2 : a ∈ t2) (hbtb : b ∈ tb) (hatb : a ∉ tb)
    (hne12 : t1 ≠ t2) (hhit12 : H.hit t1 = H.hit t2) (hhit_ne : H.hit tb ≠ H.hit t1) :
    Disjoint t1 tb ∨ Disjoint t2 tb := by
  by_contra h
  push Not at h
  obtain ⟨x1, hx1⟩ := not_disjoint_iff.mp h.1
  obtain ⟨x2, hx2⟩ := not_disjoint_iff.mp h.2
  have hx1t1 := hx1.1; have hx1tb := hx1.2
  have hx2t2 := hx2.1; have hx2tb := hx2.2
  have hx1_nea : x1 ≠ a := fun h => hatb (h ▸ hx1tb)
  have hx2_nea : x2 ≠ a := fun h => hatb (h ▸ hx2tb)
  have hx1_neb : x1 ≠ b := fun h => hnotboth t1 ht1 ha1 (h ▸ hx1t1)
  have hx2_neb : x2 ≠ b := fun h => hnotboth t2 ht2 ha2 (h ▸ hx2t2)
  have ht1L : t1 ∈ L := by have h := hT_sub ht1; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
  have ht2L : t2 ∈ L := by have h := hT_sub ht2; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
  have hdisj12 := c2_side_disj_erase hlin a t1 t2 ht1L ht2L hne12 ha1 ha2
  have hx12_ne : x1 ≠ x2 := fun heq =>
    disjoint_left.mp hdisj12 (mem_erase.mpr ⟨hx1_nea, hx1t1⟩) (heq ▸ mem_erase.mpr ⟨hx2_nea, hx2t2⟩)
  have htb3 : tb.card = 3 := by
    have h' := hT_sub htb; rw [hL3, mem_filter, mem_filter] at h'; have := hb3 tb h'.1.1; omega
  have htb_eq : tb = {b, x1, x2} := (eq_of_subset_of_card_le
    (insert_subset hbtb (insert_subset hx1tb (singleton_subset_iff.mpr hx2tb)))
    (by rw [card_insert_of_notMem (by simp [hx1_neb.symm, hx2_neb.symm]), card_pair hx12_ne, htb3])).symm
  have hsub : H.hit tb ⊆ H.hit t1 := by
    intro c hc
    obtain ⟨z, hztb, rfl⟩ := mem_image.mp hc
    rw [htb_eq, mem_insert, mem_insert, mem_singleton] at hztb
    rcases hztb with hzb | hzx1 | hzx2
    · rw [hzb]
      have hcb : H.colOf b = c0 := H.hcol_unique b (mem_erase.mp hb_mem).1 c0 (mem_erase.mp hb_mem).2
      have hca : H.colOf a = c0 := H.hcol_unique a (mem_erase.mp ha_mem).1 c0 (mem_erase.mp ha_mem).2
      rw [hcb, ← hca]; exact mem_image_of_mem H.colOf ha1
    · rw [hzx1]; exact mem_image_of_mem H.colOf hx1t1
    · rw [hzx2, hhit12]; exact mem_image_of_mem H.colOf hx2t2
  have htb' : tb ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htb
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht1
  have heq_hit : H.hit tb = H.hit t1 := eq_of_subset_of_card_le hsub
    (by rw [H.hit_card_eq_three hlin hb3 t1 ht1', H.hit_card_eq_three hlin hb3 tb htb'])
  exact hhit_ne heq_hit

/- ### Part 1: Surjective 5-coloring for `C2 ∧ ¬ C3, |T| = 6` -/

/-- For `C2 ∧ ¬ C3, |T| = 6`, find 1 disjoint pair `(p1a, p1b)` + `cp ∈ H.avail p1a ∩ H.avail p1b`
and a bijection `f : (T \ {p1a, p1b}) ≃ (Fin 6 \ {c0, cp})` with `f t ∈ H.avail t`! -/
lemma exists_surj5_coloring_C2_six {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b) (hT6 : T.card = 6)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ (p1 p2 : (Finset (Fin 13))) (cp : Fin 6)
      (f : ↑((T.erase p1).erase p2) ≃ ↑(((Finset.univ : Finset (Fin 6)).erase c0).erase cp)),
      p1 ∈ T ∧ p2 ∈ T ∧ p1 ≠ p2 ∧ Disjoint p1 p2 ∧ cp ≠ c0 ∧
      cp ∈ H.avail p1 ∧ cp ∈ H.avail p2 ∧ ∀ t, (f t).1 ∈ H.avail t.1 := by
  obtain ⟨a, b, hab, hav0, hbv0, hst_eq⟩ := c2_star_pair H hb3 c0
  have ha_mem : a ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_self a {b}
  have hb_mem : b ∈ (H.starTri c0).erase H.v0 := hst_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  let Ta := T.filter fun t => a ∈ t
  let Tb := T.filter fun t => b ∈ t
  have hpart : ∀ t ∈ T, (a ∈ t ∧ b ∉ t) ∨ (b ∈ t ∧ a ∉ t) := fun t ht => by
    have htL : t ∈ L := by have h := hT_sub ht; rw [hL3, mem_filter, mem_filter] at h; exact h.1.1
    have hv0 : H.v0 ∉ t := (mem_filter.mp (hT_sub ht)).2
    exact c2_hit_mem_pair H hlin c0 a b hab hst_eq t htL hv0 (hC2 t ht)
  have hdisj_ab : Disjoint Ta Tb := disjoint_left.mpr fun t h1 h2 => by
    rcases hpart t (mem_filter.mp h1).1 with ⟨_, hnb⟩ | ⟨_, hna⟩
    · exact hnb (mem_filter.mp h2).2
    · exact hna (mem_filter.mp h1).2
  have hun_ab : Ta ∪ Tb = T := by
    ext t; simp only [Ta, Tb, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ht; rcases hpart t ht with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Or.inl ⟨ht, ha⟩
      · exact Or.inr ⟨ht, hb⟩
  have hcard_ab : Ta.card + Tb.card = 6 := by rw [← card_union_of_disjoint hdisj_ab, hun_ab, hT6]
  have hTa_le5 : Ta.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_sub c0 a ha_mem
  have hTb_le5 : Tb.card ≤ 5 := c2_side_card_le5 hL3 hlin hb3 H T hT_sub c0 b hb_mem
  have hnotboth_a : ∀ t ∈ T, a ∈ t → b ∉ t := fun t ht ha => (hpart t ht).elim And.right (fun h => absurd ha h.2)
  have hnotboth_b : ∀ t ∈ T, b ∈ t → a ∉ t := fun t ht hb => (hpart t ht).elim (fun h => absurd hb h.2) And.right
  -- Step 1: Find a disjoint pair (p1, p2) in Ta × Tb that intersects EVERY 3-clone K3 ⊆ T!
  have hex_pair : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧
      ∀ S3 : Finset (Fin 6), (((T.erase p1).erase p2).filter fun t => H.hit t = S3).card ≤ 2 := by
    -- Helper: given ANY 3-clone K3 = T.filter (H.hit · = S3), |K3 ∩ Ta| <= 2 and |K3 ∩ Tb| <= 2!
    have hK3_split : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card = 3 →
        ((T.filter fun t => H.hit t = S3) ∩ Ta).card ≤ 2 ∧
        ((T.filter fun t => H.hit t = S3) ∩ Tb).card ≤ 2 := by
      intro S3 h3
      obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (T.filter fun t => H.hit t = S3).card)
      have ht0T := (mem_filter.mp ht0).1; have hS3 := (mem_filter.mp ht0).2
      have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht0T
      have hS3_card : S3.card = 3 := hS3 ▸ H.hit_card_eq_three hlin hb3 t0 ht0'
      obtain ⟨c1, hc1S, hc1ne⟩ : ∃ c1 ∈ S3, c1 ≠ c0 := by
        obtain ⟨c1, hc1⟩ := card_pos.mp (by rw [card_erase_of_mem (hS3 ▸ hC2 t0 ht0T), hS3_card]; omega : 0 < (S3.erase c0).card)
        exact ⟨c1, (mem_erase.mp hc1).2, (mem_erase.mp hc1).1⟩
      refine ⟨(card_le_card fun t ht => mem_filter.mpr ⟨(mem_inter.mp ht).2,
          (mem_filter.mp (mem_inter.mp ht).1).2.symm ▸ hc1S⟩).trans
          (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 a ha_mem c1 hc1ne),
        (card_le_card fun t ht => mem_filter.mpr ⟨(mem_inter.mp ht).2,
          (mem_filter.mp (mem_inter.mp ht).1).2.symm ▸ hc1S⟩).trans
          (c2_side_hit_deg_le2 hL3 hlin hb3 H T hT_sub c0 b hb_mem c1 hc1ne)⟩
    by_cases hhas1 : ∃ S1 : Finset (Fin 6), (T.filter fun t => H.hit t = S1).card = 3
    · obtain ⟨S1, hS1⟩ := hhas1
      let K1 := T.filter fun t => H.hit t = S1
      by_cases hhas2 : ∃ S2 : Finset (Fin 6), S2 ≠ S1 ∧ (T.filter fun t => H.hit t = S2).card = 3
      · obtain ⟨S2, hS2ne, hS2⟩ := hhas2
        let K2 := T.filter fun t => H.hit t = S2
        have hdisj12 : Disjoint K1 K2 := disjoint_left.mpr fun t h1 h2 =>
          hS2ne ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
        have hT_eq : K1 ∪ K2 = T := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
          (by rw [card_union_of_disjoint hdisj12, hS1, hS2, hT6])
        have h1s := hK3_split S1 hS1; have h2s := hK3_split S2 hS2
        change (K1 ∩ Ta).card ≤ 2 ∧ (K1 ∩ Tb).card ≤ 2 at h1s
        change (K2 ∩ Ta).card ≤ 2 ∧ (K2 ∩ Tb).card ≤ 2 at h2s
        have hK1_sum : (K1 ∩ Ta).card + (K1 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS1]
        have hK2_sum : (K2 ∩ Ta).card + (K2 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS2]
        -- Either (K1 ∩ Ta).card = 2 (pick tb ∈ K2 ∩ Tb, disjoint from one of K1 ∩ Ta!)
        -- or (K1 ∩ Tb).card = 2 (pick ta ∈ K2 ∩ Ta, disjoint from one of K1 ∩ Tb!)
        have hpair12 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧ (p1 ∈ K1 ∧ p2 ∈ K2 ∨ p1 ∈ K2 ∧ p2 ∈ K1) := by
          by_cases h1a : (K1 ∩ Ta).card = 2
          · obtain ⟨t1, t2, hne, h12⟩ := card_eq_two.mp h1a
            have ht1 : t1 ∈ K1 ∩ Ta := h12 ▸ mem_insert_self t1 {t2}
            have ht2 : t2 ∈ K1 ∩ Ta := h12 ▸ mem_insert_of_mem (mem_singleton_self t2)
            obtain ⟨tb, htb⟩ := card_pos.mp (by omega : 0 < (K2 ∩ Tb).card)
            have htbT := (mem_filter.mp (mem_inter.mp htb).2).1
            have hbtb := (mem_filter.mp (mem_inter.mp htb).2).2
            rcases c2_clone2_inter_le1 hL3 hlin hb3 H T hT_sub c0 a b ha_mem hb_mem hab hnotboth_a
                t1 t2 tb (mem_filter.mp (mem_inter.mp ht1).1).1 (mem_filter.mp (mem_inter.mp ht2).1).1 htbT
                (mem_filter.mp (mem_inter.mp ht1).2).2 (mem_filter.mp (mem_inter.mp ht2).2).2 hbtb
                (hnotboth_b tb htbT hbtb) hne
                ((mem_filter.mp (mem_inter.mp ht1).1).2.trans (mem_filter.mp (mem_inter.mp ht2).1).2.symm)
                (by rw [(mem_filter.mp (mem_inter.mp htb).1).2, (mem_filter.mp (mem_inter.mp ht1).1).2]; exact hS2ne)
              with hd1 | hd2
            · exact ⟨t1, (mem_inter.mp ht1).2, tb, (mem_inter.mp htb).2, hd1, Or.inl ⟨(mem_inter.mp ht1).1, (mem_inter.mp htb).1⟩⟩
            · exact ⟨t2, (mem_inter.mp ht2).2, tb, (mem_inter.mp htb).2, hd2, Or.inl ⟨(mem_inter.mp ht2).1, (mem_inter.mp htb).1⟩⟩
          · have h1b : (K1 ∩ Tb).card = 2 := by omega
            obtain ⟨t1, t2, hne, h12⟩ := card_eq_two.mp h1b
            have ht1 : t1 ∈ K1 ∩ Tb := h12 ▸ mem_insert_self t1 {t2}
            have ht2 : t2 ∈ K1 ∩ Tb := h12 ▸ mem_insert_of_mem (mem_singleton_self t2)
            obtain ⟨ta, hta⟩ := card_pos.mp (by omega : 0 < (K2 ∩ Ta).card)
            have htaT := (mem_filter.mp (mem_inter.mp hta).2).1
            have hata := (mem_filter.mp (mem_inter.mp hta).2).2
            rcases c2_clone2_inter_le1 hL3 hlin hb3 H T hT_sub c0 b a hb_mem ha_mem hab.symm hnotboth_b
                t1 t2 ta (mem_filter.mp (mem_inter.mp ht1).1).1 (mem_filter.mp (mem_inter.mp ht2).1).1 htaT
                (mem_filter.mp (mem_inter.mp ht1).2).2 (mem_filter.mp (mem_inter.mp ht2).2).2 hata
                (hnotboth_a ta htaT hata) hne
                ((mem_filter.mp (mem_inter.mp ht1).1).2.trans (mem_filter.mp (mem_inter.mp ht2).1).2.symm)
                (by rw [(mem_filter.mp (mem_inter.mp hta).1).2, (mem_filter.mp (mem_inter.mp ht1).1).2]; exact hS2ne)
              with hd1 | hd2
            · exact ⟨ta, (mem_inter.mp hta).2, t1, (mem_inter.mp ht1).2, hd1.symm, Or.inr ⟨(mem_inter.mp hta).1, (mem_inter.mp ht1).1⟩⟩
            · exact ⟨ta, (mem_inter.mp hta).2, t2, (mem_inter.mp ht2).2, hd2.symm, Or.inr ⟨(mem_inter.mp hta).1, (mem_inter.mp ht2).1⟩⟩
        obtain ⟨p1, hp1a, p2, hp2b, hdisj, hhit12⟩ := hpair12
        refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
        by_cases h1 : S3 = S1
        · subst h1
          rcases hhit12 with ⟨hp1K1, _⟩ | ⟨_, hp2K1⟩
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K1, hS1])
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p2 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K1, hS1])
        · by_cases h2 : S3 = S2
          · subst h2
            rcases hhit12 with ⟨_, hp2K2⟩ | ⟨hp1K2, _⟩
            · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K2.erase p2 := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K2, hS2])
            · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K2.erase p1 := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K2, hS2])
          · have hem : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) = ∅ := by
              ext t; simp only [mem_filter, notMem_empty, iff_false, not_and]
              intro ht heq
              have htT : t ∈ T := (mem_erase.mp (mem_erase.mp ht).2).2
              rw [← hT_eq, mem_union] at htT
              rcases htT with hm1 | hm2
              · exact h1 (heq.symm.trans (mem_filter.mp hm1).2)
              · exact h2 (heq.symm.trans (mem_filter.mp hm2).2)
            rw [hem, card_empty]; omega
      · -- Exactly ONE 3-clone K1! Pick p1 ∈ Ta, p2 ∈ Tb disjoint with p1 ∈ K1 ∨ p2 ∈ K1!
        push Not at hhas2
        have h1s := hK3_split S1 hS1
        change (K1 ∩ Ta).card ≤ 2 ∧ (K1 ∩ Tb).card ≤ 2 at h1s
        have hK1_sum : (K1 ∩ Ta).card + (K1 ∩ Tb).card = 3 := by
          rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_right inter_subset_right),
            ← inter_union_distrib_left, hun_ab, inter_eq_left.mpr (filter_subset _ _), hS1]
        have hex1 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 ∧ (p1 ∈ K1 ∨ p2 ∈ K1) := by
          by_cases hTa3 : 3 ≤ Ta.card
          · obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < (K1 ∩ Tb).card)
            have hp2T := (mem_filter.mp (mem_inter.mp hp2).2).1
            have hbp2 := (mem_filter.mp (mem_inter.mp hp2).2).2
            have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub a b hnotboth_a p2 hp2T hbp2 (hnotboth_b p2 hp2T hbp2)
            change (Ta.filter fun ta => (ta ∩ p2).Nonempty).card ≤ 2 at hinter
            have hpos : 0 < (Ta.filter fun ta => Disjoint ta p2).card := by
              have hsp : (Ta \ (Ta.filter fun ta => (ta ∩ p2).Nonempty)).card =
                  Ta.card - (Ta.filter fun ta => (ta ∩ p2).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
              have heq : Ta \ (Ta.filter fun ta => (ta ∩ p2).Nonempty) = Ta.filter fun ta => Disjoint ta p2 := by
                ext ta; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
              rw [heq] at hsp
              omega
            obtain ⟨p1, hp1⟩ := card_pos.mp hpos
            exact ⟨p1, (mem_filter.mp hp1).1, p2, (mem_inter.mp hp2).2, (mem_filter.mp hp1).2, Or.inr (mem_inter.mp hp2).1⟩
          · have hTb3 : 3 ≤ Tb.card := by omega
            obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < (K1 ∩ Ta).card)
            have hp1T := (mem_filter.mp (mem_inter.mp hp1).2).1
            have hap1 := (mem_filter.mp (mem_inter.mp hp1).2).2
            have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub b a hnotboth_b p1 hp1T hap1 (hnotboth_a p1 hp1T hap1)
            change (Tb.filter fun tb => (tb ∩ p1).Nonempty).card ≤ 2 at hinter
            have hpos : 0 < (Tb.filter fun tb => Disjoint tb p1).card := by
              have hsp : (Tb \ (Tb.filter fun tb => (tb ∩ p1).Nonempty)).card =
                  Tb.card - (Tb.filter fun tb => (tb ∩ p1).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
              have heq : Tb \ (Tb.filter fun tb => (tb ∩ p1).Nonempty) = Tb.filter fun tb => Disjoint tb p1 := by
                ext tb; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
              rw [heq] at hsp
              omega
            obtain ⟨p2, hp2⟩ := card_pos.mp hpos
            exact ⟨p1, (mem_inter.mp hp1).2, p2, (mem_filter.mp hp2).1, (mem_filter.mp hp2).2.symm, Or.inl (mem_inter.mp hp1).1⟩
        obtain ⟨p1, hp1a, p2, hp2b, hdisj, hhitK1⟩ := hex1
        refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
        by_cases h1 : S3 = S1
        · subst h1
          rcases hhitK1 with hp1K1 | hp2K1
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp1K1, hS1])
          · have hsub : (((T.erase p1).erase p2).filter fun t => H.hit t = S3) ⊆ K1.erase p2 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp2K1, hS1])
        · have hne3 := hhas2 S3 h1
          have hle3 := hnoC3 S3
          exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (by omega)
    · -- Zero 3-clones! Any disjoint pair works!
      push Not at hhas1
      have hex0 : ∃ p1 ∈ Ta, ∃ p2 ∈ Tb, Disjoint p1 p2 := by
        by_cases hTa3 : 3 ≤ Ta.card
        · obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < Tb.card)
          have hp2T := (mem_filter.mp hp2).1; have hbp2 := (mem_filter.mp hp2).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub a b hnotboth_a p2 hp2T hbp2 (hnotboth_b p2 hp2T hbp2)
          have hpos : 0 < (Ta.filter fun ta => Disjoint ta p2).card := by
            have hsp := card_filter_add_card_filter_not (s := Ta) (p := fun ta => (ta ∩ p2).Nonempty)
            have heq : (Ta.filter fun ta => ¬ (ta ∩ p2).Nonempty) = Ta.filter fun ta => Disjoint ta p2 := by
              ext ta; simp only [mem_filter, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
            rw [heq] at hsp; have hcard_eq : (Ta.filter fun ta => (ta ∩ p2).Nonempty).card ≤ 2 := by convert hinter
            omega
          obtain ⟨p1, hp1⟩ := card_pos.mp hpos
          exact ⟨p1, (mem_filter.mp hp1).1, p2, hp2, (mem_filter.mp hp1).2⟩
        · have hTb3 : 3 ≤ Tb.card := by omega
          obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < Ta.card)
          have hp1T := (mem_filter.mp hp1).1; have hap1 := (mem_filter.mp hp1).2
          have hinter := c2_cross_inter_le2 hL3 hlin hb3 H T hT_sub b a hnotboth_b p1 hp1T hap1 (hnotboth_a p1 hp1T hap1)
          have hpos : 0 < (Tb.filter fun tb => Disjoint tb p1).card := by
            have hsp := card_filter_add_card_filter_not (s := Tb) (p := fun tb => (tb ∩ p1).Nonempty)
            have heq : (Tb.filter fun tb => ¬ (tb ∩ p1).Nonempty) = Tb.filter fun tb => Disjoint tb p1 := by
              ext tb; simp only [mem_filter, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
            rw [heq] at hsp; have hcard_eq : (Tb.filter fun tb => (tb ∩ p1).Nonempty).card ≤ 2 := by convert hinter
            omega
          obtain ⟨p2, hp2⟩ := card_pos.mp hpos
          exact ⟨p1, hp1, p2, (mem_filter.mp hp2).1, (mem_filter.mp hp2).2.symm⟩
      obtain ⟨p1, hp1a, p2, hp2b, hdisj⟩ := hex0
      refine ⟨p1, hp1a, p2, hp2b, hdisj, fun S3 => ?_⟩
      have hne3 := hhas1 S3; have hle3 := hnoC3 S3
      exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (by omega)
  -- Step 2: Hall-5 on Option ↑((T.erase p1).erase p2) into R5 = univ.erase c0!
  obtain ⟨p1, hp1a, p2, hp2b, hdisj, hnoK3_rem⟩ := hex_pair
  have hp1T : p1 ∈ T := (mem_filter.mp hp1a).1
  have hp2T : p2 ∈ T := (mem_filter.mp hp2b).1
  have hp12_ne : p1 ≠ p2 := fun h => disjoint_left.mp hdisj_ab hp1a (h ▸ hp2b)
  let Rem := (T.erase p1).erase p2
  have hRem4 : Rem.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp12_ne.symm, hp2T⟩), card_erase_of_mem hp1T, hT6]
  let R5 : Finset (Fin 6) := Finset.univ.erase c0
  have hR5_card : R5.card = 5 := by rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  let listOf : Option ↑Rem → Finset ↑R5 := fun o =>
    match o with
    | none => R5.attach.filter fun c => c.1 ∈ H.avail p1 ∩ H.avail p2
    | some t => R5.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset (Option ↑Rem), A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R5 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hA_le5 : A.card ≤ 5 := (card_le_card (subset_univ A)).trans
      (by rw [card_univ, Fintype.card_option, Fintype.card_coe, hRem4])
    have hav_sub_R5 : ∀ t ∈ T, H.avail t ⊆ R5 := fun t ht c hc =>
      mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hc).2 (heq ▸ hC2 t ht), mem_univ c⟩
    have hav_in_U : ∀ t : ↑Rem, some t ∈ A → H.avail t.1 ⊆ U := fun t ht c hc => by
      have hcR5 := hav_sub_R5 t.1 (mem_erase.mp (mem_erase.mp t.2).2).2 hc
      exact mem_image.mpr ⟨⟨c, hcR5⟩, mem_biUnion.mpr ⟨some t, ht, mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩, rfl⟩
    by_cases hA1 : A.card = 1
    · obtain ⟨o, ho⟩ := card_eq_one.mp hA1
      cases o with
      | none =>
        obtain ⟨c, hc⟩ := c2_pair_avail_nonempty hL3 hlin hb3 H T hT_sub c0 p1 p2 hp1T hp2T (hC2 p1 hp1T) (hC2 p2 hp2T)
        have hcR5 := hav_sub_R5 p1 hp1T (mem_inter.mp hc).1
        have hpos : 0 < (A.biUnion listOf).card := card_pos.mpr
          ⟨⟨c, hcR5⟩, mem_biUnion.mpr ⟨none, ho ▸ mem_singleton_self _, mem_filter.mpr ⟨mem_attach _ _, hc⟩⟩⟩
        omega
      | some t =>
        have htT := (mem_erase.mp (mem_erase.mp t.2).2).2
        have ht' : t.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htT
        have hle := card_le_card (hav_in_U t (ho ▸ mem_singleton_self _))
        rw [H.avail_card_eq_three hlin hb3 t.1 ht'] at hle; omega
    · -- A.card >= 2 => A contains at least one `some t`, so U.card >= 3!
      have hex_some : ∃ t : ↑Rem, some t ∈ A := by
        by_contra hno; push Not at hno
        have hsub : A ⊆ {none} := fun o ho => by
          cases o with
          | none => exact mem_singleton_self none
          | some t => exact absurd ho (hno t)
        have := card_le_card hsub; rw [card_singleton] at this; omega
      obtain ⟨t0, ht0A⟩ := hex_some
      have ht0T := (mem_erase.mp (mem_erase.mp t0.2).2).2
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub ht0T
      have hU_ge3 : 3 ≤ U.card := by
        have := card_le_card (hav_in_U t0 ht0A)
        rw [H.avail_card_eq_three hlin hb3 t0.1 ht0'] at this; exact this
      by_contra hlt
      have hU_lt : U.card < A.card := by omega
      have hU_cases : U.card = 3 ∨ U.card = 4 := by omega
      rcases hU_cases with hU3 | hU4
      · -- |U| = 3, |A| >= 4 => at least 3 `some t` in A, all with avail = U => hit = univ \ U => contradicts hnoK3_rem!
        let As := Rem.attach.filter fun t => some t ∈ A
        have hAs_ge3 : 3 ≤ As.card := by
          have hsub : A ⊆ insert none (As.image some) := fun o ho => by
            cases o with
            | none => exact mem_insert_self _ _
            | some t => exact mem_insert_of_mem (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_attach _ _, ho⟩, rfl⟩)
          have := (card_le_card hsub).trans (card_insert_le _ _)
          rw [card_image_of_injective _ (Option.some_injective _)] at this; omega
        have hsub : As.image Subtype.val ⊆ Rem.filter fun t => H.hit t = Finset.univ \ U := by
          intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
          have htT := (mem_erase.mp (mem_erase.mp t'.2).2).2
          have ht' : t'.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3]; exact hT_sub htT
          have heq_av : H.avail t'.1 = U := eq_of_subset_of_card_le (hav_in_U t' (mem_filter.mp ht'A).2)
            (by rw [hU3, H.avail_card_eq_three hlin hb3 t'.1 ht'])
          exact mem_filter.mpr ⟨t'.2, by rw [← heq_av, H1Star.avail, Finset.sdiff_sdiff_eq_self (subset_univ _)]⟩
        have hc := (card_le_card hsub).trans (hnoK3_rem (Finset.univ \ U))
        rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
      · -- |U| = 4, |A| = 5 => A = univ, single c1 ∈ R5 \ U hits all 4 of Rem and >= 1 of {p1, p2} => 5 <= 4!
        have hA5 : A.card = 5 := by omega
        have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
          (by rw [card_univ, Fintype.card_option, Fintype.card_coe, hRem4, hA5])
        have hdiff1 : (R5 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub, hR5_card, hU4]
        obtain ⟨c1, hc1_eq⟩ := card_eq_one.mp hdiff1
        have hc1_mem : c1 ∈ R5 \ U := hc1_eq ▸ mem_singleton_self c1
        have hc1_ne : c1 ≠ c0 := (mem_erase.mp (mem_sdiff.mp hc1_mem).1).1
        have hc1_notU : c1 ∉ U := (mem_sdiff.mp hc1_mem).2
        have hRem_hit : ∀ t ∈ Rem, c1 ∈ H.hit t := fun t ht => by
          by_contra hnot
          have hc1av : c1 ∈ H.avail t := mem_sdiff.mpr ⟨mem_univ c1, hnot⟩
          exact hc1_notU (hav_in_U ⟨t, ht⟩ (hAuniv ▸ mem_univ _) hc1av)
        have hp_hit : c1 ∈ H.hit p1 ∨ c1 ∈ H.hit p2 := by
          by_contra hnot; push Not at hnot
          have hc1_inter : c1 ∈ H.avail p1 ∩ H.avail p2 :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ c1, hnot.1⟩, mem_sdiff.mpr ⟨mem_univ c1, hnot.2⟩⟩
          have hc1R5 := (mem_sdiff.mp hc1_mem).1
          exact hc1_notU (mem_image.mpr ⟨⟨c1, hc1R5⟩,
            mem_biUnion.mpr ⟨none, hAuniv ▸ mem_univ _, mem_filter.mpr ⟨mem_attach _ _, hc1_inter⟩⟩, rfl⟩)
        let p_hit := if c1 ∈ H.hit p1 then p1 else p2
        have hp_hit_mem : p_hit ∈ T ∧ p_hit ∉ Rem ∧ c1 ∈ H.hit p_hit := by
          by_cases h : c1 ∈ H.hit p1
          · simp only [p_hit, if_pos h]; exact ⟨hp1T, fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl, h⟩
          · simp only [p_hit, if_neg h]; exact ⟨hp2T, fun hm => (mem_erase.mp hm).1 rfl, hp_hit.resolve_left h⟩
        have hsub : insert p_hit Rem ⊆
            ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c0 ∈ H.hit t ∧ c1 ∈ H.hit t := by
          intro t ht
          rcases mem_insert.mp ht with rfl | htR
          · exact mem_filter.mpr ⟨by rw [← hL3]; exact hT_sub hp_hit_mem.1, hC2 p_hit hp_hit_mem.1, hp_hit_mem.2.2⟩
          · have htT := (mem_erase.mp (mem_erase.mp htR).2).2
            exact mem_filter.mpr ⟨by rw [← hL3]; exact hT_sub htT, hC2 t htT, hRem_hit t htR⟩
        have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin hb3 c0 c1 hc1_ne.symm)
        rw [card_insert_of_notMem hp_hit_mem.2.1, hRem4] at hc; omega
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  let cp : Fin 6 := (g none).1
  have hcp_ne : cp ≠ c0 := (mem_erase.mp (g none).2).1
  have hcp_av : cp ∈ H.avail p1 ∧ cp ∈ H.avail p2 := mem_inter.mp (mem_filter.mp (hgmem none)).2
  let ffun : ↑Rem → ↑(R5.erase cp) := fun t =>
    ⟨(g (some t)).1, mem_erase.mpr ⟨fun heq => by have h := hginj (Subtype.ext heq); simp at h, (g (some t)).2⟩⟩
  have hfinj : Function.Injective ffun := fun t1 t2 heq => by
    have hval := congrArg Subtype.val heq
    exact Option.some.inj (hginj (Subtype.ext hval))
  have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem4, card_erase_of_mem (g none).2, hR5_card]⟩
  exact ⟨p1, p2, cp, Equiv.ofBijective ffun hfbij, hp1T, hp2T, hp12_ne, hdisj, hcp_ne,
    hcp_av.1, hcp_av.2, fun t => (mem_filter.mp (hgmem (some t))).2⟩


end E19H1C2Six


/-
# H1 Balanced k=6 Colorings and Closer (`h1_bal6_color.lean`)

Constructive balanced 6-coloring for `¬ C2 ∧ ¬ C3` (`|T| = 6` via `H.hall6_of_not_C2_not_C3`,
and `|T| = 7 ∧ 6 ≤ |P|` via `exists_surj5_coloring_C2_six` when `max_hit_deg = 6` or
`exists_bal5_coloring_T7` when `max_hit_deg ≤ 5`), and top-level `close_of_H1_bal6`.
-/

namespace E19H1Bal6Pairs

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1C2Six
open scoped Classical


/- ### Part 1: Hall-5 bridge for `(t1, t2, cp)` -/

lemma bal5_hall5_of_pair {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (ht12 : t1 ≠ t2)
    (cp : Fin 6)
    (hno5 : ∀ c ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∃ t ∈ (T.erase t1).erase t2, c ∈ H.avail t)
    (hno4 : ∀ c1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ c2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
      c1 ≠ c2 → (((T.erase t1).erase t2).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3)
    (hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
      (((T.erase t1).erase t2).filter fun t => H.hit t = S3).card ≤ 2) :
    ∃ f : ↑((T.erase t1).erase t2) ≃ ↑((Finset.univ : Finset (Fin 6)).erase cp),
      ∀ t, (f t).1 ∈ H.avail t.1 := by
  let Rem := (T.erase t1).erase t2
  let R5 : Finset (Fin 6) := Finset.univ.erase cp
  have hRem5 : Rem.card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2⟩), card_erase_of_mem ht1, hT7]
  have hR5 : R5.card = 5 := by rw [card_erase_of_mem (mem_univ cp), card_univ, Fintype.card_fin]
  let listOf : ↑Rem → Finset ↑R5 := fun t => R5.attach.filter fun c => c.1 ∈ H.avail t.1
  have hhall : ∀ A : Finset ↑Rem, A.card ≤ (A.biUnion listOf).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := (A.biUnion listOf).image Subtype.val
    have hU_card : U.card = (A.biUnion listOf).card := card_image_of_injective _ Subtype.val_injective
    have hU_sub : U ⊆ R5 := fun c hc => by obtain ⟨c', _, rfl⟩ := mem_image.mp hc; exact c'.2
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : (H.avail t0.1).erase cp ⊆ U := fun c hc =>
        mem_image.mpr ⟨⟨c, mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_univ c⟩⟩,
          mem_biUnion.mpr ⟨t0, ht0A, mem_filter.mpr ⟨mem_attach _ _, (mem_erase.mp hc).2⟩⟩, rfl⟩
      have ht0T := (mem_erase.mp (mem_erase.mp t0.2).2).2
      have ht0' : t0.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht0T
      have h3 := H.avail_card_eq_three hlin hb3 t0.1 ht0'
      have hge2 : 2 ≤ ((H.avail t0.1).erase cp).card := by
        by_cases hm : cp ∈ H.avail t0.1
        · rw [card_erase_of_mem hm, h3]
        · rw [erase_eq_of_notMem hm, h3]; omega
      exact hge2.trans (card_le_card hsub)
    by_contra hlt
    have hAle5 : A.card ≤ 5 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hRem5])
    have hcases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
    have hnotU_hit : ∀ t : ↑Rem, t ∈ A → ∀ c ∈ R5 \ U, c ∈ H.hit t.1 := fun t htA c hc => by
      by_contra hnot
      exact (mem_sdiff.mp hc).2 (mem_image.mpr ⟨⟨c, (mem_sdiff.mp hc).1⟩,
        mem_biUnion.mpr ⟨t, htA, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨mem_univ c, hnot⟩⟩⟩, rfl⟩)
    rcases hcases with hU2 | hU3 | hU4
    · -- |U| = 2, |A| >= 3 => |R5 \ U| = 3, every t ∈ A has hit = R5 \ U ⊆ R5 => contradicts hno3!
      have h3 : (R5 \ U).card = 3 := by rw [card_sdiff_of_subset hU_sub, hR5, hU2]
      have hsub : A.image Subtype.val ⊆ Rem.filter fun t => H.hit t = R5 \ U := fun t ht => by
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have htT := (mem_erase.mp (mem_erase.mp t'.2).2).2
        have ht' : t'.1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
        exact mem_filter.mpr ⟨t'.2, (eq_of_subset_of_card_le (fun c hc => hnotU_hit t' ht'A c hc)
          (by rw [H.hit_card_eq_three hlin hb3 t'.1 ht', h3])).symm⟩
      have hc := (card_le_card hsub).trans (hno3 (R5 \ U) sdiff_subset)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 3, |A| >= 4 => |R5 \ U| = 2 = {c1, c2} => contradicts hno4!
      have h2 : (R5 \ U).card = 2 := by rw [card_sdiff_of_subset hU_sub, hR5, hU3]
      obtain ⟨c1, c2, hc12, hdiff_eq⟩ := card_eq_two.mp h2
      have hc1 : c1 ∈ R5 \ U := hdiff_eq ▸ mem_insert_self c1 {c2}
      have hc2 : c2 ∈ R5 \ U := hdiff_eq ▸ mem_insert_of_mem (mem_singleton_self c2)
      have hsub : A.image Subtype.val ⊆ Rem.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        exact mem_filter.mpr ⟨t'.2, hnotU_hit t' ht'A c1 hc1, hnotU_hit t' ht'A c2 hc2⟩
      have hc := (card_le_card hsub).trans (hno4 c1 (mem_sdiff.mp hc1).1 c2 (mem_sdiff.mp hc2).1 hc12)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 4, |A| = 5 => A = univ, single c1 ∈ R5 \ U hits all of Rem => contradicts hno5!
      have hA5 : A.card = 5 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe, hRem5, hA5])
      have h1 : (R5 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub, hR5, hU4]
      obtain ⟨c1, hdiff_eq⟩ := card_eq_one.mp h1
      have hc1 : c1 ∈ R5 \ U := hdiff_eq ▸ mem_singleton_self c1
      obtain ⟨t, htRem, hc1av⟩ := hno5 c1 (mem_sdiff.mp hc1).1
      exact (mem_sdiff.mp hc1av).2 (hnotU_hit ⟨t, htRem⟩ (hAuniv ▸ mem_univ _) c1 hc1)
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective listOf).mp hhall
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem5, hR5]⟩
  exact ⟨Equiv.ofBijective f hfbij, fun t => (mem_filter.mp (hfmem t)).2⟩

/-- Given ANY disjoint pair `(t1, t2)` with `(H.avail t1 ∩ H.avail t2).Nonempty` under `max_hit_deg ≤ 5`,
we can ALWAYS pick `cp ∈ H.avail t1 ∩ H.avail t2` so that no color in `univ.erase cp` hits all 5 of `(T.erase t1).erase t2`! -/
lemma bal5_pick_cp {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hmax5 : ∀ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card ≤ 5)
    (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (ht12 : t1 ≠ t2)
    (hav : (H.avail t1 ∩ H.avail t2).Nonempty) :
    ∃ cp ∈ H.avail t1 ∩ H.avail t2,
      ∀ c ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∃ t ∈ (T.erase t1).erase t2, c ∈ H.avail t := by
  let Rem := (T.erase t1).erase t2
  have hRem5 : Rem.card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2⟩), card_erase_of_mem ht1, hT7]
  by_cases hex : ∃ c0 : Fin 6, ∀ t ∈ Rem, c0 ∈ H.hit t
  · obtain ⟨c0, hc0⟩ := hex
    have hc0_not1 : c0 ∉ H.hit t1 := fun h => by
      have hsub : insert t1 Rem ⊆ T.filter fun t => c0 ∈ H.hit t :=
        insert_subset (mem_filter.mpr ⟨ht1, h⟩) (fun t ht => mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).2, hc0 t ht⟩)
      have hnot : t1 ∉ Rem := fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl
      have := (card_le_card hsub).trans (hmax5 c0); rw [card_insert_of_notMem hnot, hRem5] at this; omega
    have hc0_not2 : c0 ∉ H.hit t2 := fun h => by
      have hsub : insert t2 Rem ⊆ T.filter fun t => c0 ∈ H.hit t :=
        insert_subset (mem_filter.mpr ⟨ht2, h⟩) (fun t ht => mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).2, hc0 t ht⟩)
      have hnot : t2 ∉ Rem := fun hm => (mem_erase.mp hm).1 rfl
      have := (card_le_card hsub).trans (hmax5 c0); rw [card_insert_of_notMem hnot, hRem5] at this; omega
    refine ⟨c0, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ c0, hc0_not1⟩, mem_sdiff.mpr ⟨mem_univ c0, hc0_not2⟩⟩, fun c hc => ?_⟩
    by_contra hno; push Not at hno
    have hsub : Rem ⊆ ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c0 ∈ H.hit t ∧ c ∈ H.hit t :=
      fun t ht => mem_filter.mpr ⟨by rw [← hL3, ← hT_def]; exact (mem_erase.mp (mem_erase.mp ht).2).2,
        hc0 t ht, by have h := hno t ht; simp only [H1Star.avail, mem_sdiff, mem_univ, true_and, not_not] at h; exact h⟩
    have := (card_le_card hsub).trans (H.card_hit_two_le_four hlin hb3 c0 c (mem_erase.mp hc).1.symm)
    omega
  · push Not at hex
    obtain ⟨cp, hcp⟩ := hav
    refine ⟨cp, hcp, fun c _ => ?_⟩
    obtain ⟨t, ht, hnot⟩ := hex c
    exact ⟨t, ht, mem_sdiff.mpr ⟨mem_univ c, hnot⟩⟩

/- ### Part 2: 3-clone (`K3`), `F4`, and `no K3 / no F4` valid-pair lemmas for `|T| = 7` -/

/-- For ANY 3-clone `K3 ⊆ T` (`H.hit t = S3`) and ANY `u ∈ T \ K3` with `H.hit u ≠ univ \ S3`,
there exists `t1 ∈ K3` disjoint from `u` with `(H.avail t1 ∩ H.avail u).Nonempty`! -/
lemma k3_disj_from_noncomp {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hK3 : (T.filter fun t => H.hit t = S3).card = 3)
    (u : (Finset (Fin 13))) (huT : u ∈ T) (hu_neS : H.hit u ≠ S3) (hu_neC : H.hit u ≠ Finset.univ \ S3) :
    ∃ t1 ∈ T.filter fun t => H.hit t = S3, Disjoint t1 u ∧ (H.avail t1 ∩ H.avail u).Nonempty := by
  let K3 := T.filter fun t => H.hit t = S3
  change K3.card = 3 at hK3
  obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < K3.card)
  have ht0T := (mem_filter.mp ht0).1; have ht0S := (mem_filter.mp ht0).2
  have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht0T
  have hS3_card : S3.card = 3 := ht0S ▸ H.hit_card_eq_three hlin hb3 t0 ht0'
  have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
  have hu_hit3 : (H.hit u).card = 3 := H.hit_card_eq_three hlin hb3 u hu'
  have hv0u : H.v0 ∉ u := by rw [hT_def, mem_filter] at huT; exact huT.2
  have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
  -- (H.hit u ∩ S3).card ∈ {1, 2} since H.hit u ≠ S3 and H.hit u ≠ univ \ S3!
  have hinter_12 : (H.hit u ∩ S3).card = 1 ∨ (H.hit u ∩ S3).card = 2 := by
    have hle3 : (H.hit u ∩ S3).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS3_card)
    have hne3 : (H.hit u ∩ S3).card ≠ 3 := fun h => hu_neS (eq_of_subset_of_card_le
      ((eq_of_subset_of_card_le inter_subset_left (by omega : (H.hit u).card ≤ (H.hit u ∩ S3).card)) ▸ inter_subset_right)
      (by omega))
    have hne0 : (H.hit u ∩ S3).card ≠ 0 := fun h => by
      have hdisj : Disjoint (H.hit u) S3 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)
      have hsub : H.hit u ⊆ Finset.univ \ S3 := fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisj hc⟩
      have hcomp3 : (Finset.univ \ S3).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS3_card]
      exact hu_neC (eq_of_subset_of_card_le hsub (by omega))
    omega
  -- Helper: any t1 ∈ K3 has (H.avail t1 ∩ H.avail u).Nonempty since H.hit u ≠ univ \ S3!
  have hav_ok : ∀ t1 ∈ K3, (H.avail t1 ∩ H.avail u).Nonempty := fun t1 ht1 => by
    have hh1 := (mem_filter.mp ht1).2
    have hne_u : (H.hit t1 ∪ H.hit u).card ≤ 5 := by
      have := card_union_add_card_inter (H.hit t1) (H.hit u)
      have hpos : 1 ≤ (H.hit t1 ∩ H.hit u).card := by rw [hh1, inter_comm]; omega
      rw [hh1] at hpos
      rw [hh1, hS3_card, hu_hit3] at this; rw [hh1]; omega
    have heq : H.avail t1 ∩ H.avail u = Finset.univ \ (H.hit t1 ∪ H.hit u) := by
      ext c; simp only [H1Star.avail, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]; tauto
    rw [heq]; exact card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  -- Count how many t ∈ K3 intersect u: <= 2!
  have hinter_le2 : (K3.filter fun t => (t ∩ u).Nonempty).card ≤ 2 := by
    let VS := S3.biUnion fun c => (H.starTri c).erase H.v0
    have hVS_sub : ∀ t ∈ K3, t ⊆ VS := fun t ht x hxt => by
      have htT := (mem_filter.mp ht).1
      have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
      have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
      exact mem_biUnion.mpr ⟨H.colOf x, (mem_filter.mp ht).2 ▸ mem_image_of_mem H.colOf hxt, mem_erase.mpr ⟨hxne, H.hcol_mem x hxne⟩⟩
    have hu_cap_card : (u ∩ VS).card = (H.hit u ∩ S3).card := by
      refine card_bij (fun x _ => H.colOf x)
        (fun x hx => by
          have hxu := (mem_inter.mp hx).1; have hxVS := (mem_inter.mp hx).2
          obtain ⟨c, hcS, hxc⟩ := mem_biUnion.mp hxVS
          have hxne : x ≠ H.v0 := (mem_erase.mp hxc).1
          exact mem_inter.mpr ⟨mem_image_of_mem H.colOf hxu, H.hcol_unique x hxne c (mem_erase.mp hxc).2 ▸ hcS⟩)
        (fun x1 h1 x2 h2 heq => by
          by_contra hne
          have h1u := (mem_inter.mp h1).1; have h2u := (mem_inter.mp h2).1
          have hx1ne : x1 ≠ H.v0 := fun h => hv0u (h ▸ h1u)
          have hx2ne : x2 ≠ H.v0 := fun h => hv0u (h ▸ h2u)
          have hsub : ({x1, x2} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf x1) :=
            insert_subset (mem_inter.mpr ⟨h1u, H.hcol_mem x1 hx1ne⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2u, heq ▸ H.hcol_mem x2 hx2ne⟩))
          have hne_st : u ≠ H.starTri (H.colOf x1) := fun h => hv0u (h ▸ H.hstar_v0 _)
          have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
          rw [card_pair hne] at hle; omega)
        (fun c hc => by
          obtain ⟨x, hxu, hxc⟩ := mem_image.mp (mem_inter.mp hc).1
          have hxne : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
          exact ⟨x, mem_inter.mpr ⟨hxu, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩⟩⟩, hxc⟩)
    rcases hinter_12 with h1 | h2
    · -- |u ∩ VS| = 1 = {v}: v can be in AT MOST 2 triples of K3 (since other 2 colors of S3 have only 4 vertices)!
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp (hu_cap_card.trans h1)
      have hv_mem : v ∈ u ∩ VS := hv_eq ▸ mem_singleton_self v
      obtain ⟨cv, hcvS, hvcv⟩ := mem_biUnion.mp (mem_inter.mp hv_mem).2
      have hvne : v ≠ H.v0 := (mem_erase.mp hvcv).1
      have hsub_v : (K3.filter fun t => (t ∩ u).Nonempty) ⊆ K3.filter fun t => v ∈ t := fun t ht => by
        obtain ⟨x, hx⟩ := (mem_filter.mp ht).2
        have hxVS : x ∈ u ∩ VS := mem_inter.mpr ⟨(mem_inter.mp hx).2, hVS_sub t (mem_filter.mp ht).1 (mem_inter.mp hx).1⟩
        rw [hv_eq, mem_singleton] at hxVS
        exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hxVS ▸ (mem_inter.mp hx).1⟩
      -- Any t ∈ K3 with v ∈ t uses 2 vertices of (S3.erase cv).biUnion (starTri · \ v0) (card 4), pairwise disjoint!
      let Kv := K3.filter fun t => v ∈ t
      have hpw : (Kv : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase v) := fun a ha b hb hne => by
        have haT := (mem_filter.mp (mem_filter.mp ha).1).1; have hbT := (mem_filter.mp (mem_filter.mp hb).1).1
        have haL : a ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at haT; exact haT.1.1
        have hbL : b ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hbT; exact hbT.1.1
        refine disjoint_left.mpr fun x hxa hxb => ?_
        have hsub : ({v, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
        have hle := (card_le_card hsub).trans (hlin a haL b hbL hne)
        rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
      have hbi_sub : Kv.biUnion (fun t => t.erase v) ⊆ (S3.erase cv).biUnion (fun c => (H.starTri c).erase H.v0) := fun x hx => by
        obtain ⟨t, htKv, hxt⟩ := mem_biUnion.mp hx
        have htK := (mem_filter.mp htKv).1; have hvt := (mem_filter.mp htKv).2
        have htT := (mem_filter.mp htK).1
        have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; exact htT.1.1
        have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
        have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ (mem_erase.mp hxt).2)
        have hcx_ne : H.colOf x ≠ cv := fun heq => by
          have hsub : ({v, x} : (Finset (Fin 13))) ⊆ t ∩ H.starTri cv :=
            insert_subset (mem_inter.mpr ⟨hvt, (mem_erase.mp hvcv).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxt).2, heq ▸ H.hcol_mem x hxne⟩))
          have hne_st : t ≠ H.starTri cv := fun h => hv0t (h ▸ H.hstar_v0 cv)
          have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem cv)).1 hne_st)
          rw [card_pair (mem_erase.mp hxt).1.symm] at hle; omega
        exact mem_biUnion.mpr ⟨H.colOf x, mem_erase.mpr ⟨hcx_ne, (mem_filter.mp htK).2 ▸ mem_image_of_mem H.colOf (mem_erase.mp hxt).2⟩,
          mem_erase.mpr ⟨hxne, H.hcol_mem x hxne⟩⟩
      have hbi_le4 : ((S3.erase cv).biUnion (fun c => (H.starTri c).erase H.v0)).card ≤ 4 :=
        card_biUnion_le.trans (by
          calc _ ≤ ∑ _c ∈ S3.erase cv, 2 := sum_le_sum fun c _ => by
                  have h := H.hstar_mem c; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
                  rw [card_erase_of_mem (H.hstar_v0 c)]; omega
            _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcvS, hS3_card])
      have h2Kv : (Kv.biUnion (fun t => t.erase v)).card = 2 * Kv.card := by
        rw [card_biUnion hpw]
        calc ∑ t ∈ Kv, (t.erase v).card = ∑ _t ∈ Kv, 2 := sum_congr rfl fun t ht => by
                have htT := (mem_filter.mp (mem_filter.mp ht).1).1
                have ht3 : t.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; have := hb3 t htT.1.1; omega
                rw [card_erase_of_mem (mem_filter.mp ht).2, ht3]
          _ = 2 * Kv.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hKv_le2 : Kv.card ≤ 2 := by have := (card_le_card hbi_sub).trans hbi_le4; omega
      exact (card_le_card hsub_v).trans hKv_le2
    · -- |u ∩ VS| = 2 = {v1, v2}: each v_i can be in AT MOST ONE triple of K3 (by linearity with u)!
      obtain ⟨v1, v2, hv12, hveq⟩ := card_eq_two.mp (hu_cap_card.trans h2)
      have hv1m : v1 ∈ u ∩ VS := hveq ▸ mem_insert_self v1 {v2}
      have hv2m : v2 ∈ u ∩ VS := hveq ▸ mem_insert_of_mem (mem_singleton_self v2)
      have hv1_le1 : ∀ v w : Fin 13, v ∈ u ∩ VS → w ∈ u ∩ VS → v ≠ w → (K3.filter fun t => v ∈ t).card ≤ 1 := by
        intro v w hvm hwm hvw
        obtain ⟨cv, hcvS, hvcv⟩ := mem_biUnion.mp (mem_inter.mp hvm).2
        obtain ⟨cw, hcwS, hwcw⟩ := mem_biUnion.mp (mem_inter.mp hwm).2
        have hcv_ne_cw : cv ≠ cw := fun heq => by
          have hsub : ({v, w} : (Finset (Fin 13))) ⊆ u ∩ H.starTri cv :=
            insert_subset (mem_inter.mpr ⟨(mem_inter.mp hvm).1, (mem_erase.mp hvcv).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hwm).1, heq ▸ (mem_erase.mp hwcw).2⟩))
          have hne_st : u ≠ H.starTri cv := fun h => hv0u (h ▸ H.hstar_v0 cv)
          have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem cv)).1 hne_st)
          rw [card_pair hvw] at hle; omega
        -- Every t ∈ K3 containing v must hit cw at a vertex w' ≠ w (since {v, w} ⊆ u, linearity!), so w' is the UNIQUE
        -- other vertex of (H.starTri cw).erase H.v0! Hence any two such triples share {v, w'}, contradicting linearity!
        have hcw2 : ((H.starTri cw).erase H.v0).card = 2 := by
          have h := H.hstar_mem cw; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
          rw [card_erase_of_mem (H.hstar_v0 cw)]; omega
        have h1_other : (((H.starTri cw).erase H.v0).erase w).card = 1 := by rw [card_erase_of_mem hwcw, hcw2]
        obtain ⟨w', hw'_eq⟩ := card_eq_one.mp h1_other
        have hw'_in : ∀ t ∈ K3.filter fun t => v ∈ t, w' ∈ t := fun t ht => by
          have htK := (mem_filter.mp ht).1; have hvt := (mem_filter.mp ht).2
          have htT := (mem_filter.mp htK).1
          have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; exact htT.1.1
          have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
          have hcwt : cw ∈ H.hit t := (mem_filter.mp htK).2.symm ▸ hcwS
          obtain ⟨z, hzt, hzc⟩ := mem_image.mp hcwt
          have hzne0 : z ≠ H.v0 := fun h => hv0t (h ▸ hzt)
          have hz_mem : z ∈ (H.starTri cw).erase H.v0 := mem_erase.mpr ⟨hzne0, hzc ▸ H.hcol_mem z hzne0⟩
          have hzne_w : z ≠ w := fun h => by
            have hne_tu : t ≠ u := fun heq => hu_neS (heq ▸ (mem_filter.mp htK).2)
            have hsub : ({v, w} : (Finset (Fin 13))) ⊆ t ∩ u :=
              insert_subset (mem_inter.mpr ⟨hvt, (mem_inter.mp hvm).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hzt, (mem_inter.mp hwm).1⟩))
            have hle := (card_le_card hsub).trans (hlin t htL u huL hne_tu)
            rw [card_pair hvw] at hle; omega
          have hz_eq : z = w' := mem_singleton.mp (hw'_eq ▸ mem_erase.mpr ⟨hzne_w, hz_mem⟩)
          exact hz_eq ▸ hzt
        have hw'_nev : w' ≠ v := fun h => hcv_ne_cw
          ((H.hcol_unique v (mem_erase.mp hvcv).1 cv (mem_erase.mp hvcv).2).symm.trans
            (h ▸ H.hcol_unique w' (mem_erase.mp (mem_erase.mp (hw'_eq ▸ mem_singleton_self w')).2).1 cw
              (mem_erase.mp (mem_erase.mp (hw'_eq ▸ mem_singleton_self w')).2).2))
        exact card_le_one.mpr fun t1 h1 t2 h2 => by
          by_contra hne
          have ht1T := (mem_filter.mp (mem_filter.mp h1).1).1; have ht2T := (mem_filter.mp (mem_filter.mp h2).1).1
          have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1T; exact ht1T.1.1
          have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2T; exact ht2T.1.1
          have hsub : ({v, w'} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw'_in t1 h1, hw'_in t2 h2⟩))
          have hle := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
          rw [card_pair hw'_nev.symm] at hle; omega
      have hsub : (K3.filter fun t => (t ∩ u).Nonempty) ⊆ (K3.filter fun t => v1 ∈ t) ∪ (K3.filter fun t => v2 ∈ t) := fun t ht => by
        obtain ⟨x, hx⟩ := (mem_filter.mp ht).2
        have hxVS : x ∈ u ∩ VS := mem_inter.mpr ⟨(mem_inter.mp hx).2, hVS_sub t (mem_filter.mp ht).1 (mem_inter.mp hx).1⟩
        rw [hveq, mem_insert, mem_singleton] at hxVS
        rcases hxVS with rfl | rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_inter.mp hx).1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_inter.mp hx).1⟩)
      have hle1 := hv1_le1 v1 v2 hv1m hv2m hv12
      have hle2 := hv1_le1 v2 v1 hv2m hv1m hv12.symm
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add hle1 hle2))
  have hpos : 0 < (K3.filter fun t => Disjoint t u).card := by
    have hsp : (K3 \ (K3.filter fun t => (t ∩ u).Nonempty)).card =
        K3.card - (K3.filter fun t => (t ∩ u).Nonempty).card := card_sdiff_of_subset (filter_subset _ _)
    have heq : K3 \ (K3.filter fun t => (t ∩ u).Nonempty) = K3.filter fun t => Disjoint t u := by
      ext t; simp only [mem_sdiff, mem_filter, not_and, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
    rw [heq] at hsp; omega
  obtain ⟨t1, ht1⟩ := card_pos.mp hpos
  exact ⟨t1, (mem_filter.mp ht1).1, (mem_filter.mp ht1).2, hav_ok t1 (mem_filter.mp ht1).1⟩

/-- Under `|T| = 7` and `max_hit_deg ≤ 5`, two distinct 4-sets `F4(c1, c2)` and `F4(c3, c4)` force a 3-clone `K3`! -/
lemma two_F4_implies_K3 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hmax5 : ∀ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card ≤ 5)
    (c1 c2 c3 c4 : Fin 6) (h12 : c1 ≠ c2) (h34 : c3 ≠ c4)
    (hF1 : (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card = 4)
    (hF2 : (T.filter fun t => c3 ∈ H.hit t ∧ c4 ∈ H.hit t).card = 4)
    (hne_set : ({c1, c2} : Finset (Fin 6)) ≠ {c3, c4}) :
    ∃ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≥ 3 := by
  let F1 := T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t
  let F2 := T.filter fun t => c3 ∈ H.hit t ∧ c4 ∈ H.hit t
  change F1.card = 4 at hF1
  change F2.card = 4 at hF2
  have hI_pos : 0 < (F1 ∩ F2).card := by
    have := card_union_add_card_inter F1 F2
    have hle7 : (F1 ∪ F2).card ≤ 7 := (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (le_of_eq hT7)
    omega
  obtain ⟨t0, ht0⟩ := card_pos.mp hI_pos
  have ht0T := (mem_filter.mp (mem_inter.mp ht0).1).1
  have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht0T
  have hsub_hit : ({c1, c2} : Finset (Fin 6)) ∪ {c3, c4} ⊆ H.hit t0 :=
    union_subset (insert_subset (mem_filter.mp (mem_inter.mp ht0).1).2.1 (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp ht0).1).2.2))
      (insert_subset (mem_filter.mp (mem_inter.mp ht0).2).2.1 (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp ht0).2).2.2))
  have hun_le3 : (({c1, c2} : Finset (Fin 6)) ∪ {c3, c4}).card ≤ 3 :=
    (card_le_card hsub_hit).trans (by rw [H.hit_card_eq_three hlin hb3 t0 ht0'])
  have hinter_c : (({c1, c2} : Finset (Fin 6)) ∩ {c3, c4}).card = 1 := by
    have h1 := card_union_add_card_inter ({c1, c2} : Finset (Fin 6)) {c3, c4}
    rw [card_pair h12, card_pair h34] at h1
    have hle2 : (({c1, c2} : Finset (Fin 6)) ∩ {c3, c4}).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (by rw [card_pair h12])
    have hne2 : (({c1, c2} : Finset (Fin 6)) ∩ {c3, c4}).card ≠ 2 := fun h => by
      have heq1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := ({c1, c2} : Finset (Fin 6))) (s₂ := {c3, c4})) (by rw [card_pair h12]; omega)
      have heq2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := ({c1, c2} : Finset (Fin 6))) (s₂ := {c3, c4})) (by rw [card_pair h34]; omega)
      exact hne_set (heq1.symm.trans heq2)
    omega
  obtain ⟨cs, hcs_eq⟩ := card_eq_one.mp hinter_c
  have hcs1 : cs ∈ ({c1, c2} : Finset (Fin 6)) := (mem_inter.mp (hcs_eq ▸ mem_singleton_self cs)).1
  have hcs2 : cs ∈ ({c3, c4} : Finset (Fin 6)) := (mem_inter.mp (hcs_eq ▸ mem_singleton_self cs)).2
  have hun_sub_cs : F1 ∪ F2 ⊆ T.filter fun t => cs ∈ H.hit t := fun t ht => by
    rcases mem_union.mp ht with h1 | h2
    · refine mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_⟩
      rcases mem_insert.mp hcs1 with rfl | h'
      · exact (mem_filter.mp h1).2.1
      · rw [mem_singleton.mp h']; exact (mem_filter.mp h1).2.2
    · refine mem_filter.mpr ⟨(mem_filter.mp h2).1, ?_⟩
      rcases mem_insert.mp hcs2 with rfl | h'
      · exact (mem_filter.mp h2).2.1
      · rw [mem_singleton.mp h']; exact (mem_filter.mp h2).2.2
  have hun_le5 : (F1 ∪ F2).card ≤ 5 := (card_le_card hun_sub_cs).trans (hmax5 cs)
  have hI_ge3 : 3 ≤ (F1 ∩ F2).card := by have := card_union_add_card_inter F1 F2; omega
  have hun_c3 : (({c1, c2} : Finset (Fin 6)) ∪ {c3, c4}).card = 3 := by
    have := card_union_add_card_inter ({c1, c2} : Finset (Fin 6)) {c3, c4}
    rw [card_pair h12, card_pair h34, hinter_c] at this; omega
  refine ⟨({c1, c2} : Finset (Fin 6)) ∪ {c3, c4}, hI_ge3.trans (card_le_card fun t ht => ?_)⟩
  have htT := (mem_filter.mp (mem_inter.mp ht).1).1
  have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
  have hsub : ({c1, c2} : Finset (Fin 6)) ∪ {c3, c4} ⊆ H.hit t :=
    union_subset (insert_subset (mem_filter.mp (mem_inter.mp ht).1).2.1 (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp ht).1).2.2))
      (insert_subset (mem_filter.mp (mem_inter.mp ht).2).2.1 (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp ht).2).2.2))
  exact mem_filter.mpr ⟨htT, (eq_of_subset_of_card_le hsub (by rw [H.hit_card_eq_three hlin hb3 t ht', hun_c3])).symm⟩

/-- Under `|T| = 7` and `6 ≤ |P|`, `T` is NOT a 7-clique (there exists a disjoint pair `t1, t2 ∈ T`)! -/
lemma exists_disj_pair_of_P_ge6 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card) :
    ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 ∧ Disjoint t1 t2 := by
  by_contra hclq
  push Not at hclq
  have hint : ∀ t1 ∈ T, ∀ t2 ∈ T, (t1 ∩ t2).Nonempty := fun t1 h1 t2 h2 => by
    by_cases hne : t1 = t2
    · subst hne
      have ht3 : t1.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at h1; have := hb3 t1 h1.1.1; omega
      rw [inter_self]; exact card_pos.mp (by omega)
    · exact not_disjoint_iff_nonempty_inter.mp (hclq t1 h1 t2 h2 hne)
  -- Case 1: some vertex v has (T.filter (v ∈ ·)).card >= 4!
  by_cases hge4 : ∃ v : Fin 13, 4 ≤ (T.filter fun t => v ∈ t).card
  · obtain ⟨v, hv4⟩ := hge4
    let Sv := T.filter fun t => v ∈ t
    change 4 ≤ Sv.card at hv4
    -- Can ALL 7 triples contain v? No, max 6 since 2 * |Sv| <= 12!
    have hSv_le6 : Sv.card ≤ 6 := by
      have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase v) := fun a ha b hb hne => by
        have haT := (mem_filter.mp ha).1; have hbT := (mem_filter.mp hb).1
        have haL : a ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at haT; exact haT.1.1
        have hbL : b ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hbT; exact hbT.1.1
        refine disjoint_left.mpr fun x hxa hxb => ?_
        have hsub : ({v, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
        have hle := (card_le_card hsub).trans (hlin a haL b hbL hne)
        rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
      have hbi : (Sv.biUnion fun t => t.erase v).card = 2 * Sv.card := by
        rw [card_biUnion hpw]
        calc ∑ t ∈ Sv, (t.erase v).card = ∑ _t ∈ Sv, 2 := sum_congr rfl fun t ht => by
                have htT := (mem_filter.mp ht).1
                have ht3 : t.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; have := hb3 t htT.1.1; omega
                rw [card_erase_of_mem (mem_filter.mp ht).2, ht3]
          _ = 2 * Sv.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle12 : (Sv.biUnion fun t => t.erase v).card ≤ 12 := by
        refine (card_le_card (fun x hx => ?_)).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
        obtain ⟨t, _, hxt⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxt).1, mem_univ x⟩
      omega
    obtain ⟨u, hu⟩ := card_pos.mp (by have hsub_Sv : Sv ⊆ T := filter_subset _ _; rw [card_sdiff_of_subset hsub_Sv, hT7]; omega : 0 < (T \ Sv).card)
    have huT := (mem_sdiff.mp hu).1; have hvnotu : v ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huT, h⟩)
    -- Every t ∈ Sv intersects u at a vertex x ∈ u ∩ (t.erase v), which are pairwise disjoint => |Sv| <= |u| = 3!
    have hpick : ∀ t ∈ Sv, ∃ x ∈ u, x ∈ t.erase v := fun t ht => by
      obtain ⟨x, hx⟩ := hint t (mem_filter.mp ht).1 u huT
      exact ⟨x, (mem_inter.mp hx).2, mem_erase.mpr ⟨fun h => hvnotu (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩⟩
    have hle3 : Sv.card ≤ u.card := card_le_card_of_injOn
      (fun t => if h : t ∈ Sv then (hpick t h).choose else v)
      (fun t ht => by have ht' : t ∈ Sv := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpick t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ Sv := mem_coe.mp h1; have h2' : t2 ∈ Sv := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        have ht1T := (mem_filter.mp h1').1; have ht2T := (mem_filter.mp h2').1
        have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1T; exact ht1T.1.1
        have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2T; exact ht2T.1.1
        have hsub : ({v, (hpick t1 h1').choose} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (hpick t1 h1').choose_spec.2).2,
              (mem_erase.mp (heq ▸ (hpick t2 h2').choose_spec.2)).2⟩))
        have hle := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
        rw [card_pair (mem_erase.mp (hpick t1 h1').choose_spec.2).1.symm] at hle; omega)
    have hu3 : u.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; have := hb3 u huT.1.1; omega
    omega
  · -- Case 2: EVERY vertex v has (T.filter (v ∈ ·)).card <= 3!
    -- For every t ∈ T, 6 = |(T.erase t)| <= ∑_{v ∈ t} ((T.filter (v ∈ ·)).card - 1) <= 3 * 2 = 6,
    -- so EVERY vertex v ∈ t has (T.filter (v ∈ ·)).card = 3, hence v ∉ P (since d3 v = 1 + 3 = 4 > 2)!
    push Not at hge4
    let Heavy := Finset.univ.filter fun v : Fin 13 => 3 ≤ (L3.filter fun b => v ∈ b).card ∧ v ≠ H.v0
    have hHeavy_le6 : Heavy.card ≤ 6 := by
      let P := Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
      have hdisj : Disjoint Heavy (insert H.v0 P) := disjoint_left.mpr fun v h1 h2 => by
        rcases mem_insert.mp h2 with rfl | hP
        · exact (mem_filter.mp h1).2.2 rfl
        · have := (mem_filter.mp h1).2.1; have := (mem_filter.mp hP).2; omega
      have hv0notP : H.v0 ∉ P := fun h => by
        have h1 := (mem_filter.mp h).2; rw [hL3] at h1
        have h6 : ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card = 6 := H.d3_v0_eq_six
        omega
      have hc := (card_union_of_disjoint hdisj).symm.trans_le (card_le_univ _)
      change 6 ≤ P.card at hP_ge6
      rw [card_insert_of_notMem hv0notP, Fintype.card_fin] at hc; omega
    have hT_sub_Heavy : ∀ t ∈ T, t ⊆ Heavy := fun t ht v hvt => by
      have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
      have hvne : v ≠ H.v0 := fun h => hv0t (h ▸ hvt)
      have hsum : 6 ≤ ∑ x ∈ t, ((T.erase t).filter fun b => x ∈ b).card := by
        have hbi : T.erase t ⊆ t.biUnion (fun x => (T.erase t).filter fun b => x ∈ b) := fun b hb => by
          obtain ⟨x, hx⟩ := hint t ht b (mem_erase.mp hb).2
          exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hb, (mem_inter.mp hx).2⟩⟩
        have hc := (card_le_card hbi).trans card_biUnion_le
        rw [card_erase_of_mem ht, hT7] at hc; exact hc
      have hle2 : ∀ x ∈ t, ((T.erase t).filter fun b => x ∈ b).card ≤ 2 := fun x hx => by
        have heq : (T.erase t).filter (fun b => x ∈ b) = (T.filter fun b => x ∈ b).erase t := by
          ext b; simp only [mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht, hx⟩)]
        have := hge4 x; omega
      have hge2_v : 2 ≤ ((T.erase t).filter fun b => v ∈ b).card := by
        rw [← add_sum_erase t _ hvt] at hsum
        have ht3 : t.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; have := hb3 t ht.1.1; omega
        have hrest : ∑ x ∈ t.erase v, ((T.erase t).filter fun b => x ∈ b).card ≤ 4 := by
          calc _ ≤ ∑ _x ∈ t.erase v, 2 := sum_le_sum fun x hx => hle2 x (mem_of_mem_erase hx)
            _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvt, ht3]
        omega
      have hT_ge3 : 3 ≤ (T.filter fun b => v ∈ b).card := by
        have heq : (T.erase t).filter (fun b => v ∈ b) = (T.filter fun b => v ∈ b).erase t := by
          ext b; simp only [mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht, hvt⟩)] at hge2_v; omega
      have hL3_ge3 : 3 ≤ (L3.filter fun b => v ∈ b).card :=
        hT_ge3.trans (card_le_card (filter_subset_filter _ (hT_def ▸ filter_subset _ _)))
      exact mem_filter.mpr ⟨mem_univ v, hL3_ge3, hvne⟩
    have hsum_H : ∑ v ∈ Heavy, (T.filter fun b => v ∈ b).card = 21 := by
      calc ∑ v ∈ Heavy, (T.filter fun b => v ∈ b).card
          = ∑ v ∈ Heavy, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun _ _ => card_filter _ _
        _ = ∑ t ∈ T, ∑ v ∈ Heavy, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ t ∈ T, t.card := sum_congr rfl fun t ht => by
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hT_sub_Heavy t ht)]
        _ = ∑ _t ∈ T, 3 := sum_congr rfl fun t ht => by
              rw [hT_def, hL3, mem_filter, mem_filter] at ht; have := hb3 t ht.1.1; omega
        _ = 21 := by rw [sum_const, smul_eq_mul, hT7]
    have hle18 : ∑ v ∈ Heavy, (T.filter fun b => v ∈ b).card ≤ 18 := by
      calc _ ≤ ∑ _v ∈ Heavy, 3 := sum_le_sum fun v _ => by have := hge4 v; omega
        _ = 3 * Heavy.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 18 := by omega
    omega

set_option maxHeartbeats 800000 in
/-- Factored `ML` bound and `ML = 3` vs `MR` clash for any complementary disjoint pair `(t1, t2)`. -/
lemma ml_card_le3_and_clash {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (hcompat : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (u ∩ v).Nonempty ∨ H.hit v = Finset.univ \ H.hit u)
    (t1 t2 : (Finset (Fin 13))) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (_ht12 : t1 ≠ t2) (hdisj12 : Disjoint t1 t2)
    (hhit_t2 : H.hit t2 = Finset.univ \ H.hit t1)
    (ML MR : Finset (Finset (Fin 13)))
    (hML_def : ML = ((T.erase t1).erase t2).filter fun u => (H.hit u ∩ H.hit t1).card = 2)
    (hMR_def : MR = ((T.erase t1).erase t2).filter fun u => (H.hit u ∩ H.hit t1).card = 1) :
    ML.card ≤ 3 ∧
    (ML.card = 3 → (∃ y0 ∈ t2, ∀ u ∈ ML, y0 ∈ u) → MR.card = 0) ∧
    (ML.card = 3 → MR.card ≤ 1) := by
  subst hML_def; subst hMR_def
  let S := H.hit t1
  let R := (T.erase t1).erase t2
  let ML := R.filter fun u => (H.hit u ∩ S).card = 2
  let MR := R.filter fun u => (H.hit u ∩ S).card = 1
  let Sc := Finset.univ \ S
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht1
  have ht2' : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht2
  have hS3 : S.card = 3 := H.hit_card_eq_three hlin hb3 t1 ht1'
  have hSc3 : Sc.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS3]
  have ht1_3 : t1.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1; have := hb3 t1 ht1.1.1; omega
  have ht2_3 : t2.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2; have := hb3 t2 ht2.1.1; omega
  have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1; exact ht1.1.1
  have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2; exact ht2.1.1
  have hv01 : H.v0 ∉ t1 := by rw [hT_def, mem_filter] at ht1; exact ht1.2
  have hv02 : H.v0 ∉ t2 := by rw [hT_def, mem_filter] at ht2; exact ht2.2
  have hM_inter : ∀ u ∈ ML ∪ MR, (u ∩ t1).card = 1 ∧ (u ∩ t2).card = 1 := fun u hu => by
    have huR : u ∈ R := (mem_union.mp hu).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
    have hne1 : u ≠ t1 := (mem_erase.mp (mem_erase.mp huR).2).1
    have hne2 : u ≠ t2 := (mem_erase.mp huR).1
    have h12 : (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 :=
      (mem_union.mp hu).elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2)
    have hneS : H.hit u ≠ S := fun h => by rw [h, inter_self, hS3] at h12; omega
    have hneSc : H.hit u ≠ Sc := fun h => by rw [h] at h12; dsimp only [Sc] at h12; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h12; omega
    have hi1 : (u ∩ t1).Nonempty := (hcompat t1 ht1 u huT hne1.symm).resolve_right hneSc |>.imp fun x hx => by rw [inter_comm]; exact hx
    have hi2 : (u ∩ t2).Nonempty := (hcompat t2 ht2 u huT hne2.symm).resolve_right (by rw [hhit_t2, Finset.sdiff_sdiff_eq_self (subset_univ _)]; exact hneS) |>.imp fun x hx => by rw [inter_comm]; exact hx
    exact ⟨by have := card_pos.mpr hi1; have := hlin u huL t1 ht1L hne1; omega,
           by have := card_pos.mpr hi2; have := hlin u huL t2 ht2L hne2; omega⟩
  have hML_clq : ∀ u ∈ ML, ∀ v ∈ ML, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv huv => by
    rcases hcompat u (mem_erase.mp (mem_erase.mp (mem_filter.mp hu).1).2).2
        v (mem_erase.mp (mem_erase.mp (mem_filter.mp hv).1).2).2 huv with h | hcomp
    · exact h
    · exfalso
      have h1 := (mem_filter.mp hu).2; have h2 := (mem_filter.mp hv).2
      have hdisj : Disjoint (H.hit u ∩ S) (H.hit v ∩ S) := disjoint_left.mpr fun c hc1 hc2 =>
        (mem_sdiff.mp (hcomp ▸ (mem_inter.mp hc2).1)).2 (mem_inter.mp hc1).1
      have hle := (card_union_of_disjoint hdisj).symm.trans_le (card_le_card (union_subset inter_subset_right inter_subset_right))
      omega
  have hMLy_le3 : ∀ y ∈ t2, (ML.filter fun u => y ∈ u).card ≤ 3 := fun y hy => by
    let My := ML.filter fun u => y ∈ u
    have hpick : ∀ u ∈ My, ∃ x ∈ t1, x ∈ u := fun u hu => by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hM_inter u (mem_union_left _ (mem_filter.mp hu).1)).1]; omega : 0 < (u ∩ t1).card)
      exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
    have hle : My.card ≤ t1.card := card_le_card_of_injOn
      (fun u => if h : u ∈ My then (hpick u h).choose else y)
      (fun u hu => by have hu' : u ∈ My := mem_coe.mp hu; dsimp only; rw [dif_pos hu']; exact mem_coe.mpr (hpick u hu').choose_spec.1)
      (fun u1 h1 u2 h2 heq => by
        have h1' : u1 ∈ My := mem_coe.mp h1; have h2' : u2 ∈ My := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        have hu1T := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp h1').1).1).2).2
        have hu2T := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp h2').1).1).2).2
        have hu1L : u1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu1T; exact hu1T.1.1
        have hu2L : u2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu2T; exact hu2T.1.1
        have hne_xy : (hpick u1 h1').choose ≠ y := fun h => disjoint_left.mp hdisj12 (hpick u1 h1').choose_spec.1 (h ▸ hy)
        have hsub : ({y, (hpick u1 h1').choose} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hpick u1 h1').choose_spec.2, heq ▸ (hpick u2 h2').choose_spec.2⟩))
        have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hne)
        rw [card_pair hne_xy.symm] at hle; omega)
    exact hle.trans (le_of_eq ht1_3)
  have hcol_inj_t1 : ∀ x1 ∈ t1, ∀ x2 ∈ t1, x1 ≠ x2 → H.colOf x1 ≠ H.colOf x2 := fun x1 h1 x2 h2 hne heq => by
    have hsub : ({x1, x2} : (Finset (Fin 13))) ⊆ t1 ∩ H.starTri (H.colOf x1) :=
      insert_subset (mem_inter.mpr ⟨h1, H.hcol_mem x1 (fun h => hv01 (h ▸ h1))⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, heq ▸ H.hcol_mem x2 (fun h => hv01 (h ▸ h2))⟩))
    have hle := (card_le_card hsub).trans (hlin t1 ht1L _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv01 (h ▸ H.hstar_v0 _)))
    rw [card_pair hne] at hle; omega
  have hcol_inj_t2 : ∀ y1 ∈ t2, ∀ y2 ∈ t2, y1 ≠ y2 → H.colOf y1 ≠ H.colOf y2 := fun y1 h1 y2 h2 hne heq => by
    have hsub : ({y1, y2} : (Finset (Fin 13))) ⊆ t2 ∩ H.starTri (H.colOf y1) :=
      insert_subset (mem_inter.mpr ⟨h1, H.hcol_mem y1 (fun h => hv02 (h ▸ h1))⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, heq ▸ H.hcol_mem y2 (fun h => hv02 (h ▸ h2))⟩))
    have hle := (card_le_card hsub).trans (hlin t2 ht2L _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv02 (h ▸ H.hstar_v0 _)))
    rw [card_pair hne] at hle; omega
  have hw_col_inj : ∀ w1 w2 : Fin 13, w1 ≠ H.v0 → w2 ≠ H.v0 → w1 ∉ t1 → w2 ∉ t1 →
      H.colOf w1 ∈ S → H.colOf w1 = H.colOf w2 → w1 = w2 := by
    intro w1 w2 hw10 hw20 hw1n hw2n hcw1S heq
    by_contra hne
    obtain ⟨x3, hx3t1, hx3c⟩ := mem_image.mp hcw1S
    have hx3ne0 : x3 ≠ H.v0 := fun h => hv01 (h ▸ hx3t1)
    have hsub3 : ({x3, w1, w2} : Finset (Fin 13)) ⊆ (H.starTri (H.colOf w1)).erase H.v0 :=
      insert_subset (mem_erase.mpr ⟨hx3ne0, hx3c ▸ H.hcol_mem x3 hx3ne0⟩)
        (insert_subset (mem_erase.mpr ⟨hw10, H.hcol_mem w1 hw10⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw20, heq ▸ H.hcol_mem w2 hw20⟩)))
    have h3 : ({x3, w1, w2} : Finset (Fin 13)).card = 3 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hw1n (h ▸ hx3t1), fun h => hw2n (h ▸ hx3t1)⟩), card_pair hne]
    have hle2 : ((H.starTri (H.colOf w1)).erase H.v0).card = 2 := by
      have h := H.hstar_mem (H.colOf w1); have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
      rw [card_erase_of_mem (H.hstar_v0 _)]; omega
    have := card_le_card hsub3; omega
  have hdecomp : ∀ u ∈ ML, ∃ x w y : Fin 13, x ∈ t1 ∧ y ∈ t2 ∧ w ∉ t1 ∧ w ∉ t2 ∧ w ≠ H.v0 ∧
      H.colOf x ∈ S ∧ H.colOf w ∈ S ∧ H.colOf x ≠ H.colOf w ∧ u = {x, w, y} := fun u hu => by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hM_inter u (mem_union_left _ hu)).1]; omega : 0 < (u ∩ t1).card)
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [(hM_inter u (mem_union_left _ hu)).2]; omega : 0 < (u ∩ t2).card)
    have hxu := (mem_inter.mp hx).1; have hxt1 := (mem_inter.mp hx).2
    have hyu := (mem_inter.mp hy).1; have hyt2 := (mem_inter.mp hy).2
    have hxy : x ≠ y := fun h => disjoint_left.mp hdisj12 hxt1 (h ▸ hyt2)
    have huT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu).1).2).2
    have hu3 : u.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; have := hb3 u huT.1.1; omega
    have h1 : ((u.erase x).erase y).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyu⟩), card_erase_of_mem hxu, hu3]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
    have hw_m : w ∈ (u.erase x).erase y := hw_eq ▸ mem_singleton_self w
    have hwy := (mem_erase.mp hw_m).1; have hwx := (mem_erase.mp (mem_erase.mp hw_m).2).1
    have hwu := (mem_erase.mp (mem_erase.mp hw_m).2).2
    have hwnot1 : w ∉ t1 := fun h => by
      have hsub : ({x, w} : (Finset (Fin 13))) ⊆ u ∩ t1 := insert_subset hx (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩))
      have := card_le_card hsub; rw [card_pair hwx.symm, (hM_inter u (mem_union_left _ hu)).1] at this; omega
    have hwnot2 : w ∉ t2 := fun h => by
      have hsub : ({y, w} : (Finset (Fin 13))) ⊆ u ∩ t2 := insert_subset hy (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, h⟩))
      have := card_le_card hsub; rw [card_pair hwy.symm, (hM_inter u (mem_union_left _ hu)).2] at this; omega
    have hueq : u = {x, w, y} := (eq_of_subset_of_card_le
      (insert_subset hxu (insert_subset hwu (singleton_subset_iff.mpr hyu)))
      (by rw [card_insert_of_notMem (by simp [hwx.symm, hxy]), card_pair hwy, hu3])).symm
    have hv0u : H.v0 ∉ u := by rw [hT_def, mem_filter] at huT; exact huT.2
    have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
    have hwne0 : w ≠ H.v0 := fun h => hv0u (h ▸ hwu)
    have hcx_ne_cw : H.colOf x ≠ H.colOf w := fun heq => by
      have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
      have hsub : ({x, w} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf x) :=
        insert_subset (mem_inter.mpr ⟨hxu, H.hcol_mem x hxne0⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwu, heq ▸ H.hcol_mem w hwne0⟩))
      have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv0u (h ▸ H.hstar_v0 _)))
      rw [card_pair hwx.symm] at hle; omega
    have hcwS : H.colOf w ∈ S := by
      have hcy_hit : H.colOf y ∈ H.hit t2 := mem_image_of_mem H.colOf hyt2
      have hcy_notS : H.colOf y ∉ S := (mem_sdiff.mp (hhit_t2 ▸ hcy_hit)).2
      have h2S := (mem_filter.mp hu).2
      have hsub : H.hit u ∩ S ⊆ {H.colOf x, H.colOf w} := fun c hc => by
        obtain ⟨z, hzu, rfl⟩ := mem_image.mp (mem_inter.mp hc).1
        rw [hueq, mem_insert, mem_insert, mem_singleton] at hzu
        rcases hzu with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact absurd (mem_inter.mp hc).2 hcy_notS
      by_contra hnot
      have hsub1 : H.hit u ∩ S ⊆ {H.colOf x} := fun c hc =>
        (mem_insert.mp (hsub hc)).elim mem_singleton.mpr (fun h => absurd (mem_singleton.mp h ▸ (mem_inter.mp hc).2) hnot)
      have := card_le_card hsub1; rw [card_singleton] at this; omega
    exact ⟨x, w, y, hxt1, hyt2, hwnot1, hwnot2, hwne0, mem_image_of_mem H.colOf hxt1, hcwS, hcx_ne_cw, hueq⟩
  have hdecompR : ∀ r ∈ MR, ∃ xr yr zr : Fin 13, xr ∈ t1 ∧ yr ∈ t2 ∧ zr ∉ t1 ∧ zr ∉ t2 ∧
      H.colOf xr ∈ S ∧ H.colOf yr ∉ S ∧ H.colOf zr ∉ S ∧ r = {xr, yr, zr} := fun r hr => by
    obtain ⟨xr, hxr⟩ := card_pos.mp (by rw [(hM_inter r (mem_union_right _ hr)).1]; omega : 0 < (r ∩ t1).card)
    obtain ⟨yr, hyr⟩ := card_pos.mp (by rw [(hM_inter r (mem_union_right _ hr)).2]; omega : 0 < (r ∩ t2).card)
    have hxru := (mem_inter.mp hxr).1; have hxrt1 := (mem_inter.mp hxr).2
    have hyru := (mem_inter.mp hyr).1; have hyrt2 := (mem_inter.mp hyr).2
    have hxy : xr ≠ yr := fun h => disjoint_left.mp hdisj12 hxrt1 (h ▸ hyrt2)
    have hrT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hr).1).2).2
    have hr3 : r.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at hrT; have := hb3 r hrT.1.1; omega
    have h1 : ((r.erase xr).erase yr).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyru⟩), card_erase_of_mem hxru, hr3]
    obtain ⟨zr, hzr_eq⟩ := card_eq_one.mp h1
    have hzr_m : zr ∈ (r.erase xr).erase yr := hzr_eq ▸ mem_singleton_self zr
    have hzy := (mem_erase.mp hzr_m).1; have hzx := (mem_erase.mp (mem_erase.mp hzr_m).2).1
    have hzru := (mem_erase.mp (mem_erase.mp hzr_m).2).2
    have hzn1 : zr ∉ t1 := fun h => by
      have hsub : ({xr, zr} : (Finset (Fin 13))) ⊆ r ∩ t1 := insert_subset hxr (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzru, h⟩))
      have := card_le_card hsub; rw [card_pair hzx.symm, (hM_inter r (mem_union_right _ hr)).1] at this; omega
    have hzn2 : zr ∉ t2 := fun h => by
      have hsub : ({yr, zr} : (Finset (Fin 13))) ⊆ r ∩ t2 := insert_subset hyr (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzru, h⟩))
      have := card_le_card hsub; rw [card_pair hzy.symm, (hM_inter r (mem_union_right _ hr)).2] at this; omega
    have hreq : r = {xr, yr, zr} := (eq_of_subset_of_card_le
      (insert_subset hxru (insert_subset hyru (singleton_subset_iff.mpr hzru)))
      (by rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm, hr3])).symm
    have hv0r : H.v0 ∉ r := by rw [hT_def, mem_filter] at hrT; exact hrT.2
    have hrL : r ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hrT; exact hrT.1.1
    have hcx_ne_cz : H.colOf xr ≠ H.colOf zr := fun heq => by
      have hsub : ({xr, zr} : (Finset (Fin 13))) ⊆ r ∩ H.starTri (H.colOf xr) :=
        insert_subset (mem_inter.mpr ⟨hxru, H.hcol_mem xr (fun h => hv0r (h ▸ hxru))⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzru, heq ▸ H.hcol_mem zr (fun h => hv0r (h ▸ hzru))⟩))
      have hle := (card_le_card hsub).trans (hlin r hrL _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv0r (h ▸ H.hstar_v0 _)))
      rw [card_pair hzx.symm] at hle; omega
    have hcz_notS : H.colOf zr ∉ S := fun hczS => by
      have hsub : ({H.colOf xr, H.colOf zr} : Finset (Fin 6)) ⊆ H.hit r ∩ S :=
        insert_subset (mem_inter.mpr ⟨mem_image_of_mem H.colOf hxru, mem_image_of_mem H.colOf hxrt1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem H.colOf hzru, hczS⟩))
      have := card_le_card hsub; rw [card_pair hcx_ne_cz, (mem_filter.mp hr).2] at this; omega
    have hcyr_hit : H.colOf yr ∈ H.hit t2 := mem_image_of_mem H.colOf hyrt2
    exact ⟨xr, yr, zr, hxrt1, hyrt2, hzn1, hzn2, mem_image_of_mem H.colOf hxrt1,
      (mem_sdiff.mp (hhit_t2 ▸ hcyr_hit)).2, hcz_notS, hreq⟩
  have hdisj_ru : ∀ (r u : (Finset (Fin 13))) (xr yr zr x w y : Fin 13),
      xr ∈ t1 → yr ∈ t2 → zr ∉ t1 → zr ∉ t2 → H.colOf zr ∉ S → r = {xr, yr, zr} →
      x ∈ t1 → y ∈ t2 → w ∉ t1 → w ∉ t2 → H.colOf w ∈ S → u = {x, w, y} →
      xr ≠ x → yr ≠ y → Disjoint r u := by
    intro r u xr yr zr x w y hxrt1 hyrt2 hzn1 hzn2 hczn hreq hxt1 hyt2 hwn1 hwn2 hcwS hueq hxx hyy
    refine disjoint_left.mpr fun v hvr hvu => ?_
    rw [hreq, mem_insert, mem_insert, mem_singleton] at hvr
    rw [hueq, mem_insert, mem_insert, mem_singleton] at hvu
    rcases hvr with rfl | rfl | rfl <;> rcases hvu with h1 | h2 | h3
    · exact hxx h1
    · exact hwn1 (h2 ▸ hxrt1)
    · exact disjoint_left.mp hdisj12 hxrt1 (h3 ▸ hyt2)
    · exact disjoint_left.mp hdisj12 (h1 ▸ hxt1) hyrt2
    · exact hwn2 (h2 ▸ hyrt2)
    · exact hyy h3
    · exact hzn1 (h1 ▸ hxt1)
    · exact hczn (h2 ▸ hcwS)
    · exact hzn2 (h3 ▸ hyt2)
  have hML_le3 : ML.card ≤ 3 := by
    by_contra hgt3
    by_cases hex3 : ∃ y0 ∈ t2, (ML.filter fun u => y0 ∈ u).card = 3
    · obtain ⟨y0, hy0, hMy3⟩ := hex3
      let My := ML.filter fun u => y0 ∈ u
      change My.card = 3 at hMy3
      obtain ⟨u4, hu4⟩ := card_pos.mp (by rw [card_sdiff_of_subset (filter_subset _ _), hMy3]; omega : 0 < (ML \ My).card)
      have hu4ML := (mem_sdiff.mp hu4).1
      have hy0not4 : y0 ∉ u4 := fun h => (mem_sdiff.mp hu4).2 (mem_filter.mpr ⟨hu4ML, h⟩)
      have hu4T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu4ML).1).2).2
      have hu4_3 : u4.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at hu4T; have := hb3 u4 hu4T.1.1; omega
      obtain ⟨y4, hy4⟩ := card_pos.mp (by rw [(hM_inter u4 (mem_union_left _ hu4ML)).2]; omega : 0 < (u4 ∩ t2).card)
      have hy4u := (mem_inter.mp hy4).1; have hy4t2 := (mem_inter.mp hy4).2
      have hpick : ∀ u ∈ My, ∃ x ∈ u4.erase y4, x ∈ u.erase y0 := fun u hu => by
        have huML := (mem_filter.mp hu).1
        obtain ⟨x, hx⟩ := hML_clq u huML u4 hu4ML (fun h => hy0not4 (h ▸ (mem_filter.mp hu).2))
        have hxu := (mem_inter.mp hx).1; have hxu4 := (mem_inter.mp hx).2
        have hxney0 : x ≠ y0 := fun h => hy0not4 (h ▸ hxu4)
        have hxney4 : x ≠ y4 := fun h => by
          have h1 := (hM_inter u (mem_union_left _ huML)).2
          have hy04 : y0 ≠ y4 := fun heq => hy0not4 (heq ▸ hy4u)
          have hsub : ({y0, y4} : (Finset (Fin 13))) ⊆ u ∩ t2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu).2, hy0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hxu, hy4t2⟩))
          have := card_le_card hsub; rw [card_pair hy04] at this; omega
        exact ⟨x, mem_erase.mpr ⟨hxney4, hxu4⟩, mem_erase.mpr ⟨hxney0, hxu⟩⟩
      have hle2 : My.card ≤ (u4.erase y4).card := card_le_card_of_injOn
        (fun u => if h : u ∈ My then (hpick u h).choose else y0)
        (fun u hu => by have hu' : u ∈ My := mem_coe.mp hu; dsimp only; rw [dif_pos hu']; exact mem_coe.mpr (hpick u hu').choose_spec.1)
        (fun u1 h1 u2 h2 heq => by
          have h1' : u1 ∈ My := mem_coe.mp h1; have h2' : u2 ∈ My := mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          have hu1T := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp h1').1).1).2).2
          have hu2T := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp h2').1).1).2).2
          have hu1L : u1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu1T; exact hu1T.1.1
          have hu2L : u2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu2T; exact hu2T.1.1
          have hsub : ({y0, (hpick u1 h1').choose} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (hpick u1 h1').choose_spec.2).2,
                (mem_erase.mp (heq ▸ (hpick u2 h2').choose_spec.2)).2⟩))
          have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hne)
          rw [card_pair (mem_erase.mp (hpick u1 h1').choose_spec.2).1.symm] at hle; omega)
      rw [card_erase_of_mem hy4u, hu4_3] at hle2; omega
    · push Not at hex3
      have hsum_y : ∑ y ∈ t2, (ML.filter fun u => y ∈ u).card = ML.card := by
        calc ∑ y ∈ t2, (ML.filter fun u => y ∈ u).card
            = ∑ y ∈ t2, ∑ u ∈ ML, if y ∈ u then 1 else 0 := sum_congr rfl fun _ _ => card_filter _ _
          _ = ∑ u ∈ ML, ∑ y ∈ t2, if y ∈ u then 1 else 0 := sum_comm
          _ = ∑ u ∈ ML, (u ∩ t2).card := sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext y; simp [and_comm]
          _ = ∑ _u ∈ ML, 1 := sum_congr rfl fun u hu => (hM_inter u (mem_union_left _ hu)).2
          _ = ML.card := by rw [sum_const, smul_eq_mul, mul_one]
      have hex2 : ∃ y1 ∈ t2, (ML.filter fun u => y1 ∈ u).card = 2 := by
        by_contra hno; push Not at hno
        have hle3 : ∑ y ∈ t2, (ML.filter fun u => y ∈ u).card ≤ 3 := by
          calc _ ≤ ∑ _y ∈ t2, 1 := sum_le_sum fun y hy => by have := hMLy_le3 y hy; have := hex3 y hy; have := hno y hy; omega
            _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, ht2_3]
        omega
      obtain ⟨y1, hy1, hMy1⟩ := hex2
      let My1 := ML.filter fun u => y1 ∈ u
      change My1.card = 2 at hMy1
      obtain ⟨u1, u2, hu12, hu12_eq⟩ := card_eq_two.mp hMy1
      have hu1My : u1 ∈ My1 := hu12_eq ▸ mem_insert_self u1 {u2}
      have hu2My : u2 ∈ My1 := hu12_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
      have hu1ML := (mem_filter.mp hu1My).1; have hu2ML := (mem_filter.mp hu2My).1
      have hy1u1 := (mem_filter.mp hu1My).2; have hy1u2 := (mem_filter.mp hu2My).2
      obtain ⟨x1, w1, y1', hx1t1, hy1't2, hw1n1, hw1n2, hw10, hcx1S, hcw1S, hcxw1, hu1_eq⟩ := hdecomp u1 hu1ML
      obtain ⟨x2, w2, y2', hx2t1, hy2't2, hw2n1, hw2n2, hw20, hcx2S, hcw2S, hcxw2, hu2_eq⟩ := hdecomp u2 hu2ML
      have hy1'_eq : y1' = y1 := by
        have h1 : y1 ∈ ({x1, w1, y1'} : (Finset (Fin 13))) := hu1_eq ▸ hy1u1
        rcases mem_insert.mp h1 with h | h'
        · exact absurd (h ▸ hy1) (disjoint_left.mp hdisj12 hx1t1)
        · rcases mem_insert.mp h' with h | h''
          · exact absurd (h ▸ hy1) hw1n2
          · exact (mem_singleton.mp h'').symm
      have hy2'_eq : y2' = y1 := by
        have h1 : y1 ∈ ({x2, w2, y2'} : (Finset (Fin 13))) := hu2_eq ▸ hy1u2
        rcases mem_insert.mp h1 with h | h'
        · exact absurd (h ▸ hy1) (disjoint_left.mp hdisj12 hx2t1)
        · rcases mem_insert.mp h' with h | h''
          · exact absurd (h ▸ hy1) hw2n2
          · exact (mem_singleton.mp h'').symm
      subst y1'; subst y2'
      have hu1T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu1ML).1).2).2
      have hu2T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu2ML).1).2).2
      have hu1L : u1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu1T; exact hu1T.1.1
      have hu2L : u2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu2T; exact hu2T.1.1
      have hx12 : x1 ≠ x2 := fun h => by
        have hsub : ({y1, x1} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
          insert_subset (mem_inter.mpr ⟨hy1u1, hy1u2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hu1_eq]; simp, by rw [hu2_eq, h]; simp⟩))
        have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hu12)
        have hne_p : y1 ≠ x1 := fun heq => disjoint_left.mp hdisj12 hx1t1 (heq ▸ hy1)
        rw [card_pair hne_p] at hle; omega
      have hw12 : w1 ≠ w2 := fun h => by
        have hsub : ({y1, w1} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
          insert_subset (mem_inter.mpr ⟨hy1u1, hy1u2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hu1_eq]; simp, by rw [hu2_eq, h]; simp⟩))
        have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hu12)
        have hne_p : y1 ≠ w1 := fun heq => hw1n2 (heq ▸ hy1)
        rw [card_pair hne_p] at hle; omega
      have hcx12 : H.colOf x1 ≠ H.colOf x2 := hcol_inj_t1 x1 hx1t1 x2 hx2t1 hx12
      have hrest_ge2 : 2 ≤ (ML \ My1).card := by rw [card_sdiff_of_subset (filter_subset _ _), hMy1]; omega
      obtain ⟨u3, hu3, u4, hu4, hu34⟩ : ∃ u3 ∈ ML \ My1, ∃ u4 ∈ ML \ My1, u3 ≠ u4 := by
        obtain ⟨u3, hu3⟩ := card_pos.mp (by omega : 0 < (ML \ My1).card)
        obtain ⟨u4, hu4⟩ := card_pos.mp (by rw [card_erase_of_mem hu3]; omega : 0 < ((ML \ My1).erase u3).card)
        exact ⟨u3, hu3, u4, (mem_erase.mp hu4).2, (mem_erase.mp hu4).1.symm⟩
      have hxw_forced : ∀ u ∈ ML \ My1, (x1 ∈ u ∧ w2 ∈ u) ∨ (x2 ∈ u ∧ w1 ∈ u) := fun u hu => by
        have huML := (mem_sdiff.mp hu).1
        have hy1not : y1 ∉ u := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huML, h⟩)
        obtain ⟨x, w, y, hxt1, hyt2, _, _, _, _, _, _, hueq⟩ := hdecomp u huML
        obtain ⟨z1, hz1⟩ := hML_clq u huML u1 hu1ML (fun h => hy1not (h ▸ hy1u1))
        obtain ⟨z2, hz2⟩ := hML_clq u huML u2 hu2ML (fun h => hy1not (h ▸ hy1u2))
        have hz1u := (mem_inter.mp hz1).1; have hz1u1 := (mem_inter.mp hz1).2
        have hz2u := (mem_inter.mp hz2).1; have hz2u2 := (mem_inter.mp hz2).2
        rw [hu1_eq, mem_insert, mem_insert, mem_singleton] at hz1u1
        rw [hu2_eq, mem_insert, mem_insert, mem_singleton] at hz2u2
        have hz1_or : z1 = x1 ∨ z1 = w1 := hz1u1.elim Or.inl (fun h => h.elim Or.inr (fun heq => absurd (heq ▸ hz1u) hy1not))
        have hz2_or : z2 = x2 ∨ z2 = w2 := hz2u2.elim Or.inl (fun h => h.elim Or.inr (fun heq => absurd (heq ▸ hz2u) hy1not))
        have hnot_both_x : ¬ (x1 ∈ u ∧ x2 ∈ u) := fun ⟨h1, h2⟩ => by
          have hsub : ({x1, x2} : (Finset (Fin 13))) ⊆ u ∩ t1 := insert_subset (mem_inter.mpr ⟨h1, hx1t1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hx2t1⟩))
          have := card_le_card hsub; rw [card_pair hx12, (hM_inter u (mem_union_left _ huML)).1] at this; omega
        have hnot_both_w : ¬ (w1 ∈ u ∧ w2 ∈ u) := fun ⟨h1, h2⟩ => by
          rw [hueq, mem_insert, mem_insert, mem_singleton] at h1 h2
          have h1' : w1 = w := h1.elim (fun h => absurd (h ▸ hxt1) hw1n1) (fun h => h.elim id (fun h' => absurd (h' ▸ hyt2) hw1n2))
          have h2' : w2 = w := h2.elim (fun h => absurd (h ▸ hxt1) hw2n1) (fun h => h.elim id (fun h' => absurd (h' ▸ hyt2) hw2n2))
          exact hw12 (h1'.trans h2'.symm)
        rcases hz1_or with rfl | rfl <;> rcases hz2_or with rfl | rfl
        · exact absurd ⟨hz1u, hz2u⟩ hnot_both_x
        · exact Or.inl ⟨hz1u, hz2u⟩
        · exact Or.inr ⟨hz2u, hz1u⟩
        · exact absurd ⟨hz1u, hz2u⟩ hnot_both_w
      have hne_same : ∀ u v : (Finset (Fin 13)), u ∈ ML \ My1 → v ∈ ML \ My1 → u ≠ v →
          ¬ ((x1 ∈ u ∧ w2 ∈ u) ∧ (x1 ∈ v ∧ w2 ∈ v)) ∧ ¬ ((x2 ∈ u ∧ w1 ∈ u) ∧ (x2 ∈ v ∧ w1 ∈ v)) := by
        intro u v hu hv huv
        have huT := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hu).1).1).2).2
        have hvT := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).2).2
        have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
        have hvL : v ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hvT; exact hvT.1.1
        refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ?_, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ?_⟩
        · have hsub : ({x1, w2} : (Finset (Fin 13))) ⊆ u ∩ v := insert_subset (mem_inter.mpr ⟨h1, h3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, h4⟩))
          have hle := (card_le_card hsub).trans (hlin u huL v hvL huv)
          have hne_p : x1 ≠ w2 := fun h => hw2n1 (h ▸ hx1t1)
          rw [card_pair hne_p] at hle; omega
        · have hsub : ({x2, w1} : (Finset (Fin 13))) ⊆ u ∩ v := insert_subset (mem_inter.mpr ⟨h1, h3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, h4⟩))
          have hle := (card_le_card hsub).trans (hlin u huL v hvL huv)
          have hne_p : x2 ≠ w1 := fun h => hw1n1 (h ▸ hx2t1)
          rw [card_pair hne_p] at hle; omega
      have hboth_pairs : (∃ u ∈ ML \ My1, x1 ∈ u ∧ w2 ∈ u) ∧ (∃ u ∈ ML \ My1, x2 ∈ u ∧ w1 ∈ u) := by
        rcases hxw_forced u3 hu3 with h3a | h3b <;> rcases hxw_forced u4 hu4 with h4a | h4b
        · exact absurd ⟨h3a, h4a⟩ (hne_same u3 u4 hu3 hu4 hu34).1
        · exact ⟨⟨u3, hu3, h3a⟩, ⟨u4, hu4, h4b⟩⟩
        · exact ⟨⟨u4, hu4, h4a⟩, ⟨u3, hu3, h3b⟩⟩
        · exact absurd ⟨h3b, h4b⟩ (hne_same u3 u4 hu3 hu4 hu34).2
      have hcw_ne : H.colOf x1 ≠ H.colOf w2 ∧ H.colOf x2 ≠ H.colOf w1 := by
        obtain ⟨ua, hua, hx1a, hw2a⟩ := hboth_pairs.1
        obtain ⟨ub, hub, hx2b, hw1b⟩ := hboth_pairs.2
        have huaT := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hua).1).1).2).2
        have hubT := (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hub).1).1).2).2
        have huaL : ua ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huaT; exact huaT.1.1
        have hubL : ub ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hubT; exact hubT.1.1
        have hv0a : H.v0 ∉ ua := by rw [hT_def, mem_filter] at huaT; exact huaT.2
        have hv0b : H.v0 ∉ ub := by rw [hT_def, mem_filter] at hubT; exact hubT.2
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have hsub : ({x1, w2} : (Finset (Fin 13))) ⊆ ua ∩ H.starTri (H.colOf x1) :=
            insert_subset (mem_inter.mpr ⟨hx1a, H.hcol_mem x1 (fun h => hv0a (h ▸ hx1a))⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw2a, heq ▸ H.hcol_mem w2 (fun h => hv0a (h ▸ hw2a))⟩))
          have hle := (card_le_card hsub).trans (hlin ua huaL _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv0a (h ▸ H.hstar_v0 _)))
          have hne_p : x1 ≠ w2 := fun h => hw2n1 (h ▸ hx1t1)
          rw [card_pair hne_p] at hle; omega
        · have hsub : ({x2, w1} : (Finset (Fin 13))) ⊆ ub ∩ H.starTri (H.colOf x2) :=
            insert_subset (mem_inter.mpr ⟨hx2b, H.hcol_mem x2 (fun h => hv0b (h ▸ hx2b))⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1b, heq ▸ H.hcol_mem w1 (fun h => hv0b (h ▸ hw1b))⟩))
          have hle := (card_le_card hsub).trans (hlin ub hubL _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv0b (h ▸ H.hstar_v0 _)))
          have hne_p : x2 ≠ w1 := fun h => hw1n1 (h ▸ hx2t1)
          rw [card_pair hne_p] at hle; omega
      have hcw_eq : H.colOf w1 = H.colOf w2 := by
        have h1 : (S \ {H.colOf x1, H.colOf x2}).card = 1 := by
          rw [card_sdiff_of_subset (insert_subset hcx1S (singleton_subset_iff.mpr hcx2S)), hS3, card_pair hcx12]
        obtain ⟨c3, hc3⟩ := card_eq_one.mp h1
        have hm1 : H.colOf w1 ∈ ({c3} : Finset (Fin 6)) := hc3 ▸ mem_sdiff.mpr ⟨hcw1S, by simp [hcxw1.symm, hcw_ne.2.symm]⟩
        have hm2 : H.colOf w2 ∈ ({c3} : Finset (Fin 6)) := hc3 ▸ mem_sdiff.mpr ⟨hcw2S, by simp [hcw_ne.1.symm, hcxw2.symm]⟩
        exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
      exact hw12 (hw_col_inj w1 w2 hw10 hw20 hw1n1 hw2n1 hcw1S hcw_eq)
  have hstar_clash : ML.card = 3 → (∃ y0 ∈ t2, ∀ u ∈ ML, y0 ∈ u) → MR.card = 0 := by
    intro hML3 ⟨y0, hy0, hall_y0⟩
    by_contra hMR_pos
    obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < MR.card)
    obtain ⟨xr, yr, zr, hxrt1, hyrt2, hzn1, hzn2, _, _, hczn, hreq⟩ := hdecompR r hr
    have hrT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hr).1).2).2
    have hrL : r ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hrT; exact hrT.1.1
    obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23, hML_eq⟩ :
        ∃ u1 ∈ ML, ∃ u2 ∈ ML, ∃ u3 ∈ ML, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ ML = {u1, u2, u3} := by
      obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < ML.card)
      obtain ⟨u2, u3, h23, h23_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1, hML3] : (ML.erase u1).card = 2)
      have hu2e : u2 ∈ ML.erase u1 := h23_eq ▸ mem_insert_self u2 {u3}
      have hu3e : u3 ∈ ML.erase u1 := h23_eq ▸ mem_insert_of_mem (mem_singleton_self u3)
      refine ⟨u1, hu1, u2, (mem_erase.mp hu2e).2, u3, (mem_erase.mp hu3e).2, (mem_erase.mp hu2e).1.symm, (mem_erase.mp hu3e).1.symm, h23, ?_⟩
      rw [← insert_erase hu1, h23_eq]
    obtain ⟨x1, w1, y1', hx1t1, _, hw1n1, hw1n2, hw10, hcx1S, hcw1S, hcxw1, hu1_eq⟩ := hdecomp u1 hu1
    obtain ⟨x2, w2, y2', hx2t1, _, hw2n1, hw2n2, hw20, hcx2S, hcw2S, hcxw2, hu2_eq⟩ := hdecomp u2 hu2
    obtain ⟨x3, w3, y3', hx3t1, _, hw3n1, hw3n2, hw30, hcx3S, hcw3S, hcxw3, hu3_eq⟩ := hdecomp u3 hu3
    have hfix_y : ∀ (u : (Finset (Fin 13))) (x w y' : Fin 13), u ∈ ML → x ∈ t1 → w ∉ t2 → u = {x, w, y'} → y' = y0 := fun u x w y' hu hx hw hueq => by
      have hm : y0 ∈ ({x, w, y'} : (Finset (Fin 13))) := hueq ▸ hall_y0 u hu
      rcases mem_insert.mp hm with h | h'
      · exact absurd (h ▸ hy0) (disjoint_left.mp hdisj12 hx)
      · rcases mem_insert.mp h' with h | h''
        · exact absurd (h ▸ hy0) hw
        · exact (mem_singleton.mp h'').symm
    have hy1e := hfix_y u1 x1 w1 y1' hu1 hx1t1 hw1n2 hu1_eq
    have hy2e := hfix_y u2 x2 w2 y2' hu2 hx2t1 hw2n2 hu2_eq
    have hy3e := hfix_y u3 x3 w3 y3' hu3 hx3t1 hw3n2 hu3_eq
    subst y1'; subst y2'; subst y3'
    have hne_pair : ∀ (ua ub : (Finset (Fin 13))) (xa wa xb wb : Fin 13), ua ∈ ML → ub ∈ ML → ua ≠ ub →
        xa ∈ t1 → wa ∉ t2 → ua = {xa, wa, y0} → ub = {xb, wb, y0} → xa ≠ xb ∧ wa ≠ wb := by
      intro ua ub xa wa xb wb hua hub hne hxa hwa huae hube
      have huaT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hua).1).2).2
      have hubT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hub).1).2).2
      have huaL : ua ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huaT; exact huaT.1.1
      have hubL : ub ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hubT; exact hubT.1.1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hsub : ({y0, xa} : (Finset (Fin 13))) ⊆ ua ∩ ub :=
          insert_subset (mem_inter.mpr ⟨hall_y0 ua hua, hall_y0 ub hub⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [huae]; simp, by rw [hube, h]; simp⟩))
        have hle := (card_le_card hsub).trans (hlin ua huaL ub hubL hne)
        have hne_p : y0 ≠ xa := fun heq => disjoint_left.mp hdisj12 hxa (heq ▸ hy0)
        rw [card_pair hne_p] at hle; omega
      · have hsub : ({y0, wa} : (Finset (Fin 13))) ⊆ ua ∩ ub :=
          insert_subset (mem_inter.mpr ⟨hall_y0 ua hua, hall_y0 ub hub⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [huae]; simp, by rw [hube, h]; simp⟩))
        have hle := (card_le_card hsub).trans (hlin ua huaL ub hubL hne)
        have hne_p : y0 ≠ wa := fun heq => hwa (heq ▸ hy0)
        rw [card_pair hne_p] at hle; omega
    obtain ⟨hx12, hw12⟩ := hne_pair u1 u2 x1 w1 x2 w2 hu1 hu2 h12 hx1t1 hw1n2 hu1_eq hu2_eq
    obtain ⟨hx13, hw13⟩ := hne_pair u1 u3 x1 w1 x3 w3 hu1 hu3 h13 hx1t1 hw1n2 hu1_eq hu3_eq
    obtain ⟨hx23, hw23⟩ := hne_pair u2 u3 x2 w2 x3 w3 hu2 hu3 h23 hx2t1 hw2n2 hu2_eq hu3_eq
    have ht1_eq : t1 = {x1, x2, x3} := (eq_of_subset_of_card_le
      (insert_subset hx1t1 (insert_subset hx2t1 (singleton_subset_iff.mpr hx3t1)))
      (by rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23, ht1_3])).symm
    have hkill : ∀ (ua ub uc : (Finset (Fin 13))) (xa wa xb wb xc wc : Fin 13),
        ua ∈ ML → ub ∈ ML → uc ∈ ML →
        xa ∈ t1 → xb ∈ t1 → xc ∈ t1 → xa ≠ xb → xa ≠ xc → xb ≠ xc →
        wa ∉ t1 → wa ∉ t2 → wa ≠ H.v0 → wb ∉ t1 → wb ∉ t2 → wb ≠ H.v0 → wc ∉ t1 → wc ∉ t2 → wc ≠ H.v0 →
        wa ≠ wb → wa ≠ wc → wb ≠ wc →
        H.colOf xa ∈ S → H.colOf wa ∈ S → H.colOf xa ≠ H.colOf wa →
        H.colOf xb ∈ S → H.colOf wb ∈ S → H.colOf xb ≠ H.colOf wb →
        H.colOf xc ∈ S → H.colOf wc ∈ S → H.colOf xc ≠ H.colOf wc →
        ua = {xa, wa, y0} → ub = {xb, wb, y0} → uc = {xc, wc, y0} → xr = xa → False := by
      intro ua ub uc xa wa xb wb xc wc hua hub huc hxa hxb hxc hab hac hbc
        hwan1 hwan2 hwa0 hwbn1 hwbn2 hwb0 hwcn1 hwcn2 hwc0 hwab hwac hwbc
        hcxaS hcwaS hcxwa hcxbS hcwbS hcxwb hcxcS hcwcS hcxwc huae hube huce hxr_eq
      have hyrne : yr ≠ y0 := fun hy_eq => by
        have huaT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hua).1).2).2
        have huaL : ua ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huaT; exact huaT.1.1
        have hne_ru : r ≠ ua := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp hua).2; rw [h] at *; omega
        have hsub : ({xa, y0} : (Finset (Fin 13))) ⊆ r ∩ ua :=
          insert_subset (mem_inter.mpr ⟨by rw [hreq, hxr_eq]; simp, by rw [huae]; simp⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hreq, hy_eq]; simp, hall_y0 ua hua⟩))
        have hle := (card_le_card hsub).trans (hlin r hrL ua huaL hne_ru)
        have hne_p : xa ≠ y0 := fun h => disjoint_left.mp hdisj12 hxa (h ▸ hy0)
        rw [card_pair hne_p] at hle; omega
      have hd_b : Disjoint r ub := hdisj_ru r ub xr yr zr xb wb y0 hxrt1 hyrt2 hzn1 hzn2 hczn hreq hxb hy0 hwbn1 hwbn2 hcwbS hube (hxr_eq ▸ hab) hyrne
      have hd_c : Disjoint r uc := hdisj_ru r uc xr yr zr xc wc y0 hxrt1 hyrt2 hzn1 hzn2 hczn hreq hxc hy0 hwcn1 hwcn2 hcwcS huce (hxr_eq ▸ hac) hyrne
      have hubT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hub).1).2).2
      have hucT := (mem_erase.mp (mem_erase.mp (mem_filter.mp huc).1).2).2
      have hne_rb : r ≠ ub := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp hub).2; rw [h] at *; omega
      have hne_rc : r ≠ uc := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp huc).2; rw [h] at *; omega
      have hhb := (hcompat r hrT ub hubT hne_rb).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd_b))
      have hhc := (hcompat r hrT uc hucT hne_rc).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd_c))
      have hhbc : H.hit ub = H.hit uc := hhb.trans hhc.symm
      have hcy0_hit : H.colOf y0 ∈ H.hit t2 := mem_image_of_mem H.colOf hy0
      have hcy0_notS : H.colOf y0 ∉ S := (mem_sdiff.mp (hhit_t2 ▸ hcy0_hit)).2
      have hcwb_mem : H.colOf wb ∈ H.hit uc := hhbc ▸ mem_image_of_mem H.colOf (by rw [hube]; simp)
      have hcwc_mem : H.colOf wc ∈ H.hit ub := hhbc.symm ▸ mem_image_of_mem H.colOf (by rw [huce]; simp)
      have hcwb_ne_wc : H.colOf wb ≠ H.colOf wc := fun heq => hwbc (hw_col_inj wb wc hwb0 hwc0 hwbn1 hwcn1 hcwbS heq)
      have hcwa_ne_wb : H.colOf wa ≠ H.colOf wb := fun heq => hwab (hw_col_inj wa wb hwa0 hwb0 hwan1 hwbn1 hcwaS heq)
      have hcwa_ne_wc : H.colOf wa ≠ H.colOf wc := fun heq => hwac (hw_col_inj wa wc hwa0 hwc0 hwan1 hwcn1 hcwaS heq)
      have hcwb_eq : H.colOf wb = H.colOf xc := by
        obtain ⟨z, hzu, hzc⟩ := mem_image.mp hcwb_mem
        rw [huce, mem_insert, mem_insert, mem_singleton] at hzu
        rcases hzu with rfl | rfl | rfl
        · exact hzc.symm
        · exact absurd hzc.symm hcwb_ne_wc
        · exact absurd (hzc ▸ hcwbS) hcy0_notS
      have hcwc_eq : H.colOf wc = H.colOf xb := by
        obtain ⟨z, hzu, hzc⟩ := mem_image.mp hcwc_mem
        rw [hube, mem_insert, mem_insert, mem_singleton] at hzu
        rcases hzu with rfl | rfl | rfl
        · exact hzc.symm
        · exact absurd hzc hcwb_ne_wc
        · exact absurd (hzc ▸ hcwcS) hcy0_notS
      have hS_eq : S = {H.colOf xa, H.colOf xb, H.colOf xc} := (eq_of_subset_of_card_le
        (insert_subset hcxaS (insert_subset hcxbS (singleton_subset_iff.mpr hcxcS)))
        (by rw [card_insert_of_notMem (by simp [hcol_inj_t1 xa hxa xb hxb hab, hcol_inj_t1 xa hxa xc hxc hac]),
            card_pair (hcol_inj_t1 xb hxb xc hxc hbc), hS3])).symm
      rw [hS_eq, mem_insert, mem_insert, mem_singleton] at hcwaS
      rcases hcwaS with h1 | h2 | h3
      · exact hcxwa h1.symm
      · exact hcwa_ne_wc (h2.trans hcwc_eq.symm)
      · exact hcwa_ne_wb (h3.trans hcwb_eq.symm)
    rw [ht1_eq, mem_insert, mem_insert, mem_singleton] at hxrt1
    rcases hxrt1 with h1 | h2 | h3
    · exact hkill u1 u2 u3 x1 w1 x2 w2 x3 w3 hu1 hu2 hu3 hx1t1 hx2t1 hx3t1 hx12 hx13 hx23
        hw1n1 hw1n2 hw10 hw2n1 hw2n2 hw20 hw3n1 hw3n2 hw30 hw12 hw13 hw23
        hcx1S hcw1S hcxw1 hcx2S hcw2S hcxw2 hcx3S hcw3S hcxw3 hu1_eq hu2_eq hu3_eq h1
    · exact hkill u2 u1 u3 x2 w2 x1 w1 x3 w3 hu2 hu1 hu3 hx2t1 hx1t1 hx3t1 hx12.symm hx23 hx13
        hw2n1 hw2n2 hw20 hw1n1 hw1n2 hw10 hw3n1 hw3n2 hw30 hw12.symm hw23 hw13
        hcx2S hcw2S hcxw2 hcx1S hcw1S hcxw1 hcx3S hcw3S hcxw3 hu2_eq hu1_eq hu3_eq h2
    · exact hkill u3 u1 u2 x3 w3 x1 w1 x2 w2 hu3 hu1 hu2 hx3t1 hx1t1 hx2t1 hx13.symm hx23.symm hx12
        hw3n1 hw3n2 hw30 hw1n1 hw1n2 hw10 hw2n1 hw2n2 hw20 hw13.symm hw23.symm hw12
        hcx3S hcw3S hcxw3 hcx1S hcw1S hcxw1 hcx2S hcw2S hcxw2 hu3_eq hu1_eq hu2_eq h3
  have hML3_MR_le1 : ML.card = 3 → MR.card ≤ 1 := fun hML3 => by
    by_cases hex3 : ∃ y0 ∈ t2, (ML.filter fun u => y0 ∈ u).card = 3
    · obtain ⟨y0, hy0, hMy3⟩ := hex3
      have halleq : ML.filter (fun u => y0 ∈ u) = ML := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have h0 := hstar_clash hML3 ⟨y0, hy0, fun u hu => (mem_filter.mp (halleq.symm ▸ hu : u ∈ ML.filter fun u => y0 ∈ u)).2⟩
      omega
    · by_cases hex2 : ∃ y1 ∈ t2, (ML.filter fun u => y1 ∈ u).card = 2
      · obtain ⟨y1, hy1, hMy1⟩ := hex2
        let My1 := ML.filter fun u => y1 ∈ u
        change My1.card = 2 at hMy1
        obtain ⟨u1, u2, hu12, hu12_eq⟩ := card_eq_two.mp hMy1
        have hu1My : u1 ∈ My1 := hu12_eq ▸ mem_insert_self u1 {u2}
        have hu2My : u2 ∈ My1 := hu12_eq ▸ mem_insert_of_mem (mem_singleton_self u2)
        have hu1ML := (mem_filter.mp hu1My).1; have hu2ML := (mem_filter.mp hu2My).1
        have hy1u1 := (mem_filter.mp hu1My).2; have hy1u2 := (mem_filter.mp hu2My).2
        have hdiff1 : (ML \ My1).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hML3, hMy1]
        obtain ⟨u3, hu3_eq_s⟩ := card_eq_one.mp hdiff1
        have hu3_m : u3 ∈ ML \ My1 := hu3_eq_s ▸ mem_singleton_self u3
        have hu3ML := (mem_sdiff.mp hu3_m).1
        have hy1n3 : y1 ∉ u3 := fun h => (mem_sdiff.mp hu3_m).2 (mem_filter.mpr ⟨hu3ML, h⟩)
        obtain ⟨x1, w1, y1', hx1t1, _, hw1n1, hw1n2, hw10, hcx1S, hcw1S, hcxw1, hu1_eq⟩ := hdecomp u1 hu1ML
        obtain ⟨x2, w2, y2', hx2t1, _, hw2n1, hw2n2, hw20, hcx2S, hcw2S, hcxw2, hu2_eq⟩ := hdecomp u2 hu2ML
        obtain ⟨x3, w3, y2, hx3t1, hy2t2, hw3n1, hw3n2, hw30, hcx3S, hcw3S, hcxw3, hu3_eq⟩ := hdecomp u3 hu3ML
        have hy1'e : y1' = y1 := by
          have h1 : y1 ∈ ({x1, w1, y1'} : (Finset (Fin 13))) := hu1_eq ▸ hy1u1
          rcases mem_insert.mp h1 with h | h'
          · exact absurd (h ▸ hy1) (disjoint_left.mp hdisj12 hx1t1)
          · rcases mem_insert.mp h' with h | h''
            · exact absurd (h ▸ hy1) hw1n2
            · exact (mem_singleton.mp h'').symm
        have hy2'e : y2' = y1 := by
          have h1 : y1 ∈ ({x2, w2, y2'} : (Finset (Fin 13))) := hu2_eq ▸ hy1u2
          rcases mem_insert.mp h1 with h | h'
          · exact absurd (h ▸ hy1) (disjoint_left.mp hdisj12 hx2t1)
          · rcases mem_insert.mp h' with h | h''
            · exact absurd (h ▸ hy1) hw2n2
            · exact (mem_singleton.mp h'').symm
        subst y1'; subst y2'
        have hy2_ne1 : y2 ≠ y1 := fun h => hy1n3 (h ▸ by rw [hu3_eq]; simp)
        have hu1T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu1ML).1).2).2
        have hu2T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu2ML).1).2).2
        have hu3T := (mem_erase.mp (mem_erase.mp (mem_filter.mp hu3ML).1).2).2
        have hu1L : u1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu1T; exact hu1T.1.1
        have hu2L : u2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu2T; exact hu2T.1.1
        have hu3L : u3 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu3T; exact hu3T.1.1
        have hx12 : x1 ≠ x2 := fun h => by
          have hsub : ({y1, x1} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
            insert_subset (mem_inter.mpr ⟨hy1u1, hy1u2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hu1_eq]; simp, by rw [hu2_eq, h]; simp⟩))
          have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hu12)
          have hne_p : y1 ≠ x1 := fun heq => disjoint_left.mp hdisj12 hx1t1 (heq ▸ hy1)
          rw [card_pair hne_p] at hle; omega
        have hw12 : w1 ≠ w2 := fun h => by
          have hsub : ({y1, w1} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
            insert_subset (mem_inter.mpr ⟨hy1u1, hy1u2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hu1_eq]; simp, by rw [hu2_eq, h]; simp⟩))
          have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hu12)
          have hne_p : y1 ≠ w1 := fun heq => hw1n2 (heq ▸ hy1)
          rw [card_pair hne_p] at hle; omega
        have hx3w3 : (x3 = x1 ∧ w3 = w2) ∨ (x3 = x2 ∧ w3 = w1) := by
          obtain ⟨z1, hz1⟩ := hML_clq u3 hu3ML u1 hu1ML (fun h => hy1n3 (h ▸ hy1u1))
          obtain ⟨z2, hz2⟩ := hML_clq u3 hu3ML u2 hu2ML (fun h => hy1n3 (h ▸ hy1u2))
          have hz1u3 := (mem_inter.mp hz1).1; have hz1u1 := (mem_inter.mp hz1).2
          have hz2u3 := (mem_inter.mp hz2).1; have hz2u2 := (mem_inter.mp hz2).2
          rw [hu1_eq, mem_insert, mem_insert, mem_singleton] at hz1u1
          rw [hu2_eq, mem_insert, mem_insert, mem_singleton] at hz2u2
          have h1or : z1 = x1 ∨ z1 = w1 := hz1u1.elim Or.inl (fun h => h.elim Or.inr (fun heq => absurd (heq ▸ hz1u3) hy1n3))
          have h2or : z2 = x2 ∨ z2 = w2 := hz2u2.elim Or.inl (fun h => h.elim Or.inr (fun heq => absurd (heq ▸ hz2u3) hy1n3))
          have hmem_x : ∀ x ∈ t1, x ∈ u3 → x = x3 := fun x hxt hxu => by
            rw [hu3_eq, mem_insert, mem_insert, mem_singleton] at hxu
            rcases hxu with rfl | h | h
            · rfl
            · exact absurd (h ▸ hxt) hw3n1
            · exact absurd (h ▸ hy2t2) (disjoint_left.mp hdisj12 hxt)
          have hmem_w : ∀ w : Fin 13, w ∉ t1 → w ∉ t2 → w ∈ u3 → w = w3 := fun w hn1 hn2 hwu => by
            rw [hu3_eq, mem_insert, mem_insert, mem_singleton] at hwu
            rcases hwu with h | rfl | h
            · exact absurd (h ▸ hx3t1) hn1
            · rfl
            · exact absurd (h ▸ hy2t2) hn2
          rcases h1or with h1 | h1 <;> rcases h2or with h2 | h2
          · exact absurd ((hmem_x x1 hx1t1 (h1 ▸ hz1u3)).trans (hmem_x x2 hx2t1 (h2 ▸ hz2u3)).symm) hx12
          · exact Or.inl ⟨(hmem_x x1 hx1t1 (h1 ▸ hz1u3)).symm, (hmem_w w2 hw2n1 hw2n2 (h2 ▸ hz2u3)).symm⟩
          · exact Or.inr ⟨(hmem_x x2 hx2t1 (h2 ▸ hz2u3)).symm, (hmem_w w1 hw1n1 hw1n2 (h1 ▸ hz1u3)).symm⟩
          · exact absurd ((hmem_w w1 hw1n1 hw1n2 (h1 ▸ hz1u3)).trans (hmem_w w2 hw2n1 hw2n2 (h2 ▸ hz2u3)).symm) hw12
        have h21_bound : ∀ (ua ub : (Finset (Fin 13))) (xa wa xb wb : Fin 13),
            ua ∈ ML → ub ∈ ML → ua ≠ ub →
            xa ∈ t1 → xb ∈ t1 → xa ≠ xb →
            wa ∉ t1 → wa ∉ t2 → wa ≠ H.v0 → wb ∉ t1 → wb ∉ t2 → wb ≠ H.v0 → wa ≠ wb →
            H.colOf xa ∈ S → H.colOf wa ∈ S → H.colOf xa ≠ H.colOf wa →
            H.colOf xb ∈ S → H.colOf wb ∈ S → H.colOf xb ≠ H.colOf wb →
            ua = {xa, wa, y1} → ub = {xb, wb, y1} → u3 = {xa, wb, y2} → MR.card ≤ 1 := by
          intro ua ub xa wa xb wb hua hub huab hxa hxb hxab hwan1 hwan2 hwa0 hwbn1 hwbn2 hwb0 hwab
            hcxaS hcwaS hcxwa hcxbS hcwbS hcxwb huae hube hu3e
          have h1t1 : ((t1.erase xa).erase xb).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hxab.symm, hxb⟩), card_erase_of_mem hxa, ht1_3]
          obtain ⟨xc, hxc_eq⟩ := card_eq_one.mp h1t1
          have hxcm : xc ∈ (t1.erase xa).erase xb := hxc_eq ▸ mem_singleton_self xc
          have hxcb : xc ≠ xb := (mem_erase.mp hxcm).1
          have hxca : xc ≠ xa := (mem_erase.mp (mem_erase.mp hxcm).2).1
          have hxc : xc ∈ t1 := (mem_erase.mp (mem_erase.mp hxcm).2).2
          have ht1_eq : t1 = {xa, xb, xc} := (eq_of_subset_of_card_le
            (insert_subset hxa (insert_subset hxb (singleton_subset_iff.mpr hxc)))
            (by rw [card_insert_of_notMem (by simp [hxab, hxca.symm]), card_pair hxcb.symm, ht1_3])).symm
          have h1t2 : ((t2.erase y1).erase y2).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hy2_ne1, hy2t2⟩), card_erase_of_mem hy1, ht2_3]
          obtain ⟨y3, hy3_eq⟩ := card_eq_one.mp h1t2
          have hy3m : y3 ∈ (t2.erase y1).erase y2 := hy3_eq ▸ mem_singleton_self y3
          have hy32 : y3 ≠ y2 := (mem_erase.mp hy3m).1
          have hy31 : y3 ≠ y1 := (mem_erase.mp (mem_erase.mp hy3m).2).1
          have hy3 : y3 ∈ t2 := (mem_erase.mp (mem_erase.mp hy3m).2).2
          have ht2_eq : t2 = {y1, y2, y3} := (eq_of_subset_of_card_le
            (insert_subset hy1 (insert_subset hy2t2 (singleton_subset_iff.mpr hy3)))
            (by rw [card_insert_of_notMem (by simp [hy2_ne1.symm, hy31.symm]), card_pair hy32.symm, ht2_3])).symm
          have hcxa_ne_wb : H.colOf xa ≠ H.colOf wb := fun heq => by
            have hv03 : H.v0 ∉ u3 := by rw [hT_def, mem_filter] at hu3T; exact hu3T.2
            have hsub : ({xa, wb} : (Finset (Fin 13))) ⊆ u3 ∩ H.starTri (H.colOf xa) :=
              insert_subset (mem_inter.mpr ⟨by rw [hu3e]; simp, H.hcol_mem xa (fun h => hv01 (h ▸ hxa))⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hu3e]; simp, heq ▸ H.hcol_mem wb hwb0⟩))
            have hle := (card_le_card hsub).trans (hlin u3 hu3L _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv03 (h ▸ H.hstar_v0 _)))
            have hne_p : xa ≠ wb := fun h => hwbn1 (h ▸ hxa)
            rw [card_pair hne_p] at hle; omega
          have hS_eq : S = {H.colOf xa, H.colOf xb, H.colOf xc} := (eq_of_subset_of_card_le
            (insert_subset hcxaS (insert_subset hcxbS (singleton_subset_iff.mpr (mem_image_of_mem H.colOf hxc))))
            (by rw [card_insert_of_notMem (by simp [hcol_inj_t1 xa hxa xb hxb hxab, hcol_inj_t1 xa hxa xc hxc hxca.symm]),
                card_pair (hcol_inj_t1 xb hxb xc hxc hxcb.symm), hS3])).symm
          have hcwb_eq : H.colOf wb = H.colOf xc := by
            have hm : H.colOf wb ∈ ({H.colOf xa, H.colOf xb, H.colOf xc} : Finset (Fin 6)) := hS_eq ▸ hcwbS
            rcases mem_insert.mp hm with h1 | h'
            · exact absurd h1.symm hcxa_ne_wb
            · rcases mem_insert.mp h' with h2 | h3
              · exact absurd h2.symm hcxwb
              · exact mem_singleton.mp h3
          have hcwa_eq : H.colOf wa = H.colOf xb := by
            have hcwa_ne_wb : H.colOf wa ≠ H.colOf wb := fun heq => hwab (hw_col_inj wa wb hwa0 hwb0 hwan1 hwbn1 hcwaS heq)
            have hm : H.colOf wa ∈ ({H.colOf xa, H.colOf xb, H.colOf xc} : Finset (Fin 6)) := hS_eq ▸ hcwaS
            rcases mem_insert.mp hm with h1 | h'
            · exact absurd h1.symm hcxwa
            · rcases mem_insert.mp h' with h2 | h3
              · exact h2
              · exact absurd (mem_singleton.mp h3 |>.trans hcwb_eq.symm) hcwa_ne_wb
          have hhit_ua_ne_ub : H.hit ua ≠ H.hit ub := fun heq => by
            have hmem : H.colOf xa ∈ H.hit ub := heq ▸ mem_image_of_mem H.colOf (by rw [huae]; simp)
            obtain ⟨z, hzu, hzc⟩ := mem_image.mp hmem
            rw [hube, mem_insert, mem_insert, mem_singleton] at hzu
            rcases hzu with hz | hz | hz
            · exact hcol_inj_t1 xa hxa xb hxb hxab (hz ▸ hzc).symm
            · exact hcxa_ne_wb (hz ▸ hzc).symm
            · have hcy1 : H.colOf y1 ∈ H.hit t2 := mem_image_of_mem H.colOf hy1
              exact (mem_sdiff.mp (hhit_t2 ▸ hcy1)).2 ((hz ▸ hzc) ▸ hcxaS)
          have hhit_ua_ne_u3 : H.hit ua ≠ H.hit u3 := fun heq => by
            have hmem : H.colOf y1 ∈ H.hit u3 := heq ▸ mem_image_of_mem H.colOf (by rw [huae]; simp)
            obtain ⟨z, hzu, hzc⟩ := mem_image.mp hmem
            rw [hu3e, mem_insert, mem_insert, mem_singleton] at hzu
            rcases hzu with hz | hz | hz
            · have hcy1 : H.colOf y1 ∈ H.hit t2 := mem_image_of_mem H.colOf hy1
              exact (mem_sdiff.mp (hhit_t2 ▸ hcy1)).2 ((hz ▸ hzc) ▸ hcxaS)
            · have hcy1 : H.colOf y1 ∈ H.hit t2 := mem_image_of_mem H.colOf hy1
              exact (mem_sdiff.mp (hhit_t2 ▸ hcy1)).2 ((hz ▸ hzc) ▸ hcwbS)
            · exact hcol_inj_t2 y2 hy2t2 y1 hy1 hy2_ne1 (hz ▸ hzc)
          have hall_xay3 : ∀ r ∈ MR, xa ∈ r ∧ y3 ∈ r := fun r hr => by
            obtain ⟨xr, yr, zr, hxrt1, hyrt2, hzn1, hzn2, _, _, hczn, hreq⟩ := hdecompR r hr
            have hrT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hr).1).2).2
            have hrL : r ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hrT; exact hrT.1.1
            have huaT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hua).1).2).2
            have hubT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hub).1).2).2
            have huaL : ua ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huaT; exact huaT.1.1
            have hubL : ub ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hubT; exact hubT.1.1
            have hne_ra : r ≠ ua := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp hua).2; rw [h] at *; omega
            have hne_rb : r ≠ ub := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp hub).2; rw [h] at *; omega
            have hne_r3 : r ≠ u3 := fun h => by have := (mem_filter.mp hr).2; have := (mem_filter.mp hu3ML).2; rw [h] at *; omega
            have hnot_pair : ∀ (u : (Finset (Fin 13))) (uL : u ∈ L) (hne : r ≠ u) (x : Fin 13) (hx : x ∈ t1) (y : Fin 13) (hy : y ∈ t2),
                x ∈ u → y ∈ u → xr = x → yr = y → False := fun u uL hne x hx y hy hxu hyu hrx hry => by
              have hsub : ({x, y} : (Finset (Fin 13))) ⊆ r ∩ u :=
                insert_subset (mem_inter.mpr ⟨by rw [hreq, hrx]; simp, hxu⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hreq, hry]; simp, hyu⟩))
              have hle := (card_le_card hsub).trans (hlin r hrL u uL hne)
              have hne_p : x ≠ y := fun h => disjoint_left.mp hdisj12 hx (h ▸ hy)
              rw [card_pair hne_p] at hle; omega
            rw [ht1_eq, mem_insert, mem_insert, mem_singleton] at hxrt1
            rw [ht2_eq, mem_insert, mem_insert, mem_singleton] at hyrt2
            rcases hyrt2 with hyr1 | hyr2 | hyr3 <;> rcases hxrt1 with hxr1 | hxr2 | hxr3
            · exact (hnot_pair ua huaL hne_ra xa hxa y1 hy1 (by rw [huae]; simp) (by rw [huae]; simp) hxr1 hyr1).elim
            · exact (hnot_pair ub hubL hne_rb xb hxb y1 hy1 (by rw [hube]; simp) (by rw [hube]; simp) hxr2 hyr1).elim
            · exfalso
              have hd := hdisj_ru r u3 xr yr zr xa wb y2 (hxr3 ▸ hxc) (hyr1 ▸ hy1) hzn1 hzn2 hczn hreq hxa hy2t2 hwbn1 hwbn2 hcwbS hu3e (hxr3 ▸ hxca) (hyr1 ▸ hy2_ne1.symm)
              have hc := (hcompat r hrT u3 hu3T hne_r3).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd))
              have hmem : H.colOf xc ∈ H.hit r := hxr3 ▸ mem_image_of_mem H.colOf (by rw [hreq]; simp)
              have hmem3 : H.colOf xc ∈ H.hit u3 := hcwb_eq ▸ mem_image_of_mem H.colOf (by rw [hu3e]; simp)
              exact (mem_sdiff.mp (hc ▸ hmem3)).2 hmem
            · exact (hnot_pair u3 hu3L hne_r3 xa hxa y2 hy2t2 (by rw [hu3e]; simp) (by rw [hu3e]; simp) hxr1 hyr2).elim
            · exfalso
              have hd := hdisj_ru r ua xr yr zr xa wa y1 (hxr2 ▸ hxb) (hyr2 ▸ hy2t2) hzn1 hzn2 hczn hreq hxa hy1 hwan1 hwan2 hcwaS huae (hxr2 ▸ hxab.symm) (hyr2 ▸ hy2_ne1)
              have hc := (hcompat r hrT ua huaT hne_ra).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd))
              have hmem : H.colOf xb ∈ H.hit r := hxr2 ▸ mem_image_of_mem H.colOf (by rw [hreq]; simp)
              have hmema : H.colOf xb ∈ H.hit ua := hcwa_eq ▸ mem_image_of_mem H.colOf (by rw [huae]; simp)
              exact (mem_sdiff.mp (hc ▸ hmema)).2 hmem
            · exfalso
              have hda := hdisj_ru r ua xr yr zr xa wa y1 (hxr3 ▸ hxc) (hyr2 ▸ hy2t2) hzn1 hzn2 hczn hreq hxa hy1 hwan1 hwan2 hcwaS huae (hxr3 ▸ hxca) (hyr2 ▸ hy2_ne1)
              have hdb := hdisj_ru r ub xr yr zr xb wb y1 (hxr3 ▸ hxc) (hyr2 ▸ hy2t2) hzn1 hzn2 hczn hreq hxb hy1 hwbn1 hwbn2 hcwbS hube (hxr3 ▸ hxcb) (hyr2 ▸ hy2_ne1)
              have hca := (hcompat r hrT ua huaT hne_ra).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hda))
              have hcb := (hcompat r hrT ub hubT hne_rb).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdb))
              exact hhit_ua_ne_ub (hca.trans hcb.symm)
            · exact ⟨by rw [hreq, hxr1]; simp, by rw [hreq, hyr3]; simp⟩
            · exfalso
              have hda := hdisj_ru r ua xr yr zr xa wa y1 (hxr2 ▸ hxb) (hyr3 ▸ hy3) hzn1 hzn2 hczn hreq hxa hy1 hwan1 hwan2 hcwaS huae (hxr2 ▸ hxab.symm) (hyr3 ▸ hy31)
              have hd3 := hdisj_ru r u3 xr yr zr xa wb y2 (hxr2 ▸ hxb) (hyr3 ▸ hy3) hzn1 hzn2 hczn hreq hxa hy2t2 hwbn1 hwbn2 hcwbS hu3e (hxr2 ▸ hxab.symm) (hyr3 ▸ hy32)
              have hca := (hcompat r hrT ua huaT hne_ra).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hda))
              have hc3 := (hcompat r hrT u3 hu3T hne_r3).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd3))
              exact hhit_ua_ne_u3 (hca.trans hc3.symm)
            · exfalso
              have hda := hdisj_ru r ua xr yr zr xa wa y1 (hxr3 ▸ hxc) (hyr3 ▸ hy3) hzn1 hzn2 hczn hreq hxa hy1 hwan1 hwan2 hcwaS huae (hxr3 ▸ hxca) (hyr3 ▸ hy31)
              have hdb := hdisj_ru r ub xr yr zr xb wb y1 (hxr3 ▸ hxc) (hyr3 ▸ hy3) hzn1 hzn2 hczn hreq hxb hy1 hwbn1 hwbn2 hcwbS hube (hxr3 ▸ hxcb) (hyr3 ▸ hy31)
              have hca := (hcompat r hrT ua huaT hne_ra).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hda))
              have hcb := (hcompat r hrT ub hubT hne_rb).resolve_left (not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hdb))
              exact hhit_ua_ne_ub (hca.trans hcb.symm)
          exact card_le_one.mpr fun r1 h1 r2 h2 => by
            by_contra hne
            have hr1T := (mem_erase.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
            have hr2T := (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).2
            have hr1L : r1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hr1T; exact hr1T.1.1
            have hr2L : r2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hr2T; exact hr2T.1.1
            have hsub : ({xa, y3} : (Finset (Fin 13))) ⊆ r1 ∩ r2 :=
              insert_subset (mem_inter.mpr ⟨(hall_xay3 r1 h1).1, (hall_xay3 r2 h2).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hall_xay3 r1 h1).2, (hall_xay3 r2 h2).2⟩))
            have hle := (card_le_card hsub).trans (hlin r1 hr1L r2 hr2L hne)
            have hne_p : xa ≠ y3 := fun h => disjoint_left.mp hdisj12 hxa (h ▸ hy3)
            rw [card_pair hne_p] at hle; omega
        rcases hx3w3 with ⟨hx3e, hw3e⟩ | ⟨hx3e, hw3e⟩
        · rw [hx3e, hw3e] at hu3_eq
          exact h21_bound u1 u2 x1 w1 x2 w2 hu1ML hu2ML hu12 hx1t1 hx2t1 hx12 hw1n1 hw1n2 hw10 hw2n1 hw2n2 hw20 hw12
            hcx1S hcw1S hcxw1 hcx2S hcw2S hcxw2 hu1_eq hu2_eq hu3_eq
        · rw [hx3e, hw3e] at hu3_eq
          exact h21_bound u2 u1 x2 w2 x1 w1 hu2ML hu1ML hu12.symm hx2t1 hx1t1 hx12.symm hw2n1 hw2n2 hw20 hw1n1 hw1n2 hw10 hw12.symm
            hcx2S hcw2S hcxw2 hcx1S hcw1S hcxw1 hu2_eq hu1_eq hu3_eq
      · exfalso
        push Not at hex3 hex2
        obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < ML.card)
        obtain ⟨u2, u3, h23, h23_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1, hML3] : (ML.erase u1).card = 2)
        have hu2e : u2 ∈ ML.erase u1 := h23_eq ▸ mem_insert_self u2 {u3}
        have hu3e : u3 ∈ ML.erase u1 := h23_eq ▸ mem_insert_of_mem (mem_singleton_self u3)
        have hu2 := (mem_erase.mp hu2e).2; have hu3 := (mem_erase.mp hu3e).2
        have h12 := (mem_erase.mp hu2e).1.symm; have h13 := (mem_erase.mp hu3e).1.symm
        obtain ⟨x1, w1, y1, hx1t1, hy1t2, hw1n1, hw1n2, hw10, hcx1S, hcw1S, hcxw1, hu1_eq⟩ := hdecomp u1 hu1
        obtain ⟨x2, w2, y2, hx2t1, hy2t2, hw2n1, hw2n2, hw20, hcx2S, hcw2S, hcxw2, hu2_eq⟩ := hdecomp u2 hu2
        obtain ⟨x3, w3, y3, hx3t1, hy3t2, hw3n1, hw3n2, hw30, hcx3S, hcw3S, hcxw3, hu3_eq⟩ := hdecomp u3 hu3
        have hy_ne : ∀ (ua ub : (Finset (Fin 13))) (ya yb : Fin 13), ua ∈ ML → ub ∈ ML → ua ≠ ub →
            ya ∈ t2 → ya ∈ ua → yb ∈ ub → ya ≠ yb := fun ua ub ya yb hua hub hne hya hyaua hybub heq => by
          let Mya := ML.filter fun u => ya ∈ u
          have hsub : ({ua, ub} : Finset (Finset (Fin 13))) ⊆ Mya :=
            insert_subset (mem_filter.mpr ⟨hua, hyaua⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hub, heq ▸ hybub⟩))
          have hge2 := card_le_card hsub; rw [card_pair hne] at hge2
          have hle : Mya.card ≤ 3 := hMLy_le3 ya hya
          have hne3 : Mya.card ≠ 3 := hex3 ya hya
          have hne2 : Mya.card ≠ 2 := hex2 ya hya
          omega
        have hy12 : y1 ≠ y2 := hy_ne u1 u2 y1 y2 hu1 hu2 h12 hy1t2 (by rw [hu1_eq]; simp) (by rw [hu2_eq]; simp)
        have hy13 : y1 ≠ y3 := hy_ne u1 u3 y1 y3 hu1 hu3 h13 hy1t2 (by rw [hu1_eq]; simp) (by rw [hu3_eq]; simp)
        have hy23 : y2 ≠ y3 := hy_ne u2 u3 y2 y3 hu2 hu3 h23 hy2t2 (by rw [hu2_eq]; simp) (by rw [hu3_eq]; simp)
        have hshare : ∀ (ua ub : (Finset (Fin 13))) (xa wa ya xb wb yb : Fin 13), ua ∈ ML → ub ∈ ML → ua ≠ ub →
            xa ∈ t1 → ya ∈ t2 → wa ∉ t1 → wa ∉ t2 → xb ∈ t1 → yb ∈ t2 → wb ∉ t1 → wb ∉ t2 →
            ua = {xa, wa, ya} → ub = {xb, wb, yb} → ya ≠ yb →
            (xa = xb ∧ wa ≠ wb) ∨ (wa = wb ∧ xa ≠ xb) := by
          intro ua ub xa wa ya xb wb yb hua hub hne hxa hya hwan1 hwan2 hxb hyb hwbn1 hwbn2 huae hube hyab
          have huaT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hua).1).2).2
          have hubT := (mem_erase.mp (mem_erase.mp (mem_filter.mp hub).1).2).2
          have huaL : ua ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huaT; exact huaT.1.1
          have hubL : ub ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hubT; exact hubT.1.1
          have hnot_both : ¬ (xa = xb ∧ wa = wb) := fun ⟨h1, h2⟩ => by
            have hsub : ({xa, wa} : (Finset (Fin 13))) ⊆ ua ∩ ub :=
              insert_subset (mem_inter.mpr ⟨by rw [huae]; simp, by rw [hube, h1]; simp⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [huae]; simp, by rw [hube, h2]; simp⟩))
            have hle := (card_le_card hsub).trans (hlin ua huaL ub hubL hne)
            have hne_p : xa ≠ wa := fun h => hwan1 (h ▸ hxa)
            rw [card_pair hne_p] at hle; omega
          obtain ⟨z, hz⟩ := hML_clq ua hua ub hub hne
          have hza := (mem_inter.mp hz).1; have hzb := (mem_inter.mp hz).2
          rw [huae, mem_insert, mem_insert, mem_singleton] at hza
          rw [hube, mem_insert, mem_insert, mem_singleton] at hzb
          rcases hza with rfl | rfl | rfl <;> rcases hzb with h1 | h2 | h3
          · exact Or.inl ⟨h1, fun hw => hnot_both ⟨h1, hw⟩⟩
          · exact absurd (h2 ▸ hxa) hwbn1
          · exact absurd (h3 ▸ hyb) (disjoint_left.mp hdisj12 hxa)
          · exact absurd (h1 ▸ hxb) hwan1
          · exact Or.inr ⟨h2, fun hx => hnot_both ⟨hx, h2⟩⟩
          · exact absurd (h3 ▸ hyb) hwan2
          · exact absurd (h1 ▸ hxb) (disjoint_right.mp hdisj12 hya)
          · exact absurd (h2 ▸ hya) hwbn2
          · exact absurd h3 hyab
        have h12s := hshare u1 u2 x1 w1 y1 x2 w2 y2 hu1 hu2 h12 hx1t1 hy1t2 hw1n1 hw1n2 hx2t1 hy2t2 hw2n1 hw2n2 hu1_eq hu2_eq hy12
        have h13s := hshare u1 u3 x1 w1 y1 x3 w3 y3 hu1 hu3 h13 hx1t1 hy1t2 hw1n1 hw1n2 hx3t1 hy3t2 hw3n1 hw3n2 hu1_eq hu3_eq hy13
        have h23s := hshare u2 u3 x2 w2 y2 x3 w3 y3 hu2 hu3 h23 hx2t1 hy2t2 hw2n1 hw2n2 hx3t1 hy3t2 hw3n1 hw3n2 hu2_eq hu3_eq hy23
        rcases h12s with ⟨hx12, hw12⟩ | ⟨hw12, hx12⟩ <;> rcases h13s with ⟨hx13, hw13⟩ | ⟨hw13, hx13⟩
        · have hw23 : w2 ≠ w3 := h23s.elim (fun h => h.2) (fun h => absurd (hx12.symm.trans hx13) h.2)
          have hS_w : S = {H.colOf w1, H.colOf w2, H.colOf w3} := (eq_of_subset_of_card_le
            (insert_subset hcw1S (insert_subset hcw2S (singleton_subset_iff.mpr hcw3S)))
            (by rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact
                  ⟨fun h => hw12 (hw_col_inj w1 w2 hw10 hw20 hw1n1 hw2n1 hcw1S h),
                   fun h => hw13 (hw_col_inj w1 w3 hw10 hw30 hw1n1 hw3n1 hcw1S h)⟩),
                card_pair (fun h => hw23 (hw_col_inj w2 w3 hw20 hw30 hw2n1 hw3n1 hcw2S h)), hS3])).symm
          rw [hS_w, mem_insert, mem_insert, mem_singleton] at hcx1S
          rcases hcx1S with h1 | h2 | h3
          · exact hcxw1 h1
          · exact hcxw2 (hx12 ▸ h2)
          · exact hcxw3 (hx13 ▸ h3)
        · rcases h23s with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx13 (hx12.trans h)
          · exact hw12 (h.trans hw13.symm).symm
        · rcases h23s with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx12 (hx13.trans h.symm)
          · exact hw13 (hw12.trans h)
        · have hx23 : x2 ≠ x3 := h23s.elim (fun h => absurd (hw12.symm.trans hw13) h.2) (fun h => h.2)
          have hS_x : S = {H.colOf x1, H.colOf x2, H.colOf x3} := (eq_of_subset_of_card_le
            (insert_subset hcx1S (insert_subset hcx2S (singleton_subset_iff.mpr hcx3S)))
            (by rw [card_insert_of_notMem (by simp [hcol_inj_t1 x1 hx1t1 x2 hx2t1 hx12, hcol_inj_t1 x1 hx1t1 x3 hx3t1 hx13]),
                card_pair (hcol_inj_t1 x2 hx2t1 x3 hx3t1 hx23), hS3])).symm
          rw [hS_x, mem_insert, mem_insert, mem_singleton] at hcw1S
          rcases hcw1S with h1 | h2 | h3
          · exact hcxw1 h1.symm
          · exact hcxw2 (hw12 ▸ h2.symm)
          · exact hcxw3 (hw13 ▸ h3.symm)
  exact ⟨hML_le3, hstar_clash, hML3_MR_le1⟩

set_option maxHeartbeats 800000 in
/-- Branch 3 (`no K3`, `no F4`, `|T| = 7`, `|P| ≥ 6`): there ALWAYS exists a valid pair `(t1, t2)`
(`Disjoint t1 t2` AND `(H.avail t1 ∩ H.avail t2).Nonempty`)! -/
lemma exists_valid_pair_of_no_K3_no_F4 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card)
    (hnoK3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 2)
    (hnoF4 : ∀ c1 c2 : Fin 6, c1 ≠ c2 → (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3) :
    ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 ∧ Disjoint t1 t2 ∧ (H.avail t1 ∩ H.avail t2).Nonempty := by
  by_contra hnovp
  push Not at hnovp
  -- Every disjoint pair in T has complementary hits!
  have hcomp_of_disj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint u v → H.hit v = Finset.univ \ H.hit u := by
    intro u hu v hv huv hdisj
    have hem : H.avail u ∩ H.avail v = ∅ := hnovp u hu v hv huv hdisj
    have hdisj_av : Disjoint (H.avail u) (H.avail v) := disjoint_iff_inter_eq_empty.mpr hem
    have hsub : Finset.univ \ H.hit u ⊆ H.hit v := fun c hc => by
      by_contra hnot
      exact disjoint_left.mp hdisj_av hc (mem_sdiff.mpr ⟨mem_univ c, hnot⟩)
    have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hu
    have hv' : v ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact hv
    exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      H.hit_card_eq_three hlin hb3 u hu', H.hit_card_eq_three hlin hb3 v hv'])).symm
  have hcompat : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (u ∩ v).Nonempty ∨ H.hit v = Finset.univ \ H.hit u := fun u hu v hv huv => by
    by_cases hd : Disjoint u v
    · exact Or.inr (hcomp_of_disj u hu v hv huv hd)
    · exact Or.inl (not_disjoint_iff_nonempty_inter.mp hd)
  obtain ⟨t1, ht1, t2, ht2, ht12, hdisj12⟩ := exists_disj_pair_of_P_ge6 hL3 hlin hb3 H T hT_def hT7 hP_ge6
  let S := H.hit t1
  let Sc := Finset.univ \ S
  have hhit_t2 : H.hit t2 = Sc := hcomp_of_disj t1 ht1 t2 ht2 ht12 hdisj12
  have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht1
  have ht2' : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht2
  have hS3 : S.card = 3 := H.hit_card_eq_three hlin hb3 t1 ht1'
  have hSc3 : Sc.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS3]
  have ht1_3 : t1.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1; have := hb3 t1 ht1.1.1; omega
  have ht2_3 : t2.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2; have := hb3 t2 ht2.1.1; omega
  have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1; exact ht1.1.1
  have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2; exact ht2.1.1
  have hv01 : H.v0 ∉ t1 := by rw [hT_def, mem_filter] at ht1; exact ht1.2
  have hv02 : H.v0 ∉ t2 := by rw [hT_def, mem_filter] at ht2; exact ht2.2
  -- Partition R = (T.erase t1).erase t2 (card 5) into A (hit = S), B (hit = Sc), M_L (|hit ∩ S| = 2), M_R (|hit ∩ S| = 1)!
  let R := (T.erase t1).erase t2
  have hR5 : R.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2⟩), card_erase_of_mem ht1, hT7]
  let A := R.filter fun u => H.hit u = S
  let B := R.filter fun u => H.hit u = Sc
  let ML := R.filter fun u => (H.hit u ∩ S).card = 2
  let MR := R.filter fun u => (H.hit u ∩ S).card = 1
  have hA_le1 : A.card ≤ 1 := by
    have hsub : insert t1 A ⊆ T.filter fun t => H.hit t = S :=
      insert_subset (mem_filter.mpr ⟨ht1, rfl⟩) (fun u hu => mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hu).1).2).2, (mem_filter.mp hu).2⟩)
    have hnot : t1 ∉ A := fun h => (mem_erase.mp (mem_erase.mp (mem_filter.mp h).1).2).1 rfl
    have := (card_le_card hsub).trans (hnoK3 S); rw [card_insert_of_notMem hnot] at this; omega
  have hB_le1 : B.card ≤ 1 := by
    have hsub : insert t2 B ⊆ T.filter fun t => H.hit t = Sc :=
      insert_subset (mem_filter.mpr ⟨ht2, hhit_t2⟩) (fun u hu => mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hu).1).2).2, (mem_filter.mp hu).2⟩)
    have hnot : t2 ∉ B := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have := (card_le_card hsub).trans (hnoK3 Sc); rw [card_insert_of_notMem hnot] at this; omega
  have hR_part : A.card + B.card + ML.card + MR.card = 5 := by
    have hclass : ∀ u ∈ R, H.hit u = S ∨ H.hit u = Sc ∨ (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 := fun u hu => by
      have huT := (mem_erase.mp (mem_erase.mp hu).2).2
      have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
      have h3 := H.hit_card_eq_three hlin hb3 u hu'
      have hle : (H.hit u ∩ S).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hS3)
      by_cases h0 : (H.hit u ∩ S).card = 0
      · right; left
        have hdisj := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
        exact eq_of_subset_of_card_le (fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisj hc⟩) (by omega)
      · by_cases h3' : (H.hit u ∩ S).card = 3
        · left
          have heq := eq_of_subset_of_card_le inter_subset_left (by omega : (H.hit u).card ≤ (H.hit u ∩ S).card)
          exact eq_of_subset_of_card_le (heq ▸ inter_subset_right) (by omega)
        · omega
    have hdisj_AB : Disjoint A B := disjoint_left.mpr fun u h1 h2 => by
      have heq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
      obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < S.card)
      exact (mem_sdiff.mp (heq ▸ hc)).2 hc
    have hdisj_LR : Disjoint ML MR := disjoint_left.mpr fun u h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hdisj_AB_LR : Disjoint (A ∪ B) (ML ∪ MR) := disjoint_left.mpr fun u h1 h2 => by
      have h12 : (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 :=
        (mem_union.mp h2).elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2)
      rcases mem_union.mp h1 with hA | hB
      · rw [(mem_filter.mp hA).2, inter_self, hS3] at h12; omega
      · have hB' := (mem_filter.mp hB).2; rw [hB'] at h12; dsimp only [Sc] at h12; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h12; omega
    have hun : (A ∪ B) ∪ (ML ∪ MR) = R := by
      ext u; simp only [mem_union, A, B, ML, MR, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
      · intro hu; rcases hclass u hu with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl ⟨hu, h1⟩)
        · exact Or.inl (Or.inr ⟨hu, h2⟩)
        · exact Or.inr (Or.inl ⟨hu, h3⟩)
        · exact Or.inr (Or.inr ⟨hu, h4⟩)
    have := card_union_of_disjoint hdisj_AB_LR
    rw [card_union_of_disjoint hdisj_AB, card_union_of_disjoint hdisj_LR, hun, hR5] at this; omega
  -- Helper: every u ∈ ML ∪ MR has |u ∩ t1| = 1, |u ∩ t2| = 1, and a 3rd vertex outside t1 ∪ t2!
  have hM_inter : ∀ u ∈ ML ∪ MR, (u ∩ t1).card = 1 ∧ (u ∩ t2).card = 1 := fun u hu => by
    have huR : u ∈ R := (mem_union.mp hu).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
    have hne1 : u ≠ t1 := (mem_erase.mp (mem_erase.mp huR).2).1
    have hne2 : u ≠ t2 := (mem_erase.mp huR).1
    have h12 : (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 :=
      (mem_union.mp hu).elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2)
    have hneS : H.hit u ≠ S := fun h => by rw [h, inter_self, hS3] at h12; omega
    have hneSc : H.hit u ≠ Sc := fun h => by rw [h] at h12; dsimp only [Sc] at h12; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h12; omega
    have hi1 : (u ∩ t1).Nonempty := (hcompat t1 ht1 u huT hne1.symm).resolve_right hneSc |>.imp fun x hx => by rw [inter_comm]; exact hx
    have hi2 : (u ∩ t2).Nonempty := (hcompat t2 ht2 u huT hne2.symm).resolve_right (by rw [hhit_t2, Finset.sdiff_sdiff_eq_self (subset_univ _)]; exact hneS) |>.imp fun x hx => by rw [inter_comm]; exact hx
    have hle1 := hlin u huL t1 ht1L hne1
    have hle2 := hlin u huL t2 ht2L hne2
    exact ⟨by have := card_pos.mpr hi1; omega, by have := card_pos.mpr hi2; omega⟩
  -- Helper: any u ∈ A must intersect t1 in EXACTLY 1 vertex `v1` (and covers the 2 partners of t1 \ {v1})!
  have hA_prop : ∀ a0 ∈ A, ∃ v1 ∈ t1, a0 ∩ t1 = {v1} ∧
      ∀ u ∈ ML ∪ MR, (v1 ∈ u ∧ u ∈ MR) ∨ (v1 ∉ u ∧ u ∈ ML ∧ (H.hit u ∩ S) = S.erase (H.colOf v1)) := by
    intro a0 ha0
    have ha0R := (mem_filter.mp ha0).1; have ha0S := (mem_filter.mp ha0).2
    have ha0T := (mem_erase.mp (mem_erase.mp ha0R).2).2
    have ha0L : a0 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ha0T; exact ha0T.1.1
    have ha0ne1 : a0 ≠ t1 := (mem_erase.mp (mem_erase.mp ha0R).2).1
    have hi1 : (a0 ∩ t1).Nonempty := by
      rcases hcompat t1 ht1 a0 ha0T ha0ne1.symm with h | hcomp
      · rwa [inter_comm] at h
      · exfalso; rw [ha0S] at hcomp; obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < S.card)
        exact (mem_sdiff.mp (hcomp ▸ hc)).2 hc
    have h1 : (a0 ∩ t1).card = 1 := by have := card_pos.mpr hi1; have := hlin a0 ha0L t1 ht1L ha0ne1; omega
    obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp h1
    have hv1_a0 : v1 ∈ a0 := (mem_inter.mp (hv1_eq ▸ mem_singleton_self v1)).1
    have hv1_t1 : v1 ∈ t1 := (mem_inter.mp (hv1_eq ▸ mem_singleton_self v1)).2
    have hv1ne0 : v1 ≠ H.v0 := fun h => hv01 (h ▸ hv1_t1)
    refine ⟨v1, hv1_t1, hv1_eq, fun u hu => ?_⟩
    have huR : u ∈ R := (mem_union.mp hu).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
    have hv0u : H.v0 ∉ u := by rw [hT_def, mem_filter] at huT; exact huT.2
    have h12 : (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 :=
      (mem_union.mp hu).elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2)
    have hne_ua0 : u ≠ a0 := fun h => by rw [h, ha0S, inter_self, hS3] at h12; omega
    have hne_uSc : H.hit u ≠ Sc := fun h => by rw [h] at h12; dsimp only [Sc] at h12; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h12; omega
    -- u MUST intersect a0 (since H.hit u ≠ Sc = univ \ H.hit a0)!
    have hi_ua0 : (u ∩ a0).Nonempty := by
      rcases hcompat a0 ha0T u huT hne_ua0.symm with h | hcomp
      · rwa [inter_comm] at h
      · exact absurd (by rw [ha0S] at hcomp; exact hcomp) hne_uSc
    obtain ⟨z, hz⟩ := hi_ua0
    have hzu := (mem_inter.mp hz).1; have hza0 := (mem_inter.mp hz).2
    have hzne0 : z ≠ H.v0 := fun h => hv0u (h ▸ hzu)
    by_cases hv1u : v1 ∈ u
    · left
      -- u contains v1 ∈ t1 ∩ a0! Since |u ∩ t1| = 1, u ∩ t1 = {v1}, and u ∩ a0 = {v1} (linearity!).
      -- Every vertex x ∈ u with colOf x ∈ S lies in a0 ∪ t1 (since a0 ∪ t1 covers all 6 vertices of S!), so x = v1!
      -- Thus H.hit u ∩ S = {H.colOf v1} (card 1) => u ∈ MR!
      have hsub_1 : H.hit u ∩ S ⊆ {H.colOf v1} := fun c hc => by
        obtain ⟨x, hxu, hxc⟩ := mem_image.mp (mem_inter.mp hc).1
        have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
        have hx_in : x ∈ t1 ∨ x ∈ a0 := by
          have hcS : c ∈ S := (mem_inter.mp hc).2
          obtain ⟨y1, hy1t1, hy1c⟩ := mem_image.mp hcS
          obtain ⟨y2, hy2a0, hy2c⟩ := mem_image.mp (ha0S ▸ hcS)
          have hy1ne0 : y1 ≠ H.v0 := fun h => hv01 (h ▸ hy1t1)
          have hy2ne0 : y2 ≠ H.v0 := fun h => (by rw [hT_def, mem_filter] at ha0T; exact ha0T.2 : H.v0 ∉ a0) (h ▸ hy2a0)
          by_cases h12y : y1 = y2
          · -- y1 = y2 ∈ a0 ∩ t1 = {v1} => c = H.colOf v1!
            have hy1v : y1 = v1 := mem_singleton.mp (hv1_eq ▸ mem_inter.mpr ⟨h12y ▸ hy2a0, hy1t1⟩)
            have hce : c = H.colOf v1 := hy1c.symm.trans (congrArg H.colOf hy1v)
            by_cases hxv : x = v1
            · exact Or.inl (hxv ▸ hv1_t1)
            · exfalso
              have hsub : ({v1, x} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf v1) :=
                insert_subset (mem_inter.mpr ⟨hv1u, H.hcol_mem v1 hv1ne0⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, (hxc.trans hce) ▸ H.hcol_mem x hxne0⟩))
              have hne_st : u ≠ H.starTri (H.colOf v1) := fun h => hv0u (h ▸ H.hstar_v0 _)
              have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
              rw [card_pair (Ne.symm hxv)] at hle; omega
          · -- y1 ≠ y2 are the TWO vertices of (H.starTri c).erase H.v0, so x ∈ {y1, y2}!
            have hc2 : ((H.starTri c).erase H.v0).card = 2 := by
              have h := H.hstar_mem c; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
              rw [card_erase_of_mem (H.hstar_v0 c)]; omega
            have heq_p : (H.starTri c).erase H.v0 = {y1, y2} := (eq_of_subset_of_card_le
              (insert_subset (mem_erase.mpr ⟨hy1ne0, hy1c ▸ H.hcol_mem y1 hy1ne0⟩)
                (singleton_subset_iff.mpr (mem_erase.mpr ⟨hy2ne0, hy2c ▸ H.hcol_mem y2 hy2ne0⟩)))
              (by rw [card_pair h12y, hc2])).symm
            have hx_p : x ∈ ({y1, y2} : Finset (Fin 13)) := heq_p ▸ mem_erase.mpr ⟨hxne0, hxc ▸ H.hcol_mem x hxne0⟩
            rcases mem_insert.mp hx_p with rfl | h2'
            · exact Or.inl hy1t1
            · exact Or.inr (mem_singleton.mp h2' ▸ hy2a0)
        have hxv1 : x = v1 := by
          rcases hx_in with hxt1 | hxa0
          · by_contra hne
            have hsub : ({v1, x} : (Finset (Fin 13))) ⊆ u ∩ t1 :=
              insert_subset (mem_inter.mpr ⟨hv1u, hv1_t1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, hxt1⟩))
            have hle := (card_le_card hsub).trans (hlin u huL t1 ht1L (mem_erase.mp (mem_erase.mp huR).2).1)
            rw [card_pair (Ne.symm hne)] at hle; omega
          · by_contra hne
            have hsub : ({v1, x} : (Finset (Fin 13))) ⊆ u ∩ a0 :=
              insert_subset (mem_inter.mpr ⟨hv1u, hv1_a0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, hxa0⟩))
            have hle := (card_le_card hsub).trans (hlin u huL a0 ha0L hne_ua0)
            rw [card_pair (Ne.symm hne)] at hle; omega
        exact mem_singleton.mpr (hxc.symm.trans (congrArg H.colOf hxv1))
      have hcard1 : (H.hit u ∩ S).card = 1 := by
        have hle := (card_le_card hsub_1).trans (by rw [card_singleton])
        omega
      exact ⟨hv1u, mem_filter.mpr ⟨huR, hcard1⟩⟩
    · right
      -- v1 ∉ u! Since z ∈ u ∩ a0 and a0 ∩ t1 = {v1}, z ∉ t1! And u also has a vertex x ∈ u ∩ t1 (x ≠ v1, x ≠ z)!
      -- Both colOf z and colOf x lie in S.erase (H.colOf v1) (and are distinct by linearity with starTri)!
      -- Hence H.hit u ∩ S = S.erase (H.colOf v1) (card 2) => u ∈ ML!
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hM_inter u hu).1]; omega : 0 < (u ∩ t1).card)
      have hxu := (mem_inter.mp hx).1; have hxt1 := (mem_inter.mp hx).2
      have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
      have hx_nev1 : x ≠ v1 := fun h => hv1u (h ▸ hxu)
      have hz_nev1 : z ≠ v1 := fun h => hv1u (h ▸ hzu)
      have hxz : x ≠ z := fun h => hz_nev1 (mem_singleton.mp (hv1_eq ▸ mem_inter.mpr ⟨hza0, h ▸ hxt1⟩))
      have hcx_ne_cz : H.colOf x ≠ H.colOf z := fun heq => by
        have hsub : ({x, z} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf x) :=
          insert_subset (mem_inter.mpr ⟨hxu, H.hcol_mem x hxne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzu, heq ▸ H.hcol_mem z hzne0⟩))
        have hne_st : u ≠ H.starTri (H.colOf x) := fun h => hv0u (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hxz] at hle; omega
      have hcx_ne_cv1 : H.colOf x ≠ H.colOf v1 := fun heq => by
        have hsub : ({v1, x} : (Finset (Fin 13))) ⊆ t1 ∩ H.starTri (H.colOf v1) :=
          insert_subset (mem_inter.mpr ⟨hv1_t1, H.hcol_mem v1 hv1ne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt1, heq ▸ H.hcol_mem x hxne0⟩))
        have hne_st : t1 ≠ H.starTri (H.colOf v1) := fun h => hv01 (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin t1 ht1L _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hx_nev1.symm] at hle; omega
      have hcz_ne_cv1 : H.colOf z ≠ H.colOf v1 := fun heq => by
        have hsub : ({v1, z} : (Finset (Fin 13))) ⊆ a0 ∩ H.starTri (H.colOf v1) :=
          insert_subset (mem_inter.mpr ⟨hv1_a0, H.hcol_mem v1 hv1ne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hza0, heq ▸ H.hcol_mem z hzne0⟩))
        have hne_st : a0 ≠ H.starTri (H.colOf v1) := fun h => (by rw [hT_def, mem_filter] at ha0T; exact ha0T.2 : H.v0 ∉ a0) (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin a0 ha0L _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hz_nev1.symm] at hle; omega
      have hpair_sub : ({H.colOf x, H.colOf z} : Finset (Fin 6)) ⊆ S.erase (H.colOf v1) :=
        insert_subset (mem_erase.mpr ⟨hcx_ne_cv1, mem_image_of_mem H.colOf hxt1⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hcz_ne_cv1, ha0S ▸ mem_image_of_mem H.colOf hza0⟩))
      have hv1_hit : H.colOf v1 ∈ S := mem_image_of_mem H.colOf hv1_t1
      have hSe2 : (S.erase (H.colOf v1)).card = 2 := by rw [card_erase_of_mem hv1_hit, hS3]
      have hpair_eq : ({H.colOf x, H.colOf z} : Finset (Fin 6)) = S.erase (H.colOf v1) :=
        eq_of_subset_of_card_le hpair_sub (by rw [card_pair hcx_ne_cz, hSe2])
      have hsub_hit : S.erase (H.colOf v1) ⊆ H.hit u ∩ S := by
        rw [← hpair_eq]
        exact insert_subset (mem_inter.mpr ⟨mem_image_of_mem H.colOf hxu, mem_image_of_mem H.colOf hxt1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem H.colOf hzu, ha0S ▸ mem_image_of_mem H.colOf hza0⟩))
      have hcard2 : (H.hit u ∩ S).card = 2 := by have := card_le_card hsub_hit; omega
      have heq_hit : H.hit u ∩ S = S.erase (H.colOf v1) := (eq_of_subset_of_card_le hsub_hit (by omega)).symm
      exact ⟨hv1u, mem_filter.mpr ⟨huR, hcard2⟩, heq_hit⟩
  -- Symmetric lemma for B!
  have hB_prop : ∀ b0 ∈ B, ∃ v2 ∈ t2, b0 ∩ t2 = {v2} ∧
      ∀ u ∈ ML ∪ MR, (v2 ∈ u ∧ u ∈ ML) ∨ (v2 ∉ u ∧ u ∈ MR ∧ (H.hit u ∩ Sc) = Sc.erase (H.colOf v2)) := by
    intro b0 hb0
    -- Identical proof with t1 <-> t2, S <-> Sc, ML <-> MR!
    have hb0R := (mem_filter.mp hb0).1; have hb0Sc := (mem_filter.mp hb0).2
    have hb0T := (mem_erase.mp (mem_erase.mp hb0R).2).2
    have hb0L : b0 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hb0T; exact hb0T.1.1
    have hb0ne2 : b0 ≠ t2 := (mem_erase.mp hb0R).1
    have hi2 : (b0 ∩ t2).Nonempty := by
      rcases hcompat t2 ht2 b0 hb0T hb0ne2.symm with h | hcomp
      · rwa [inter_comm] at h
      · exfalso; rw [hb0Sc, hhit_t2, Finset.sdiff_sdiff_eq_self (subset_univ _)] at hcomp
        obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < S.card)
        exact (mem_sdiff.mp (hcomp.symm ▸ hc)).2 hc
    have h1 : (b0 ∩ t2).card = 1 := by have := card_pos.mpr hi2; have := hlin b0 hb0L t2 ht2L hb0ne2; omega
    obtain ⟨v2, hv2_eq⟩ := card_eq_one.mp h1
    have hv2_b0 : v2 ∈ b0 := (mem_inter.mp (hv2_eq ▸ mem_singleton_self v2)).1
    have hv2_t2 : v2 ∈ t2 := (mem_inter.mp (hv2_eq ▸ mem_singleton_self v2)).2
    have hv2ne0 : v2 ≠ H.v0 := fun h => hv02 (h ▸ hv2_t2)
    refine ⟨v2, hv2_t2, hv2_eq, fun u hu => ?_⟩
    have huR : u ∈ R := (mem_union.mp hu).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
    have hv0u : H.v0 ∉ u := by rw [hT_def, mem_filter] at huT; exact huT.2
    have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
    have hhit_part : (H.hit u ∩ S).card + (H.hit u ∩ Sc).card = 3 := by
      have hdisj : Disjoint (H.hit u ∩ S) (H.hit u ∩ Sc) := disjoint_left.mpr fun c h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hun : (H.hit u ∩ S) ∪ (H.hit u ∩ Sc) = H.hit u := by
        ext c; simp only [mem_union, mem_inter, Sc, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hdisj, hun, H.hit_card_eq_three hlin hb3 u hu']
    have h12 : (H.hit u ∩ S).card = 2 ∨ (H.hit u ∩ S).card = 1 :=
      (mem_union.mp hu).elim (fun h => Or.inl (mem_filter.mp h).2) (fun h => Or.inr (mem_filter.mp h).2)
    have hne_ub0 : u ≠ b0 := fun h => by rw [h, hb0Sc] at h12; dsimp only [Sc] at h12; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h12; omega
    have hne_uS : H.hit u ≠ S := fun h => by rw [h, inter_self, hS3] at h12; omega
    have hi_ub0 : (u ∩ b0).Nonempty := by
      rcases hcompat b0 hb0T u huT hne_ub0.symm with h | hcomp
      · rwa [inter_comm] at h
      · rw [hb0Sc, Finset.sdiff_sdiff_eq_self (subset_univ _)] at hcomp; exact absurd hcomp hne_uS
    obtain ⟨z, hz⟩ := hi_ub0
    have hzu := (mem_inter.mp hz).1; have hzb0 := (mem_inter.mp hz).2
    have hzne0 : z ≠ H.v0 := fun h => hv0u (h ▸ hzu)
    by_cases hv2u : v2 ∈ u
    · left
      have hsub_1 : H.hit u ∩ Sc ⊆ {H.colOf v2} := fun c hc => by
        obtain ⟨x, hxu, hxc⟩ := mem_image.mp (mem_inter.mp hc).1
        have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
        have hx_in : x ∈ t2 ∨ x ∈ b0 := by
          have hcSc : c ∈ Sc := (mem_inter.mp hc).2
          obtain ⟨y1, hy1t2, hy1c⟩ := mem_image.mp (hhit_t2 ▸ hcSc)
          obtain ⟨y2, hy2b0, hy2c⟩ := mem_image.mp (hb0Sc ▸ hcSc)
          have hy1ne0 : y1 ≠ H.v0 := fun h => hv02 (h ▸ hy1t2)
          have hy2ne0 : y2 ≠ H.v0 := fun h => (by rw [hT_def, mem_filter] at hb0T; exact hb0T.2 : H.v0 ∉ b0) (h ▸ hy2b0)
          by_cases h12y : y1 = y2
          · have hy1v : y1 = v2 := mem_singleton.mp (hv2_eq ▸ mem_inter.mpr ⟨h12y ▸ hy2b0, hy1t2⟩)
            have hce : c = H.colOf v2 := hy1c.symm.trans (congrArg H.colOf hy1v)
            by_cases hxv : x = v2
            · exact Or.inl (hxv ▸ hv2_t2)
            · exfalso
              have hsub : ({v2, x} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf v2) :=
                insert_subset (mem_inter.mpr ⟨hv2u, H.hcol_mem v2 hv2ne0⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, (hxc.trans hce) ▸ H.hcol_mem x hxne0⟩))
              have hne_st : u ≠ H.starTri (H.colOf v2) := fun h => hv0u (h ▸ H.hstar_v0 _)
              have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
              rw [card_pair (Ne.symm hxv)] at hle; omega
          · have hc2 : ((H.starTri c).erase H.v0).card = 2 := by
              have h := H.hstar_mem c; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
              rw [card_erase_of_mem (H.hstar_v0 c)]; omega
            have heq_p : (H.starTri c).erase H.v0 = {y1, y2} := (eq_of_subset_of_card_le
              (insert_subset (mem_erase.mpr ⟨hy1ne0, hy1c ▸ H.hcol_mem y1 hy1ne0⟩)
                (singleton_subset_iff.mpr (mem_erase.mpr ⟨hy2ne0, hy2c ▸ H.hcol_mem y2 hy2ne0⟩)))
              (by rw [card_pair h12y, hc2])).symm
            have hx_p : x ∈ ({y1, y2} : Finset (Fin 13)) := heq_p ▸ mem_erase.mpr ⟨hxne0, hxc ▸ H.hcol_mem x hxne0⟩
            rcases mem_insert.mp hx_p with rfl | h2'
            · exact Or.inl hy1t2
            · exact Or.inr (mem_singleton.mp h2' ▸ hy2b0)
        have hxv2 : x = v2 := by
          rcases hx_in with hxt2 | hxb0
          · by_contra hne
            have hsub : ({v2, x} : (Finset (Fin 13))) ⊆ u ∩ t2 :=
              insert_subset (mem_inter.mpr ⟨hv2u, hv2_t2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, hxt2⟩))
            have hle := (card_le_card hsub).trans (hlin u huL t2 ht2L (mem_erase.mp huR).1)
            rw [card_pair (Ne.symm hne)] at hle; omega
          · by_contra hne
            have hsub : ({v2, x} : (Finset (Fin 13))) ⊆ u ∩ b0 :=
              insert_subset (mem_inter.mpr ⟨hv2u, hv2_b0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxu, hxb0⟩))
            have hle := (card_le_card hsub).trans (hlin u huL b0 hb0L hne_ub0)
            rw [card_pair (Ne.symm hne)] at hle; omega
        exact mem_singleton.mpr (hxc.symm.trans (congrArg H.colOf hxv2))
      have hcard1 : (H.hit u ∩ Sc).card ≤ 1 := (card_le_card hsub_1).trans (by rw [card_singleton])
      exact ⟨hv2u, mem_filter.mpr ⟨huR, by omega⟩⟩
    · right
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hM_inter u hu).2]; omega : 0 < (u ∩ t2).card)
      have hxu := (mem_inter.mp hx).1; have hxt2 := (mem_inter.mp hx).2
      have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
      have hx_nev2 : x ≠ v2 := fun h => hv2u (h ▸ hxu)
      have hz_nev2 : z ≠ v2 := fun h => hv2u (h ▸ hzu)
      have hxz : x ≠ z := fun h => hz_nev2 (mem_singleton.mp (hv2_eq ▸ mem_inter.mpr ⟨hzb0, h ▸ hxt2⟩))
      have hcx_ne_cz : H.colOf x ≠ H.colOf z := fun heq => by
        have hsub : ({x, z} : (Finset (Fin 13))) ⊆ u ∩ H.starTri (H.colOf x) :=
          insert_subset (mem_inter.mpr ⟨hxu, H.hcol_mem x hxne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzu, heq ▸ H.hcol_mem z hzne0⟩))
        have hne_st : u ≠ H.starTri (H.colOf x) := fun h => hv0u (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin u huL _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hxz] at hle; omega
      have hcx_ne_cv2 : H.colOf x ≠ H.colOf v2 := fun heq => by
        have hsub : ({v2, x} : (Finset (Fin 13))) ⊆ t2 ∩ H.starTri (H.colOf v2) :=
          insert_subset (mem_inter.mpr ⟨hv2_t2, H.hcol_mem v2 hv2ne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt2, heq ▸ H.hcol_mem x hxne0⟩))
        have hne_st : t2 ≠ H.starTri (H.colOf v2) := fun h => hv02 (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin t2 ht2L _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hx_nev2.symm] at hle; omega
      have hcz_ne_cv2 : H.colOf z ≠ H.colOf v2 := fun heq => by
        have hsub : ({v2, z} : (Finset (Fin 13))) ⊆ b0 ∩ H.starTri (H.colOf v2) :=
          insert_subset (mem_inter.mpr ⟨hv2_b0, H.hcol_mem v2 hv2ne0⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzb0, heq ▸ H.hcol_mem z hzne0⟩))
        have hne_st : b0 ≠ H.starTri (H.colOf v2) := fun h => (by rw [hT_def, mem_filter] at hb0T; exact hb0T.2 : H.v0 ∉ b0) (h ▸ H.hstar_v0 _)
        have hle := (card_le_card hsub).trans (hlin b0 hb0L _ (mem_filter.mp (H.hstar_mem _)).1 hne_st)
        rw [card_pair hz_nev2.symm] at hle; omega
      have hpair_sub : ({H.colOf x, H.colOf z} : Finset (Fin 6)) ⊆ Sc.erase (H.colOf v2) :=
        insert_subset (mem_erase.mpr ⟨hcx_ne_cv2, hhit_t2 ▸ mem_image_of_mem H.colOf hxt2⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨hcz_ne_cv2, hb0Sc ▸ mem_image_of_mem H.colOf hzb0⟩))
      have hv2_hit : H.colOf v2 ∈ Sc := hhit_t2 ▸ (mem_image_of_mem H.colOf hv2_t2 : H.colOf v2 ∈ H.hit t2)
      have hSe2 : (Sc.erase (H.colOf v2)).card = 2 := by rw [card_erase_of_mem hv2_hit, hSc3]
      have hpair_eq : ({H.colOf x, H.colOf z} : Finset (Fin 6)) = Sc.erase (H.colOf v2) :=
        eq_of_subset_of_card_le hpair_sub (by rw [card_pair hcx_ne_cz, hSe2])
      have hsub_hit : Sc.erase (H.colOf v2) ⊆ H.hit u ∩ Sc := by
        rw [← hpair_eq]
        exact insert_subset (mem_inter.mpr ⟨mem_image_of_mem H.colOf hxu, hhit_t2 ▸ mem_image_of_mem H.colOf hxt2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem H.colOf hzu, hb0Sc ▸ mem_image_of_mem H.colOf hzb0⟩))
      have hcard2 : (H.hit u ∩ Sc).card = 2 := by have := card_le_card hsub_hit; omega
      have heq_hit : H.hit u ∩ Sc = Sc.erase (H.colOf v2) := (eq_of_subset_of_card_le hsub_hit (by omega)).symm
      exact ⟨hv2u, mem_filter.mpr ⟨huR, by omega⟩, heq_hit⟩
  -- Helper: if A.card = 1 then ML.card <= 1 (else {t1, a0} + 2 of ML = F4 on S.erase (colOf v1)!)
  have hML_le1_of_A : A.card = 1 → ML.card ≤ 1 := fun hA1 => by
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨v1, hv1_t1, _, hprop⟩ := hA_prop a0 ha0
    have hv1_hit : H.colOf v1 ∈ S := mem_image_of_mem H.colOf hv1_t1
    have h2 : (S.erase (H.colOf v1)).card = 2 := by rw [card_erase_of_mem hv1_hit, hS3]
    obtain ⟨c1, c2, hc12, hceq⟩ := card_eq_two.mp h2
    have hsub : insert t1 (insert a0 ML) ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
      have hc1S : c1 ∈ S := (mem_erase.mp (hceq ▸ mem_insert_self c1 {c2})).2
      have hc2S : c2 ∈ S := (mem_erase.mp (hceq ▸ mem_insert_of_mem (mem_singleton_self c2))).2
      rcases mem_insert.mp ht with rfl | h'
      · exact mem_filter.mpr ⟨ht1, hc1S, hc2S⟩
      · rcases mem_insert.mp h' with rfl | huML
        · exact mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ha0).1).2).2,
            (mem_filter.mp ha0).2.symm ▸ hc1S, (mem_filter.mp ha0).2.symm ▸ hc2S⟩
        · have huR := (mem_filter.mp huML).1
          have huT := (mem_erase.mp (mem_erase.mp huR).2).2
          rcases hprop t (mem_union_left _ huML) with ⟨_, huMR⟩ | ⟨_, _, hhit_eq⟩
          · exfalso; have := (mem_filter.mp huML).2; have := (mem_filter.mp huMR).2; omega
          · rw [hceq] at hhit_eq
            exact mem_filter.mpr ⟨huT, (mem_inter.mp (hhit_eq.symm ▸ mem_insert_self c1 {c2})).1,
              (mem_inter.mp (hhit_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2))).1⟩
    have ht1_not : t1 ∉ insert a0 ML := fun h => by
      rcases mem_insert.mp h with h1 | h2
      · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp ha0).1).2).1 h1.symm
      · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).1 rfl
    have ha0_not : a0 ∉ ML := fun h => by have h1 := (mem_filter.mp ha0).2; have h2 := (mem_filter.mp h).2; rw [h1, inter_self, hS3] at h2; omega
    have hle := (card_le_card hsub).trans (hnoF4 c1 c2 hc12)
    rw [card_insert_of_notMem ht1_not, card_insert_of_notMem ha0_not] at hle; omega
  -- Symmetric: if B.card = 1 then MR.card <= 1!
  have hMR_le1_of_B : B.card = 1 → MR.card ≤ 1 := fun hB1 => by
    obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨v2, hv2_t2, _, hprop⟩ := hB_prop b0 hb0
    have hv2_hit : H.colOf v2 ∈ Sc := hhit_t2 ▸ (mem_image_of_mem H.colOf hv2_t2 : H.colOf v2 ∈ H.hit t2)
    have h2 : (Sc.erase (H.colOf v2)).card = 2 := by rw [card_erase_of_mem hv2_hit, hSc3]
    obtain ⟨c1, c2, hc12, hceq⟩ := card_eq_two.mp h2
    have hsub : insert t2 (insert b0 MR) ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
      have hc1Sc : c1 ∈ Sc := (mem_erase.mp (hceq ▸ mem_insert_self c1 {c2})).2
      have hc2Sc : c2 ∈ Sc := (mem_erase.mp (hceq ▸ mem_insert_of_mem (mem_singleton_self c2))).2
      rcases mem_insert.mp ht with rfl | h'
      · exact mem_filter.mpr ⟨ht2, hhit_t2.symm ▸ hc1Sc, hhit_t2.symm ▸ hc2Sc⟩
      · rcases mem_insert.mp h' with rfl | huMR
        · exact mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hb0).1).2).2,
            (mem_filter.mp hb0).2.symm ▸ hc1Sc, (mem_filter.mp hb0).2.symm ▸ hc2Sc⟩
        · have huR := (mem_filter.mp huMR).1
          have huT := (mem_erase.mp (mem_erase.mp huR).2).2
          rcases hprop t (mem_union_right _ huMR) with ⟨_, huML⟩ | ⟨_, _, hhit_eq⟩
          · exfalso; have := (mem_filter.mp huML).2; have := (mem_filter.mp huMR).2; omega
          · rw [hceq] at hhit_eq
            exact mem_filter.mpr ⟨huT, (mem_inter.mp (hhit_eq.symm ▸ mem_insert_self c1 {c2})).1,
              (mem_inter.mp (hhit_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2))).1⟩
    have ht2_not : t2 ∉ insert b0 MR := fun h => by
      rcases mem_insert.mp h with h1 | h2
      · exact (mem_erase.mp (mem_filter.mp hb0).1).1 h1.symm
      · exact (mem_erase.mp (mem_filter.mp h2).1).1 rfl
    have hb0_not : b0 ∉ MR := fun h => by have h1 := (mem_filter.mp hb0).2; have h2 := (mem_filter.mp h).2; rw [h1] at h2; dsimp only [Sc] at h2; rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left, card_empty] at h2; omega
    have hle := (card_le_card hsub).trans (hnoF4 c1 c2 hc12)
    rw [card_insert_of_notMem ht2_not, card_insert_of_notMem hb0_not] at hle; omega
  -- Check (A.card, B.card):
  -- If A.card = 1 ∧ B.card = 1: ML.card <= 1 ∧ MR.card <= 1 => A+B+ML+MR <= 4 < 5! DONE!
  by_cases hAB11 : A.card = 1 ∧ B.card = 1
  · have := hML_le1_of_A hAB11.1; have := hMR_le1_of_B hAB11.2; omega
  -- Apply ml_card_le3_and_clash to BOTH (t1, t2) and (t2, t1)!
  have hhit_t1 : H.hit t1 = Finset.univ \ H.hit t2 := by rw [hhit_t2, Finset.sdiff_sdiff_eq_self (subset_univ _)]
  have hR_comm : (T.erase t2).erase t1 = R := Finset.erase_right_comm
  have hMR_eq : ((T.erase t2).erase t1).filter (fun u => (H.hit u ∩ H.hit t2).card = 2) = MR := by
    rw [hR_comm]; ext u; simp only [MR, mem_filter]; refine and_congr_right fun huR => ?_
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
    have hdisj : Disjoint (H.hit u ∩ S) (H.hit u ∩ Sc) := disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : (H.hit u ∩ S) ∪ (H.hit u ∩ Sc) = H.hit u := by ext c; simp only [mem_union, mem_inter, Sc, mem_sdiff, mem_univ, true_and]; tauto
    have hsum : (H.hit u ∩ S).card + (H.hit u ∩ Sc).card = 3 := by
      rw [← card_union_of_disjoint hdisj, hun, H.hit_card_eq_three hlin hb3 u hu']
    rw [hhit_t2]; omega
  have hML_eq : ((T.erase t2).erase t1).filter (fun u => (H.hit u ∩ H.hit t2).card = 1) = ML := by
    rw [hR_comm]; ext u; simp only [ML, mem_filter]; refine and_congr_right fun huR => ?_
    have huT := (mem_erase.mp (mem_erase.mp huR).2).2
    have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
    have hdisj : Disjoint (H.hit u ∩ S) (H.hit u ∩ Sc) := disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : (H.hit u ∩ S) ∪ (H.hit u ∩ Sc) = H.hit u := by ext c; simp only [mem_union, mem_inter, Sc, mem_sdiff, mem_univ, true_and]; tauto
    have hsum : (H.hit u ∩ S).card + (H.hit u ∩ Sc).card = 3 := by
      rw [← card_union_of_disjoint hdisj, hun, H.hit_card_eq_three hlin hb3 u hu']
    rw [hhit_t2]; omega
  obtain ⟨hML_le3, hML_star, hML3_MR1⟩ := ml_card_le3_and_clash hL3 hlin hb3 H T hT_def hcompat t1 t2 ht1 ht2 ht12 hdisj12 hhit_t2 ML MR rfl rfl
  obtain ⟨hMR_le3_raw, hMR_star_raw, hMR3_ML1_raw⟩ := ml_card_le3_and_clash hL3 hlin hb3 H T hT_def hcompat t2 t1 ht2 ht1 ht12.symm hdisj12.symm hhit_t1 MR ML hMR_eq.symm hML_eq.symm
  by_cases hA1 : A.card = 1
  · have hML1 := hML_le1_of_A hA1
    have hB0 : B.card = 0 := by omega
    have hMR3 : MR.card = 3 := by omega
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨v1, hv1_t1, _, hprop⟩ := hA_prop a0 ha0
    have hall_v1 : ∀ u ∈ MR, v1 ∈ u := fun u hu => by
      rcases hprop u (mem_union_right _ hu) with ⟨hv1, _⟩ | ⟨_, huML, _⟩
      · exact hv1
      · exfalso; have := (mem_filter.mp hu).2; have := (mem_filter.mp huML).2; omega
    have hML0 := hMR_star_raw hMR3 ⟨v1, hv1_t1, hall_v1⟩
    omega
  · by_cases hB1 : B.card = 1
    · have hMR1 := hMR_le1_of_B hB1
      have hA0 : A.card = 0 := by omega
      have hML3 : ML.card = 3 := by omega
      obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
      obtain ⟨v2, hv2_t2, _, hprop⟩ := hB_prop b0 hb0
      have hall_v2 : ∀ u ∈ ML, v2 ∈ u := fun u hu => by
        rcases hprop u (mem_union_left _ hu) with ⟨hv2, _⟩ | ⟨_, huMR, _⟩
        · exact hv2
        · exfalso; have := (mem_filter.mp hu).2; have := (mem_filter.mp huMR).2; omega
      have hMR0 := hML_star hML3 ⟨v2, hv2_t2, hall_v2⟩
      omega
    · have hA0 : A.card = 0 := by omega
      have hB0 : B.card = 0 := by omega
      by_cases hML3 : ML.card = 3
      · have := hML3_MR1 hML3; omega
      · by_cases hMR3 : MR.card = 3
        · have := hMR3_ML1_raw hMR3; omega
        · omega

set_option maxHeartbeats 800000 in
/-- Branch 2 (`no K3`, `∃ F4(c1, c2)`, `|T| = 7`, `|P| ≥ 6`): there ALWAYS exists a valid pair `(t1, t2)`
with `t1 ∈ F4(c1, c2)`, `t2 ∈ T`, `Disjoint t1 t2`, and `(H.avail t1 ∩ H.avail t2).Nonempty`! -/
lemma exists_valid_pair_of_F4 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card)
    (hnoK3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 2)
    (c1 c2 : Fin 6) (h12 : c1 ≠ c2)
    (hF4 : (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card = 4) :
    ∃ t1 ∈ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t,
      ∃ t2 ∈ T, t1 ≠ t2 ∧ Disjoint t1 t2 ∧ (H.avail t1 ∩ H.avail t2).Nonempty := by
  let F4 := T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t
  -- Easy case: F4 itself has a disjoint pair (t1, t2)! Since c1 ∈ H.hit t1 ∩ H.hit t2, avail t1 ∩ avail t2 is nonempty!
  by_cases hdisj_in : ∃ t1 ∈ F4, ∃ t2 ∈ F4, t1 ≠ t2 ∧ Disjoint t1 t2
  · obtain ⟨t1, ht1, t2, ht2, hne, hd⟩ := hdisj_in
    have ht1T := (mem_filter.mp ht1).1; have ht2T := (mem_filter.mp ht2).1
    have ht1' : t1 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht1T
    have ht2' : t2 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht2T
    have hav : (H.avail t1 ∩ H.avail t2).Nonempty := by
      have hpos : 1 ≤ (H.hit t1 ∩ H.hit t2).card := card_pos.mpr ⟨c1, mem_inter.mpr ⟨(mem_filter.mp ht1).2.1, (mem_filter.mp ht2).2.1⟩⟩
      have hun_le5 : (H.hit t1 ∪ H.hit t2).card ≤ 5 := by
        have := card_union_add_card_inter (H.hit t1) (H.hit t2)
        rw [H.hit_card_eq_three hlin hb3 t1 ht1', H.hit_card_eq_three hlin hb3 t2 ht2'] at this; omega
      have heq : H.avail t1 ∩ H.avail t2 = Finset.univ \ (H.hit t1 ∪ H.hit t2) := by
        ext c; simp only [H1Star.avail, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]; tauto
      rw [heq]; exact card_pos.mp (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
    exact ⟨t1, ht1, t2, ht2T, hne, hd, hav⟩
  · -- F4 is a 4-clique!
    push Not at hdisj_in
    have hclq : ∀ t1 ∈ F4, ∀ t2 ∈ F4, t1 ≠ t2 → (t1 ∩ t2).Nonempty := fun t1 h1 t2 h2 hne =>
      not_disjoint_iff_nonempty_inter.mp (hdisj_in t1 h1 t2 h2 hne)
    -- Let (starTri c1).erase v0 = {a1, a2} and (starTri c2).erase v0 = {b1, b2}!
    have hst1_2 : ((H.starTri c1).erase H.v0).card = 2 := by
      have h := H.hstar_mem c1; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
      rw [card_erase_of_mem (H.hstar_v0 c1)]; omega
    have hst2_2 : ((H.starTri c2).erase H.v0).card = 2 := by
      have h := H.hstar_mem c2; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
      rw [card_erase_of_mem (H.hstar_v0 c2)]; omega
    obtain ⟨a1, a2, ha12, ha_eq⟩ := card_eq_two.mp hst1_2
    obtain ⟨b1, b2, hb12, hb_eq⟩ := card_eq_two.mp hst2_2
    have ha1_m : a1 ∈ (H.starTri c1).erase H.v0 := ha_eq ▸ mem_insert_self a1 {a2}
    have ha2_m : a2 ∈ (H.starTri c1).erase H.v0 := ha_eq ▸ mem_insert_of_mem (mem_singleton_self a2)
    have hb1_m : b1 ∈ (H.starTri c2).erase H.v0 := hb_eq ▸ mem_insert_self b1 {b2}
    have hb2_m : b2 ∈ (H.starTri c2).erase H.v0 := hb_eq ▸ mem_insert_of_mem (mem_singleton_self b2)
    have ha1_col : H.colOf a1 = c1 := H.hcol_unique a1 (mem_erase.mp ha1_m).1 c1 (mem_erase.mp ha1_m).2
    have ha2_col : H.colOf a2 = c1 := H.hcol_unique a2 (mem_erase.mp ha2_m).1 c1 (mem_erase.mp ha2_m).2
    have hb1_col : H.colOf b1 = c2 := H.hcol_unique b1 (mem_erase.mp hb1_m).1 c2 (mem_erase.mp hb1_m).2
    have hb2_col : H.colOf b2 = c2 := H.hcol_unique b2 (mem_erase.mp hb2_m).1 c2 (mem_erase.mp hb2_m).2
    have hab_ne : ∀ a ∈ ({a1, a2} : Finset (Fin 13)), ∀ b ∈ ({b1, b2} : Finset (Fin 13)), a ≠ b := fun a ha b hb heq => by
      have hca : H.colOf a = c1 := by rcases mem_insert.mp ha with rfl | h; exact ha1_col; rw [mem_singleton.mp h]; exact ha2_col
      have hcb : H.colOf b = c2 := by rcases mem_insert.mp hb with rfl | h; exact hb1_col; rw [mem_singleton.mp h]; exact hb2_col
      exact h12 (hca.symm.trans (heq ▸ hcb))
    -- Every t ∈ F4 maps injectively to its unique pair (a, b) ∈ {a1, a2} × {b1, b2} (card 4), so ALL 4 pairs occur!
    have hF4_pair : ∀ t ∈ F4, ∃ a ∈ ({a1, a2} : Finset (Fin 13)), ∃ b ∈ ({b1, b2} : Finset (Fin 13)), a ∈ t ∧ b ∈ t := fun t ht => by
      have htT := (mem_filter.mp ht).1
      have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at htT; exact htT.2
      obtain ⟨a, hat, hac⟩ := mem_image.mp (mem_filter.mp ht).2.1
      obtain ⟨b, hbt, hbc⟩ := mem_image.mp (mem_filter.mp ht).2.2
      have hae : a ∈ ({a1, a2} : Finset (Fin 13)) := ha_eq ▸ mem_erase.mpr ⟨fun h => hv0t (h ▸ hat), hac ▸ H.hcol_mem a (fun h => hv0t (h ▸ hat))⟩
      have hbe : b ∈ ({b1, b2} : Finset (Fin 13)) := hb_eq ▸ mem_erase.mpr ⟨fun h => hv0t (h ▸ hbt), hbc ▸ H.hcol_mem b (fun h => hv0t (h ▸ hbt))⟩
      exact ⟨a, hae, b, hbe, hat, hbt⟩
    have hex_pair : ∀ a ∈ ({a1, a2} : Finset (Fin 13)), ∀ b ∈ ({b1, b2} : Finset (Fin 13)), ∃ t ∈ F4, a ∈ t ∧ b ∈ t := by
      let P4 := ({a1, a2} : Finset (Fin 13)) ×ˢ ({b1, b2} : Finset (Fin 13))
      have hP4_card : P4.card = 4 := by rw [card_product, card_pair ha12, card_pair hb12]
      let g : (Finset (Fin 13)) → Fin 13 × Fin 13 := fun t =>
        if h : t ∈ F4 then ((hF4_pair t h).choose, (hF4_pair t h).choose_spec.2.choose) else (a1, b1)
      have hg_sub : F4.image g ⊆ P4 := fun p hp => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
        dsimp only [g]; rw [dif_pos ht]
        exact mem_product.mpr ⟨(hF4_pair t ht).choose_spec.1, (hF4_pair t ht).choose_spec.2.choose_spec.1⟩
      have hg_inj : Set.InjOn g ↑F4 := fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ F4 := mem_coe.mp h1; have h2' : t2 ∈ F4 := mem_coe.mp h2
        dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        have he1 : (hF4_pair t1 h1').choose = (hF4_pair t2 h2').choose := congrArg Prod.fst heq
        have he2 : (hF4_pair t1 h1').choose_spec.2.choose = (hF4_pair t2 h2').choose_spec.2.choose := congrArg Prod.snd heq
        by_contra hne
        have ht1T := (mem_filter.mp h1').1; have ht2T := (mem_filter.mp h2').1
        have ht1L : t1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht1T; exact ht1T.1.1
        have ht2L : t2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht2T; exact ht2T.1.1
        have hsub : ({(hF4_pair t1 h1').choose, (hF4_pair t1 h1').choose_spec.2.choose} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨(hF4_pair t1 h1').choose_spec.2.choose_spec.2.1, he1.symm ▸ (hF4_pair t2 h2').choose_spec.2.choose_spec.2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hF4_pair t1 h1').choose_spec.2.choose_spec.2.2, he2.symm ▸ (hF4_pair t2 h2').choose_spec.2.choose_spec.2.2⟩))
        have hle := (card_le_card hsub).trans (hlin t1 ht1L t2 ht2L hne)
        rw [card_pair (hab_ne _ (hF4_pair t1 h1').choose_spec.1 _ (hF4_pair t1 h1').choose_spec.2.choose_spec.1)] at hle; omega
      have hg_eq : F4.image g = P4 := eq_of_subset_of_card_le hg_sub (by rw [card_image_of_injOn hg_inj, hF4, hP4_card])
      intro a ha b hb
      have hp4 : (a, b) ∈ P4 := mem_product.mpr ⟨ha, hb⟩
      obtain ⟨t, ht, hgt⟩ := mem_image.mp (hg_eq.symm ▸ hp4)
      dsimp only [g] at hgt; rw [dif_pos ht] at hgt
      have h1 : (hF4_pair t ht).choose = a := congrArg Prod.fst hgt
      have h2 : (hF4_pair t ht).choose_spec.2.choose = b := congrArg Prod.snd hgt
      exact ⟨t, ht, h1 ▸ (hF4_pair t ht).choose_spec.2.choose_spec.2.1, h2 ▸ (hF4_pair t ht).choose_spec.2.choose_spec.2.2⟩
    obtain ⟨t11, ht11, ha1_11, hb1_11⟩ := hex_pair a1 (mem_insert_self _ _) b1 (mem_insert_self _ _)
    obtain ⟨t12, ht12, ha1_12, hb2_12⟩ := hex_pair a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨t21, ht21, ha2_21, hb1_21⟩ := hex_pair a2 (mem_insert_of_mem (mem_singleton_self _)) b1 (mem_insert_self _ _)
    obtain ⟨t22, ht22, ha2_22, hb2_22⟩ := hex_pair a2 (mem_insert_of_mem (mem_singleton_self _)) b2 (mem_insert_of_mem (mem_singleton_self _))
    -- No triple of F4 can contain both a1 and a2 (or both b1 and b2) since they have the same color!
    have hnot_same_col : ∀ t ∈ T, ∀ x y : Fin 13, x ∈ t → y ∈ t → x ≠ y → H.colOf x ≠ H.colOf y := fun t ht x y hxt hyt hxy heq => by
      have hv0t : H.v0 ∉ t := by rw [hT_def, mem_filter] at ht; exact ht.2
      have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; exact ht.1.1
      have hsub : ({x, y} : (Finset (Fin 13))) ⊆ t ∩ H.starTri (H.colOf x) :=
        insert_subset (mem_inter.mpr ⟨hxt, H.hcol_mem x (fun h => hv0t (h ▸ hxt))⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyt, heq ▸ H.hcol_mem y (fun h => hv0t (h ▸ hyt))⟩))
      have hle := (card_le_card hsub).trans (hlin t htL _ (mem_filter.mp (H.hstar_mem _)).1 (fun h => hv0t (h ▸ H.hstar_v0 _)))
      rw [card_pair hxy] at hle; omega
    have h11_ne_22 : t11 ≠ t22 := fun h => hnot_same_col t11 (mem_filter.mp ht11).1 a1 a2 ha1_11 (h ▸ ha2_22) ha12 (ha1_col.trans ha2_col.symm)
    have h12_ne_21 : t12 ≠ t21 := fun h => hnot_same_col t12 (mem_filter.mp ht12).1 a1 a2 ha1_12 (h ▸ ha2_21) ha12 (ha1_col.trans ha2_col.symm)
    have h11_ne_12 : t11 ≠ t12 := fun h => hnot_same_col t11 (mem_filter.mp ht11).1 b1 b2 hb1_11 (h ▸ hb2_12) hb12 (hb1_col.trans hb2_col.symm)
    have h11_ne_21 : t11 ≠ t21 := fun h => hnot_same_col t11 (mem_filter.mp ht11).1 a1 a2 ha1_11 (h ▸ ha2_21) ha12 (ha1_col.trans ha2_col.symm)
    have h12_ne_22 : t12 ≠ t22 := fun h => hnot_same_col t12 (mem_filter.mp ht12).1 a1 a2 ha1_12 (h ▸ ha2_22) ha12 (ha1_col.trans ha2_col.symm)
    have h21_ne_22 : t21 ≠ t22 := fun h => hnot_same_col t21 (mem_filter.mp ht21).1 b1 b2 hb1_21 (h ▸ hb2_22) hb12 (hb1_col.trans hb2_col.symm)
    -- Common vertices z1 ∈ t11 ∩ t22 and z2 ∈ t12 ∩ t21!
    obtain ⟨z1, hz1⟩ := hclq t11 ht11 t22 ht22 h11_ne_22
    obtain ⟨z2, hz2⟩ := hclq t12 ht12 t21 ht21 h12_ne_21
    have hz1_11 := (mem_inter.mp hz1).1; have hz1_22 := (mem_inter.mp hz1).2
    have hz2_12 := (mem_inter.mp hz2).1; have hz2_21 := (mem_inter.mp hz2).2
    have hz1_ne : z1 ≠ a1 ∧ z1 ≠ a2 ∧ z1 ≠ b1 ∧ z1 ≠ b2 :=
      ⟨fun h => hnot_same_col t22 (mem_filter.mp ht22).1 a1 a2 (h ▸ hz1_22) ha2_22 ha12 (ha1_col.trans ha2_col.symm),
       fun h => hnot_same_col t11 (mem_filter.mp ht11).1 a1 a2 ha1_11 (h ▸ hz1_11) ha12 (ha1_col.trans ha2_col.symm),
       fun h => hnot_same_col t22 (mem_filter.mp ht22).1 b1 b2 (h ▸ hz1_22) hb2_22 hb12 (hb1_col.trans hb2_col.symm),
       fun h => hnot_same_col t11 (mem_filter.mp ht11).1 b1 b2 hb1_11 (h ▸ hz1_11) hb12 (hb1_col.trans hb2_col.symm)⟩
    have hz2_ne : z2 ≠ a1 ∧ z2 ≠ a2 ∧ z2 ≠ b1 ∧ z2 ≠ b2 :=
      ⟨fun h => hnot_same_col t21 (mem_filter.mp ht21).1 a1 a2 (h ▸ hz2_21) ha2_21 ha12 (ha1_col.trans ha2_col.symm),
       fun h => hnot_same_col t12 (mem_filter.mp ht12).1 a1 a2 ha1_12 (h ▸ hz2_12) ha12 (ha1_col.trans ha2_col.symm),
       fun h => hnot_same_col t12 (mem_filter.mp ht12).1 b1 b2 (h ▸ hz2_12) hb2_12 hb12 (hb1_col.trans hb2_col.symm),
       fun h => hnot_same_col t21 (mem_filter.mp ht21).1 b1 b2 hb1_21 (h ▸ hz2_21) hb12 (hb1_col.trans hb2_col.symm)⟩
    have ht_eq_3 : ∀ t ∈ T, ∀ x y z : Fin 13, x ∈ t → y ∈ t → z ∈ t → x ≠ y → x ≠ z → y ≠ z → t = {x, y, z} := fun t ht x y z hx hy hz hxy hxz hyz => by
      have ht3 : t.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at ht; have := hb3 t ht.1.1; omega
      exact (eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
        (by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz, ht3])).symm
    have ht11_eq : t11 = {a1, b1, z1} := ht_eq_3 t11 (mem_filter.mp ht11).1 a1 b1 z1 ha1_11 hb1_11 hz1_11
      (hab_ne a1 (mem_insert_self _ _) b1 (mem_insert_self _ _)) hz1_ne.1.symm hz1_ne.2.2.1.symm
    have ht12_eq : t12 = {a1, b2, z2} := ht_eq_3 t12 (mem_filter.mp ht12).1 a1 b2 z2 ha1_12 hb2_12 hz2_12
      (hab_ne a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))) hz2_ne.1.symm hz2_ne.2.2.2.symm
    have ht21_eq : t21 = {a2, b1, z2} := ht_eq_3 t21 (mem_filter.mp ht21).1 a2 b1 z2 ha2_21 hb1_21 hz2_21
      (hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b1 (mem_insert_self _ _)) hz2_ne.2.1.symm hz2_ne.2.2.1.symm
    have ht22_eq : t22 = {a2, b2, z1} := ht_eq_3 t22 (mem_filter.mp ht22).1 a2 b2 z1 ha2_22 hb2_22 hz1_22
      (hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b2 (mem_insert_of_mem (mem_singleton_self _))) hz1_ne.2.1.symm hz1_ne.2.2.2.symm
    have hz12 : z1 ≠ z2 := fun h => by
      have ht11T := (mem_filter.mp ht11).1; have ht12T := (mem_filter.mp ht12).1
      have ht11L : t11 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht11T; exact ht11T.1.1
      have ht12L : t12 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at ht12T; exact ht12T.1.1
      have hsub : ({a1, z1} : (Finset (Fin 13))) ⊆ t11 ∩ t12 :=
        insert_subset (mem_inter.mpr ⟨ha1_11, ha1_12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1_11, h ▸ hz2_12⟩))
      have hle := (card_le_card hsub).trans (hlin t11 ht11L t12 ht12L h11_ne_12)
      rw [card_pair hz1_ne.1.symm] at hle; omega
    let c3 := H.colOf z1; let c4 := H.colOf z2
    have hc3_ne : c3 ≠ c1 ∧ c3 ≠ c2 :=
      ⟨fun heq => hnot_same_col t11 (mem_filter.mp ht11).1 a1 z1 ha1_11 hz1_11 hz1_ne.1.symm (ha1_col.trans heq.symm),
       fun heq => hnot_same_col t11 (mem_filter.mp ht11).1 b1 z1 hb1_11 hz1_11 hz1_ne.2.2.1.symm (hb1_col.trans heq.symm)⟩
    have hc4_ne : c4 ≠ c1 ∧ c4 ≠ c2 :=
      ⟨fun heq => hnot_same_col t12 (mem_filter.mp ht12).1 a1 z2 ha1_12 hz2_12 hz2_ne.1.symm (ha1_col.trans heq.symm),
       fun heq => hnot_same_col t12 (mem_filter.mp ht12).1 b2 z2 hb2_12 hz2_12 hz2_ne.2.2.2.symm (hb2_col.trans heq.symm)⟩
    have hhit_t11 : H.hit t11 = {c1, c2, c3} := by rw [H1Star.hit, ht11_eq, image_insert, image_insert, image_singleton, ha1_col, hb1_col]
    have hhit_t22 : H.hit t22 = {c1, c2, c3} := by rw [H1Star.hit, ht22_eq, image_insert, image_insert, image_singleton, ha2_col, hb2_col]
    have hhit_t12 : H.hit t12 = {c1, c2, c4} := by rw [H1Star.hit, ht12_eq, image_insert, image_insert, image_singleton, ha1_col, hb2_col]
    have hhit_t21 : H.hit t21 = {c1, c2, c4} := by rw [H1Star.hit, ht21_eq, image_insert, image_insert, image_singleton, ha2_col, hb1_col]
    have hc34 : c3 ≠ c4 := fun heq => by
      have hsub : ({t11, t12, t21} : Finset (Finset (Fin 13))) ⊆ T.filter fun t => H.hit t = {c1, c2, c3} :=
        insert_subset (mem_filter.mpr ⟨(mem_filter.mp ht11).1, hhit_t11⟩)
          (insert_subset (mem_filter.mpr ⟨(mem_filter.mp ht12).1, by rw [hhit_t12, heq]⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp ht21).1, by rw [hhit_t21, heq]⟩)))
      have h3 : ({t11, t12, t21} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [h11_ne_12, h11_ne_21]), card_pair h12_ne_21]
      have := (card_le_card hsub).trans (hnoK3 {c1, c2, c3}); omega
    have hF4_eq : F4 = {t11, t12, t21, t22} := (eq_of_subset_of_card_le
      (insert_subset ht11 (insert_subset ht12 (insert_subset ht21 (singleton_subset_iff.mpr ht22))))
      (by rw [card_insert_of_notMem (by simp [h11_ne_12, h11_ne_21, h11_ne_22]),
          card_insert_of_notMem (by simp [h12_ne_21, h12_ne_22]), card_pair h21_ne_22, hF4])).symm
    -- Every v ∈ {v0, a1, a2, b1, b2, z1, z2} (card 7!) has d3 v >= 3, so every v outside has d3 v <= 2 (in <= 1 triple of T)!
    let VF7 : Finset (Fin 13) := {H.v0, a1, a2, b1, b2, z1, z2}
    have hv0_ne : H.v0 ≠ a1 ∧ H.v0 ≠ a2 ∧ H.v0 ≠ b1 ∧ H.v0 ≠ b2 ∧ H.v0 ≠ z1 ∧ H.v0 ≠ z2 :=
      ⟨(mem_erase.mp ha1_m).1.symm, (mem_erase.mp ha2_m).1.symm, (mem_erase.mp hb1_m).1.symm, (mem_erase.mp hb2_m).1.symm,
       fun h => (by have ht := (mem_filter.mp ht11).1; rw [hT_def, mem_filter] at ht; exact ht.2 : H.v0 ∉ t11) (h ▸ hz1_11),
       fun h => (by have ht := (mem_filter.mp ht12).1; rw [hT_def, mem_filter] at ht; exact ht.2 : H.v0 ∉ t12) (h ▸ hz2_12)⟩
    have hVF7_card : VF7.card = 7 := by
      have ha1b1 := hab_ne a1 (mem_insert_self _ _) b1 (mem_insert_self _ _)
      have ha1b2 := hab_ne a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))
      have ha2b1 := hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b1 (mem_insert_self _ _)
      have ha2b2 := hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b2 (mem_insert_of_mem (mem_singleton_self _))
      rw [card_insert_of_notMem (by simp [hv0_ne.1, hv0_ne.2.1, hv0_ne.2.2.1, hv0_ne.2.2.2.1, hv0_ne.2.2.2.2.1, hv0_ne.2.2.2.2.2]),
        card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2, hz1_ne.1.symm, hz2_ne.1.symm]),
        card_insert_of_notMem (by simp [ha2b1, ha2b2, hz1_ne.2.1.symm, hz2_ne.2.1.symm]),
        card_insert_of_notMem (by simp [hb12, hz1_ne.2.2.1.symm, hz2_ne.2.2.1.symm]),
        card_insert_of_notMem (by simp [hz1_ne.2.2.2.symm, hz2_ne.2.2.2.symm]), card_pair hz12]
    have hVF7_d3 : ∀ v ∈ VF7, 3 ≤ (L3.filter fun b => v ∈ b).card := fun v hv => by
      have hpair_ge3 : ∀ (tA tB : (Finset (Fin 13))), tA ∈ T → tB ∈ T → tA ≠ tB → v ∈ tA → v ∈ tB → v ≠ H.v0 →
          3 ≤ (L3.filter fun b => v ∈ b).card := fun tA tB hA hB hne hvA hvB hv0 => by
        have hstL : H.starTri (H.colOf v) ∈ L3 := hL3 ▸ H.hstar_mem (H.colOf v)
        have hAL : tA ∈ L3 := (mem_filter.mp (hT_def ▸ hA : tA ∈ L3.filter fun b => H.v0 ∉ b)).1
        have hBL : tB ∈ L3 := (mem_filter.mp (hT_def ▸ hB : tB ∈ L3.filter fun b => H.v0 ∉ b)).1
        have hneA : H.starTri (H.colOf v) ≠ tA := fun h => (mem_filter.mp (hT_def ▸ hA : tA ∈ L3.filter fun b => H.v0 ∉ b)).2 (h ▸ H.hstar_v0 _)
        have hneB : H.starTri (H.colOf v) ≠ tB := fun h => (mem_filter.mp (hT_def ▸ hB : tB ∈ L3.filter fun b => H.v0 ∉ b)).2 (h ▸ H.hstar_v0 _)
        have hsub : ({H.starTri (H.colOf v), tA, tB} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
          insert_subset (mem_filter.mpr ⟨hstL, H.hcol_mem v hv0⟩)
            (insert_subset (mem_filter.mpr ⟨hAL, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBL, hvB⟩)))
        have h3 : ({H.starTri (H.colOf v), tA, tB} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hneA, hneB]), card_pair hne]
        exact h3 ▸ card_le_card hsub
      rcases mem_insert.mp hv with rfl | h1
      · have hsub : (Finset.univ : Finset (Fin 6)).image H.starTri ⊆ L3.filter fun b => H.v0 ∈ b := fun b hb => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨hL3 ▸ H.hstar_mem c, H.hstar_v0 c⟩
        have h6 : 6 ≤ (L3.filter fun b => H.v0 ∈ b).card := by
          have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; exact hc
        exact (by omega : 3 ≤ 6).trans h6
      · rcases mem_insert.mp h1 with rfl | h2
        · exact hpair_ge3 t11 t12 (mem_filter.mp ht11).1 (mem_filter.mp ht12).1 h11_ne_12 ha1_11 ha1_12 hv0_ne.1.symm
        · rcases mem_insert.mp h2 with rfl | h3
          · exact hpair_ge3 t21 t22 (mem_filter.mp ht21).1 (mem_filter.mp ht22).1 h21_ne_22 ha2_21 ha2_22 hv0_ne.2.1.symm
          · rcases mem_insert.mp h3 with rfl | h4
            · exact hpair_ge3 t11 t21 (mem_filter.mp ht11).1 (mem_filter.mp ht21).1 h11_ne_21 hb1_11 hb1_21 hv0_ne.2.2.1.symm
            · rcases mem_insert.mp h4 with rfl | h5
              · exact hpair_ge3 t12 t22 (mem_filter.mp ht12).1 (mem_filter.mp ht22).1 h12_ne_22 hb2_12 hb2_22 hv0_ne.2.2.2.1.symm
              · rcases mem_insert.mp h5 with rfl | h6
                · exact hpair_ge3 t11 t22 (mem_filter.mp ht11).1 (mem_filter.mp ht22).1 h11_ne_22 hz1_11 hz1_22 hv0_ne.2.2.2.2.1.symm
                · have hvz : v = z2 := mem_singleton.mp h6; subst hvz
                  exact hpair_ge3 t12 t21 (mem_filter.mp ht12).1 (mem_filter.mp ht21).1 h12_ne_21 hz2_12 hz2_21 hv0_ne.2.2.2.2.2.symm
    -- So P = univ \ VF7, meaning EVERY v ∉ VF7 lies in AT MOST ONE triple of T!
    let P := Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
    have hP_sub : P ⊆ Finset.univ \ VF7 := fun v hv => mem_sdiff.mpr ⟨mem_univ v, fun h7 => by
      have := hVF7_d3 v h7; have := (mem_filter.mp hv).2; omega⟩
    have hP_eq : P = Finset.univ \ VF7 := eq_of_subset_of_card_le hP_sub
      (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVF7_card]; exact hP_ge6)
    have hout_le1 : ∀ v : Fin 13, v ∉ VF7 → (T.filter fun t => v ∈ t).card ≤ 1 := fun v hv => by
      have hvP : v ∈ P := hP_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ v, hv⟩
      have hd2 : (L3.filter fun b => v ∈ b).card ≤ 2 := (mem_filter.mp hvP).2
      have hv0 : v ≠ H.v0 := fun h => hv (h ▸ mem_insert_self _ _)
      have hst_notT : H.starTri (H.colOf v) ∉ T.filter fun t => v ∈ t := fun hm =>
        (mem_filter.mp (hT_def ▸ (mem_filter.mp hm).1 : H.starTri (H.colOf v) ∈ L3.filter fun b => H.v0 ∉ b)).2 (H.hstar_v0 _)
      have hsub : insert (H.starTri (H.colOf v)) (T.filter fun t => v ∈ t) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨hL3 ▸ H.hstar_mem (H.colOf v), H.hcol_mem v hv0⟩)
          (fun t ht => mem_filter.mpr ⟨(mem_filter.mp (hT_def ▸ (mem_filter.mp ht).1)).1, (mem_filter.mp ht).2⟩)
      have hc := (card_le_card hsub).trans hd2; rw [card_insert_of_notMem hst_notT] at hc; omega
    -- Define S56 = univ \ {c1, c2, c3, c4} (card 2) and V56 = S56.biUnion (starTri · \ v0) (card 4, disjoint from VF7)!
    let S56 : Finset (Fin 6) := Finset.univ \ {c1, c2, c3, c4}
    have hS56_card : S56.card = 2 := by
      have h4 : ({c1, c2, c3, c4} : Finset (Fin 6)).card = 4 := by
        rw [card_insert_of_notMem (by simp [h12, hc3_ne.1.symm, hc4_ne.1.symm]),
          card_insert_of_notMem (by simp [hc3_ne.2.symm, hc4_ne.2.symm]), card_pair hc34]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
    let V56 : Finset (Fin 13) := S56.biUnion fun c => (H.starTri c).erase H.v0
    have hV56_le4 : V56.card ≤ 4 := card_biUnion_le.trans (by
      calc _ ≤ ∑ _c ∈ S56, 2 := sum_le_sum fun c _ => by
              have h := H.hstar_mem c; have := (mem_filter.mp h).2; have := hb3 _ (mem_filter.mp h).1
              rw [card_erase_of_mem (H.hstar_v0 c)]; omega
        _ = 4 := by rw [sum_const, smul_eq_mul, hS56_card])
    have hV56_disj_VF7 : Disjoint V56 VF7 := disjoint_left.mpr fun v hv h7 => by
      obtain ⟨c, hcS, hvc⟩ := mem_biUnion.mp hv
      have hv0 : v ≠ H.v0 := (mem_erase.mp hvc).1
      have hcv : H.colOf v = c := H.hcol_unique v hv0 c (mem_erase.mp hvc).2
      have hcnot : c ∉ ({c1, c2, c3, c4} : Finset (Fin 6)) := (mem_sdiff.mp hcS).2
      rcases mem_insert.mp h7 with rfl | h1
      · exact hv0 rfl
      · rcases mem_insert.mp h1 with rfl | h2
        · exact hcnot (by rw [← hcv, ha1_col]; simp)
        · rcases mem_insert.mp h2 with rfl | h3
          · exact hcnot (by rw [← hcv, ha2_col]; simp)
          · rcases mem_insert.mp h3 with rfl | h4
            · exact hcnot (by rw [← hcv, hb1_col]; simp)
            · rcases mem_insert.mp h4 with rfl | h5
              · exact hcnot (by rw [← hcv, hb2_col]; simp)
              · rcases mem_insert.mp h5 with rfl | h6
                · exact hcnot (by rw [← hcv]; simp [c3])
                · rw [mem_singleton.mp h6] at hcv; exact hcnot (by rw [← hcv]; simp [c4])
    -- Now assume for contradiction NO valid pair (t ∈ F4, u ∈ T \ F4) exists!
    by_contra hno
    push Not at hno
    let R3 := T \ F4
    have hR3_card : R3.card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), hT7, hF4]
    have hcomp_F4 : ∀ t ∈ F4, ∀ u ∈ R3, Disjoint t u → H.hit u = Finset.univ \ H.hit t := fun t ht u hu hdisj => by
      have huT := (mem_sdiff.mp hu).1; have htT := (mem_filter.mp ht).1
      have hne : t ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ ht)
      have hem : H.avail t ∩ H.avail u = ∅ := hno t ht u huT hne hdisj
      have hdisj_av : Disjoint (H.avail t) (H.avail u) := disjoint_iff_inter_eq_empty.mpr hem
      have hsub : Finset.univ \ H.hit t ⊆ H.hit u := fun c hc => by
        by_contra hnot; exact disjoint_left.mp hdisj_av hc (mem_sdiff.mpr ⟨mem_univ c, hnot⟩)
      have ht' : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact htT
      have hu' : u ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact huT
      exact (eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        H.hit_card_eq_three hlin hb3 t ht', H.hit_card_eq_three hlin hb3 u hu'])).symm
    have hnot_pair_in_F4 : ∀ u ∈ R3, ∀ t ∈ F4, ∀ x y : Fin 13, x ∈ t → y ∈ t → x ≠ y → ¬ (x ∈ u ∧ y ∈ u) :=
      fun u hu t ht x y hxt hyt hxy ⟨hxu, hyu⟩ => by
        have huT := (mem_sdiff.mp hu).1; have htT := (mem_filter.mp ht).1
        have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
        have htL : t ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at htT; exact htT.1.1
        have hne : u ≠ t := fun h => (mem_sdiff.mp hu).2 (h ▸ ht)
        have hsub : ({x, y} : (Finset (Fin 13))) ⊆ u ∩ t := insert_subset (mem_inter.mpr ⟨hxu, hxt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyu, hyt⟩))
        have hle := (card_le_card hsub).trans (hlin u huL t htL hne)
        rw [card_pair hxy] at hle; omega
    -- Key lower bound on (u ∩ V56).card for EVERY u ∈ R3!
    have hR3_V56 : ∀ u ∈ R3, ((z1 ∈ u ∧ z2 ∈ u) ∧ 1 ≤ (u ∩ V56).card) ∨ (¬ (z1 ∈ u ∧ z2 ∈ u) ∧ 2 ≤ (u ∩ V56).card) := by
      intro u hu
      have huT := (mem_sdiff.mp hu).1
      have hv0u : H.v0 ∉ u := by rw [hT_def, mem_filter] at huT; exact huT.2
      have huL : u ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; exact huT.1.1
      have hu3 : u.card = 3 := by rw [hT_def, hL3, mem_filter, mem_filter] at huT; have := hb3 u huL; omega
      have hhit_ne : H.hit t11 ≠ H.hit t12 := fun heq => by
        have hmem : c3 ∈ ({c1, c2, c4} : Finset (Fin 6)) := (hhit_t11.symm.trans (heq.trans hhit_t12)) ▸ by simp
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact hc3_ne.1 h1
        · exact hc3_ne.2 h2
        · exact hc34 h3
      have hkill_two : ∀ tA ∈ F4, ∀ tB ∈ F4, H.hit tA ≠ H.hit tB → Disjoint tA u → Disjoint tB u → False :=
        fun tA hA tB hB hne hdA hdB => hne (by
          have h1 := hcomp_F4 tA hA u hu hdA; have h2 := hcomp_F4 tB hB u hu hdB
          have heq : Finset.univ \ H.hit tA = Finset.univ \ H.hit tB := h1.symm.trans h2
          rw [← Finset.sdiff_sdiff_eq_self (subset_univ (H.hit tA)), heq, Finset.sdiff_sdiff_eq_self (subset_univ (H.hit tB))])
      by_cases hz1u : z1 ∈ u
      · by_cases hz2u : z2 ∈ u
        · -- Both z1, z2 ∈ u: 3rd vertex w cannot be in VF7 and cannot have color c3 or c4 => w ∈ V56!
          left; refine ⟨⟨hz1u, hz2u⟩, ?_⟩
          have h1 : ((u.erase z1).erase z2).card = 1 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hz12.symm, hz2u⟩), card_erase_of_mem hz1u, hu3]
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
          have hwm : w ∈ (u.erase z1).erase z2 := hw_eq ▸ mem_singleton_self w
          have hwz2 := (mem_erase.mp hwm).1; have hwz1 := (mem_erase.mp (mem_erase.mp hwm).2).1
          have hwu := (mem_erase.mp (mem_erase.mp hwm).2).2
          have hwne0 : w ≠ H.v0 := fun h => hv0u (h ▸ hwu)
          have hw_not_ab : w ∉ ({a1, a2, b1, b2} : Finset (Fin 13)) := by
            intro hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact hnot_pair_in_F4 u hu t11 ht11 a1 z1 ha1_11 hz1_11 hz1_ne.1.symm ⟨h ▸ hwu, hz1u⟩
            · exact hnot_pair_in_F4 u hu t22 ht22 a2 z1 ha2_22 hz1_22 hz1_ne.2.1.symm ⟨h ▸ hwu, hz1u⟩
            · exact hnot_pair_in_F4 u hu t11 ht11 b1 z1 hb1_11 hz1_11 hz1_ne.2.2.1.symm ⟨h ▸ hwu, hz1u⟩
            · exact hnot_pair_in_F4 u hu t22 ht22 b2 z1 hb2_22 hz1_22 hz1_ne.2.2.2.symm ⟨h ▸ hwu, hz1u⟩
          have hcwS56 : H.colOf w ∈ S56 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4
            · have hwm1 : w ∈ ({a1, a2} : Finset (Fin 13)) := ha_eq ▸ mem_erase.mpr ⟨hwne0, h1 ▸ H.hcol_mem w hwne0⟩
              rcases mem_insert.mp hwm1 with hwe | h'
              · exact hw_not_ab (by rw [hwe]; simp)
              · have hwe := mem_singleton.mp h'; exact hw_not_ab (by rw [hwe]; simp)
            · have hwm2 : w ∈ ({b1, b2} : Finset (Fin 13)) := hb_eq ▸ mem_erase.mpr ⟨hwne0, h2 ▸ H.hcol_mem w hwne0⟩
              rcases mem_insert.mp hwm2 with hwe | h'
              · exact hw_not_ab (by rw [hwe]; simp)
              · have hwe := mem_singleton.mp h'; exact hw_not_ab (by rw [hwe]; simp)
            · exact hnot_same_col u huT w z1 hwu hz1u hwz1 h3
            · exact hnot_same_col u huT w z2 hwu hz2u hwz2 h4⟩
          have hwV56 : w ∈ V56 := mem_biUnion.mpr ⟨H.colOf w, hcwS56, mem_erase.mpr ⟨hwne0, H.hcol_mem w hwne0⟩⟩
          exact card_pos.mpr ⟨w, mem_inter.mpr ⟨hwu, hwV56⟩⟩
        · -- z1 ∈ u, z2 ∉ u => u disjoint from t12 => hit u = univ \ {c1, c2, c4} = insert c3 S56 => |u ∩ V56| >= 2!
          right; refine ⟨fun h => hz2u h.2, ?_⟩
          have hd12 : Disjoint t12 u := disjoint_left.mpr fun x hxt hxu => by
            rw [ht12_eq, mem_insert, mem_insert, mem_singleton] at hxt
            rcases hxt with h | h | h
            · exact hnot_pair_in_F4 u hu t11 ht11 a1 z1 ha1_11 hz1_11 hz1_ne.1.symm ⟨h ▸ hxu, hz1u⟩
            · exact hnot_pair_in_F4 u hu t22 ht22 b2 z1 hb2_22 hz1_22 hz1_ne.2.2.2.symm ⟨h ▸ hxu, hz1u⟩
            · exact hz2u (h ▸ hxu)
          have hhu := hcomp_F4 t12 ht12 u hu hd12
          have hsub : u.erase z1 ⊆ u ∩ V56 := fun x hx => by
            have hxu := (mem_erase.mp hx).2; have hxz1 := (mem_erase.mp hx).1
            have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
            have hcx_in : H.colOf x ∈ Finset.univ \ H.hit t12 := hhu ▸ mem_image_of_mem H.colOf hxu
            have hcx_S56 : H.colOf x ∈ S56 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with h1 | h2 | h3 | h4
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t12, h1]; simp)
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t12, h2]; simp)
              · exact hnot_same_col u huT x z1 hxu hz1u hxz1 h3
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t12, h4]; simp)⟩
            exact mem_inter.mpr ⟨hxu, mem_biUnion.mpr ⟨H.colOf x, hcx_S56, mem_erase.mpr ⟨hxne0, H.hcol_mem x hxne0⟩⟩⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hz1u, hu3] at hc; exact hc
      · by_cases hz2u : z2 ∈ u
        · -- z2 ∈ u, z1 ∉ u => u disjoint from t11 => hit u = univ \ {c1, c2, c3} = insert c4 S56 => |u ∩ V56| >= 2!
          right; refine ⟨fun h => hz1u h.1, ?_⟩
          have hd11 : Disjoint t11 u := disjoint_left.mpr fun x hxt hxu => by
            rw [ht11_eq, mem_insert, mem_insert, mem_singleton] at hxt
            rcases hxt with h | h | h
            · exact hnot_pair_in_F4 u hu t12 ht12 a1 z2 ha1_12 hz2_12 hz2_ne.1.symm ⟨h ▸ hxu, hz2u⟩
            · exact hnot_pair_in_F4 u hu t21 ht21 b1 z2 hb1_21 hz2_21 hz2_ne.2.2.1.symm ⟨h ▸ hxu, hz2u⟩
            · exact hz1u (h ▸ hxu)
          have hhu := hcomp_F4 t11 ht11 u hu hd11
          have hsub : u.erase z2 ⊆ u ∩ V56 := fun x hx => by
            have hxu := (mem_erase.mp hx).2; have hxz2 := (mem_erase.mp hx).1
            have hxne0 : x ≠ H.v0 := fun h => hv0u (h ▸ hxu)
            have hcx_in : H.colOf x ∈ Finset.univ \ H.hit t11 := hhu ▸ mem_image_of_mem H.colOf hxu
            have hcx_S56 : H.colOf x ∈ S56 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with h1 | h2 | h3 | h4
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t11, h1]; simp)
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t11, h2]; simp)
              · exact (mem_sdiff.mp hcx_in).2 (by rw [hhit_t11, h3]; simp)
              · exact hnot_same_col u huT x z2 hxu hz2u hxz2 h4⟩
            exact mem_inter.mpr ⟨hxu, mem_biUnion.mpr ⟨H.colOf x, hcx_S56, mem_erase.mpr ⟨hxne0, H.hcol_mem x hxne0⟩⟩⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hz2u, hu3] at hc; exact hc
        · -- Neither z1 nor z2 ∈ u => u is disjoint from 2 triples of F4 with distinct hits! Contradiction!
          exfalso
          have hdisj_of : ∀ (t : (Finset (Fin 13))) (a b z : Fin 13), t = {a, b, z} → a ∉ u → b ∉ u → z ∉ u → Disjoint t u :=
            fun t a b z hteq ha hb hz => disjoint_left.mpr fun x hxt hxu => by
              rw [hteq, mem_insert, mem_insert, mem_singleton] at hxt
              rcases hxt with rfl | rfl | rfl <;> contradiction
          by_cases ha1u : a1 ∈ u
          · have ha2u : a2 ∉ u := fun h => hnot_same_col u huT a1 a2 ha1u h ha12 (ha1_col.trans ha2_col.symm)
            have hb1u : b1 ∉ u := fun h => hnot_pair_in_F4 u hu t11 ht11 a1 b1 ha1_11 hb1_11 (hab_ne a1 (mem_insert_self _ _) b1 (mem_insert_self _ _)) ⟨ha1u, h⟩
            have hb2u : b2 ∉ u := fun h => hnot_pair_in_F4 u hu t12 ht12 a1 b2 ha1_12 hb2_12 (hab_ne a1 (mem_insert_self _ _) b2 (mem_insert_of_mem (mem_singleton_self _))) ⟨ha1u, h⟩
            exact hkill_two t22 ht22 t21 ht21 (by rw [hhit_t22, hhit_t21, ← hhit_t11, ← hhit_t12]; exact hhit_ne)
              (hdisj_of t22 a2 b2 z1 ht22_eq ha2u hb2u hz1u) (hdisj_of t21 a2 b1 z2 ht21_eq ha2u hb1u hz2u)
          · by_cases ha2u : a2 ∈ u
            · have hb1u : b1 ∉ u := fun h => hnot_pair_in_F4 u hu t21 ht21 a2 b1 ha2_21 hb1_21 (hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b1 (mem_insert_self _ _)) ⟨ha2u, h⟩
              have hb2u : b2 ∉ u := fun h => hnot_pair_in_F4 u hu t22 ht22 a2 b2 ha2_22 hb2_22 (hab_ne a2 (mem_insert_of_mem (mem_singleton_self _)) b2 (mem_insert_of_mem (mem_singleton_self _))) ⟨ha2u, h⟩
              exact hkill_two t11 ht11 t12 ht12 hhit_ne
                (hdisj_of t11 a1 b1 z1 ht11_eq ha1u hb1u hz1u) (hdisj_of t12 a1 b2 z2 ht12_eq ha1u hb2u hz2u)
            · by_cases hb1u : b1 ∈ u
              · have hb2u : b2 ∉ u := fun h => hnot_same_col u huT b1 b2 hb1u h hb12 (hb1_col.trans hb2_col.symm)
                exact hkill_two t22 ht22 t12 ht12 (by rw [hhit_t22, ← hhit_t11]; exact hhit_ne)
                  (hdisj_of t22 a2 b2 z1 ht22_eq ha2u hb2u hz1u) (hdisj_of t12 a1 b2 z2 ht12_eq ha1u hb2u hz2u)
              · by_cases hb2u : b2 ∈ u
                · exact hkill_two t11 ht11 t21 ht21 (by rw [hhit_t21, ← hhit_t12]; exact hhit_ne)
                    (hdisj_of t11 a1 b1 z1 ht11_eq ha1u hb1u hz1u) (hdisj_of t21 a2 b1 z2 ht21_eq ha2u hb1u hz2u)
                · exact hkill_two t11 ht11 t12 ht12 hhit_ne
                    (hdisj_of t11 a1 b1 z1 ht11_eq ha1u hb1u hz1u) (hdisj_of t12 a1 b2 z2 ht12_eq ha1u hb2u hz2u)
    -- Pairwise disjointness of u ∩ V56 (u ∈ R3) gives ∑ (u ∩ V56).card <= 4, while at most 1 u ∈ R3 has {z1, z2} => sum >= 5!
    have hpw : (R3 : Set (Finset (Fin 13))).PairwiseDisjoint (fun u => u ∩ V56) := fun u1 h1 u2 h2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        have hv_not7 : v ∉ VF7 := disjoint_left.mp hV56_disj_VF7 (mem_inter.mp hv1).2
        have hsub : ({u1, u2} : Finset (Finset (Fin 13))) ⊆ T.filter fun t => v ∈ t :=
          insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp h1).1, (mem_inter.mp hv1).1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp h2).1, (mem_inter.mp hv2).1⟩))
        have hc := (card_le_card hsub).trans (hout_le1 v hv_not7); rw [card_pair hne] at hc; omega
    have hsum_le4 : ∑ u ∈ R3, (u ∩ V56).card ≤ 4 := by
      rw [← card_biUnion hpw]
      exact (card_le_card (biUnion_subset.mpr fun u _ => inter_subset_right)).trans hV56_le4
    let R_both := R3.filter fun u => z1 ∈ u ∧ z2 ∈ u
    have hboth_le1 : R_both.card ≤ 1 := card_le_one.mpr fun u1 h1 u2 h2 => by
      by_contra hne
      have hu1T := (mem_sdiff.mp (mem_filter.mp h1).1).1; have hu2T := (mem_sdiff.mp (mem_filter.mp h2).1).1
      have hu1L : u1 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu1T; exact hu1T.1.1
      have hu2L : u2 ∈ L := by rw [hT_def, hL3, mem_filter, mem_filter] at hu2T; exact hu2T.1.1
      have hsub : ({z1, z2} : (Finset (Fin 13))) ⊆ u1 ∩ u2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩))
      have hle := (card_le_card hsub).trans (hlin u1 hu1L u2 hu2L hne); rw [card_pair hz12] at hle; omega
    have hsum_ge5 : 5 ≤ ∑ u ∈ R3, (u ∩ V56).card := by
      have hpart : ∑ u ∈ R3, (u ∩ V56).card = ∑ u ∈ R_both, (u ∩ V56).card + ∑ u ∈ R3 \ R_both, (u ∩ V56).card := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (filter_subset _ _)]
      have h1 : R_both.card ≤ ∑ u ∈ R_both, (u ∩ V56).card := by
        calc R_both.card = ∑ _u ∈ R_both, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ u ∈ R_both, (u ∩ V56).card := sum_le_sum fun u hu => by
              rcases hR3_V56 u (mem_filter.mp hu).1 with ⟨_, hge1⟩ | ⟨hnot, _⟩
              · exact hge1
              · exact absurd (mem_filter.mp hu).2 hnot
      have h2 : 2 * (R3 \ R_both).card ≤ ∑ u ∈ R3 \ R_both, (u ∩ V56).card := by
        calc 2 * (R3 \ R_both).card = ∑ _u ∈ R3 \ R_both, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ R3 \ R_both, (u ∩ V56).card := sum_le_sum fun u hu => by
              have huR := (mem_sdiff.mp hu).1
              have hnot : ¬ (z1 ∈ u ∧ z2 ∈ u) := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huR, h⟩)
              rcases hR3_V56 u huR with ⟨hb, _⟩ | ⟨_, hge2⟩
              · exact absurd hb hnot
              · exact hge2
      have hdiff : (R3 \ R_both).card = 3 - R_both.card := by rw [card_sdiff_of_subset (filter_subset _ _), hR3_card]
      omega
    omega


end E19H1Bal6Pairs


/-
# H1 Balanced k=6 Closer (`h1_bal6_close.lean`)

`exists_bal5_coloring_T7` and top-level `close_of_H1_bal6`.
-/

namespace E19H1Bal6Color

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1C2Six E19H1Bal6Pairs
open scoped Classical


/- ### Part 3: Full `exists_bal5_coloring_T7` and top-level `close_of_H1_bal6` -/

set_option maxHeartbeats 800000 in
/-- For `¬ C2 ∧ ¬ C3, |T| = 7, |P| ≥ 6`: ALWAYS produces a disjoint pair `(p1, p2)` at color `cp`
and a bijection `f : (T.erase p1).erase p2 ≃ univ.erase cp` with `f t ∈ H.avail t`! -/
lemma exists_bal5_coloring_T7 {L L3 : Finset (Finset (Fin 13))} (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3) :
    ∃ (p1 p2 : (Finset (Fin 13))) (cp : Fin 6)
      (f : ↑((T.erase p1).erase p2) ≃ ↑((Finset.univ : Finset (Fin 6)).erase cp)),
      p1 ∈ T ∧ p2 ∈ T ∧ p1 ≠ p2 ∧ Disjoint p1 p2 ∧
      cp ∈ H.avail p1 ∧ cp ∈ H.avail p2 ∧
      ∀ t : ↑((T.erase p1).erase p2), (f t).1 ∈ H.avail t.1 := by
  -- Case 0: some color c_hi hits 6 of the 7 triples => unique t0 misses c_hi, color T.erase t0 by exists_surj5_coloring_C2_six!
  by_cases hdeg6 : ∃ c_hi : Fin 6, 6 ≤ (T.filter fun t => c_hi ∈ H.hit t).card
  · obtain ⟨c_hi, hchi6⟩ := hdeg6
    obtain ⟨t0, ht0T, hchi_av0⟩ := hnoC2 c_hi
    have hchi_eq : T.filter (fun t => c_hi ∈ H.hit t) = T.erase t0 := eq_of_subset_of_card_le
      (fun t ht => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hchi_av0).2 (h ▸ (mem_filter.mp ht).2), (mem_filter.mp ht).1⟩)
      (by rw [card_erase_of_mem ht0T, hT7]; exact hchi6)
    have hT6 : (T.erase t0).card = 6 := by rw [card_erase_of_mem ht0T, hT7]
    have hC2_6 : ∀ t ∈ T.erase t0, c_hi ∈ H.hit t := fun t ht => (mem_filter.mp (hchi_eq.symm ▸ ht : t ∈ T.filter fun t => c_hi ∈ H.hit t)).2
    have hnoC3_6 : ∀ S3 : Finset (Fin 6), ((T.erase t0).filter fun t => H.hit t = S3).card ≤ 3 := fun S3 =>
      (card_le_card (filter_subset_filter _ (erase_subset t0 T))).trans (hnoC3 S3)
    obtain ⟨p1, p2, cp, f4, hp1e, hp2e, hp12, hdisj12, hcp_ne, hcp1, hcp2, hf4⟩ :=
      exists_surj5_coloring_C2_six hL3 hlin hb3 H (T.erase t0) ((erase_subset t0 T).trans hT_def.subset) hT6 c_hi hC2_6 hnoC3_6
    have hp1T := (mem_erase.mp hp1e).2; have hp2T := (mem_erase.mp hp2e).2
    have ht0_ne1 : t0 ≠ p1 := (mem_erase.mp hp1e).1.symm
    have ht0_ne2 : t0 ≠ p2 := (mem_erase.mp hp2e).1.symm
    let Rem5 := (T.erase p1).erase p2
    let Rem4 := ((T.erase t0).erase p1).erase p2
    let R5 : Finset (Fin 6) := Finset.univ.erase cp
    let ffun : ↑Rem5 → ↑R5 := fun t =>
      if h0 : t.1 = t0 then ⟨c_hi, mem_erase.mpr ⟨hcp_ne.symm, mem_univ c_hi⟩⟩
      else
        let h4 : t.1 ∈ Rem4 := mem_erase.mpr ⟨(mem_erase.mp t.2).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp t.2).2).1,
            mem_erase.mpr ⟨h0, (mem_erase.mp (mem_erase.mp t.2).2).2⟩⟩⟩
        ⟨(f4 ⟨t.1, h4⟩).1, mem_erase.mpr ⟨(mem_erase.mp (f4 ⟨t.1, h4⟩).2).1, mem_univ _⟩⟩
    have hfinj : Function.Injective ffun := by
      intro t1 t2 heq
      by_cases h1 : t1.1 = t0 <;> by_cases h2 : t2.1 = t0
      · exact Subtype.ext (h1.trans h2.symm)
      · simp only [ffun, dif_pos h1, dif_neg h2] at heq
        have h4 : t2.1 ∈ Rem4 := mem_erase.mpr ⟨(mem_erase.mp t2.2).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp t2.2).2).1,
            mem_erase.mpr ⟨h2, (mem_erase.mp (mem_erase.mp t2.2).2).2⟩⟩⟩
        exact absurd (congrArg Subtype.val heq).symm (mem_erase.mp (mem_erase.mp (f4 ⟨t2.1, h4⟩).2).2).1
      · simp only [ffun, dif_neg h1, dif_pos h2] at heq
        have h4 : t1.1 ∈ Rem4 := mem_erase.mpr ⟨(mem_erase.mp t1.2).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp t1.2).2).1,
            mem_erase.mpr ⟨h1, (mem_erase.mp (mem_erase.mp t1.2).2).2⟩⟩⟩
        exact absurd (congrArg Subtype.val heq) (mem_erase.mp (mem_erase.mp (f4 ⟨t1.1, h4⟩).2).2).1
      · simp only [ffun, dif_neg h1, dif_neg h2] at heq
        have h41 : t1.1 ∈ Rem4 := mem_erase.mpr ⟨(mem_erase.mp t1.2).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp t1.2).2).1,
            mem_erase.mpr ⟨h1, (mem_erase.mp (mem_erase.mp t1.2).2).2⟩⟩⟩
        have h42 : t2.1 ∈ Rem4 := mem_erase.mpr ⟨(mem_erase.mp t2.2).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp t2.2).2).1,
            mem_erase.mpr ⟨h2, (mem_erase.mp (mem_erase.mp t2.2).2).2⟩⟩⟩
        have hval := congrArg Subtype.val heq
        have hteq : (⟨t1.1, h41⟩ : ↑Rem4) = ⟨t2.1, h42⟩ := f4.injective (Subtype.ext hval)
        have hval_t := congrArg Subtype.val hteq
        exact Subtype.ext hval_t
    have hRem5 : Rem5.card = 5 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2T⟩), card_erase_of_mem hp1T, hT7]
    have hR5 : R5.card = 5 := by rw [card_erase_of_mem (mem_univ cp), card_univ, Fintype.card_fin]
    have hfbij : Function.Bijective ffun := (Fintype.bijective_iff_injective_and_card ffun).mpr
      ⟨hfinj, by rw [Fintype.card_coe, Fintype.card_coe, hRem5, hR5]⟩
    exact ⟨p1, p2, cp, Equiv.ofBijective ffun hfbij, hp1T, hp2T, hp12, hdisj12, hcp1, hcp2, fun t => by
      change (ffun t).1 ∈ H.avail t.1; dsimp only [ffun]
      by_cases h0 : t.1 = t0
      · rw [dif_pos h0, h0]; exact hchi_av0
      · rw [dif_neg h0]; exact hf4 _⟩
  · -- max_hit_deg <= 5!
    push Not at hdeg6
    have hmax5 : ∀ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card ≤ 5 := fun c => by have := hdeg6 c; omega
    -- Branch 1: some 3-clone K1 exists!
    by_cases hK3 : ∃ S1 : Finset (Fin 6), (T.filter fun t => H.hit t = S1).card = 3
    · obtain ⟨S1, hK1⟩ := hK3
      let K1 := T.filter fun t => H.hit t = S1
      by_cases hK2 : ∃ S2 : Finset (Fin 6), S2 ≠ S1 ∧ (T.filter fun t => H.hit t = S2).card = 3
      · obtain ⟨S2, hS21, hK2_card⟩ := hK2
        let K2 := T.filter fun t => H.hit t = S2
        have hdisj12_K : Disjoint K1 K2 := disjoint_left.mpr fun t h1 h2 => hS21 ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
        have hdiff1 : (T \ (K1 ∪ K2)).card = 1 := by
          rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)), card_union_of_disjoint hdisj12_K, hK1, hK2_card, hT7]
        obtain ⟨u, hu_eq⟩ := card_eq_one.mp hdiff1
        have hum : u ∈ T \ (K1 ∪ K2) := hu_eq ▸ mem_singleton_self u
        have huT := (mem_sdiff.mp hum).1
        have hu_neS1 : H.hit u ≠ S1 := fun h => (mem_sdiff.mp hum).2 (mem_union_left _ (mem_filter.mpr ⟨huT, h⟩))
        have hu_neS2 : H.hit u ≠ S2 := fun h => (mem_sdiff.mp hum).2 (mem_union_right _ (mem_filter.mpr ⟨huT, h⟩))
        by_cases hcomp12 : S2 = Finset.univ \ S1
        · -- S2 = univ \ S1: pair (t1 ∈ K1, u)! cp ∈ avail t1 = S2 so S2 ⊈ R5!
          obtain ⟨t1, ht1K, hdisj, hav⟩ := k3_disj_from_noncomp hL3 hlin hb3 H T hT_def S1 hK1 u huT hu_neS1 (hcomp12 ▸ hu_neS2)
          have ht1T := (mem_filter.mp ht1K).1
          have ht1_ne_u : t1 ≠ u := fun h => hu_neS1 (h ▸ (mem_filter.mp ht1K).2)
          obtain ⟨cp, hcp_in, hno5⟩ := bal5_pick_cp hL3 hlin hb3 H T hT_def hT7 hmax5 t1 u ht1T huT ht1_ne_u hav
          have hRem_eq : (T.erase t1).erase u = K1.erase t1 ∪ K2 := by
            ext t; simp only [mem_erase, mem_union, K1, K2, mem_filter]
            constructor
            · rintro ⟨htu, ht1', htT⟩
              by_cases h1 : H.hit t = S1
              · exact Or.inl ⟨ht1', htT, h1⟩
              · by_cases h2 : H.hit t = S2
                · exact Or.inr ⟨htT, h2⟩
                · exfalso
                  have htm : t ∈ T \ (K1 ∪ K2) := mem_sdiff.mpr ⟨htT, fun hm => by
                    rcases mem_union.mp hm with hm1 | hm2
                    · exact h1 (mem_filter.mp hm1).2
                    · exact h2 (mem_filter.mp hm2).2⟩
                  exact htu (mem_singleton.mp (hu_eq ▸ htm))
            · rintro (⟨ht1', htT, h1⟩ | ⟨htT, h2⟩)
              · exact ⟨fun h => hu_neS1 (h ▸ h1), ht1', htT⟩
              · exact ⟨fun h => hu_neS2 (h ▸ h2), fun h => hS21 (h2.symm.trans (h ▸ (mem_filter.mp ht1K).2)), htT⟩
          have hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
              (((T.erase t1).erase u).filter fun t => H.hit t = S3).card ≤ 2 := fun S3 hS3 => by
            rw [hRem_eq]
            by_cases h1 : S3 = S1
            · subst h1
              have hsub : ((K1.erase t1 ∪ K2).filter fun t => H.hit t = S3) ⊆ K1.erase t1 := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exact h
                · exact absurd ((mem_filter.mp h).2.symm.trans (mem_filter.mp ht).2) hS21
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1K, hK1])
            · by_cases h2 : S3 = S2
              · exfalso; subst h2
                have hcpS3 : cp ∈ S3 := by
                  have hcp1 := (mem_inter.mp hcp_in).1
                  rw [H1Star.avail, (mem_filter.mp ht1K).2, ← hcomp12] at hcp1; exact hcp1
                exact (mem_erase.mp (hS3 hcpS3)).1 rfl
              · have hem : (K1.erase t1 ∪ K2).filter (fun t => H.hit t = S3) = ∅ := by
                  ext t; simp only [mem_filter, mem_union, mem_erase, K1, K2, notMem_empty, iff_false]
                  rintro ⟨⟨_, _, hh⟩ | ⟨_, hh⟩, hh3⟩
                  · exact h1 (hh3.symm.trans hh)
                  · exact h2 (hh3.symm.trans hh)
                rw [hem, card_empty]; omega
          have hno4 : ∀ c1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ c2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
              c1 ≠ c2 → (((T.erase t1).erase u).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3 := fun c1 _ c2 _ _ => by
            rw [hRem_eq]
            by_cases hc1S1 : c1 ∈ S1
            · have hsub : ((K1.erase t1 ∪ K2).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ K1.erase t1 := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exact h
                · exfalso; have h2 := (mem_filter.mp ht).2.1; rw [(mem_filter.mp h).2, hcomp12] at h2
                  exact (mem_sdiff.mp h2).2 hc1S1
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1K, hK1]; omega)
            · have hsub : ((K1.erase t1 ∪ K2).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ K2 := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exfalso; have h1 := (mem_filter.mp ht).2.1; rw [(mem_filter.mp (mem_erase.mp h).2).2] at h1; exact hc1S1 h1
                · exact h
              exact (card_le_card hsub).trans (by rw [hK2_card])
          obtain ⟨f, hf⟩ := bal5_hall5_of_pair hL3 hlin hb3 H T hT_def hT7 t1 u ht1T huT ht1_ne_u cp hno5 hno4 hno3
          exact ⟨t1, u, cp, f, ht1T, huT, ht1_ne_u, hdisj, (mem_inter.mp hcp_in).1, (mem_inter.mp hcp_in).2, hf⟩
        · -- S2 ≠ univ \ S1: pair (t1 ∈ K1, t2 ∈ K2)!
          obtain ⟨t2, ht2K⟩ := card_pos.mp (by rw [hK2_card]; omega : 0 < K2.card)
          have ht2T := (mem_filter.mp ht2K).1
          obtain ⟨t1, ht1K, hdisj, hav⟩ := k3_disj_from_noncomp hL3 hlin hb3 H T hT_def S1 hK1 t2 ht2T
            (by rw [(mem_filter.mp ht2K).2]; exact hS21) (by rw [(mem_filter.mp ht2K).2]; exact hcomp12)
          have ht1T := (mem_filter.mp ht1K).1
          have ht12 : t1 ≠ t2 := fun h => hS21 ((mem_filter.mp ht2K).2.symm.trans (h ▸ (mem_filter.mp ht1K).2))
          obtain ⟨cp, hcp_in, hno5⟩ := bal5_pick_cp hL3 hlin hb3 H T hT_def hT7 hmax5 t1 t2 ht1T ht2T ht12 hav
          have hRem_eq : (T.erase t1).erase t2 = K1.erase t1 ∪ (K2.erase t2 ∪ {u}) := by
            ext t; simp only [mem_erase, mem_union, mem_singleton, K1, K2, mem_filter]
            constructor
            · rintro ⟨ht2', ht1', htT⟩
              by_cases h1 : H.hit t = S1
              · exact Or.inl ⟨ht1', htT, h1⟩
              · by_cases h2 : H.hit t = S2
                · exact Or.inr (Or.inl ⟨ht2', htT, h2⟩)
                · exact Or.inr (Or.inr (mem_singleton.mp (hu_eq ▸ mem_sdiff.mpr ⟨htT, fun hm => by
                    rcases mem_union.mp hm with hm1 | hm2
                    · exact h1 (mem_filter.mp hm1).2
                    · exact h2 (mem_filter.mp hm2).2⟩)))
            · rintro (⟨ht1', htT, h1⟩ | ⟨ht2', htT, h2⟩ | rfl)
              · exact ⟨fun h => hS21 ((mem_filter.mp ht2K).2.symm.trans (h ▸ h1)), ht1', htT⟩
              · exact ⟨ht2', fun h => hS21 (h2.symm.trans (h ▸ (mem_filter.mp ht1K).2)), htT⟩
              · exact ⟨fun h => hu_neS2 (h ▸ (mem_filter.mp ht2K).2), fun h => hu_neS1 (h ▸ (mem_filter.mp ht1K).2), huT⟩
          have hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
              (((T.erase t1).erase t2).filter fun t => H.hit t = S3).card ≤ 2 := fun S3 _ => by
            rw [hRem_eq]
            by_cases h1 : S3 = S1
            · subst h1
              have hsub : ((K1.erase t1 ∪ (K2.erase t2 ∪ {u})).filter fun t => H.hit t = S3) ⊆ K1.erase t1 := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exact h
                · rcases mem_union.mp h with h2 | h3
                  · exact absurd ((mem_filter.mp (mem_erase.mp h2).2).2.symm.trans (mem_filter.mp ht).2) hS21
                  · exact absurd (mem_singleton.mp h3 ▸ (mem_filter.mp ht).2) hu_neS1
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1K, hK1])
            · by_cases h2 : S3 = S2
              · subst h2
                have hsub : ((K1.erase t1 ∪ (K2.erase t2 ∪ {u})).filter fun t => H.hit t = S3) ⊆ K2.erase t2 := fun t ht => by
                  rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                  · exact absurd ((mem_filter.mp ht).2.symm.trans (mem_filter.mp (mem_erase.mp h).2).2) hS21
                  · rcases mem_union.mp h with h2' | h3
                    · exact h2'
                    · exact absurd (mem_singleton.mp h3 ▸ (mem_filter.mp ht).2) hu_neS2
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht2K, hK2_card])
              · have hsub : ((K1.erase t1 ∪ (K2.erase t2 ∪ {u})).filter fun t => H.hit t = S3) ⊆ {u} := fun t ht => by
                  rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                  · exact absurd ((mem_filter.mp ht).2.symm.trans (mem_filter.mp (mem_erase.mp h).2).2) h1
                  · rcases mem_union.mp h with h2' | h3
                    · exact absurd ((mem_filter.mp ht).2.symm.trans (mem_filter.mp (mem_erase.mp h2').2).2) h2
                    · exact h3
                exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
          have hno4 : ∀ c1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ c2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
              c1 ≠ c2 → (((T.erase t1).erase t2).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3 := fun c1 _ c2 _ _ => by
            -- By hmax5, c1 CANNOT lie in BOTH S1 and S2 (else deg(c1) >= 6)!
            have hnot_both : ¬ (c1 ∈ S1 ∧ c1 ∈ S2) := fun ⟨h1, h2⟩ => by
              have hsub : K1 ∪ K2 ⊆ T.filter fun t => c1 ∈ H.hit t := union_subset
                (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.symm ▸ h1⟩)
                (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.symm ▸ h2⟩)
              have hc := (card_le_card hsub).trans (hmax5 c1)
              rw [card_union_of_disjoint hdisj12_K, hK1, hK2_card] at hc; omega
            rw [hRem_eq]
            by_cases hc1S1 : c1 ∈ S1
            · have hc1n2 : c1 ∉ S2 := fun h => hnot_both ⟨hc1S1, h⟩
              have hsub : ((K1.erase t1 ∪ (K2.erase t2 ∪ {u})).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ K1.erase t1 ∪ {u} := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exact mem_union_left _ h
                · rcases mem_union.mp h with h2 | h3
                  · exfalso; have := (mem_filter.mp ht).2.1; rw [(mem_filter.mp (mem_erase.mp h2).2).2] at this; exact hc1n2 this
                  · exact mem_union_right _ h3
              exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_erase_of_mem ht1K, hK1, card_singleton]))
            · have hsub : ((K1.erase t1 ∪ (K2.erase t2 ∪ {u})).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ K2.erase t2 ∪ {u} := fun t ht => by
                rcases mem_union.mp (mem_filter.mp ht).1 with h | h
                · exfalso; have := (mem_filter.mp ht).2.1; rw [(mem_filter.mp (mem_erase.mp h).2).2] at this; exact hc1S1 this
                · exact h
              exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_erase_of_mem ht2K, hK2_card, card_singleton]))
          obtain ⟨f, hf⟩ := bal5_hall5_of_pair hL3 hlin hb3 H T hT_def hT7 t1 t2 ht1T ht2T ht12 cp hno5 hno4 hno3
          exact ⟨t1, t2, cp, f, ht1T, ht2T, ht12, hdisj, (mem_inter.mp hcp_in).1, (mem_inter.mp hcp_in).2, hf⟩
      · -- K1 is the UNIQUE 3-clone! Pick any u ∈ T \ K1 with H.hit u ≠ univ \ S1, pair (t1 ∈ K1, u)!
        push Not at hK2
        have huniq : ∀ S2 : Finset (Fin 6), S2 ≠ S1 → (T.filter fun t => H.hit t = S2).card ≤ 2 := fun S2 hne => by
          have := hnoC3 S2; have := hK2 S2 hne; omega
        have hS1c_ne : Finset.univ \ S1 ≠ S1 := fun heq => by
          obtain ⟨t0, ht0⟩ := card_pos.mp (by rw [hK1]; omega : 0 < K1.card)
          have ht0T := (mem_filter.mp ht0).1
          have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [← hL3, ← hT_def]; exact ht0T
          have hS1_3 : S1.card = 3 := (mem_filter.mp ht0).2 ▸ H.hit_card_eq_three hlin hb3 t0 ht0'
          obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < S1.card)
          exact (mem_sdiff.mp (heq.symm ▸ hc)).2 hc
        have hR4_card : (T \ K1).card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hT7, hK1]
        have hpos_u : 0 < ((T \ K1) \ (T.filter fun t => H.hit t = Finset.univ \ S1)).card := by
          have hle2 := huniq (Finset.univ \ S1) hS1c_ne
          have hsub : (T.filter fun t => H.hit t = Finset.univ \ S1) ⊆ T \ K1 := fun t ht =>
            mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hm => hS1c_ne ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hm).2)⟩
          rw [card_sdiff_of_subset hsub, hR4_card]; omega
        obtain ⟨u, hu⟩ := card_pos.mp hpos_u
        have huR4 := (mem_sdiff.mp hu).1; have huT := (mem_sdiff.mp huR4).1
        have hu_neS1 : H.hit u ≠ S1 := fun h => (mem_sdiff.mp huR4).2 (mem_filter.mpr ⟨huT, h⟩)
        have hu_neS1c : H.hit u ≠ Finset.univ \ S1 := fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huT, h⟩)
        obtain ⟨t1, ht1K, hdisj, hav⟩ := k3_disj_from_noncomp hL3 hlin hb3 H T hT_def S1 hK1 u huT hu_neS1 hu_neS1c
        have ht1T := (mem_filter.mp ht1K).1
        have ht1_ne_u : t1 ≠ u := fun h => hu_neS1 (h ▸ (mem_filter.mp ht1K).2)
        obtain ⟨cp, hcp_in, hno5⟩ := bal5_pick_cp hL3 hlin hb3 H T hT_def hT7 hmax5 t1 u ht1T huT ht1_ne_u hav
        have hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
            (((T.erase t1).erase u).filter fun t => H.hit t = S3).card ≤ 2 := fun S3 _ => by
          by_cases h1 : S3 = S1
          · subst h1
            have hsub : (((T.erase t1).erase u).filter fun t => H.hit t = S3) ⊆ K1.erase t1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1K, hK1])
          · exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (huniq S3 h1)
        have hno4 : ∀ c1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ c2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
            c1 ≠ c2 → (((T.erase t1).erase u).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3 := fun c1 _ c2 _ hc12 => by
          let F := T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t
          have hF_le4 : F.card ≤ 4 := (card_le_card (fun t ht => mem_filter.mpr ⟨by rw [← hL3, ← hT_def]; exact (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)).trans
            (H.card_hit_two_le_four hlin hb3 c1 c2 hc12)
          by_cases hF4 : F.card = 4
          · by_cases h12S1 : c1 ∈ S1 ∧ c2 ∈ S1
            · -- t1 ∈ F!
              have ht1F : t1 ∈ F := mem_filter.mpr ⟨ht1T, (mem_filter.mp ht1K).2.symm ▸ h12S1.1, (mem_filter.mp ht1K).2.symm ▸ h12S1.2⟩
              have hsub : (((T.erase t1).erase u).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ F.erase t1 := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1F, hF4])
            · -- F ∩ K1 = ∅ => F = T \ K1 => u ∈ F!
              have hF_sub : F ⊆ T \ K1 := fun t ht => mem_sdiff.mpr ⟨(mem_filter.mp ht).1, fun hm =>
                h12S1 ⟨(mem_filter.mp hm).2 ▸ (mem_filter.mp ht).2.1, (mem_filter.mp hm).2 ▸ (mem_filter.mp ht).2.2⟩⟩
              have hF_eq : F = T \ K1 := eq_of_subset_of_card_le hF_sub (by rw [hF4, hR4_card])
              have huF : u ∈ F := hF_eq.symm ▸ huR4
              have hsub : (((T.erase t1).erase u).filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t) ⊆ F.erase u := fun t ht =>
                mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
                  mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem huF, hF4])
          · have hle3 : F.card ≤ 3 := by omega
            exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans hle3
        obtain ⟨f, hf⟩ := bal5_hall5_of_pair hL3 hlin hb3 H T hT_def hT7 t1 u ht1T huT ht1_ne_u cp hno5 hno4 hno3
        exact ⟨t1, u, cp, f, ht1T, huT, ht1_ne_u, hdisj, (mem_inter.mp hcp_in).1, (mem_inter.mp hcp_in).2, hf⟩
    · -- No 3-clone!
      push Not at hK3
      have hnoK3 : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 2 := fun S3 => by
        have := hnoC3 S3; have := hK3 S3; omega
      -- Branch 2: some F4(c1, c2) exists!
      by_cases hF4_ex : ∃ c1 c2 : Fin 6, c1 ≠ c2 ∧ (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card = 4
      · obtain ⟨c1, c2, h12, hF4⟩ := hF4_ex
        obtain ⟨t1, ht1F, t2, ht2T, ht12, hdisj, hav⟩ := exists_valid_pair_of_F4 hL3 hlin hb3 H T hT_def hT7 hP_ge6 hnoK3 c1 c2 h12 hF4
        have ht1T := (mem_filter.mp ht1F).1
        obtain ⟨cp, hcp_in, hno5⟩ := bal5_pick_cp hL3 hlin hb3 H T hT_def hT7 hmax5 t1 t2 ht1T ht2T ht12 hav
        have hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
            (((T.erase t1).erase t2).filter fun t => H.hit t = S3).card ≤ 2 := fun S3 _ =>
          (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (hnoK3 S3)
        have hno4 : ∀ d1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ d2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
            d1 ≠ d2 → (((T.erase t1).erase t2).filter fun t => d1 ∈ H.hit t ∧ d2 ∈ H.hit t).card ≤ 3 := fun d1 _ d2 _ hd12 => by
          let Fd := T.filter fun t => d1 ∈ H.hit t ∧ d2 ∈ H.hit t
          have hFd_le4 : Fd.card ≤ 4 := (card_le_card (fun t ht => mem_filter.mpr ⟨by rw [← hL3, ← hT_def]; exact (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)).trans
            (H.card_hit_two_le_four hlin hb3 d1 d2 hd12)
          by_cases hFd4 : Fd.card = 4
          · have hset_eq : ({c1, c2} : Finset (Fin 6)) = {d1, d2} := by
              by_contra hne_s
              obtain ⟨S3, hS3⟩ := two_F4_implies_K3 hL3 hlin hb3 H T hT_def hT7 hmax5 c1 c2 d1 d2 h12 hd12 hF4 hFd4 hne_s
              have := hnoK3 S3; omega
            have ht1Fd : t1 ∈ Fd := by
              have hd1in : d1 ∈ ({c1, c2} : Finset (Fin 6)) := hset_eq.symm ▸ mem_insert_self d1 {d2}
              have hd2in : d2 ∈ ({c1, c2} : Finset (Fin 6)) := hset_eq.symm ▸ mem_insert_of_mem (mem_singleton_self d2)
              refine mem_filter.mpr ⟨ht1T, ?_, ?_⟩
              · rcases mem_insert.mp hd1in with rfl | h; exact (mem_filter.mp ht1F).2.1; rw [mem_singleton.mp h]; exact (mem_filter.mp ht1F).2.2
              · rcases mem_insert.mp hd2in with rfl | h; exact (mem_filter.mp ht1F).2.1; rw [mem_singleton.mp h]; exact (mem_filter.mp ht1F).2.2
            have hsub : (((T.erase t1).erase t2).filter fun t => d1 ∈ H.hit t ∧ d2 ∈ H.hit t) ⊆ Fd.erase t1 := fun t ht =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).1,
                mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp ht).1).2).2, (mem_filter.mp ht).2⟩⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht1Fd, hFd4])
          · have hle3 : Fd.card ≤ 3 := by omega
            exact (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans hle3
        obtain ⟨f, hf⟩ := bal5_hall5_of_pair hL3 hlin hb3 H T hT_def hT7 t1 t2 ht1T ht2T ht12 cp hno5 hno4 hno3
        exact ⟨t1, t2, cp, f, ht1T, ht2T, ht12, hdisj, (mem_inter.mp hcp_in).1, (mem_inter.mp hcp_in).2, hf⟩
      · -- Branch 3: no K3, no F4!
        push Not at hF4_ex
        have hnoF4 : ∀ c1 c2 : Fin 6, c1 ≠ c2 → (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 3 := fun c1 c2 h12 => by
          have hle4 : (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 4 :=
            (card_le_card (fun t ht => mem_filter.mpr ⟨by rw [← hL3, ← hT_def]; exact (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩)).trans
              (H.card_hit_two_le_four hlin hb3 c1 c2 h12)
          have := hF4_ex c1 c2 h12; omega
        obtain ⟨t1, ht1T, t2, ht2T, ht12, hdisj, hav⟩ := exists_valid_pair_of_no_K3_no_F4 hL3 hlin hb3 H T hT_def hT7 hP_ge6 hnoK3 hnoF4
        obtain ⟨cp, hcp_in, hno5⟩ := bal5_pick_cp hL3 hlin hb3 H T hT_def hT7 hmax5 t1 t2 ht1T ht2T ht12 hav
        have hno3 : ∀ S3 : Finset (Fin 6), S3 ⊆ (Finset.univ : Finset (Fin 6)).erase cp →
            (((T.erase t1).erase t2).filter fun t => H.hit t = S3).card ≤ 2 := fun S3 _ =>
          (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (hnoK3 S3)
        have hno4 : ∀ d1 ∈ (Finset.univ : Finset (Fin 6)).erase cp, ∀ d2 ∈ (Finset.univ : Finset (Fin 6)).erase cp,
            d1 ≠ d2 → (((T.erase t1).erase t2).filter fun t => d1 ∈ H.hit t ∧ d2 ∈ H.hit t).card ≤ 3 := fun d1 _ d2 _ hd12 =>
          (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans (hnoF4 d1 d2 hd12)
        obtain ⟨f, hf⟩ := bal5_hall5_of_pair hL3 hlin hb3 H T hT_def hT7 t1 t2 ht1T ht2T ht12 cp hno5 hno4 hno3
        exact ⟨t1, t2, cp, f, ht1T, ht2T, ht12, hdisj, (mem_inter.mp hcp_in).1, (mem_inter.mp hcp_in).2, hf⟩

end E19H1Bal6Color

open Finset E19H1Infra E19H1Bal6Color in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro L L3 hlin hb3 v0 hv0 Star T hT7 hP_ge6 hnoC2 hnoC3 star hstar_inj hstar_mem
  obtain ⟨H, hv0H, hstarH⟩ := build_H1Star_from_star L hlin hb3 v0 hv0 star hstar_inj
    (fun c => by
      have hm := hstar_mem c
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2⟩)
  have hT_eq : T = L3.filter fun b => H.v0 ∉ b := by dsimp only [T]; rw [hv0H]
  have hStar_eq : Star = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := by dsimp only [Star, L3]; rw [hv0H]
  have hnoC2_H : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t := fun c => by
    obtain ⟨t, htT, hdisj⟩ := hnoC2 (H.starTri c) (hStar_eq.symm ▸ mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩)
    exact ⟨t, htT, (H.disjoint_starTri_iff t (hv0H.symm ▸ (mem_filter.mp htT).2) c).mp hdisj⟩
  have hnoC3_H : ∀ S3 : Finset (Fin 6), (T.filter fun t => H.hit t = S3).card ≤ 3 := fun S3 => by
    have hsub_star : S3.image H.starTri ⊆ Star := fun s hs => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp hs; exact hStar_eq.symm ▸ mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
    have hsub_t : (T.filter fun t => H.hit t = S3) ⊆
        T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3.image H.starTri := fun t ht => by
      have htT := (mem_filter.mp ht).1; have hhit := (mem_filter.mp ht).2
      refine mem_filter.mpr ⟨htT, ?_⟩
      rw [hStar_eq, H.star_hit_eq_image t (hv0H.symm ▸ (mem_filter.mp htT).2), hhit]
    exact (card_le_card hsub_t).trans (hnoC3 (S3.image H.starTri) hsub_star)
  have hdisj_t_star : ∀ t ∈ T, ∀ c : Fin 6, c ∈ H.avail t → Disjoint t (H.starTri c) := fun t ht c hc =>
    (H.disjoint_starTri_iff t (hv0H.symm ▸ (mem_filter.mp ht).2) c).mpr hc
  obtain ⟨p1, p2, cp, f, hp1T, hp2T, _hp12, hdisj12, hcp1, hcp2, hf⟩ :=
    exists_bal5_coloring_T7 rfl hlin hb3 H T hT_eq hT7 hP_ge6 hnoC2_H hnoC3_H
  let RemT := (T.erase p1).erase p2
  let R5 : Finset (Fin 6) := Finset.univ.erase cp
  have hR5 : R5.card = 5 := by rw [card_erase_of_mem (mem_univ cp), card_univ, Fintype.card_fin]
  let eqv5 : Fin 5 ≃ ↑R5 := (Fintype.equivFinOfCardEq ((Fintype.card_coe R5).trans hR5)).symm
  let cols : Fin 5 → Fin 6 := fun i => (eqv5 i).1
  have hcols_inj : Function.Injective cols := fun i j h => eqv5.injective (Subtype.ext h)
  let tcol : Fin 5 → Finset (Fin 13) := fun i => (f.symm (eqv5 i)).1
  have htcol_inj : Function.Injective tcol := fun i j h => eqv5.injective (f.symm.injective (Subtype.ext h))
  have htcol_T : ∀ i : Fin 5, tcol i ∈ T := fun i => (mem_erase.mp (mem_erase.mp (f.symm (eqv5 i)).2).2).2
  let c3' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6 := fun A =>
    if hv0A : H.v0 ∈ A.1 then (H.hstar_all A.1 A.2 hv0A).choose
    else if h1 : A.1 = p1 then cp
    else if h2 : A.1 = p2 then cp
    else (f ⟨A.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hT_eq.symm ▸ mem_filter.mpr ⟨A.2, hv0A⟩⟩⟩⟩).1
  let S : Fin 6 → Finset (Fin 13) := fun c =>
    if h : c = cp then H.starTri cp ∪ p1 ∪ p2
    else H.starTri c ∪ (f.symm ⟨c, mem_erase.mpr ⟨h, mem_univ c⟩⟩).1
  have hS_cov : ∀ A, A.1 ⊆ S (c3' A) := fun A => by
    dsimp only [c3']
    by_cases hv0A : H.v0 ∈ A.1
    · rw [dif_pos hv0A]
      set c := (H.hstar_all A.1 A.2 hv0A).choose
      have hspec : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hv0A).choose_spec
      rw [← hspec]; dsimp only [S]
      by_cases hcp : c = cp
      · rw [dif_pos hcp, hcp]; exact subset_union_left.trans subset_union_left
      · rw [dif_neg hcp]; exact subset_union_left
    · rw [dif_neg hv0A]
      by_cases h1 : A.1 = p1
      · rw [dif_pos h1, h1]; dsimp only [S]; rw [dif_pos rfl]; exact subset_union_right.trans subset_union_left
      · rw [dif_neg h1]
        by_cases h2 : A.1 = p2
        · rw [dif_pos h2, h2]; dsimp only [S]; rw [dif_pos rfl]; exact subset_union_right
        · rw [dif_neg h2]
          set t : ↑RemT := ⟨A.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hT_eq.symm ▸ mem_filter.mpr ⟨A.2, hv0A⟩⟩⟩⟩
          have hne : (f t).1 ≠ cp := (mem_erase.mp (f t).2).1
          dsimp only [S]; rw [dif_neg hne]
          have hback : (f.symm ⟨(f t).1, mem_erase.mpr ⟨hne, mem_univ _⟩⟩).1 = A.1 :=
            congrArg Subtype.val (f.symm_apply_apply t)
          rw [hback]; exact subset_union_right
  have hc3_spec : ∀ A,
      (H.v0 ∈ A.1 ∧ A.1 = H.starTri (c3' A)) ∨
      (H.v0 ∉ A.1 ∧ A.1 = p1 ∧ c3' A = cp) ∨
      (H.v0 ∉ A.1 ∧ A.1 = p2 ∧ c3' A = cp) ∨
      (∃ h : A.1 ∈ RemT, H.v0 ∉ A.1 ∧ c3' A = (f ⟨A.1, h⟩).1) := fun A => by
    by_cases hv0A : H.v0 ∈ A.1
    · left; refine ⟨hv0A, ?_⟩
      have h : c3' A = (H.hstar_all A.1 A.2 hv0A).choose := by dsimp only [c3']; rw [dif_pos hv0A]
      rw [h]; exact (H.hstar_all A.1 A.2 hv0A).choose_spec.symm
    · by_cases h1 : A.1 = p1
      · right; left; exact ⟨hv0A, h1, by dsimp only [c3']; rw [dif_neg hv0A, dif_pos h1]⟩
      · by_cases h2 : A.1 = p2
        · right; right; left; exact ⟨hv0A, h2, by dsimp only [c3']; rw [dif_neg hv0A, dif_neg h1, dif_pos h2]⟩
        · right; right; right
          refine ⟨mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hT_eq.symm ▸ mem_filter.mpr ⟨A.2, hv0A⟩⟩⟩, hv0A, ?_⟩
          dsimp only [c3']; rw [dif_neg hv0A, dif_neg h1, dif_neg h2]
  have hc3_proper : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hAB hne heq
    have hdisj : Disjoint A.1 B.1 := by
      rcases hc3_spec A with ⟨_, hA⟩ | ⟨_, hA1, hAc⟩ | ⟨_, hA2, hAc⟩ | ⟨hAR, _, hAc⟩ <;>
      rcases hc3_spec B with ⟨_, hB⟩ | ⟨_, hB1, hBc⟩ | ⟨_, hB2, hBc⟩ | ⟨hBR, _, hBc⟩
      · exact absurd (Subtype.ext (hA.trans (heq ▸ hB.symm))) hAB
      · rw [hA, heq, hBc, hB1]; exact (hdisj_t_star p1 hp1T cp hcp1).symm
      · rw [hA, heq, hBc, hB2]; exact (hdisj_t_star p2 hp2T cp hcp2).symm
      · rw [hA, heq, hBc]; exact (hdisj_t_star B.1 (mem_erase.mp (mem_erase.mp hBR).2).2 _ (hf ⟨B.1, hBR⟩)).symm
      · rw [hB, ← heq, hAc, hA1]; exact hdisj_t_star p1 hp1T cp hcp1
      · exact absurd (Subtype.ext (hA1.trans hB1.symm)) hAB
      · rw [hA1, hB2]; exact hdisj12
      · exact absurd (hBc.symm.trans (heq.symm.trans hAc)) (mem_erase.mp (f ⟨B.1, hBR⟩).2).1
      · rw [hB, ← heq, hAc, hA2]; exact hdisj_t_star p2 hp2T cp hcp2
      · rw [hA2, hB1]; exact hdisj12.symm
      · exact absurd (Subtype.ext (hA2.trans hB2.symm)) hAB
      · exact absurd (hBc.symm.trans (heq.symm.trans hAc)) (mem_erase.mp (f ⟨B.1, hBR⟩).2).1
      · rw [hB, ← heq, hAc]; exact hdisj_t_star A.1 (mem_erase.mp (mem_erase.mp hAR).2).2 _ (hf ⟨A.1, hAR⟩)
      · exact absurd (hAc.symm.trans (heq.trans hBc)) (mem_erase.mp (f ⟨A.1, hAR⟩).2).1
      · exact absurd (hAc.symm.trans (heq.trans hBc)) (mem_erase.mp (f ⟨A.1, hAR⟩).2).1
      · have hteq : (⟨A.1, hAR⟩ : ↑RemT) = ⟨B.1, hBR⟩ := f.injective (Subtype.ext (hAc.symm.trans (heq.trans hBc)))
        have hval : A.1 = B.1 := congrArg (fun x : ↑RemT => x.1) hteq
        exact absurd (Subtype.ext hval) hAB
    exact (not_disjoint_iff_nonempty_inter.mpr hne) hdisj
  refine ⟨c3', S, cols, tcol, hc3_proper, hS_cov, hcols_inj, htcol_inj, htcol_T, fun i => by
    dsimp only [S, cols, tcol]; rw [dif_neg (mem_erase.mp (eqv5 i).2).1, hstarH]⟩
