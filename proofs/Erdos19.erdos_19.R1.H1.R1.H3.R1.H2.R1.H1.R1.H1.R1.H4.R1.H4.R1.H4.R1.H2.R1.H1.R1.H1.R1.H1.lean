import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, Case C3 / Pasch)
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
# H1 Schedule Closers Part 2: Case C3 (Pasch)
-/

namespace E19H1Closers2
open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

/- Case C3 (Pasch in `H.T`) closer for both `|H.T| = 6` and `|H.T| = 7` -/

/-- Helper 1 for C3 `|R| = 2` (`m = 4`, `sum_rem <= 10`, `n1 <= 3`): every color has load `<= 3`. -/
lemma c3_r2_load_le3
    (Sch : Fin 13 → Finset (Fin 4)) (forbid : Fin 13 → Finset (Fin 4))
    (d3 need_rem : Fin 13 → ℕ) (Fset : Fin 4 → Finset (Fin 13))
    (tight_v : Fin 13)
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hforb_le_d3 : ∀ v, 0 < need_rem v → (forbid v).card ≤ d3 v)
    (hd3_act : ∀ v, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2)
    (hFcard : ∀ c, (Fset c).card ≤ 3)
    (hFinter : ∀ c1 c2, c1 ≠ c2 → (Fset c1 ∩ Fset c2).card ≤ 1)
    (hFinter_d2 : ∀ c1 c2, c1 ≠ c2 → ∀ v ∈ Fset c1 ∩ Fset c2, d3 v = 2)
    (hsum10 : ∑ v : Fin 13, need_rem v ≤ 10)
    (hn1_le3 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 3)
    (htight_n1 : ∀ v, d3 v = 1 → d3 tight_v = 1)
    (hnr1_le3 : ∀ v, d3 v = 1 → need_rem v ≤ 3)
    (hnr1_tight : d3 tight_v = 1 → need_rem tight_v ≤ 2)
    (hnr2_le2 : ∀ v, d3 v = 2 → need_rem v ≤ 2)
    (hgt1_d2 : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2).card ≤ 1)
    (hno_3_and_u6 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 3 →
      ∀ v, d3 v = 2 → need_rem v ≤ 1)
    (hcut : ∀ c_hi c_lo : Fin 4,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 4), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (c : Fin 4) :
    (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3 := by
  by_contra hgt3
  have hge4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by omega
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  have hex_lo : ∃ c_lo : Fin 4, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 2 := by
    by_contra hno; push Not at hno
    have hge12 : 12 ≤ ∑ c' : Fin 4, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
      calc 12 = ∑ _c' : Fin 4, 3 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
    omega
  obtain ⟨c_lo, hlo⟩ := hex_lo
  obtain ⟨R, hcR, hclonotR, hRge3, hRcut⟩ := hcut c c_lo (by omega)
  have hRpos : 0 < R.card := card_pos.mpr ⟨c, hcR⟩
  have hRle3 : R.card ≤ 3 := by
    have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hcnt3 : (Finset.univ.filter fun v : Fin 13 => need_rem v = 3).card ≤
      (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card - 1 := by
    by_cases hn1_0 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 0
    · have hemp : (Finset.univ.filter fun v : Fin 13 => need_rem v = 3) = ∅ := by
        ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h3
        rcases hd3_act v (by omega) with hd1 | hd2
        · have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hd1⟩⟩
          omega
        · have := hnr2_le2 v hd2; omega
      rw [hemp, card_empty]; omega
    · obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card)
      have ht1 : d3 tight_v = 1 := htight_n1 v0 (mem_filter.mp hv0).2
      have hsub : (Finset.univ.filter fun v : Fin 13 => need_rem v = 3) ⊆
          (Finset.univ.filter fun v : Fin 13 => d3 v = 1).erase tight_v := by
        intro v hv
        have h3 := (mem_filter.mp hv).2
        have hd1 : d3 v = 1 := by
          rcases hd3_act v (by omega) with h1 | h2; exact h1; have := hnr2_le2 v h2; omega
        have hne : v ≠ tight_v := fun h => by subst h; have := hnr1_tight ht1; omega
        exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ v, hd1⟩⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ tight_v, ht1⟩)])
  have hRcases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by omega
  rcases hRcases with hR1 | hR2 | hR3
  · have hReq : R = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcR) (by rw [card_singleton, hR1])).symm
    have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆
        (Finset.univ.filter fun v : Fin 13 => need_rem v = 3) ∪
        (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2) := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hcov_rc : Finset.univ.erase c ⊆ (Sch v).erase c ∪ forbid v := by
        intro x hx
        have hxnotR : x ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hx).1
        rcases hRcut c hcR v hvSch x hxnotR with h1 | h2
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, h1⟩)
        · exact mem_union_right _ h2
      have hcard_rc : 3 ≤ (need_rem v - 1) + (forbid v).card := by
        have h1 : (Finset.univ.erase c).card ≤ ((Sch v).erase c).card + (forbid v).card :=
          (card_le_card hcov_rc).trans (card_union_le _ _)
        rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, card_erase_of_mem hvSch, hSch_c v] at h1
        exact h1
      have hfd := hforb_le_d3 v hnr_pos
      rcases hd3_act v hnr_pos with h1 | h2
      · have := hnr1_le3 v h1
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, by omega⟩)
      · have := hnr2_le2 v h2
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h2, by omega⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2]; omega : 0 < (R.erase c).card)
      have h1 := hRge3 c2 (mem_of_mem_erase hc2)
      have h2 : (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card ≤
          ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card :=
        single_le_sum (f := fun x : Fin 4 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          (fun _ _ => Nat.zero_le _) hc2
      omega
    have hRc2 : (Finset.univ \ R).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2]
    obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hRc2
    have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
    have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
    have hsumRc_le3 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
        (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card ≤ 3 := by
      have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
      have hdisj : Disjoint R (Finset.univ \ R) := disjoint_sdiff
      have hsp := sum_union hdisj (f := fun x : Fin 4 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
      rw [hun, hsum_all, hBeq, sum_pair hbne] at hsp; omega
    let X := (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v) ∪
      (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v)
    have hX_le3 : X.card ≤ 3 := (card_union_le _ _).trans hsumRc_le3
    rw [sum_load_over_sub] at hsumR_ge7
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
        (if v ∈ X then need_rem v - 1 else 0) +
        (if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      by_cases hvX : v ∈ X
      · rw [if_pos hvX]
        have hb_mem : b1 ∈ Sch v ∨ b2 ∈ Sch v := by
          rcases mem_union.mp hvX with h1 | h2
          · exact Or.inl (mem_filter.mp h1).2
          · exact Or.inr (mem_filter.mp h2).2
        have hle_sub : (Sch v ∩ R).card ≤ need_rem v - 1 := by
          rcases hb_mem with h1 | h2
          · have hsub : Sch v ∩ R ⊆ (Sch v).erase b1 := fun y hy =>
              mem_erase.mpr ⟨fun h => hb1notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem h1, hSch_c v] at this; exact this
          · have hsub : Sch v ∩ R ⊆ (Sch v).erase b2 := fun y hy =>
              mem_erase.mpr ⟨fun h => hb2notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem h2, hSch_c v] at this; exact this
        omega
      · rw [if_neg hvX]
        have hb1notS : b1 ∉ Sch v := fun h => hvX (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        have hb2notS : b2 ∉ Sch v := fun h => hvX (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        have hf1 : b1 ∈ forbid v := (hRcut x hxR v hxSch b1 hb1notR).resolve_left hb1notS
        have hf2 : b2 ∈ forbid v := (hRcut x hxR v hxSch b2 hb2notR).resolve_left hb2notS
        rw [if_pos (mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩)]
        have hle : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        omega
    have hsum_le : ∑ v : Fin 13, (Sch v ∩ R).card ≤
        (∑ v ∈ X, (need_rem v - 1)) + ∑ v ∈ Fset b1 ∩ Fset b2, need_rem v := by
      calc _ ≤ ∑ v : Fin 13, ((if v ∈ X then need_rem v - 1 else 0) +
              (if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0)) := sum_le_sum fun v _ => hpt v
        _ = (∑ v : Fin 13, if v ∈ X then need_rem v - 1 else 0) +
            (∑ v : Fin 13, if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0) := sum_add_distrib
        _ = _ := by rw [sum_ite_mem, univ_inter, sum_ite_mem, univ_inter]
    have hX_ub : ∑ v ∈ X, (need_rem v - 1) ≤ X.card + (Finset.univ.filter fun v : Fin 13 => need_rem v = 3).card := by
      calc ∑ v ∈ X, (need_rem v - 1)
          ≤ ∑ v ∈ X, (1 + if need_rem v = 3 then 1 else 0) := sum_le_sum fun v _ => by
              by_cases hpos : 0 < need_rem v
              · rcases hd3_act v hpos with hd1 | hd2
                · have := hnr1_le3 v hd1; split_ifs <;> omega
                · have := hnr2_le2 v hd2; split_ifs <;> omega
              · split_ifs <;> omega
        _ = X.card + (X.filter fun v => need_rem v = 3).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
        _ ≤ X.card + (Finset.univ.filter fun v : Fin 13 => need_rem v = 3).card :=
              Nat.add_le_add_left (card_le_card (filter_subset_filter _ (subset_univ X))) _
    by_cases h3 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 3
    · have hF_le1 : ∑ v ∈ Fset b1 ∩ Fset b2, need_rem v ≤ 1 := by
        calc _ ≤ ∑ _v ∈ Fset b1 ∩ Fset b2, 1 := sum_le_sum fun v hv => hno_3_and_u6 h3 v (hFinter_d2 b1 b2 hbne v hv)
          _ = (Fset b1 ∩ Fset b2).card := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ 1 := hFinter b1 b2 hbne
      omega
    · have hF_le2 : ∑ v ∈ Fset b1 ∩ Fset b2, need_rem v ≤ 2 := by
        calc _ ≤ ∑ _v ∈ Fset b1 ∩ Fset b2, 2 := sum_le_sum fun v hv => hnr2_le2 v (hFinter_d2 b1 b2 hbne v hv)
          _ = 2 * (Fset b1 ∩ Fset b2).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 2 := by have := hFinter b1 b2 hbne; omega
      omega
  · have hsumR_ge10 : 10 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 6 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 6 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); omega
      omega
    have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
      have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun x : Fin 4 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hclonotR, hsum_all] at hle; omega
    have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆ Fset c_lo := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hnotS : c_lo ∉ Sch v := fun h => by
        have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      exact hforb_mem v c_lo ((hRcut c hcR v hvSch c_lo hclonotR).resolve_left hnotS) hnr_pos
    have := (card_le_card hsub).trans (hFcard c_lo); omega

/-- Helper 2 for C3 `|R| = 3, |P| <= 5` (`m = 5`, `sum_rem <= 13`, `n1 <= 3`): every color has load `<= 3`. -/
lemma c3_r3_load_le3
    (Sch : Fin 13 → Finset (Fin 5)) (forbid : Fin 13 → Finset (Fin 5))
    (d3 need_rem : Fin 13 → ℕ) (Fset : Fin 5 → Finset (Fin 13))
    (isStar : Fin 5 → Prop) [DecidablePred isStar]
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hforb_le_d3 : ∀ v, 0 < need_rem v → (forbid v).card ≤ d3 v)
    (hd3_act : ∀ v, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2)
    (hFcard : ∀ c, (Fset c).card ≤ 3)
    (hFstar_card : ∀ c, isStar c → (Fset c).card ≤ 2)
    (hFnonstar_d2 : ∀ c, ¬ isStar c → ∀ v ∈ Fset c, d3 v = 2)
    (hFstar_disj : ∀ c1 c2, c1 ≠ c2 → isStar c1 → isStar c2 → Fset c1 ∩ Fset c2 = ∅)
    (hFinter : ∀ c1 c2, c1 ≠ c2 → (Fset c1 ∩ Fset c2).card ≤ 1)
    (hFinter_d2 : ∀ c1 c2, c1 ≠ c2 → ∀ v ∈ Fset c1 ∩ Fset c2, d3 v = 2)
    (hsum13 : ∑ v : Fin 13, need_rem v ≤ 13)
    (hn1_le3 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 3)
    (hnr1_le4 : ∀ v, d3 v = 1 → need_rem v ≤ 4)
    (hnr2_le2 : ∀ v, d3 v = 2 → need_rem v ≤ 2)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (c : Fin 5) :
    (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3 := by
  by_contra hgt3
  have hge4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by omega
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  have hex_lo : ∃ c_lo : Fin 5, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 2 := by
    by_contra hno; push Not at hno
    have hge15 : 15 ≤ ∑ c' : Fin 5, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
      calc 15 = ∑ _c' : Fin 5, 3 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
        _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
    omega
  obtain ⟨c_lo, hlo⟩ := hex_lo
  obtain ⟨R, hcR, hclonotR, hRge3, hRcut⟩ := hcut c c_lo (by omega)
  have hRpos : 0 < R.card := card_pos.mpr ⟨c, hcR⟩
  have hRle4 : R.card ≤ 4 := by
    have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hRcases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by omega
  rcases hRcases with hR1 | hR2 | hR3 | hR4
  · -- |R| = 1: R = {c}, |R^c| = 4 -> every v in A_c has d3 v = 1 -> |A_c| <= n1 <= 3!
    have hReq : R = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcR) (by rw [card_singleton, hR1])).symm
    have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆ Finset.univ.filter fun v : Fin 13 => d3 v = 1 := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hcov_rc : Finset.univ.erase c ⊆ (Sch v).erase c ∪ forbid v := by
        intro x hx
        have hxnotR : x ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hx).1
        rcases hRcut c hcR v hvSch x hxnotR with h1 | h2
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, h1⟩)
        · exact mem_union_right _ h2
      have hcard_rc : 4 ≤ (need_rem v - 1) + (forbid v).card := by
        have h1 : (Finset.univ.erase c).card ≤ ((Sch v).erase c).card + (forbid v).card :=
          (card_le_card hcov_rc).trans (card_union_le _ _)
        rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, card_erase_of_mem hvSch, hSch_c v] at h1
        exact h1
      have hfd := hforb_le_d3 v hnr_pos
      rcases hd3_act v hnr_pos with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ v, h1⟩
      · have := hnr2_le2 v h2; omega
    have := (card_le_card hsub).trans hn1_le3; omega
  · -- |R| = 2: sum_R >= 7, |R^c| = 3 -> for every v, |Sch v cap R| <= |Sch v cap R^c| => sum_R <= 6!
    have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2]; omega : 0 < (R.erase c).card)
      have h1 := hRge3 c2 (mem_of_mem_erase hc2)
      have h2 : (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card ≤
          ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card :=
        single_le_sum (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          (fun _ _ => Nat.zero_le _) hc2
      omega
    have hsumRc_le6 : ∑ x ∈ Finset.univ \ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card ≤ 6 := by
      have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
      have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
        (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
      rw [hun, hsum_all] at hsp; omega
    rw [sum_load_over_sub] at hsumR_ge7 hsumRc_le6
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ (Sch v ∩ (Finset.univ \ R)).card := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      have hcov_rc : Finset.univ \ R ⊆ (Sch v ∩ (Finset.univ \ R)) ∪ forbid v := by
        intro y hy
        rcases hRcut x hxR v hxSch y (mem_sdiff.mp hy).2 with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨h1, hy⟩)
        · exact mem_union_right _ h2
      have hcard_rc : 3 ≤ (Sch v ∩ (Finset.univ \ R)).card + (forbid v).card := by
        have h1 : (Finset.univ \ R).card ≤ (Sch v ∩ (Finset.univ \ R)).card + (forbid v).card :=
          (card_le_card hcov_rc).trans (card_union_le _ _)
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2] at h1; exact h1
      have hfd := hforb_le_d3 v hnr_pos
      have hdisj : Disjoint (Sch v ∩ R) (Sch v ∩ (Finset.univ \ R)) :=
        disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hun_s : (Sch v ∩ R) ∪ (Sch v ∩ (Finset.univ \ R)) = Sch v := by
        ext y; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => h.elim And.left And.left, fun hy => if hr : y ∈ R then Or.inl ⟨hy, hr⟩ else Or.inr ⟨hy, hr⟩⟩
      have hsp_v : (Sch v ∩ R).card + (Sch v ∩ (Finset.univ \ R)).card = need_rem v := by
        rw [← card_union_of_disjoint hdisj, hun_s, hSch_c v]
      have hleR : (Sch v ∩ R).card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
      rcases hd3_act v hnr_pos with h1 | h2
      · omega
      · have := hnr2_le2 v h2; omega
    have hsum_le : ∑ v : Fin 13, (Sch v ∩ R).card ≤ ∑ v : Fin 13, (Sch v ∩ (Finset.univ \ R)).card :=
      sum_le_sum fun v _ => hpt v
    omega
  · -- |R| = 3: sum_R >= 10, |R^c| = 2, sum_{R^c} <= 3 -> X = N1 (3), b1,b2 stars => F1 cap F2 empty!
    have hsumR_ge10 : 10 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 6 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 6 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); omega
      omega
    have hRc2 : (Finset.univ \ R).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3]
    obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hRc2
    have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
    have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
    have hsumRc_le3 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
        (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card ≤ 3 := by
      have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
      have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
        (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
      rw [hun, hsum_all, hBeq, sum_pair hbne] at hsp; omega
    let A1 := Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v
    let A2 := Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v
    let X := A1 ∪ A2
    have hX_le3 : X.card ≤ 3 := (card_union_le _ _).trans hsumRc_le3
    have hAc_sub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆ X ∪ (Fset b1 ∩ Fset b2) := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      by_cases hvX : v ∈ X
      · exact mem_union_left _ hvX
      · apply mem_union_right
        have hb1notS : b1 ∉ Sch v := fun h => hvX (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        have hb2notS : b2 ∉ Sch v := fun h => hvX (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        exact mem_inter.mpr
          ⟨hforb_mem v b1 ((hRcut c hcR v hvSch b1 hb1notR).resolve_left hb1notS) hnr_pos,
           hforb_mem v b2 ((hRcut c hcR v hvSch b2 hb2notR).resolve_left hb2notS) hnr_pos⟩
    have hX_ge3 : 3 ≤ X.card := by
      have h1 := (card_le_card hAc_sub).trans (card_union_le _ _)
      have h2 := hFinter b1 b2 hbne; omega
    have hF_nonempty : (Fset b1 ∩ Fset b2).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have h1 := (card_le_card hAc_sub).trans (card_union_le _ _)
      rw [hemp, card_empty] at h1; omega
    have hX_eq3 : X.card = 3 := by omega
    have hA1A2_disj : Disjoint A1 A2 := by
      have hu := card_union_add_card_inter A1 A2
      change A1.card + A2.card ≤ 3 at hsumRc_le3
      have h0 : (A1 ∩ A2).card = 0 := by change X.card + (A1 ∩ A2).card = A1.card + A2.card at hu; omega
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    rw [sum_load_over_sub] at hsumR_ge10
    have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
        (if v ∈ X then need_rem v - 1 else 0) +
        (if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0) := by
      intro v
      by_cases h0 : (Sch v ∩ R).card = 0
      · omega
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
      by_cases hvX : v ∈ X
      · rw [if_pos hvX]
        have hb_mem : b1 ∈ Sch v ∨ b2 ∈ Sch v := by
          rcases mem_union.mp hvX with h1 | h2
          · exact Or.inl (mem_filter.mp h1).2
          · exact Or.inr (mem_filter.mp h2).2
        have hle_sub : (Sch v ∩ R).card ≤ need_rem v - 1 := by
          rcases hb_mem with h1 | h2
          · have hsub : Sch v ∩ R ⊆ (Sch v).erase b1 := fun y hy =>
              mem_erase.mpr ⟨fun h => hb1notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem h1, hSch_c v] at this; exact this
          · have hsub : Sch v ∩ R ⊆ (Sch v).erase b2 := fun y hy =>
              mem_erase.mpr ⟨fun h => hb2notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem h2, hSch_c v] at this; exact this
        omega
      · rw [if_neg hvX]
        have hb1notS : b1 ∉ Sch v := fun h => hvX (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        have hb2notS : b2 ∉ Sch v := fun h => hvX (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩))
        have hf1 : b1 ∈ forbid v := (hRcut x hxR v hxSch b1 hb1notR).resolve_left hb1notS
        have hf2 : b2 ∈ forbid v := (hRcut x hxR v hxSch b2 hb2notR).resolve_left hb2notS
        rw [if_pos (mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩)]
        have hle : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        omega
    have hsum_le : ∑ v : Fin 13, (Sch v ∩ R).card ≤
        (∑ v ∈ X, (need_rem v - 1)) + ∑ v ∈ Fset b1 ∩ Fset b2, need_rem v := by
      calc _ ≤ ∑ v : Fin 13, ((if v ∈ X then need_rem v - 1 else 0) +
              (if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0)) := sum_le_sum fun v _ => hpt v
        _ = (∑ v : Fin 13, if v ∈ X then need_rem v - 1 else 0) +
            (∑ v : Fin 13, if v ∈ Fset b1 ∩ Fset b2 then need_rem v else 0) := sum_add_distrib
        _ = _ := by rw [sum_ite_mem, univ_inter, sum_ite_mem, univ_inter]
    have hF_le2 : ∑ v ∈ Fset b1 ∩ Fset b2, need_rem v ≤ 2 := by
      calc _ ≤ ∑ _v ∈ Fset b1 ∩ Fset b2, 2 := sum_le_sum fun v hv => hnr2_le2 v (hFinter_d2 b1 b2 hbne v hv)
        _ = 2 * (Fset b1 ∩ Fset b2).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 := by have := hFinter b1 b2 hbne; omega
    have hX_ge8 : 8 ≤ ∑ v ∈ X, (need_rem v - 1) := by omega
    -- Every v in X must have d3 v = 1! Otherwise at most 2 in X have d3=1 -> sum <= 3+3+1=7 < 8!
    have hX_all_d1 : ∀ v ∈ X, d3 v = 1 := by
      intro v hv
      by_contra hne1
      have hv_le1 : need_rem v - 1 ≤ 1 := by
        by_cases hpos : 0 < need_rem v
        · rcases hd3_act v hpos with h1 | h2
          · exact absurd h1 hne1
          · have := hnr2_le2 v h2; omega
        · omega
      have hrest_le6 : ∑ w ∈ X.erase v, (need_rem w - 1) ≤ 6 := by
        calc _ ≤ ∑ _w ∈ X.erase v, 3 := sum_le_sum fun w _ => by
                  by_cases hpos : 0 < need_rem w
                  · rcases hd3_act w hpos with h1 | h2
                    · have := hnr1_le4 w h1; omega
                    · have := hnr2_le2 w h2; omega
                  · omega
          _ = 3 * (X.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 6 := by rw [card_erase_of_mem hv, hX_eq3]
      rw [← add_sum_erase X _ hv] at hX_ge8; omega
    -- Also every v in X has need_rem v >= 3 (otherwise sum <= 3+3+1=7), so Sch v cap R is nonempty!
    have hX_sub_F : X ⊆ Fset b1 ∪ Fset b2 := by
      intro v hv
      have hnr_ge2 : 2 ≤ need_rem v := by
        by_contra hlt2
        have hrest_le6 : ∑ w ∈ X.erase v, (need_rem w - 1) ≤ 6 := by
          calc _ ≤ ∑ _w ∈ X.erase v, 3 := sum_le_sum fun w _ => by
                    have := hnr1_le4 w (hX_all_d1 w (mem_of_mem_erase ‹_›)); omega
            _ = 3 * (X.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 6 := by rw [card_erase_of_mem hv, hX_eq3]
        rw [← add_sum_erase X _ hv] at hX_ge8; omega
      have hSchR_pos : 0 < (Sch v ∩ R).card := by
        by_contra h0
        have hle1 : (Sch v).card ≤ 1 := by
          have hsub : Sch v ⊆ {b1, b2} := fun y hy => by
            by_cases hyR : y ∈ R
            · exfalso; exact h0 (card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, hyR⟩⟩)
            · rw [← hBeq]; exact mem_sdiff.mpr ⟨mem_univ y, hyR⟩
          rcases mem_union.mp hv with hv1 | hv2
          · have hnot2 : b2 ∉ Sch v := fun h => disjoint_left.mp hA1A2_disj hv1 (mem_filter.mpr ⟨mem_univ v, h⟩)
            have hsub1 : Sch v ⊆ {b1} := fun y hy => by
              rcases mem_insert.mp (hsub hy) with rfl | h2
              · exact mem_singleton_self _
              · exact absurd (mem_singleton.mp h2 ▸ hy) hnot2
            exact (card_le_card hsub1).trans (by rw [card_singleton])
          · have hnot1 : b1 ∉ Sch v := fun h => disjoint_right.mp hA1A2_disj hv2 (mem_filter.mpr ⟨mem_univ v, h⟩)
            have hsub2 : Sch v ⊆ {b2} := fun y hy => by
              rcases mem_insert.mp (hsub hy) with rfl | h2
              · exact absurd hy hnot1
              · exact h2
            exact (card_le_card hsub2).trans (by rw [card_singleton])
        rw [hSch_c v] at hle1; omega
      obtain ⟨x, hx⟩ := card_pos.mp hSchR_pos
      have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
      rcases mem_union.mp hv with hv1 | hv2
      · have hnot2 : b2 ∉ Sch v := fun h => disjoint_left.mp hA1A2_disj hv1 (mem_filter.mpr ⟨mem_univ v, h⟩)
        exact mem_union_right _ (hforb_mem v b2 ((hRcut x hxR v hxSch b2 hb2notR).resolve_left hnot2) (by omega))
      · have hnot1 : b1 ∉ Sch v := fun h => disjoint_right.mp hA1A2_disj hv2 (mem_filter.mpr ⟨mem_univ v, h⟩)
        exact mem_union_left _ (hforb_mem v b1 ((hRcut x hxR v hxSch b1 hb1notR).resolve_left hnot1) (by omega))
    -- Now X (size 3, all d3=1) subset Fset b1 union Fset b2 => BOTH b1 and b2 must be stars!
    have hb1_star : isStar b1 := by
      by_contra hns
      have hsub2 : X ⊆ Fset b2 := fun v hv => by
        rcases mem_union.mp (hX_sub_F hv) with h1 | h2
        · have := hFnonstar_d2 b1 hns v h1; have := hX_all_d1 v hv; omega
        · exact h2
      by_cases hb2s : isStar b2
      · have := (card_le_card hsub2).trans (hFstar_card b2 hb2s); omega
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < X.card)
        have := hFnonstar_d2 b2 hb2s v (hsub2 hv); have := hX_all_d1 v hv; omega
    have hb2_star : isStar b2 := by
      by_contra hns
      have hsub1 : X ⊆ Fset b1 := fun v hv => by
        rcases mem_union.mp (hX_sub_F hv) with h1 | h2
        · exact h1
        · have := hFnonstar_d2 b2 hns v h2; have := hX_all_d1 v hv; omega
      have := (card_le_card hsub1).trans (hFstar_card b1 hb1_star); omega
    rw [hFstar_disj b1 b2 hbne hb1_star hb2_star] at hF_nonempty
    exact not_nonempty_empty hF_nonempty
  · -- |R| = 4: sum_R >= 4 + 3*3 = 13 => load(c_lo) = 0 => A_c subset Fset(c_lo) (<= 3 < 4)!
    have hsumR_ge13 : 13 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
      rw [← add_sum_erase R _ hcR]
      have hrest : 9 ≤ ∑ x ∈ R.erase c, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        calc 9 = ∑ _x ∈ R.erase c, 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR4]
          _ ≤ _ := sum_le_sum fun x hx => by have := hRge3 x (mem_of_mem_erase hx); omega
      omega
    have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
      have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hclonotR, hsum_all] at hle; omega
    have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆ Fset c_lo := by
      intro v hv
      have hvSch : c ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c, hvSch⟩
      have hnotS : c_lo ∉ Sch v := fun h => by
        have hpos : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      exact hforb_mem v c_lo ((hRcut c hcR v hvSch c_lo hclonotR).resolve_left hnotS) hnr_pos
    have := (card_le_card hsub).trans (hFcard c_lo); omega

/-- Helper 3 for C3 `|R| = 3, |P| <= 5`: no load-3 color can sit at index `3` or `4` (at most 3 load-3 colors),
AND if `n1 = 0`, at most 1 color has load 3; if `n1 = 1`, at most 2 colors have load 3! -/
lemma c3_r3_load3_cnt
    (Sch : Fin 13 → Finset (Fin 5)) (forbid : Fin 13 → Finset (Fin 5))
    (d3 need_rem : Fin 13 → ℕ) (Fset : Fin 5 → Finset (Fin 13))
    (isStar : Fin 5 → Prop) [DecidablePred isStar]
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hforb_mem : ∀ v c, c ∈ forbid v → 0 < need_rem v → v ∈ Fset c)
    (hforb_le_d3 : ∀ v, 0 < need_rem v → (forbid v).card ≤ d3 v)
    (hd3_act : ∀ v, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2)
    (hFcard : ∀ c, (Fset c).card ≤ 3)
    (hFstar_card : ∀ c, isStar c → (Fset c).card ≤ 2)
    (hFnonstar_d2 : ∀ c, ¬ isStar c → ∀ v ∈ Fset c, d3 v = 2)
    (hFinter : ∀ c1 c2, c1 ≠ c2 → (Fset c1 ∩ Fset c2).card ≤ 1)
    (hFinter_d2 : ∀ c1 c2, c1 ≠ c2 → ∀ v ∈ Fset c1 ∩ Fset c2, d3 v = 2)
    (hload_le3 : ∀ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3)
    (hP_le5 : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v).card ≤ 5)
    (hsum13 : ∑ v : Fin 13, need_rem v ≤ 13)
    (hP3_lt12 : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v).card ≤ 3 →
      ∑ v : Fin 13, need_rem v ≤ 11)
    (hsum_n1_0 : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1).card = 0 →
      ∑ v : Fin 13, need_rem v ≤ 9)
    (hsum_n1_1 : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1).card = 1 →
      ∑ v : Fin 13, need_rem v ≤ 11 ∧ ∀ v, d3 v = 1 → need_rem v ≤ 3)
    (hnr1_le4 : ∀ v, d3 v = 1 → need_rem v ≤ 4)
    (hnr2_le2 : ∀ v, d3 v = 2 → need_rem v ≤ 2)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v)) :
    (Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3).card ≤ 3 ∧
    ((Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1).card = 0 →
      (Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3).card ≤ 1) ∧
    ((Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1).card = 1 →
      (Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3).card ≤ 2) := by
  have hsum_all := sum_load_eq_sum_need Sch need_rem hSch_c
  let C3 := Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3
  let P := Finset.univ.filter fun v : Fin 13 => 0 < need_rem v
  let N1 := Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1
  change P.card ≤ 5 at hP_le5
  change P.card ≤ 3 → ∑ v : Fin 13, need_rem v ≤ 11 at hP3_lt12
  have hC3_le3 : C3.card ≤ 3 := by
    by_contra hgt3
    have hge4 : 4 ≤ C3.card := by omega
    have hlt5 : C3.card ≤ 4 := by
      by_contra h5
      have hle5 : C3.card ≤ 5 := (card_le_univ C3).trans (by rw [Fintype.card_fin])
      have hall : C3 = Finset.univ := eq_univ_of_card C3 (by rw [Fintype.card_fin]; omega)
      have h15 : ∑ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 15 := by
        calc _ = ∑ _c : Fin 5, 3 := sum_congr rfl fun c _ => by
                have hcC3 : c ∈ C3 := hall.symm ▸ mem_univ c
                exact (mem_filter.mp hcC3).2
          _ = 15 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
      omega
    have hC3_eq4 : C3.card = 4 := by omega
    have hcomp1 : (Finset.univ \ C3).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ C3), card_univ, Fintype.card_fin, hC3_eq4]
    obtain ⟨c_lo, hc_lo_eq⟩ := card_eq_one.mp hcomp1
    have hclonot : c_lo ∉ C3 := (mem_sdiff.mp (hc_lo_eq ▸ mem_singleton_self c_lo)).2
    have hsumC3 : ∑ c ∈ C3, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 12 := by
      calc _ = ∑ _c ∈ C3, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 12 := by rw [sum_const, smul_eq_mul, hC3_eq4]
    have hlo_le1 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 1 := by
      have hun : C3 ∪ {c_lo} = Finset.univ := by rw [← hc_lo_eq]; exact union_sdiff_of_subset (subset_univ C3)
      have hsp := sum_union (disjoint_singleton_right.mpr hclonot)
        (f := fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card)
      rw [hun, hsum_all, sum_singleton, hsumC3] at hsp; omega
    have hsumP_eq : ∑ v : Fin 13, need_rem v = ∑ v ∈ P, need_rem v := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun v => 0 < need_rem v) need_rem]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ 0 < need_rem v), need_rem v = 0 :=
        sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
      change ∑ v ∈ P, need_rem v + _ = ∑ v ∈ P, need_rem v
      omega
    have hge12 : 12 ≤ ∑ v ∈ P, need_rem v := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card)
        (subset_univ C3) (fun _ _ _ => Nat.zero_le _)
      omega
    have hP_ge4 : 4 ≤ P.card := by
      by_contra hlt4
      have := hP3_lt12 (by omega); omega
    have hP_notF : 2 ≤ (P \ Fset c_lo).card := by
      by_cases hs : isStar c_lo
      · have h1 := hFstar_card c_lo hs
        have h2 : P.card - (Fset c_lo).card ≤ (P \ Fset c_lo).card := le_card_sdiff _ _
        omega
      · by_cases h5 : P.card = 5
        · have h1 := hFcard c_lo
          have h2 : P.card - (Fset c_lo).card ≤ (P \ Fset c_lo).card := le_card_sdiff _ _
          omega
        · have hN1_ge2 : 2 ≤ N1.card := by
            by_contra hlt2
            have hle10 : ∑ v ∈ P, need_rem v ≤ 10 := by
              rw [← sum_filter_add_sum_filter_not P (fun v => d3 v = 1) need_rem]
              have h1 : ∑ v ∈ P.filter (fun v => d3 v = 1), need_rem v ≤ 4 * (P.filter (fun v => d3 v = 1)).card := by
                calc _ ≤ ∑ _v ∈ P.filter (fun v => d3 v = 1), 4 := sum_le_sum fun v hv => hnr1_le4 v (mem_filter.mp hv).2
                  _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
              have h2 : ∑ v ∈ P.filter (fun v => ¬ d3 v = 1), need_rem v ≤ 2 * (P.filter (fun v => ¬ d3 v = 1)).card := by
                calc _ ≤ ∑ _v ∈ P.filter (fun v => ¬ d3 v = 1), 2 := sum_le_sum fun v hv => by
                          rcases hd3_act v (mem_filter.mp (mem_filter.mp hv).1).2 with hd1 | hd2
                          · exact absurd hd1 (mem_filter.mp hv).2
                          · exact hnr2_le2 v hd2
                  _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
              have hpf : (P.filter (fun v => d3 v = 1)).card = N1.card := by
                congr 1; ext v; simp only [mem_filter, mem_univ, true_and, P, N1]
              have hcp := card_filter_add_card_filter_not (s := P) (p := fun v => d3 v = 1)
              omega
            omega
          have hsub : N1 ⊆ P \ Fset c_lo := fun v hv =>
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1⟩,
              fun hf => by have := hFnonstar_d2 c_lo hs v hf; have := (mem_filter.mp hv).2.2; omega⟩
          exact hN1_ge2.trans (card_le_card hsub)
    have hdiff_pos : 0 < ((P \ Fset c_lo) \ (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v)).card := by
      have := le_card_sdiff (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v) (P \ Fset c_lo); omega
    obtain ⟨v, hv⟩ := card_pos.mp hdiff_pos
    have hvP : 0 < need_rem v := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2
    have hvnotF : v ∉ Fset c_lo := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    have hvnotA : c_lo ∉ Sch v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)
    obtain ⟨c0, hc0⟩ := card_pos.mp (by rw [hSch_c v]; exact hvP)
    have hc0_C3 : c0 ∈ C3 := by
      by_contra hnot; have heq : c0 = c_lo := mem_singleton.mp (hc_lo_eq ▸ mem_sdiff.mpr ⟨mem_univ c0, hnot⟩)
      exact hvnotA (heq ▸ hc0)
    have hc0_load : (Finset.univ.filter fun w : Fin 13 => c0 ∈ Sch w).card = 3 := (mem_filter.mp hc0_C3).2
    obtain ⟨R, hc0R, hclonotR, _, hRcut⟩ := hcut c0 c_lo (by omega)
    rcases hRcut c0 hc0R v hc0 c_lo hclonotR with h1 | h2
    · exact hvnotA h1
    · exact hvnotF (hforb_mem v c_lo h2 hvP)
  refine ⟨hC3_le3, ?_, ?_⟩
  · -- Fact B: N1 = 0 => sum <= 9 => |C3| <= 1
    intro hN1_0
    have hsum9 := hsum_n1_0 hN1_0
    change N1.card = 0 at hN1_0
    have hall_nr2 : ∀ v : Fin 13, need_rem v ≤ 2 := fun v => by
      by_cases hpos : 0 < need_rem v
      · rcases hd3_act v hpos with h1 | h2
        · exfalso
          have : 0 < N1.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hpos, h1⟩⟩
          omega
        · exact hnr2_le2 v h2
      · omega
    by_contra hgt1
    change ¬ C3.card ≤ 1 at hgt1
    have hC3_ge2 : 2 ≤ C3.card := by omega
    obtain ⟨c_hi, hc_hi⟩ := card_pos.mp (by omega : 0 < C3.card)
    have hhi3 : (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card = 3 := (mem_filter.mp hc_hi).2
    have hex_lo : ∃ c_lo : Fin 5, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 1 := by
      by_contra hno; push Not at hno
      have hge10 : 10 ≤ ∑ c' : Fin 5, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch v).card := by
        calc 10 = ∑ _c' : Fin 5, 2 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
          _ ≤ _ := sum_le_sum fun c' _ => by have := hno c'; omega
      omega
    obtain ⟨c_lo, hlo1⟩ := hex_lo
    obtain ⟨R, hcR, hclonotR, hRge2, hRcut⟩ := hcut c_hi c_lo (by omega)
    have hRpos : 0 < R.card := card_pos.mpr ⟨c_hi, hcR⟩
    have hRle4 : R.card ≤ 4 := by
      have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hRcases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by omega
    rcases hRcases with hR1 | hR2 | hR3 | hR4
    · have hReq : R = {c_hi} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcR) (by rw [card_singleton, hR1])).symm
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card)
      have hvSch : c_hi ∈ Sch v := (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c_hi, hvSch⟩
      have hcov : Finset.univ.erase c_hi ⊆ (Sch v).erase c_hi ∪ forbid v := fun x hx => by
        have hxnotR : x ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hx).1
        rcases hRcut c_hi hcR v hvSch x hxnotR with h1 | h2
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, h1⟩)
        · exact mem_union_right _ h2
      have h1 : (Finset.univ.erase c_hi).card ≤ ((Sch v).erase c_hi).card + (forbid v).card :=
        (card_le_card hcov).trans (card_union_le _ _)
      rw [card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin, card_erase_of_mem hvSch, hSch_c v] at h1
      have hfd := hforb_le_d3 v hnr_pos
      have hd2 : d3 v ≤ 2 := by rcases hd3_act v hnr_pos with h | h <;> omega
      have := hall_nr2 v; omega
    · -- |R| = 2: sum_R >= 5, every v with Sch v cap R != empty has |Sch v cap R| <= 1 and |Sch v cap R^c| >= 1 => sum_R <= sum_{R^c}, contradiction with sum <= 9!
      have hsumR_ge5 : 5 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        rw [← add_sum_erase R _ hcR]
        obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2]; omega : 0 < (R.erase c_hi).card)
        have h1 := hRge2 c2 (mem_of_mem_erase hc2)
        have h2 : (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card ≤
            ∑ x ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card :=
          single_le_sum (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
            (fun _ _ => Nat.zero_le _) hc2
        omega
      have hsumRc_le4 : ∑ x ∈ Finset.univ \ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card ≤ 4 := by
        have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
        have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        rw [hun, hsum_all] at hsp; omega
      rw [sum_load_over_sub] at hsumR_ge5 hsumRc_le4
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ (Sch v ∩ (Finset.univ \ R)).card := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hcov : Finset.univ \ R ⊆ (Sch v ∩ (Finset.univ \ R)) ∪ forbid v := fun y hy => by
          rcases hRcut x hxR v hxSch y (mem_sdiff.mp hy).2 with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨h1, hy⟩)
          · exact mem_union_right _ h2
        have h1 : 3 ≤ (Sch v ∩ (Finset.univ \ R)).card + (forbid v).card := by
          have := (card_le_card hcov).trans (card_union_le _ _)
          rwa [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2] at this
        have hfd := hforb_le_d3 v hnr_pos
        have hd2 : d3 v ≤ 2 := by rcases hd3_act v hnr_pos with h | h <;> omega
        have hdisj : Disjoint (Sch v ∩ R) (Sch v ∩ (Finset.univ \ R)) :=
          disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hun_s : (Sch v ∩ R) ∪ (Sch v ∩ (Finset.univ \ R)) = Sch v := by
          ext y; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun hy => if hr : y ∈ R then Or.inl ⟨hy, hr⟩ else Or.inr ⟨hy, hr⟩⟩
        have hsp_v : (Sch v ∩ R).card + (Sch v ∩ (Finset.univ \ R)).card = need_rem v := by
          rw [← card_union_of_disjoint hdisj, hun_s, hSch_c v]
        have := hall_nr2 v; omega
      have := sum_le_sum (s := Finset.univ) fun v _ => hpt v; omega
    · -- |R| = 3: sum_R >= 7, sum_{R^c} <= 2, R^c = {b1, b2} -> sum_R <= |X| + 2 <= 4 < 7!
      have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        rw [← add_sum_erase R _ hcR]
        have hrest : 4 ≤ ∑ x ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 4 = ∑ _x ∈ R.erase c_hi, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
            _ ≤ _ := sum_le_sum fun x hx => by have := hRge2 x (mem_of_mem_erase hx); omega
        omega
      have hRc2 : (Finset.univ \ R).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3]
      obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hRc2
      have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
      have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
      have hsumRc_le2 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
          (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card ≤ 2 := by
        have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
        have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        rw [hun, hsum_all, hBeq, sum_pair hbne] at hsp; omega
      let X := (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v) ∪
        (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v)
      have hX_le2 : X.card ≤ 2 := (card_union_le _ _).trans hsumRc_le2
      rw [sum_load_over_sub] at hsumR_ge7
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
          (if v ∈ X then 1 else 0) + (if v ∈ Fset b1 ∩ Fset b2 then 2 else 0) := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hnr2 := hall_nr2 v
        by_cases hvX : v ∈ X
        · rw [if_pos hvX]
          have hle1 : (Sch v ∩ R).card ≤ 1 := by
            rcases mem_union.mp hvX with h1 | h2
            · have hsub : Sch v ∩ R ⊆ (Sch v).erase b1 := fun y hy =>
                mem_erase.mpr ⟨fun h => hb1notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mp h1).2, hSch_c v] at this; omega
            · have hsub : Sch v ∩ R ⊆ (Sch v).erase b2 := fun y hy =>
                mem_erase.mpr ⟨fun h => hb2notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mp h2).2, hSch_c v] at this; omega
          omega
        · rw [if_neg hvX]
          have hb1notS : b1 ∉ Sch v := fun h => hvX (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩))
          have hb2notS : b2 ∉ Sch v := fun h => hvX (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩))
          have hf1 := (hRcut x hxR v hxSch b1 hb1notR).resolve_left hb1notS
          have hf2 := (hRcut x hxR v hxSch b2 hb2notR).resolve_left hb2notS
          rw [if_pos (mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩)]
          have : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
          omega
      have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 4 := by
        calc _ ≤ ∑ v : Fin 13, ((if v ∈ X then 1 else 0) + (if v ∈ Fset b1 ∩ Fset b2 then 2 else 0)) :=
                sum_le_sum fun v _ => hpt v
          _ = X.card + 2 * (Fset b1 ∩ Fset b2).card := by
                rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one,
                    sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
          _ ≤ 2 + 2 * 1 := Nat.add_le_add hX_le2 (Nat.mul_le_mul_left 2 (hFinter b1 b2 hbne))
          _ = 4 := rfl
      omega
    · -- |R| = 4: sum_R >= 9 => load(c_lo) = 0 => sum_R <= 2 * |Fset c_lo| <= 6 < 9!
      have hsumR_ge9 : 9 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        rw [← add_sum_erase R _ hcR]
        have hrest : 6 ≤ ∑ x ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 6 = ∑ _x ∈ R.erase c_hi, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR4]
            _ ≤ _ := sum_le_sum fun x hx => by have := hRge2 x (mem_of_mem_erase hx); omega
        omega
      have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
        have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert hclonotR, hsum_all] at hle; omega
      rw [sum_load_over_sub] at hsumR_ge9
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ if v ∈ Fset c_lo then 2 else 0 := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · split_ifs <;> omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hnotS : c_lo ∉ Sch v := fun h => by
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
          omega
        rw [if_pos (hforb_mem v c_lo ((hRcut x hxR v hxSch c_lo hclonotR).resolve_left hnotS) hnr_pos)]
        have : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        have := hall_nr2 v; omega
      have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 6 := by
        calc _ ≤ ∑ v : Fin 13, (if v ∈ Fset c_lo then 2 else 0) := sum_le_sum fun v _ => hpt v
          _ = 2 * (Fset c_lo).card := by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
          _ ≤ 6 := by have := hFcard c_lo; omega
      omega
  · -- Fact C: N1 = 1 => sum <= 11, unique v1 in N1 has need_rem <= 3 => |C3| <= 2
    intro hN1_1
    obtain ⟨hsum11, hn1_le3⟩ := hsum_n1_1 hN1_1
    obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp hN1_1
    have hv1_d1 : d3 v1 = 1 := (mem_filter.mp (hv1_eq ▸ mem_singleton_self v1)).2.2
    have hnr_le2_ne : ∀ v : Fin 13, v ≠ v1 → need_rem v ≤ 2 := fun v hne => by
      by_cases hpos : 0 < need_rem v
      · rcases hd3_act v hpos with h1 | h2
        · exfalso
          have hmem : v ∈ Finset.univ.filter fun w : Fin 13 => 0 < need_rem w ∧ d3 w = 1 :=
            mem_filter.mpr ⟨mem_univ v, hpos, h1⟩
          rw [hv1_eq, mem_singleton] at hmem; exact hne hmem
        · exact hnr2_le2 v h2
      · omega
    by_contra hgt2
    change ¬ C3.card ≤ 2 at hgt2
    have hC3_eq3 : C3.card = 3 := by omega
    obtain ⟨c_hi, hc_hi⟩ := card_pos.mp (by omega : 0 < C3.card)
    have hhi3 : (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card = 3 := (mem_filter.mp hc_hi).2
    have hex_lo : ∃ c_lo : Fin 5, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card ≤ 1 := by
      by_contra hno; push Not at hno
      have hsumC3 : ∑ c ∈ C3, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 9 := by
        calc _ = ∑ _c ∈ C3, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
          _ = 9 := by rw [sum_const, smul_eq_mul, hC3_eq3]
      have hsumRest : 4 ≤ ∑ c ∈ Finset.univ \ C3, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
        calc 4 = ∑ _c ∈ Finset.univ \ C3, 2 := by
                rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ C3), card_univ, Fintype.card_fin, hC3_eq3]
          _ ≤ _ := sum_le_sum fun c _ => by have := hno c; omega
      have hun : C3 ∪ (Finset.univ \ C3) = Finset.univ := union_sdiff_of_subset (subset_univ C3)
      have hsp := sum_union (disjoint_sdiff (s := C3) (t := Finset.univ))
        (f := fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card)
      rw [hun, hsum_all] at hsp; omega
    obtain ⟨c_lo, hlo1⟩ := hex_lo
    obtain ⟨R, hcR, hclonotR, hRge2, hRcut⟩ := hcut c_hi c_lo (by omega)
    have hRpos : 0 < R.card := card_pos.mpr ⟨c_hi, hcR⟩
    have hRle4 : R.card ≤ 4 := by
      have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hRcases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by omega
    rcases hRcases with hR1 | hR2 | hR3 | hR4
    · have hReq : R = {c_hi} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcR) (by rw [card_singleton, hR1])).symm
      have hsub : (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v) ⊆ {v1} := by
        intro v hv
        have hvSch : c_hi ∈ Sch v := (mem_filter.mp hv).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨c_hi, hvSch⟩
        have hcov : Finset.univ.erase c_hi ⊆ (Sch v).erase c_hi ∪ forbid v := fun x hx => by
          have hxnotR : x ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hx).1
          rcases hRcut c_hi hcR v hvSch x hxnotR with h1 | h2
          · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, h1⟩)
          · exact mem_union_right _ h2
        have h1 : 4 ≤ (need_rem v - 1) + (forbid v).card := by
          have := (card_le_card hcov).trans (card_union_le _ _)
          rwa [card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin, card_erase_of_mem hvSch, hSch_c v] at this
        have hfd := hforb_le_d3 v hnr_pos
        by_contra hne
        have hne1 : v ≠ v1 := fun h => hne (mem_singleton.mpr h)
        have h2 := hnr_le2_ne v hne1
        have hd2 : d3 v ≤ 2 := by rcases hd3_act v hnr_pos with h | h <;> omega
        omega
      have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · -- |R| = 2: every v has |Sch v cap R| <= 1, and v1 has |Sch v1 cap R^c| >= 2, others >= 1 => sum_R = 5, A_c1 U A_c2 = P (size 5), R^c has 2 of C3 => load(c_lo) = 0 => P subset Fset(c_lo) (<= 3 < 5)!
      have hsumR_ge5 : 5 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        rw [← add_sum_erase R _ hcR]
        obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hcR, hR2]; omega : 0 < (R.erase c_hi).card)
        have h1 := hRge2 c2 (mem_of_mem_erase hc2)
        have h2 : (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card ≤
            ∑ x ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card :=
          single_le_sum (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
            (fun _ _ => Nat.zero_le _) hc2
        omega
      have hsumRc_le6 : ∑ x ∈ Finset.univ \ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card ≤ 6 := by
        have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
        have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        rw [hun, hsum_all] at hsp; omega
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ 1 ∧ (0 < (Sch v ∩ R).card →
          (Sch v ∩ R).card ≤ (Sch v ∩ (Finset.univ \ R)).card) := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · exact ⟨by omega, fun h => by omega⟩
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hcov : Finset.univ \ R ⊆ (Sch v ∩ (Finset.univ \ R)) ∪ forbid v := fun y hy => by
          rcases hRcut x hxR v hxSch y (mem_sdiff.mp hy).2 with h1 | h2
          · exact mem_union_left _ (mem_inter.mpr ⟨h1, hy⟩)
          · exact mem_union_right _ h2
        have h1 : 3 ≤ (Sch v ∩ (Finset.univ \ R)).card + (forbid v).card := by
          have := (card_le_card hcov).trans (card_union_le _ _)
          rwa [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR2] at this
        have hfd := hforb_le_d3 v hnr_pos
        have hdisj : Disjoint (Sch v ∩ R) (Sch v ∩ (Finset.univ \ R)) :=
          disjoint_left.mpr fun y h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hun_s : (Sch v ∩ R) ∪ (Sch v ∩ (Finset.univ \ R)) = Sch v := by
          ext y; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun hy => if hr : y ∈ R then Or.inl ⟨hy, hr⟩ else Or.inr ⟨hy, hr⟩⟩
        have hsp_v : (Sch v ∩ R).card + (Sch v ∩ (Finset.univ \ R)).card = need_rem v := by
          rw [← card_union_of_disjoint hdisj, hun_s, hSch_c v]
        by_cases hv : v = v1
        · have := hn1_le3 v (hv ▸ hv1_d1); have hd1 : d3 v = 1 := hv ▸ hv1_d1; exact ⟨by omega, fun _ => by omega⟩
        · have := hnr_le2_ne v hv; have hd2 : d3 v ≤ 2 := by rcases hd3_act v hnr_pos with h | h <;> omega
          exact ⟨by omega, fun _ => by omega⟩
      -- sum_R = 5! Because sum_R <= |P| <= 5 (each v in P contributes <= 1)!
      have hsumR_le5 : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 5 := by
        calc _ ≤ ∑ v : Fin 13, if v ∈ P then 1 else 0 := sum_le_sum fun v _ => by
                  by_cases hvP : v ∈ P
                  · rw [if_pos hvP]; exact (hpt v).1
                  · rw [if_neg hvP]
                    have hnr0 : need_rem v = 0 := by
                      have : ¬ 0 < need_rem v := fun h => hvP (mem_filter.mpr ⟨mem_univ v, h⟩)
                      omega
                    have : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
                    omega
          _ = P.card := by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
          _ ≤ 5 := hP_le5
      rw [sum_load_over_sub] at hsumR_ge5
      have hsumR_eq5 : ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card = 5 := by
        rw [sum_load_over_sub]; omega
      -- Therefore R contains ONLY 1 element of C3 (c_hi, load 3; other element has load 2), so R^c contains 2 elements of C3!
      have hC3_in_R : (C3 ∩ R).card ≤ 1 := by
        by_contra hgt1
        have hsubR : C3 ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
        have h6 : ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card = 6 := by
          calc _ = ∑ _x ∈ R, 3 := sum_congr rfl fun x hx => by
                  have hxI : x ∈ C3 ∩ R := hsubR.symm ▸ hx
                  exact (mem_filter.mp (mem_inter.mp hxI).1).2
            _ = 6 := by rw [sum_const, smul_eq_mul, hR2]
        omega
      have hC3_out_ge2 : 2 ≤ (C3 \ R).card := by
        have hsp := card_sdiff_add_card_inter C3 R; omega
      have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
        have hsub : insert c_lo (C3 \ R) ⊆ Finset.univ \ R := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx2
          · exact mem_sdiff.mpr ⟨mem_univ x, hclonotR⟩
          · exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx2).2⟩
        have hclonot2 : c_lo ∉ C3 \ R := fun h => by
          have := (mem_filter.mp (mem_sdiff.mp h).1).2; omega
        have hle := sum_le_sum_of_subset_of_nonneg
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert hclonot2] at hle
        have hge6 : 6 ≤ ∑ x ∈ C3 \ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 6 ≤ 3 * (C3 \ R).card := by omega
            _ = ∑ _x ∈ C3 \ R, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = _ := sum_congr rfl fun x hx => ((mem_filter.mp (mem_sdiff.mp hx).1).2).symm
        omega
      -- Every v with Sch v cap R nonempty (sum = 5, each <= 1 -> 5 such vertices!) lies in Fset c_lo (<= 3)!
      have hcnt5 : 5 ≤ (Finset.univ.filter fun v : Fin 13 => 0 < (Sch v ∩ R).card).card := by
        calc 5 ≤ ∑ v : Fin 13, (Sch v ∩ R).card := hsumR_ge5
          _ ≤ ∑ v : Fin 13, if 0 < (Sch v ∩ R).card then 1 else 0 := sum_le_sum fun v _ => by
                split_ifs with h; exact (hpt v).1; omega
          _ = _ := by rw [card_filter]
      have hsubF : (Finset.univ.filter fun v : Fin 13 => 0 < (Sch v ∩ R).card) ⊆ Fset c_lo := by
        intro v hv
        obtain ⟨x, hx⟩ := card_pos.mp (mem_filter.mp hv).2
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hnotS : c_lo ∉ Sch v := fun h => by
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
          omega
        exact hforb_mem v c_lo ((hRcut x hxR v hxSch c_lo hclonotR).resolve_left hnotS) hnr_pos
      have := (card_le_card hsubF).trans (hFcard c_lo); omega
    · -- |R| = 3: R^c = {b1, b2} (includes c_lo of load <= 1)
      have hRc2 : (Finset.univ \ R).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR3]
      obtain ⟨b1, b2, hbne, hBeq⟩ := card_eq_two.mp hRc2
      have hb1notR : b1 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_self b1 {b2})).2
      have hb2notR : b2 ∉ R := (mem_sdiff.mp (hBeq ▸ mem_insert_of_mem (mem_singleton_self b2))).2
      have hun : R ∪ (Finset.univ \ R) = Finset.univ := union_sdiff_of_subset (subset_univ R)
      have hsp := sum_union (disjoint_sdiff (s := R) (t := Finset.univ))
        (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
      rw [hun, hsum_all, hBeq, sum_pair hbne] at hsp
      have hsumRc_le4 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
          (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card ≤ 4 := by
        have h1 := hload_le3 b1; have h2 := hload_le3 b2
        have hmem : c_lo ∈ ({b1, b2} : Finset (Fin 5)) := hBeq ▸ mem_sdiff.mpr ⟨mem_univ c_lo, hclonotR⟩
        rcases mem_insert.mp hmem with h_eq | hmem2
        · rw [h_eq] at hlo1; omega
        · rw [mem_singleton.mp hmem2] at hlo1; omega
      -- If sumRc = 4, then one of b1,b2 is in C3 (load 3) and the other is c_lo (load 1), so R contains >= 2 of C3 => sum_R >= 3+3+2=8, sum >= 12 > 11!
      have hsumRc_le3 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
          (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card ≤ 3 := by
        by_contra hgt3
        have h4 : (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v).card +
            (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v).card = 4 := by omega
        have hC3_out_le1 : (C3 \ R).card ≤ 1 := by
          have hsub : C3 \ R ⊆ ({b1, b2} : Finset (Fin 5)).erase c_lo := fun x hx =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega,
              hBeq ▸ mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩⟩
          have hmem : c_lo ∈ ({b1, b2} : Finset (Fin 5)) := hBeq ▸ mem_sdiff.mpr ⟨mem_univ c_lo, hclonotR⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hmem, card_pair hbne])
        have hC3_in_ge2 : 2 ≤ (C3 ∩ R).card := by
          have := card_sdiff_add_card_inter C3 R; omega
        have hsumR_ge8 : 8 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          have hsub : C3 ∩ R ⊆ R := inter_subset_right
          have hdisj : Disjoint (R \ (C3 ∩ R)) (C3 ∩ R) := disjoint_sdiff_self_left
          have hu : (R \ (C3 ∩ R)) ∪ (C3 ∩ R) = R := sdiff_union_of_subset hsub
          have hspR := sum_union hdisj (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          rw [hu] at hspR
          have s1 : 2 * (R \ (C3 ∩ R)).card ≤ ∑ x ∈ R \ (C3 ∩ R), (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
            calc _ = ∑ _x ∈ R \ (C3 ∩ R), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun x hx => by have := hRge2 x (mem_sdiff.mp hx).1; omega
          have s2 : 3 * (C3 ∩ R).card = ∑ x ∈ C3 ∩ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
            calc _ = ∑ _x ∈ C3 ∩ R, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ = _ := sum_congr rfl fun x hx => ((mem_filter.mp (mem_inter.mp hx).1).2).symm
          have hcr := card_sdiff_of_subset hsub
          omega
        omega
      -- Now sumRc <= 3, so sum_R >= 7 (actually >= 7 since R has c_hi (3) + 2 others (>=2))!
      have hsumR_ge7 : 7 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        rw [← add_sum_erase R _ hcR]
        have hrest : 4 ≤ ∑ x ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 4 = ∑ _x ∈ R.erase c_hi, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, hR3]
            _ ≤ _ := sum_le_sum fun x hx => by have := hRge2 x (mem_of_mem_erase hx); omega
        omega
      let X := (Finset.univ.filter fun v : Fin 13 => b1 ∈ Sch v) ∪
        (Finset.univ.filter fun v : Fin 13 => b2 ∈ Sch v)
      have hX_le3 : X.card ≤ 3 := (card_union_le _ _).trans hsumRc_le3
      rw [sum_load_over_sub] at hsumR_ge7
      -- Every v in X contributes <= 1 (+1 if v = v1); every v not in X with Sch v cap R != empty is in Fset b1 cap Fset b2 (which only has d3=2, so v != v1 and contributes <= 2)!
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤
          (if v ∈ X then 1 else 0) + (if v = v1 then 1 else 0) + (if v ∈ Fset b1 ∩ Fset b2 then 2 else 0) := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        by_cases hvX : v ∈ X
        · rw [if_pos hvX]
          have hle_sub : (Sch v ∩ R).card ≤ need_rem v - 1 := by
            rcases mem_union.mp hvX with h1 | h2
            · have hsub : Sch v ∩ R ⊆ (Sch v).erase b1 := fun y hy =>
                mem_erase.mpr ⟨fun h => hb1notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mp h1).2, hSch_c v] at this; exact this
            · have hsub : Sch v ∩ R ⊆ (Sch v).erase b2 := fun y hy =>
                mem_erase.mpr ⟨fun h => hb2notR (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mp h2).2, hSch_c v] at this; exact this
          by_cases hv : v = v1
          · have := hn1_le3 v (hv ▸ hv1_d1); rw [if_pos hv]; omega
          · have := hnr_le2_ne v hv; rw [if_neg hv]; omega
        · rw [if_neg hvX]
          have hb1notS : b1 ∉ Sch v := fun h => hvX (mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩))
          have hb2notS : b2 ∉ Sch v := fun h => hvX (mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩))
          have hf1 := (hRcut x hxR v hxSch b1 hb1notR).resolve_left hb1notS
          have hf2 := (hRcut x hxR v hxSch b2 hb2notR).resolve_left hb2notS
          have hvF : v ∈ Fset b1 ∩ Fset b2 := mem_inter.mpr ⟨hforb_mem v b1 hf1 hnr_pos, hforb_mem v b2 hf2 hnr_pos⟩
          have hd2 := hFinter_d2 b1 b2 hbne v hvF
          have hne1 : v ≠ v1 := fun h => by subst h; omega
          have hnr2 := hnr_le2_ne v hne1
          rw [if_pos hvF]
          have : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
          omega
      have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 6 := by
        calc _ ≤ ∑ v : Fin 13, ((if v ∈ X then 1 else 0) + (if v = v1 then 1 else 0) +
                (if v ∈ Fset b1 ∩ Fset b2 then 2 else 0)) := sum_le_sum fun v _ => hpt v
          _ = X.card + 1 + 2 * (Fset b1 ∩ Fset b2).card := by
                rw [sum_add_distrib, sum_add_distrib,
                    sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one,
                    sum_ite_eq' Finset.univ v1 (fun _ => 1), if_pos (mem_univ v1),
                    sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
          _ ≤ 3 + 1 + 2 * 1 := by have := hFinter b1 b2 hbne; omega
          _ = 6 := rfl
      omega
    · -- |R| = 4: R contains ALL 3 of C3 (since c_lo not in C3) => sum_R >= 3+3+3+2 = 11 => load(c_lo) = 0 => sum_R <= 3 + 2 + 2 = 7 < 11!
      have hC3_sub : C3 ⊆ R := fun x hx => by
        by_contra hnot
        have hcomp1 : (Finset.univ \ R).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR4]
        have heq : Finset.univ \ R = {c_lo} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ c_lo, hclonotR⟩)) (by rw [card_singleton, hcomp1])).symm
        have hxlo : x = c_lo := mem_singleton.mp (heq ▸ mem_sdiff.mpr ⟨mem_univ x, hnot⟩)
        subst hxlo; have := (mem_filter.mp hx).2; omega
      have hsumR_ge11 : 11 ≤ ∑ x ∈ R, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
        have hdisj : Disjoint (R \ C3) C3 := disjoint_sdiff_self_left
        have hu : (R \ C3) ∪ C3 = R := sdiff_union_of_subset hC3_sub
        have hsp := sum_union hdisj (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
        rw [hu] at hsp
        have s1 : 2 ≤ ∑ x ∈ R \ C3, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 2 = ∑ _x ∈ R \ C3, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hC3_sub, hR4, hC3_eq3]
            _ ≤ _ := sum_le_sum fun x hx => by have := hRge2 x (mem_sdiff.mp hx).1; omega
        have s2 : 9 = ∑ x ∈ C3, (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card := by
          calc 9 = ∑ _x ∈ C3, 3 := by rw [sum_const, smul_eq_mul, hC3_eq3]
            _ = _ := sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
        omega
      have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by
        have hsub : insert c_lo R ⊆ Finset.univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg
          (f := fun x : Fin 5 => (Finset.univ.filter fun v : Fin 13 => x ∈ Sch v).card)
          hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert hclonotR, hsum_all] at hle; omega
      rw [sum_load_over_sub] at hsumR_ge11
      have hpt : ∀ v : Fin 13, (Sch v ∩ R).card ≤ (if v ∈ Fset c_lo then 2 else 0) + (if v = v1 then 1 else 0) := by
        intro v
        by_cases h0 : (Sch v ∩ R).card = 0
        · omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hxSch := (mem_inter.mp hx).1; have hxR := (mem_inter.mp hx).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨x, hxSch⟩
        have hnotS : c_lo ∉ Sch v := fun h => by
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
          omega
        rw [if_pos (hforb_mem v c_lo ((hRcut x hxR v hxSch c_lo hclonotR).resolve_left hnotS) hnr_pos)]
        have hle : (Sch v ∩ R).card ≤ need_rem v := by rw [← hSch_c v]; exact card_le_card inter_subset_left
        by_cases hv : v = v1
        · have := hn1_le3 v (hv ▸ hv1_d1); rw [if_pos hv]; omega
        · have := hnr_le2_ne v hv; rw [if_neg hv]; omega
      have hsum_ub : ∑ v : Fin 13, (Sch v ∩ R).card ≤ 7 := by
        calc _ ≤ ∑ v : Fin 13, ((if v ∈ Fset c_lo then 2 else 0) + (if v = v1 then 1 else 0)) :=
                sum_le_sum fun v _ => hpt v
          _ = 2 * (Fset c_lo).card + 1 := by
                rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm,
                    sum_ite_eq' Finset.univ v1 (fun _ => 1), if_pos (mem_univ v1)]
          _ ≤ 2 * 3 + 1 := by have := hFcard c_lo; omega
          _ = 7 := rfl
      omega

end E19H1Closers2


/-
# H1 Case C3 (Pasch) Complete Closer (`|T| = 6` and `|T| = 7`)
-/

namespace E19H1C3Pasch
open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1Closers2

/-- Structural properties of a Pasch configuration `(S3, P4)` in `H.T`. -/
lemma pasch_struct (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_card : T.card = 6 ∨ T.card = 7)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ T) (hP4_card : P4.card = 4)
    (hP4_hit : ∀ p ∈ P4, H.hit p = S3)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) :
    let U := insert H.v0 (S3.biUnion fun c => H.starTri c)
    let R := T \ P4
    U.card = 7 ∧
    (∀ u ∈ U, 3 ≤ d3 u) ∧
    (∀ p ∈ P4, p ⊆ U) ∧
    (∀ r ∈ R, (r ∩ U).card ≤ 1) ∧
    (∀ r ∈ R, 2 ≤ (H.avail r ∩ S3).card) ∧
    (∃ p4 ∈ P4, ∃ r6 ∈ R, Disjoint r6 p4) ∧
    (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 3 ∧
    2 * R.card ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card +
      R.card * (6 - (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card) := by
  intro U R
  have hT_L3 : ∀ t ∈ T, t ∈ L.filter fun b => 3 ≤ b.card := fun t ht => by
    rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by
    rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hstar_card : ∀ c : Fin 6, (H.starTri c).card = 3 := fun c => by
    have h1 := (mem_filter.mp (H.hstar_mem c)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1; omega
  have hstar_er2 : ∀ c : Fin 6, ((H.starTri c).erase H.v0).card = 2 := fun c => by
    rw [card_erase_of_mem (H.hstar_v0 c), hstar_card c]
  have hpw_star : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0) := by
    intro c1 _ c2 _ hne
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have hc1 := H.hcol_unique x (mem_erase.mp h1).1 c1 (mem_erase.mp h1).2
    have hc2 := H.hcol_unique x (mem_erase.mp h2).1 c2 (mem_erase.mp h2).2
    exact hne (hc1.symm.trans hc2)
  have hU_eq : U = insert H.v0 (S3.biUnion fun c => (H.starTri c).erase H.v0) := by
    ext x; simp only [U, mem_insert, mem_biUnion, mem_erase]
    constructor
    · rintro (rfl | ⟨c, hc, hxc⟩)
      · left; rfl
      · by_cases hx0 : x = H.v0
        · left; exact hx0
        · right; exact ⟨c, hc, hx0, hxc⟩
    · rintro (rfl | ⟨c, hc, _, hxc⟩)
      · left; rfl
      · right; exact ⟨c, hc, hxc⟩
  have hU_card : U.card = 7 := by
    rw [hU_eq, card_insert_of_notMem (by
      simp only [mem_biUnion, mem_erase]; rintro ⟨_, _, h, _⟩; exact h rfl)]
    rw [card_biUnion hpw_star]
    have hsum : ∑ c ∈ S3, ((H.starTri c).erase H.v0).card = 6 := by
      calc _ = ∑ _c ∈ S3, 2 := sum_congr rfl fun c _ => hstar_er2 c
        _ = 6 := by rw [sum_const, smul_eq_mul, hS3]
    omega
  -- Every u in (starTri c).erase v0 (c in S3) lies in EXACTLY 2 triples of P4!
  have hP4_deg_le2 : ∀ c ∈ S3, ∀ u ∈ (H.starTri c).erase H.v0, (P4.filter fun p => u ∈ p).card ≤ 2 := by
    intro c hc u hu
    obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hc, hS3]; omega : 0 < (S3.erase c).card)
    have hc2_ne : c2 ≠ c := (mem_erase.mp hc2).1
    have hc2_S3 : c2 ∈ S3 := mem_of_mem_erase hc2
    have hex_w : ∀ p ∈ P4.filter fun p => u ∈ p, ∃ w ∈ (H.starTri c2).erase H.v0, w ∈ p := by
      intro p hp
      have hpP4 := (mem_filter.mp hp).1
      have hc2_hit : c2 ∈ H.hit p := (hP4_hit p hpP4).symm ▸ hc2_S3
      obtain ⟨w, hwp, hcolw⟩ := mem_image.mp hc2_hit
      have hwne : w ≠ H.v0 := fun h => hT_nv0 p (hP4_sub hpP4) (h ▸ hwp)
      exact ⟨w, mem_erase.mpr ⟨hwne, hcolw ▸ H.hcol_mem w hwne⟩, hwp⟩
    have hle := card_le_card_of_injOn (fun p => if h : p ∈ P4.filter fun p => u ∈ p then (hex_w p h).choose else u)
      (fun p hp => by
        have hp' := mem_coe.mp hp; dsimp only; rw [dif_pos hp']; exact mem_coe.mpr (hex_w p hp').choose_spec.1)
      (fun p1 h1 p2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        let w := (hex_w p1 h1').choose
        have hw1 : w ∈ p1 := (hex_w p1 h1').choose_spec.2
        have hw2 : w ∈ p2 := by dsimp only [w]; rw [heq]; exact (hex_w p2 h2').choose_spec.2
        have hw_c2 : w ∈ (H.starTri c2).erase H.v0 := (hex_w p1 h1').choose_spec.1
        have hw_ne_u : w ≠ u := fun h => by
          have hc_eq := H.hcol_unique u (mem_erase.mp hu).1 c (mem_erase.mp hu).2
          have hc2_eq := H.hcol_unique w (mem_erase.mp hw_c2).1 c2 (mem_erase.mp hw_c2).2
          rw [h] at hc2_eq; exact hc2_ne (hc2_eq.symm.trans hc_eq)
        have hsub : ({u, w} : (Finset (Fin 13))) ⊆ p1 ∩ p2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1, hw2⟩))
        have hlin12 := hlin p1 (mem_filter.mp (hT_L3 p1 (hP4_sub (mem_filter.mp h1').1))).1
          p2 (mem_filter.mp (hT_L3 p2 (hP4_sub (mem_filter.mp h2').1))).1 hne
        have := (card_le_card hsub).trans hlin12; rw [card_pair hw_ne_u.symm] at this; omega)
    exact hle.trans (by rw [hstar_er2 c2])
  have hP4_deg_eq2 : ∀ c ∈ S3, ∀ u ∈ (H.starTri c).erase H.v0, (P4.filter fun p => u ∈ p).card = 2 := by
    intro c hc u hu
    obtain ⟨w, hw, hne, hpair⟩ := card_eq_two.mp (hstar_er2 c)
    have hcov_P4 : P4 ⊆ (P4.filter fun p => w ∈ p) ∪ (P4.filter fun p => hw ∈ p) := by
      intro p hp
      have hc_hit : c ∈ H.hit p := (hP4_hit p hp).symm ▸ hc
      obtain ⟨x, hxp, hcolx⟩ := mem_image.mp hc_hit
      have hxne : x ≠ H.v0 := fun h => hT_nv0 p (hP4_sub hp) (h ▸ hxp)
      have hx_er : x ∈ (H.starTri c).erase H.v0 := mem_erase.mpr ⟨hxne, hcolx ▸ H.hcol_mem x hxne⟩
      rw [hpair] at hx_er
      rcases mem_insert.mp hx_er with rfl | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hxp⟩)
      · rw [mem_singleton.mp h2] at hxp; exact mem_union_right _ (mem_filter.mpr ⟨hp, hxp⟩)
    have hsum : 4 ≤ (P4.filter fun p => w ∈ p).card + (P4.filter fun p => hw ∈ p).card := by
      have := (card_le_card hcov_P4).trans (card_union_le _ _); omega
    have hw_er : w ∈ (H.starTri c).erase H.v0 := hpair ▸ mem_insert_self w {hw}
    have hhw_er : hw ∈ (H.starTri c).erase H.v0 := hpair ▸ mem_insert_of_mem (mem_singleton_self hw)
    have h1 := hP4_deg_le2 c hc w hw_er
    have h2 := hP4_deg_le2 c hc hw hhw_er
    rw [hpair] at hu
    rcases mem_insert.mp hu with rfl | hmem2
    · omega
    · rw [mem_singleton.mp hmem2]; omega
  -- Every u in U has d3 u >= 3
  have hU_d3 : ∀ u ∈ U, 3 ≤ d3 u := by
    intro u hu
    rw [hd3_def u]
    rw [hU_eq, mem_insert] at hu
    rcases hu with rfl | hu2
    · have := H.d3_v0_eq_six; omega
    · obtain ⟨c, hcS3, huc⟩ := mem_biUnion.mp hu2
      have hsub : insert (H.starTri c) (P4.filter fun p => u ∈ p) ⊆
          (L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b := by
        intro b hb
        rcases mem_insert.mp hb with rfl | hb2
        · exact mem_filter.mpr ⟨H.hstar_mem c, (mem_erase.mp huc).2⟩
        · exact mem_filter.mpr ⟨hT_L3 b (hP4_sub (mem_filter.mp hb2).1), (mem_filter.mp hb2).2⟩
      have hnot : H.starTri c ∉ P4.filter fun p => u ∈ p := fun h =>
        hT_nv0 _ (hP4_sub (mem_filter.mp h).1) (H.hstar_v0 c)
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot, hP4_deg_eq2 c hcS3 u huc] at this; exact this
  -- Every p in P4 is a subset of U
  have hP4_sub_U : ∀ p ∈ P4, p ⊆ U := by
    intro p hp x hxp
    have hxne : x ≠ H.v0 := fun h => hT_nv0 p (hP4_sub hp) (h ▸ hxp)
    have hcol : H.colOf x ∈ S3 := (hP4_hit p hp) ▸ mem_image_of_mem H.colOf hxp
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨H.colOf x, hcol, H.hcol_mem x hxne⟩)
  -- Every pair of distinct vertices in U is covered by starTri(S3) union P4
  have hU_pair_cov : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 →
      ∃ b ∈ (S3.image H.starTri) ∪ P4, u1 ∈ b ∧ u2 ∈ b := by
    intro u1 hu1 u2 hu2 hne
    rw [hU_eq, mem_insert] at hu1 hu2
    rcases hu1 with rfl | hu1'
    · rcases hu2 with rfl | hu2'
      · exact absurd rfl hne
      · obtain ⟨c, hc, h2⟩ := mem_biUnion.mp hu2'
        exact ⟨H.starTri c, mem_union_left _ (mem_image_of_mem H.starTri hc), H.hstar_v0 c, (mem_erase.mp h2).2⟩
    · rcases hu2 with rfl | hu2'
      · obtain ⟨c, hc, h1⟩ := mem_biUnion.mp hu1'
        exact ⟨H.starTri c, mem_union_left _ (mem_image_of_mem H.starTri hc), (mem_erase.mp h1).2, H.hstar_v0 c⟩
      · obtain ⟨c1, hc1, h1⟩ := mem_biUnion.mp hu1'
        obtain ⟨c2, hc2, h2⟩ := mem_biUnion.mp hu2'
        by_cases hceq : c1 = c2
        · subst hceq
          exact ⟨H.starTri c1, mem_union_left _ (mem_image_of_mem H.starTri hc1),
            (mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
        · -- u1 lies in 2 triples of P4, which hit distinct elements of the 2-element set (starTri c2).erase v0!
          let Pu1 := P4.filter fun p => u1 ∈ p
          have hPu1_2 : Pu1.card = 2 := hP4_deg_eq2 c1 hc1 u1 h1
          have hex_w : ∀ p ∈ Pu1, ∃ w ∈ (H.starTri c2).erase H.v0, w ∈ p := fun p hp => by
            have hpP4 := (mem_filter.mp hp).1
            obtain ⟨w, hwp, hcolw⟩ := mem_image.mp ((hP4_hit p hpP4).symm ▸ hc2)
            have hwne : w ≠ H.v0 := fun h => hT_nv0 p (hP4_sub hpP4) (h ▸ hwp)
            exact ⟨w, mem_erase.mpr ⟨hwne, hcolw ▸ H.hcol_mem w hwne⟩, hwp⟩
          let f : (Finset (Fin 13)) → Fin 13 := fun p => if h : p ∈ Pu1 then (hex_w p h).choose else u1
          have hfinj : Set.InjOn f (Pu1 : Set (Finset (Fin 13))) := by
            intro p1 hp1 p2 hp2 heq
            have h1' := mem_coe.mp hp1; have h2' := mem_coe.mp hp2
            dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hpne
            let w := (hex_w p1 h1').choose
            have hw1 : w ∈ p1 := (hex_w p1 h1').choose_spec.2
            have hw2 : w ∈ p2 := by dsimp only [w]; rw [heq]; exact (hex_w p2 h2').choose_spec.2
            have hw_er : w ∈ (H.starTri c2).erase H.v0 := (hex_w p1 h1').choose_spec.1
            have hw_ne : w ≠ u1 := fun h => by
              have e1 := H.hcol_unique u1 (mem_erase.mp h1).1 c1 (mem_erase.mp h1).2
              have e2 := H.hcol_unique w (mem_erase.mp hw_er).1 c2 (mem_erase.mp hw_er).2
              rw [h] at e2; exact hceq (e1.symm.trans e2)
            have hsub : ({u1, w} : (Finset (Fin 13))) ⊆ p1 ∩ p2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1, hw2⟩))
            have hlin12 := hlin p1 (mem_filter.mp (hT_L3 p1 (hP4_sub (mem_filter.mp h1').1))).1
              p2 (mem_filter.mp (hT_L3 p2 (hP4_sub (mem_filter.mp h2').1))).1 hpne
            have := (card_le_card hsub).trans hlin12; rw [card_pair hw_ne.symm] at this; omega
          have himg_sub : Pu1.image f ⊆ (H.starTri c2).erase H.v0 := by
            intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
            dsimp only [f]; rw [dif_pos hp]; exact (hex_w p hp).choose_spec.1
          have himg_eq : Pu1.image f = (H.starTri c2).erase H.v0 :=
            eq_of_subset_of_card_le himg_sub (by rw [card_image_of_injOn hfinj, hPu1_2, hstar_er2 c2])
          obtain ⟨p, hp, hfp⟩ := mem_image.mp (himg_eq.symm ▸ h2)
          dsimp only [f] at hfp; rw [dif_pos hp] at hfp
          exact ⟨p, mem_union_right _ (mem_filter.mp hp).1, (mem_filter.mp hp).2, hfp ▸ (hex_w p hp).choose_spec.2⟩
  -- Every r in R = T \ P4 has (r cap U).card <= 1
  have hR_inter_U : ∀ r ∈ R, (r ∩ U).card ≤ 1 := by
    intro r hr
    by_contra hgt1
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := one_lt_card.mp (by omega : 1 < (r ∩ U).card)
    obtain ⟨b, hb, h1b, h2b⟩ := hU_pair_cov u1 (mem_inter.mp hu1).2 u2 (mem_inter.mp hu2).2 hne
    have hrb_ne : r ≠ b := by
      rintro rfl
      rcases mem_union.mp hb with hb1 | hb2
      · obtain ⟨c, _, hce⟩ := mem_image.mp hb1
        exact hT_nv0 r (mem_sdiff.mp hr).1 (hce ▸ H.hstar_v0 c)
      · exact (mem_sdiff.mp hr).2 hb2
    have hbL : b ∈ L := by
      rcases mem_union.mp hb with hb1 | hb2
      · obtain ⟨c, _, rfl⟩ := mem_image.mp hb1; exact (mem_filter.mp (H.hstar_mem c)).1
      · exact (mem_filter.mp (hT_L3 b (hP4_sub hb2))).1
    have hsub : ({u1, u2} : (Finset (Fin 13))) ⊆ r ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu1).1, h1b⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu2).1, h2b⟩))
    have hlin_rb := hlin r (mem_filter.mp (hT_L3 r (mem_sdiff.mp hr).1)).1 b hbL hrb_ne
    have := (card_le_card hsub).trans hlin_rb; rw [card_pair hne] at this; omega
  -- Every r in R has (H.avail r cap S3).card >= 2
  have hR_avail : ∀ r ∈ R, 2 ≤ (H.avail r ∩ S3).card := by
    intro r hr
    have hhit_le1 : (H.hit r ∩ S3).card ≤ 1 := by
      have hsub : H.hit r ∩ S3 ⊆ (r ∩ U).image H.colOf := by
        intro c hc
        obtain ⟨x, hxr, hcolx⟩ := mem_image.mp (mem_inter.mp hc).1
        have hxne : x ≠ H.v0 := fun h => hT_nv0 r (mem_sdiff.mp hr).1 (h ▸ hxr)
        have hxU : x ∈ U := mem_insert_of_mem (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hcolx ▸ H.hcol_mem x hxne⟩)
        exact mem_image.mpr ⟨x, mem_inter.mpr ⟨hxr, hxU⟩, hcolx⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hR_inter_U r hr))
    have hsp : (H.hit r ∩ S3).card + (H.avail r ∩ S3).card = S3.card := by
      have hdisj : Disjoint (H.hit r ∩ S3) (H.avail r ∩ S3) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
      have hun : (H.hit r ∩ S3) ∪ (H.avail r ∩ S3) = S3 := by
        ext c; simp only [mem_union, mem_inter, H1Star.avail, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => h.elim And.right And.right, fun hc => if hh : c ∈ H.hit r then Or.inl ⟨hh, hc⟩ else Or.inr ⟨hh, hc⟩⟩
      rw [← card_union_of_disjoint hdisj, hun]
    omega
  -- Averaging: exists p4 in P4, exists r6 in R, Disjoint r6 p4
  have hR_card : R.card = 2 ∨ R.card = 3 := by
    have := card_sdiff_of_subset hP4_sub; change R.card = T.card - P4.card at this; omega
  have hex_p4_r6 : ∃ p4 ∈ P4, ∃ r6 ∈ R, Disjoint r6 p4 := by
    have hr_hit_le2 : ∀ r ∈ R, (P4.filter fun p => (r ∩ p).Nonempty).card ≤ 2 := by
      intro r hr
      by_cases hemp : (r ∩ U).card = 0
      · have h0 : (P4.filter fun p => (r ∩ p).Nonempty) = ∅ := by
          ext p; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hp ⟨x, hx⟩
          have hxU : x ∈ r ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1, hP4_sub_U p hp (mem_inter.mp hx).2⟩
          have : 0 < (r ∩ U).card := card_pos.mpr ⟨x, hxU⟩; omega
        rw [h0, card_empty]; omega
      · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (r ∩ U).card)
        have hreq : r ∩ U = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
          (by rw [card_singleton]; exact hR_inter_U r hr)).symm
        have hsub : (P4.filter fun p => (r ∩ p).Nonempty) ⊆ P4.filter fun p => u ∈ p := by
          intro p hp
          obtain ⟨x, hx⟩ := (mem_filter.mp hp).2
          have hxU : x ∈ r ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1, hP4_sub_U p (mem_filter.mp hp).1 (mem_inter.mp hx).2⟩
          rw [hreq, mem_singleton] at hxU
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hxU ▸ (mem_inter.mp hx).2⟩
        have hune : u ≠ H.v0 := fun h => hT_nv0 r (mem_sdiff.mp hr).1 (h ▸ (mem_inter.mp hu).1)
        have huU := (mem_inter.mp hu).2
        rw [hU_eq, mem_insert] at huU
        obtain ⟨c, hcS3, huc⟩ := mem_biUnion.mp (huU.resolve_left hune)
        exact (card_le_card hsub).trans (hP4_deg_le2 c hcS3 u huc)
    have hsum_le6 : ∑ p ∈ P4, (R.filter fun r => (r ∩ p).Nonempty).card ≤ 6 := by
      have hswap : ∑ p ∈ P4, (R.filter fun r => (r ∩ p).Nonempty).card =
          ∑ r ∈ R, (P4.filter fun p => (r ∩ p).Nonempty).card := by
        simp_rw [card_filter]; rw [sum_comm]
      rw [hswap]
      calc _ ≤ ∑ _r ∈ R, 2 := sum_le_sum fun r hr => hr_hit_le2 r hr
        _ = 2 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 6 := by omega
    have hex_p4 : ∃ p4 ∈ P4, (R.filter fun r => (r ∩ p4).Nonempty).card ≤ 1 := by
      by_contra hno; push Not at hno
      have hge8 : 8 ≤ ∑ p ∈ P4, (R.filter fun r => (r ∩ p).Nonempty).card := by
        calc 8 = ∑ _p ∈ P4, 2 := by rw [sum_const, smul_eq_mul, hP4_card]
          _ ≤ _ := sum_le_sum fun p hp => by have := hno p hp; omega
      omega
    obtain ⟨p4, hp4, hp4_le1⟩ := hex_p4
    have hdisj_pos : 0 < (R.filter fun r => ¬ (r ∩ p4).Nonempty).card := by
      have := card_filter_add_card_filter_not (s := R) (p := fun r => (r ∩ p4).Nonempty); omega
    obtain ⟨r6, hr6⟩ := card_pos.mp hdisj_pos
    exact ⟨p4, hp4, r6, (mem_filter.mp hr6).1, disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp (mem_filter.mp hr6).2)⟩
  -- For v not in U: d3 v = 1 + (R.filter (v in ·)).card
  have hd3_outside : ∀ v ∈ Finset.univ \ U, d3 v = 1 + (R.filter fun r => v ∈ r).card := by
    intro v hv
    have hvnotU : v ∉ U := (mem_sdiff.mp hv).2
    have hvne : v ≠ H.v0 := fun h => hvnotU (h ▸ mem_insert_self _ _)
    rw [hd3_def v]
    have heq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b) =
        insert (H.starTri (H.colOf v)) (R.filter fun r => v ∈ r) := by
      ext b; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hbL3, hvb⟩
        have hbL3' : b ∈ L.filter fun b => 3 ≤ b.card := mem_filter.mpr hbL3
        by_cases hv0b : H.v0 ∈ b
        · left
          obtain ⟨c, rfl⟩ := H.hstar_all b hbL3' hv0b
          rw [H.hcol_unique v hvne c hvb]
        · right
          have hbT : b ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨hbL3', hv0b⟩
          have hbnotP4 : b ∉ P4 := fun hp => hvnotU (hP4_sub_U b hp hvb)
          exact ⟨mem_sdiff.mpr ⟨hbT, hbnotP4⟩, hvb⟩
      · rintro (rfl | ⟨hbR, hvb⟩)
        · exact ⟨mem_filter.mp (H.hstar_mem _), H.hcol_mem v hvne⟩
        · exact ⟨mem_filter.mp (hT_L3 b (mem_sdiff.mp hbR).1), hvb⟩
    have hnot : H.starTri (H.colOf v) ∉ R.filter fun r => v ∈ r := fun h =>
      hT_nv0 _ (mem_sdiff.mp (mem_filter.mp h).1).1 (H.hstar_v0 _)
    rw [heq, card_insert_of_notMem hnot]; omega
  -- Every r in R has (r \ U).card >= 2
  have hR_out_ge2 : ∀ r ∈ R, 2 ≤ (r \ U).card := by
    intro r hr
    have hrc : r.card = 3 := by
      have h1 := (mem_filter.mp (hT_L3 r (mem_sdiff.mp hr).1)).2
      have h2 := hb3 r (mem_filter.mp (hT_L3 r (mem_sdiff.mp hr).1)).1; omega
    have hsp := card_sdiff_add_card_inter r U
    have := hR_inter_U r hr; omega
  -- N1.card <= 3 (else |(univ \ U) \ N1| <= 2, two distinct r in R share 2 vertices -> contradicts linearity!)
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  have hN1_sub : N1 ⊆ Finset.univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
  have hUc_card : (Finset.univ \ U).card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  have hN1_le3 : N1.card ≤ 3 := by
    by_contra hgt3
    have hrem_le2 : ((Finset.univ \ U) \ N1).card ≤ 2 := by
      rw [card_sdiff_of_subset hN1_sub, hUc_card]; omega
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := one_lt_card.mp (by omega : 1 < R.card)
    have hr_sub : ∀ r ∈ R, r \ U ⊆ (Finset.univ \ U) \ N1 := by
      intro r hr v hv
      have hvnotU := (mem_sdiff.mp hv).2
      have hvr := (mem_sdiff.mp hv).1
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvnotU⟩, fun hv1 => ?_⟩
      have hd1 := (mem_filter.mp hv1).2
      have hd_eq := hd3_outside v (mem_sdiff.mpr ⟨mem_univ v, hvnotU⟩)
      have hpos : 0 < (R.filter fun r' => v ∈ r').card := card_pos.mpr ⟨r, mem_filter.mpr ⟨hr, hvr⟩⟩
      omega
    have h1 := eq_of_subset_of_card_le (hr_sub r1 hr1) ((hR_out_ge2 r1 hr1).trans' (by omega))
    have h2 := eq_of_subset_of_card_le (hr_sub r2 hr2) ((hR_out_ge2 r2 hr2).trans' (by omega))
    have hsub12 : r1 \ U ⊆ r1 ∩ r2 := fun v hv =>
      mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_sdiff.mp (h2.symm ▸ h1 ▸ hv)).1⟩
    have hlin12 := hlin r1 (mem_filter.mp (hT_L3 r1 (mem_sdiff.mp hr1).1)).1
      r2 (mem_filter.mp (hT_L3 r2 (mem_sdiff.mp hr2).1)).1 hne
    have := (hR_out_ge2 r1 hr1).trans ((card_le_card hsub12).trans hlin12); omega
  -- Degree sum outside U: 2 * R.card <= n2 + R.card * (6 - P.card)
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hP_sub : P ⊆ Finset.univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
  have hdeg_sum : 2 * R.card ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card + R.card * (6 - P.card) := by
    have hlb : 2 * R.card ≤ ∑ r ∈ R, (r \ U).card := by
      calc 2 * R.card = ∑ _r ∈ R, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun r hr => hR_out_ge2 r hr
    have hswap : ∑ r ∈ R, (r \ U).card = ∑ v ∈ Finset.univ \ U, (R.filter fun r => v ∈ r).card := by
      have heq : ∀ r ∈ R, (r \ U).card = ((Finset.univ \ U).filter fun v => v ∈ r).card := fun r _ => by
        congr 1; ext v; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; exact and_comm
      rw [sum_congr rfl heq]; simp_rw [card_filter]; rw [sum_comm]
    have hub : ∑ v ∈ Finset.univ \ U, (R.filter fun r => v ∈ r).card ≤
        (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card + R.card * (6 - P.card) := by
      have hdisj : Disjoint ((Finset.univ \ U) \ P) P := disjoint_sdiff_self_left
      have hu : ((Finset.univ \ U) \ P) ∪ P = Finset.univ \ U := sdiff_union_of_subset hP_sub
      rw [← hu, sum_union hdisj]
      have s1 : ∑ v ∈ (Finset.univ \ U) \ P, (R.filter fun r => v ∈ r).card ≤ R.card * (6 - P.card) := by
        calc _ ≤ ∑ _v ∈ (Finset.univ \ U) \ P, R.card := sum_le_sum fun v _ => card_le_card (filter_subset _ _)
          _ = ((Finset.univ \ U) \ P).card * R.card := by rw [sum_const, smul_eq_mul]
          _ = R.card * (6 - P.card) := by rw [card_sdiff_of_subset hP_sub, hUc_card, mul_comm]
      have s2 : ∑ v ∈ P, (R.filter fun r => v ∈ r).card ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card := by
        calc _ ≤ ∑ v ∈ P, if d3 v = 2 then 1 else 0 := sum_le_sum fun v hv => by
                  have hd := hd3_outside v (hP_sub hv); have hle2 := (mem_filter.mp hv).2
                  split_ifs <;> omega
          _ = (P.filter fun v => d3 v = 2).card := by rw [card_filter]
          _ ≤ _ := card_le_card (filter_subset_filter _ (subset_univ P))
      omega
    omega
  exact ⟨hU_card, hU_d3, hP4_sub_U, hR_inter_U, hR_avail, hex_p4_r6, hN1_le3, hdeg_sum⟩

/-- Build the `k = 7` coloring from Pasch `(S3, P4)`, `(p4, r6)`, and partial inverse `rOf : Fin 6 → Option (Finset (Fin 13))` on `S3`. -/
lemma build_pasch_k7_coloring (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ T) (hP4_card : P4.card = 4)
    (hP4_sub_U : ∀ p ∈ P4, p ⊆ insert H.v0 (S3.biUnion fun c => H.starTri c))
    (p4 : (Finset (Fin 13))) (hp4 : p4 ∈ P4)
    (r6 : (Finset (Fin 13))) (_hr6 : r6 ∈ T \ P4) (hdisj6 : Disjoint r6 p4)
    (rCol : (Finset (Fin 13)) → Fin 6) (rOf : Fin 6 → Option (Finset (Fin 13)))
    (hrCol_av : ∀ r ∈ (T \ P4).erase r6, rCol r ∈ H.avail r ∩ S3)
    (hrOf_rCol : ∀ r ∈ (T \ P4).erase r6, rOf (rCol r) = some r)
    (hrOf_some : ∀ c : Fin 6, ∀ r : (Finset (Fin 13)), rOf c = some r → r ∈ (T \ P4).erase r6 ∧ rCol r = c) :
    let U := insert H.v0 (S3.biUnion fun c => H.starTri c)
    ∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 6, H.v0 ∈ S c.castSucc) ∧
      (∀ c : Fin 6, (S c.castSucc).card ≤ 6) ∧
      (∀ c ∈ S3, rOf c = none → S c.castSucc = H.starTri c) ∧
      (∀ c ∉ S3, ∀ v ∈ Finset.univ \ U, v ∈ S c.castSucc ↔ v ∈ (H.starTri c).erase H.v0) ∧
      (∀ c ∈ S3, ∀ r : (Finset (Fin 13)), rOf c = some r → ∀ v ∈ Finset.univ \ U, v ∈ S c.castSucc ↔ v ∈ r) ∧
      (∀ c1 c2 : Fin 6, c1 ≠ c2 → ((S c1.castSucc ∩ S c2.castSucc) \ U).card ≤ 1) := by
  intro U
  let R' := (T \ P4).erase r6
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by
    rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by
    rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hL3_L : ∀ b ∈ L3, b ∈ L := fun b hb => (mem_filter.mp (hL3 ▸ hb)).1
  have hstar_card : ∀ c : Fin 6, (H.starTri c).card = 3 := fun c => by
    have h1 := (mem_filter.mp (H.hstar_mem c)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1; omega
  have hb_card : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (mem_filter.mp (hL3 ▸ hb)).2; have h2 := hb3 b (hL3_L b hb); omega
  have hS3c_card : (Finset.univ \ S3).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ S3), card_univ, Fintype.card_fin, hS3]
  have hP3_card : (P4.erase p4).card = 3 := by rw [card_erase_of_mem hp4, hP4_card]
  obtain ⟨eS3c⟩ : Nonempty (Fin 3 ≃ ↑(Finset.univ \ S3)) :=
    ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hS3c_card)).symm⟩
  obtain ⟨eP3⟩ : Nonempty (Fin 3 ≃ ↑(P4.erase p4)) :=
    ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hP3_card)).symm⟩
  let pCol : (Finset (Fin 13)) → Fin 6 := fun p =>
    if h : p ∈ P4.erase p4 then (eS3c (eP3.symm ⟨p, h⟩)).1 else 0
  have hpCol_notS3 : ∀ p ∈ P4.erase p4, pCol p ∉ S3 := fun p hp => by
    dsimp only [pCol]; rw [dif_pos hp]; exact (mem_sdiff.mp (eS3c (eP3.symm ⟨p, hp⟩)).2).2
  have hpCol_inj : ∀ a ∈ P4.erase p4, ∀ b ∈ P4.erase p4, pCol a = pCol b → a = b := by
    intro a ha b hb heq
    dsimp only [pCol] at heq; rw [dif_pos ha, dif_pos hb] at heq
    exact congrArg Subtype.val (eP3.symm.injective (eS3c.injective (Subtype.ext heq)))
  have hrCol_inj : ∀ a ∈ R', ∀ b ∈ R', rCol a = rCol b → a = b := fun a ha b hb heq => by
    have h1 := hrOf_rCol a ha; have h2 := hrOf_rCol b hb; rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h0 : H.v0 ∈ A.1 then (H.hstar_all A.1 (hL3 ▸ A.2) h0).choose.castSucc
    else if hp : A.1 ∈ P4.erase p4 then (pCol A.1).castSucc
    else if hr : A.1 ∈ R' then (rCol A.1).castSucc
    else Fin.last 6
  let S6 : Fin 6 → Finset (Fin 13) := fun c =>
    if hc : c ∈ Finset.univ \ S3 then H.starTri c ∪ (eP3 (eS3c.symm ⟨c, hc⟩)).1
    else match rOf c with
      | some r => H.starTri c ∪ r
      | none => H.starTri c
  let S : Fin 7 → Finset (Fin 13) := Fin.lastCases (p4 ∪ r6) S6
  have hstar_disj_U : ∀ c ∉ S3, ∀ p ∈ P4, Disjoint (H.starTri c) p := fun c hc p hp => by
    refine disjoint_left.mpr fun x hxc hxp => ?_
    have hxne : x ≠ H.v0 := fun h => hT_nv0 p (hP4_sub hp) (h ▸ hxp)
    have hxU := hP4_sub_U p hp hxp
    rcases mem_insert.mp hxU with rfl | hxbi
    · exact hxne rfl
    · obtain ⟨c', hc'S3, hxc'⟩ := mem_biUnion.mp hxbi
      have h1 := H.hcol_unique x hxne c hxc
      have h2 := H.hcol_unique x hxne c' hxc'
      exact hc (h1.symm.trans h2 ▸ hc'S3)
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hne_int heq
    have hAB_ne : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    by_cases hA0 : H.v0 ∈ A.1 <;> by_cases hB0 : H.v0 ∈ B.1
    · simp only [c3, dif_pos hA0, dif_pos hB0] at heq
      have hce := Fin.castSucc_inj.mp heq
      have h1 := (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose_spec
      have h2 := (H.hstar_all B.1 (hL3 ▸ B.2) hB0).choose_spec
      exact hAB_ne (h1.symm.trans (hce ▸ h2))
    · simp only [c3, dif_pos hA0, dif_neg hB0] at heq
      have h1 := (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose_spec
      by_cases hBp : B.1 ∈ P4.erase p4
      · rw [dif_pos hBp] at heq
        have hdisj := hstar_disj_U (pCol B.1) (hpCol_notS3 B.1 hBp) B.1 (mem_of_mem_erase hBp)
        rw [← Fin.castSucc_inj.mp heq, h1] at hdisj
        exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj)
      · rw [dif_neg hBp] at heq
        by_cases hBr : B.1 ∈ R'
        · rw [dif_pos hBr] at heq
          have hav : rCol B.1 ∈ H.avail B.1 := (mem_inter.mp (hrCol_av B.1 hBr)).1
          have hdisj := (H.disjoint_starTri_iff B.1 (hT_nv0 B.1 (mem_sdiff.mp (mem_of_mem_erase hBr)).1) (rCol B.1)).mpr hav
          rw [← Fin.castSucc_inj.mp heq, h1] at hdisj
          exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj.symm)
        · rw [dif_neg hBr] at heq; exact absurd heq (Fin.castSucc_ne_last _)
    · simp only [c3, dif_neg hA0, dif_pos hB0] at heq
      have h2 := (H.hstar_all B.1 (hL3 ▸ B.2) hB0).choose_spec
      by_cases hAp : A.1 ∈ P4.erase p4
      · rw [dif_pos hAp] at heq
        have hdisj := hstar_disj_U (pCol A.1) (hpCol_notS3 A.1 hAp) A.1 (mem_of_mem_erase hAp)
        rw [Fin.castSucc_inj.mp heq, h2] at hdisj
        exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj.symm)
      · rw [dif_neg hAp] at heq
        by_cases hAr : A.1 ∈ R'
        · rw [dif_pos hAr] at heq
          have hav : rCol A.1 ∈ H.avail A.1 := (mem_inter.mp (hrCol_av A.1 hAr)).1
          have hdisj := (H.disjoint_starTri_iff A.1 (hT_nv0 A.1 (mem_sdiff.mp (mem_of_mem_erase hAr)).1) (rCol A.1)).mpr hav
          rw [Fin.castSucc_inj.mp heq, h2] at hdisj
          exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj)
        · rw [dif_neg hAr] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
    · simp only [c3, dif_neg hA0, dif_neg hB0] at heq
      have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA0⟩
      have hBT : B.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨B.2, hB0⟩
      by_cases hAp : A.1 ∈ P4.erase p4 <;> by_cases hBp : B.1 ∈ P4.erase p4
      · rw [dif_pos hAp, dif_pos hBp] at heq
        exact hAB_ne (hpCol_inj A.1 hAp B.1 hBp (Fin.castSucc_inj.mp heq))
      · rw [dif_pos hAp, dif_neg hBp] at heq
        by_cases hBr : B.1 ∈ R'
        · rw [dif_pos hBr] at heq
          exact hpCol_notS3 A.1 hAp (Fin.castSucc_inj.mp heq ▸ (mem_inter.mp (hrCol_av B.1 hBr)).2)
        · rw [dif_neg hBr] at heq; exact absurd heq (Fin.castSucc_ne_last _)
      · rw [dif_neg hAp, dif_pos hBp] at heq
        by_cases hAr : A.1 ∈ R'
        · rw [dif_pos hAr] at heq
          exact hpCol_notS3 B.1 hBp ((Fin.castSucc_inj.mp heq).symm ▸ (mem_inter.mp (hrCol_av A.1 hAr)).2)
        · rw [dif_neg hAr] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
      · rw [dif_neg hAp, dif_neg hBp] at heq
        by_cases hAr : A.1 ∈ R' <;> by_cases hBr : B.1 ∈ R'
        · rw [dif_pos hAr, dif_pos hBr] at heq
          exact hAB_ne (hrCol_inj A.1 hAr B.1 hBr (Fin.castSucc_inj.mp heq))
        · rw [dif_pos hAr, dif_neg hBr] at heq; exact absurd heq (Fin.castSucc_ne_last _)
        · rw [dif_neg hAr, dif_pos hBr] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
        · have hA6 : A.1 = p4 ∨ A.1 = r6 := by
            by_cases h1 : A.1 ∈ P4
            · left; by_contra hne4; exact hAp (mem_erase.mpr ⟨hne4, h1⟩)
            · right; by_contra hne6; exact hAr (mem_erase.mpr ⟨hne6, mem_sdiff.mpr ⟨hAT, h1⟩⟩)
          have hB6 : B.1 = p4 ∨ B.1 = r6 := by
            by_cases h1 : B.1 ∈ P4
            · left; by_contra hne4; exact hBp (mem_erase.mpr ⟨hne4, h1⟩)
            · right; by_contra hne6; exact hBr (mem_erase.mpr ⟨hne6, mem_sdiff.mpr ⟨hBT, h1⟩⟩)
          rcases hA6 with hA4 | hAr6 <;> rcases hB6 with hB4 | hBr6
          · exact hAB_ne (hA4.trans hB4.symm)
          · rw [hA4, hBr6] at hne_int; exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj6.symm)
          · rw [hAr6, hB4] at hne_int; exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj6)
          · exact hAB_ne (hAr6.trans hBr6.symm)
  have hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A) := by
    intro A
    by_cases hA0 : H.v0 ∈ A.1
    · simp only [c3, dif_pos hA0, S, Fin.lastCases_castSucc, S6]
      have hAeq : A.1 = H.starTri (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose :=
        (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose_spec.symm
      conv_lhs => rw [hAeq]
      split_ifs
      · exact subset_union_left
      · cases rOf (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose
        · exact Subset.rfl
        · exact subset_union_left
    · simp only [c3, dif_neg hA0]
      by_cases hAp : A.1 ∈ P4.erase p4
      · simp only [dif_pos hAp, S, Fin.lastCases_castSucc, S6]
        have hmem : pCol A.1 ∈ Finset.univ \ S3 := mem_sdiff.mpr ⟨mem_univ _, hpCol_notS3 A.1 hAp⟩
        rw [dif_pos hmem]
        have hsub : (⟨pCol A.1, hmem⟩ : ↑(Finset.univ \ S3)) = eS3c (eP3.symm ⟨A.1, hAp⟩) := by
          apply Subtype.ext; dsimp only [pCol]; rw [dif_pos hAp]
        rw [hsub, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        exact subset_union_right
      · rw [dif_neg hAp]
        by_cases hAr : A.1 ∈ R'
        · simp only [dif_pos hAr, S, Fin.lastCases_castSucc, S6]
          have hnot : rCol A.1 ∉ Finset.univ \ S3 := fun h => (mem_sdiff.mp h).2 (mem_inter.mp (hrCol_av A.1 hAr)).2
          rw [dif_neg hnot, hrOf_rCol A.1 hAr]
          exact subset_union_right
        · simp only [dif_neg hAr, S, Fin.lastCases_last]
          have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA0⟩
          by_cases h1 : A.1 ∈ P4
          · have : A.1 = p4 := by by_contra hne; exact hAp (mem_erase.mpr ⟨hne, h1⟩)
            rw [this]; exact subset_union_left
          · have : A.1 = r6 := by by_contra hne; exact hAr (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hAT, h1⟩⟩)
            rw [this]; exact subset_union_right
  have hS_v0 : ∀ c : Fin 6, H.v0 ∈ S c.castSucc := fun c => by
    simp only [S, Fin.lastCases_castSucc, S6]
    by_cases hc : c ∈ Finset.univ \ S3
    · rw [dif_pos hc]; exact mem_union_left _ (H.hstar_v0 c)
    · rw [dif_neg hc]; cases rOf c
      · exact H.hstar_v0 c
      · exact mem_union_left _ (H.hstar_v0 c)
  have hS_card : ∀ c : Fin 6, (S c.castSucc).card ≤ 6 := fun c => by
    simp only [S, Fin.lastCases_castSucc, S6]
    by_cases hc : c ∈ Finset.univ \ S3
    · rw [dif_pos hc]
      exact (card_union_le _ _).trans (by
        rw [hstar_card c, hb_card _ (hT_L3 _ (hP4_sub (mem_of_mem_erase (eP3 (eS3c.symm ⟨c, hc⟩)).2)))])
    · rw [dif_neg hc]
      cases hr : rOf c with
      | none => rw [hstar_card c]; omega
      | some r =>
        exact (card_union_le _ _).trans (by
          rw [hstar_card c, hb_card _ (hT_L3 _ (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c r hr).1)).1)])
  have hS_clean : ∀ c ∈ S3, rOf c = none → S c.castSucc = H.starTri c := fun c hc hnone => by
    simp only [S, Fin.lastCases_castSucc, S6]
    have hnot1 : c ∉ Finset.univ \ S3 := fun h => (mem_sdiff.mp h).2 hc
    rw [dif_neg hnot1, hnone]
  have hS_notS3 : ∀ c ∉ S3, ∀ v ∈ Finset.univ \ U, v ∈ S c.castSucc ↔ v ∈ (H.starTri c).erase H.v0 := by
    intro c hc v hv
    have hvnotU := (mem_sdiff.mp hv).2
    have hvne : v ≠ H.v0 := fun h => hvnotU (h ▸ mem_insert_self _ _)
    have hc_mem : c ∈ Finset.univ \ S3 := mem_sdiff.mpr ⟨mem_univ c, hc⟩
    simp only [S, Fin.lastCases_castSucc, S6, dif_pos hc_mem, mem_union, mem_erase]
    constructor
    · rintro (h1 | h2)
      · exact ⟨hvne, h1⟩
      · exact absurd (hP4_sub_U _ (mem_of_mem_erase (eP3 (eS3c.symm ⟨c, hc_mem⟩)).2) h2) hvnotU
    · exact fun h => Or.inl h.2
  have hS_rOf : ∀ c ∈ S3, ∀ r : (Finset (Fin 13)), rOf c = some r → ∀ v ∈ Finset.univ \ U, v ∈ S c.castSucc ↔ v ∈ r := by
    intro c hc r hr v hv
    have hvnotU := (mem_sdiff.mp hv).2
    have hnot1 : c ∉ Finset.univ \ S3 := fun h => (mem_sdiff.mp h).2 hc
    simp only [S, Fin.lastCases_castSucc, S6, dif_neg hnot1, hr, mem_union]
    constructor
    · rintro (h1 | h2)
      · exact absurd (mem_insert_of_mem (mem_biUnion.mpr ⟨c, hc, h1⟩)) hvnotU
      · exact h2
    · exact Or.inr
  have hS_inter : ∀ c1 c2 : Fin 6, c1 ≠ c2 → ((S c1.castSucc ∩ S c2.castSucc) \ U).card ≤ 1 := by
    intro c1 c2 hne
    let blk : Fin 6 → (Finset (Fin 13)) := fun c =>
      if _hc : c ∈ Finset.univ \ S3 then H.starTri c
      else match rOf c with
        | some r => r
        | none => H.starTri c
    have hblk_sub : ∀ c : Fin 6, S c.castSucc \ U ⊆ blk c := by
      intro c v hv
      have hvS := (mem_sdiff.mp hv).1; have hvnotU := (mem_sdiff.mp hv).2
      have hvUc : v ∈ Finset.univ \ U := mem_sdiff.mpr ⟨mem_univ v, hvnotU⟩
      dsimp only [blk]
      by_cases hc : c ∈ Finset.univ \ S3
      · rw [dif_pos hc]
        exact (mem_erase.mp ((hS_notS3 c (mem_sdiff.mp hc).2 v hvUc).mp hvS)).2
      · rw [dif_neg hc]
        have hcS3 : c ∈ S3 := by by_contra hnot; exact hc (mem_sdiff.mpr ⟨mem_univ c, hnot⟩)
        cases hr : rOf c with
        | none => rw [hS_clean c hcS3 hr] at hvS; exact hvS
        | some r => exact (hS_rOf c hcS3 r hr v hvUc).mp hvS
    have hblk_L : ∀ c : Fin 6, blk c ∈ L := fun c => by
      dsimp only [blk]
      by_cases hc : c ∈ Finset.univ \ S3
      · rw [dif_pos hc]; exact (mem_filter.mp (H.hstar_mem c)).1
      · rw [dif_neg hc]
        cases hr : rOf c with
        | none => exact (mem_filter.mp (H.hstar_mem c)).1
        | some r => exact hL3_L r (hT_L3 r (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c r hr).1)).1)
    have hblk_ne : blk c1 ≠ blk c2 := by
      dsimp only [blk]
      by_cases hc1 : c1 ∈ Finset.univ \ S3 <;> by_cases hc2 : c2 ∈ Finset.univ \ S3
      · rw [dif_pos hc1, dif_pos hc2]; exact fun h => hne (H.hstar_inj h)
      · rw [dif_pos hc1, dif_neg hc2]
        cases hr2 : rOf c2 with
        | none => exact fun h => hne (H.hstar_inj h)
        | some r2 =>
          intro h; dsimp only at h
          exact hT_nv0 r2 (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c2 r2 hr2).1)).1 (h ▸ H.hstar_v0 c1)
      · rw [dif_neg hc1, dif_pos hc2]
        cases hr1 : rOf c1 with
        | none => exact fun h => hne (H.hstar_inj h)
        | some r1 =>
          intro h; dsimp only at h
          exact hT_nv0 r1 (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c1 r1 hr1).1)).1 (h.symm ▸ H.hstar_v0 c2)
      · rw [dif_neg hc1, dif_neg hc2]
        cases hr1 : rOf c1 with
        | none =>
          cases hr2 : rOf c2 with
          | none => exact fun h => hne (H.hstar_inj h)
          | some r2 =>
            intro h; dsimp only at h
            exact hT_nv0 r2 (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c2 r2 hr2).1)).1 (h ▸ H.hstar_v0 c1)
        | some r1 =>
          cases hr2 : rOf c2 with
          | none =>
            intro h; dsimp only at h
            exact hT_nv0 r1 (mem_sdiff.mp (mem_of_mem_erase (hrOf_some c1 r1 hr1).1)).1 (h.symm ▸ H.hstar_v0 c2)
          | some r2 =>
            intro h; dsimp only at h
            exact hne ((hrOf_some c1 r1 hr1).2.symm.trans (h ▸ (hrOf_some c2 r2 hr2).2))
    have hsub : (S c1.castSucc ∩ S c2.castSucc) \ U ⊆ blk c1 ∩ blk c2 := fun v hv =>
      mem_inter.mpr ⟨hblk_sub c1 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩),
        hblk_sub c2 (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩)⟩
    exact (card_le_card hsub).trans (hlin _ (hblk_L c1) _ (hblk_L c2) hblk_ne)
  exact ⟨c3, S, hc3_prop, hS_cov, hS_v0, hS_card, hS_clean, hS_notS3, hS_rOf, hS_inter⟩

/-- Subcase C3a (`|T| = 6`, `|R| = 2`): 2 clean star colors LAST, `c3_r2_load_le3` on the remaining 4 colors. -/
lemma close_of_c3_r2 (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ T) (hP4_card : P4.card = 4)
    (hR2 : (T \ P4).card = 2)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (hU_d3 : ∀ u ∈ insert H.v0 (S3.biUnion fun c => H.starTri c), 3 ≤ d3 u)
    (hP4_sub_U : ∀ p ∈ P4, p ⊆ insert H.v0 (S3.biUnion fun c => H.starTri c))
    (hR_avail : ∀ r ∈ T \ P4, 2 ≤ (H.avail r ∩ S3).card)
    (p4 : (Finset (Fin 13))) (hp4 : p4 ∈ P4)
    (r6 : (Finset (Fin 13))) (hr6 : r6 ∈ T \ P4) (hdisj6 : Disjoint r6 p4)
    (hN1_le3 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 3)
    (hdeg_sum : 4 ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card +
      2 * (6 - (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card)) :
    False := by
  let U := insert H.v0 (S3.biUnion fun c => H.starTri c)
  let R := T \ P4
  let R' := R.erase r6
  have hR'1 : R'.card = 1 := by rw [card_erase_of_mem hr6, hR2]
  obtain ⟨r1, hr1_eq⟩ := card_eq_one.mp hR'1
  have hr1_R' : r1 ∈ R' := hr1_eq ▸ mem_singleton_self r1
  have hr1_R : r1 ∈ R := mem_of_mem_erase hr1_R'
  obtain ⟨c_r, hc_r⟩ := card_pos.mp (by have := hR_avail r1 hr1_R; omega : 0 < (H.avail r1 ∩ S3).card)
  have hc_r_S3 : c_r ∈ S3 := (mem_inter.mp hc_r).2
  let rCol : (Finset (Fin 13)) → Fin 6 := fun _ => c_r
  let rOf : Fin 6 → Option (Finset (Fin 13)) := fun c => if c = c_r then some r1 else none
  obtain ⟨c3, S, hc3, hS_cov, hS_v0, hS_card, hS_clean, hS_notS3, hS_rOf, hS_inter⟩ :=
    build_pasch_k7_coloring L L3 hL3 hlin hb3 H T hT_def S3 hS3 P4 hP4_sub hP4_card hP4_sub_U
      p4 hp4 r6 hr6 hdisj6 rCol rOf
      (fun r hr => by change r ∈ R' at hr; rw [hr1_eq, mem_singleton] at hr; subst hr; exact hc_r)
      (fun r hr => by change r ∈ R' at hr; rw [hr1_eq, mem_singleton] at hr; subst hr; simp only [rOf, rCol, if_pos rfl])
      (fun c r hr => by
        dsimp only [rOf] at hr; split_ifs at hr with hce
        · exact ⟨Option.some.inj hr ▸ hr1_R', hce.symm⟩)
  -- Two clean colors c_cl1, c_cl2 in S3.erase c_r
  have hcl_card : (S3.erase c_r).card = 2 := by rw [card_erase_of_mem hc_r_S3, hS3]
  obtain ⟨c_cl1, c_cl2, hcl_ne, hcl_eq⟩ := card_eq_two.mp hcl_card
  have hcl1_S3 : c_cl1 ∈ S3 := mem_of_mem_erase (hcl_eq ▸ mem_insert_self c_cl1 {c_cl2})
  have hcl2_S3 : c_cl2 ∈ S3 := mem_of_mem_erase (hcl_eq ▸ mem_insert_of_mem (mem_singleton_self c_cl2))
  have hcl1_ne_r : c_cl1 ≠ c_r := (mem_erase.mp (hcl_eq ▸ mem_insert_self c_cl1 {c_cl2})).1
  have hcl2_ne_r : c_cl2 ≠ c_r := (mem_erase.mp (hcl_eq ▸ mem_insert_of_mem (mem_singleton_self c_cl2))).1
  have hS_cl1 : S c_cl1.castSucc = H.starTri c_cl1 := hS_clean c_cl1 hcl1_S3 (if_neg hcl1_ne_r)
  have hS_cl2 : S c_cl2.castSucc = H.starTri c_cl2 := hS_clean c_cl2 hcl2_S3 (if_neg hcl2_ne_r)
  -- Enumerate rem : Fin 4 -> Fin 6 as (univ \ S3) + c_r
  have hS3c_card : (Finset.univ \ S3).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ S3), card_univ, Fintype.card_fin, hS3]
  obtain ⟨eS3c⟩ : Nonempty (Fin 3 ≃ ↑(Finset.univ \ S3)) :=
    ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hS3c_card)).symm⟩
  let rem : Fin 4 → Fin 6 := Fin.lastCases c_r (fun i : Fin 3 => (eS3c i).1)
  have hrem_inj : Function.Injective rem := by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
      simp only [rem, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd (h ▸ hc_r_S3) (mem_sdiff.mp (eS3c j).2).2
    · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
      · simp only [rem, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd (h.symm ▸ hc_r_S3) (mem_sdiff.mp (eS3c i).2).2
      · simp only [rem, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (eS3c.injective (Subtype.ext h))
  have hrem_ne_cl1 : ∀ i : Fin 4, rem i ≠ c_cl1 := fun i =>
    Fin.lastCases (by simp only [rem, Fin.lastCases_last]; exact hcl1_ne_r.symm)
      (fun j => by simp only [rem, Fin.lastCases_castSucc]; exact fun h => (mem_sdiff.mp (eS3c j).2).2 (h ▸ hcl1_S3)) i
  have hrem_ne_cl2 : ∀ i : Fin 4, rem i ≠ c_cl2 := fun i =>
    Fin.lastCases (by simp only [rem, Fin.lastCases_last]; exact hcl2_ne_r.symm)
      (fun j => by simp only [rem, Fin.lastCases_castSucc]; exact fun h => (mem_sdiff.mp (eS3c j).2).2 (h ▸ hcl2_S3)) i
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  have hP_sub_Uc : P ⊆ Finset.univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
  have hP_card_le6 : P.card ≤ 6 := by
    have hU7 : U.card = 7 := by
      have hstar_er2 : ∀ c : Fin 6, ((H.starTri c).erase H.v0).card = 2 := fun c => by
        have h1 := (mem_filter.mp (H.hstar_mem c)).2
        have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1
        rw [card_erase_of_mem (H.hstar_v0 c)]; omega
      have hpw : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0) := by
        intro c1 _ c2 _ hne; refine disjoint_left.mpr fun x h1 h2 => hne
          ((H.hcol_unique x (mem_erase.mp h1).1 c1 (mem_erase.mp h1).2).symm.trans
            (H.hcol_unique x (mem_erase.mp h2).1 c2 (mem_erase.mp h2).2))
      have hUeq : U = insert H.v0 (S3.biUnion fun c => (H.starTri c).erase H.v0) := by
        ext x; simp only [U, mem_insert, mem_biUnion, mem_erase]
        constructor
        · rintro (rfl | ⟨c, hc, hxc⟩)
          · exact Or.inl rfl
          · exact if h : x = H.v0 then Or.inl h else Or.inr ⟨c, hc, h, hxc⟩
        · rintro (rfl | ⟨c, hc, _, hxc⟩); exact Or.inl rfl; exact Or.inr ⟨c, hc, hxc⟩
      rw [hUeq, card_insert_of_notMem (by simp only [mem_biUnion, mem_erase]; rintro ⟨_, _, h, _⟩; exact h rfl),
          card_biUnion hpw]
      have hs6 : ∑ c ∈ S3, ((H.starTri c).erase H.v0).card = 6 := by
        calc _ = ∑ _c ∈ S3, 2 := sum_congr rfl fun c _ => hstar_er2 c
          _ = 6 := by rw [sum_const, smul_eq_mul, hS3]
      omega
    have := (card_le_card hP_sub_Uc).trans (by rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU7])
    exact this
  have hP_part : P.card = N1.card + N2.card := by
    have hdisj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : P = N1 ∪ N2 := by
      ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      omega
    rw [hun, card_union_of_disjoint hdisj]
  -- Pick tight_v in N1 (if nonempty), else in P (if nonempty), else H.v0
  let tight_v : Fin 13 :=
    if h1 : N1.Nonempty then h1.choose
    else if hP : P.Nonempty then hP.choose
    else H.v0
  have htight_P : P.Nonempty → tight_v ∈ P := fun hP => by
    dsimp only [tight_v]
    by_cases h1 : N1.Nonempty
    · rw [dif_pos h1]; have := (mem_filter.mp h1.choose_spec).2; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · rw [dif_neg h1, dif_pos hP]; exact hP.choose_spec
  have htight_n1 : ∀ v : Fin 13, d3 v = 1 → d3 tight_v = 1 := fun v hv => by
    have h1 : N1.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    dsimp only [tight_v]; rw [dif_pos h1]; exact (mem_filter.mp h1.choose_spec).2
  -- Choose A5 subset P of size min 5 P.card containing N1 union {tight_v} (if P nonempty)
  have hex_A5 : ∃ A5 ⊆ P, A5.card ≤ 5 ∧ (A5.card = 5 → tight_v ∈ A5) ∧
      (∀ v ∈ N1, v ∈ A5) ∧ (P \ A5).card ≤ 1 ∧ (P.card ≤ 5 → P \ A5 = ∅) ∧
      (∀ v ∈ P \ A5, d3 v = 2 ∧ v ≠ tight_v) := by
    by_cases hP6 : P.card = 6
    · have hN2_ge4 : 4 ≤ N2.card := by change 4 ≤ N2.card + 2 * (6 - P.card) at hdeg_sum; omega
      have hpos : 0 < (N2.erase tight_v).card := by
        by_cases ht : tight_v ∈ N2
        · rw [card_erase_of_mem ht]; omega
        · rw [erase_eq_of_notMem ht]; omega
      obtain ⟨u6, hu6⟩ := card_pos.mp hpos
      have hu6_ne : u6 ≠ tight_v := (mem_erase.mp hu6).1
      have hu6_d2 : d3 u6 = 2 := (mem_filter.mp (mem_of_mem_erase hu6)).2
      have hu6_P : u6 ∈ P := mem_filter.mpr ⟨mem_univ u6, by omega⟩
      refine ⟨P.erase u6, erase_subset _ _, by rw [card_erase_of_mem hu6_P, hP6],
        fun _ => mem_erase.mpr ⟨hu6_ne.symm, htight_P ⟨u6, hu6_P⟩⟩,
        fun v hv => mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega,
          mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩⟩, ?_, fun h5 => by omega, ?_⟩
      · have heq : P \ P.erase u6 = {u6} := by
          ext v; simp only [mem_sdiff, mem_erase, mem_singleton]
          exact ⟨fun ⟨hvP, hnot⟩ => by by_contra hne; exact hnot ⟨hne, hvP⟩, fun h => by subst h; exact ⟨hu6_P, fun h1 => h1.1 rfl⟩⟩
        rw [heq, card_singleton]
      · intro v hv
        have hveq : v = u6 := by
          have hvP := (mem_sdiff.mp hv).1; have hnot := (mem_sdiff.mp hv).2
          by_contra hne; exact hnot (mem_erase.mpr ⟨hne, hvP⟩)
        exact hveq ▸ ⟨hu6_d2, hu6_ne⟩
    · refine ⟨P, Subset.rfl, by omega, fun h5 => htight_P (card_pos.mp (by omega)),
        fun v hv => mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩,
        by simp, fun _ => Finset.sdiff_self P,
        fun v hv => absurd hv (by rw [Finset.sdiff_self]; exact notMem_empty v)⟩
  obtain ⟨A5, hA5_sub, hA5_le5, hA5_tight, hN1_A5, hPA5_le1, hPA5_emp, hPA5_prop⟩ := hex_A5
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = tight_v then 1 else 0) else 0
  let need_rem : Fin 13 → ℕ := fun v => need v - (if v ∈ P then 1 else 0) - (if v ∈ A5 then 1 else 0)
  let forbid : Fin 13 → Finset (Fin 4) := fun v => Finset.univ.filter fun i : Fin 4 => v ∈ S (rem i).castSucc
  have hforb_le_d3 : ∀ v : Fin 13, 0 < need_rem v → (forbid v).card ≤ d3 v := by
    intro v hpos
    have hvP : v ∈ P := by
      by_contra hnot
      have hgt2 : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      dsimp only [need_rem, need] at hpos; rw [if_neg hgt2] at hpos; omega
    have hvUc : v ∈ Finset.univ \ U := hP_sub_Uc hvP
    have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
    have hsub : (forbid v).image rem ⊆ insert (H.colOf v) (if v ∈ r1 then {c_r} else ∅) := by
      intro c hc; obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have hvS : v ∈ S (rem i).castSucc := (mem_filter.mp hi).2
      refine Fin.lastCases (fun hS => ?_) (fun j hS => ?_) i hvS
      · simp only [rem, Fin.lastCases_last] at hS ⊢
        have hvr1 : v ∈ r1 := (hS_rOf c_r hc_r_S3 r1 (if_pos rfl) v hvUc).mp hS
        rw [if_pos hvr1]; exact mem_insert_of_mem (mem_singleton_self c_r)
      · simp only [rem, Fin.lastCases_castSucc] at hS ⊢
        have hvst := (hS_notS3 (eS3c j).1 (mem_sdiff.mp (eS3c j).2).2 v hvUc).mp hS
        rw [← H.hcol_unique v hvne (eS3c j).1 (mem_erase.mp hvst).2]
        exact mem_insert_self _ _
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hrem_inj] at hle
    by_cases hvr1 : v ∈ r1
    · rw [if_pos hvr1] at hle
      have hcard2 : (insert (H.colOf v) ({c_r} : Finset (Fin 6))).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
      have hd_ge2 : 2 ≤ d3 v := by
        rw [hd3_def v]
        have hsub2 : ({H.starTri (H.colOf v), r1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro b hb
          rcases mem_insert.mp hb with rfl | hb2
          · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
          · rw [mem_singleton.mp hb2]
            have hr1_L3 : r1 ∈ L3 := by
              have h1 := (mem_sdiff.mp hr1_R).1; rw [hT_def] at h1; exact (mem_filter.mp h1).1
            exact mem_filter.mpr ⟨hr1_L3, hvr1⟩
        have hne_sr : H.starTri (H.colOf v) ≠ r1 := fun h => by
          have h1 := (mem_sdiff.mp hr1_R).1; rw [hT_def] at h1
          exact (mem_filter.mp h1).2 (h ▸ H.hstar_v0 _)
        exact (by rw [card_pair hne_sr] : ({H.starTri (H.colOf v), r1} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub2
      omega
    · rw [if_neg hvr1, insert_empty_eq, card_singleton] at hle
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      omega
  have hfeas : ∀ v : Fin 13, need_rem v + (forbid v).card ≤ 4 := by
    intro v
    by_cases hpos : 0 < need_rem v
    · have hfd := hforb_le_d3 v hpos
      have hvP : v ∈ P := by
        by_contra hnot
        have hgt2 : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
        dsimp only [need_rem, need] at hpos; rw [if_neg hgt2] at hpos; omega
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hnr_le : need_rem v ≤ 4 - d3 v := by
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]
        by_cases hd1 : d3 v = 1
        · have hvA5 : v ∈ A5 := hN1_A5 v (mem_filter.mpr ⟨mem_univ v, hd1⟩)
          rw [if_pos hvA5]; split_ifs <;> omega
        · split_ifs <;> omega
      omega
    · have : (forbid v).card ≤ 4 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
  obtain ⟨Sch, ord, hSch_c, hSch_d, _, hcut⟩ := exists_global_balanced_schedule forbid need_rem hfeas
  -- Prove max_load <= 3 via c3_r2_load_le3!
  have hsum10 : ∑ v : Fin 13, need_rem v ≤ 10 := by
    have hsp : ∑ v : Fin 13, need_rem v = ∑ v ∈ P, need_rem v := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun v => d3 v ≤ 2) need_rem]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ d3 v ≤ 2), need_rem v = 0 :=
        sum_eq_zero fun v hv => by dsimp only [need_rem, need]; rw [if_neg (mem_filter.mp hv).2]; omega
      change ∑ v ∈ P, need_rem v + _ = ∑ v ∈ P, need_rem v; omega
    rw [hsp]
    by_cases hP0 : P.card = 0
    · rw [card_eq_zero.mp hP0, sum_empty]; omega
    have hPne : P.Nonempty := card_pos.mp (by omega)
    have htP : tight_v ∈ P := htight_P hPne
    have hpt : ∀ v ∈ P, need_rem v ≤
        (if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0) - (if v = tight_v then 1 else 0) := by
      intro v hv
      have hle2 := (mem_filter.mp hv).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hv]
      by_cases hd1 : d3 v = 1
      · have hvA5 : v ∈ A5 := hN1_A5 v (mem_filter.mpr ⟨mem_univ v, hd1⟩)
        have hvnot : v ∉ P \ A5 := fun h => (mem_sdiff.mp h).2 hvA5
        rw [if_pos hvA5, if_pos hd1, if_neg hvnot]; split_ifs <;> omega
      · have hd2 : d3 v = 2 := by omega
        by_cases hvA5 : v ∈ A5
        · have hvnot : v ∉ P \ A5 := fun h => (mem_sdiff.mp h).2 hvA5
          rw [if_pos hvA5, if_neg hd1, if_neg hvnot]; split_ifs <;> omega
        · have hvdiff : v ∈ P \ A5 := mem_sdiff.mpr ⟨hv, hvA5⟩
          have hne_t := (hPA5_prop v hvdiff).2
          rw [if_neg hvA5, if_neg hd1, if_pos hvdiff, if_neg hne_t]; omega
    -- Bound sum over P by splitting N1 and N2!
    have hdisj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : P = N1 ∪ N2 := by
      ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      omega
    have hsum_le : ∑ v ∈ P, need_rem v + 1 ≤ 3 * N1.card + N2.card + (P \ A5).card := by
      rw [← add_sum_erase P need_rem htP]
      have h1 : need_rem tight_v + 1 ≤ (if d3 tight_v = 1 then 3 else 1) + (if tight_v ∈ P \ A5 then 1 else 0) := by
        have := hpt tight_v htP; rw [if_pos rfl] at this
        have hpos_rhs : 1 ≤ (if d3 tight_v = 1 then 3 else 1) + (if tight_v ∈ P \ A5 then 1 else 0) := by
          split_ifs <;> omega
        omega
      have h2 : ∑ v ∈ P.erase tight_v, need_rem v ≤
          ∑ v ∈ P.erase tight_v, ((if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0)) :=
        sum_le_sum fun v hv => by
          have := hpt v (mem_of_mem_erase hv); rw [if_neg (mem_erase.mp hv).1] at this; omega
      have htot : (if d3 tight_v = 1 then 3 else 1) + (if tight_v ∈ P \ A5 then 1 else 0) +
          ∑ v ∈ P.erase tight_v, ((if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0)) =
          ∑ v ∈ P, ((if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0)) :=
        add_sum_erase P (fun v => (if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0)) htP
      have hcalc : ∑ v ∈ P, ((if d3 v = 1 then 3 else 1) + (if v ∈ P \ A5 then 1 else 0)) =
          3 * N1.card + N2.card + (P \ A5).card := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr sdiff_subset, sum_const, smul_eq_mul, mul_one]
        congr 1
        rw [hun, sum_union hdisj]
        have s1 : ∑ v ∈ N1, (if d3 v = 1 then 3 else 1) = 3 * N1.card := by
          calc _ = ∑ _v ∈ N1, 3 := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
            _ = 3 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ v ∈ N2, (if d3 v = 1 then 3 else 1) = N2.card := by
          calc _ = ∑ _v ∈ N2, 1 := sum_congr rfl fun v hv => if_neg (by have := (mem_filter.mp hv).2; omega)
            _ = N2.card := by rw [sum_const, smul_eq_mul, mul_one]
        omega
      omega
    by_cases hP6 : P.card = 6
    · have hN2_ge4 : 4 ≤ N2.card := by change 4 ≤ N2.card + 2 * (6 - P.card) at hdeg_sum; omega
      omega
    · have hemp : P \ A5 = ∅ := hPA5_emp (by omega)
      rw [hemp, card_empty] at hsum_le
      change N1.card ≤ 3 at hN1_le3
      omega
  -- Prove max_load <= 3 via c3_r2_load_le3!
  let Fset : Fin 4 → Finset (Fin 13) := fun i => S (rem i).castSucc ∩ P
  have hload_le3 : ∀ i : Fin 4, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch v).card ≤ 3 := by
    intro i
    refine c3_r2_load_le3 Sch forbid d3 need_rem Fset tight_v hSch_c
      (fun v x hxf hpos => by
        have hvP : v ∈ P := by
          by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
          dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
        exact mem_inter.mpr ⟨(mem_filter.mp hxf).2, hvP⟩)
      hforb_le_d3
      (fun v hpos => by
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        have hle2 : d3 v ≤ 2 := by
          by_contra hgt; dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
        omega)
      (fun x => by
        refine Fin.lastCases ?_ (fun j => ?_) x
        · simp only [Fset, rem, Fin.lastCases_last]
          have hsub : S c_r.castSucc ∩ P ⊆ r1 := fun v hv =>
            (hS_rOf c_r hc_r_S3 r1 (if_pos rfl) v (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1
          have hr1_L3 : r1 ∈ L3 := by
            have h1 := (mem_sdiff.mp hr1_R).1; rw [hT_def] at h1; exact (mem_filter.mp h1).1
          have hr1_L : r1 ∈ L := (mem_filter.mp (hL3 ▸ hr1_L3)).1
          exact (card_le_card hsub).trans (hb3 r1 hr1_L)
        · simp only [Fset, rem, Fin.lastCases_castSucc]
          have hsub : S (eS3c j).1.castSucc ∩ P ⊆ H.starTri (eS3c j).1 := fun v hv =>
            (mem_erase.mp ((hS_notS3 (eS3c j).1 (mem_sdiff.mp (eS3c j).2).2 v
              (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1)).2
          exact (card_le_card hsub).trans (hb3 _ (mem_filter.mp (H.hstar_mem _)).1))
      (fun x1 x2 hne => by
        have hsub : Fset x1 ∩ Fset x2 ⊆ (S (rem x1).castSucc ∩ S (rem x2).castSucc) \ U := fun v hv =>
          mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩,
            (mem_sdiff.mp (hP_sub_Uc (mem_inter.mp (mem_inter.mp hv).1).2)).2⟩
        exact (card_le_card hsub).trans (hS_inter (rem x1) (rem x2) (fun h => hne (hrem_inj h))))
      (fun x1 x2 hne v hv => by
        have hvP : v ∈ P := (mem_inter.mp (mem_inter.mp hv).1).2
        have hvUc : v ∈ Finset.univ \ U := hP_sub_Uc hvP
        have hvS1 : v ∈ S (rem x1).castSucc := (mem_inter.mp (mem_inter.mp hv).1).1
        have hvS2 : v ∈ S (rem x2).castSucc := (mem_inter.mp (mem_inter.mp hv).2).1
        have h2 : 2 ≤ (forbid v).card := by
          have hsub : ({x1, x2} : Finset (Fin 4)) ⊆ forbid v :=
            insert_subset (mem_filter.mpr ⟨mem_univ x1, hvS1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ x2, hvS2⟩))
          exact (by rw [card_pair hne] : ({x1, x2} : Finset (Fin 4)).card = 2) ▸ card_le_card hsub
        have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        by_contra hne2
        have hd1 : d3 v = 1 := by omega
        -- v has d3 v = 1 => cannot be in r1, and is only in its unique starTri!
        have hv_forb1 : ∀ x : Fin 4, v ∈ S (rem x).castSucc → rem x = H.colOf v := fun x hx => by
          have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
          refine Fin.lastCases (fun hS => ?_) (fun j hS => ?_) x hx
          · simp only [rem, Fin.lastCases_last] at hS
            have hvr1 := (hS_rOf c_r hc_r_S3 r1 (if_pos rfl) v hvUc).mp hS
            have hsub2 : ({H.starTri (H.colOf v), r1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
              intro b hb; rcases mem_insert.mp hb with rfl | hb2
              · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
              · rw [mem_singleton.mp hb2]
                have hr1_L3 : r1 ∈ L3 := by have h1 := (mem_sdiff.mp hr1_R).1; rw [hT_def] at h1; exact (mem_filter.mp h1).1
                exact mem_filter.mpr ⟨hr1_L3, hvr1⟩
            have hne_sr : H.starTri (H.colOf v) ≠ r1 := fun h => by
              have h1 := (mem_sdiff.mp hr1_R).1; rw [hT_def] at h1; exact (mem_filter.mp h1).2 (h ▸ H.hstar_v0 _)
            have := (by rw [card_pair hne_sr] : ({H.starTri (H.colOf v), r1} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub2
            rw [← hd3_def v] at this; omega
          · simp only [rem, Fin.lastCases_castSucc] at hS ⊢
            have hvst := (hS_notS3 (eS3c j).1 (mem_sdiff.mp (eS3c j).2).2 v hvUc).mp hS
            exact (H.hcol_unique v hvne (eS3c j).1 (mem_erase.mp hvst).2).symm
        exact hne (hrem_inj ((hv_forb1 x1 hvS1).trans (hv_forb1 x2 hvS2).symm)))
      hsum10 hN1_le3 htight_n1
      (fun v hd1 => by
        have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
        have hvA5 : v ∈ A5 := hN1_A5 v (mem_filter.mpr ⟨mem_univ v, hd1⟩)
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP, if_pos hvA5]; split_ifs <;> omega)
      (fun ht1 => by
        have hvP : tight_v ∈ P := mem_filter.mpr ⟨mem_univ tight_v, by omega⟩
        have hvA5 : tight_v ∈ A5 := hN1_A5 tight_v (mem_filter.mpr ⟨mem_univ tight_v, ht1⟩)
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP, if_pos hvA5, if_pos rfl]; omega)
      (fun v hd2 => by
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos (mem_filter.mpr ⟨mem_univ v, by omega⟩)]
        split_ifs <;> omega)
      (by
        have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ need_rem v = 2) ⊆ P \ A5 := by
          intro v hv
          have hd2 := (mem_filter.mp hv).2.1; have hnr2 := (mem_filter.mp hv).2.2
          have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
          refine mem_sdiff.mpr ⟨hvP, fun hvA5 => ?_⟩
          dsimp only [need_rem, need] at hnr2; rw [if_pos (by omega), if_pos hvP, if_pos hvA5] at hnr2
          split_ifs at hnr2 <;> omega
        exact (card_le_card hsub).trans hPA5_le1)
      (fun hN1_3 v hd2 => by
        have hP_le5 : P.card ≤ 5 := by
          by_contra hgt5
          have hP6 : P.card = 6 := by omega
          have hN2_ge4 : 4 ≤ N2.card := by change 4 ≤ N2.card + 2 * (6 - P.card) at hdeg_sum; omega
          change N1.card = 3 at hN1_3; omega
        have hemp := hPA5_emp hP_le5
        have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
        have hvA5 : v ∈ A5 := by
          by_contra hnot; exact notMem_empty v (hemp ▸ mem_sdiff.mpr ⟨hvP, hnot⟩)
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP, if_pos hvA5]; split_ifs <;> omega)
      hcut i
  -- Build cols : Fin 6 -> Fin 7 (rem (ord 0..3), c_cl1, c_cl2) and A : Fin 6 -> Finset (Fin 13)
  let cols : Fin 6 → Fin 7 := fun t =>
    if h : t.1 < 4 then (rem (ord ⟨t.1, h⟩)).castSucc
    else if t.1 = 4 then c_cl1.castSucc
    else c_cl2.castSucc
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
    · simp only [cols, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (ord.injective (hrem_inj (Fin.castSucc_inj.mp hab))))
    · simp only [cols, dif_pos ha, dif_neg hb] at hab
      split_ifs at hab
      · exact absurd (Fin.castSucc_inj.mp hab) (hrem_ne_cl1 _)
      · exact absurd (Fin.castSucc_inj.mp hab) (hrem_ne_cl2 _)
    · simp only [cols, dif_neg ha, dif_pos hb] at hab
      split_ifs at hab
      · exact absurd (Fin.castSucc_inj.mp hab).symm (hrem_ne_cl1 _)
      · exact absurd (Fin.castSucc_inj.mp hab).symm (hrem_ne_cl2 _)
    · simp only [cols, dif_neg ha, dif_neg hb] at hab
      by_cases ha4 : a.1 = 4 <;> by_cases hb4 : b.1 = 4
      · exact Fin.ext (by omega)
      · rw [if_pos ha4, if_neg hb4] at hab; exact absurd (Fin.castSucc_inj.mp hab) hcl_ne
      · rw [if_neg ha4, if_pos hb4] at hab; exact absurd (Fin.castSucc_inj.mp hab).symm hcl_ne
      · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    if h : t.1 < 4 then Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h⟩ ∈ Sch v
    else if t.1 = 4 then P
    else A5
  have hcard_lt4 : ∀ v : Fin 13,
      (Finset.univ.filter fun t : Fin 6 => t.1 < 4 ∧ v ∈ A t).card = need_rem v := by
    intro v
    have hbij : (Finset.univ.filter fun t : Fin 6 => t.1 < 4 ∧ v ∈ A t).card = (Sch v).card :=
      card_bij (fun x hx => ord ⟨x.1, (mem_filter.mp hx).2.1⟩)
        (fun x hx => by
          have h1 := (mem_filter.mp hx).2.1; have h2 := (mem_filter.mp hx).2.2
          simp only [A, dif_pos h1, mem_filter, mem_univ, true_and] at h2; exact h2)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj (ord.injective h)))
        (fun c hc => ⟨⟨(ord.symm c).1, by have := (ord.symm c).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, (ord.symm c).2, by
            simp only [A, dif_pos (ord.symm c).2, mem_filter, mem_univ, true_and]; simpa using hc⟩,
          by simp⟩)
    rw [hbij, hSch_c v]
  have hneed_eq : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card = need v := by
    intro v
    have hsp : (Finset.univ.filter fun t : Fin 6 => v ∈ A t) =
        (Finset.univ.filter fun t : Fin 6 => t.1 < 4 ∧ v ∈ A t) ∪
        ((if v ∈ P then {(⟨4, by omega⟩ : Fin 6)} else ∅) ∪
         (if v ∈ A5 then {(⟨5, by omega⟩ : Fin 6)} else ∅)) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases ht : t.1 < 4
      · constructor
        · intro hv; exact Or.inl ⟨ht, hv⟩
        · rintro (⟨_, hv⟩ | (h4 | h5))
          · exact hv
          · split_ifs at h4; rw [mem_singleton] at h4; have : t.1 = 4 := congrArg Fin.val h4; omega; exact absurd h4 (notMem_empty _)
          · split_ifs at h5; rw [mem_singleton] at h5; have : t.1 = 5 := congrArg Fin.val h5; omega; exact absurd h5 (notMem_empty _)
      · by_cases ht4 : t.1 = 4
        · have hteq : t = ⟨4, by omega⟩ := Fin.ext ht4
          rw [hteq]; simp only [A, dif_neg (by omega : ¬ (4 : ℕ) < 4), ↓reduceIte]
          constructor
          · intro hvP; exact Or.inr (Or.inl (by rw [if_pos hvP]; exact mem_singleton_self _))
          · rintro (⟨h4, _⟩ | (h4 | h5))
            · omega
            · split_ifs at h4 with hvP; exact hvP; exact absurd h4 (notMem_empty _)
            · split_ifs at h5; rw [mem_singleton] at h5; have : (4 : ℕ) = 5 := congrArg Fin.val h5; omega; exact absurd h5 (notMem_empty _)
        · have ht5 : t.1 = 5 := by have := t.2; omega
          have hteq : t = ⟨5, by omega⟩ := Fin.ext ht5
          rw [hteq]; simp only [A, dif_neg (by omega : ¬ (5 : ℕ) < 4), if_neg (by omega : (5 : ℕ) ≠ 4)]
          constructor
          · intro hv5; exact Or.inr (Or.inr (by rw [if_pos hv5]; exact mem_singleton_self _))
          · rintro (⟨h5, _⟩ | (h4 | h5))
            · omega
            · split_ifs at h4; rw [mem_singleton] at h4; have : (5 : ℕ) = 4 := congrArg Fin.val h4; omega; exact absurd h4 (notMem_empty _)
            · split_ifs at h5 with hv5; exact hv5; exact absurd h5 (notMem_empty _)
    have hd1 : Disjoint (Finset.univ.filter fun t : Fin 6 => t.1 < 4 ∧ v ∈ A t)
        ((if v ∈ P then {(⟨4, by omega⟩ : Fin 6)} else ∅) ∪
         (if v ∈ A5 then {(⟨5, by omega⟩ : Fin 6)} else ∅)) := by
      refine disjoint_left.mpr fun t ht1 ht2 => ?_
      have hlt := (mem_filter.mp ht1).2.1
      rcases mem_union.mp ht2 with h4 | h5
      · split_ifs at h4; rw [mem_singleton] at h4; have : t.1 = 4 := congrArg Fin.val h4; omega; exact notMem_empty _ h4
      · split_ifs at h5; rw [mem_singleton] at h5; have : t.1 = 5 := congrArg Fin.val h5; omega; exact notMem_empty _ h5
    have hd2 : Disjoint (if v ∈ P then ({⟨4, by omega⟩} : Finset (Fin 6)) else ∅)
        (if v ∈ A5 then ({⟨5, by omega⟩} : Finset (Fin 6)) else ∅) := by
      split_ifs
      · exact disjoint_singleton.mpr (fun h => by have : (4 : ℕ) = 5 := congrArg Fin.val h; omega)
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_right _
    rw [hsp, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hcard_lt4 v]
    by_cases hvP : v ∈ P
    · have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      by_cases hv5 : v ∈ A5
      · rw [if_pos hvP, if_pos hv5, card_singleton, card_singleton]
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP, if_pos hv5]; split_ifs <;> omega
      · rw [if_pos hvP, if_neg hv5, card_singleton, card_empty]
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP, if_neg hv5]; split_ifs <;> omega
    · have hv5 : v ∉ A5 := fun h => hvP (hA5_sub h)
      rw [if_neg hvP, if_neg hv5, card_empty]
      dsimp only [need_rem]; rw [if_neg hvP, if_neg hv5]; omega
  let score : Fin 6 → Fin 13 → ℕ := fun t v =>
    if _h : t.1 < 4 then (12 - 2 * d3 v - 5) - (need_rem v - 1)
    else if t.1 = 4 then (12 - 2 * d3 v - 2) - need_rem v
    else (12 - 2 * d3 v - 2) - (need_rem v + 1)
  have hscore_le : ∀ t : Fin 6, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hv
    by_cases ht : t.1 < 4
    · have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by
        simp only [A, dif_pos ht, mem_filter, mem_univ, true_and] at hv; exact hv
      have hvnotS : v ∉ S (rem (ord ⟨t.1, ht⟩)).castSucc := fun hm =>
        disjoint_left.mp (hSch_d v) hvSch (mem_filter.mpr ⟨mem_univ _, hm⟩)
      have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hS_v0 _)
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
        (S (rem (ord ⟨t.1, ht⟩)).castSucc) (hS_v0 _) v hvne hvnotS
      rw [← hL3, ← hd3_def v] at hav
      have hSc_le := hS_card (rem (ord ⟨t.1, ht⟩))
      rw [show cols t = (rem (ord ⟨t.1, ht⟩)).castSucc from dif_pos ht]
      have hsub : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t') ⊆
          (Finset.univ.filter fun t' : Fin 6 => t'.1 < 4 ∧ v ∈ A t').erase t := fun x hx =>
        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2.1; omega,
          mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩⟩
      have hpf := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ht, hv⟩), hcard_lt4 v] at hpf
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
      have hvP : v ∈ P := by
        by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
        dsimp only [need_rem, need] at hnr_pos; rw [if_neg hgt] at hnr_pos; omega
      have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      have hnr_le : need_rem v ≤ 12 - 2 * d3 v - 5 + 1 := by
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
      dsimp only [score]; rw [dif_pos ht]; omega
    · by_cases ht4 : t.1 = 4
      · have hvP : v ∈ P := by simp only [A, dif_neg ht, if_pos ht4] at hv; exact hv
        have hvUc := hP_sub_Uc hvP
        have hvnotS : v ∉ S c_cl1.castSucc := fun hm => by
          rw [hS_cl1] at hm
          exact (mem_sdiff.mp hvUc).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨c_cl1, hcl1_S3, hm⟩))
        have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hS_v0 c_cl1)
        have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
          (S c_cl1.castSucc) (hS_v0 c_cl1) v hvne hvnotS
        rw [← hL3, ← hd3_def v] at hav
        have hSc3 : (S c_cl1.castSucc).card = 3 := by
          rw [hS_cl1]; have h1 := (mem_filter.mp (H.hstar_mem c_cl1)).2
          have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c_cl1)).1; omega
        rw [show cols t = c_cl1.castSucc by simp only [cols, dif_neg ht, if_pos ht4]]
        have hpf : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card = need_rem v := by
          rw [ht4]; exact hcard_lt4 v
        have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        have hnr_le : need_rem v ≤ 12 - 2 * d3 v - 2 := by
          dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
        dsimp only [score]; rw [dif_neg ht, if_pos ht4, hpf]; omega
      · have ht5 : t.1 = 5 := by have := t.2; omega
        have hv5 : v ∈ A5 := by simp only [A, dif_neg ht, if_neg ht4] at hv; exact hv
        have hvP : v ∈ P := hA5_sub hv5
        have hvUc := hP_sub_Uc hvP
        have hvnotS : v ∉ S c_cl2.castSucc := fun hm => by
          rw [hS_cl2] at hm
          exact (mem_sdiff.mp hvUc).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨c_cl2, hcl2_S3, hm⟩))
        have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hS_v0 c_cl2)
        have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
          (S c_cl2.castSucc) (hS_v0 c_cl2) v hvne hvnotS
        rw [← hL3, ← hd3_def v] at hav
        have hSc3 : (S c_cl2.castSucc).card = 3 := by
          rw [hS_cl2]; have h1 := (mem_filter.mp (H.hstar_mem c_cl2)).2
          have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c_cl2)).1; omega
        rw [show cols t = c_cl2.castSucc by simp only [cols, dif_neg ht, if_neg ht4]]
        have hpf : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card = need_rem v + 1 := by
          have heq : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t') =
              insert ⟨4, by omega⟩ (Finset.univ.filter fun t' : Fin 6 => t'.1 < 4 ∧ v ∈ A t') := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · rintro ⟨hx5, hxv⟩
              by_cases hx4 : x.1 < 4
              · exact Or.inr ⟨hx4, hxv⟩
              · exact Or.inl (Fin.ext (show x.1 = 4 by omega))
            · rintro (rfl | ⟨hx4, hxv⟩)
              · exact ⟨show (4 : ℕ) < t.1 by omega, by simp only [A, dif_neg (by omega : ¬ (4 : ℕ) < 4)]; exact hvP⟩
              · exact ⟨by omega, hxv⟩
          have hnot : (⟨4, by omega⟩ : Fin 6) ∉ Finset.univ.filter fun t' : Fin 6 => t'.1 < 4 ∧ v ∈ A t' := fun h => by
            have : (4 : ℕ) < 4 := (mem_filter.mp h).2.1; omega
          rw [heq, card_insert_of_notMem hnot, hcard_lt4 v]
        have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        have hnr_le : need_rem v + 1 ≤ 12 - 2 * d3 v - 2 := by
          dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP, if_pos hv5]; split_ifs <;> omega
        dsimp only [score]; rw [dif_neg ht, if_neg ht4, hpf]; omega
  have hscore_cnt : ∀ t : Fin 6, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro t b
    by_cases ht : t.1 < 4
    · have hAt_le3 : (A t).card ≤ 3 := by
        simp only [A, dif_pos ht]; exact hload_le3 (ord ⟨t.1, ht⟩)
      have hsc_ge2 : ∀ v ∈ A t, 2 ≤ score t v := fun v hv => by
        have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by simp only [A, dif_pos ht, mem_filter, mem_univ, true_and] at hv; exact hv
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
        have hvP : v ∈ P := by
          by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
          dsimp only [need_rem, need] at hnr_pos; rw [if_neg hgt] at hnr_pos; omega
        have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        dsimp only [score]; rw [dif_pos ht]
        by_cases hd1 : d3 v = 1
        · have hvA5 := hN1_A5 v (mem_filter.mpr ⟨mem_univ v, hd1⟩)
          dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP, if_pos hvA5]; split_ifs <;> omega
        · dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A t).filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hsc_ge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A t).filter fun v => score t v ≤ 2) ⊆ P \ A5 := by
            intro v hv
            have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
            have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by simp only [A, dif_pos ht, mem_filter, mem_univ, true_and] at hvA; exact hvA
            have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
            have hvP : v ∈ P := by
              by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
              dsimp only [need_rem, need] at hnr_pos; rw [if_neg hgt] at hnr_pos; omega
            have hle2 : d3 v ≤ 2 := (mem_filter.mp hvP).2
            have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
            refine mem_sdiff.mpr ⟨hvP, fun hvA5 => ?_⟩
            dsimp only [score, need_rem, need] at hsc; rw [dif_pos ht, if_pos hle2, if_pos hvP, if_pos hvA5] at hsc
            split_ifs at hsc <;> omega
          exact (card_le_card hsub).trans (by omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · by_cases ht4 : t.1 = 4
      · have hAt_eq : A t = P := by simp only [A, dif_neg ht, if_pos ht4]
        rw [hAt_eq]
        have hsc_ge4 : ∀ v ∈ P, 4 ≤ score t v := fun v hv => by
          have hle2 := (mem_filter.mp hv).2
          have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
          dsimp only [score, need_rem, need]; rw [dif_neg ht, if_pos ht4, if_pos hle2, if_pos hv]
          split_ifs <;> omega
        by_cases hb3_le : b ≤ 3
        · have hemp : (P.filter fun v => score t v ≤ b) = ∅ := by
            ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hv; have := hsc_ge4 v hv; omega
          rw [hemp, card_empty]; omega
        · by_cases hb4 : b = 4
          · subst hb4
            have hsub : (P.filter fun v => score t v ≤ 4) ⊆ P \ A5 := by
              intro v hv
              have hvP := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
              have hle2 := (mem_filter.mp hvP).2
              have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
              refine mem_sdiff.mpr ⟨hvP, fun hvA5 => ?_⟩
              dsimp only [score, need_rem, need] at hsc; rw [dif_neg ht, if_pos ht4, if_pos hle2, if_pos hvP, if_pos hvA5] at hsc
              split_ifs at hsc <;> omega
            exact (card_le_card hsub).trans (by omega)
          · by_cases hb5 : b = 5
            · subst hb5
              by_cases hP6 : P.card = 6
              · have htP : tight_v ∈ P := htight_P (card_pos.mp (by omega))
                have htA5 : tight_v ∈ A5 := hA5_tight (by
                  have hsp := card_sdiff_add_card_inter P A5
                  rw [inter_eq_right.mpr hA5_sub] at hsp; omega)
                have hsc6 : 6 ≤ score t tight_v := by
                  have hle2 := (mem_filter.mp htP).2
                  have hge1 : 1 ≤ d3 tight_v := by rw [hd3_def tight_v, hL3]; exact H.d3_ge_one tight_v
                  dsimp only [score, need_rem, need]
                  rw [dif_neg ht, if_pos ht4, if_pos hle2, if_pos htP, if_pos htA5, if_pos rfl]; omega
                have hsub : (P.filter fun v => score t v ≤ 5) ⊆ P.erase tight_v := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem htP, hP6])
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · have hAt_eq : A t = A5 := by simp only [A, dif_neg ht, if_neg ht4]
        rw [hAt_eq]
        have hsc_ge4 : ∀ v ∈ A5, 4 ≤ score t v := fun v hv => by
          have hvP := hA5_sub hv
          have hle2 := (mem_filter.mp hvP).2
          have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
          dsimp only [score, need_rem, need]; rw [dif_neg ht, if_neg ht4, if_pos hle2, if_pos hvP, if_pos hv]
          split_ifs <;> omega
        by_cases hb3_le : b ≤ 3
        · have hemp : (A5.filter fun v => score t v ≤ b) = ∅ := by
            ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hv; have := hsc_ge4 v hv; omega
          rw [hemp, card_empty]; omega
        · by_cases hb4 : b = 4
          · subst hb4
            by_cases h5 : A5.card = 5
            · have htA5 := hA5_tight h5
              have htP := hA5_sub htA5
              have hsc5 : 5 ≤ score t tight_v := by
                have hle2 := (mem_filter.mp htP).2
                have hge1 : 1 ≤ d3 tight_v := by rw [hd3_def tight_v, hL3]; exact H.d3_ge_one tight_v
                dsimp only [score, need_rem, need]
                rw [dif_neg ht, if_neg ht4, if_pos hle2, if_pos htP, if_pos htA5, if_pos rfl]; omega
              have hsub : (A5.filter fun v => score t v ≤ 4) ⊆ A5.erase tight_v := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem htA5, h5])
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
  subst hL3
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
    tight_v A (fun v => by rw [hneed_eq v]; dsimp only [need]; rw [hd3_def v]) score hscore_le hscore_cnt

end E19H1C3Pasch


/-
# H1 Case C3 (Pasch) Part 2: `|T| = 7` (`|R| = 3`) and Top-Level `close_of_c3_pasch`
-/

namespace E19H1C3R3
open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1Closers2 E19H1C3Pasch

/-- Subcase C3b1 (`|T| = 7`, `|R| = 3`, `|P| = 6`): explicit 6-step schedule (`n1 = 0, n2 = 6`). -/
lemma close_of_c3_r3_p6 (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ T) (hP4_card : P4.card = 4)
    (hR3 : (T \ P4).card = 3)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (hU_card : (insert H.v0 (S3.biUnion fun c => H.starTri c)).card = 7)
    (hU_d3 : ∀ u ∈ insert H.v0 (S3.biUnion fun c => H.starTri c), 3 ≤ d3 u)
    (hP4_sub_U : ∀ p ∈ P4, p ⊆ insert H.v0 (S3.biUnion fun c => H.starTri c))
    (hR_inter_U : ∀ r ∈ T \ P4, (r ∩ insert H.v0 (S3.biUnion fun c => H.starTri c)).card ≤ 1)
    (hR_avail : ∀ r ∈ T \ P4, 2 ≤ (H.avail r ∩ S3).card)
    (p4 : (Finset (Fin 13))) (hp4 : p4 ∈ P4)
    (r6 : (Finset (Fin 13))) (hr6 : r6 ∈ T \ P4) (hdisj6 : Disjoint r6 p4)
    (hP6 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card = 6)
    (hdeg_sum : 6 ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card +
      3 * (6 - (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card)) :
    False := by
  let U := insert H.v0 (S3.biUnion fun c => H.starTri c)
  let R := T \ P4
  let R' := R.erase r6
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hP_sub_Uc : P ⊆ Finset.univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
  have hUc_card : (Finset.univ \ U).card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  have hP6' : P.card = 6 := hP6
  have hP_eq_Uc : P = Finset.univ \ U := eq_of_subset_of_card_le hP_sub_Uc (by omega)
  have hN2_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card := by
    change 6 ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card + 3 * (6 - P.card) at hdeg_sum; omega
  have hP_all_d2 : ∀ v ∈ P, d3 v = 2 := by
    have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 2) ⊆ P :=
      fun v hv => mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩
    have heq := eq_of_subset_of_card_le hsub (by omega)
    intro v hv
    have hv2 : v ∈ Finset.univ.filter fun v : Fin 13 => d3 v = 2 := heq.symm ▸ hv
    exact (mem_filter.mp hv2).2
  have hR'2 : R'.card = 2 := by rw [card_erase_of_mem hr6, hR3]
  obtain ⟨r1, r2, hr12_ne, hR'eq⟩ := card_eq_two.mp hR'2
  have hr1_R' : r1 ∈ R' := hR'eq ▸ mem_insert_self r1 {r2}
  have hr2_R' : r2 ∈ R' := hR'eq ▸ mem_insert_of_mem (mem_singleton_self r2)
  have hr1_R : r1 ∈ R := mem_of_mem_erase hr1_R'
  have hr2_R : r2 ∈ R := mem_of_mem_erase hr2_R'
  have hr1_ne_r6 : r1 ≠ r6 := (mem_erase.mp hr1_R').1
  have hr2_ne_r6 : r2 ≠ r6 := (mem_erase.mp hr2_R').1
  -- Pick distinct c_a in avail r1 cap S3, c_b in (avail r2 cap S3).erase c_a, c_cl in (S3.erase c_a).erase c_b
  obtain ⟨c_a, hc_a⟩ := card_pos.mp (by have := hR_avail r1 hr1_R; omega : 0 < (H.avail r1 ∩ S3).card)
  have hc_a_S3 : c_a ∈ S3 := (mem_inter.mp hc_a).2
  have hcb_pos : 0 < ((H.avail r2 ∩ S3).erase c_a).card := by
    have h2 := hR_avail r2 hr2_R
    by_cases hm : c_a ∈ H.avail r2 ∩ S3
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨c_b, hc_b_er⟩ := card_pos.mp hcb_pos
  have hcab_ne : c_a ≠ c_b := (mem_erase.mp hc_b_er).1.symm
  have hc_b : c_b ∈ H.avail r2 ∩ S3 := mem_of_mem_erase hc_b_er
  have hc_b_S3 : c_b ∈ S3 := (mem_inter.mp hc_b).2
  have hcl_card : ((S3.erase c_a).erase c_b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcab_ne.symm, hc_b_S3⟩), card_erase_of_mem hc_a_S3, hS3]
  obtain ⟨c_cl, hc_cl_eq⟩ := card_eq_one.mp hcl_card
  have hc_cl_mem : c_cl ∈ (S3.erase c_a).erase c_b := hc_cl_eq ▸ mem_singleton_self c_cl
  have hcl_ne_b : c_cl ≠ c_b := (mem_erase.mp hc_cl_mem).1
  have hcl_ne_a : c_cl ≠ c_a := (mem_erase.mp (mem_of_mem_erase hc_cl_mem)).1
  have hcl_S3 : c_cl ∈ S3 := mem_of_mem_erase (mem_of_mem_erase hc_cl_mem)
  let rCol : (Finset (Fin 13)) → Fin 6 := fun r => if r = r1 then c_a else c_b
  let rOf : Fin 6 → Option (Finset (Fin 13)) := fun c => if c = c_a then some r1 else if c = c_b then some r2 else none
  obtain ⟨c3, S, hc3, hS_cov, hS_v0, hS_card, hS_clean, hS_notS3, hS_rOf, _⟩ :=
    build_pasch_k7_coloring L L3 hL3 hlin hb3 H T hT_def S3 hS3 P4 hP4_sub hP4_card hP4_sub_U
      p4 hp4 r6 hr6 hdisj6 rCol rOf
      (fun r hr => by
        change r ∈ R' at hr; rw [hR'eq] at hr
        rcases mem_insert.mp hr with rfl | h2
        · simp only [rCol, if_pos rfl]; exact hc_a
        · rw [mem_singleton.mp h2]; simp only [rCol, if_neg hr12_ne.symm]; exact hc_b)
      (fun r hr => by
        change r ∈ R' at hr; rw [hR'eq] at hr
        rcases mem_insert.mp hr with rfl | h2
        · simp only [rCol, rOf, if_pos rfl]
        · rw [mem_singleton.mp h2]; dsimp only [rCol, rOf]; rw [if_neg hr12_ne.symm, if_neg hcab_ne.symm, if_pos rfl])
      (fun c r hr => by
        dsimp only [rOf] at hr
        by_cases h1 : c = c_a
        · rw [if_pos h1] at hr; exact ⟨Option.some.inj hr ▸ hr1_R', by rw [← Option.some.inj hr, h1]; simp only [rCol, if_pos rfl]⟩
        · rw [if_neg h1] at hr
          by_cases h2 : c = c_b
          · rw [if_pos h2] at hr
            exact ⟨Option.some.inj hr ▸ hr2_R', by rw [← Option.some.inj hr, h2]; simp only [rCol, if_neg hr12_ne.symm]⟩
          · rw [if_neg h2] at hr; cases hr)
  have hS_cl : S c_cl.castSucc = H.starTri c_cl := hS_clean c_cl hcl_S3 (by simp only [rOf, if_neg hcl_ne_a, if_neg hcl_ne_b])
  -- Each v in P has exactly 1 triple of R containing v (since d3 v = 2 and v not in U)!
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hv_R_eq1 : ∀ v ∈ P, (R.filter fun r => v ∈ r).card = 1 := by
    intro v hv
    have hvUc : v ∈ Finset.univ \ U := hP_sub_Uc hv
    have hvnotU : v ∉ U := (mem_sdiff.mp hvUc).2
    have hvne : v ≠ H.v0 := fun h => hvnotU (h ▸ mem_insert_self _ _)
    have heq : (L3.filter fun b => v ∈ b) = insert (H.starTri (H.colOf v)) (R.filter fun r => v ∈ r) := by
      ext b; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hbL3, hvb⟩
        by_cases hv0b : H.v0 ∈ b
        · left; obtain ⟨c, rfl⟩ := H.hstar_all b (hL3 ▸ hbL3) hv0b; rw [H.hcol_unique v hvne c hvb]
        · right
          have hbT : b ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨hbL3, hv0b⟩
          have hbnotP4 : b ∉ P4 := fun hp => hvnotU (hP4_sub_U b hp hvb)
          exact ⟨mem_sdiff.mpr ⟨hbT, hbnotP4⟩, hvb⟩
      · rintro (rfl | ⟨hbR, hvb⟩)
        · exact ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
        · exact ⟨hT_L3 b (mem_sdiff.mp hbR).1, hvb⟩
    have hnot : H.starTri (H.colOf v) ∉ R.filter fun r => v ∈ r := fun h =>
      hT_nv0 _ (mem_sdiff.mp (mem_filter.mp h).1).1 (H.hstar_v0 _)
    have hd2 := hP_all_d2 v hv
    rw [hd3_def v, heq, card_insert_of_notMem hnot] at hd2; omega
  -- Hence r6 \ U, r1 \ U, r2 \ U are pairwise disjoint subsets of P, each of card >= 2, hence each of card = 2!
  have hR_disj_P : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (a ∩ P) (b ∩ P) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun v hva hvb => ?_
    have hvP := (mem_inter.mp hva).2
    have hsub : ({a, b} : Finset (Finset (Fin 13))) ⊆ R.filter fun r => v ∈ r :=
      insert_subset (mem_filter.mpr ⟨ha, (mem_inter.mp hva).1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb, (mem_inter.mp hvb).1⟩))
    have := (by rw [card_pair hne] : ({a, b} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub
    have := hv_R_eq1 v hvP; omega
  have hR_cap_P_ge2 : ∀ r ∈ R, 2 ≤ (r ∩ P).card := fun r hr => by
    have hrc : r.card = 3 := by
      have hL3r := hT_L3 r (mem_sdiff.mp hr).1
      have h1 := (mem_filter.mp (hL3 ▸ hL3r)).2; have h2 := hb3 r (mem_filter.mp (hL3 ▸ hL3r)).1; omega
    have heq : r ∩ P = r \ U := by rw [hP_eq_Uc]; ext x; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    rw [heq]; have hsp := card_sdiff_add_card_inter r U
    have hru : (r ∩ U).card ≤ 1 := hR_inter_U r hr; omega
  have hReq_3 : R = {r6, r1, r2} := by
    have h1 : R = insert r6 R' := (insert_erase hr6).symm
    rw [h1, hR'eq]
  have hR_cap_P_eq2 : ∀ r ∈ R, (r ∩ P).card = 2 := by
    have hdisj1 : Disjoint (r6 ∩ P) (r1 ∩ P ∪ r2 ∩ P) :=
      disjoint_union_right.mpr ⟨hR_disj_P r6 hr6 r1 hr1_R hr1_ne_r6.symm, hR_disj_P r6 hr6 r2 hr2_R hr2_ne_r6.symm⟩
    have hdisj2 : Disjoint (r1 ∩ P) (r2 ∩ P) := hR_disj_P r1 hr1_R r2 hr2_R hr12_ne
    have hsub : (r6 ∩ P) ∪ (r1 ∩ P ∪ r2 ∩ P) ⊆ P :=
      union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
    have hsum := card_le_card hsub
    rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, hP6] at hsum
    have h6 := hR_cap_P_ge2 r6 hr6; have h1 := hR_cap_P_ge2 r1 hr1_R; have h2 := hR_cap_P_ge2 r2 hr2_R
    intro r hr; rw [hReq_3] at hr
    rcases mem_insert.mp hr with rfl | hr'
    · omega
    · rcases mem_insert.mp hr' with rfl | hr''
      · omega
      · rw [mem_singleton.mp hr'']; omega
  -- Pick {u6, tight_v} = r6 cap P
  obtain ⟨u6, tight_v, hu6_ne_t, hr6_eq⟩ := card_eq_two.mp (hR_cap_P_eq2 r6 hr6)
  have hu6_r6P : u6 ∈ r6 ∩ P := hr6_eq ▸ mem_insert_self u6 {tight_v}
  have ht_r6P : tight_v ∈ r6 ∩ P := hr6_eq ▸ mem_insert_of_mem (mem_singleton_self tight_v)
  have hu6_P : u6 ∈ P := (mem_inter.mp hu6_r6P).2
  have ht_P : tight_v ∈ P := (mem_inter.mp ht_r6P).2
  have hu6_ne_v0 : u6 ≠ H.v0 := fun h => (mem_sdiff.mp (hP_sub_Uc hu6_P)).2 (h ▸ mem_insert_self _ _)
  have ht_ne_v0 : tight_v ≠ H.v0 := fun h => (mem_sdiff.mp (hP_sub_Uc ht_P)).2 (h ▸ mem_insert_self _ _)
  let s0 := H.colOf u6
  let s1 := H.colOf tight_v
  have hs0_notS3 : s0 ∉ S3 := fun hs =>
    (mem_sdiff.mp (hP_sub_Uc hu6_P)).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨s0, hs, H.hcol_mem u6 hu6_ne_v0⟩))
  have hs1_notS3 : s1 ∉ S3 := fun hs =>
    (mem_sdiff.mp (hP_sub_Uc ht_P)).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨s1, hs, H.hcol_mem tight_v ht_ne_v0⟩))
  have hs0_ne_s1 : s0 ≠ s1 := fun h => by
    have hsub : ({u6, tight_v} : (Finset (Fin 13))) ⊆ r6 ∩ H.starTri s0 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hu6_r6P).1, H.hcol_mem u6 hu6_ne_v0⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp ht_r6P).1, h ▸ H.hcol_mem tight_v ht_ne_v0⟩))
    have hr6_L : r6 ∈ L := (mem_filter.mp (hL3 ▸ hT_L3 r6 (mem_sdiff.mp hr6).1)).1
    have hne_blk : r6 ≠ H.starTri s0 := fun heq => hT_nv0 r6 (mem_sdiff.mp hr6).1 (heq ▸ H.hstar_v0 s0)
    have := (card_le_card hsub).trans (hlin r6 hr6_L _ (mem_filter.mp (H.hstar_mem s0)).1 hne_blk)
    rw [card_pair hu6_ne_t] at this; omega
  have hS3c_card : (Finset.univ \ S3).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ S3), card_univ, Fintype.card_fin, hS3]
  have hs2_card : (((Finset.univ \ S3).erase s0).erase s1).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hs0_ne_s1.symm, mem_sdiff.mpr ⟨mem_univ s1, hs1_notS3⟩⟩),
        card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ s0, hs0_notS3⟩), hS3c_card]
  obtain ⟨s2, hs2_eq⟩ := card_eq_one.mp hs2_card
  have hs2_mem : s2 ∈ ((Finset.univ \ S3).erase s0).erase s1 := hs2_eq ▸ mem_singleton_self s2
  have hs2_ne_s1 : s2 ≠ s1 := (mem_erase.mp hs2_mem).1
  have hs2_ne_s0 : s2 ≠ s0 := (mem_erase.mp (mem_of_mem_erase hs2_mem)).1
  have hs2_notS3 : s2 ∉ S3 := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hs2_mem))).2
  -- Extract z0 (other vertex of starTri s0), z1 (other of starTri s1), {z2, z3} = (starTri s2).erase v0
  have hstar_er2 : ∀ c : Fin 6, ((H.starTri c).erase H.v0).card = 2 := fun c => by
    have h1 := (mem_filter.mp (H.hstar_mem c)).2; have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1
    rw [card_erase_of_mem (H.hstar_v0 c)]; omega
  have hz0_card : (((H.starTri s0).erase H.v0).erase u6).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu6_ne_v0, H.hcol_mem u6 hu6_ne_v0⟩), hstar_er2 s0]
  obtain ⟨z0, hz0_eq⟩ := card_eq_one.mp hz0_card
  have hz0_er : z0 ∈ (H.starTri s0).erase H.v0 := mem_of_mem_erase (hz0_eq ▸ mem_singleton_self z0)
  have hz0_ne_u6 : z0 ≠ u6 := (mem_erase.mp (hz0_eq ▸ mem_singleton_self z0)).1
  have hz1_card : (((H.starTri s1).erase H.v0).erase tight_v).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ht_ne_v0, H.hcol_mem tight_v ht_ne_v0⟩), hstar_er2 s1]
  obtain ⟨z1, hz1_eq⟩ := card_eq_one.mp hz1_card
  have hz1_er : z1 ∈ (H.starTri s1).erase H.v0 := mem_of_mem_erase (hz1_eq ▸ mem_singleton_self z1)
  have hz1_ne_t : z1 ≠ tight_v := (mem_erase.mp (hz1_eq ▸ mem_singleton_self z1)).1
  obtain ⟨z2, z3, hz23_ne, hz23_eq⟩ := card_eq_two.mp (hstar_er2 s2)
  have hz2_er : z2 ∈ (H.starTri s2).erase H.v0 := hz23_eq ▸ mem_insert_self z2 {z3}
  have hz3_er : z3 ∈ (H.starTri s2).erase H.v0 := hz23_eq ▸ mem_insert_of_mem (mem_singleton_self z3)
  -- Colors of u6, z0, tight_v, z1, z2, z3:
  have hcol_z0 : H.colOf z0 = s0 := H.hcol_unique z0 (mem_erase.mp hz0_er).1 s0 (mem_erase.mp hz0_er).2
  have hcol_z1 : H.colOf z1 = s1 := H.hcol_unique z1 (mem_erase.mp hz1_er).1 s1 (mem_erase.mp hz1_er).2
  have hcol_z2 : H.colOf z2 = s2 := H.hcol_unique z2 (mem_erase.mp hz2_er).1 s2 (mem_erase.mp hz2_er).2
  have hcol_z3 : H.colOf z3 = s2 := H.hcol_unique z3 (mem_erase.mp hz3_er).1 s2 (mem_erase.mp hz3_er).2
  have hmem_P_of_notS3 : ∀ c ∉ S3, ∀ x ∈ (H.starTri c).erase H.v0, x ∈ P := fun c hc x hx => by
    rw [hP_eq_Uc]; refine mem_sdiff.mpr ⟨mem_univ x, fun hxU => ?_⟩
    rcases mem_insert.mp hxU with rfl | hxbi
    · exact (mem_erase.mp hx).1 rfl
    · obtain ⟨c', hc'S3, hxc'⟩ := mem_biUnion.mp hxbi
      have e1 := H.hcol_unique x (mem_erase.mp hx).1 c (mem_erase.mp hx).2
      have e2 := H.hcol_unique x (mem_erase.mp hx).1 c' hxc'
      exact hc (e1.symm.trans e2 ▸ hc'S3)
  have hz0_P : z0 ∈ P := hmem_P_of_notS3 s0 hs0_notS3 z0 hz0_er
  have hz1_P : z1 ∈ P := hmem_P_of_notS3 s1 hs1_notS3 z1 hz1_er
  have hz2_P : z2 ∈ P := hmem_P_of_notS3 s2 hs2_notS3 z2 hz2_er
  have hz3_P : z3 ∈ P := hmem_P_of_notS3 s2 hs2_notS3 z3 hz3_er
  -- Every v in P is one of {u6, z0, tight_v, z1, z2, z3}
  have hP_six : ∀ v ∈ P, v = u6 ∨ v = z0 ∨ v = tight_v ∨ v = z1 ∨ v = z2 ∨ v = z3 := by
    intro v hv
    have hvUc := hP_sub_Uc hv
    have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
    have hcv_notS3 : H.colOf v ∉ S3 := fun hs =>
      (mem_sdiff.mp hvUc).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨H.colOf v, hs, H.hcol_mem v hvne⟩))
    have hcv_cases : H.colOf v = s0 ∨ H.colOf v = s1 ∨ H.colOf v = s2 := by
      by_cases h0 : H.colOf v = s0; exact Or.inl h0
      by_cases h1 : H.colOf v = s1; exact Or.inr (Or.inl h1)
      right; right
      have hm : H.colOf v ∈ ((Finset.univ \ S3).erase s0).erase s1 :=
        mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, mem_sdiff.mpr ⟨mem_univ _, hcv_notS3⟩⟩⟩
      rw [hs2_eq, mem_singleton] at hm; exact hm
    rcases hcv_cases with h0 | h1 | h2
    · by_cases hu : v = u6; exact Or.inl hu
      right; left
      have hm : v ∈ ((H.starTri s0).erase H.v0).erase u6 :=
        mem_erase.mpr ⟨hu, mem_erase.mpr ⟨hvne, h0 ▸ H.hcol_mem v hvne⟩⟩
      rw [hz0_eq, mem_singleton] at hm; exact hm
    · by_cases ht : v = tight_v; exact Or.inr (Or.inr (Or.inl ht))
      right; right; right; left
      have hm : v ∈ ((H.starTri s1).erase H.v0).erase tight_v :=
        mem_erase.mpr ⟨ht, mem_erase.mpr ⟨hvne, h1 ▸ H.hcol_mem v hvne⟩⟩
      rw [hz1_eq, mem_singleton] at hm; exact hm
    · right; right; right; right
      have hm : v ∈ (H.starTri s2).erase H.v0 := mem_erase.mpr ⟨hvne, h2 ▸ H.hcol_mem v hvne⟩
      rw [hz23_eq] at hm
      rcases mem_insert.mp hm with rfl | hm2; exact Or.inl rfl; exact Or.inr (mem_singleton.mp hm2)
  -- Distinctness among {u6, z0, tight_v, z1, z2, z3}
  have hnot_r1_u6 : u6 ∉ r1 := fun h =>
    disjoint_left.mp (hR_disj_P r6 hr6 r1 hr1_R hr1_ne_r6.symm) hu6_r6P (mem_inter.mpr ⟨h, hu6_P⟩)
  have hnot_r2_u6 : u6 ∉ r2 := fun h =>
    disjoint_left.mp (hR_disj_P r6 hr6 r2 hr2_R hr2_ne_r6.symm) hu6_r6P (mem_inter.mpr ⟨h, hu6_P⟩)
  have hnot_r1_t : tight_v ∉ r1 := fun h =>
    disjoint_left.mp (hR_disj_P r6 hr6 r1 hr1_R hr1_ne_r6.symm) ht_r6P (mem_inter.mpr ⟨h, ht_P⟩)
  have hnot_r2_t : tight_v ∉ r2 := fun h =>
    disjoint_left.mp (hR_disj_P r6 hr6 r2 hr2_R hr2_ne_r6.symm) ht_r6P (mem_inter.mpr ⟨h, ht_P⟩)
  -- Each z in {z0, z1, z2, z3} is in EXACTLY ONE of r1, r2!
  have hz_xor_r12 : ∀ z ∈ P, z ≠ u6 → z ≠ tight_v → (z ∈ r1 ∧ z ∉ r2) ∨ (z ∈ r2 ∧ z ∉ r1) := by
    intro z hz hne1 hne2
    have hnot6 : z ∉ r6 := fun h => by
      have : z ∈ r6 ∩ P := mem_inter.mpr ⟨h, hz⟩
      rw [hr6_eq] at this; rcases mem_insert.mp this with rfl | h2
      · exact hne1 rfl
      · exact hne2 (mem_singleton.mp h2)
    obtain ⟨r, hr⟩ := card_pos.mp (by rw [hv_R_eq1 z hz]; omega : 0 < (R.filter fun r => z ∈ r).card)
    have hrR := (mem_filter.mp hr).1; have hzr := (mem_filter.mp hr).2
    rw [hReq_3] at hrR
    rcases mem_insert.mp hrR with rfl | hr'
    · exact absurd hzr hnot6
    · rcases mem_insert.mp hr' with hreq | hr''
      · rw [hreq] at hzr
        left; exact ⟨hzr, fun h2 => disjoint_left.mp (hR_disj_P r1 hr1_R r2 hr2_R hr12_ne) (mem_inter.mpr ⟨hzr, hz⟩) (mem_inter.mpr ⟨h2, hz⟩)⟩
      · rw [mem_singleton.mp hr''] at hzr
        right; exact ⟨hzr, fun h1 => disjoint_left.mp (hR_disj_P r1 hr1_R r2 hr2_R hr12_ne) (mem_inter.mpr ⟨h1, hz⟩) (mem_inter.mpr ⟨hzr, hz⟩)⟩
  -- Explicit cols : Fin 6 -> Fin 7 = [c_a, c_b, s0, s1, s2, c_cl]
  let cols6 : Fin 6 → Fin 6 := fun t =>
    match t.1 with
    | 0 => c_a | 1 => c_b | 2 => s0 | 3 => s1 | 4 => s2 | _ => c_cl
  let cols : Fin 6 → Fin 7 := fun t => (cols6 t).castSucc
  have hcols_inj : Function.Injective cols := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h6 : cols6 ⟨a, ha⟩ = cols6 ⟨b, hb⟩ := Fin.castSucc_inj.mp hab
    have hS3_mem : ∀ x : Fin 6, cols6 x ∈ S3 ↔ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 5 := fun ⟨x, hx⟩ => by
      interval_cases x <;> dsimp only [cols6]
      · exact ⟨fun _ => Or.inl rfl, fun _ => hc_a_S3⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hc_b_S3⟩
      · exact ⟨fun h => absurd h hs0_notS3, fun h => by rcases h with h | h | h <;> omega⟩
      · exact ⟨fun h => absurd h hs1_notS3, fun h => by rcases h with h | h | h <;> omega⟩
      · exact ⟨fun h => absurd h hs2_notS3, fun h => by rcases h with h | h | h <;> omega⟩
      · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hcl_S3⟩
    have hiff : (a = 0 ∨ a = 1 ∨ a = 5) ↔ (b = 0 ∨ b = 1 ∨ b = 5) := by
      rw [← hS3_mem ⟨a, ha⟩, h6, hS3_mem ⟨b, hb⟩]
    by_cases haS : a = 0 ∨ a = 1 ∨ a = 5
    · have hbS := hiff.mp haS
      rcases haS with rfl | rfl | rfl <;> rcases hbS with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp only [cols6] at h6
      · exact absurd h6 hcab_ne
      · exact absurd h6.symm hcl_ne_a
      · exact absurd h6.symm hcab_ne
      · exact absurd h6.symm hcl_ne_b
      · exact absurd h6 hcl_ne_a
      · exact absurd h6 hcl_ne_b
    · have hbS : ¬ (b = 0 ∨ b = 1 ∨ b = 5) := fun h => haS (hiff.mpr h)
      have ha234 : a = 2 ∨ a = 3 ∨ a = 4 := by omega
      have hb234 : b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases ha234 with rfl | rfl | rfl <;> rcases hb234 with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp only [cols6] at h6
      · exact absurd h6 hs0_ne_s1
      · exact absurd h6.symm hs2_ne_s0
      · exact absurd h6.symm hs0_ne_s1
      · exact absurd h6.symm hs2_ne_s1
      · exact absurd h6 hs2_ne_s0
      · exact absurd h6 hs2_ne_s1
  -- Explicit A : Fin 6 -> Finset (Fin 13):
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    match t.1 with
    | 0 => insert u6 (r2 ∩ P)
    | 1 => insert u6 (r1 ∩ P)
    | 2 => {tight_v, z2}
    | 3 => {z0, z3}
    | 4 => {u6, z1}
    | _ => P.erase u6
  -- Pairwise distinctness helpers for {u6, z0, tight_v, z1, z2, z3}
  have hne_col : ∀ x y : Fin 13, H.colOf x ≠ H.colOf y → x ≠ y := fun x y h heq => h (heq ▸ rfl)
  have hu6_ne_z1 : u6 ≠ z1 := hne_col u6 z1 (by rw [hcol_z1]; exact hs0_ne_s1)
  have hu6_ne_z2 : u6 ≠ z2 := hne_col u6 z2 (by rw [hcol_z2]; exact hs2_ne_s0.symm)
  have hu6_ne_z3 : u6 ≠ z3 := hne_col u6 z3 (by rw [hcol_z3]; exact hs2_ne_s0.symm)
  have hz0_ne_t : z0 ≠ tight_v := hne_col z0 tight_v (by rw [hcol_z0]; exact hs0_ne_s1)
  have hz0_ne_z1 : z0 ≠ z1 := hne_col z0 z1 (by rw [hcol_z0, hcol_z1]; exact hs0_ne_s1)
  have hz0_ne_z2 : z0 ≠ z2 := hne_col z0 z2 (by rw [hcol_z0, hcol_z2]; exact hs2_ne_s0.symm)
  have hz0_ne_z3 : z0 ≠ z3 := hne_col z0 z3 (by rw [hcol_z0, hcol_z3]; exact hs2_ne_s0.symm)
  have ht_ne_z2 : tight_v ≠ z2 := hne_col tight_v z2 (by rw [hcol_z2]; exact hs2_ne_s1.symm)
  have ht_ne_z3 : tight_v ≠ z3 := hne_col tight_v z3 (by rw [hcol_z3]; exact hs2_ne_s1.symm)
  have hz1_ne_z2 : z1 ≠ z2 := hne_col z1 z2 (by rw [hcol_z1, hcol_z2]; exact hs2_ne_s1.symm)
  have hz1_ne_z3 : z1 ≠ z3 := hne_col z1 z3 (by rw [hcol_z1, hcol_z3]; exact hs2_ne_s1.symm)
  have hA0 : A 0 = insert u6 (r2 ∩ P) := rfl
  have hA1 : A 1 = insert u6 (r1 ∩ P) := rfl
  have hA2 : A 2 = {tight_v, z2} := rfl
  have hA3 : A 3 = {z0, z3} := rfl
  have hA4 : A 4 = {u6, z1} := rfl
  have hA5 : A 5 = P.erase u6 := rfl
  have hcard_fin6 : ∀ S6 : Finset (Fin 6), S6.card =
      (if (0 : Fin 6) ∈ S6 then 1 else 0) + (if (1 : Fin 6) ∈ S6 then 1 else 0) +
      (if (2 : Fin 6) ∈ S6 then 1 else 0) + (if (3 : Fin 6) ∈ S6 then 1 else 0) +
      (if (4 : Fin 6) ∈ S6 then 1 else 0) + (if (5 : Fin 6) ∈ S6 then 1 else 0) := fun S6 => by
    rw [card_eq_sum_ones, show S6 = Finset.univ.filter (· ∈ S6) by ext x; simp, sum_filter, Fin.sum_univ_six]
    simp only [mem_filter, mem_univ, true_and]
  have hneed_eq : ∀ v : Fin 13,
      let d3v := (L3.filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = tight_v then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card = needv := by
    intro v; dsimp only; rw [← hd3_def v]
    by_cases hvP : v ∈ P
    · have hd2 : d3 v = 2 := hP_all_d2 v hvP
      rw [if_pos (by omega : d3 v ≤ 2), hd2, hcard_fin6]
      simp only [mem_filter, mem_univ, true_and, hA0, hA1, hA2, hA3, hA4, hA5,
        mem_insert, mem_singleton, mem_erase, mem_inter]
      rcases hP_six v hvP with hv_eq | hv_eq | hv_eq | hv_eq | hv_eq | hv_eq
      · rw [hv_eq]; simp [hu6_ne_t, hu6_ne_z1, hu6_ne_z2, hu6_ne_z3, hz0_ne_u6.symm]
      · rw [hv_eq]; rcases hz_xor_r12 z0 hz0_P hz0_ne_u6 hz0_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz0_P, hz0_ne_u6, hz0_ne_t, hz0_ne_z1, hz0_ne_z2, hz0_ne_z3]
      · rw [hv_eq]; simp [hnot_r1_t, hnot_r2_t, ht_P, hu6_ne_t.symm, hz0_ne_t.symm, hz1_ne_t.symm, ht_ne_z2, ht_ne_z3]
      · rw [hv_eq]; rcases hz_xor_r12 z1 hz1_P hu6_ne_z1.symm hz1_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz1_P, hu6_ne_z1.symm, hz1_ne_t, hz0_ne_z1.symm, hz1_ne_z2, hz1_ne_z3]
      · rw [hv_eq]; rcases hz_xor_r12 z2 hz2_P hu6_ne_z2.symm ht_ne_z2.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz2_P, hu6_ne_z2.symm, ht_ne_z2.symm, hz0_ne_z2.symm, hz1_ne_z2.symm, hz23_ne]
      · rw [hv_eq]; rcases hz_xor_r12 z3 hz3_P hu6_ne_z3.symm ht_ne_z3.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz3_P, hu6_ne_z3.symm, ht_ne_z3.symm, hz0_ne_z3.symm, hz1_ne_z3.symm, hz23_ne.symm]
    · have hgt2 : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ v, h⟩)
      rw [if_neg hgt2, card_eq_zero]
      ext ⟨t, ht⟩; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      interval_cases t <;> simp only [A, mem_insert, mem_singleton, mem_erase, mem_inter]
      · rintro (rfl | ⟨_, hP⟩); exact hvP hu6_P; exact hvP hP
      · rintro (rfl | ⟨_, hP⟩); exact hvP hu6_P; exact hvP hP
      · rintro (rfl | rfl); exact hvP ht_P; exact hvP hz2_P
      · rintro (rfl | rfl); exact hvP hz0_P; exact hvP hz3_P
      · rintro (rfl | rfl); exact hvP hu6_P; exact hvP hz1_P
      · rintro ⟨_, hP⟩; exact hvP hP
  let score : Fin 6 → Fin 13 → ℕ := fun t v =>
    match t.1 with
    | 0 => 3
    | 1 => if v = u6 then 2 else 3
    | 2 => if v = tight_v then 3 else 2
    | 3 => 2
    | 4 => if v = u6 then 1 else 2
    | _ => if v = tight_v then 5 else 4
  have hscore_le : ∀ t : Fin 6, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro ⟨t, ht⟩ v hv
    have hvP : v ∈ P := by
      interval_cases t <;> simp only [A, mem_insert, mem_singleton, mem_erase, mem_inter] at hv
      · rcases hv with rfl | ⟨_, hP⟩; exact hu6_P; exact hP
      · rcases hv with rfl | ⟨_, hP⟩; exact hu6_P; exact hP
      · rcases hv with rfl | rfl; exact ht_P; exact hz2_P
      · rcases hv with rfl | rfl; exact hz0_P; exact hz3_P
      · rcases hv with rfl | rfl; exact hu6_P; exact hz1_P
      · exact hv.2
    have hvUc := hP_sub_Uc hvP
    have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
    have hd2 : d3 v = 2 := hP_all_d2 v hvP
    have hvnotS : v ∉ S (cols ⟨t, ht⟩) := by
      interval_cases t <;> simp only [cols, cols6, A, mem_insert, mem_singleton, mem_erase, mem_inter] at hv ⊢
      · rw [hS_rOf c_a hc_a_S3 r1 (by simp only [rOf, if_pos rfl]) v hvUc]
        rcases hv with rfl | ⟨hr2v, _⟩
        · exact hnot_r1_u6
        · exact fun hr1v => disjoint_left.mp (hR_disj_P r1 hr1_R r2 hr2_R hr12_ne) (mem_inter.mpr ⟨hr1v, hvP⟩) (mem_inter.mpr ⟨hr2v, hvP⟩)
      · rw [hS_rOf c_b hc_b_S3 r2 (by dsimp only [rOf]; rw [if_neg hcab_ne.symm, if_pos rfl]) v hvUc]
        rcases hv with rfl | ⟨hr1v, _⟩
        · exact hnot_r2_u6
        · exact fun hr2v => disjoint_left.mp (hR_disj_P r1 hr1_R r2 hr2_R hr12_ne) (mem_inter.mpr ⟨hr1v, hvP⟩) (mem_inter.mpr ⟨hr2v, hvP⟩)
      · rw [hS_notS3 s0 hs0_notS3 v hvUc]
        rcases hv with hveq | hveq
        · rw [hveq]; intro h; exact hs0_ne_s1 (H.hcol_unique tight_v ht_ne_v0 s0 (mem_erase.mp h).2).symm
        · rw [hveq]; intro h; exact hs2_ne_s0 ((H.hcol_unique z2 (mem_erase.mp hz2_er).1 s0 (mem_erase.mp h).2).symm.trans hcol_z2).symm
      · rw [hS_notS3 s1 hs1_notS3 v hvUc]
        rcases hv with hveq | hveq
        · rw [hveq]; intro h; exact hs0_ne_s1 (hcol_z0.symm.trans (H.hcol_unique z0 (mem_erase.mp hz0_er).1 s1 (mem_erase.mp h).2))
        · rw [hveq]; intro h; exact hs2_ne_s1 ((H.hcol_unique z3 (mem_erase.mp hz3_er).1 s1 (mem_erase.mp h).2).symm.trans hcol_z3).symm
      · rw [hS_notS3 s2 hs2_notS3 v hvUc]
        rcases hv with hveq | hveq
        · rw [hveq]; intro h; exact hs2_ne_s0 (H.hcol_unique u6 hu6_ne_v0 s2 (mem_erase.mp h).2).symm
        · rw [hveq]; intro h; exact hs2_ne_s1 (hcol_z1.symm.trans (H.hcol_unique z1 (mem_erase.mp hz1_er).1 s2 (mem_erase.mp h).2)).symm
      · rw [hS_cl]; exact fun h => (mem_sdiff.mp hvUc).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨c_cl, hcl_S3, h⟩))
    have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
      (S (cols ⟨t, ht⟩)) (hS_v0 (cols6 ⟨t, ht⟩)) v hvne hvnotS
    rw [← hL3, ← hd3_def v, hd2] at hav
    have hpf_le : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t ∧ v ∈ A t').card =
        (if 0 < t ∧ v ∈ A 0 then 1 else 0) + (if 1 < t ∧ v ∈ A 1 then 1 else 0) +
        (if 2 < t ∧ v ∈ A 2 then 1 else 0) + (if 3 < t ∧ v ∈ A 3 then 1 else 0) +
        (if 4 < t ∧ v ∈ A 4 then 1 else 0) + (if 5 < t ∧ v ∈ A 5 then 1 else 0) := by
      rw [hcard_fin6]
      simp only [mem_filter, mem_univ, true_and, Fin.val_zero, Fin.val_one,
        show (2 : Fin 6).1 = 2 from rfl, show (3 : Fin 6).1 = 3 from rfl,
        show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl]
    rw [hpf_le]
    interval_cases t
    · have hSc : (S (cols ⟨0, ht⟩)).card ≤ 6 := hS_card c_a
      have hsc_eq : score ⟨0, ht⟩ v = 3 := rfl
      rw [hsc_eq]; simp only [Nat.not_lt_zero, false_and, ite_false]; omega
    · have hSc : (S (cols ⟨1, ht⟩)).card ≤ 6 := hS_card c_b
      have hsc_eq : score ⟨1, ht⟩ v = if v = u6 then 2 else 3 := rfl
      have hAv : v ∈ insert u6 (r1 ∩ P) := hv
      rw [hsc_eq]; simp only [hA0, mem_insert, mem_inter] at hAv ⊢
      rcases hAv with hveq | ⟨hr1v, _⟩
      · rw [hveq] at hav ⊢
        simp only [show (0 : ℕ) < 1 from Nat.zero_lt_one, true_and, true_or, ite_true,
          show ¬ (1 : ℕ) < 1 from by omega, show ¬ (2 : ℕ) < 1 from by omega,
          show ¬ (3 : ℕ) < 1 from by omega, show ¬ (4 : ℕ) < 1 from by omega,
          show ¬ (5 : ℕ) < 1 from by omega, false_and, ite_false]; omega
      · have hne_u6 : v ≠ u6 := fun h => hnot_r1_u6 (h ▸ hr1v)
        have hnot_r2 : v ∉ r2 := fun hr2v =>
          disjoint_left.mp (hR_disj_P r1 hr1_R r2 hr2_R hr12_ne) (mem_inter.mpr ⟨hr1v, hvP⟩) (mem_inter.mpr ⟨hr2v, hvP⟩)
        simp only [hne_u6, hnot_r2, false_and, false_or, and_false,
          show ¬ (1 : ℕ) < 1 from by omega, show ¬ (2 : ℕ) < 1 from by omega,
          show ¬ (3 : ℕ) < 1 from by omega, show ¬ (4 : ℕ) < 1 from by omega,
          show ¬ (5 : ℕ) < 1 from by omega, ite_false]; omega
    · have hSc : (S (cols (2 : Fin 6))).card ≤ 6 := hS_card s0
      have hsc_eq : score (2 : Fin 6) v = if v = tight_v then 3 else 2 := rfl
      have hAv : v ∈ ({tight_v, z2} : Finset (Fin 13)) := hv
      rw [show (⟨2, ht⟩ : Fin 6) = 2 from rfl] at hav ⊢
      rw [hsc_eq]; simp only [hA0, hA1, mem_insert, mem_singleton, mem_inter] at hAv ⊢
      rcases hAv with hveq | hveq
      · rw [hveq] at hav ⊢; simp [hnot_r1_t, hnot_r2_t, hu6_ne_t.symm]; omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z2 hz2_P hu6_ne_z2.symm ht_ne_z2.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz2_P, hu6_ne_z2.symm, ht_ne_z2.symm] <;> omega
    · have hSc : (S (cols (3 : Fin 6))).card ≤ 6 := hS_card s1
      have hsc_eq : score (3 : Fin 6) v = 2 := rfl
      have hAv : v ∈ ({z0, z3} : Finset (Fin 13)) := hv
      rw [show (⟨3, ht⟩ : Fin 6) = 3 from rfl] at hav ⊢
      rw [hsc_eq]; simp only [hA0, hA1, hA2, mem_insert, mem_singleton, mem_inter] at hAv ⊢
      rcases hAv with hveq | hveq
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z0 hz0_P hz0_ne_u6 hz0_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz0_P, hz0_ne_u6, hz0_ne_t, hz0_ne_z2] <;> omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z3 hz3_P hu6_ne_z3.symm ht_ne_z3.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz3_P, hu6_ne_z3.symm, ht_ne_z3.symm, hz23_ne.symm] <;> omega
    · have hSc : (S (cols (4 : Fin 6))).card ≤ 6 := hS_card s2
      have hsc_eq : score (4 : Fin 6) v = if v = u6 then 1 else 2 := rfl
      have hAv : v ∈ ({u6, z1} : Finset (Fin 13)) := hv
      rw [show (⟨4, ht⟩ : Fin 6) = 4 from rfl] at hav ⊢
      rw [hsc_eq]; simp only [hA0, hA1, hA2, hA3, mem_insert, mem_singleton, mem_inter] at hAv ⊢
      rcases hAv with hveq | hveq
      · rw [hveq] at hav ⊢; simp [hu6_ne_t, hu6_ne_z2, hz0_ne_u6.symm, hu6_ne_z3]; omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z1 hz1_P hu6_ne_z1.symm hz1_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz1_P, hu6_ne_z1.symm, hz1_ne_t, hz1_ne_z2, hz0_ne_z1.symm, hz1_ne_z3] <;> omega
    · have hSc3 : (S (cols (5 : Fin 6))).card = 3 := by
        change (S c_cl.castSucc).card = 3
        rw [hS_cl]; have h1 := (mem_filter.mp (H.hstar_mem c_cl)).2
        have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c_cl)).1; omega
      have hsc_eq : score (5 : Fin 6) v = if v = tight_v then 5 else 4 := rfl
      have hAv : v ∈ P.erase u6 := hv
      rw [show (⟨5, ht⟩ : Fin 6) = 5 from rfl] at hav ⊢
      rw [hsc_eq]; simp only [hA0, hA1, hA2, hA3, hA4, mem_insert, mem_singleton, mem_erase, mem_inter] at hAv ⊢
      rcases hP_six v hvP with hveq | hveq | hveq | hveq | hveq | hveq
      · exact absurd hveq hAv.1
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z0 hz0_P hz0_ne_u6 hz0_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz0_P, hz0_ne_u6, hz0_ne_t, hz0_ne_z1, hz0_ne_z2, hz0_ne_z3] <;> omega
      · rw [hveq] at hav ⊢; simp [hnot_r1_t, hnot_r2_t, hu6_ne_t.symm, hz0_ne_t.symm, hz1_ne_t.symm, ht_ne_z2, ht_ne_z3]; omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z1 hz1_P hu6_ne_z1.symm hz1_ne_t with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz1_P, hu6_ne_z1.symm, hz1_ne_t, hz0_ne_z1.symm, hz1_ne_z2, hz1_ne_z3] <;> omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z2 hz2_P hu6_ne_z2.symm ht_ne_z2.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz2_P, hu6_ne_z2.symm, ht_ne_z2.symm, hz0_ne_z2.symm, hz1_ne_z2.symm, hz23_ne] <;> omega
      · rw [hveq] at hav ⊢; rcases hz_xor_r12 z3 hz3_P hu6_ne_z3.symm ht_ne_z3.symm with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;>
          simp [h1, h2, hz3_P, hu6_ne_z3.symm, ht_ne_z3.symm, hz0_ne_z3.symm, hz1_ne_z3.symm, hz23_ne.symm] <;> omega
  have hscore_cnt : ∀ t : Fin 6, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro ⟨t, ht⟩ b
    interval_cases t
    · have hle3 : (insert u6 (r2 ∩ P)).card ≤ 3 := (card_insert_le _ _).trans (by rw [hR_cap_P_eq2 r2 hr2_R])
      simp only [A, score]
      by_cases hb : b ≤ 2
      · have hemp : ((insert u6 (r2 ∩ P)).filter fun _ => 3 ≤ b) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; omega
        rw [hemp, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · have hle3 : (insert u6 (r1 ∩ P)).card ≤ 3 := (card_insert_le _ _).trans (by rw [hR_cap_P_eq2 r1 hr1_R])
      simp only [A, score]
      by_cases hb1 : b ≤ 1
      · have hemp : ((insert u6 (r1 ∩ P)).filter fun v => (if v = u6 then 2 else 3) ≤ b) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; split_ifs <;> omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((insert u6 (r1 ∩ P)).filter fun v => (if v = u6 then 2 else 3) ≤ 2) ⊆ {u6} := fun v hv => by
            have := (mem_filter.mp hv).2; split_ifs at this with h; exact mem_singleton.mpr h; omega
          exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · simp only [A, score]
      by_cases hb1 : b ≤ 1
      · have hemp : (({tight_v, z2} : Finset (Fin 13)).filter fun v => (if v = tight_v then 3 else 2) ≤ b) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; split_ifs <;> omega
        rw [hemp, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
    · simp only [A, score]
      by_cases hb1 : b ≤ 1
      · have hemp : (({z0, z3} : Finset (Fin 13)).filter fun _ => 2 ≤ b) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; omega
        rw [hemp, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
    · simp only [A, score]
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : (({u6, z1} : Finset (Fin 13)).filter fun v => (if v = u6 then 1 else 2) ≤ 0) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; split_ifs <;> omega
        rw [hemp, card_empty]
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : (({u6, z1} : Finset (Fin 13)).filter fun v => (if v = u6 then 1 else 2) ≤ 1) ⊆ {u6} := fun v hv => by
            have := (mem_filter.mp hv).2; split_ifs at this with h; exact mem_singleton.mpr h; omega
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · exact (card_le_card (filter_subset _ _)).trans ((card_insert_le _ _).trans (by rw [card_singleton]; omega))
    · simp only [A, score]
      have hcard5 : (P.erase u6).card = 5 := by rw [card_erase_of_mem hu6_P, hP6]
      have ht_mem : tight_v ∈ P.erase u6 := mem_erase.mpr ⟨hu6_ne_t.symm, ht_P⟩
      by_cases hb3_le : b ≤ 3
      · have hemp : ((P.erase u6).filter fun v => (if v = tight_v then 5 else 4) ≤ b) = ∅ := by
          ext x; simp; split_ifs <;> omega
        rw [hemp, card_empty]; omega
      · by_cases hb4 : b = 4
        · subst hb4
          have hsub : ((P.erase u6).filter fun v => (if v = tight_v then 5 else 4) ≤ 4) ⊆ (P.erase u6).erase tight_v :=
            fun v hv => mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; rw [if_pos rfl] at this; omega,
              (mem_filter.mp hv).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht_mem, hcard5])
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
  subst hL3
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
    tight_v A hneed_eq score hscore_le hscore_cnt

/-- Subcase C3b2 (`|T| = 7`, `|R| = 3`, `|P| <= 5`): 1 clean star color LAST, global balanced on 5 colors. -/
lemma close_of_c3_r3_ple5 (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ T) (hP4_card : P4.card = 4)
    (hR3 : (T \ P4).card = 3)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (hU_d3 : ∀ u ∈ insert H.v0 (S3.biUnion fun c => H.starTri c), 3 ≤ d3 u)
    (hP4_sub_U : ∀ p ∈ P4, p ⊆ insert H.v0 (S3.biUnion fun c => H.starTri c))
    (hR_avail : ∀ r ∈ T \ P4, 2 ≤ (H.avail r ∩ S3).card)
    (p4 : (Finset (Fin 13))) (hp4 : p4 ∈ P4)
    (r6 : (Finset (Fin 13))) (hr6 : r6 ∈ T \ P4) (hdisj6 : Disjoint r6 p4)
    (hP_le5 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card ≤ 5)
    (hN1_le3 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 3)
    (hdeg_sum : 6 ≤ (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card +
      3 * (6 - (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card)) :
    False := by
  let U := insert H.v0 (S3.biUnion fun c => H.starTri c)
  let R := T \ P4
  let R' := R.erase r6
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hR'2 : R'.card = 2 := by rw [card_erase_of_mem hr6, hR3]
  obtain ⟨r1, r2, hr12_ne, hR'eq⟩ := card_eq_two.mp hR'2
  have hr1_R' : r1 ∈ R' := hR'eq ▸ mem_insert_self r1 {r2}
  have hr2_R' : r2 ∈ R' := hR'eq ▸ mem_insert_of_mem (mem_singleton_self r2)
  have hr1_R : r1 ∈ R := mem_of_mem_erase hr1_R'
  have hr2_R : r2 ∈ R := mem_of_mem_erase hr2_R'
  obtain ⟨c_a, hc_a⟩ := card_pos.mp (by have := hR_avail r1 hr1_R; omega : 0 < (H.avail r1 ∩ S3).card)
  have hc_a_S3 : c_a ∈ S3 := (mem_inter.mp hc_a).2
  have hcb_pos : 0 < ((H.avail r2 ∩ S3).erase c_a).card := by
    have h2 := hR_avail r2 hr2_R
    by_cases hm : c_a ∈ H.avail r2 ∩ S3
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  obtain ⟨c_b, hc_b_er⟩ := card_pos.mp hcb_pos
  have hcab_ne : c_a ≠ c_b := (mem_erase.mp hc_b_er).1.symm
  have hc_b : c_b ∈ H.avail r2 ∩ S3 := mem_of_mem_erase hc_b_er
  have hc_b_S3 : c_b ∈ S3 := (mem_inter.mp hc_b).2
  have hcl_card : ((S3.erase c_a).erase c_b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcab_ne.symm, hc_b_S3⟩), card_erase_of_mem hc_a_S3, hS3]
  obtain ⟨c_cl, hc_cl_eq⟩ := card_eq_one.mp hcl_card
  have hc_cl_mem : c_cl ∈ (S3.erase c_a).erase c_b := hc_cl_eq ▸ mem_singleton_self c_cl
  have hcl_ne_b : c_cl ≠ c_b := (mem_erase.mp hc_cl_mem).1
  have hcl_ne_a : c_cl ≠ c_a := (mem_erase.mp (mem_of_mem_erase hc_cl_mem)).1
  have hcl_S3 : c_cl ∈ S3 := mem_of_mem_erase (mem_of_mem_erase hc_cl_mem)
  let rCol : (Finset (Fin 13)) → Fin 6 := fun r => if r = r1 then c_a else c_b
  let rOf : Fin 6 → Option (Finset (Fin 13)) := fun c => if c = c_a then some r1 else if c = c_b then some r2 else none
  obtain ⟨c3, S, hc3, hS_cov, hS_v0, hS_card, hS_clean, hS_notS3, hS_rOf, hS_inter⟩ :=
    build_pasch_k7_coloring L L3 hL3 hlin hb3 H T hT_def S3 hS3 P4 hP4_sub hP4_card hP4_sub_U
      p4 hp4 r6 hr6 hdisj6 rCol rOf
      (fun r hr => by
        change r ∈ R' at hr; rw [hR'eq] at hr
        rcases mem_insert.mp hr with rfl | h2
        · simp only [rCol, if_pos rfl]; exact hc_a
        · rw [mem_singleton.mp h2]; simp only [rCol, if_neg hr12_ne.symm]; exact hc_b)
      (fun r hr => by
        change r ∈ R' at hr; rw [hR'eq] at hr
        rcases mem_insert.mp hr with rfl | h2
        · simp only [rCol, rOf, if_pos rfl]
        · rw [mem_singleton.mp h2]; dsimp only [rCol, rOf]; rw [if_neg hr12_ne.symm, if_neg hcab_ne.symm, if_pos rfl])
      (fun c r hr => by
        dsimp only [rOf] at hr
        by_cases h1 : c = c_a
        · rw [if_pos h1] at hr; exact ⟨Option.some.inj hr ▸ hr1_R', by rw [← Option.some.inj hr, h1]; simp only [rCol, if_pos rfl]⟩
        · rw [if_neg h1] at hr
          by_cases h2 : c = c_b
          · rw [if_pos h2] at hr
            exact ⟨Option.some.inj hr ▸ hr2_R', by rw [← Option.some.inj hr, h2]; simp only [rCol, if_neg hr12_ne.symm]⟩
          · rw [if_neg h2] at hr; cases hr)
  have hS_cl : S c_cl.castSucc = H.starTri c_cl := hS_clean c_cl hcl_S3 (by simp only [rOf, if_neg hcl_ne_a, if_neg hcl_ne_b])
  -- Enumerate rem : Fin 5 -> Fin 6 as (univ \ S3) (0,1,2) + c_a (3) + c_b (4)
  have hS3c_card : (Finset.univ \ S3).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ S3), card_univ, Fintype.card_fin, hS3]
  obtain ⟨eS3c⟩ : Nonempty (Fin 3 ≃ ↑(Finset.univ \ S3)) :=
    ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hS3c_card)).symm⟩
  let rem : Fin 5 → Fin 6 := fun i =>
    if h : i.1 < 3 then (eS3c ⟨i.1, h⟩).1
    else if i.1 = 3 then c_a else c_b
  have hrem_inj : Function.Injective rem := by
    intro a b hab
    by_cases ha : a.1 < 3 <;> by_cases hb : b.1 < 3
    · simp only [rem, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (eS3c.injective (Subtype.ext hab)))
    · simp only [rem, dif_pos ha, dif_neg hb] at hab
      split_ifs at hab
      · exact absurd (hab.symm ▸ hc_a_S3) (mem_sdiff.mp (eS3c ⟨a.1, ha⟩).2).2
      · exact absurd (hab.symm ▸ hc_b_S3) (mem_sdiff.mp (eS3c ⟨a.1, ha⟩).2).2
    · simp only [rem, dif_neg ha, dif_pos hb] at hab
      split_ifs at hab
      · exact absurd (hab ▸ hc_a_S3) (mem_sdiff.mp (eS3c ⟨b.1, hb⟩).2).2
      · exact absurd (hab ▸ hc_b_S3) (mem_sdiff.mp (eS3c ⟨b.1, hb⟩).2).2
    · simp only [rem, dif_neg ha, dif_neg hb] at hab
      by_cases ha3 : a.1 = 3 <;> by_cases hb3' : b.1 = 3
      · exact Fin.ext (by omega)
      · rw [if_pos ha3, if_neg hb3'] at hab; exact absurd hab hcab_ne
      · rw [if_neg ha3, if_pos hb3'] at hab; exact absurd hab.symm hcab_ne
      · exact Fin.ext (by have := a.2; have := b.2; omega)
  have hrem_ne_cl : ∀ i : Fin 5, rem i ≠ c_cl := fun i => by
    dsimp only [rem]
    by_cases hi : i.1 < 3
    · rw [dif_pos hi]; exact fun h => (mem_sdiff.mp (eS3c ⟨i.1, hi⟩).2).2 (h ▸ hcl_S3)
    · rw [dif_neg hi]; split_ifs
      · exact hcl_ne_a.symm
      · exact hcl_ne_b.symm
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  have hP_sub_Uc : P ⊆ Finset.univ \ U := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
  have hP_disj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hP_un : P = N1 ∪ N2 := by
    ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]
    have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
    omega
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have h3n1_2n2 : 3 * N1.card + 2 * N2.card ≤ 12 := by
    change 6 ≤ N2.card + 3 * (6 - P.card) at hdeg_sum; change P.card ≤ 5 at hP_le5; omega
  let tight_v : Fin 13 :=
    if h1 : N1.Nonempty then h1.choose
    else if hP : P.Nonempty then hP.choose
    else H.v0
  have htight_P : P.Nonempty → tight_v ∈ P := fun hP => by
    dsimp only [tight_v]
    by_cases h1 : N1.Nonempty
    · rw [dif_pos h1]; have := (mem_filter.mp h1.choose_spec).2; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · rw [dif_neg h1, dif_pos hP]; exact hP.choose_spec
  have htight_n1 : ∀ v : Fin 13, d3 v = 1 → d3 tight_v = 1 := fun v hv => by
    have h1 : N1.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    dsimp only [tight_v]; rw [dif_pos h1]; exact (mem_filter.mp h1.choose_spec).2
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = tight_v then 1 else 0) else 0
  let need_rem : Fin 13 → ℕ := fun v => need v - (if v ∈ P then 1 else 0)
  let forbid : Fin 13 → Finset (Fin 5) := fun v => Finset.univ.filter fun i : Fin 5 => v ∈ S (rem i).castSucc
  -- Membership characterization for v in P and i : Fin 5:
  have hv_mem_r_ge2 : ∀ v ∈ P, ∀ r ∈ R, v ∈ r → d3 v = 2 := by
    intro v hv r hr hvr
    have hvUc := hP_sub_Uc hv
    have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
    have hsub2 : ({H.starTri (H.colOf v), r} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
      · rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨hT_L3 r (mem_sdiff.mp hr).1, hvr⟩
    have hne_sr : H.starTri (H.colOf v) ≠ r := fun h => hT_nv0 r (mem_sdiff.mp hr).1 (h ▸ H.hstar_v0 _)
    have hge2 : 2 ≤ d3 v := by
      rw [hd3_def v]
      exact (by rw [card_pair hne_sr] : ({H.starTri (H.colOf v), r} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub2
    have hle2 := (mem_filter.mp hv).2; omega
  have hforb_le_d3 : ∀ v : Fin 13, 0 < need_rem v → (forbid v).card ≤ d3 v := by
    intro v hpos
    have hvP : v ∈ P := by
      by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
    have hvUc := hP_sub_Uc hvP
    have hvne : v ≠ H.v0 := fun h => (mem_sdiff.mp hvUc).2 (h ▸ mem_insert_self _ _)
    have hsub : (forbid v).image rem ⊆ insert (H.colOf v) ((if v ∈ r1 then {c_a} else ∅) ∪ (if v ∈ r2 then {c_b} else ∅)) := by
      intro c hc; obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have hvS : v ∈ S (rem i).castSucc := (mem_filter.mp hi).2
      dsimp only [rem] at hvS ⊢
      by_cases h3 : i.1 < 3
      · rw [dif_pos h3] at hvS ⊢
        have hvst := (hS_notS3 (eS3c ⟨i.1, h3⟩).1 (mem_sdiff.mp (eS3c ⟨i.1, h3⟩).2).2 v hvUc).mp hvS
        rw [← H.hcol_unique v hvne _ (mem_erase.mp hvst).2]; exact mem_insert_self _ _
      · rw [dif_neg h3] at hvS ⊢
        by_cases h3e : i.1 = 3
        · rw [if_pos h3e] at hvS ⊢
          have hvr1 : v ∈ r1 := (hS_rOf c_a hc_a_S3 r1 (by simp only [rOf, if_pos rfl]) v hvUc).mp hvS
          exact mem_insert_of_mem (mem_union_left _ (by rw [if_pos hvr1]; exact mem_singleton_self c_a))
        · rw [if_neg h3e] at hvS ⊢
          have hvr2 : v ∈ r2 := (hS_rOf c_b hc_b_S3 r2 (by dsimp only [rOf]; rw [if_neg hcab_ne.symm, if_pos rfl]) v hvUc).mp hvS
          exact mem_insert_of_mem (mem_union_right _ (by rw [if_pos hvr2]; exact mem_singleton_self c_b))
    have hle := card_le_card hsub; rw [card_image_of_injective _ hrem_inj] at hle
    -- Cannot be in BOTH r1 and r2 since d3 v <= 2!
    have hnot_both : ¬ (v ∈ r1 ∧ v ∈ r2) := fun ⟨h1, h2⟩ => by
      have hsub3 : ({H.starTri (H.colOf v), r1, r2} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb'
        · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
        · rcases mem_insert.mp hb' with hbr1 | hb''
          · rw [hbr1]; exact mem_filter.mpr ⟨hT_L3 r1 (mem_sdiff.mp hr1_R).1, h1⟩
          · rw [mem_singleton.mp hb'']; exact mem_filter.mpr ⟨hT_L3 r2 (mem_sdiff.mp hr2_R).1, h2⟩
      have hne1 : H.starTri (H.colOf v) ≠ r1 := fun h => hT_nv0 r1 (mem_sdiff.mp hr1_R).1 (h ▸ H.hstar_v0 _)
      have hne2 : H.starTri (H.colOf v) ≠ r2 := fun h => hT_nv0 r2 (mem_sdiff.mp hr2_R).1 (h ▸ H.hstar_v0 _)
      have h3 : ({H.starTri (H.colOf v), r1, r2} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hr12_ne]
      have hge3 := h3 ▸ card_le_card hsub3; rw [← hd3_def v] at hge3
      have hle2 := (mem_filter.mp hvP).2; omega
    by_cases h1 : v ∈ r1
    · have h2 : v ∉ r2 := fun h => hnot_both ⟨h1, h⟩
      rw [if_pos h1, if_neg h2, union_empty] at hle
      have hle2 : (insert (H.colOf v) ({c_a} : Finset (Fin 6))).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
      have hd2 := hv_mem_r_ge2 v hvP r1 hr1_R h1; omega
    · by_cases h2 : v ∈ r2
      · rw [if_neg h1, if_pos h2, empty_union] at hle
        have hle2 : (insert (H.colOf v) ({c_b} : Finset (Fin 6))).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
        have hd2 := hv_mem_r_ge2 v hvP r2 hr2_R h2; omega
      · rw [if_neg h1, if_neg h2, union_empty, insert_empty_eq, card_singleton] at hle
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        omega
  have hfeas : ∀ v : Fin 13, need_rem v + (forbid v).card ≤ 5 := by
    intro v
    by_cases hpos : 0 < need_rem v
    · have hfd := hforb_le_d3 v hpos
      have hvP : v ∈ P := by
        by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
        dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
      have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      have hnr_le : need_rem v ≤ 6 - 2 * d3 v := by
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
      omega
    · have : (forbid v).card ≤ 5 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
  obtain ⟨Sch0, _, hSch0_c, hSch0_d, _, hcut0⟩ := exists_global_balanced_schedule forbid need_rem hfeas
  -- Sum formula: sum_v need_rem v + [P.Nonempty] = 4 * N1.card + 2 * N2.card
  have hsum_eq : ∑ v : Fin 13, need_rem v + (if P.Nonempty then 1 else 0) = 4 * N1.card + 2 * N2.card := by
    have hsp : ∑ v : Fin 13, need_rem v = ∑ v ∈ P, need_rem v := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (fun v => d3 v ≤ 2) need_rem]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ d3 v ≤ 2), need_rem v = 0 :=
        sum_eq_zero fun v hv => by dsimp only [need_rem, need]; rw [if_neg (mem_filter.mp hv).2]; omega
      change ∑ v ∈ P, need_rem v + _ = ∑ v ∈ P, need_rem v; omega
    rw [hsp]
    by_cases hPne : P.Nonempty
    · rw [if_pos hPne]
      have htP := htight_P hPne
      have hpt : ∀ v ∈ P, need_rem v + (if v = tight_v then 1 else 0) = if d3 v = 1 then 4 else 2 := fun v hv => by
        have hle2 := (mem_filter.mp hv).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hv]; split_ifs <;> omega
      have h1 : ∑ v ∈ P, (need_rem v + if v = tight_v then 1 else 0) = ∑ v ∈ P, need_rem v + 1 := by
        rw [sum_add_distrib, sum_ite_eq' P tight_v (fun _ => 1), if_pos htP]
      have h2 : ∑ v ∈ P, (if d3 v = 1 then 4 else 2) = 4 * N1.card + 2 * N2.card := by
        rw [hP_un, sum_union hP_disj]
        have s1 : ∑ v ∈ N1, (if d3 v = 1 then 4 else 2) = 4 * N1.card := by
          calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
            _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ v ∈ N2, (if d3 v = 1 then 4 else 2) = 2 * N2.card := by
          calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => if_neg (by have := (mem_filter.mp hv).2; omega)
            _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      rw [← h1, sum_congr rfl hpt, h2]
    · rw [if_neg hPne, not_nonempty_iff_eq_empty.mp hPne, sum_empty]
      have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
      omega
  have hsum13 : ∑ v : Fin 13, need_rem v ≤ 13 := by
    change N1.card ≤ 3 at hN1_le3
    by_cases hPne : P.Nonempty
    · rw [if_pos hPne] at hsum_eq; omega
    · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
      rw [if_neg hPne] at hsum_eq; omega
  let Fset : Fin 5 → Finset (Fin 13) := fun i => S (rem i).castSucc ∩ P
  let isStar : Fin 5 → Prop := fun i => i.1 < 3
  have hFcard : ∀ i : Fin 5, (Fset i).card ≤ 3 := fun i => by
    dsimp only [Fset, rem]
    by_cases h3 : i.1 < 3
    · rw [dif_pos h3]
      have hsub : S (eS3c ⟨i.1, h3⟩).1.castSucc ∩ P ⊆ H.starTri (eS3c ⟨i.1, h3⟩).1 := fun v hv =>
        (mem_erase.mp ((hS_notS3 _ (mem_sdiff.mp (eS3c ⟨i.1, h3⟩).2).2 v (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1)).2
      exact (card_le_card hsub).trans (hb3 _ (mem_filter.mp (H.hstar_mem _)).1)
    · rw [dif_neg h3]
      by_cases h3e : i.1 = 3
      · rw [if_pos h3e]
        have hsub : S c_a.castSucc ∩ P ⊆ r1 := fun v hv =>
          (hS_rOf c_a hc_a_S3 r1 (by simp only [rOf, if_pos rfl]) v (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1
        exact (card_le_card hsub).trans (hb3 r1 (mem_filter.mp (hL3 ▸ hT_L3 r1 (mem_sdiff.mp hr1_R).1)).1)
      · rw [if_neg h3e]
        have hsub : S c_b.castSucc ∩ P ⊆ r2 := fun v hv =>
          (hS_rOf c_b hc_b_S3 r2 (by dsimp only [rOf]; rw [if_neg hcab_ne.symm, if_pos rfl]) v (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1
        exact (card_le_card hsub).trans (hb3 r2 (mem_filter.mp (hL3 ▸ hT_L3 r2 (mem_sdiff.mp hr2_R).1)).1)
  have hFstar_card : ∀ i : Fin 5, isStar i → (Fset i).card ≤ 2 := fun i hi => by
    dsimp only [Fset, rem]; rw [dif_pos hi]
    have hsub : S (eS3c ⟨i.1, hi⟩).1.castSucc ∩ P ⊆ (H.starTri (eS3c ⟨i.1, hi⟩).1).erase H.v0 := fun v hv =>
      (hS_notS3 _ (mem_sdiff.mp (eS3c ⟨i.1, hi⟩).2).2 v (hP_sub_Uc (mem_inter.mp hv).2)).mp (mem_inter.mp hv).1
    have h1 := (mem_filter.mp (H.hstar_mem (eS3c ⟨i.1, hi⟩).1)).2
    have h2 := hb3 _ (mem_filter.mp (H.hstar_mem (eS3c ⟨i.1, hi⟩).1)).1
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (H.hstar_v0 _)]; omega)
  have hFnonstar_d2 : ∀ i : Fin 5, ¬ isStar i → ∀ v ∈ Fset i, d3 v = 2 := fun i hns v hv => by
    have hvP := (mem_inter.mp hv).2; have hvS := (mem_inter.mp hv).1
    dsimp only [rem] at hvS; rw [dif_neg hns] at hvS
    by_cases h3e : i.1 = 3
    · rw [if_pos h3e] at hvS
      exact hv_mem_r_ge2 v hvP r1 hr1_R ((hS_rOf c_a hc_a_S3 r1 (by simp only [rOf, if_pos rfl]) v (hP_sub_Uc hvP)).mp hvS)
    · rw [if_neg h3e] at hvS
      exact hv_mem_r_ge2 v hvP r2 hr2_R ((hS_rOf c_b hc_b_S3 r2 (by dsimp only [rOf]; rw [if_neg hcab_ne.symm, if_pos rfl]) v (hP_sub_Uc hvP)).mp hvS)
  have hFstar_disj : ∀ i1 i2 : Fin 5, i1 ≠ i2 → isStar i1 → isStar i2 → Fset i1 ∩ Fset i2 = ∅ := by
    intro i1 i2 hne h1 h2
    ext v; simp only [Fset, mem_inter, notMem_empty, iff_false]
    rintro ⟨⟨hvS1, hvP⟩, ⟨hvS2, _⟩⟩
    dsimp only [rem] at hvS1 hvS2; rw [dif_pos h1] at hvS1; rw [dif_pos h2] at hvS2
    have he1 := (hS_notS3 _ (mem_sdiff.mp (eS3c ⟨i1.1, h1⟩).2).2 v (hP_sub_Uc hvP)).mp hvS1
    have he2 := (hS_notS3 _ (mem_sdiff.mp (eS3c ⟨i2.1, h2⟩).2).2 v (hP_sub_Uc hvP)).mp hvS2
    have hceq := (H.hcol_unique v (mem_erase.mp he1).1 _ (mem_erase.mp he1).2).symm.trans
      (H.hcol_unique v (mem_erase.mp he2).1 _ (mem_erase.mp he2).2)
    exact hne (Fin.ext (Fin.mk.inj (eS3c.injective (Subtype.ext hceq))))
  have hFinter : ∀ i1 i2 : Fin 5, i1 ≠ i2 → (Fset i1 ∩ Fset i2).card ≤ 1 := fun i1 i2 hne => by
    have hsub : Fset i1 ∩ Fset i2 ⊆ (S (rem i1).castSucc ∩ S (rem i2).castSucc) \ U := fun v hv =>
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩,
        (mem_sdiff.mp (hP_sub_Uc (mem_inter.mp (mem_inter.mp hv).1).2)).2⟩
    exact (card_le_card hsub).trans (hS_inter (rem i1) (rem i2) (fun h => hne (hrem_inj h)))
  have hFinter_d2 : ∀ i1 i2 : Fin 5, i1 ≠ i2 → ∀ v ∈ Fset i1 ∩ Fset i2, d3 v = 2 := fun i1 i2 hne v hv => by
    by_cases h1 : isStar i1
    · by_cases h2 : isStar i2
      · rw [hFstar_disj i1 i2 hne h1 h2] at hv; exact absurd hv (notMem_empty v)
      · exact hFnonstar_d2 i2 h2 v (mem_inter.mp hv).2
    · exact hFnonstar_d2 i1 h1 v (mem_inter.mp hv).1
  have hforb_mem : ∀ v i, i ∈ forbid v → 0 < need_rem v → v ∈ Fset i := fun v i hi hpos => by
    have hvP : v ∈ P := by
      by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2, hvP⟩
  have hd3_act : ∀ v, 0 < need_rem v → d3 v = 1 ∨ d3 v = 2 := fun v hpos => by
    have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
    have hle2 : d3 v ≤ 2 := by
      by_contra hgt; dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
    omega
  have hnr1_le4 : ∀ v, d3 v = 1 → need_rem v ≤ 4 := fun v hd1 => by
    have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
    dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP]; split_ifs <;> omega
  have hnr2_le2 : ∀ v, d3 v = 2 → need_rem v ≤ 2 := fun v hd2 => by
    have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
    dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP]; split_ifs <;> omega
  -- Apply c3_r3_load_le3 and c3_r3_load3_cnt!
  have hload0_le3 : ∀ i : Fin 5, (Finset.univ.filter fun v : Fin 13 => i ∈ Sch0 v).card ≤ 3 := fun i =>
    c3_r3_load_le3 Sch0 forbid d3 need_rem Fset isStar hSch0_c hforb_mem hforb_le_d3 hd3_act
      hFcard hFstar_card hFnonstar_d2 hFstar_disj hFinter hFinter_d2 hsum13 hN1_le3 hnr1_le4 hnr2_le2 hcut0 i
  have hP_act_sub : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v) ⊆ P := fun v hv => by
    by_contra hnot; have hgt : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
    have hpos := (mem_filter.mp hv).2; dsimp only [need_rem, need] at hpos; rw [if_neg hgt] at hpos; omega
  have hN1_act_eq : (Finset.univ.filter fun v : Fin 13 => 0 < need_rem v ∧ d3 v = 1) = N1 := by
    ext v; simp only [N1, mem_filter, mem_univ, true_and]
    refine ⟨And.right, fun hd1 => ⟨?_, hd1⟩⟩
    have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
    dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP]; split_ifs <;> omega
  obtain ⟨hC3_le3, hC3_n0, hC3_n1⟩ := c3_r3_load3_cnt Sch0 forbid d3 need_rem Fset isStar
    hSch0_c hforb_mem hforb_le_d3 hd3_act hFcard hFstar_card hFnonstar_d2 hFinter hFinter_d2
    hload0_le3 ((card_le_card hP_act_sub).trans hP_le5) hsum13
    (fun hact3 => by
      -- If active set has <= 3 vertices: all in P, wait tight_v (if P nonempty) is in P and could have need_rem=0 (if d3=2)
      -- or need_rem <= 3 (if d3=1). In ALL cases sum <= 4*min(3, N1) + 2*(P-N1) - [P.Nonempty]:
      -- wait if P.card = 4 and tight_v has need_rem = 0, then d3 tight_v = 2 -> N1 = 0 -> sum <= 2*4 - 1 = 7 <= 11!
      -- If P.card <= 3 -> sum <= 4*3 - 1 = 11!
      by_cases hPne : P.Nonempty
      · by_cases hN1_0 : N1.card = 0
        · rw [if_pos hPne] at hsum_eq; change P.card ≤ 5 at hP_le5; omega
        · have ht1 : d3 tight_v = 1 := by
            obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < N1.card)
            exact htight_n1 v0 (mem_filter.mp hv0).2
          have hP_eq_act : P = Finset.univ.filter fun v : Fin 13 => 0 < need_rem v := by
            refine eq_of_subset_of_card_le (fun v hv => ?_) (card_le_card hP_act_sub)
            refine mem_filter.mpr ⟨mem_univ v, ?_⟩
            have hle2 := (mem_filter.mp hv).2
            have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
            dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hv]
            by_cases hvt : v = tight_v
            · rw [if_pos hvt, hvt, ht1]; omega
            · rw [if_neg hvt]; omega
          rw [← hP_eq_act] at hact3; rw [if_pos hPne] at hsum_eq; omega
      · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
        rw [if_neg hPne] at hsum_eq; omega)
    (fun h0 => by
      rw [hN1_act_eq] at h0
      by_cases hPne : P.Nonempty
      · rw [if_pos hPne] at hsum_eq; change P.card ≤ 5 at hP_le5; omega
      · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
        rw [if_neg hPne] at hsum_eq; omega)
    (fun h1 => by
      rw [hN1_act_eq] at h1
      obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp h1
      have hv1_mem : v1 ∈ N1 := hv1_eq ▸ mem_singleton_self v1
      have hv1_d1 : d3 v1 = 1 := (mem_filter.mp hv1_mem).2
      have ht_eq : tight_v = v1 := by
        have ht1 := htight_n1 v1 hv1_d1
        have : tight_v ∈ N1 := mem_filter.mpr ⟨mem_univ tight_v, ht1⟩
        rw [hv1_eq, mem_singleton] at this; exact this
      refine ⟨?_, fun v hd1 => ?_⟩
      · have hPne : P.Nonempty := ⟨v1, mem_filter.mpr ⟨mem_univ v1, by omega⟩⟩
        rw [if_pos hPne] at hsum_eq; change P.card ≤ 5 at hP_le5; omega
      · have hv_eq : v = v1 := by
          have : v ∈ N1 := mem_filter.mpr ⟨mem_univ v, hd1⟩
          rw [hv1_eq, mem_singleton] at this; exact this
        have hvP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by omega⟩
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvP, if_pos (hv_eq.trans ht_eq.symm), hd1])
    hnr1_le4 hnr2_le2 hcut0
  -- Optional 1-swap to break A_c1 = A_c2 subset N2 when N1.card = 1!
  have hex_Sch : ∃ Sch : Fin 13 → Finset (Fin 5),
      (∀ v, (Sch v).card = need_rem v) ∧
      (∀ v, Disjoint (Sch v) (forbid v)) ∧
      (∀ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
        (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card) ∧
      (N1.card = 1 → ∀ c1 c2 : Fin 5, c1 ≠ c2 →
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch v).card = 3 →
        (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v).card = 3 →
        ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch v) ∩ N1).card = 0 →
        ((Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v) ∩ N1).card = 0 →
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch v) ≠
          (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch v)) := by
    by_cases hbad : ∃ (h1 : N1.card = 1) (c1 c2 : Fin 5), c1 ≠ c2 ∧
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v).card = 3 ∧
        (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v).card = 3 ∧
        ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ N1).card = 0 ∧
        ((Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v) ∩ N1).card = 0 ∧
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) =
          (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v)
    · obtain ⟨hN1_1, c1, c2, hc12_ne, hL1, hL2, hM1, hM2, hAeq⟩ := hbad
      obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp hN1_1
      have hv1_N1 : v1 ∈ N1 := hv1_eq ▸ mem_singleton_self v1
      have hv1_d1 : d3 v1 = 1 := (mem_filter.mp hv1_N1).2
      have hv1_P : v1 ∈ P := mem_filter.mpr ⟨mem_univ v1, by omega⟩
      have ht_eq : tight_v = v1 := by
        have ht1 := htight_n1 v1 hv1_d1
        have : tight_v ∈ N1 := mem_filter.mpr ⟨mem_univ tight_v, ht1⟩
        rw [hv1_eq, mem_singleton] at this; exact this
      have hv1_nr3 : need_rem v1 = 3 := by
        dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hv1_P, if_pos ht_eq.symm, hv1_d1]
      have hv1_not1 : c1 ∉ Sch0 v1 := fun h => by
        have : 0 < ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ N1).card :=
          card_pos.mpr ⟨v1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v1, h⟩, hv1_N1⟩⟩
        omega
      have hv1_not2 : c2 ∉ Sch0 v1 := fun h => by
        have : 0 < ((Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v) ∩ N1).card :=
          card_pos.mpr ⟨v1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v1, h⟩, hv1_N1⟩⟩
        omega
      -- Sch0 v1 = univ \ {c1, c2} (size 3)!
      have hSch_v1_eq : Sch0 v1 = Finset.univ \ {c1, c2} := by
        refine eq_of_subset_of_card_le (fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun h => by
          rcases mem_insert.mp h with rfl | h2
          · exact hv1_not1 hx
          · exact hv1_not2 (mem_singleton.mp h2 ▸ hx)⟩) ?_
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc12_ne, hSch0_c v1, hv1_nr3]
      -- |forbid v1| <= 1 => at least one c_i in {c1, c2} is not in forbid v1!
      have hfv1_le1 : (forbid v1).card ≤ 1 := hforb_le_d3 v1 (by omega) |>.trans (by omega)
      have hex_ci : ∃ c_i : Fin 5, (c_i = c1 ∨ c_i = c2) ∧ c_i ∉ forbid v1 := by
        by_contra hno; push Not at hno
        have hsub : ({c1, c2} : Finset (Fin 5)) ⊆ forbid v1 :=
          insert_subset (hno c1 (Or.inl rfl)) (singleton_subset_iff.mpr (hno c2 (Or.inr rfl)))
        have := (card_le_card hsub).trans hfv1_le1; rw [card_pair hc12_ne] at this; omega
      obtain ⟨c_i, hci_12, hci_notf⟩ := hex_ci
      -- univ \ {c1, c2} has 3 colors, only 2 non-star colors (3, 4) => exists star color c_j in univ \ {c1, c2}!
      have hex_cj : ∃ c_j ∈ Finset.univ \ ({c1, c2} : Finset (Fin 5)), isStar c_j := by
        by_contra hno; push Not at hno
        have hsub : Finset.univ \ ({c1, c2} : Finset (Fin 5)) ⊆ ({(3 : Fin 5), (4 : Fin 5)} : Finset (Fin 5)) := by
          intro x hx; have hns := hno x hx; dsimp only [isStar] at hns
          have hx34 : x.1 = 3 ∨ x.1 = 4 := by have := x.2; omega
          rcases hx34 with h3 | h4
          · exact mem_insert.mpr (Or.inl (Fin.ext h3))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext h4)))
        have := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc12_ne,
            card_pair (by decide : (3 : Fin 5) ≠ (4 : Fin 5))] at this; omega
      obtain ⟨c_j, hcj_mem, hcj_star⟩ := hex_cj
      have hcj_v1 : c_j ∈ Sch0 v1 := hSch_v1_eq.symm ▸ hcj_mem
      have hcj_ne1 : c_j ≠ c1 := fun h => (mem_sdiff.mp hcj_mem).2 (h ▸ mem_insert_self c1 {c2})
      have hcj_ne2 : c_j ≠ c2 := fun h => by
        rw [h] at hcj_mem
        exact (mem_sdiff.mp hcj_mem).2 (mem_insert_of_mem (mem_singleton_self c2))
      have hci_ne_cj : c_i ≠ c_j := by rcases hci_12 with rfl | rfl; exact hcj_ne1.symm; exact hcj_ne2.symm
      -- Pick w in A_{c_i} \ Fset c_j (possible since |A_{c_i}| = 3 and |Fset c_j| <= 2)!
      have hAci_eq : (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v) =
          (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) := by
        rcases hci_12 with rfl | rfl; rfl; exact hAeq.symm
      have hdiff_pos : 0 < ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v) \ Fset c_j).card := by
        have h1 := card_sdiff_add_card_inter (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v) (Fset c_j)
        have h2 : ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v) ∩ Fset c_j).card ≤ 2 :=
          (card_le_card inter_subset_right).trans (hFstar_card c_j hcj_star)
        rw [hAci_eq] at h1 h2 ⊢; rw [hL1] at h1; omega
      obtain ⟨w, hw⟩ := card_pos.mp hdiff_pos
      have hw_ci : c_i ∈ Sch0 w := (mem_filter.mp (mem_sdiff.mp hw).1).2
      have hw_notFj : w ∉ Fset c_j := (mem_sdiff.mp hw).2
      have hw_m1 : w ∈ Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v := hAci_eq ▸ (mem_sdiff.mp hw).1
      have hw_c1 : c1 ∈ Sch0 w := (mem_filter.mp hw_m1).2
      have hw_m2 : w ∈ Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v := hAeq ▸ hw_m1
      have hw_c2 : c2 ∈ Sch0 w := (mem_filter.mp hw_m2).2
      have hw_ne_v1 : w ≠ v1 := fun h => hv1_not1 (h ▸ hw_c1)
      have hw_d2 : d3 w = 2 := by
        have hpos : 0 < need_rem w := by rw [← hSch0_c w]; exact card_pos.mpr ⟨c1, hw_c1⟩
        rcases hd3_act w hpos with h1 | h2
        · exfalso; have : w ∈ N1 := mem_filter.mpr ⟨mem_univ w, h1⟩; rw [hv1_eq, mem_singleton] at this; exact hw_ne_v1 this
        · exact h2
      have hw_Sch_eq : Sch0 w = {c1, c2} := by
        refine (eq_of_subset_of_card_le (insert_subset hw_c1 (singleton_subset_iff.mpr hw_c2)) ?_).symm
        rw [card_pair hc12_ne, hSch0_c w]; exact hnr2_le2 w hw_d2
      have hw_not_cj : c_j ∉ Sch0 w := by
        rw [hw_Sch_eq, mem_insert, mem_singleton]; rintro (rfl | rfl); exact hcj_ne1 rfl; exact hcj_ne2 rfl
      have hw_not_fj : c_j ∉ forbid w := fun hf =>
        hw_notFj (hforb_mem w c_j hf (by rw [← hSch0_c w]; exact card_pos.mpr ⟨c1, hw_c1⟩))
      -- Swap (v1: c_j -> c_i) and (w: c_i -> c_j)!
      let Sch : Fin 13 → Finset (Fin 5) := fun v =>
        if v = v1 then insert c_i ((Sch0 v1).erase c_j)
        else if v = w then insert c_j ((Sch0 w).erase c_i)
        else Sch0 v
      have hSch_load : ∀ c : Fin 5, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card := fun c => by
        by_cases hc_i : c = c_i
        · rw [hc_i]
          have heq : (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) =
              insert v1 ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).erase w) := by
            ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch]
            by_cases hv : v = v1
            · rw [hv, if_pos rfl]; simp
            · rw [if_neg hv]
              by_cases hvw : v = w
              · rw [hvw, if_pos rfl]; simp [hci_ne_cj, hw_ne_v1]
              · rw [if_neg hvw]; simp [hv, hvw]
          have hnot_v1 : v1 ∉ (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).erase w := fun h => by
            have := (mem_filter.mp (mem_of_mem_erase h)).2
            rcases hci_12 with rfl | rfl; exact hv1_not1 this; exact hv1_not2 this
          rw [heq, card_insert_of_notMem hnot_v1, card_erase_of_mem (mem_filter.mpr ⟨mem_univ w, hw_ci⟩)]
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw_ci⟩⟩
          omega
        · by_cases hc_j : c = c_j
          · rw [hc_j]
            have heq : (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch v) =
                insert w ((Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).erase v1) := by
              ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch]
              by_cases hv : v = v1
              · rw [hv, if_pos rfl]; simp [hci_ne_cj.symm, hw_ne_v1.symm]
              · rw [if_neg hv]
                by_cases hvw : v = w
                · rw [hvw, if_pos rfl]; simp
                · rw [if_neg hvw]; simp [hv, hvw]
            have hnot_w : w ∉ (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).erase v1 := fun h =>
              hw_not_cj (mem_filter.mp (mem_of_mem_erase h)).2
            rw [heq, card_insert_of_notMem hnot_w, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, hcj_v1⟩)]
            have : 0 < (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).card :=
              card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ v1, hcj_v1⟩⟩
            omega
          · congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Sch]
            by_cases hv : v = v1
            · rw [hv, if_pos rfl]; simp [hc_i, hc_j]
            · rw [if_neg hv]
              by_cases hvw : v = w
              · rw [hvw, if_pos rfl]; simp [hc_i, hc_j]
              · rw [if_neg hvw]
      refine ⟨Sch, ?_, ?_, hSch_load, ?_⟩
      · intro v; dsimp only [Sch]
        by_cases hv : v = v1
        · rw [hv, if_pos rfl]
          have hnot_i : c_i ∉ (Sch0 v1).erase c_j := fun h => by
            have := mem_of_mem_erase h; rcases hci_12 with rfl | rfl; exact hv1_not1 this; exact hv1_not2 this
          rw [card_insert_of_notMem hnot_i, card_erase_of_mem hcj_v1, hSch0_c v1, hv1_nr3]
        · rw [if_neg hv]
          by_cases hvw : v = w
          · rw [hvw, if_pos rfl]
            have hnot_j : c_j ∉ (Sch0 w).erase c_i := fun h => hw_not_cj (mem_of_mem_erase h)
            rw [card_insert_of_notMem hnot_j, card_erase_of_mem hw_ci, hSch0_c w]
            have : 0 < need_rem w := by rw [← hSch0_c w]; exact card_pos.mpr ⟨c_i, hw_ci⟩
            omega
          · rw [if_neg hvw]; exact hSch0_c v
      · intro v; dsimp only [Sch]
        by_cases hv : v = v1
        · rw [hv, if_pos rfl]
          exact disjoint_insert_left.mpr ⟨hci_notf, (hSch0_d v1).mono_left (erase_subset _ _)⟩
        · rw [if_neg hv]
          by_cases hvw : v = w
          · rw [hvw, if_pos rfl]
            exact disjoint_insert_left.mpr ⟨hw_not_fj, (hSch0_d w).mono_left (erase_subset _ _)⟩
          · rw [if_neg hvw]; exact hSch0_d v
      · -- Now c_i contains v1, and |C3| <= 2 so c1, c2 are the ONLY two load-3 colors!
        intro _ a b hab hLa hLb hMa hMb
        have hC3_eq : (Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3) = {c1, c2} := by
          refine (eq_of_subset_of_card_le
            (insert_subset (mem_filter.mpr ⟨mem_univ c1, hL1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c2, hL2⟩))) ?_).symm
          rw [card_pair hc12_ne]; exact hC3_n1 (hN1_act_eq.symm ▸ hN1_1)
        -- Both a and b are in {c1, c2}, so one of a, b is c_i, which contains v1 -> contradicts hMa or hMb!
        have ha_mem : a ∈ ({c1, c2} : Finset (Fin 5)) := hC3_eq ▸ mem_filter.mpr ⟨mem_univ a, (hSch_load a).symm.trans hLa⟩
        have hb_mem : b ∈ ({c1, c2} : Finset (Fin 5)) := hC3_eq ▸ mem_filter.mpr ⟨mem_univ b, (hSch_load b).symm.trans hLb⟩
        have hv1_in_ci : v1 ∈ Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v :=
          mem_filter.mpr ⟨mem_univ v1, by simp only [Sch, if_pos rfl]; exact mem_insert_self _ _⟩
        have hpos_ci : 0 < ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) ∩ N1).card :=
          card_pos.mpr ⟨v1, mem_inter.mpr ⟨hv1_in_ci, hv1_N1⟩⟩
        rcases mem_insert.mp ha_mem with rfl | ha2 <;> rcases mem_insert.mp hb_mem with rfl | hb2
        · exact absurd rfl hab
        · rw [mem_singleton.mp hb2] at hMb
          rcases hci_12 with rfl | rfl <;> omega
        · rw [mem_singleton.mp ha2] at hMa
          rcases hci_12 with rfl | rfl <;> omega
        · exact absurd ((mem_singleton.mp ha2).trans (mem_singleton.mp hb2).symm) hab
    · refine ⟨Sch0, hSch0_c, hSch0_d, fun _ => rfl, fun h1 c1 c2 hne hL1 hL2 hM1 hM2 hEq =>
        hbad ⟨h1, c1, c2, hne, hL1, hL2, hM1, hM2, hEq⟩⟩
  obtain ⟨Sch, hSch_c, hSch_d, hSch_load, hSch_n1_ne⟩ := hex_Sch
  -- Order Fin 5 by key c = 2 * load(c) + (if (A_c cap N1).card = 0 then 1 else 0) antitone!
  let key : Fin 5 → ℕ := fun c =>
    2 * (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card +
    (if ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0 then 1 else 0)
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 5 key
  have hload_anti : ∀ t1 t2 : Fin 5, t1 ≤ t2 →
      (Finset.univ.filter fun v : Fin 13 => ord t2 ∈ Sch v).card ≤
        (Finset.univ.filter fun v : Fin 13 => ord t1 ∈ Sch v).card := fun t1 t2 hle => by
    have hk := hord_anti t1 t2 hle; dsimp only [key] at hk; split_ifs at hk <;> omega
  let cols : Fin 6 → Fin 7 := fun t =>
    if h : t.1 < 5 then (rem (ord ⟨t.1, h⟩)).castSucc else c_cl.castSucc
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
    · simp only [cols, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (ord.injective (hrem_inj (Fin.castSucc_inj.mp hab))))
    · simp only [cols, dif_pos ha, dif_neg hb] at hab; exact absurd (Fin.castSucc_inj.mp hab) (hrem_ne_cl _)
    · simp only [cols, dif_neg ha, dif_pos hb] at hab; exact absurd (Fin.castSucc_inj.mp hab).symm (hrem_ne_cl _)
    · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    if h : t.1 < 5 then Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h⟩ ∈ Sch v else P
  have hcard_lt5 : ∀ v : Fin 13,
      (Finset.univ.filter fun t : Fin 6 => t.1 < 5 ∧ v ∈ A t).card = need_rem v := by
    intro v
    have hbij : (Finset.univ.filter fun t : Fin 6 => t.1 < 5 ∧ v ∈ A t).card = (Sch v).card :=
      card_bij (fun x hx => ord ⟨x.1, (mem_filter.mp hx).2.1⟩)
        (fun x hx => by
          have h1 := (mem_filter.mp hx).2.1; have h2 := (mem_filter.mp hx).2.2
          simp only [A, dif_pos h1, mem_filter, mem_univ, true_and] at h2; exact h2)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj (ord.injective h)))
        (fun c hc => ⟨⟨(ord.symm c).1, by have := (ord.symm c).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, (ord.symm c).2, by
            simp only [A, dif_pos (ord.symm c).2, mem_filter, mem_univ, true_and]; simpa using hc⟩,
          by simp⟩)
    rw [hbij, hSch_c v]
  have hneed_eq : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card = need v := by
    intro v
    have hsp : (Finset.univ.filter fun t : Fin 6 => v ∈ A t) =
        (Finset.univ.filter fun t : Fin 6 => t.1 < 5 ∧ v ∈ A t) ∪
        (if v ∈ P then {(⟨5, by omega⟩ : Fin 6)} else ∅) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases ht : t.1 < 5
      · constructor
        · intro hv; exact Or.inl ⟨ht, hv⟩
        · rintro (⟨_, hv⟩ | h5)
          · exact hv
          · split_ifs at h5; rw [mem_singleton] at h5; have : t.1 = 5 := congrArg Fin.val h5; omega; exact absurd h5 (notMem_empty _)
      · have hteq : t = ⟨5, by omega⟩ := Fin.ext (by have := t.2; dsimp only; omega)
        rw [hteq]; simp only [A, dif_neg (by omega : ¬ (5 : ℕ) < 5)]
        constructor
        · intro hvP; exact Or.inr (by rw [if_pos hvP]; exact mem_singleton_self _)
        · rintro (⟨h5, _⟩ | h5)
          · omega
          · split_ifs at h5 with hvP; exact hvP; exact absurd h5 (notMem_empty _)
    have hd : Disjoint (Finset.univ.filter fun t : Fin 6 => t.1 < 5 ∧ v ∈ A t)
        (if v ∈ P then {(⟨5, by omega⟩ : Fin 6)} else ∅) := by
      refine disjoint_left.mpr fun t ht1 ht2 => ?_
      have hlt := (mem_filter.mp ht1).2.1
      split_ifs at ht2; rw [mem_singleton] at ht2; have : t.1 = 5 := congrArg Fin.val ht2; omega; exact notMem_empty _ ht2
    rw [hsp, card_union_of_disjoint hd, hcard_lt5 v]
    by_cases hvP : v ∈ P
    · have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      rw [if_pos hvP, card_singleton]
      dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
    · rw [if_neg hvP, card_empty]; dsimp only [need_rem]; rw [if_neg hvP]; omega
  -- Exact score function using true `pf`!
  let score : Fin 6 → Fin 13 → ℕ := fun t v =>
    if _h : t.1 < 5 then (12 - 2 * d3 v - 5) - (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card
    else (12 - 2 * d3 v - 2) - need_rem v
  have hscore_le : ∀ t : Fin 6, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hv
    by_cases ht : t.1 < 5
    · have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by
        simp only [A, dif_pos ht, mem_filter, mem_univ, true_and] at hv; exact hv
      have hvnotS : v ∉ S (rem (ord ⟨t.1, ht⟩)).castSucc := fun hm =>
        disjoint_left.mp (hSch_d v) hvSch (mem_filter.mpr ⟨mem_univ _, hm⟩)
      have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hS_v0 _)
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
        (S (rem (ord ⟨t.1, ht⟩)).castSucc) (hS_v0 _) v hvne hvnotS
      rw [← hL3, ← hd3_def v] at hav
      have hSc_le := hS_card (rem (ord ⟨t.1, ht⟩))
      rw [show cols t = (rem (ord ⟨t.1, ht⟩)).castSucc from dif_pos ht]
      have hsub : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t') ⊆
          (Finset.univ.filter fun t' : Fin 6 => t'.1 < 5 ∧ v ∈ A t').erase t := fun x hx =>
        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2.1; omega,
          mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩⟩
      have hpf := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ht, hv⟩), hcard_lt5 v] at hpf
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
      rcases hd3_act v hnr_pos with hd1 | hd2
      · have := hnr1_le4 v hd1; dsimp only [score]; rw [dif_pos ht]; omega
      · have := hnr2_le2 v hd2; dsimp only [score]; rw [dif_pos ht]; omega
    · have hteq : t.1 = 5 := by have := t.2; omega
      have hvP : v ∈ P := by simp only [A, dif_neg ht] at hv; exact hv
      have hvUc := hP_sub_Uc hvP
      have hvnotS : v ∉ S c_cl.castSucc := fun hm => by
        rw [hS_cl] at hm
        exact (mem_sdiff.mp hvUc).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨c_cl, hcl_S3, hm⟩))
      have hvne : v ≠ H.v0 := fun h => hvnotS (h ▸ hS_v0 c_cl)
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop
        (S c_cl.castSucc) (hS_v0 c_cl) v hvne hvnotS
      rw [← hL3, ← hd3_def v] at hav
      have hSc3 : (S c_cl.castSucc).card = 3 := by
        rw [hS_cl]; have h1 := (mem_filter.mp (H.hstar_mem c_cl)).2
        have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c_cl)).1; omega
      rw [show cols t = c_cl.castSucc from dif_neg ht]
      have hpf : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card = need_rem v := by
        rw [hteq]; exact hcard_lt5 v
      have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      have hnr_le : need_rem v ≤ 12 - 2 * d3 v - 2 := by
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvP]; split_ifs <;> omega
      dsimp only [score]; rw [dif_neg ht, hpf]; omega
  have hscore_cnt : ∀ t : Fin 6, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro t b
    by_cases ht : t.1 < 5
    · have hAt_eq : A t = Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, ht⟩ ∈ Sch v := dif_pos ht
      have hAt_le3 : (A t).card ≤ 3 := by rw [hAt_eq, hSch_load]; exact hload0_le3 _
      have hsc_ge2 : ∀ v ∈ A t, 2 ≤ score t v := fun v hv => by
        have hvSch : ord ⟨t.1, ht⟩ ∈ Sch v := by rw [hAt_eq] at hv; exact (mem_filter.mp hv).2
        have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
        have hsub : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t') ⊆
            (Finset.univ.filter fun t' : Fin 6 => t'.1 < 5 ∧ v ∈ A t').erase t := fun x hx =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2.1; omega,
            mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩⟩
        have hpf := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, ht, hv⟩), hcard_lt5 v] at hpf
        dsimp only [score]; rw [dif_pos ht]
        rcases hd3_act v hnr_pos with hd1 | hd2
        · have := hnr1_le4 v hd1; omega
        · have := hnr2_le2 v hd2; omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A t).filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hv; have := hsc_ge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          by_cases hAt2 : (A t).card ≤ 2
          · exact (card_le_card (filter_subset _ _)).trans hAt2
          · have hAt3 : (A t).card = 3 := by omega
            -- Prove t.1 <= 2 (since |C3| <= 3 and load is antitone!)
            have ht_le2 : t.1 ≤ 2 := by
              by_contra hgt2
              have hge3 : 3 ≤ t.1 := by omega
              have hsub4 : (Finset.univ.filter fun s : Fin 5 => s.1 ≤ 3).image ord ⊆
                  Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3 := by
                intro c hc; obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
                refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                have hsle : s ≤ ⟨t.1, ht⟩ := Fin.mk_le_mk.mpr (by have := (mem_filter.mp hs).2; omega)
                have hge := hload_anti s ⟨t.1, ht⟩ hsle
                have hle := hload0_le3 (ord s)
                rw [hSch_load, hSch_load] at hge; rw [hAt_eq, hSch_load] at hAt3; omega
              have h4 : (Finset.univ.filter fun s : Fin 5 => s.1 ≤ 3).card = 4 := by decide
              have := card_le_card hsub4; rw [card_image_of_injective _ ord.injective, h4] at this; omega
            -- Show exists u in A t with 3 <= score t u => |filter (<= 2)| <= 2!
            have hex3 : ∃ u ∈ A t, 3 ≤ score t u := by
              by_cases ht0 : t.1 = 0
              · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (A t).card)
                have hpf0 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ u ∈ A t').card = 0 := by
                  rw [ht0, card_eq_zero]; ext x; simp
                have hvSch : ord ⟨t.1, ht⟩ ∈ Sch u := by rw [hAt_eq] at hu; exact (mem_filter.mp hu).2
                have hnr_pos : 0 < need_rem u := by rw [← hSch_c u]; exact card_pos.mpr ⟨_, hvSch⟩
                refine ⟨u, hu, ?_⟩
                dsimp only [score]; rw [dif_pos ht, hpf0]
                rcases hd3_act u hnr_pos with hd1 | hd2 <;> omega
              · by_cases hhas1 : 0 < (A t ∩ N1).card
                · obtain ⟨u, hu⟩ := card_pos.mp hhas1
                  have huA := (mem_inter.mp hu).1; have hud1 := (mem_filter.mp (mem_inter.mp hu).2).2
                  have hpf_le2 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ u ∈ A t').card ≤ 2 := by
                    have hsub : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ u ∈ A t') ⊆
                        Finset.univ.filter fun t' : Fin 6 => t'.1 < 2 := fun x hx =>
                      mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega⟩
                    exact (card_le_card hsub).trans (by decide)
                  refine ⟨u, huA, ?_⟩
                  dsimp only [score]; rw [dif_pos ht, hud1]; omega
                · -- A t has ZERO d3=1 vertices, and t.1 >= 1!
                  -- By antitone key, t=0 ALSO has load = 3 and ZERO d3=1 vertices!
                  have hA0_3 : (A (0 : Fin 6)).card = 3 := by
                    have hge := hload_anti (0 : Fin 5) ⟨t.1, ht⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
                    have hle := hload0_le3 (ord (0 : Fin 5))
                    have h0eq : A (0 : Fin 6) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 5) ∈ Sch v := dif_pos (by omega : (0 : ℕ) < 5)
                    rw [h0eq]; rw [hAt_eq] at hAt3; rw [hSch_load, hSch_load] at hge; rw [hSch_load] at hAt3 ⊢; omega
                  have hA0_no1 : ((A (0 : Fin 6)) ∩ N1).card = 0 := by
                    have hk := hord_anti (0 : Fin 5) ⟨t.1, ht⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
                    have h0eq : A (0 : Fin 6) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 5) ∈ Sch v := dif_pos (by omega : (0 : ℕ) < 5)
                    dsimp only [key] at hk; rw [← h0eq, ← hAt_eq, hA0_3, hAt3] at hk
                    rw [if_pos (by omega)] at hk
                    split_ifs at hk with h0z; exact h0z; omega
                  -- Can N1.card >= 2? If so, non-tight v in N1 has need_rem = 4 -> misses at most 1 color, cannot miss BOTH ord 0 and ord t!
                  have hne_0t : ord (0 : Fin 5) ≠ ord ⟨t.1, ht⟩ := fun h => ht0 (congrArg Fin.val (ord.injective h)).symm
                  have hN1_le1 : N1.card ≤ 1 := by
                    by_contra hge2
                    have hpos_er : 0 < (N1.erase tight_v).card := by
                      by_cases hm : tight_v ∈ N1
                      · rw [card_erase_of_mem hm]; omega
                      · rw [erase_eq_of_notMem hm]; omega
                    obtain ⟨v2, hv2⟩ := card_pos.mp hpos_er
                    have hv2_ne : v2 ≠ tight_v := (mem_erase.mp hv2).1
                    have hv2_N1 : v2 ∈ N1 := mem_of_mem_erase hv2
                    have hv2_d1 : d3 v2 = 1 := (mem_filter.mp hv2_N1).2
                    have hv2_P : v2 ∈ P := mem_filter.mpr ⟨mem_univ v2, by omega⟩
                    have hv2_nr4 : need_rem v2 = 4 := by
                      dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hv2_P, if_neg hv2_ne, hv2_d1]
                    have hnot0 : ord (0 : Fin 5) ∉ Sch v2 := fun h => by
                      have h0eq : A (0 : Fin 6) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 5) ∈ Sch v := dif_pos (by omega : (0 : ℕ) < 5)
                      have : 0 < ((A (0 : Fin 6)) ∩ N1).card := card_pos.mpr ⟨v2, mem_inter.mpr ⟨h0eq.symm ▸ mem_filter.mpr ⟨mem_univ v2, h⟩, hv2_N1⟩⟩
                      omega
                    have hnott : ord ⟨t.1, ht⟩ ∉ Sch v2 := fun h => by
                      have : 0 < (A t ∩ N1).card := card_pos.mpr ⟨v2, mem_inter.mpr ⟨hAt_eq.symm ▸ mem_filter.mpr ⟨mem_univ v2, h⟩, hv2_N1⟩⟩
                      omega
                    have hsub3 : Sch v2 ⊆ (Finset.univ.erase (ord (0 : Fin 5))).erase (ord ⟨t.1, ht⟩) := fun c hc =>
                      mem_erase.mpr ⟨fun h => hnott (h ▸ hc), mem_erase.mpr ⟨fun h => hnot0 (h ▸ hc), mem_univ c⟩⟩
                    have hle3 := card_le_card hsub3
                    rw [hSch_c v2, hv2_nr4, card_erase_of_mem (mem_erase.mpr ⟨hne_0t.symm, mem_univ _⟩),
                        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle3; omega
                  -- Can N1.card = 0? No, hC3_n0 says |C3| <= 1, contradicting 2 distinct load-3 colors ord 0 and ord t!
                  have hN1_eq1 : N1.card = 1 := by
                    by_contra hne1
                    have h0 : N1.card = 0 := by omega
                    have hsub2 : ({ord (0 : Fin 5), ord ⟨t.1, ht⟩} : Finset (Fin 5)) ⊆
                        Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3 := by
                      have h0eq : A (0 : Fin 6) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 5) ∈ Sch v := dif_pos (by omega : (0 : ℕ) < 5)
                      refine insert_subset (mem_filter.mpr ⟨mem_univ _, by rw [← hSch_load, ← h0eq, hA0_3]⟩)
                        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by rw [← hSch_load, ← hAt_eq, hAt3]⟩))
                    have := (card_le_card hsub2).trans (hC3_n0 (hN1_act_eq.symm ▸ h0))
                    rw [card_pair hne_0t] at this; omega
                  -- So N1.card = 1! Then |C3| <= 2, so t.1 = 1! And hSch_n1_ne says A 0 ≠ A 1 => exists u in A 1 \ A 0 (pf = 0, score = 3)!
                  have ht1 : t.1 = 1 := by
                    by_contra hne1
                    have ht2 : t.1 = 2 := by omega
                    have hsub3 : (Finset.univ.filter fun s : Fin 5 => s.1 ≤ 2).image ord ⊆
                        Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3 := by
                      intro c hc; obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
                      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                      have hsle : s ≤ ⟨t.1, ht⟩ := Fin.mk_le_mk.mpr (by have := (mem_filter.mp hs).2; omega)
                      have hge := hload_anti s ⟨t.1, ht⟩ hsle
                      have hle := hload0_le3 (ord s)
                      rw [hSch_load, hSch_load] at hge; rw [hAt_eq, hSch_load] at hAt3; omega
                    have h3 : (Finset.univ.filter fun s : Fin 5 => s.1 ≤ 2).card = 3 := by decide
                    have := (card_le_card hsub3).trans (hC3_n1 (hN1_act_eq.symm ▸ hN1_eq1))
                    rw [card_image_of_injective _ ord.injective, h3] at this; omega
                  have h0eq : A (0 : Fin 6) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 5) ∈ Sch v := dif_pos (by omega : (0 : ℕ) < 5)
                  have hA0_ne_At : A (0 : Fin 6) ≠ A t := by
                    rw [h0eq, hAt_eq]
                    exact hSch_n1_ne hN1_eq1 (ord (0 : Fin 5)) (ord ⟨t.1, ht⟩) hne_0t
                      (h0eq ▸ hA0_3) (hAt_eq ▸ hAt3) (h0eq ▸ hA0_no1) (hAt_eq ▸ (by omega))
                  have hdiff_ne : (A t \ A (0 : Fin 6)).Nonempty := by
                    by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
                    exact hA0_ne_At (eq_of_subset_of_card_le hemp (by omega)).symm
                  obtain ⟨u, hu⟩ := hdiff_ne
                  have huA := (mem_sdiff.mp hu).1; have hunot0 := (mem_sdiff.mp hu).2
                  have hpf0 : (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ u ∈ A t').card = 0 := by
                    rw [card_eq_zero]; ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                    rintro ⟨hx1, hxu⟩
                    have hx0 : x = (0 : Fin 6) := Fin.ext (by show x.1 = 0; omega)
                    exact hunot0 (hx0 ▸ hxu)
                  have hvSch : ord ⟨t.1, ht⟩ ∈ Sch u := by rw [hAt_eq] at huA; exact (mem_filter.mp huA).2
                  have hnr_pos : 0 < need_rem u := by rw [← hSch_c u]; exact card_pos.mpr ⟨_, hvSch⟩
                  refine ⟨u, huA, ?_⟩
                  dsimp only [score]; rw [dif_pos ht, hpf0]
                  rcases hd3_act u hnr_pos with hd1 | hd2 <;> omega
            obtain ⟨u, huA, hu3⟩ := hex3
            have hsub : ((A t).filter fun v => score t v ≤ 2) ⊆ (A t).erase u := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA, hAt3])
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · have hAt_eq : A t = P := dif_neg ht
      rw [hAt_eq]
      have hsc_ge4 : ∀ v ∈ P, 4 ≤ score t v := fun v hv => by
        have hle2 := (mem_filter.mp hv).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        dsimp only [score, need_rem, need]; rw [dif_neg ht, if_pos hle2, if_pos hv]
        split_ifs <;> omega
      by_cases hb3_le : b ≤ 3
      · have hemp : (P.filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hv; have := hsc_ge4 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb4 : b = 4
        · subst hb4
          by_cases hP5 : P.card = 5
          · have htP := htight_P (card_pos.mp (by omega))
            have hsc5 : 5 ≤ score t tight_v := by
              have hle2 := (mem_filter.mp htP).2
              have hge1 : 1 ≤ d3 tight_v := by rw [hd3_def tight_v, hL3]; exact H.d3_ge_one tight_v
              dsimp only [score, need_rem, need]; rw [dif_neg ht, if_pos hle2, if_pos htP, if_pos rfl]; omega
            have hsub : (P.filter fun v => score t v ≤ 4) ⊆ P.erase tight_v := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem htP, hP5])
          · exact (card_le_card (filter_subset _ _)).trans (by change P.card ≤ 5 at hP_le5; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by change P.card ≤ 5 at hP_le5; omega)
  subst hL3
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj
    tight_v A (fun v => by rw [hneed_eq v]; dsimp only [need]; rw [hd3_def v]) score hscore_le hscore_cnt

/-- Top-level Case C3 (Pasch) closer for both `|T| = 6` and `|T| = 7`! -/
lemma close_of_c3_pasch (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (H : H1Star L)
    (hT_card : ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).card = 6 ∨
      ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).card = 7)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (P4 : Finset (Finset (Fin 13))) (hP4_sub : P4 ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hP4_card : P4.card = 4)
    (hP4_hit : ∀ p ∈ P4, H.hit p = S3) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T := L3.filter fun b => H.v0 ∉ b
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  obtain ⟨hU_card, hU_d3, hP4_sub_U, hR_inter_U, hR_avail, ⟨p4, hp4, r6, hr6, hdisj6⟩, hN1_le3, hdeg_sum⟩ :=
    pasch_struct L hlin hb3 H T rfl hT_card S3 hS3 P4 hP4_sub hP4_card hP4_hit d3 (fun _ => rfl)
  have hR_card : (T \ P4).card = T.card - 4 := by rw [card_sdiff_of_subset hP4_sub, hP4_card]
  rcases hT_card with h6 | h7
  · change T.card = 6 at h6
    have hR2 : (T \ P4).card = 2 := by omega
    rw [hR2] at hdeg_sum
    exact close_of_c3_r2 L L3 rfl hsize hlin hcov hb3 hMcore H T rfl S3 hS3 P4 hP4_sub hP4_card hR2
      d3 (fun _ => rfl) hU_d3 hP4_sub_U hR_avail p4 hp4 r6 hr6 hdisj6 hN1_le3 hdeg_sum
  · change T.card = 7 at h7
    have hR3 : (T \ P4).card = 3 := by omega
    rw [hR3] at hdeg_sum
    have hP_le6 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card ≤ 6 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2) ⊆
          Finset.univ \ insert H.v0 (S3.biUnion fun c => H.starTri c) := fun v hv =>
        mem_sdiff.mpr ⟨mem_univ v, fun hu => by have := hU_d3 v hu; have := (mem_filter.mp hv).2; omega⟩
      exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU_card])
    by_cases hP5 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card ≤ 5
    · exact close_of_c3_r3_ple5 L L3 rfl hsize hlin hcov hb3 hMcore H T rfl S3 hS3 P4 hP4_sub hP4_card hR3
        d3 (fun _ => rfl) hU_d3 hP4_sub_U hR_avail p4 hp4 r6 hr6 hdisj6 hP5 hN1_le3 hdeg_sum
    · exact close_of_c3_r3_p6 L L3 rfl hsize hlin hcov hb3 hMcore H T rfl S3 hS3 P4 hP4_sub hP4_card hR3
        d3 (fun _ => rfl) hU_card hU_d3 hP4_sub_U hR_inter_U hR_avail p4 hp4 r6 hr6 hdisj6 (by omega) hdeg_sum

end E19H1C3R3

open Finset E19H1Infra in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hb3 hMcore v0 hv0 Star T hT67 ⟨S3_star, hS3_sub, hS3_card, hge4⟩
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let star : Fin 6 → Finset (Fin 13) := fun c => (eqv c).1
  obtain ⟨H, hv0H, hstarH⟩ := build_H1Star_from_star L hlin hb3 v0 hv0 star
    (fun c1 c2 h => eqv.injective (Subtype.ext h))
    (fun c => by
      have hm := (eqv c).2
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2⟩)
  have hT_eq : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by dsimp only [T, L3]; rw [hv0H]
  have hStar_eq : Star = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := by dsimp only [Star, L3]; rw [hv0H]
  obtain ⟨P4, hP4_sub_f, hP4_card⟩ := exists_subset_card_eq hge4
  have hP4_subT : P4 ⊆ T := hP4_sub_f.trans (filter_subset _ _)
  let S3 : Finset (Fin 6) := Finset.univ.filter fun c => H.starTri c ∈ S3_star
  have hS3_img : S3.image H.starTri = S3_star := by
    ext s; simp only [S3, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hs
      have hsStar : s ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := hStar_eq ▸ hS3_sub hs
      obtain ⟨c, rfl⟩ := H.hstar_all s (mem_filter.mp hsStar).1 (mem_filter.mp hsStar).2
      exact ⟨c, hs, rfl⟩
  have hS3_c3 : S3.card = 3 := by
    rw [← card_image_of_injective S3 H.hstar_inj, hS3_img, hS3_card]
  have hP4_hit : ∀ p ∈ P4, H.hit p = S3 := fun p hp => by
    have hpT := hP4_subT hp
    have hv0p : H.v0 ∉ p := hv0H.symm ▸ (mem_filter.mp hpT).2
    have himg : (H.hit p).image H.starTri = S3.image H.starTri := by
      rw [← H.star_hit_eq_image p hv0p, ← hStar_eq, (mem_filter.mp (hP4_sub_f hp)).2, hS3_img]
    ext c
    constructor
    · intro hc
      obtain ⟨c', hc', heq⟩ := mem_image.mp (himg ▸ mem_image_of_mem H.starTri hc)
      exact (H.hstar_inj heq) ▸ hc'
    · intro hc
      obtain ⟨c', hc', heq⟩ := mem_image.mp (himg.symm ▸ mem_image_of_mem H.starTri hc)
      exact (H.hstar_inj heq) ▸ hc'
  exact E19H1C3R3.close_of_c3_pasch L hsize hlin hcov hb3 hMcore H (hT_eq ▸ hT67) S3 hS3_c3 P4 (hT_eq ▸ hP4_subT) hP4_card hP4_hit
