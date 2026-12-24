import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, Outcome A)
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
# H1 Case C1b-small (`¬ C2 ∧ ¬ C3 ∧ |T| = 7 ∧ |P| <= 5`): Outcome A (`k = 7`) Closer
-/

namespace E19H1OutcomeA
open Finset E19BatchAEngine E19H1Infra E19H1Closers1

/-- If `|T| = 7` and `|P| <= 5`, then `N1.card <= 4` (if `N1.card = 5`, `7` triples lie in `7` vertices containing a star pair, impossible!). -/
lemma outcomeA_n1_le4 (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (hP_le5 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card ≤ 5) :
    (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 4 := by
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  have hN1_le5 : N1.card ≤ 5 :=
    (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩)).trans hP_le5
  by_contra hgt4
  change ¬ N1.card ≤ 4 at hgt4
  have hN1_5 : N1.card = 5 := by omega
  have hv0_notN1 : H.v0 ∉ N1 := fun h => by
    have hd1 := (mem_filter.mp h).2; rw [hd3_def H.v0, hL3, H.d3_v0_eq_six] at hd1; omega
  let W := (Finset.univ.erase H.v0) \ N1
  have hN1_sub : N1 ⊆ Finset.univ.erase H.v0 := fun v hv => mem_erase.mpr ⟨fun h => hv0_notN1 (h ▸ hv), mem_univ v⟩
  have hW_card : W.card = 7 := by
    rw [card_sdiff_of_subset hN1_sub, card_erase_of_mem (mem_univ H.v0), card_univ, Fintype.card_fin, hN1_5]
  -- Every t in T is a subset of W!
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hT_sub_W : ∀ t ∈ T, t ⊆ W := by
    intro t ht v hvt
    have hvne : v ≠ H.v0 := fun h => hT_nv0 t ht (h ▸ hvt)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, fun hv1 => ?_⟩
    have hd1 := (mem_filter.mp hv1).2
    have hsub2 : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
      · rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨hT_L3 t ht, hvt⟩
    have hne : H.starTri (H.colOf v) ≠ t := fun h => hT_nv0 t ht (h ▸ H.hstar_v0 _)
    have hge2 := (by rw [card_pair hne] : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub2
    rw [← hd3_def v] at hge2; omega
  -- By pigeonhole (|W| = 7 > 6 = |Fin 6|), two distinct x, y in W share H.colOf x = H.colOf y!
  have hex_pair : ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ H.colOf x = H.colOf y := by
    by_contra hno; push Not at hno
    have hinj : Set.InjOn H.colOf (W : Set (Fin 13)) := fun x hx y hy heq => by
      by_contra hne; exact hno x (mem_coe.mp hx) y (mem_coe.mp hy) hne heq
    have hle := card_le_univ (W.image H.colOf)
    rw [card_image_of_injOn hinj, hW_card, Fintype.card_fin] at hle; omega
  obtain ⟨x, hxW, y, hyW, hxy_ne, hxy_col⟩ := hex_pair
  -- Count ordered pairs (a, b) in W x W with a ≠ b covered by T:
  -- Each t in T has card 3, so covers 6 ordered pairs (a, b) with a ≠ b!
  -- By linearity, distinct t1 ≠ t2 in T cover DISJOINT sets of ordered pairs!
  -- Also NO t in T contains both x and y (since both lie in H.starTri (H.colOf x))!
  -- So 7 * 6 = 42 <= (7 * 6) - 2 = 40, contradiction!
  let OP := (W ×ˢ W).filter fun p => p.1 ≠ p.2
  have hOP_card : OP.card = 42 := by
    have hdiag : ((W ×ˢ W).filter fun p => ¬ p.1 ≠ p.2).card = 7 := by
      have heq : ((W ×ˢ W).filter fun p => ¬ p.1 ≠ p.2) = W.image fun w => (w, w) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hW_card]
    have hsp := card_filter_add_card_filter_not (s := W ×ˢ W) (p := fun p => p.1 ≠ p.2)
    rw [card_product, hW_card] at hsp; change OP.card + _ = _ at hsp; omega
  have hxy_OP : (x, y) ∈ OP := mem_filter.mpr ⟨mem_product.mpr ⟨hxW, hyW⟩, hxy_ne⟩
  let tOP : (Finset (Fin 13)) → Finset (Fin 13 × Fin 13) := fun t => (t ×ˢ t).filter fun p => p.1 ≠ p.2
  have htOP_card : ∀ t ∈ T, (tOP t).card = 6 := fun t ht => by
    have htc : t.card = 3 := by
      have h1 := (mem_filter.mp (hL3 ▸ hT_L3 t ht)).2
      have h2 := hb3 t (mem_filter.mp (hL3 ▸ hT_L3 t ht)).1; omega
    have hdiag : ((t ×ˢ t).filter fun p => ¬ p.1 ≠ p.2).card = 3 := by
      have heq : ((t ×ˢ t).filter fun p => ¬ p.1 ≠ p.2) = t.image fun w => (w, w) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), htc]
    have hsp := card_filter_add_card_filter_not (s := t ×ˢ t) (p := fun p => p.1 ≠ p.2)
    rw [card_product, htc] at hsp; change (tOP t).card + _ = _ at hsp; omega
  have hpw : (T : Set (Finset (Fin 13))).PairwiseDisjoint tOP := by
    intro t1 ht1 t2 ht2 hne
    refine disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
    have ha1 := (mem_product.mp (mem_filter.mp h1).1).1; have hb1 := (mem_product.mp (mem_filter.mp h1).1).2
    have hab := (mem_filter.mp h1).2
    have ha2 := (mem_product.mp (mem_filter.mp h2).1).1; have hb2 := (mem_product.mp (mem_filter.mp h2).1).2
    have hsub : ({a, b} : (Finset (Fin 13))) ⊆ t1 ∩ t2 :=
      insert_subset (mem_inter.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1, hb2⟩))
    have hlin12 := hlin t1 (mem_filter.mp (hL3 ▸ hT_L3 t1 ht1)).1 t2 (mem_filter.mp (hL3 ▸ hT_L3 t2 ht2)).1 hne
    have := (card_le_card hsub).trans hlin12; rw [card_pair hab] at this; omega
  have hbi_sub : T.biUnion tOP ⊆ OP.erase (x, y) := by
    intro ⟨a, b⟩ hab
    obtain ⟨t, ht, hmem⟩ := mem_biUnion.mp hab
    have ha := (mem_product.mp (mem_filter.mp hmem).1).1; have hb := (mem_product.mp (mem_filter.mp hmem).1).2
    have hne := (mem_filter.mp hmem).2
    refine mem_erase.mpr ⟨fun heq => ?_, mem_filter.mpr ⟨mem_product.mpr ⟨hT_sub_W t ht ha, hT_sub_W t ht hb⟩, hne⟩⟩
    have hxt : x ∈ t := (Prod.mk.inj heq).1 ▸ ha
    have hyt : y ∈ t := (Prod.mk.inj heq).2 ▸ hb
    have hxne : x ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hxW).1).1
    have hyne : y ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hyW).1).1
    have hsub : ({x, y} : (Finset (Fin 13))) ⊆ t ∩ H.starTri (H.colOf x) :=
      insert_subset (mem_inter.mpr ⟨hxt, H.hcol_mem x hxne⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyt, hxy_col ▸ H.hcol_mem y hyne⟩))
    have hne_st : t ≠ H.starTri (H.colOf x) := fun h => hT_nv0 t ht (h ▸ H.hstar_v0 _)
    have hlin_st := hlin t (mem_filter.mp (hL3 ▸ hT_L3 t ht)).1 _ (mem_filter.mp (H.hstar_mem _)).1 hne_st
    have := (card_le_card hsub).trans hlin_st; rw [card_pair hxy_ne] at this; omega
  have h42 := card_le_card hbi_sub
  rw [card_biUnion hpw, card_erase_of_mem hxy_OP, hOP_card] at h42
  have hsum42 : ∑ t ∈ T, (tOP t).card = 42 := by
    calc _ = ∑ _t ∈ T, 6 := sum_congr rfl fun t ht => htOP_card t ht
      _ = 42 := by rw [sum_const, smul_eq_mul, hT7]
  omega

/-- Outcome A coloring (`¬ C2 ∧ ¬ C3 ∧ |T| = 7`): there exists `t0 ∈ T` with `|t0 ∩ P| ≤ 1`
(and `= 0` if `n2 ≤ 3`) AND a Hall-6 bijection `↑(T.erase t0) ≃ Fin 6`! -/
lemma outcomeA_coloring (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hnotC2 : ∀ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card ≤ 6)
    (hnotC3 : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => H.hit t = S3).card ≤ 3)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (hN2_le7 : (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 7) :
    let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    ∃ t0 ∈ T,
      ((Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 3 → t0 ∩ P = ∅) ∧
      (t0 ∩ P).card ≤ 1 ∧
      ∃ f : ↑(T.erase t0) ≃ Fin 6, ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1 := by
  intro P
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  let H6 := Finset.univ.filter fun c : Fin 6 => (T.filter fun t => c ∈ H.hit t).card = 6
  have hH6_le3 : H6.card ≤ 3 := by
    have hsum : ∑ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card = 21 := by
      have hswap : ∑ c : Fin 6, (T.filter fun t => c ∈ H.hit t).card = ∑ t ∈ T, (H.hit t).card := by
        simp_rw [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← card_filter]; congr 1; ext c; simp
      rw [hswap]
      calc _ = ∑ _t ∈ T, 3 := sum_congr rfl fun t ht =>
                H.hit_card_eq_three hlin hb3 t (by rw [← hL3, ← hT_def]; exact ht)
        _ = 21 := by rw [sum_const, smul_eq_mul, hT7]
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun c : Fin 6 => (T.filter fun t => c ∈ H.hit t).card)
      (subset_univ H6) (fun _ _ _ => Nat.zero_le _)
    have h6 : ∑ c ∈ H6, (T.filter fun t => c ∈ H.hit t).card = 6 * H6.card := by
      calc _ = ∑ _c ∈ H6, 6 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 6 * H6.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  -- For each c in H6, there is a unique bad triple t_c in T with c not in H.hit t_c.
  let Bad := T.filter fun t => ¬ H6 ⊆ H.hit t
  have hBad_le3 : Bad.card ≤ 3 := by
    have hex_c : ∀ t ∈ Bad, ∃ c ∈ H6, c ∉ H.hit t := fun t ht => by
      have hnot := (mem_filter.mp ht).2
      rw [subset_iff] at hnot; push Not at hnot; exact hnot
    have hle := card_le_card_of_injOn (fun t => if h : t ∈ Bad then (hex_c t h).choose else (0 : Fin 6))
      (fun t ht => by have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hex_c t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        let c := (hex_c t1 h1').choose
        have hcH6 : c ∈ H6 := (hex_c t1 h1').choose_spec.1
        have hnot1 : c ∉ H.hit t1 := (hex_c t1 h1').choose_spec.2
        have hnot2 : c ∉ H.hit t2 := by dsimp only [c]; rw [heq]; exact (hex_c t2 h2').choose_spec.2
        have hmiss1 : (T.filter fun t => c ∉ H.hit t).card = 1 := by
          have hsp := card_filter_add_card_filter_not (s := T) (p := fun t => c ∈ H.hit t)
          have h6 := (mem_filter.mp hcH6).2; omega
        obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hmiss1
        have hm1 : t1 ∈ ({t0} : Finset (Finset (Fin 13))) := ht0_eq ▸ mem_filter.mpr ⟨(mem_filter.mp h1').1, hnot1⟩
        have hm2 : t2 ∈ ({t0} : Finset (Finset (Fin 13))) := ht0_eq ▸ mem_filter.mpr ⟨(mem_filter.mp h2').1, hnot2⟩
        exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm)
    exact hle.trans hH6_le3
  let Valid := T.filter fun t => H6 ⊆ H.hit t
  have hValid_ge4 : 4 ≤ Valid.card := by
    have hsp := card_filter_add_card_filter_not (s := T) (p := fun t => H6 ⊆ H.hit t)
    change Valid.card + Bad.card = T.card at hsp; omega
  -- Sum of (t cap P).card over t in Valid is <= N2.card (each v in P lies in <= 1 triple of T, 0 if d3=1)!
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  have hsum_VP : ∑ t ∈ Valid, (t ∩ P).card ≤ N2.card := by
    have hswap : ∑ t ∈ Valid, (t ∩ P).card = ∑ v ∈ P, (Valid.filter fun t => v ∈ t).card := by
      have heq : ∀ t ∈ Valid, (t ∩ P).card = (P.filter fun v => v ∈ t).card := fun t _ => by
        congr 1; ext v; simp only [mem_inter, mem_filter]; exact and_comm
      rw [sum_congr rfl heq]; simp_rw [card_filter]; rw [sum_comm]
    rw [hswap]
    have hpt : ∀ v ∈ P, (Valid.filter fun t => v ∈ t).card ≤ if d3 v = 2 then 1 else 0 := by
      intro v hv
      have hvle2 := (mem_filter.mp hv).2
      have hvne : v ≠ H.v0 := fun h => by
        have hd6 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
        rw [h] at hvle2; omega
      have hsub : insert (H.starTri (H.colOf v)) (Valid.filter fun t => v ∈ t) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb2
        · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
        · exact mem_filter.mpr ⟨hT_L3 b (mem_filter.mp (mem_filter.mp hb2).1).1, (mem_filter.mp hb2).2⟩
      have hnot : H.starTri (H.colOf v) ∉ Valid.filter fun t => v ∈ t := fun h =>
        hT_nv0 _ (mem_filter.mp (mem_filter.mp h).1).1 (H.hstar_v0 _)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot, ← hd3_def v] at hle
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      split_ifs <;> omega
    calc _ ≤ ∑ v ∈ P, if d3 v = 2 then 1 else 0 := sum_le_sum hpt
      _ = (P.filter fun v => d3 v = 2).card := by rw [card_filter]
      _ ≤ N2.card := card_le_card (filter_subset_filter _ (subset_univ P))
  -- Pick t0 in Valid minimizing (t0 cap P).card!
  have hValid_ne : Valid.Nonempty := card_pos.mp (by omega)
  obtain ⟨t0, ht0_V, ht0_min⟩ := exists_min_image Valid (fun t => (t ∩ P).card) hValid_ne
  have ht0_T : t0 ∈ T := (mem_filter.mp ht0_V).1
  have ht0_H6 : H6 ⊆ H.hit t0 := (mem_filter.mp ht0_V).2
  have hmin_le : Valid.card * (t0 ∩ P).card ≤ N2.card := by
    calc Valid.card * (t0 ∩ P).card = ∑ _t ∈ Valid, (t0 ∩ P).card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ Valid, (t ∩ P).card := sum_le_sum fun t ht => ht0_min t ht
      _ ≤ N2.card := hsum_VP
  have hcard_le1 : (t0 ∩ P).card ≤ 1 := by
    change N2.card ≤ 7 at hN2_le7
    by_contra hgt1; have hge2 : 2 ≤ (t0 ∩ P).card := by omega
    have : 8 ≤ Valid.card * (t0 ∩ P).card := by nlinarith
    omega
  have hcard_0 : N2.card ≤ 3 → t0 ∩ P = ∅ := fun h3 => by
    apply card_eq_zero.mp; by_contra hne0
    have hpos : 1 ≤ (t0 ∩ P).card := by omega
    have : 4 ≤ Valid.card * (t0 ∩ P).card := by nlinarith
    omega
  -- Apply H.hall6_of_not_C2_not_C3 to T.erase t0!
  have hTer6 : (T.erase t0).card = 6 := by rw [card_erase_of_mem ht0_T, hT7]
  have hTer_sub : T.erase t0 ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by
    rw [← hL3, ← hT_def]; exact erase_subset _ _
  have hTer_notC2 : ∀ c : Fin 6, ((T.erase t0).filter fun t => c ∈ H.hit t).card ≤ 5 := by
    intro c
    by_cases hc6 : c ∈ H6
    · have hc_t0 : c ∈ H.hit t0 := ht0_H6 hc6
      have heq : (T.erase t0).filter (fun t => c ∈ H.hit t) = (T.filter fun t => c ∈ H.hit t).erase t0 := by
        ext t; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht0_T, hc_t0⟩), (mem_filter.mp hc6).2]
    · have hlt6 : (T.filter fun t => c ∈ H.hit t).card ≤ 5 := by
        have hle6 := hnotC2 c
        have hne6 : (T.filter fun t => c ∈ H.hit t).card ≠ 6 := fun h => hc6 (mem_filter.mpr ⟨mem_univ c, h⟩)
        omega
      exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hlt6
  have hTer_notC3 : ∀ S3 : Finset (Fin 6), ((T.erase t0).filter fun t => H.hit t = S3).card ≤ 3 := fun S3 => by
    by_cases h3 : S3.card = 3
    · exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hnotC3 S3 h3)
    · have hemp : ((T.erase t0).filter fun t => H.hit t = S3) = ∅ := by
        ext t; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨ht, heq⟩
        have htc := H.hit_card_eq_three hlin hb3 t (hTer_sub ht)
        exact h3 (heq ▸ htc)
      rw [hemp, card_empty]; omega
  have hTer_avail : ∀ c : Fin 6, ∃ t ∈ T.erase t0, c ∈ H.avail t := fun c => by
    have hsp := card_filter_add_card_filter_not (s := T.erase t0) (p := fun t => c ∈ H.hit t)
    have hle5 := hTer_notC2 c
    obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < ((T.erase t0).filter fun t => c ∉ H.hit t).card)
    exact ⟨t, (mem_filter.mp ht).1, mem_sdiff.mpr ⟨mem_univ c, (mem_filter.mp ht).2⟩⟩
  obtain ⟨f, hf⟩ := H.hall6_of_not_C2_not_C3 hlin hb3 (T.erase t0) hTer_sub hTer6 hTer_avail hTer_notC3
  exact ⟨t0, ht0_T, hcard_0, hcard_le1, f, hf⟩

/-- Build the `k = 7` coloring `(c3, S)` from `(t0, f : ↑(T.erase t0) ≃ Fin 6)`. -/
lemma outcomeA_k7_of_bij (L L3 : Finset (Finset (Fin 13)))
    (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (t0 : (Finset (Fin 13))) (ht0 : t0 ∈ T)
    (f : ↑(T.erase t0) ≃ Fin 6) (hf : ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1) :
    ∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A, A.1 ⊆ S (c3 A)) ∧
      (∀ c : Fin 6, S c.castSucc = H.starTri c ∪ (f.symm c).1) ∧
      S (Fin.last 6) = t0 ∧
      (∀ c : Fin 6, H.v0 ∈ S c.castSucc) ∧
      (∀ c : Fin 6, (S c.castSucc).card ≤ 6) ∧
      (S (Fin.last 6)).card = 3 ∧
      (∀ c1 c2 : Fin 6, c1 ≠ c2 →
        ((S c1.castSucc ∩ S c2.castSucc).filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 2) := by
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hstar_card : ∀ c : Fin 6, (H.starTri c).card = 3 := fun c => by
    have h1 := (mem_filter.mp (H.hstar_mem c)).2; have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1; omega
  have hb_card : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1 := (mem_filter.mp (hL3 ▸ hb)).2; have h2 := hb3 b (mem_filter.mp (hL3 ▸ hb)).1; omega
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h0 : H.v0 ∈ A.1 then (H.hstar_all A.1 (hL3 ▸ A.2) h0).choose.castSucc
    else if h1 : A.1 ∈ T.erase t0 then (f ⟨A.1, h1⟩).castSucc
    else Fin.last 6
  let S : Fin 7 → Finset (Fin 13) := Fin.lastCases t0 (fun c : Fin 6 => H.starTri c ∪ (f.symm c).1)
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
      by_cases hB1 : B.1 ∈ T.erase t0
      · rw [dif_pos hB1] at heq
        have hdisj := (H.disjoint_starTri_iff B.1 (hT_nv0 B.1 (mem_of_mem_erase hB1)) (f ⟨B.1, hB1⟩)).mpr (hf ⟨B.1, hB1⟩)
        rw [← Fin.castSucc_inj.mp heq, h1] at hdisj
        exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj.symm)
      · rw [dif_neg hB1] at heq; exact absurd heq (Fin.castSucc_ne_last _)
    · simp only [c3, dif_neg hA0, dif_pos hB0] at heq
      have h2 := (H.hstar_all B.1 (hL3 ▸ B.2) hB0).choose_spec
      by_cases hA1 : A.1 ∈ T.erase t0
      · rw [dif_pos hA1] at heq
        have hdisj := (H.disjoint_starTri_iff A.1 (hT_nv0 A.1 (mem_of_mem_erase hA1)) (f ⟨A.1, hA1⟩)).mpr (hf ⟨A.1, hA1⟩)
        rw [Fin.castSucc_inj.mp heq, h2] at hdisj
        exact hne_int.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj)
      · rw [dif_neg hA1] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
    · simp only [c3, dif_neg hA0, dif_neg hB0] at heq
      have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA0⟩
      have hBT : B.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨B.2, hB0⟩
      by_cases hA1 : A.1 ∈ T.erase t0 <;> by_cases hB1 : B.1 ∈ T.erase t0
      · rw [dif_pos hA1, dif_pos hB1] at heq
        exact hAB_ne (congrArg (fun x : ↑(T.erase t0) => x.1) (f.injective (Fin.castSucc_inj.mp heq)))
      · rw [dif_pos hA1, dif_neg hB1] at heq; exact absurd heq (Fin.castSucc_ne_last _)
      · rw [dif_neg hA1, dif_pos hB1] at heq; exact absurd heq.symm (Fin.castSucc_ne_last _)
      · have hAt0 : A.1 = t0 := by by_contra h; exact hA1 (mem_erase.mpr ⟨h, hAT⟩)
        have hBt0 : B.1 = t0 := by by_contra h; exact hB1 (mem_erase.mpr ⟨h, hBT⟩)
        exact hAB_ne (hAt0.trans hBt0.symm)
  have hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A) := by
    intro A
    by_cases hA0 : H.v0 ∈ A.1
    · simp only [c3, dif_pos hA0, S, Fin.lastCases_castSucc]
      have hAeq : A.1 = H.starTri (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose :=
        (H.hstar_all A.1 (hL3 ▸ A.2) hA0).choose_spec.symm
      conv_lhs => rw [hAeq]
      exact subset_union_left
    · simp only [c3, dif_neg hA0]
      by_cases hA1 : A.1 ∈ T.erase t0
      · simp only [dif_pos hA1, S, Fin.lastCases_castSucc]
        have hsym : (f.symm (f ⟨A.1, hA1⟩)).1 = A.1 := congrArg Subtype.val (f.symm_apply_apply _)
        rw [hsym]; exact subset_union_right
      · simp only [dif_neg hA1, S, Fin.lastCases_last]
        have hAT : A.1 ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA0⟩
        have hAt0 : A.1 = t0 := by by_contra h; exact hA1 (mem_erase.mpr ⟨h, hAT⟩)
        rw [hAt0]
  have hS_inter_P : ∀ c1 c2 : Fin 6, c1 ≠ c2 →
      ((S c1.castSucc ∩ S c2.castSucc).filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 2 := by
    intro c1 c2 hne
    -- Every v in S c1 cap S c2 with d3 v <= 2 cannot be v0 (d3 v0 = 6), cannot be in both starTris (since c1 ≠ c2),
    -- and cannot be in both t_{c1} and t_{c2} (since v is in starTri(colOf v) + t_{c1} + t_{c2} => d3 v >= 3)!
    -- So it lies in (starTri c1 cap t_{c2}) union (t_{c1} cap starTri c2), each of card <= 1 by linearity!
    let t1 := (f.symm c1).1
    let t2 := (f.symm c2).1
    have ht1_ne_t2 : t1 ≠ t2 := fun h => hne (f.symm.injective (Subtype.ext h))
    have ht1_L : t1 ∈ L := (mem_filter.mp (hL3 ▸ hT_L3 t1 (mem_of_mem_erase (f.symm c1).2))).1
    have ht2_L : t2 ∈ L := (mem_filter.mp (hL3 ▸ hT_L3 t2 (mem_of_mem_erase (f.symm c2).2))).1
    have hsub : ((S c1.castSucc ∩ S c2.castSucc).filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2) ⊆
        (H.starTri c1 ∩ t2) ∪ (t1 ∩ H.starTri c2) := by
      intro v hv
      have hv12 := (mem_filter.mp hv).1; have hd2 := (mem_filter.mp hv).2
      have hv1 : v ∈ H.starTri c1 ∪ t1 := by simpa [S, t1] using (mem_inter.mp hv12).1
      have hv2 : v ∈ H.starTri c2 ∪ t2 := by simpa [S, t2] using (mem_inter.mp hv12).2
      have hvne : v ≠ H.v0 := fun h => by
        rw [h, hL3, H.d3_v0_eq_six] at hd2; omega
      rcases mem_union.mp hv1 with h1s | h1t <;> rcases mem_union.mp hv2 with h2s | h2t
      · exfalso; exact hne ((H.hcol_unique v hvne c1 h1s).symm.trans (H.hcol_unique v hvne c2 h2s))
      · exact mem_union_left _ (mem_inter.mpr ⟨h1s, h2t⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h1t, h2s⟩)
      · exfalso
        have hsub3 : ({H.starTri (H.colOf v), t1, t2} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro b hb; rcases mem_insert.mp hb with rfl | hb'
          · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
          · rcases mem_insert.mp hb' with rfl | hb''
            · exact mem_filter.mpr ⟨hT_L3 t1 (mem_of_mem_erase (f.symm c1).2), h1t⟩
            · rw [mem_singleton.mp hb'']; exact mem_filter.mpr ⟨hT_L3 t2 (mem_of_mem_erase (f.symm c2).2), h2t⟩
        have hne1 : H.starTri (H.colOf v) ≠ t1 := fun h => hT_nv0 t1 (mem_of_mem_erase (f.symm c1).2) (h ▸ H.hstar_v0 _)
        have hne2 : H.starTri (H.colOf v) ≠ t2 := fun h => hT_nv0 t2 (mem_of_mem_erase (f.symm c2).2) (h ▸ H.hstar_v0 _)
        have h3 : ({H.starTri (H.colOf v), t1, t2} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair ht1_ne_t2]
        have := h3 ▸ card_le_card hsub3; omega
    have h1 : (H.starTri c1 ∩ t2).card ≤ 1 := hlin _ (mem_filter.mp (H.hstar_mem c1)).1 t2 ht2_L
      (fun h => hT_nv0 t2 (mem_of_mem_erase (f.symm c2).2) (h ▸ H.hstar_v0 c1))
    have h2 : (t1 ∩ H.starTri c2).card ≤ 1 := hlin t1 ht1_L _ (mem_filter.mp (H.hstar_mem c2)).1
      (fun h => hT_nv0 t1 (mem_of_mem_erase (f.symm c1).2) (h.symm ▸ H.hstar_v0 c2))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  exact ⟨c3, S, hc3_prop, hS_cov,
    fun c => by dsimp only [S]; exact Fin.lastCases_castSucc c,
    by dsimp only [S]; exact Fin.lastCases_last,
    fun c => by dsimp only [S]; rw [Fin.lastCases_castSucc]; exact mem_union_left _ (H.hstar_v0 c),
    fun c => by dsimp only [S]; rw [Fin.lastCases_castSucc]; exact (card_union_le _ _).trans (by rw [hstar_card c, hb_card _ (hT_L3 _ (mem_of_mem_erase (f.symm c).2))]),
    by dsimp only [S]; rw [Fin.lastCases_last]; exact hb_card t0 (hT_L3 t0 ht0),
    hS_inter_P⟩

/-- Helper: on 3 colors, a global balanced schedule for 3 vertices each needing 2 colors and
having `<= 1` forbidden color (with at most 2 vertices sharing any forbidden color) gives every
color load `>= 1` and `<= 3`, so antitone loads satisfy `L(0) <= 3`, `L(1) = 2`, `L(2) <= 2`! -/
private lemma bal3_of_three_need2
    (V3 : Finset (Fin 13)) (hV3_card : V3.card = 3)
    (forbid3 : Fin 13 → Finset (Fin 3))
    (hf_le1 : ∀ v ∈ V3, (forbid3 v).card ≤ 1)
    (hf_col_le2 : ∀ j : Fin 3, (V3.filter fun v => j ∈ forbid3 v).card ≤ 2) :
    ∃ (S3 : Fin 13 → Finset (Fin 3)) (ord3 : Fin 3 ≃ Fin 3),
      (∀ v, (S3 v).card = if v ∈ V3 then 2 else 0) ∧
      (∀ v, Disjoint (S3 v) (forbid3 v)) ∧
      (Finset.univ.filter fun v : Fin 13 => ord3 (0 : Fin 3) ∈ S3 v).card ≤ 3 ∧
      (Finset.univ.filter fun v : Fin 13 => ord3 (1 : Fin 3) ∈ S3 v).card = 2 ∧
      (Finset.univ.filter fun v : Fin 13 => ord3 (2 : Fin 3) ∈ S3 v).card ≤ 2 := by
  let need3 : Fin 13 → ℕ := fun v => if v ∈ V3 then 2 else 0
  have hfeas : ∀ v : Fin 13, need3 v + (forbid3 v).card ≤ 3 := fun v => by
    dsimp only [need3]
    by_cases hv : v ∈ V3
    · rw [if_pos hv]; have := hf_le1 v hv; omega
    · rw [if_neg hv]; have : (forbid3 v).card ≤ 3 := (card_le_univ _).trans (by rw [Fintype.card_fin]); omega
  obtain ⟨S3, ord3, hS3_c, hS3_d, hord3, hcut3⟩ := exists_global_balanced_schedule forbid3 need3 hfeas
  have hload_le3 : ∀ j : Fin 3, (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card ≤ 3 := fun j => by
    have hsub : (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v) ⊆ V3 := fun v hv => by
      by_contra hnot
      have h0 : (S3 v).card = 0 := by rw [hS3_c v]; dsimp only [need3]; rw [if_neg hnot]
      have hpos : 0 < (S3 v).card := card_pos.mpr ⟨j, (mem_filter.mp hv).2⟩
      omega
    exact (card_le_card hsub).trans (by omega)
  have hsum6 : ∑ j : Fin 3, (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card = 6 := by
    rw [sum_load_eq_sum_need S3 need3 hS3_c]
    have h1 : ∑ v : Fin 13, (if v ∈ V3 then 2 else 0) = 2 * V3.card := by
      rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
    change ∑ v : Fin 13, (if v ∈ V3 then 2 else 0) = 6; omega
  have hload_ge1 : ∀ j : Fin 3, 1 ≤ (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card := by
    intro j_lo; by_contra h0; have hj0 : (Finset.univ.filter fun v : Fin 13 => j_lo ∈ S3 v).card = 0 := by omega
    have hsum_er : ∑ j ∈ Finset.univ.erase j_lo, (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card = 6 := by
      rw [← add_sum_erase _ _ (mem_univ j_lo)] at hsum6; omega
    have hex_hi : ∃ j_hi : Fin 3, 3 ≤ (Finset.univ.filter fun v : Fin 13 => j_hi ∈ S3 v).card := by
      by_contra hno; push Not at hno
      have hle4 : ∑ j ∈ Finset.univ.erase j_lo, (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card ≤ 4 := by
        calc _ ≤ ∑ _j ∈ Finset.univ.erase j_lo, 2 := sum_le_sum fun j _ => by have := hno j; omega
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨j_hi, hjhi3⟩ := hex_hi
    obtain ⟨R, hjhiR, hjlonotR, _, hRcut⟩ := hcut3 j_hi j_lo (by omega)
    have hsub : (Finset.univ.filter fun v : Fin 13 => j_hi ∈ S3 v) ⊆ V3.filter fun v => j_lo ∈ forbid3 v := by
      intro v hv
      have hvhi := (mem_filter.mp hv).2
      have hvV3 : v ∈ V3 := by
        by_contra hnot
        have h0' : (S3 v).card = 0 := by rw [hS3_c v]; dsimp only [need3]; rw [if_neg hnot]
        exact absurd (card_pos.mpr ⟨j_hi, hvhi⟩) (by omega)
      have hvnotlo : j_lo ∉ S3 v := fun h => by
        have : 0 < (Finset.univ.filter fun u : Fin 13 => j_lo ∈ S3 u).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
        omega
      exact mem_filter.mpr ⟨hvV3, (hRcut j_hi hjhiR v hvhi j_lo hjlonotR).resolve_left hvnotlo⟩
    have := (card_le_card hsub).trans (hf_col_le2 j_lo); omega
  have hsum_ord : (Finset.univ.filter fun v : Fin 13 => ord3 (0 : Fin 3) ∈ S3 v).card +
      (Finset.univ.filter fun v : Fin 13 => ord3 (1 : Fin 3) ∈ S3 v).card +
      (Finset.univ.filter fun v : Fin 13 => ord3 (2 : Fin 3) ∈ S3 v).card = 6 := by
    have h1 := Equiv.sum_comp ord3 (fun j : Fin 3 => (Finset.univ.filter fun v : Fin 13 => j ∈ S3 v).card)
    rw [Fin.sum_univ_three] at h1; omega
  have h01 := hord3 (0 : Fin 3) (1 : Fin 3) (by decide)
  have h12 := hord3 (1 : Fin 3) (2 : Fin 3) (by decide)
  have h0_le3 := hload_le3 (ord3 (0 : Fin 3))
  have h2_ge1 := hload_ge1 (ord3 (2 : Fin 3))
  exact ⟨S3, ord3, hS3_c, hS3_d, h0_le3, by omega, by omega⟩

/-- Outcome A subcase `(n1 = 4, n2 = 1)`: explicit `C_u / C_rest` 7-step schedule! -/
lemma outcomeA_close_4_1 (L L3 : Finset (Finset (Fin 13)))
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
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (t0 : (Finset (Fin 13))) (_ht0 : t0 ∈ T)
    (f : ↑(T.erase t0) ≃ Fin 6) (_hf : ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A))
    (hS_eq : ∀ c : Fin 6, S c.castSucc = H.starTri c ∪ (f.symm c).1)
    (hS_t0 : S (Fin.last 6) = t0)
    (hS_v0 : ∀ c : Fin 6, H.v0 ∈ S c.castSucc)
    (hS_card : ∀ c : Fin 6, (S c.castSucc).card ≤ 6)
    (hS_t0_card : (S (Fin.last 6)).card = 3)
    (hN1_4 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 4)
    (hN2_1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card = 1)
    (ht0_empty : t0 ∩ (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2) = ∅) :
    False := by
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hP_un : P = N1 ∪ N2 := by
    ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]
    have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
    omega
  change N2.card = 1 at hN2_1
  obtain ⟨u5, hu5_eq⟩ := card_eq_one.mp hN2_1
  have hu5_N2 : u5 ∈ N2 := hu5_eq ▸ mem_singleton_self u5
  have hu5_d2 : d3 u5 = 2 := (mem_filter.mp hu5_N2).2
  have hu5_P : u5 ∈ P := mem_filter.mpr ⟨mem_univ u5, by omega⟩
  have hu5_ne_v0 : u5 ≠ H.v0 := fun h => by
    have hd6 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
    rw [h] at hu5_d2; omega
  have hN1_ne_v0 : ∀ v ∈ N1, v ≠ H.v0 := fun v hv h => by
    have hd1 := (mem_filter.mp hv).2
    have hd6 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
    rw [h] at hd1; omega
  -- For v in N1, v is in NO triple of T, so v ∈ S c.castSucc ↔ c = H.colOf v!
  have hN1_notT : ∀ v ∈ N1, ∀ t ∈ T, v ∉ t := by
    intro v hv t ht hvt
    have hvne := hN1_ne_v0 v hv
    have hsub : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
      · rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨hT_L3 t ht, hvt⟩
    have hne : H.starTri (H.colOf v) ≠ t := fun h => hT_nv0 t ht (h ▸ H.hstar_v0 _)
    have hge2 := (by rw [card_pair hne] : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub
    rw [← hd3_def v] at hge2; have := (mem_filter.mp hv).2; omega
  have hN1_S_iff : ∀ v ∈ N1, ∀ c : Fin 6, v ∈ S c.castSucc ↔ c = H.colOf v := by
    intro v hv c
    rw [hS_eq c, mem_union]
    constructor
    · rintro (hs | ht)
      · exact (H.hcol_unique v (hN1_ne_v0 v hv) c hs).symm
      · exact absurd ht (hN1_notT v hv _ (mem_of_mem_erase (f.symm c).2))
    · rintro rfl; exact Or.inl (H.hcol_mem v (hN1_ne_v0 v hv))
  -- forbid_u5 has card <= 2 and contains H.colOf u5!
  let forbid_u5 : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => u5 ∈ S c.castSucc
  have hfu5_col : H.colOf u5 ∈ forbid_u5 := mem_filter.mpr ⟨mem_univ _, by rw [hS_eq]; exact mem_union_left _ (H.hcol_mem u5 hu5_ne_v0)⟩
  have hfu5_le2 : forbid_u5.card ≤ 2 := by
    have hsub : (forbid_u5.erase (H.colOf u5)).image (fun c => (f.symm c).1) ⊆
        (L3.filter fun b => u5 ∈ b).erase (H.starTri (H.colOf u5)) := by
      intro b hb; obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
      have hcne : c ≠ H.colOf u5 := (mem_erase.mp hc).1
      have hcu5 : u5 ∈ S c.castSucc := (mem_filter.mp (mem_of_mem_erase hc)).2
      rw [hS_eq c, mem_union] at hcu5
      have hmemt : u5 ∈ (f.symm c).1 := hcu5.resolve_left fun hs => hcne (H.hcol_unique u5 hu5_ne_v0 c hs).symm
      refine mem_erase.mpr ⟨fun h => hT_nv0 _ (mem_of_mem_erase (f.symm c).2) (h ▸ H.hstar_v0 _),
        mem_filter.mpr ⟨hT_L3 _ (mem_of_mem_erase (f.symm c).2), hmemt⟩⟩
    have hinj : Function.Injective (fun c : Fin 6 => (f.symm c).1) := fun a b h => f.symm.injective (Subtype.ext h)
    have hle := card_le_card hsub
    have hst_mem : H.starTri (H.colOf u5) ∈ L3.filter fun b => u5 ∈ b :=
      mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem u5 hu5_ne_v0⟩
    rw [card_image_of_injective _ hinj, card_erase_of_mem hfu5_col,
        card_erase_of_mem hst_mem, ← hd3_def u5, hu5_d2] at hle
    omega
  -- For any c : Fin 6, |N1.filter (colOf v = c)| <= 2, and <= 1 if c = colOf u5!
  have hN1_col_le2 : ∀ c : Fin 6, (N1.filter fun v => H.colOf v = c).card ≤ 2 := fun c => by
    have hsub : (N1.filter fun v => H.colOf v = c) ⊆ (H.starTri c).erase H.v0 := fun v hv =>
      mem_erase.mpr ⟨hN1_ne_v0 v (mem_filter.mp hv).1, (mem_filter.mp hv).2 ▸ H.hcol_mem v (hN1_ne_v0 v (mem_filter.mp hv).1)⟩
    have h1 := (mem_filter.mp (H.hstar_mem c)).2; have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (H.hstar_v0 c)]; omega)
  have hN1_colu5_le1 : (N1.filter fun v => H.colOf v = H.colOf u5).card ≤ 1 := by
    have hsub : (N1.filter fun v => H.colOf v = H.colOf u5) ⊆ ((H.starTri (H.colOf u5)).erase H.v0).erase u5 := fun v hv => by
      have hvN1 := (mem_filter.mp hv).1; have hvc := (mem_filter.mp hv).2
      have hv_ne_u5 : v ≠ u5 := fun h => by have := (mem_filter.mp hvN1).2; rw [h, hu5_d2] at this; omega
      exact mem_erase.mpr ⟨hv_ne_u5, mem_erase.mpr ⟨hN1_ne_v0 v hvN1, hvc ▸ H.hcol_mem v (hN1_ne_v0 v hvN1)⟩⟩
    have h1 := (mem_filter.mp (H.hstar_mem (H.colOf u5))).2; have h2 := hb3 _ (mem_filter.mp (H.hstar_mem (H.colOf u5))).1
    have hu5_er : u5 ∈ (H.starTri (H.colOf u5)).erase H.v0 := mem_erase.mpr ⟨hu5_ne_v0, H.hcol_mem u5 hu5_ne_v0⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu5_er, card_erase_of_mem (H.hstar_v0 _)]; omega)
  -- Pick s in N1 with H.colOf s not in forbid_u5!
  have hex_s : ∃ s ∈ N1, H.colOf s ∉ forbid_u5 := by
    by_contra hno; push Not at hno
    have hsub : N1 ⊆ forbid_u5.biUnion (fun c => N1.filter fun v => H.colOf v = c) := fun v hv =>
      mem_biUnion.mpr ⟨H.colOf v, hno v hv, mem_filter.mpr ⟨hv, rfl⟩⟩
    have hle := (card_le_card hsub).trans card_biUnion_le
    rw [← add_sum_erase forbid_u5 _ hfu5_col] at hle
    have hrest : ∑ c ∈ forbid_u5.erase (H.colOf u5), (N1.filter fun v => H.colOf v = c).card ≤ 2 := by
      calc _ ≤ ∑ _c ∈ forbid_u5.erase (H.colOf u5), 2 := sum_le_sum fun c _ => hN1_col_le2 c
        _ = 2 * (forbid_u5.erase (H.colOf u5)).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 := by rw [card_erase_of_mem hfu5_col]; omega
    have h4 : N1.card = 4 := hN1_4
    omega
  obtain ⟨s, hs_N1, hs_notfu5⟩ := hex_s
  have hs_d1 : d3 s = 1 := (mem_filter.mp hs_N1).2
  have hs_ne_u5 : s ≠ u5 := fun h => by rw [h, hu5_d2] at hs_d1; omega
  -- Pick C_u subset (univ \ forbid_u5) of card 3 containing H.colOf s!
  have hrem_ge2 : 2 ≤ ((Finset.univ \ forbid_u5).erase (H.colOf s)).card := by
    have hmem : H.colOf s ∈ Finset.univ \ forbid_u5 := mem_sdiff.mpr ⟨mem_univ _, hs_notfu5⟩
    rw [card_erase_of_mem hmem, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨Cu2, hCu2_sub, hCu2_card⟩ := exists_subset_card_eq hrem_ge2
  let C_u : Finset (Fin 6) := insert (H.colOf s) Cu2
  have hCu_notmem : H.colOf s ∉ Cu2 := fun h => (mem_erase.mp (hCu2_sub h)).1 rfl
  have hCu_card : C_u.card = 3 := by rw [card_insert_of_notMem hCu_notmem, hCu2_card]
  have hCu_disj : Disjoint C_u forbid_u5 := disjoint_left.mpr fun c hc hcf => by
    rcases mem_insert.mp hc with rfl | hc2
    · exact hs_notfu5 hcf
    · exact (mem_sdiff.mp (mem_of_mem_erase (hCu2_sub hc2))).2 hcf
  let C_rest : Finset (Fin 6) := Finset.univ \ C_u
  have hCr_card : C_rest.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hCu_card]
  have hs_notCr : H.colOf s ∉ C_rest := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  obtain ⟨eu⟩ : Nonempty (Fin 3 ≃ ↑C_u) := ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hCu_card)).symm⟩
  obtain ⟨er⟩ : Nonempty (Fin 3 ≃ ↑C_rest) := ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hCr_card)).symm⟩
  -- Run bal3_of_three_need2 on V3 = N1.erase s for BOTH C_u and C_rest!
  let V3 := N1.erase s
  have hV3_card : V3.card = 3 := by rw [card_erase_of_mem hs_N1, hN1_4]
  let fu : Fin 13 → Finset (Fin 3) := fun v => Finset.univ.filter fun j : Fin 3 => (eu j).1 = H.colOf v
  let fr : Fin 13 → Finset (Fin 3) := fun v => Finset.univ.filter fun j : Fin 3 => (er j).1 = H.colOf v
  have hfu_le1 : ∀ v ∈ V3, (fu v).card ≤ 1 := fun v _ => by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact eu.injective (Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hfr_le1 : ∀ v ∈ V3, (fr v).card ≤ 1 := fun v _ => by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact er.injective (Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hfu_col2 : ∀ j : Fin 3, (V3.filter fun v => j ∈ fu v).card ≤ 2 := fun j => by
    have hsub : (V3.filter fun v => j ∈ fu v) ⊆ N1.filter fun v => H.colOf v = (eu j).1 := fun v hv =>
      mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hv).1, (mem_filter.mp (mem_filter.mp hv).2).2.symm⟩
    exact (card_le_card hsub).trans (hN1_col_le2 (eu j).1)
  have hfr_col2 : ∀ j : Fin 3, (V3.filter fun v => j ∈ fr v).card ≤ 2 := fun j => by
    have hsub : (V3.filter fun v => j ∈ fr v) ⊆ N1.filter fun v => H.colOf v = (er j).1 := fun v hv =>
      mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hv).1, (mem_filter.mp (mem_filter.mp hv).2).2.symm⟩
    exact (card_le_card hsub).trans (hN1_col_le2 (er j).1)
  obtain ⟨Su, ordu, hSu_c, hSu_d, hLu0, hLu1, hLu2⟩ := bal3_of_three_need2 V3 hV3_card fu hfu_le1 hfu_col2
  obtain ⟨Sr, ordr, hSr_c, hSr_d, hLr0, hLr1, hLr2⟩ := bal3_of_three_need2 V3 hV3_card fr hfr_le1 hfr_col2
  -- Assemble 7-step schedule (cols, A)
  let cols : Fin 7 → Fin 7 := fun t =>
    if h3 : t.1 < 3 then (eu (ordu ⟨t.1, h3⟩)).1.castSucc
    else if h6 : t.1 < 6 then (er (ordr ⟨t.1 - 3, by omega⟩)).1.castSucc
    else Fin.last 6
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases ha3 : a.1 < 3 <;> by_cases hb3' : b.1 < 3
    · simp only [cols, dif_pos ha3, dif_pos hb3'] at hab
      have := ordu.injective (eu.injective (Subtype.ext (Fin.castSucc_inj.mp hab)))
      exact Fin.ext (by have := congrArg Fin.val this; exact this)
    · simp only [cols, dif_pos ha3, dif_neg hb3'] at hab
      by_cases hb6 : b.1 < 6
      · rw [dif_pos hb6] at hab
        have hce := Fin.castSucc_inj.mp hab
        exact absurd (hce ▸ (eu (ordu ⟨a.1, ha3⟩)).2) (mem_sdiff.mp (er (ordr ⟨b.1 - 3, by omega⟩)).2).2
      · rw [dif_neg hb6] at hab; exact absurd hab (Fin.castSucc_ne_last _)
    · simp only [cols, dif_neg ha3, dif_pos hb3'] at hab
      by_cases ha6 : a.1 < 6
      · rw [dif_pos ha6] at hab
        have hce := Fin.castSucc_inj.mp hab
        exact absurd (hce.symm ▸ (eu (ordu ⟨b.1, hb3'⟩)).2) (mem_sdiff.mp (er (ordr ⟨a.1 - 3, by omega⟩)).2).2
      · rw [dif_neg ha6] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
    · simp only [cols, dif_neg ha3, dif_neg hb3'] at hab
      by_cases ha6 : a.1 < 6 <;> by_cases hb6 : b.1 < 6
      · rw [dif_pos ha6, dif_pos hb6] at hab
        have := ordr.injective (er.injective (Subtype.ext (Fin.castSucc_inj.mp hab)))
        have hv := congrArg Fin.val this; dsimp only at hv; exact Fin.ext (by omega)
      · rw [dif_pos ha6, dif_neg hb6] at hab; exact absurd hab (Fin.castSucc_ne_last _)
      · rw [dif_neg ha6, dif_pos hb6] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
      · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if h3 : t.1 < 3 then insert u5 (Finset.univ.filter fun v : Fin 13 => ordu ⟨t.1, h3⟩ ∈ Su v)
    else if h6 : t.1 < 6 then insert s (Finset.univ.filter fun v : Fin 13 => ordr ⟨t.1 - 3, by omega⟩ ∈ Sr v)
    else N1
  have hu5_notSu : ∀ j : Fin 3, j ∉ Su u5 := fun j h => by
    have hnotV3 : u5 ∉ V3 := fun hv => hs_ne_u5 (by have := (mem_filter.mp (mem_of_mem_erase hv)).2; omega)
    have h0 : (Su u5).card = 0 := by rw [hSu_c u5, if_neg hnotV3]
    exact absurd (card_pos.mpr ⟨j, h⟩) (by omega)
  have hs_notSr : ∀ j : Fin 3, j ∉ Sr s := fun j h => by
    have h0 : (Sr s).card = 0 := by rw [hSr_c s, if_neg (notMem_erase s N1)]
    exact absurd (card_pos.mpr ⟨j, h⟩) (by omega)
  have hSu_sub_V3 : ∀ j : Fin 3, (Finset.univ.filter fun v : Fin 13 => j ∈ Su v) ⊆ V3 := fun j v hv => by
    by_contra hnot
    have h0 : (Su v).card = 0 := by rw [hSu_c v, if_neg hnot]
    exact absurd (card_pos.mpr ⟨j, (mem_filter.mp hv).2⟩) (by omega)
  have hSr_sub_V3 : ∀ j : Fin 3, (Finset.univ.filter fun v : Fin 13 => j ∈ Sr v) ⊆ V3 := fun j v hv => by
    by_contra hnot
    have h0 : (Sr v).card = 0 := by rw [hSr_c v, if_neg hnot]
    exact absurd (card_pos.mpr ⟨j, (mem_filter.mp hv).2⟩) (by omega)
  -- Count occurrences in t < 3 and 3 <= t < 6 for every v!
  have hcnt_u : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ v ∈ A t).card =
      if v = u5 then 3 else (Su v).card := by
    intro v
    by_cases hvu : v = u5
    · rw [hvu]
      have heq : (Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ u5 ∈ A t) = Finset.univ.filter fun t : Fin 7 => t.1 < 3 := by
        ext t; simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.left, fun h3 => ⟨h3, by dsimp only [A]; rw [dif_pos h3]; exact mem_insert_self _ _⟩⟩
      rw [if_pos rfl, heq]; decide
    · rw [if_neg hvu]
      refine card_bij (fun (t : Fin 7) ht => ordu ⟨t.1, (mem_filter.mp ht).2.1⟩)
        (fun t ht => by
          have h3 := (mem_filter.mp ht).2.1; have hvA := (mem_filter.mp ht).2.2
          dsimp only [A] at hvA; rw [dif_pos h3] at hvA
          exact (mem_filter.mp ((mem_insert.mp hvA).resolve_left hvu)).2)
        (fun t1 h1 t2 h2 heq => Fin.ext (congrArg (fun x : Fin 3 => x.1) (ordu.injective heq)))
        (fun j hj => ⟨⟨(ordu.symm j).1, by have := (ordu.symm j).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, (ordu.symm j).2, by
            dsimp only [A]; rw [dif_pos (ordu.symm j).2]
            exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by simpa using hj⟩)⟩,
          by simp⟩)
  have hcnt_r : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ v ∈ A t).card =
      if v = s then 3 else (Sr v).card := by
    intro v
    by_cases hvs : v = s
    · rw [hvs]
      have heq : (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ s ∈ A t) =
          Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 := by
        ext t; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by
          dsimp only [A]; rw [dif_neg (by omega), dif_pos h2]; exact mem_insert_self _ _⟩⟩
      rw [if_pos rfl, heq]; decide
    · rw [if_neg hvs]
      refine card_bij (fun (t : Fin 7) ht => ordr ⟨t.1 - 3, by have := (mem_filter.mp ht).2.2.1; omega⟩)
        (fun t ht => by
          have h1 := (mem_filter.mp ht).2.1; have h2 := (mem_filter.mp ht).2.2.1; have hvA := (mem_filter.mp ht).2.2.2
          dsimp only [A] at hvA; rw [dif_neg (by omega), dif_pos h2] at hvA
          exact (mem_filter.mp ((mem_insert.mp hvA).resolve_left hvs)).2)
        (fun t1 h1 t2 h2 heq => by
          have ha := (mem_filter.mp h1).2.1; have hb := (mem_filter.mp h2).2.1
          have hv := congrArg (fun x : Fin 3 => x.1) (ordr.injective heq); dsimp only at hv; exact Fin.ext (by omega))
        (fun j hj => ⟨⟨(ordr.symm j).1 + 3, by have := (ordr.symm j).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; have := (ordr.symm j).2; omega, by
            dsimp only [A]; rw [dif_neg (by omega), dif_pos (by have := (ordr.symm j).2; omega)]
            exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by
              have : (⟨(ordr.symm j).1 + 3 - 3, by have := (ordr.symm j).2; omega⟩ : Fin 3) = ordr.symm j :=
                Fin.ext (by dsimp only; omega)
              rw [this, Equiv.apply_symm_apply]; exact hj⟩)⟩,
          by
            have : (⟨(ordr.symm j).1 + 3 - 3, by have := (ordr.symm j).2; omega⟩ : Fin 3) = ordr.symm j :=
              Fin.ext (by dsimp only; omega)
            rw [this, Equiv.apply_symm_apply]⟩)
  have hneed_eq : ∀ v : Fin 13,
      let d3v := (L3.filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = s then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card = needv := by
    intro v; dsimp only; rw [← hd3_def v]
    have hpart : (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card =
        (Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ v ∈ A t).card +
        (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ v ∈ A t).card +
        (if v ∈ N1 then 1 else 0) := by
      have h1 : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) =
          ((Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ v ∈ A t) ∪
           (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ v ∈ A t)) ∪
          (if v ∈ N1 then {(6 : Fin 7)} else ∅) := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_union]
        by_cases h3 : t.1 < 3
        · constructor
          · intro hv; exact Or.inl (Or.inl ⟨h3, hv⟩)
          · rintro ((⟨_, hv⟩ | ⟨h3', _, _⟩) | h6)
            · exact hv
            · omega
            · split_ifs at h6; rw [mem_singleton] at h6; have : t.1 = 6 := congrArg Fin.val h6; omega; exact absurd h6 (notMem_empty _)
        · by_cases h6 : t.1 < 6
          · constructor
            · intro hv; exact Or.inl (Or.inr ⟨by omega, h6, hv⟩)
            · rintro ((⟨h3', _⟩ | ⟨_, _, hv⟩) | h6')
              · omega
              · exact hv
              · split_ifs at h6'; rw [mem_singleton] at h6'; have : t.1 = 6 := congrArg Fin.val h6'; omega; exact absurd h6' (notMem_empty _)
          · have ht6 : t = (6 : Fin 7) := Fin.ext (by show t.1 = 6; have := t.2; omega)
            rw [ht6]; dsimp only [A]; rw [dif_neg (by decide : ¬ (6 : Fin 7).1 < 3), dif_neg (by decide : ¬ (6 : Fin 7).1 < 6)]
            constructor
            · intro hv; exact Or.inr (by rw [if_pos hv]; exact mem_singleton_self _)
            · rintro ((⟨h3', _⟩ | ⟨_, h6', _⟩) | h6')
              · exact absurd h3' (by decide)
              · exact absurd h6' (by decide)
              · split_ifs at h6' with hv; exact hv; exact absurd h6' (notMem_empty _)
      have hd12 : Disjoint (Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ v ∈ A t)
          (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ v ∈ A t) :=
        disjoint_left.mpr fun t h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      have hd123 : Disjoint ((Finset.univ.filter fun t : Fin 7 => t.1 < 3 ∧ v ∈ A t) ∪
          (Finset.univ.filter fun t : Fin 7 => 3 ≤ t.1 ∧ t.1 < 6 ∧ v ∈ A t))
          (if v ∈ N1 then {(6 : Fin 7)} else ∅) := by
        refine disjoint_left.mpr fun t h1 h2 => ?_
        split_ifs at h2 with hv
        · rw [mem_singleton] at h2; subst h2
          rcases mem_union.mp h1 with ha | hb
          · exact absurd (mem_filter.mp ha).2.1 (by decide)
          · exact absurd (mem_filter.mp hb).2.2.1 (by decide)
        · exact notMem_empty _ h2
      rw [h1, card_union_of_disjoint hd123, card_union_of_disjoint hd12]
      split_ifs <;> simp
    rw [hpart, hcnt_u v, hcnt_r v, hSu_c v, hSr_c v]
    by_cases hvP : v ∈ P
    · have hle2 := (mem_filter.mp hvP).2
      rw [if_pos hle2]
      rw [hP_un, mem_union] at hvP
      rcases hvP with hv1 | hv2
      · have hd1 := (mem_filter.mp hv1).2
        have hv_ne_u5 : v ≠ u5 := fun h => by rw [h, hu5_d2] at hd1; omega
        rw [if_pos hv1, if_neg hv_ne_u5]
        by_cases hvs : v = s
        · rw [if_pos hvs, if_pos hvs, if_neg (hvs ▸ notMem_erase s N1), hd1]
        · rw [if_neg hvs, if_neg hvs, if_pos (mem_erase.mpr ⟨hvs, hv1⟩), hd1]
      · have hveq : v = u5 := mem_singleton.mp (hu5_eq ▸ hv2)
        rw [hveq]
        have hu5_notN1 : u5 ∉ N1 := fun h => by have := (mem_filter.mp h).2; omega
        have hu5_notV3 : u5 ∉ V3 := fun h => hu5_notN1 (mem_of_mem_erase h)
        rw [if_pos rfl, if_neg hs_ne_u5.symm, if_neg hs_ne_u5.symm, if_neg hu5_notN1, if_neg hu5_notV3, hu5_d2]
    · have hgt2 : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ v, h⟩)
      have hv_notN1 : v ∉ N1 := fun h => hvP (hP_un ▸ mem_union_left _ h)
      have hv_notV3 : v ∉ V3 := fun h => hv_notN1 (mem_of_mem_erase h)
      have hv_ne_u5 : v ≠ u5 := fun h => hvP (h ▸ hu5_P)
      have hv_ne_s : v ≠ s := fun h => hv_notN1 (h ▸ hs_N1)
      rw [if_neg hgt2, if_neg hv_ne_u5, if_neg hv_ne_s, if_neg hv_notN1, if_neg hv_notV3]
  -- Score function and verification
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    (if t.1 < 6 then (if d3 v = 1 then 5 else 3) else 7) -
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card
  have hscore_le : ∀ t : Fin 7, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hv
    by_cases h6 : t.1 < 6
    · have hvP : v ∈ P := by
        dsimp only [A] at hv
        by_cases h3 : t.1 < 3
        · rw [dif_pos h3] at hv; rcases mem_insert.mp hv with rfl | hv'
          · exact hu5_P
          · exact hP_un ▸ mem_union_left _ (mem_of_mem_erase (hSu_sub_V3 _ hv'))
        · rw [dif_neg h3, dif_pos h6] at hv; rcases mem_insert.mp hv with rfl | hv'
          · exact hP_un ▸ mem_union_left _ hs_N1
          · exact hP_un ▸ mem_union_left _ (mem_of_mem_erase (hSr_sub_V3 _ hv'))
      have hvne : v ≠ H.v0 := fun h => by
        have hle2 := (mem_filter.mp hvP).2
        have hd6 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
        rw [h] at hle2; omega
      have hcol_cast : ∃ c : Fin 6, cols t = c.castSucc ∧ v ∉ S c.castSucc := by
        by_cases h3 : t.1 < 3
        · refine ⟨(eu (ordu ⟨t.1, h3⟩)).1, dif_pos h3, ?_⟩
          dsimp only [A] at hv; rw [dif_pos h3] at hv
          rcases mem_insert.mp hv with rfl | hv'
          · intro hmem; exact disjoint_left.mp hCu_disj (eu (ordu ⟨t.1, h3⟩)).2 (mem_filter.mpr ⟨mem_univ _, hmem⟩)
          · have hvN1 := mem_of_mem_erase (hSu_sub_V3 _ hv')
            rw [hN1_S_iff v hvN1]
            intro heq
            exact disjoint_left.mp (hSu_d v) (mem_filter.mp hv').2 (mem_filter.mpr ⟨mem_univ _, heq⟩)
        · refine ⟨(er (ordr ⟨t.1 - 3, by omega⟩)).1, by dsimp only [cols]; rw [dif_neg h3, dif_pos h6], ?_⟩
          dsimp only [A] at hv; rw [dif_neg h3, dif_pos h6] at hv
          rcases mem_insert.mp hv with hveq | hv'
          · rw [hveq, hN1_S_iff s hs_N1]
            intro heq; exact hs_notCr (heq ▸ (er (ordr ⟨t.1 - 3, by omega⟩)).2)
          · have hvN1 := mem_of_mem_erase (hSr_sub_V3 _ hv')
            rw [hN1_S_iff v hvN1]
            intro heq
            exact disjoint_left.mp (hSr_d v) (mem_filter.mp hv').2 (mem_filter.mpr ⟨mem_univ _, heq⟩)
      obtain ⟨c, hceq, hvnotS⟩ := hcol_cast
      rw [hceq]
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop (S c.castSucc) (hS_v0 c) v hvne hvnotS
      rw [← hL3, ← hd3_def v] at hav
      have hSc := hS_card c
      have hpf_le : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤
          if d3 v = 1 then 5 else 3 := by
        have hlt_tot : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 ≤
            (Finset.univ.filter fun t' : Fin 7 => v ∈ A t').card := by
          have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
              Finset.univ.filter fun t' : Fin 7 => v ∈ A t' :=
            insert_subset (mem_filter.mpr ⟨mem_univ t, hv⟩) (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩)
          have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := fun h => by
            have := (mem_filter.mp h).2.1; omega
          have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
        have htot := hneed_eq v; dsimp only at htot; rw [← hd3_def v] at htot
        have hle2 := (mem_filter.mp hvP).2; have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        rw [if_pos hle2] at htot; split_ifs at htot ⊢ <;> omega
      dsimp only [score]; rw [if_pos h6]
      have hle2 := (mem_filter.mp hvP).2; have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      split_ifs at hpf_le ⊢ <;> omega
    · have hAv : v ∈ N1 := by dsimp only [A] at hv; rw [dif_neg (by omega), dif_neg h6] at hv; exact hv
      have hvd1 : d3 v = 1 := (mem_filter.mp hAv).2
      have hceq : cols t = Fin.last 6 := by dsimp only [cols]; rw [dif_neg (by omega), dif_neg h6]
      rw [hceq]
      have hvnotS : v ∉ S (Fin.last 6) := by
        rw [hS_t0]; intro hvt0
        have : v ∈ t0 ∩ P := mem_inter.mpr ⟨hvt0, hP_un ▸ mem_union_left _ hAv⟩
        rw [ht0_empty] at this; exact notMem_empty v this
      have hav := avail_lb_general L hsize hlin hcov hb3 (S (Fin.last 6)) v hvnotS
      rw [← hL3, ← hd3_def v, hvd1, hS_t0_card] at hav
      have hpf_le : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤ 4 := by
        have hlt_tot : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 ≤
            (Finset.univ.filter fun t' : Fin 7 => v ∈ A t').card := by
          have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
              Finset.univ.filter fun t' : Fin 7 => v ∈ A t' :=
            insert_subset (mem_filter.mpr ⟨mem_univ t, hv⟩) (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩)
          have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := fun h => by
            have := (mem_filter.mp h).2.1; omega
          have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
        have htot := hneed_eq v; dsimp only at htot; rw [← hd3_def v, if_pos (by omega), hvd1] at htot
        split_ifs at htot <;> omega
      dsimp only [score]; rw [if_neg h6]; omega
  -- Helper: pf at step t for v in V3 when t >= 3 is >= 2 (since Su v has card 2 in {0, 1, 2})!
  have hpf_ge2_of_ge3 : ∀ t : Fin 7, 3 ≤ t.1 → ∀ v ∈ V3,
      2 ≤ (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card := fun t ht3 v hv => by
    have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ v ∈ A t') ⊆
        (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩
    have hv_ne_u5 : v ≠ u5 := fun h => by have := (mem_filter.mp (mem_of_mem_erase hv)).2; rw [h, hu5_d2] at this; omega
    have h2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ v ∈ A t').card = 2 := by
      rw [hcnt_u v, if_neg hv_ne_u5, hSu_c v, if_pos hv]
    exact h2 ▸ card_le_card hsub
  have hpf_le_t : ∀ t : Fin 7, ∀ v : Fin 13,
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤ t.1 := fun t v => by
    have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
        (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1) := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩
    have hcard_lt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1).card = t.1 := by
      refine (card_bij (fun (x : Fin 7) hx => (⟨x.1, (mem_filter.mp hx).2⟩ : Fin t.1))
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin t.1 => x.1) h))
        (fun y _ => ⟨⟨y.1, by have := y.2; have := t.2; omega⟩, mem_filter.mpr ⟨mem_univ _, y.2⟩, rfl⟩)).trans ?_
      rw [card_univ, Fintype.card_fin]
    exact (card_le_card hsub).trans (le_of_eq hcard_lt)
  have hpf_s_lt6 : ∀ t : Fin 7, 3 ≤ t.1 → t.1 < 6 →
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ s ∈ A t').card = t.1 - 3 := fun t ht3 ht6 => by
    have heq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ s ∈ A t') =
        Finset.univ.filter fun t' : Fin 7 => 3 ≤ t'.1 ∧ t'.1 < t.1 := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxlt, hxs⟩
        refine ⟨?_, hxlt⟩
        by_contra hlt3; push Not at hlt3
        dsimp only [A] at hxs; rw [dif_pos hlt3] at hxs
        rcases mem_insert.mp hxs with heq | hmem
        · exact hs_ne_u5 heq
        · exact notMem_erase s N1 (hSu_sub_V3 _ hmem)
      · rintro ⟨hx3, hxlt⟩
        refine ⟨hxlt, ?_⟩
        dsimp only [A]; rw [dif_neg (by omega), dif_pos (by omega)]; exact mem_insert_self _ _
    rw [heq]
    refine (card_bij (fun (x : Fin 7) hx => (⟨x.1 - 3, by have := (mem_filter.mp hx).2.1; have := (mem_filter.mp hx).2.2; omega⟩ : Fin (t.1 - 3)))
      (fun _ _ => mem_univ _)
      (fun a ha b hb h => by
        have := (mem_filter.mp ha).2.1; have := (mem_filter.mp hb).2.1
        have hv := congrArg (fun x : Fin (t.1 - 3) => x.1) h; dsimp only at hv; exact Fin.ext (by omega))
      (fun y _ => ⟨⟨y.1 + 3, by have := y.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; have := y.2; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)).trans ?_
    rw [card_univ, Fintype.card_fin]
  have hpf_V3_le3 : ∀ t : Fin 7, t.1 < 6 → ∀ v ∈ V3, v ∈ A t →
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤ 3 := fun t ht6 v hv hvt => by
    have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
        ((Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t').erase t) := fun x hx =>
      mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hx).2.1; omega,
        mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩⟩
    have hlt6_eq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t').card = 4 := by
      have htot := hneed_eq v; dsimp only at htot; rw [← hd3_def v] at htot
      have hvN1 := mem_of_mem_erase hv; have hvd1 := (mem_filter.mp hvN1).2; have hvnes := (mem_erase.mp hv).1
      rw [if_pos (by omega), if_neg hvnes, hvd1] at htot
      have hsp : (Finset.univ.filter fun t' : Fin 7 => v ∈ A t') =
          insert (6 : Fin 7) (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t') := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hx6 : x.1 < 6
        · exact ⟨fun h => Or.inr ⟨hx6, h⟩, fun h => h.elim (fun heq => by subst heq; exact absurd hx6 (by decide)) And.right⟩
        · have hx : x = (6 : Fin 7) := Fin.ext (by show x.1 = 6; have := x.2; omega)
          rw [hx]; dsimp only [A]; rw [dif_neg (by decide : ¬ (6 : Fin 7).1 < 3), dif_neg (by decide : ¬ (6 : Fin 7).1 < 6)]
          exact ⟨fun _ => Or.inl rfl, fun _ => hvN1⟩
      have hnot6 : (6 : Fin 7) ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' := fun h =>
        absurd (mem_filter.mp h).2.1 (by decide)
      rw [hsp, card_insert_of_notMem hnot6] at htot; omega
    have ht_in : t ∈ Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' := mem_filter.mpr ⟨mem_univ t, ht6, hvt⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem ht_in, hlt6_eq])
  have hscore_cnt : ∀ t : Fin 7, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro ⟨t, ht⟩ b
    interval_cases t
    · -- t = 0: |A 0| <= 4, score u5 = 3, score v_i = 5
      have hA0 : A ⟨0, ht⟩ = insert u5 (Finset.univ.filter fun v : Fin 13 => ordu (0 : Fin 3) ∈ Su v) := by
        dsimp only [A]; rw [dif_pos (by omega)]; rfl
      have hcard4 : (A ⟨0, ht⟩).card ≤ 4 := by rw [hA0]; exact (card_insert_le _ _).trans (by omega)
      have hge3 : ∀ v ∈ A ⟨0, ht⟩, 3 ≤ score ⟨0, ht⟩ v := fun v hv => by
        have hpf0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 0 ∧ v ∈ A t').card = 0 := by rw [card_eq_zero]; ext x; simp
        dsimp only [score]; rw [if_pos (by omega), hpf0]; split_ifs <;> omega
      have hge5 : ∀ v ∈ A ⟨0, ht⟩, v ≠ u5 → 5 ≤ score ⟨0, ht⟩ v := fun v hv hne => by
        have hpf0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 0 ∧ v ∈ A t').card = 0 := by rw [card_eq_zero]; ext x; simp
        rw [hA0] at hv
        have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase (hSu_sub_V3 _ ((mem_insert.mp hv).resolve_left hne)))).2
        dsimp only [score]; rw [if_pos (by omega), if_pos hd1, hpf0]
      by_cases hb2 : b ≤ 2
      · have hemp : ((A ⟨0, ht⟩).filter fun v => score ⟨0, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge3 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb3 : b = 3
        · subst hb3
          have hsub : ((A ⟨0, ht⟩).filter fun v => score ⟨0, ht⟩ v ≤ 3) ⊆ {u5} := fun v hv => by
            by_contra hne; have := hge5 v (mem_filter.mp hv).1 (by simpa using hne); have := (mem_filter.mp hv).2; omega
          exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 1: |A 1| = 3, score u5 >= 2, score v_i >= 4
      have hA1 : A ⟨1, ht⟩ = insert u5 (Finset.univ.filter fun v : Fin 13 => ordu (1 : Fin 3) ∈ Su v) := by
        dsimp only [A]; rw [dif_pos (by omega)]; rfl
      have hcard3 : (A ⟨1, ht⟩).card ≤ 3 := by rw [hA1]; exact (card_insert_le _ _).trans (by omega)
      have hge2 : ∀ v ∈ A ⟨1, ht⟩, 2 ≤ score ⟨1, ht⟩ v := fun v _ => by
        have hpf1 := hpf_le_t ⟨1, ht⟩ v; dsimp only at hpf1
        dsimp only [score]; rw [if_pos (by omega)]; split_ifs <;> omega
      have hge4 : ∀ v ∈ A ⟨1, ht⟩, v ≠ u5 → 4 ≤ score ⟨1, ht⟩ v := fun v hv hne => by
        have hpf1 := hpf_le_t ⟨1, ht⟩ v; dsimp only at hpf1
        rw [hA1] at hv
        have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase (hSu_sub_V3 _ ((mem_insert.mp hv).resolve_left hne)))).2
        dsimp only [score]; rw [if_pos (by omega), if_pos hd1]; omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A ⟨1, ht⟩).filter fun v => score ⟨1, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A ⟨1, ht⟩).filter fun v => score ⟨1, ht⟩ v ≤ 2) ⊆ {u5} := fun v hv => by
            by_contra hne; have := hge4 v (mem_filter.mp hv).1 (by simpa using hne); have := (mem_filter.mp hv).2; omega
          exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 2: |A 2| <= 3, score u5 >= 1, score v_i >= 3
      have hA2 : A ⟨2, ht⟩ = insert u5 (Finset.univ.filter fun v : Fin 13 => ordu (2 : Fin 3) ∈ Su v) := by
        dsimp only [A]; rw [dif_pos (by omega)]; rfl
      have hcard3 : (A ⟨2, ht⟩).card ≤ 3 := by rw [hA2]; exact (card_insert_le _ _).trans (by omega)
      have hge1 : ∀ v ∈ A ⟨2, ht⟩, 1 ≤ score ⟨2, ht⟩ v := fun v _ => by
        have hpf2 := hpf_le_t ⟨2, ht⟩ v; dsimp only at hpf2
        dsimp only [score]; rw [if_pos (by omega)]; split_ifs <;> omega
      have hge3 : ∀ v ∈ A ⟨2, ht⟩, v ≠ u5 → 3 ≤ score ⟨2, ht⟩ v := fun v hv hne => by
        have hpf2 := hpf_le_t ⟨2, ht⟩ v; dsimp only at hpf2
        rw [hA2] at hv
        have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase (hSu_sub_V3 _ ((mem_insert.mp hv).resolve_left hne)))).2
        dsimp only [score]; rw [if_pos (by omega), if_pos hd1]; omega
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : ((A ⟨2, ht⟩).filter fun v => score ⟨2, ht⟩ v ≤ 0) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge1 v hv; omega
        rw [hemp, card_empty]
      · by_cases hb2 : b ≤ 2
        · have hsub : ((A ⟨2, ht⟩).filter fun v => score ⟨2, ht⟩ v ≤ b) ⊆ {u5} := fun v hv => by
            by_contra hne; have := hge3 v (mem_filter.mp hv).1 (by simpa using hne); have := (mem_filter.mp hv).2; omega
          exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 3: |A 3| <= 4, score s = 5, score v_i = 3 (pf = 2)!
      have hA3 : A ⟨3, ht⟩ = insert s (Finset.univ.filter fun v : Fin 13 => ordr (0 : Fin 3) ∈ Sr v) := by
        dsimp only [A]; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
      have hcard4 : (A ⟨3, ht⟩).card ≤ 4 := by rw [hA3]; exact (card_insert_le _ _).trans (by omega)
      have hs5 : score ⟨3, ht⟩ s = 5 := by
        have hpfs := hpf_s_lt6 ⟨3, ht⟩ (by dsimp only; omega) (by dsimp only; omega)
        dsimp only at hpfs; dsimp only [score]; rw [if_pos (by omega), if_pos hs_d1, hpfs]
      have hge3 : ∀ v ∈ A ⟨3, ht⟩, 3 ≤ score ⟨3, ht⟩ v := fun v hv => by
        rw [hA3] at hv; rcases mem_insert.mp hv with rfl | hv'
        · omega
        · have hvV3 := hSr_sub_V3 _ hv'
          have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase hvV3)).2
          have hpf2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < 3 ∧ v ∈ A t').card = 2 := by
            have hv_ne_u5 : v ≠ u5 := fun h => by rw [h, hu5_d2] at hd1; omega
            rw [hcnt_u v, if_neg hv_ne_u5, hSu_c v, if_pos hvV3]
          dsimp only [score]; rw [if_pos (by omega), if_pos hd1, hpf2]
      by_cases hb2 : b ≤ 2
      · have hemp : ((A ⟨3, ht⟩).filter fun v => score ⟨3, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge3 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb3 : b = 3
        · subst hb3
          have hsub : ((A ⟨3, ht⟩).filter fun v => score ⟨3, ht⟩ v ≤ 3) ⊆ (A ⟨3, ht⟩).erase s := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hcard3 : ((A ⟨3, ht⟩).erase s).card ≤ 3 := by
            rw [card_erase_of_mem (hA3.symm ▸ mem_insert_self _ _)]; omega
          exact (card_le_card hsub).trans hcard3
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 4: |A 4| <= 3, score s = 4, score v_i >= 2
      have hA4 : A ⟨4, ht⟩ = insert s (Finset.univ.filter fun v : Fin 13 => ordr (1 : Fin 3) ∈ Sr v) := by
        dsimp only [A]; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
      have hcard3 : (A ⟨4, ht⟩).card ≤ 3 := by rw [hA4]; exact (card_insert_le _ _).trans (by omega)
      have hs4 : score ⟨4, ht⟩ s = 4 := by
        have hpfs := hpf_s_lt6 ⟨4, ht⟩ (by dsimp only; omega) (by dsimp only; omega)
        dsimp only at hpfs; dsimp only [score]; rw [if_pos (by omega), if_pos hs_d1, hpfs]
      have hge2 : ∀ v ∈ A ⟨4, ht⟩, 2 ≤ score ⟨4, ht⟩ v := fun v hv => by
        rw [hA4] at hv; rcases mem_insert.mp hv with rfl | hv'
        · omega
        · have hvV3 := hSr_sub_V3 _ hv'
          have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase hvV3)).2
          have hpf3 := hpf_V3_le3 ⟨4, ht⟩ (by dsimp only; omega) v hvV3 (hA4.symm ▸ mem_insert_of_mem hv')
          dsimp only at hpf3; dsimp only [score]; rw [if_pos (by omega), if_pos hd1]; omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A ⟨4, ht⟩).filter fun v => score ⟨4, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A ⟨4, ht⟩).filter fun v => score ⟨4, ht⟩ v ≤ 2) ⊆ (A ⟨4, ht⟩).erase s := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hcard2 : ((A ⟨4, ht⟩).erase s).card ≤ 2 := by
            rw [card_erase_of_mem (hA4.symm ▸ mem_insert_self _ _)]; omega
          exact (card_le_card hsub).trans hcard2
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 5: |A 5| <= 3, score s = 3, score v_i >= 2
      have hA5 : A ⟨5, ht⟩ = insert s (Finset.univ.filter fun v : Fin 13 => ordr (2 : Fin 3) ∈ Sr v) := by
        dsimp only [A]; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
      have hcard3 : (A ⟨5, ht⟩).card ≤ 3 := by rw [hA5]; exact (card_insert_le _ _).trans (by omega)
      have hs3 : score ⟨5, ht⟩ s = 3 := by
        have hpfs := hpf_s_lt6 ⟨5, ht⟩ (by dsimp only; omega) (by dsimp only; omega)
        dsimp only at hpfs; dsimp only [score]; rw [if_pos (by omega), if_pos hs_d1, hpfs]
      have hge2 : ∀ v ∈ A ⟨5, ht⟩, 2 ≤ score ⟨5, ht⟩ v := fun v hv => by
        rw [hA5] at hv; rcases mem_insert.mp hv with rfl | hv'
        · omega
        · have hvV3 := hSr_sub_V3 _ hv'
          have hd1 : d3 v = 1 := (mem_filter.mp (mem_of_mem_erase hvV3)).2
          have hpf3 := hpf_V3_le3 ⟨5, ht⟩ (by dsimp only; omega) v hvV3 (hA5.symm ▸ mem_insert_of_mem hv')
          dsimp only at hpf3; dsimp only [score]; rw [if_pos (by omega), if_pos hd1]; omega
      by_cases hb1 : b ≤ 1
      · have hemp : ((A ⟨5, ht⟩).filter fun v => score ⟨5, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge2 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A ⟨5, ht⟩).filter fun v => score ⟨5, ht⟩ v ≤ 2) ⊆ (A ⟨5, ht⟩).erase s := fun v hv =>
            mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
          have hcard2 : ((A ⟨5, ht⟩).erase s).card ≤ 2 := by
            rw [card_erase_of_mem (hA5.symm ▸ mem_insert_self _ _)]; omega
          exact (card_le_card hsub).trans hcard2
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 6: A 6 = N1 (card 4), score s = 4, score v_i = 3
      have hA6 : A ⟨6, ht⟩ = N1 := by dsimp only [A]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hpf_lt6 : ∀ v ∈ N1, (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t').card =
          if v = s then 3 else 4 := fun v hv => by
        have htot := hneed_eq v; dsimp only at htot; rw [← hd3_def v] at htot
        have hvd1 := (mem_filter.mp hv).2
        rw [if_pos (by omega), hvd1] at htot
        have hsp : (Finset.univ.filter fun t' : Fin 7 => v ∈ A t') =
            insert (6 : Fin 7) (Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t') := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hx6 : x.1 < 6
          · exact ⟨fun h => Or.inr ⟨hx6, h⟩, fun h => h.elim (fun heq => by subst heq; exact absurd hx6 (by decide)) And.right⟩
          · have hx : x = (6 : Fin 7) := Fin.ext (by show x.1 = 6; have := x.2; omega)
            rw [hx]; dsimp only [A]; rw [dif_neg (by decide : ¬ (6 : Fin 7).1 < 3), dif_neg (by decide : ¬ (6 : Fin 7).1 < 6)]
            exact ⟨fun _ => Or.inl rfl, fun _ => hv⟩
        have hnot6 : (6 : Fin 7) ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' := fun h =>
          absurd (mem_filter.mp h).2.1 (by decide)
        rw [hsp, card_insert_of_notMem hnot6] at htot; split_ifs at htot ⊢ <;> omega
      rw [hA6]
      by_cases hb2 : b ≤ 2
      · have hemp : (N1.filter fun v => score ⟨6, ht⟩ v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩
          have hp := hpf_lt6 v hv; dsimp only [score] at hsc; rw [if_neg (by omega), hp] at hsc
          split_ifs at hsc <;> omega
        rw [hemp, card_empty]; omega
      · by_cases hb3 : b = 3
        · subst hb3
          have hsub : (N1.filter fun v => score ⟨6, ht⟩ v ≤ 3) ⊆ N1.erase s := fun v hv => by
            have hvN1 := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
            refine mem_erase.mpr ⟨fun h => ?_, hvN1⟩
            rw [h] at hsc; have hp := hpf_lt6 s hs_N1; dsimp only [score] at hsc
            rw [if_neg (by omega), hp, if_pos rfl] at hsc; omega
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hs_N1, hN1_4])
        · change N1.card = 4 at hN1_4
          exact (card_le_card (filter_subset _ _)).trans (by omega)
  subst hL3
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj s A hneed_eq score hscore_le hscore_cnt

/-- Outcome A load-bound cut lemma for `sum_rem <= 16`:
proves `load c <= 3` ALWAYS, AND `load c <= 2` when `N1.card = 0`! -/
lemma outcomeA_load_le3
    (Sch : Fin 13 → Finset (Fin 6)) (forbid : Fin 13 → Finset (Fin 6))
    (P N1 : Finset (Fin 13)) (need_rem : Fin 13 → ℕ)
    (colOf : Fin 13 → Fin 6)
    (hSch_c : ∀ v, (Sch v).card = need_rem v)
    (hSch_d : ∀ v, Disjoint (Sch v) (forbid v))
    (hact_sub : ∀ v, 0 < need_rem v → v ∈ P)
    (hP_le5 : P.card ≤ 5)
    (hN1_sub : N1 ⊆ P)
    (hcol_forb : ∀ v ∈ P, colOf v ∈ forbid v)
    (hN1_forb : ∀ v ∈ N1, forbid v = {colOf v})
    (hcol_le2 : ∀ c : Fin 6, (P.filter fun v => colOf v = c).card ≤ 2)
    (hsum16 : ∑ v : Fin 13, need_rem v ≤ 16)
    (hnf_le5 : ∀ v ∈ P, need_rem v + (forbid v).card ≤ 5)
    (hnf5_le3 : (P.filter fun v => need_rem v + (forbid v).card = 5).card ≤ 3)
    (hsum16_n1 : ∑ v : Fin 13, need_rem v = 16 → N1.card = 3 ∧ ∀ v ∈ N1, 0 < need_rem v)
    (hcut : ∀ c_hi c_lo : Fin 6,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    -- Extra hypotheses for the N1 = 0 -> load <= 2 bound:
    (hN1_0_sum : N1.card = 0 → ∑ v : Fin 13, need_rem v ≤ 10)
    (hN1_0_caps : N1.card = 0 →
      (P.filter fun v => need_rem v + (forbid v).card = 5).card ≤ 1 ∧
      (P.filter fun v => need_rem v + (forbid v).card ≤ 3).card ≥ (if P.Nonempty then 1 else 0) ∧
      ((P.filter fun v => need_rem v + (forbid v).card = 5).card = 1 →
        ∀ v ∈ P, (forbid v).card = 2) ∧
      ∀ c1 c2 : Fin 6, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2) :
    (∀ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 3) ∧
    (N1.card = 0 → ∀ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 2) := by
  have hsum_all : ∑ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = ∑ v : Fin 13, need_rem v :=
    sum_load_eq_sum_need Sch need_rem hSch_c
  -- Key identity for any cut R and any v with (Sch v ∩ R).Nonempty:
  -- (Sch v ∩ R).card + (forbid v ∩ R).card + (6 - R.card) <= need_rem v + (forbid v).card!
  have hkv_bound : ∀ (R : Finset (Fin 6)),
      (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v) →
      ∀ v : Fin 13, (Sch v ∩ R).Nonempty →
      (Sch v ∩ R).card + (forbid v ∩ R).card + (6 - R.card) ≤ need_rem v + (forbid v).card := by
    intro R hRcut v ⟨c0, hc0⟩
    have hc0S := (mem_inter.mp hc0).1; have hc0R := (mem_inter.mp hc0).2
    have hcov_Rc : Finset.univ \ R ⊆ Sch v ∪ forbid v := fun c' hc' => by
      rcases hRcut c0 hc0R v hc0S c' (mem_sdiff.mp hc').2 with hS | hF
      · exact mem_union_left _ hS
      · exact mem_union_right _ hF
    have hsub : ((Sch v ∩ R) ∪ (forbid v ∩ R)) ∪ (Finset.univ \ R) ⊆ Sch v ∪ forbid v :=
      union_subset (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)) hcov_Rc
    have hd1 : Disjoint (Sch v ∩ R) (forbid v ∩ R) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp (hSch_d v) (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hd2 : Disjoint ((Sch v ∩ R) ∪ (forbid v ∩ R)) (Finset.univ \ R) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2
        ((mem_union.mp h1).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2))
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_union_of_disjoint (hSch_d v),
        card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hSch_c v] at hle
    exact hle
  -- Bound on vertices whose colOf lies in Q: <= 2 * Q.card!
  have hcol_biU : ∀ Q : Finset (Fin 6), (P.filter fun v => colOf v ∈ Q).card ≤ 2 * Q.card := fun Q => by
    have hsub : (P.filter fun v => colOf v ∈ Q) ⊆ Q.biUnion (fun c => P.filter fun v => colOf v = c) := fun v hv =>
      mem_biUnion.mpr ⟨colOf v, (mem_filter.mp hv).2, mem_filter.mpr ⟨(mem_filter.mp hv).1, rfl⟩⟩
    calc _ ≤ (Q.biUnion fun c => P.filter fun v => colOf v = c).card := card_le_card hsub
      _ ≤ ∑ c ∈ Q, (P.filter fun v => colOf v = c).card := card_biUnion_le
      _ ≤ ∑ _c ∈ Q, 2 := sum_le_sum fun c _ => hcol_le2 c
      _ = 2 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
  constructor
  · -- Part 1: load c <= 3!
    intro c_hi; by_contra hgt3
    have hhi4 : 4 ≤ (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card := by omega
    have hex_lo : ∃ c_lo : Fin 6, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card := by
      by_contra hno; push Not at hno
      have hge19 : 19 ≤ ∑ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
        rw [← add_sum_erase Finset.univ _ (mem_univ c_hi)]
        have hrest : 15 ≤ ∑ c ∈ Finset.univ.erase c_hi, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
          calc 15 = ∑ _c ∈ Finset.univ.erase c_hi, 3 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
            _ ≤ _ := sum_le_sum fun c _ => by have := hno c; omega
        omega
      omega
    obtain ⟨c_lo, hgap⟩ := hex_lo
    obtain ⟨R, hchiR, hclonotR, hRge, hRcut⟩ := hcut c_hi c_lo hgap
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hchiR⟩
    have hR_le5 : R.card ≤ 5 := by
      have hsub : R ⊆ Finset.univ.erase c_lo := fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
    have hsumR_lb : 3 * R.card + 1 ≤ ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
      rw [← add_sum_erase R _ hchiR]
      have hrest : 3 * (R.card - 1) ≤ ∑ c ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
        calc 3 * (R.card - 1) = ∑ _c ∈ R.erase c_hi, 3 := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem hchiR, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => by have := hRge c (mem_of_mem_erase hc); omega
      omega
    rw [sum_load_over_sub] at hsumR_lb
    have hsum_P : ∑ v : Fin 13, (Sch v ∩ R).card = ∑ v ∈ P, (Sch v ∩ R).card := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
      have h1 : Finset.univ.filter (· ∈ P) = P := by ext v; simp
      have h0 : ∑ v ∈ Finset.univ.filter (· ∉ P), (Sch v ∩ R).card = 0 := sum_eq_zero fun v hv => by
        by_contra hne0
        have hpos0 : 0 < (Sch v ∩ R).card := by omega
        have hpos : 0 < need_rem v := by rw [← hSch_c v]; exact hpos0.trans_le (card_le_card inter_subset_left)
        exact (mem_filter.mp hv).2 (hact_sub v hpos)
      rw [h1, h0, add_zero]
    rw [hsum_P] at hsumR_lb
    by_cases hR5 : R.card = 5
    · -- |R| = 5: sum_R >= 16 => sum_all = 16 and load(c_lo) = 0 => N1 has 3 vertices all with colOf = c_lo!
      have hReq : R = Finset.univ.erase c_lo := eq_of_subset_of_card_le
        (fun x hx => mem_erase.mpr ⟨fun h => hclonotR (h ▸ hx), mem_univ x⟩)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hR5])
      have hsum_all_eq : ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card +
          (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = ∑ v : Fin 13, need_rem v := by
        rw [← hsum_all, add_comm, hReq]
        exact add_sum_erase Finset.univ (fun c : Fin 6 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card) (mem_univ c_lo)
      rw [sum_load_over_sub, hsum_P] at hsum_all_eq
      have hsum16_eq : ∑ v : Fin 13, need_rem v = 16 := by omega
      have hlo0 : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card = 0 := by omega
      obtain ⟨hN1_3, hN1_pos⟩ := hsum16_n1 hsum16_eq
      have hsub : N1 ⊆ P.filter fun v => colOf v = c_lo := by
        intro v hv
        have hnotlo : c_lo ∉ Sch v := fun h => by
          have : 0 < (Finset.univ.filter fun u : Fin 13 => c_lo ∈ Sch u).card :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩
          omega
        obtain ⟨c0, hc0S⟩ := card_pos.mp (by rw [hSch_c v]; exact hN1_pos v hv : 0 < (Sch v).card)
        have hc0R : c0 ∈ R := by rw [hReq]; exact mem_erase.mpr ⟨fun h => hnotlo (h ▸ hc0S), mem_univ c0⟩
        have hforb : c_lo ∈ forbid v := (hRcut c0 hc0R v hc0S c_lo hclonotR).resolve_left hnotlo
        rw [hN1_forb v hv, mem_singleton] at hforb
        exact mem_filter.mpr ⟨hN1_sub hv, hforb.symm⟩
      have := (card_le_card hsub).trans (hcol_le2 c_lo); omega
    · -- |R| <= 4!
      have hR_le4 : R.card ≤ 4 := by omega
      have hpt : ∀ v ∈ P, (Sch v ∩ R).card + (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) ≤
          if need_rem v + (forbid v).card = 5 then R.card - 1 else R.card - 2 := fun v hv => by
        by_cases hne : (Sch v ∩ R).Nonempty
        · rw [if_pos hne]
          have hkv := hkv_bound R hRcut v hne
          have hle5 := hnf_le5 v hv
          split_ifs with h5 <;> omega
        · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      let P5 := P.filter fun v => need_rem v + (forbid v).card = 5
      have hsum_ub : ∑ v ∈ P, ((Sch v ∩ R).card + (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0)) ≤
          P5.card * (R.card - 1) + (P.card - P5.card) * (R.card - 2) := by
        calc _ ≤ ∑ v ∈ P, (if need_rem v + (forbid v).card = 5 then R.card - 1 else R.card - 2) :=
                sum_le_sum hpt
          _ = ∑ v ∈ P5, (R.card - 1) + ∑ v ∈ P \ P5, (R.card - 2) := by
                rw [← sum_filter_add_sum_filter_not P (fun v => need_rem v + (forbid v).card = 5)]
                have heq1 : ∑ v ∈ P5, (if need_rem v + (forbid v).card = 5 then R.card - 1 else R.card - 2) =
                    ∑ _v ∈ P5, (R.card - 1) := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
                have heq2 : P.filter (fun v => ¬ need_rem v + (forbid v).card = 5) = P \ P5 := by
                  ext v; simp only [P5, mem_filter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩⟩
                have heq3 : ∑ v ∈ P \ P5, (if need_rem v + (forbid v).card = 5 then R.card - 1 else R.card - 2) =
                    ∑ _v ∈ P \ P5, (R.card - 2) := sum_congr rfl fun v hv => if_neg (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩))
                rw [heq2, heq3]; change ∑ v ∈ P5, _ + _ = _; rw [heq1]
          _ = P5.card * (R.card - 1) + (P.card - P5.card) * (R.card - 2) := by
                rw [sum_const, smul_eq_mul, sum_const, smul_eq_mul, card_sdiff_of_subset (filter_subset _ _)]
      rw [sum_add_distrib] at hsum_ub
      have hP5_leP : P5.card ≤ P.card := card_le_card (filter_subset _ _)
      have hP5_le3 : P5.card ≤ 3 := hnf5_le3
      by_cases hR3 : R.card ≤ 3
      · -- |R| <= 3: P5.card*(R-1) + (P-P5)*(R-2) <= 3*(R-1) + 2*(R-2) < 3*R + 1!
        have h1 : P5.card * (R.card - 1) + (P.card - P5.card) * (R.card - 2) ≤ 3 * R.card := by
          interval_cases hRc : R.card <;> omega
        omega
      · -- |R| = 4: sum_R >= 13, ub <= 3*3 + 2*2 = 13 => P.card = 5, every v in P has (Sch v cap R).Nonempty and forbid v cap R = ∅!
        have hR4 : R.card = 4 := by omega
        rw [hR4] at hsum_ub hsumR_lb
        have hP5_eq3 : P5.card = 3 := by omega
        have hP_eq5 : P.card = 5 := by omega
        have hforb_sum0 : ∑ v ∈ P, (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) = 0 := by omega
        -- Every v in P has (Sch v cap R).Nonempty (otherwise sum_R <= 13 - 2 = 11 < 13)!
        have hall_ne : ∀ v ∈ P, (Sch v ∩ R).Nonempty := by
          intro v hv; by_contra hemp
          have hkv0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
          have hother : ∑ u ∈ P.erase v, (Sch u ∩ R).card ≤
              (∑ u ∈ P.erase v, (if need_rem u + (forbid u).card = 5 then 3 else 2)) :=
            sum_le_sum fun u hu => by have := hpt u (mem_of_mem_erase hu); rw [hR4] at this; split_ifs at this ⊢ <;> omega
          have htot_eq : ∑ u ∈ P, (if need_rem u + (forbid u).card = 5 then 3 else 2) = 13 := by
            have h1 : ∑ u ∈ P, (if need_rem u + (forbid u).card = 5 then 3 else 2) =
                P5.card * 3 + (P.card - P5.card) * 2 := by
              rw [← sum_filter_add_sum_filter_not P (fun u => need_rem u + (forbid u).card = 5)]
              have ha : ∑ u ∈ P5, (if need_rem u + (forbid u).card = 5 then 3 else 2) = P5.card * 3 := by
                calc _ = ∑ _u ∈ P5, 3 := sum_congr rfl fun u hu => if_pos (mem_filter.mp hu).2
                  _ = P5.card * 3 := by rw [sum_const, smul_eq_mul]
              have hb : ∑ u ∈ P.filter (fun u => ¬ need_rem u + (forbid u).card = 5),
                  (if need_rem u + (forbid u).card = 5 then 3 else 2) = (P.card - P5.card) * 2 := by
                have hsp := card_filter_add_card_filter_not (s := P) (p := fun u => need_rem u + (forbid u).card = 5)
                change P5.card + _ = P.card at hsp
                calc _ = ∑ _u ∈ P.filter (fun u => ¬ need_rem u + (forbid u).card = 5), 2 :=
                      sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2
                  _ = _ := by rw [sum_const, smul_eq_mul]; congr 1; omega
              change ∑ u ∈ P5, _ + _ = _; rw [ha, hb]
            omega
          rw [← add_sum_erase P _ hv] at hsumR_lb htot_eq
          have : 2 ≤ (if need_rem v + (forbid v).card = 5 then 3 else 2) := by split_ifs <;> omega
          omega
        -- Therefore every v in P has forbid v cap R = ∅ => colOf v in univ \ R (size 2) => 5 <= 4!
        have hall_in_Rc : P ⊆ P.filter fun v => colOf v ∈ Finset.univ \ R := fun v hv => by
          have h0 : (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) = 0 :=
            (sum_eq_zero_iff.mp hforb_sum0) v hv
          rw [if_pos (hall_ne v hv)] at h0
          have hnotR : colOf v ∉ R := fun hr => by
            have := card_pos.mpr ⟨colOf v, mem_inter.mpr ⟨hcol_forb v hv, hr⟩⟩; omega
          exact mem_filter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, hnotR⟩⟩
        have hRc2 : (Finset.univ \ R).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR4]
        have := (card_le_card hall_in_Rc).trans (hcol_biU (Finset.univ \ R)); omega
  · -- Part 2: N1.card = 0 -> load c <= 2!
    intro hN1_0 c_hi
    by_contra hgt2
    have hhi3 : 3 ≤ (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card := by omega
    have hsum10 := hN1_0_sum hN1_0
    obtain ⟨hP5_le1, hP3_ge1, hP5_forb2, hFinter2⟩ := hN1_0_caps hN1_0
    have hex_lo : ∃ c_lo : Fin 6, (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch v).card := by
      by_contra hno; push Not at hno
      have hge13 : 13 ≤ ∑ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
        rw [← add_sum_erase Finset.univ _ (mem_univ c_hi)]
        have hrest : 10 ≤ ∑ c ∈ Finset.univ.erase c_hi, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
          calc 10 = ∑ _c ∈ Finset.univ.erase c_hi, 2 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
            _ ≤ _ := sum_le_sum fun c _ => by have := hno c; omega
        omega
      omega
    obtain ⟨c_lo, hgap⟩ := hex_lo
    obtain ⟨R, hchiR, hclonotR, hRge, hRcut⟩ := hcut c_hi c_lo hgap
    have hR_pos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hchiR⟩
    have hsumR_lb : 2 * R.card + 1 ≤ ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
      rw [← add_sum_erase R _ hchiR]
      have hrest : 2 * (R.card - 1) ≤ ∑ c ∈ R.erase c_hi, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := by
        calc 2 * (R.card - 1) = ∑ _c ∈ R.erase c_hi, 2 := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem hchiR, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => by have := hRge c (mem_of_mem_erase hc); omega
      omega
    have hsumR_le10 : ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 10 :=
      (sum_le_sum_of_subset_of_nonneg (f := fun c : Fin 6 => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card)
        (subset_univ R) (fun _ _ _ => Nat.zero_le _)).trans (by omega)
    have hR_le4 : R.card ≤ 4 := by omega
    rw [sum_load_over_sub] at hsumR_lb
    have hsum_P : ∑ v : Fin 13, (Sch v ∩ R).card = ∑ v ∈ P, (Sch v ∩ R).card := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
      have h1 : Finset.univ.filter (· ∈ P) = P := by ext v; simp
      have h0 : ∑ v ∈ Finset.univ.filter (· ∉ P), (Sch v ∩ R).card = 0 := sum_eq_zero fun v hv => by
        by_contra hne0
        have hpos0 : 0 < (Sch v ∩ R).card := by omega
        have hpos : 0 < need_rem v := by rw [← hSch_c v]; exact hpos0.trans_le (card_le_card inter_subset_left)
        exact (mem_filter.mp hv).2 (hact_sub v hpos)
      rw [h1, h0, add_zero]
    rw [hsum_P] at hsumR_lb
    have hPne : P.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hsumR_lb; omega
    rw [if_pos hPne] at hP3_ge1
    let P5 := P.filter fun v => need_rem v + (forbid v).card = 5
    let P3 := P.filter fun v => need_rem v + (forbid v).card ≤ 3
    let P4 := (P \ P5) \ P3
    have hP5_le1' : P5.card ≤ 1 := hP5_le1
    have hP3_ge1' : 1 ≤ P3.card := hP3_ge1
    have hP53_disj : Disjoint P5 P3 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hP_part : P = P5 ∪ (P3 ∪ P4) := by
      ext v; simp only [P5, P3, P4, mem_union, mem_sdiff, mem_filter]
      constructor
      · intro hv
        by_cases h5 : need_rem v + (forbid v).card = 5
        · exact Or.inl ⟨hv, h5⟩
        · by_cases h3 : need_rem v + (forbid v).card ≤ 3
          · exact Or.inr (Or.inl ⟨hv, h3⟩)
          · exact Or.inr (Or.inr ⟨⟨hv, fun h => h5 h.2⟩, fun h => h3 h.2⟩)
      · rintro (h | h | h); exact h.1; exact h.1; exact h.1.1
    have hd_34 : Disjoint P3 P4 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 h1
    have hd_5_34 : Disjoint P5 (P3 ∪ P4) := disjoint_union_right.mpr ⟨hP53_disj, disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_sdiff.mp h2).1).2 h1⟩
    have hP_card_eq : P.card = P5.card + P3.card + P4.card := by
      conv_lhs => rw [hP_part]
      rw [card_union_of_disjoint hd_5_34, card_union_of_disjoint hd_34]; omega
    have hpt : ∀ v ∈ P, (Sch v ∩ R).card + (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) ≤
        if v ∈ P5 then R.card - 1 else if v ∈ P3 then R.card - 3 else R.card - 2 := fun v hv => by
      by_cases hne : (Sch v ∩ R).Nonempty
      · rw [if_pos hne]
        have hkv := hkv_bound R hRcut v hne
        have hle5 := hnf_le5 v hv
        by_cases h5 : v ∈ P5
        · rw [if_pos h5]; omega
        · rw [if_neg h5]; by_cases h3 : v ∈ P3
          · rw [if_pos h3]; have := (mem_filter.mp h3).2; omega
          · rw [if_neg h3]; have hne5 : need_rem v + (forbid v).card ≠ 5 := fun h => h5 (mem_filter.mpr ⟨hv, h⟩); omega
      · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    have hsum_ub : ∑ v ∈ P, ((Sch v ∩ R).card + (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0)) ≤
        P5.card * (R.card - 1) + P3.card * (R.card - 3) + P4.card * (R.card - 2) := by
      calc _ ≤ ∑ v ∈ P, (if v ∈ P5 then R.card - 1 else if v ∈ P3 then R.card - 3 else R.card - 2) := sum_le_sum hpt
        _ = ∑ v ∈ P5, (R.card - 1) + (∑ v ∈ P3, (R.card - 3) + ∑ v ∈ P4, (R.card - 2)) := by
              conv_lhs => rw [hP_part]
              rw [sum_union hd_5_34, sum_union hd_34]
              congr 1
              · exact sum_congr rfl fun v hv => if_pos hv
              · congr 1
                · exact sum_congr rfl fun v hv => by rw [if_neg (disjoint_left.mp hP53_disj.symm hv), if_pos hv]
                · exact sum_congr rfl fun v hv => by
                    rw [if_neg (disjoint_left.mp hd_5_34.symm (mem_union_right _ hv)), if_neg (disjoint_left.mp hd_34.symm hv)]
        _ = P5.card * (R.card - 1) + P3.card * (R.card - 3) + P4.card * (R.card - 2) := by
              rw [sum_const, smul_eq_mul, sum_const, smul_eq_mul, sum_const, smul_eq_mul]; omega
    rw [sum_add_distrib] at hsum_ub
    by_cases hR3 : R.card ≤ 3
    · have : P5.card * (R.card - 1) + P3.card * (R.card - 3) + P4.card * (R.card - 2) ≤ 2 * R.card := by
        interval_cases hRc : R.card <;> omega
      omega
    · -- |R| = 4: sum_R >= 9, ub = 3*P5 + 1*P3 + 2*P4 <= 10!
      have hR4 : R.card = 4 := by omega
      rw [hR4] at hsum_ub hsumR_lb
      have hforb_sum_le1 : ∑ v ∈ P, (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) ≤ 1 := by omega
      by_cases hP5_0 : P5.card = 0
      · -- P5 = ∅ => ub <= P3 + 2*P4 <= 1 + 8 = 9 => equality: P = 5, P3 = 1, P4 = 4, forb_sum = 0, every v in P nonempty -> 5 <= 4!
        have hP_eq5 : P.card = 5 := by omega
        have hP3_eq1 : P3.card = 1 := by omega
        have hP4_eq4 : P4.card = 4 := by omega
        have hforb_0 : ∑ v ∈ P, (if (Sch v ∩ R).Nonempty then (forbid v ∩ R).card else 0) = 0 := by omega
        have hall_ne : ∀ v ∈ P, (Sch v ∩ R).Nonempty := by
          intro v hv; by_contra hemp
          have hkv0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
          have hother : ∑ u ∈ P.erase v, (Sch u ∩ R).card ≤
              ∑ u ∈ P.erase v, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) :=
            sum_le_sum fun u hu => by have := hpt u (mem_of_mem_erase hu); rw [hR4] at this; split_ifs at this ⊢ <;> omega
          have htot : ∑ u ∈ P, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = 9 := by
            conv_lhs => rw [hP_part]
            rw [sum_union hd_5_34, sum_union hd_34]
            have h1 : ∑ u ∈ P5, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = 3 * P5.card := by
              calc _ = ∑ _u ∈ P5, 3 := sum_congr rfl fun u hu => if_pos hu
                _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
            have h2 : ∑ u ∈ P3, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = 1 * P3.card := by
              calc _ = ∑ _u ∈ P3, 1 := sum_congr rfl fun u hu => by rw [if_neg (disjoint_left.mp hP53_disj.symm hu), if_pos hu]
                _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
            have h3 : ∑ u ∈ P4, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = 2 * P4.card := by
              calc _ = ∑ _u ∈ P4, 2 := sum_congr rfl fun u hu => by
                    rw [if_neg (disjoint_left.mp hd_5_34.symm (mem_union_right _ hu)), if_neg (disjoint_left.mp hd_34.symm hu)]
                _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
            omega
          rw [← add_sum_erase P _ hv] at hsumR_lb htot
          have : 1 ≤ (if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2) := by split_ifs <;> omega
          omega
        have hall_Rc : P ⊆ P.filter fun v => colOf v ∈ Finset.univ \ R := fun v hv => by
          have h0 := (sum_eq_zero_iff.mp hforb_0) v hv
          rw [if_pos (hall_ne v hv)] at h0
          have hnotR : colOf v ∉ R := fun hr => by
            have := card_pos.mpr ⟨colOf v, mem_inter.mpr ⟨hcol_forb v hv, hr⟩⟩; omega
          exact mem_filter.mpr ⟨hv, mem_sdiff.mpr ⟨mem_univ _, hnotR⟩⟩
        have hRc2 : (Finset.univ \ R).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR4]
        have := (card_le_card hall_Rc).trans (hcol_biU (Finset.univ \ R)); omega
      · -- P5.card = 1 => every v in P has (forbid v).card = 2!
        have hP5_1 : P5.card = 1 := by omega
        have hall_f2 := hP5_forb2 hP5_1
        have hRc2 : (Finset.univ \ R).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hR4]
        obtain ⟨c1, c2, hc12_ne, hRc_eq⟩ := card_eq_two.mp hRc2
        -- At least 3 vertices in P have (Sch v cap R).Nonempty AND (forbid v cap R).card = 0!
        -- Wait: count vertices v in P with (Sch v cap R).Nonempty and (forbid v cap R).card = 0:
        -- At most 1 vertex in P can have (Sch v cap R) = ∅ (since ub = 10, sum_R >= 9, removing a vertex drops ub by >= 1, removing 2 drops ub by >= 3 -> <= 7 < 9!),
        -- AND at most 1 vertex can have (forbid v cap R).card >= 1 (since forb_sum <= 1)!
        --Wait: if 1 vertex has (Sch v cap R) = ∅, its cap is >= 1, so sum_R + forb_sum <= 10 - 1 = 9 => forb_sum = 0!
        -- So AT LEAST P.card - 1 >= 3 vertices of P have (Sch v cap R).Nonempty AND forbid v cap R = ∅!
        -- Every such vertex has forbid v subset univ \ R = {c1, c2} AND |forbid v| = 2 => forbid v = {c1, c2} => 3 <= 2!
        have hP_eq5 : P.card = 5 := by omega
        let Good := P.filter fun v => (Sch v ∩ R).Nonempty ∧ (forbid v ∩ R).card = 0
        have hGood_sub : Good ⊆ P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v := by
          intro v hv
          have hvP := (mem_filter.mp hv).1; have hfR0 := (mem_filter.mp hv).2.2
          have hsub_Rc : forbid v ⊆ Finset.univ \ R := fun c hc =>
            mem_sdiff.mpr ⟨mem_univ c, fun hcR => by
              have := card_pos.mpr ⟨c, mem_inter.mpr ⟨hc, hcR⟩⟩; omega⟩
          have heq_Rc : forbid v = Finset.univ \ R := eq_of_subset_of_card_le hsub_Rc (by rw [hRc2, hall_f2 v hvP])
          rw [hRc_eq] at heq_Rc
          exact mem_filter.mpr ⟨hvP, heq_Rc.symm ▸ mem_insert_self c1 {c2},
            heq_Rc.symm ▸ mem_insert_of_mem (mem_singleton_self c2)⟩
        have hGood_le2 : Good.card ≤ 2 := (card_le_card hGood_sub).trans (hFinter2 c1 c2 hc12_ne)
        -- Yet at most 1 vertex in P \ Good can fail (Sch v cap R).Nonempty OR fail (forbid v cap R).card = 0!
        -- Actually sum over P \ Good of ((if v in P5 then 3 else if v in P3 then 1 else 2) - (Sch v cap R).card) >= (P \ Good).card!
        -- Because if v in P \ Good: either (Sch v cap R) = ∅ (loss >= 1) OR (forbid v cap R).card >= 1 (loss >= 1)!
        have hloss : ∀ v ∈ P \ Good, 1 + (Sch v ∩ R).card ≤
            (if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2) := fun v hv => by
          have hvP := (mem_sdiff.mp hv).1; have hvnotG := (mem_sdiff.mp hv).2
          have h1 := hpt v hvP; rw [hR4] at h1
          by_cases hne : (Sch v ∩ R).Nonempty
          · rw [if_pos hne] at h1
            have hfpos : 1 ≤ (forbid v ∩ R).card := by
              by_contra h0; exact hvnotG (mem_filter.mpr ⟨hvP, hne, by omega⟩)
            split_ifs at h1 ⊢ <;> omega
          · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; split_ifs <;> omega
        have hsum_loss : (P \ Good).card + ∑ v ∈ P, (Sch v ∩ R).card ≤
            P5.card * 3 + P3.card * 1 + P4.card * 2 := by
          have h1 : ∑ v ∈ P \ Good, (1 + (Sch v ∩ R).card) ≤
              ∑ v ∈ P \ Good, (if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2) := sum_le_sum hloss
          have h2 : ∑ v ∈ Good, (Sch v ∩ R).card ≤
              ∑ v ∈ Good, (if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2) :=
            sum_le_sum fun v hv => by have := hpt v (mem_filter.mp hv).1; rw [hR4] at this; split_ifs at this ⊢ <;> omega
          have htot : ∑ v ∈ P, (if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2) =
              P5.card * 3 + P3.card * 1 + P4.card * 2 := by
            conv_lhs => rw [hP_part]
            rw [sum_union hd_5_34, sum_union hd_34]
            have ha : ∑ u ∈ P5, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = P5.card * 3 := by
              calc _ = ∑ _u ∈ P5, 3 := sum_congr rfl fun u hu => if_pos hu
                _ = _ := by rw [sum_const, smul_eq_mul]
            have hb : ∑ u ∈ P3, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = P3.card * 1 := by
              calc _ = ∑ _u ∈ P3, 1 := sum_congr rfl fun u hu => by rw [if_neg (disjoint_left.mp hP53_disj.symm hu), if_pos hu]
                _ = _ := by rw [sum_const, smul_eq_mul]
            have hc : ∑ u ∈ P4, (if u ∈ P5 then 3 else if u ∈ P3 then 1 else 2) = P4.card * 2 := by
              calc _ = ∑ _u ∈ P4, 2 := sum_congr rfl fun u hu => by
                    rw [if_neg (disjoint_left.mp hd_5_34.symm (mem_union_right _ hu)), if_neg (disjoint_left.mp hd_34.symm hu)]
                _ = _ := by rw [sum_const, smul_eq_mul]
            omega
          have hsp_P : (P \ Good) ∪ Good = P := sdiff_union_of_subset (filter_subset _ _)
          have hdisj_G : Disjoint (P \ Good) Good := disjoint_sdiff_self_left
          have hsp1 := sum_union hdisj_G (f := fun v => (Sch v ∩ R).card)
          have hsp2 := sum_union hdisj_G (f := fun v => if v ∈ P5 then 3 else if v ∈ P3 then 1 else 2)
          rw [hsp_P] at hsp1 hsp2
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
          omega
        have hPG_ge3 : 3 ≤ (P \ Good).card := by
          have hGsub : Good ⊆ P := filter_subset _ _
          rw [card_sdiff_of_subset hGsub]; omega
        omega

/-- Outcome A subcase `sum_rem <= 16` (`|P| <= 5`, NOT `(n1 = 4, n2 = 1)`):
global balanced schedule + optional 1-swap `(s, w1)` + antitone `(load=3, s not in, N1=empty)` sort! -/
lemma outcomeA_close_sum16 (L L3 : Finset (Finset (Fin 13)))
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
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (t0 : (Finset (Fin 13))) (ht0 : t0 ∈ T)
    (f : ↑(T.erase t0) ≃ Fin 6) (hf : ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_cov : ∀ A : ↑L3, A.1 ⊆ S (c3 A))
    (hS_eq : ∀ c : Fin 6, S c.castSucc = H.starTri c ∪ (f.symm c).1)
    (hS_t0 : S (Fin.last 6) = t0)
    (hS_v0 : ∀ c : Fin 6, H.v0 ∈ S c.castSucc)
    (hS_card : ∀ c : Fin 6, (S c.castSucc).card ≤ 6)
    (hS_t0_card : (S (Fin.last 6)).card = 3)
    (hS_inter_P : ∀ c1 c2 : Fin 6, c1 ≠ c2 →
      ((S c1.castSucc ∩ S c2.castSucc).filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 2)
    (hP_le5 : (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2).card ≤ 5)
    (hN1_le4 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 4)
    (hnot41 : ¬ ((Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 4 ∧
        (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card = 1))
    (ht0_cap : (t0 ∩ (Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2)).card ≤ 1) :
    False := by
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by rw [hT_def] at ht; exact (mem_filter.mp ht).2
  have hP_disj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hP_un : P = N1 ∪ N2 := by
    ext v; simp only [P, N1, N2, mem_union, mem_filter, mem_univ, true_and]
    have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
    omega
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have hP_ne_v0 : ∀ v ∈ P, v ≠ H.v0 := fun v hv h => by
    have hle2 := (mem_filter.mp hv).2
    have hd6 : d3 H.v0 = 6 := by rw [hd3_def H.v0, hL3]; exact H.d3_v0_eq_six
    rw [h] at hle2; omega
  have hN1_notT : ∀ v ∈ N1, ∀ t ∈ T, v ∉ t := by
    intro v hv t ht hvt
    have hvne := hP_ne_v0 v (hP_un ▸ mem_union_left _ hv)
    have hsub : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
      · rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨hT_L3 t ht, hvt⟩
    have hne : H.starTri (H.colOf v) ≠ t := fun h => hT_nv0 t ht (h ▸ H.hstar_v0 _)
    have hge2 := (by rw [card_pair hne] : ({H.starTri (H.colOf v), t} : Finset (Finset (Fin 13))).card = 2) ▸ card_le_card hsub
    rw [← hd3_def v] at hge2; have := (mem_filter.mp hv).2; omega
  -- Pick tight vertex s and A6 subset P \ t0 of card min 4 (P \ t0).card containing N1 and (s if s in P \ t0)!
  let Pt0 := P \ t0
  have hN1_sub_Pt0 : N1 ⊆ Pt0 := fun v hv => mem_sdiff.mpr ⟨hP_un ▸ mem_union_left _ hv, hN1_notT v hv t0 ht0⟩
  let s : Fin 13 :=
    if h1 : N1.Nonempty then h1.choose
    else if h2 : Pt0.Nonempty then h2.choose
    else if h3 : P.Nonempty then h3.choose
    else H.v0
  have hs_N1_of : N1.Nonempty → s ∈ N1 := fun h1 => by dsimp only [s]; rw [dif_pos h1]; exact h1.choose_spec
  have hs_Pt0_of : Pt0.Nonempty → s ∈ Pt0 := fun h2 => by
    dsimp only [s]; by_cases h1 : N1.Nonempty
    · rw [dif_pos h1]; exact hN1_sub_Pt0 h1.choose_spec
    · rw [dif_neg h1, dif_pos h2]; exact h2.choose_spec
  have hs_P_of : P.Nonempty → s ∈ P := fun h3 => by
    dsimp only [s]; by_cases h1 : N1.Nonempty
    · rw [dif_pos h1]; exact hP_un ▸ mem_union_left _ h1.choose_spec
    · by_cases h2 : Pt0.Nonempty
      · rw [dif_neg h1, dif_pos h2]; exact (mem_sdiff.mp h2.choose_spec).1
      · rw [dif_neg h1, dif_neg h2, dif_pos h3]; exact h3.choose_spec
  -- Build A6 subset Pt0 of card min 4 Pt0.card containing N1 and (if Pt0.Nonempty then {s} else ∅)!
  let Base6 : Finset (Fin 13) := if Pt0.Nonempty then insert s N1 else N1
  have hBase6_sub : Base6 ⊆ Pt0 := by
    dsimp only [Base6]; split_ifs with hne
    · exact insert_subset (hs_Pt0_of hne) hN1_sub_Pt0
    · exact hN1_sub_Pt0
  have hBase6_le4 : Base6.card ≤ min 4 Pt0.card := by
    refine le_min ?_ (card_le_card hBase6_sub)
    dsimp only [Base6]; split_ifs with hne
    · by_cases h1 : N1.Nonempty
      · rw [insert_eq_of_mem (hs_N1_of h1)]; exact hN1_le4
      · rw [not_nonempty_iff_eq_empty.mp h1, insert_empty_eq, card_singleton]; omega
    · exact hN1_le4
  have hex_A6 : ∃ A6 : Finset (Fin 13), Base6 ⊆ A6 ∧ A6 ⊆ Pt0 ∧ A6.card = min 4 Pt0.card := by
    have hrem : min 4 Pt0.card - Base6.card ≤ (Pt0 \ Base6).card := by
      rw [card_sdiff_of_subset hBase6_sub]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := exists_subset_card_eq hrem
    refine ⟨Base6 ∪ E, subset_union_left, union_subset hBase6_sub (hE_sub.trans sdiff_subset), ?_⟩
    have hd : Disjoint Base6 E := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hE_sub h2)).2 h1
    rw [card_union_of_disjoint hd, hE_card]; omega
  obtain ⟨A6, hBase6_A6, hA6_Pt0, hA6_card⟩ := hex_A6
  have hN1_A6 : N1 ⊆ A6 := (by dsimp only [Base6]; split_ifs; exact subset_insert _ _; exact Subset.rfl : N1 ⊆ Base6).trans hBase6_A6
  have hs_A6_of : Pt0.Nonempty → s ∈ A6 := fun hne => hBase6_A6 (by dsimp only [Base6]; rw [if_pos hne]; exact mem_insert_self _ _)
  have hA6_sub_P : A6 ⊆ P := hA6_Pt0.trans sdiff_subset
  have hP_sdiff_A6_le1 : (P \ A6).card ≤ 1 := by
    have hPt0_card : Pt0.card + (t0 ∩ P).card = P.card := by
      have heq : t0 ∩ P = P ∩ t0 := inter_comm _ _
      rw [heq]; exact card_sdiff_add_card_inter P t0
    rw [card_sdiff_of_subset hA6_sub_P, hA6_card]
    change P.card ≤ 5 at hP_le5; change (t0 ∩ P).card ≤ 1 at ht0_cap
    omega
  -- Define need, need_rem, forbid on Fin 6!
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
  let need_rem : Fin 13 → ℕ := fun v => need v - (if v ∈ A6 then 1 else 0)
  let forbid : Fin 13 → Finset (Fin 6) := fun v => Finset.univ.filter fun c : Fin 6 => v ∈ S c.castSucc
  have hcol_forb : ∀ v ∈ P, H.colOf v ∈ forbid v := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, by rw [hS_eq]; exact mem_union_left _ (H.hcol_mem v (hP_ne_v0 v hv))⟩
  have hN1_forb : ∀ v ∈ N1, forbid v = {H.colOf v} := fun v hv => by
    ext c; simp only [forbid, mem_filter, mem_univ, true_and, mem_singleton, hS_eq, mem_union]
    constructor
    · rintro (hs | ht)
      · exact (H.hcol_unique v (hP_ne_v0 v (hP_un ▸ mem_union_left _ hv)) c hs).symm
      · exact absurd ht (hN1_notT v hv _ (mem_of_mem_erase (f.symm c).2))
    · rintro rfl; exact Or.inl (H.hcol_mem v (hP_ne_v0 v (hP_un ▸ mem_union_left _ hv)))
  -- For v in P: |forbid v| = 1 if (d3 v = 1 or v in t0), and |forbid v| = 2 if (d3 v = 2 and v not in t0)!
  have hforb_t0 : ∀ v ∈ P, v ∈ t0 → forbid v = {H.colOf v} := by
    intro v hv hvt0
    have hvne := hP_ne_v0 v hv
    have hle2 := (mem_filter.mp hv).2
    ext c; simp only [forbid, mem_filter, mem_univ, true_and, mem_singleton, hS_eq, mem_union]
    constructor
    · rintro (hs | ht)
      · exact (H.hcol_unique v hvne c hs).symm
      · exfalso
        have hsub3 : ({H.starTri (H.colOf v), t0, (f.symm c).1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro b hb; rcases mem_insert.mp hb with rfl | hb'
          · exact mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
          · rcases mem_insert.mp hb' with hbt | hb''
            · rw [hbt]; exact mem_filter.mpr ⟨hT_L3 t0 ht0, hvt0⟩
            · rw [mem_singleton.mp hb'']; exact mem_filter.mpr ⟨hT_L3 _ (mem_of_mem_erase (f.symm c).2), ht⟩
        have hne1 : H.starTri (H.colOf v) ≠ t0 := fun h => hT_nv0 t0 ht0 (h ▸ H.hstar_v0 _)
        have hne2 : H.starTri (H.colOf v) ≠ (f.symm c).1 := fun h => hT_nv0 _ (mem_of_mem_erase (f.symm c).2) (h ▸ H.hstar_v0 _)
        have hne3 : t0 ≠ (f.symm c).1 := (mem_erase.mp (f.symm c).2).1.symm
        have h3 : ({H.starTri (H.colOf v), t0, (f.symm c).1} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
        have := h3 ▸ card_le_card hsub3; rw [← hd3_def v] at this; omega
    · rintro rfl; exact Or.inl (H.hcol_mem v hvne)
  have hforb_d2_nott0 : ∀ v ∈ N2, v ∉ t0 → (forbid v).card = 2 := by
    intro v hv hvnt0
    have hvP : v ∈ P := hP_un ▸ mem_union_right _ hv
    have hvne := hP_ne_v0 v hvP; have hvd2 := (mem_filter.mp hv).2
    -- Since d3 v = 2 and v is in starTri(colOf v), there is a unique t_v in T.erase t0 with v in t_v!
    have hst_mem : H.starTri (H.colOf v) ∈ L3.filter fun b => v ∈ b :=
      mem_filter.mpr ⟨hL3.symm ▸ H.hstar_mem _, H.hcol_mem v hvne⟩
    have hcard_er : ((L3.filter fun b => v ∈ b).erase (H.starTri (H.colOf v))).card = 1 := by
      rw [card_erase_of_mem hst_mem, ← hd3_def v, hvd2]
    obtain ⟨tv, htv_eq⟩ := card_eq_one.mp hcard_er
    have htv_mem : tv ∈ (L3.filter fun b => v ∈ b).erase (H.starTri (H.colOf v)) := htv_eq ▸ mem_singleton_self tv
    have htv_ne_st : tv ≠ H.starTri (H.colOf v) := (mem_erase.mp htv_mem).1
    have htv_L3 : tv ∈ L3 := (mem_filter.mp (mem_of_mem_erase htv_mem)).1
    have htv_v : v ∈ tv := (mem_filter.mp (mem_of_mem_erase htv_mem)).2
    have htv_nv0 : H.v0 ∉ tv := fun hv0 => by
      obtain ⟨c, rfl⟩ := H.hstar_all tv (hL3 ▸ htv_L3) hv0
      exact htv_ne_st (by rw [H.hcol_unique v hvne c htv_v])
    have htv_T : tv ∈ T := hT_def.symm ▸ mem_filter.mpr ⟨htv_L3, htv_nv0⟩
    have htv_er : tv ∈ T.erase t0 := mem_erase.mpr ⟨fun h => hvnt0 (h ▸ htv_v), htv_T⟩
    let c2 := f ⟨tv, htv_er⟩
    have hc_ne : H.colOf v ≠ c2 := fun h => by
      have hdisj := (H.disjoint_starTri_iff tv htv_nv0 c2).mpr (hf ⟨tv, htv_er⟩)
      exact disjoint_left.mp hdisj htv_v (h ▸ H.hcol_mem v hvne)
    have hforb_eq : forbid v = {H.colOf v, c2} := by
      ext c; simp only [forbid, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hS_eq, mem_union]
      constructor
      · rintro (hs | ht)
        · exact Or.inl (H.hcol_unique v hvne c hs).symm
        · right
          have hmem_er : (f.symm c).1 ∈ (L3.filter fun b => v ∈ b).erase (H.starTri (H.colOf v)) :=
            mem_erase.mpr ⟨fun h => hT_nv0 _ (mem_of_mem_erase (f.symm c).2) (h ▸ H.hstar_v0 _),
              mem_filter.mpr ⟨hT_L3 _ (mem_of_mem_erase (f.symm c).2), ht⟩⟩
          rw [htv_eq, mem_singleton] at hmem_er
          have hsub_eq : f.symm c = ⟨tv, htv_er⟩ := Subtype.ext hmem_er
          calc c = f (f.symm c) := (f.apply_symm_apply c).symm
            _ = f ⟨tv, htv_er⟩ := congrArg f hsub_eq
      · rintro (rfl | rfl)
        · exact Or.inl (H.hcol_mem v hvne)
        · right; have : (f.symm c2).1 = tv := congrArg Subtype.val (f.symm_apply_apply ⟨tv, htv_er⟩)
          rw [this]; exact htv_v
    rw [hforb_eq, card_pair hc_ne]
  have hforb_le_d3 : ∀ v ∈ P, (forbid v).card ≤ d3 v := fun v hv => by
    rw [hP_un, mem_union] at hv
    rcases hv with hv1 | hv2
    · rw [hN1_forb v hv1, card_singleton, (mem_filter.mp hv1).2]
    · by_cases hvt0 : v ∈ t0
      · rw [hforb_t0 v (hP_un ▸ mem_union_right _ hv2) hvt0, card_singleton, (mem_filter.mp hv2).2]; omega
      · rw [hforb_d2_nott0 v hv2 hvt0, (mem_filter.mp hv2).2]
  have hnf_le5 : ∀ v ∈ P, need_rem v + (forbid v).card ≤ 5 := fun v hv => by
    have hfd := hforb_le_d3 v hv
    rw [hP_un, mem_union] at hv
    rcases hv with hv1 | hv2
    · have hd1 := (mem_filter.mp hv1).2
      have hvA6 := hN1_A6 hv1
      dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvA6, hd1]; split_ifs <;> omega
    · have hd2 := (mem_filter.mp hv2).2
      dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]; split_ifs <;> omega
  have hfeas : ∀ v : Fin 13, need_rem v + (forbid v).card ≤ 6 := fun v => by
    by_cases hv : v ∈ P
    · exact (hnf_le5 v hv).trans (by omega)
    · have hgt2 : ¬ d3 v ≤ 2 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
      have h0 : need_rem v = 0 := by dsimp only [need_rem, need]; rw [if_neg hgt2]; omega
      have hle6 : (forbid v).card ≤ 6 := (card_le_univ _).trans (by rw [Fintype.card_fin])
      omega
  have hact_sub : ∀ v : Fin 13, 0 < need_rem v → v ∈ P := fun v hpos => by
    by_contra hnot; have hgt2 : ¬ d3 v ≤ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
    dsimp only [need_rem, need] at hpos; rw [if_neg hgt2] at hpos; omega
  -- Exact sum formula for need_rem!
  have hsum_rem_eq : ∑ v : Fin 13, need_rem v + A6.card + (if P.Nonempty then 1 else 0) = 5 * N1.card + 3 * N2.card := by
    have hsp : ∑ v : Fin 13, need_rem v = ∑ v ∈ P, need_rem v := by
      rw [← sum_filter_add_sum_filter_not Finset.univ (· ∈ P)]
      have h1 : Finset.univ.filter (· ∈ P) = P := by ext v; simp
      have h0 : ∑ v ∈ Finset.univ.filter (· ∉ P), need_rem v = 0 := sum_eq_zero fun v hv => by
        by_contra hne0; exact (mem_filter.mp hv).2 (hact_sub v (by omega))
      rw [h1, h0, add_zero]
    rw [hsp]
    by_cases hPne : P.Nonempty
    · rw [if_pos hPne]
      have hsP := hs_P_of hPne
      have hpt : ∀ v ∈ P, need_rem v + (if v ∈ A6 then 1 else 0) + (if v = s then 1 else 0) =
          if d3 v = 1 then 5 else 3 := fun v hv => by
        have hle2 := (mem_filter.mp hv).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        dsimp only [need_rem, need]; rw [if_pos hle2]
        by_cases h1 : d3 v = 1
        · rw [if_pos h1, h1]
          by_cases hA : v ∈ A6
          · rw [if_pos hA]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]]
          · rw [if_neg hA]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]]
        · have h2 : d3 v = 2 := by omega
          rw [if_neg h1, h2]
          by_cases hA : v ∈ A6
          · rw [if_pos hA]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]]
          · rw [if_neg hA]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]]
      have h1 : ∑ v ∈ P, (need_rem v + (if v ∈ A6 then 1 else 0) + (if v = s then 1 else 0)) =
          ∑ v ∈ P, need_rem v + A6.card + 1 := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hA6_sub_P,
            sum_const, smul_eq_mul, mul_one, sum_ite_eq' P s (fun _ => 1), if_pos hsP]
      have h2 : ∑ v ∈ P, (if d3 v = 1 then 5 else 3) = 5 * N1.card + 3 * N2.card := by
        rw [hP_un, sum_union hP_disj]
        have s1 : ∑ v ∈ N1, (if d3 v = 1 then 5 else 3) = 5 * N1.card := by
          calc _ = ∑ _v ∈ N1, 5 := sum_congr rfl fun v hv => if_pos (mem_filter.mp hv).2
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have s2 : ∑ v ∈ N2, (if d3 v = 1 then 5 else 3) = 3 * N2.card := by
          calc _ = ∑ _v ∈ N2, 3 := sum_congr rfl fun v hv => if_neg (by have := (mem_filter.mp hv).2; omega)
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      rw [← h1, sum_congr rfl hpt, h2]
    · rw [if_neg hPne, not_nonempty_iff_eq_empty.mp hPne, sum_empty]
      have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
      have hA0 : A6.card = 0 := by have := card_le_card hA6_sub_P; omega
      omega
  have hsum16 : ∑ v : Fin 13, need_rem v ≤ 16 := by
    change P.card ≤ 5 at hP_le5; change N1.card ≤ 4 at hN1_le4
    change ¬ (N1.card = 4 ∧ N2.card = 1) at hnot41
    have hA6_ge : P.card - 1 ≤ A6.card := by have := card_sdiff_of_subset hA6_sub_P; omega
    by_cases hPne : P.Nonempty
    · rw [if_pos hPne] at hsum_rem_eq
      have hPpos : 1 ≤ P.card := card_pos.mpr hPne
      by_cases h4 : N1.card = 4
      · have hN2_0 : N2.card = 0 := by omega
        have hP4 : P.card = 4 := by omega
        have hA6_4 : A6.card = 4 := by
          have := card_le_card hN1_A6; have := card_le_card hA6_sub_P; omega
        omega
      · omega
    · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
      rw [if_neg hPne] at hsum_rem_eq; omega
  -- Helper: P.filter (need_rem v + |forbid v| = 5) <= (N1.erase s) union (P \ A6) => card <= 3!
  have hP5_sub : (P.filter fun v => need_rem v + (forbid v).card = 5) ⊆ (N1.erase s) ∪ (P \ A6) := by
    intro v hv
    have hvP := (mem_filter.mp hv).1; have h5 := (mem_filter.mp hv).2
    have hfd := hforb_le_d3 v hvP
    rw [hP_un, mem_union] at hvP
    rcases hvP with hv1 | hv2
    · refine mem_union_left _ (mem_erase.mpr ⟨fun hvs => ?_, hv1⟩)
      have hd1 := (mem_filter.mp hv1).2; have hvA6 := hN1_A6 hv1
      dsimp only [need_rem, need] at h5; rw [if_pos (by omega), if_pos hvA6, if_pos hvs, hd1] at h5; omega
    · refine mem_union_right _ (mem_sdiff.mpr ⟨hP_un ▸ mem_union_right _ hv2, fun hvA6 => ?_⟩)
      have hd2 := (mem_filter.mp hv2).2
      dsimp only [need_rem, need] at h5; rw [if_pos (by omega), if_pos hvA6, hd2] at h5; split_ifs at h5 <;> omega
  have hnf5_le3 : (P.filter fun v => need_rem v + (forbid v).card = 5).card ≤ 3 := by
    change P.card ≤ 5 at hP_le5; change N1.card ≤ 4 at hN1_le4
    change ¬ (N1.card = 4 ∧ N2.card = 1) at hnot41
    have h1 := (card_le_card hP5_sub).trans (card_union_le _ _)
    by_cases h4 : N1.card = 4
    · have hN2_0 : N2.card = 0 := by omega
      have hP4 : P.card = 4 := by omega
      have hA6_4 : A6.card = 4 := by have := card_le_card hN1_A6; have := card_le_card hA6_sub_P; omega
      have hsN1 := hs_N1_of (card_pos.mp (by omega))
      rw [card_erase_of_mem hsN1, card_sdiff_of_subset hA6_sub_P] at h1; omega
    · by_cases h1ne : N1.Nonempty
      · rw [card_erase_of_mem (hs_N1_of h1ne)] at h1; omega
      · rw [not_nonempty_iff_eq_empty.mp h1ne, erase_empty, card_empty] at h1; omega
  have hsum16_n1 : ∑ v : Fin 13, need_rem v = 16 → N1.card = 3 ∧ ∀ v ∈ N1, 0 < need_rem v := by
    intro h16
    change P.card ≤ 5 at hP_le5; change N1.card ≤ 4 at hN1_le4
    change ¬ (N1.card = 4 ∧ N2.card = 1) at hnot41
    have hA6_ge : P.card - 1 ≤ A6.card := by have := card_sdiff_of_subset hA6_sub_P; omega
    have hN1_3 : N1.card = 3 := by
      by_cases hPne : P.Nonempty
      · rw [if_pos hPne] at hsum_rem_eq
        by_cases h4 : N1.card = 4
        · have hN2_0 : N2.card = 0 := by omega
          have hA6_4 : A6.card = 4 := by have := card_le_card hN1_A6; have := card_le_card hA6_sub_P; omega
          omega
        · omega
      · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
        rw [if_neg hPne] at hsum_rem_eq; omega
    refine ⟨hN1_3, fun v hv => ?_⟩
    have hd1 := (mem_filter.mp hv).2; have hvA6 := hN1_A6 hv
    dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hvA6, hd1]; split_ifs <;> omega
  have hcol_le2 : ∀ c : Fin 6, (P.filter fun v => H.colOf v = c).card ≤ 2 := fun c => by
    have hsub : (P.filter fun v => H.colOf v = c) ⊆ (H.starTri c).erase H.v0 := fun v hv =>
      mem_erase.mpr ⟨hP_ne_v0 v (mem_filter.mp hv).1, (mem_filter.mp hv).2 ▸ H.hcol_mem v (hP_ne_v0 v (mem_filter.mp hv).1)⟩
    have h1 := (mem_filter.mp (H.hstar_mem c)).2; have h2 := hb3 _ (mem_filter.mp (H.hstar_mem c)).1
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (H.hstar_v0 c)]; omega)
  -- Run global balanced schedule on Fin 6!
  obtain ⟨Sch0, _, hSch0_c, hSch0_d, _, hcut0⟩ := exists_global_balanced_schedule forbid need_rem hfeas
  have hload0_both := outcomeA_load_le3 Sch0 forbid P N1 need_rem H.colOf
    hSch0_c hSch0_d hact_sub hP_le5 (fun v hv => hP_un ▸ mem_union_left _ hv)
    hcol_forb hN1_forb hcol_le2 hsum16 hnf_le5 hnf5_le3 hsum16_n1 hcut0
    (fun h0 => by
      change P.card ≤ 5 at hP_le5
      have hA6_ge : P.card - 1 ≤ A6.card := by have := card_sdiff_of_subset hA6_sub_P; omega
      by_cases hPne : P.Nonempty
      · rw [if_pos hPne] at hsum_rem_eq; omega
      · have hP0 : P.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hPne, card_empty]
        rw [if_neg hPne] at hsum_rem_eq; omega)
    (fun h0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hsub : (P.filter fun v => need_rem v + (forbid v).card = 5) ⊆ P \ A6 := by
          have h1 := hP5_sub; rw [card_eq_zero.mp h0, erase_empty, empty_union] at h1; exact h1
        exact (card_le_card hsub).trans hP_sdiff_A6_le1
      · by_cases hPne : P.Nonempty
        · rw [if_pos hPne]
          have hsP := hs_P_of hPne
          have hsd2 : d3 s = 2 := by
            have := hP_un ▸ hsP; rw [card_eq_zero.mp h0, empty_union] at this; exact (mem_filter.mp this).2
          have hs3 : need_rem s + (forbid s).card ≤ 3 := by
            by_cases hPt0 : Pt0.Nonempty
            · have hsA6 := hs_A6_of hPt0; have hfd := hforb_le_d3 s hsP
              dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hsA6, if_pos rfl, hsd2]; omega
            · have hst0 : s ∈ t0 := by
                by_contra hnot; exact hPt0 ⟨s, mem_sdiff.mpr ⟨hsP, hnot⟩⟩
              have hf1 : (forbid s).card = 1 := by rw [hforb_t0 s hsP hst0, card_singleton]
              dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos rfl, hsd2]; split_ifs <;> omega
          exact card_pos.mpr ⟨s, mem_filter.mpr ⟨hsP, hs3⟩⟩
        · rw [if_neg hPne]; exact Nat.zero_le _
      · intro hP5_1 v hv
        have hsub : (P.filter fun u => need_rem u + (forbid u).card = 5) ⊆ P \ A6 := by
          have h1 := hP5_sub; rw [card_eq_zero.mp h0, erase_empty, empty_union] at h1; exact h1
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (P.filter fun u => need_rem u + (forbid u).card = 5).card)
        have huP := (mem_filter.mp hu).1; have hu5 := (mem_filter.mp hu).2
        have hunotA6 := (mem_sdiff.mp (hsub hu)).2
        have hu_nott0 : u ∉ t0 := fun hut0 => by
          have hf1 : (forbid u).card = 1 := by rw [hforb_t0 u huP hut0, card_singleton]
          have hud2 : d3 u = 2 := by
            have := hP_un ▸ huP; rw [card_eq_zero.mp h0, empty_union] at this; exact (mem_filter.mp this).2
          dsimp only [need_rem, need] at hu5; rw [if_pos (by omega), hud2] at hu5; split_ifs at hu5 <;> omega
        have ht0_emp : t0 ∩ P = ∅ := by
          -- u in Pt0 \ A6 => Pt0.card >= A6.card + 1 => A6.card = 4 and Pt0.card >= 5 => P.card = 5 and t0 cap P = ∅!
          have huPt0 : u ∈ Pt0 := mem_sdiff.mpr ⟨huP, hu_nott0⟩
          have hPt0_gt : A6.card < Pt0.card := by
            have h1 : insert u A6 ⊆ Pt0 := insert_subset huPt0 hA6_Pt0
            have := card_le_card h1; rw [card_insert_of_notMem hunotA6] at this; omega
          have hPt0_5 : Pt0.card = 5 := by
            have hle : Pt0.card ≤ P.card := card_le_card sdiff_subset
            change P.card ≤ 5 at hP_le5; omega
          have hsp := card_sdiff_add_card_inter P t0
          have heq : t0 ∩ P = P ∩ t0 := inter_comm _ _
          rw [heq]; apply card_eq_zero.mp; change Pt0.card + (P ∩ t0).card = P.card at hsp; change P.card ≤ 5 at hP_le5; omega
        have hv_nott0 : v ∉ t0 := fun hvt0 => notMem_empty v (ht0_emp ▸ mem_inter.mpr ⟨hvt0, hv⟩)
        have hvN2 : v ∈ N2 := by have := hP_un ▸ hv; rw [card_eq_zero.mp h0, empty_union] at this; exact this
        exact hforb_d2_nott0 v hvN2 hv_nott0
      · intro c1 c2 hne
        have heq : (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v) =
            (S c1.castSucc ∩ S c2.castSucc).filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2 := by
          ext v; simp only [P, forbid, mem_filter, mem_univ, true_and, mem_inter, ← hd3_def v]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
        rw [heq]; exact hS_inter_P c1 c2 hne)
  have hload0_le3 := hload0_both.1
  have hload0_n0_le2 := hload0_both.2
  -- Helper: total incidences of N2 in ANY valid schedule Sch is <= 9 when N1.Nonempty!
  have hN2_sum_le9 : N1.Nonempty → ∑ v ∈ N2, need_rem v ≤ 9 := fun hN1_ne => by
    change P.card ≤ 5 at hP_le5
    have hN1_ge1 : 1 ≤ N1.card := card_pos.mpr hN1_ne
    have hN2_le4 : N2.card ≤ 4 := by omega
    have hpt : ∀ v ∈ N2, need_rem v ≤ 2 + (if v ∈ P \ A6 then 1 else 0) := fun v hv => by
      have hd2 := (mem_filter.mp hv).2; have hvP : v ∈ P := hP_un ▸ mem_union_right _ hv
      dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]
      by_cases hA : v ∈ A6
      · rw [if_pos hA, if_neg (fun h => (mem_sdiff.mp h).2 hA)]; split_ifs <;> omega
      · rw [if_neg hA, if_pos (mem_sdiff.mpr ⟨hvP, hA⟩)]; split_ifs <;> omega
    calc ∑ v ∈ N2, need_rem v ≤ ∑ v ∈ N2, (2 + (if v ∈ P \ A6 then 1 else 0)) := sum_le_sum hpt
      _ = 2 * N2.card + (N2 ∩ (P \ A6)).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * 4 + 1 := Nat.add_le_add (by omega) ((card_le_card inter_subset_right).trans hP_sdiff_A6_le1)
      _ = 9 := rfl
  -- Optional 1-swap to guarantee: NO two load-3 colors without N1 are equal AND at most 2 load-3 colors lack N1!
  have hex_Sch : ∃ Sch : Fin 13 → Finset (Fin 6),
      (∀ v, (Sch v).card = need_rem v) ∧
      (∀ v, Disjoint (Sch v) (forbid v)) ∧
      (∀ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
        (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card) ∧
      (N1.Nonempty → ∀ a b : Fin 6, a ≠ b →
        (Finset.univ.filter fun v : Fin 13 => a ∈ Sch v).card = 3 →
        (Finset.univ.filter fun v : Fin 13 => b ∈ Sch v).card = 3 →
        ((Finset.univ.filter fun v : Fin 13 => a ∈ Sch v) ∩ N1).card = 0 →
        ((Finset.univ.filter fun v : Fin 13 => b ∈ Sch v) ∩ N1).card = 0 →
        (Finset.univ.filter fun v : Fin 13 => a ∈ Sch v) ≠
          (Finset.univ.filter fun v : Fin 13 => b ∈ Sch v)) ∧
      (N1.Nonempty →
        (Finset.univ.filter fun c : Fin 6 =>
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
          ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0).card ≤ 2) := by
    -- Helper proving |{load=3, N1=0}| <= 2 for Sch0 (unswapped) via hcut0!
    have hno3_Sch0 : N1.Nonempty →
        (Finset.univ.filter fun c : Fin 6 =>
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3 ∧
          ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v) ∩ N1).card = 0).card ≤ 2 := by
      intro hN1_ne; by_contra hgt2
      let C30 := Finset.univ.filter fun c : Fin 6 =>
        (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 3 ∧
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v) ∩ N1).card = 0
      have hC30_ge3 : 3 ≤ C30.card := by change ¬ C30.card ≤ 2 at hgt2; omega
      have hsN1 := hs_N1_of hN1_ne; have hsd1 := (mem_filter.mp hsN1).2
      have hsA6 := hN1_A6 hsN1
      have hs_nr3 : need_rem s = 3 := by dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hsA6, if_pos rfl, hsd1]
      have hC30_disj_s : Disjoint C30 (Sch0 s) := disjoint_left.mpr fun c hc hcs => by
        have hm0 := (mem_filter.mp hc).2.2
        have : 0 < ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v) ∩ N1).card :=
          card_pos.mpr ⟨s, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ s, hcs⟩, hsN1⟩⟩
        omega
      have hC30_3 : C30.card = 3 := by
        have hle := card_le_univ (C30 ∪ Sch0 s)
        rw [card_union_of_disjoint hC30_disj_s, hSch0_c s, hs_nr3, Fintype.card_fin] at hle; omega
      have hun_eq : C30 ∪ Sch0 s = Finset.univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hC30_disj_s, hC30_3, hSch0_c s, hs_nr3, card_univ, Fintype.card_fin])
      -- Every vertex in A0_c (c in C30) is in N2! So sum_{c in C30} load = 9 <= sum_{v in N2} (Sch0 v cap C30).card <= 9!
      have hsum_C30 : ∑ c ∈ C30, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card = 9 := by
        calc _ = ∑ _c ∈ C30, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2.1
          _ = 9 := by rw [sum_const, smul_eq_mul, hC30_3]
      have hsum_N2_C30 : ∑ v ∈ N2, (Sch0 v ∩ C30).card = 9 := by
        have h1 : ∑ v : Fin 13, (Sch0 v ∩ C30).card = 9 := by rw [← sum_load_over_sub, hsum_C30]
        have h2 : ∑ v : Fin 13, (Sch0 v ∩ C30).card = ∑ v ∈ N2, (Sch0 v ∩ C30).card := by
          rw [← sum_filter_add_sum_filter_not Finset.univ (· ∈ N2)]
          have ha : Finset.univ.filter (· ∈ N2) = N2 := by ext v; simp
          have hb : ∑ v ∈ Finset.univ.filter (· ∉ N2), (Sch0 v ∩ C30).card = 0 := sum_eq_zero fun v hv => by
            by_contra hne0
            obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (Sch0 v ∩ C30).card)
            have hcS := (mem_inter.mp hc).1; have hcC := (mem_inter.mp hc).2
            have hvP := hact_sub v (by rw [← hSch0_c v]; exact card_pos.mpr ⟨c, hcS⟩)
            rw [hP_un, mem_union] at hvP
            rcases hvP with hv1 | hv2
            · have hm0 := (mem_filter.mp hcC).2.2
              have : 0 < ((Finset.univ.filter fun u : Fin 13 => c ∈ Sch0 u) ∩ N1).card :=
                card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hv1⟩⟩
              omega
            · exact (mem_filter.mp hv).2 hv2
          rw [ha, hb, add_zero]
        omega
      -- Thus EVERY v in N2 has Sch0 v subset C30 (since sum_{v in N2} (Sch0 v cap C30).card = 9 >= sum_{v in N2} need_rem v)!
      have hN2_sub_C30 : ∀ v ∈ N2, Sch0 v ⊆ C30 := by
        intro v hv
        have hle_tot := hN2_sum_le9 hN1_ne
        have hpt : ∀ u ∈ N2, (Sch0 u ∩ C30).card ≤ need_rem u := fun u _ => by
          rw [← hSch0_c u]; exact card_le_card inter_subset_left
        have heq_v : (Sch0 v ∩ C30).card = need_rem v := by
          by_contra hne
          have hlt : (Sch0 v ∩ C30).card < need_rem v := lt_of_le_of_ne (hpt v hv) hne
          have hsum_lt : ∑ u ∈ N2, (Sch0 u ∩ C30).card < ∑ u ∈ N2, need_rem u := by
            rw [← add_sum_erase N2 _ hv, ← add_sum_erase N2 _ hv]
            have hrest : ∑ u ∈ N2.erase v, (Sch0 u ∩ C30).card ≤ ∑ u ∈ N2.erase v, need_rem u :=
              sum_le_sum fun u hu => hpt u (mem_of_mem_erase hu)
            omega
          omega
        have hsub : Sch0 v ∩ C30 ⊆ Sch0 v := inter_subset_left
        have heq := eq_of_subset_of_card_le hsub (by rw [hSch0_c v, heq_v])
        rw [← heq]; exact inter_subset_right
      -- Also N2.card = 4 (since 9 <= 2*N2 + 1) => N1.card = 1 => N1 = {s}!
      have hN1_1 : N1.card = 1 := by
        have hle9 := hN2_sum_le9 hN1_ne
        change P.card ≤ 5 at hP_le5
        have hN2_4 : N2.card = 4 := by
          by_contra hne4
          have hN2_le3 : N2.card ≤ 3 := by have : 1 ≤ N1.card := card_pos.mpr hN1_ne; omega
          have hsum7 : ∑ v ∈ N2, need_rem v ≤ 7 := by
            have hpt : ∀ v ∈ N2, need_rem v ≤ 2 + (if v ∈ P \ A6 then 1 else 0) := fun v hv => by
              have hd2 := (mem_filter.mp hv).2; have hvP : v ∈ P := hP_un ▸ mem_union_right _ hv
              dsimp only [need_rem, need]; rw [if_pos (by omega), hd2]
              by_cases hA : v ∈ A6
              · rw [if_pos hA, if_neg (fun h => (mem_sdiff.mp h).2 hA)]; split_ifs <;> omega
              · rw [if_neg hA, if_pos (mem_sdiff.mpr ⟨hvP, hA⟩)]; split_ifs <;> omega
            calc ∑ v ∈ N2, need_rem v ≤ ∑ v ∈ N2, (2 + (if v ∈ P \ A6 then 1 else 0)) := sum_le_sum hpt
              _ = 2 * N2.card + (N2 ∩ (P \ A6)).card := by
                    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_mem, sum_const, smul_eq_mul, mul_one]
              _ ≤ 2 * 3 + 1 := Nat.add_le_add (by omega) ((card_le_card inter_subset_right).trans hP_sdiff_A6_le1)
              _ = 7 := rfl
          have hle_sum : ∑ v ∈ N2, (Sch0 v ∩ C30).card ≤ ∑ v ∈ N2, need_rem v :=
            sum_le_sum fun v _ => by rw [← hSch0_c v]; exact card_le_card inter_subset_left
          omega
        have hN1_pos : 1 ≤ N1.card := card_pos.mpr hN1_ne
        omega
      have hSc_load1 : ∀ c' ∈ Sch0 s, (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch0 v).card = 1 := by
        intro c' hc'
        have heq : (Finset.univ.filter fun v : Fin 13 => c' ∈ Sch0 v) = {s} := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hvc'
            have hvP := hact_sub v (by rw [← hSch0_c v]; exact card_pos.mpr ⟨c', hvc'⟩)
            rw [hP_un, mem_union] at hvP
            rcases hvP with hv1 | hv2
            · obtain ⟨u, hu⟩ := card_eq_one.mp hN1_1
              exact (mem_singleton.mp (hu ▸ hv1)).trans (mem_singleton.mp (hu ▸ hsN1)).symm
            · exact absurd (hN2_sub_C30 v hv2 hvc') (disjoint_left.mp hC30_disj_s.symm hc')
          · rintro rfl; exact hc'
        rw [heq, card_singleton]
      -- Pick c_hi in C30 (load 3) and c_lo in Sch0 s (load 1) -> cut R!
      obtain ⟨c_hi, hchi⟩ := card_pos.mp (by omega : 0 < C30.card)
      obtain ⟨c_lo, hclo⟩ := card_pos.mp (by rw [hSch0_c s, hs_nr3]; omega : 0 < (Sch0 s).card)
      have hgap : (Finset.univ.filter fun v : Fin 13 => c_lo ∈ Sch0 v).card + 2 ≤
          (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch0 v).card := by
        rw [hSc_load1 c_lo hclo, (mem_filter.mp hchi).2.1]
      obtain ⟨R, hchiR, _, hRge, hRcut⟩ := hcut0 c_hi c_lo hgap
      have hSc_notR : ∀ c' ∈ Sch0 s, c' ∉ R := fun c' hc' hR => by
        have := hRge c' hR; rw [hSc_load1 c' hc', (mem_filter.mp hchi).2.1] at this; omega
      obtain ⟨v0, hv0⟩ := card_pos.mp (by rw [(mem_filter.mp hchi).2.1]; omega : 0 < (Finset.univ.filter fun v : Fin 13 => c_hi ∈ Sch0 v).card)
      have hv0_chi := (mem_filter.mp hv0).2
      have hv0_N2 : v0 ∈ N2 := by
        have hvP := hact_sub v0 (by rw [← hSch0_c v0]; exact card_pos.mpr ⟨c_hi, hv0_chi⟩)
        rw [hP_un, mem_union] at hvP
        rcases hvP with hv1 | hv2
        · have hm0 := (mem_filter.mp hchi).2.2
          have := card_pos.mpr ⟨v0, mem_inter.mpr ⟨hv0, hv1⟩⟩; omega
        · exact hv2
      have hsub_forb : Sch0 s ⊆ forbid v0 := fun c' hc' =>
        (hRcut c_hi hchiR v0 hv0_chi c' (hSc_notR c' hc')).resolve_left
          (fun hmem => disjoint_left.mp hC30_disj_s (hN2_sub_C30 v0 hv0_N2 hmem) hc')
      have hle2 := hforb_le_d3 v0 (hP_un ▸ mem_union_right _ hv0_N2)
      have h3 := card_le_card hsub_forb
      rw [hSch0_c s, hs_nr3] at h3; have hd2 := (mem_filter.mp hv0_N2).2; omega
    -- Now check if Sch0 has a bad equal pair!
    by_cases hbad : ∃ (h1 : N1.Nonempty) (c1 c2 : Fin 6), c1 ≠ c2 ∧
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v).card = 3 ∧
        (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v).card = 3 ∧
        ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ N1).card = 0 ∧
        ((Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v) ∩ N1).card = 0 ∧
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) =
          (Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v)
    · obtain ⟨hN1_ne, c1, c2, hc12_ne, hL1, hL2, hM1, hM2, hAeq⟩ := hbad
      have hsN1 := hs_N1_of hN1_ne; have hsd1 := (mem_filter.mp hsN1).2
      have hsA6 := hN1_A6 hsN1
      have hs_nr3 : need_rem s = 3 := by dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hsA6, if_pos rfl, hsd1]
      have hs_not1 : c1 ∉ Sch0 s := fun h => by
        have : 0 < ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ N1).card :=
          card_pos.mpr ⟨s, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ s, h⟩, hsN1⟩⟩
        omega
      have hs_not2 : c2 ∉ Sch0 s := fun h => by
        have : 0 < ((Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v) ∩ N1).card :=
          card_pos.mpr ⟨s, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ s, h⟩, hsN1⟩⟩
        omega
      have hfs_1 : (forbid s).card = 1 := by rw [hN1_forb s hsN1, card_singleton]
      -- Pick c_i in {c1, c2} \ forbid s, and let c_oth be the other one!
      have hex_ci : ∃ c_i c_oth : Fin 6, ({c_i, c_oth} : Finset (Fin 6)) = {c1, c2} ∧ c_i ≠ c_oth ∧ c_i ∉ forbid s := by
        by_cases h1 : c1 ∉ forbid s
        · exact ⟨c1, c2, rfl, hc12_ne, h1⟩
        · push Not at h1
          have h2 : c2 ∉ forbid s := fun hc2 => by
            have := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hc2))
            rw [card_pair hc12_ne, hfs_1] at this; omega
          exact ⟨c2, c1, pair_comm c2 c1, hc12_ne.symm, h2⟩
      obtain ⟨c_i, c_oth, hpair_eq, hci_ne_oth, hci_notf⟩ := hex_ci
      have hci_12 : c_i = c1 ∨ c_i = c2 := by
        have : c_i ∈ ({c1, c2} : Finset (Fin 6)) := hpair_eq ▸ mem_insert_self c_i {c_oth}
        simpa only [mem_insert, mem_singleton] using this
      have hoth_12 : c_oth = c1 ∨ c_oth = c2 := by
        have : c_oth ∈ ({c1, c2} : Finset (Fin 6)) := hpair_eq ▸ mem_insert_of_mem (mem_singleton_self c_oth)
        simpa only [mem_insert, mem_singleton] using this
      have hAci_eq : (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v) =
          (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) := by
        rcases hci_12 with rfl | rfl; rfl; exact hAeq.symm
      have hAoth_eq : (Finset.univ.filter fun v : Fin 13 => c_oth ∈ Sch0 v) =
          (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) := by
        rcases hoth_12 with rfl | rfl; rfl; exact hAeq.symm
      -- Every v in A0_{c1} is in N2!
      have hA1_sub_N2 : (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ⊆ N2 := fun v hv => by
        have hvP := hact_sub v (by rw [← hSch0_c v]; exact card_pos.mpr ⟨c1, (mem_filter.mp hv).2⟩)
        rw [hP_un, mem_union] at hvP
        rcases hvP with hv1 | hv2
        · exfalso; have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hv1⟩⟩; omega
        · exact hv2
      -- |A0_{c1} cap A6| >= 2 (since |A0_{c1}| = 3 and |P \ A6| <= 1)! Pick distinct w1, w2 in A0_{c1} cap A6!
      have hcapA6_ge2 : 2 ≤ ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ A6).card := by
        have hsp := card_sdiff_add_card_inter (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) A6
        have hsub : (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) \ A6 ⊆ P \ A6 := fun v hv =>
          mem_sdiff.mpr ⟨hP_un ▸ mem_union_right _ (hA1_sub_N2 (mem_sdiff.mp hv).1), (mem_sdiff.mp hv).2⟩
        have hle1 := (card_le_card hsub).trans hP_sdiff_A6_le1
        rw [hL1] at hsp; omega
      obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < ((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ A6).card)
      obtain ⟨w2, hw2⟩ := card_pos.mp (by
        rw [card_erase_of_mem hw1]; omega : 0 < (((Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) ∩ A6).erase w1).card)
      have hw12_ne : w2 ≠ w1 := (mem_erase.mp hw2).1
      have hw1_A1 : w1 ∈ Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v := (mem_inter.mp hw1).1
      have hw1_A6 : w1 ∈ A6 := (mem_inter.mp hw1).2
      have hw2_A1 : w2 ∈ Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v := (mem_inter.mp (mem_of_mem_erase hw2)).1
      have hw2_A6 : w2 ∈ A6 := (mem_inter.mp (mem_of_mem_erase hw2)).2
      have hw1_N2 : w1 ∈ N2 := hA1_sub_N2 hw1_A1
      have hw2_N2 : w2 ∈ N2 := hA1_sub_N2 hw2_A1
      have hw1_ne_s : w1 ≠ s := fun h => by have := (mem_filter.mp hw1_N2).2; rw [h, hsd1] at this; omega
      have hw2_ne_s : w2 ≠ s := fun h => by have := (mem_filter.mp hw2_N2).2; rw [h, hsd1] at this; omega
      have hw1_Sch : Sch0 w1 = {c_i, c_oth} := by
        rw [hpair_eq]
        have h1 : c1 ∈ Sch0 w1 := (mem_filter.mp hw1_A1).2
        have hw1_A2 : w1 ∈ Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v := hAeq ▸ hw1_A1
        have h2 : c2 ∈ Sch0 w1 := (mem_filter.mp hw1_A2).2
        refine (eq_of_subset_of_card_le (insert_subset h1 (singleton_subset_iff.mpr h2)) ?_).symm
        have hnr : need_rem w1 = 2 := by
          dsimp only [need_rem, need]; rw [if_pos (by have := (mem_filter.mp hw1_N2).2; omega), if_pos hw1_A6, if_neg hw1_ne_s, (mem_filter.mp hw1_N2).2]
        rw [card_pair hc12_ne, hSch0_c w1, hnr]
      have hw2_Sch : Sch0 w2 = {c_i, c_oth} := by
        rw [hpair_eq]
        have h1 : c1 ∈ Sch0 w2 := (mem_filter.mp hw2_A1).2
        have hw2_A2 : w2 ∈ Finset.univ.filter fun v : Fin 13 => c2 ∈ Sch0 v := hAeq ▸ hw2_A1
        have h2 : c2 ∈ Sch0 w2 := (mem_filter.mp hw2_A2).2
        refine (eq_of_subset_of_card_le (insert_subset h1 (singleton_subset_iff.mpr h2)) ?_).symm
        have hnr : need_rem w2 = 2 := by
          dsimp only [need_rem, need]; rw [if_pos (by have := (mem_filter.mp hw2_N2).2; omega), if_pos hw2_A6, if_neg hw2_ne_s, (mem_filter.mp hw2_N2).2]
        rw [card_pair hc12_ne, hSch0_c w2, hnr]
      -- Pick c_j in Sch0 s \ forbid w1 (possible since |Sch0 s| = 3 and |forbid w1| <= 2)!
      have hdiff_pos : 0 < (Sch0 s \ forbid w1).card := by
        have hsp := card_sdiff_add_card_inter (Sch0 s) (forbid w1)
        have hle2 : (Sch0 s ∩ forbid w1).card ≤ 2 := (card_le_card inter_subset_right).trans
          ((hforb_le_d3 w1 (hP_un ▸ mem_union_right _ hw1_N2)).trans (by have := (mem_filter.mp hw1_N2).2; omega))
        rw [hSch0_c s, hs_nr3] at hsp; omega
      obtain ⟨c_j, hcj⟩ := card_pos.mp hdiff_pos
      have hcj_s : c_j ∈ Sch0 s := (mem_sdiff.mp hcj).1
      have hcj_notfw1 : c_j ∉ forbid w1 := (mem_sdiff.mp hcj).2
      have hcj_ne_i : c_j ≠ c_i := fun h => by
        rw [h] at hcj_s; rcases hci_12 with rfl | rfl; exact hs_not1 hcj_s; exact hs_not2 hcj_s
      have hcj_ne_oth : c_j ≠ c_oth := fun h => by
        rw [h] at hcj_s; rcases hoth_12 with rfl | rfl; exact hs_not1 hcj_s; exact hs_not2 hcj_s
      have hw1_ci : c_i ∈ Sch0 w1 := hw1_Sch.symm ▸ mem_insert_self c_i {c_oth}
      have hw1_not_cj : c_j ∉ Sch0 w1 := by
        rw [hw1_Sch, mem_insert, mem_singleton]; rintro (h | h); exact hcj_ne_i h; exact hcj_ne_oth h
      have hs_not_ci : c_i ∉ Sch0 s := by rcases hci_12 with rfl | rfl; exact hs_not1; exact hs_not2
      -- Swap (s: c_j -> c_i) and (w1: c_i -> c_j)!
      let Sch : Fin 13 → Finset (Fin 6) := fun v =>
        if v = s then insert c_i ((Sch0 s).erase c_j)
        else if v = w1 then insert c_j ((Sch0 w1).erase c_i)
        else Sch0 v
      have hSch_load : ∀ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card := fun c => by
        by_cases hci : c = c_i
        · rw [hci]
          have heq : (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) =
              insert s ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).erase w1) := by
            ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch]
            by_cases hvs : v = s
            · rw [hvs, if_pos rfl]; simp
            · rw [if_neg hvs]
              by_cases hvw : v = w1
              · rw [hvw, if_pos rfl]; simp [hcj_ne_i.symm, hw1_ne_s]
              · rw [if_neg hvw]; simp [hvs, hvw]
          have hnot_s : s ∉ (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).erase w1 := fun h =>
            hs_not_ci (mem_filter.mp (mem_of_mem_erase h)).2
          rw [heq, card_insert_of_notMem hnot_s, card_erase_of_mem (mem_filter.mpr ⟨mem_univ w1, hw1_ci⟩)]
          have : 0 < (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch0 v).card :=
            card_pos.mpr ⟨w1, mem_filter.mpr ⟨mem_univ w1, hw1_ci⟩⟩
          omega
        · by_cases hcj' : c = c_j
          · rw [hcj']
            have heq : (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch v) =
                insert w1 ((Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).erase s) := by
              ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch]
              by_cases hvs : v = s
              · rw [hvs, if_pos rfl]; simp [hcj_ne_i, hw1_ne_s.symm]
              · rw [if_neg hvs]
                by_cases hvw : v = w1
                · rw [hvw, if_pos rfl]; simp
                · rw [if_neg hvw]; simp [hvs, hvw]
            have hnot_w1 : w1 ∉ (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).erase s := fun h =>
              hw1_not_cj (mem_filter.mp (mem_of_mem_erase h)).2
            rw [heq, card_insert_of_notMem hnot_w1, card_erase_of_mem (mem_filter.mpr ⟨mem_univ s, hcj_s⟩)]
            have : 0 < (Finset.univ.filter fun v : Fin 13 => c_j ∈ Sch0 v).card :=
              card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hcj_s⟩⟩
            omega
          · congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Sch]
            by_cases hvs : v = s
            · rw [hvs, if_pos rfl]; simp [hci, hcj']
            · rw [if_neg hvs]
              by_cases hvw : v = w1
              · rw [hvw, if_pos rfl]; simp [hci, hcj']
              · rw [if_neg hvw]
      have hSch_c : ∀ v, (Sch v).card = need_rem v := fun v => by
        dsimp only [Sch]
        by_cases hvs : v = s
        · rw [hvs, if_pos rfl, card_insert_of_notMem (fun h => hs_not_ci (mem_of_mem_erase h)),
              card_erase_of_mem hcj_s, hSch0_c s, hs_nr3]
        · rw [if_neg hvs]
          by_cases hvw : v = w1
          · rw [hvw, if_pos rfl, card_insert_of_notMem (fun h => hw1_not_cj (mem_of_mem_erase h)),
                card_erase_of_mem hw1_ci, hSch0_c w1]
            have : 0 < need_rem w1 := by rw [← hSch0_c w1]; exact card_pos.mpr ⟨c_i, hw1_ci⟩
            omega
          · rw [if_neg hvw]; exact hSch0_c v
      have hSch_d : ∀ v, Disjoint (Sch v) (forbid v) := fun v => by
        dsimp only [Sch]
        by_cases hvs : v = s
        · rw [hvs, if_pos rfl]; exact disjoint_insert_left.mpr ⟨hci_notf, (hSch0_d s).mono_left (erase_subset _ _)⟩
        · rw [if_neg hvs]
          by_cases hvw : v = w1
          · rw [hvw, if_pos rfl]; exact disjoint_insert_left.mpr ⟨hcj_notfw1, (hSch0_d w1).mono_left (erase_subset _ _)⟩
          · rw [if_neg hvw]; exact hSch0_d v
      -- Key facts after swap:
      -- (a) A_{c_i} contains s (so not N1=empty) AND contains (A0_{c1}.erase w1) (2 vertices of N2)!
      have hs_in_ci : s ∈ Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v :=
        mem_filter.mpr ⟨mem_univ s, by dsimp only [Sch]; rw [if_pos rfl]; exact mem_insert_self _ _⟩
      have hci_N2_ge2 : 2 ≤ ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) ∩ N2).card := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v).erase w1 ⊆
            (Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) ∩ N2 := fun v hv => by
          have hvne : v ≠ w1 := (mem_erase.mp hv).1
          have hvA1 := mem_of_mem_erase hv
          have hvN2 := hA1_sub_N2 hvA1
          have hvnes : v ≠ s := fun h => by have := (mem_filter.mp hvN2).2; rw [h, hsd1] at this; omega
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, ?_⟩, hvN2⟩
          dsimp only [Sch]; rw [if_neg hvnes, if_neg hvne]
          have hvAci : v ∈ Finset.univ.filter fun u : Fin 13 => c_i ∈ Sch0 u := hAci_eq.symm ▸ hvA1
          exact (mem_filter.mp hvAci).2
        exact (by rw [card_erase_of_mem hw1_A1, hL1] : 2 = _).trans_le (card_le_card hsub)
      -- (b) Total incidences of N2 across Fin 6 \ {c_i} is <= 9 - 2 = 7 => at most 2 colors have load=3 and N1=empty!
      have hC30_le2 : (Finset.univ.filter fun c : Fin 6 =>
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
          ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0).card ≤ 2 := by
        let C30 := Finset.univ.filter fun c : Fin 6 =>
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
          ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0
        have hci_notC : c_i ∉ C30 := fun h => by
          have hm0 := (mem_filter.mp h).2.2
          have := card_pos.mpr ⟨s, mem_inter.mpr ⟨hs_in_ci, hsN1⟩⟩; omega
        have hsum_N2_all : ∑ c : Fin 6, ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N2).card =
            ∑ v ∈ N2, need_rem v := by
          have h1 : ∀ c : Fin 6, ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N2).card =
              (N2.filter fun v => c ∈ Sch v).card := fun c => by
            congr 1; ext v; simp only [mem_inter, mem_filter, mem_univ, true_and]; exact and_comm
          rw [sum_congr rfl fun c _ => h1 c]
          simp_rw [card_filter]; rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← card_filter, show (Finset.univ.filter fun c : Fin 6 => c ∈ Sch v) = Sch v by ext c; simp, hSch_c v]
        have hsub : insert c_i C30 ⊆ Finset.univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg
          (f := fun c : Fin 6 => ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N2).card)
          hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_insert hci_notC, hsum_N2_all] at hle
        have hC30_eq3 : ∀ c ∈ C30, ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N2).card = 3 := fun c hc => by
          have hsubN2 : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ⊆ N2 := fun v hv => by
            have hvP := hact_sub v (by rw [← hSch_c v]; exact card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩)
            rw [hP_un, mem_union] at hvP
            rcases hvP with hv1 | hv2
            · exfalso; have hm0 := (mem_filter.mp hc).2.2
              have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hv1⟩⟩; omega
            · exact hv2
          rw [inter_eq_left.mpr hsubN2]; exact (mem_filter.mp hc).2.1
        have hsum3 : ∑ c ∈ C30, ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N2).card = 3 * C30.card := by
          calc _ = ∑ _c ∈ C30, 3 := sum_congr rfl hC30_eq3
            _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hle9 := hN2_sum_le9 hN1_ne
        change C30.card ≤ 2; omega
      -- (c) And NO two distinct a, b in C30 have A_a = A_b!
      -- Because c_oth is in C30 (since A_{c_oth} = A0_{c_oth} = A0_{c1}), and |C30| <= 2, so if a != b are in C30,
      -- then one of a, b is c_oth (Wait: c_oth has w2, and Sch w2 = {c_i, c_oth}, so the OTHER color in {a, b} cannot contain w2!)
      have hcoth_A : (Finset.univ.filter fun v : Fin 13 => c_oth ∈ Sch v) =
          (Finset.univ.filter fun v : Fin 13 => c1 ∈ Sch0 v) := by
        rw [← hAoth_eq]; ext v; simp only [mem_filter, mem_univ, true_and, Sch]
        by_cases hvs : v = s
        · rw [hvs, if_pos rfl]; simp [hci_ne_oth.symm, hcj_ne_oth.symm]
        · rw [if_neg hvs]
          by_cases hvw : v = w1
          · rw [hvw, if_pos rfl]; simp [hci_ne_oth.symm, hcj_ne_oth.symm]
          · rw [if_neg hvw]
      have hcoth_C30 : c_oth ∈ Finset.univ.filter fun c : Fin 6 =>
          (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
          ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0 :=
        mem_filter.mpr ⟨mem_univ _, by rw [hcoth_A, hL1], by rw [hcoth_A, hM1]⟩
      have hw2_Sch' : Sch w2 = {c_i, c_oth} := by
        dsimp only [Sch]; rw [if_neg hw2_ne_s, if_neg hw12_ne]; exact hw2_Sch
      refine ⟨Sch, hSch_c, hSch_d, hSch_load, fun _ a b hab hLa hLb hMa hMb heq => ?_, fun _ => hC30_le2⟩
      let C30 := Finset.univ.filter fun c : Fin 6 =>
        (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0
      have haC : a ∈ C30 := mem_filter.mpr ⟨mem_univ a, hLa, hMa⟩
      have hbC : b ∈ C30 := mem_filter.mpr ⟨mem_univ b, hLb, hMb⟩
      have hC30_eq : C30 = {a, b} := (eq_of_subset_of_card_le (insert_subset haC (singleton_subset_iff.mpr hbC))
        (by rw [card_pair hab]; exact hC30_le2)).symm
      have hoth_ab : c_oth = a ∨ c_oth = b := by
        have : c_oth ∈ ({a, b} : Finset (Fin 6)) := hC30_eq ▸ hcoth_C30
        simpa only [mem_insert, mem_singleton] using this
      have hw2_oth : w2 ∈ Finset.univ.filter fun v : Fin 13 => c_oth ∈ Sch v :=
        hcoth_A.symm ▸ hw2_A1
      rcases hoth_ab with hoth_eq | hoth_eq
      · have hw2_b_mem : w2 ∈ Finset.univ.filter fun v : Fin 13 => b ∈ Sch v := heq ▸ (hoth_eq ▸ hw2_oth)
        have hw2_b : b ∈ Sch w2 := (mem_filter.mp hw2_b_mem).2
        rw [hw2_Sch', mem_insert, mem_singleton] at hw2_b
        rcases hw2_b with hb_eq | hb_eq
        · rw [hb_eq] at hMb
          have : 0 < ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) ∩ N1).card :=
            card_pos.mpr ⟨s, mem_inter.mpr ⟨hs_in_ci, hsN1⟩⟩
          omega
        · exact hab (hoth_eq.symm.trans hb_eq.symm)
      · have hw2_a_mem : w2 ∈ Finset.univ.filter fun v : Fin 13 => a ∈ Sch v := heq.symm ▸ (hoth_eq ▸ hw2_oth)
        have hw2_a : a ∈ Sch w2 := (mem_filter.mp hw2_a_mem).2
        rw [hw2_Sch', mem_insert, mem_singleton] at hw2_a
        rcases hw2_a with ha_eq | ha_eq
        · rw [ha_eq] at hMa
          have : 0 < ((Finset.univ.filter fun v : Fin 13 => c_i ∈ Sch v) ∩ N1).card :=
            card_pos.mpr ⟨s, mem_inter.mpr ⟨hs_in_ci, hsN1⟩⟩
          omega
        · exact hab (ha_eq.trans hoth_eq)
    · push Not at hbad
      exact ⟨Sch0, hSch0_c, hSch0_d, fun _ => rfl, hbad, hno3_Sch0⟩
  obtain ⟨Sch, hSch_c, hSch_d, hSch_load, hSch_ne, hSch_C30_le2⟩ := hex_Sch
  -- Sort Fin 6 by decreasing key:
  --   (if load = 3 then 4 else 0) + (if c not in Sch s then 2 else 0) + (if (A_c cap N1).card = 0 then 1 else 0)!
  let key : Fin 6 → ℕ := fun c =>
    (if (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 then 4 else 0) +
    (if c ∉ Sch s then 2 else 0) +
    (if ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0 then 1 else 0)
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 6 key
  let cols : Fin 7 → Fin 7 := fun t =>
    if h6 : t.1 < 6 then (ord ⟨t.1, h6⟩).castSucc else Fin.last 6
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases ha : a.1 < 6 <;> by_cases hb : b.1 < 6
    · simp only [cols, dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (Fin.mk.inj (ord.injective (Fin.castSucc_inj.mp hab)))
    · simp only [cols, dif_pos ha, dif_neg hb] at hab; exact absurd hab (Fin.castSucc_ne_last _)
    · simp only [cols, dif_neg ha, dif_pos hb] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if h6 : t.1 < 6 then Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h6⟩ ∈ Sch v else A6
  have hcard_lt6 : ∀ v : Fin 13, (Finset.univ.filter fun t : Fin 7 => t.1 < 6 ∧ v ∈ A t).card = need_rem v := fun v => by
    rw [← hSch_c v]
    refine card_bij (fun (t : Fin 7) ht => ord ⟨t.1, (mem_filter.mp ht).2.1⟩)
      (fun t ht => by
        have h6 := (mem_filter.mp ht).2.1; have hvA := (mem_filter.mp ht).2.2
        dsimp only [A] at hvA; rw [dif_pos h6] at hvA; exact (mem_filter.mp hvA).2)
      (fun t1 _ t2 _ heq => Fin.ext (Fin.mk.inj (ord.injective heq)))
      (fun c hc => ⟨⟨(ord.symm c).1, by have := (ord.symm c).2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, (ord.symm c).2, by
          dsimp only [A]; rw [dif_pos (ord.symm c).2]
          exact mem_filter.mpr ⟨mem_univ v, by simpa using hc⟩⟩,
        by simp⟩)
  have hneed_eq : ∀ v : Fin 13,
      let d3v := (L3.filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = s then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin 7 => v ∈ A t).card = needv := by
    intro v; dsimp only; rw [← hd3_def v]
    have hsp : (Finset.univ.filter fun t : Fin 7 => v ∈ A t) =
        (Finset.univ.filter fun t : Fin 7 => t.1 < 6 ∧ v ∈ A t) ∪
        (if v ∈ A6 then {(6 : Fin 7)} else ∅) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases h6 : t.1 < 6
      · constructor
        · intro hv; exact Or.inl ⟨h6, hv⟩
        · rintro (⟨_, hv⟩ | h6')
          · exact hv
          · split_ifs at h6'; rw [mem_singleton] at h6'; have : t.1 = 6 := congrArg Fin.val h6'; omega; exact absurd h6' (notMem_empty _)
      · have ht6 : t = (6 : Fin 7) := Fin.ext (by show t.1 = 6; have := t.2; omega)
        rw [ht6]; dsimp only [A]; rw [dif_neg (by decide : ¬ (6 : Fin 7).1 < 6)]
        constructor
        · intro hv; exact Or.inr (by rw [if_pos hv]; exact mem_singleton_self _)
        · rintro (⟨h6', _⟩ | h6')
          · exact absurd h6' (by decide)
          · split_ifs at h6' with hv; exact hv; exact absurd h6' (notMem_empty _)
    have hd : Disjoint (Finset.univ.filter fun t : Fin 7 => t.1 < 6 ∧ v ∈ A t)
        (if v ∈ A6 then {(6 : Fin 7)} else ∅) := by
      refine disjoint_left.mpr fun t h1 h2 => ?_
      have hlt := (mem_filter.mp h1).2.1
      split_ifs at h2; rw [mem_singleton] at h2; subst h2; exact absurd hlt (by decide); exact notMem_empty _ h2
    rw [hsp, card_union_of_disjoint hd, hcard_lt6 v]
    by_cases hvP : v ∈ P
    · have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      dsimp only [need_rem, need]; rw [if_pos hle2]
      by_cases hA : v ∈ A6
      · rw [if_pos hA, if_pos hA, card_singleton]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]] <;> omega
      · rw [if_neg hA, if_neg hA, card_empty]; by_cases hvs : v = s <;> [rw [if_pos hvs]; rw [if_neg hvs]] <;> omega
    · have hgt2 : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ v, h⟩)
      have hvnotA6 : v ∉ A6 := fun h => hvP (hA6_sub_P h)
      dsimp only [need_rem, need]; rw [if_neg hgt2, if_neg hvnotA6, if_neg hvnotA6, card_empty]
  -- Score function and verification!
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    (if t.1 < 6 then (if d3 v = 1 then 5 else 3) else (if d3 v = 1 then 7 else 5)) -
      (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card
  have hscore_le : ∀ t : Fin 7, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t v hv
    by_cases h6 : t.1 < 6
    · have hAt_eq : A t = Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h6⟩ ∈ Sch v := dif_pos h6
      have hvSch : ord ⟨t.1, h6⟩ ∈ Sch v := by rw [hAt_eq] at hv; exact (mem_filter.mp hv).2
      have hnr_pos : 0 < need_rem v := by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩
      have hvP := hact_sub v hnr_pos
      have hvne := hP_ne_v0 v hvP
      have hvnotS : v ∉ S (ord ⟨t.1, h6⟩).castSucc := fun hmem =>
        disjoint_left.mp (hSch_d v) hvSch (mem_filter.mpr ⟨mem_univ _, hmem⟩)
      have hceq : cols t = (ord ⟨t.1, h6⟩).castSucc := dif_pos h6
      rw [hceq]
      have hav := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 H.hv0_star_prop _ (hS_v0 _) v hvne hvnotS
      rw [← hL3, ← hd3_def v] at hav
      have hSc := hS_card (ord ⟨t.1, h6⟩)
      have hpf_lt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 ≤ need_rem v := by
        have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
            Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' :=
          insert_subset (mem_filter.mpr ⟨mem_univ t, h6, hv⟩)
            (fun x hx => mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩)
        have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := fun h => by
          have := (mem_filter.mp h).2.1; omega
        have := card_le_card hsub; rw [card_insert_of_notMem hnot, hcard_lt6 v] at this; omega
      have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      have hnr_ub : need_rem v ≤ if d3 v = 1 then 4 else 3 := by
        dsimp only [need_rem, need]; rw [if_pos hle2]
        by_cases hd1 : d3 v = 1
        · have hvA6 : v ∈ A6 := hN1_A6 (mem_filter.mpr ⟨mem_univ v, hd1⟩)
          rw [if_pos hd1, if_pos hvA6, hd1]; split_ifs <;> omega
        · rw [if_neg hd1]; split_ifs <;> omega
      dsimp only [score]; rw [if_pos h6]
      split_ifs at hnr_ub ⊢ <;> omega
    · have hAt_eq : A t = A6 := dif_neg h6
      have hvA6 : v ∈ A6 := hAt_eq ▸ hv
      have hvPt0 := hA6_Pt0 hvA6
      have hvP := (mem_sdiff.mp hvPt0).1; have hvnott0 := (mem_sdiff.mp hvPt0).2
      have hceq : cols t = Fin.last 6 := dif_neg h6
      rw [hceq]
      have hav := avail_lb_general L hsize hlin hcov hb3 (S (Fin.last 6)) v (by rw [hS_t0]; exact hvnott0)
      rw [← hL3, ← hd3_def v, hS_t0_card] at hav
      have hpf_eq : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card = need_rem v := by
        have ht6 : t.1 = 6 := by have := t.2; omega
        rw [ht6]; exact hcard_lt6 v
      have hle2 := (mem_filter.mp hvP).2
      have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
      dsimp only [score]; rw [if_neg h6, hpf_eq]
      dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hvA6]
      split_ifs <;> omega
  have hscore_cnt : ∀ t : Fin 7, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b := by
    intro t b
    by_cases h6 : t.1 < 6
    · have hAt_eq : A t = Finset.univ.filter fun v : Fin 13 => ord ⟨t.1, h6⟩ ∈ Sch v := dif_pos h6
      have hAt_le3 : (A t).card ≤ 3 := by rw [hAt_eq, hSch_load]; exact hload0_le3 _
      -- Every v in A t has score >= 1, and only v in P \ A6 can have score = 1!
      have hsc_ge1 : ∀ v ∈ A t, 1 ≤ score t v := fun v hv => by
        have hvSch : ord ⟨t.1, h6⟩ ∈ Sch v := by rw [hAt_eq] at hv; exact (mem_filter.mp hv).2
        have hvP := hact_sub v (by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩)
        have hle2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        have hpf_lt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 ≤ need_rem v := by
          have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
              Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' :=
            insert_subset (mem_filter.mpr ⟨mem_univ t, h6, hv⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩)
          have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := fun h => by
            have := (mem_filter.mp h).2.1; omega
          have := card_le_card hsub; rw [card_insert_of_notMem hnot, hcard_lt6 v] at this; omega
        dsimp only [score]; rw [if_pos h6]
        dsimp only [need_rem, need] at hpf_lt; rw [if_pos hle2] at hpf_lt
        split_ifs at hpf_lt ⊢ <;> omega
      have hsc_ge2_A6 : ∀ v ∈ A t, v ∈ A6 → 2 ≤ score t v := fun v hv hvA6 => by
        have hvSch : ord ⟨t.1, h6⟩ ∈ Sch v := by rw [hAt_eq] at hv; exact (mem_filter.mp hv).2
        have hvP := hact_sub v (by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩)
        have hle2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        have hpf_lt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card + 1 ≤ need_rem v := by
          have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t') ⊆
              Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ v ∈ A t' :=
            insert_subset (mem_filter.mpr ⟨mem_univ t, h6, hv⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩)
          have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t' := fun h => by
            have := (mem_filter.mp h).2.1; omega
          have := card_le_card hsub; rw [card_insert_of_notMem hnot, hcard_lt6 v] at this; omega
        dsimp only [score]; rw [if_pos h6]
        dsimp only [need_rem, need] at hpf_lt; rw [if_pos hle2, if_pos hvA6] at hpf_lt
        split_ifs at hpf_lt ⊢ <;> omega
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : ((A t).filter fun v => score t v ≤ 0) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hsc_ge1 v hv; omega
        rw [hemp, card_empty]
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : ((A t).filter fun v => score t v ≤ 1) ⊆ P \ A6 := fun v hv => by
            have hvA := (mem_filter.mp hv).1; have hsc := (mem_filter.mp hv).2
            have hvSch : ord ⟨t.1, h6⟩ ∈ Sch v := by rw [hAt_eq] at hvA; exact (mem_filter.mp hvA).2
            have hvP := hact_sub v (by rw [← hSch_c v]; exact card_pos.mpr ⟨_, hvSch⟩)
            exact mem_sdiff.mpr ⟨hvP, fun hvA6 => by have := hsc_ge2_A6 v hvA hvA6; omega⟩
          exact (card_le_card hsub).trans hP_sdiff_A6_le1
        · by_cases hb2 : b = 2
          · subst hb2
            by_cases hAt2 : (A t).card ≤ 2
            · exact (card_le_card (filter_subset _ _)).trans hAt2
            · have hAt3 : (A t).card = 3 := by omega
              -- N1 MUST be nonempty (since N1 = 0 -> load <= 2)!
              have hN1_ne : N1.Nonempty := by
                by_contra hemp
                have h0 : N1.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
                have hle2 := hload0_n0_le2 h0 (ord ⟨t.1, h6⟩)
                rw [hAt_eq, hSch_load] at hAt3; omega
              have hsN1 := hs_N1_of hN1_ne; have hsd1 := (mem_filter.mp hsN1).2
              have hsA6 := hN1_A6 hsN1
              have hs_nr3 : need_rem s = 3 := by
                dsimp only [need_rem, need]; rw [if_pos (by omega), if_pos hsA6, if_pos rfl, hsd1]
              -- Show exists u in A t with 3 <= score t u!
              have hex3 : ∃ u ∈ A t, 3 ≤ score t u := by
                by_cases hst : s ∈ A t
                · refine ⟨s, hst, ?_⟩
                  have hpf_lt : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ s ∈ A t').card + 1 ≤ 3 := by
                    have hsub : insert t (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ s ∈ A t') ⊆
                        Finset.univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ s ∈ A t' :=
                      insert_subset (mem_filter.mpr ⟨mem_univ t, h6, hst⟩)
                        (fun x hx => mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega, (mem_filter.mp hx).2.2⟩)
                    have hnot : t ∉ Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ s ∈ A t' := fun h => by
                      have := (mem_filter.mp h).2.1; omega
                    have := card_le_card hsub; rw [card_insert_of_notMem hnot, hcard_lt6 s, hs_nr3] at this; omega
                  dsimp only [score]; rw [if_pos h6, if_pos hsd1]; omega
                · -- s not in A t => key (ord t) >= 6! Since |Fin 6 \ Sch s| = 3, t.1 <= 2!
                  have hs_notSch : ord ⟨t.1, h6⟩ ∉ Sch s := fun h => hst (hAt_eq.symm ▸ mem_filter.mpr ⟨mem_univ s, h⟩)
                  have ht_le2 : t.1 ≤ 2 := by
                    by_contra hgt2
                    have hsub4 : (Finset.univ.filter fun q : Fin 6 => q.1 ≤ 3).image ord ⊆ Finset.univ \ Sch s := by
                      intro c hc; obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
                      refine mem_sdiff.mpr ⟨mem_univ _, fun hcs => ?_⟩
                      have hqle : q ≤ ⟨t.1, h6⟩ := Fin.mk_le_mk.mpr (by have := (mem_filter.mp hq).2; omega)
                      have hk := hord_anti q ⟨t.1, h6⟩ hqle
                      dsimp only [key] at hk
                      rw [← hAt_eq, hAt3, if_pos rfl, if_pos hs_notSch] at hk
                      rw [if_neg (not_not.mpr hcs)] at hk
                      split_ifs at hk <;> omega
                    have h4 : (Finset.univ.filter fun q : Fin 6 => q.1 ≤ 3).card = 4 := by decide
                    have hle3 := card_le_card hsub4
                    rw [card_image_of_injective _ ord.injective, h4,
                        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSch_c s, hs_nr3] at hle3
                    omega
                  by_cases ht0 : t.1 = 0
                  · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (A t).card)
                    have hpf0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u ∈ A t').card = 0 := by
                      rw [ht0, card_eq_zero]; ext x; simp
                    refine ⟨u, hu, ?_⟩
                    dsimp only [score]; rw [if_pos h6, hpf0]; split_ifs <;> omega
                  · by_cases hhas1 : 0 < (A t ∩ N1).card
                    · obtain ⟨u, hu⟩ := card_pos.mp hhas1
                      have huA := (mem_inter.mp hu).1; have hud1 := (mem_filter.mp (mem_inter.mp hu).2).2
                      have hpf_le2 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u ∈ A t').card ≤ 2 := by
                        have hsub : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u ∈ A t') ⊆
                            Finset.univ.filter fun t' : Fin 7 => t'.1 < 2 := fun x hx =>
                          mem_filter.mpr ⟨mem_univ x, by have := (mem_filter.mp hx).2.1; omega⟩
                        exact (card_le_card hsub).trans (by decide)
                      refine ⟨u, huA, ?_⟩
                      dsimp only [score]; rw [if_pos h6, if_pos hud1]; omega
                    · -- key(ord t) = 7! By hSch_C30_le2, at most 2 colors have key = 7, so t.1 = 1!
                      have hm0 : (A t ∩ N1).card = 0 := by omega
                      have hkt7 : key (ord ⟨t.1, h6⟩) = 7 := by
                        dsimp only [key]; rw [← hAt_eq, hAt3, hm0, if_pos rfl, if_pos hs_notSch, if_pos rfl]
                      have ht1 : t.1 = 1 := by
                        by_contra hne1
                        have ht2 : t.1 = 2 := by omega
                        have hsub3 : (Finset.univ.filter fun q : Fin 6 => q.1 ≤ 2).image ord ⊆
                            Finset.univ.filter fun c : Fin 6 =>
                              (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card = 3 ∧
                              ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) ∩ N1).card = 0 := by
                          intro c hc; obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
                          have hqle : q ≤ ⟨t.1, h6⟩ := Fin.mk_le_mk.mpr (by have := (mem_filter.mp hq).2; omega)
                          have hk := hord_anti q ⟨t.1, h6⟩ hqle; rw [hkt7] at hk
                          dsimp only [key] at hk
                          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> (split_ifs at hk <;> omega)
                        have h3 : (Finset.univ.filter fun q : Fin 6 => q.1 ≤ 2).card = 3 := by decide
                        have := (card_le_card hsub3).trans (hSch_C30_le2 hN1_ne)
                        rw [card_image_of_injective _ ord.injective, h3] at this; omega
                      -- t.1 = 1: key (ord 0) = 7 too, so A 0 has load 3 and N1=empty, and A 0 != A t by hSch_ne!
                      have h0eq : A (0 : Fin 7) = Finset.univ.filter fun v : Fin 13 => ord (0 : Fin 6) ∈ Sch v :=
                        dif_pos (by decide : (0 : Fin 7).1 < 6)
                      have hk0 : key (ord (0 : Fin 6)) ≥ 7 := by
                        have := hord_anti (0 : Fin 6) ⟨t.1, h6⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _)); omega
                      have hA0_3 : (A (0 : Fin 7)).card = 3 := by
                        rw [h0eq]; dsimp only [key] at hk0; split_ifs at hk0 <;> omega
                      have hA0_no1 : (A (0 : Fin 7) ∩ N1).card = 0 := by
                        rw [h0eq]; dsimp only [key] at hk0; split_ifs at hk0 <;> omega
                      have hne_0t : ord (0 : Fin 6) ≠ ord ⟨t.1, h6⟩ := fun h => by
                        have := congrArg Fin.val (ord.injective h); dsimp only at this; omega
                      have hA0_ne_At : A (0 : Fin 7) ≠ A t := by
                        rw [h0eq, hAt_eq]
                        exact hSch_ne hN1_ne (ord (0 : Fin 6)) (ord ⟨t.1, h6⟩) hne_0t
                          (h0eq ▸ hA0_3) (hAt_eq ▸ hAt3) (h0eq ▸ hA0_no1) (hAt_eq ▸ hm0)
                      have hdiff_ne : (A t \ A (0 : Fin 7)).Nonempty := by
                        by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
                        exact hA0_ne_At (eq_of_subset_of_card_le hemp (by omega)).symm
                      obtain ⟨u, hu⟩ := hdiff_ne
                      have huA := (mem_sdiff.mp hu).1; have hunot0 := (mem_sdiff.mp hu).2
                      have hpf0 : (Finset.univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ u ∈ A t').card = 0 := by
                        rw [card_eq_zero]; ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
                        rintro ⟨hx1, hxu⟩
                        have hx0 : x = (0 : Fin 7) := Fin.ext (by show x.1 = 0; omega)
                        exact hunot0 (hx0 ▸ hxu)
                      refine ⟨u, huA, ?_⟩
                      dsimp only [score]; rw [if_pos h6, hpf0]; split_ifs <;> omega
              obtain ⟨u, huA, hu3⟩ := hex3
              have hsub : ((A t).filter fun v => score t v ≤ 2) ⊆ (A t).erase u := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem huA, hAt3])
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t = 6: A 6 = A6 (card <= 4, if card = 4 then s in A6 with score >= 4, all v in A6 have score >= 3)!
      have hAt_eq : A t = A6 := dif_neg h6
      have ht6 : t.1 = 6 := by have := t.2; omega
      rw [hAt_eq]
      have hge3 : ∀ v ∈ A6, 3 ≤ score t v := fun v hv => by
        have hvP := hA6_sub_P hv
        have hle2 := (mem_filter.mp hvP).2
        have hge1 : 1 ≤ d3 v := by rw [hd3_def v, hL3]; exact H.d3_ge_one v
        dsimp only [score]; rw [if_neg h6, ht6, hcard_lt6 v]
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hv]; split_ifs <;> omega
      have hs_ge4 : s ∈ A6 → 4 ≤ score t s := fun hsA6 => by
        have hsP := hA6_sub_P hsA6
        have hle2 := (mem_filter.mp hsP).2
        have hge1 : 1 ≤ d3 s := by rw [hd3_def s, hL3]; exact H.d3_ge_one s
        dsimp only [score]; rw [if_neg h6, ht6, hcard_lt6 s]
        dsimp only [need_rem, need]; rw [if_pos hle2, if_pos hsA6, if_pos rfl]; split_ifs <;> omega
      by_cases hb2 : b ≤ 2
      · have hemp : (A6.filter fun v => score t v ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hv, hsc⟩; have := hge3 v hv; omega
        rw [hemp, card_empty]; omega
      · by_cases hb3 : b = 3
        · subst hb3
          by_cases hle3 : A6.card ≤ 3
          · exact (card_le_card (filter_subset _ _)).trans hle3
          · have hA6_4 : A6.card = 4 := by omega
            have hPt0_ne : Pt0.Nonempty := card_pos.mp (by omega : 0 < Pt0.card)
            have hsA6 := hs_A6_of hPt0_ne
            have hsub : (A6.filter fun v => score t v ≤ 3) ⊆ A6.erase s := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := hs_ge4 hsA6; have := (mem_filter.mp hv).2; omega,
                (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsA6, hA6_4])
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
  subst hL3
  exact close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov cols hcols_inj s A hneed_eq score hscore_le hscore_cnt

/-- Top-level Outcome A (`C1b-small`) closer: closes `¬ C2 ∧ ¬ C3 ∧ |T| = 7 ∧ |P| <= 5`! -/
lemma close_of_outcome_A_smallP (L : Finset (Finset (Fin 13)))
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
    (hT7 : ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).card = 7)
    (hnotC2 : ∀ c : Fin 6, (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c ∈ H.hit t).card ≤ 6)
    (hnotC3 : ∀ S3 : Finset (Fin 6), S3.card = 3 →
      (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => H.hit t = S3).card ≤ 3)
    (hP_le5 : (Finset.univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T := L3.filter fun b => H.v0 ∉ b
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hN1_le4 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card ≤ 4 :=
    outcomeA_n1_le4 L L3 rfl hlin hb3 H T rfl hT7 d3 (fun _ => rfl) hP_le5
  have hN2_le7 : (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card ≤ 7 :=
    (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; change d3 v ≤ 2; omega⟩).trans
      (hP_le5.trans (by omega))
  obtain ⟨t0, ht0, ht0_0, ht0_le1, f, hf⟩ :=
    outcomeA_coloring L L3 rfl hlin hb3 H T rfl hT7 hnotC2 hnotC3 d3 (fun _ => rfl) hN2_le7
  obtain ⟨c3, S, hc3, hS_cov, hS_eq, hS_t0, hS_v0, hS_card, hS_t0_card, hS_inter_P⟩ :=
    outcomeA_k7_of_bij L L3 rfl hlin hb3 H T rfl t0 ht0 f hf
  by_cases h41 : (Finset.univ.filter fun v : Fin 13 => d3 v = 1).card = 4 ∧
      (Finset.univ.filter fun v : Fin 13 => d3 v = 2).card = 1
  · exact outcomeA_close_4_1 L L3 rfl hsize hlin hcov hb3 hMcore H T rfl d3 (fun _ => rfl)
      t0 ht0 f hf c3 S hc3 hS_cov hS_eq hS_t0 hS_v0 hS_card hS_t0_card h41.1 h41.2
      (ht0_0 (by omega))
  · exact outcomeA_close_sum16 L L3 rfl hsize hlin hcov hb3 hMcore H T rfl d3 (fun _ => rfl)
      t0 ht0 f hf c3 S hc3 hS_cov hS_eq hS_t0 hS_v0 hS_card hS_t0_card hS_inter_P
      hP_le5 hN1_le4 h41 ht0_le1

end E19H1OutcomeA

open Finset E19H1Infra in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro L L3 hsize hlin hcov hb3 hMcore v0 hv0 Star T hT7 hnoC2 hnoC3 hP_le5
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let star : Fin 6 → Finset (Fin 13) := fun c => (eqv c).1
  obtain ⟨H, hv0H, _⟩ := build_H1Star_from_star L hlin hb3 v0 hv0 star
    (fun c1 c2 h => eqv.injective (Subtype.ext h))
    (fun c => by
      have hm := (eqv c).2
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2⟩)
  have hT_eq : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by dsimp only [T, L3]; rw [hv0H]
  have hStar_eq : Star = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := by dsimp only [Star, L3]; rw [hv0H]
  have hnotC2_le6 : ∀ c : Fin 6, (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c ∈ H.hit t).card ≤ 6 := fun c => by
    have hsStar : H.starTri c ∈ Star := hStar_eq.symm ▸ mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
    obtain ⟨t0, ht0T, hdisj⟩ := hnoC2 (H.starTri c) hsStar
    have ht0' : t0 ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := hT_eq ▸ ht0T
    have hcnot : c ∉ H.hit t0 := fun hm => by
      have hne := (H.hit_mem_iff_nonempty t0 (mem_filter.mp ht0').2 c).mp hm
      exact not_disjoint_iff_nonempty_inter.mpr hne hdisj
    have hsub : (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => c ∈ H.hit t) ⊆
        ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).erase t0 := fun t ht =>
      mem_erase.mpr ⟨fun h => hcnot (h ▸ (mem_filter.mp ht).2), (mem_filter.mp ht).1⟩
    have hcard_er : (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).erase t0).card = 6 := by
      rw [card_erase_of_mem ht0', ← hT_eq, hT7]
    exact (card_le_card hsub).trans (le_of_eq hcard_er)
  have hnotC3_H : ∀ S3 : Finset (Fin 6), S3.card = 3 →
      (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => H.hit t = S3).card ≤ 3 := fun S3 _ => by
    have hsub_star : S3.image H.starTri ⊆ Star := fun s hs => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp hs; exact hStar_eq.symm ▸ mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
    have hsub_t : (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter fun t => H.hit t = S3) ⊆
        T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3.image H.starTri := fun t ht => by
      have ht' := (mem_filter.mp ht).1; have hhit := (mem_filter.mp ht).2
      refine mem_filter.mpr ⟨hT_eq.symm ▸ ht', ?_⟩
      rw [hStar_eq, H.star_hit_eq_image t (mem_filter.mp ht').2, hhit]
    exact (card_le_card hsub_t).trans (hnoC3 (S3.image H.starTri) hsub_star)
  exact E19H1OutcomeA.close_of_outcome_A_smallP L hsize hlin hcov hb3 hMcore H (hT_eq ▸ hT7) hnotC2_le6 hnotC3_H hP_le5
