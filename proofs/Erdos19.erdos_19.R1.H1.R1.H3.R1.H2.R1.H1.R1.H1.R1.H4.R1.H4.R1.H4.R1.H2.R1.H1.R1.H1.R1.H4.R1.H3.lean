import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4.R1.H3` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`, Balanced `k = 6` Closer `m ∈ {5, 6}`)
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
# H1 Balanced k=6 Closer (`h1_bal6.lean`)

Proves `close_of_bal6_H1` for both:
- `m = 6` (`|T| = 6`, all 6 colors have `|S c| <= 6` and `H.v0 in S c`), and
- `m = 5` (`|T| = 7`, `|P| >= 6`, 5 colors have `|S c| <= 6` and `H.v0 in S c`).
-/

namespace E19H1Bal6

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

/-- Double-counting bounds on `|P|`, `|N1|`, `|N2|` for `H1Star L` with `|T| in {6, 7}`.
Uses `2 * k <= 3 + k * (k - 1) / 2`, `k <= 1 + k * (k - 1) / 2`,
`sum_{t in T} k_t = 3 * |T| - n2`, `sum_{t in T} k_t * (k_t - 1) <= r * (r - 1)`,
and `3 * |T| - n2 >= 2 * r` (since every vertex in `N3` has `d3_T >= 2`). -/
lemma bal6_deg_bounds (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card) :
    let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    (T.card = 6 →
      P.card ≤ 9 ∧ 2 * N1.card + N2.card ≤ 10 ∧
      6 ≤ 2 * N1.card + N2.card ∧
      4 * N1.card + 2 * N2.card - min 2 P.card ≤ 18 ∧
      (N1.card ≤ 1 → 4 * N1.card + 2 * N2.card - min 2 P.card ≤ 16) ∧
      (N1.card = 0 → P.card ≤ 9) ∧
      (N1.card = 1 → P.card ≤ 8)) ∧
    (T.card = 7 → 6 ≤ P.card →
      P.card ≤ 8 ∧ N1.card ≤ 3 ∧
      4 * N1.card + 2 * N2.card - 2 ≤ 16 ∧
      (N1.card ≤ 2 → 4 * N1.card + 2 * N2.card - 2 ≤ 14) ∧
      (4 * N1.card + 2 * N2.card - 2 = 16 → N1.card = 3 ∧ N2.card = 3) ∧
      (N1.card = 2 → N2.card = 4) ∧
      (N1.card = 1 → N2.card ≤ 6)) := by
  intro P N1 N2
  have hT_L3 : ∀ t ∈ T, t ∈ L3 := fun t ht => by
    have ht' : t ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ ht
    exact (mem_filter.mp ht').1
  have hT_nv0 : ∀ t ∈ T, H.v0 ∉ t := fun t ht => by
    have ht' : t ∈ L3.filter fun b => H.v0 ∉ b := hT_def ▸ ht
    exact (mem_filter.mp ht').2
  have hT_card3 : ∀ t ∈ T, t.card = 3 := fun t ht => by
    have hL3t := hT_L3 t ht
    rw [hL3] at hL3t
    have := (mem_filter.mp hL3t).2
    have := hb3 t (mem_filter.mp hL3t).1
    omega
  have hv0_d3 : d3 H.v0 = 6 := by rw [hd3_def, hL3]; exact H.d3_v0_eq_six
  have hd3_ge1 : ∀ v : Fin 13, 1 ≤ d3 v := fun v => by rw [hd3_def, hL3]; exact H.d3_ge_one v
  have hP_ne_v0 : ∀ v ∈ P, v ≠ H.v0 := fun v hv heq => by
    have := (mem_filter.mp hv).2; subst heq; omega
  have hP_part : P.card = N1.card + N2.card := by
    have hdisj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : P = N1 ∪ N2 := by
      ext v; simp only [P, N1, N2, mem_filter, mem_univ, true_and, mem_union]
      have := hd3_ge1 v; omega
    rw [hun, card_union_of_disjoint hdisj]
  let N3 := (Finset.univ.erase H.v0) \ P
  have hP_sub_er : P ⊆ Finset.univ.erase H.v0 := fun v hv => mem_erase.mpr ⟨hP_ne_v0 v hv, mem_univ v⟩
  have hr_eq : N3.card + P.card = 12 := by
    have h1 := card_sdiff_add_card_eq_card hP_sub_er
    have h2 : (Finset.univ.erase H.v0).card = 12 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    change N3.card + P.card = (Finset.univ.erase H.v0).card at h1
    omega
  -- For every v != v0, d3_T v + 1 = d3 v (since v is in exactly 1 star triple H.starTri (H.colOf v))
  have hd3_T : ∀ v : Fin 13, v ≠ H.v0 → (T.filter fun t => v ∈ t).card + 1 = d3 v := by
    intro v hne
    have hst_L3 : H.starTri (H.colOf v) ∈ L3 := by rw [hL3]; exact H.hstar_mem (H.colOf v)
    have hv_st : v ∈ H.starTri (H.colOf v) := H.hcol_mem v hne
    have hsp : (L3.filter fun b => v ∈ b) =
        insert (H.starTri (H.colOf v)) (T.filter fun t => v ∈ t) := by
      ext b; simp only [mem_filter, mem_insert, hT_def]
      constructor
      · intro ⟨hbL3, hvb⟩
        by_cases hv0b : H.v0 ∈ b
        · left
          by_contra hneb
          have hL_b : b ∈ L := (mem_filter.mp (hL3 ▸ hbL3)).1
          have hL_st : H.starTri (H.colOf v) ∈ L := (mem_filter.mp (H.hstar_mem (H.colOf v))).1
          have h2 : {H.v0, v} ⊆ b ∩ H.starTri (H.colOf v) := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_inter.mpr ⟨hv0b, H.hstar_v0 _⟩
            · exact mem_inter.mpr ⟨hvb, hv_st⟩
          have hcard2 : 2 ≤ (b ∩ H.starTri (H.colOf v)).card :=
            (by rw [card_pair hne.symm] : ({H.v0, v} : Finset (Fin 13)).card = 2) ▸ card_le_card h2
          have := hlin b hL_b (H.starTri (H.colOf v)) hL_st hneb
          omega
        · exact Or.inr ⟨⟨hbL3, hv0b⟩, hvb⟩
      · rintro (rfl | ⟨⟨hbL3, _⟩, hvb⟩)
        · exact ⟨hst_L3, hv_st⟩
        · exact ⟨hbL3, hvb⟩
    have hnot : H.starTri (H.colOf v) ∉ T.filter fun t => v ∈ t := fun hm =>
      hT_nv0 _ (mem_filter.mp hm).1 (H.hstar_v0 _)
    rw [hd3_def v, hsp, card_insert_of_notMem hnot]
  -- Incidence sum: sum_{t in T} (t ∩ N3).card = 3 * T.card - N2.card
  have hinc_N3 : ∑ t ∈ T, (t ∩ N3).card + N2.card = 3 * T.card := by
    have htot : ∑ t ∈ T, t.card = 3 * T.card := by
      calc ∑ t ∈ T, t.card = ∑ _t ∈ T, 3 := sum_congr rfl fun t ht => hT_card3 t ht
        _ = 3 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hpart_t : ∀ t ∈ T, (t ∩ N3).card + (t ∩ N2).card = t.card := by
      intro t ht
      have hdisj : Disjoint (t ∩ N3) (t ∩ N2) := disjoint_left.mpr fun v h1 h2 => by
        have hN3 := (mem_inter.mp h1).2
        have hN2 := (mem_inter.mp h2).2
        have hP : v ∈ P := mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hN2).2; omega⟩
        exact (mem_sdiff.mp hN3).2 hP
      have hun : (t ∩ N3) ∪ (t ∩ N2) = t := by
        ext v; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨hvt, _⟩ | ⟨hvt, _⟩) <;> exact hvt
        · intro hvt
          have hnev0 : v ≠ H.v0 := fun heq => hT_nv0 t ht (heq ▸ hvt)
          by_cases hvP : v ∈ P
          · right
            refine ⟨hvt, mem_filter.mpr ⟨mem_univ v, ?_⟩⟩
            have hle2 := (mem_filter.mp hvP).2
            have hdt := hd3_T v hnev0
            have hpos : 1 ≤ (T.filter fun b => v ∈ b).card :=
              card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩
            omega
          · left; exact ⟨hvt, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnev0, mem_univ v⟩, hvP⟩⟩
      rw [← card_union_of_disjoint hdisj, hun]
    have hsum_N2 : ∑ t ∈ T, (t ∩ N2).card = N2.card := by
      calc ∑ t ∈ T, (t ∩ N2).card
          = ∑ t ∈ T, ∑ v ∈ N2, if v ∈ t then 1 else 0 := sum_congr rfl fun t _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter, and_comm]
        _ = ∑ v ∈ N2, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_comm
        _ = ∑ v ∈ N2, (T.filter fun t => v ∈ t).card := sum_congr rfl fun v _ => by
              rw [← card_filter]
        _ = ∑ _v ∈ N2, 1 := sum_congr rfl fun v hv => by
              have hd2 := (mem_filter.mp hv).2
              have hnev0 : v ≠ H.v0 := fun heq => by subst heq; omega
              have := hd3_T v hnev0; omega
        _ = N2.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hadd : ∑ t ∈ T, (t ∩ N3).card + ∑ t ∈ T, (t ∩ N2).card = ∑ t ∈ T, t.card := by
      rw [← sum_add_distrib]; exact sum_congr rfl hpart_t
    omega
  -- Lower bound: sum_{t in T} (t ∩ N3).card >= 2 * N3.card
  have hlb_N3 : 2 * N3.card ≤ ∑ t ∈ T, (t ∩ N3).card := by
    calc 2 * N3.card = ∑ _v ∈ N3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ N3, (T.filter fun t => v ∈ t).card := sum_le_sum fun v hv => by
            have h1 := mem_sdiff.mp hv
            have hnev0 : v ≠ H.v0 := (mem_erase.mp h1.1).1
            have hnotP : ¬ d3 v ≤ 2 := fun h => h1.2 (mem_filter.mpr ⟨mem_univ v, h⟩)
            have := hd3_T v hnev0; omega
      _ = ∑ v ∈ N3, ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => by
            rw [card_filter]
      _ = ∑ t ∈ T, ∑ v ∈ N3, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ T, (t ∩ N3).card := sum_congr rfl fun t _ => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_inter, mem_filter, and_comm]
  -- Pair-packing upper bound: sum_{t in T} k_t * (k_t - 1) <= r * (r - 1)
  have hpair_ub : ∑ t ∈ T, (t ∩ N3).card * ((t ∩ N3).card - 1) ≤ N3.card * (N3.card - 1) := by
    have hcard_off : ∀ s : Finset (Fin 13), s.offDiag.card = s.card * (s.card - 1) := fun s => by
      rw [offDiag_card]
      cases h : s.card with
      | zero => simp
      | succ n => simp [mul_add, add_mul]
    have hdisj_T : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        Disjoint ((t₁ ∩ N3).offDiag) ((t₂ ∩ N3).offDiag) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
      rw [mem_offDiag] at h1 h2
      have h2sub : ({a, b} : Finset (Fin 13)) ⊆ t₁ ∩ t₂ := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_inter.mp h1.1).1, (mem_inter.mp h2.1).1⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp h1.2.1).1, (mem_inter.mp h2.2.1).1⟩
      have hc2 : 2 ≤ (t₁ ∩ t₂).card := (card_pair h1.2.2) ▸ card_le_card h2sub
      have hL1 : t₁ ∈ L := (mem_filter.mp (hL3 ▸ hT_L3 t₁ ht₁)).1
      have hL2 : t₂ ∈ L := (mem_filter.mp (hL3 ▸ hT_L3 t₂ ht₂)).1
      have := hlin t₁ hL1 t₂ hL2 hne
      omega
    have hsub_off : T.biUnion (fun t => (t ∩ N3).offDiag) ⊆ N3.offDiag := by
      intro ⟨a, b⟩ hab
      obtain ⟨t, _, hmem⟩ := mem_biUnion.mp hab
      rw [mem_offDiag] at hmem ⊢
      exact ⟨(mem_inter.mp hmem.1).2, (mem_inter.mp hmem.2.1).2, hmem.2.2⟩
    calc ∑ t ∈ T, (t ∩ N3).card * ((t ∩ N3).card - 1)
        = ∑ t ∈ T, ((t ∩ N3).offDiag).card := sum_congr rfl fun t _ => (hcard_off (t ∩ N3)).symm
      _ = (T.biUnion fun t => (t ∩ N3).offDiag).card :=
          (card_biUnion fun t₁ ht₁ t₂ ht₂ hne => hdisj_T t₁ ht₁ t₂ ht₂ hne).symm
      _ ≤ N3.offDiag.card := card_le_card hsub_off
      _ = N3.card * (N3.card - 1) := hcard_off N3
  -- Pointwise inequalities for k <= 3:
  -- (I)  4 * k <= 6 + k * (k - 1)  =>  4 * (3 * |T| - n2) <= 6 * |T| + r * (r - 1)
  -- (II) 2 * k <= 2 + k * (k - 1)  =>  2 * (3 * |T| - n2) <= 2 * |T| + r * (r - 1)
  -- (III) k <= r                   =>  3 * |T| - n2 <= |T| * r
  have hineq1 : 4 * (∑ t ∈ T, (t ∩ N3).card) ≤ 6 * T.card + N3.card * (N3.card - 1) := by
    have hpt : ∀ t ∈ T, 4 * (t ∩ N3).card ≤ 6 + (t ∩ N3).card * ((t ∩ N3).card - 1) := by
      intro t ht
      have hle3 : (t ∩ N3).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hT_card3 t ht))
      interval_cases (t ∩ N3).card <;> omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hsum
    omega
  have hineq2 : 2 * (∑ t ∈ T, (t ∩ N3).card) ≤ 2 * T.card + N3.card * (N3.card - 1) := by
    have hpt : ∀ t ∈ T, 2 * (t ∩ N3).card ≤ 2 + (t ∩ N3).card * ((t ∩ N3).card - 1) := by
      intro t ht
      have hle3 : (t ∩ N3).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (hT_card3 t ht))
      interval_cases (t ∩ N3).card <;> omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hsum
    omega
  have hineq3 : ∑ t ∈ T, (t ∩ N3).card ≤ T.card * N3.card := by
    calc ∑ t ∈ T, (t ∩ N3).card
        ≤ ∑ _t ∈ T, N3.card := sum_le_sum fun t _ => card_le_card inter_subset_right
      _ = T.card * N3.card := by rw [sum_const, smul_eq_mul]
  have hr_le12 : N3.card ≤ 12 := by omega
  constructor
  · intro hT6
    rw [hT6] at hinc_N3 hineq1 hineq2 hineq3
    have hcases : N3.card ≤ 12 := hr_le12
    interval_cases N3.card <;> omega
  · intro hT7 hP6
    rw [hT7] at hinc_N3 hineq1 hineq2 hineq3
    have hcases : N3.card ≤ 6 := by omega
    interval_cases N3.card <;> omega

/-- Universal cut lemma for `bal6` (`m in {5, 6}`).
Given a schedule `Sch : Fin 13 -> Finset (Fin m)` and a cut `R : Finset (Fin m)` with `Q = univ \ R`
such that every `c in R`, `v in A c`, `c' in Q` satisfies `c' in Sch v \/ c' in forbid v`,
proves exact inequalities for `Q.card = 1, 2, 3, >= 4`. -/
lemma bal6_cut_ineqs {m : ℕ}
    (P N1 N2 tight2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (htight2_sub : tight2 ⊆ P)
    (Sch forbid : Fin 13 → Finset (Fin m))
    (need : Fin 13 → ℕ)
    (hneed_def : ∀ v : Fin 13, need v =
      if v ∈ N1 then 4 - (if v ∈ tight2 then 1 else 0)
      else if v ∈ N2 then 2 - (if v ∈ tight2 then 1 else 0)
      else 0)
    (hSch_c : ∀ v, (Sch v).card = need v)
    (_hSch_d : ∀ v, Disjoint (Sch v) (forbid v))
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard : ∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5)
    (hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hstar_pair : ∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4)
    (R : Finset (Fin m))
    (hRcut : ∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v) :
    let Q := Finset.univ \ R
    let load : Fin m → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
    (4 ≤ Q.card → ∑ c ∈ R, load c ≤ (N1 \ tight2).card) ∧
    (Q.card = 3 → ∑ c ∈ R, load c + (tight2 ∩ N1).card ≤ ∑ c ∈ Q, load c ∧
      (∑ c ∈ R, load c = ∑ c ∈ Q, load c →
        2 * ∑ c ∈ R, load c ≤ ∑ v ∈ P \ tight2, need v)) ∧
    (Q.card = 2 → ∃ c1 c2 : Fin m, c1 ≠ c2 ∧ Q = {c1, c2} ∧
      let N1F := N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v
      let B := N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v
      N1F.card + B.card ≤ 4 ∧ B.card ≤ 2 ∧
      ∑ c ∈ R, load c + (tight2 ∩ (N1F ∪ B)).card ≤ ∑ c ∈ Q, load c + 2 * (N1F.card + B.card)) ∧
    (Q.card = 1 → ∃ c_lo : Fin m, Q = {c_lo} ∧
      P.card ≤ load c_lo + (P.filter fun v => c_lo ∈ forbid v).card ∧
      P.card ≤ load c_lo + 5 ∧
      P.card ≤ load c_lo + 2 + N2.card) := by
  intro Q load
  have hsumR : ∑ c ∈ R, load c = ∑ v ∈ P, (Sch v ∩ R).card := by
    rw [sum_load_over_sub]
    symm
    refine sum_subset (subset_univ P) fun v _ hvP => ?_
    have hnot1 : v ∉ N1 := fun h => hvP (hP_un ▸ mem_union_left _ h)
    have hnot2 : v ∉ N2 := fun h => hvP (hP_un ▸ mem_union_right _ h)
    have hc0 : (Sch v).card = 0 := by rw [hSch_c v, hneed_def v, if_neg hnot1, if_neg hnot2]
    have : (Sch v ∩ R).card ≤ (Sch v).card := card_le_card inter_subset_left
    omega
  have hsumQ : ∑ c ∈ Q, load c = ∑ v ∈ P, (Sch v ∩ Q).card := by
    rw [sum_load_over_sub]
    symm
    refine sum_subset (subset_univ P) fun v _ hvP => ?_
    have hnot1 : v ∉ N1 := fun h => hvP (hP_un ▸ mem_union_left _ h)
    have hnot2 : v ∉ N2 := fun h => hvP (hP_un ▸ mem_union_right _ h)
    have hc0 : (Sch v).card = 0 := by rw [hSch_c v, hneed_def v, if_neg hnot1, if_neg hnot2]
    have : (Sch v ∩ Q).card ≤ (Sch v).card := card_le_card inter_subset_left
    omega
  have hpart_v : ∀ v : Fin 13, (Sch v ∩ R).card + (Sch v ∩ Q).card = need v := by
    intro v
    have hdisj : Disjoint (Sch v ∩ R) (Sch v ∩ Q) := disjoint_left.mpr fun c h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : (Sch v ∩ R) ∪ (Sch v ∩ Q) = Sch v := by
      ext c; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]
      tauto
    rw [← card_union_of_disjoint hdisj, hun, hSch_c v]
  have hQ_cov : ∀ v : Fin 13, (Sch v ∩ R).Nonempty →
      Q.card ≤ (Sch v ∩ Q).card + (forbid v ∩ Q).card := by
    intro v ⟨c, hc⟩
    have hcR : c ∈ R := (mem_inter.mp hc).2
    have hcS : c ∈ Sch v := (mem_inter.mp hc).1
    have hsub : Q ⊆ (Sch v ∩ Q) ∪ (forbid v ∩ Q) := fun c' hc' => by
      rcases hRcut c hcR v hcS c' (mem_sdiff.mp hc').2 with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨h1, hc'⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h2, hc'⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hQ_sub_card : ∀ v : Fin 13, (forbid v ∩ Q).card ≤ (forbid v).card := fun v =>
    card_le_card inter_subset_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: 4 <= Q.card
    intro hQ4
    rw [hsumR]
    have hpt : ∀ v ∈ P, (Sch v ∩ R).card ≤ if v ∈ N1 \ tight2 then 1 else 0 := by
      intro v hv
      by_cases hne : (Sch v ∩ R).Nonempty
      · have hcov := hQ_cov v hne
        have hfp := hQ_sub_card v
        have hpv := hpart_v v
        by_cases hv1 : v ∈ N1
        · have hf1 := hforb_N1 v hv1
          have hnd : need v = 4 - (if v ∈ tight2 then 1 else 0) := by rw [hneed_def v, if_pos hv1]
          by_cases hvt : v ∈ tight2
          · rw [if_pos hvt] at hnd; omega
          · rw [if_neg hvt] at hnd
            rw [if_pos (mem_sdiff.mpr ⟨hv1, hvt⟩)]; omega
        · have hv2 : v ∈ N2 := by
            rcases mem_union.mp (hP_un ▸ hv) with h | h
            · exact absurd h hv1
            · exact h
          have hf2 := hforb_N2 v hv2
          have hnd : need v = 2 - (if v ∈ tight2 then 1 else 0) := by
            rw [hneed_def v, if_neg hv1, if_pos hv2]
          omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    calc ∑ v ∈ P, (Sch v ∩ R).card
        ≤ ∑ v ∈ P, if v ∈ N1 \ tight2 then 1 else 0 := sum_le_sum hpt
      _ = (P.filter fun v => v ∈ N1 \ tight2).card := by rw [card_filter]
      _ ≤ (N1 \ tight2).card := card_le_card fun v hv => (mem_filter.mp hv).2
  · -- Part 2: Q.card = 3
    intro hQ3
    rw [hsumR, hsumQ]
    have hpt : ∀ v ∈ P, (Sch v ∩ R).card + (if v ∈ tight2 ∩ N1 then 1 else 0) ≤ (Sch v ∩ Q).card := by
      intro v hv
      have hpv := hpart_v v
      by_cases hne : (Sch v ∩ R).Nonempty
      · have hcov := hQ_cov v hne
        have hfp := hQ_sub_card v
        by_cases hv1 : v ∈ N1
        · have hf1 := hforb_N1 v hv1
          have hnd : need v = 4 - (if v ∈ tight2 then 1 else 0) := by rw [hneed_def v, if_pos hv1]
          by_cases hvt : v ∈ tight2
          · rw [if_pos hvt] at hnd
            rw [if_pos (mem_inter.mpr ⟨hvt, hv1⟩)]; omega
          · rw [if_neg hvt] at hnd
            rw [if_neg (fun hm => hvt (mem_inter.mp hm).1)]; omega
        · have hv2 : v ∈ N2 := (mem_union.mp (hP_un ▸ hv)).resolve_left hv1
          have hf2 := hforb_N2 v hv2
          have hnd : need v = 2 - (if v ∈ tight2 then 1 else 0) := by
            rw [hneed_def v, if_neg hv1, if_pos hv2]
          rw [if_neg (fun hm => hv1 (mem_inter.mp hm).2)]; omega
      · have h0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        by_cases hmem : v ∈ tight2 ∩ N1
        · rw [if_pos hmem]
          have hv1 := (mem_inter.mp hmem).2
          have hvt := (mem_inter.mp hmem).1
          have hnd : need v = 3 := by rw [hneed_def v, if_pos hv1, if_pos hvt]
          omega
        · rw [if_neg hmem]; omega
    have hle1 : ∑ v ∈ P, (Sch v ∩ R).card + (tight2 ∩ N1).card ≤ ∑ v ∈ P, (Sch v ∩ Q).card := by
      have hsum := sum_le_sum hpt
      rw [sum_add_distrib, ← card_filter] at hsum
      have heq_f : (P.filter fun v => v ∈ tight2 ∩ N1) = tight2 ∩ N1 := by
        ext v; simp only [mem_filter, mem_inter]
        exact ⟨fun h => h.2, fun h => ⟨htight2_sub h.1, h⟩⟩
      rw [heq_f] at hsum; exact hsum
    refine ⟨hle1, fun heq_RQ => ?_⟩
    -- If equality holds, then for every v in P, (Sch v ∩ R).card = (Sch v ∩ Q).card!
    have hpt_le : ∀ v ∈ P, (Sch v ∩ R).card ≤ (Sch v ∩ Q).card := fun v hv => by
      have := hpt v hv; split_ifs at this <;> omega
    have hpt_eq : ∀ v ∈ P, (Sch v ∩ R).card = (Sch v ∩ Q).card := by
      intro v hv
      by_contra hne
      have hlt : (Sch v ∩ R).card < (Sch v ∩ Q).card := lt_of_le_of_ne (hpt_le v hv) hne
      have hsum_lt : ∑ u ∈ P, (Sch u ∩ R).card < ∑ u ∈ P, (Sch u ∩ Q).card := by
        rw [← add_sum_erase P _ hv, ← add_sum_erase P _ hv]
        have hrest : ∑ u ∈ P.erase v, (Sch u ∩ R).card ≤ ∑ u ∈ P.erase v, (Sch u ∩ Q).card :=
          sum_le_sum fun u hu => hpt_le u (mem_of_mem_erase hu)
        omega
      omega
    -- Every v in tight2 has odd need (3 or 1), impossible to have (Sch v ∩ R).card = (Sch v ∩ Q).card!
    have htight_zero : ∀ v ∈ P, v ∈ tight2 → (Sch v ∩ R).card = 0 := by
      intro v hv hvt
      have heqv := hpt_eq v hv
      have hpv := hpart_v v
      by_cases hv1 : v ∈ N1
      · have hnd : need v = 3 := by rw [hneed_def v, if_pos hv1, if_pos hvt]
        omega
      · have hv2 : v ∈ N2 := (mem_union.mp (hP_un ▸ hv)).resolve_left hv1
        have hnd : need v = 1 := by rw [hneed_def v, if_neg hv1, if_pos hv2, if_pos hvt]
        omega
    have hsum_sdiff : ∑ v ∈ P, (Sch v ∩ R).card = ∑ v ∈ P \ tight2, (Sch v ∩ R).card := by
      symm
      refine sum_subset sdiff_subset fun v hv hnot => htight_zero v hv (by
        by_contra hnt; exact hnot (mem_sdiff.mpr ⟨hv, hnt⟩))
    rw [hsum_sdiff]
    calc 2 * ∑ v ∈ P \ tight2, (Sch v ∩ R).card
        = ∑ v ∈ P \ tight2, 2 * (Sch v ∩ R).card := by rw [mul_sum]
      _ ≤ ∑ v ∈ P \ tight2, need v := sum_le_sum fun v hv => by
            have hvP := (mem_sdiff.mp hv).1
            have := hpt_eq v hvP; have := hpart_v v; omega
  · -- Part 3: Q.card = 2
    intro hQ2
    obtain ⟨c1, c2, hne12, hQ12⟩ := card_eq_two.mp hQ2
    refine ⟨c1, c2, hne12, hQ12, ?_⟩
    dsimp only
    let N1F := N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v
    let B := N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v
    have hdisj_NB : Disjoint N1F B := disjoint_left.mpr fun v h1 h2 =>
      disjoint_left.mp hP_disj (mem_filter.mp h1).1 (mem_filter.mp h2).1
    have hNB_le4 : N1F.card + B.card ≤ 4 := by
      rw [← card_union_of_disjoint hdisj_NB]; exact hstar_pair c1 c2 hne12
    have hB_le2 : B.card ≤ 2 :=
      (card_le_card fun v hv => by
        have h := mem_filter.mp hv
        exact mem_filter.mpr ⟨hP_un ▸ mem_union_right _ h.1, h.2⟩).trans (hFinter c1 c2 hne12)
    refine ⟨hNB_le4, hB_le2, ?_⟩
    rw [hsumR, hsumQ]
    have hpt : ∀ v ∈ P, (Sch v ∩ R).card + (if v ∈ tight2 ∩ (N1F ∪ B) then 1 else 0) ≤
        (Sch v ∩ Q).card + (if v ∈ N1F ∪ B then 2 else 0) := by
      intro v hv
      have hpv := hpart_v v
      by_cases hne : (Sch v ∩ R).Nonempty
      · have hcov := hQ_cov v hne
        have hfp : (forbid v ∩ Q).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hQ2)
        by_cases hv1 : v ∈ N1
        · have hf1 := hforb_N1 v hv1
          have hnd : need v = 4 - (if v ∈ tight2 then 1 else 0) := by rw [hneed_def v, if_pos hv1]
          by_cases hF : c1 ∈ forbid v ∨ c2 ∈ forbid v
          · have hvNB : v ∈ N1F ∪ B := mem_union_left _ (mem_filter.mpr ⟨hv1, hF⟩)
            rw [if_pos hvNB]
            have hfq1 : (forbid v ∩ Q).card ≤ 1 := (hQ_sub_card v).trans hf1
            by_cases hvt : v ∈ tight2
            · rw [if_pos hvt] at hnd
              rw [if_pos (mem_inter.mpr ⟨hvt, hvNB⟩)]; omega
            · rw [if_neg hvt] at hnd
              rw [if_neg (fun hm => hvt (mem_inter.mp hm).1)]; omega
          · have hvNB : v ∉ N1F ∪ B := fun hm => by
              rcases mem_union.mp hm with h1 | h2
              · exact hF (mem_filter.mp h1).2
              · exact disjoint_left.mp hP_disj hv1 (mem_filter.mp h2).1
            rw [if_neg hvNB, if_neg (fun hm => hvNB (mem_inter.mp hm).2)]
            have hfq0 : (forbid v ∩ Q).card = 0 := by
              rw [card_eq_zero]; ext c; simp only [mem_inter, hQ12, mem_insert, mem_singleton, notMem_empty, iff_false]
              rintro ⟨hc1, rfl | rfl⟩
              · exact hF (Or.inl hc1)
              · exact hF (Or.inr hc1)
            omega
        · have hv2 : v ∈ N2 := (mem_union.mp (hP_un ▸ hv)).resolve_left hv1
          have hnd : need v = 2 - (if v ∈ tight2 then 1 else 0) := by
            rw [hneed_def v, if_neg hv1, if_pos hv2]
          by_cases hF : c1 ∈ forbid v ∧ c2 ∈ forbid v
          · have hvNB : v ∈ N1F ∪ B := mem_union_right _ (mem_filter.mpr ⟨hv2, hF⟩)
            rw [if_pos hvNB]
            by_cases hvt : v ∈ tight2
            · rw [if_pos hvt] at hnd
              rw [if_pos (mem_inter.mpr ⟨hvt, hvNB⟩)]; omega
            · rw [if_neg hvt] at hnd
              rw [if_neg (fun hm => hvt (mem_inter.mp hm).1)]; omega
          · have hvNB : v ∉ N1F ∪ B := fun hm => by
              rcases mem_union.mp hm with h1 | h2
              · exact hv1 (mem_filter.mp h1).1
              · exact hF (mem_filter.mp h2).2
            rw [if_neg hvNB, if_neg (fun hm => hvNB (mem_inter.mp hm).2)]
            have hfq1 : (forbid v ∩ Q).card ≤ 1 := by
              by_contra hgt
              have heq2 : (forbid v ∩ Q).card = 2 := by omega
              have heqQ : forbid v ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (by omega)
              have hc1Q : c1 ∈ Q := by rw [hQ12]; exact mem_insert_self c1 {c2}
              have hc2Q : c2 ∈ Q := by rw [hQ12]; exact mem_insert_of_mem (mem_singleton_self c2)
              rw [← heqQ] at hc1Q hc2Q
              exact hF ⟨(mem_inter.mp hc1Q).1, (mem_inter.mp hc2Q).1⟩
            omega
      · have h0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        by_cases hm : v ∈ N1F ∪ B
        · rw [if_pos hm]; split_ifs <;> omega
        · rw [if_neg hm, if_neg (fun h => hm (mem_inter.mp h).2)]; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← card_filter] at hsum
    have heq1 : (P.filter fun v => v ∈ tight2 ∩ (N1F ∪ B)) = tight2 ∩ (N1F ∪ B) := by
      ext v; simp only [mem_filter, mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨htight2_sub h.1, h⟩⟩
    have heq2 : ∑ v ∈ P, (if v ∈ N1F ∪ B then 2 else 0) = 2 * (N1F.card + B.card) := by
      calc ∑ v ∈ P, (if v ∈ N1F ∪ B then 2 else 0)
          = ∑ v ∈ P, 2 * (if v ∈ N1F ∪ B then 1 else 0) := sum_congr rfl fun v _ => by split_ifs <;> rfl
        _ = 2 * ∑ v ∈ P, (if v ∈ N1F ∪ B then 1 else 0) := by rw [← mul_sum]
        _ = 2 * (P.filter fun v => v ∈ N1F ∪ B).card := by rw [card_filter]
        _ = 2 * (N1F ∪ B).card := by
              congr 2; ext v; simp only [mem_filter, mem_union]
              exact ⟨fun h => h.2, fun h => ⟨hP_un ▸ (h.elim (fun h1 => mem_union_left _ (mem_filter.mp h1).1)
                (fun h2 => mem_union_right _ (mem_filter.mp h2).1)), h⟩⟩
        _ = 2 * (N1F.card + B.card) := by rw [card_union_of_disjoint hdisj_NB]
    rw [heq1, heq2] at hsum; exact hsum
  · -- Part 4: Q.card = 1
    intro hQ1
    obtain ⟨c_lo, hQlo⟩ := card_eq_one.mp hQ1
    refine ⟨c_lo, hQlo, ?_, ?_, ?_⟩
    · have hsub : P ⊆ (Finset.univ.filter fun v => c_lo ∈ Sch v) ∪ (P.filter fun v => c_lo ∈ forbid v) := by
        intro v hv
        by_cases hne : (Sch v ∩ R).Nonempty
        · obtain ⟨c, hc⟩ := hne
          have hnotR : c_lo ∉ R := (mem_sdiff.mp (hQlo ▸ mem_singleton_self c_lo)).2
          rcases hRcut c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c_lo hnotR with h1 | h2
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
        · have hR0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
          have hpos : 1 ≤ need v := by
            rcases mem_union.mp (hP_un ▸ hv) with hv1 | hv2
            · rw [hneed_def v, if_pos hv1]; split_ifs <;> omega
            · have hnot1 : v ∉ N1 := disjoint_right.mp hP_disj hv2
              rw [hneed_def v, if_neg hnot1, if_pos hv2]; split_ifs <;> omega
          have hQpos : 0 < (Sch v ∩ Q).card := by have := hpart_v v; omega
          obtain ⟨c, hc⟩ := card_pos.mp hQpos
          have hceq : c = c_lo := mem_singleton.mp (hQlo ▸ (mem_inter.mp hc).2)
          exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hceq ▸ (mem_inter.mp hc).1⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    · have h1 : P.card ≤ load c_lo + (P.filter fun v => c_lo ∈ forbid v).card := by
        have hsub : P ⊆ (Finset.univ.filter fun v => c_lo ∈ Sch v) ∪ (P.filter fun v => c_lo ∈ forbid v) := by
          intro v hv
          by_cases hne : (Sch v ∩ R).Nonempty
          · obtain ⟨c, hc⟩ := hne
            have hnotR : c_lo ∉ R := (mem_sdiff.mp (hQlo ▸ mem_singleton_self c_lo)).2
            rcases hRcut c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c_lo hnotR with h1 | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
          · have hR0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
            have hpos : 1 ≤ need v := by
              rcases mem_union.mp (hP_un ▸ hv) with hv1 | hv2
              · rw [hneed_def v, if_pos hv1]; split_ifs <;> omega
              · have hnot1 : v ∉ N1 := disjoint_right.mp hP_disj hv2
                rw [hneed_def v, if_neg hnot1, if_pos hv2]; split_ifs <;> omega
            have hQpos : 0 < (Sch v ∩ Q).card := by have := hpart_v v; omega
            obtain ⟨c, hc⟩ := card_pos.mp hQpos
            have hceq : c = c_lo := mem_singleton.mp (hQlo ▸ (mem_inter.mp hc).2)
            exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hceq ▸ (mem_inter.mp hc).1⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hF5 := hFcard c_lo
      omega
    · have h1 : P.card ≤ load c_lo + (P.filter fun v => c_lo ∈ forbid v).card := by
        have hsub : P ⊆ (Finset.univ.filter fun v => c_lo ∈ Sch v) ∪ (P.filter fun v => c_lo ∈ forbid v) := by
          intro v hv
          by_cases hne : (Sch v ∩ R).Nonempty
          · obtain ⟨c, hc⟩ := hne
            have hnotR : c_lo ∉ R := (mem_sdiff.mp (hQlo ▸ mem_singleton_self c_lo)).2
            rcases hRcut c (mem_inter.mp hc).2 v (mem_inter.mp hc).1 c_lo hnotR with h1 | h2
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
          · have hR0 : (Sch v ∩ R).card = 0 := by rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
            have hpos : 1 ≤ need v := by
              rcases mem_union.mp (hP_un ▸ hv) with hv1 | hv2
              · rw [hneed_def v, if_pos hv1]; split_ifs <;> omega
              · have hnot1 : v ∉ N1 := disjoint_right.mp hP_disj hv2
                rw [hneed_def v, if_neg hnot1, if_pos hv2]; split_ifs <;> omega
            have hQpos : 0 < (Sch v ∩ Q).card := by have := hpart_v v; omega
            obtain ⟨c, hc⟩ := card_pos.mp hQpos
            have hceq : c = c_lo := mem_singleton.mp (hQlo ▸ (mem_inter.mp hc).2)
            exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hceq ▸ (mem_inter.mp hc).1⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hFsub : (P.filter fun v => c_lo ∈ forbid v) ⊆
          (N1.filter fun v => c_lo ∈ forbid v) ∪ N2 := fun v hv => by
        have h := mem_filter.mp hv
        rcases mem_union.mp (hP_un ▸ h.1) with hv1 | hv2
        · exact mem_union_left _ (mem_filter.mpr ⟨hv1, h.2⟩)
        · exact mem_union_right _ hv2
      have hF_ub : (P.filter fun v => c_lo ∈ forbid v).card ≤ 2 + N2.card :=
        (card_le_card hFsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (hFcard_N1 c_lo) _))
      omega

/-- Helper: union of augmenting-path cuts for all colors in a set `Hset` against a low-load color `c_lo`. -/
lemma union_cuts_of_hcut {m : ℕ}
    (Sch forbid : Fin 13 → Finset (Fin m))
    (hcut : ∀ c_hi c_lo : Fin m,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin m), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (Lhi : ℕ) (Hset : Finset (Fin m)) (c_lo : Fin m)
    (hH_load : ∀ c ∈ Hset, (Finset.univ.filter fun v => c ∈ Sch v).card = Lhi)
    (hgap : (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤ Lhi) :
    ∃ R : Finset (Fin m), Hset ⊆ R ∧ c_lo ∉ R ∧
      (∀ c ∈ R, Lhi - 1 ≤ (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
      (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v) := by
  have hex : ∀ c ∈ Hset, ∃ Rc : Finset (Fin m), c ∈ Rc ∧ c_lo ∉ Rc ∧
      (∀ x ∈ Rc, Lhi - 1 ≤ (Finset.univ.filter fun v => x ∈ Sch v).card) ∧
      (∀ x ∈ Rc, ∀ v : Fin 13, x ∈ Sch v → ∀ c' ∉ Rc, c' ∈ Sch v ∨ c' ∈ forbid v) := by
    intro c hc
    have hlc := hH_load c hc
    obtain ⟨Rc, h1, h2, h3, h4⟩ := hcut c c_lo (by omega)
    exact ⟨Rc, h1, h2, fun x hx => by have := h3 x hx; omega, h4⟩
  choose Rof hRof using hex
  let R := Hset.attach.biUnion fun c => Rof c.1 c.2
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact mem_biUnion.mpr ⟨⟨c, hc⟩, mem_attach _ _, (hRof c hc).1⟩
  · intro hm
    obtain ⟨⟨c, hc⟩, _, hm'⟩ := mem_biUnion.mp hm
    exact (hRof c hc).2.1 hm'
  · intro x hx
    obtain ⟨⟨c, hc⟩, _, hm'⟩ := mem_biUnion.mp hx
    exact (hRof c hc).2.2.1 x hm'
  · intro x hx v hvx c' hc'notR
    obtain ⟨⟨c, hc⟩, _, hm'⟩ := mem_biUnion.mp hx
    have hc'notRc : c' ∉ Rof c hc := fun h => hc'notR (mem_biUnion.mpr ⟨⟨c, hc⟩, mem_attach _ _, h⟩)
    exact (hRof c hc).2.2.2 x hm' v hvx c' hc'notRc

/-- Helper: `load c <= 4` for all `c : Fin m`. -/
private lemma bal6_load_le4 {m : ℕ} (hm56 : m = 5 ∨ m = 6)
    (P N1 N2 tight2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (htight2_sub : tight2 ⊆ P)
    (htight2_card : tight2.card = min 2 P.card)
    (htight2_N1 : (tight2 ∩ N1).card = min 2 N1.card)
    (hm6_b : m = 6 → P.card ≤ 9 ∧ 2 * N1.card + N2.card ≤ 10 ∧
      4 * N1.card + 2 * N2.card - min 2 P.card ≤ 18 ∧
      (N1.card ≤ 1 → 4 * N1.card + 2 * N2.card - min 2 P.card ≤ 16) ∧
      (N1.card = 1 → P.card ≤ 8))
    (hm5_b : m = 5 → 6 ≤ P.card ∧ P.card ≤ 8 ∧ N1.card ≤ 3 ∧
      4 * N1.card + 2 * N2.card - 2 ≤ 16 ∧
      (N1.card ≤ 2 → 4 * N1.card + 2 * N2.card - 2 ≤ 14) ∧
      (4 * N1.card + 2 * N2.card - 2 = 16 → N1.card = 3 ∧ N2.card = 3) ∧
      (N1.card = 2 → N2.card = 4) ∧
      (N1.card = 1 → N2.card ≤ 6))
    (Sch forbid : Fin 13 → Finset (Fin m))
    (need : Fin 13 → ℕ)
    (hneed_def : ∀ v : Fin 13, need v =
      if v ∈ N1 then 4 - (if v ∈ tight2 then 1 else 0)
      else if v ∈ N2 then 2 - (if v ∈ tight2 then 1 else 0)
      else 0)
    (hSch_c : ∀ v, (Sch v).card = need v)
    (hSch_d : ∀ v, Disjoint (Sch v) (forbid v))
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard : ∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5)
    (hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hstar_pair : ∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4)
    (hcut : ∀ c_hi c_lo : Fin m,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin m), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v)) :
    ∀ c : Fin m, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 4 := by
  let load : Fin m → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have hsum_need : ∑ v : Fin 13, need v = 4 * N1.card + 2 * N2.card - min 2 P.card := by
    have hP_sum : ∑ v : Fin 13, need v = ∑ v ∈ P, need v := by
      symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
      rw [hneed_def v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
        if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
    rw [hP_sum]
    have hadd : ∑ v ∈ P, need v + tight2.card = 4 * N1.card + 2 * N2.card := by
      have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
        rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
        exact ⟨fun h => ⟨htight2_sub h, h⟩, fun h => h.2⟩
      rw [ht_sum, ← sum_add_distrib]
      have h1 : ∑ v ∈ P, (need v + if v ∈ tight2 then 1 else 0) =
          ∑ v ∈ N1, (need v + if v ∈ tight2 then 1 else 0) +
          ∑ v ∈ N2, (need v + if v ∈ tight2 then 1 else 0) := by
        rw [hP_un, sum_union hP_disj]
      rw [h1]
      have hN1s : ∑ v ∈ N1, (need v + if v ∈ tight2 then 1 else 0) = 4 * N1.card := by
        calc ∑ v ∈ N1, (need v + if v ∈ tight2 then 1 else 0)
            = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by
                rw [hneed_def v, if_pos hv]; split_ifs <;> omega
          _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hN2s : ∑ v ∈ N2, (need v + if v ∈ tight2 then 1 else 0) = 2 * N2.card := by
        calc ∑ v ∈ N2, (need v + if v ∈ tight2 then 1 else 0)
            = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
                rw [hneed_def v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv]; split_ifs <;> omega
          _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hsum_all : ∑ c : Fin m, load c = ∑ v : Fin 13, need v := sum_load_eq_sum_need Sch need hSch_c
  have hsum_ub : ∑ v : Fin 13, need v ≤ if m = 6 then 18 else 16 := by
    rcases hm56 with rfl | rfl
    · simp only [show (5 : ℕ) ≠ 6 by omega, ↓reduceIte]
      have hb := hm5_b rfl
      have hmin : min 2 P.card = 2 := by omega
      omega
    · simp only [↓reduceIte]; have hb := hm6_b rfl; omega
  have hsum_split : ∀ R : Finset (Fin m),
      ∑ c ∈ R, load c + ∑ c ∈ Finset.univ \ R, load c = ∑ v : Fin 13, need v := fun R => by
    rw [← hsum_all, add_comm, sum_sdiff (subset_univ R)]
  -- Step 1: Prove load c <= 4 for all c
  have hload_le4 : ∀ c : Fin m, load c ≤ 4 := by
    intro c_hi
    by_contra hgt
    have hge5 : 5 ≤ load c_hi := by omega
    have hex_lo : ∃ c_lo : Fin m, load c_lo ≤ 2 := by
      by_contra hno; push Not at hno
      have hsum_ge : 5 + 3 * (m - 1) ≤ ∑ c : Fin m, load c := by
        rw [← add_sum_erase Finset.univ load (mem_univ c_hi)]
        have hrest : 3 * (m - 1) ≤ ∑ c ∈ Finset.univ.erase c_hi, load c := by
          calc 3 * (m - 1) = ∑ _c ∈ Finset.univ.erase c_hi, 3 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, mul_comm]
            _ ≤ _ := sum_le_sum fun c _ => hno c
        omega
      rcases hm56 with rfl | rfl <;> simp only [↓reduceIte, show (5 : ℕ) ≠ 6 by omega] at hsum_ub <;> omega
    obtain ⟨c_lo, hlo⟩ := hex_lo
    obtain ⟨R, hcR, hclonotR, hRge4, hRcut⟩ := hcut c_hi c_lo (by change load c_lo + 2 ≤ load c_hi; omega)
    let Q := Finset.univ \ R
    have hRQ : R.card + Q.card = m := by
      have := card_sdiff_add_card_eq_card (subset_univ R)
      rw [card_univ, Fintype.card_fin] at this; change Q.card + R.card = m at this; omega
    have hRpos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hcR⟩
    have hQpos : 1 ≤ Q.card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
    have hsumR_lb : 4 * R.card + 1 ≤ ∑ c ∈ R, load c := by
      rw [← add_sum_erase R load hcR]
      have hrest : 4 * (R.card - 1) ≤ ∑ c ∈ R.erase c_hi, load c := by
        calc 4 * (R.card - 1) = ∑ _c ∈ R.erase c_hi, 4 := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem hcR, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => by
                have h := hRge4 c (mem_of_mem_erase hc)
                change load c_hi - 1 ≤ load c at h; omega
      omega
    have hsp : ∑ c ∈ R, load c + ∑ c ∈ Q, load c = ∑ v : Fin 13, need v := hsum_split R
    by_cases hQ4 : 4 ≤ Q.card
    · have h1 : ∑ c ∈ R, load c ≤ (N1 \ tight2).card :=
        (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
          Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).1 hQ4
      have hN1_ub : (N1 \ tight2).card ≤ 3 := by
        have hs : (N1 \ tight2).card + (tight2 ∩ N1).card = N1.card := by
          have := card_sdiff_add_card_inter N1 tight2
          rw [inter_comm] at this; exact this
        have hN1_le5 : N1.card ≤ 5 := by
          rcases hm56 with rfl | rfl
          · have := (hm5_b rfl).2.2.1; omega
          · have := (hm6_b rfl).2.1; omega
        omega
      omega
    · by_cases hQ3 : Q.card = 3
      · have h1 : ∑ c ∈ R, load c + (tight2 ∩ N1).card ≤ ∑ c ∈ Q, load c :=
          ((bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
            Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).2.1 hQ3).1
        rcases hm56 with rfl | rfl
        · simp only [show (5 : ℕ) ≠ 6 by omega, ↓reduceIte] at hsum_ub; omega
        · simp only [↓reduceIte] at hsum_ub; omega
      · by_cases hQ2 : Q.card = 2
        · obtain ⟨c1, c2, _, _, hNB4, _, hdiff⟩ :=
            (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
              Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).2.2.1 hQ2
          change ∑ c ∈ R, load c + _ ≤ ∑ c ∈ Q, load c + 2 * _ at hdiff
          rcases hm56 with rfl | rfl
          · simp only [show (5 : ℕ) ≠ 6 by omega, ↓reduceIte] at hsum_ub; omega
          · simp only [↓reduceIte] at hsum_ub; omega
        · rcases hm56 with rfl | rfl
          · simp only [show (5 : ℕ) ≠ 6 by omega, ↓reduceIte] at hsum_ub; omega
          · simp only [↓reduceIte] at hsum_ub; omega
  exact hload_le4

/-- Helper: analyze `R = union_cuts(C4, c_lo)` for `bal6_load_bounds`. -/
private lemma bal6_cut_C4 {m : ℕ} (hm56 : m = 5 ∨ m = 6)
    (P N1 N2 tight2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (htight2_sub : tight2 ⊆ P)
    (htight2_card : tight2.card = min 2 P.card)
    (htight2_N1 : (tight2 ∩ N1).card = min 2 N1.card)
    (hm6_b : m = 6 → P.card ≤ 9 ∧ 2 * N1.card + N2.card ≤ 10 ∧
      4 * N1.card + 2 * N2.card - min 2 P.card ≤ 18 ∧
      (N1.card ≤ 1 → 4 * N1.card + 2 * N2.card - min 2 P.card ≤ 16) ∧
      (N1.card = 1 → P.card ≤ 8))
    (hm5_b : m = 5 → 6 ≤ P.card ∧ P.card ≤ 8 ∧ N1.card ≤ 3 ∧
      4 * N1.card + 2 * N2.card - 2 ≤ 16 ∧
      (N1.card ≤ 2 → 4 * N1.card + 2 * N2.card - 2 ≤ 14) ∧
      (4 * N1.card + 2 * N2.card - 2 = 16 → N1.card = 3 ∧ N2.card = 3) ∧
      (N1.card = 2 → N2.card = 4) ∧
      (N1.card = 1 → N2.card ≤ 6))
    (Sch forbid : Fin 13 → Finset (Fin m))
    (need : Fin 13 → ℕ)
    (hneed_def : ∀ v : Fin 13, need v =
      if v ∈ N1 then 4 - (if v ∈ tight2 then 1 else 0)
      else if v ∈ N2 then 2 - (if v ∈ tight2 then 1 else 0)
      else 0)
    (hSch_c : ∀ v, (Sch v).card = need v)
    (hSch_d : ∀ v, Disjoint (Sch v) (forbid v))
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard : ∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5)
    (hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hstar_pair : ∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4)
    (hcut : ∀ c_hi c_lo : Fin m,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin m), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (load : Fin m → ℕ)
    (hload_def : ∀ c : Fin m, load c = (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card)
    (hload_le4 : ∀ c : Fin m, load c ≤ 4)
    (C4 : Finset (Fin m))
    (hC4_def : C4 = Finset.univ.filter fun c : Fin m => load c = 4)
    (c_lo : Fin m)
    (hC4ne : C4.Nonempty)
    (hlo : load c_lo ≤ 2) :
    ∃ R : Finset (Fin m), C4 ⊆ R ∧ c_lo ∉ R ∧
      3 * R.card + C4.card ≤ ∑ c ∈ R, load c ∧
      (Finset.univ \ R).card ≤ 2 ∧
      ((Finset.univ \ R).card = 2 →
        ∃ c1 c2 : Fin m, c1 ≠ c2 ∧ Finset.univ \ R = {c1, c2} ∧
        let N1F := N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v
        ((m = 6 ∧ C4.card = 1 ∧ ∑ v : Fin 13, need v = 18 ∧ N1.card = 4 ∧ N2.card = 2) ∨
         (m = 5 ∧ C4.card = 1 ∧ ∑ v : Fin 13, need v = 14 ∧ N1.card = 2 ∧ N2.card = 4 ∧ N1F.card = 2) ∨
         (m = 5 ∧ C4.card ≤ 2 ∧ ∑ v : Fin 13, need v = 16 ∧ N1.card = 3 ∧ N2.card = 3))) ∧
      ((Finset.univ \ R).card = 1 →
        Finset.univ \ R = {c_lo} ∧
        P.card ≤ load c_lo + (P.filter fun v => c_lo ∈ forbid v).card ∧
        P.card ≤ load c_lo + 5 ∧ P.card ≤ load c_lo + 2 + N2.card) := by
  have hC4_mem : ∀ c : Fin m, c ∈ C4 ↔ load c = 4 := fun c => by rw [hC4_def, mem_filter]; simp
  have hload_eq : load = fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card := funext hload_def
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have hsum_need : ∑ v : Fin 13, need v = 4 * N1.card + 2 * N2.card - min 2 P.card := by
    have hP_sum : ∑ v : Fin 13, need v = ∑ v ∈ P, need v := by
      symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
      rw [hneed_def v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
        if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
    rw [hP_sum]
    have hadd : ∑ v ∈ P, need v + tight2.card = 4 * N1.card + 2 * N2.card := by
      have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
        rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
        exact ⟨fun h => ⟨htight2_sub h, h⟩, fun h => h.2⟩
      rw [ht_sum, ← sum_add_distrib, hP_un, sum_union hP_disj]
      have hN1s : ∑ v ∈ N1, (need v + if v ∈ tight2 then 1 else 0) = 4 * N1.card := by
        calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by rw [hneed_def v, if_pos hv]; split_ifs <;> omega
          _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hN2s : ∑ v ∈ N2, (need v + if v ∈ tight2 then 1 else 0) = 2 * N2.card := by
        calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
              rw [hneed_def v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv]; split_ifs <;> omega
          _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hsum_all : ∑ c : Fin m, load c = ∑ v : Fin 13, need v := by
    rw [hload_eq]; exact sum_load_eq_sum_need Sch need hSch_c
  have hsum_ub : ∑ v : Fin 13, need v ≤ if m = 6 then 18 else 16 := by
    rcases hm56 with rfl | rfl
    · simp only [show (5 : ℕ) ≠ 6 by omega, ↓reduceIte]
      have hb := hm5_b rfl
      have hmin : min 2 P.card = 2 := by omega
      rw [hmin] at hsum_need; omega
    · simp only [↓reduceIte]; have hb := hm6_b rfl; omega
  obtain ⟨R, hHR, hclonotR, hRge3, hRcut⟩ := union_cuts_of_hcut Sch forbid hcut 4 C4 c_lo
    (fun c hc => by rw [← hload_def c]; exact (hC4_mem c).mp hc) (by rw [← hload_def c_lo]; omega)
  let Q := Finset.univ \ R
  have hRQ : R.card + Q.card = m := by
    have := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ, Fintype.card_fin] at this; change Q.card + R.card = m at this; omega
  have hHcard : 1 ≤ C4.card := card_pos.mpr hC4ne
  have hRgeH : C4.card ≤ R.card := card_le_card hHR
  have hQpos : 1 ≤ Q.card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
  have hsumR_lb : 3 * R.card + C4.card ≤ ∑ c ∈ R, load c := by
    have hsp0 : ∑ c ∈ R, load c = ∑ c ∈ C4, load c + ∑ c ∈ R \ C4, load c := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hHR]
    rw [hsp0]
    have h1 : ∑ c ∈ C4, load c = 4 * C4.card := by
      calc ∑ c ∈ C4, load c = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (hC4_mem c).mp hc
        _ = 4 * C4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : 3 * (R.card - C4.card) ≤ ∑ c ∈ R \ C4, load c := by
      calc 3 * (R.card - C4.card) = ∑ _c ∈ R \ C4, 3 := by
              rw [sum_const, smul_eq_mul, card_sdiff_of_subset hHR, mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => by
              have h := hRge3 c (mem_sdiff.mp hc).1
              rw [← hload_def c] at h; omega
    omega
  have hsp : ∑ c ∈ R, load c + ∑ c ∈ Q, load c = ∑ v : Fin 13, need v := by
    rw [← hsum_all, add_comm]; exact sum_sdiff (subset_univ R)
  have hQ_le2 : Q.card ≤ 2 := by
    by_contra hgt
    by_cases hQ4 : 4 ≤ Q.card
    · have h1 : ∑ c ∈ R, load c ≤ (N1 \ tight2).card := by
        rw [hload_eq]
        exact (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
          Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).1 hQ4
      have hN1_ub : (N1 \ tight2).card ≤ 3 := by
        have hs : (N1 \ tight2).card + (tight2 ∩ N1).card = N1.card := by
          have := card_sdiff_add_card_inter N1 tight2; rw [inter_comm] at this; exact this
        have hN1_le5 : N1.card ≤ 5 := by
          rcases hm56 with rfl | rfl
          · have := (hm5_b rfl).2.2.1; omega
          · have := (hm6_b rfl).2.1; omega
        omega
      omega
    · have hQ3 : Q.card = 3 := by omega
      have h3 := (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
        Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).2.1 hQ3
      have h3a : ∑ c ∈ R, load c + (tight2 ∩ N1).card ≤ ∑ c ∈ Q, load c := by rw [hload_eq]; exact h3.1
      have h3b : ∑ c ∈ R, load c = ∑ c ∈ Q, load c → 2 * ∑ c ∈ R, load c ≤ ∑ v ∈ P \ tight2, need v := by
        rw [hload_eq]; exact h3.2
      clear h3
      rcases hm56 with hm5 | hm6
      · have hb := hm5_b hm5
        have hmin : min 2 P.card = 2 := min_eq_left (by have := hb.1; omega)
        rw [hmin] at hsum_need
        by_cases hN1_3 : N1.card = 3
        · have hclo_Q : c_lo ∈ Q := mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩
          have hsumQ_ub : ∑ c ∈ Q, load c ≤ 8 := by
            rw [← add_sum_erase Q load hclo_Q]
            have hrest : ∑ c ∈ Q.erase c_lo, load c ≤ 3 * (Q.card - 1) := by
              calc ∑ c ∈ Q.erase c_lo, load c
                  ≤ ∑ _c ∈ Q.erase c_lo, 3 := sum_le_sum fun c hc => by
                      have hnotR : c ∉ R := (mem_sdiff.mp (mem_of_mem_erase hc)).2
                      have hnot4 : load c ≠ 4 := fun h => hnotR (hHR ((hC4_mem c).mpr h))
                      have := hload_le4 c; omega
                _ = 3 * (Q.card - 1) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hclo_Q, mul_comm]
            omega
          omega
        · have hsn14 : ∑ v : Fin 13, need v ≤ 14 := by have := hb.2.2.2.2.1 (by omega); omega
          have heqRQ : ∑ c ∈ R, load c = ∑ c ∈ Q, load c := by omega
          have h2R := h3b heqRQ
          have ht2_sum : ∑ v ∈ P \ tight2, need v + ∑ v ∈ tight2, need v = ∑ v : Fin 13, need v := by
            have hP_sum : ∑ v : Fin 13, need v = ∑ v ∈ P, need v := by
              symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
              rw [hneed_def v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
                if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
            rw [hP_sum, ← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset htight2_sub]
          have ht2_ge2 : 2 ≤ ∑ v ∈ tight2, need v := by
            calc 2 = ∑ _v ∈ tight2, 1 := by rw [sum_const, smul_eq_mul, htight2_card, hmin, mul_one]
              _ ≤ ∑ v ∈ tight2, need v := sum_le_sum fun v hv => by
                    rcases mem_union.mp (hP_un ▸ htight2_sub hv) with hv1 | hv2
                    · rw [hneed_def v, if_pos hv1, if_pos hv]; omega
                    · rw [hneed_def v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_pos hv]
          omega
      · rw [if_pos hm6] at hsum_ub; omega
  refine ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, ?_, ?_⟩
  · intro hQ2
    have hQ2' : Q.card = 2 := hQ2
    obtain ⟨c1, c2, hne12, hQ12, hNB4, hB2, hdiff0⟩ :=
      (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
        Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).2.2.1 hQ2
    refine ⟨c1, c2, hne12, hQ12, ?_⟩
    dsimp only
    let N1F := N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v
    let B := N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v
    change N1F.card + B.card ≤ 4 at hNB4
    change B.card ≤ 2 at hB2
    have hdiff : ∑ c ∈ R, load c + (tight2 ∩ (N1F ∪ B)).card ≤
        ∑ c ∈ Q, load c + 2 * (N1F.card + B.card) := by rw [hload_eq]; exact hdiff0
    clear hdiff0
    have ht_N1F : (tight2 ∩ N1F).card ≤ (tight2 ∩ (N1F ∪ B)).card :=
      card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩
    have hN1F_sub : N1F ⊆ N1 := filter_subset _ _
    have hN1_lb : N1F.card ≤ N1.card := card_le_card hN1F_sub
    have ht_lb : (tight2 ∩ N1).card + N1F.card ≤ N1.card + (tight2 ∩ N1F).card := by
      have hun : (tight2 ∩ N1) ∪ N1F ⊆ N1 := union_subset inter_subset_right hN1F_sub
      have hinc := card_union_add_card_inter (tight2 ∩ N1) N1F
      have hinter : (tight2 ∩ N1) ∩ N1F = tight2 ∩ N1F := by
        ext v; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hN1F_sub h.2⟩, h.2⟩⟩
      rw [hinter] at hinc
      have := card_le_card hun
      omega
    rcases hm56 with hm5 | hm6
    · rcases hm5_b hm5 with ⟨hP6, hP8, hN1_3le, hsn_le16, hsn_le14, _, hN1_2_imp, _⟩
      have hmin : min 2 P.card = 2 := min_eq_left (by omega)
      rw [hmin] at hsum_need
      by_cases hN1_3 : N1.card = 3
      · right; right
        have hN2_3 : N2.card = 3 := by omega
        have hsn16 : ∑ v : Fin 13, need v = 16 := by omega
        have hH_le2 : C4.card ≤ 2 := by omega
        exact ⟨hm5, hH_le2, hsn16, hN1_3, hN2_3⟩
      · right; left
        have hsn14 : ∑ v : Fin 13, need v ≤ 14 := by have := hsn_le14 (by omega); omega
        have hN1_2 : N1.card = 2 := by omega
        have hN2_4 : N2.card = 4 := hN1_2_imp hN1_2
        exact ⟨hm5, by omega, by omega, hN1_2, hN2_4, by change N1F.card = 2; omega⟩
    · rcases hm6_b hm6 with ⟨hP9, h2N1, hsn_le18, _, _⟩
      have hB_le_N2 : B.card ≤ N2.card := card_le_card (filter_subset _ _)
      have hsn_eq18 : ∑ v : Fin 13, need v = 18 := by omega
      have hC4_1 : C4.card = 1 := by omega
      have hP2 : 2 ≤ P.card := by omega
      rw [min_eq_left hP2] at hsum_need hsn_le18
      have hN1_ge2 : 2 ≤ N1.card := by omega
      rw [min_eq_left hN1_ge2] at htight2_N1
      left
      exact ⟨hm6, hC4_1, hsn_eq18, by omega, by omega⟩
  · intro hQ1
    obtain ⟨c', hQc', hPF, hP5, hP2⟩ :=
      (bal6_cut_ineqs P N1 N2 tight2 hP_disj hP_un htight2_sub
        Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair R hRcut).2.2.2 hQ1
    have hceq : c' = c_lo := by
      have hm : c_lo ∈ Finset.univ \ R := mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩
      rw [hQc', mem_singleton] at hm; exact hm.symm
    subst hceq
    dsimp only at hPF hP5 hP2; rw [← hload_def c'] at hPF hP5 hP2
    exact ⟨hQc', hPF, hP5, hP2⟩

/-- Exact Stage 1 load bounds for `bal6` (`m in {5, 6}`). -/
lemma bal6_load_bounds {m : ℕ} (hm56 : m = 5 ∨ m = 6)
    (P N1 N2 tight2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (htight2_sub : tight2 ⊆ P)
    (htight2_card : tight2.card = min 2 P.card)
    (htight2_N1 : (tight2 ∩ N1).card = min 2 N1.card)
    (hm6_b : m = 6 → P.card ≤ 9 ∧ 2 * N1.card + N2.card ≤ 10 ∧
      4 * N1.card + 2 * N2.card - min 2 P.card ≤ 18 ∧
      (N1.card ≤ 1 → 4 * N1.card + 2 * N2.card - min 2 P.card ≤ 16) ∧
      (N1.card = 1 → P.card ≤ 8))
    (hm5_b : m = 5 → 6 ≤ P.card ∧ P.card ≤ 8 ∧ N1.card ≤ 3 ∧
      4 * N1.card + 2 * N2.card - 2 ≤ 16 ∧
      (N1.card ≤ 2 → 4 * N1.card + 2 * N2.card - 2 ≤ 14) ∧
      (4 * N1.card + 2 * N2.card - 2 = 16 → N1.card = 3 ∧ N2.card = 3) ∧
      (N1.card = 2 → N2.card = 4) ∧
      (N1.card = 1 → N2.card ≤ 6))
    (Sch forbid : Fin 13 → Finset (Fin m))
    (need : Fin 13 → ℕ)
    (hneed_def : ∀ v : Fin 13, need v =
      if v ∈ N1 then 4 - (if v ∈ tight2 then 1 else 0)
      else if v ∈ N2 then 2 - (if v ∈ tight2 then 1 else 0)
      else 0)
    (hSch_c : ∀ v, (Sch v).card = need v)
    (hSch_d : ∀ v, Disjoint (Sch v) (forbid v))
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard : ∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5)
    (hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hstar_pair : ∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4)
    (hcut : ∀ c_hi c_lo : Fin m,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin m), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v)) :
    let load : Fin m → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
    let C4 := Finset.univ.filter fun c : Fin m => load c = 4
    (∀ c : Fin m, load c ≤ 4) ∧
    (N1.card = 0 → ∀ c : Fin m, load c ≤ 3) ∧
    (m = 6 → (∑ v : Fin 13, need v ≤ 16 → ∀ c : Fin m, load c ≤ 3) ∧
      C4.card ≤ 1 ∧ (C4.card = 1 → ∑ v : Fin 13, need v = 18 ∧ 3 ≤ N1.card ∧
        ∃ c_lo : Fin m, load c_lo = 2 ∧ ∀ c : Fin m, c ∉ C4 → c ≠ c_lo → load c = 3)) ∧
    (m = 5 → (N1.card ≤ 1 → ∀ c : Fin m, load c ≤ 3) ∧
      (N1.card = 2 → C4.card ≤ 1) ∧
      (N1.card = 3 → C4.card ≤ 3 ∧
        (C4.card = 3 → ∃ c_lo c_3 : Fin m, c_lo ≠ c_3 ∧ load c_lo = 1 ∧ load c_3 = 3))) ∧
    (∀ c : Fin m, load c = 4 → ¬ (N1 ⊆ P.filter fun v => c ∈ forbid v)) := by
  intro load C4
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have hsum_need : ∑ v : Fin 13, need v = 4 * N1.card + 2 * N2.card - min 2 P.card := by
    have hP_sum : ∑ v : Fin 13, need v = ∑ v ∈ P, need v := by
      symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
      rw [hneed_def v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
        if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
    rw [hP_sum]
    have hadd : ∑ v ∈ P, need v + tight2.card = 4 * N1.card + 2 * N2.card := by
      have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
        rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
        exact ⟨fun h => ⟨htight2_sub h, h⟩, fun h => h.2⟩
      rw [ht_sum, ← sum_add_distrib, hP_un, sum_union hP_disj]
      have hN1s : ∑ v ∈ N1, (need v + if v ∈ tight2 then 1 else 0) = 4 * N1.card := by
        calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by rw [hneed_def v, if_pos hv]; split_ifs <;> omega
          _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hN2s : ∑ v ∈ N2, (need v + if v ∈ tight2 then 1 else 0) = 2 * N2.card := by
        calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
              rw [hneed_def v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv]; split_ifs <;> omega
          _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    omega
  have hsum_all : ∑ c : Fin m, load c = ∑ v : Fin 13, need v := sum_load_eq_sum_need Sch need hSch_c
  have hsum_split : ∀ R : Finset (Fin m),
      ∑ c ∈ R, load c + ∑ c ∈ Finset.univ \ R, load c = ∑ v : Fin 13, need v := fun R => by
    rw [← hsum_all, add_comm, sum_sdiff (subset_univ R)]
  have hload_le4 : ∀ c : Fin m, load c ≤ 4 :=
    bal6_load_le4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
      hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut
  -- Helper: when C4 is nonempty and sum_need < 3 * m + C4.card, there exists c_lo with load <= 2
  have hex_lo_of : C4.Nonempty → ∑ v : Fin 13, need v < 3 * m + C4.card →
      ∃ c_lo : Fin m, load c_lo ≤ 2 := by
    intro _ hlt
    by_contra hno; push Not at hno
    have hsp : ∑ c : Fin m, load c = ∑ c ∈ C4, load c + ∑ c ∈ Finset.univ \ C4, load c := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ C4)]
    have h1 : ∑ c ∈ C4, load c = 4 * C4.card := by
      calc ∑ c ∈ C4, load c = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 4 * C4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : 3 * (m - C4.card) ≤ ∑ c ∈ Finset.univ \ C4, load c := by
      calc 3 * (m - C4.card) = ∑ _c ∈ Finset.univ \ C4, 3 := by
              rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ C4), card_univ, Fintype.card_fin, mul_comm]
        _ ≤ _ := sum_le_sum fun c _ => hno c
    have hC4le : C4.card ≤ m := (card_le_card (subset_univ C4)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  -- Now prove all 4 remaining claims!
  have hm6_res : m = 6 → (∑ v : Fin 13, need v ≤ 16 → ∀ c : Fin m, load c ≤ 3) ∧
      C4.card ≤ 1 ∧ (C4.card = 1 → ∑ v : Fin 13, need v = 18 ∧ 3 ≤ N1.card ∧
        ∃ c_lo : Fin m, load c_lo = 2 ∧ ∀ c : Fin m, c ∉ C4 → c ≠ c_lo → load c = 3) := by
    intro hm6
    subst hm6
    have hb := hm6_b rfl
    have hC4_implies : C4.Nonempty → C4.card = 1 ∧ ∑ v : Fin 13, need v = 18 ∧ 3 ≤ N1.card := by
      intro hne
      have hlt : ∑ v : Fin 13, need v < 3 * 6 + C4.card := by have := card_pos.mpr hne; omega
      obtain ⟨c_lo, hlo⟩ := hex_lo_of hne hlt
      obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
        bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
          hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
      have hRQ : R.card + (Finset.univ \ R).card = 6 := by
        have := card_sdiff_add_card_eq_card (subset_univ R)
        rw [card_univ, Fintype.card_fin] at this; omega
      have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
      by_cases hq2 : (Finset.univ \ R).card = 2
      · obtain ⟨_, _, _, _, hdisj⟩ := hQ2 hq2
        rcases hdisj with ⟨_, h1, h2, h3, _⟩ | ⟨habs, _⟩ | ⟨habs, _⟩
        · exact ⟨h1, h2, by omega⟩
        · omega
        · omega
      · have hq1 : (Finset.univ \ R).card = 1 := by omega
        obtain ⟨hQlo, _, hP5, hP2⟩ := hQ1 hq1
        have hsp := hsum_split R
        have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load c_lo := by rw [hQlo, sum_singleton]
        have hC4_1 : C4.card = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ C4.card := by have := card_pos.mpr hne; omega
          -- R.card = 5, sumR >= 15 + 2 = 17 => load c_lo <= 1 => P <= 6 and P <= 3 + N2!
          -- And sum_need >= 17 => 4*N1 + 2*N2 - min 2 P >= 17!
          -- With P <= 6 and N1 + N2 = P <= 3 + N2 (so N1 <= 3): 4*N1 + 2*N2 = 2*N1 + 2*P <= 6 + 12 = 18!
          -- Wait: N1 <= 3 and P <= 6 => if N1 = 3, N2 <= 3 => 12 + 6 - 2 = 16 < 17!
          omega
        have hsn18 : ∑ v : Fin 13, need v = 18 := by
          by_contra hne18
          have hsn16 : ∑ v : Fin 13, need v ≤ 16 := by
            -- Note 4*N1 + 2*N2 - min 2 P is even whenever P >= 2 (and if P <= 1 then <= 4)!
            have : ∑ v : Fin 13, need v ≤ 18 := by omega
            have heven : 2 ∣ (∑ v : Fin 13, need v) ∨ ∑ v : Fin 13, need v ≤ 4 := by
              by_cases hP2' : 2 ≤ P.card
              · left; rw [hsum_need, min_eq_left hP2']; exact ⟨2 * N1.card + N2.card - 1, by omega⟩
              · right; omega
            omega
          -- load c_lo = 0 => P <= 5 and P <= 2 + N2 => N1 <= 2, while 4*N1 + 2*N2 - min 2 P >= 16!
          -- Wait: N1 <= 2 and P <= 5 => 4*N1 + 2*N2 = 2*N1 + 2*P <= 4 + 10 = 14 < 16!
          omega
        have hN1_ge3 : 3 ≤ N1.card := by
          -- load c_lo <= 2 => P <= 7 and 4*N1 + 2*N2 - min 2 P = 18 => 2*N1 + 2*P = 20 => N1 + P = 10 => N1 >= 3!
          omega
        exact ⟨hC4_1, hsn18, hN1_ge3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hle16 c
      by_contra hgt
      have hc4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, by have := hload_le4 c; omega⟩
      have := (hC4_implies ⟨c, hc4⟩).2.1; omega
    · by_cases hne : C4.Nonempty
      · exact le_of_eq (hC4_implies hne).1
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le 1
    · intro hC4_1
      have hne : C4.Nonempty := card_pos.mp (by omega)
      obtain ⟨_, hsn18, hN1_3⟩ := hC4_implies hne
      refine ⟨hsn18, hN1_3, ?_⟩
      -- Since C4 = {c_hi}, sum of other 5 colors is 14, each <= 3 => one has load <= 2!
      -- Could one have load <= 1? Then P <= 1 + 5 = 6 and P <= 1 + 2 + N2 (so N1 <= 3),
      -- giving 2*N1 + 2*P <= 6 + 12 = 18, so 4*N1 + 2*N2 - 2 <= 16 < 18!
      obtain ⟨c_lo, hlo⟩ := hex_lo_of hne (by omega)
      have hlo_eq2 : load c_lo = 2 := by
        by_contra hne2
        have hle1 : load c_lo ≤ 1 := by omega
        obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
        bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
          hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
        have hRQ : R.card + (Finset.univ \ R).card = 6 := by
          have := card_sdiff_add_card_eq_card (subset_univ R)
          rw [card_univ, Fintype.card_fin] at this; omega
        have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
        by_cases hq2 : (Finset.univ \ R).card = 2
        · -- Q = {c_lo, c_other}, c_other notin C4 => load c_other <= 3 => sumQ <= 1 + 3 = 4 => sumR >= 14!
          -- Wait: R.card = 4, C4.card = 1 => max sum on R is 4 + 3 + 3 + 3 = 13 < 14! Contradiction!
          have hclo_Q : c_lo ∈ Finset.univ \ R := mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩
          have hsumQ_ub : ∑ c ∈ Finset.univ \ R, load c ≤ 4 := by
            rw [← add_sum_erase (Finset.univ \ R) load hclo_Q]
            have hrest : ∑ c ∈ (Finset.univ \ R).erase c_lo, load c ≤ 3 * ((Finset.univ \ R).card - 1) := by
              calc ∑ c ∈ (Finset.univ \ R).erase c_lo, load c
                  ≤ ∑ _c ∈ (Finset.univ \ R).erase c_lo, 3 := sum_le_sum fun c hc => by
                      have hnotR : c ∉ R := (mem_sdiff.mp (mem_of_mem_erase hc)).2
                      have hnot4 : load c ≠ 4 := fun h => hnotR (hHR (mem_filter.mpr ⟨mem_univ c, h⟩))
                      have := hload_le4 c; omega
                _ = 3 * ((Finset.univ \ R).card - 1) := by
                      rw [sum_const, smul_eq_mul, card_erase_of_mem hclo_Q, mul_comm]
            omega
          have hsumR_ub : ∑ c ∈ R, load c ≤ 13 := by
            have hsp : ∑ c ∈ R, load c = ∑ c ∈ C4, load c + ∑ c ∈ R \ C4, load c := by
              rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hHR]
            rw [hsp]
            have h1 : ∑ c ∈ C4, load c = 4 := by
              calc ∑ c ∈ C4, load c = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
                _ = 4 := by rw [sum_const, smul_eq_mul, hC4_1]
            have h2 : ∑ c ∈ R \ C4, load c ≤ 3 * (R.card - C4.card) := by
              calc ∑ c ∈ R \ C4, load c
                  ≤ ∑ _c ∈ R \ C4, 3 := sum_le_sum fun c hc => by
                      have hnot4 : load c ≠ 4 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
                      have := hload_le4 c; omega
                _ = 3 * (R.card - C4.card) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hHR, mul_comm]
            omega
          have := hsum_split R; omega
        · have hq1 : (Finset.univ \ R).card = 1 := by omega
          obtain ⟨_, _, hP5, hP2⟩ := hQ1 hq1
          omega
      refine ⟨c_lo, hlo_eq2, fun c hcnotC4 hcne => ?_⟩
      have hle3 : load c ≤ 3 := by
        have hne4 : load c ≠ 4 := fun h => hcnotC4 (mem_filter.mpr ⟨mem_univ c, h⟩)
        have := hload_le4 c; omega
      by_contra hne3
      have hle2 : load c ≤ 2 := by omega
      -- Sum of all 6 colors <= 4 + 2 + 2 + 3 + 3 + 3 = 17 < 18!
      obtain ⟨c_hi, hC4eq⟩ := card_eq_one.mp hC4_1
      have hhi_mem : c_hi ∈ C4 := by rw [hC4eq]; exact mem_singleton_self c_hi
      have hhi_load : load c_hi = 4 := (mem_filter.mp hhi_mem).2
      have hne_hi_lo : c_lo ≠ c_hi := fun h => by rw [h] at hlo_eq2; omega
      have hne_c_hi : c ≠ c_hi := fun h => hcnotC4 (hC4eq ▸ mem_singleton.mpr h)
      have hsum_le17 : ∑ x : Fin 6, load x ≤ 17 := by
        rw [← add_sum_erase Finset.univ load (mem_univ c_hi)]
        rw [← add_sum_erase (Finset.univ.erase c_hi) load (mem_erase.mpr ⟨hne_hi_lo, mem_univ c_lo⟩)]
        rw [← add_sum_erase ((Finset.univ.erase c_hi).erase c_lo) load
          (mem_erase.mpr ⟨hcne, mem_erase.mpr ⟨hne_c_hi, mem_univ c⟩⟩)]
        have hrem : ∑ x ∈ ((Finset.univ.erase c_hi).erase c_lo).erase c, load x ≤ 9 := by
          calc ∑ x ∈ ((Finset.univ.erase c_hi).erase c_lo).erase c, load x
              ≤ ∑ _x ∈ ((Finset.univ.erase c_hi).erase c_lo).erase c, 3 := sum_le_sum fun x hx => by
                  have hne4 : load x ≠ 4 := fun h => by
                    have hm : x ∈ C4 := mem_filter.mpr ⟨mem_univ x, h⟩
                    rw [hC4eq, mem_singleton] at hm
                    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1 hm
                  have := hload_le4 x; omega
            _ = 9 := by
                  rw [sum_const, smul_eq_mul,
                    card_erase_of_mem (mem_erase.mpr ⟨hcne, mem_erase.mpr ⟨hne_c_hi, mem_univ c⟩⟩),
                    card_erase_of_mem (mem_erase.mpr ⟨hne_hi_lo, mem_univ c_lo⟩),
                    card_erase_of_mem (mem_univ c_hi), card_univ, Fintype.card_fin]
        omega
      omega
  have hm5_res : m = 5 → (N1.card ≤ 1 → ∀ c : Fin m, load c ≤ 3) ∧
      (N1.card = 2 → C4.card ≤ 1) ∧
      (N1.card = 3 → C4.card ≤ 3 ∧
        (C4.card = 3 → ∃ c_lo c_3 : Fin m, c_lo ≠ c_3 ∧ load c_lo = 1 ∧ load c_3 = 3)) := by
    intro hm5
    rcases hm5_b hm5 with ⟨hP6, hP8, hN1_3le, hsn_le16, hsn_le14, _, hN1_2_imp, _⟩
    have hmin : min 2 P.card = 2 := min_eq_left (by omega)
    rw [hmin] at hsum_need
    refine ⟨?_, ?_, ?_⟩
    · -- N1 <= 1 => load <= 3
      intro hN1_1 c
      by_contra hgt
      have hc4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, by have := hload_le4 c; omega⟩
      have hne : C4.Nonempty := ⟨c, hc4⟩
      have hC4_pos : 1 ≤ C4.card := card_pos.mpr hne
      have hsn14 : ∑ v : Fin 13, need v ≤ 14 := by have := hsn_le14 (by omega); omega
      obtain ⟨c_lo, hlo⟩ := hex_lo_of hne (by omega)
      obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
        bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
          hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
      have hRQ : R.card + (Finset.univ \ R).card = 5 := by
        have := card_sdiff_add_card_eq_card (subset_univ R)
        rw [card_univ, Fintype.card_fin] at this; omega
      have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
      by_cases hq2 : (Finset.univ \ R).card = 2
      · obtain ⟨_, _, _, _, hdisj⟩ := hQ2 hq2
        rcases hdisj with ⟨habs, _⟩ | ⟨_, _, _, hN1_2, _⟩ | ⟨_, _, _, hN1_3, _⟩ <;> omega
      · have hq1 : (Finset.univ \ R).card = 1 := by omega
        obtain ⟨hQlo, _, hP5, _⟩ := hQ1 hq1
        have hsp := hsum_split R
        have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load c_lo := by rw [hQlo, sum_singleton]
        omega
    · -- N1 = 2 => C4.card <= 1
      intro hN1_2
      by_contra hgt
      have hge2 : 2 ≤ C4.card := by omega
      have hne : C4.Nonempty := card_pos.mp (by omega)
      have hN2_4 : N2.card = 4 := hN1_2_imp hN1_2
      have hsn14 : ∑ v : Fin 13, need v = 14 := by omega
      obtain ⟨c_lo, hlo⟩ := hex_lo_of hne (by omega)
      obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
        bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
          hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
      have hRQ : R.card + (Finset.univ \ R).card = 5 := by
        have := card_sdiff_add_card_eq_card (subset_univ R)
        rw [card_univ, Fintype.card_fin] at this; omega
      have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
      by_cases hq2 : (Finset.univ \ R).card = 2
      · obtain ⟨_, _, _, _, hdisj⟩ := hQ2 hq2
        rcases hdisj with ⟨habs, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h3, _⟩ <;> omega
      · have hq1 : (Finset.univ \ R).card = 1 := by omega
        obtain ⟨hQlo, _, hP5, _⟩ := hQ1 hq1
        have hsp := hsum_split R
        have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load c_lo := by rw [hQlo, sum_singleton]
        omega
    · -- N1 = 3 => C4.card <= 3 and C4.card = 3 -> loads = (4,4,4,3,1)
      intro hN1_3
      have hN2_3 : N2.card = 3 := by omega
      have hsn16 : ∑ v : Fin 13, need v = 16 := by omega
      have hC4_le3 : C4.card ≤ 3 := by
        by_contra hgt
        have hge4 : 4 ≤ C4.card := by omega
        have hne : C4.Nonempty := card_pos.mp (by omega)
        obtain ⟨c_lo, hlo⟩ := hex_lo_of hne (by omega)
        obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
          bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
            hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
        have hRQ : R.card + (Finset.univ \ R).card = 5 := by
          have := card_sdiff_add_card_eq_card (subset_univ R)
          rw [card_univ, Fintype.card_fin] at this; omega
        have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
        by_cases hq2 : (Finset.univ \ R).card = 2
        · obtain ⟨_, _, _, _, hdisj⟩ := hQ2 hq2
          rcases hdisj with ⟨habs, _⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> omega
        · have hq1 : (Finset.univ \ R).card = 1 := by omega
          obtain ⟨hQlo, _, hP5, _⟩ := hQ1 hq1
          have hsp := hsum_split R
          have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load c_lo := by rw [hQlo, sum_singleton]
          omega
      refine ⟨hC4_le3, fun hC4_3 => ?_⟩
      have hrest_card : (Finset.univ \ C4).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ C4), card_univ, Fintype.card_fin]; omega
      obtain ⟨ca, cb, hne_ab, hab⟩ := card_eq_two.mp hrest_card
      have hca_le3 : load ca ≤ 3 := by
        have hnot4 : load ca ≠ 4 := fun h =>
          (mem_sdiff.mp (hab ▸ mem_insert_self ca {cb})).2 (mem_filter.mpr ⟨mem_univ ca, h⟩)
        have := hload_le4 ca; omega
      have hcb_le3 : load cb ≤ 3 := by
        have hnot4 : load cb ≠ 4 := fun h =>
          (mem_sdiff.mp (hab ▸ mem_insert_of_mem (mem_singleton_self cb))).2 (mem_filter.mpr ⟨mem_univ cb, h⟩)
        have := hload_le4 cb; omega
      have hsum_ab : load ca + load cb = 4 := by
        have hsp := hsum_split C4
        have hC4sum : ∑ c ∈ C4, load c = 12 := by
          calc ∑ c ∈ C4, load c = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
            _ = 12 := by rw [sum_const, smul_eq_mul, hC4_3]
        rw [hab, sum_pair hne_ab] at hsp; omega
      have hnot22 : ¬ (load ca = 2 ∧ load cb = 2) := by
        rintro ⟨ha2, hb2⟩
        have hne : C4.Nonempty := card_pos.mp (by omega)
        obtain ⟨R, hHR, hcanotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
          bal6_cut_C4 hm56 P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
            hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl ca hne (by omega)
        have hRQ : R.card + (Finset.univ \ R).card = 5 := by
          have := card_sdiff_add_card_eq_card (subset_univ R)
          rw [card_univ, Fintype.card_fin] at this; omega
        have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨ca, mem_sdiff.mpr ⟨mem_univ _, hcanotR⟩⟩
        by_cases hq2 : (Finset.univ \ R).card = 2
        · obtain ⟨_, _, _, _, hdisj⟩ := hQ2 hq2
          rcases hdisj with ⟨habs, _⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ <;> omega
        · have hq1 : (Finset.univ \ R).card = 1 := by omega
          obtain ⟨hQlo, _, _, _⟩ := hQ1 hq1
          have hsp := hsum_split R
          have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load ca := by rw [hQlo, sum_singleton]
          -- R.card = 4, C4.card = 3 => sumR >= 12 + 3 = 15, sumQ = 2 => sum = 17 > 16!
          omega
      by_cases ha1 : load ca = 1
      · exact ⟨ca, cb, hne_ab, ha1, by omega⟩
      · exact ⟨cb, ca, hne_ab.symm, by omega, by omega⟩
  have hN1_0 : N1.card = 0 → ∀ c : Fin m, load c ≤ 3 := by
    intro h0 c
    rcases hm56 with rfl | rfl
    · exact (hm5_res rfl).1 (by omega) c
    · exact (hm6_res rfl).1 (by have := (hm6_b rfl).2.2.2.1 (by omega); omega) c
  have hnot_sub : ∀ c : Fin m, load c = 4 → ¬ (N1 ⊆ P.filter fun v => c ∈ forbid v) := by
    intro c_hi h4 hsub
    have hN1_le2 : N1.card ≤ 2 := by
      have h1 : N1 ⊆ N1.filter fun v => c_hi ∈ forbid v := fun v hv =>
        mem_filter.mpr ⟨hv, (mem_filter.mp (hsub hv)).2⟩
      exact (card_le_card h1).trans (hFcard_N1 c_hi)
    rcases hm56 with rfl | rfl
    · -- m = 5: must have N1.card = 2 (since N1 <= 1 => load <= 3)
      have hne : C4.Nonempty := ⟨c_hi, mem_filter.mpr ⟨mem_univ c_hi, h4⟩⟩
      have hN1_ge2 : 2 ≤ N1.card := by
        by_contra hlt; have := (hm5_res rfl).1 (by omega) c_hi; omega
      have hN1_2 : N1.card = 2 := by omega
      have hC4_1 : C4.card = 1 := by have := (hm5_res rfl).2.1 hN1_2; have := card_pos.mpr hne; omega
      clear hm5_res hm6_res hN1_0
      have hb := hm5_b rfl
      have hN2_4 : N2.card = 4 := hb.2.2.2.2.2.2.1 hN1_2
      have hmin : min 2 P.card = 2 := by omega
      have hsn14 : ∑ v : Fin 13, need v = 14 := by rw [hmin] at hsum_need; omega
      obtain ⟨c_lo, hlo⟩ := hex_lo_of hne (by omega)
      obtain ⟨R, hHR, hclonotR, hsumR_lb, hQ_le2, hQ2, hQ1⟩ :=
        bal6_cut_C4 (Or.inl rfl) P N1 N2 tight2 hP_disj hP_un htight2_sub htight2_card htight2_N1
          hm6_b hm5_b Sch forbid need hneed_def hSch_c hSch_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut load (fun _ => rfl) hload_le4 C4 rfl c_lo hne hlo
      have hRQ : R.card + (Finset.univ \ R).card = 5 := by
        have := card_sdiff_add_card_eq_card (subset_univ R)
        rw [card_univ, Fintype.card_fin] at this; omega
      have hQpos : 1 ≤ (Finset.univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hclonotR⟩⟩
      -- Every v in N1 has forbid v = {c_hi} (since |forbid v| <= 1 and c_hi in forbid v)!
      have hforb_eq : ∀ v ∈ N1, ∀ c' : Fin 5, c' ∈ forbid v → c' = c_hi := by
        intro v hv c' hc'
        have h1 : c_hi ∈ forbid v := (mem_filter.mp (hsub hv)).2
        have hle1 := hforb_N1 v hv
        by_contra hne'
        have h2 : ({c', c_hi} : Finset (Fin 5)) ⊆ forbid v := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := (card_pair hne') ▸ card_le_card h2
        omega
      by_cases hq2 : (Finset.univ \ R).card = 2
      · obtain ⟨c1, c2, hne12, hQ12, hdisj⟩ := hQ2 hq2
        rcases hdisj with ⟨habs, _⟩ | ⟨_, _, _, _, _, hN1F2⟩ | ⟨_, _, _, h3, _⟩
        · omega
        · -- N1F.card = 2, so some v in N1 has c1 in forbid v or c2 in forbid v, hence c1 = c_hi or c2 = c_hi!
          -- Impossible because c_hi in C4 <= R while c1, c2 in univ \ R!
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v).card)
          have hv1 := (mem_filter.mp hv).1
          have hhi_R : c_hi ∈ R := hHR (mem_filter.mpr ⟨mem_univ c_hi, h4⟩)
          rcases (mem_filter.mp hv).2 with h1 | h2
          · have heq := hforb_eq v hv1 c1 h1
            have hnotR : c1 ∉ R := (mem_sdiff.mp (hQ12 ▸ mem_insert_self c1 {c2})).2
            exact hnotR (heq ▸ hhi_R)
          · have heq := hforb_eq v hv1 c2 h2
            have hnotR : c2 ∉ R := (mem_sdiff.mp (hQ12 ▸ mem_insert_of_mem (mem_singleton_self c2))).2
            exact hnotR (heq ▸ hhi_R)
        · omega
      · have hq1 : (Finset.univ \ R).card = 1 := by omega
        obtain ⟨hQlo, hPF, _, _⟩ := hQ1 hq1
        have hsp := hsum_split R
        have hsumQ_eq : ∑ c ∈ Finset.univ \ R, load c = load c_lo := by rw [hQlo, sum_singleton]
        -- sumR >= 12 + 1 = 13 => load c_lo <= 1!
        -- Meanwhile c_lo != c_hi, so N1 ∩ Fset c_lo = empty => Fset c_lo <= N2 => |Fset c_lo| <= 4!
        -- So P.card = 6 <= load c_lo + |Fset c_lo| <= 1 + 4 = 5! Contradiction!
        have hne_lo_hi : c_lo ≠ c_hi := fun h => hclonotR (h ▸ hHR (mem_filter.mpr ⟨mem_univ c_hi, h4⟩))
        have hF_sub_N2 : (P.filter fun v => c_lo ∈ forbid v) ⊆ N2 := fun v hv => by
          have h := mem_filter.mp hv
          rcases mem_union.mp (hP_un ▸ h.1) with hv1 | hv2
          · exact absurd (hforb_eq v hv1 c_lo h.2) hne_lo_hi
          · exact hv2
        have hF_le4 : (P.filter fun v => c_lo ∈ forbid v).card ≤ 4 := (card_le_card hF_sub_N2).trans (by omega)
        omega
    · -- m = 6: C4 nonempty => 3 <= N1.card, contradicting N1.card <= 2!
      have hc4 : c_hi ∈ C4 := mem_filter.mpr ⟨mem_univ c_hi, h4⟩
      have hC4_1 : C4.card = 1 := by
        have := (hm6_res rfl).2.1; have := card_pos.mpr ⟨c_hi, hc4⟩; omega
      have h3 := ((hm6_res rfl).2.2 hC4_1).2.1
      omega
  exact ⟨hload_le4, hN1_0, hm6_res, hm5_res, hnot_sub⟩

end E19H1Bal6


/-
# H1 Balanced k=6 Closer Part 2 (`h1_bal6_stage2.lean`)

Stage 2 peeling infrastructure, 2-swap / tight2-transfer primitives,
Stage 2 minimizer (`load4_bad = 0`, `K` peeled, `bad_C4_pair = 0`),
and top-level `close_of_bal6_H1`.
-/

namespace E19H1Bal6Stage2

open Finset E19BatchAEngine E19H1Infra E19H1Closers1 E19H1Bal6
open scoped Classical

/-- A subset `U : Finset (Fin m)` is peelable (right-to-left) relative to `tight2` and `A`
if there is an enumeration `u : Fin r -> Fin m` of `U` where each `A (u i)` has at most 2
vertices outside `tight2` and the union of earlier `A (u j)` (`j < i`). -/
def IsPeelClosed {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13))
    (U : Finset (Fin m)) : Prop :=
  ∃ (r : ℕ) (u : Fin r → Fin m), Function.Injective u ∧ Finset.univ.image u = U ∧
    ∀ i : Fin r,
      ((A (u i) \ tight2) \
        (Finset.univ.filter fun j : Fin r => j.1 < i.1).biUnion (fun j => A (u j))).card ≤ 2

/-- Graph connectivity on a Finset `C` with respect to an adjacency predicate `adj`. -/
def IsConn {m : ℕ} (adj : Fin m → Fin m → Prop) (C : Finset (Fin m)) : Prop :=
  ∀ S : Finset (Fin m), S ⊆ C → S.Nonempty → S ⊂ C →
    ∃ x ∈ S, ∃ y ∈ C \ S, adj x y

lemma peel_empty {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13)) :
    IsPeelClosed tight2 A ∅ := by
  refine ⟨0, fun i => i.elim0, fun a => a.elim0, by simp, fun i => i.elim0⟩

lemma peel_snoc {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13))
    (U : Finset (Fin m)) (hU : IsPeelClosed tight2 A U)
    (c : Fin m) (hc : c ∉ U)
    (hle2 : ((A c \ tight2) \ U.biUnion A).card ≤ 2) :
    IsPeelClosed tight2 A (insert c U) := by
  obtain ⟨r, u, hu_inj, hu_img, hu_ok⟩ := hU
  let u' : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then u ⟨i.1, h⟩ else c
  refine ⟨r + 1, u', ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
    · simp only [u', dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hu_inj hab))
    · simp only [u', dif_pos ha, dif_neg hb] at hab
      exact absurd (hu_img ▸ mem_image_of_mem u (mem_univ (⟨a.1, ha⟩ : Fin r))) (hab ▸ hc)
    · simp only [u', dif_neg ha, dif_pos hb] at hab
      exact absurd (hu_img ▸ mem_image_of_mem u (mem_univ (⟨b.1, hb⟩ : Fin r))) (hab.symm ▸ hc)
    · exact Fin.ext (by have := a.2; have := b.2; omega)
  · ext x; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < r
      · right; simp only [u', dif_pos hi]; rw [← hu_img]; exact mem_image_of_mem u (mem_univ _)
      · left; simp only [u', dif_neg hi]
    · rintro (hxc | hxU)
      · refine ⟨Fin.last r, ?_⟩; simp only [u', Fin.val_last, lt_irrefl, dite_false]; exact hxc.symm
      · rw [← hu_img] at hxU; obtain ⟨j, _, rfl⟩ := mem_image.mp hxU
        exact ⟨j.castSucc, by simp only [u', Fin.val_castSucc, j.2, dite_true]⟩
  · intro i
    by_cases hi : i.1 < r
    · simp only [u', dif_pos hi]
      have hbi : (Finset.univ.filter fun j : Fin (r + 1) => j.1 < i.1).biUnion (fun j => A (u' j)) =
          (Finset.univ.filter fun j : Fin r => j.1 < i.1).biUnion (fun j => A (u j)) := by
        ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hv⟩
          have hjr : j.1 < r := lt_trans hj hi
          simp only [u', dif_pos hjr] at hv
          exact ⟨⟨j.1, hjr⟩, hj, hv⟩
        · rintro ⟨j, hj, hv⟩
          exact ⟨j.castSucc, hj, by simp only [u', Fin.val_castSucc, j.2, dite_true]; exact hv⟩
      rw [hbi]; exact hu_ok ⟨i.1, hi⟩
    · have hir : i.1 = r := by have := i.2; omega
      simp only [u', dif_neg hi]
      have hbi : (Finset.univ.filter fun j : Fin (r + 1) => j.1 < i.1).biUnion (fun j => A (u' j)) =
          U.biUnion A := by
        ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and, hir]
        constructor
        · rintro ⟨j, hj, hv⟩
          simp only [u', dif_pos hj] at hv
          exact ⟨u ⟨j.1, hj⟩, hu_img ▸ mem_image_of_mem u (mem_univ _), hv⟩
        · rintro ⟨x, hxU, hv⟩
          rw [← hu_img] at hxU; obtain ⟨j, _, rfl⟩ := mem_image.mp hxU
          exact ⟨j.castSucc, j.2, by simp only [u', Fin.val_castSucc, j.2, dite_true]; exact hv⟩
      rw [hbi]; exact hle2

/-- Monotonicity / concatenation: if `U` is peelable under `(tight2, A)`, `U0` is peelable under
`(tight2', A')`, `Disjoint U0 U`, `A'` agrees with `A` on `U`, and `tight2 ⊆ tight2' ∪ U0.biUnion A'`,
then `U0 ∪ U` is peelable under `(tight2', A')`! -/
lemma peel_concat_of_cover {m : ℕ} (tight2 tight2' : Finset (Fin 13))
    (A A' : Fin m → Finset (Fin 13)) (U0 U : Finset (Fin m))
    (hU0 : IsPeelClosed tight2' A' U0) (hU : IsPeelClosed tight2 A U)
    (hdisj : Disjoint U0 U)
    (hagree : ∀ c ∈ U, A' c = A c)
    (hcov : tight2 ⊆ tight2' ∪ U0.biUnion A') :
    IsPeelClosed tight2' A' (U0 ∪ U) := by
  obtain ⟨r, u, hu_inj, hu_img, hu_ok⟩ := hU
  have hind : ∀ k : ℕ, k ≤ r →
      IsPeelClosed tight2' A' (U0 ∪ (Finset.univ.filter fun j : Fin r => j.1 < k).image u) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hem : (Finset.univ.filter fun j : Fin r => j.1 < 0) = ∅ := by ext j; simp
      rw [hem, image_empty, union_empty]; exact hU0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let ik : Fin r := ⟨k, hk⟩
      have hstep : U0 ∪ (Finset.univ.filter fun j : Fin r => j.1 < k + 1).image u =
          insert (u ik) (U0 ∪ (Finset.univ.filter fun j : Fin r => j.1 < k).image u) := by
        ext x; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro (hx0 | ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl hx0)
          · by_cases hjk : j.1 = k
            · left; exact congrArg u (Fin.ext hjk)
            · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
        · rintro (rfl | hx0 | ⟨j, hj, rfl⟩)
          · exact Or.inr ⟨ik, Nat.lt_succ_self k, rfl⟩
          · exact Or.inl hx0
          · exact Or.inr ⟨j, by omega, rfl⟩
      rw [hstep]
      have huik_U : u ik ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ ik)
      have hnot : u ik ∉ U0 ∪ (Finset.univ.filter fun j : Fin r => j.1 < k).image u := by
        simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
        refine ⟨disjoint_right.mp hdisj huik_U, fun j hj heq => ?_⟩
        have := congrArg Fin.val (hu_inj heq); dsimp only [ik] at this; omega
      refine peel_snoc tight2' A' _ hprev (u ik) hnot ?_
      have hsub : (A' (u ik) \ tight2') \ (U0 ∪ (Finset.univ.filter fun j : Fin r => j.1 < k).image u).biUnion A' ⊆
          (A (u ik) \ tight2) \ (Finset.univ.filter fun j : Fin r => j.1 < ik.1).biUnion (fun j => A (u j)) := by
        intro v hv
        have hv1 := mem_sdiff.mp hv
        have hv2 := mem_sdiff.mp hv1.1
        have hvA : v ∈ A (u ik) := hagree (u ik) huik_U ▸ hv2.1
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA, fun hvt2 => ?_⟩, fun hvbi => ?_⟩
        · rcases mem_union.mp (hcov hvt2) with h | h
          · exact hv2.2 h
          · obtain ⟨c, hcU0, hvc⟩ := mem_biUnion.mp h
            exact hv1.2 (mem_biUnion.mpr ⟨c, mem_union_left _ hcU0, hvc⟩)
        · obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvbi
          have hjU : u j ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ j)
          exact hv1.2 (mem_biUnion.mpr ⟨u j, mem_union_right _ (mem_image_of_mem u hj),
            (hagree (u j) hjU).symm ▸ hvj⟩)
      exact (card_le_card hsub).trans (hu_ok ik)
  have hall : (Finset.univ.filter fun j : Fin r => j.1 < r).image u = U := by
    rw [← hu_img]; congr 1; ext j; simp
  rw [← hall]; exact hind r le_rfl

/-- Appending a connected set `C` (with `|A c| <= 3`) seeded by `tight2 ∪ U.biUnion A`! -/
lemma peel_append_connected {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13))
    (U C : Finset (Fin m)) (hU : IsPeelClosed tight2 A U) (hdisj : Disjoint U C)
    (hC_le3 : ∀ c ∈ C, (A c).card ≤ 3)
    (hseed : ∃ c0 ∈ C, (A c0 ∩ (tight2 ∪ U.biUnion A)).Nonempty)
    (hconn : IsConn (fun a b => (A a ∩ A b).Nonempty) C) :
    IsPeelClosed tight2 A (U ∪ C) := by
  obtain ⟨c0, hc0C, ⟨v0, hv0⟩⟩ := hseed
  have hbase : IsPeelClosed tight2 A (U ∪ {c0}) := by
    rw [union_singleton]
    refine peel_snoc tight2 A U hU c0 (disjoint_right.mp hdisj hc0C) ?_
    have hv0A : v0 ∈ A c0 := (mem_inter.mp hv0).1
    have hnot : v0 ∉ (A c0 \ tight2) \ U.biUnion A := fun hm => by
      have h1 := mem_sdiff.mp hm; have h2 := mem_sdiff.mp h1.1
      rcases mem_union.mp (mem_inter.mp hv0).2 with h | h
      · exact h2.2 h
      · exact h1.2 h
    have hsub : (A c0 \ tight2) \ U.biUnion A ⊆ (A c0).erase v0 := fun v hv =>
      mem_erase.mpr ⟨fun heq => hnot (heq ▸ hv), (mem_sdiff.mp (mem_sdiff.mp hv).1).1⟩
    have hc : ((A c0 \ tight2) \ U.biUnion A).card ≤ ((A c0).erase v0).card := card_le_card hsub
    rw [card_erase_of_mem hv0A] at hc
    have := hC_le3 c0 hc0C; omega
  have hstep : ∀ k : ℕ, ∀ S : Finset (Fin m), S ⊆ C → S.Nonempty → (C \ S).card = k →
      IsPeelClosed tight2 A (U ∪ S) → IsPeelClosed tight2 A (U ∪ C) := by
    intro k
    induction k with
    | zero =>
      intro S hSC _ h0 hUS
      have hCS : C = S := by
        have := card_sdiff_add_card_eq_card hSC
        exact (eq_of_subset_of_card_le hSC (by omega)).symm
      rw [hCS]; exact hUS
    | succ k ih =>
      intro S hSC hSne hcard hUS
      have hssub : S ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hSC, fun heq => by simp [heq] at hcard⟩
      obtain ⟨x, hxS, y, hyCS, ⟨vy, hvy⟩⟩ := hconn S hSC hSne hssub
      have hyC : y ∈ C := (mem_sdiff.mp hyCS).1
      have hynotS : y ∉ S := (mem_sdiff.mp hyCS).2
      have hynotUS : y ∉ U ∪ S := fun h => (mem_union.mp h).elim (disjoint_right.mp hdisj hyC) hynotS
      have hpeel_y : IsPeelClosed tight2 A (U ∪ insert y S) := by
        have heq : U ∪ insert y S = insert y (U ∪ S) := by ext z; simp only [mem_union, mem_insert]; tauto
        rw [heq]
        refine peel_snoc tight2 A (U ∪ S) hUS y hynotUS ?_
        have hvyA : vy ∈ A y := (mem_inter.mp hvy).2
        have hnot : vy ∉ (A y \ tight2) \ (U ∪ S).biUnion A := fun hm =>
          (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨x, mem_union_right _ hxS, (mem_inter.mp hvy).1⟩)
        have hsub : (A y \ tight2) \ (U ∪ S).biUnion A ⊆ (A y).erase vy := fun v hv =>
          mem_erase.mpr ⟨fun heq => hnot (heq ▸ hv), (mem_sdiff.mp (mem_sdiff.mp hv).1).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvyA]; have := hC_le3 y hyC; omega)
      have hcard' : (C \ insert y S).card = k := by
        have heq : C \ insert y S = (C \ S).erase y := by
          ext z; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
        rw [heq, card_erase_of_mem hyCS, hcard]; omega
      exact ih (insert y S) (insert_subset hyC hSC) ⟨y, mem_insert_self _ _⟩ hcard' hpeel_y
  exact hstep (C \ {c0}).card {c0} (singleton_subset_iff.mpr hc0C) ⟨c0, mem_singleton_self c0⟩ rfl hbase

/-- Simple adjacent-pair chain predicate on lists (avoids deprecated `List.Chain'`). -/
def AdjChain {α : Type*} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => r a b ∧ AdjChain r (b :: l)

private lemma adjChain_append_singleton {α : Type*} {r : α → α → Prop} :
    ∀ (l : List α) (a b : α), AdjChain r (l ++ [a]) → r a b → AdjChain r (l ++ [a, b])
  | [], _, _, _, hab => ⟨hab, trivial⟩
  | [_], _, _, h, hab => ⟨h.1, hab, trivial⟩
  | _ :: y :: l, a, b, h, hab => ⟨h.1, adjChain_append_singleton (y :: l) a b h.2 hab⟩

private lemma adjChain_reverse {α : Type*} {r : α → α → Prop} (hsym : ∀ a b, r a b → r b a) :
    ∀ l : List α, AdjChain r l → AdjChain r l.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, ⟨hab, hrest⟩ => by
    have h1 := adjChain_reverse hsym (b :: l) hrest
    rw [List.reverse_cons] at h1
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    exact adjChain_append_singleton l.reverse b a h1 (hsym a b hab)

/-- Every finite connected graph on `C` with `2 <= C.card` has two distinct non-cut-vertices
(the two endpoints of a longest simple path in `C`)! -/
lemma exists_two_non_cut {m : ℕ} (adj : Fin m → Fin m → Prop)
    (hsym : ∀ a b, adj a b → adj b a)
    (C : Finset (Fin m)) (hC2 : 2 ≤ C.card) (hconn : IsConn adj C) :
    ∃ x y : Fin m, x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ IsConn adj (C.erase x) ∧ IsConn adj (C.erase y) := by
  let ValidPath (p : List (Fin m)) : Prop := p.Nodup ∧ (∀ z ∈ p, z ∈ C) ∧ AdjChain adj p
  -- First, there exists a valid path of length >= 2 (from any edge in C)
  have hex2 : ∃ p : List (Fin m), ValidPath p ∧ 2 ≤ p.length := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < C.card)
    have hssub : ({a} : Finset (Fin m)) ⊂ C := Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr ha, fun h => by rw [← h, card_singleton] at hC2; omega⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hconn {a} (singleton_subset_iff.mpr ha) ⟨a, mem_singleton_self a⟩ hssub
    have hxa : x = a := mem_singleton.mp hx
    have hyC : y ∈ C := (mem_sdiff.mp hy).1
    have hne : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
    refine ⟨[x, y], ⟨?_, ?_, ⟨hxy, trivial⟩⟩, le_rfl⟩
    · simp [hne]
    · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> [exact hxa ▸ ha; exact hyC]
  -- Every valid path has length <= C.card
  have hlen_ub : ∀ p : List (Fin m), ValidPath p → p.length ≤ C.card := fun p hp => by
    have hsub : p.toFinset ⊆ C := fun z hz => hp.2.1 z (List.mem_toFinset.mp hz)
    have hcard := List.toFinset_card_of_nodup hp.1
    exact hcard ▸ card_le_card hsub
  -- Pick a valid path of maximum length via Finset.max' on lengths
  let Lset := (Finset.range (C.card + 1)).filter fun k => ∃ p : List (Fin m), ValidPath p ∧ p.length = k
  have hLne : Lset.Nonempty := by
    obtain ⟨p, hp, _⟩ := hex2
    exact ⟨p.length, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hlen_ub p hp)), p, hp, rfl⟩⟩
  let maxL := Lset.max' hLne
  have hmax_mem : maxL ∈ Lset := max'_mem Lset hLne
  obtain ⟨p, hp, hplen⟩ := (mem_filter.mp hmax_mem).2
  have hmax_ge2 : 2 ≤ maxL := by
    obtain ⟨p0, hp0, hp0_2⟩ := hex2
    have hmem0 : p0.length ∈ Lset := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hlen_ub p0 hp0)), p0, hp0, rfl⟩
    exact hp0_2.trans (le_max' Lset _ hmem0)
  have hmax_opt : ∀ q : List (Fin m), ValidPath q → q.length ≤ maxL := fun q hq =>
    le_max' Lset q.length (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hlen_ub q hq)), q, hq, rfl⟩)
  -- Helper: head of ANY max-length valid path is a non-cut-vertex!
  have hhead_noncut : ∀ q : List (Fin m), ValidPath q → q.length = maxL →
      ∀ (hqne : q ≠ []), IsConn adj (C.erase (q.head hqne)) := by
    intro q hq hqlen hqne
    rcases q with _ | ⟨x', tl⟩
    · exact absurd rfl hqne
    change IsConn adj (C.erase x')
    have hxC : x' ∈ C := hq.2.1 x' (List.mem_cons_self ..)
    intro S hSC hSne hSssub
    by_contra hno; push Not at hno
    have htl_ne : tl ≠ [] := by intro h; rw [h] at hqlen; simp at hqlen; omega
    have hx'_not_tl : x' ∉ tl := (List.nodup_cons.mp hq.1).1
    have htl_sub : ∀ z ∈ tl, z ∈ C.erase x' := fun z hz =>
      mem_erase.mpr ⟨fun h => hx'_not_tl (h ▸ hz), hq.2.1 z (List.mem_cons_of_mem x' hz)⟩
    have htl_chain : AdjChain adj tl := by
      rcases tl with _ | ⟨b, rest⟩
      · exact trivial
      · exact hq.2.2.2
    -- Any chain inside C.erase x' stays completely in S or completely in (C.erase x') \ S!
    have hchain_side : ∀ l : List (Fin m), AdjChain adj l → (∀ z ∈ l, z ∈ C.erase x') →
        (∀ z ∈ l, z ∈ S) ∨ (∀ z ∈ l, z ∉ S) := by
      intro l
      induction l with
      | nil => intro _ _; exact Or.inl fun _ h => nomatch h
      | cons a rest ih =>
        intro hch hsub
        rcases rest with _ | ⟨b, rest'⟩
        · by_cases haS : a ∈ S
          · exact Or.inl fun z hz => by rw [List.mem_singleton.mp hz]; exact haS
          · exact Or.inr fun z hz => by rw [List.mem_singleton.mp hz]; exact haS
        · have hab : adj a b := hch.1
          have hch' : AdjChain adj (b :: rest') := hch.2
          have hsub' : ∀ z ∈ b :: rest', z ∈ C.erase x' := fun z hz => hsub z (List.mem_cons_of_mem a hz)
          rcases ih hch' hsub' with h1 | h2
          · left
            have haS : a ∈ S := by
              by_contra ha_not
              exact hno b (h1 b (List.mem_cons_self ..)) a
                (mem_sdiff.mpr ⟨hsub a (List.mem_cons_self ..), ha_not⟩) (hsym a b hab)
            intro z hz; rcases List.mem_cons.mp hz with rfl | hzr
            · exact haS
            · exact h1 z hzr
          · right
            have ha_not : a ∉ S := fun haS =>
              hno a haS b (mem_sdiff.mpr ⟨hsub b (List.mem_cons_of_mem a (List.mem_cons_self ..)),
                h2 b (List.mem_cons_self ..)⟩) hab
            intro z hz; rcases List.mem_cons.mp hz with rfl | hzr
            · exact ha_not
            · exact h2 z hzr
    -- Pick the side T (either (C.erase x') \ S or S) that is disjoint from tl!
    have hex_T : ∃ T : Finset (Fin m), T ⊆ C.erase x' ∧ T.Nonempty ∧ (∀ z ∈ tl, z ∉ T) ∧
        (∀ a ∈ T, ∀ b ∈ (C.erase x') \ T, ¬ adj a b) := by
      rcases hchain_side tl htl_chain htl_sub with h1 | h2
      · refine ⟨(C.erase x') \ S, sdiff_subset, ?_, fun z hz hm => (mem_sdiff.mp hm).2 (h1 z hz), ?_⟩
        · obtain ⟨w, hwC, hwnotS⟩ := exists_of_ssubset hSssub
          exact ⟨w, mem_sdiff.mpr ⟨hwC, hwnotS⟩⟩
        · intro a ha b hb hab
          have hbS : b ∈ S := by
            by_contra hnot; exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, hnot⟩)
          exact hno b hbS a ha (hsym a b hab)
      · exact ⟨S, hSC, hSne, fun z hz hm => h2 z hz hm, hno⟩
    obtain ⟨T, hTsub, hTne, hTdisj_tl, hTnoedge⟩ := hex_T
    have hTC : T ⊆ C := hTsub.trans (erase_subset _ _)
    have hTssub : T ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hTC, fun heq => (mem_erase.mp (hTsub (heq ▸ hxC))).1 rfl⟩
    obtain ⟨u, huT, v, hvCT, huv⟩ := hconn T hTC hTne hTssub
    have hv_eq : v = x' := by
      by_contra hne_v
      have hv_er : v ∈ (C.erase x') \ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne_v, (mem_sdiff.mp hvCT).1⟩, (mem_sdiff.mp hvCT).2⟩
      exact hTnoedge u huT v hv_er huv
    have hu_not_q : u ∉ x' :: tl := by
      intro hm; rcases List.mem_cons.mp hm with rfl | htl
      · exact (mem_erase.mp (hTsub huT)).1 rfl
      · exact hTdisj_tl u htl huT
    have hval_ext : ValidPath (u :: x' :: tl) := by
      refine ⟨List.nodup_cons.mpr ⟨hu_not_q, hq.1⟩, ?_, ⟨hv_eq ▸ huv, hq.2.2⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzr
      · exact hTC huT
      · exact hq.2.1 z hzr
    have := hmax_opt (u :: x' :: tl) hval_ext
    simp only [List.length_cons] at this hqlen; omega
  have hpne : p ≠ [] := by intro h; rw [h] at hplen; simp at hplen; omega
  have hrev_val : ValidPath p.reverse :=
    ⟨List.nodup_reverse.mpr hp.1, fun z hz => hp.2.1 z (List.mem_reverse.mp hz),
     adjChain_reverse hsym p hp.2.2⟩
  have hrev_ne : p.reverse ≠ [] := by simp [hpne]
  have hrev_len : p.reverse.length = maxL := by rw [List.length_reverse]; exact hplen
  let x := p.head hpne
  let y := p.reverse.head hrev_ne
  have hne_xy : x ≠ y := by
    dsimp only [x, y]
    rcases p with _ | ⟨a, tl⟩
    · exact absurd rfl hpne
    have htl_ne : tl ≠ [] := by intro h; rw [h] at hplen; simp at hplen; omega
    have ha_not_tl : a ∉ tl := (List.nodup_cons.mp hp.1).1
    have hy_tl : (a :: tl).reverse.head hrev_ne ∈ tl := by
      have h1 : (a :: tl).reverse.head hrev_ne = (a :: tl).getLast hpne := by
        rw [← List.head_reverse]
      rw [h1, List.getLast_cons htl_ne]
      exact List.getLast_mem htl_ne
    intro heq
    change a = (a :: tl).reverse.head hrev_ne at heq
    exact ha_not_tl (heq ▸ hy_tl)
  exact ⟨x, y, hp.2.1 x (List.head_mem hpne), hrev_val.2.1 y (List.head_mem hrev_ne), hne_xy,
    hhead_noncut p hp hplen hpne, hhead_noncut p.reverse hrev_val hrev_len hrev_ne⟩

/-- 2-swap primitive: moves `c1 -> c2` on `u` and `c2 -> c1` on `w`. Preserves every vertex's
schedule cardinality, disjointness from `forbid`, and EVERY color's load! -/
def swap2 {m : ℕ} (Sch : Fin 13 → Finset (Fin m)) (u w : Fin 13) (c1 c2 : Fin m) :
    Fin 13 → Finset (Fin m) := fun x =>
  if x = u then insert c2 ((Sch u).erase c1)
  else if x = w then insert c1 ((Sch w).erase c2)
  else Sch x

lemma swap2_props {m : ℕ} (Sch forbid : Fin 13 → Finset (Fin m))
    (u w : Fin 13) (huw : u ≠ w) (c1 c2 : Fin m) (hc12 : c1 ≠ c2)
    (hu1 : c1 ∈ Sch u) (hu2 : c2 ∉ Sch u) (huf : c2 ∉ forbid u)
    (hw2 : c2 ∈ Sch w) (hw1 : c1 ∉ Sch w) (hwf : c1 ∉ forbid w)
    (hSch_d : ∀ x, Disjoint (Sch x) (forbid x)) :
    let Sch' := swap2 Sch u w c1 c2
    (∀ x, (Sch' x).card = (Sch x).card) ∧
    (∀ x, Disjoint (Sch' x) (forbid x)) ∧
    (∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x) =
      if c = c1 then insert w ((Finset.univ.filter fun x => c1 ∈ Sch x).erase u)
      else if c = c2 then insert u ((Finset.univ.filter fun x => c2 ∈ Sch x).erase w)
      else Finset.univ.filter fun x => c ∈ Sch x) ∧
    (∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x).card =
      (Finset.univ.filter fun x : Fin 13 => c ∈ Sch x).card) := by
  intro Sch'
  have hcard : ∀ x, (Sch' x).card = (Sch x).card := fun x => by
    dsimp only [Sch', swap2]
    split_ifs with h1 h2
    · subst h1
      rw [card_insert_of_notMem (fun hm => hu2 (mem_erase.mp hm).2), card_erase_of_mem hu1]
      have := card_pos.mpr ⟨c1, hu1⟩; omega
    · subst h2
      rw [card_insert_of_notMem (fun hm => hw1 (mem_erase.mp hm).2), card_erase_of_mem hw2]
      have := card_pos.mpr ⟨c2, hw2⟩; omega
    · rfl
  have hdisj : ∀ x, Disjoint (Sch' x) (forbid x) := fun x => by
    dsimp only [Sch', swap2]
    split_ifs with h1 h2
    · subst h1; exact disjoint_insert_left.mpr ⟨huf, (hSch_d x).mono_left (erase_subset _ _)⟩
    · subst h2; exact disjoint_insert_left.mpr ⟨hwf, (hSch_d x).mono_left (erase_subset _ _)⟩
    · exact hSch_d x
  have hA : ∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x) =
      if c = c1 then insert w ((Finset.univ.filter fun x => c1 ∈ Sch x).erase u)
      else if c = c2 then insert u ((Finset.univ.filter fun x => c2 ∈ Sch x).erase w)
      else Finset.univ.filter fun x => c ∈ Sch x := fun c => by
    by_cases h1 : c = c1
    · subst h1; rw [if_pos rfl]
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch', swap2]
      by_cases hxu : x = u
      · subst hxu; rw [if_pos rfl]; simp [huw, hc12]
      · by_cases hxw : x = w
        · subst hxw; rw [if_neg hxu, if_pos rfl]; simp
        · rw [if_neg hxu, if_neg hxw]; simp [hxu, hxw]
    · by_cases h2 : c = c2
      · subst h2; rw [if_neg h1, if_pos rfl]
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch', swap2]
        by_cases hxu : x = u
        · subst hxu; rw [if_pos rfl]; simp
        · by_cases hxw : x = w
          · subst hxw; rw [if_neg hxu, if_pos rfl]; simp [hxu, hc12.symm]
          · rw [if_neg hxu, if_neg hxw]; simp [hxu, hxw]
      · rw [if_neg h1, if_neg h2]
        ext x; simp only [mem_filter, mem_univ, true_and, Sch', swap2]
        by_cases hxu : x = u
        · subst hxu; rw [if_pos rfl, mem_insert, mem_erase]; simp [h1, h2]
        · by_cases hxw : x = w
          · subst hxw; rw [if_neg hxu, if_pos rfl, mem_insert, mem_erase]; simp [h1, h2]
          · rw [if_neg hxu, if_neg hxw]
  have hload : ∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x).card =
      (Finset.univ.filter fun x : Fin 13 => c ∈ Sch x).card := fun c => by
    rw [hA c]
    split_ifs with h1 h2
    · subst h1
      have hwnot : w ∉ (Finset.univ.filter fun x => c ∈ Sch x).erase u := fun hm =>
        hw1 (mem_filter.mp (mem_erase.mp hm).2).2
      have humem : u ∈ Finset.univ.filter fun x => c ∈ Sch x := mem_filter.mpr ⟨mem_univ u, hu1⟩
      rw [card_insert_of_notMem hwnot, card_erase_of_mem humem]
      have := card_pos.mpr ⟨u, humem⟩; omega
    · subst h2
      have hunot : u ∉ (Finset.univ.filter fun x => c ∈ Sch x).erase w := fun hm =>
        hu2 (mem_filter.mp (mem_erase.mp hm).2).2
      have hwmem : w ∈ Finset.univ.filter fun x => c ∈ Sch x := mem_filter.mpr ⟨mem_univ w, hw2⟩
      rw [card_insert_of_notMem hunot, card_erase_of_mem hwmem]
      have := card_pos.mpr ⟨w, hwmem⟩; omega
    · rfl
  exact ⟨hcard, hdisj, hA, hload⟩

/-- `tight2`-transfer primitive: swaps `s in tight2` out of `tight2` and `v in P \ tight2` into `tight2`,
moving color `ck` from `v` to `s`. Preserves `|tight2|`, disjointness from `forbid`, and EVERY color's load! -/
def transferTight2Sch {m : ℕ} (Sch : Fin 13 → Finset (Fin m)) (s v : Fin 13) (ck : Fin m) :
    Fin 13 → Finset (Fin m) := fun x =>
  if x = s then insert ck (Sch s)
  else if x = v then (Sch v).erase ck
  else Sch x

lemma transferTight2_props {m : ℕ} (P N1 N2 tight2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2) (htight2_sub : tight2 ⊆ P)
    (Sch forbid : Fin 13 → Finset (Fin m))
    (hSch_c : ∀ x, (Sch x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
      else 0)
    (hSch_d : ∀ x, Disjoint (Sch x) (forbid x))
    (s v : Fin 13) (hs : s ∈ tight2) (hvP : v ∈ P) (hvnot : v ∉ tight2)
    (ck : Fin m) (hvck : ck ∈ Sch v) (hsck : ck ∉ Sch s) (hsf : ck ∉ forbid s) :
    let tight2' := insert v (tight2.erase s)
    let Sch' := transferTight2Sch Sch s v ck
    tight2' ⊆ P ∧ tight2'.card = tight2.card ∧
    (∀ x, (Sch' x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2' then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2' then 1 else 0)
      else 0) ∧
    (∀ x, Disjoint (Sch' x) (forbid x)) ∧
    (∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x) =
      if c = ck then insert s ((Finset.univ.filter fun x => ck ∈ Sch x).erase v)
      else Finset.univ.filter fun x => c ∈ Sch x) ∧
    (∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x).card =
      (Finset.univ.filter fun x : Fin 13 => c ∈ Sch x).card) := by
  intro tight2' Sch'
  have hsv : s ≠ v := fun h => hvnot (h ▸ hs)
  have hsub' : tight2' ⊆ P := insert_subset hvP ((erase_subset _ _).trans htight2_sub)
  have hcard' : tight2'.card = tight2.card := by
    rw [card_insert_of_notMem (fun hm => hvnot (mem_erase.mp hm).2), card_erase_of_mem hs]
    have := card_pos.mpr ⟨s, hs⟩; omega
  have hSch_c' : ∀ x, (Sch' x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2' then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2' then 1 else 0)
      else 0 := fun x => by
    dsimp only [Sch', transferTight2Sch]
    by_cases hxs : x = s
    · subst hxs; rw [if_pos rfl, card_insert_of_notMem hsck, hSch_c x]
      have hnot' : x ∉ tight2' := by simp [tight2', hsv]
      rw [if_pos hs, if_neg hnot']
      rcases mem_union.mp (hP_un ▸ htight2_sub hs) with h1 | h2
      · simp [h1]
      · simp [disjoint_right.mp hP_disj h2, h2]
    · by_cases hxv : x = v
      · subst hxv; rw [if_neg hxs, if_pos rfl, card_erase_of_mem hvck, hSch_c x]
        have hmem' : x ∈ tight2' := mem_insert_self _ _
        rw [if_neg hvnot, if_pos hmem']
        rcases mem_union.mp (hP_un ▸ hvP) with h1 | h2
        · simp [h1]
        · simp [disjoint_right.mp hP_disj h2, h2]
      · rw [if_neg hxs, if_neg hxv, hSch_c x]
        have hiff : x ∈ tight2' ↔ x ∈ tight2 := by simp [tight2', hxv, hxs]
        simp only [hiff]
  have hSch_d' : ∀ x, Disjoint (Sch' x) (forbid x) := fun x => by
    dsimp only [Sch', transferTight2Sch]
    split_ifs with h1 h2
    · subst h1; exact disjoint_insert_left.mpr ⟨hsf, hSch_d x⟩
    · subst h2; exact (hSch_d x).mono_left (erase_subset _ _)
    · exact hSch_d x
  have hA' : ∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x) =
      if c = ck then insert s ((Finset.univ.filter fun x => ck ∈ Sch x).erase v)
      else Finset.univ.filter fun x => c ∈ Sch x := fun c => by
    by_cases hc : c = ck
    · subst hc; rw [if_pos rfl]
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, Sch', transferTight2Sch]
      by_cases hxs : x = s
      · subst hxs; rw [if_pos rfl]; simp
      · by_cases hxv : x = v
        · subst hxv; rw [if_neg hxs, if_pos rfl]; simp [hsv.symm]
        · rw [if_neg hxs, if_neg hxv]; simp [hxs, hxv]
    · rw [if_neg hc]
      ext x; simp only [mem_filter, mem_univ, true_and, Sch', transferTight2Sch]
      by_cases hxs : x = s
      · subst hxs; rw [if_pos rfl, mem_insert]; simp [hc]
      · by_cases hxv : x = v
        · subst hxv; rw [if_neg hxs, if_pos rfl, mem_erase]; simp [hc]
        · rw [if_neg hxs, if_neg hxv]
  have hload' : ∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch' x).card =
      (Finset.univ.filter fun x : Fin 13 => c ∈ Sch x).card := fun c => by
    rw [hA' c]
    split_ifs with hc
    · subst hc
      have hsnot : s ∉ (Finset.univ.filter fun x => c ∈ Sch x).erase v := fun hm =>
        hsck (mem_filter.mp (mem_erase.mp hm).2).2
      have hvmem : v ∈ Finset.univ.filter fun x => c ∈ Sch x := mem_filter.mpr ⟨mem_univ v, hvck⟩
      rw [card_insert_of_notMem hsnot, card_erase_of_mem hvmem]
      have := card_pos.mpr ⟨v, hvmem⟩; omega
    · rfl
  exact ⟨hsub', hcard', hSch_c', hSch_d', hA', hload'⟩

/-- Our universal 12-line 2-swap peeling theorem:
Given peelable `U` and a connected component `C0` disjoint from `U` (`|C0| >= 2`, every `c in C0`
has `|A c| = 3` and is disjoint from `tight2 ∪ U.biUnion A`), if `ck in C0` is a non-cut-vertex,
`cu in U`, `v in A ck`, `w in A cu`, and `v` hits `C0.erase ck` and some `v2 in (A ck).erase v`
hits `C0.erase ck`, then after `swap2 Sch v w ck cu`, `U ∪ C0` is peelable! -/
lemma peel_after_swap2 {m : ℕ} (tight2 : Finset (Fin 13))
    (A A' : Fin m → Finset (Fin 13)) (U C0 : Finset (Fin m))
    (hU : IsPeelClosed tight2 A U) (hdisj : Disjoint U C0)
    (hC0_card3 : ∀ c ∈ C0, (A c).card = 3)
    (ck cu : Fin m) (hck : ck ∈ C0) (hcu : cu ∈ U)
    (hC0_er_conn : IsConn (fun a b => (A a ∩ A b).Nonempty) (C0.erase ck))
    (v w : Fin 13) (hv : v ∈ A ck) (hw : w ∈ A cu)
    (hv_other : ∃ ck' ∈ C0.erase ck, v ∈ A ck')
    (hv2_other : ∃ v2 ∈ (A ck).erase v, ∃ ck'' ∈ C0.erase ck, v2 ∈ A ck'')
    (hA'_eq : ∀ c : Fin m, A' c =
      if c = ck then insert w ((A ck).erase v)
      else if c = cu then insert v ((A cu).erase w)
      else A c) :
    IsPeelClosed tight2 A' (U ∪ C0) := by
  have hne_ku : ck ≠ cu := fun h => disjoint_left.mp hdisj (h ▸ hcu) hck
  obtain ⟨r, u, hu_inj, hu_img, hu_ok⟩ := hU
  have hcu_img : cu ∈ Finset.univ.image u := hu_img.symm ▸ hcu
  obtain ⟨j0, _, hj0_eq⟩ := mem_image.mp hcu_img
  let U_pre := (Finset.univ.filter fun j : Fin r => j.1 < j0.1).image u
  let U_post := (Finset.univ.filter fun j : Fin r => j0.1 < j.1).image u
  have hcu_not_pre : cu ∉ U_pre := fun hm => by
    obtain ⟨j, hj, heq⟩ := mem_image.mp hm
    have h1 := congrArg Fin.val (hu_inj (heq.trans hj0_eq.symm))
    have h2 := (mem_filter.mp hj).2; omega
  have hpre_sub : U_pre ⊆ U := fun c hc => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc; exact hu_img ▸ mem_image_of_mem u (mem_univ j)
  have hU_pre_peel : IsPeelClosed tight2 A' U_pre := by
    refine ⟨j0.1, fun i => u ⟨i.1, lt_trans i.2 j0.2⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val (hu_inj h); exact this), ?_, ?_⟩
    · ext x; simp only [mem_image, mem_univ, true_and, U_pre, mem_filter]
      exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, lt_trans i.2 j0.2⟩, i.2, hi⟩,
        fun ⟨j, hj, hx⟩ => ⟨⟨j.1, hj⟩, hx⟩⟩
    · intro i
      have hagree : ∀ j : Fin j0.1, A' (u ⟨j.1, lt_trans j.2 j0.2⟩) = A (u ⟨j.1, lt_trans j.2 j0.2⟩) := fun j => by
        have hmemU : u ⟨j.1, lt_trans j.2 j0.2⟩ ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ _)
        have hne1 : u ⟨j.1, lt_trans j.2 j0.2⟩ ≠ ck := fun h => disjoint_left.mp hdisj hmemU (h ▸ hck)
        have hne2 : u ⟨j.1, lt_trans j.2 j0.2⟩ ≠ cu := fun h => hcu_not_pre (h ▸ mem_image_of_mem u (mem_filter.mpr ⟨mem_univ _, j.2⟩))
        rw [hA'_eq, if_neg hne1, if_neg hne2]
      rw [hagree i]
      have hbi : (Finset.univ.filter fun j : Fin j0.1 => j.1 < i.1).biUnion (fun j => A' (u ⟨j.1, lt_trans j.2 j0.2⟩)) =
          (Finset.univ.filter fun j : Fin r => j.1 < (⟨i.1, lt_trans i.2 j0.2⟩ : Fin r).1).biUnion (fun j => A (u j)) := by
        ext z; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hz⟩; rw [hagree j] at hz; exact ⟨⟨j.1, lt_trans j.2 j0.2⟩, hj, hz⟩
        · rintro ⟨j, hj, hz⟩
          have hj0 : j.1 < j0.1 := lt_trans hj i.2
          exact ⟨⟨j.1, hj0⟩, hj, by rw [hagree ⟨j.1, hj0⟩]; exact hz⟩
      rw [hbi]; exact hu_ok ⟨i.1, lt_trans i.2 j0.2⟩
  -- Agreement of A' with A on C0.erase ck
  have hA'_C0er : ∀ c ∈ C0.erase ck, A' c = A c := fun c hc => by
    have hne1 : c ≠ ck := (mem_erase.mp hc).1
    have hne2 : c ≠ cu := fun h => disjoint_right.mp hdisj (mem_of_mem_erase hc) (h ▸ hcu)
    rw [hA'_eq c, if_neg hne1, if_neg hne2]
  have hC0er_conn' : IsConn (fun a b => (A' a ∩ A' b).Nonempty) (C0.erase ck) := fun S hS hSne hSss => by
    obtain ⟨a, ha, b, hb, hab⟩ := hC0_er_conn S hS hSne hSss
    refine ⟨a, ha, b, hb, ?_⟩
    dsimp only; rw [hA'_C0er a (hS ha), hA'_C0er b (mem_sdiff.mp hb).1]; exact hab
  have hC0er_le3' : ∀ c ∈ C0.erase ck, (A' c).card ≤ 3 := fun c hc => by
    rw [hA'_C0er c hc]; exact le_of_eq (hC0_card3 c (mem_of_mem_erase hc))
  have hck_card3' : (A' ck).card ≤ 3 := by
    rw [hA'_eq ck, if_pos rfl]
    exact (card_insert_le _ _).trans (by rw [card_erase_of_mem hv, hC0_card3 ck hck])
  -- Prefix cov_pre = tight2 ∪ U_pre.biUnion A = tight2 ∪ U_pre.biUnion A'
  have hbi_pre_eq : U_pre.biUnion A' = U_pre.biUnion A := by
    refine biUnion_congr rfl fun c hc => ?_
    have hne1 : c ≠ ck := fun h => disjoint_left.mp hdisj (hpre_sub hc) (h ▸ hck)
    have hne2 : c ≠ cu := fun h => hcu_not_pre (h ▸ hc)
    rw [hA'_eq c, if_neg hne1, if_neg hne2]
  have hcu_ok0 : ((A cu \ tight2) \ U_pre.biUnion A).card ≤ 2 := by
    have hbi_eq : U_pre.biUnion A = (Finset.univ.filter fun j : Fin r => j.1 < j0.1).biUnion (fun j => A (u j)) := by
      ext z; simp only [mem_biUnion, U_pre, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hz⟩ => ⟨j, hj, hz⟩, fun ⟨j, hj, hz⟩ => ⟨u j, ⟨j, hj, rfl⟩, hz⟩⟩
    rw [hbi_eq, ← hj0_eq]; exact hu_ok j0
  -- First build U_mid := insert cu (U_pre ∪ C0) as peelable under A'!
  have hU_mid : IsPeelClosed tight2 A' (insert cu (U_pre ∪ C0)) := by
    have hdisj_pre_C0 : Disjoint U_pre C0 := hdisj.mono_left hpre_sub
    have hck_not_pre : ck ∉ U_pre := disjoint_right.mp hdisj_pre_C0 hck
    by_cases hw_cov : w ∈ tight2 ∪ U_pre.biUnion A'
    · -- Case B: w in cov_pre => ck peels first, then C0.erase ck, then cu!
      have hpeel_ck : IsPeelClosed tight2 A' (insert ck U_pre) := by
        refine peel_snoc tight2 A' U_pre hU_pre_peel ck hck_not_pre ?_
        have hwA' : w ∈ A' ck := by rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _
        have hnot : w ∉ (A' ck \ tight2) \ U_pre.biUnion A' := fun hm => by
          have h1 := mem_sdiff.mp hm; have h2 := mem_sdiff.mp h1.1
          rcases mem_union.mp hw_cov with h | h <;> [exact h2.2 h; exact h1.2 h]
        have hsub : (A' ck \ tight2) \ U_pre.biUnion A' ⊆ (A' ck).erase w := fun z hz =>
          mem_erase.mpr ⟨fun heq => hnot (heq ▸ hz), (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hwA']; omega)
      obtain ⟨v2, hv2, ck'', hck'', hv2_ck''⟩ := hv2_other
      have hpeel_C0 : IsPeelClosed tight2 A' (U_pre ∪ C0) := by
        have heq : U_pre ∪ C0 = insert ck U_pre ∪ C0.erase ck := by
          ext x; simp only [mem_union, mem_insert, mem_erase]
          by_cases hx : x = ck
          · subst hx; simp [hck]
          · simp [hx]
        rw [heq]
        refine peel_append_connected tight2 A' (insert ck U_pre) (C0.erase ck) hpeel_ck ?_ hC0er_le3' ?_ hC0er_conn'
        · exact disjoint_insert_left.mpr ⟨notMem_erase ck C0, hdisj_pre_C0.mono_right (erase_subset _ _)⟩
        · refine ⟨ck'', hck'', ⟨v2, mem_inter.mpr ⟨hA'_C0er ck'' hck'' ▸ hv2_ck'',
            mem_union_right _ (mem_biUnion.mpr ⟨ck, mem_insert_self _ _, by
              rw [hA'_eq ck, if_pos rfl]; exact mem_insert_of_mem hv2⟩)⟩⟩⟩
      have hcu_not_mid : cu ∉ U_pre ∪ C0 := fun h => (mem_union.mp h).elim hcu_not_pre (disjoint_left.mp hdisj hcu)
      refine peel_snoc tight2 A' (U_pre ∪ C0) hpeel_C0 cu hcu_not_mid ?_
      obtain ⟨ck', hck', hv_ck'⟩ := hv_other
      have hsub : (A' cu \ tight2) \ (U_pre ∪ C0).biUnion A' ⊆ (A cu \ tight2) \ U_pre.biUnion A := by
        intro z hz
        have h1 := mem_sdiff.mp hz; have h2 := mem_sdiff.mp h1.1
        rw [hA'_eq cu, if_neg hne_ku.symm, if_pos rfl] at h2
        rcases mem_insert.mp h2.1 with rfl | hzer
        · exact absurd (mem_biUnion.mpr ⟨ck', mem_union_right _ (mem_of_mem_erase hck'),
            hA'_C0er ck' hck' ▸ hv_ck'⟩) h1.2
        · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hzer).2, h2.2⟩, fun hm => ?_⟩
          rw [← hbi_pre_eq] at hm
          obtain ⟨c, hc, hzc⟩ := mem_biUnion.mp hm
          exact h1.2 (mem_biUnion.mpr ⟨c, mem_union_left _ hc, hzc⟩)
      exact (card_le_card hsub).trans hcu_ok0
    · -- Case A: w not in cov_pre => cu peels first, then C0.erase ck (via v), then ck (via v2)!
      have hpeel_cu : IsPeelClosed tight2 A' (insert cu U_pre) := by
        refine peel_snoc tight2 A' U_pre hU_pre_peel cu hcu_not_pre ?_
        have hsub : (A' cu \ tight2) \ U_pre.biUnion A' ⊆ insert v (((A cu \ tight2) \ U_pre.biUnion A).erase w) := by
          intro z hz
          have h1 := mem_sdiff.mp hz; have h2 := mem_sdiff.mp h1.1
          rw [hA'_eq cu, if_neg hne_ku.symm, if_pos rfl] at h2
          rcases mem_insert.mp h2.1 with rfl | hzer
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hzer).1,
              mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_erase.mp hzer).2, h2.2⟩, ?_⟩⟩)
            rw [← hbi_pre_eq]; exact h1.2
        have hw_mem : w ∈ (A cu \ tight2) \ U_pre.biUnion A := by
          rw [← hbi_pre_eq]
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw, fun h => hw_cov (mem_union_left _ h)⟩,
            fun h => hw_cov (mem_union_right _ h)⟩
        have hc := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_erase_of_mem hw_mem] at hc
        have hpos : 1 ≤ ((A cu \ tight2) \ U_pre.biUnion A).card := card_pos.mpr ⟨w, hw_mem⟩
        omega
      obtain ⟨ck', hck', hv_ck'⟩ := hv_other
      have hpeel_er : IsPeelClosed tight2 A' (insert cu U_pre ∪ C0.erase ck) := by
        refine peel_append_connected tight2 A' (insert cu U_pre) (C0.erase ck) hpeel_cu ?_ hC0er_le3' ?_ hC0er_conn'
        · exact disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp hdisj hcu (mem_of_mem_erase h),
            hdisj_pre_C0.mono_right (erase_subset _ _)⟩
        · refine ⟨ck', hck', ⟨v, mem_inter.mpr ⟨hA'_C0er ck' hck' ▸ hv_ck',
            mem_union_right _ (mem_biUnion.mpr ⟨cu, mem_insert_self _ _, by
              rw [hA'_eq cu, if_neg hne_ku.symm, if_pos rfl]; exact mem_insert_self _ _⟩)⟩⟩⟩
      obtain ⟨v2, hv2, ck'', hck'', hv2_ck''⟩ := hv2_other
      have heq_mid : insert cu (U_pre ∪ C0) = insert ck (insert cu U_pre ∪ C0.erase ck) := by
        ext x; simp only [mem_insert, mem_union, mem_erase]
        by_cases hx : x = ck
        · subst hx; simp [hck]
        · simp [hx]; tauto
      rw [heq_mid]
      have hck_not : ck ∉ insert cu U_pre ∪ C0.erase ck := by
        simp only [mem_union, mem_insert, mem_erase, not_or, not_and]
        exact ⟨⟨hne_ku, hck_not_pre⟩, fun h => absurd rfl h⟩
      refine peel_snoc tight2 A' _ hpeel_er ck hck_not ?_
      have hv2A' : v2 ∈ A' ck := by rw [hA'_eq ck, if_pos rfl]; exact mem_insert_of_mem hv2
      have hnot : v2 ∉ (A' ck \ tight2) \ (insert cu U_pre ∪ C0.erase ck).biUnion A' := fun hm =>
        (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨ck'', mem_union_right _ hck'', hA'_C0er ck'' hck'' ▸ hv2_ck''⟩)
      have hsub : (A' ck \ tight2) \ (insert cu U_pre ∪ C0.erase ck).biUnion A' ⊆ (A' ck).erase v2 := fun z hz =>
        mem_erase.mpr ⟨fun heq => hnot (heq ▸ hz), (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv2A']; omega)
  -- Finally, append U_post (all remaining colors of U after j0)!
  -- Notice insert cu (U_pre ∪ C0) ALREADY covers tight2 ∪ U_pre.biUnion A ∪ A cu (since A cu \ {w} <= A' cu and w in A' ck)!
  have hind_post : ∀ k : ℕ, j0.1 + 1 ≤ k → k ≤ r →
      IsPeelClosed tight2 A' (insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < k).image u) := by
    intro k hk_lo
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk_hi
      by_cases hbase : k = j0.1
      · subst hbase
        have hem : (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < j0.1 + 1) = ∅ := by
          ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        rw [hem, image_empty, union_empty]; exact hU_mid
      · have hprev := ih (by omega) (by omega)
        let ik : Fin r := ⟨k, hk_hi⟩
        have huik_U : u ik ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ ik)
        have huik_ne_cu : u ik ≠ cu := fun h => by
          have := congrArg Fin.val (hu_inj (h.trans hj0_eq.symm)); dsimp only [ik] at this; omega
        have huik_ne_ck : u ik ≠ ck := fun h => disjoint_left.mp hdisj huik_U (h ▸ hck)
        have hstep : insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < k + 1).image u =
            insert (u ik) (insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < k).image u) := by
          ext x; simp only [mem_union, mem_insert, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ((rfl | hx) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr hx))
            · by_cases hjk : j.1 = k
              · left; exact congrArg u (Fin.ext hjk)
              · exact Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)
          · rintro (rfl | (rfl | hx) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
            · exact Or.inr ⟨ik, ⟨by dsimp only [ik]; omega, Nat.lt_succ_self k⟩, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr hx)
            · exact Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩
        rw [hstep]
        have hnot : u ik ∉ insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < k).image u := by
          simp only [mem_union, mem_insert, mem_image, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
          refine ⟨⟨huik_ne_cu, ?_, disjoint_left.mp hdisj huik_U⟩, fun j ⟨_, hj2⟩ heq => ?_⟩
          · intro hm; obtain ⟨j, hj, heq⟩ := mem_image.mp hm
            have h1 := congrArg Fin.val (hu_inj heq); have h2 := (mem_filter.mp hj).2
            dsimp only [ik] at h1; omega
          · have h1 := congrArg Fin.val (hu_inj heq); dsimp only [ik] at h1; omega
        refine peel_snoc tight2 A' _ hprev (u ik) hnot ?_
        have hsub : (A' (u ik) \ tight2) \
            (insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < k).image u).biUnion A' ⊆
            (A (u ik) \ tight2) \ (Finset.univ.filter fun j : Fin r => j.1 < ik.1).biUnion (fun j => A (u j)) := by
          intro z hz
          have h1 := mem_sdiff.mp hz; have h2 := mem_sdiff.mp h1.1
          rw [hA'_eq (u ik), if_neg huik_ne_ck, if_neg huik_ne_cu] at h2
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr h2, fun hm => ?_⟩
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hm
          have hjk : j.1 < k := (mem_filter.mp hj).2
          rcases lt_trichotomy j.1 j0.1 with hlt | heq | hgt
          · have hj_pre : u j ∈ U_pre := mem_image_of_mem u (mem_filter.mpr ⟨mem_univ j, hlt⟩)
            have hbi_z : z ∈ U_pre.biUnion A' := hbi_pre_eq ▸ mem_biUnion.mpr ⟨u j, hj_pre, hzj⟩
            obtain ⟨c, hc, hzc⟩ := mem_biUnion.mp hbi_z
            exact h1.2 (mem_biUnion.mpr ⟨c, mem_union_left _ (mem_insert_of_mem (mem_union_left _ hc)), hzc⟩)
          · have hj_eq : j = j0 := Fin.ext heq
            rw [hj_eq, hj0_eq] at hzj
            by_cases hzw : z = w
            · subst hzw
              exact h1.2 (mem_biUnion.mpr ⟨ck, mem_union_left _ (mem_insert_of_mem (mem_union_right _ hck)),
                by rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _⟩)
            · exact h1.2 (mem_biUnion.mpr ⟨cu, mem_union_left _ (mem_insert_self _ _),
                by rw [hA'_eq cu, if_neg hne_ku.symm, if_pos rfl]; exact mem_insert_of_mem (mem_erase.mpr ⟨hzw, hzj⟩)⟩)
          · have hjU : u j ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ j)
            have hne1 : u j ≠ ck := fun h => disjoint_left.mp hdisj hjU (h ▸ hck)
            have hne2 : u j ≠ cu := fun h => by
              have := congrArg Fin.val (hu_inj (h.trans hj0_eq.symm)); omega
            exact h1.2 (mem_biUnion.mpr ⟨u j, mem_union_right _ (mem_image_of_mem u (mem_filter.mpr ⟨mem_univ j, hgt, hjk⟩)),
              by rw [hA'_eq (u j), if_neg hne1, if_neg hne2]; exact hzj⟩)
        exact (card_le_card hsub).trans (hu_ok ik)
  have hfinal_eq : U ∪ C0 =
      insert cu (U_pre ∪ C0) ∪ (Finset.univ.filter fun j : Fin r => j0.1 < j.1 ∧ j.1 < r).image u := by
    ext x; simp only [mem_union, mem_insert, U_pre, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (hxU | hxC0)
      · rw [← hu_img] at hxU; obtain ⟨j, _, rfl⟩ := mem_image.mp hxU
        rcases lt_trichotomy j.1 j0.1 with hlt | heq | hgt
        · exact Or.inl (Or.inr (Or.inl ⟨j, hlt, rfl⟩))
        · exact Or.inl (Or.inl (by rw [Fin.ext heq, hj0_eq]))
        · exact Or.inr ⟨j, ⟨hgt, j.2⟩, rfl⟩
      · exact Or.inl (Or.inr (Or.inr hxC0))
    · rintro ((rfl | ⟨j, _, rfl⟩ | hxC0) | ⟨j, _, rfl⟩)
      · exact Or.inl hcu
      · exact Or.inl (hu_img ▸ mem_image_of_mem u (mem_univ j))
      · exact Or.inr hxC0
      · exact Or.inl (hu_img ▸ mem_image_of_mem u (mem_univ j))
  rw [hfinal_eq]; exact hind_post r (by omega) le_rfl

/-- Extract a connected component `C0 ⊆ K` of a nonempty finite graph `(K, adj)`. -/
lemma exists_conn_comp {m : ℕ} (adj : Fin m → Fin m → Prop)
    (hsym : ∀ a b, adj a b → adj b a)
    (K : Finset (Fin m)) (hKne : K.Nonempty) :
    ∃ C0 : Finset (Fin m), C0 ⊆ K ∧ C0.Nonempty ∧ IsConn adj C0 ∧
      ∀ a ∈ C0, ∀ b ∈ K \ C0, ¬ adj a b := by
  obtain ⟨c0, hc0⟩ := hKne
  let step : Fin m → Fin m → Prop := fun a b => a ∈ K ∧ b ∈ K ∧ adj a b
  let C0 := K.filter fun b => Relation.ReflTransGen step c0 b
  refine ⟨C0, filter_subset _ _, ⟨c0, mem_filter.mpr ⟨hc0, Relation.ReflTransGen.refl⟩⟩, ?_, ?_⟩
  · intro S hSC0 hSne hSssub
    by_contra hno; push Not at hno
    -- Show every b in C0 is on the same side (in S or not in S) as c0
    have hinv : ∀ b : Fin m, Relation.ReflTransGen step c0 b → (b ∈ S ↔ c0 ∈ S) := by
      intro b hb
      induction hb with
      | refl => exact Iff.rfl
      | @tail x y hcx hxy ih =>
        have hxC0 : x ∈ C0 := mem_filter.mpr ⟨hxy.1, hcx⟩
        have hyC0 : y ∈ C0 := mem_filter.mpr ⟨hxy.2.1, Relation.ReflTransGen.tail hcx hxy⟩
        constructor
        · intro hyS
          rw [← ih]
          by_contra hxnot
          exact hno y hyS x (mem_sdiff.mpr ⟨hxC0, hxnot⟩) (hsym x y hxy.2.2)
        · intro hc0S
          have hxS : x ∈ S := ih.mpr hc0S
          by_contra hynot
          exact hno x hxS y (mem_sdiff.mpr ⟨hyC0, hynot⟩) hxy.2.2
    obtain ⟨w1, hw1S⟩ := hSne
    obtain ⟨w2, hw2C0, hw2notS⟩ := exists_of_ssubset hSssub
    have h1 := (hinv w1 (mem_filter.mp (hSC0 hw1S)).2).mp hw1S
    have h2 := (hinv w2 (mem_filter.mp hw2C0).2).mpr h1
    exact hw2notS h2
  · intro a ha b hb hab
    have hreach : Relation.ReflTransGen step c0 b :=
      Relation.ReflTransGen.tail (mem_filter.mp ha).2 ⟨(mem_filter.mp ha).1, (mem_sdiff.mp hb).1, hab⟩
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hreach⟩)

/-- Build `ord : Fin m ≃ Fin m` from a peelable suffix `U` and a prefix `Pre = univ \ U`
(where `Pre` has size `<= 2`, placed at `0` or `{0, 1}`).
Guarantees `|L_t| <= 2` for every `t` with `ord t in U`! -/
lemma peel_to_ord {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13))
    (U : Finset (Fin m)) (hU : IsPeelClosed tight2 A U) :
    ∃ ord : Fin m ≃ Fin m,
      (∀ t : Fin m, ord t ∈ U ↔ m - U.card ≤ t.1) ∧
      (∀ t : Fin m, ord t ∈ U →
        ((A (ord t) \ tight2).filter fun v => ∀ t' : Fin m, t.1 < t'.1 → v ∉ A (ord t')).card ≤ 2) := by
  obtain ⟨r, u, hu_inj, hu_img, hu_ok⟩ := hU
  have hr_eq : U.card = r := by rw [← hu_img, card_image_of_injective _ hu_inj, card_univ, Fintype.card_fin]
  have hr_le : r ≤ m := by rw [← hr_eq]; exact (card_le_univ U).trans (by rw [Fintype.card_fin])
  have hPre_card : (Finset.univ \ U).card = m - r := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hr_eq]
  let eqPre : Fin (m - r) ≃ ↑(Finset.univ \ U) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (Finset.univ \ U)).trans hPre_card)).symm
  -- Place Pre at indices 0 .. m-r-1, and rev(u) at indices m-r .. m-1 (so u 0 is at m-1, u (r-1) is at m-r!)
  have hsub_lt : ∀ t : Fin m, ¬ t.1 < m - r → m - 1 - t.1 < r := fun t ht => by have := t.2; omega
  let f : Fin m → Fin m := fun t =>
    if h : t.1 < m - r then (eqPre ⟨t.1, h⟩).1
    else u ⟨m - 1 - t.1, hsub_lt t h⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 < m - r <;> by_cases hb : b.1 < m - r
    · simp only [f, dif_pos ha, dif_pos hb] at hab
      have h1 := eqPre.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · simp only [f, dif_pos ha, dif_neg hb] at hab
      have h1 : (eqPre ⟨a.1, ha⟩).1 ∉ U := (mem_sdiff.mp (eqPre ⟨a.1, ha⟩).2).2
      have h2 : u ⟨m - 1 - b.1, hsub_lt b hb⟩ ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ _)
      exact absurd (hab ▸ h2) h1
    · simp only [f, dif_neg ha, dif_pos hb] at hab
      have h1 : (eqPre ⟨b.1, hb⟩).1 ∉ U := (mem_sdiff.mp (eqPre ⟨b.1, hb⟩).2).2
      have h2 : u ⟨m - 1 - a.1, hsub_lt a ha⟩ ∈ U := hu_img ▸ mem_image_of_mem u (mem_univ _)
      exact absurd (hab.symm ▸ h2) h1
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      have h1 := congrArg Fin.val (hu_inj hab)
      dsimp only at h1; exact Fin.ext (by have := a.2; have := b.2; omega)
  let ord : Fin m ≃ Fin m := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨ord, ?_, ?_⟩
  · intro t
    change f t ∈ U ↔ m - U.card ≤ t.1
    rw [hr_eq]
    by_cases ht : t.1 < m - r
    · simp only [f, dif_pos ht]
      exact ⟨fun h => absurd h (mem_sdiff.mp (eqPre ⟨t.1, ht⟩).2).2, fun h => by omega⟩
    · simp only [f, dif_neg ht]
      exact ⟨fun _ => by omega, fun _ => hu_img ▸ mem_image_of_mem u (mem_univ _)⟩
  · intro t htU
    have ht_ge : m - r ≤ t.1 := by
      by_contra hlt; push Not at hlt
      change f t ∈ U at htU; simp only [f, dif_pos hlt] at htU
      exact (mem_sdiff.mp (eqPre ⟨t.1, hlt⟩).2).2 htU
    let idx : Fin r := ⟨m - 1 - t.1, by have := t.2; omega⟩
    have hft : ord t = u idx := by
      change f t = u idx; simp only [f, dif_neg (by omega : ¬ t.1 < m - r)]; rfl
    rw [hft]
    have hsub : ((A (u idx) \ tight2).filter fun v => ∀ t' : Fin m, t.1 < t'.1 → v ∉ A (ord t')) ⊆
        (A (u idx) \ tight2) \ (Finset.univ.filter fun j : Fin r => j.1 < idx.1).biUnion (fun j => A (u j)) := by
      intro v hv
      have hv1 := (mem_filter.mp hv).1
      have hv2 := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨hv1, fun hm => ?_⟩
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hm
      have hjlt : j.1 < idx.1 := (mem_filter.mp hj).2
      let t' : Fin m := ⟨m - 1 - j.1, by have := j.2; omega⟩
      have hlt' : t.1 < t'.1 := by dsimp only [t', idx] at hjlt ⊢; have := t.2; omega
      have hord' : ord t' = u j := by
        change f t' = u j
        simp only [f, dif_neg (by dsimp only [t']; have := j.2; omega : ¬ t'.1 < m - r)]
        exact congrArg u (Fin.ext (by dsimp only [t']; have := j.2; omega))
      exact hv2 t' hlt' (hord' ▸ hvj)
    exact (card_le_card hsub).trans (hu_ok idx)

/-- Stage 2 validity predicate: fixed load profile `L0`, variable `tight2` of size `min 2 |P|`. -/
def Stage2Valid {m : ℕ} (P N1 N2 : Finset (Fin 13)) (forbid : Fin 13 → Finset (Fin m))
    (L0 : Fin m → ℕ) (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m)) : Prop :=
  tight2 ⊆ P ∧ tight2.card = min 2 P.card ∧
  (∀ x : Fin 13, (Sch x).card =
    if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
    else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
    else 0) ∧
  (∀ x : Fin 13, Disjoint (Sch x) (forbid x)) ∧
  (∀ c : Fin m, (Finset.univ.filter fun x : Fin 13 => c ∈ Sch x).card = L0 c)

/-- Stage 2 lexicographic energy: `(load4_bad, |C_rest| - maxPeel, bad_C4_pair)`. -/
noncomputable def stage2Load4Bad {m : ℕ} (N1 : Finset (Fin 13)) (L0 : Fin m → ℕ)
    (Sch : Fin 13 → Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun c : Fin m => L0 c = 4 ∧ Disjoint (Finset.univ.filter fun x => c ∈ Sch x) N1).card

noncomputable def stage2MaxPeel {m : ℕ} (L0 : Fin m → ℕ)
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin m))).filter fun U =>
    U ⊆ (Finset.univ.filter fun c : Fin m => L0 c ≤ 3) ∧
    IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch x) U).sup Finset.card

noncomputable def stage2BadC4Pair {m : ℕ} (P : Finset (Fin 13)) (L0 : Fin m → ℕ)
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m)) : ℕ :=
  if (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 2 ∧
     3 ≤ ((P \ tight2).filter fun v => Sch v ⊆ Finset.univ.filter fun c : Fin m => L0 c = 4).card
  then 1 else 0

noncomputable def stage2Energy {m : ℕ} (P N1 : Finset (Fin 13)) (L0 : Fin m → ℕ)
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m)) : ℕ :=
  100 * stage2Load4Bad N1 L0 Sch +
  10 * ((Finset.univ.filter fun c : Fin m => L0 c ≤ 3).card - stage2MaxPeel L0 tight2 Sch) +
  stage2BadC4Pair P L0 tight2 Sch

lemma stage2MaxPeel_le {m : ℕ} (L0 : Fin m → ℕ) (tight2 : Finset (Fin 13))
    (Sch : Fin 13 → Finset (Fin m)) :
    stage2MaxPeel L0 tight2 Sch ≤ (Finset.univ.filter fun c : Fin m => L0 c ≤ 3).card := by
  refine Finset.sup_le fun U hU => card_le_card (mem_filter.mp hU).2.1

lemma le_stage2MaxPeel {m : ℕ} (L0 : Fin m → ℕ) (tight2 : Finset (Fin 13))
    (Sch : Fin 13 → Finset (Fin m)) (U : Finset (Fin m))
    (hsub : U ⊆ Finset.univ.filter fun c : Fin m => L0 c ≤ 3)
    (hpeel : IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch x) U) :
    U.card ≤ stage2MaxPeel L0 tight2 Sch :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ U, hsub, hpeel⟩)

lemma exists_maxPeel_witness {m : ℕ} (L0 : Fin m → ℕ) (tight2 : Finset (Fin 13))
    (Sch : Fin 13 → Finset (Fin m)) :
    ∃ U : Finset (Fin m), U ⊆ (Finset.univ.filter fun c : Fin m => L0 c ≤ 3) ∧
      IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch x) U ∧
      U.card = stage2MaxPeel L0 tight2 Sch := by
  let S := (Finset.univ : Finset (Finset (Fin m))).filter fun U =>
    U ⊆ (Finset.univ.filter fun c : Fin m => L0 c ≤ 3) ∧
    IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch x) U
  have hSne : S.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, empty_subset _, peel_empty _ _⟩⟩
  obtain ⟨U, hUS, hUmax⟩ := Finset.exists_max_image S Finset.card hSne
  have h1 := (mem_filter.mp hUS).2
  refine ⟨U, h1.1, h1.2, le_antisymm (Finset.le_sup (f := Finset.card) hUS) (Finset.sup_le hUmax)⟩

lemma exists_stage2_min {m : ℕ} (P N1 N2 : Finset (Fin 13)) (forbid : Fin 13 → Finset (Fin m))
    (L0 : Fin m → ℕ) (tight2_0 : Finset (Fin 13)) (Sch_0 : Fin 13 → Finset (Fin m))
    (h0 : Stage2Valid P N1 N2 forbid L0 tight2_0 Sch_0) :
    ∃ tight2 Sch, Stage2Valid P N1 N2 forbid L0 tight2 Sch ∧
      ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
        stage2Energy P N1 L0 tight2 Sch ≤ stage2Energy P N1 L0 tight2' Sch' := by
  have hex : ∃ e : ℕ, ∃ tight2 Sch, Stage2Valid P N1 N2 forbid L0 tight2 Sch ∧
      stage2Energy P N1 L0 tight2 Sch = e := ⟨_, tight2_0, Sch_0, h0, rfl⟩
  let e_min := Nat.find hex
  obtain ⟨tight2, Sch, hval, heq⟩ := Nat.find_spec hex
  refine ⟨tight2, Sch, hval, fun tight2' Sch' hval' => ?_⟩
  rw [heq]
  by_contra hlt; push Not at hlt
  exact Nat.find_min hex hlt ⟨tight2', Sch', hval', rfl⟩

/-- At the Stage 2 minimizer, EVERY load-4 color contains at least one `N1` vertex (`stage2Load4Bad = 0`)! -/
lemma stage2_load4_bad_zero {m : ℕ} (hm_le6 : m ≤ 6)
    (P N1 N2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (forbid : Fin 13 → Finset (Fin m)) (L0 : Fin m → ℕ)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hL0_C4_1_of_N2 : 4 ≤ N2.card → (Finset.univ.filter fun c : Fin m => L0 c = 4).card ≤ 1)
    (hnot_sub : ∀ c : Fin m, L0 c = 4 → ¬ (N1 ⊆ P.filter fun v => c ∈ forbid v))
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m))
    (hval : Stage2Valid P N1 N2 forbid L0 tight2 Sch)
    (hmin : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
      stage2Energy P N1 L0 tight2 Sch ≤ stage2Energy P N1 L0 tight2' Sch') :
    stage2Load4Bad N1 L0 Sch = 0 := by
  rcases hval with ⟨ht_sub, ht_card, hSch_c, hSch_d, hload⟩
  by_contra hne0
  have hpos : 0 < stage2Load4Bad N1 L0 Sch := Nat.pos_of_ne_zero hne0
  obtain ⟨c_hi, hc_hi⟩ := card_pos.mp hpos
  have hc_hi_4 : L0 c_hi = 4 := (mem_filter.mp hc_hi).2.1
  have hc_hi_disj : Disjoint (Finset.univ.filter fun x => c_hi ∈ Sch x) N1 := (mem_filter.mp hc_hi).2.2
  have hA_card : (Finset.univ.filter fun x => c_hi ∈ Sch x).card = 4 := hload c_hi ▸ hc_hi_4
  have hA_sub_N2 : (Finset.univ.filter fun x => c_hi ∈ Sch x) ⊆ N2 := by
    intro x hx
    have hxS : c_hi ∈ Sch x := (mem_filter.mp hx).2
    have hx_not1 : x ∉ N1 := disjoint_left.mp hc_hi_disj hx
    have hpos_x : 0 < (Sch x).card := card_pos.mpr ⟨c_hi, hxS⟩
    rw [hSch_c x, if_neg hx_not1] at hpos_x
    by_contra hx_not2
    rw [if_neg hx_not2] at hpos_x; omega
  have hN2_ge4 : 4 ≤ N2.card := hA_card ▸ card_le_card hA_sub_N2
  have hC4_eq1 : (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 1 :=
    le_antisymm (hL0_C4_1_of_N2 hN2_ge4) (card_pos.mpr ⟨c_hi, mem_filter.mpr ⟨mem_univ c_hi, hc_hi_4⟩⟩)
  have hCrest_le6 : (Finset.univ.filter fun c : Fin m => L0 c ≤ 3).card ≤ 6 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm_le6)
  have hex_u : ∃ u ∈ N1, c_hi ∉ forbid u := by
    by_contra hno; push Not at hno
    exact hnot_sub c_hi hc_hi_4 fun u hu => mem_filter.mpr ⟨hP_un ▸ mem_union_left _ hu, hno u hu⟩
  obtain ⟨u, huN1, huf⟩ := hex_u
  have hu_notS : c_hi ∉ Sch u := fun hm => disjoint_right.mp hc_hi_disj huN1 (mem_filter.mpr ⟨mem_univ u, hm⟩)
  -- Helper: any valid (tight2', Sch') with c_hi in Sch' u has stage2Load4Bad = 0 (since C4 = {c_hi})!
  have hcontra_of : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' → c_hi ∈ Sch' u → False := by
    intro tight2' Sch' hval' hmem'
    have hbad0 : stage2Load4Bad N1 L0 Sch' = 0 := by
      rw [stage2Load4Bad, card_eq_zero]; ext c
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hc4 hdisj'
      have hceq : c = c_hi := by
        have hsub : ({c, c_hi} : Finset (Fin m)) ⊆ Finset.univ.filter fun x => L0 x = 4 :=
          insert_subset (mem_filter.mpr ⟨mem_univ c, hc4⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c_hi, hc_hi_4⟩))
        by_contra hne
        have := (card_pair hne) ▸ card_le_card hsub; omega
      subst hceq
      exact disjoint_right.mp hdisj' huN1 (mem_filter.mpr ⟨mem_univ u, hmem'⟩)
    have hE := hmin tight2' Sch' hval'
    dsimp only [stage2Energy] at hE
    have hb1 : stage2BadC4Pair P L0 tight2' Sch' ≤ 1 := by dsimp only [stage2BadC4Pair]; split_ifs <;> omega
    rw [hbad0] at hE; omega
  by_cases hut : u ∈ tight2
  · -- Case 1: u in tight2 -> pick w in (A c_hi) \ tight2 and transferTight2 (u <- c_hi <- w)!
    have ht_le2 : tight2.card ≤ 2 := by rw [ht_card]; exact min_le_left _ _
    have hex_w : ((Finset.univ.filter fun x => c_hi ∈ Sch x) \ tight2).Nonempty := by
      refine card_pos.mp ?_
      have h1 := card_union_le ((Finset.univ.filter fun x => c_hi ∈ Sch x) \ tight2) tight2
      rw [sdiff_union_self_eq_union] at h1
      have h2 : (Finset.univ.filter fun x => c_hi ∈ Sch x).card ≤ ((Finset.univ.filter fun x => c_hi ∈ Sch x) ∪ tight2).card :=
        card_le_card subset_union_left
      omega
    obtain ⟨w, hw⟩ := hex_w
    have hwA : w ∈ Finset.univ.filter fun x => c_hi ∈ Sch x := (mem_sdiff.mp hw).1
    have hw_not_t : w ∉ tight2 := (mem_sdiff.mp hw).2
    have hwS : c_hi ∈ Sch w := (mem_filter.mp hwA).2
    have hwP : w ∈ P := hP_un ▸ mem_union_right _ (hA_sub_N2 hwA)
    obtain ⟨hsub', hcard', hSch_c', hSch_d', _, hload'⟩ :=
      transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
        u w hut hwP hw_not_t c_hi hwS hu_notS huf
    refine hcontra_of (insert w (tight2.erase u)) (transferTight2Sch Sch u w c_hi)
      ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩ ?_
    simp [transferTight2Sch]
  · -- Case 2: u not in tight2 -> (Sch u).card = 4! Pick any w in A c_hi (w in N2):
    -- |(Sch w).erase c_hi ∪ forbid w| <= 1 + 2 = 3 < 4 = (Sch u).card -> pick c2 in Sch u \ (Sch w ∪ forbid w), swap2!
    have hu_card4 : (Sch u).card = 4 := by rw [hSch_c u, if_pos huN1, if_neg hut]
    obtain ⟨w, hwA⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun x => c_hi ∈ Sch x).card)
    have hwN2 : w ∈ N2 := hA_sub_N2 hwA
    have hwS : c_hi ∈ Sch w := (mem_filter.mp hwA).2
    have huw : u ≠ w := fun h => disjoint_left.mp hP_disj huN1 (h ▸ hwN2)
    have hw_not1 : w ∉ N1 := disjoint_right.mp hP_disj hwN2
    have hw_card_le2 : (Sch w).card ≤ 2 := by rw [hSch_c w, if_neg hw_not1, if_pos hwN2]; split_ifs <;> omega
    have hbad_le3 : ((Sch w).erase c_hi ∪ forbid w).card ≤ 3 := by
      have h1 := card_union_le ((Sch w).erase c_hi) (forbid w)
      rw [card_erase_of_mem hwS] at h1
      have h2 := hforb_N2 w hwN2
      omega
    have hex_c2 : (Sch u \ ((Sch w).erase c_hi ∪ forbid w)).Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      have := card_le_card hem; omega
    obtain ⟨c2, hc2⟩ := hex_c2
    have hc2_u : c2 ∈ Sch u := (mem_sdiff.mp hc2).1
    have hc2_not : c2 ∉ (Sch w).erase c_hi ∪ forbid w := (mem_sdiff.mp hc2).2
    have hc2_ne : c2 ≠ c_hi := fun h => hu_notS (h ▸ hc2_u)
    have hc2_notw : c2 ∉ Sch w := fun hm => hc2_not (mem_union_left _ (mem_erase.mpr ⟨hc2_ne, hm⟩))
    have hc2_notfw : c2 ∉ forbid w := fun hm => hc2_not (mem_union_right _ hm)
    obtain ⟨hcard', hdisj', _, hload'⟩ :=
      swap2_props Sch forbid u w huw c2 c_hi hc2_ne hc2_u hu_notS huf hwS hc2_notw hc2_notfw hSch_d
    refine hcontra_of tight2 (swap2 Sch u w c2 c_hi)
      ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩ ?_
    simp [swap2]

/-- At the Stage 2 minimizer, if `C4 = ∅` (all colors have load <= 3), then `maxPeel >= m - 1`
(at most ONE color is left unpeeled, which goes to `t = 0` where `L_0 = ∅`!). -/
lemma stage2_C4_zero {m : ℕ} (_hm56 : m = 5 ∨ m = 6)
    (P N1 N2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (hsum_ge10 : 3 ≤ P.card → 10 ≤ 4 * N1.card + 2 * N2.card - min 2 P.card)
    (forbid : Fin 13 → Finset (Fin m)) (L0 : Fin m → ℕ)
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hL0_le3 : ∀ c : Fin m, L0 c ≤ 3)
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m))
    (hval : Stage2Valid P N1 N2 forbid L0 tight2 Sch)
    (hmin : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
      stage2Energy P N1 L0 tight2 Sch ≤ stage2Energy P N1 L0 tight2' Sch') :
    m - 1 ≤ stage2MaxPeel L0 tight2 Sch := by
  rcases hval with ⟨ht_sub, ht_card, hSch_c, hSch_d, hload⟩
  have hCrest_univ : (Finset.univ.filter fun c : Fin m => L0 c ≤ 3) = Finset.univ := by
    ext c; simp [hL0_le3 c]
  have hC4_empty : (Finset.univ.filter fun c : Fin m => L0 c = 4) = ∅ := by
    ext c; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; have := hL0_le3 c; omega
  have hload4_bad0 : ∀ S' : Fin 13 → Finset (Fin m), stage2Load4Bad N1 L0 S' = 0 := fun S' => by
    rw [stage2Load4Bad, card_eq_zero]; ext c
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro h4; have := hL0_le3 c; omega
  have hbad_pair0 : ∀ t' S', stage2BadC4Pair P L0 t' S' = 0 := fun t' S' => by
    dsimp only [stage2BadC4Pair]; rw [hC4_empty, card_empty]; simp
  let A : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch x
  obtain ⟨U, _, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
  -- Helper: any valid (t', S') with a peelable U' of card > U.card contradicts hmin!
  have hcontra_peel : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
      ∀ U' : Finset (Fin m), IsPeelClosed tight2' (fun c => Finset.univ.filter fun x => c ∈ Sch' x) U' →
      U.card < U'.card → False := by
    intro tight2' Sch' hval' U' hU' hlt
    have hle_max : U'.card ≤ stage2MaxPeel L0 tight2' Sch' :=
      Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ U', hCrest_univ.symm ▸ subset_univ _, hU'⟩)
    have hE := hmin tight2' Sch' hval'
    dsimp only [stage2Energy] at hE
    rw [hload4_bad0, hload4_bad0, hbad_pair0, hbad_pair0, hCrest_univ, card_univ, Fintype.card_fin] at hE
    have hU_le : stage2MaxPeel L0 tight2 Sch ≤ m := by
      have := stage2MaxPeel_le L0 tight2 Sch; rw [hCrest_univ, card_univ, Fintype.card_fin] at this; exact this
    have hU'_le : stage2MaxPeel L0 tight2' Sch' ≤ m := by
      have := stage2MaxPeel_le L0 tight2' Sch'; rw [hCrest_univ, card_univ, Fintype.card_fin] at this; exact this
    omega
  by_contra hlt_m1
  let K := Finset.univ \ U
  have hK_card : K.card = m - U.card := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
  have hK_ge2 : 2 ≤ K.card := by omega
  -- Every c in K has |A c| = 3 and Disjoint (A c) (tight2 ∪ U.biUnion A)
  have hK_props : ∀ c ∈ K, (A c).card = 3 ∧ Disjoint (A c) tight2 ∧ Disjoint (A c) (U.biUnion A) := by
    intro c hcK
    have hcnotU : c ∉ U := (mem_sdiff.mp hcK).2
    have hge3 : 3 ≤ ((A c \ tight2) \ U.biUnion A).card := by
      by_contra hlt3
      have hpeel' := peel_snoc tight2 A U hU_peel c hcnotU (by omega)
      exact hcontra_peel tight2 Sch ⟨ht_sub, ht_card, hSch_c, hSch_d, hload⟩ (insert c U) hpeel'
        (by rw [card_insert_of_notMem hcnotU]; omega)
    have hle3 : (A c).card ≤ 3 := (hload c).symm ▸ hL0_le3 c
    have hsub : (A c \ tight2) \ U.biUnion A ⊆ A c := sdiff_subset.trans sdiff_subset
    have heq : (A c \ tight2) \ U.biUnion A = A c := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨by have := card_le_card hsub; omega, ?_, ?_⟩
    · refine disjoint_left.mpr fun v hvA hvt => ?_
      rw [← heq] at hvA; exact (mem_sdiff.mp (mem_sdiff.mp hvA).1).2 hvt
    · refine disjoint_left.mpr fun v hvA hvU => ?_
      rw [← heq] at hvA; exact (mem_sdiff.mp hvA).2 hvU
  -- Helper: every v in A c (c in K) lies in P \ tight2 and has (Sch v).card >= 2
  have hK_v_props : ∀ c ∈ K, ∀ v ∈ A c, v ∈ P ∧ v ∉ tight2 ∧ 2 ≤ (Sch v).card ∧ Sch v ⊆ K := by
    intro c hcK v hvA
    have hvnott : v ∉ tight2 := disjoint_left.mp (hK_props c hcK).2.1 hvA
    have hvnotU : v ∉ U.biUnion A := disjoint_left.mp (hK_props c hcK).2.2 hvA
    have hcv : c ∈ Sch v := (mem_filter.mp hvA).2
    have hpos : 0 < (Sch v).card := card_pos.mpr ⟨c, hcv⟩
    have hvP : v ∈ P := by
      by_contra hnotP
      have hnot1 : v ∉ N1 := fun h => hnotP (hP_un ▸ mem_union_left _ h)
      have hnot2 : v ∉ N2 := fun h => hnotP (hP_un ▸ mem_union_right _ h)
      rw [hSch_c v, if_neg hnot1, if_neg hnot2] at hpos; omega
    have hge2 : 2 ≤ (Sch v).card := by
      rw [hSch_c v]
      rcases mem_union.mp (hP_un ▸ hvP) with h1 | h2
      · rw [if_pos h1, if_neg hvnott]; omega
      · rw [if_neg (disjoint_right.mp hP_disj h2), if_pos h2, if_neg hvnott]
    have hsubK : Sch v ⊆ K := fun c' hc' =>
      mem_sdiff.mpr ⟨mem_univ c', fun hc'U => hvnotU (mem_biUnion.mpr ⟨c', hc'U, mem_filter.mpr ⟨mem_univ v, hc'⟩⟩)⟩
    exact ⟨hvP, hvnott, hge2, hsubK⟩
  -- Hence P.card >= 3, so tight2.card = 2!
  have hP_ge3 : 3 ≤ P.card := by
    obtain ⟨c0, hc0K⟩ := card_pos.mp (by omega : 0 < K.card)
    have hsub : A c0 ⊆ P := fun v hv => (hK_v_props c0 hc0K v hv).1
    exact (hK_props c0 hc0K).1 ▸ card_le_card hsub
  have ht_eq2 : tight2.card = 2 := by rw [ht_card, min_eq_left (by omega)]
  obtain ⟨s1, s2, hs12_ne, ht_eq⟩ := card_eq_two.mp ht_eq2
  have hs1_t : s1 ∈ tight2 := ht_eq ▸ mem_insert_self s1 {s2}
  have hs2_t : s2 ∈ tight2 := ht_eq ▸ mem_insert_of_mem (mem_singleton_self s2)
  -- Every s in tight2 has Sch s ⊆ U and 1 <= (Sch s).card!
  have ht_in_U : ∀ s ∈ tight2, 1 ≤ (Sch s).card ∧ Sch s ⊆ U := by
    intro s hs
    have hsP : s ∈ P := ht_sub hs
    have hge1 : 1 ≤ (Sch s).card := by
      rw [hSch_c s]
      rcases mem_union.mp (hP_un ▸ hsP) with h1 | h2
      · rw [if_pos h1, if_pos hs]; omega
      · rw [if_neg (disjoint_right.mp hP_disj h2), if_pos h2, if_pos hs]
    have hsubU : Sch s ⊆ U := fun c hc => by
      by_contra hnotU
      have hcK : c ∈ K := mem_sdiff.mpr ⟨mem_univ c, hnotU⟩
      exact disjoint_left.mp (hK_props c hcK).2.1 (mem_filter.mpr ⟨mem_univ s, hc⟩) hs
    exact ⟨hge1, hsubU⟩
  -- In particular, U is nonempty!
  have hUne : U.Nonempty := by
    obtain ⟨c, hc⟩ := card_pos.mp (ht_in_U s1 hs1_t).1
    exact ⟨c, (ht_in_U s1 hs1_t).2 hc⟩
  -- Pick a connected component C0 ⊆ K!
  obtain ⟨C0, hC0_sub, hC0_ne, hC0_conn, hC0_isol⟩ :=
    exists_conn_comp (fun a b => (A a ∩ A b).Nonempty) (fun a b ⟨v, hv⟩ => ⟨v, inter_comm (A a) (A b) ▸ hv⟩)
      K (card_pos.mp (by omega))
  -- Every v in A c (c in C0) has Sch v ⊆ C0, so 2 <= C0.card!
  have hC0_v_sub : ∀ c ∈ C0, ∀ v ∈ A c, Sch v ⊆ C0 := fun c hcC0 v hvA c' hc' => by
    have hc'K : c' ∈ K := (hK_v_props c (hC0_sub hcC0) v hvA).2.2.2 hc'
    by_contra hnotC0
    exact hC0_isol c hcC0 c' (mem_sdiff.mpr ⟨hc'K, hnotC0⟩) ⟨v, mem_inter.mpr ⟨hvA, mem_filter.mpr ⟨mem_univ v, hc'⟩⟩⟩
  have hC0_ge2 : 2 ≤ C0.card := by
    obtain ⟨c0, hc0⟩ := hC0_ne
    obtain ⟨v0, hv0⟩ := card_pos.mp (by rw [(hK_props c0 (hC0_sub hc0)).1]; omega : 0 < (A c0).card)
    exact (hK_v_props c0 (hC0_sub hc0) v0 hv0).2.2.1.trans (card_le_card (hC0_v_sub c0 hc0 v0 hv0))
  -- Extract two non-cut-vertices ck1 != ck2 in C0!
  obtain ⟨ck1, ck2, hck1_C0, hck2_C0, hck12_ne, hC0_er1, hC0_er2⟩ :=
    exists_two_non_cut (fun a b => (A a ∩ A b).Nonempty) (fun a b ⟨v, hv⟩ => ⟨v, inter_comm (A a) (A b) ▸ hv⟩)
      C0 hC0_ge2 hC0_conn
  have hdisj_UC0 : Disjoint U C0 := disjoint_sdiff_self_right.mono_right hC0_sub
  -- Step 1: For any non-cut-vertex ck in C0 and s in tight2, we MUST have ck in forbid s!
  have htight_forb : ∀ ck ∈ C0, IsConn (fun a b => (A a ∩ A b).Nonempty) (C0.erase ck) →
      ∀ s ∈ tight2, ck ∈ forbid s := by
    intro ck hckC0 hconn_er s hs
    by_contra hnotf
    have hckK : ck ∈ K := hC0_sub hckC0
    have hsnotck : ck ∉ Sch s := fun hm => (mem_sdiff.mp hckK).2 ((ht_in_U s hs).2 hm)
    obtain ⟨v, hvA⟩ := card_pos.mp (by rw [(hK_props ck hckK).1]; omega : 0 < (A ck).card)
    have hvprops := hK_v_props ck hckK v hvA
    -- Pick ck' in C0.erase ck with v in A ck', and v2 in (A ck).erase v with v2 in A ck'' (ck'' in C0.erase ck)
    have hex_ck' : ∃ ck' ∈ C0.erase ck, v ∈ A ck' := by
      have hpos : 0 < ((Sch v).erase ck).card := by rw [card_erase_of_mem (mem_filter.mp hvA).2]; omega
      obtain ⟨ck', hck'⟩ := card_pos.mp hpos
      exact ⟨ck', mem_erase.mpr ⟨(mem_erase.mp hck').1, hC0_v_sub ck hckC0 v hvA (mem_of_mem_erase hck')⟩,
        mem_filter.mpr ⟨mem_univ v, mem_of_mem_erase hck'⟩⟩
    obtain ⟨ck', hck'_er, hv_ck'⟩ := hex_ck'
    have hex_v2 : ∃ v2 ∈ (A ck).erase v, ∃ ck'' ∈ C0.erase ck, v2 ∈ A ck'' := by
      have hpos : 0 < ((A ck).erase v).card := by rw [card_erase_of_mem hvA, (hK_props ck hckK).1]; omega
      obtain ⟨v2, hv2⟩ := card_pos.mp hpos
      have hv2A : v2 ∈ A ck := mem_of_mem_erase hv2
      have hpos2 : 0 < ((Sch v2).erase ck).card := by
        rw [card_erase_of_mem (mem_filter.mp hv2A).2]; have := (hK_v_props ck hckK v2 hv2A).2.2.1; omega
      obtain ⟨ck'', hck''⟩ := card_pos.mp hpos2
      exact ⟨v2, hv2, ck'', mem_erase.mpr ⟨(mem_erase.mp hck'').1, hC0_v_sub ck hckC0 v2 hv2A (mem_of_mem_erase hck'')⟩,
        mem_filter.mpr ⟨mem_univ v2, mem_of_mem_erase hck''⟩⟩
    obtain ⟨v2, hv2_er, ck'', hck''_er, hv2_ck''⟩ := hex_v2
    let tight2' := insert v (tight2.erase s)
    let Sch' := transferTight2Sch Sch s v ck
    let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
    obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
      transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
        s v hs hvprops.1 hvprops.2.1 ck (mem_filter.mp hvA).2 hsnotck hnotf
    -- Show C0 peels first under (tight2', A'): C0.erase ck (seeded by v in tight2'), then ck (via v2)!
    have hA'_er : ∀ c ∈ C0.erase ck, A' c = A c := fun c hc => by
      dsimp only [A']; rw [hA'_eq c, if_neg (mem_erase.mp hc).1]
    have hpeel_er : IsPeelClosed tight2' A' (∅ ∪ C0.erase ck) := by
      refine peel_append_connected tight2' A' ∅ (C0.erase ck) (peel_empty _ _) (disjoint_empty_left _) ?_ ?_ ?_
      · intro c hc; rw [hA'_er c hc]; exact le_of_eq (hK_props c (hC0_sub (mem_of_mem_erase hc))).1
      · exact ⟨ck', hck'_er, ⟨v, mem_inter.mpr ⟨hA'_er ck' hck'_er ▸ hv_ck', mem_union_left _ (mem_insert_self _ _)⟩⟩⟩
      · intro S hS hSne hSss; obtain ⟨a, ha, b, hb, hab⟩ := hconn_er S hS hSne hSss
        refine ⟨a, ha, b, hb, ?_⟩
        dsimp only; rw [hA'_er a (hS ha), hA'_er b (mem_sdiff.mp hb).1]; exact hab
    rw [empty_union] at hpeel_er
    have hpeel_C0 : IsPeelClosed tight2' A' C0 := by
      rw [← insert_erase hckC0]
      refine peel_snoc tight2' A' (C0.erase ck) hpeel_er ck (notMem_erase ck C0) ?_
      have hv2A' : v2 ∈ A' ck := by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_of_mem hv2_er
      have hnot : v2 ∉ (A' ck \ tight2') \ (C0.erase ck).biUnion A' := fun hm =>
        (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨ck'', hck''_er, hA'_er ck'' hck''_er ▸ hv2_ck''⟩)
      have hsub : (A' ck \ tight2') \ (C0.erase ck).biUnion A' ⊆ (A' ck).erase v2 := fun z hz =>
        mem_erase.mpr ⟨fun heq => hnot (heq ▸ hz), (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
      have hck_card3' : (A' ck).card = 3 := by
        dsimp only [A']; rw [hload' ck]; exact (hK_props ck hckK).1
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv2A', hck_card3'])
    -- Now s in A' ck <= C0.biUnion A', so tight2 <= tight2' ∪ C0.biUnion A', so C0 ∪ U peels!
    have hpeel_C0U : IsPeelClosed tight2' A' (C0 ∪ U) := by
      refine peel_concat_of_cover tight2 tight2' A A' C0 U hpeel_C0 hU_peel hdisj_UC0.symm ?_ ?_
      · intro c hcU; dsimp only [A']; rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hdisj_UC0 (h ▸ hcU) hckC0)]
      · intro x hx
        by_cases hxs : x = s
        · subst hxs
          exact mem_union_right _ (mem_biUnion.mpr ⟨ck, hckC0, by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _⟩)
        · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hxs, hx⟩))
    exact hcontra_peel tight2' Sch' ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
      (C0 ∪ U) hpeel_C0U (by rw [card_union_of_disjoint hdisj_UC0.symm]; omega)
  -- Hence tight2 = Fset ck1 ∩ Fset ck2 and tight2 ⊆ N2!
  have ht_sub_inter : tight2 ⊆ P.filter fun v => ck1 ∈ forbid v ∧ ck2 ∈ forbid v := fun s hs =>
    mem_filter.mpr ⟨ht_sub hs, htight_forb ck1 hck1_C0 hC0_er1 s hs, htight_forb ck2 hck2_C0 hC0_er2 s hs⟩
  have ht_eq_inter : tight2 = P.filter fun v => ck1 ∈ forbid v ∧ ck2 ∈ forbid v :=
    eq_of_subset_of_card_le ht_sub_inter ((hFinter ck1 ck2 hck12_ne).trans (le_of_eq ht_eq2.symm))
  have ht_sub_N2 : tight2 ⊆ N2 := fun s hs => by
    rcases mem_union.mp (hP_un ▸ ht_sub hs) with hs1 | hs2
    · have h1 := htight_forb ck1 hck1_C0 hC0_er1 s hs
      have h2 := htight_forb ck2 hck2_C0 hC0_er2 s hs
      have hsub2 : ({ck1, ck2} : Finset (Fin m)) ⊆ forbid s := insert_subset h1 (singleton_subset_iff.mpr h2)
      have := (card_pair hck12_ne) ▸ card_le_card hsub2
      have := hforb_N1 s hs1; omega
    · exact hs2
  -- Case A: (U.biUnion A \ tight2) is nonempty -> pick w in A cu1 \ tight2!
  -- Since w not in tight2, (Sch w).card >= 2 and Sch w <= U => w in A cu1 ∩ A cu2 (cu1 != cu2)!
  -- And w not in tight2 = Fset ck1 ∩ Fset ck2 => ck1 not in forbid w or ck2 not in forbid w!
  -- By peel_after_swap2, A ck_i <= Fset cu1 ∩ Fset cu2, contradicting 3 <= 2!
  by_cases hex_w : (U.biUnion A \ tight2).Nonempty
  · obtain ⟨w, hw⟩ := hex_w
    have hw_not_t : w ∉ tight2 := (mem_sdiff.mp hw).2
    obtain ⟨cu0, hcu0U, hwA0⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
    have hpos_w : 0 < (Sch w).card := card_pos.mpr ⟨cu0, (mem_filter.mp hwA0).2⟩
    have hwP : w ∈ P := by
      by_contra hnotP
      rw [hSch_c w, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
        if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos_w; omega
    have hw_ge2 : 2 ≤ (Sch w).card := by
      rw [hSch_c w]
      rcases mem_union.mp (hP_un ▸ hwP) with h1 | h2
      · rw [if_pos h1, if_neg hw_not_t]; omega
      · rw [if_neg (disjoint_right.mp hP_disj h2), if_pos h2, if_neg hw_not_t]
    have hw_subU : Sch w ⊆ U := fun c hc => by
      by_contra hnotU
      exact disjoint_right.mp (hK_props c (mem_sdiff.mpr ⟨mem_univ c, hnotU⟩)).2.2
        (mem_sdiff.mp hw).1 (mem_filter.mpr ⟨mem_univ w, hc⟩)
    obtain ⟨cu1, cu2, hcu12_ne, hcu12_sub⟩ : ∃ cu1 cu2 : Fin m, cu1 ≠ cu2 ∧ cu1 ∈ Sch w ∧ cu2 ∈ Sch w := by
      obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (Sch w).card)
      obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [card_erase_of_mem hc1]; omega : 0 < ((Sch w).erase c1).card)
      exact ⟨c1, c2, (mem_erase.mp hc2).1.symm, hc1, mem_of_mem_erase hc2⟩
    have hcu1U : cu1 ∈ U := hw_subU hcu12_sub.1
    have hcu2U : cu2 ∈ U := hw_subU hcu12_sub.2
    -- For any non-cut-vertex ck in C0 with ck notin forbid w, A ck <= Fset cu1 ∩ Fset cu2!
    have hA_sub_F : ∀ ck ∈ C0, IsConn (fun a b => (A a ∩ A b).Nonempty) (C0.erase ck) →
        ck ∉ forbid w → ∀ cu ∈ U, cu ∈ Sch w → A ck ⊆ P.filter fun v => cu ∈ forbid v := by
      intro ck hckC0 hconn_er hwf cu hcuU hcuw v hvA
      have hckK : ck ∈ K := hC0_sub hckC0
      have hvprops := hK_v_props ck hckK v hvA
      refine mem_filter.mpr ⟨hvprops.1, ?_⟩
      by_contra hvnotf
      have hne_ku : ck ≠ cu := fun h => disjoint_left.mp hdisj_UC0 hcuU (h ▸ hckC0)
      have hne_vw : v ≠ w := fun h => disjoint_left.mp (hK_props ck hckK).2.2 hvA
        (h ▸ mem_biUnion.mpr ⟨cu, hcuU, mem_filter.mpr ⟨mem_univ w, hcuw⟩⟩)
      have hv_notcu : cu ∉ Sch v := fun hm => (mem_sdiff.mp (hvprops.2.2.2 hm)).2 hcuU
      have hw_notck : ck ∉ Sch w := fun hm => (mem_sdiff.mp hckK).2 (hw_subU hm)
      have hex_ck' : ∃ ck' ∈ C0.erase ck, v ∈ A ck' := by
        obtain ⟨ck', hck'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hvA).2]; omega : 0 < ((Sch v).erase ck).card)
        exact ⟨ck', mem_erase.mpr ⟨(mem_erase.mp hck').1, hC0_v_sub ck hckC0 v hvA (mem_of_mem_erase hck')⟩,
          mem_filter.mpr ⟨mem_univ v, mem_of_mem_erase hck'⟩⟩
      have hex_v2 : ∃ v2 ∈ (A ck).erase v, ∃ ck'' ∈ C0.erase ck, v2 ∈ A ck'' := by
        obtain ⟨v2, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hvA, (hK_props ck hckK).1]; omega : 0 < ((A ck).erase v).card)
        have hv2A : v2 ∈ A ck := mem_of_mem_erase hv2
        obtain ⟨ck'', hck''⟩ := card_pos.mp (by
          rw [card_erase_of_mem (mem_filter.mp hv2A).2]; have := (hK_v_props ck hckK v2 hv2A).2.2.1; omega : 0 < ((Sch v2).erase ck).card)
        exact ⟨v2, hv2, ck'', mem_erase.mpr ⟨(mem_erase.mp hck'').1, hC0_v_sub ck hckC0 v2 hv2A (mem_of_mem_erase hck'')⟩,
          mem_filter.mpr ⟨mem_univ v2, mem_of_mem_erase hck''⟩⟩
      obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
        swap2_props Sch forbid v w hne_vw ck cu hne_ku (mem_filter.mp hvA).2 hv_notcu hvnotf hcuw hw_notck hwf hSch_d
      have hpeel' := peel_after_swap2 tight2 A (fun c => Finset.univ.filter fun x => c ∈ swap2 Sch v w ck cu x)
        U C0 hU_peel hdisj_UC0 (fun c hc => (hK_props c (hC0_sub hc)).1)
        ck cu hckC0 hcuU hconn_er v w hvA (mem_filter.mpr ⟨mem_univ w, hcuw⟩) hex_ck' hex_v2 hA'_eq
      exact hcontra_peel tight2 (swap2 Sch v w ck cu)
        ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
        (U ∪ C0) hpeel' (by rw [card_union_of_disjoint hdisj_UC0]; omega)
    have hnot_both : ¬ (ck1 ∈ forbid w ∧ ck2 ∈ forbid w) := fun h =>
      hw_not_t (ht_eq_inter ▸ mem_filter.mpr ⟨hwP, h⟩)
    have hex_ck : ∃ ck ∈ C0, IsConn (fun a b => (A a ∩ A b).Nonempty) (C0.erase ck) ∧ ck ∉ forbid w := by
      by_cases h1 : ck1 ∈ forbid w
      · exact ⟨ck2, hck2_C0, hC0_er2, fun h2 => hnot_both ⟨h1, h2⟩⟩
      · exact ⟨ck1, hck1_C0, hC0_er1, h1⟩
    obtain ⟨ck, hckC0, hconn_er, hwf⟩ := hex_ck
    have hsub_both : A ck ⊆ P.filter fun v => cu1 ∈ forbid v ∧ cu2 ∈ forbid v := fun v hv => by
      have h1 := mem_filter.mp (hA_sub_F ck hckC0 hconn_er hwf cu1 hcu1U hcu12_sub.1 hv)
      have h2 := mem_filter.mp (hA_sub_F ck hckC0 hconn_er hwf cu2 hcu2U hcu12_sub.2 hv)
      exact mem_filter.mpr ⟨h1.1, h1.2, h2.2⟩
    have hc3 := (hK_props ck (hC0_sub hckC0)).1
    have hc2 := hFinter cu1 cu2 hcu12_ne
    have := card_le_card hsub_both; omega
  · -- Case B: U.biUnion A ⊆ tight2!
    -- Since tight2 ⊆ N2, sum_{c in U} L0 c = sum_{s in tight2} need s = 2, so every c in U has L0 c <= 2!
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hex_w
    have hU_le2 : ∀ c ∈ U, (A c).card ≤ 2 := fun c hcU =>
      (card_le_card (subset_biUnion_of_mem A hcU |>.trans hex_w)).trans (le_of_eq ht_eq2)
    have hsum_U_eq2 : ∑ c ∈ U, L0 c = 2 := by
      have h1 : ∑ c ∈ U, L0 c = ∑ v : Fin 13, (Sch v ∩ U).card := by
        calc ∑ c ∈ U, L0 c = ∑ c ∈ U, (A c).card := sum_congr rfl fun c _ => (hload c).symm
          _ = ∑ v : Fin 13, (Sch v ∩ U).card := sum_load_over_sub Sch U
      rw [h1]
      have hsub : ∑ v : Fin 13, (Sch v ∩ U).card = ∑ v ∈ tight2, (Sch v ∩ U).card := by
        symm; refine sum_subset (subset_univ tight2) fun v _ hvt => ?_
        rw [card_eq_zero]; ext c; simp only [mem_inter, notMem_empty, iff_false, not_and]
        intro hcS hcU
        exact hvt (hex_w (mem_biUnion.mpr ⟨c, hcU, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩))
      rw [hsub]
      calc ∑ v ∈ tight2, (Sch v ∩ U).card
          = ∑ v ∈ tight2, (Sch v).card := sum_congr rfl fun v hv => by
              rw [inter_eq_left.mpr (ht_in_U v hv).2]
        _ = ∑ _v ∈ tight2, 1 := sum_congr rfl fun v hv => by
              have hv2 := ht_sub_N2 hv
              rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_pos hv]
        _ = 2 := by rw [sum_const, smul_eq_mul, ht_eq2, mul_one]
    by_cases hK3 : 3 ≤ K.card
    · -- Pick ck3 in K \ {ck1, ck2}! Since forbid s1 = {ck1, ck2} (|forbid s1| <= 2 and ck1, ck2 in forbid s1),
      -- ck3 not in forbid s1! Do transferTight2 (s1 <- ck3 <- v): every c in U still has L0 c <= 2 so U peels,
      -- and v in tight2' ∩ A' ck' peels ck' in K.erase ck3!
      have hne_sdiff : (K \ {ck1, ck2}).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        have h1 := card_le_card hem; rw [card_pair hck12_ne] at h1; omega
      obtain ⟨ck3, hck3⟩ := hne_sdiff
      have hck3K : ck3 ∈ K := (mem_sdiff.mp hck3).1
      have hck3_not12 : ck3 ∉ ({ck1, ck2} : Finset (Fin m)) := (mem_sdiff.mp hck3).2
      have hck3_notf : ck3 ∉ forbid s1 := by
        intro hm
        have h1 := htight_forb ck1 hck1_C0 hC0_er1 s1 hs1_t
        have h2 := htight_forb ck2 hck2_C0 hC0_er2 s1 hs1_t
        have hsub3 : ({ck3, ck1, ck2} : Finset (Fin m)) ⊆ forbid s1 :=
          insert_subset hm (insert_subset h1 (singleton_subset_iff.mpr h2))
        have hc3 : ({ck3, ck1, ck2} : Finset (Fin m)).card = 3 := by
          rw [card_insert_of_notMem hck3_not12, card_pair hck12_ne]
        have := hc3 ▸ card_le_card hsub3
        have := hforb_N2 s1 (ht_sub_N2 hs1_t); omega
      have hs1_notck3 : ck3 ∉ Sch s1 := fun hm => (mem_sdiff.mp hck3K).2 ((ht_in_U s1 hs1_t).2 hm)
      obtain ⟨v, hvA⟩ := card_pos.mp (by rw [(hK_props ck3 hck3K).1]; omega : 0 < (A ck3).card)
      have hvprops := hK_v_props ck3 hck3K v hvA
      obtain ⟨ck', hck'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp hvA).2]; omega : 0 < ((Sch v).erase ck3).card)
      have hck'_ne : ck' ≠ ck3 := (mem_erase.mp hck').1
      have hck'_K : ck' ∈ K := hvprops.2.2.2 (mem_of_mem_erase hck')
      have hck'_notU : ck' ∉ U := (mem_sdiff.mp hck'_K).2
      let tight2' := insert v (tight2.erase s1)
      let Sch' := transferTight2Sch Sch s1 v ck3
      let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
      obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
        transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
          s1 v hs1_t hvprops.1 hvprops.2.1 ck3 (mem_filter.mp hvA).2 hs1_notck3 hck3_notf
      -- Every c in U has (A' c).card = (A c).card <= 2, so U is STILL peelable under (tight2', A')!
      have hpeel_U' : IsPeelClosed tight2' A' U := by
        have hstep : ∀ S : Finset (Fin m), S ⊆ U → IsPeelClosed tight2' A' S := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; exact peel_empty _ _
          | @insert a s ha ih =>
            intro hsub
            refine peel_snoc tight2' A' s (ih ((subset_insert a s).trans hsub)) a ha ?_
            have hle2 : (A' a).card ≤ 2 := by
              dsimp only [A']; rw [hload' a]; exact hU_le2 a (hsub (mem_insert_self a s))
            exact (card_le_card (sdiff_subset.trans sdiff_subset)).trans hle2
        exact hstep U Subset.rfl
      -- And ck' peels immediately because v in tight2' ∩ A' ck'!
      have hpeel_ck' : IsPeelClosed tight2' A' (insert ck' U) := by
        refine peel_snoc tight2' A' U hpeel_U' ck' hck'_notU ?_
        have hvA' : v ∈ A' ck' := by
          dsimp only [A']; rw [hA'_eq ck', if_neg hck'_ne]; exact mem_filter.mpr ⟨mem_univ v, mem_of_mem_erase hck'⟩
        have hv_t' : v ∈ tight2' := mem_insert_self _ _
        have hsub : (A' ck' \ tight2') \ U.biUnion A' ⊆ (A' ck').erase v := fun z hz =>
          mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (heq ▸ hv_t'), (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
        have hc3 : (A' ck').card = 3 := by dsimp only [A']; rw [hload' ck']; exact (hK_props ck' hck'_K).1
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvA', hc3])
      exact hcontra_peel tight2' Sch' ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
        (insert ck' U) hpeel_ck' (by rw [card_insert_of_notMem hck'_notU]; omega)
    · -- K.card = 2 => sum L0 = 6 + 2 = 8 < 10 <= sum_need! Contradiction!
      have hK2 : K.card = 2 := by omega
      have hsum_all : ∑ c : Fin m, L0 c = 4 * N1.card + 2 * N2.card - min 2 P.card := by
        have h1 : ∑ c : Fin m, L0 c = ∑ v : Fin 13, (Sch v).card := by
          calc ∑ c : Fin m, L0 c = ∑ c : Fin m, (A c).card := sum_congr rfl fun c _ => (hload c).symm
            _ = ∑ v : Fin 13, (Sch v).card := sum_load_eq_sum_need Sch (fun v => (Sch v).card) (fun _ => rfl)
        rw [h1]
        have hP_sum : ∑ v : Fin 13, (Sch v).card = ∑ v ∈ P, (Sch v).card := by
          symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
          rw [hSch_c v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
            if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
        rw [hP_sum]
        have hadd : ∑ v ∈ P, (Sch v).card + tight2.card = 4 * N1.card + 2 * N2.card := by
          have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
            exact ⟨fun h => ⟨ht_sub h, h⟩, fun h => h.2⟩
          rw [ht_sum, ← sum_add_distrib, hP_un, sum_union hP_disj]
          have hN1s : ∑ v ∈ N1, ((Sch v).card + if v ∈ tight2 then 1 else 0) = 4 * N1.card := by
            calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by rw [hSch_c v, if_pos hv]; split_ifs <;> omega
              _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
          have hN2s : ∑ v ∈ N2, ((Sch v).card + if v ∈ tight2 then 1 else 0) = 2 * N2.card := by
            calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
                  rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv]; split_ifs <;> omega
              _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        omega
      have hsum_8 : ∑ c : Fin m, L0 c = 8 := by
        have hsp : ∑ c : Fin m, L0 c = ∑ c ∈ K, L0 c + ∑ c ∈ U, L0 c := (sum_sdiff (subset_univ U)).symm
        have hK6 : ∑ c ∈ K, L0 c = 6 := by
          calc ∑ c ∈ K, L0 c = ∑ _c ∈ K, 3 := sum_congr rfl fun c hc => (hload c).symm.trans (hK_props c hc).1
            _ = 6 := by rw [sum_const, smul_eq_mul, hK2]
        omega
      have h10 := hsum_ge10 hP_ge3
      omega

/-- Helper: if every `c ∈ S` already has `(A c \ tight2).card ≤ 2`, then `S` is peelable! -/
private lemma peel_of_all_le2 {m : ℕ} (tight2 : Finset (Fin 13)) (A : Fin m → Finset (Fin 13))
    (S : Finset (Fin m)) (hle2 : ∀ c ∈ S, (A c \ tight2).card ≤ 2) :
    IsPeelClosed tight2 A S := by
  induction S using Finset.induction_on with
  | empty => exact peel_empty _ _
  | @insert a s ha ih =>
    refine peel_snoc tight2 A s (ih fun c hc => hle2 c (mem_insert_of_mem hc)) a ha ?_
    exact (card_le_card sdiff_subset).trans (hle2 a (mem_insert_self a s))

/-- Helper: from `Stage2Valid`, `∑ c, L0 c = 4 * N1.card + 2 * N2.card - min 2 P.card`. -/
private lemma stage2_sum_L0 {m : ℕ} (P N1 N2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (forbid : Fin 13 → Finset (Fin m)) (L0 : Fin m → ℕ)
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m))
    (hval : Stage2Valid P N1 N2 forbid L0 tight2 Sch) :
    ∑ c : Fin m, L0 c = 4 * N1.card + 2 * N2.card - min 2 P.card := by
  rcases hval with ⟨ht_sub, ht_card, hSch_c, _, hload⟩
  have h1 : ∑ c : Fin m, L0 c = ∑ v : Fin 13, (Sch v).card := by
    calc ∑ c : Fin m, L0 c = ∑ c : Fin m, (Finset.univ.filter fun x => c ∈ Sch x).card :=
            sum_congr rfl fun c _ => (hload c).symm
      _ = ∑ v : Fin 13, (Sch v).card := sum_load_eq_sum_need Sch (fun v => (Sch v).card) (fun _ => rfl)
  rw [h1]
  have hP_sum : ∑ v : Fin 13, (Sch v).card = ∑ v ∈ P, (Sch v).card := by
    symm; refine sum_subset (subset_univ P) fun v _ hvP => ?_
    rw [hSch_c v, if_neg (fun h => hvP (hP_un ▸ mem_union_left _ h)),
      if_neg (fun h => hvP (hP_un ▸ mem_union_right _ h))]
  rw [hP_sum]
  have hadd : ∑ v ∈ P, (Sch v).card + tight2.card = 4 * N1.card + 2 * N2.card := by
    have ht_sum : tight2.card = ∑ v ∈ P, if v ∈ tight2 then 1 else 0 := by
      rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => ⟨ht_sub h, h⟩, fun h => h.2⟩
    rw [ht_sum, ← sum_add_distrib, hP_un, sum_union hP_disj]
    have hN1s : ∑ v ∈ N1, ((Sch v).card + if v ∈ tight2 then 1 else 0) = 4 * N1.card := by
      calc _ = ∑ _v ∈ N1, 4 := sum_congr rfl fun v hv => by rw [hSch_c v, if_pos hv]; split_ifs <;> omega
        _ = 4 * N1.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hN2s : ∑ v ∈ N2, ((Sch v).card + if v ∈ tight2 then 1 else 0) = 2 * N2.card := by
      calc _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
            rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv]; split_ifs <;> omega
        _ = 2 * N2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  omega

/-- At the Stage 2 minimizer, if `C4.card ∈ {1, 2}` and `stage2Load4Bad = 0`, then:
(1) `stage2MaxPeel = C_rest.card` (ALL colors of load <= 3 peel completely!), and
(2) `stage2BadC4Pair = 0` (when `C4.card = 2`, at most 2 vertices in `P \ tight2` have `Sch v = C4`). -/
lemma stage2_C4_one_or_two {m : ℕ} (_hm56 : m = 5 ∨ m = 6)
    (P N1 N2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (forbid : Fin 13 → Finset (Fin m)) (L0 : Fin m → ℕ)
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2)
    (hL0_le4 : ∀ c : Fin m, L0 c ≤ 4)
    (hprof :
      (m = 6 ∧ (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 1 ∧
        3 ≤ N1.card ∧ 2 * N1.card + N2.card = 10 ∧
        ∃ c_lo : Fin m, L0 c_lo = 2 ∧ ∀ c : Fin m, L0 c ≠ 4 → c ≠ c_lo → L0 c = 3) ∨
      (m = 5 ∧ (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 1 ∧
        ((N1.card = 2 ∧ N2.card = 4) ∨ (N1.card = 3 ∧ N2.card = 3))) ∨
      (m = 5 ∧ (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 2 ∧
        N1.card = 3 ∧ N2.card = 3))
    (tight2 : Finset (Fin 13)) (Sch : Fin 13 → Finset (Fin m))
    (hval : Stage2Valid P N1 N2 forbid L0 tight2 Sch)
    (hmin : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
      stage2Energy P N1 L0 tight2 Sch ≤ stage2Energy P N1 L0 tight2' Sch')
    (hload4_0 : stage2Load4Bad N1 L0 Sch = 0) :
    stage2MaxPeel L0 tight2 Sch = (Finset.univ.filter fun c : Fin m => L0 c ≤ 3).card ∧
    stage2BadC4Pair P L0 tight2 Sch = 0 := by
  have hsum_L0 := stage2_sum_L0 P N1 N2 hP_disj hP_un forbid L0 tight2 Sch hval
  rcases hval with ⟨ht_sub, ht_card, hSch_c, hSch_d, hload⟩
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  let C4 := Finset.univ.filter fun c : Fin m => L0 c = 4
  let C_rest := Finset.univ.filter fun c : Fin m => L0 c ≤ 3
  let A : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch x
  have hA_card : ∀ c : Fin m, (A c).card = L0 c := hload
  change (m = 6 ∧ C4.card = 1 ∧ 3 ≤ N1.card ∧ 2 * N1.card + N2.card = 10 ∧
      ∃ c_lo : Fin m, L0 c_lo = 2 ∧ ∀ c : Fin m, L0 c ≠ 4 → c ≠ c_lo → L0 c = 3) ∨
    (m = 5 ∧ C4.card = 1 ∧ ((N1.card = 2 ∧ N2.card = 4) ∨ (N1.card = 3 ∧ N2.card = 3))) ∨
    (m = 5 ∧ C4.card = 2 ∧ N1.card = 3 ∧ N2.card = 3) at hprof
  have hC4_C_rest_disj : Disjoint C4 C_rest := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hC4_C_rest_un : C4 ∪ C_rest = Finset.univ := by
    ext c; simp only [C4, C_rest, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hL0_le4 c; omega
  have hC4_card_12 : C4.card = 1 ∨ C4.card = 2 := by
    rcases hprof with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h2, _⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
  have hP_bounds : 5 ≤ P.card ∧ P.card ≤ 7 ∧ 2 ≤ N1.card := by
    rcases hprof with ⟨_, _, hN1, h21, _⟩ | ⟨_, _, h24 | h33⟩ | ⟨_, _, hN1, hN2⟩ <;> omega
  have ht_eq2 : tight2.card = 2 := by rw [ht_card, min_eq_left (by omega)]
  obtain ⟨s1, s2, hs12_ne, ht_eq⟩ := card_eq_two.mp ht_eq2
  have hs1_t : s1 ∈ tight2 := ht_eq ▸ mem_insert_self s1 {s2}
  have hs2_t : s2 ∈ tight2 := ht_eq ▸ mem_insert_of_mem (mem_singleton_self s2)
  have hC4_meets_N1 : ∀ c ∈ C4, (A c ∩ N1).Nonempty := by
    intro c hc
    by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
    have hdisj : Disjoint (A c) N1 := disjoint_iff_inter_eq_empty.mpr hem
    have hc4 : L0 c = 4 := (mem_filter.mp hc).2
    have hpos : 0 < stage2Load4Bad N1 L0 Sch :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hc4, hdisj⟩⟩
    omega
  have hC4_card_add : C4.card + C_rest.card = m := by
    have := card_union_of_disjoint hC4_C_rest_disj
    rw [hC4_C_rest_un, card_univ, Fintype.card_fin] at this; omega
  have hSch_sub_P : ∀ c : Fin m, A c ⊆ P := fun c v hv => by
    have hpos : 0 < (Sch v).card := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
    by_contra hnotP
    rw [hSch_c v, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
      if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos; omega
  -- Helper: any Stage2Valid with load4_bad = 0 and a peelable U' ⊆ C_rest with |U'| > maxPeel contradicts hmin!
  obtain ⟨U, hU_sub, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
  change U ⊆ C_rest at hU_sub
  have hmax_le : stage2MaxPeel L0 tight2 Sch ≤ C_rest.card := hU_card ▸ card_le_card hU_sub
  have hcontra_peel : ∀ tight2' Sch', Stage2Valid P N1 N2 forbid L0 tight2' Sch' →
      stage2Load4Bad N1 L0 Sch' = 0 →
      ∀ U' : Finset (Fin m), U' ⊆ C_rest →
        IsPeelClosed tight2' (fun c => Finset.univ.filter fun x => c ∈ Sch' x) U' →
        U.card < U'.card → False := by
    intro tight2' Sch' hval' hbad4' U' hU'_sub hU'_peel hlt
    have hmax' : U'.card ≤ stage2MaxPeel L0 tight2' Sch' :=
      le_stage2MaxPeel L0 tight2' Sch' U' hU'_sub hU'_peel
    have hle' : stage2MaxPeel L0 tight2' Sch' ≤ C_rest.card := stage2MaxPeel_le L0 tight2' Sch'
    have hE := hmin tight2' Sch' hval'
    dsimp only [stage2Energy] at hE
    have hbp' : stage2BadC4Pair P L0 tight2' Sch' ≤ 1 := by dsimp only [stage2BadC4Pair]; split_ifs <;> omega
    rw [hload4_0, hbad4'] at hE
    change 100 * 0 + 10 * (C_rest.card - stage2MaxPeel L0 tight2 Sch) + stage2BadC4Pair P L0 tight2 Sch ≤
      100 * 0 + 10 * (C_rest.card - stage2MaxPeel L0 tight2' Sch') + stage2BadC4Pair P L0 tight2' Sch' at hE
    omega
  -- Helper: load4_bad = 0 is automatically preserved when A' agrees with A on C4!
  have hbad4_of_eq : ∀ Sch' : Fin 13 → Finset (Fin m),
      (∀ c ∈ C4, (Finset.univ.filter fun x => c ∈ Sch' x) = A c) →
      stage2Load4Bad N1 L0 Sch' = 0 := by
    intro Sch' heq
    rw [stage2Load4Bad, card_eq_zero]; ext c
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro hc4 hdisj
    have hcC4 : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4⟩
    rw [heq c hcC4] at hdisj
    obtain ⟨u, hu⟩ := hC4_meets_N1 c hcC4
    exact disjoint_left.mp hdisj (mem_inter.mp hu).1 (mem_inter.mp hu).2
  -- PART 1: Prove stage2MaxPeel = C_rest.card (i.e. K := C_rest \ U = ∅)!
  have hpeel_full : stage2MaxPeel L0 tight2 Sch = C_rest.card := by
    by_contra hne_full
    have hU_lt : U.card < C_rest.card := by omega
    let K := C_rest \ U
    have hK_card : K.card = C_rest.card - U.card := by
      have h1 := card_sdiff_add_card_eq_card hU_sub
      change K.card + U.card = C_rest.card at h1; omega
    have hK_ge1 : 1 ≤ K.card := by omega
    have hK_disj_U : Disjoint K U := sdiff_disjoint
    have hK_sub_Crest : K ⊆ C_rest := sdiff_subset
    have hK_disj_C4 : Disjoint K C4 := hC4_C_rest_disj.symm.mono_left hK_sub_Crest
    -- Every c ∈ K has (A c).card = 3, Disjoint (A c) tight2, and Disjoint (A c) (U.biUnion A)!
    have hK_props : ∀ c ∈ K, (A c).card = 3 ∧ Disjoint (A c) tight2 ∧ Disjoint (A c) (U.biUnion A) := by
      intro c hcK
      have hcCrest : c ∈ C_rest := (mem_sdiff.mp hcK).1
      have hcnotU : c ∉ U := (mem_sdiff.mp hcK).2
      have hcle3 : (A c).card ≤ 3 := (hload c).symm ▸ (mem_filter.mp hcCrest).2
      have hgt2 : ¬ ((A c \ tight2) \ U.biUnion A).card ≤ 2 := fun hle2 =>
        hcontra_peel tight2 Sch ⟨ht_sub, ht_card, hSch_c, hSch_d, hload⟩ hload4_0
          (insert c U) (insert_subset hcCrest hU_sub)
          (peel_snoc tight2 A U hU_peel c hcnotU hle2)
          (by rw [card_insert_of_notMem hcnotU]; omega)
      have hsub1 : (A c \ tight2) \ U.biUnion A ⊆ A c := sdiff_subset.trans sdiff_subset
      have hc3 : (A c).card = 3 := by have := card_le_card hsub1; omega
      have heq_sub : (A c \ tight2) \ U.biUnion A = A c :=
        eq_of_subset_of_card_le hsub1 (by omega)
      refine ⟨hc3, disjoint_left.mpr fun v hv hvt => ?_, disjoint_left.mpr fun v hv hvu => ?_⟩
      · exact (mem_sdiff.mp (mem_sdiff.mp (heq_sub.symm ▸ hv)).1).2 hvt
      · exact (mem_sdiff.mp (heq_sub.symm ▸ hv)).2 hvu
    -- For every c ∈ K, v ∈ A c: v ∈ P \ tight2 and Sch v ⊆ K ∪ C4!
    have hK_v_props : ∀ c ∈ K, ∀ v ∈ A c, v ∈ P ∧ v ∉ tight2 ∧ Sch v ⊆ K ∪ C4 := by
      intro c hcK v hvA
      have hp := hK_props c hcK
      refine ⟨hSch_sub_P c hvA, disjoint_left.mp hp.2.1 hvA, fun c' hc' => ?_⟩
      by_cases hc4 : L0 c' = 4
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c', hc4⟩)
      · have hc'Crest : c' ∈ C_rest := mem_filter.mpr ⟨mem_univ c', by have := hL0_le4 c'; omega⟩
        have hc'notU : c' ∉ U := fun hm =>
          disjoint_left.mp hp.2.2 hvA (mem_biUnion.mpr ⟨c', hm, mem_filter.mpr ⟨mem_univ v, hc'⟩⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨hc'Crest, hc'notU⟩)
    -- Step 1: Rule out U = ∅!
    have hU_ne : U.Nonempty := by
      by_contra hUem; rw [not_nonempty_iff_eq_empty] at hUem
      have hK_eq : K = C_rest := by simp [K, hUem]
      -- Every c ∈ C_rest has L0 c = 3 (since C_rest = K)!
      have hCrest_all3 : ∀ c ∈ C_rest, L0 c = 3 := fun c hc =>
        (hload c).symm.trans (hK_props c (hK_eq ▸ hc)).1
      -- Check sum_L0 = 4 * C4.card + 3 * C_rest.card!
      have hsum_eq : ∑ c : Fin m, L0 c = 4 * C4.card + 3 * C_rest.card := by
        have hsp : ∑ c : Fin m, L0 c = ∑ c ∈ C4, L0 c + ∑ c ∈ C_rest, L0 c := by
          rw [← sum_union hC4_C_rest_disj, hC4_C_rest_un]
        have h1 : ∑ c ∈ C4, L0 c = 4 * C4.card := by
          calc _ = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
            _ = 4 * C4.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ c ∈ C_rest, L0 c = 3 * C_rest.card := by
          calc _ = ∑ _c ∈ C_rest, 3 := sum_congr rfl fun c hc => hCrest_all3 c hc
            _ = 3 * C_rest.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hK_eq_card : K.card = C_rest.card := by rw [hK_eq]
      -- Only Profile 3 (m = 5, C4 = 1, N1 = 3, N2 = 3, sum = 16, K = C_rest, |K| = 4) survives!
      have hm5_p3 : m = 5 ∧ C4.card = 1 ∧ N1.card = 3 ∧ N2.card = 3 ∧ K.card = 4 := by
        rcases hprof with ⟨hm6, hC4_1, hN1, h21, c_lo, hlo2, _⟩ | ⟨hm5, hC4_1, ⟨hN1, hN2⟩ | ⟨hN1, hN2⟩⟩ | ⟨hm5, hC4_2, hN1, hN2⟩
        · have := hCrest_all3 c_lo (mem_filter.mpr ⟨mem_univ c_lo, by omega⟩); omega
        · omega
        · exact ⟨hm5, hC4_1, hN1, hN2, by omega⟩
        · omega
      -- Since K.card = 4 > 2 >= |forbid s1|, pick ck ∈ K with ck ∉ forbid s1!
      have hex_ck : (K \ forbid s1).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_union_le (K \ forbid s1) (forbid s1)
        rw [sdiff_union_self_eq_union] at h1
        have h2 : K.card ≤ (K ∪ forbid s1).card := card_le_card subset_union_left
        have hf2 : (forbid s1).card ≤ 2 := by
          rcases mem_union.mp (hP_un ▸ ht_sub hs1_t) with h1 | h2
          · exact (hforb_N1 s1 h1).trans (by omega)
          · exact hforb_N2 s1 h2
        omega
      obtain ⟨ck, hck⟩ := hex_ck
      have hckK : ck ∈ K := (mem_sdiff.mp hck).1
      have hck_notf : ck ∉ forbid s1 := (mem_sdiff.mp hck).2
      have hs1_notck : ck ∉ Sch s1 := fun hm =>
        disjoint_left.mp (hK_props ck hckK).2.1 (mem_filter.mpr ⟨mem_univ s1, hm⟩) hs1_t
      -- Since |(P \ tight2)| = 4 and |A ck| = 3, pick any v ∈ A ck ∩ N1 (or even simpler: |P \ tight2| = 4,
      -- and K.erase ck has size 3, pick any ck' ∈ K.erase ck -> |A ck ∩ A ck'| >= 3 + 3 - 4 = 2 >= 1)!
      obtain ⟨ck', hck'⟩ := card_pos.mp (by rw [card_erase_of_mem hckK]; omega : 0 < (K.erase ck).card)
      have hck'_K : ck' ∈ K := mem_of_mem_erase hck'
      have hck'_ne : ck' ≠ ck := (mem_erase.mp hck').1
      have hsub_u : A ck ∪ A ck' ⊆ P \ tight2 := union_subset
        (fun x hx => mem_sdiff.mpr ⟨(hK_v_props ck hckK x hx).1, (hK_v_props ck hckK x hx).2.1⟩)
        (fun x hx => mem_sdiff.mpr ⟨(hK_v_props ck' hck'_K x hx).1, (hK_v_props ck' hck'_K x hx).2.1⟩)
      have hPt_card : (P \ tight2).card = 4 := by
        rw [card_sdiff_of_subset ht_sub]; omega
      have hinter_ne : (A ck ∩ A ck').Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_union_add_card_inter (A ck) (A ck')
        have h2 := card_le_card hsub_u
        have hc1 := (hK_props ck hckK).1; have hc2 := (hK_props ck' hck'_K).1
        omega
      obtain ⟨v, hv⟩ := hinter_ne
      have hv_ck : v ∈ A ck := (mem_inter.mp hv).1
      have hv_ck' : v ∈ A ck' := (mem_inter.mp hv).2
      have hvp := hK_v_props ck hckK v hv_ck
      let tight2' := insert v (tight2.erase s1)
      let Sch' := transferTight2Sch Sch s1 v ck
      obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
        transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
          s1 v hs1_t hvp.1 hvp.2.1 ck (mem_filter.mp hv_ck).2 hs1_notck hck_notf
      have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
        rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4)]
      have hpeel1 : IsPeelClosed tight2' (fun c => Finset.univ.filter fun x => c ∈ Sch' x) {ck'} := by
        refine peel_of_all_le2 tight2' _ {ck'} fun c hc => ?_
        rw [mem_singleton.mp hc]
        have hA'ck' : (Finset.univ.filter fun x => ck' ∈ Sch' x) = A ck' := by rw [hA'_eq ck', if_neg hck'_ne]
        rw [hA'ck']
        have hsub_er : A ck' \ tight2' ⊆ (A ck').erase v := fun x hx =>
          mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hx).2 (heq ▸ mem_insert_self _ _), (mem_sdiff.mp hx).1⟩
        exact (card_le_card hsub_er).trans (by rw [card_erase_of_mem hv_ck', (hK_props ck' hck'_K).1])
      exact hcontra_peel tight2' Sch'
        ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
        hbad4' {ck'} (singleton_subset_iff.mpr (hK_sub_Crest hck'_K)) hpeel1 (by rw [hUem, card_empty, card_singleton]; omega)
    -- Step 2: Case split on K.card >= 2 vs K.card = 1!
    by_cases hK2 : 2 ≤ K.card
    · -- Any two distinct c1, c2 ∈ K intersect! (Since A c1, A c2 ⊆ P \ tight2 and |(P \ tight2)| <= 5 < 6!)
      have hPt_le5 : (P \ tight2).card ≤ 5 := by rw [card_sdiff_of_subset ht_sub]; omega
      have hK_clique : ∀ c1 ∈ K, ∀ c2 ∈ K, c1 ≠ c2 → (A c1 ∩ A c2).Nonempty := by
        intro c1 hc1 c2 hc2 _
        have hsub : A c1 ∪ A c2 ⊆ P \ tight2 := union_subset
          (fun x hx => mem_sdiff.mpr ⟨(hK_v_props c1 hc1 x hx).1, (hK_v_props c1 hc1 x hx).2.1⟩)
          (fun x hx => mem_sdiff.mpr ⟨(hK_v_props c2 hc2 x hx).1, (hK_v_props c2 hc2 x hx).2.1⟩)
        refine card_pos.mp ?_
        have h1 := card_union_add_card_inter (A c1) (A c2)
        have h2 := card_le_card hsub
        have ha1 := (hK_props c1 hc1).1; have ha2 := (hK_props c2 hc2).1
        omega
      -- Key claim: EVERY ck ∈ K and EVERY s ∈ tight2 must have ck ∈ forbid s!
      have hK_forb_tight : ∀ ck ∈ K, ∀ s ∈ tight2, ck ∈ forbid s := by
        intro ck hckK s hs
        by_contra hnotf
        have hs_notck : ck ∉ Sch s := fun hm =>
          disjoint_left.mp (hK_props ck hckK).2.1 (mem_filter.mpr ⟨mem_univ s, hm⟩) hs
        obtain ⟨ck', hck'⟩ := card_pos.mp (by rw [card_erase_of_mem hckK]; omega : 0 < (K.erase ck).card)
        have hck'_K : ck' ∈ K := mem_of_mem_erase hck'
        have hck'_ne : ck' ≠ ck := (mem_erase.mp hck').1
        by_cases hVU : (U.biUnion A \ tight2).Nonempty
        · -- |V_U \ tight2| >= 1 => |P \ (tight2 ∪ V_U)| <= 4 => |A ck ∩ A ck'| >= 2!
          obtain ⟨w0, hw0⟩ := hVU
          have hw0_P : w0 ∈ P := by
            obtain ⟨cu0, _, hw0A⟩ := mem_biUnion.mp (mem_sdiff.mp hw0).1
            exact hSch_sub_P cu0 hw0A
          have hw0_not_t : w0 ∉ tight2 := (mem_sdiff.mp hw0).2
          have hsub_u : A ck ∪ A ck' ⊆ (P \ tight2).erase w0 := union_subset
            (fun x hx => mem_erase.mpr ⟨fun heq => disjoint_left.mp (hK_props ck hckK).2.2 hx (heq ▸ (mem_sdiff.mp hw0).1),
              mem_sdiff.mpr ⟨(hK_v_props ck hckK x hx).1, (hK_v_props ck hckK x hx).2.1⟩⟩)
            (fun x hx => mem_erase.mpr ⟨fun heq => disjoint_left.mp (hK_props ck' hck'_K).2.2 hx (heq ▸ (mem_sdiff.mp hw0).1),
              mem_sdiff.mpr ⟨(hK_v_props ck' hck'_K x hx).1, (hK_v_props ck' hck'_K x hx).2.1⟩⟩)
          have hcard_er : ((P \ tight2).erase w0).card ≤ 4 := by
            rw [card_erase_of_mem (mem_sdiff.mpr ⟨hw0_P, hw0_not_t⟩)]; omega
          have hinter_ge2 : 2 ≤ (A ck ∩ A ck').card := by
            have h1 := card_union_add_card_inter (A ck) (A ck')
            have h2 := card_le_card hsub_u
            have ha1 := (hK_props ck hckK).1; have ha2 := (hK_props ck' hck'_K).1
            omega
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (A ck ∩ A ck').card)
          obtain ⟨v2, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hv]; omega : 0 < ((A ck ∩ A ck').erase v).card)
          have hv_ck : v ∈ A ck := (mem_inter.mp hv).1
          have hv_ck' : v ∈ A ck' := (mem_inter.mp hv).2
          have hv2_ne : v2 ≠ v := (mem_erase.mp hv2).1
          have hv2_ck : v2 ∈ A ck := (mem_inter.mp (mem_of_mem_erase hv2)).1
          have hv2_ck' : v2 ∈ A ck' := (mem_inter.mp (mem_of_mem_erase hv2)).2
          have hvp := hK_v_props ck hckK v hv_ck
          let tight2' := insert v (tight2.erase s)
          let Sch' := transferTight2Sch Sch s v ck
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
            transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
              s v hs hvp.1 hvp.2.1 ck (mem_filter.mp hv_ck).2 hs_notck hnotf
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
            rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4)]
          have hA'_er : ∀ c ∈ K.erase ck, A' c = A c := fun c hc => by
            dsimp only [A']; rw [hA'_eq c, if_neg (mem_erase.mp hc).1]
          have hpeel_er : IsPeelClosed tight2' A' (∅ ∪ K.erase ck) := by
            refine peel_append_connected tight2' A' ∅ (K.erase ck) (peel_empty _ _) (disjoint_empty_left _) ?_ ?_ ?_
            · intro c hc; rw [hA'_er c hc]; exact le_of_eq (hK_props c (mem_of_mem_erase hc)).1
            · exact ⟨ck', hck', ⟨v, mem_inter.mpr ⟨hA'_er ck' hck' ▸ hv_ck', mem_union_left _ (mem_insert_self _ _)⟩⟩⟩
            · intro S hS hSne hSss
              obtain ⟨a, ha⟩ := hSne
              obtain ⟨b, hb_er, hb_notS⟩ := exists_of_ssubset hSss
              refine ⟨a, ha, b, mem_sdiff.mpr ⟨hb_er, hb_notS⟩, ?_⟩
              dsimp only; rw [hA'_er a (hS ha), hA'_er b hb_er]
              exact hK_clique a (mem_of_mem_erase (hS ha)) b (mem_of_mem_erase hb_er) (fun h => hb_notS (h ▸ ha))
          rw [empty_union] at hpeel_er
          have hpeel_K : IsPeelClosed tight2' A' K := by
            rw [← insert_erase hckK]
            refine peel_snoc tight2' A' (K.erase ck) hpeel_er ck (notMem_erase ck K) ?_
            have hv2A' : v2 ∈ A' ck := by
              dsimp only [A']; rw [hA'_eq ck, if_pos rfl]
              exact mem_insert_of_mem (mem_erase.mpr ⟨hv2_ne, hv2_ck⟩)
            have hnot : v2 ∉ (A' ck \ tight2') \ (K.erase ck).biUnion A' := fun hm =>
              (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨ck', hck', hA'_er ck' hck' ▸ hv2_ck'⟩)
            have hsub2 : (A' ck \ tight2') \ (K.erase ck).biUnion A' ⊆ (A' ck).erase v2 := fun z hz =>
              mem_erase.mpr ⟨fun heq => hnot (heq ▸ hz), (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            have hc3' : (A' ck).card = 3 := by dsimp only [A']; rw [hload' ck]; exact (hK_props ck hckK).1
            exact (card_le_card hsub2).trans (by rw [card_erase_of_mem hv2A', hc3'])
          have hpeel_KU : IsPeelClosed tight2' A' (K ∪ U) := by
            refine peel_concat_of_cover tight2 tight2' A A' K U hpeel_K hU_peel hK_disj_U ?_ ?_
            · intro c hcU; dsimp only [A']
              rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_right.mp hK_disj_U hcU (h ▸ hckK))]
            · intro x hx
              by_cases hxs : x = s
              · subst hxs
                exact mem_union_right _ (mem_biUnion.mpr ⟨ck, hckK, by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _⟩)
              · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨hxs, hx⟩))
          exact hcontra_peel tight2' Sch'
            ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
            hbad4' (K ∪ U) (union_subset hK_sub_Crest hU_sub) hpeel_KU
            (by rw [card_union_of_disjoint hK_disj_U]; omega)
        · -- V_U ⊆ tight2 => every c ∈ U has (A c).card <= 2! Transfer peels insert ck' U!
          rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hVU
          obtain ⟨v, hv⟩ := hK_clique ck hckK ck' hck'_K hck'_ne.symm
          have hv_ck : v ∈ A ck := (mem_inter.mp hv).1
          have hv_ck' : v ∈ A ck' := (mem_inter.mp hv).2
          have hvp := hK_v_props ck hckK v hv_ck
          let tight2' := insert v (tight2.erase s)
          let Sch' := transferTight2Sch Sch s v ck
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
            transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
              s v hs hvp.1 hvp.2.1 ck (mem_filter.mp hv_ck).2 hs_notck hnotf
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
            rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4)]
          have hpeel_U' : IsPeelClosed tight2' A' U := peel_of_all_le2 tight2' A' U fun c hcU => by
            have hle2 : (A c).card ≤ 2 :=
              (card_le_card ((subset_biUnion_of_mem A hcU).trans hVU)).trans (le_of_eq ht_eq2)
            exact (card_le_card sdiff_subset).trans (by dsimp only [A']; rw [hload' c]; exact hle2)
          have hck'_notU : ck' ∉ U := disjoint_left.mp hK_disj_U hck'_K
          have hpeel_ins : IsPeelClosed tight2' A' (insert ck' U) := by
            refine peel_snoc tight2' A' U hpeel_U' ck' hck'_notU ?_
            have hA'ck' : A' ck' = A ck' := by dsimp only [A']; rw [hA'_eq ck', if_neg hck'_ne]
            rw [hA'ck']
            have hsub2 : (A ck' \ tight2') \ U.biUnion A' ⊆ (A ck').erase v := fun z hz =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (heq ▸ mem_insert_self _ _),
                (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            exact (card_le_card hsub2).trans (by rw [card_erase_of_mem hv_ck', (hK_props ck' hck'_K).1])
          exact hcontra_peel tight2' Sch'
            ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
            hbad4' (insert ck' U) (insert_subset (hK_sub_Crest hck'_K) hU_sub) hpeel_ins
            (by rw [card_insert_of_notMem hck'_notU]; omega)
      -- Now EVERY ck ∈ K and s ∈ tight2 has ck ∈ forbid s!
      -- Since |K| >= 2 and |forbid s| <= 2 (<= 1 on N1), this forces |K| = 2, tight2 ⊆ N2, forbid s = K!
      have ht_sub_N2 : tight2 ⊆ N2 := fun s hs => by
        rcases mem_union.mp (hP_un ▸ ht_sub hs) with hs1 | hs2
        · have hsub : K ⊆ forbid s := fun ck hck => hK_forb_tight ck hck s hs
          have := card_le_card hsub; have := hforb_N1 s hs1; omega
        · exact hs2
      have hK_eq2 : K.card = 2 := by
        have hsub : K ⊆ forbid s1 := fun ck hck => hK_forb_tight ck hck s1 hs1_t
        have := card_le_card hsub; have := hforb_N2 s1 (ht_sub_N2 hs1_t); omega
      have hforb_eq_K : ∀ s ∈ tight2, forbid s = K := fun s hs =>
        (eq_of_subset_of_card_le (fun ck hck => hK_forb_tight ck hck s hs)
          ((hforb_N2 s (ht_sub_N2 hs)).trans (le_of_eq hK_eq2.symm))).symm
      -- Every u ∈ N1 is NOT in tight2, so (Sch u).card = 4!
      have hN1_card4 : ∀ u ∈ N1, (Sch u).card = 4 := fun u hu => by
        have hunot : u ∉ tight2 := fun hm => disjoint_left.mp hP_disj hu (ht_sub_N2 hm)
        rw [hSch_c u, if_pos hu, if_neg hunot]
      rcases hC4_card_12 with hC4_1 | hC4_2
      · -- |C4| = 1 => |K ∪ C4| = 3 < 4 => no u ∈ N1 can be in A ck => A ck ⊆ N2 \ tight2!
        -- Contradicts |N2 \ tight2| <= 2 < 3 = |A ck|!
        obtain ⟨ck, hckK⟩ := card_pos.mp (by omega : 0 < K.card)
        have hAck_sub : A ck ⊆ N2 \ tight2 := fun v hv => by
          have hvp := hK_v_props ck hckK v hv
          rcases mem_union.mp (hP_un ▸ hvp.1) with hv1 | hv2
          · exfalso
            have h4 := hN1_card4 v hv1
            have hle3 : (Sch v).card ≤ (K ∪ C4).card := card_le_card hvp.2.2
            rw [card_union_of_disjoint hK_disj_C4] at hle3; omega
          · exact mem_sdiff.mpr ⟨hv2, hvp.2.1⟩
        have hN2t_le2 : (N2 \ tight2).card ≤ 2 := by
          rw [card_sdiff_of_subset ht_sub_N2]
          rcases hprof with ⟨_, _, hN1, h21, _⟩ | ⟨_, _, ⟨_, hN2⟩ | ⟨_, hN2⟩⟩ | ⟨_, h2, _⟩ <;> omega
        have := card_le_card hAck_sub; have := (hK_props ck hckK).1; omega
      · -- |C4| = 2 => m = 5, N1 = 3, N2 = 3, K = {ck1, ck2}, U = {c_lo} (L0 c_lo = 2)!
        have hm5_p4 : m = 5 ∧ N1.card = 3 ∧ N2.card = 3 ∧ U.card = 1 := by
          rcases hprof with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨hm5, _, hN1, hN2⟩
          · omega
          · omega
          · exact ⟨hm5, hN1, hN2, by omega⟩
        obtain ⟨c_lo, hU_eq⟩ := card_eq_one.mp hm5_p4.2.2.2
        have hclo_U : c_lo ∈ U := hU_eq ▸ mem_singleton_self c_lo
        have hclo_notK : c_lo ∉ K := disjoint_right.mp hK_disj_U hclo_U
        have hclo_notC4 : c_lo ∉ C4 := disjoint_right.mp hC4_C_rest_disj (hU_sub hclo_U)
        obtain ⟨ck1, ck2, hck12_ne, hK_eq⟩ := card_eq_two.mp hK_eq2
        have hck1K : ck1 ∈ K := hK_eq ▸ mem_insert_self ck1 {ck2}
        have hck2K : ck2 ∈ K := hK_eq ▸ mem_insert_of_mem (mem_singleton_self ck2)
        have hclo_L2 : L0 c_lo = 2 := by
          have hsp : ∑ c : Fin m, L0 c = ∑ c ∈ C4, L0 c + ∑ c ∈ K, L0 c + L0 c_lo := by
            have h1 : ∑ c : Fin m, L0 c = ∑ c ∈ C4, L0 c + ∑ c ∈ C_rest, L0 c := by
              rw [← sum_union hC4_C_rest_disj, hC4_C_rest_un]
            have h2 : ∑ c ∈ C_rest, L0 c = ∑ c ∈ K, L0 c + ∑ c ∈ U, L0 c := by
              rw [← sum_union hK_disj_U, sdiff_union_of_subset hU_sub]
            rw [hU_eq, sum_singleton] at h2; omega
          have hC4s : ∑ c ∈ C4, L0 c = 8 := by
            calc _ = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
              _ = 8 := by rw [sum_const, smul_eq_mul, hC4_2]
          have hKs : ∑ c ∈ K, L0 c = 6 := by
            calc _ = ∑ _c ∈ K, 3 := sum_congr rfl fun c hc => (hload c).symm.trans (hK_props c hc).1
              _ = 6 := by rw [sum_const, smul_eq_mul, hK_eq2]
          omega
        -- Every u ∈ N1 has Sch u = K ∪ C4 (since if c_lo ∈ Sch u then Sch u ⊆ U ∪ C4 has card <= 3 < 4)!
        have hN1_Sch : ∀ u ∈ N1, Sch u = K ∪ C4 := by
          intro u hu
          have hnot_clo : c_lo ∉ Sch u := by
            intro hm
            have hsub : Sch u ⊆ U ∪ C4 := fun c hc => by
              by_cases hc4 : c ∈ C4
              · exact mem_union_right _ hc4
              · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                  have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                  have := hL0_le4 c; omega⟩
                by_cases hcU : c ∈ U
                · exact mem_union_left _ hcU
                · exfalso
                  have hcK : c ∈ K := mem_sdiff.mpr ⟨hcCrest, hcU⟩
                  exact disjoint_left.mp (hK_props c hcK).2.2 (mem_filter.mpr ⟨mem_univ u, hc⟩)
                    (mem_biUnion.mpr ⟨c_lo, hclo_U, mem_filter.mpr ⟨mem_univ u, hm⟩⟩)
            have hle3 : (Sch u).card ≤ (U ∪ C4).card := card_le_card hsub
            have hdisj : Disjoint U C4 := hC4_C_rest_disj.symm.mono_left hU_sub
            rw [card_union_of_disjoint hdisj] at hle3
            have := hN1_card4 u hu; omega
          have hsub : Sch u ⊆ K ∪ C4 := fun c hc => by
            by_cases hc4 : c ∈ C4
            · exact mem_union_right _ hc4
            · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                have := hL0_le4 c; omega⟩
              have hcnotU : c ∉ U := fun hm => hnot_clo ((mem_singleton.mp (hU_eq ▸ hm)) ▸ hc)
              exact mem_union_left _ (mem_sdiff.mpr ⟨hcCrest, hcnotU⟩)
          have hcard4 : (K ∪ C4).card = 4 := by rw [card_union_of_disjoint hK_disj_C4]; omega
          exact eq_of_subset_of_card_le hsub (by rw [hcard4, hN1_card4 u hu])
        -- A c_lo ⊆ N2, |A c_lo| = 2, |N2 \ tight2| = 1 => ∃ s ∈ A c_lo ∩ tight2!
        have hAclo_sub_N2 : A c_lo ⊆ N2 := fun v hv => by
          rcases mem_union.mp (hP_un ▸ hSch_sub_P c_lo hv) with hv1 | hv2
          · exfalso
            have hmem : c_lo ∈ K ∪ C4 := hN1_Sch v hv1 ▸ (mem_filter.mp hv).2
            exact (mem_union.mp hmem).elim hclo_notK hclo_notC4
          · exact hv2
        have hN2_sdiff_eq1 : (N2 \ tight2).card = 1 := by rw [card_sdiff_of_subset ht_sub_N2]; omega
        have hex_s : (A c_lo ∩ tight2).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
          have hsub : A c_lo ⊆ N2 \ tight2 := fun v hv =>
            mem_sdiff.mpr ⟨hAclo_sub_N2 hv, fun ht => by
              have : v ∈ A c_lo ∩ tight2 := mem_inter.mpr ⟨hv, ht⟩
              rw [hem] at this; exact notMem_empty v this⟩
          have := card_le_card hsub; have := hA_card c_lo; omega
        obtain ⟨s, hs⟩ := hex_s
        have hs_clo : c_lo ∈ Sch s := (mem_filter.mp (mem_inter.mp hs).1).2
        have hs_t : s ∈ tight2 := (mem_inter.mp hs).2
        have hs_card1 : (Sch s).card = 1 := by
          have hs2 := ht_sub_N2 hs_t
          rw [hSch_c s, if_neg (disjoint_right.mp hP_disj hs2), if_pos hs2, if_pos hs_t]
        have hSch_s_eq : Sch s = {c_lo} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs_clo) (by rw [card_singleton, hs_card1])).symm
        -- Pick c4 ∈ C4 and u ∈ N1 with c_lo ∉ forbid u!
        obtain ⟨c4, hc4⟩ := card_pos.mp (by omega : 0 < C4.card)
        have hne_c4_clo : c4 ≠ c_lo := fun h => hclo_notC4 (h ▸ hc4)
        have hs_not_c4 : c4 ∉ Sch s := by rw [hSch_s_eq, mem_singleton]; exact hne_c4_clo
        have hs_notf_c4 : c4 ∉ forbid s := by
          rw [hforb_eq_K s hs_t]; exact disjoint_right.mp hK_disj_C4 hc4
        have hex_u : (N1 \ (N1.filter fun v => c_lo ∈ forbid v)).Nonempty := by
          refine card_pos.mp ?_
          rw [card_sdiff_of_subset (filter_subset _ _)]
          have := hFcard_N1 c_lo; omega
        obtain ⟨u, hu⟩ := hex_u
        have huN1 : u ∈ N1 := (mem_sdiff.mp hu).1
        have hu_notf_clo : c_lo ∉ forbid u := fun hm => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huN1, hm⟩)
        have hu_c4 : c4 ∈ Sch u := hN1_Sch u huN1 ▸ mem_union_right _ hc4
        have hu_not_clo : c_lo ∉ Sch u := by
          rw [hN1_Sch u huN1, mem_union]; exact fun h => h.elim hclo_notK hclo_notC4
        have hus_ne : u ≠ s := fun h => disjoint_left.mp hP_disj huN1 (h ▸ ht_sub_N2 hs_t)
        -- Swap (u : c4 -> c_lo, s : c_lo -> c4)!
        let Sch' := swap2 Sch u s c4 c_lo
        let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
        obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
          swap2_props Sch forbid u s hus_ne c4 c_lo hne_c4_clo hu_c4 hu_not_clo hu_notf_clo hs_clo hs_not_c4 hs_notf_c4 hSch_d
        have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := by
          rw [stage2Load4Bad, card_eq_zero]; ext c
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hc4' hdisj
          have hcC4' : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
          obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem huN1]; omega : 0 < (N1.erase u).card)
          have hu2_ne : u2 ≠ u := (mem_erase.mp hu2).1
          have hu2_N1 : u2 ∈ N1 := mem_of_mem_erase hu2
          have hu2_A : u2 ∈ A c := mem_filter.mpr ⟨mem_univ u2, hN1_Sch u2 hu2_N1 ▸ mem_union_right _ hcC4'⟩
          have hu2_A' : u2 ∈ Finset.univ.filter fun x => c ∈ Sch' x := by
            rw [hA'_eq c]
            split_ifs with h1 h2
            · exact mem_insert_of_mem (mem_erase.mpr ⟨hu2_ne, h1 ▸ hu2_A⟩)
            · exact absurd (h2 ▸ hcC4') hclo_notC4
            · exact hu2_A
          exact disjoint_left.mp hdisj hu2_A' hu2_N1
        -- Now C_rest = {c_lo, ck1, ck2} peels: c_lo first (size 2), then ck1 (contains u ∈ A' c_lo), then ck2 (contains u)!
        have hu_A'clo : u ∈ A' c_lo := by
          dsimp only [A']; rw [hA'_eq c_lo, if_neg hne_c4_clo.symm, if_pos rfl]; exact mem_insert_self _ _
        have hpeel_clo : IsPeelClosed tight2 A' {c_lo} := peel_of_all_le2 tight2 A' {c_lo} fun c hc => by
          rw [mem_singleton.mp hc]
          exact (card_le_card sdiff_subset).trans (by dsimp only [A']; rw [hload' c_lo, hload c_lo]; omega)
        have hpeel_ck1 : IsPeelClosed tight2 A' (insert ck1 {c_lo}) := by
          have hne1 : ck1 ≠ c_lo := fun h => hclo_notK (h ▸ hck1K)
          refine peel_snoc tight2 A' {c_lo} hpeel_clo ck1 (by simp [hne1]) ?_
          have hA'ck1 : A' ck1 = A ck1 := by
            dsimp only [A']; rw [hA'_eq ck1, if_neg (fun h : ck1 = c4 => disjoint_left.mp hK_disj_C4 hck1K (h ▸ hc4)), if_neg hne1]
          have hu_ck1 : u ∈ A' ck1 := hA'ck1 ▸ mem_filter.mpr ⟨mem_univ u, hN1_Sch u huN1 ▸ mem_union_left _ hck1K⟩
          have hsub : (A' ck1 \ tight2) \ ({c_lo} : Finset (Fin m)).biUnion A' ⊆ (A' ck1).erase u := fun z hz =>
            mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨c_lo, mem_singleton_self _, heq ▸ hu_A'clo⟩),
              (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu_ck1, hA'ck1, (hK_props ck1 hck1K).1])
        have hpeel_all : IsPeelClosed tight2 A' (insert ck2 (insert ck1 {c_lo})) := by
          have hne2 : ck2 ≠ c_lo := fun h => hclo_notK (h ▸ hck2K)
          refine peel_snoc tight2 A' (insert ck1 {c_lo}) hpeel_ck1 ck2 (by simp [hck12_ne.symm, hne2]) ?_
          have hA'ck2 : A' ck2 = A ck2 := by
            dsimp only [A']; rw [hA'_eq ck2, if_neg (fun h : ck2 = c4 => disjoint_left.mp hK_disj_C4 hck2K (h ▸ hc4)), if_neg hne2]
          have hu_ck2 : u ∈ A' ck2 := hA'ck2 ▸ mem_filter.mpr ⟨mem_univ u, hN1_Sch u huN1 ▸ mem_union_left _ hck2K⟩
          have hsub : (A' ck2 \ tight2) \ (insert ck1 {c_lo} : Finset (Fin m)).biUnion A' ⊆ (A' ck2).erase u := fun z hz =>
            mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨c_lo, mem_insert_of_mem (mem_singleton_self _), heq ▸ hu_A'clo⟩),
              (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu_ck2, hA'ck2, (hK_props ck2 hck2K).1])
        have hcard3 : (insert ck2 (insert ck1 {c_lo}) : Finset (Fin m)).card = 3 := by
          have hne1 : ck1 ≠ c_lo := fun h => hclo_notK (h ▸ hck1K)
          have hne2 : ck2 ≠ c_lo := fun h => hclo_notK (h ▸ hck2K)
          rw [card_insert_of_notMem (by simp [hck12_ne.symm, hne2]), card_insert_of_notMem (by simp [hne1]), card_singleton]
        exact hcontra_peel tight2 Sch'
          ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
          hbad4' (insert ck2 (insert ck1 {c_lo}))
          (insert_subset (hK_sub_Crest hck2K) (insert_subset (hK_sub_Crest hck1K) (singleton_subset_iff.mpr (hU_sub hclo_U))))
          hpeel_all (by omega)
    · -- Step 3: K.card = 1 (K = {ck})!
      have hK_eq1 : K.card = 1 := by omega
      obtain ⟨ck, hK_eq⟩ := card_eq_one.mp hK_eq1
      have hckK : ck ∈ K := hK_eq ▸ mem_singleton_self ck
      have hck_card3 : (A ck).card = 3 := (hK_props ck hckK).1
      -- Every v ∈ A ck has v ∉ tight2 and Sch v ⊆ {ck} ∪ C4 (card <= 3) => v ∉ N1 => A ck ⊆ N2 \ tight2!
      have hAck_sub_N2 : A ck ⊆ N2 \ tight2 := fun v hv => by
        have hvp := hK_v_props ck hckK v hv
        rcases mem_union.mp (hP_un ▸ hvp.1) with hv1 | hv2
        · exfalso
          have h4 : (Sch v).card = 4 := by rw [hSch_c v, if_pos hv1, if_neg hvp.2.1]
          have hle3 : (Sch v).card ≤ (K ∪ C4).card := card_le_card hvp.2.2
          rw [card_union_of_disjoint hK_disj_C4] at hle3; omega
        · exact mem_sdiff.mpr ⟨hv2, hvp.2.1⟩
      have hN2t_ge3 : 3 ≤ (N2 \ tight2).card := hck_card3 ▸ card_le_card hAck_sub_N2
      have hN2_ge3 : 3 ≤ N2.card := hN2t_ge3.trans (card_le_card sdiff_subset)
      -- Therefore (P \ A ck) has size P.card - 3 <= 4, and tight2 ⊆ P \ A ck!
      have hAck_sub_P : A ck ⊆ P := hSch_sub_P ck
      have ht_sub_PAck : tight2 ⊆ P \ A ck := fun s hs =>
        mem_sdiff.mpr ⟨ht_sub hs, disjoint_right.mp (hK_props ck hckK).2.1 hs⟩
      have hU_sub_PAck : ∀ c ∈ U, A c ⊆ P \ A ck := fun c hcU x hx =>
        mem_sdiff.mpr ⟨hSch_sub_P c hx, fun hckx =>
          disjoint_left.mp (hK_props ck hckK).2.2 hckx (mem_biUnion.mpr ⟨c, hcU, hx⟩)⟩
      -- Every c ∈ U has (A c \ tight2).card <= |(P \ A ck) \ tight2| = P.card - 5 <= 2!
      have hPAck_t_card : ((P \ A ck) \ tight2).card = P.card - 5 := by
        rw [card_sdiff_of_subset ht_sub_PAck, card_sdiff_of_subset hAck_sub_P]; omega
      -- Now split on C4.card = 1 vs C4.card = 2!
      rcases hC4_card_12 with hC4_1 | hC4_2
      · -- C4 = {c4}: every v ∈ A ck has (Sch v).card = 2 and Sch v ⊆ {ck, c4} => Sch v = {ck, c4} => A ck ⊆ A c4!
        obtain ⟨c4, hC4_eq⟩ := card_eq_one.mp hC4_1
        have hc4_C4 : c4 ∈ C4 := hC4_eq ▸ mem_singleton_self c4
        have hne_c4_ck : c4 ≠ ck := fun h => disjoint_left.mp hK_disj_C4 (h ▸ hckK) hc4_C4
        have hAck_sub_Ac4 : A ck ⊆ A c4 := fun v hv => by
          have hvp := hK_v_props ck hckK v hv
          have hv2 : v ∈ N2 := (mem_sdiff.mp (hAck_sub_N2 hv)).1
          have hv_card2 : (Sch v).card = 2 := by
            rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_neg hvp.2.1]
          have hsub2 : Sch v ⊆ {ck, c4} := fun c hc => by
            have hmem := hvp.2.2 hc
            rw [hK_eq, hC4_eq] at hmem
            simp only [mem_union, mem_singleton, mem_insert] at hmem ⊢
            exact hmem
          have heq2 : Sch v = {ck, c4} :=
            eq_of_subset_of_card_le hsub2 (by rw [card_pair hne_c4_ck.symm, hv_card2])
          exact mem_filter.mpr ⟨mem_univ v, heq2 ▸ mem_insert_of_mem (mem_singleton_self c4)⟩
        -- Since |A c4| = 4 and (A c4 ∩ N1).Nonempty and A ck ⊆ N2 has size 3: A c4 = insert u0 (A ck) for unique u0 ∈ N1!
        obtain ⟨u0, hu0⟩ := hC4_meets_N1 c4 hc4_C4
        have hu0_Ac4 : u0 ∈ A c4 := (mem_inter.mp hu0).1
        have hu0_N1 : u0 ∈ N1 := (mem_inter.mp hu0).2
        have hu0_not_Ack : u0 ∉ A ck := fun hm =>
          disjoint_left.mp hP_disj hu0_N1 (mem_sdiff.mp (hAck_sub_N2 hm)).1
        have hAc4_eq : A c4 = insert u0 (A ck) := by
          have hsub : insert u0 (A ck) ⊆ A c4 := insert_subset hu0_Ac4 hAck_sub_Ac4
          exact (eq_of_subset_of_card_le hsub (by
            rw [card_insert_of_notMem hu0_not_Ack, hck_card3, hload c4, (mem_filter.mp hc4_C4).2])).symm
        -- Every u ∈ N1 \ {u0} has u ∉ A c4, u ∉ A ck => Sch u ⊆ U and 3 <= (Sch u).card!
        have hN1_other : ∀ u ∈ N1.erase u0, Sch u ⊆ U ∧ 3 ≤ (Sch u).card := fun u hu => by
          have hu_ne : u ≠ u0 := (mem_erase.mp hu).1
          have huN1 : u ∈ N1 := mem_of_mem_erase hu
          have hu_not_Ack : u ∉ A ck := fun hm =>
            disjoint_left.mp hP_disj huN1 (mem_sdiff.mp (hAck_sub_N2 hm)).1
          have hu_not_Ac4 : u ∉ A c4 := by
            rw [hAc4_eq, mem_insert]; exact fun h => h.elim hu_ne hu_not_Ack
          refine ⟨fun c hc => ?_, ?_⟩
          · by_contra hcnotU
            by_cases hc4 : c ∈ C4
            · exact hu_not_Ac4 (mem_filter.mpr ⟨mem_univ u, (mem_singleton.mp (hC4_eq ▸ hc4)) ▸ hc⟩)
            · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                have := hL0_le4 c; omega⟩
              have hcK : c ∈ K := mem_sdiff.mpr ⟨hcCrest, hcnotU⟩
              exact hu_not_Ack (mem_filter.mpr ⟨mem_univ u, (mem_singleton.mp (hK_eq ▸ hcK)) ▸ hc⟩)
          · rw [hSch_c u, if_pos huN1]; split_ifs <;> omega
        -- Helper for BOTH c4-swap and ck-swap: given A' with A' c = A c for c ∈ U.erase cu, A' cu ⊆ insert v (P \ A ck),
        -- and (for m = 6: L0 c_lo = 2 and ∃ z ∈ (P \ A ck) \ tight2 with 3 <= (Sch z ∩ U).card), U peels under (tight2, A')!
        have hpeel_U_after_swap : ∀ (Sch' : Fin 13 → Finset (Fin m)) (cu : Fin m) (v : Fin 13),
            cu ∈ U →
            (∀ c ∈ U.erase cu, (Finset.univ.filter fun x => c ∈ Sch' x) = A c) →
            (Finset.univ.filter fun x => cu ∈ Sch' x) ⊆ insert v (P \ A ck) →
            (∀ c : Fin m, (Finset.univ.filter fun x => c ∈ Sch' x).card = L0 c) →
            IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch' x) U := by
          intro Sch' cu v hcuU hA'_er hA'_cu hload'
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          by_cases hP6 : P.card ≤ 6
          · -- |(P \ A ck) \ tight2| <= 1 => EVERY c ∈ U has (A' c \ tight2).card <= 2!
            refine peel_of_all_le2 tight2 A' U fun c hcU => ?_
            by_cases hccu : c = cu
            · subst hccu
              have hsub : A' c \ tight2 ⊆ insert v ((P \ A ck) \ tight2) := fun x hx => by
                have h1 := mem_sdiff.mp hx
                rcases mem_insert.mp (hA'_cu h1.1) with rfl | h2
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h2, h1.2⟩)
              exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
            · have hAc : A' c = A c := hA'_er c (mem_erase.mpr ⟨hccu, hcU⟩)
              rw [hAc]
              have hsub : A c \ tight2 ⊆ (P \ A ck) \ tight2 := sdiff_subset_sdiff (hU_sub_PAck c hcU) Subset.rfl
              exact (card_le_card hsub).trans (by omega)
          · -- P.card = 7 => m = 6, N1.card = 3, N2.card = 4, ∃ c_lo with L0 c_lo = 2!
            have hm6_34 : m = 6 ∧ N1.card = 3 ∧ N2.card = 4 ∧ ∃ c_lo : Fin m, L0 c_lo = 2 := by
              rcases hprof with ⟨hm6, _, hN1, h21, c_lo, hlo2, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _, _, _⟩ <;> try omega
              exact ⟨hm6, by omega, by omega, c_lo, hlo2⟩
            obtain ⟨_, hN1_3, _, c_lo, hclo_2⟩ := hm6_34
            have hclo_U : c_lo ∈ U := by
              by_contra hnot
              have hclo_Crest : c_lo ∈ C_rest := mem_filter.mpr ⟨mem_univ c_lo, by omega⟩
              have hclo_K : c_lo ∈ K := mem_sdiff.mpr ⟨hclo_Crest, hnot⟩
              have := (hK_props c_lo hclo_K).1; have := hA_card c_lo; omega
            by_cases hcu_lo : cu = c_lo
            · -- cu = c_lo: c_lo peels first (size 2), then all U.erase c_lo have (A c \ tight2).card <= 2!
              have hpeel_lo : IsPeelClosed tight2 A' {c_lo} := peel_of_all_le2 tight2 A' {c_lo} fun c hc => by
                rw [mem_singleton.mp hc]
                exact (card_le_card sdiff_subset).trans (by dsimp only [A']; rw [hload' c_lo]; omega)
              have hpeel_rest : IsPeelClosed tight2 A' (U.erase c_lo) := peel_of_all_le2 tight2 A' (U.erase c_lo) fun c hc => by
                have hAc : A' c = A c := hA'_er c (hcu_lo ▸ hc)
                rw [hAc]
                have hsub : A c \ tight2 ⊆ (P \ A ck) \ tight2 := sdiff_subset_sdiff (hU_sub_PAck c (mem_of_mem_erase hc)) Subset.rfl
                exact (card_le_card hsub).trans (by omega)
              have hun : {c_lo} ∪ U.erase c_lo = U := by rw [singleton_union, insert_erase hclo_U]
              rw [← hun]
              exact peel_concat_of_cover tight2 tight2 A' A' {c_lo} (U.erase c_lo) hpeel_lo hpeel_rest
                (disjoint_singleton_left.mpr (notMem_erase c_lo U)) (fun _ _ => rfl) subset_union_left
            · -- cu != c_lo: pick z ∈ N1 \ tight2 (exists since |N1| = 3 > 2 = |tight2|)!
              -- z has (Sch z).card = 4 and z ∉ A ck => (Sch z ∩ U).card >= 3 => ∃ c_a ∈ (Sch z ∩ U) \ {c_lo, cu}!
              have hex_z : (N1 \ tight2).Nonempty := by
                refine card_pos.mp ?_
                have h1 := card_union_le (N1 \ tight2) tight2
                rw [sdiff_union_self_eq_union] at h1
                have h2 : N1.card ≤ (N1 ∪ tight2).card := card_le_card subset_union_left
                omega
              obtain ⟨z, hz⟩ := hex_z
              have hzN1 : z ∈ N1 := (mem_sdiff.mp hz).1
              have hz_not_t : z ∉ tight2 := (mem_sdiff.mp hz).2
              have hz_not_Ack : z ∉ A ck := fun hm =>
                disjoint_left.mp hP_disj hzN1 (mem_sdiff.mp (hAck_sub_N2 hm)).1
              have hz_card4 : (Sch z).card = 4 := by rw [hSch_c z, if_pos hzN1, if_neg hz_not_t]
              have hz_U_ge3 : 3 ≤ (Sch z ∩ U).card := by
                have hsub : Sch z ⊆ (Sch z ∩ U) ∪ C4 := fun c hc => by
                  by_cases hc4 : c ∈ C4
                  · exact mem_union_right _ hc4
                  · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                      have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                      have := hL0_le4 c; omega⟩
                    by_cases hcU : c ∈ U
                    · exact mem_union_left _ (mem_inter.mpr ⟨hc, hcU⟩)
                    · exfalso
                      have hcK : c ∈ K := mem_sdiff.mpr ⟨hcCrest, hcU⟩
                      exact hz_not_Ack (mem_filter.mpr ⟨mem_univ z, (mem_singleton.mp (hK_eq ▸ hcK)) ▸ hc⟩)
                have := (card_le_card hsub).trans (card_union_le _ _); omega
              have hex_ca : ((Sch z ∩ U) \ {c_lo, cu}).Nonempty := by
                refine card_pos.mp ?_
                have h1 := card_union_le ((Sch z ∩ U) \ {c_lo, cu}) {c_lo, cu}
                rw [sdiff_union_self_eq_union] at h1
                have h2 : (Sch z ∩ U).card ≤ ((Sch z ∩ U) ∪ {c_lo, cu}).card := card_le_card subset_union_left
                have h3 : ({c_lo, cu} : Finset (Fin m)).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
                omega
              obtain ⟨c_a, hca⟩ := hex_ca
              have hca_z : z ∈ A c_a := mem_filter.mpr ⟨mem_univ z, (mem_inter.mp (mem_sdiff.mp hca).1).1⟩
              have hca_U : c_a ∈ U := (mem_inter.mp (mem_sdiff.mp hca).1).2
              have hca_ne_cu : c_a ≠ cu := fun h => (mem_sdiff.mp hca).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self cu))
              -- All of U.erase cu peel first (each has (A' c \ tight2).card <= 2)!
              have hpeel_er : IsPeelClosed tight2 A' (U.erase cu) := peel_of_all_le2 tight2 A' (U.erase cu) fun c hc => by
                have hAc : A' c = A c := hA'_er c hc
                rw [hAc]
                have hsub : A c \ tight2 ⊆ (P \ A ck) \ tight2 := sdiff_subset_sdiff (hU_sub_PAck c (mem_of_mem_erase hc)) Subset.rfl
                exact (card_le_card hsub).trans (by omega)
              -- Then cu peels because z ∈ A' c_a ⊆ (U.erase cu).biUnion A' AND z ∈ (P \ A ck) \ tight2!
              rw [← insert_erase hcuU]
              refine peel_snoc tight2 A' (U.erase cu) hpeel_er cu (notMem_erase cu U) ?_
              have hz_A'ca : z ∈ A' c_a := by
                change z ∈ Finset.univ.filter fun x => c_a ∈ Sch' x
                rw [hA'_er c_a (mem_erase.mpr ⟨hca_ne_cu, hca_U⟩)]; exact hca_z
              have hz_bi : z ∈ (U.erase cu).biUnion A' :=
                mem_biUnion.mpr ⟨c_a, mem_erase.mpr ⟨hca_ne_cu, hca_U⟩, hz_A'ca⟩
              have hz_PAck_t : z ∈ (P \ A ck) \ tight2 :=
                mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hP_un ▸ mem_union_left _ hzN1, hz_not_Ack⟩, hz_not_t⟩
              have hsub : (A' cu \ tight2) \ (U.erase cu).biUnion A' ⊆ insert v (((P \ A ck) \ tight2).erase z) := fun x hx => by
                have h1 := mem_sdiff.mp hx; have h2 := mem_sdiff.mp h1.1
                rcases mem_insert.mp (hA'_cu h2.1) with rfl | h3
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_erase.mpr ⟨fun heq => h1.2 (heq ▸ hz_bi), mem_sdiff.mpr ⟨h3, h2.2⟩⟩)
              exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [card_erase_of_mem hz_PAck_t]; omega))
        -- Now pick ANY u1 ∈ N1.erase u0! Since (forbid u1).card <= 1, EITHER c4 ∉ forbid u1 OR ck ∉ forbid u1!
        obtain ⟨u1, hu1⟩ := card_pos.mp (by rw [card_erase_of_mem hu0_N1]; omega : 0 < (N1.erase u0).card)
        have hu1_N1 : u1 ∈ N1 := mem_of_mem_erase hu1
        have hu1_ne_u0 : u1 ≠ u0 := (mem_erase.mp hu1).1
        have hu1_not_Ack : u1 ∉ A ck := fun hm =>
          disjoint_left.mp hP_disj hu1_N1 (mem_sdiff.mp (hAck_sub_N2 hm)).1
        have hu1_not_Ac4 : u1 ∉ A c4 := by
          rw [hAc4_eq, mem_insert]; exact fun h => h.elim hu1_ne_u0 hu1_not_Ack
        obtain ⟨hu1_subU, hu1_ge3⟩ := hN1_other u1 hu1
        -- Pick two distinct cu1, cu2 ∈ Sch u1 ⊆ U; by hFinter, ∃ cu ∈ {cu1, cu2}, ∃ v ∈ A ck, cu ∉ forbid v!
        obtain ⟨cu1, hcu1⟩ := card_pos.mp (by omega : 0 < (Sch u1).card)
        obtain ⟨cu2, hcu2⟩ := card_pos.mp (by rw [card_erase_of_mem hcu1]; omega : 0 < ((Sch u1).erase cu1).card)
        have hcu12_ne : cu1 ≠ cu2 := (mem_erase.mp hcu2).1.symm
        have hcu2_S : cu2 ∈ Sch u1 := mem_of_mem_erase hcu2
        have hex_cu_v : ∃ cu ∈ ({cu1, cu2} : Finset (Fin m)), ∃ v ∈ A ck, cu ∉ forbid v := by
          by_contra hno; push Not at hno
          have hsub : A ck ⊆ P.filter fun v => cu1 ∈ forbid v ∧ cu2 ∈ forbid v := fun v hv =>
            mem_filter.mpr ⟨hAck_sub_P hv, hno cu1 (mem_insert_self _ _) v hv,
              hno cu2 (mem_insert_of_mem (mem_singleton_self _)) v hv⟩
          have := card_le_card hsub; have := hFinter cu1 cu2 hcu12_ne; omega
        obtain ⟨cu, hcu_pair, v, hv_Ack, hcu_notf_v⟩ := hex_cu_v
        have hcu_u1 : cu ∈ Sch u1 := by
          rcases mem_insert.mp hcu_pair with rfl | h2
          · exact hcu1
          · rw [mem_singleton.mp h2]; exact hcu2_S
        have hcu_U : cu ∈ U := hu1_subU hcu_u1
        have hcu_ne_ck : cu ≠ ck := fun h => disjoint_right.mp hK_disj_U hcu_U (h ▸ hckK)
        have hcu_ne_c4 : cu ≠ c4 := fun h => disjoint_right.mp hC4_C_rest_disj (hU_sub hcu_U) (h ▸ hc4_C4)
        have hv_not_cu : cu ∉ Sch v := fun hm =>
          disjoint_left.mp (hK_props ck hckK).2.2 hv_Ack (mem_biUnion.mpr ⟨cu, hcu_U, mem_filter.mpr ⟨mem_univ v, hm⟩⟩)
        have hvu1_ne : v ≠ u1 := fun h => hu1_not_Ack (h ▸ hv_Ack)
        by_cases hc4_forb : c4 ∉ forbid u1
        · -- Case 3a: c4 ∉ forbid u1 -> swap2 (v : c4 -> cu, u1 : cu -> c4)!
          let Sch' := swap2 Sch v u1 c4 cu
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          have hv_c4 : c4 ∈ Sch v := (mem_filter.mp (hAck_sub_Ac4 hv_Ack)).2
          have hu1_not_c4 : c4 ∉ Sch u1 := fun hm => hu1_not_Ac4 (mem_filter.mpr ⟨mem_univ u1, hm⟩)
          obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
            swap2_props Sch forbid v u1 hvu1_ne c4 cu hcu_ne_c4.symm hv_c4 hv_not_cu hcu_notf_v hcu_u1 hu1_not_c4 hc4_forb hSch_d
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := by
            rw [stage2Load4Bad, card_eq_zero]; ext c
            simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
            intro hc4' hdisj
            have hceq : c = c4 := mem_singleton.mp (hC4_eq ▸ mem_filter.mpr ⟨mem_univ c, hc4'⟩)
            subst hceq
            have hu1_in : u1 ∈ Finset.univ.filter fun x => c ∈ Sch' x := by
              rw [hA'_eq c, if_pos rfl]; exact mem_insert_self _ _
            exact disjoint_left.mp hdisj hu1_in hu1_N1
          have hpeel_U' : IsPeelClosed tight2 A' U := hpeel_U_after_swap Sch' cu v hcu_U
            (fun c hc => by
              rw [hA'_eq c, if_neg (fun h : c = c4 => disjoint_right.mp hC4_C_rest_disj (hU_sub (mem_of_mem_erase hc)) (h ▸ hc4_C4)),
                if_neg (mem_erase.mp hc).1])
            (by rw [hA'_eq cu, if_neg hcu_ne_c4, if_pos rfl]
                exact insert_subset_insert v ((erase_subset _ _).trans (hU_sub_PAck cu hcu_U)))
            (fun c => (hload' c).trans (hload c))
          have hck_notU : ck ∉ U := disjoint_left.mp hK_disj_U hckK
          have hpeel_ins : IsPeelClosed tight2 A' (insert ck U) := by
            refine peel_snoc tight2 A' U hpeel_U' ck hck_notU ?_
            have hA'ck : A' ck = A ck := by
              dsimp only [A']; rw [hA'_eq ck, if_neg hne_c4_ck.symm, if_neg hcu_ne_ck.symm]
            have hv_A'cu : v ∈ A' cu := by
              dsimp only [A']; rw [hA'_eq cu, if_neg hcu_ne_c4, if_pos rfl]; exact mem_insert_self _ _
            have hsub : (A' ck \ tight2) \ U.biUnion A' ⊆ (A' ck).erase v := fun z hz =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨cu, hcu_U, heq ▸ hv_A'cu⟩),
                (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hA'ck ▸ hv_Ack), hA'ck, hck_card3])
          exact hcontra_peel tight2 Sch'
            ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
            hbad4' (insert ck U) (insert_subset (hK_sub_Crest hckK) hU_sub) hpeel_ins
            (by rw [card_insert_of_notMem hck_notU]; omega)
        · -- Case 3b: c4 ∈ forbid u1 => ck ∉ forbid u1 (since (forbid u1).card <= 1)!
          push Not at hc4_forb
          have hck_notf_u1 : ck ∉ forbid u1 := by
            intro hm
            have hsub : ({c4, ck} : Finset (Fin m)) ⊆ forbid u1 := insert_subset hc4_forb (singleton_subset_iff.mpr hm)
            have h1 := card_le_card hsub; rw [card_pair hne_c4_ck] at h1
            have := hforb_N1 u1 hu1_N1; omega
          -- Do swap2 (v : ck -> cu, u1 : cu -> ck)! Works whether u1 ∈ tight2 or not!
          let Sch' := swap2 Sch v u1 ck cu
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          have hv_ck : ck ∈ Sch v := (mem_filter.mp hv_Ack).2
          have hu1_not_ck : ck ∉ Sch u1 := fun hm => hu1_not_Ack (mem_filter.mpr ⟨mem_univ u1, hm⟩)
          obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
            swap2_props Sch forbid v u1 hvu1_ne ck cu hcu_ne_ck.symm hv_ck hv_not_cu hcu_notf_v hcu_u1 hu1_not_ck hck_notf_u1 hSch_d
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
            rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4),
              if_neg (fun h : c = cu => disjoint_right.mp hC4_C_rest_disj (hU_sub hcu_U) (h ▸ hc4))]
          have hpeel_U' : IsPeelClosed tight2 A' U := hpeel_U_after_swap Sch' cu v hcu_U
            (fun c hc => by
              rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_right.mp hK_disj_U (mem_of_mem_erase hc) (h ▸ hckK)),
                if_neg (mem_erase.mp hc).1])
            (by rw [hA'_eq cu, if_neg hcu_ne_ck, if_pos rfl]
                exact insert_subset_insert v ((erase_subset _ _).trans (hU_sub_PAck cu hcu_U)))
            (fun c => (hload' c).trans (hload c))
          -- u1 ∈ A' ck AND (Sch u1).card >= 3 => ∃ cu_other ∈ (Sch u1).erase cu ⊆ U with u1 ∈ A' cu_other!
          obtain ⟨cu_other, hcu_o⟩ := card_pos.mp (by rw [card_erase_of_mem hcu_u1]; omega : 0 < ((Sch u1).erase cu).card)
          have hcu_o_ne : cu_other ≠ cu := (mem_erase.mp hcu_o).1
          have hcu_o_U : cu_other ∈ U := hu1_subU (mem_of_mem_erase hcu_o)
          have hu1_A'o : u1 ∈ A' cu_other := by
            dsimp only [A']; rw [hA'_eq cu_other,
              if_neg (fun h : cu_other = ck => disjoint_right.mp hK_disj_U hcu_o_U (h ▸ hckK)), if_neg hcu_o_ne]
            exact mem_filter.mpr ⟨mem_univ u1, mem_of_mem_erase hcu_o⟩
          have hck_notU : ck ∉ U := disjoint_left.mp hK_disj_U hckK
          have hpeel_ins : IsPeelClosed tight2 A' (insert ck U) := by
            refine peel_snoc tight2 A' U hpeel_U' ck hck_notU ?_
            have hu1_A'ck : u1 ∈ A' ck := by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _
            have hsub : (A' ck \ tight2) \ U.biUnion A' ⊆ (A' ck).erase u1 := fun z hz =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨cu_other, hcu_o_U, heq ▸ hu1_A'o⟩),
                (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            have hc3' : (A' ck).card = 3 := by dsimp only [A']; rw [hload' ck]; exact hck_card3
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu1_A'ck, hc3'])
          exact hcontra_peel tight2 Sch'
            ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
            hbad4' (insert ck U) (insert_subset (hK_sub_Crest hckK) hU_sub) hpeel_ins
            (by rw [card_insert_of_notMem hck_notU]; omega)
      · -- C4.card = 2 => m = 5, N1 = 3, N2 = 3, A ck = N2, tight2 ⊆ N1, U = {c_lo, c_3} (loads 2, 3)!
        have hm5_p4 : m = 5 ∧ N1.card = 3 ∧ N2.card = 3 ∧ U.card = 2 := by
          rcases hprof with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨hm5, _, hN1, hN2⟩
          · omega
          · omega
          · exact ⟨hm5, hN1, hN2, by omega⟩
        have hAck_eq_N2 : A ck = N2 :=
          eq_of_subset_of_card_le (hAck_sub_N2.trans sdiff_subset) (by omega)
        have ht_sub_N1 : tight2 ⊆ N1 := fun s hs => by
          rcases mem_union.mp (hP_un ▸ ht_sub hs) with h1 | h2
          · exact h1
          · exact absurd (hAck_eq_N2.symm ▸ h2) (disjoint_right.mp (hK_props ck hckK).2.1 hs)
        -- By hFcard_N1 ck, ∃ u ∈ N1 with ck ∉ forbid u!
        have hex_u : (N1 \ (N1.filter fun v => ck ∈ forbid v)).Nonempty := by
          refine card_pos.mp ?_
          rw [card_sdiff_of_subset (filter_subset _ _)]
          have := hFcard_N1 ck; omega
        obtain ⟨u, hu⟩ := hex_u
        have huN1 : u ∈ N1 := (mem_sdiff.mp hu).1
        have hu_notf_ck : ck ∉ forbid u := fun hm => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huN1, hm⟩)
        have hu_not_ck : ck ∉ Sch u := fun hm =>
          disjoint_left.mp hP_disj huN1 (hAck_eq_N2 ▸ mem_filter.mpr ⟨mem_univ u, hm⟩)
        have hU_sub_N1 : ∀ c ∈ U, A c ⊆ N1 := fun c hcU x hx => by
          have hx1 := hU_sub_PAck c hcU hx
          rcases mem_union.mp (hP_un ▸ (mem_sdiff.mp hx1).1) with h1 | h2
          · exact h1
          · exact absurd (hAck_eq_N2.symm ▸ h2) (mem_sdiff.mp hx1).2
        have hck_notU : ck ∉ U := disjoint_left.mp hK_disj_U hckK
        by_cases hut : u ∈ tight2
        · -- u ∈ tight2 -> transferTight2 (u <- ck <- v) for any v ∈ A ck = N2!
          obtain ⟨v, hv_Ack⟩ := card_pos.mp (by omega : 0 < (A ck).card)
          have hvp := hK_v_props ck hckK v hv_Ack
          let tight2' := insert v (tight2.erase u)
          let Sch' := transferTight2Sch Sch u v ck
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          obtain ⟨hsub', hcard', hSch_c', hSch_d', hA'_eq, hload'⟩ :=
            transferTight2_props P N1 N2 tight2 hP_disj hP_un ht_sub Sch forbid hSch_c hSch_d
              u v hut hvp.1 hvp.2.1 ck (mem_filter.mp hv_Ack).2 hu_not_ck hu_notf_ck
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
            rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4)]
          -- Every c ∈ U has A' c = A c ⊆ N1: if |A c| <= 2 -> |A c \ tight2'| <= 2;
          -- if |A c| = 3 -> A c = N1, which contains the other element s' ∈ tight2.erase u ⊆ tight2', so |A c \ tight2'| <= 2!
          obtain ⟨s', hs'⟩ := card_pos.mp (by rw [card_erase_of_mem hut]; omega : 0 < (tight2.erase u).card)
          have hs'_N1 : s' ∈ N1 := ht_sub_N1 (mem_of_mem_erase hs')
          have hs'_t' : s' ∈ tight2' := mem_insert_of_mem hs'
          have hpeel_U' : IsPeelClosed tight2' A' U := peel_of_all_le2 tight2' A' U fun c hcU => by
            have hAc : A' c = A c := by
              dsimp only [A']; rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_right.mp hK_disj_U hcU (h ▸ hckK))]
            rw [hAc]
            by_cases hc2 : (A c).card ≤ 2
            · exact (card_le_card sdiff_subset).trans hc2
            · have hc3 : (A c).card = 3 := by
                have := (mem_filter.mp (hU_sub hcU)).2; have := hA_card c; omega
              have hAc_eq : A c = N1 := eq_of_subset_of_card_le (hU_sub_N1 c hcU) (by omega)
              have hsub : A c \ tight2' ⊆ (A c).erase s' := fun x hx =>
                mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hx).2 (heq ▸ hs'_t'), (mem_sdiff.mp hx).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hAc_eq ▸ hs'_N1), hc3])
          -- u ∈ N1 has (Sch u).card = 3 and u ∉ A ck, |C4| = 2 => ∃ cu ∈ U with u ∈ A cu = A' cu!
          have hex_cu : (Sch u ∩ U).Nonempty := by
            refine card_pos.mp ?_
            have h3 : (Sch u).card = 3 := by rw [hSch_c u, if_pos huN1, if_pos hut]
            have hsub : Sch u ⊆ (Sch u ∩ U) ∪ C4 := fun c hc => by
              by_cases hc4 : c ∈ C4
              · exact mem_union_right _ hc4
              · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                  have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                  have := hL0_le4 c; omega⟩
                by_cases hcU : c ∈ U
                · exact mem_union_left _ (mem_inter.mpr ⟨hc, hcU⟩)
                · exfalso
                  have hcK : c ∈ K := mem_sdiff.mpr ⟨hcCrest, hcU⟩
                  exact hu_not_ck ((mem_singleton.mp (hK_eq ▸ hcK)) ▸ hc)
            have := (card_le_card hsub).trans (card_union_le _ _); omega
          obtain ⟨cu, hcu⟩ := hex_cu
          have hcu_U : cu ∈ U := (mem_inter.mp hcu).2
          have hu_A'cu : u ∈ A' cu := by
            dsimp only [A']; rw [hA'_eq cu, if_neg (fun h : cu = ck => disjoint_right.mp hK_disj_U hcu_U (h ▸ hckK))]
            exact mem_filter.mpr ⟨mem_univ u, (mem_inter.mp hcu).1⟩
          have hpeel_ins : IsPeelClosed tight2' A' (insert ck U) := by
            refine peel_snoc tight2' A' U hpeel_U' ck hck_notU ?_
            have hu_A'ck : u ∈ A' ck := by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _
            have hsub : (A' ck \ tight2') \ U.biUnion A' ⊆ (A' ck).erase u := fun z hz =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨cu, hcu_U, heq ▸ hu_A'cu⟩),
                (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            have hc3' : (A' ck).card = 3 := by dsimp only [A']; rw [hload' ck]; exact hck_card3
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu_A'ck, hc3'])
          exact hcontra_peel tight2' Sch'
            ⟨hsub', hcard'.trans ht_card, hSch_c', hSch_d', fun c => (hload' c).trans (hload c)⟩
            hbad4' (insert ck U) (insert_subset (hK_sub_Crest hckK) hU_sub) hpeel_ins
            (by rw [card_insert_of_notMem hck_notU]; omega)
        · -- u ∈ N1 \ tight2: (Sch u).card = 4 and u ∉ A ck => Sch u = U ∪ C4 => U ⊆ Sch u!
          have hu_card4 : (Sch u).card = 4 := by rw [hSch_c u, if_pos huN1, if_neg hut]
          have hU_sub_Schu : U ⊆ Sch u := by
            have hsub : Sch u ⊆ U ∪ C4 := fun c hc => by
              by_cases hc4 : c ∈ C4
              · exact mem_union_right _ hc4
              · have hcCrest : c ∈ C_rest := mem_filter.mpr ⟨mem_univ c, by
                  have h4 : L0 c ≠ 4 := fun h => hc4 (mem_filter.mpr ⟨mem_univ c, h⟩)
                  have := hL0_le4 c; omega⟩
                by_cases hcU : c ∈ U
                · exact mem_union_left _ hcU
                · exfalso
                  have hcK : c ∈ K := mem_sdiff.mpr ⟨hcCrest, hcU⟩
                  exact hu_not_ck ((mem_singleton.mp (hK_eq ▸ hcK)) ▸ hc)
            have hdisj : Disjoint U C4 := hC4_C_rest_disj.symm.mono_left hU_sub
            have heq : Sch u = U ∪ C4 := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
            rw [heq]; exact subset_union_left
          obtain ⟨cu1, cu2, hcu12_ne, hU_eq⟩ := card_eq_two.mp hm5_p4.2.2.2
          have hex_cu_v : ∃ cu ∈ U, ∃ v ∈ A ck, cu ∉ forbid v := by
            by_contra hno; push Not at hno
            have hsub : A ck ⊆ P.filter fun v => cu1 ∈ forbid v ∧ cu2 ∈ forbid v := fun v hv =>
              mem_filter.mpr ⟨hAck_sub_P hv, hno cu1 (hU_eq ▸ mem_insert_self _ _) v hv,
                hno cu2 (hU_eq ▸ mem_insert_of_mem (mem_singleton_self _)) v hv⟩
            have := card_le_card hsub; have := hFinter cu1 cu2 hcu12_ne; omega
          obtain ⟨cu, hcuU, v, hv_Ack, hcu_notf_v⟩ := hex_cu_v
          have hcu_ne_ck : cu ≠ ck := fun h => disjoint_right.mp hK_disj_U hcuU (h ▸ hckK)
          have hv_not_cu : cu ∉ Sch v := fun hm =>
            disjoint_left.mp (hK_props ck hckK).2.2 hv_Ack (mem_biUnion.mpr ⟨cu, hcuU, mem_filter.mpr ⟨mem_univ v, hm⟩⟩)
          have hvu_ne : v ≠ u := fun h => disjoint_left.mp hP_disj huN1 (h ▸ (hAck_eq_N2 ▸ hv_Ack))
          let Sch' := swap2 Sch v u ck cu
          let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
          obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
            swap2_props Sch forbid v u hvu_ne ck cu hcu_ne_ck.symm (mem_filter.mp hv_Ack).2 hv_not_cu hcu_notf_v
              (hU_sub_Schu hcuU) hu_not_ck hu_notf_ck hSch_d
          have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := hbad4_of_eq Sch' fun c hc4 => by
            rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_left.mp hK_disj_C4 (h.symm ▸ hckK) hc4),
              if_neg (fun h : c = cu => disjoint_right.mp hC4_C_rest_disj (hU_sub hcuU) (h ▸ hc4))]
          -- Every c ∈ U has (A' c \ tight2).card <= 2 (since A' c ⊆ insert v N1 and |N1 \ tight2| = 1)!
          have hpeel_U' : IsPeelClosed tight2 A' U := peel_of_all_le2 tight2 A' U fun c hcU => by
            have hN1_t : (N1 \ tight2).card = 1 := by rw [card_sdiff_of_subset ht_sub_N1]; omega
            by_cases hccu : c = cu
            · subst hccu
              have hsub : A' c \ tight2 ⊆ insert v (N1 \ tight2) := fun x hx => by
                have h1 := mem_sdiff.mp hx
                have h2 : x ∈ A' c := h1.1
                dsimp only [A'] at h2; rw [hA'_eq c, if_neg hcu_ne_ck, if_pos rfl] at h2
                rcases mem_insert.mp h2 with rfl | h3
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hU_sub_N1 c hcU (mem_of_mem_erase h3), h1.2⟩)
              exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
            · have hAc : A' c = A c := by
                dsimp only [A']; rw [hA'_eq c, if_neg (fun h : c = ck => disjoint_right.mp hK_disj_U hcU (h ▸ hckK)), if_neg hccu]
              rw [hAc]
              have hsub : A c \ tight2 ⊆ N1 \ tight2 := sdiff_subset_sdiff (hU_sub_N1 c hcU) Subset.rfl
              exact (card_le_card hsub).trans (by omega)
          obtain ⟨cu_o, hcu_o⟩ := card_pos.mp (by rw [card_erase_of_mem hcuU]; omega : 0 < (U.erase cu).card)
          have hcu_o_ne : cu_o ≠ cu := (mem_erase.mp hcu_o).1
          have hcu_o_U : cu_o ∈ U := mem_of_mem_erase hcu_o
          have hu_A'o : u ∈ A' cu_o := by
            dsimp only [A']; rw [hA'_eq cu_o, if_neg (fun h : cu_o = ck => disjoint_right.mp hK_disj_U hcu_o_U (h ▸ hckK)), if_neg hcu_o_ne]
            exact mem_filter.mpr ⟨mem_univ u, hU_sub_Schu hcu_o_U⟩
          have hpeel_ins : IsPeelClosed tight2 A' (insert ck U) := by
            refine peel_snoc tight2 A' U hpeel_U' ck hck_notU ?_
            have hu_A'ck : u ∈ A' ck := by dsimp only [A']; rw [hA'_eq ck, if_pos rfl]; exact mem_insert_self _ _
            have hsub : (A' ck \ tight2) \ U.biUnion A' ⊆ (A' ck).erase u := fun z hz =>
              mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨cu_o, hcu_o_U, heq ▸ hu_A'o⟩),
                (mem_sdiff.mp (mem_sdiff.mp hz).1).1⟩
            have hc3' : (A' ck).card = 3 := by dsimp only [A']; rw [hload' ck]; exact hck_card3
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu_A'ck, hc3'])
          exact hcontra_peel tight2 Sch'
            ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
            hbad4' (insert ck U) (insert_subset (hK_sub_Crest hckK) hU_sub) hpeel_ins
            (by rw [card_insert_of_notMem hck_notU]; omega)
  -- PART 2: Prove stage2BadC4Pair = 0!
  refine ⟨hpeel_full, ?_⟩
  by_contra hbad_ne0
  have hbad_eq1 : stage2BadC4Pair P L0 tight2 Sch = 1 := by
    dsimp only [stage2BadC4Pair] at hbad_ne0 ⊢; split_ifs at hbad_ne0 ⊢ <;> omega
  have hbad_cond : C4.card = 2 ∧ 3 ≤ ((P \ tight2).filter fun v => Sch v ⊆ C4).card := by
    dsimp only [stage2BadC4Pair] at hbad_eq1
    by_cases h : C4.card = 2 ∧ 3 ≤ ((P \ tight2).filter fun v => Sch v ⊆ C4).card
    · exact h
    · rw [if_neg h] at hbad_eq1; omega
  obtain ⟨hC4_2, hS3⟩ := hbad_cond
  have hm5_p4 : m = 5 ∧ N1.card = 3 ∧ N2.card = 3 ∧ C_rest.card = 3 := by
    rcases hprof with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨hm5, _, hN1, hN2⟩
    · omega
    · omega
    · exact ⟨hm5, hN1, hN2, by omega⟩
  let Sbad := (P \ tight2).filter fun v => Sch v ⊆ C4
  have hS3' : 3 ≤ Sbad.card := hS3
  have hSbad_sub_N2 : Sbad ⊆ N2 := fun v hv => by
    have h1 := mem_filter.mp hv
    have h2 := mem_sdiff.mp h1.1
    rcases mem_union.mp (hP_un ▸ h2.1) with hv1 | hv2
    · exfalso
      have h4 : (Sch v).card = 4 := by rw [hSch_c v, if_pos hv1, if_neg h2.2]
      have hle2 := card_le_card h1.2; omega
    · exact hv2
  have hSbad_eq_N2 : Sbad = N2 := eq_of_subset_of_card_le hSbad_sub_N2 (by omega)
  have hN2_Sch : ∀ v ∈ N2, Sch v = C4 := fun v hv => by
    have hvS : v ∈ Sbad := hSbad_eq_N2.symm ▸ hv
    have hsub := (mem_filter.mp hvS).2
    have hnot := (mem_sdiff.mp (mem_filter.mp hvS).1).2
    have h2 : (Sch v).card = 2 := by rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv, if_neg hnot]
    exact eq_of_subset_of_card_le hsub (by omega)
  have ht_sub_N1 : tight2 ⊆ N1 := fun s hs => by
    rcases mem_union.mp (hP_un ▸ ht_sub hs) with h1 | h2
    · exact h1
    · exact absurd hs (mem_sdiff.mp (mem_filter.mp (hSbad_eq_N2.symm ▸ h2)).1).2
  -- Therefore C_rest has all A c ⊆ N1, and sum_{c ∈ C_rest} L0 c = 16 - 8 = 8 => 2 colors of load 3 (with A c = N1)!
  obtain ⟨c4a, c4b, hc4ab_ne, hC4_eq⟩ := card_eq_two.mp hC4_2
  have hc4a_C4 : c4a ∈ C4 := hC4_eq ▸ mem_insert_self _ _
  have hc4b_C4 : c4b ∈ C4 := hC4_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  -- Disjoint forbid filters on N1 for c4a, c4b: |Fa| + |Fb| <= 3 => one has <= 1!
  have hFab_le3 : (N1.filter fun v => c4a ∈ forbid v).card + (N1.filter fun v => c4b ∈ forbid v).card ≤ 3 := by
    have hdisj : Disjoint (N1.filter fun v => c4a ∈ forbid v) (N1.filter fun v => c4b ∈ forbid v) :=
      disjoint_left.mpr fun v h1 h2 => by
        have hsub : ({c4a, c4b} : Finset (Fin m)) ⊆ forbid v :=
          insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2)
        have hc2 := card_le_card hsub; rw [card_pair hc4ab_ne] at hc2
        have := hforb_N1 v (mem_filter.mp h1).1; omega
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
  have hex_c4_u : ∃ c4 ∈ C4, ∃ u ∈ N1, c4 ∉ Sch u ∧ c4 ∉ forbid u := by
    have hpick : ∀ c4 ∈ C4, (N1.filter fun v => c4 ∈ forbid v).card ≤ 1 →
        ∃ u ∈ N1, c4 ∉ Sch u ∧ c4 ∉ forbid u := by
      intro c4 hc4 hfle1
      have hN2_sub : N2 ⊆ A c4 := fun v hv => mem_filter.mpr ⟨mem_univ v, hN2_Sch v hv ▸ hc4⟩
      have hN1_eq1 : (A c4 ∩ N1).card = 1 := by
        have hdisj : Disjoint (A c4 ∩ N1) N2 := hP_disj.mono_left inter_subset_right
        have hun : (A c4 ∩ N1) ∪ N2 = A c4 := by
          ext v; simp only [mem_union, mem_inter]
          constructor
          · rintro (⟨h1, _⟩ | h2); exact h1; exact hN2_sub h2
          · intro hv
            rcases mem_union.mp (hP_un ▸ hSch_sub_P c4 hv) with h1 | h2
            · exact Or.inl ⟨hv, h1⟩
            · exact Or.inr h2
        have hc4_4 : (A c4).card = 4 := (hload c4).trans (mem_filter.mp hc4).2
        have := card_union_of_disjoint hdisj; rw [hun] at this; omega
      have hex : (N1 \ ((A c4 ∩ N1) ∪ (N1.filter fun v => c4 ∈ forbid v))).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_union_le (N1 \ ((A c4 ∩ N1) ∪ (N1.filter fun v => c4 ∈ forbid v))) ((A c4 ∩ N1) ∪ (N1.filter fun v => c4 ∈ forbid v))
        rw [sdiff_union_self_eq_union] at h1
        have h2 : N1.card ≤ (N1 ∪ ((A c4 ∩ N1) ∪ (N1.filter fun v => c4 ∈ forbid v))).card := card_le_card subset_union_left
        have h3 := card_union_le (A c4 ∩ N1) (N1.filter fun v => c4 ∈ forbid v)
        omega
      obtain ⟨u, hu⟩ := hex
      have huN1 : u ∈ N1 := (mem_sdiff.mp hu).1
      have hunot : u ∉ (A c4 ∩ N1) ∪ (N1.filter fun v => c4 ∈ forbid v) := (mem_sdiff.mp hu).2
      exact ⟨u, huN1, fun hm => hunot (mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u, hm⟩, huN1⟩)),
        fun hm => hunot (mem_union_right _ (mem_filter.mpr ⟨huN1, hm⟩))⟩
    by_cases h1 : (N1.filter fun v => c4a ∈ forbid v).card ≤ 1
    · obtain ⟨u, huN1, h1, h2⟩ := hpick c4a hc4a_C4 h1; exact ⟨c4a, hc4a_C4, u, huN1, h1, h2⟩
    · obtain ⟨u, huN1, h1, h2⟩ := hpick c4b hc4b_C4 (by omega); exact ⟨c4b, hc4b_C4, u, huN1, h1, h2⟩
  obtain ⟨c4, hc4_C4, u, huN1, hu_not_c4, hu_notf_c4⟩ := hex_c4_u
  -- Every c ∈ C_rest has A c ⊆ N1, and C_rest has 2 colors of load 3!
  have hCrest_sub_N1 : ∀ c ∈ C_rest, A c ⊆ N1 := fun c hc x hx => by
    rcases mem_union.mp (hP_un ▸ hSch_sub_P c hx) with h1 | h2
    · exact h1
    · exact absurd (hN2_Sch x h2 ▸ (mem_filter.mp hx).2) (disjoint_left.mp hC4_C_rest_disj.symm hc)
  have hC3_ge2 : 2 ≤ (C_rest.filter fun c => L0 c = 3).card := by
    have hsum_rest : ∑ c ∈ C_rest, L0 c = 8 := by
      have hsp : ∑ c : Fin m, L0 c = ∑ c ∈ C4, L0 c + ∑ c ∈ C_rest, L0 c := by
        rw [← sum_union hC4_C_rest_disj, hC4_C_rest_un]
      have hC4s : ∑ c ∈ C4, L0 c = 8 := by
        calc _ = ∑ _c ∈ C4, 4 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
          _ = 8 := by rw [sum_const, smul_eq_mul, hC4_2]
      omega
    let C3 := C_rest.filter fun c => L0 c = 3
    have hsp : ∑ c ∈ C_rest, L0 c = ∑ c ∈ C3, L0 c + ∑ c ∈ C_rest \ C3, L0 c :=
      (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
    have h1 : ∑ c ∈ C3, L0 c = 3 * C3.card := by
      calc _ = ∑ _c ∈ C3, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 3 * C3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ c ∈ C_rest \ C3, L0 c ≤ 2 * (C_rest \ C3).card := by
      calc _ ≤ ∑ _c ∈ C_rest \ C3, 2 := sum_le_sum fun c hc => by
              have hle3 := (mem_filter.mp (mem_sdiff.mp hc).1).2
              have hne3 : L0 c ≠ 3 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, h⟩)
              omega
        _ = 2 * (C_rest \ C3).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hcard : C3.card + (C_rest \ C3).card = 3 := by
      rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]; omega
    change 2 ≤ C3.card; omega
  obtain ⟨c3a, hc3a⟩ := card_pos.mp (by omega : 0 < (C_rest.filter fun c => L0 c = 3).card)
  obtain ⟨c3b, hc3b⟩ := card_pos.mp (by rw [card_erase_of_mem hc3a]; omega : 0 < ((C_rest.filter fun c => L0 c = 3).erase c3a).card)
  have hc3ab_ne : c3a ≠ c3b := (mem_erase.mp hc3b).1.symm
  have hc3a_R : c3a ∈ C_rest := (mem_filter.mp hc3a).1
  have hc3b_R : c3b ∈ C_rest := (mem_filter.mp (mem_of_mem_erase hc3b)).1
  have hA3a_N1 : A c3a = N1 := eq_of_subset_of_card_le (hCrest_sub_N1 c3a hc3a_R)
    (by rw [hload c3a, (mem_filter.mp hc3a).2]; omega)
  have hA3b_N1 : A c3b = N1 := eq_of_subset_of_card_le (hCrest_sub_N1 c3b hc3b_R)
    (by rw [hload c3b, (mem_filter.mp (mem_of_mem_erase hc3b)).2]; omega)
  -- By hFinter c3a c3b, ∃ c_3 ∈ {c3a, c3b}, ∃ v ∈ N2, c_3 ∉ forbid v!
  have hex_c3_v : ∃ c_3 ∈ ({c3a, c3b} : Finset (Fin m)), ∃ v ∈ N2, c_3 ∉ forbid v := by
    by_contra hno; push Not at hno
    have hsub : N2 ⊆ P.filter fun v => c3a ∈ forbid v ∧ c3b ∈ forbid v := fun v hv =>
      mem_filter.mpr ⟨hP_un ▸ mem_union_right _ hv, hno c3a (mem_insert_self _ _) v hv,
        hno c3b (mem_insert_of_mem (mem_singleton_self _)) v hv⟩
    have := card_le_card hsub; have := hFinter c3a c3b hc3ab_ne; omega
  obtain ⟨c_3, hc3_pair, v, hvN2, hc3_notf_v⟩ := hex_c3_v
  have hc3_R : c_3 ∈ C_rest := by
    rcases mem_insert.mp hc3_pair with rfl | h2
    · exact hc3a_R
    · rw [mem_singleton.mp h2]; exact hc3b_R
  have hc3_A_N1 : A c_3 = N1 := by
    rcases mem_insert.mp hc3_pair with rfl | h2
    · exact hA3a_N1
    · rw [mem_singleton.mp h2]; exact hA3b_N1
  have hc4_ne_c3 : c4 ≠ c_3 := fun h => disjoint_left.mp hC4_C_rest_disj hc4_C4 (h ▸ hc3_R)
  have hvu_ne : v ≠ u := fun h => disjoint_left.mp hP_disj huN1 (h ▸ hvN2)
  have hv_c4 : c4 ∈ Sch v := hN2_Sch v hvN2 ▸ hc4_C4
  have hv_not_c3 : c_3 ∉ Sch v := fun hm => disjoint_left.mp hC4_C_rest_disj (hN2_Sch v hvN2 ▸ hm) hc3_R
  have hu_c3 : c_3 ∈ Sch u := (mem_filter.mp (by rw [hc3_A_N1]; exact huN1 : u ∈ A c_3)).2
  -- Swap (v : c4 -> c_3, u : c_3 -> c4)!
  let Sch' := swap2 Sch v u c4 c_3
  let A' : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch' x
  obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
    swap2_props Sch forbid v u hvu_ne c4 c_3 hc4_ne_c3 hv_c4 hv_not_c3 hc3_notf_v hu_c3 hu_not_c4 hu_notf_c4 hSch_d
  have hbad4' : stage2Load4Bad N1 L0 Sch' = 0 := by
    rw [stage2Load4Bad, card_eq_zero]; ext c
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro hc4' hdisj
    have hcC4' : c ∈ C4 := mem_filter.mpr ⟨mem_univ c, hc4'⟩
    by_cases hceq : c = c4
    · subst hceq
      have hu_in : u ∈ Finset.univ.filter fun x => c ∈ Sch' x := by
        rw [hA'_eq c, if_pos rfl]; exact mem_insert_self _ _
      exact disjoint_left.mp hdisj hu_in huN1
    · have hAc : (Finset.univ.filter fun x => c ∈ Sch' x) = A c := by
        rw [hA'_eq c, if_neg hceq, if_neg (fun h : c = c_3 => disjoint_left.mp hC4_C_rest_disj hcC4' (h ▸ hc3_R))]
      rw [hAc] at hdisj
      obtain ⟨w, hw⟩ := hC4_meets_N1 c hcC4'
      exact disjoint_left.mp hdisj (mem_inter.mp hw).1 (mem_inter.mp hw).2
  -- All of C_rest still peels under (tight2, A') (each c ∈ C_rest has A' c ⊆ insert v N1, |N1 \ tight2| = 1)!
  have hpeel_Crest' : IsPeelClosed tight2 A' C_rest := peel_of_all_le2 tight2 A' C_rest fun c hcR => by
    have hN1_t : (N1 \ tight2).card = 1 := by rw [card_sdiff_of_subset ht_sub_N1]; omega
    by_cases hcc3 : c = c_3
    · subst hcc3
      have hsub : A' c \ tight2 ⊆ insert v (N1 \ tight2) := fun x hx => by
        have h1 := mem_sdiff.mp hx
        have h2 : x ∈ A' c := h1.1
        dsimp only [A'] at h2; rw [hA'_eq c, if_neg hc4_ne_c3.symm, if_pos rfl] at h2
        rcases mem_insert.mp h2 with rfl | h3
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hCrest_sub_N1 c hcR (mem_of_mem_erase h3), h1.2⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have hAc : A' c = A c := by
        dsimp only [A']; rw [hA'_eq c, if_neg (fun h : c = c4 => disjoint_left.mp hC4_C_rest_disj (h.symm ▸ hc4_C4) hcR), if_neg hcc3]
      rw [hAc]
      have hsub : A c \ tight2 ⊆ N1 \ tight2 := sdiff_subset_sdiff (hCrest_sub_N1 c hcR) Subset.rfl
      exact (card_le_card hsub).trans (by omega)
  have hmax' : stage2MaxPeel L0 tight2 Sch' = C_rest.card := by
    have hle : stage2MaxPeel L0 tight2 Sch' ≤ C_rest.card := by
      obtain ⟨U', hU'sub, _, hU'card⟩ := exists_maxPeel_witness L0 tight2 Sch'
      rw [← hU'card]; exact card_le_card hU'sub
    have hge : C_rest.card ≤ stage2MaxPeel L0 tight2 Sch' :=
      le_stage2MaxPeel L0 tight2 Sch' C_rest Subset.rfl hpeel_Crest'
    omega
  -- And stage2BadC4Pair' = 0 because ((P \ tight2).filter (Sch' x ⊆ C4)) ⊆ N2.erase v (card = 2 < 3)!
  have hbad_pair' : stage2BadC4Pair P L0 tight2 Sch' = 0 := by
    dsimp only [stage2BadC4Pair]
    rw [if_neg]
    rintro ⟨_, hge3⟩
    change 3 ≤ ((P \ tight2).filter fun x => Sch' x ⊆ C4).card at hge3
    have hsub : ((P \ tight2).filter fun x => Sch' x ⊆ C4) ⊆ N2.erase v := fun x hx => by
      have h1 := mem_filter.mp hx; have h2 := mem_sdiff.mp h1.1
      have hxN2 : x ∈ N2 := by
        rcases mem_union.mp (hP_un ▸ h2.1) with hx1 | hx2
        · exfalso
          have h4 : (Sch' x).card = 4 := by rw [hcard' x, hSch_c x, if_pos hx1, if_neg h2.2]
          have hle2 := card_le_card h1.2; omega
        · exact hx2
      have hxv : x ≠ v := fun heq => by
        subst heq
        have hc3_in : c_3 ∈ Sch' x := by dsimp only [Sch', swap2]; rw [if_pos rfl]; exact mem_insert_self _ _
        exact disjoint_left.mp hC4_C_rest_disj (h1.2 hc3_in) hc3_R
      exact mem_erase.mpr ⟨hxv, hxN2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hvN2] at this; omega
  have hE := hmin tight2 Sch'
    ⟨ht_sub, ht_card, fun x => (hcard' x).trans (hSch_c x), hdisj', fun c => (hload' c).trans (hload c)⟩
  dsimp only [stage2Energy] at hE
  rw [hload4_0, hbad4', hpeel_full, hmax', hbad_eq1, hbad_pair'] at hE
  omega

/-- Helper for `C4.card = 3` (`m = 5`, `N1 = 3`, `N2 = 3`, `tight2 ⊆ N1`, `loads = (4, 4, 4, 3, 1)`):
If NOT all three load-4 colors contain all of `N1`, then there is an ordering `ord : Fin 5 ≃ Fin 5`
satisfying the exact staircase score condition (`score t v = (if v ∈ N1 then 5 else 3) - pf t v`)! -/
private lemma stage2_C4_three_ord_of_not_all_N1
    (P N1 N2 tight2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (hN1_3 : N1.card = 3) (hN2_3 : N2.card = 3)
    (ht_sub_N1 : tight2 ⊆ N1) (ht_eq2 : tight2.card = 2)
    (Sch : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ x, (Sch x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
      else 0)
    (c4_0 c4_1 c4_2 c_3 c_lo : Fin 5)
    (hdist : ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)).card = 5)
    (hL4_0 : (Finset.univ.filter fun x => c4_0 ∈ Sch x).card = 4)
    (hL4_1 : (Finset.univ.filter fun x => c4_1 ∈ Sch x).card = 4)
    (hL4_2 : (Finset.univ.filter fun x => c4_2 ∈ Sch x).card = 4)
    (hL3 : (Finset.univ.filter fun x => c_3 ∈ Sch x).card = 3)
    (hL1 : (Finset.univ.filter fun x => c_lo ∈ Sch x).card = 1)
    (hnot_all : ¬ (N1 ⊆ (Finset.univ.filter fun x => c4_0 ∈ Sch x) ∧
                   N1 ⊆ (Finset.univ.filter fun x => c4_1 ∈ Sch x) ∧
                   N1 ⊆ (Finset.univ.filter fun x => c4_2 ∈ Sch x))) :
    ∃ ord : Fin 5 ≃ Fin 5,
      ∀ (t : Fin 5) (b : ℕ),
        ((Finset.univ.filter fun x => ord t ∈ Sch x).filter fun v =>
          (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b := by
  let A : Fin 5 → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch x
  change (A c4_0).card = 4 at hL4_0
  change (A c4_1).card = 4 at hL4_1
  change (A c4_2).card = 4 at hL4_2
  change (A c_3).card = 3 at hL3
  change (A c_lo).card = 1 at hL1
  change ¬ (N1 ⊆ A c4_0 ∧ N1 ⊆ A c4_1 ∧ N1 ⊆ A c4_2) at hnot_all
  have hA_sub_P : ∀ c : Fin 5, A c ⊆ P := fun c v hv => by
    have hpos : 0 < (Sch v).card := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
    by_contra hnotP
    rw [hSch_c v, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
      if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos; omega
  have hA_part : ∀ c : Fin 5, (A c ∩ N1).card + (A c ∩ N2).card = (A c).card := fun c => by
    have hdisj : Disjoint (A c ∩ N1) (A c ∩ N2) := hP_disj.mono inter_subset_right inter_subset_right
    have hun : (A c ∩ N1) ∪ (A c ∩ N2) = A c := by
      ext v; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hv =>
        (mem_union.mp (hP_un ▸ hA_sub_P c hv)).elim (fun h1 => Or.inl ⟨hv, h1⟩) (fun h2 => Or.inr ⟨hv, h2⟩)⟩
    rw [← card_union_of_disjoint hdisj, hun]
  have hall_univ : ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)) = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
  have hpair_ne : c4_0 ≠ c4_1 ∧ c4_0 ≠ c4_2 ∧ c4_0 ≠ c_3 ∧ c4_0 ≠ c_lo ∧
      c4_1 ≠ c4_2 ∧ c4_1 ≠ c_3 ∧ c4_1 ≠ c_lo ∧ c4_2 ≠ c_3 ∧ c4_2 ≠ c_lo ∧ c_3 ≠ c_lo := by
    have h1 := card_insert_le c4_0 {c4_1, c4_2, c_3, c_lo}
    have h2 := card_insert_le c4_1 {c4_2, c_3, c_lo}
    have h3 := card_insert_le c4_2 {c_3, c_lo}
    have h4 := card_insert_le c_3 {c_lo}
    have h5 : ({c_lo} : Finset (Fin 5)).card = 1 := card_singleton _
    have hnot0 : c4_0 ∉ ({c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)) := fun hm => by
      rw [insert_eq_of_mem hm] at hdist; omega
    have hnot1 : c4_1 ∉ ({c4_2, c_3, c_lo} : Finset (Fin 5)) := fun hm => by
      rw [insert_eq_of_mem hm] at hdist
      have := card_insert_le c4_0 {c4_2, c_3, c_lo}; omega
    have hnot2 : c4_2 ∉ ({c_3, c_lo} : Finset (Fin 5)) := fun hm => by
      rw [insert_eq_of_mem hm] at hdist
      have := card_insert_le c4_0 {c4_1, c_3, c_lo}
      have := card_insert_le c4_1 {c_3, c_lo}; omega
    have hnot3 : c_3 ∉ ({c_lo} : Finset (Fin 5)) := fun hm => by
      rw [insert_eq_of_mem hm] at hdist
      have := card_insert_le c4_0 {c4_1, c4_2, c_lo}
      have := card_insert_le c4_1 {c4_2, c_lo}
      have := card_insert_le c4_2 {c_lo}; omega
    simp only [mem_insert, mem_singleton, not_or] at hnot0 hnot1 hnot2 hnot3
    exact ⟨hnot0.1, hnot0.2.1, hnot0.2.2.1, hnot0.2.2.2, hnot1.1, hnot1.2.1, hnot1.2.2, hnot2.1, hnot2.2, hnot3⟩
  -- Sum of |A c ∩ N2| over all 5 colors = 6 (each w ∈ N2 has w ∉ tight2, so (Sch w).card = 2)
  have hsum_N2 : (A c4_0 ∩ N2).card + (A c4_1 ∩ N2).card + (A c4_2 ∩ N2).card +
      (A c_3 ∩ N2).card + (A c_lo ∩ N2).card = 6 := by
    have hsum_all : ∑ c : Fin 5, (A c ∩ N2).card = 6 := by
      calc ∑ c : Fin 5, (A c ∩ N2).card
          = ∑ c : Fin 5, ∑ v ∈ N2, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by
              rw [← card_filter]; congr 1; ext v; simp [A, and_comm]
        _ = ∑ v ∈ N2, ∑ c : Fin 5, if c ∈ Sch v then 1 else 0 := sum_comm
        _ = ∑ v ∈ N2, (Sch v).card := sum_congr rfl fun v _ => by
              rw [← card_filter]; congr 1; ext c; simp
        _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
              have hnot : v ∉ tight2 := fun hm => disjoint_right.mp hP_disj hv (ht_sub_N1 hm)
              rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv, if_neg hnot]
        _ = 6 := by rw [sum_const, smul_eq_mul, hN2_3]
    rw [← hall_univ, sum_insert (by simp [hpair_ne]), sum_insert (by simp [hpair_ne]),
      sum_insert (by simp [hpair_ne]), sum_pair hpair_ne.2.2.2.2.2.2.2.2.2] at hsum_all
    omega
  -- Helper: build Fin 5 ≃ Fin 5 from 5 distinct colors
  have mkOrd : ∀ (d0 d1 d2 d3 d4 : Fin 5), ({d0, d1, d2, d3, d4} : Finset (Fin 5)).card = 5 →
      ∃ ord : Fin 5 ≃ Fin 5, ord 0 = d0 ∧ ord 1 = d1 ∧ ord 2 = d2 ∧ ord 3 = d3 ∧ ord 4 = d4 := by
    intro d0 d1 d2 d3 d4 h5
    let f : Fin 5 → Fin 5 := fun i =>
      if i.1 = 0 then d0 else if i.1 = 1 then d1 else if i.1 = 2 then d2 else if i.1 = 3 then d3 else d4
    have hf_surj : Finset.univ.image f = {d0, d1, d2, d3, d4} := by
      ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
    have hf_inj : Function.Injective f := by
      have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 5)).card := by
        rw [hf_surj, h5, card_univ, Fintype.card_fin]
      exact fun a b hab => (card_image_iff.mp hcard_img) (mem_univ a) (mem_univ b) hab
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), rfl, rfl, rfl, rfl, rfl⟩
  -- Helper: check score bound for a single slot t with |B| <= 4!
  have check_slot_4 : ∀ (ord : Fin 5 ≃ Fin 5) (t : Fin 5),
      (A (ord t)).card = 4 →
      (∀ v ∈ A (ord t), 2 ≤ (if v ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card) →
      ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 2).card ≤ 2 →
      (∃ u ∈ A (ord t), 4 ≤ (if u ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch u).card) →
      ∀ b : ℕ, ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b := by
    intro ord t h4 hge2 hle2 ⟨u, hu, hu4⟩ b
    by_cases hb1 : b ≤ 1
    · have hem : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hv; have := hge2 v hv; omega
      rw [hem, card_empty]; omega
    · by_cases hb2 : b = 2
      · subst hb2; exact hle2
      · by_cases hb3 : b = 3
        · subst hb3
          have hsub : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
              (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 3) ⊆ (A (ord t)).erase u :=
            fun v hv => mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hv).2; rw [heq] at this; omega, (mem_filter.mp hv).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu, h4])
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
  -- Universal lower bound: for ANY ord, t, v ∈ A (ord t), score >= 2!
  have hscore_ge2 : ∀ (ord : Fin 5 ≃ Fin 5) (t : Fin 5), ∀ v ∈ A (ord t),
      2 ≤ (if v ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
    intro ord t v hv
    have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).image ord ⊆ (Sch v).erase (ord t) := by
      intro c hc; obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
      have h1 := (mem_filter.mp ht').2
      exact mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val (ord.injective heq); omega, h1.2⟩
    have hpf_le : (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ (Sch v).card - 1 := by
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ ord.injective, card_erase_of_mem (mem_filter.mp hv).2] at h1
      exact h1
    rcases mem_union.mp (hP_un ▸ hA_sub_P (ord t) hv) with hv1 | hv2
    · rw [if_pos hv1]; have h4 : (Sch v).card ≤ 4 := by rw [hSch_c v, if_pos hv1]; split_ifs <;> omega
      omega
    · rw [if_neg (disjoint_right.mp hP_disj hv2)]
      have h2 : (Sch v).card ≤ 2 := by
        rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2]; split_ifs <;> omega
      omega
  -- Sort (c4_0, c4_1, c4_2) into (p0, p1, p2) with |A p0 ∩ N1| <= |A p1 ∩ N1| <= |A p2 ∩ N1|
  -- AND if all three have |A p_i ∩ N1| = 2, ensure A p0 ∩ N1 ≠ A p2 ∩ N1!
  have hex_sorted : ∃ p0 p1 p2 : Fin 5,
      ({p0, p1, p2} : Finset (Fin 5)) = {c4_0, c4_1, c4_2} ∧
      (A p0).card = 4 ∧ (A p1).card = 4 ∧ (A p2).card = 4 ∧
      (A p0 ∩ N1).card ≤ (A p1 ∩ N1).card ∧ (A p1 ∩ N1).card ≤ (A p2 ∩ N1).card ∧
      (A p1 ∩ N2).card ≤ 2 ∧ (A p2 ∩ N2).card ≤ 2 ∧
      ((A p0 ∩ N1).card ≤ 2) ∧
      ∃ u ∈ A p2 ∩ N1, u ∉ A p0 := by
    -- First sort the 3 elements by |A c ∩ N1|
    have hsort3 : ∀ a b c : Fin 5, ∃ x y z : Fin 5,
        ({x, y, z} : Finset (Fin 5)) = {a, b, c} ∧
        (A x ∩ N1).card ≤ (A y ∩ N1).card ∧ (A y ∩ N1).card ≤ (A z ∩ N1).card := by
      intro a b c
      by_cases h1 : (A a ∩ N1).card ≤ (A b ∩ N1).card
      · by_cases h2 : (A b ∩ N1).card ≤ (A c ∩ N1).card
        · exact ⟨a, b, c, rfl, h1, h2⟩
        · by_cases h3 : (A a ∩ N1).card ≤ (A c ∩ N1).card
          · exact ⟨a, c, b, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h3, by omega⟩
          · exact ⟨c, a, b, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, by omega, h1⟩
      · by_cases h2 : (A a ∩ N1).card ≤ (A c ∩ N1).card
        · exact ⟨b, a, c, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, by omega, h2⟩
        · by_cases h3 : (A b ∩ N1).card ≤ (A c ∩ N1).card
          · exact ⟨b, c, a, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, h3, by omega⟩
          · exact ⟨c, b, a, by ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩, by omega, by omega⟩
    obtain ⟨q0, q1, q2, hq_eq, hq01, hq12⟩ := hsort3 c4_0 c4_1 c4_2
    have hq_L4 : ∀ c ∈ ({q0, q1, q2} : Finset (Fin 5)), (A c).card = 4 := fun c hc => by
      rw [hq_eq] at hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
    have hq0_4 := hq_L4 q0 (mem_insert_self _ _)
    have hq1_4 := hq_L4 q1 (mem_insert_of_mem (mem_insert_self _ _))
    have hq2_4 := hq_L4 q2 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hq_N2_sum : (A q0 ∩ N2).card + (A q1 ∩ N2).card + (A q2 ∩ N2).card ≤ 6 := by
      have hcard3 : ({q0, q1, q2} : Finset (Fin 5)).card = 3 := by
        rw [hq_eq, card_insert_of_notMem (by simp [hpair_ne]), card_pair hpair_ne.2.2.2.2.1]
      have hsub : ({q0, q1, q2} : Finset (Fin 5)) = {c4_0, c4_1, c4_2} := hq_eq
      have hsum_eq : ∑ c ∈ ({q0, q1, q2} : Finset (Fin 5)), (A c ∩ N2).card =
          (A c4_0 ∩ N2).card + (A c4_1 ∩ N2).card + (A c4_2 ∩ N2).card := by
        rw [hsub, sum_insert (by simp [hpair_ne]), sum_pair hpair_ne.2.2.2.2.1]; omega
      have hq_ne : q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 := by
        have h1 := card_insert_le q0 {q1, q2}; have h2 := card_insert_le q1 {q2}; have h3 : ({q2} : Finset (Fin 5)).card = 1 := card_singleton _
        have hn0 : q0 ∉ ({q1, q2} : Finset (Fin 5)) := fun hm => by rw [insert_eq_of_mem hm] at hcard3; omega
        have hn1 : q1 ∉ ({q2} : Finset (Fin 5)) := fun hm => by
          rw [insert_eq_of_mem hm] at hcard3; have := card_insert_le q0 {q2}; omega
        simp only [mem_insert, mem_singleton, not_or] at hn0 hn1; exact ⟨hn0.1, hn0.2, hn1⟩
      rw [sum_insert (by simp [hq_ne]), sum_pair hq_ne.2.2] at hsum_eq
      omega
    have hq0_N2_ge1 : 1 ≤ (A q0 ∩ N2).card := by have := hA_part q0; have := card_le_card (inter_subset_right (s₁ := A q0) (s₂ := N1)); omega
    have hq1_N2_ge1 : 1 ≤ (A q1 ∩ N2).card := by have := hA_part q1; have := card_le_card (inter_subset_right (s₁ := A q1) (s₂ := N1)); omega
    have hq2_N2_ge1 : 1 ≤ (A q2 ∩ N2).card := by have := hA_part q2; have := card_le_card (inter_subset_right (s₁ := A q2) (s₂ := N1)); omega
    have hq0_N1_le2 : (A q0 ∩ N1).card ≤ 2 := by
      by_contra hgt
      have h3_0 : (A q0 ∩ N1).card = 3 := by have := card_le_card (inter_subset_right (s₁ := A q0) (s₂ := N1)); omega
      have h3_1 : (A q1 ∩ N1).card = 3 := by have := card_le_card (inter_subset_right (s₁ := A q1) (s₂ := N1)); omega
      have h3_2 : (A q2 ∩ N1).card = 3 := by have := card_le_card (inter_subset_right (s₁ := A q2) (s₂ := N1)); omega
      have hall_q : ∀ c ∈ ({q0, q1, q2} : Finset (Fin 5)), N1 ⊆ A c := fun c hc => by
        have h3c : (A c ∩ N1).card = 3 := by
          simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> assumption
        have heq : A c ∩ N1 = N1 := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact heq ▸ inter_subset_left
      exact hnot_all ⟨hall_q c4_0 (hq_eq.symm ▸ mem_insert_self _ _),
        hall_q c4_1 (hq_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)),
        hall_q c4_2 (hq_eq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
    have hq1_N2_le2 : (A q1 ∩ N2).card ≤ 2 := by have := hA_part q0; have := hA_part q1; have := hA_part q2; omega
    have hq2_N2_le2 : (A q2 ∩ N2).card ≤ 2 := by have := hA_part q0; have := hA_part q1; have := hA_part q2; omega
    by_cases hlt : (A q0 ∩ N1).card < (A q2 ∩ N1).card
    · have hex : ((A q2 ∩ N1) \ (A q0 ∩ N1)).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        have := card_le_card hem; omega
      obtain ⟨u, hu⟩ := hex
      exact ⟨q0, q1, q2, hq_eq, hq0_4, hq1_4, hq2_4, hq01, hq12, hq1_N2_le2, hq2_N2_le2, hq0_N1_le2,
        u, (mem_sdiff.mp hu).1, fun hm => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨hm, (mem_inter.mp (mem_sdiff.mp hu).1).2⟩)⟩
    · -- All three have equal |A q_i ∩ N1| = 2! Since every u ∈ N1 has (Sch u).card >= 3, they cannot all have the same A q_i ∩ N1!
      have heq_all2 : (A q0 ∩ N1).card = 2 ∧ (A q1 ∩ N1).card = 2 ∧ (A q2 ∩ N1).card = 2 := by
        have := hA_part q0; have := hA_part q1; have := hA_part q2; omega
      have hnot_same : ¬ (A q0 ∩ N1 = A q1 ∩ N1 ∧ A q0 ∩ N1 = A q2 ∩ N1) := by
        rintro ⟨heq1, heq2⟩
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_sdiff_of_subset inter_subset_right]; omega : 0 < (N1 \ (A q0 ∩ N1)).card)
        have huN1 : u ∈ N1 := (mem_sdiff.mp hu).1
        have hunot0 : u ∉ A q0 := fun hm => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨hm, huN1⟩)
        have hunot1 : u ∉ A q1 := fun hm => (mem_sdiff.mp hu).2 (heq1 ▸ mem_inter.mpr ⟨hm, huN1⟩)
        have hunot2 : u ∉ A q2 := fun hm => (mem_sdiff.mp hu).2 (heq2 ▸ mem_inter.mpr ⟨hm, huN1⟩)
        have hsub : Sch u ⊆ {c_3, c_lo} := fun c hc => by
          by_contra hnot
          have hc_in : c ∈ ({q0, q1, q2} : Finset (Fin 5)) := by
            have hmem : c ∈ ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)) := hall_univ.symm ▸ mem_univ c
            rw [hq_eq]
            simp only [mem_insert, mem_singleton] at hmem hnot ⊢
            rcases hmem with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
          simp only [mem_insert, mem_singleton] at hc_in
          rcases hc_in with rfl | rfl | rfl
          · exact hunot0 (mem_filter.mpr ⟨mem_univ u, hc⟩)
          · exact hunot1 (mem_filter.mpr ⟨mem_univ u, hc⟩)
          · exact hunot2 (mem_filter.mpr ⟨mem_univ u, hc⟩)
        have hle2 := (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
        have hge3 : 3 ≤ (Sch u).card := by rw [hSch_c u, if_pos huN1]; split_ifs <;> omega
        omega
      by_cases hne02 : A q0 ∩ N1 ≠ A q2 ∩ N1
      · have hex : ((A q2 ∩ N1) \ (A q0 ∩ N1)).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
          exact hne02 (eq_of_subset_of_card_le hem (by omega)).symm
        obtain ⟨u, hu⟩ := hex
        exact ⟨q0, q1, q2, hq_eq, hq0_4, hq1_4, hq2_4, hq01, hq12, hq1_N2_le2, hq2_N2_le2, hq0_N1_le2,
          u, (mem_sdiff.mp hu).1, fun hm => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨hm, (mem_inter.mp (mem_sdiff.mp hu).1).2⟩)⟩
      · push Not at hne02
        have hne01 : A q0 ∩ N1 ≠ A q1 ∩ N1 := fun h => hnot_same ⟨h, hne02⟩
        have hex : ((A q1 ∩ N1) \ (A q0 ∩ N1)).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
          exact hne01 (eq_of_subset_of_card_le hem (by omega)).symm
        obtain ⟨u, hu⟩ := hex
        exact ⟨q0, q2, q1, by
            rw [← hq_eq]; ext w; simp only [mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩,
          hq0_4, hq2_4, hq1_4, by omega, by omega,
          hq2_N2_le2, hq1_N2_le2, hq0_N1_le2,
          u, (mem_sdiff.mp hu).1, fun hm => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨hm, (mem_inter.mp (mem_sdiff.mp hu).1).2⟩)⟩
  obtain ⟨p0, p1, p2, hp_eq, hp0_4, hp1_4, hp2_4, hp01, hp12, hp1_N2, hp2_N2, hp0_N1, u_star, hu_star_mem, hu_star_not0⟩ := hex_sorted
  have h5_perm : ({p0, p1, p2, c_3, c_lo} : Finset (Fin 5)).card = 5 := by
    have heq : ({p0, p1, p2, c_3, c_lo} : Finset (Fin 5)) = {c4_0, c4_1, c4_2, c_3, c_lo} := by
      ext w
      have h1 : w ∈ ({p0, p1, p2} : Finset (Fin 5)) ↔ w ∈ ({c4_0, c4_1, c4_2} : Finset (Fin 5)) := by rw [hp_eq]
      simp only [mem_insert, mem_singleton] at h1 ⊢
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · rcases h1.mp (Or.inl rfl) with rfl | rfl | rfl <;> simp
        · rcases h1.mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp
        · rcases h1.mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp
        · simp
        · simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · rcases h1.mpr (Or.inl rfl) with rfl | rfl | rfl <;> simp
        · rcases h1.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp
        · rcases h1.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp
        · simp
        · simp
    rw [heq]; exact hdist
  by_cases hA3_hit : (A c_3 ∩ (tight2 ∪ A c_lo)).Nonempty
  · -- Subcase A1: ord = [p0, p1, p2, c_3, c_lo]!
    obtain ⟨ord, ho0, ho1, ho2, ho3, ho4⟩ := mkOrd p0 p1 p2 c_3 c_lo h5_perm
    refine ⟨ord, fun t b => ?_⟩
    fin_cases t <;> dsimp only
    · -- t = 0: ord 0 = p0, pf = 0!
      have hpf0 : ∀ v, (Finset.univ.filter fun t' : Fin 5 => t'.1 < (0 : Fin 5).1 ∧ ord t' ∈ Sch v).card = 0 := fun v => by
        rw [card_eq_zero]; ext t'; simp
      obtain ⟨u0, hu0⟩ := card_pos.mp (by have := hA_part p0; have := card_le_card (inter_subset_right (s₁ := A p0) (s₂ := N2)); omega : 0 < (A p0 ∩ N1).card)
      refine check_slot_4 ord 0 (by rw [ho0]; exact hp0_4) (hscore_ge2 ord 0) ?_ ?_ b
      · have hem : ((A (ord 0)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (0 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro _; rw [hpf0 v]; split_ifs <;> omega
        rw [hem, card_empty]; omega
      · exact ⟨u0, ho0.symm ▸ (mem_inter.mp hu0).1, by rw [if_pos (mem_inter.mp hu0).2, hpf0 u0]; omega⟩
    · -- t = 1: ord 1 = p1, |A p1 ∩ N2| <= 2, |A p1 ∩ N1| >= 1, pf <= 1!
      have hpf_le1 : ∀ v, (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 1 := fun v => by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v) ⊆ {0} := fun t' ht' => by
          have := (mem_filter.mp ht').2.1; exact mem_singleton.mpr (Fin.ext (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton])
      obtain ⟨u1, hu1⟩ := card_pos.mp (by have := hA_part p1; omega : 0 < (A p1 ∩ N1).card)
      refine check_slot_4 ord 1 (by rw [ho1]; exact hp1_4) (hscore_ge2 ord 1) ?_ ?_ b
      · have hsub : ((A (ord 1)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆ A p1 ∩ N2 := fun v hv => by
          have h1 := mem_filter.mp hv
          have hvP := hA_sub_P (ord 1) h1.1
          rcases mem_union.mp (hP_un ▸ hvP) with hv1 | hv2
          · exfalso; have := hpf_le1 v; rw [if_pos hv1] at h1; omega
          · exact mem_inter.mpr ⟨ho1 ▸ h1.1, hv2⟩
        exact (card_le_card hsub).trans hp1_N2
      · exact ⟨u1, ho1.symm ▸ (mem_inter.mp hu1).1, by rw [if_pos (mem_inter.mp hu1).2]; have := hpf_le1 u1; omega⟩
    · -- t = 2: ord 2 = p2, |A p2 ∩ N2| <= 2, u_star ∈ A p2 ∩ N1 \ A p0 => pf 2 u_star <= 1 => score >= 4!
      have hpf_le2 : ∀ v, (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2 := fun v => by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v) ⊆ {0, 1} := fun t' ht' => by
          have := (mem_filter.mp ht').2.1
          simp only [mem_insert, mem_singleton]; by_cases h0 : t'.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by omega))
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
      have hpf_ustar : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch u_star).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch u_star) ⊆ {1} := fun t' ht' => by
          have h1 := (mem_filter.mp ht').2
          by_cases h0 : t'.1 = 0
          · exfalso
            have ht0 : t' = 0 := Fin.ext h0
            rw [ht0, ho0] at h1
            exact hu_star_not0 (mem_filter.mpr ⟨mem_univ u_star, h1.2⟩)
          · exact mem_singleton.mpr (Fin.ext (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton])
      refine check_slot_4 ord 2 (by rw [ho2]; exact hp2_4) (hscore_ge2 ord 2) ?_ ?_ b
      · have hsub : ((A (ord 2)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆ A p2 ∩ N2 := fun v hv => by
          have h1 := mem_filter.mp hv
          rcases mem_union.mp (hP_un ▸ hA_sub_P (ord 2) h1.1) with hv1 | hv2
          · exfalso; have := hpf_le2 v; rw [if_pos hv1] at h1; omega
          · exact mem_inter.mpr ⟨ho2 ▸ h1.1, hv2⟩
        exact (card_le_card hsub).trans hp2_N2
      · exact ⟨u_star, ho2.symm ▸ (mem_inter.mp hu_star_mem).1, by rw [if_pos (mem_inter.mp hu_star_mem).2]; omega⟩
    · -- t = 3: ord 3 = c_3 (size 3), ∃ v ∈ A c_3 ∩ (tight2 ∪ A c_lo) with score >= 3!
      obtain ⟨v3, hv3⟩ := hA3_hit
      have hv3_A3 : v3 ∈ A c_3 := (mem_inter.mp hv3).1
      have hv3_ge3 : 3 ≤ (if v3 ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v3).card := by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v3).image ord ⊆
            if v3 ∈ A c_lo then ((Sch v3).erase c_3).erase c_lo else (Sch v3).erase c_3 := by
          intro c hc; obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
          have h1 := (mem_filter.mp ht').2
          have hne3 : ord t' ≠ c_3 := fun heq => by
            have := congrArg Fin.val (ord.injective (heq.trans ho3.symm)); omega
          have hne4 : ord t' ≠ c_lo := fun heq => by
            have := congrArg Fin.val (ord.injective (heq.trans ho4.symm)); omega
          split_ifs
          · exact mem_erase.mpr ⟨hne4, mem_erase.mpr ⟨hne3, h1.2⟩⟩
          · exact mem_erase.mpr ⟨hne3, h1.2⟩
        have hpf_le := card_le_card hsub
        rw [card_image_of_injective _ ord.injective] at hpf_le
        rcases mem_union.mp (mem_inter.mp hv3).2 with hvt | hvlo
        · have hvN1 : v3 ∈ N1 := ht_sub_N1 hvt
          rw [if_pos hvN1]
          have h3 : (Sch v3).card = 3 := by rw [hSch_c v3, if_pos hvN1, if_pos hvt]
          split_ifs at hpf_le with hlo
          · rw [card_erase_of_mem (mem_erase.mpr ⟨hpair_ne.2.2.2.2.2.2.2.2.2.symm, (mem_filter.mp hlo).2⟩),
              card_erase_of_mem (mem_filter.mp hv3_A3).2] at hpf_le; omega
          · rw [card_erase_of_mem (mem_filter.mp hv3_A3).2] at hpf_le; omega
        · rw [if_pos hvlo] at hpf_le
          rw [card_erase_of_mem (mem_erase.mpr ⟨hpair_ne.2.2.2.2.2.2.2.2.2.symm, (mem_filter.mp hvlo).2⟩),
            card_erase_of_mem (mem_filter.mp hv3_A3).2] at hpf_le
          rcases mem_union.mp (hP_un ▸ hA_sub_P c_3 hv3_A3) with hv1 | hv2
          · rw [if_pos hv1]; have h4 : (Sch v3).card ≤ 4 := by rw [hSch_c v3, if_pos hv1]; split_ifs <;> omega
            omega
          · rw [if_neg (disjoint_right.mp hP_disj hv2)]
            have h2 : (Sch v3).card ≤ 2 := by rw [hSch_c v3, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2]; split_ifs <;> omega
            omega
      change ((A (ord 3)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b
      by_cases hb1 : b ≤ 1
      · have hem : ((A (ord 3)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hscore_ge2 ord 3 v hv; omega
        rw [hem, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          have hsub : ((A (ord 3)).filter fun v => (if v ∈ N1 then 5 else 3) -
              (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆ (A (ord 3)).erase v3 :=
            fun v hv => mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp hv).2; rw [heq] at this; omega, (mem_filter.mp hv).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (ho3.symm ▸ hv3_A3), ho3, hL3])
        · exact (card_le_card (filter_subset _ _)).trans (by rw [ho3, hL3]; omega)
    · -- t = 4: ord 4 = c_lo (size 1), score >= 2!
      change ((A (ord 4)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < (4 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b
      by_cases hb1 : b ≤ 1
      · have hem : ((A (ord 4)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (4 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hscore_ge2 ord 4 v hv; omega
        rw [hem, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans (by rw [ho4, hL1]; omega)
  · -- Subcase A2: A c_3 ∩ (tight2 ∪ A c_lo) = ∅!
    -- Then A c_3 ⊆ (N1 \ tight2) ∪ N2 (size 4), so |A c_3 ∩ N2| >= 2, forcing
    -- |A p0 ∩ N1| = 2, |A p1 ∩ N1| = 3, |A p2 ∩ N1| = 3, |A p0 ∩ N2| = 2, |A p1 ∩ N2| = 1, |A p2 ∩ N2| = 1,
    -- AND the missing N1-vertex u1 of A p0 is in tight2 (so u1 ∉ A c_3 and u1 ∉ A p0)!
    -- Use ord = [c_3, p0, p1, p2, c_lo]!
    rw [not_nonempty_iff_eq_empty] at hA3_hit
    have hA3_disj_t : Disjoint (A c_3) tight2 :=
      (disjoint_iff_inter_eq_empty.mpr hA3_hit).mono_right subset_union_left
    have hA3_disj_lo : Disjoint (A c_3) (A c_lo) :=
      (disjoint_iff_inter_eq_empty.mpr hA3_hit).mono_right subset_union_right
    have hA3_N1_le1 : (A c_3 ∩ N1).card ≤ 1 := by
      have hsub : A c_3 ∩ N1 ⊆ N1 \ tight2 := fun v hv =>
        mem_sdiff.mpr ⟨(mem_inter.mp hv).2, disjoint_left.mp hA3_disj_t (mem_inter.mp hv).1⟩
      exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset ht_sub_N1]; omega)
    have hA3_N2_ge2 : 2 ≤ (A c_3 ∩ N2).card := by have := hA_part c_3; omega
    have hp_N2_sum_le4 : (A p0 ∩ N2).card + (A p1 ∩ N2).card + (A p2 ∩ N2).card ≤ 4 := by
      have hcard3 : ({p0, p1, p2} : Finset (Fin 5)).card = 3 := by
        rw [hp_eq, card_insert_of_notMem (by simp [hpair_ne]), card_pair hpair_ne.2.2.2.2.1]
      have hp_ne : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
        have h1 := card_insert_le p0 {p1, p2}; have h2 := card_insert_le p1 {p2}; have h3 : ({p2} : Finset (Fin 5)).card = 1 := card_singleton _
        have hn0 : p0 ∉ ({p1, p2} : Finset (Fin 5)) := fun hm => by rw [insert_eq_of_mem hm] at hcard3; omega
        have hn1 : p1 ∉ ({p2} : Finset (Fin 5)) := fun hm => by
          rw [insert_eq_of_mem hm] at hcard3; have := card_insert_le p0 {p2}; omega
        simp only [mem_insert, mem_singleton, not_or] at hn0 hn1; exact ⟨hn0.1, hn0.2, hn1⟩
      have hsum_eq : (A p0 ∩ N2).card + (A p1 ∩ N2).card + (A p2 ∩ N2).card =
          (A c4_0 ∩ N2).card + (A c4_1 ∩ N2).card + (A c4_2 ∩ N2).card := by
        have h1 : ∑ c ∈ ({p0, p1, p2} : Finset (Fin 5)), (A c ∩ N2).card =
            ∑ c ∈ ({c4_0, c4_1, c4_2} : Finset (Fin 5)), (A c ∩ N2).card := by rw [hp_eq]
        rw [sum_insert (by simp [hp_ne]), sum_pair hp_ne.2.2,
          sum_insert (by simp [hpair_ne]), sum_pair hpair_ne.2.2.2.2.1] at h1; omega
      omega
    have hp0_N2_ge1 : 1 ≤ (A p0 ∩ N2).card := by have := hA_part p0; have := card_le_card (inter_subset_right (s₁ := A p0) (s₂ := N1)); omega
    have hp1_N2_ge1 : 1 ≤ (A p1 ∩ N2).card := by have := hA_part p1; have := card_le_card (inter_subset_right (s₁ := A p1) (s₂ := N1)); omega
    have hp2_N2_ge1 : 1 ≤ (A p2 ∩ N2).card := by have := hA_part p2; have := card_le_card (inter_subset_right (s₁ := A p2) (s₂ := N1)); omega
    have hp_exact : (A p0 ∩ N1).card = 2 ∧ (A p1 ∩ N1).card = 3 ∧ (A p2 ∩ N1).card = 3 ∧
        (A p0 ∩ N2).card = 2 ∧ (A p1 ∩ N2).card = 1 ∧ (A p2 ∩ N2).card = 1 := by
      have := hA_part p0; have := hA_part p1; have := hA_part p2
      have := card_le_card (inter_subset_right (s₁ := A p1) (s₂ := N1))
      have := card_le_card (inter_subset_right (s₁ := A p2) (s₂ := N1))
      omega
    have hp1_N1_sub : N1 ⊆ A p1 := (eq_of_subset_of_card_le (inter_subset_right (s₁ := A p1) (s₂ := N1)) (by omega)) ▸ inter_subset_left
    have hp2_N1_sub : N1 ⊆ A p2 := (eq_of_subset_of_card_le (inter_subset_right (s₁ := A p2) (s₂ := N1)) (by omega)) ▸ inter_subset_left
    -- Find u1 ∈ N1 \ A p0: must have u1 ∉ A c_3 (if u1 ∈ A c_3 then u1 ∈ N1 \ tight2, |Sch u1| = 4,
    -- u1 ∉ A p0 => Sch u1 = {p1, p2, c_3, c_lo} => u1 ∈ A c_3 ∩ A c_lo, contradiction!)
    obtain ⟨u1, hu1⟩ := card_pos.mp (by rw [card_sdiff_of_subset (inter_subset_right (s₁ := A p0) (s₂ := N1))]; omega : 0 < (N1 \ (A p0 ∩ N1)).card)
    have hu1_N1 : u1 ∈ N1 := (mem_sdiff.mp hu1).1
    have hu1_not_p0 : u1 ∉ A p0 := fun hm => (mem_sdiff.mp hu1).2 (mem_inter.mpr ⟨hm, hu1_N1⟩)
    have hu1_not_A3 : u1 ∉ A c_3 := by
      intro hm
      have hu1_not_t : u1 ∉ tight2 := disjoint_left.mp hA3_disj_t hm
      have hu1_card4 : (Sch u1).card = 4 := by rw [hSch_c u1, if_pos hu1_N1, if_neg hu1_not_t]
      have hsub : Sch u1 ⊆ Finset.univ.erase p0 := fun c hc =>
        mem_erase.mpr ⟨fun heq => hu1_not_p0 (mem_filter.mpr ⟨mem_univ u1, heq ▸ hc⟩), mem_univ c⟩
      have heq : Sch u1 = Finset.univ.erase p0 :=
        eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hu1_card4])
      have hp0_ne_clo : p0 ≠ c_lo := fun h => by
        have : p0 ∈ ({c4_0, c4_1, c4_2} : Finset (Fin 5)) := hp_eq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> [exact hpair_ne.2.2.2.1 h; exact hpair_ne.2.2.2.2.2.2.1 h; exact hpair_ne.2.2.2.2.2.2.2.2.1 h]
      have hu1_lo : u1 ∈ A c_lo := mem_filter.mpr ⟨mem_univ u1, heq.symm ▸ mem_erase.mpr ⟨hp0_ne_clo.symm, mem_univ c_lo⟩⟩
      exact disjoint_left.mp hA3_disj_lo hm hu1_lo
    -- Build ord = [c_3, p0, p1, p2, c_lo]!
    have h5_ord2 : ({c_3, p0, p1, p2, c_lo} : Finset (Fin 5)).card = 5 := by
      have heq : ({c_3, p0, p1, p2, c_lo} : Finset (Fin 5)) = {p0, p1, p2, c_3, c_lo} := by
        ext w; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
      rw [heq]; exact h5_perm
    obtain ⟨ord, ho0, ho1, ho2, ho3, ho4⟩ := mkOrd c_3 p0 p1 p2 c_lo h5_ord2
    refine ⟨ord, fun t b => ?_⟩
    fin_cases t <;> dsimp only
    · -- t = 0: ord 0 = c_3 (size 3), pf = 0 => score >= 3!
      change ((A (ord 0)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < (0 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b
      by_cases hb2 : b ≤ 2
      · have hem : ((A (ord 0)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (0 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro _
          have h0 : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (0 : Fin 5).1 ∧ ord t' ∈ Sch v).card = 0 := by
            rw [card_eq_zero]; ext t'; simp
          rw [h0]; split_ifs <;> omega
        rw [hem, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans (by rw [ho0, hL3]; omega)
    · -- t = 1: ord 1 = p0 (size 4), |A p0 ∩ N2| = 2, |A p0 ∩ N1| = 2 > 1 >= |A c_3 ∩ N1| => ∃ u ∈ A p0 ∩ N1 \ A c_3!
      have hpf_le1 : ∀ v, (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 1 := fun v => by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v) ⊆ {0} := fun t' ht' => by
          have := (mem_filter.mp ht').2.1; exact mem_singleton.mpr (Fin.ext (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton])
      obtain ⟨u0, hu0⟩ := card_pos.mp (by
        have hsub : (A p0 ∩ N1) \ (A c_3 ∩ N1) ⊆ A p0 ∩ N1 := sdiff_subset
        have h1 := card_union_le ((A p0 ∩ N1) \ (A c_3 ∩ N1)) (A c_3 ∩ N1)
        rw [sdiff_union_self_eq_union] at h1
        have h2 : (A p0 ∩ N1).card ≤ ((A p0 ∩ N1) ∪ (A c_3 ∩ N1)).card := card_le_card subset_union_left
        omega : 0 < ((A p0 ∩ N1) \ (A c_3 ∩ N1)).card)
      refine check_slot_4 ord 1 (by rw [ho1]; exact hp0_4) (hscore_ge2 ord 1) ?_ ?_ b
      · have hsub : ((A (ord 1)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (1 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆ A p0 ∩ N2 := fun v hv => by
          have h1 := mem_filter.mp hv
          rcases mem_union.mp (hP_un ▸ hA_sub_P (ord 1) h1.1) with hv1 | hv2
          · exfalso; have := hpf_le1 v; rw [if_pos hv1] at h1; omega
          · exact mem_inter.mpr ⟨ho1 ▸ h1.1, hv2⟩
        exact (card_le_card hsub).trans (by omega)
      · exact ⟨u0, ho1.symm ▸ (mem_inter.mp (mem_sdiff.mp hu0).1).1, by
          rw [if_pos (mem_inter.mp (mem_sdiff.mp hu0).1).2]; have := hpf_le1 u0; omega⟩
    · -- t = 2: ord 2 = p1 (size 4), |A p1 ∩ N2| = 1, u1 ∈ N1 ⊆ A p1 has pf 2 u1 = 0 => score 2 u1 = 5!
      have hpf_le2 : ∀ v, (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2 := fun v => by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v) ⊆ {0, 1} := fun t' ht' => by
          have := (mem_filter.mp ht').2.1
          simp only [mem_insert, mem_singleton]; by_cases h0 : t'.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by omega))
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
      have hpf_u1 : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch u1).card = 0 := by
        rw [card_eq_zero]; ext t'; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hlt hm
        by_cases h0 : t'.1 = 0
        · have ht0 : t' = 0 := Fin.ext h0; rw [ht0, ho0] at hm; exact hu1_not_A3 (mem_filter.mpr ⟨mem_univ u1, hm⟩)
        · have ht1 : t' = 1 := Fin.ext (by omega); rw [ht1, ho1] at hm; exact hu1_not_p0 (mem_filter.mpr ⟨mem_univ u1, hm⟩)
      refine check_slot_4 ord 2 (by rw [ho2]; exact hp1_4) (hscore_ge2 ord 2) ?_ ?_ b
      · have hsub : ((A (ord 2)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (2 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆ A p1 ∩ N2 := fun v hv => by
          have h1 := mem_filter.mp hv
          rcases mem_union.mp (hP_un ▸ hA_sub_P (ord 2) h1.1) with hv1 | hv2
          · exfalso; have := hpf_le2 v; rw [if_pos hv1] at h1; omega
          · exact mem_inter.mpr ⟨ho2 ▸ h1.1, hv2⟩
        exact (card_le_card hsub).trans (by omega)
      · exact ⟨u1, ho2.symm ▸ hp1_N1_sub hu1_N1, by rw [if_pos hu1_N1, hpf_u1]; omega⟩
    · -- t = 3: ord 3 = p2 (size 4), |A p2 ∩ N2| = 1, u1 ∈ N1 ⊆ A p2 has pf 3 u1 <= 1 => score 3 u1 >= 4!
      have hpf_u1 : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch u1).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch u1) ⊆ {2} := fun t' ht' => by
          have h1 := (mem_filter.mp ht').2
          by_cases h0 : t'.1 = 0
          · exfalso; have ht0 : t' = 0 := Fin.ext h0; rw [ht0, ho0] at h1; exact hu1_not_A3 (mem_filter.mpr ⟨mem_univ u1, h1.2⟩)
          · by_cases h1' : t'.1 = 1
            · exfalso; have ht1 : t' = 1 := Fin.ext h1'; rw [ht1, ho1] at h1; exact hu1_not_p0 (mem_filter.mpr ⟨mem_univ u1, h1.2⟩)
            · exact mem_singleton.mpr (Fin.ext (by omega))
        exact (card_le_card hsub).trans (by rw [card_singleton])
      -- For t = 3, how many v ∈ A p2 can have score <= 2? ONLY v ∈ A p2 ∩ N2 (card 1) OR v ∈ N1 with pf = 3 (AT MOST 1: N1 \ tight2)!
      -- Wait: every u ∈ tight2 has (Sch u).card = 3, so pf 3 u <= 2 => score 3 u >= 3!
      -- So {score <= 2} ⊆ (A p2 ∩ N2) ∪ (N1 \ tight2), card <= 1 + 1 = 2!
      refine check_slot_4 ord 3 (by rw [ho3]; exact hp2_4) (hscore_ge2 ord 3) ?_ ?_ b
      · have hsub : ((A (ord 3)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆
            (A p2 ∩ N2) ∪ (N1 \ tight2) := fun v hv => by
          have h1 := mem_filter.mp hv
          rcases mem_union.mp (hP_un ▸ hA_sub_P (ord 3) h1.1) with hv1 | hv2
          · refine mem_union_right _ (mem_sdiff.mpr ⟨hv1, fun hvt => ?_⟩)
            -- v ∈ tight2 => (Sch v).card = 3, ord 3 ∈ Sch v => pf <= 2 => score >= 3!
            have hsub_pf : (Finset.univ.filter fun t' : Fin 5 => t'.1 < (3 : Fin 5).1 ∧ ord t' ∈ Sch v).image ord ⊆ (Sch v).erase (ord 3) := by
              intro c hc; obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
              have hlt := (mem_filter.mp ht').2.1
              exact mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val (ord.injective heq); omega, (mem_filter.mp ht').2.2⟩
            have hle := card_le_card hsub_pf
            rw [card_image_of_injective _ ord.injective, card_erase_of_mem (mem_filter.mp h1.1).2] at hle
            have h3 : (Sch v).card = 3 := by rw [hSch_c v, if_pos hv1, if_pos hvt]
            rw [if_pos hv1] at h1; omega
          · exact mem_union_left _ (mem_inter.mpr ⟨ho3 ▸ h1.1, hv2⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_sdiff_of_subset ht_sub_N1]; omega))
      · exact ⟨u1, ho3.symm ▸ hp2_N1_sub hu1_N1, by rw [if_pos hu1_N1]; omega⟩
    · -- t = 4: ord 4 = c_lo (size 1), score >= 2!
      change ((A (ord 4)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin 5 => t'.1 < (4 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b
      by_cases hb1 : b ≤ 1
      · have hem : ((A (ord 4)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < (4 : Fin 5).1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hscore_ge2 ord 4 v hv; omega
        rw [hem, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans (by rw [ho4, hL1]; omega)

/-- Complete Stage 2 closer for `C4.card = 3` (`m = 5, N1 = 3, N2 = 3, tight2 ⊆ N1, loads = (4, 4, 4, 3, 1)`):
Takes Stage 1's `(tight2, Sch)` directly (using `hcut` to break the `(3, 3, 3)` profile with 1 `swap2`)! -/
lemma stage2_C4_three
    (P N1 N2 tight2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (hN1_3 : N1.card = 3) (hN2_3 : N2.card = 3)
    (ht_sub_N1 : tight2 ⊆ N1) (ht_eq2 : tight2.card = 2)
    (Sch forbid : Fin 13 → Finset (Fin 5))
    (hSch_c : ∀ x, (Sch x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
      else 0)
    (hSch_d : ∀ x, Disjoint (Sch x) (forbid x))
    (hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1)
    (hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2)
    (hFcard_N1 : ∀ c : Fin 5, (N1.filter fun v => c ∈ forbid v).card ≤ 2)
    (hcut : ∀ c_hi c_lo : Fin 5,
      (Finset.univ.filter fun v => c_lo ∈ Sch v).card + 2 ≤
        (Finset.univ.filter fun v => c_hi ∈ Sch v).card →
      ∃ R : Finset (Fin 5), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, (Finset.univ.filter fun v => c_hi ∈ Sch v).card - 1 ≤
          (Finset.univ.filter fun v => c ∈ Sch v).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid v))
    (hC4_3 : (Finset.univ.filter fun c : Fin 5 => (Finset.univ.filter fun v => c ∈ Sch v).card = 4).card = 3)
    (c_lo c_3 : Fin 5) (hne_lo3 : c_lo ≠ c_3)
    (hL1 : (Finset.univ.filter fun x => c_lo ∈ Sch x).card = 1)
    (hL3 : (Finset.univ.filter fun x => c_3 ∈ Sch x).card = 3) :
    ∃ (Sch' : Fin 13 → Finset (Fin 5)) (ord : Fin 5 ≃ Fin 5),
      (∀ x, (Sch' x).card = (Sch x).card) ∧
      (∀ x, Disjoint (Sch' x) (forbid x)) ∧
      ∀ (t : Fin 5) (b : ℕ),
        ((Finset.univ.filter fun x => ord t ∈ Sch' x).filter fun v =>
          (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ ord t' ∈ Sch' v).card ≤ b).card ≤ b := by
  let A : Fin 5 → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch x
  let C4 := Finset.univ.filter fun c : Fin 5 => (A c).card = 4
  change (A c_lo).card = 1 at hL1
  change (A c_3).card = 3 at hL3
  change C4.card = 3 at hC4_3
  obtain ⟨c4_0, c4_1, c4_2, h01, h02, h12, hC4_eq⟩ := card_eq_three.mp hC4_3
  have hc4_0 : (A c4_0).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_self _ _ : c4_0 ∈ C4)).2
  have hc4_1 : (A c4_1).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_of_mem (mem_insert_self _ _) : c4_1 ∈ C4)).2
  have hc4_2 : (A c4_2).card = 4 := (mem_filter.mp (by rw [hC4_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)) : c4_2 ∈ C4)).2
  have hdist : ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)).card = 5 := by
    have hdisj : Disjoint C4 {c_3, c_lo} := disjoint_left.mpr fun c hc hm => by
      have h4 := (mem_filter.mp hc).2
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega
    have hun : ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)) = C4 ∪ {c_3, c_lo} := by
      rw [hC4_eq]; ext x; simp only [mem_insert, mem_singleton, mem_union]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl) <;> simp⟩
    rw [hun, card_union_of_disjoint hdisj, hC4_3, card_pair hne_lo3.symm]
  by_cases hall : N1 ⊆ A c4_0 ∧ N1 ⊆ A c4_1 ∧ N1 ⊆ A c4_2
  · -- (3, 3, 3) profile: apply hcut c4_0 c_lo -> A c_lo ⊆ N1, c_3 ∈ R, forbid u = {c_lo} on tight2, c_lo ∈ forbid w on N2!
    obtain ⟨R, hc40_R, hclo_notR, _, hRcut⟩ := hcut c4_0 c_lo (by change (A c_lo).card + 2 ≤ (A c4_0).card; omega)
    -- Every u ∈ N1 ⊆ A c4_0 has c_lo ∈ Sch u ∨ c_lo ∈ forbid u!
    have hN1_cov : N1 ⊆ (A c_lo ∩ N1) ∪ (N1.filter fun v => c_lo ∈ forbid v) := fun u hu => by
      rcases hRcut c4_0 hc40_R u (mem_filter.mp (hall.1 hu)).2 c_lo hclo_notR with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u, h1⟩, hu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, h2⟩)
    have hAlo_N1_ge1 : 1 ≤ (A c_lo ∩ N1).card := by
      have h1 := (card_le_card hN1_cov).trans (card_union_le _ _)
      have h2 := hFcard_N1 c_lo; omega
    have hAlo_sub_N1 : A c_lo ⊆ N1 := by
      have heq : A c_lo ∩ N1 = A c_lo := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq ▸ inter_subset_right
    -- Every u ∈ tight2 ⊆ N1 has (Sch u).card = 3 and C4 ⊆ Sch u => Sch u = C4 => c_lo ∉ Sch u, c_3 ∉ Sch u!
    have ht_Sch : ∀ u ∈ tight2, Sch u = C4 := fun u hu => by
      have huN1 := ht_sub_N1 hu
      have hsub : C4 ⊆ Sch u := fun c hc => by
        rw [hC4_eq] at hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (mem_filter.mp (hall.1 huN1)).2
        · exact (mem_filter.mp (hall.2.1 huN1)).2
        · exact (mem_filter.mp (hall.2.2 huN1)).2
      have h3 : (Sch u).card = 3 := by rw [hSch_c u, if_pos huN1, if_pos hu]
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨u1, hu1_t⟩ := card_pos.mp (by omega : 0 < tight2.card)
    have hu1_N1 : u1 ∈ N1 := ht_sub_N1 hu1_t
    have hu1_not_clo : c_lo ∉ Sch u1 := fun hm => by
      have h4 := (mem_filter.mp (ht_Sch u1 hu1_t ▸ hm)).2; omega
    have hu1_not_c3 : c_3 ∉ Sch u1 := fun hm => by
      have h4 := (mem_filter.mp (ht_Sch u1 hu1_t ▸ hm)).2; omega
    have hu1_forb_clo : c_lo ∈ forbid u1 :=
      (hRcut c4_0 hc40_R u1 (mem_filter.mp (hall.1 hu1_N1)).2 c_lo hclo_notR).resolve_left hu1_not_clo
    have hu1_notf_c3 : c_3 ∉ forbid u1 := by
      intro hm
      have hsub : ({c_lo, c_3} : Finset (Fin 5)) ⊆ forbid u1 := insert_subset hu1_forb_clo (singleton_subset_iff.mpr hm)
      have h2 := card_le_card hsub; rw [card_pair hne_lo3] at h2
      have := hforb_N1 u1 hu1_N1; omega
    -- Hence c_3 ∈ R (else hRcut on u1 gives c_3 ∈ Sch u1 ∨ c_3 ∈ forbid u1, contradiction!)
    have hc3_R : c_3 ∈ R := by
      by_contra hnotR
      exact (hRcut c4_0 hc40_R u1 (mem_filter.mp (hall.1 hu1_N1)).2 c_3 hnotR).elim hu1_not_c3 hu1_notf_c3
    -- Also A c_3 = N2! (Because sum |A c ∩ N2| = 6, each c ∈ C4 has |A c ∩ N2| = 1, |A c_lo ∩ N2| = 0 => |A c_3 ∩ N2| = 3!)
    have hA3_eq_N2 : A c_3 = N2 := by
      have hsub_P : ∀ c : Fin 5, A c ⊆ P := fun c v hv => by
        have hpos : 0 < (Sch v).card := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
        by_contra hnotP
        rw [hSch_c v, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
          if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos; omega
      have hpart : ∀ c : Fin 5, (A c ∩ N1).card + (A c ∩ N2).card = (A c).card := fun c => by
        have hdisj : Disjoint (A c ∩ N1) (A c ∩ N2) := hP_disj.mono inter_subset_right inter_subset_right
        have hun : (A c ∩ N1) ∪ (A c ∩ N2) = A c := by
          ext v; simp only [mem_union, mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hv =>
            (mem_union.mp (hP_un ▸ hsub_P c hv)).elim (fun h1 => Or.inl ⟨hv, h1⟩) (fun h2 => Or.inr ⟨hv, h2⟩)⟩
        rw [← card_union_of_disjoint hdisj, hun]
      have h1_0 : (A c4_0 ∩ N2).card = 1 := by
        have := hpart c4_0; rw [inter_eq_right.mpr hall.1, hN1_3, hc4_0] at this; omega
      have h1_1 : (A c4_1 ∩ N2).card = 1 := by
        have := hpart c4_1; rw [inter_eq_right.mpr hall.2.1, hN1_3, hc4_1] at this; omega
      have h1_2 : (A c4_2 ∩ N2).card = 1 := by
        have := hpart c4_2; rw [inter_eq_right.mpr hall.2.2, hN1_3, hc4_2] at this; omega
      have h0_lo : (A c_lo ∩ N2).card = 0 := by
        rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact hP_disj.mono_left hAlo_sub_N1
      have hsum_all : ∑ c : Fin 5, (A c ∩ N2).card = 6 := by
        calc ∑ c : Fin 5, (A c ∩ N2).card
            = ∑ c : Fin 5, ∑ v ∈ N2, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by
                rw [← card_filter]; congr 1; ext v; simp [A, and_comm]
          _ = ∑ v ∈ N2, ∑ c : Fin 5, if c ∈ Sch v then 1 else 0 := sum_comm
          _ = ∑ v ∈ N2, (Sch v).card := sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp
          _ = ∑ _v ∈ N2, 2 := sum_congr rfl fun v hv => by
                have hnot : v ∉ tight2 := fun hm => disjoint_right.mp hP_disj hv (ht_sub_N1 hm)
                rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv), if_pos hv, if_neg hnot]
          _ = 6 := by rw [sum_const, smul_eq_mul, hN2_3]
      have hall_u : ({c4_0, c4_1, c4_2, c_3, c_lo} : Finset (Fin 5)) = Finset.univ :=
        eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
      have hdisj_3lo : Disjoint C4 {c_3, c_lo} := disjoint_left.mpr fun c hc hm => by
        have h4 := (mem_filter.mp hc).2
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> omega
      have hun_u : C4 ∪ {c_3, c_lo} = Finset.univ := by
        rw [← hall_u, hC4_eq]; ext x; simp only [mem_insert, mem_singleton, mem_union]
        exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl) <;> simp,
               fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
      rw [← hun_u, sum_union hdisj_3lo, hC4_eq, sum_insert (by simp [h01, h02]), sum_pair h12,
        sum_pair hne_lo3.symm] at hsum_all
      have hA3_N2_3 : (A c_3 ∩ N2).card = 3 := by omega
      have heq1 : A c_3 ∩ N2 = N2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      have heq2 : A c_3 ∩ N2 = A c_3 := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact heq2.symm.trans heq1
    -- Pick any w ∈ N2 = A c_3! Since c_3 ∈ R, c_lo ∉ R, and c_lo ∉ Sch w (A c_lo ⊆ N1), we get c_lo ∈ forbid w!
    obtain ⟨w, hwN2⟩ := card_pos.mp (by omega : 0 < N2.card)
    have hw_c3 : c_3 ∈ Sch w := (mem_filter.mp (by rw [hA3_eq_N2]; exact hwN2 : w ∈ A c_3)).2
    have hw_not_clo : c_lo ∉ Sch w := fun hm =>
      disjoint_right.mp hP_disj hwN2 (hAlo_sub_N1 (mem_filter.mpr ⟨mem_univ w, hm⟩))
    have hw_forb_clo : c_lo ∈ forbid w :=
      (hRcut c_3 hc3_R w hw_c3 c_lo hclo_notR).resolve_left hw_not_clo
    -- |(Sch w ∪ forbid w) ∩ C4| <= 1 + 1 = 2 < 3 = C4.card! Pick c4 ∈ C4 \ (Sch w ∪ forbid w)!
    have hw_card2 : (Sch w).card = 2 := by
      have hnot : w ∉ tight2 := fun hm => disjoint_right.mp hP_disj hwN2 (ht_sub_N1 hm)
      rw [hSch_c w, if_neg (disjoint_right.mp hP_disj hwN2), if_pos hwN2, if_neg hnot]
    have hex_c4 : (C4 \ (Sch w ∪ forbid w)).Nonempty := by
      refine card_pos.mp ?_
      have h1 : (C4 ∩ Sch w).card ≤ 1 := by
        have hsub : C4 ∩ Sch w ⊆ (Sch w).erase c_3 := fun c hc =>
          mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp (mem_inter.mp hc).1).2; rw [heq] at this; omega,
            (mem_inter.mp hc).2⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hw_c3, hw_card2])
      have h2 : (C4 ∩ forbid w).card ≤ 1 := by
        have hsub : C4 ∩ forbid w ⊆ (forbid w).erase c_lo := fun c hc =>
          mem_erase.mpr ⟨fun heq => by have := (mem_filter.mp (mem_inter.mp hc).1).2; rw [heq] at this; omega,
            (mem_inter.mp hc).2⟩
        have hf2 := hforb_N2 w hwN2
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hw_forb_clo]; omega)
      have hsp : C4.card = (C4 \ (Sch w ∪ forbid w)).card + (C4 ∩ (Sch w ∪ forbid w)).card :=
        (card_sdiff_add_card_inter _ _).symm
      have hun : C4 ∩ (Sch w ∪ forbid w) = (C4 ∩ Sch w) ∪ (C4 ∩ forbid w) := inter_union_distrib_left _ _ _
      have h3 := card_union_le (C4 ∩ Sch w) (C4 ∩ forbid w)
      rw [hun] at hsp; omega
    obtain ⟨c4, hc4⟩ := hex_c4
    have hc4_C4 : c4 ∈ C4 := (mem_sdiff.mp hc4).1
    have hw_not_c4 : c4 ∉ Sch w := fun hm => (mem_sdiff.mp hc4).2 (mem_union_left _ hm)
    have hw_notf_c4 : c4 ∉ forbid w := fun hm => (mem_sdiff.mp hc4).2 (mem_union_right _ hm)
    have hc4_ne_c3 : c4 ≠ c_3 := fun h => by have := (mem_filter.mp hc4_C4).2; rw [h] at this; omega
    have hu1_c4 : c4 ∈ Sch u1 := ht_Sch u1 hu1_t ▸ hc4_C4
    have hu1w_ne : u1 ≠ w := fun h => disjoint_left.mp hP_disj hu1_N1 (h ▸ hwN2)
    -- Do swap2 (u1 : c4 -> c_3, w : c_3 -> c4)! Now u1 ∉ A' c4, breaking (3, 3, 3)!
    let Sch' := swap2 Sch u1 w c4 c_3
    obtain ⟨hcard', hdisj', hA'_eq, hload'⟩ :=
      swap2_props Sch forbid u1 w hu1w_ne c4 c_3 hc4_ne_c3 hu1_c4 hu1_not_c3 hu1_notf_c3 hw_c3 hw_not_c4 hw_notf_c4 hSch_d
    have hnot_all' : ¬ (N1 ⊆ (Finset.univ.filter fun x => c4_0 ∈ Sch' x) ∧
                        N1 ⊆ (Finset.univ.filter fun x => c4_1 ∈ Sch' x) ∧
                        N1 ⊆ (Finset.univ.filter fun x => c4_2 ∈ Sch' x)) := by
      rintro ⟨h0, h1, h2⟩
      have hu1_not_c4' : u1 ∉ Finset.univ.filter fun x => c4 ∈ Sch' x := by
        rw [hA'_eq c4, if_pos rfl, mem_insert, mem_erase]; simp [hu1w_ne]
      rw [hC4_eq] at hc4_C4; simp only [mem_insert, mem_singleton] at hc4_C4
      rcases hc4_C4 with rfl | rfl | rfl
      · exact hu1_not_c4' (h0 hu1_N1)
      · exact hu1_not_c4' (h1 hu1_N1)
      · exact hu1_not_c4' (h2 hu1_N1)
    obtain ⟨ord, hord⟩ := stage2_C4_three_ord_of_not_all_N1 P N1 N2 tight2 hP_disj hP_un hN1_3 hN2_3 ht_sub_N1 ht_eq2
      Sch' (fun x => (hcard' x).trans (hSch_c x)) c4_0 c4_1 c4_2 c_3 c_lo hdist
      ((hload' c4_0).trans hc4_0) ((hload' c4_1).trans hc4_1) ((hload' c4_2).trans hc4_2)
      ((hload' c_3).trans hL3) ((hload' c_lo).trans hL1) hnot_all'
    exact ⟨Sch', ord, hcard', hdisj', hord⟩
  · -- Already not (3, 3, 3) -> zero swaps needed!
    obtain ⟨ord, hord⟩ := stage2_C4_three_ord_of_not_all_N1 P N1 N2 tight2 hP_disj hP_un hN1_3 hN2_3 ht_sub_N1 ht_eq2
      Sch hSch_c c4_0 c4_1 c4_2 c_3 c_lo hdist hc4_0 hc4_1 hc4_2 hL3 hL1 hall
    exact ⟨Sch, ord, fun _ => rfl, hSch_d, hord⟩

/-- Shared forbid-set bounds for `cols : Fin m → Fin 6`, `tcol : Fin m → (Finset (Fin 13))` with
`S (cols c) = H.starTri (cols c) ∪ tcol c` (`tcol` injective into `T`). -/
private lemma bal6_forbid_props (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (H : H1Star L)
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    {m : ℕ} (S : Fin 6 → Finset (Fin 13))
    (cols : Fin m → Fin 6) (hcols_inj : Function.Injective cols)
    (tcol : Fin m → (Finset (Fin 13))) (htcol_inj : Function.Injective tcol)
    (htcol_T : ∀ c : Fin m, tcol c ∈ T)
    (hS_eq : ∀ c : Fin m, S (cols c) = H.starTri (cols c) ∪ tcol c) :
    let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
    let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
    let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
    let forbid : Fin 13 → Finset (Fin m) := fun v => Finset.univ.filter fun c : Fin m => v ∈ S (cols c)
    Disjoint N1 N2 ∧ P = N1 ∪ N2 ∧
    (∀ v ∈ P, v ≠ H.v0) ∧
    (∀ c : Fin m, H.v0 ∈ S (cols c) ∧ (S (cols c)).card ≤ 6) ∧
    (∀ v ∈ N1, (forbid v).card ≤ 1) ∧
    (∀ v ∈ N2, (forbid v).card ≤ 2) ∧
    (∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5) ∧
    (∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2) ∧
    (∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2) ∧
    (∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4) := by
  intro P N1 N2 forbid
  have hd3_ge1 : ∀ v : Fin 13, 1 ≤ d3 v := fun v => by rw [hd3_def, hL3]; exact H.d3_ge_one v
  have hv0_d3 : d3 H.v0 = 6 := by rw [hd3_def, hL3]; exact H.d3_v0_eq_six
  have hP_disj : Disjoint N1 N2 := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hP_un : P = N1 ∪ N2 := by
    ext v; simp only [P, N1, N2, mem_filter, mem_univ, true_and, mem_union]
    have := hd3_ge1 v; omega
  have hP_ne_v0 : ∀ v ∈ P, v ≠ H.v0 := fun v hv heq => by
    have := (mem_filter.mp hv).2; subst heq; omega
  have htcol_L3 : ∀ c : Fin m, tcol c ∈ L3 := fun c => by have h := htcol_T c; rw [hT_def, mem_filter] at h; exact h.1
  have htcol_nv0 : ∀ c : Fin m, H.v0 ∉ tcol c := fun c => by have h := htcol_T c; rw [hT_def, mem_filter] at h; exact h.2
  have htcol_card3 : ∀ c : Fin m, (tcol c).card = 3 := fun c => by
    have h1 := htcol_L3 c; rw [hL3] at h1
    have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1; omega
  have hS_v0_le6 : ∀ c : Fin m, H.v0 ∈ S (cols c) ∧ (S (cols c)).card ≤ 6 := fun c => by
    rw [hS_eq c]
    refine ⟨mem_union_left _ (H.hstar_v0 _), (card_union_le _ _).trans ?_⟩
    have hst3 : (H.starTri (cols c)).card = 3 := by
      have h1 := H.hstar_mem (cols c)
      have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1; omega
    have := htcol_card3 c; omega
  -- Helper: any v != H.v0 in N1 is in NO t ∈ T!
  have hN1_no_T : ∀ v ∈ N1, ∀ t ∈ T, v ∉ t := fun v hv t ht hvt => by
    have hvne : v ≠ H.v0 := hP_ne_v0 v (hP_un ▸ mem_union_left _ hv)
    have hst_L3 : H.starTri (H.colOf v) ∈ L3 := hL3 ▸ H.hstar_mem (H.colOf v)
    have ht_L3 : t ∈ L3 := by have h := ht; rw [hT_def, mem_filter] at h; exact h.1
    have hne : t ≠ H.starTri (H.colOf v) := fun heq => by have h := ht; rw [hT_def, mem_filter] at h; exact h.2 (heq ▸ H.hstar_v0 _)
    have hsub : ({t, H.starTri (H.colOf v)} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨ht_L3, hvt⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hst_L3, H.hcol_mem v hvne⟩))
    have hc2 := card_le_card hsub; rw [card_pair hne] at hc2
    have h1 : d3 v = 1 := (mem_filter.mp hv).2
    rw [hd3_def v] at h1; omega
  -- Helper: any v ∈ P is in AT MOST ONE t ∈ T!
  have hP_atmost1_T : ∀ v ∈ P, ∀ t1 ∈ T, ∀ t2 ∈ T, v ∈ t1 → v ∈ t2 → t1 = t2 := by
    intro v hv t1 ht1 t2 ht2 hv1 hv2
    by_contra hne
    have hvne : v ≠ H.v0 := hP_ne_v0 v hv
    have hst_L3 : H.starTri (H.colOf v) ∈ L3 := hL3 ▸ H.hstar_mem (H.colOf v)
    have ht1_L3 : t1 ∈ L3 := by have h := ht1; rw [hT_def, mem_filter] at h; exact h.1
    have ht2_L3 : t2 ∈ L3 := by have h := ht2; rw [hT_def, mem_filter] at h; exact h.1
    have hne1 : t1 ≠ H.starTri (H.colOf v) := fun heq => by have h := ht1; rw [hT_def, mem_filter] at h; exact h.2 (heq ▸ H.hstar_v0 _)
    have hne2 : t2 ≠ H.starTri (H.colOf v) := fun heq => by have h := ht2; rw [hT_def, mem_filter] at h; exact h.2 (heq ▸ H.hstar_v0 _)
    have hsub : ({t1, t2, H.starTri (H.colOf v)} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨ht1_L3, hv1⟩)
        (insert_subset (mem_filter.mpr ⟨ht2_L3, hv2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hst_L3, H.hcol_mem v hvne⟩)))
    have hc3 : ({t1, t2, H.starTri (H.colOf v)} : Finset (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne, hne1]), card_pair hne2]
    have hle := card_le_card hsub
    have hle2 : d3 v ≤ 2 := (mem_filter.mp hv).2
    rw [hd3_def v] at hle2; omega
  have hforb_N1 : ∀ v ∈ N1, (forbid v).card ≤ 1 := fun v hv => by
    have hvne : v ≠ H.v0 := hP_ne_v0 v (hP_un ▸ mem_union_left _ hv)
    have huniq : ∀ c1 ∈ forbid v, ∀ c2 ∈ forbid v, c1 = c2 := fun c1 h1 c2 h2 => by
      have hm1 : v ∈ S (cols c1) := (mem_filter.mp h1).2
      have hm2 : v ∈ S (cols c2) := (mem_filter.mp h2).2
      rw [hS_eq c1] at hm1; rw [hS_eq c2] at hm2
      have hs1 : v ∈ H.starTri (cols c1) := (mem_union.mp hm1).resolve_right (hN1_no_T v hv _ (htcol_T c1))
      have hs2 : v ∈ H.starTri (cols c2) := (mem_union.mp hm2).resolve_right (hN1_no_T v hv _ (htcol_T c2))
      exact hcols_inj ((H.hcol_unique v hvne _ hs1).symm.trans (H.hcol_unique v hvne _ hs2))
    exact card_le_one.mpr huniq
  have hforb_N2 : ∀ v ∈ N2, (forbid v).card ≤ 2 := fun v hv => by
    have hvP : v ∈ P := hP_un ▸ mem_union_right _ hv
    have hvne : v ≠ H.v0 := hP_ne_v0 v hvP
    let Fstar := (forbid v).filter fun c => v ∈ H.starTri (cols c)
    let Ftri := (forbid v).filter fun c => v ∈ tcol c
    have hun : forbid v ⊆ Fstar ∪ Ftri := fun c hc => by
      have hm : v ∈ S (cols c) := (mem_filter.mp hc).2
      rw [hS_eq c] at hm
      rcases mem_union.mp hm with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hc, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hc, h2⟩)
    have h1 : Fstar.card ≤ 1 := card_le_one.mpr fun c1 hc1 c2 hc2 =>
      hcols_inj ((H.hcol_unique v hvne _ (mem_filter.mp hc1).2).symm.trans (H.hcol_unique v hvne _ (mem_filter.mp hc2).2))
    have h2 : Ftri.card ≤ 1 := card_le_one.mpr fun c1 hc1 c2 hc2 =>
      htcol_inj (hP_atmost1_T v hvP (tcol c1) (htcol_T c1) (tcol c2) (htcol_T c2) (mem_filter.mp hc1).2 (mem_filter.mp hc2).2)
    exact (card_le_card hun).trans ((card_union_le _ _).trans (by omega))
  have hFcard : ∀ c : Fin m, (P.filter fun v => c ∈ forbid v).card ≤ 5 := fun c => by
    have hsub : (P.filter fun v => c ∈ forbid v) ⊆ (S (cols c)).erase H.v0 := fun v hv =>
      mem_erase.mpr ⟨hP_ne_v0 v (mem_filter.mp hv).1, (mem_filter.mp (mem_filter.mp hv).2).2⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (hS_v0_le6 c).1] at hle
    have := (hS_v0_le6 c).2; omega
  have hFcard_N1 : ∀ c : Fin m, (N1.filter fun v => c ∈ forbid v).card ≤ 2 := fun c => by
    have hsub : (N1.filter fun v => c ∈ forbid v) ⊆ (H.starTri (cols c)).erase H.v0 := fun v hv => by
      have hv1 := (mem_filter.mp hv).1
      have hm : v ∈ S (cols c) := (mem_filter.mp (mem_filter.mp hv).2).2
      rw [hS_eq c] at hm
      exact mem_erase.mpr ⟨hP_ne_v0 v (hP_un ▸ mem_union_left _ hv1),
        (mem_union.mp hm).resolve_right (hN1_no_T v hv1 _ (htcol_T c))⟩
    have hst3 : (H.starTri (cols c)).card = 3 := by
      have h1 := H.hstar_mem (cols c)
      have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1; omega
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (H.hstar_v0 _), hst3])
  have hFinter : ∀ c1 c2 : Fin m, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2 := fun c1 c2 hne => by
    have hsub : (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v) ⊆
        (H.starTri (cols c1) ∩ tcol c2) ∪ (tcol c1 ∩ H.starTri (cols c2)) := fun v hv => by
      have hvP := (mem_filter.mp hv).1
      have hvne := hP_ne_v0 v hvP
      have hm1 : v ∈ H.starTri (cols c1) ∪ tcol c1 := hS_eq c1 ▸ (mem_filter.mp (mem_filter.mp hv).2.1).2
      have hm2 : v ∈ H.starTri (cols c2) ∪ tcol c2 := hS_eq c2 ▸ (mem_filter.mp (mem_filter.mp hv).2.2).2
      rcases mem_union.mp hm1 with h1s | h1t <;> rcases mem_union.mp hm2 with h2s | h2t
      · exfalso; exact hne (hcols_inj ((H.hcol_unique v hvne _ h1s).symm.trans (H.hcol_unique v hvne _ h2s)))
      · exact mem_union_left _ (mem_inter.mpr ⟨h1s, h2t⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨h1t, h2s⟩)
      · exfalso; exact hne (htcol_inj (hP_atmost1_T v hvP _ (htcol_T c1) _ (htcol_T c2) h1t h2t))
    have h12 : (H.starTri (cols c1) ∩ tcol c2).card ≤ 1 :=
      hlin _ (mem_filter.mp (H.hstar_mem (cols c1))).1 _ (mem_filter.mp (hL3 ▸ htcol_L3 c2)).1
        (fun h => htcol_nv0 c2 (h ▸ H.hstar_v0 _))
    have h21 : (tcol c1 ∩ H.starTri (cols c2)).card ≤ 1 :=
      hlin _ (mem_filter.mp (hL3 ▸ htcol_L3 c1)).1 _ (mem_filter.mp (H.hstar_mem (cols c2))).1
        (fun h => htcol_nv0 c1 (h.symm ▸ H.hstar_v0 _))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hstar_pair : ∀ c1 c2 : Fin m, c1 ≠ c2 →
      ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
       (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4 := fun c1 c2 hne => by
    have hsub : ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪
        (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)) ⊆
        (H.starTri (cols c1)).erase H.v0 ∪ (H.starTri (cols c2)).erase H.v0 := fun v hv => by
      rcases mem_union.mp hv with h1 | h2
      · have hv1 := (mem_filter.mp h1).1
        have hvne := hP_ne_v0 v (hP_un ▸ mem_union_left _ hv1)
        rcases (mem_filter.mp h1).2 with hc1 | hc2
        · have hm : v ∈ H.starTri (cols c1) ∪ tcol c1 := hS_eq c1 ▸ (mem_filter.mp hc1).2
          exact mem_union_left _ (mem_erase.mpr ⟨hvne, (mem_union.mp hm).resolve_right (hN1_no_T v hv1 _ (htcol_T c1))⟩)
        · have hm : v ∈ H.starTri (cols c2) ∪ tcol c2 := hS_eq c2 ▸ (mem_filter.mp hc2).2
          exact mem_union_right _ (mem_erase.mpr ⟨hvne, (mem_union.mp hm).resolve_right (hN1_no_T v hv1 _ (htcol_T c2))⟩)
      · have hv2 := (mem_filter.mp h2).1
        have hvP : v ∈ P := hP_un ▸ mem_union_right _ hv2
        have hvne := hP_ne_v0 v hvP
        have hm1 : v ∈ H.starTri (cols c1) ∪ tcol c1 := hS_eq c1 ▸ (mem_filter.mp (mem_filter.mp h2).2.1).2
        have hm2 : v ∈ H.starTri (cols c2) ∪ tcol c2 := hS_eq c2 ▸ (mem_filter.mp (mem_filter.mp h2).2.2).2
        rcases mem_union.mp hm1 with h1s | h1t
        · exact mem_union_left _ (mem_erase.mpr ⟨hvne, h1s⟩)
        · rcases mem_union.mp hm2 with h2s | h2t
          · exact mem_union_right _ (mem_erase.mpr ⟨hvne, h2s⟩)
          · exfalso; exact hne (htcol_inj (hP_atmost1_T v hvP _ (htcol_T c1) _ (htcol_T c2) h1t h2t))
    have hs1 : ((H.starTri (cols c1)).erase H.v0).card = 2 := by
      have h1 := H.hstar_mem (cols c1); have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1
      rw [card_erase_of_mem (H.hstar_v0 _)]; omega
    have hs2 : ((H.starTri (cols c2)).erase H.v0).card = 2 := by
      have h1 := H.hstar_mem (cols c2); have := (mem_filter.mp h1).2; have := hb3 _ (mem_filter.mp h1).1
      rw [card_erase_of_mem (H.hstar_v0 _)]; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  exact ⟨hP_disj, hP_un, hP_ne_v0, hS_v0_le6, hforb_N1, hforb_N2, hFcard, hFcard_N1, hFinter, hstar_pair⟩

/-- Bridge from `(tight2, Sch, ord)` satisfying the exact `(5/3 - pf)` staircase condition to `False`
via `close_of_k6_exact_sched` and `avail_lb_of_mem_v0`. -/
private lemma close_of_bal6_ord_score (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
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
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    {m : ℕ} (cols : Fin m → Fin 6) (hcols_inj : Function.Injective cols)
    (hS_v0_le6 : ∀ c : Fin m, H.v0 ∈ S (cols c) ∧ (S (cols c)).card ≤ 6)
    (d3 : Fin 13 → ℕ) (hd3_def : ∀ v : Fin 13, d3 v = (L3.filter fun b => v ∈ b).card)
    (P N1 N2 tight2 : Finset (Fin 13))
    (hP_def : P = Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2)
    (hN1_def : N1 = Finset.univ.filter fun v : Fin 13 => d3 v = 1)
    (hN2_def : N2 = Finset.univ.filter fun v : Fin 13 => d3 v = 2)
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2) (hP_ne_v0 : ∀ v ∈ P, v ≠ H.v0)
    (ht_le2 : tight2.card ≤ 2)
    (Sch : Fin 13 → Finset (Fin m))
    (hSch_c : ∀ x, (Sch x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
      else 0)
    (hSch_d : ∀ x, Disjoint (Sch x) (Finset.univ.filter fun c : Fin m => x ∈ S (cols c)))
    (ord : Fin m ≃ Fin m)
    (hscore_cnt : ∀ (t : Fin m) (b : ℕ),
      ((Finset.univ.filter fun x => ord t ∈ Sch x).filter fun v =>
        (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b) :
    False := by
  let cols' : Fin m → Fin 6 := fun t => cols (ord t)
  have hcols'_inj : Function.Injective cols' := hcols_inj.comp ord.injective
  let A' : Fin m → Finset (Fin 13) := fun t => Finset.univ.filter fun x => ord t ∈ Sch x
  let score : Fin m → Fin 13 → ℕ := fun t v =>
    (if v ∈ N1 then 5 else 3) - (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A' t').card
  have hv0_star : ∃ b ∈ L, 3 ≤ b.card ∧ H.v0 ∈ b ∧ ∀ x : Fin 13, x ≠ H.v0 →
      ∃ s ∈ L, 3 ≤ s.card ∧ H.v0 ∈ s ∧ x ∈ s :=
    ⟨H.starTri 0, (mem_filter.mp (H.hstar_mem 0)).1, (mem_filter.mp (H.hstar_mem 0)).2, H.hstar_v0 0,
     fun x hx => ⟨H.starTri (H.colOf x), (mem_filter.mp (H.hstar_mem _)).1, (mem_filter.mp (H.hstar_mem _)).2,
       H.hstar_v0 _, H.hcol_mem x hx⟩⟩
  refine close_of_k6_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S hS_cov
    cols' hcols'_inj tight2 ht_le2 A' ?_ score ?_ ?_
  · intro v
    have hbij : (Finset.univ.filter fun t : Fin m => v ∈ A' t).card = (Sch v).card :=
      card_bij (fun t _ => ord t) (fun t ht => (mem_filter.mp (mem_filter.mp ht).2).2)
        (fun a _ b _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩⟩,
          ord.apply_symm_apply c⟩)
    rw [hbij, hSch_c v]
    have hd3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = d3 v := by
      rw [hd3_def v, hL3]
    dsimp only; rw [hd3_eq]
    by_cases h1 : v ∈ N1
    · rw [if_pos h1]
      have hd1 : d3 v = 1 := by have h := h1; rw [hN1_def, mem_filter] at h; exact h.2
      rw [if_pos (by omega : d3 v ≤ 2), hd1]
    · by_cases h2 : v ∈ N2
      · rw [if_neg h1, if_pos h2]
        have hd2 : d3 v = 2 := by have h := h2; rw [hN2_def, mem_filter] at h; exact h.2
        rw [if_pos (by omega : d3 v ≤ 2), hd2]
      · rw [if_neg h1, if_neg h2]
        have hnotP : v ∉ P := by rw [hP_un, mem_union]; exact fun h => h.elim h1 h2
        have hgt2 : ¬ d3 v ≤ 2 := fun hd => hnotP (hP_def ▸ mem_filter.mpr ⟨mem_univ v, hd⟩)
        rw [if_neg hgt2]
  · intro t v hv
    have hvt : ord t ∈ Sch v := (mem_filter.mp hv).2
    have hvnotS : v ∉ S (cols (ord t)) := fun hm =>
      disjoint_left.mp (hSch_d v) hvt (mem_filter.mpr ⟨mem_univ _, hm⟩)
    have hpos : 0 < (Sch v).card := card_pos.mpr ⟨ord t, hvt⟩
    have hvP : v ∈ P := by
      by_contra hnotP
      rw [hSch_c v, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
        if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos; omega
    have hlb := avail_lb_of_mem_v0 L hsize hlin hcov hb3 H.v0 hv0_star (S (cols (ord t)))
      (hS_v0_le6 (ord t)).1 v (hP_ne_v0 v hvP) hvnotS
    have hd3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = d3 v := by
      rw [hd3_def v, hL3]
    rw [hd3_eq] at hlb
    have hSc6 := (hS_v0_le6 (ord t)).2
    have hpf_le : (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A' t').card ≤ (Sch v).card - 1 := by
      have hsub : (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A' t').image ord ⊆ (Sch v).erase (ord t) := by
        intro c hc; obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
        have h1 := (mem_filter.mp ht').2
        exact mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val (ord.injective heq); omega, (mem_filter.mp h1.2).2⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ ord.injective, card_erase_of_mem hvt] at h1
      exact h1
    dsimp only [score, cols']
    rcases mem_union.mp (hP_un ▸ hvP) with hv1 | hv2
    · have hd1 : d3 v = 1 := by have h := hv1; rw [hN1_def, mem_filter] at h; exact h.2
      have h4 : (Sch v).card ≤ 4 := by rw [hSch_c v, if_pos hv1]; split_ifs <;> omega
      rw [if_pos hv1]; omega
    · have hd2 : d3 v = 2 := by have h := hv2; rw [hN2_def, mem_filter] at h; exact h.2
      have h2 : (Sch v).card ≤ 2 := by rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2]; split_ifs <;> omega
      rw [if_neg (disjoint_right.mp hP_disj hv2)]; omega
  · intro t b
    have h1 := hscore_cnt t b
    refine (card_le_card (fun v hv => ?_)).trans h1
    have hm := mem_filter.mp hv
    refine mem_filter.mpr ⟨hm.1, ?_⟩
    have h2 := hm.2
    dsimp only [score] at h2
    have hfeq : (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A' t') =
        (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v) := by
      ext t'; simp [A']
    rw [hfeq] at h2; exact h2

/-- Convert a Stage 2 minimizer with `C4.card <= 2`, `load4_bad = 0`, `badC4Pair = 0`, and
`U ⊆ C_rest` peelable with `m - U.card <= max 1 C4.card` into an `ord : Fin m ≃ Fin m`
satisfying the exact `(5/3 - pf)` staircase condition! -/
private lemma stage2_peeled_to_ord_score {m : ℕ}
    (P N1 N2 tight2 : Finset (Fin 13)) (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2)
    (L0 : Fin m → ℕ) (hL0_le4 : ∀ c : Fin m, L0 c ≤ 4)
    (Sch : Fin 13 → Finset (Fin m))
    (hSch_c : ∀ x, (Sch x).card =
      if x ∈ N1 then 4 - (if x ∈ tight2 then 1 else 0)
      else if x ∈ N2 then 2 - (if x ∈ tight2 then 1 else 0)
      else 0)
    (hload : ∀ c : Fin m, (Finset.univ.filter fun x => c ∈ Sch x).card = L0 c)
    (hC4_le2 : (Finset.univ.filter fun c : Fin m => L0 c = 4).card ≤ 2)
    (hload4_0 : stage2Load4Bad N1 L0 Sch = 0)
    (hbad_pair0 : stage2BadC4Pair P L0 tight2 Sch = 0)
    (U : Finset (Fin m)) (hU_sub : U ⊆ Finset.univ.filter fun c : Fin m => L0 c ≤ 3)
    (hU_peel : IsPeelClosed tight2 (fun c => Finset.univ.filter fun x => c ∈ Sch x) U)
    (hU_big : (Finset.univ.filter fun c : Fin m => L0 c = 4).card = 0 ∧ m - 1 ≤ U.card ∨
              1 ≤ (Finset.univ.filter fun c : Fin m => L0 c = 4).card ∧
              U.card = (Finset.univ.filter fun c : Fin m => L0 c ≤ 3).card) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ (t : Fin m) (b : ℕ),
        ((Finset.univ.filter fun x => ord t ∈ Sch x).filter fun v =>
          (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b := by
  let A : Fin m → Finset (Fin 13) := fun c => Finset.univ.filter fun x => c ∈ Sch x
  let C4 := Finset.univ.filter fun c : Fin m => L0 c = 4
  let C_rest := Finset.univ.filter fun c : Fin m => L0 c ≤ 3
  change U ⊆ C_rest at hU_sub
  change C4.card ≤ 2 at hC4_le2
  change C4.card = 0 ∧ m - 1 ≤ U.card ∨ 1 ≤ C4.card ∧ U.card = C_rest.card at hU_big
  have hA_card : ∀ c : Fin m, (A c).card = L0 c := hload
  obtain ⟨ord, hord_U, hord_L⟩ := peel_to_ord tight2 A U hU_peel
  refine ⟨ord, fun t b => ?_⟩
  change ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
      (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b).card ≤ b
  have hA_sub_P : ∀ c : Fin m, A c ⊆ P := fun c v hv => by
    have hpos : 0 < (Sch v).card := card_pos.mpr ⟨c, (mem_filter.mp hv).2⟩
    by_contra hnotP
    rw [hSch_c v, if_neg (fun h => hnotP (hP_un ▸ mem_union_left _ h)),
      if_neg (fun h => hnotP (hP_un ▸ mem_union_right _ h))] at hpos; omega
  have hpf_add_fut : ∀ (v : Fin 13), ord t ∈ Sch v →
      (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card +
      (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v).card + 1 = (Sch v).card := by
    intro v hvt
    have hbij : (Finset.univ.filter fun t' : Fin m => ord t' ∈ Sch v).card = (Sch v).card :=
      card_bij (fun t' _ => ord t') (fun t' ht' => (mem_filter.mp ht').2) (fun a _ b _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, ord.apply_symm_apply c⟩)
    have hdisj : Disjoint (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v)
        (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v) :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    have hnot : t ∉ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v) ∪
        (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v) := by
      simp only [mem_union, mem_filter, mem_univ, true_and]; omega
    have heq : (Finset.univ.filter fun t' : Fin m => ord t' ∈ Sch v) =
        insert t ((Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v) ∪
                  (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v)) := by
      ext t'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
      constructor
      · intro h
        rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hlt, h⟩)
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (Or.inr ⟨hgt, h⟩)
      · rintro (rfl | ⟨_, h⟩ | ⟨_, h⟩) <;> assumption
    rw [← hbij, heq, card_insert_of_notMem hnot, card_union_of_disjoint hdisj]
  have hscore_ge2 : ∀ v ∈ A (ord t),
      2 ≤ (if v ∈ N1 then 5 else 3) -
        (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card := by
    intro v hv
    have hadd := hpf_add_fut v (mem_filter.mp hv).2
    rcases mem_union.mp (hP_un ▸ hA_sub_P (ord t) hv) with hv1 | hv2
    · rw [if_pos hv1]; have h4 : (Sch v).card ≤ 4 := by rw [hSch_c v, if_pos hv1]; split_ifs <;> omega
      omega
    · rw [if_neg (disjoint_right.mp hP_disj hv2)]
      have h2 : (Sch v).card ≤ 2 := by rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2]; split_ifs <;> omega
      omega
  by_cases htU : ord t ∈ U
  · -- ord t ∈ U: |A (ord t)| <= 3, score >= 2, and {score <= 2} ⊆ L_t (card <= 2)!
    have hle3 : (A (ord t)).card ≤ 3 := (hload (ord t)).symm ▸ (mem_filter.mp (hU_sub htU)).2
    by_cases hb1 : b ≤ 1
    · have hem : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hv; have := hscore_ge2 v hv; omega
      rw [hem, card_empty]; omega
    · by_cases hb2 : b = 2
      · subst hb2
        have hsub : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆
            ((A (ord t) \ tight2).filter fun v => ∀ t' : Fin m, t.1 < t'.1 → v ∉ A (ord t')) := by
          intro v hv
          have h1 := mem_filter.mp hv
          have hadd := hpf_add_fut v (mem_filter.mp h1.1).2
          have hvP := hA_sub_P (ord t) h1.1
          have hfut0 : (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v).card = 0 := by
            rcases mem_union.mp (hP_un ▸ hvP) with hv1 | hv2
            · rw [if_pos hv1] at h1
              have h4 : (Sch v).card ≤ 4 := by rw [hSch_c v, if_pos hv1]; split_ifs <;> omega
              omega
            · rw [if_neg (disjoint_right.mp hP_disj hv2)] at h1
              have h2 : (Sch v).card ≤ 2 := by rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2]; split_ifs <;> omega
              omega
          have hnot_t : v ∉ tight2 := by
            intro hvt
            rcases mem_union.mp (hP_un ▸ hvP) with hv1 | hv2
            · rw [if_pos hv1] at h1
              have h3 : (Sch v).card = 3 := by rw [hSch_c v, if_pos hv1, if_pos hvt]
              omega
            · rw [if_neg (disjoint_right.mp hP_disj hv2)] at h1
              have h1' : (Sch v).card = 1 := by rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_pos hvt]
              omega
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1.1, hnot_t⟩, fun t' hlt hm => ?_⟩
          have hpos : 0 < (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ ord t' ∈ Sch v).card :=
            card_pos.mpr ⟨t', mem_filter.mpr ⟨mem_univ t', hlt, (mem_filter.mp hm).2⟩⟩
          omega
        exact (card_le_card hsub).trans (hord_L t htU)
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · -- ord t ∉ U => t.1 < m - U.card <= 2!
    have ht_lt : t.1 < m - U.card := by
      have hnot := (hord_U t).not.mp htU; omega
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
    have hC4_add : C4.card + C_rest.card = m := by
      have hdisj : Disjoint C4 C_rest := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : C4 ∪ C_rest = Finset.univ := by
        ext c; simp only [C4, C_rest, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have := hL0_le4 c; omega
      have := card_union_of_disjoint hdisj; rw [hun, card_univ, Fintype.card_fin] at this; omega
    have hlt2 : t.1 < 2 := by
      rcases hU_big with ⟨h0, hm1⟩ | ⟨hge1, hfull⟩ <;> omega
    by_cases ht0 : t.1 = 0
    · -- t = 0: pf = 0, score >= 3 everywhere, and if |A (ord t)| = 4 then load4_bad = 0 gives u ∈ N1 with score = 5!
      have hpf0 : ∀ v, (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card = 0 := fun v => by
        rw [card_eq_zero]; ext t'; simp [ht0]
      by_cases hb2 : b ≤ 2
      · have hem : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro _; rw [hpf0 v]; split_ifs <;> omega
        rw [hem, card_empty]; omega
      · by_cases hb3 : b = 3
        · subst hb3
          by_cases h4 : (A (ord t)).card = 4
          · have hL4 : L0 (ord t) = 4 := (hload (ord t)).symm.trans h4
            have hne_N1 : (A (ord t) ∩ N1).Nonempty := by
              by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
              have hpos : 0 < stage2Load4Bad N1 L0 Sch :=
                card_pos.mpr ⟨ord t, mem_filter.mpr ⟨mem_univ _, hL4, disjoint_iff_inter_eq_empty.mpr hem⟩⟩
              omega
            obtain ⟨u, hu⟩ := hne_N1
            have hsub : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
                (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 3) ⊆ (A (ord t)).erase u :=
              fun v hv => mem_erase.mpr ⟨fun heq => by
                have := (mem_filter.mp hv).2; rw [heq, if_pos (mem_inter.mp hu).2, hpf0 u] at this; omega,
                (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hu).1, h4])
          · have hle4 : (A (ord t)).card ≤ 4 := (hload (ord t)).symm ▸ hL0_le4 (ord t)
            exact (card_le_card (filter_subset _ _)).trans (by omega)
        · have hle4 : (A (ord t)).card ≤ 4 := (hload (ord t)).symm ▸ hL0_le4 (ord t)
          exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- t.1 = 1 => C4.card = 2 and U = C_rest, so ord 0, ord 1 ∈ C4 (load 4)!
      have ht1 : t.1 = 1 := by omega
      have hC4_2 : C4.card = 2 ∧ U = C_rest := by
        rcases hU_big with ⟨h0, hm1⟩ | ⟨hge1, hfull⟩
        · omega
        · exact ⟨by omega, eq_of_subset_of_card_le hU_sub (by omega)⟩
      have hpf_le1 : ∀ v, (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 1 := fun v => by
        have hsub : (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v) ⊆ {⟨0, hm_pos⟩} := fun t' ht' => by
          have := (mem_filter.mp ht').2.1; exact mem_singleton.mpr (Fin.ext (by dsimp only; omega))
        exact (card_le_card hsub).trans (by rw [card_singleton])
      have hord_C4 : ∀ s : Fin m, s.1 < 2 → ord s ∈ C4 := fun s hs => by
        have hnotU : ord s ∉ U := by rw [hord_U s]; omega
        rw [hC4_2.2] at hnotU
        have hgt3 : ¬ L0 (ord s) ≤ 3 := fun h => hnotU (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact mem_filter.mpr ⟨mem_univ _, by have := hL0_le4 (ord s); omega⟩
      have ht_C4 : ord t ∈ C4 := hord_C4 t (by omega)
      have h0_C4 : ord ⟨0, hm_pos⟩ ∈ C4 := hord_C4 ⟨0, hm_pos⟩ (by dsimp only; omega)
      have hne0t : ord ⟨0, hm_pos⟩ ≠ ord t := fun h => by have := congrArg Fin.val (ord.injective h); dsimp only at this; omega
      have hC4_eq : C4 = {ord ⟨0, hm_pos⟩, ord t} :=
        (eq_of_subset_of_card_le (insert_subset h0_C4 (singleton_subset_iff.mpr ht_C4))
          (by rw [card_pair hne0t, hC4_2.1])).symm
      by_cases hb1 : b ≤ 1
      · have hem : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; have := hscore_ge2 v hv; omega
        rw [hem, card_empty]; omega
      · by_cases hb2 : b = 2
        · subst hb2
          -- {score <= 2} ⊆ (P \ tight2).filter (Sch v ⊆ C4), which has card <= 2 since stage2BadC4Pair = 0!
          have hbad_le2 : ((P \ tight2).filter fun v => Sch v ⊆ C4).card ≤ 2 := by
            by_contra hgt
            have h3 : 3 ≤ ((P \ tight2).filter fun v => Sch v ⊆ Finset.univ.filter fun c : Fin m => L0 c = 4).card := by
              change 3 ≤ ((P \ tight2).filter fun v => Sch v ⊆ C4).card; omega
            have h1 : stage2BadC4Pair P L0 tight2 Sch = 1 := by
              dsimp only [stage2BadC4Pair]
              rw [if_pos ⟨hC4_2.1, h3⟩]
            omega
          have hsub : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
              (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 2) ⊆
              ((P \ tight2).filter fun v => Sch v ⊆ C4) := by
            intro v hv
            have h1 := mem_filter.mp hv
            have hvP := hA_sub_P (ord t) h1.1
            rcases mem_union.mp (hP_un ▸ hvP) with hv1 | hv2
            · exfalso; rw [if_pos hv1] at h1; have := hpf_le1 v; omega
            · rw [if_neg (disjoint_right.mp hP_disj hv2)] at h1
              have hpf1 : (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card = 1 := by
                have := hpf_le1 v; omega
              obtain ⟨t0, ht0'⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card)
              have ht0_eq : t0 = ⟨0, hm_pos⟩ := Fin.ext (by have := (mem_filter.mp ht0').2.1; dsimp only; omega)
              have hv0 : ord ⟨0, hm_pos⟩ ∈ Sch v := ht0_eq ▸ (mem_filter.mp ht0').2.2
              have hvt : ord t ∈ Sch v := (mem_filter.mp h1.1).2
              have hC4_sub : C4 ⊆ Sch v := by
                rw [hC4_eq]; exact insert_subset hv0 (singleton_subset_iff.mpr hvt)
              have hv_card_ge2 : 2 ≤ (Sch v).card := hC4_2.1 ▸ card_le_card hC4_sub
              have hnot_t : v ∉ tight2 := fun hvt' => by
                rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_pos hvt'] at hv_card_ge2; omega
              have hv_card2 : (Sch v).card = 2 := by
                rw [hSch_c v, if_neg (disjoint_right.mp hP_disj hv2), if_pos hv2, if_neg hnot_t]
              have heq : Sch v = C4 := (eq_of_subset_of_card_le hC4_sub (by omega)).symm
              exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvP, hnot_t⟩, heq ▸ Subset.rfl⟩
          exact (card_le_card hsub).trans hbad_le2
        · by_cases hb3 : b = 3
          · subst hb3
            have hL4 : L0 (ord t) = 4 := (mem_filter.mp ht_C4).2
            have hA4 : (A (ord t)).card = 4 := (hload (ord t)).trans hL4
            have hne_N1 : (A (ord t) ∩ N1).Nonempty := by
              by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
              have hpos : 0 < stage2Load4Bad N1 L0 Sch :=
                card_pos.mpr ⟨ord t, mem_filter.mpr ⟨mem_univ _, hL4, disjoint_iff_inter_eq_empty.mpr hem⟩⟩
              omega
            obtain ⟨u, hu⟩ := hne_N1
            have hsub : ((A (ord t)).filter fun v => (if v ∈ N1 then 5 else 3) -
                (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ ord t' ∈ Sch v).card ≤ 3) ⊆ (A (ord t)).erase u :=
              fun v hv => mem_erase.mpr ⟨fun heq => by
                have := (mem_filter.mp hv).2; rw [heq, if_pos (mem_inter.mp hu).2] at this
                have := hpf_le1 u; omega, (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hu).1, hA4])
          · have hle4 : (A (ord t)).card ≤ 4 := (hload (ord t)).symm ▸ hL0_le4 (ord t)
            exact (card_le_card (filter_subset _ _)).trans (by omega)

/-- Build initial `tight2_0 ⊆ P` of card `min 2 P.card` maximizing `(tight2_0 ∩ N1).card = min 2 N1.card`. -/
private lemma exists_init_tight2 (P N1 N2 : Finset (Fin 13))
    (hP_disj : Disjoint N1 N2) (hP_un : P = N1 ∪ N2) :
    ∃ tight2_0 : Finset (Fin 13), tight2_0 ⊆ P ∧ tight2_0.card = min 2 P.card ∧
      (tight2_0 ∩ N1).card = min 2 N1.card := by
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  obtain ⟨t1, ht1_sub, ht1_card⟩ := exists_subset_card_eq (min_le_right 2 N1.card)
  have hneed2 : min 2 P.card - min 2 N1.card ≤ N2.card := by omega
  obtain ⟨t2, ht2_sub, ht2_card⟩ := exists_subset_card_eq hneed2
  have hdisj : Disjoint t1 t2 := hP_disj.mono ht1_sub ht2_sub
  refine ⟨t1 ∪ t2, union_subset (ht1_sub.trans (hP_un ▸ subset_union_left)) (ht2_sub.trans (hP_un ▸ subset_union_right)),
    ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, ht1_card, ht2_card]; omega
  · have hinter : (t1 ∪ t2) ∩ N1 = t1 := by
      ext v; simp only [mem_inter, mem_union]
      exact ⟨fun ⟨h, hv1⟩ => h.elim id (fun hv2 => absurd hv1 (disjoint_right.mp hP_disj (ht2_sub hv2))),
             fun hv => ⟨Or.inl hv, ht1_sub hv⟩⟩
    rw [hinter, ht1_card]

/-- Top-level balanced k=6 closer for `m = 6` (`|T| = 6`, all 6 colors have `S c = starTri c ∪ tcol c`). -/
lemma close_of_bal6_H1_m6 (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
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
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT6 : T.card = 6)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (cols : Fin 6 → Fin 6) (hcols_inj : Function.Injective cols)
    (tcol : Fin 6 → (Finset (Fin 13))) (htcol_inj : Function.Injective tcol)
    (htcol_T : ∀ c : Fin 6, tcol c ∈ T)
    (hS_eq : ∀ c : Fin 6, S (cols c) = H.starTri (cols c) ∪ tcol c) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  let forbid : Fin 13 → Finset (Fin 6) := fun v => Finset.univ.filter fun c : Fin 6 => v ∈ S (cols c)
  obtain ⟨hP_disj, hP_un, hP_ne_v0, hS_v0_le6, hforb_N1, hforb_N2, hFcard, hFcard_N1, hFinter, hstar_pair⟩ :=
    bal6_forbid_props L L3 hL3 hlin hb3 H T hT_def d3 (fun _ => rfl) S cols hcols_inj tcol htcol_inj htcol_T hS_eq
  change Disjoint N1 N2 at hP_disj
  change P = N1 ∪ N2 at hP_un
  change ∀ v ∈ P, v ≠ H.v0 at hP_ne_v0
  change ∀ v ∈ N1, (forbid v).card ≤ 1 at hforb_N1
  change ∀ v ∈ N2, (forbid v).card ≤ 2 at hforb_N2
  change ∀ c : Fin 6, (P.filter fun v => c ∈ forbid v).card ≤ 5 at hFcard
  change ∀ c : Fin 6, (N1.filter fun v => c ∈ forbid v).card ≤ 2 at hFcard_N1
  change ∀ c1 c2 : Fin 6, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2 at hFinter
  change ∀ c1 c2 : Fin 6, c1 ≠ c2 → ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪ (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4 at hstar_pair
  have hdeg := (bal6_deg_bounds L L3 hL3 hsize hlin hb3 H T hT_def d3 (fun _ => rfl)).1 hT6
  change P.card ≤ 9 ∧ 2 * N1.card + N2.card ≤ 10 ∧ 6 ≤ 2 * N1.card + N2.card ∧
    4 * N1.card + 2 * N2.card - min 2 P.card ≤ 18 ∧
    (N1.card ≤ 1 → 4 * N1.card + 2 * N2.card - min 2 P.card ≤ 16) ∧
    (N1.card = 0 → P.card ≤ 9) ∧ (N1.card = 1 → P.card ≤ 8) at hdeg
  obtain ⟨tight2_0, ht0_sub, ht0_card, ht0_N1⟩ := exists_init_tight2 P N1 N2 hP_disj hP_un
  let need0 : Fin 13 → ℕ := fun v =>
    if v ∈ N1 then 4 - (if v ∈ tight2_0 then 1 else 0)
    else if v ∈ N2 then 2 - (if v ∈ tight2_0 then 1 else 0)
    else 0
  have hfeas0 : ∀ v : Fin 13, need0 v + (forbid v).card ≤ 6 := fun v => by
    dsimp only [need0]
    by_cases h1 : v ∈ N1
    · rw [if_pos h1]; have := hforb_N1 v h1; split_ifs <;> omega
    · by_cases h2 : v ∈ N2
      · rw [if_neg h1, if_pos h2]; have := hforb_N2 v h2; split_ifs <;> omega
      · rw [if_neg h1, if_neg h2, zero_add]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  obtain ⟨Sch0, _, hSch0_c, hSch0_d, _, hcut0⟩ := exists_global_balanced_schedule forbid need0 hfeas0
  obtain ⟨hL0_le4, _, hm6_res, _, hnot_sub⟩ :=
    bal6_load_bounds (Or.inr rfl) P N1 N2 tight2_0 hP_disj hP_un ht0_sub ht0_card ht0_N1
      (fun _ => ⟨hdeg.1, hdeg.2.1, hdeg.2.2.2.1, hdeg.2.2.2.2.1, hdeg.2.2.2.2.2.2⟩)
      (fun h => by omega)
      Sch0 forbid need0 (fun _ => rfl) hSch0_c hSch0_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut0
  let L0 : Fin 6 → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card
  change ∀ c : Fin 6, L0 c ≤ 4 at hL0_le4
  obtain ⟨hsum16_le3, hC4_le1, hC4_eq1_info⟩ := hm6_res rfl
  change (Finset.univ.filter fun c : Fin 6 => L0 c = 4).card ≤ 1 at hC4_le1
  obtain ⟨tight2, Sch, hval, hmin⟩ := exists_stage2_min P N1 N2 forbid L0 tight2_0 Sch0
    ⟨ht0_sub, ht0_card, hSch0_c, hSch0_d, fun _ => rfl⟩
  have hload4_0 : stage2Load4Bad N1 L0 Sch = 0 :=
    stage2_load4_bad_zero (le_refl 6) P N1 N2 hP_disj hP_un forbid L0 hforb_N2
      (fun _ => hC4_le1) hnot_sub tight2 Sch hval hmin
  by_cases hC4_0 : (Finset.univ.filter fun c : Fin 6 => L0 c = 4).card = 0
  · have hL0_le3 : ∀ c : Fin 6, L0 c ≤ 3 := fun c => by
      have hne4 : L0 c ≠ 4 := fun h => by
        have hpos : 0 < (Finset.univ.filter fun c : Fin 6 => L0 c = 4).card :=
          card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h⟩⟩
        omega
      have := hL0_le4 c; omega
    have hpeel5 := stage2_C4_zero (Or.inr rfl) P N1 N2 hP_disj hP_un
      (fun _ => by
        have h1 : 6 ≤ 2 * N1.card + N2.card := hdeg.2.2.1
        have h2 : min 2 P.card ≤ 2 := min_le_left _ _
        exact Nat.le_sub_of_add_le (by linarith))
      forbid L0 hforb_N1 hforb_N2 hFinter hL0_le3 tight2 Sch hval hmin
    obtain ⟨U, hU_sub, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
    have hbad0 : stage2BadC4Pair P L0 tight2 Sch = 0 := by
      dsimp only [stage2BadC4Pair]; rw [if_neg]; omega
    obtain ⟨ord, hord⟩ := stage2_peeled_to_ord_score P N1 N2 tight2 hP_disj hP_un L0 hL0_le4 Sch
      hval.2.2.1 hval.2.2.2.2 (by omega) hload4_0 hbad0 U hU_sub hU_peel (Or.inl ⟨hC4_0, by omega⟩)
    exact close_of_bal6_ord_score L L3 hL3 hsize hlin hcov hb3 hMcore H c3 hc3 S hS_cov
      cols hcols_inj hS_v0_le6 d3 (fun _ => rfl) P N1 N2 tight2 rfl rfl rfl hP_disj hP_un hP_ne_v0
      ((le_of_eq hval.2.1).trans (min_le_left _ _)) Sch hval.2.2.1 hval.2.2.2.1 ord hord
  · have hC4_1 : (Finset.univ.filter fun c : Fin 6 => L0 c = 4).card = 1 := by omega
    obtain ⟨hsn18, hN1_ge3, c_lo, hlo2, hrest3⟩ := hC4_eq1_info hC4_1
    have hsum_need0 : ∑ v : Fin 13, need0 v = 4 * N1.card + 2 * N2.card - min 2 P.card := by
      have h1 := stage2_sum_L0 P N1 N2 hP_disj hP_un forbid L0 tight2_0 Sch0 ⟨ht0_sub, ht0_card, hSch0_c, hSch0_d, fun _ => rfl⟩
      have h2 := sum_load_eq_sum_need Sch0 need0 hSch0_c
      change ∑ c : Fin 6, L0 c = ∑ v : Fin 13, need0 v at h2; omega
    have h2N1_N2 : 2 * N1.card + N2.card = 10 := by
      have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
      have hmin2 : min 2 P.card = 2 := min_eq_left (by omega)
      rw [hmin2] at hsum_need0; have := hdeg.2.1; omega
    have hprof6 : (6 = 6 ∧ (Finset.univ.filter fun c : Fin 6 => L0 c = 4).card = 1 ∧
        3 ≤ N1.card ∧ 2 * N1.card + N2.card = 10 ∧
        ∃ c_lo : Fin 6, L0 c_lo = 2 ∧ ∀ c : Fin 6, L0 c ≠ 4 → c ≠ c_lo → L0 c = 3) :=
      ⟨rfl, hC4_1, hN1_ge3, h2N1_N2, c_lo, hlo2, fun c hne4 hnelo =>
        hrest3 c (fun hm => hne4 (mem_filter.mp hm).2) hnelo⟩
    obtain ⟨hpeel_full, hbad0⟩ := stage2_C4_one_or_two (Or.inr rfl) P N1 N2 hP_disj hP_un forbid L0
      hforb_N1 hforb_N2 hFcard_N1 hFinter hL0_le4 (Or.inl hprof6) tight2 Sch hval hmin hload4_0
    obtain ⟨U, hU_sub, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
    obtain ⟨ord, hord⟩ := stage2_peeled_to_ord_score P N1 N2 tight2 hP_disj hP_un L0 hL0_le4 Sch
      hval.2.2.1 hval.2.2.2.2 (by omega) hload4_0 hbad0 U hU_sub hU_peel (Or.inr ⟨by omega, by omega⟩)
    exact close_of_bal6_ord_score L L3 hL3 hsize hlin hcov hb3 hMcore H c3 hc3 S hS_cov
      cols hcols_inj hS_v0_le6 d3 (fun _ => rfl) P N1 N2 tight2 rfl rfl rfl hP_disj hP_un hP_ne_v0
      ((le_of_eq hval.2.1).trans (min_le_left _ _)) Sch hval.2.2.1 hval.2.2.2.1 ord hord

/-- Top-level balanced k=6 closer for `m = 5` (`|T| = 7`, `|P| >= 6`, 5 colors have `S c = starTri c ∪ tcol c`). -/
lemma close_of_bal6_H1_m5 (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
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
    (T : Finset (Finset (Fin 13))) (hT_def : T = L3.filter fun b => H.v0 ∉ b) (hT7 : T.card = 7)
    (hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    (cols : Fin 5 → Fin 6) (hcols_inj : Function.Injective cols)
    (tcol : Fin 5 → (Finset (Fin 13))) (htcol_inj : Function.Injective tcol)
    (htcol_T : ∀ c : Fin 5, tcol c ∈ T)
    (hS_eq : ∀ c : Fin 5, S (cols c) = H.starTri (cols c) ∪ tcol c) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := Finset.univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N1 := Finset.univ.filter fun v : Fin 13 => d3 v = 1
  let N2 := Finset.univ.filter fun v : Fin 13 => d3 v = 2
  let forbid : Fin 13 → Finset (Fin 5) := fun v => Finset.univ.filter fun c : Fin 5 => v ∈ S (cols c)
  obtain ⟨hP_disj, hP_un, hP_ne_v0, hS_v0_le6, hforb_N1, hforb_N2, hFcard, hFcard_N1, hFinter, hstar_pair⟩ :=
    bal6_forbid_props L L3 hL3 hlin hb3 H T hT_def d3 (fun _ => rfl) S cols hcols_inj tcol htcol_inj htcol_T hS_eq
  change Disjoint N1 N2 at hP_disj
  change P = N1 ∪ N2 at hP_un
  change ∀ v ∈ P, v ≠ H.v0 at hP_ne_v0
  change ∀ v ∈ N1, (forbid v).card ≤ 1 at hforb_N1
  change ∀ v ∈ N2, (forbid v).card ≤ 2 at hforb_N2
  change ∀ c : Fin 5, (P.filter fun v => c ∈ forbid v).card ≤ 5 at hFcard
  change ∀ c : Fin 5, (N1.filter fun v => c ∈ forbid v).card ≤ 2 at hFcard_N1
  change ∀ c1 c2 : Fin 5, c1 ≠ c2 → (P.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v).card ≤ 2 at hFinter
  change ∀ c1 c2 : Fin 5, c1 ≠ c2 → ((N1.filter fun v => c1 ∈ forbid v ∨ c2 ∈ forbid v) ∪ (N2.filter fun v => c1 ∈ forbid v ∧ c2 ∈ forbid v)).card ≤ 4 at hstar_pair
  change 6 ≤ P.card at hP_ge6
  have hdeg := (bal6_deg_bounds L L3 hL3 hsize hlin hb3 H T hT_def d3 (fun _ => rfl)).2 hT7 hP_ge6
  change P.card ≤ 8 ∧ N1.card ≤ 3 ∧ 4 * N1.card + 2 * N2.card - 2 ≤ 16 ∧
    (N1.card ≤ 2 → 4 * N1.card + 2 * N2.card - 2 ≤ 14) ∧
    (4 * N1.card + 2 * N2.card - 2 = 16 → N1.card = 3 ∧ N2.card = 3) ∧
    (N1.card = 2 → N2.card = 4) ∧ (N1.card = 1 → N2.card ≤ 6) at hdeg
  obtain ⟨tight2_0, ht0_sub, ht0_card, ht0_N1⟩ := exists_init_tight2 P N1 N2 hP_disj hP_un
  let need0 : Fin 13 → ℕ := fun v =>
    if v ∈ N1 then 4 - (if v ∈ tight2_0 then 1 else 0)
    else if v ∈ N2 then 2 - (if v ∈ tight2_0 then 1 else 0)
    else 0
  have hfeas0 : ∀ v : Fin 13, need0 v + (forbid v).card ≤ 5 := fun v => by
    dsimp only [need0]
    by_cases h1 : v ∈ N1
    · rw [if_pos h1]; have := hforb_N1 v h1; split_ifs <;> omega
    · by_cases h2 : v ∈ N2
      · rw [if_neg h1, if_pos h2]; have := hforb_N2 v h2; split_ifs <;> omega
      · rw [if_neg h1, if_neg h2, zero_add]; exact (card_le_univ _).trans (by rw [Fintype.card_fin])
  obtain ⟨Sch0, _, hSch0_c, hSch0_d, _, hcut0⟩ := exists_global_balanced_schedule forbid need0 hfeas0
  obtain ⟨hL0_le4, _, _, hm5_res, hnot_sub⟩ :=
    bal6_load_bounds (Or.inl rfl) P N1 N2 tight2_0 hP_disj hP_un ht0_sub ht0_card ht0_N1
      (fun h => by omega)
      (fun _ => ⟨hP_ge6, hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2.1, hdeg.2.2.2.2.1, hdeg.2.2.2.2.2.1, hdeg.2.2.2.2.2.2⟩)
      Sch0 forbid need0 (fun _ => rfl) hSch0_c hSch0_d hforb_N1 hforb_N2 hFcard hFcard_N1 hFinter hstar_pair hcut0
  let L0 : Fin 5 → ℕ := fun c => (Finset.univ.filter fun v : Fin 13 => c ∈ Sch0 v).card
  change ∀ c : Fin 5, L0 c ≤ 4 at hL0_le4
  obtain ⟨hN1_le1_le3, hN1_2_C4, hN1_3_C4⟩ := hm5_res rfl
  change N1.card ≤ 1 → ∀ c : Fin 5, L0 c ≤ 3 at hN1_le1_le3
  change N1.card = 2 → (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card ≤ 1 at hN1_2_C4
  change N1.card = 3 → (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card ≤ 3 ∧
    ((Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 3 →
      ∃ c_lo c_3 : Fin 5, c_lo ≠ c_3 ∧ L0 c_lo = 1 ∧ L0 c_3 = 3) at hN1_3_C4
  have hP_part : P.card = N1.card + N2.card := by rw [hP_un, card_union_of_disjoint hP_disj]
  have hC4_le3 : (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card ≤ 3 := by
    by_cases h1 : N1.card ≤ 1
    · have hem : (Finset.univ.filter fun c : Fin 5 => L0 c = 4) = ∅ := by
        ext c; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := hN1_le1_le3 h1 c; omega
      rw [hem, card_empty]; omega
    · by_cases h2 : N1.card = 2
      · exact (hN1_2_C4 h2).trans (by omega)
      · have h3 : N1.card = 3 := by have := hdeg.2.1; omega
        exact (hN1_3_C4 h3).1
  by_cases hC4_3 : (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 3
  · -- C4.card = 3 => N1 = 3, N2 = 3, tight2_0 ⊆ N1, loads = (4,4,4,3,1)! Use stage2_C4_three directly!
    have hN1_3 : N1.card = 3 := by
      by_contra hne
      by_cases h1 : N1.card ≤ 1
      · obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card)
        have := hN1_le1_le3 h1 c; have := (mem_filter.mp hc).2; omega
      · have h2 : N1.card = 2 := by have := hdeg.2.1; omega
        have := hN1_2_C4 h2; omega
    have hN2_3 : N2.card = 3 := by
      have h4_le : 4 * N1.card + 2 * N2.card - 2 ≤ 16 := hdeg.2.2.1
      have h4_le' : 4 * N1.card + 2 * N2.card ≤ 18 := by
        have := Nat.sub_le_iff_le_add.mp h4_le; exact this
      linarith
    have ht0_eq2 : tight2_0.card = 2 := by rw [ht0_card, min_eq_left (by omega)]
    have ht0_sub_N1 : tight2_0 ⊆ N1 := by
      have heq : tight2_0 ∩ N1 = tight2_0 := eq_of_subset_of_card_le inter_subset_left (by rw [ht0_N1, min_eq_left (by omega)]; omega)
      exact heq ▸ inter_subset_right
    obtain ⟨c_lo, c_3, hne_lo3, hL1, hL3_c3⟩ := (hN1_3_C4 hN1_3).2 hC4_3
    obtain ⟨Sch', ord, hcard', hdisj', hord⟩ :=
      stage2_C4_three P N1 N2 tight2_0 hP_disj hP_un hN1_3 hN2_3 ht0_sub_N1 ht0_eq2
        Sch0 forbid hSch0_c hSch0_d hforb_N1 hforb_N2 hFcard_N1 hcut0 hC4_3 c_lo c_3 hne_lo3 hL1 hL3_c3
    exact close_of_bal6_ord_score L L3 hL3 hsize hlin hcov hb3 hMcore H c3 hc3 S hS_cov
      cols hcols_inj hS_v0_le6 d3 (fun _ => rfl) P N1 N2 tight2_0 rfl rfl rfl hP_disj hP_un hP_ne_v0
      (by omega) Sch' (fun x => (hcard' x).trans (hSch0_c x)) hdisj' ord hord
  · -- C4.card <= 2: run Stage 2 minimizer!
    obtain ⟨tight2, Sch, hval, hmin⟩ := exists_stage2_min P N1 N2 forbid L0 tight2_0 Sch0
      ⟨ht0_sub, ht0_card, hSch0_c, hSch0_d, fun _ => rfl⟩
    have hC4_1_of_N2 : 4 ≤ N2.card → (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card ≤ 1 := by
      intro hN2_4
      by_cases h1 : N1.card ≤ 1
      · have hem : (Finset.univ.filter fun c : Fin 5 => L0 c = 4) = ∅ := by
          ext c; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          have := hN1_le1_le3 h1 c; omega
        rw [hem, card_empty]; omega
      · by_cases h2 : N1.card = 2
        · exact hN1_2_C4 h2
        · have h3 : N1.card = 3 := by have := hdeg.2.1; omega
          have h4_le' : 4 * N1.card + 2 * N2.card ≤ 18 := Nat.sub_le_iff_le_add.mp hdeg.2.2.1
          linarith
    have hload4_0 : stage2Load4Bad N1 L0 Sch = 0 :=
      stage2_load4_bad_zero (by omega) P N1 N2 hP_disj hP_un forbid L0 hforb_N2
        hC4_1_of_N2 hnot_sub tight2 Sch hval hmin
    by_cases hC4_0 : (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 0
    · have hL0_le3 : ∀ c : Fin 5, L0 c ≤ 3 := fun c => by
        have hne4 : L0 c ≠ 4 := fun h => by
          have hpos : 0 < (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card :=
            card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h⟩⟩
          omega
        have := hL0_le4 c; omega
      have hpeel4 := stage2_C4_zero (Or.inl rfl) P N1 N2 hP_disj hP_un
        (fun _ => by have : min 2 P.card ≤ 2 := min_le_left _ _; omega)
        forbid L0 hforb_N1 hforb_N2 hFinter hL0_le3 tight2 Sch hval hmin
      obtain ⟨U, hU_sub, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
      have hbad0 : stage2BadC4Pair P L0 tight2 Sch = 0 := by
        dsimp only [stage2BadC4Pair]; rw [if_neg]; omega
      obtain ⟨ord, hord⟩ := stage2_peeled_to_ord_score P N1 N2 tight2 hP_disj hP_un L0 hL0_le4 Sch
        hval.2.2.1 hval.2.2.2.2 (by omega) hload4_0 hbad0 U hU_sub hU_peel (Or.inl ⟨hC4_0, by omega⟩)
      exact close_of_bal6_ord_score L L3 hL3 hsize hlin hcov hb3 hMcore H c3 hc3 S hS_cov
        cols hcols_inj hS_v0_le6 d3 (fun _ => rfl) P N1 N2 tight2 rfl rfl rfl hP_disj hP_un hP_ne_v0
        ((le_of_eq hval.2.1).trans (min_le_left _ _)) Sch hval.2.2.1 hval.2.2.2.1 ord hord
    · have hN1_ge2 : 2 ≤ N1.card := by
        by_contra hlt
        obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card)
        have := hN1_le1_le3 (by omega) c; have := (mem_filter.mp hc).2; omega
      have hprof5 :
          (5 = 5 ∧ (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 1 ∧
            ((N1.card = 2 ∧ N2.card = 4) ∨ (N1.card = 3 ∧ N2.card = 3))) ∨
          (5 = 5 ∧ (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 2 ∧
            N1.card = 3 ∧ N2.card = 3) := by
        by_cases h2 : N1.card = 2
        · have hN2_4 := hdeg.2.2.2.2.2.1 h2
          have hC4_1 : (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 1 := by have := hN1_2_C4 h2; omega
          exact Or.inl ⟨rfl, hC4_1, Or.inl ⟨h2, hN2_4⟩⟩
        · have hN1_3 : N1.card = 3 := by have := hdeg.2.1; omega
          have hN2_3 : N2.card = 3 := by
            have h4_le' : 4 * N1.card + 2 * N2.card ≤ 18 := Nat.sub_le_iff_le_add.mp hdeg.2.2.1
            linarith
          by_cases hC4_1 : (Finset.univ.filter fun c : Fin 5 => L0 c = 4).card = 1
          · exact Or.inl ⟨rfl, hC4_1, Or.inr ⟨hN1_3, hN2_3⟩⟩
          · exact Or.inr ⟨rfl, by omega, hN1_3, hN2_3⟩
      obtain ⟨hpeel_full, hbad0⟩ := stage2_C4_one_or_two (Or.inl rfl) P N1 N2 hP_disj hP_un forbid L0
        hforb_N1 hforb_N2 hFcard_N1 hFinter hL0_le4 (Or.inr hprof5) tight2 Sch hval hmin hload4_0
      obtain ⟨U, hU_sub, hU_peel, hU_card⟩ := exists_maxPeel_witness L0 tight2 Sch
      obtain ⟨ord, hord⟩ := stage2_peeled_to_ord_score P N1 N2 tight2 hP_disj hP_un L0 hL0_le4 Sch
        hval.2.2.1 hval.2.2.2.2 (by omega) hload4_0 hbad0 U hU_sub hU_peel (Or.inr ⟨by omega, by omega⟩)
      exact close_of_bal6_ord_score L L3 hL3 hsize hlin hcov hb3 hMcore H c3 hc3 S hS_cov
        cols hcols_inj hS_v0_le6 d3 (fun _ => rfl) P N1 N2 tight2 rfl rfl rfl hP_disj hP_un hP_ne_v0
        ((le_of_eq hval.2.1).trans (min_le_left _ _)) Sch hval.2.2.1 hval.2.2.2.1 ord hord

end E19H1Bal6Stage2

open Finset E19H1Infra E19H1Bal6Stage2 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro L L3 hsize hlin hcov hb3 hMcore v0 hv0 Star T star hstar_inj hstar_mem c3 S hc3 hS_cov hcases
  obtain ⟨H, hv0H, hstarH⟩ := build_H1Star_from_star L hlin hb3 v0 hv0 star hstar_inj
    (fun c => by
      have hm := hstar_mem c
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp (mem_filter.mp hm).1).2, (mem_filter.mp hm).2⟩)
  have hT_eq : T = L3.filter fun b => H.v0 ∉ b := by dsimp only [T]; rw [hv0H]
  rcases hcases with ⟨hT6, cols, tcol, hci, hti, htT, hSeq⟩ | ⟨hT7, hP_ge6, cols, tcol, hci, hti, htT, hSeq⟩
  · exact close_of_bal6_H1_m6 L L3 rfl hsize hlin hcov hb3 hMcore H T hT_eq hT6
      c3 hc3 S hS_cov cols hci tcol hti htT (fun i => by rw [hSeq i, hstarH])
  · exact close_of_bal6_H1_m5 L L3 rfl hsize hlin hcov hb3 hMcore H T hT_eq hT7 hP_ge6
      c3 hc3 S hS_cov cols hci tcol hti htT (fun i => by rw [hSeq i, hstarH])
