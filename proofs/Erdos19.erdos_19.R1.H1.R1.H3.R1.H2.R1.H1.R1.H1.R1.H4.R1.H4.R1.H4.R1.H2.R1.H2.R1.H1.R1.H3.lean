import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H3` (`n = 13`, `n_4 = 1`, `Δ = 6`, `11 ≤ |L_3| ≤ 12`, `C3` Pasch)

Uses the shared `D6Star` engine, `exists_k7_1_1`, `close_of_k7_precover_free4`,
and `close_k7_C3_le6_n4_1` to derive `False` from `hMcore`.
-/


/-
# Shared Engine for `n = 13`, `Δ_{L_3} = 6`, `n_4 ∈ {1, 2}`
-/

namespace E19D6N4Engine

open Finset
open scoped Classical

abbrev Block13 := Finset (Fin 13)

/-- General pair-degree upper bound: `d_2(v) + 2 d_{L_3}(v) ≤ 12` for any linear space on `Fin 13`. -/
lemma deg_le_12_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  change B2.card + 2 * B3.card ≤ 12; omega

/-- Exact pair-degree identity when all blocks have size at most 4:
`d_2(v) + 2 d_{L_3}(v) + d_4(v) = 12`. -/
lemma deg_eq_12_le4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  let B4 := (L.filter fun b => b.card = 4).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + B4.card := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b.card = 4 then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hle := hb4 b (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        split_ifs <;> omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext b; simp only [B3, B4, mem_filter]
    constructor
    · rintro ⟨⟨⟨hbL, _⟩, hvb⟩, hc4⟩; exact ⟨⟨hbL, hc4⟩, hvb⟩
    · rintro ⟨⟨hbL, hc4⟩, hvb⟩; exact ⟨⟨⟨hbL, by omega⟩, hvb⟩, hc4⟩
  change B2.card + 2 * B3.card + B4.card = 12; omega

/-- Star structure for `Δ_{L_3} = 6` (works for any `n_4`; all 6 star blocks must be triples!). -/
structure D6Star (L : Finset Block13) where
  v0 : Fin 13
  starTri : Fin 6 → Block13
  colOf : Fin 13 → Fin 6
  hstar_mem : ∀ c : Fin 6, starTri c ∈ L.filter fun b => 3 ≤ b.card
  hstar_card : ∀ c : Fin 6, (starTri c).card = 3
  hstar_v0 : ∀ c : Fin 6, v0 ∈ starTri c
  hstar_inj : Function.Injective starTri
  hstar_all : ∀ b ∈ L.filter fun b => 3 ≤ b.card, v0 ∈ b → ∃ c : Fin 6, starTri c = b
  hcol_mem : ∀ v : Fin 13, v ≠ v0 → v ∈ starTri (colOf v)
  hcol_unique : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c

lemma build_D6Star (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6) :
    ∃ H : D6Star L, H.v0 = v0 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let starTri : Fin 6 → Block13 := fun c => (eqv c).1
  have hpw : (Star : Set Block13).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hsub_u : Star.biUnion (fun b => b.erase v0) ⊆ univ.erase v0 := fun x hx => by
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
  have hsum_le : ∑ b ∈ Star, (b.erase v0).card ≤ 12 := by
    have hc := card_le_card hsub_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin] at hc
    exact hc
  have hge2 : ∀ b ∈ Star, 2 ≤ (b.erase v0).card := fun b hb => by
    have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
    rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  have heq2 : ∀ b ∈ Star, (b.erase v0).card = 2 := by
    intro b hb
    by_contra hne
    have hgt : 3 ≤ (b.erase v0).card := by have := hge2 b hb; omega
    have hsum_ge : 13 ≤ ∑ x ∈ Star, (x.erase v0).card := by
      rw [← add_sum_erase Star (fun x => (x.erase v0).card) hb]
      have hrest : 2 * (Star.erase b).card ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := by
        calc 2 * (Star.erase b).card = ∑ _x ∈ Star.erase b, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
      rw [card_erase_of_mem hb, hStar6] at hrest; omega
    omega
  have hcard3 : ∀ b ∈ Star, b.card = 3 := fun b hb => by
    have h1 := heq2 b hb
    rw [card_erase_of_mem (mem_filter.mp hb).2] at h1
    have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = univ.erase v0 := by
    refine eq_of_subset_of_card_le hsub_u ?_
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have hsum12 : ∑ b ∈ Star, (b.erase v0).card = 12 := by
      calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => heq2 b hb
        _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
    omega
  have hcov_v : ∀ v : Fin 13, v ≠ v0 → ∃ c : Fin 6, v ∈ starTri c := by
    intro v hne
    have hvmem : v ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ v⟩
    obtain ⟨b, hbS, hvb⟩ := mem_biUnion.mp hvmem
    exact ⟨eqv.symm ⟨b, hbS⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]; exact (mem_erase.mp hvb).2⟩
  let colOf : Fin 13 → Fin 6 := fun v => if h : v ≠ v0 then (hcov_v v h).choose else 0
  refine ⟨⟨v0, starTri, colOf,
    fun c => (mem_filter.mp (eqv c).2).1,
    fun c => hcard3 _ (eqv c).2,
    fun c => (mem_filter.mp (eqv c).2).2,
    fun c1 c2 h => eqv.injective (Subtype.ext h),
    fun b hbL3 hvb => ⟨eqv.symm ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]⟩,
    fun v hv => by dsimp only [colOf]; rw [dif_pos hv]; exact (hcov_v v hv).choose_spec,
    fun v hv c hvc => by
      dsimp only [colOf]; rw [dif_pos hv]
      set c1 := (hcov_v v hv).choose
      have hvc1 : v ∈ starTri c1 := (hcov_v v hv).choose_spec
      by_contra hne
      have hst_ne : starTri c1 ≠ starTri c := fun h => hne (eqv.injective (Subtype.ext h))
      have hsub : ({v0, v} : Block13) ⊆ starTri c1 ∩ starTri c :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (eqv c1).2).2, (mem_filter.mp (eqv c).2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvc1, hvc⟩))
      have hle := (card_le_card hsub).trans (hlin (starTri c1) (mem_filter.mp (mem_filter.mp (eqv c1).2).1).1
        (starTri c) (mem_filter.mp (mem_filter.mp (eqv c).2).1).1 hst_ne)
      rw [card_pair hv.symm] at hle; omega⟩, rfl⟩

/-- Set of star colors hit by a block `t ∉ Star`. -/
def D6Star.hit {L : Finset Block13} (H : D6Star L) (t : Block13) : Finset (Fin 6) :=
  t.image H.colOf

/-- Set of star colors available (disjoint) for a block `t ∉ Star`. -/
def D6Star.avail {L : Finset Block13} (H : D6Star L) (t : Block13) : Finset (Fin 6) :=
  Finset.univ \ H.hit t

lemma D6Star.hit_mem_iff {L : Finset Block13} (H : D6Star L)
    (t : Block13) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.hit t ↔ (t ∩ H.starTri c).Nonempty := by
  constructor
  · intro hc
    obtain ⟨x, hxt, rfl⟩ := mem_image.mp hc
    exact ⟨x, mem_inter.mpr ⟨hxt, H.hcol_mem x (fun h => hv0t (h ▸ hxt))⟩⟩
  · rintro ⟨x, hx⟩
    have hxt := (mem_inter.mp hx).1
    have hxs := (mem_inter.mp hx).2
    have hne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact mem_image.mpr ⟨x, hxt, H.hcol_unique x hne c hxs⟩

lemma D6Star.avail_iff_disjoint {L : Finset Block13} (H : D6Star L)
    (t : Block13) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.avail t ↔ Disjoint t (H.starTri c) := by
  simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, H.hit_mem_iff t hv0t c,
    not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

lemma D6Star.hit_card_eq {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (t : Block13) (htT : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.hit t).card = t.card := by
  have htL : t ∈ L := (mem_filter.mp (mem_filter.mp htT).1).1
  have hv0t : H.v0 ∉ t := (mem_filter.mp htT).2
  refine card_image_of_injOn fun x hx y hy hxy => ?_
  by_contra hne
  have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ mem_coe.mp hx)
  have hyne : y ≠ H.v0 := fun h => hv0t (h ▸ mem_coe.mp hy)
  let c := H.colOf x
  have hxs : x ∈ H.starTri c := H.hcol_mem x hxne
  have hys : y ∈ H.starTri c := by
    have h1 := H.hcol_mem y hyne; rwa [← hxy] at h1
  have hts : t ≠ H.starTri c := fun h => hv0t (h ▸ H.hstar_v0 c)
  have hsub : ({x, y} : Block13) ⊆ t ∩ H.starTri c :=
    insert_subset (mem_inter.mpr ⟨mem_coe.mp hx, hxs⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_coe.mp hy, hys⟩))
  have hle := (card_le_card hsub).trans (hlin t htL (H.starTri c) (mem_filter.mp (H.hstar_mem c)).1 hts)
  rw [card_pair hne] at hle; omega

lemma D6Star.avail_card_eq {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (t : Block13) (htT : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.avail t).card = 6 - t.card := by
  rw [D6Star.avail, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    H.hit_card_eq hlin t htT]

/-- At most 4 blocks of `T` can hit any two distinct star colors `c₁ ≠ c₂`. -/
lemma D6Star.card_hit_two_le_four {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c₁ c₂ : Fin 6) (hne : c₁ ≠ c₂) :
    (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
      fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t).card ≤ 4 := by
  let F := ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
    fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t
  let P1 := (H.starTri c₁).erase H.v0
  let P2 := (H.starTri c₂).erase H.v0
  have hP1 : P1.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c₁), H.hstar_card c₁]
  have hP2 : P2.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c₂), H.hstar_card c₂]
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
          have h := (hpair t2 h2').choose_spec.2; rwa [← heq] at h
        have hp_ne : p.1 ≠ p.2 := by
          intro hpeq
          have h1c := H.hcol_unique p.1 (mem_erase.mp (mem_product.mp hp1).1).1 c₁ (mem_erase.mp (mem_product.mp hp1).1).2
          have h2c := H.hcol_unique p.2 (mem_erase.mp (mem_product.mp hp1).2).1 c₂ (mem_erase.mp (mem_product.mp hp1).2).2
          exact hne (h1c.symm.trans (hpeq ▸ h2c))
        have hsub : ({p.1, p.2} : Block13) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hp_in1.1, hp_in2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp_in1.2, hp_in2.2⟩))
        have hc := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1
          t2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2').1).1).1 htne)
        rw [card_pair hp_ne] at hc; omega)
  rw [card_product, hP1, hP2] at hle; exact hle

/-- Lower bound on `L2`-edges at `v ≠ v0` disjoint from `Sc`, using `(Sc.erase v0).card`. -/
lemma D6Star.avail_lb_v0 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Sc : Block13) (v : Fin 13) (hvne : v ≠ H.v0) (hvnotSc : v ∉ Sc) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (Sc.erase H.v0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc.erase H.v0, e = {v, w} := by
    intro e he
    have heEv := (mem_filter.mp he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mem_filter.mp (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mem_filter.mp (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, mem_erase.mpr ⟨hwne_v0, hwSc⟩, he_eq⟩
  have hbad_le : Ebad.card ≤ (Sc.erase H.v0).card :=
    card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else H.v0)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  change Ev.card - (Sc.erase H.v0).card ≤ (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- Improved `+1` lower bound when some `L3`-block `B` through `v` hits `Sc.erase v0`. -/
lemma D6Star.avail_lb_v0_hit {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Sc : Block13) (v : Fin 13) (hvne : v ≠ H.v0) (hvnotSc : v ∉ Sc)
    (B : Block13) (hBL3 : B ∈ L.filter fun b => 3 ≤ b.card) (hvB : v ∈ B)
    (w0 : Fin 13) (hw0B : w0 ∈ B) (hw0Sc : w0 ∈ Sc.erase H.v0) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 - (Sc.erase H.v0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hmap : ∀ e ∈ Ebad, ∃ w ∈ (Sc.erase H.v0).erase w0, e = {v, w} := by
    intro e he
    have heEv := (mem_filter.mp he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mem_filter.mp (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mem_filter.mp (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    have hwne_w0 : w ≠ w0 := by
      intro hww0
      have hBL : B ∈ L := (mem_filter.mp hBL3).1
      have hB3 : 3 ≤ B.card := (mem_filter.mp hBL3).2
      have hene : e ≠ B := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ B :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvB⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hww0.symm ▸ hw0B⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 B hBL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, mem_erase.mpr ⟨hwne_w0, mem_erase.mpr ⟨hwne_v0, hwSc⟩⟩, he_eq⟩
  have hbad_le : Ebad.card ≤ ((Sc.erase H.v0).erase w0).card :=
    card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else H.v0)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  rw [card_erase_of_mem hw0Sc] at hbad_le
  have hpos : 1 ≤ (Sc.erase H.v0).card := card_pos.mpr ⟨w0, hw0Sc⟩
  change Ev.card + 1 - (Sc.erase H.v0).card ≤ (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- Staircase matching theorem. -/
lemma staircase_matching (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : Block13 := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset Block13 := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : Block13) : Block13 := if e ⊆ A' then e else e \ A'
      let BAD : Block13 := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mem_filter.mp h1).1
            have he2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : Block13) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset Block13 := insert ({v, w} : Block13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : Block13) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset Block13 := insert ({v, w} : Block13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩

/-- Dynamic sequential precover with `future_in_A` slack and `staircase_matching`. -/
lemma build_precover_dynamic_future (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Block13)
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by
      ext t'; simp
    rw [hfilt]
    have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : Block13 → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2 (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_deg : ∀ j : Fin Iact.card, j.1 + 1 ≤ (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
      have hj_le : j.1 ≤ (emb j).1 := by
        have hmono : ∀ n : ℕ, ∀ (a : Fin Iact.card), a.1 = n → a.1 ≤ (emb a).1 := by
          intro n
          induction n with
          | zero => intro a ha; omega
          | succ n ihn =>
            intro a ha
            let a' : Fin Iact.card := ⟨n, by omega⟩
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono (by change n < a.1; omega)
            change n ≤ (emb a').1 at h1; change (emb a').1 < (emb a).1 at h2; omega
        exact hmono j.1 j rfl
      have hmemI : emb j ∈ Iact := orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mem_filter.mp hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨he2v, hdj⟩ := mem_filter.mp heA
        obtain ⟨heL, hec2, hve⟩ := mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert card_le_card hsub_av using 2
      change (emb j).1 + 1 + min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj hfAct_deg
    let M' : Fin (s + 1) → Finset Block13 := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M' = usedE ∪ Mnew := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
        · exact Or.inr hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact ⟨⟨s, by omega⟩, by simp [M', hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE := disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with h
      · exact hsub ⟨i.1, h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i; dsimp only [M']; split_ifs with h
      · exact hmatch ⟨i.1, h⟩
      · exact hMnew_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with h
      · exact hdisjS ⟨i.1, h⟩ e he
      · have hti : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hti]; exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card =
          (if v ∈ A t then 1 else 0) + fut v := by
        have hdisj_f : Disjoint (if v ∈ A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2 => ?_
            rw [mem_singleton.mp h1] at h2; have := (mem_filter.mp h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAf ▸ hvA)
          have hiI : i ∈ Iact := mem_filter.mpr ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i) + 1 ≤ _ at hinc
          change need (f i) - fut (f i) ≤ _
          change need (f i) - (1 + fut (f i)) ≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0 + fut v) ≤ mdegPrev v at hcov_prev
        omega

lemma acyclic_of_card_le_two (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (hT : T.card ≤ 2) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT
  refine ⟨x, hxB, ?_⟩
  by_contra hgt
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < (E.filter fun e => x ∈ e ∧ e ⊆ B).card)
  have h1 := mem_filter.mp he1; have h2 := mem_filter.mp he2
  have he1_eq : e1 = B := eq_of_subset_of_card_le h1.2.2 (by rw [hE2 e1 h1.1]; exact hB2)
  have he2_eq : e2 = B := eq_of_subset_of_card_le h2.2.2 (by rw [hE2 e2 h2.1]; exact hB2)
  exact h12 (he1_eq.trans he2_eq.symm)

lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

lemma close_of_k6_precover (L : Finset Block13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset Block13)
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e)
    (s₁ s₂ : Fin 13)
    (hrem7 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 7)
    (hrem6 : ∀ v : Fin 13, v ≠ s₁ → v ≠ s₂ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6) :
    False := by
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨6, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem7 v; omega
  · have hT_sub : (Finset.univ.filter fun v : Fin 13 =>
        6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) ⊆ {s₁, s₂} := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      by_contra hnot
      have h1 : v ≠ s₁ := fun h => hnot (h ▸ mem_insert_self v {s₂})
      have h2 : v ≠ s₂ := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self v))
      have := hM_le v; have := hrem6 v h1 h2; omega
    exact acyclic_of_card_le_two _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) _
      ((card_le_card hT_sub).trans (card_insert_le _ _))

/-- Close `hMcore` from a `k = 7` precover on `P = {v | d_{L3}(v) ≤ 2}` leaving at most 1 tight vertex `s`.
Works for ANY linear space on `Fin 13` (any `n_4`)! -/
lemma close_of_k7_precover_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 7 → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let rem (N : Fin 7 → Finset Block13) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin 7 → Finset Block13) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Q m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Q m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩, hNmax⟩ := hmax_ex
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_le_12_any L hsize hlin hcov v
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
      have := card_le_card hsub
      change rem N v ≤ _ at this; change _ + 2 * d3 v ≤ 12 at h12; omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v
    let C3 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin 7) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsum7 : CF.card + C3.card + C2.card = 7 := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin 7, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_match _ e1 (hex_c e1 h1).choose_spec e2 (heq ▸ (hex_c e2 h2).choose_spec) hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ c hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsum7
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v => rem N v = 6) → s ∈ e := by
    intro e he heT
    by_contra hsnot
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
    have huT : rem N u = 6 := (mem_filter.mp (heT (mem_insert_self u {w}))).2
    have hwT : rem N w = 6 := (mem_filter.mp (heT (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have hdu3 : 3 ≤ d3 u := by
      by_contra hlt; have hdu2 : d3 u ≤ 2 := by omega
      have := (hN_P u hdu2).trans (hP5 u hdu2 hus); omega
    have hdw3 : 3 ≤ d3 w := by
      by_contra hlt; have hdw2 : d3 w ≤ 2 := by omega
      have := (hN_P w hdw2).trans (hP5 w hdw2 hws); omega
    let Fu := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fw := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e' ∈ N c, w ∉ e')
    have hfu : 4 ≤ Fu.card := by
      have hfc := hfree_card u
      have h12 := deg_le_12_any L hsize hlin hcov u
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * d3 u ≤ 12 at h12
      change _ + rem N u = _ at hsp
      change Fu.card + d3 u + _ = 7 at hfc; omega
    have hfw : 4 ≤ Fw.card := by
      have hfc := hfree_card w
      have h12 := deg_le_12_any L hsize hlin hcov w
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * d3 w ≤ 12 at h12
      change _ + rem N w = _ at hsp
      change Fw.card + d3 w + _ = 7 at hfc; omega
    have hinter_pos : (Fu ∩ Fw).Nonempty := by
      have hu_add := card_union_add_card_inter Fu Fw
      have hle7 : (Fu ∪ Fw).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      exact card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hinter_pos
    obtain ⟨hcu, hcw⟩ := mem_inter.mp hc0
    obtain ⟨huA, huE⟩ := (mem_filter.mp hcu).2
    obtain ⟨hwA, hwE⟩ := (mem_filter.mp hcw).2
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then insert ({u, w} : Block13) (N c0) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Block13) (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'; exact Or.inl rfl; exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp⟩
        · by_cases h : c = c0
          · subst h; exact ⟨c, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h; exact insert_subset heL2 (hN_sub c0); exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match c0 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huA A h hxA; exact hwA A h hxA
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact disjoint_insert_left.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h3; exact disjoint_insert_right.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
        exact (card_le_card hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) → Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j => simp only [toFun, Fin.cases_succ] at hab; exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_zero]; exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_succ]; exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

lemma exists_staircase_enum (At : Block13) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Block13 := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega

/-- Weighted shortest-augmenting-path cut lemma for `(E_1, E_2)` lexicographic minimization. -/
private lemma weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- Lexicographically minimized weighted schedule: minimizes primary energy `∑ (a(c) + weight c)^2`,
and among primary minimizers minimizes secondary penalty `∑ i, ∑ c ∈ S i, pen i c`. -/
lemma exists_weighted_lex_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let E2 := fun S : Fin m → Finset (Fin k) =>
    ∑ i : Fin m, ∑ c ∈ S i, pen i c
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)

end E19D6N4Engine


/-
# Coloring Lemmas for `n = 13`, `Δ_{L_3} = 6`, `n_4 ∈ {1, 2}`
1. `exists_k6_l1`: `|T| ≤ 6 ∧ ¬C2 ∧ ¬C3 ∧ n_4 ≤ 2 →` 1-to-1 matching `T → Fin 6` avoiding `hit`.
2. `exists_k7_1_1`: `|T| ≤ 7 ∧ ¬C2 ∧ n_4 ≤ 2 →` 1-to-1 matching `T → Fin 7` avoiding `hit` on `< 6`.
3. `exists_k7_1_2_of_C2`: `|T| = 7 ∧ C2 ∧ n_4 ≤ 2 →` disjoint `t₁, t₂ ∈ T` + 1-to-1 matching of `T \ {t₁, t₂}` into `Fin 6 \ {c0}`.
-/

namespace E19D6N4Color

open Finset E19D6N4Engine
open scoped Classical

/-- Hall-7 matching for `|T| ≤ 7`, `n_4 ≤ 2`, `¬C2` (always holds even with Pasch `C3`!). -/
lemma exists_k7_1_1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_le7 : T.card ≤ 7)
    (hn4 : (T.filter fun b => b.card = 4).card ≤ 2)
    (hnoC2 : T.card = 7 → ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t) :
    ∃ f : ↑T → Fin 7, Function.Injective f ∧
      ∀ (t : ↑T) (c : Fin 6), f t = c.castSucc → c ∈ H.avail t.1 := by
  let avail7 (t : ↑T) : Finset (Fin 7) := insert (6 : Fin 7) ((H.avail t.1).image Fin.castSucc)
  have hhall : ∀ A : Finset ↑T, A.card ≤ (A.biUnion avail7).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U6 : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hU_eq : A.biUnion avail7 = insert (6 : Fin 7) (U6.image Fin.castSucc) := by
      ext x; simp only [mem_biUnion, avail7, mem_insert, mem_image, U6]
      constructor
      · rintro ⟨t, htA, rfl | ⟨c, hc, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, ⟨t, htA, hc⟩, rfl⟩
      · rintro (rfl | ⟨c, ⟨t, htA, hc⟩, rfl⟩)
        · exact ⟨t0, ht0A, Or.inl rfl⟩
        · exact ⟨t, htA, Or.inr ⟨c, hc, rfl⟩⟩
    have h6not : (6 : Fin 7) ∉ U6.image Fin.castSucc := by
      intro hm; obtain ⟨c, _, hc⟩ := mem_image.mp hm
      have := congrArg Fin.val hc; change c.val = 6 at this; omega
    have hU_card : (A.biUnion avail7).card = U6.card + 1 := by
      rw [hU_eq, card_insert_of_notMem h6not, card_image_of_injective _ (Fin.castSucc_injective 6)]
    have hU6_ge2 : 2 ≤ U6.card := by
      have hsub : H.avail t0.1 ⊆ U6 := subset_biUnion_of_mem (fun t : ↑T => H.avail t.1) ht0A
      have hav := H.avail_card_eq hlin t0.1 (hT_sub t0.2)
      have ht04 := hb4 t0.1 (mem_filter.mp (mem_filter.mp (hT_sub t0.2)).1).1
      have := card_le_card hsub; omega
    have hA_leT : A.card ≤ T.card := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe])
    by_contra hlt
    have hU6_lt : U6.card + 1 < A.card := by rw [hU_card] at hlt; omega
    have hU6_cases : U6.card = 2 ∨ U6.card = 3 ∨ U6.card = 4 ∨ U6.card = 5 := by omega
    rcases hU6_cases with h2 | h3 | h4 | h5
    · -- |U6| = 2, |A| >= 4 => all >=4 blocks in A are 4-blocks!
      have hsub4 : A.image Subtype.val ⊆ T.filter fun b => b.card = 4 := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav := H.avail_card_eq hlin t'.1 (hT_sub t'.2)
        have hleU := card_le_card (subset_biUnion_of_mem (fun x : ↑T => H.avail x.1) ht'A)
        have h4 := hb4 t'.1 (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).1
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).2
        change (H.avail t'.1).card ≤ U6.card at hleU; omega
      have hc := (card_le_card hsub4).trans hn4
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U6| = 3 or 4, |A| >= 5 => |univ \ U6| >= 2 => pick c1 != c2 in univ \ U6 => >=5 blocks hit c1 and c2!
      have hcomp_ge2 : 2 ≤ (Finset.univ \ U6).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ U6).card)
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U6, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mem_filter.mpr ⟨hT_sub t'.2, hnotU c₁ hc₁, hnotU c₂ hc₂⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · have hcomp_ge2 : 2 ≤ (Finset.univ \ U6).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ U6).card)
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U6, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mem_filter.mpr ⟨hT_sub t'.2, hnotU c₁ hc₁, hnotU c₂ hc₂⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U6| = 5, |A| = 7 => T.card = 7, A = univ, univ \ U6 = {c0} => C2!
      have hT7 : T.card = 7 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe]; omega)
      have hcomp1 : (Finset.univ \ U6).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT, hc0av⟩ := hnoC2 hT7 c0
      have hc0U : c0 ∈ U6 := mem_biUnion.mpr ⟨⟨t, htT⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U6 := (mem_sdiff.mp (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail7).mp hhall
  refine ⟨f, hfinj, fun t c hft => ?_⟩
  have hmem := hfav t
  rw [hft] at hmem
  rcases mem_insert.mp hmem with h6 | himg
  · have := congrArg Fin.val h6; change c.val = 6 at this; omega
  · obtain ⟨c', hc', hcc⟩ := mem_image.mp himg
    exact (Fin.castSucc_injective 6 hcc) ▸ hc'

end E19D6N4Color


namespace E19D6N4K6

open Finset E19D6N4Engine E19D6N4Color
open scoped Classical

/-- Degree identity for `D6Star` when all blocks have size `≤ 4`:
`d_2(v) + 2 d_T(v) + q_4(v) = 10` for every `v ≠ H.v0`. -/
lemma deg2_formula_D6 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (v : Fin 13) (hv : v ∈ univ.erase H.v0) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * (T.filter fun b => v ∈ b).card +
      ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 10 := by
  have hvne : v ≠ H.v0 := (mem_erase.mp hv).1
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
  have hL3_eq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) =
      insert (H.starTri (H.colOf v)) (T.filter fun b => v ∈ b) := by
    ext b; simp only [mem_filter, mem_insert, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb3⟩, hvb⟩
      by_cases hv0b : H.v0 ∈ b
      · obtain ⟨c, rfl⟩ := H.hstar_all b (mem_filter.mpr ⟨hbL, hb3⟩) hv0b
        exact Or.inl (congrArg H.starTri (H.hcol_unique v hvne c hvb).symm)
      · exact Or.inr ⟨⟨⟨hbL, hb3⟩, hv0b⟩, hvb⟩
    · rintro (rfl | ⟨⟨⟨hbL, hb3⟩, _⟩, hvb⟩)
      · exact ⟨mem_filter.mp (H.hstar_mem _), H.hcol_mem v hvne⟩
      · exact ⟨⟨hbL, hb3⟩, hvb⟩
  have hnot : H.starTri (H.colOf v) ∉ T.filter fun b => v ∈ b := fun h =>
    (mem_filter.mp (hT_sub (mem_filter.mp h).1)).2 (H.hstar_v0 _)
  have hL3_card : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card =
      1 + (T.filter fun b => v ∈ b).card := by
    rw [hL3_eq, card_insert_of_notMem hnot]; omega
  have hL4_eq : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) =
      (T.filter fun b => b.card = 4).filter fun b => v ∈ b := by
    ext b; simp only [mem_filter, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb4v⟩, hvb⟩
      refine ⟨⟨⟨⟨hbL, by omega⟩, fun hv0b => ?_⟩, hb4v⟩, hvb⟩
      obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mpr ⟨hbL, by omega⟩) hv0b
      have := H.hstar_card c; rw [hc] at this; omega
    · rintro ⟨⟨⟨⟨hbL, _⟩, _⟩, hb4v⟩, hvb⟩; exact ⟨⟨hbL, hb4v⟩, hvb⟩
  rw [hL3_card, hL4_eq] at h12; omega

private lemma pt_q0_b (W dT q4 sIn : ℕ) (hd5 : dT ≤ 5) (hq2 : q4 ≤ 2) (hq : q4 ≤ dT) (hs : sIn ≤ 1)
    (hs1 : sIn = 1 → dT ≤ 1)
    (hW : W = 1 + dT ∨ (dT ≤ 1 ∧ W = 1 + dT + (4 - 2 * dT - q4 - sIn))) :
    3 * W + 3 * dT + 3 * q4 + 3 * sIn ≤ 15 + dT * (dT - 1) + q4 * dT := by
  have : dT = 0 ∨ dT = 1 ∨ dT = 2 ∨ dT = 3 ∨ dT = 4 ∨ dT = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q1_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (_hd5 : dT ≤ 5) (hfbR : sR + dR ≤ 5) (hfbRc : sRc + dRc ≤ 1)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 1 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    4 * W + 4 * dT + 4 * sIn ≤ 16 + dR * (dR - 1) + dT * (dT - 1) := by
  subst hd
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 ∨ dR = 5 := by omega
  have h2 : dRc = 0 ∨ dRc = 1 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q1_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (_hd5 : dT ≤ 5) (hfbR : sR + dR ≤ 5) (hfbRc : sRc + dRc ≤ 1)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 1 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    8 * W ≤ 22 + 2 * dT + dR * (dR - 1) + 2 * (if dT = 0 then 1 else 0) := by
  subst hd
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 ∨ dR = 5 := by omega
  have h2 : dRc = 0 ∨ dRc = 1 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases hW with hW | ⟨_, hW⟩ <;> (try have := hd0 rfl) <;>
    simp only [Nat.add_zero, Nat.zero_add, reduceCtorEq, ↓reduceIte] at * <;> omega

private lemma pt_q2_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 4) (hfbRc : sRc + dRc ≤ 2)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 2 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    2 * W + 2 * sIn ≤ 4 + dR * (dR - 1) + 2 * (if dT = 0 then 1 else 0) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> split_ifs <;> omega

private lemma pt_q2_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 4) (hfbRc : sRc + dRc ≤ 2)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 2 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    12 * W ≤ 24 + 6 * dR + dR * (dR - 1) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q3_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 3) (hfbRc : sRc + dRc ≤ 3)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 3 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    4 * W + 4 * sIn ≤ 4 + 2 * sR + 2 * dR + dR * (dR - 1) + 4 * (if dT = 0 then 1 else 0) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> split_ifs <;> omega

private lemma pt_q3_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 3) (_hfbRc : sRc + dRc ≤ 3)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 3 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    3 * W ≤ 3 + 2 * sR + 2 * dR := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_sum46 (dT q4 sIn : ℕ) (hd5 : dT ≤ 5) (hq2 : q4 ≤ 2) (hq : q4 ≤ dT) (hs : sIn ≤ 1)
    (hs1 : sIn = 1 → dT ≤ 1) :
    3 * (1 + dT + ((if dT ≤ 1 then 4 - 2 * dT - q4 else 0) - sIn)) + 3 * dT + 3 * q4 + 3 * sIn ≤
      15 + dT * (dT - 1) + q4 * dT := by
  have : dT = 0 ∨ dT = 1 ∨ dT = 2 ∨ dT = 3 ∨ dT = 4 ∨ dT = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Helper: pick two distinct tight vertices `s₁, s₂` preferring `P_1`, then `P_{2,0}`, then `P_{2,1}`. -/
private lemma exists_two_tight (V' : Finset (Fin 13)) (hV' : 2 ≤ V'.card)
    (need0 : Fin 13 → ℕ) :
    ∃ s₁ s₂ : Fin 13, s₁ ∈ V' ∧ s₂ ∈ V' ∧ s₁ ≠ s₂ ∧
      (∀ v ∈ V', v ≠ s₁ → v ≠ s₂ → need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂) := by
  obtain ⟨s₁, hs₁V', hs₁max⟩ := exists_max_image V' need0 (card_pos.mp (by omega))
  have her_pos : 0 < (V'.erase s₁).card := by rw [card_erase_of_mem hs₁V']; omega
  obtain ⟨s₂, hs₂er, hs₂max⟩ := exists_max_image (V'.erase s₁) need0 (card_pos.mp her_pos)
  refine ⟨s₁, s₂, hs₁V', mem_of_mem_erase hs₂er, (mem_erase.mp hs₂er).1.symm, fun v hv h1 h2 => ?_⟩
  exact ⟨hs₁max v hv, hs₂max v (mem_erase.mpr ⟨h1, hv⟩)⟩

set_option maxHeartbeats 400000 in
/-- Helper: for a proper 6-coloring extending `H.starTri` with `|T| ≤ 6`, `n_4 ∈ {1, 2}`,
a `(E_1, E_2)`-minimal schedule on `Fin 6` for `need(v) = d_2(v) - (7 if v ∈ {s₁, s₂} else 6)`
satisfies `a(c) + b(c) ≤ 8` for every `c : Fin 6`. -/

lemma exists_peel_order {m : ℕ} (CanLast : Finset (Fin m) → Fin m → Prop)
    (hpeel : ∀ U : Finset (Fin m), U.Nonempty → ∃ c ∈ U, CanLast U c) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ t : Fin m, CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin m)), U.card = r →
      ∃ f : Fin r → Fin m, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h m univ (by simp)
    have hbij : Function.Bijective f :=
      ⟨hfinj, fun y => by
        have hy : y ∈ univ.image f := hfimg.symm ▸ mem_univ y
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩⟩
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin m, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle; exact ⟨ord.symm c, hle, ord.apply_symm_apply c⟩
      · rintro ⟨j, hle, rfl⟩
        have : ord.symm (f j) = j := ord.symm_apply_apply j
        rw [this]; exact hle
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU
    obtain ⟨c_last, hcU, hcan⟩ := hpeel U (card_pos.mp (by omega))
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (mem_erase.mp hm).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact ⟨(⟨j.1, by omega⟩ : Fin (r + 1)), by dsimp only [f]; rw [dif_pos j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hle, rfl⟩
          have hjr : j.1 < r := by omega
          exact ⟨⟨j.1, hjr⟩, hle, by dsimp only [f]; rw [dif_pos hjr]⟩
        · rintro ⟨j, hle, rfl⟩
          exact ⟨⟨j.1, by omega⟩, hle, by dsimp only [f]; rw [dif_pos j.2]⟩
      rw [heq]; dsimp only [f]; rw [dif_pos hi]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
      rw [heq]; dsimp only [f]; rw [dif_neg hi]; exact hcan

end E19D6N4K6


namespace E19D6N4K7

open Finset E19D6N4Engine
open scoped Classical

/-- Available 2-edges at `v ∉ B` disjoint from `B` (no `v0` assumption needed). -/
lemma avail_lb_no_v0 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (B : Block13) (v : Fin 13) (hvB : v ∉ B) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card + B.card := by
  let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  have hsp : (E2.filter fun e => Disjoint e B).card + (E2.filter fun e => ¬ Disjoint e B).card = E2.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
  suffices hle : (E2.filter fun e => ¬ Disjoint e B).card ≤ B.card by dsimp only [E2] at hsp hle; omega
  have hex : ∀ e ∈ E2.filter (fun e => ¬ Disjoint e B), ∃ w ∈ B, w ∈ e := fun e he => by
    obtain ⟨w, hwe, hwB⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    exact ⟨w, hwB, hwe⟩
  refine card_le_card_of_injOn (fun e => if h : ∃ w ∈ B, w ∈ e then h.choose else v)
    (fun e he => by
      have h := hex e (mem_coe.mp he)
      dsimp only; rw [dif_pos h]; exact mem_coe.mpr h.choose_spec.1)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h1 := hex e₁ (mem_coe.mp he₁); have h2 := hex e₂ (mem_coe.mp he₂)
      dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
      set w := h1.choose
      have hwB : w ∈ B := h1.choose_spec.1
      have hwe1 : w ∈ e₁ := h1.choose_spec.2
      have hwe2 : w ∈ e₂ := heq ▸ h2.choose_spec.2
      have hne : v ≠ w := fun h => hvB (h ▸ hwB)
      have hv1 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he₁)).1).2.2
      have hv2 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he₂)).1).2.2
      by_contra hne_e
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxw
        · exact mem_inter.mpr ⟨hv1, hv2⟩
        · rw [mem_singleton.mp hxw]; exact mem_inter.mpr ⟨hwe1, hwe2⟩
      have h2c : 2 ≤ (e₁ ∩ e₂).card := by
        have := card_le_card hsub; rwa [card_pair hne] at this
      have := hlin e₁ (mem_filter.mp (mem_filter.mp (mem_coe.mp he₁)).1).1
        e₂ (mem_filter.mp (mem_filter.mp (mem_coe.mp he₂)).1).1 hne_e
      omega)

end E19D6N4K7



/-
# `C3` (Pasch) closer for `n = 13`, `n_4 = 1`, `Δ_{L_3} = 6` (`5 ≤ |T| ≤ 6`)
-/

namespace E19D6N4C3One

open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6
open scoped Classical



open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7
open scoped Classical

/- ### Part 1: Pasch structure (`C3`) and `k = 7` matching with empty star color & 3-block in color 6 -/

/-- Structural lemma for Pasch `C3` (`|S3| = 3`, `4 ≤ |P4|`) with `n_4 ≤ 2`:
`P4` has exact size 4, every vertex in `V_pasch` has `d_{P4}(v) = 2` (so `d_T(v) ≥ 2`),
and every `t ∈ T \ P4` meets `V_pasch` in at most 1 vertex. -/
lemma c3_pasch_structure {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (hC3 : 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card) :
    let P4 := T.filter fun t => S3 ⊆ H.hit t
    let Vp := S3.biUnion fun c => (H.starTri c).erase H.v0
    P4.card = 4 ∧ Vp.card = 6 ∧
      (∀ v ∈ Vp, 2 ≤ (P4.filter fun b => v ∈ b).card) ∧
      (∀ t ∈ P4, (t ∩ Vp).card = 3) ∧
      (∀ t ∈ T \ P4, (t ∩ Vp).card ≤ 1) := by
  intro P4 Vp
  -- Pick two distinct colors c1, c2 in S3 to prove |P4| <= 4 via card_hit_two_le_four!
  obtain ⟨c1, hc1S, c2, hc2S, hc12⟩ := one_lt_card.mp (by omega : 1 < S3.card)
  have hP4_le4 : P4.card ≤ 4 := by
    have hsub : P4 ⊆ ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
        fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht =>
      mem_filter.mpr ⟨hT_sub (mem_filter.mp ht).1, (mem_filter.mp ht).2 hc1S, (mem_filter.mp ht).2 hc2S⟩
    exact (card_le_card hsub).trans (H.card_hit_two_le_four hlin c1 c2 hc12)
  have hP4_eq4 : P4.card = 4 := by change 4 ≤ P4.card at hC3; omega
  have hVp_card : Vp.card = 6 := by
    dsimp only [Vp]
    rw [card_biUnion]
    · calc ∑ c ∈ S3, ((H.starTri c).erase H.v0).card = ∑ _c ∈ S3, 2 :=
            sum_congr rfl fun c _ => by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
        _ = 6 := by rw [sum_const, smul_eq_mul, hS3]
    · intro a _ b _ hab
      exact disjoint_left.mpr fun v hva hvb => hab
        ((H.hcol_unique v (mem_erase.mp hva).1 a (mem_erase.mp hva).2).symm.trans
         (H.hcol_unique v (mem_erase.mp hvb).1 b (mem_erase.mp hvb).2))
  -- For any two distinct colors a, b in S3 and any x in (starTri a).erase v0, y in (starTri b).erase v0,
  -- there is a unique p in P4 containing BOTH x and y!
  have hpair_cov : ∀ a ∈ S3, ∀ b ∈ S3, a ≠ b →
      ∀ x ∈ (H.starTri a).erase H.v0, ∀ y ∈ (H.starTri b).erase H.v0,
        ∃ p ∈ P4, x ∈ p ∧ y ∈ p := fun a haS b hbS hab x hx y hy => by
    let Pa := (H.starTri a).erase H.v0
    let Pb := (H.starTri b).erase H.v0
    have hPa2 : Pa.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 a), H.hstar_card a]
    have hPb2 : Pb.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 b), H.hstar_card b]
    -- Every p in P4 hits Pa in a unique vertex and Pb in a unique vertex!
    have hex_hit : ∀ c ∈ S3, ∀ p ∈ P4, ∃ u ∈ (H.starTri c).erase H.v0, u ∈ p := fun c hcS p hpP4 => by
      have hc_hit : c ∈ H.hit p := (mem_filter.mp hpP4).2 hcS
      obtain ⟨u, hup, huc⟩ := mem_image.mp hc_hit
      have hune : u ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp hpP4).1)).2 (h ▸ hup)
      exact ⟨u, mem_erase.mpr ⟨hune, huc ▸ H.hcol_mem u hune⟩, hup⟩
    let phi : Block13 → Fin 13 × Fin 13 := fun p =>
      if h : p ∈ P4 then
        ((hex_hit a haS p h).choose, (hex_hit b hbS p h).choose)
      else (H.v0, H.v0)
    have hphi_mem : ∀ p ∈ P4, phi p ∈ Pa ×ˢ Pb := fun p hp => by
      dsimp only [phi]; rw [dif_pos hp]
      exact mem_product.mpr ⟨(hex_hit a haS p hp).choose_spec.1, (hex_hit b hbS p hp).choose_spec.1⟩
    have hphi_inj : Set.InjOn phi P4 := fun p₁ hp₁ p₂ hp₂ heq => by
      have hp1 : p₁ ∈ P4 := mem_coe.mp hp₁; have hp2 : p₂ ∈ P4 := mem_coe.mp hp₂
      dsimp only [phi] at heq; rw [dif_pos hp1, dif_pos hp2] at heq
      set u₁ := (hex_hit a haS p₁ hp1).choose
      set v₁ := (hex_hit b hbS p₁ hp1).choose
      have hu1a : u₁ ∈ Pa := (hex_hit a haS p₁ hp1).choose_spec.1
      have hv1b : v₁ ∈ Pb := (hex_hit b hbS p₁ hp1).choose_spec.1
      have hu1p1 : u₁ ∈ p₁ := (hex_hit a haS p₁ hp1).choose_spec.2
      have hv1p1 : v₁ ∈ p₁ := (hex_hit b hbS p₁ hp1).choose_spec.2
      have hu1p2 : u₁ ∈ p₂ := (Prod.mk.inj heq).1 ▸ (hex_hit a haS p₂ hp2).choose_spec.2
      have hv1p2 : v₁ ∈ p₂ := (Prod.mk.inj heq).2 ▸ (hex_hit b hbS p₂ hp2).choose_spec.2
      have huv_ne : u₁ ≠ v₁ := fun h => hab
        ((H.hcol_unique u₁ (mem_erase.mp hu1a).1 a (mem_erase.mp hu1a).2).symm.trans
         (H.hcol_unique u₁ (mem_erase.mp hu1a).1 b (h ▸ (mem_erase.mp hv1b).2)))
      by_contra hne
      have hsub : ({u₁, v₁} : Finset (Fin 13)) ⊆ p₁ ∩ p₂ := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz2
        · exact mem_inter.mpr ⟨hu1p1, hu1p2⟩
        · rw [mem_singleton.mp hz2]; exact mem_inter.mpr ⟨hv1p1, hv1p2⟩
      have h2 := card_le_card hsub; rw [card_pair huv_ne] at h2
      have := hlin p₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hp1).1)).1).1
        p₂ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hp2).1)).1).1 hne
      omega
    have him_eq : P4.image phi = Pa ×ˢ Pb := eq_of_subset_of_card_le
      (image_subset_iff.mpr hphi_mem)
      (by rw [card_image_of_injOn hphi_inj, card_product, hPa2, hPb2, hP4_eq4])
    have hxy : (x, y) ∈ P4.image phi := him_eq ▸ mem_product.mpr ⟨hx, hy⟩
    obtain ⟨p, hpP4, hpeq⟩ := mem_image.mp hxy
    dsimp only [phi] at hpeq; rw [dif_pos hpP4] at hpeq
    exact ⟨p, hpP4, (Prod.mk.inj hpeq).1 ▸ (hex_hit a haS p hpP4).choose_spec.2,
      (Prod.mk.inj hpeq).2 ▸ (hex_hit b hbS p hpP4).choose_spec.2⟩
  refine ⟨hP4_eq4, hVp_card, ?_, ?_, ?_⟩
  · -- Every v ∈ Vp has at least 2 blocks in P4!
    intro v hvVp
    obtain ⟨a, haS, hva⟩ := mem_biUnion.mp hvVp
    obtain ⟨b, hbS, hab⟩ : ∃ b ∈ S3, a ≠ b := by
      have : (S3.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem haS, hS3]; omega)
      obtain ⟨b, hb⟩ := this; exact ⟨b, mem_of_mem_erase hb, (mem_erase.mp hb).1.symm⟩
    have hPb2 : ((H.starTri b).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 b), H.hstar_card b]
    obtain ⟨y₁, y₂, hy12, hPb_eq⟩ := card_eq_two.mp hPb2
    obtain ⟨p₁, hp1P4, hvp1, hy1p1⟩ := hpair_cov a haS b hbS hab v hva y₁ (hPb_eq ▸ mem_insert_self _ _)
    obtain ⟨p₂, hp2P4, hvp2, hy2p2⟩ := hpair_cov a haS b hbS hab v hva y₂ (hPb_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hp12 : p₁ ≠ p₂ := by
      intro heq; subst heq
      have hsub : ({y₁, y₂} : Finset (Fin 13)) ⊆ p₁ ∩ H.starTri b := fun z hz => by
        rcases mem_insert.mp hz with hz1 | hz2
        · rw [hz1]; exact mem_inter.mpr ⟨hy1p1, (mem_erase.mp (hPb_eq ▸ mem_insert_self y₁ {y₂})).2⟩
        · rw [mem_singleton.mp hz2]; exact mem_inter.mpr ⟨hy2p2, (mem_erase.mp (hPb_eq ▸ mem_insert_of_mem (mem_singleton_self y₂))).2⟩
      have h2 := card_le_card hsub; rw [card_pair hy12] at h2
      have hne_bs : p₁ ≠ H.starTri b := fun h => (mem_filter.mp (hT_sub (mem_filter.mp hp1P4).1)).2 (h ▸ H.hstar_v0 b)
      have := hlin p₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hp1P4).1)).1).1
        (H.starTri b) (mem_filter.mp (H.hstar_mem b)).1 hne_bs
      omega
    have hsub : ({p₁, p₂} : Finset Block13) ⊆ P4.filter fun blk => v ∈ blk := fun blk hb => by
      rcases mem_insert.mp hb with rfl | hb2
      · exact mem_filter.mpr ⟨hp1P4, hvp1⟩
      · rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨hp2P4, hvp2⟩
    have hc := card_le_card hsub; rwa [card_pair hp12] at hc
  · -- Every t ∈ P4 has (t ∩ Vp).card = 3!
    intro t htP4
    have htT := (mem_filter.mp htP4).1
    have hcol_inj : Set.InjOn H.colOf (↑(t ∩ Vp) : Set (Fin 13)) := fun x hx y hy heq => by
      by_contra hne
      have hx' : x ∈ t ∩ Vp := mem_coe.mp hx
      have hy' : y ∈ t ∩ Vp := mem_coe.mp hy
      have hxne : x ≠ H.v0 := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ (mem_inter.mp hx').1)
      have hyne : y ≠ H.v0 := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ (mem_inter.mp hy').1)
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ t ∩ H.starTri (H.colOf x) := fun z hz => by
        rcases mem_insert.mp hz with hz1 | hz2
        · rw [hz1]; exact mem_inter.mpr ⟨(mem_inter.mp hx').1, H.hcol_mem x hxne⟩
        · rw [mem_singleton.mp hz2]; exact mem_inter.mpr ⟨(mem_inter.mp hy').1, heq ▸ H.hcol_mem y hyne⟩
      have h2 := card_le_card hsub; rw [card_pair hne] at h2
      have hne_ts : t ≠ H.starTri (H.colOf x) := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ H.hstar_v0 _)
      have := hlin t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
        (H.starTri (H.colOf x)) (mem_filter.mp (H.hstar_mem _)).1 hne_ts
      omega
    have him : (t ∩ Vp).image H.colOf = S3 := by
      ext c; simp only [mem_image, mem_inter]
      constructor
      · rintro ⟨x, ⟨_, hxVp⟩, rfl⟩
        obtain ⟨a, haS, hxa⟩ := mem_biUnion.mp hxVp
        rw [H.hcol_unique x (mem_erase.mp hxa).1 a (mem_erase.mp hxa).2]; exact haS
      · intro hcS
        obtain ⟨x, hxt, hxc⟩ := mem_image.mp ((mem_filter.mp htP4).2 hcS)
        have hxne : x ≠ H.v0 := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ hxt)
        exact ⟨x, ⟨hxt, mem_biUnion.mpr ⟨c, hcS, mem_erase.mpr ⟨hxne, hxc ▸ H.hcol_mem x hxne⟩⟩⟩, hxc⟩
    rw [← hS3, ← him, card_image_of_injOn hcol_inj]
  · -- Every t ∈ T \ P4 has (t ∩ Vp).card ≤ 1!
    intro t ht
    have htT := (mem_sdiff.mp ht).1; have ht_notP4 := (mem_sdiff.mp ht).2
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (t ∩ Vp).card)
    have hxt := (mem_inter.mp hx).1; have hxVp := (mem_inter.mp hx).2
    have hyt := (mem_inter.mp hy).1; have hyVp := (mem_inter.mp hy).2
    obtain ⟨a, haS, hxa⟩ := mem_biUnion.mp hxVp
    obtain ⟨b, hbS, hyb⟩ := mem_biUnion.mp hyVp
    by_cases hab : a = b
    · subst hab
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ t ∩ H.starTri a := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz2
        · exact mem_inter.mpr ⟨hxt, (mem_erase.mp hxa).2⟩
        · rw [mem_singleton.mp hz2]; exact mem_inter.mpr ⟨hyt, (mem_erase.mp hyb).2⟩
      have h2 := card_le_card hsub; rw [card_pair hxy] at h2
      have hne_ts : t ≠ H.starTri a := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ H.hstar_v0 a)
      have := hlin t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
        (H.starTri a) (mem_filter.mp (H.hstar_mem a)).1 hne_ts
      omega
    · obtain ⟨p, hpP4, hxp, hyp⟩ := hpair_cov a haS b hbS hab x hxa y hyb
      have hne_tp : t ≠ p := fun h => ht_notP4 (h ▸ hpP4)
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ t ∩ p := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz2
        · exact mem_inter.mpr ⟨hxt, hxp⟩
        · rw [mem_singleton.mp hz2]; exact mem_inter.mpr ⟨hyt, hyp⟩
      have h2 := card_le_card hsub; rw [card_pair hxy] at h2
      have := hlin t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
        p (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hpP4).1)).1).1 hne_tp
      omega

/-- Coloring lemma for `C3` with `|T| ≤ 6`, `n_4 = 2`: produces injective `f : ↑T → Fin 7` valid on `< 6`,
an unused star color `c_empty ∈ S3`, and ensures the unique block `t6 ∈ P4` with `f t6 = 6` has `t6.card = 3` (hence `t6 ⊆ Vp`)! -/
lemma exists_k7_c3_matching {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_le6 : T.card ≤ 6)
    (hn4 : (T.filter fun b => b.card = 4).card ≤ 2)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (hC3 : 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card) :
    let P4 := T.filter fun t => S3 ⊆ H.hit t
    ∃ (f : ↑T → Fin 7) (c_empty : Fin 6),
      Function.Injective f ∧
      (∀ (t : ↑T) (c : Fin 6), f t = c.castSucc → c ∈ H.avail t.1) ∧
      c_empty ∈ S3 ∧
      (∀ t : ↑T, f t ≠ c_empty.castSucc) ∧
      (∀ t : ↑T, t.1 ∈ P4 ↔ f t ∉ S3.image Fin.castSucc) ∧
      (∃ t6 : ↑T, f t6 = 6 ∧ t6.1 ∈ P4 ∧ t6.1.card = 3) := by
  intro P4
  obtain ⟨hP4_4, _, _, _, _⟩ := c3_pasch_structure H hlin T hT_sub S3 hS3 hC3
  obtain ⟨f0, hf0_inj, hf0_av⟩ := exists_k7_1_1 H hlin hb4 T hT_sub (by omega) hn4 (by omega)
  let P4_sub : Finset ↑T := univ.filter fun t => t.1 ∈ P4
  have hP4_sub_card : P4_sub.card = 4 := by
    rw [← hP4_4]
    exact card_bij (fun t _ => t.1) (fun _ ht => (mem_filter.mp ht).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
  let Out4 : Finset (Fin 7) := univ \ S3.image Fin.castSucc
  have hOut4_card : Out4.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injective _ (Fin.castSucc_injective 6), hS3]
  have hf0_P4_sub : P4_sub.image f0 ⊆ Out4 := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
    obtain ⟨c, hcS, hfc⟩ := mem_image.mp hm
    exact (mem_sdiff.mp (hf0_av t c hfc.symm)).2 ((mem_filter.mp (mem_filter.mp ht).2).2 hcS)
  have hf0_P4_eq : P4_sub.image f0 = Out4 := eq_of_subset_of_card_le hf0_P4_sub
    (by rw [card_image_of_injective _ hf0_inj, hP4_sub_card, hOut4_card])
  have hf0_iff : ∀ t : ↑T, t.1 ∈ P4 ↔ f0 t ∉ S3.image Fin.castSucc := fun t => by
    constructor
    · intro ht
      have hm : f0 t ∈ Out4 := hf0_P4_eq ▸ mem_image_of_mem f0 (mem_filter.mpr ⟨mem_univ t, ht⟩)
      exact (mem_sdiff.mp hm).2
    · intro hnot
      have hm : f0 t ∈ P4_sub.image f0 := hf0_P4_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩
      obtain ⟨t', ht', heq⟩ := mem_image.mp hm
      exact hf0_inj heq ▸ (mem_filter.mp ht').2
  -- Find unused c_empty in S3: image of T \ P4 under f0 has size <= 2 < 3 = |S3|!
  have hc_empty_ex : ∃ c_empty ∈ S3, ∀ t : ↑T, f0 t ≠ c_empty.castSucc := by
    let Used : Finset (Fin 7) := (univ \ P4_sub).image f0
    have hUsed_card : Used.card ≤ 2 := by
      have h1 : (univ \ P4_sub).card = T.card - 4 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe, hP4_sub_card]
      calc Used.card ≤ (univ \ P4_sub).card := card_image_le
        _ ≤ 2 := by omega
    have hdiff : (S3.image Fin.castSucc \ Used).Nonempty := card_pos.mp (by
      have := card_sdiff_add_card_inter (S3.image Fin.castSucc) Used
      have h3 : (S3.image Fin.castSucc).card = 3 := by rw [card_image_of_injective _ (Fin.castSucc_injective 6), hS3]
      have hle : (S3.image Fin.castSucc ∩ Used).card ≤ Used.card := card_le_card inter_subset_right
      omega)
    obtain ⟨x, hx⟩ := hdiff
    obtain ⟨c, hcS, rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    refine ⟨c, hcS, fun t hft => (mem_sdiff.mp hx).2 ?_⟩
    have ht_notP4 : t ∉ P4_sub := fun hm =>
      (mem_sdiff.mp (hf0_P4_eq ▸ mem_image_of_mem f0 hm)).2 (hft ▸ mem_image_of_mem _ hcS)
    exact mem_image.mpr ⟨t, mem_sdiff.mpr ⟨mem_univ t, ht_notP4⟩, hft⟩
  obtain ⟨c_empty, hc_empty_S3, hc_empty_unused⟩ := hc_empty_ex
  -- Find unique t6 in P4_sub with f0 t6 = 6!
  have h6_out : (6 : Fin 7) ∈ Out4 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
    obtain ⟨c, _, hc⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last c hc⟩
  obtain ⟨t6, ht6_P4sub, ht6_f0⟩ := mem_image.mp (hf0_P4_eq.symm ▸ h6_out)
  have ht6_P4 : t6.1 ∈ P4 := (mem_filter.mp ht6_P4sub).2
  by_cases ht6_3 : t6.1.card = 3
  · exact ⟨f0, c_empty, hf0_inj, hf0_av, hc_empty_S3, hc_empty_unused, hf0_iff, ⟨t6, ht6_f0, ht6_P4, ht6_3⟩⟩
  · -- t6.1.card = 4 => |H.hit t6.1 \ S3| = 1, while P4 has >= 2 three-blocks in (Fin 6 \ S3).image castSucc!
    have ht6_4 : t6.1.card = 4 := by
      have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t6.2)).1).2
      have h4 := hb4 t6.1 (mem_filter.mp (mem_filter.mp (hT_sub t6.2)).1).1; omega
    let P4_3 : Finset ↑T := P4_sub.filter fun t => t.1.card = 3
    have hP4_3_ge2 : 2 ≤ P4_3.card := by
      have hsp : P4_3.card + (P4_sub.filter fun t => t.1.card = 4).card = P4_sub.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h3 h4 => by omega)]
        congr 1; ext t; simp only [mem_union, mem_filter]
        refine ⟨fun h => h.elim And.left And.left, fun ht => ?_⟩
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).2
        have h4 := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1
        by_cases e : t.1.card = 3; exact Or.inl ⟨ht, e⟩; exact Or.inr ⟨ht, by omega⟩
      have h4_le2 : (P4_sub.filter fun t => t.1.card = 4).card ≤ 2 := by
        calc (P4_sub.filter fun t => t.1.card = 4).card ≤ (T.filter fun b => b.card = 4).card :=
              card_le_card_of_injOn Subtype.val
                (fun t ht => mem_coe.mpr (mem_filter.mpr ⟨t.2, (mem_filter.mp (mem_coe.mp ht)).2⟩))
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ 2 := hn4
      omega
    have hhit_diff : (H.hit t6.1 \ S3).card = 1 := by
      rw [card_sdiff_of_subset (mem_filter.mp ht6_P4).2, H.hit_card_eq hlin t6.1 (hT_sub t6.2), ht6_4, hS3]
    -- Every p in P4_3 has f0 p = c.castSucc for some c ∉ S3 (since p != t6 so f0 p != 6)!
    have hex_good : ∃ p3 ∈ P4_3, ∃ c3 : Fin 6, f0 p3 = c3.castSucc ∧ c3 ∈ H.avail t6.1 := by
      have hnot_all : ¬ (P4_3.image f0 ⊆ (H.hit t6.1 \ S3).image Fin.castSucc) := fun hsub => by
        have hle := card_le_card hsub
        rw [card_image_of_injective _ hf0_inj, card_image_of_injective _ (Fin.castSucc_injective 6), hhit_diff] at hle
        omega
      rw [subset_iff] at hnot_all; push Not at hnot_all
      obtain ⟨x, hx_im, hx_not⟩ := hnot_all
      obtain ⟨p3, hp3, rfl⟩ := mem_image.mp hx_im
      have hp3_ne6 : f0 p3 ≠ 6 := fun h => by
        have heq := hf0_inj (h.trans ht6_f0.symm)
        have h3 := (mem_filter.mp hp3).2; rw [heq] at h3; omega
      have hlt6 : (f0 p3).val < 6 := by have := (f0 p3).isLt; omega
      set c3 : Fin 6 := ⟨(f0 p3).val, hlt6⟩
      have hfp3 : f0 p3 = c3.castSucc := Fin.ext rfl
      have hc3_notS3 : c3 ∉ S3 := fun hcS =>
        (hf0_iff p3).mp (mem_filter.mp (mem_filter.mp hp3).1).2 (hfp3 ▸ mem_image_of_mem _ hcS)
      have hc3_notHit : c3 ∉ H.hit t6.1 := fun hhit =>
        hx_not (hfp3 ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨hhit, hc3_notS3⟩))
      exact ⟨p3, hp3, c3, hfp3, mem_sdiff.mpr ⟨mem_univ c3, hc3_notHit⟩⟩
    obtain ⟨p3, hp3_mem, c3, hfp3, hc3_av⟩ := hex_good
    have hp3_P4 : p3.1 ∈ P4 := (mem_filter.mp (mem_filter.mp hp3_mem).1).2
    have hp3_3 : p3.1.card = 3 := (mem_filter.mp hp3_mem).2
    have hp3_ne_t6 : p3 ≠ t6 := fun h => by rw [h] at hp3_3; omega
    -- Swap f0 at t6 and p3!
    let f : ↑T → Fin 7 := fun t => if t = t6 then c3.castSucc else if t = p3 then 6 else f0 t
    have hf_inj : Function.Injective f := fun a b hab => by
      dsimp only [f] at hab
      by_cases ha1 : a = t6
      · rw [if_pos ha1] at hab
        by_cases hb1 : b = t6
        · exact ha1.trans hb1.symm
        · rw [if_neg hb1] at hab
          by_cases hb2 : b = p3
          · rw [if_pos hb2] at hab; exact absurd hab (Fin.castSucc_ne_last c3)
          · rw [if_neg hb2] at hab; exact absurd (hf0_inj (hfp3.trans hab)) (fun h => hb2 h.symm)
      · rw [if_neg ha1] at hab
        by_cases ha2 : a = p3
        · rw [if_pos ha2] at hab
          by_cases hb1 : b = t6
          · rw [if_pos hb1] at hab; exact absurd hab.symm (Fin.castSucc_ne_last c3)
          · rw [if_neg hb1] at hab
            by_cases hb2 : b = p3
            · exact ha2.trans hb2.symm
            · rw [if_neg hb2] at hab; exact absurd (hf0_inj (ht6_f0.trans hab)) (fun h => hb1 h.symm)
        · rw [if_neg ha2] at hab
          by_cases hb1 : b = t6
          · rw [if_pos hb1] at hab; exact absurd (hf0_inj (hab.trans hfp3.symm)) ha2
          · rw [if_neg hb1] at hab
            by_cases hb2 : b = p3
            · rw [if_pos hb2] at hab; exact absurd (hf0_inj (hab.trans ht6_f0.symm)) ha1
            · rw [if_neg hb2] at hab; exact hf0_inj hab
    have hf_av : ∀ (t : ↑T) (c : Fin 6), f t = c.castSucc → c ∈ H.avail t.1 := fun t c hft => by
      dsimp only [f] at hft
      split_ifs at hft with h1 h2
      · subst h1; exact (Fin.castSucc_injective 6 hft) ▸ hc3_av
      · exact absurd hft.symm (Fin.castSucc_ne_last c)
      · exact hf0_av t c hft
    have hf_unused : ∀ t : ↑T, f t ≠ c_empty.castSucc := fun t => by
      dsimp only [f]; split_ifs with h1 h2
      · intro h; exact hc_empty_unused p3 (hfp3.trans h)
      · exact (Fin.castSucc_ne_last c_empty).symm
      · exact hc_empty_unused t
    have hf_iff : ∀ t : ↑T, t.1 ∈ P4 ↔ f t ∉ S3.image Fin.castSucc := fun t => by
      dsimp only [f]; split_ifs with h1 h2
      · subst h1; exact ⟨fun _ => hfp3 ▸ (hf0_iff p3).mp hp3_P4, fun _ => ht6_P4⟩
      · subst h2; exact ⟨fun _ => (mem_sdiff.mp h6_out).2, fun _ => hp3_P4⟩
      · exact hf0_iff t
    exact ⟨f, c_empty, hf_inj, hf_av, hc_empty_S3, hf_unused, hf_iff,
      ⟨p3, by dsimp only [f]; rw [if_neg hp3_ne_t6, if_pos rfl], hp3_P4, hp3_3⟩⟩

/- ### Part 2: Pointwise linear bounds for `C3_S6` (`|P| ≤ 5` and `|P| = 6`) -/


lemma close_of_k7_precover_free4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 7 → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, 10 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card + (L.filter fun e => e.card = 2 ∧ v ∈ e).card → v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let rem (N : Fin 7 → Finset Block13) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin 7 → Finset Block13) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Q m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Q m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩, hNmax⟩ := hmax_ex
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_le_12_any L hsize hlin hcov v
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
      have := card_le_card hsub
      change rem N v ≤ _ at this; change _ + 2 * d3 v ≤ 12 at h12; omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v
    let C3 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin 7) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsum7 : CF.card + C3.card + C2.card = 7 := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin 7, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_match _ e1 (hex_c e1 h1).choose_spec e2 (heq ▸ (hex_c e2 h2).choose_spec) hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ c hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsum7
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v => rem N v = 6) → s ∈ e := by
    intro e he heT
    by_contra hsnot
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
    have huT : rem N u = 6 := (mem_filter.mp (heT (mem_insert_self u {w}))).2
    have hwT : rem N w = 6 := (mem_filter.mp (heT (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have hdu_le9 : d3 u + (L.filter fun e => e.card = 2 ∧ u ∈ e).card ≤ 9 := by
      by_contra hgt
      have h12 := deg_le_12_any L hsize hlin hcov u
      change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * d3 u ≤ 12 at h12
      have hdu2 : d3 u ≤ 2 := by omega
      have h10u : 10 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).card + (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
        change 10 ≤ d3 u + _; omega
      have := (hN_P u hdu2).trans (hP5 u h10u hus); omega
    have hdw_le9 : d3 w + (L.filter fun e => e.card = 2 ∧ w ∈ e).card ≤ 9 := by
      by_contra hgt
      have h12 := deg_le_12_any L hsize hlin hcov w
      change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * d3 w ≤ 12 at h12
      have hdw2 : d3 w ≤ 2 := by omega
      have h10w : 10 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card + (L.filter fun e => e.card = 2 ∧ w ∈ e).card := by
        change 10 ≤ d3 w + _; omega
      have := (hN_P w hdw2).trans (hP5 w h10w hws); omega
    let Fu := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fw := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e' ∈ N c, w ∉ e')
    have hfu : 4 ≤ Fu.card := by
      have hfc := hfree_card u
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
      change _ + rem N u = _ at hsp
      change Fu.card + d3 u + _ = 7 at hfc; omega
    have hfw : 4 ≤ Fw.card := by
      have hfc := hfree_card w
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      change _ + rem N w = _ at hsp
      change Fw.card + d3 w + _ = 7 at hfc; omega
    have hinter_pos : (Fu ∩ Fw).Nonempty := by
      have hu_add := card_union_add_card_inter Fu Fw
      have hle7 : (Fu ∪ Fw).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      exact card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hinter_pos
    obtain ⟨hcu, hcw⟩ := mem_inter.mp hc0
    obtain ⟨huA, huE⟩ := (mem_filter.mp hcu).2
    obtain ⟨hwA, hwE⟩ := (mem_filter.mp hcw).2
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then insert ({u, w} : Block13) (N c0) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Block13) (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'; exact Or.inl rfl; exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp⟩
        · by_cases h : c = c0
          · subst h; exact ⟨c, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h; exact insert_subset heL2 (hN_sub c0); exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match c0 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huA A h hxA; exact hwA A h hxA
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact disjoint_insert_left.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h3; exact disjoint_insert_right.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
        exact (card_le_card hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)


private lemma pt_c3_le5_q0 (Wa dR : ℕ) (hd4 : dR ≤ 4) (hWa : Wa = 0 ∨ (dR ≤ 1 ∧ Wa + 2 * dR ≤ 4)) :
    Wa + dR ≤ 4 := by rcases hWa with h | ⟨_, h⟩ <;> omega

private lemma pt_c3_le5_q1_P (Wa sR dR dRc sIn : ℕ) (hs : sR ≤ 1) (hd1 : dR + dRc ≤ 1) (hsi : sIn ≤ 1)
    (hWa : Wa = 0 ∨ Wa + 1 = (1 - sR) + dRc + (4 - 2 * (dR + dRc) - sIn)) :
    2 * Wa + 2 * sR + dR + 2 * sIn ≤ 8 := by rcases hWa with h | h <;> omega

private lemma pt_c3_le5_q2 (Wa sR dR dRc sIn : ℕ) (hs : sR ≤ 1) (hd4 : dR ≤ 4) (hsi : sIn ≤ 1)
    (hsi_d1 : sIn = 1 → dR + dRc ≤ 1)
    (hWa : Wa = 0 ∨ (dR + dRc ≤ 1 ∧ Wa + 2 = (1 - sR) + dRc + (4 - 2 * (dR + dRc) - sIn))) :
    2 * Wa + 2 * sR + dR + 2 * sIn ≤ 6 := by rcases hWa with h | ⟨_, h⟩ <;> omega

private lemma pt_c3_le5_q3 (Wa sR dR dRc sIn : ℕ) (hs : sR ≤ 1) (hd3 : dR ≤ 3) (hsi : sIn ≤ 1)
    (hsi_d1 : sIn = 1 → dR + dRc ≤ 1)
    (hWa : Wa = 0 ∨ (dR + dRc ≤ 1 ∧ Wa + 3 = (1 - sR) + dRc + (4 - 2 * (dR + dRc) - sIn))) :
    2 * Wa + sR + dR + 2 * sIn ≤ 4 := by rcases hWa with h | ⟨_, h⟩ <;> omega

private lemma pt_c3_le5_q4 (Wa sR dR dRc sIn : ℕ) (hs : sR ≤ 1) (hsi : sIn ≤ 1)
    (_hsi_d1 : sIn = 1 → dR + dRc ≤ 1)
    (hWa : Wa = 0 ∨ (dR + dRc ≤ 1 ∧ Wa + 4 = (1 - sR) + dRc + (4 - 2 * (dR + dRc) - sIn))) :
    Wa + sIn ≤ 1 := by rcases hWa with h | ⟨_, h⟩ <;> omega

private lemma pt_c3_eq6_q0 (Wa dR dRc q4 sIn xIn : ℕ) (hd1 : dR + dRc ≤ 1) (hq : q4 ≤ dR + dRc)
    (hsi : sIn ≤ 1) (hx : xIn ≤ 1) (hx_prop : xIn = 1 → dR + dRc = 1 ∧ q4 = 1 ∧ sIn = 0)
    (hWa : Wa ≤ (if xIn = 1 then 2 else 4 - 2 * (dR + dRc) - q4 - sIn)) :
    Wa + 2 * dR + q4 + sIn ≤ 4 + xIn := by
  by_cases h1 : xIn = 1
  · have := hx_prop h1; rw [if_pos h1] at hWa; omega
  · rw [if_neg h1] at hWa; omega

private lemma pt_c3_eq6_q1 (Wa sR dR dRc q4 sIn xIn : ℕ) (hs : sR ≤ 1) (hd1 : dR + dRc ≤ 1)
    (hq : q4 ≤ dR + dRc) (hsi : sIn ≤ 1) (hx : xIn ≤ 1)
    (hx_prop : xIn = 1 → dR + dRc = 1 ∧ q4 = 1 ∧ sIn = 0)
    (hWa : Wa = 0 ∨ Wa + 1 = (1 - sR) + dRc + (if xIn = 1 then 2 else 4 - 2 * (dR + dRc) - q4 - sIn)) :
    Wa + sR + 2 * dR + dRc + sIn ≤ 4 := by
  rcases hWa with h | h
  · omega
  · by_cases h1 : xIn = 1
    · have := hx_prop h1; rw [if_pos h1] at h; omega
    · rw [if_neg h1] at h; omega

private lemma pt_c3_eq6_q2 (Wa sR dR dRc q4 sIn xIn : ℕ) (hs : sR ≤ 1) (hd1 : dR + dRc ≤ 1)
    (hq : q4 ≤ dR + dRc) (hsi : sIn ≤ 1) (hx : xIn ≤ 1)
    (hx_prop : xIn = 1 → dR + dRc = 1 ∧ q4 = 1 ∧ sIn = 0)
    (hWa : Wa = 0 ∨ Wa + 2 = (1 - sR) + dRc + (if xIn = 1 then 2 else 4 - 2 * (dR + dRc) - q4 - sIn)) :
    Wa + sR + 2 * dR + dRc ≤ 3 := by
  rcases hWa with h | h
  · omega
  · by_cases h1 : xIn = 1
    · have := hx_prop h1; rw [if_pos h1] at h; omega
    · rw [if_neg h1] at h; omega

private lemma pt_c3_eq6_q3 (Wa sR dR dRc q4 sIn xIn : ℕ) (hs : sR ≤ 1) (hd1 : dR + dRc ≤ 1)
    (hq : q4 ≤ dR + dRc) (hsi : sIn ≤ 1) (hx : xIn ≤ 1)
    (hx_prop : xIn = 1 → dR + dRc = 1 ∧ q4 = 1 ∧ sIn = 0)
    (hWa : Wa = 0 ∨ Wa + 3 = (1 - sR) + dRc + (if xIn = 1 then 2 else 4 - 2 * (dR + dRc) - q4 - sIn)) :
    Wa + sR + dR + dRc ≤ 2 := by
  rcases hWa with h | h
  · omega
  · by_cases h1 : xIn = 1
    · have := hx_prop h1; rw [if_pos h1] at h; omega
    · rw [if_neg h1] at h; omega

/- ### Part 3: `close_k7_C3_le6_n4_2` (`|T| ≤ 6`, `C3`, `n_4 = 2`) -/

set_option maxHeartbeats 16000000 in
/-- Close `D6Star` when `|T| ≤ 6`, `n_4 = 2`, and Pasch `C3` holds. -/
lemma close_k7_C3_le6_n4_1 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_ge5 : 5 ≤ T.card) (hT_le6 : T.card ≤ 6)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (S3 : Finset (Fin 6)) (hS3 : S3.card = 3)
    (hC3 : 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' : Finset (Fin 13) := Finset.univ.erase H.v0
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let P4 := T.filter fun t => S3 ⊆ H.hit t
  let Vp := S3.biUnion fun c => (H.starTri c).erase H.v0
  obtain ⟨hP4_4, hVp_6, hVp_d2, hP4_inter3, hout_inter1⟩ :=
    c3_pasch_structure H hlin T hT_sub S3 hS3 hC3
  have hVp_sub : Vp ⊆ V' := biUnion_subset.mpr fun c _ x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
  let Vout : Finset (Fin 13) := V' \ Vp
  have hVout_card : Vout.card = 6 := by
    have h := card_sdiff_add_card_eq_card hVp_sub
    change Vout.card + Vp.card = V'.card at h; rw [hVp_6, hV'12] at h; omega
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hVp_dT2 : ∀ v ∈ Vp, 2 ≤ dT v := fun v hv =>
    (hVp_d2 v hv).trans (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have hcol_Vout_notS3 : ∀ v ∈ Vout, H.colOf v ∉ S3 := fun v hv hcS => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨H.colOf v, hcS, mem_erase.mpr ⟨hvne, H.hcol_mem v hvne⟩⟩)
  -- Matching f : ↑T → Fin 7 with unused c_empty ∈ S3 and 3-block t6 in color 6!
  obtain ⟨f, c_empty, hfinj, hfav, hc_empty_S3, hf_ne_empty, hf_P4_iff, ⟨t6, ht6_f, ht6_P4, ht6_3⟩⟩ :=
    exists_k7_c3_matching H hlin hb4 T hT_sub hT_le6 (by omega) S3 hS3 hC3
  let col6 : Fin 6 → Fin 7 := c_empty.castSucc.succAbove
  let col5 : Fin 5 → Fin 6 := c_empty.succAbove
  have hcol6_inj : Function.Injective col6 := Fin.succAbove_right_injective
  have hcol6_ne : ∀ i : Fin 6, col6 i ≠ c_empty.castSucc := fun i => Fin.succAbove_ne _ i
  have hcol6_surj : ∀ x : Fin 7, x ≠ c_empty.castSucc → ∃ i : Fin 6, col6 i = x :=
    fun x hx => Fin.exists_succAbove_eq hx
  have hcol6_cast : ∀ j : Fin 5, col6 j.castSucc = (col5 j).castSucc := fun j => by
    dsimp only [col6, col5]
    by_cases h : j.castSucc < c_empty
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h))]; rfl
  have hcol6_last : col6 5 = 6 := by
    dsimp only [col6]
    have hle : c_empty.castSucc ≤ (5 : Fin 6).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc]; exact Nat.le_of_lt_succ c_empty.isLt
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
  have hcol5_inj : Function.Injective col5 := Fin.succAbove_right_injective
  have hcol5_ne : ∀ j : Fin 5, col5 j ≠ c_empty := fun j => Fin.succAbove_ne c_empty j
  have hcol5_surj : ∀ c : Fin 6, c ≠ c_empty → ∃ j : Fin 5, col5 j = c := fun c hc => Fin.exists_succAbove_eq hc
  -- Block assigned to color i : Fin 6 (empty if no t ∈ T has f t = col6 i)!
  let blkSet (i : Fin 6) : Block13 :=
    if h : ∃ t : ↑T, f t = col6 i then h.choose.1 else ∅
  have hblkSet_eq : ∀ (i : Fin 6) (t : ↑T), f t = col6 i → blkSet i = t.1 := fun i t ht => by
    dsimp only [blkSet]; rw [dif_pos ⟨t, ht⟩]
    exact congrArg Subtype.val (hfinj (Exists.choose_spec (⟨t, ht⟩ : ∃ t : ↑T, f t = col6 i) |>.trans ht.symm))
  have hblkSet_5 : blkSet 5 = t6.1 := hblkSet_eq 5 t6 (ht6_f.trans hcol6_last.symm)
  -- Define Sc6 (i : Fin 6) on V': star pair (for i < 5) ∪ blkSet i!
  let Sc6 (i : Fin 6) : Block13 :=
    if h : i.val < 5 then
      (H.starTri (col5 ⟨i.val, h⟩)).erase H.v0 ∪ blkSet i
    else blkSet i
  have hSc6_lt : ∀ j : Fin 5, Sc6 j.castSucc = (H.starTri (col5 j)).erase H.v0 ∪ blkSet j.castSucc := fun j => by
    dsimp only [Sc6]; rw [dif_pos (show j.castSucc.val < 5 from j.isLt)]; rfl
  have hSc6_last : Sc6 5 = t6.1 := by
    dsimp only [Sc6]; rw [dif_neg (by decide), hblkSet_5]
  have hdj_Sc6_lt : ∀ j : Fin 5, Disjoint ((H.starTri (col5 j)).erase H.v0) (blkSet j.castSucc) := fun j => by
    by_cases hex : ∃ t : ↑T, f t = col6 j.castSucc
    · obtain ⟨t, ht⟩ := hex
      rw [hblkSet_eq j.castSucc t ht]
      exact disjoint_left.mpr fun v h1 h2 => by
        have hav := hfav t (col5 j) (ht.trans (hcol6_cast j))
        exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨v, h2, H.hcol_unique v (mem_erase.mp h1).1 (col5 j) (mem_erase.mp h1).2⟩)
    · dsimp only [blkSet]; rw [dif_neg hex]; exact disjoint_empty_right _
  have hSc6_card_lt : ∀ j : Fin 5, (Sc6 j.castSucc).card = 2 + (blkSet j.castSucc).card := fun j => by
    rw [hSc6_lt, card_union_of_disjoint (hdj_Sc6_lt j), card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
  have hSc6_card_last : (Sc6 5).card = 3 := by rw [hSc6_last, ht6_3]
  have hSc6_le6 : ∀ i : Fin 6, (Sc6 i).card ≤ 6 := fun i => by
    by_cases hlt : i.val < 5
    · set j : Fin 5 := ⟨i.val, hlt⟩
      have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_card_lt]
      by_cases hex : ∃ t : ↑T, f t = col6 j.castSucc
      · obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq j.castSucc t ht]
        have := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1; omega
      · dsimp only [blkSet]; rw [dif_neg hex, card_empty]; omega
    · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_card_last]; omega
  -- Key property of t6: t6 ⊆ Vp, so Sc6 5 is DISJOINT from Vout!
  have ht6_sub_Vp : t6.1 ⊆ Vp := by
    have hsub : t6.1 ∩ Vp ⊆ t6.1 := inter_subset_left
    have heq := eq_of_subset_of_card_le hsub (by rw [hP4_inter3 t6.1 ht6_P4, ht6_3])
    exact heq ▸ inter_subset_right
  have hSc6_5_disj_Vout : Disjoint (Sc6 5) Vout := by
    rw [hSc6_last]; exact disjoint_sdiff_self_right.mono_left ht6_sub_Vp
  -- Define P = Vout.filter (dT · ≤ 1) (note all vertices of Vp have dT >= 2!)
  let P : Finset (Fin 13) := Vout.filter fun v => dT v ≤ 1
  have hP_card_le6 : P.card ≤ 6 := (card_le_card (filter_subset _ _)).trans (le_of_eq hVout_card)
  -- Helper: for any v ∈ V', (L3.filter (v ∈ ·)).card = 1 + dT v
  have hd3_eq_dT : ∀ v ∈ V', (L3.filter fun b => v ∈ b).card = 1 + dT v := fun v hv => by
    have hvne := (mem_erase.mp hv).1
    have hdj : Disjoint ({H.starTri (H.colOf v)} : Finset Block13) (T.filter fun b => v ∈ b) :=
      disjoint_singleton_left.mpr fun hm => (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 _)
    have hun : ({H.starTri (H.colOf v)} : Finset Block13) ∪ (T.filter fun b => v ∈ b) = L3.filter fun b => v ∈ b := by
      ext b; simp only [mem_union, mem_singleton, mem_filter]
      constructor
      · rintro (rfl | ⟨hbT, hvb⟩)
        · exact ⟨H.hstar_mem (H.colOf v), H.hcol_mem v hvne⟩
        · exact ⟨(mem_filter.mp (hT_sub hbT)).1, hvb⟩
      · rintro ⟨hb3, hvb⟩
        by_cases h0 : H.v0 ∈ b
        · obtain ⟨c, hc⟩ := H.hstar_all b hb3 h0
          left; have heq := H.hcol_unique v hvne c (hc ▸ hvb); rw [heq, hc]
        · right; exact ⟨by rw [hT_def]; exact mem_filter.mpr ⟨hb3, h0⟩, hvb⟩
    rw [← hun, card_union_of_disjoint hdj, card_singleton]
  have hv_inP_of_d3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ∈ P := fun v hd3 => by
    have hvne : v ≠ H.v0 := by
      intro h0; subst h0
      have h6 : 6 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card := by
        have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
        have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; exact hc
      omega
    have hvV' : v ∈ V' := mem_erase.mpr ⟨hvne, mem_univ v⟩
    have h1 := hd3_eq_dT v hvV'; change (L3.filter fun b => v ∈ b).card ≤ 2 at hd3
    have hd1 : dT v ≤ 1 := by omega
    have hvout : v ∈ Vout := mem_sdiff.mpr ⟨hvV', fun hm => by have := hVp_dT2 v hm; omega⟩
    exact mem_filter.mpr ⟨hvout, hd1⟩
  -- Build Sfull7 (shared across both |P|<=5 and |P|=6 branches!)
  let Sfull7 (c : Fin 7) : Block13 :=
    if h : c = c_empty.castSucc then H.starTri c_empty
    else
      let i := (hcol6_surj c h).choose
      if hlt : i.val < 5 then insert H.v0 (Sc6 i) else Sc6 5
  have hSfull7_empty : Sfull7 c_empty.castSucc = H.starTri c_empty := by dsimp only [Sfull7]; rw [dif_pos rfl]
  have hSfull7_lt : ∀ j : Fin 5, Sfull7 (col6 j.castSucc) = insert H.v0 (Sc6 j.castSucc) := fun j => by
    dsimp only [Sfull7]; rw [dif_neg (hcol6_ne j.castSucc)]
    have heq : (hcol6_surj (col6 j.castSucc) (hcol6_ne j.castSucc)).choose = j.castSucc :=
      hcol6_inj (hcol6_surj (col6 j.castSucc) (hcol6_ne j.castSucc)).choose_spec
    rw [heq, dif_pos (show j.castSucc.val < 5 from j.isLt)]
  have hSfull7_last : Sfull7 6 = Sc6 5 := by
    have h6eq : (6 : Fin 7) = col6 5 := hcol6_last.symm
    dsimp only [Sfull7]; rw [dif_neg (h6eq ▸ hcol6_ne 5)]
    have heq : (hcol6_surj (6 : Fin 7) (h6eq ▸ hcol6_ne 5)).choose = 5 :=
      hcol6_inj ((hcol6_surj (6 : Fin 7) (h6eq ▸ hcol6_ne 5)).choose_spec.trans h6eq)
    rw [heq, dif_neg (by decide)]
  let c3 : ↑L3 → Fin 7 := fun b =>
    if h : H.v0 ∈ b.1 then
      (H.hstar_all b.1 b.2 h).choose.castSucc
    else f ⟨b.1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h⟩⟩
  have hc3_sub : ∀ b : ↑L3, b.1 ⊆ Sfull7 (c3 b) := fun b => by
    dsimp only [c3]
    by_cases h0 : H.v0 ∈ b.1
    · rw [dif_pos h0]
      set c := (H.hstar_all b.1 b.2 h0).choose
      have hbc : b.1 = H.starTri c := (H.hstar_all b.1 b.2 h0).choose_spec.symm
      by_cases hce : c = c_empty
      · rw [hce, hSfull7_empty, hbc, hce]
      · obtain ⟨j, hj⟩ := hcol5_surj c hce
        rw [← hj, ← hcol6_cast j, hSfull7_lt j, hbc, ← hj, hSc6_lt j]
        intro x hx; by_cases hx0 : x = H.v0
        · exact hx0 ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hx0, hx⟩))
    · rw [dif_neg h0]
      set bt : ↑T := ⟨b.1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h0⟩⟩
      obtain ⟨i, hi⟩ := hcol6_surj (f bt) (hf_ne_empty bt)
      rw [← hi]
      have hbeq : blkSet i = b.1 := hblkSet_eq i bt hi.symm
      by_cases hlt : i.val < 5
      · set j : Fin 5 := ⟨i.val, hlt⟩
        have hij : i = j.castSucc := Fin.ext rfl
        rw [hij, hSfull7_lt j, hSc6_lt j, ← hij, hbeq]
        intro x hx; exact mem_insert_of_mem (mem_union_right _ hx)
      · have hi5 : i = 5 := Fin.ext (by omega)
        rw [hi5, hcol6_last, hSfull7_last, hSc6_last, ← hblkSet_5, ← hi5, hbeq]
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter => by
    dsimp only [c3]
    by_cases hA : H.v0 ∈ A.1
    · by_cases hB : H.v0 ∈ B.1
      · rw [dif_pos hA, dif_pos hB]; intro heq
        have hc := Fin.castSucc_injective 6 heq
        exact hAB (Subtype.ext ((H.hstar_all A.1 A.2 hA).choose_spec.symm.trans
          (hc ▸ (H.hstar_all B.1 B.2 hB).choose_spec)))
      · rw [dif_pos hA, dif_neg hB]; intro heq
        set c := (H.hstar_all A.1 A.2 hA).choose
        have hAc : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hA).choose_spec
        have hav := hfav ⟨B.1, by rw [hT_def]; exact mem_filter.mpr ⟨B.2, hB⟩⟩ c heq.symm
        obtain ⟨w, hw⟩ := hinter
        have hwne : w ≠ H.v0 := fun h => hB (h ▸ (mem_inter.mp hw).2)
        exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).2, H.hcol_unique w hwne c (hAc.symm ▸ (mem_inter.mp hw).1)⟩)
    · by_cases hB : H.v0 ∈ B.1
      · rw [dif_neg hA, dif_pos hB]; intro heq
        set c := (H.hstar_all B.1 B.2 hB).choose
        have hBc : H.starTri c = B.1 := (H.hstar_all B.1 B.2 hB).choose_spec
        have hav := hfav ⟨A.1, by rw [hT_def]; exact mem_filter.mpr ⟨A.2, hA⟩⟩ c heq
        obtain ⟨w, hw⟩ := hinter
        have hwne : w ≠ H.v0 := fun h => hA (h ▸ (mem_inter.mp hw).1)
        exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).1, H.hcol_unique w hwne c (hBc.symm ▸ (mem_inter.mp hw).2)⟩)
      · rw [dif_neg hA, dif_neg hB]; intro heq
        exact hAB (Subtype.ext (congrArg (fun x : ↑T => x.1) (hfinj heq)))
  -- If P is empty, N0 = fun _ => ∅ closes immediately!
  by_cases hP_emp : P = ∅
  · refine close_of_k7_precover_any L hsize hlin hcov hMcore c3 hc3_prop (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _) H.v0
      (fun v hd3 => absurd (hv_inP_of_d3 v hd3) (hP_emp ▸ notMem_empty v))
      (fun v hd3 _ => absurd (hv_inP_of_d3 v hd3) (hP_emp ▸ notMem_empty v))
  have hP_ne : P.Nonempty := nonempty_iff_ne_empty.mpr hP_emp
  -- Common Fin 6 color-subset algebra for any R ⊆ Fin 6!
  let need0 (v : Fin 13) : ℕ := if dT v ≤ 1 then 4 - 2 * dT v - q4 v else 0
  obtain ⟨s, hsP, hs_max⟩ := exists_max_image P need0 hP_ne
  have hsVout : s ∈ Vout := (mem_filter.mp hsP).1
  have hsd1 : dT s ≤ 1 := (mem_filter.mp hsP).2
  let forbid6 (v : Fin 13) : Finset (Fin 6) := univ.filter fun i => v ∈ Sc6 i
  have hmem_Sc6_lt : ∀ v ∈ Vout, ∀ j : Fin 5, v ∈ Sc6 j.castSucc ↔ H.colOf v = col5 j ∨ v ∈ blkSet j.castSucc := fun v hv j => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    rw [hSc6_lt, mem_union, mem_erase]
    exact ⟨fun h => h.elim (fun a => Or.inl (H.hcol_unique v hvne (col5 j) a.2)) Or.inr,
      fun h => h.elim (fun a => Or.inl ⟨hvne, a ▸ H.hcol_mem v hvne⟩) Or.inr⟩
  have h5_not_forb : ∀ v ∈ Vout, (5 : Fin 6) ∉ forbid6 v := fun v hv hF =>
    disjoint_left.mp hSc6_5_disj_Vout (mem_filter.mp hF).2 hv
  have hforb6_card : ∀ v ∈ Vout, (forbid6 v).card = 1 + dT v := fun v hv => by
    have hne_ce : H.colOf v ≠ c_empty := fun h => hcol_Vout_notS3 v hv (h ▸ hc_empty_S3)
    obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) hne_ce
    let Fstar : Finset (Fin 6) := {j₀.castSucc}
    let Fblk : Finset (Fin 6) := univ.filter fun i => v ∈ blkSet i
    have hdj : Disjoint Fstar Fblk := disjoint_singleton_left.mpr fun hm => by
      have hvb : v ∈ blkSet j₀.castSucc := (mem_filter.mp hm).2
      have hex : ∃ t : ↑T, f t = col6 j₀.castSucc := by
        by_contra hno; dsimp only [blkSet] at hvb; rw [dif_neg hno] at hvb; exact notMem_empty _ hvb
      obtain ⟨t, ht⟩ := hex
      rw [hblkSet_eq j₀.castSucc t ht] at hvb
      exact (mem_sdiff.mp (hfav t (col5 j₀) (ht.trans (hcol6_cast j₀)))).2 (mem_image.mpr ⟨v, hvb, hj₀.symm⟩)
    have hun : forbid6 v = Fstar ∪ Fblk := by
      ext i; simp only [forbid6, Fstar, Fblk, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · intro hvi
        by_cases hlt : i.val < 5
        · set j : Fin 5 := ⟨i.val, hlt⟩
          have hi : i = j.castSucc := Fin.ext rfl; rw [hi] at hvi ⊢
          rcases (hmem_Sc6_lt v hv j).mp hvi with hc | hb
          · left; exact congrArg Fin.castSucc (hcol5_inj (hc.symm.trans hj₀.symm))
          · right; exact hb
        · have hi : i = 5 := Fin.ext (by omega); rw [hi] at hvi ⊢
          exact absurd hvi (disjoint_right.mp hSc6_5_disj_Vout hv)
      · rintro (rfl | hb)
        · exact (hmem_Sc6_lt v hv j₀).mpr (Or.inl hj₀.symm)
        · by_cases hlt : i.val < 5
          · set j : Fin 5 := ⟨i.val, hlt⟩
            have hi : i = j.castSucc := Fin.ext rfl
            rw [hi]; exact (hmem_Sc6_lt v hv j).mpr (Or.inr (hi ▸ hb))
          · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last, ← hblkSet_5]; exact hi ▸ hb
    have hblk_card : Fblk.card = dT v := by
      dsimp only [Fblk, dT]
      refine card_bij (fun i _ => blkSet i)
        (fun i hi => by
          have hvi := (mem_filter.mp hi).2
          have hex : ∃ t : ↑T, f t = col6 i := by
            by_contra hno; dsimp only [blkSet] at hvi; rw [dif_neg hno] at hvi; exact notMem_empty _ hvi
          obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht]; exact mem_filter.mpr ⟨t.2, hblkSet_eq i t ht ▸ hvi⟩)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1 : ∃ t : ↑T, f t = col6 i₁ := by
            by_contra hno; have hv1 := (mem_filter.mp hi₁).2; dsimp only [blkSet] at hv1; rw [dif_neg hno] at hv1; exact notMem_empty _ hv1
          have h2 : ∃ t : ↑T, f t = col6 i₂ := by
            by_contra hno; have hv2 := (mem_filter.mp hi₂).2; dsimp only [blkSet] at hv2; rw [dif_neg hno] at hv2; exact notMem_empty _ hv2
          obtain ⟨t₁, ht₁⟩ := h1; obtain ⟨t₂, ht₂⟩ := h2
          rw [hblkSet_eq i₁ t₁ ht₁, hblkSet_eq i₂ t₂ ht₂] at heq
          have : t₁ = t₂ := Subtype.ext heq
          exact hcol6_inj (ht₁.symm.trans (this ▸ ht₂)))
        (fun b hb => by
          have hbT := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
          obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, hbT⟩) (hf_ne_empty ⟨b, hbT⟩)
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, hbT⟩ hi.symm]; exact hvb⟩, hblkSet_eq i ⟨b, hbT⟩ hi.symm⟩)
    rw [hun, card_union_of_disjoint hdj, card_singleton, hblk_card]
  -- Helper: classify colors in any subset R ⊆ Fin 6 and bound ∑_{i ∈ R} (Sc6 i).card, ∑ sR, ∑ dR!
  have hR_budget : ∀ R : Finset (Fin 6),
      let r_out := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3).card
      let k_s3 := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3).card
      let r_6 := if (5 : Fin 6) ∈ R then 1 else 0
      let b_s3 := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty).card
      let k4_ro := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4).card
      let k4_sr := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4).card
      let sR (v : Fin 13) : ℕ := if (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0
      let dR (v : Fin 13) : ℕ := (R.filter fun i => v ∈ blkSet i).card
      r_out + k_s3 + r_6 = R.card ∧ r_out ≤ 3 ∧ k_s3 ≤ 2 ∧ b_s3 ≤ k_s3 ∧
      k4_ro ≤ r_out ∧ k4_sr ≤ b_s3 ∧ k4_ro + k4_sr ≤ 2 ∧
      ∑ i ∈ R, (Sc6 i).card = (5 * r_out + k4_ro) + (2 * k_s3 + 3 * b_s3 + k4_sr) + 3 * r_6 ∧
      ∑ v ∈ Vout, sR v = 2 * r_out ∧
      k4_ro + 2 * b_s3 + k4_sr ≤ ∑ v ∈ Vout, dR v ∧
      ∑ v ∈ Vout, dR v ≤ k4_ro + 3 * b_s3 + k4_sr ∧
      (∀ v ∈ Vout, dR v ≤ 4 ∧ dR v ≤ R.card) := fun R => by
    intro r_out k_s3 r_6 b_s3 k4_ro k4_sr sR dR
    let R_out := R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3
    let R_s3 := R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3
    let R_6 := R.filter fun i : Fin 6 => i = 5
    have hdj_os : Disjoint R_out R_s3 := disjoint_filter.mpr fun _ _ ⟨_, hn⟩ ⟨_, hm⟩ => hn hm
    have hdj_o6 : Disjoint R_out R_6 := disjoint_filter.mpr fun i _ ⟨hlt, _⟩ hi5 => by subst hi5; omega
    have hdj_s6 : Disjoint R_s3 R_6 := disjoint_filter.mpr fun i _ ⟨hlt, _⟩ hi5 => by subst hi5; omega
    have hR_part : R = R_out ∪ R_s3 ∪ R_6 := by
      ext i; simp only [R_out, R_s3, R_6, mem_union, mem_filter]
      constructor
      · intro hiR
        by_cases hlt : i.val < 5
        · by_cases hm : col5 ⟨i.val, hlt⟩ ∈ S3
          · exact Or.inl (Or.inr ⟨hiR, hlt, hm⟩)
          · exact Or.inl (Or.inl ⟨hiR, hlt, hm⟩)
        · exact Or.inr ⟨hiR, Fin.ext (by omega)⟩
      · rintro ((h | h) | h); exact h.1; exact h.1; exact h.1
    have hR6_card : R_6.card = r_6 := by
      dsimp only [R_6, r_6]
      by_cases h5 : (5 : Fin 6) ∈ R
      · rw [if_pos h5]; have : R.filter (fun i : Fin 6 => i = 5) = {5} := by
          ext i; simp only [mem_filter, mem_singleton]; exact ⟨And.right, fun e => ⟨e ▸ h5, e⟩⟩
        rw [this, card_singleton]
      · rw [if_neg h5]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi e => h5 (e ▸ hi))
    have hpart_card : r_out + k_s3 + r_6 = R.card := by
      change R_out.card + R_s3.card + r_6 = R.card
      rw [← hR6_card, hR_part, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_o6, hdj_s6⟩),
        card_union_of_disjoint hdj_os]
    have hro_le3 : r_out ≤ 3 := by
      have hcard_comp : (univ \ S3 : Finset (Fin 6)).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS3]
      rw [← hcard_comp]
      exact card_le_card_of_injOn (fun i => if h : i.val < 5 then col5 ⟨i.val, h⟩ else c_empty)
        (fun i hi => by
          obtain ⟨_, hlt, hnot⟩ := mem_filter.mp (mem_coe.mp hi)
          dsimp only; rw [dif_pos hlt]; exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, hnot⟩))
        (fun a ha b hb heq => by
          obtain ⟨_, ha1, _⟩ := mem_filter.mp (mem_coe.mp ha)
          obtain ⟨_, hb1, _⟩ := mem_filter.mp (mem_coe.mp hb)
          dsimp only at heq; rw [dif_pos ha1, dif_pos hb1] at heq
          exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj heq)))
    have hks3_le2 : k_s3 ≤ 2 := by
      have h2 : (S3.erase c_empty).card = 2 := by rw [card_erase_of_mem hc_empty_S3, hS3]
      rw [← h2]
      exact card_le_card_of_injOn (fun i => if h : i.val < 5 then col5 ⟨i.val, h⟩ else c_empty)
        (fun i hi => by
          obtain ⟨_, hlt, hm⟩ := mem_filter.mp (mem_coe.mp hi)
          dsimp only; rw [dif_pos hlt]; exact mem_coe.mpr (mem_erase.mpr ⟨hcol5_ne _, hm⟩))
        (fun a ha b hb heq => by
          obtain ⟨_, ha1, _⟩ := mem_filter.mp (mem_coe.mp ha)
          obtain ⟨_, hb1, _⟩ := mem_filter.mp (mem_coe.mp hb)
          dsimp only at heq; rw [dif_pos ha1, dif_pos hb1] at heq
          exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj heq)))
    have hbs3_le : b_s3 ≤ k_s3 := card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩)
    have hk4ro_le : k4_ro ≤ r_out := card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩)
    have hk4sr_le : k4_sr ≤ b_s3 := card_le_card (fun i hi => by
      have h4 := (mem_filter.mp hi).2.2
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1, card_pos.mp (by omega)⟩)
    have hk4_sum_le2 : k4_ro + k4_sr ≤ 2 := by
      let F4 := R.filter fun i => (blkSet i).card = 4
      have hle : k4_ro + k4_sr ≤ F4.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ ⟨⟨_, hn⟩, _⟩ ⟨⟨_, hm⟩, _⟩ => hn hm)]
        exact card_le_card (union_subset (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩)
          (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩))
      have hF4_le2 : F4.card ≤ 1 := by
        rw [← hn4_1]
        refine card_le_card_of_injOn blkSet
          (fun i hi => by
            have h4 := (mem_filter.mp (mem_coe.mp hi)).2
            have hex : ∃ t : ↑T, f t = col6 i := by
              by_contra hno; dsimp only [blkSet] at h4; rw [dif_neg hno, card_empty] at h4; omega
            obtain ⟨t, ht⟩ := hex
            exact mem_coe.mpr (mem_filter.mpr ⟨hblkSet_eq i t ht ▸ t.2, h4⟩))
          (fun a ha b hb heq => by
            have ha4 := (mem_filter.mp (mem_coe.mp ha)).2; have hb4' := (mem_filter.mp (mem_coe.mp hb)).2
            have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; dsimp only [blkSet] at ha4; rw [dif_neg hno, card_empty] at ha4; omega
            have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; dsimp only [blkSet] at hb4'; rw [dif_neg hno, card_empty] at hb4'; omega
            obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
            rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
            exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
      omega
    -- Every i ∈ R_out has a block in P4!
    have hRout_blk : ∀ i ∈ R_out, ∃ t : ↑T, f t = col6 i ∧ t.1 ∈ P4 := fun i hi => by
      obtain ⟨_, hlt, hnotS⟩ := mem_filter.mp hi
      set j : Fin 5 := ⟨i.val, hlt⟩
      have hcol_out : col6 i ∉ S3.image Fin.castSucc := fun hm => by
        obtain ⟨c, hcS, hceq⟩ := mem_image.mp hm
        have hi_eq : i = j.castSucc := Fin.ext rfl
        rw [hi_eq, hcol6_cast j] at hceq
        exact hnotS ((Fin.castSucc_injective 6 hceq) ▸ hcS)
      -- Since f(P4) = Out4 (from hf_P4_iff and |P4|=4=|Out4|), col6 i is hit by some t ∈ P4!
      let P4_sub : Finset ↑T := univ.filter fun t => t.1 ∈ P4
      have hP4_sub_card : P4_sub.card = 4 := by
        rw [← hP4_4]
        exact card_bij (fun t _ => t.1) (fun _ ht => (mem_filter.mp ht).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
      have him_eq : P4_sub.image f = univ \ S3.image Fin.castSucc := eq_of_subset_of_card_le
        (image_subset_iff.mpr fun t ht => mem_sdiff.mpr ⟨mem_univ _, (hf_P4_iff t).mp (mem_filter.mp ht).2⟩)
        (by rw [card_image_of_injective _ hfinj, hP4_sub_card, card_sdiff_of_subset (subset_univ _),
              card_univ, Fintype.card_fin, card_image_of_injective _ (Fin.castSucc_injective 6), hS3])
      have hm : col6 i ∈ P4_sub.image f := him_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcol_out⟩
      obtain ⟨t, ht, hft⟩ := mem_image.mp hm
      exact ⟨t, hft, (mem_filter.mp ht).2⟩
    -- Sum of (Sc6 i).card over R:
    have hsum_Sc : ∑ i ∈ R, (Sc6 i).card = (5 * r_out + k4_ro) + (2 * k_s3 + 3 * b_s3 + k4_sr) + 3 * r_6 := by
      rw [hR_part, sum_union (disjoint_union_left.mpr ⟨hdj_o6, hdj_s6⟩), sum_union hdj_os]
      have h1 : ∑ i ∈ R_out, (Sc6 i).card = 5 * r_out + k4_ro := by
        have hpt : ∀ i ∈ R_out, (Sc6 i).card = 5 + if (blkSet i).card = 4 then 1 else 0 := fun i hi => by
          obtain ⟨_, hlt, _⟩ := mem_filter.mp hi
          obtain ⟨t, ht, _⟩ := hRout_blk i hi
          have hi_eq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
          rw [hi_eq, hSc6_card_lt, ← hi_eq, hblkSet_eq i t ht]
          have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).2
          have h4 := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1
          split_ifs <;> omega
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
        congr 1; congr 1; ext i; simp only [R_out, mem_filter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      have h2 : ∑ i ∈ R_s3, (Sc6 i).card = 2 * k_s3 + 3 * b_s3 + k4_sr := by
        have hpt : ∀ i ∈ R_s3, (Sc6 i).card = 2 + (if (blkSet i).Nonempty then 3 else 0) +
            (if (blkSet i).card = 4 then 1 else 0) := fun i hi => by
          obtain ⟨_, hlt, _⟩ := mem_filter.mp hi
          have hi_eq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
          rw [hi_eq, hSc6_card_lt, ← hi_eq]
          by_cases hex : ∃ t : ↑T, f t = col6 i
          · obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht]
            have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).2
            have h4 := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1
            rw [if_pos (card_pos.mp (by omega))]; split_ifs <;> omega
          · have hblk_emp : blkSet i = ∅ := by dsimp only [blkSet]; rw [dif_neg hex]
            rw [hblk_emp, card_empty]; simp
        rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        have hA_eq : (R_s3.filter fun i => (blkSet i).Nonempty) =
            R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty := by
          ext i; simp only [R_s3, mem_filter]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
        have hB_eq : (R_s3.filter fun i => (blkSet i).card = 4) =
            R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4 := by
          ext i; simp only [R_s3, mem_filter]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
        have hA : ∑ i ∈ R_s3, (if (blkSet i).Nonempty then 3 else 0) = 3 * b_s3 := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, hA_eq]
        have hB : ∑ i ∈ R_s3, (if (blkSet i).card = 4 then 1 else 0) = k4_sr := by
          rw [← card_filter, hB_eq]
        rw [hA, hB]
      have h3 : ∑ i ∈ R_6, (Sc6 i).card = 3 * r_6 := by
        calc ∑ i ∈ R_6, (Sc6 i).card = ∑ _i ∈ R_6, 3 := sum_congr rfl fun i hi => by
              rw [(mem_filter.mp hi).2, hSc6_card_last]
          _ = 3 * r_6 := by rw [sum_const, smul_eq_mul, hR6_card, mul_comm]
      rw [h1, h2, h3]
    -- Sum of sR on Vout = 2 * r_out!
    have hsum_sR : ∑ v ∈ Vout, sR v = 2 * r_out := by
      have h1 : ∀ v ∈ Vout, sR v = (R_out.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).card := fun v hv => by
        dsimp only [sR]
        have hfeq : R.filter (fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩) =
            R_out.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩ := by
          ext i; simp only [R_out, mem_filter]
          exact ⟨fun ⟨hiR, hlt, hc⟩ => ⟨⟨hiR, hlt, hc ▸ hcol_Vout_notS3 v hv⟩, hlt, hc⟩,
            fun ⟨⟨hiR, _⟩, hlt, hc⟩ => ⟨hiR, hlt, hc⟩⟩
        rw [hfeq]
        by_cases hne : (R_out.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty
        · rw [if_pos hne]; obtain ⟨i0, hi0⟩ := hne
          have : R_out.filter (fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩) = {i0} :=
            eq_singleton_iff_unique_mem.mpr ⟨hi0, fun i hi => by
              obtain ⟨_, h1, hc1⟩ := mem_filter.mp hi0; obtain ⟨_, h2, hc2⟩ := mem_filter.mp hi
              exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (hc2.symm.trans hc1)))⟩
          rw [this, card_singleton]
        · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]
      rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]; simp_rw [← card_filter]
      calc ∑ i ∈ R_out, (Vout.filter fun v => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).card
          = ∑ _i ∈ R_out, 2 := sum_congr rfl fun i hi => by
            obtain ⟨_, hlt, hnotS⟩ := mem_filter.mp hi
            set j : Fin 5 := ⟨i.val, hlt⟩
            have heq : Vout.filter (fun v => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩) =
                (H.starTri (col5 j)).erase H.v0 := by
              ext v; simp only [mem_filter, mem_erase, Vout, mem_sdiff]
              constructor
              · rintro ⟨⟨hvV', _⟩, _, hc⟩
                exact ⟨(mem_erase.mp hvV').1, hc ▸ H.hcol_mem v (mem_erase.mp hvV').1⟩
              · rintro ⟨hvne, hvs⟩
                have hc : H.colOf v = col5 j := H.hcol_unique v hvne (col5 j) hvs
                have hv_notVp : v ∉ Vp := fun hm => by
                  obtain ⟨a, haS, hva⟩ := mem_biUnion.mp hm
                  exact hnotS ((hc.symm.trans (H.hcol_unique v hvne a (mem_erase.mp hva).2)) ▸ haS)
                exact ⟨⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, hv_notVp⟩, hlt, hc⟩
            rw [heq, card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
        _ = 2 * r_out := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Sum of dR on Vout: between k4_ro + 2*b_s3 + k4_sr and k4_ro + 3*b_s3 + k4_sr!
    have hsum_dR_eq : ∑ v ∈ Vout, dR v = ∑ i ∈ R, (Vout.filter fun v => v ∈ blkSet i).card := by
      dsimp only [dR]; simp_rw [card_filter]; exact sum_comm
    have hblk_Vout_out : ∀ i ∈ R_out, (Vout.filter fun v => v ∈ blkSet i).card = if (blkSet i).card = 4 then 1 else 0 := fun i hi => by
      obtain ⟨t, ht, htP4⟩ := hRout_blk i hi
      rw [hblkSet_eq i t ht]
      have hsub_V' : t.1 ⊆ V' := fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub t.2)).2 (h ▸ hx), mem_univ x⟩
      have heq : Vout.filter (fun v => v ∈ t.1) = t.1 \ Vp := by
        ext x; simp only [Vout, mem_filter, mem_sdiff]
        exact ⟨fun ⟨⟨_, hn⟩, hx⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨⟨hsub_V' hx, hn⟩, hx⟩⟩
      have hsd := card_sdiff_add_card_inter t.1 Vp
      have h3i : (t.1 ∩ Vp).card = 3 := hP4_inter3 t.1 htP4
      have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).2
      have h4 := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1
      rw [heq]; split_ifs <;> omega
    have hblk_Vout_s3 : ∀ i ∈ R_s3,
        (if (blkSet i).Nonempty then 2 else 0) + (if (blkSet i).card = 4 then 1 else 0) ≤ (Vout.filter fun v => v ∈ blkSet i).card ∧
        (Vout.filter fun v => v ∈ blkSet i).card ≤ (if (blkSet i).Nonempty then 3 else 0) + (if (blkSet i).card = 4 then 1 else 0) := fun i hi => by
      obtain ⟨_, hlt, hmS⟩ := mem_filter.mp hi
      by_cases hex : ∃ t : ↑T, f t = col6 i
      · obtain ⟨t, ht⟩ := hex
        rw [hblkSet_eq i t ht]
        have ht_notP4 : t.1 ∈ T \ P4 := mem_sdiff.mpr ⟨t.2, fun hp4 => by
          have hi_eq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
          exact (hf_P4_iff t).mp hp4 (by rw [ht, hi_eq, hcol6_cast]; exact mem_image_of_mem _ hmS)⟩
        have hle1 : (t.1 ∩ Vp).card ≤ 1 := hout_inter1 t.1 ht_notP4
        have hsub_V' : t.1 ⊆ V' := fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub t.2)).2 (h ▸ hx), mem_univ x⟩
        have heq : Vout.filter (fun v => v ∈ t.1) = t.1 \ Vp := by
          ext x; simp only [Vout, mem_filter, mem_sdiff]
          exact ⟨fun ⟨⟨_, hn⟩, hx⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨⟨hsub_V' hx, hn⟩, hx⟩⟩
        have hsd := card_sdiff_add_card_inter t.1 Vp
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).2
        have h4 := hb4 t.1 (mem_filter.mp (mem_filter.mp (hT_sub t.2)).1).1
        rw [heq, if_pos (card_pos.mp (by omega)), if_pos (card_pos.mp (by omega))]
        split_ifs <;> omega
      · have hblk_emp : blkSet i = ∅ := by dsimp only [blkSet]; rw [dif_neg hex]
        rw [hblk_emp]; simp
    have hblk_Vout_6 : ∀ i ∈ R_6, (Vout.filter fun v => v ∈ blkSet i).card = 0 := fun i hi => by
      rw [(mem_filter.mp hi).2, hblkSet_5]
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv hvt => disjoint_left.mp hSc6_5_disj_Vout (hSc6_last ▸ hvt) hv)
    have hdR_bounds : k4_ro + 2 * b_s3 + k4_sr ≤ ∑ v ∈ Vout, dR v ∧ ∑ v ∈ Vout, dR v ≤ k4_ro + 3 * b_s3 + k4_sr := by
      rw [hsum_dR_eq, hR_part, sum_union (disjoint_union_left.mpr ⟨hdj_o6, hdj_s6⟩), sum_union hdj_os]
      have h1 : ∑ i ∈ R_out, (Vout.filter fun v => v ∈ blkSet i).card = k4_ro := by
        rw [sum_congr rfl hblk_Vout_out, ← card_filter]; congr 1; ext i; simp only [R_out, mem_filter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      have h3 : ∑ i ∈ R_6, (Vout.filter fun v => v ∈ blkSet i).card = 0 := sum_eq_zero hblk_Vout_6
      have hA_eq : (R_s3.filter fun i => (blkSet i).Nonempty) =
          R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty := by
        ext i; simp only [R_s3, mem_filter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      have hB_eq : (R_s3.filter fun i => (blkSet i).card = 4) =
          R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4 := by
        ext i; simp only [R_s3, mem_filter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      have h2_lo : 2 * b_s3 + k4_sr ≤ ∑ i ∈ R_s3, (Vout.filter fun v => v ∈ blkSet i).card := by
        calc 2 * b_s3 + k4_sr
            = ∑ i ∈ R_s3, ((if (blkSet i).Nonempty then 2 else 0) + (if (blkSet i).card = 4 then 1 else 0)) := by
              rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm, ← card_filter, hA_eq, hB_eq]
          _ ≤ _ := sum_le_sum fun i hi => (hblk_Vout_s3 i hi).1
      have h2_hi : ∑ i ∈ R_s3, (Vout.filter fun v => v ∈ blkSet i).card ≤ 3 * b_s3 + k4_sr := by
        calc _ ≤ ∑ i ∈ R_s3, ((if (blkSet i).Nonempty then 3 else 0) + (if (blkSet i).card = 4 then 1 else 0)) :=
              sum_le_sum fun i hi => (hblk_Vout_s3 i hi).2
          _ = 3 * b_s3 + k4_sr := by
              rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm, ← card_filter, hA_eq, hB_eq]
      rw [h1, h3]; omega
    have hdR_v_le : ∀ v ∈ Vout, dR v ≤ 4 ∧ dR v ≤ R.card := fun v hv => by
      refine ⟨?_, card_le_card (filter_subset _ _)⟩
      -- Any i ∈ R with v ∈ blkSet i is either in R_out with |blkSet i| = 4 (<= 2) or in R_s3 (<= 2)!
      have hsub : R.filter (fun i => v ∈ blkSet i) ⊆
          (R_out.filter fun i => (blkSet i).card = 4) ∪ R_s3 := fun i hi => by
        have hiR := (mem_filter.mp hi).1; have hvb := (mem_filter.mp hi).2
        rw [hR_part] at hiR
        rcases mem_union.mp hiR with h12 | h6
        · rcases mem_union.mp h12 with ho | hs
          · exact mem_union_left _ (mem_filter.mpr ⟨ho, by
              have h1 := hblk_Vout_out i ho
              have hpos : 0 < (Vout.filter fun u => u ∈ blkSet i).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvb⟩⟩
              by_contra hne4; rw [if_neg hne4] at h1; omega⟩)
          · exact mem_union_right _ hs
        · exfalso; have h0 := hblk_Vout_6 i h6
          have hpos : 0 < (Vout.filter fun u => u ∈ blkSet i).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvb⟩⟩
          omega
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have h1 : (R_out.filter fun i => (blkSet i).card = 4).card = k4_ro := by
        congr 1; ext i; simp only [R_out, mem_filter]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
      rw [h1] at hle
      change dR v ≤ k4_ro + k_s3 at hle; omega
    exact ⟨hpart_card, hro_le3, hks3_le2, hbs3_le, hk4ro_le, hk4sr_le, hk4_sum_le2,
      hsum_Sc, hsum_sR, hdR_bounds.1, hdR_bounds.2, hdR_v_le⟩
  -- Split on |P| ≤ 5 vs |P| = 6!
  by_cases hP5 : P.card ≤ 5
  · -- SUBCASE 1: |P| ≤ 5 -> max_load ≤ 8 on Fin 6 + 15-line peeling via color 5 (Sc6 5 ⊆ Vp)!
    let need6 (v : Fin 13) : ℕ := if v ∈ Vout then need0 v - (if v = s then 1 else 0) else 0
    have hfeas : ∀ v : Fin 13, need6 v + (forbid6 v).card ≤ 6 := fun v => by
      dsimp only [need6]
      by_cases hv : v ∈ Vout
      · rw [if_pos hv, hforb6_card v hv]
        have hd_le4 : dT v ≤ 4 := by
          have hle := (hR_budget univ).2.2.2.2.2.2.2.2.2.2.2 v hv
          dsimp only at hle
          have heq : (univ.filter fun i : Fin 6 => v ∈ blkSet i).card = dT v := by
            refine card_bij (fun i _ => blkSet i)
              (fun i hi => by
                have hvi := (mem_filter.mp hi).2
                have hex : ∃ t : ↑T, f t = col6 i := by
                  by_contra hno; dsimp only [blkSet] at hvi; rw [dif_neg hno] at hvi; exact notMem_empty _ hvi
                obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht]; exact mem_filter.mpr ⟨t.2, hblkSet_eq i t ht ▸ hvi⟩)
              (fun a ha b hb heq => by
                have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; have hv1 := (mem_filter.mp ha).2; dsimp only [blkSet] at hv1; rw [dif_neg hno] at hv1; exact notMem_empty _ hv1
                have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; have hv2 := (mem_filter.mp hb).2; dsimp only [blkSet] at hv2; rw [dif_neg hno] at hv2; exact notMem_empty _ hv2
                obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
                rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
                exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
              (fun b hb => by
                obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
                exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
          omega
        dsimp only [need0]; split_ifs <;> omega
      · rw [if_neg hv, zero_add]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    obtain ⟨Sch, hSch_card, hSch_disj, hcut, _⟩ :=
      exists_weighted_lex_schedule forbid6 need6 (fun i => (Sc6 i).card) (fun _ _ => 0) hfeas
    have hSch_notSc : ∀ v : Fin 13, ∀ i ∈ Sch v, v ∉ Sc6 i := fun v i hi hSc =>
      disjoint_left.mp (hSch_disj v) hi (mem_filter.mpr ⟨mem_univ i, hSc⟩)
    let load (i : Fin 6) : ℕ := (univ.filter fun v => i ∈ Sch v).card + (Sc6 i).card
    have hload_le8 : ∀ i : Fin 6, load i ≤ 8 := by
      by_contra hnot; push Not at hnot; obtain ⟨c_hi, hhi⟩ := hnot
      have hR_ex : ∃ R : Finset (Fin 6), R.Nonempty ∧
          (∀ c ∈ R, 8 ≤ load c) ∧ (∃ c ∈ R, 9 ≤ load c) ∧
          (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid6 v) := by
        by_cases hall : ∀ c : Fin 6, 8 ≤ load c
        · exact ⟨univ, univ_nonempty, fun c _ => hall c, ⟨c_hi, mem_univ _, hhi⟩,
            fun _ _ _ _ _ hc' => absurd (mem_univ _) hc'⟩
        · push Not at hall; obtain ⟨c_lo, hlo⟩ := hall
          obtain ⟨R, hhiR, _, hR_lb, hR_cl⟩ := hcut c_hi c_lo (by dsimp only [load] at hhi hlo; omega)
          exact ⟨R, ⟨c_hi, hhiR⟩, fun c hc => by have := hR_lb c hc; dsimp only [load] at hhi ⊢; omega,
            ⟨c_hi, hhiR, hhi⟩, hR_cl⟩
      obtain ⟨R, hRne, hR8, ⟨c9, hc9R, h9⟩, hR_cl⟩ := hR_ex
      set r := R.card with hr_def
      have hr_pos : 1 ≤ r := card_pos.mpr hRne
      have hr_le6 : r ≤ 6 := (card_le_card (subset_univ R)).trans (by rw [card_univ, Fintype.card_fin])
      set q := 6 - r with hq_def
      have hRc_card : (univ \ R).card = q := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      have hsum_load_R : 8 * r + 1 ≤ ∑ c ∈ R, load c := by
        have hsp := add_sum_erase R load hc9R
        have hrest : ∑ c ∈ R.erase c9, 8 ≤ ∑ c ∈ R.erase c9, load c :=
          sum_le_sum fun c hc => hR8 c (mem_of_mem_erase hc)
        rw [sum_const, smul_eq_mul, card_erase_of_mem hc9R] at hrest; omega
      obtain ⟨hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2,
        hsum_Sc, hsum_sR, hdR_lo, _, hdR_v_le⟩ := hR_budget R
      set r_out := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3).card
      set k_s3 := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3).card
      set r_6 := if (5 : Fin 6) ∈ R then 1 else 0
      set b_s3 := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty).card
      set k4_ro := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4).card
      set k4_sr := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4).card
      let sR (v : Fin 13) : ℕ := if (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0
      let dR (v : Fin 13) : ℕ := (R.filter fun i => v ∈ blkSet i).card
      let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun i => v ∈ blkSet i).card
      let sIn (v : Fin 13) : ℕ := if v = s then 1 else 0
      let Wa (v : Fin 13) : ℕ := (R.filter fun i => i ∈ Sch v).card
      change r_out + k_s3 + r_6 = r at hpart
      change r_out ≤ 3 at hro3; change k_s3 ≤ 2 at hks32; change b_s3 ≤ k_s3 at hbs3_le
      change k4_ro ≤ r_out at hk4ro_le; change k4_sr ≤ b_s3 at hk4sr_le; change k4_ro + k4_sr ≤ 2 at hk4_le2
      change ∑ i ∈ R, (Sc6 i).card = (5 * r_out + k4_ro) + (2 * k_s3 + 3 * b_s3 + k4_sr) + 3 * r_6 at hsum_Sc
      change ∑ v ∈ Vout, sR v = 2 * r_out at hsum_sR
      change k4_ro + 2 * b_s3 + k4_sr ≤ ∑ v ∈ Vout, dR v at hdR_lo
      change ∀ v ∈ Vout, dR v ≤ 4 ∧ dR v ≤ r at hdR_v_le
      have hsum_load_eq : ∑ i ∈ R, load i = ∑ i ∈ R, (Sc6 i).card + ∑ v ∈ Vout, Wa v := by
        have h1 : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ Vout, Wa v := by
          calc ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card
              = ∑ v : Fin 13, Wa v := by dsimp only [Wa]; simp_rw [card_filter]; exact sum_comm
            _ = ∑ v ∈ Vout, Wa v := by
                symm; refine sum_subset (subset_univ Vout) fun v _ hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => ?_)
                have hc := hSch_card v; dsimp only [need6] at hc; rw [if_neg hv] at hc
                rw [card_eq_zero.mp hc] at hi; exact notMem_empty _ hi
        dsimp only [load]; rw [sum_add_distrib, h1, add_comm]
      have hd_split : ∀ v ∈ Vout, dR v + dRc v = dT v := fun v hv => by
        have h1 : dR v + dRc v = (univ.filter fun i : Fin 6 => v ∈ blkSet i).card := by
          dsimp only [dR, dRc]
          rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right)]
          congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
          by_cases h : i ∈ R <;> simp [h]
        rw [h1]; dsimp only [dT]
        refine card_bij (fun i _ => blkSet i)
          (fun i hi => by
            have hvi := (mem_filter.mp hi).2
            have hex : ∃ t : ↑T, f t = col6 i := by
              by_contra hno; dsimp only [blkSet] at hvi; rw [dif_neg hno] at hvi; exact notMem_empty _ hvi
            obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht]; exact mem_filter.mpr ⟨t.2, hblkSet_eq i t ht ▸ hvi⟩)
          (fun a ha b hb heq => by
            have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; have hv1 := (mem_filter.mp ha).2; dsimp only [blkSet] at hv1; rw [dif_neg hno] at hv1; exact notMem_empty _ hv1
            have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; have hv2 := (mem_filter.mp hb).2; dsimp only [blkSet] at hv2; rw [dif_neg hno] at hv2; exact notMem_empty _ hv2
            obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
            rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
            exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
          (fun b hb => by
            obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
            exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
      have hfbRc : ∀ v ∈ Vout, ((univ \ R).filter fun i => v ∈ Sc6 i).card = (1 - sR v) + dRc v := fun v hv => by
        have hne_ce : H.colOf v ≠ c_empty := fun h => hcol_Vout_notS3 v hv (h ▸ hc_empty_S3)
        obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) hne_ce
        have hsR_iff : sR v = 1 ↔ j₀.castSucc ∈ R := by
          dsimp only [sR]
          have hmem : (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty ↔ j₀.castSucc ∈ R := by
            constructor
            · rintro ⟨i, hi⟩; obtain ⟨hiR, hlt, hc⟩ := mem_filter.mp hi
              have : i = j₀.castSucc := Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (hc.symm.trans hj₀.symm)))
              rwa [← this]
            · intro h; exact ⟨j₀.castSucc, mem_filter.mpr ⟨h, j₀.isLt, hj₀.symm⟩⟩
          by_cases h : j₀.castSucc ∈ R
          · simp [hmem.mpr h, h]
          · simp [mt hmem.mp h, h]
        let A := (univ \ R).filter fun i => i = j₀.castSucc
        let B := (univ \ R).filter fun i => v ∈ blkSet i
        have hdj : Disjoint A B := disjoint_filter.mpr fun i _ hi hvb => by
          subst hi
          have hex : ∃ t : ↑T, f t = col6 j₀.castSucc := by
            by_contra hno; dsimp only [blkSet] at hvb; rw [dif_neg hno] at hvb; exact notMem_empty _ hvb
          obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq j₀.castSucc t ht] at hvb
          exact (mem_sdiff.mp (hfav t (col5 j₀) (ht.trans (hcol6_cast j₀)))).2 (mem_image.mpr ⟨v, hvb, hj₀.symm⟩)
        have hun : (univ \ R).filter (fun i => v ∈ Sc6 i) = A ∪ B := by
          ext i; simp only [A, B, mem_filter, mem_union]
          constructor
          · rintro ⟨hiRc, hvi⟩
            by_cases hlt : i.val < 5
            · set j : Fin 5 := ⟨i.val, hlt⟩
              have hi : i = j.castSucc := Fin.ext rfl
              rcases (hmem_Sc6_lt v hv j).mp (hi ▸ hvi) with hc | hb
              · exact Or.inl ⟨hiRc, hi.trans (congrArg Fin.castSucc (hcol5_inj (hc.symm.trans hj₀.symm)))⟩
              · exact Or.inr ⟨hiRc, hi.symm ▸ hb⟩
            · have hi : i = 5 := Fin.ext (by omega)
              exact absurd (hi ▸ hvi) (disjoint_right.mp hSc6_5_disj_Vout hv)
          · rintro (⟨hiRc, rfl⟩ | ⟨hiRc, hvb⟩)
            · exact ⟨hiRc, (hmem_Sc6_lt v hv j₀).mpr (Or.inl hj₀.symm)⟩
            · refine ⟨hiRc, ?_⟩
              by_cases hlt : i.val < 5
              · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
                exact hi.symm ▸ (hmem_Sc6_lt v hv j).mpr (Or.inr (hi ▸ hvb))
              · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last, ← hblkSet_5]; exact hi ▸ hvb
        have hA_card : A.card = 1 - sR v := by
          by_cases h : j₀.castSucc ∈ R
          · have h1 : sR v = 1 := hsR_iff.mpr h
            have h0 : A = ∅ := filter_eq_empty_iff.mpr fun i hi e => (mem_sdiff.mp hi).2 (e ▸ h)
            rw [h1, h0, card_empty]
          · have h0 : sR v = 0 := by
              dsimp only [sR]; split_ifs with hne
              · exact absurd (hsR_iff.mp (by dsimp only [sR]; rw [if_pos hne])) h
              · rfl
            have h1 : A = {j₀.castSucc} := by
              ext i; simp only [A, mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton]
              exact ⟨And.right, fun e => ⟨e ▸ h, e⟩⟩
            rw [h0, h1, card_singleton]
        rw [hun, card_union_of_disjoint hdj, hA_card]
      have hWa_prop : ∀ v ∈ Vout, Wa v = 0 ∨
          (dT v ≤ 1 ∧ Wa v + q = (1 - sR v) + dRc v + (4 - 2 * dT v - q4 v - sIn v)) := fun v hv => by
        by_cases hhit : (R.filter fun i => i ∈ Sch v).Nonempty
        · right
          obtain ⟨c₀, hc₀⟩ := hhit
          have hc₀R := (mem_filter.mp hc₀).1; have hc₀S := (mem_filter.mp hc₀).2
          have hpos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨c₀, hc₀S⟩
          have hd1 : dT v ≤ 1 := by
            dsimp only [need6, need0] at hpos; rw [if_pos hv] at hpos
            by_contra h; rw [if_neg h] at hpos; omega
          refine ⟨hd1, ?_⟩
          have hRc_cov : univ \ R = ((univ \ R).filter fun i => i ∈ Sch v) ∪ ((univ \ R).filter fun i => v ∈ Sc6 i) := by
            ext i; simp only [mem_union, mem_filter]
            refine ⟨fun hi => ?_, fun h => h.elim And.left And.left⟩
            rcases hR_cl c₀ hc₀R v hc₀S i (mem_sdiff.mp hi).2 with hS | hF
            · exact Or.inl ⟨hi, hS⟩
            · exact Or.inr ⟨hi, (mem_filter.mp hF).2⟩
          have hdj_Rc : Disjoint ((univ \ R).filter fun i => i ∈ Sch v) ((univ \ R).filter fun i => v ∈ Sc6 i) :=
            disjoint_filter.mpr fun i _ hS hSc => hSch_notSc v i hS hSc
          have hq_eq : q = ((univ \ R).filter fun i => i ∈ Sch v).card + ((1 - sR v) + dRc v) := by
            calc q = (univ \ R).card := hRc_card.symm
              _ = ((univ \ R).filter fun i => i ∈ Sch v).card + ((univ \ R).filter fun i => v ∈ Sc6 i).card :=
                    (congrArg Finset.card hRc_cov).trans (card_union_of_disjoint hdj_Rc)
              _ = _ := by rw [hfbRc v hv]
          have hSch_sp : Wa v + ((univ \ R).filter fun i => i ∈ Sch v).card = need6 v := by
            dsimp only [Wa]
            rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right), ← hSch_card v]
            congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
            by_cases h : i ∈ R <;> simp [h]
          dsimp only [need6, need0, sIn] at hSch_sp ⊢; rw [if_pos hv, if_pos hd1] at hSch_sp
          omega
        · left; rw [not_nonempty_iff_eq_empty] at hhit; dsimp only [Wa]; rw [hhit, card_empty]
      have hsum_sIn : ∑ v ∈ Vout, sIn v = 1 := by
        dsimp only [sIn]; rw [← card_filter]
        have : Vout.filter (fun v => v = s) = {s} := by
          ext v; simp only [mem_filter, mem_singleton]; exact ⟨And.right, fun h => ⟨h ▸ hsVout, h⟩⟩
        rw [this, card_singleton]
      have hsR_le1 : ∀ v : Fin 13, sR v ≤ 1 := fun v => by dsimp only [sR]; split_ifs <;> omega
      have hsIn_le1 : ∀ v : Fin 13, sIn v ≤ 1 := fun v => by dsimp only [sIn]; split_ifs <;> omega
      have hsIn_d1 : ∀ v ∈ Vout, sIn v = 1 → dR v + dRc v ≤ 1 := fun v hv h => by
        rw [hd_split v hv]; dsimp only [sIn] at h
        by_cases e : v = s; exact e ▸ hsd1; rw [if_neg e] at h; omega
      have hWa_le_noq : ∀ v ∈ Vout, Wa v = 0 ∨
          (dR v + dRc v ≤ 1 ∧ Wa v + q ≤ (1 - sR v) + dRc v + (4 - 2 * (dR v + dRc v) - sIn v)) := fun v hv => by
        rcases hWa_prop v hv with h0 | ⟨hd1, heq⟩
        · exact Or.inl h0
        · right; rw [← hd_split v hv] at hd1 heq; exact ⟨hd1, by omega⟩
      have hr6_le1 : r_6 ≤ 1 := by dsimp only [r_6]; split_ifs <;> decide
      have hr_eq : r + q = 6 := Nat.add_sub_of_le hr_le6
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
        have hq_le5 : q ≤ 5 := Nat.sub_le_sub_left hr_pos 6
        match q, hq_le5 with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
        | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
      · -- q = 0 (r = 6): Wa + dR <= 4!
        have hpt : ∀ v ∈ Vout, Wa v + dR v ≤ 4 := fun v hv =>
          pt_c3_le5_q0 (Wa v) (dR v) (hdR_v_le v hv).1 (by
            rcases hWa_le_noq v hv with h0 | ⟨hd1, hle⟩
            · exact Or.inl h0
            · right; rw [hq0] at hle
              have hdRc0 : dRc v = 0 := by
                have : (univ \ R).card = 0 := by omega
                have h0' : univ \ R = ∅ := card_eq_zero.mp this
                dsimp only [dRc]; rw [h0', filter_empty, card_empty]
              have hsR1 : sR v = 1 := by
                have hfb := hfbRc v hv
                have : (univ \ R).card = 0 := by omega
                have h0' : univ \ R = ∅ := card_eq_zero.mp this
                rw [h0', filter_empty, card_empty] at hfb
                have := hsR_le1 v; omega
              omega)
        have hs := sum_le_sum hpt
        rw [sum_add_distrib, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hdR_lo, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq0, hs]
      · -- q = 1 (r = 5): 2*Wa + 2*sR + dR + 2*sIn <= 8 on P, <= 6 on Vout \ P => sum <= 46!
        have hptP : ∀ v ∈ P, 2 * Wa v + 2 * sR v + dR v + 2 * sIn v ≤ 8 := fun v hvP => by
          have hv := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
          have hW := hWa_le_noq v hv; rw [hq1] at hW; have := hsR_le1 v; have := hsIn_le1 v; have := hd_split v hv
          rcases hW with h0 | ⟨_, hle⟩ <;> omega
        have hptH : ∀ v ∈ Vout \ P, 2 * Wa v + 2 * sR v + dR v + 2 * sIn v ≤ 6 := fun v hvH => by
          have hv := (mem_sdiff.mp hvH).1
          have hge2 : 2 ≤ dT v := by
            by_contra hlt; exact (mem_sdiff.mp hvH).2 (mem_filter.mpr ⟨hv, by omega⟩)
          have hWa0 : Wa v = 0 := by rcases hWa_prop v hv with h0 | ⟨hd1, _⟩; exact h0; omega
          have hsIn0 : sIn v = 0 := by
            dsimp only [sIn]; rw [if_neg fun h => by subst h; omega]
          have := hsR_le1 v; have := (hdR_v_le v hv).1; omega
        have hsumP := sum_le_sum hptP; have hsumH := sum_le_sum hptH
        rw [sum_const, smul_eq_mul] at hsumP hsumH
        have hP_sub_Vout : P ⊆ Vout := filter_subset _ _
        have hsp := sum_sdiff hP_sub_Vout (f := fun v => 2 * Wa v + 2 * sR v + dR v + 2 * sIn v)
        have hsd := card_sdiff_of_subset hP_sub_Vout
        rw [hVout_card] at hsd
        have hsp_rhs : ∑ v ∈ Vout, (2 * Wa v + 2 * sR v + dR v + 2 * sIn v) =
            2 * ∑ v ∈ Vout, Wa v + 2 * ∑ v ∈ Vout, sR v + ∑ v ∈ Vout, dR v + 2 * ∑ v ∈ Vout, sIn v := by
          simp only [sum_add_distrib, ← mul_sum]
        rw [hsp_rhs] at hsp
        have hP_le6 : P.card ≤ 6 := by rw [← hVout_card]; exact card_le_card hP_sub_Vout
        have hsd_eq : (Vout \ P).card + P.card = 6 := by omega
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hsum_sIn, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq1, hP5, hsumP, hsumH, hsp, hsd_eq]
      · -- q = 2 (r = 4): 2*Wa + 2*sR + dR + 2*sIn <= 6 on ALL Vout!
        have hpt : ∀ v ∈ Vout, 2 * Wa v + 2 * sR v + dR v + 2 * sIn v ≤ 6 := fun v hv => by
          have hW := hWa_le_noq v hv; rw [hq2] at hW; have := hsR_le1 v; have := hsIn_le1 v
          have hsd1_v := hsIn_d1 v hv; have := (hdR_v_le v hv).1
          rcases hW with h0 | ⟨hd1, hle⟩
          · by_cases hs1 : sIn v = 1
            · have := hsd1_v hs1; omega
            · omega
          · omega
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hsum_sIn, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq2, hs]
      · -- q = 3 (r = 3): 2*Wa + sR + dR + 2*sIn <= 4 on ALL Vout!
        have hpt : ∀ v ∈ Vout, 2 * Wa v + sR v + dR v + 2 * sIn v ≤ 4 := fun v hv => by
          have hW := hWa_le_noq v hv; rw [hq3] at hW; have := hsR_le1 v; have := hsIn_le1 v
          have hsd1_v := hsIn_d1 v hv; have := (hdR_v_le v hv).2
          rcases hW with h0 | ⟨hd1, hle⟩
          · by_cases hs1 : sIn v = 1
            · have := hsd1_v hs1; omega
            · omega
          · omega
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hsum_sIn, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq3, hs]
      · -- q = 4 (r = 2): Wa + sIn <= 1 on P, 0 on Vout \ P => sum Wa <= 4!
        have hptP : ∀ v ∈ P, Wa v + sIn v ≤ 1 := fun v hvP => by
          have hv := (mem_filter.mp hvP).1; have hW := hWa_le_noq v hv; rw [hq4] at hW
          have := hsR_le1 v; have := hsIn_le1 v
          rcases hW with h0 | ⟨hd1, hle⟩ <;> omega
        have hptH : ∀ v ∈ Vout \ P, Wa v + sIn v = 0 := fun v hvH => by
          have hv := (mem_sdiff.mp hvH).1
          have hge2 : 2 ≤ dT v := by by_contra hlt; exact (mem_sdiff.mp hvH).2 (mem_filter.mpr ⟨hv, by omega⟩)
          have hWa0 : Wa v = 0 := by rcases hWa_prop v hv with h0 | ⟨hd1, _⟩; exact h0; omega
          have hsIn0 : sIn v = 0 := by dsimp only [sIn]; rw [if_neg fun h => by subst h; omega]
          omega
        have hP_sub_Vout : P ⊆ Vout := filter_subset _ _
        have hsp := sum_sdiff hP_sub_Vout (f := fun v => Wa v + sIn v)
        have hsumP := sum_le_sum hptP; rw [sum_const, smul_eq_mul, mul_one] at hsumP
        have hsumH : ∑ v ∈ Vout \ P, (Wa v + sIn v) = 0 := sum_eq_zero hptH
        have hsp_rhs : ∑ v ∈ Vout, (Wa v + sIn v) = ∑ v ∈ Vout, Wa v + ∑ v ∈ Vout, sIn v := sum_add_distrib
        rw [hsp_rhs] at hsp
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sIn, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq4, hP5, hsumP, hsumH, hsp]
      · -- q = 5 (r = 1): Wa = 0 on ALL Vout!
        have hWa0 : ∑ v ∈ Vout, Wa v = 0 := sum_eq_zero fun v hv => by
          have hW := hWa_le_noq v hv; rw [hq5] at hW; have := hsR_le1 v
          rcases hW with h0 | ⟨hd1, hle⟩; exact h0; omega
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq5, hWa0]
    -- 15-line peeling on Fin 6 via color 5 (Sc6 5 ⊆ Vp, card 3)!
    let CanLast (U : Finset (Fin 6)) (i : Fin 6) : Prop :=
      load i ≤ 7 ∨ ∃ v ∈ Vout, i ∈ Sch v ∧ (v = s ∨ ∃ j ∉ U, j ∈ Sch v)
    have hpeel : ∀ U : Finset (Fin 6), U.Nonempty → ∃ i ∈ U, CanLast U i := by
      intro U hUne; by_contra hstuck; dsimp only [CanLast] at hstuck; push Not at hstuck
      let X := Vout.filter fun v => (Sch v ∩ U).Nonempty
      have hX_prop : ∀ v ∈ X, v ≠ s ∧ Sch v ⊆ U := fun v hvX => by
        have hv := (mem_filter.mp hvX).1; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
        have hst := (hstuck i0 (mem_inter.mp hi0).2).2 v hv (mem_inter.mp hi0).1
        exact ⟨hst.1, fun j hjS => by_contra fun hjU => hst.2 j hjU hjS⟩
      have hX_subP : X ⊆ P := fun v hvX => by
        have hv := (mem_filter.mp hvX).1; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
        have hpos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
        refine mem_filter.mpr ⟨hv, ?_⟩
        dsimp only [need6, need0] at hpos; rw [if_pos hv] at hpos; by_contra h; rw [if_neg h] at hpos; omega
      -- Every i ∈ U has load i = 8 and b(i) ≤ 6 => a(i) ≥ 2, so 2 ≤ |X|!
      obtain ⟨i0, hi0U⟩ := hUne
      have hi08 : load i0 = 8 := by have := (hstuck i0 hi0U).1; have := hload_le8 i0; dsimp only [load] at *; omega
      have hX_ge2 : 2 ≤ X.card := by
        have ha2 : 2 ≤ (univ.filter fun v => i0 ∈ Sch v).card := by
          have := hSc6_le6 i0; dsimp only [load] at hi08; omega
        have hsubX : (univ.filter fun v => i0 ∈ Sch v) ⊆ X := fun v hv => by
          have hS := (mem_filter.mp hv).2
          have hvout : v ∈ Vout := by
            by_contra hn; have hc := hSch_card v; dsimp only [need6] at hc; rw [if_neg hn] at hc
            rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS
          exact mem_filter.mpr ⟨hvout, ⟨i0, mem_inter.mpr ⟨hS, hi0U⟩⟩⟩
        exact ha2.trans (card_le_card hsubX)
      -- Every v with 5 ∈ Sch v is in P!
      have hA5_subP : (univ.filter fun v => (5 : Fin 6) ∈ Sch v) ⊆ P := fun v hv => by
        have hS := (mem_filter.mp hv).2
        have hpos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨5, hS⟩
        have hvout : v ∈ Vout := by by_contra hn; dsimp only [need6] at hpos; rw [if_neg hn] at hpos; omega
        refine mem_filter.mpr ⟨hvout, ?_⟩
        dsimp only [need6, need0] at hpos; rw [if_pos hvout] at hpos; by_contra h; rw [if_neg h] at hpos; omega
      -- Color 5 cannot be in U (if 5 ∈ U then load 5 = 8 => a(5) = 5 => A(5) = P => s ∈ A(5), unstuck!)
      have h5_notU : (5 : Fin 6) ∉ U := fun h5U => by
        have h8 : load 5 = 8 := by have := (hstuck 5 h5U).1; have := hload_le8 5; dsimp only [load] at *; omega
        have ha5 : (univ.filter fun v => (5 : Fin 6) ∈ Sch v).card = 5 := by
          dsimp only [load] at h8; rw [hSc6_card_last] at h8; omega
        have heqP : (univ.filter fun v => (5 : Fin 6) ∈ Sch v) = P := eq_of_subset_of_card_le hA5_subP (by omega)
        have hs5 : (5 : Fin 6) ∈ Sch s := (mem_filter.mp (heqP.symm ▸ hsP : s ∈ univ.filter fun v => (5 : Fin 6) ∈ Sch v)).2
        exact (hstuck 5 h5U).2 s hsVout hs5 |>.1 rfl
      -- Now look at load 5 ∈ {3..8}:
      have h5_le8 := hload_le8 5
      by_cases h5_le6 : load 5 ≤ 6
      · -- hcut between i0 (load 8) and 5 (load ≤ 6) forces 5 ∈ Sch v ∨ 5 ∈ forbid6 v for any v ∈ X!
        obtain ⟨vx, hvx⟩ := card_pos.mp (by omega : 0 < X.card)
        obtain ⟨iu, hiu⟩ := (mem_filter.mp hvx).2
        have hiu8 : load iu = 8 := by have := (hstuck iu (mem_inter.mp hiu).2).1; have := hload_le8 iu; dsimp only [load] at *; omega
        obtain ⟨R, hiuR, h5_notR, _, hR_cl⟩ := hcut iu 5 (by dsimp only [load] at hiu8 h5_le6; omega)
        rcases hR_cl iu hiuR vx (mem_inter.mp hiu).1 5 h5_notR with hS | hF
        · exact h5_notU ((hX_prop vx hvx).2 hS)
        · exact h5_not_forb vx (mem_filter.mp hvx).1 hF
      · -- load 5 ≥ 7 => a(5) ≥ 4, and A(5) ⊆ P \ X => |X| ≤ 5 - 4 = 1, contradicting |X| ≥ 2!
        have ha5_ge4 : 4 ≤ (univ.filter fun v => (5 : Fin 6) ∈ Sch v).card := by
          dsimp only [load] at h5_le6; rw [hSc6_card_last] at h5_le6; omega
        have hdj_AX : Disjoint (univ.filter fun v => (5 : Fin 6) ∈ Sch v) X :=
          disjoint_left.mpr fun v hv5 hvX => h5_notU ((hX_prop v hvX).2 (mem_filter.mp hv5).2)
        have hle5 := (card_le_card (union_subset hA5_subP hX_subP)).trans hP5
        rw [card_union_of_disjoint hdj_AX] at hle5; omega
    obtain ⟨ord6, hord6⟩ := exists_peel_order CanLast hpeel
    let ord7 (t : Fin 7) : Fin 7 := if h : t.val < 6 then col6 (ord6 ⟨t.val, h⟩) else c_empty.castSucc
    have hord7_inj : Function.Injective ord7 := fun t₁ t₂ h => by
      dsimp only [ord7] at h; split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val (ord6.injective (hcol6_inj h)))
      · exact absurd h (hcol6_ne _)
      · exact absurd h.symm (hcol6_ne _)
      · exact Fin.ext (by omega)
    let A7 (t : Fin 7) : Block13 := if h : t.val < 6 then Vout.filter fun v => ord6 ⟨t.val, h⟩ ∈ Sch v else P
    let need7 (v : Fin 13) : ℕ := if v ∈ P then 1 + need6 v else 0
    have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
      dsimp only [need7]
      by_cases hvP : v ∈ P
      · rw [if_pos hvP]; have hvout := (mem_filter.mp hvP).1
        have hsub : insert (6 : Fin 7) ((Sch v).image fun i => (ord6.symm i).castSucc) ⊆
            univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
          rcases mem_insert.mp ht with rfl | h2
          · exact mem_filter.mpr ⟨mem_univ _, by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvP⟩
          · obtain ⟨i, hiS, rfl⟩ := mem_image.mp h2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp only [A7]; rw [dif_pos (show ((ord6.symm i).castSucc : Fin 7).val < 6 from (ord6.symm i).isLt)]
            have heq : (⟨((ord6.symm i).castSucc : Fin 7).val, (ord6.symm i).isLt⟩ : Fin 6) = ord6.symm i := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hvout, hiS⟩
        have hnot6 : (6 : Fin 7) ∉ (Sch v).image fun i => (ord6.symm i).castSucc := fun hm => by
          obtain ⟨i, _, hi⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hi
        calc 1 + need6 v = 1 + (Sch v).card := by rw [hSch_card v]
          _ = (insert (6 : Fin 7) ((Sch v).image fun i => (ord6.symm i).castSucc)).card := by
              rw [card_insert_of_notMem hnot6,
                card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))]; omega
          _ ≤ _ := card_le_card hsub
      · rw [if_neg hvP]; exact Nat.zero_le _
    have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧
        A7 t = univ.image g ∧
        ∀ j : Fin r, j.val + 1 +
            min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
                (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.val < t'.val ∧ g j ∈ A7 t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
      intro t
      by_cases ht6 : t.val < 6
      · set t' : Fin 6 := ⟨t.val, ht6⟩; set i : Fin 6 := ord6 t'
        have hA_eq : A7 t = Vout.filter fun v => i ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht6]
        have hord_eq : ord7 t = col6 i := by dsimp only [ord7]; rw [dif_pos ht6]
        have hA_card : (A7 t).card = (univ.filter fun v => i ∈ Sch v).card := by
          rw [hA_eq]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
          exact ⟨And.right, fun hS => ⟨by
            by_contra hn; have hc := hSch_card v; dsimp only [need6] at hc; rw [if_neg hn] at hc
            rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS, hS⟩⟩
        let fut (v : Fin 13) : ℕ := (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card
        let avail_cnt (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
        let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1 - fut v)
        have hbase : ∀ v ∈ A7 t, 7 - (Sc6 i).card ≤ sc v ∧
            (v = s ∨ (∃ j ∉ (univ.filter fun c : Fin 6 => (ord6.symm c).val ≤ t'.val), j ∈ Sch v) →
              8 - (Sc6 i).card ≤ sc v) := fun v hv => by
          have hvout := (mem_filter.mp (hA_eq ▸ hv)).1; have hiS := (mem_filter.mp (hA_eq ▸ hv)).2
          have hvne := (mem_erase.mp (mem_sdiff.mp hvout).1).1
          have hvP : v ∈ P := mem_filter.mpr ⟨hvout, by
            have hpos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i, hiS⟩
            dsimp only [need6, need0] at hpos; rw [if_pos hvout] at hpos; by_contra h; rw [if_neg h] at hpos; omega⟩
          have hd1 := (mem_filter.mp hvP).2
          have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hneed7_eq : need7 v = 1 + (4 - 2 * dT v - q4 v - if v = s then 1 else 0) := by
            dsimp only [need7, need6, need0]; rw [if_pos hvP, if_pos hvout, if_pos hd1]
          have hfut1 : 1 ≤ fut v := card_pos.mpr ⟨(6 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega,
            by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvP⟩⟩
          have hfut_le : fut v + 1 ≤ need7 v := by
            have hsub : insert t (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'') ⊆
                insert (6 : Fin 7) ((Sch v).image fun c => (ord6.symm c).castSucc) := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx2
              · refine mem_insert_of_mem (mem_image.mpr ⟨i, hiS, Fin.ext ?_⟩)
                simp only [Fin.val_castSucc]; dsimp only [i]; rw [Equiv.symm_apply_apply]
              · have hxA := (mem_filter.mp hx2).2.2
                by_cases hx6 : x.val < 6
                · dsimp only [A7] at hxA; rw [dif_pos hx6] at hxA
                  refine mem_insert_of_mem (mem_image.mpr ⟨ord6 ⟨x.val, hx6⟩, (mem_filter.mp hxA).2, Fin.ext ?_⟩)
                  simp only [Fin.val_castSucc, Equiv.symm_apply_apply]
                · exact (show x = 6 from Fin.ext (by omega)) ▸ mem_insert_self _ _
            have hnt : t ∉ univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := fun h => by
              have := (mem_filter.mp h).2.1; omega
            have hnot6 : (6 : Fin 7) ∉ (Sch v).image fun c => (ord6.symm c).castSucc := fun hm => by
              obtain ⟨c, _, hc⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hc
            have hle := card_le_card hsub
            rw [card_insert_of_notMem hnt, card_insert_of_notMem hnot6,
              card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h)), hSch_card v] at hle
            dsimp only [need7, fut]; rw [if_pos hvP]; omega
          have hav_base : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + (Sc6 i).card := by
            dsimp only [avail_cnt]; rw [hord_eq]
            by_cases hlt : i.val < 5
            · set j5 : Fin 5 := ⟨i.val, hlt⟩; have hi_eq : i = j5.castSucc := Fin.ext rfl
              rw [hi_eq, hSfull7_lt]
              have hv0_not : H.v0 ∉ Sc6 j5.castSucc := fun h => by
                rw [hSc6_lt] at h; rcases mem_union.mp h with h1 | h2
                · exact (mem_erase.mp h1).1 rfl
                · by_cases hex : ∃ t : ↑T, f t = col6 j5.castSucc
                  · obtain ⟨tb, htb⟩ := hex; rw [hblkSet_eq j5.castSucc tb htb] at h2
                    exact (mem_filter.mp (hT_sub tb.2)).2 h2
                  · dsimp only [blkSet] at h2; rw [dif_neg hex] at h2; exact notMem_empty _ h2
              have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc6 j5.castSucc)) v hvne
                (fun h => by rcases mem_insert.mp h with rfl | h2; exact hvne rfl; exact hSch_notSc v i hiS (hi_eq.symm ▸ h2))
              rw [erase_insert hv0_not] at hlb; omega
            · have hi5 : i = 5 := Fin.ext (by omega)
              rw [hi5, hcol6_last, hSfull7_last]
              exact avail_lb_no_v0 hlin (Sc6 5) v (hi5 ▸ hSch_notSc v i hiS)
          constructor
          · dsimp only [sc]; split_ifs at hneed7_eq <;> omega
          · rintro (hvs | ⟨j, hjU, hjS⟩)
            · subst hvs; dsimp only [sc]; rw [if_pos rfl] at hneed7_eq; omega
            · have hgt : t.val < ((ord6.symm j).castSucc : Fin 7).val := by
                have hnotle : ¬ ((ord6.symm j).val ≤ t'.val) := fun h => hjU (mem_filter.mpr ⟨mem_univ j, h⟩)
                have ht'_eq : t'.val = t.val := rfl
                simp only [Fin.val_castSucc]; omega
              have h2fut : 2 ≤ fut v := by
                have hsub : ({(6 : Fin 7), (ord6.symm j).castSucc} : Finset (Fin 7)) ⊆
                    univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := by
                  intro x hx; rcases mem_insert.mp hx with rfl | hx2
                  · exact mem_filter.mpr ⟨mem_univ _, by omega, by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvP⟩
                  · rw [mem_singleton.mp hx2]
                    refine mem_filter.mpr ⟨mem_univ _, hgt, ?_⟩
                    dsimp only [A7]; rw [dif_pos (show ((ord6.symm j).castSucc : Fin 7).val < 6 from (ord6.symm j).isLt)]
                    have heq : (⟨((ord6.symm j).castSucc : Fin 7).val, (ord6.symm j).isLt⟩ : Fin 6) = ord6.symm j := Fin.ext rfl
                    rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hvout, hjS⟩
                have hc := card_le_card hsub
                rwa [card_pair (show (6 : Fin 7) ≠ (ord6.symm j).castSucc from (Fin.castSucc_ne_last _).symm)] at hc
              dsimp only [sc]; split_ifs at hneed7_eq <;> omega
        have hcan := hord6 t'
        have hsc_stair : ∀ b : ℕ, ((A7 t).filter fun v => sc v ≤ b).card ≤ b := fun b => by
          rcases hcan with hle7 | ⟨v_hi, hvout, hiS, hcond⟩
          · have ha_le : (A7 t).card ≤ 7 - (Sc6 i).card := by
              rw [hA_card]; change (univ.filter fun v => i ∈ Sch v).card + (Sc6 i).card ≤ 7 at hle7; omega
            by_cases hb : b < 7 - (Sc6 i).card
            · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := (hbase v hv).1; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · have hle8 := hload_le8 i
            have hSc6_6 := hSc6_le6 i
            have ha_le : (A7 t).card ≤ 8 - (Sc6 i).card := by rw [hA_card]; dsimp only [load] at hle8; omega
            have hv_hiA : v_hi ∈ A7 t := by rw [hA_eq]; exact mem_filter.mpr ⟨hvout, hiS⟩
            have hhi_sc : 8 - (Sc6 i).card ≤ sc v_hi := (hbase v_hi hv_hiA).2 hcond
            by_cases hb1 : b < 7 - (Sc6 i).card
            · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := (hbase v hv).1; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb2 : b = 7 - (Sc6 i).card
              · have hsub : (A7 t).filter (fun v => sc v ≤ b) ⊆ (A7 t).erase v_hi := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have hle := card_le_card hsub; rw [card_erase_of_mem hv_hiA] at hle; omega
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (A7 t) sc hsc_stair
        refine ⟨r, g, hginj, hA_im, fun j => ?_⟩
        have h1 := hsc_ge j
        calc j.val + 1 + min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ g j ∉ Sfull7 (ord7 t'')).card)
                (need7 (g j) - 1 - fut (g j))
            ≤ j.val + 1 + (need7 (g j) - 1 - fut (g j)) := Nat.add_le_add_left (min_le_right _ _) _
          _ ≤ avail_cnt (g j) := by dsimp only [sc] at h1; omega
      · -- t = 6 (c_empty LAST): A7 6 = P (size <= 5) -> [4,4,4,4,5]!
        have hA_eq : A7 t = P := by dsimp only [A7]; rw [dif_neg ht6]
        have hord_eq : ord7 t = c_empty.castSucc := by dsimp only [ord7]; rw [dif_neg ht6]
        let avail_cnt (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
        let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1)
        have hfut0 : ∀ v : Fin 13, (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card = 0 := fun v =>
          card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t'' _ h => by have := t''.isLt; omega)
        have hsc_base : ∀ v ∈ P, 4 + (if v = s then 1 else 0) ≤ sc v := fun v hvP => by
          have hvout := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
          have hvne := (mem_erase.mp (mem_sdiff.mp hvout).1).1
          have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hlb : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + 2 := by
            dsimp only [avail_cnt]; rw [hord_eq, hSfull7_empty]
            have h := H.avail_lb_v0 hlin (H.starTri c_empty) v hvne (fun hm =>
              hcol_Vout_notS3 v hvout (H.hcol_unique v hvne c_empty hm ▸ hc_empty_S3))
            rw [card_erase_of_mem (H.hstar_v0 c_empty), H.hstar_card] at h; omega
          dsimp only [sc, need7, need6, need0]; rw [if_pos hvP, if_pos hvout, if_pos hd1]
          split_ifs <;> omega
        have hsc_stair : ∀ b : ℕ, (P.filter fun v => sc v ≤ b).card ≤ b := fun b => by
          by_cases hb4 : b < 4
          · have : P.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc_base v hv; omega
            rw [this, card_empty]; exact Nat.zero_le _
          · by_cases hb4e : b = 4
            · have hsub : P.filter (fun v => sc v ≤ b) ⊆ P.erase s := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := hsc_base v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                  (mem_filter.mp hv).1⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hsP] at hle; omega
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum P sc hsc_stair
        refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
        have h1 := hsc_ge j; rw [hfut0 (g j), Nat.sub_zero]
        calc j.val + 1 + min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ g j ∉ Sfull7 (ord7 t'')).card)
                (need7 (g j) - 1)
            ≤ j.val + 1 + (need7 (g j) - 1) := Nat.add_le_add_left (min_le_right _ _) _
          _ ≤ avail_cnt (g j) := by dsimp only [sc] at h1; omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
      build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
    refine close_of_k7_precover_any L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match
      (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) hN0_pdisj s ?_ ?_
    · intro v hd3
      have hvP := hv_inP_of_d3 v hd3; have hvout := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      dsimp only [need7, need6, need0] at hcov_v; rw [if_pos hvP, if_pos hvout, if_pos hd1] at hcov_v
      split_ifs at hcov_v <;> omega
    · intro v hd3 hnes
      have hvP := hv_inP_of_d3 v hd3; have hvout := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      dsimp only [need7, need6, need0] at hcov_v; rw [if_pos hvP, if_pos hvout, if_pos hd1, if_neg hnes] at hcov_v
      omega
  · -- SUBCASE 2: |P| = 6 (so P = Vout, every v ∈ Vout has dT v ≤ 1!) -> max_load ≤ 7, ZERO peeling!
    have hP6 : P.card = 6 := by omega
    have hP_eq : P = Vout := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hVout_card, hP6])
    have hall_d1 : ∀ v ∈ Vout, dT v ≤ 1 := fun v hv => (mem_filter.mp (hP_eq.symm ▸ hv : v ∈ P)).2
    have hsum_q4_ge1 : 1 ≤ ∑ v ∈ Vout, q4 v := by
      have heq : ∑ v ∈ Vout, q4 v = ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card := by
        dsimp only [q4]; simp_rw [card_filter]; exact sum_comm
      rw [heq]
      calc 1 = ∑ _b ∈ T.filter (fun b => b.card = 4), 1 := by rw [sum_const, smul_eq_mul, hn4_1, mul_one]
        _ ≤ ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card := sum_le_sum fun b hb => by
            have hbT := (mem_filter.mp hb).1; have hb4' := (mem_filter.mp hb).2
            have hsub_V' : b ⊆ V' := fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub hbT)).2 (h ▸ hx), mem_univ x⟩
            have hfeq : Vout.filter (fun v => v ∈ b) = b \ Vp := by
              ext x; simp only [Vout, mem_filter, mem_sdiff]
              exact ⟨fun ⟨⟨_, hn⟩, hx⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨⟨hsub_V' hx, hn⟩, hx⟩⟩
            have hsd := card_sdiff_add_card_inter b Vp
            rw [hfeq]
            by_cases hp4 : b ∈ P4
            · have : (b ∩ Vp).card = 3 := hP4_inter3 b hp4; omega
            · have : (b ∩ Vp).card ≤ 1 := hout_inter1 b (mem_sdiff.mpr ⟨hbT, hp4⟩); omega
    have hs_q4_0 : q4 s = 0 := by
      by_contra hne
      have hqs1 : q4 s = 1 := by
        have hq : q4 s ≤ dT s := card_le_card (filter_subset_filter _ (filter_subset _ _))
        omega
      have hns1 : need0 s = 1 := by
        have hq : q4 s ≤ dT s := card_le_card (filter_subset_filter _ (filter_subset _ _))
        dsimp only [need0]; rw [if_pos hsd1]; omega
      have hall_q1 : ∀ v ∈ Vout, q4 v = 1 := fun v hv => by
        have hle := hs_max v (hP_eq.symm ▸ hv)
        have hd1 := hall_d1 v hv
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        rw [hns1] at hle; dsimp only [need0] at hle; rw [if_pos hd1] at hle; omega
      have hsum6 : ∑ v ∈ Vout, q4 v = 6 := by
        calc ∑ v ∈ Vout, q4 v = ∑ _v ∈ Vout, 1 := sum_congr rfl hall_q1
          _ = 6 := by rw [sum_const, smul_eq_mul, hVout_card, mul_one]
      have hsum_le4 : ∑ v ∈ Vout, q4 v ≤ 4 := by
        have heq : ∑ v ∈ Vout, q4 v = ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card := by
          dsimp only [q4]; simp_rw [card_filter]; exact sum_comm
        rw [heq]
        calc ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card
            ≤ ∑ b ∈ T.filter (fun b => b.card = 4), b.card := sum_le_sum fun b _ => card_le_card (fun x hx => (mem_filter.mp hx).2)
          _ = ∑ _b ∈ T.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => (mem_filter.mp hb).2
          _ = 4 := by rw [sum_const, smul_eq_mul, hn4_1, one_mul]
      omega
    have hvx_ex : ∃ v_x ∈ Vout, v_x ≠ s ∧ q4 v_x = 1 := by
      have hge1 : 1 ≤ ∑ v ∈ Vout.erase s, q4 v := by
        have hsp := add_sum_erase Vout q4 hsVout; omega
      by_contra hno; push Not at hno
      have h0 : ∑ v ∈ Vout.erase s, q4 v = 0 := sum_eq_zero fun v hv => by
        have hv1 := (mem_erase.mp hv).1; have hv2 := mem_of_mem_erase hv
        have hqle : q4 v ≤ 1 := (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hall_d1 v hv2)
        have := hno v hv2 hv1; omega
      omega
    obtain ⟨v_x, hvxVout, hvx_nes, hvx_q4⟩ := hvx_ex
    have hvx_dT1 : dT v_x = 1 := by
      have hq : q4 v_x ≤ dT v_x := card_le_card (filter_subset_filter _ (filter_subset _ _))
      have hd1 := hall_d1 v_x hvxVout; omega
    let need6 (v : Fin 13) : ℕ :=
      if v ∈ Vout then need0 v - (if v = s then 1 else 0) else 0
    have hfeas : ∀ v : Fin 13, need6 v + (forbid6 v).card ≤ 6 := fun v => by
      dsimp only [need6]
      by_cases hv : v ∈ Vout
      · rw [if_pos hv, hforb6_card v hv]
        have hd1 := hall_d1 v hv; dsimp only [need0]; split_ifs <;> omega
      · rw [if_neg hv, zero_add]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    obtain ⟨Sch, hSch_card, hSch_disj, hcut, _⟩ :=
      exists_weighted_lex_schedule forbid6 need6 (fun i => (Sc6 i).card) (fun _ _ => 0) hfeas
    have hSch_notSc : ∀ v : Fin 13, ∀ i ∈ Sch v, v ∉ Sc6 i := fun v i hi hSc =>
      disjoint_left.mp (hSch_disj v) hi (mem_filter.mpr ⟨mem_univ i, hSc⟩)
    let load (i : Fin 6) : ℕ := (univ.filter fun v => i ∈ Sch v).card + (Sc6 i).card
    -- Prove max_load ≤ 7 on ALL 6 colors of Fin 6!
    have hload_le7 : ∀ i : Fin 6, load i ≤ 7 := by
      by_contra hnot; push Not at hnot; obtain ⟨c_hi, hhi⟩ := hnot
      have hR_ex : ∃ R : Finset (Fin 6), R.Nonempty ∧
          (∀ c ∈ R, 7 ≤ load c) ∧ (∃ c ∈ R, 8 ≤ load c) ∧
          (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid6 v) := by
        by_cases hall : ∀ c : Fin 6, 7 ≤ load c
        · exact ⟨univ, univ_nonempty, fun c _ => hall c, ⟨c_hi, mem_univ _, hhi⟩,
            fun _ _ _ _ _ hc' => absurd (mem_univ _) hc'⟩
        · push Not at hall; obtain ⟨c_lo, hlo⟩ := hall
          obtain ⟨R, hhiR, _, hR_lb, hR_cl⟩ := hcut c_hi c_lo (by dsimp only [load] at hhi hlo; omega)
          exact ⟨R, ⟨c_hi, hhiR⟩, fun c hc => by have := hR_lb c hc; dsimp only [load] at hhi ⊢; omega,
            ⟨c_hi, hhiR, hhi⟩, hR_cl⟩
      obtain ⟨R, hRne, hR7, ⟨c8, hc8R, h8⟩, hR_cl⟩ := hR_ex
      set r := R.card with hr_def
      have hr_pos : 1 ≤ r := card_pos.mpr hRne
      have hr_le6 : r ≤ 6 := (card_le_card (subset_univ R)).trans (by rw [card_univ, Fintype.card_fin])
      set q := 6 - r with hq_def
      have hRc_card : (univ \ R).card = q := by
        rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
      have hsum_load_R : 7 * r + 1 ≤ ∑ c ∈ R, load c := by
        have hsp := add_sum_erase R load hc8R
        have hrest : ∑ c ∈ R.erase c8, 7 ≤ ∑ c ∈ R.erase c8, load c :=
          sum_le_sum fun c hc => hR7 c (mem_of_mem_erase hc)
        rw [sum_const, smul_eq_mul, card_erase_of_mem hc8R] at hrest; omega
      obtain ⟨hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2,
        hsum_Sc, hsum_sR, hdR_lo, _, _⟩ := hR_budget R
      obtain ⟨_, _, _, hbs3_le_c, hk4qo_le, hk4sq_le, _, _, _, hdRc_lo, _, _⟩ := hR_budget (univ \ R)
      set r_out := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3).card
      set k_s3 := (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3).card
      set r_6 := if (5 : Fin 6) ∈ R then 1 else 0
      set b_s3 := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty).card
      set k4_ro := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4).card
      set k4_sr := (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4).card
      set b_s3_c := ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).Nonempty).card
      set k4_qo := ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4).card
      set k4_sq := ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4).card
      -- Total 4-blocks across Fin 6 is 2 (since t6 in color 5 is a 3-block!):
      have hk4_tot : k4_ro + k4_sr + k4_qo + k4_sq = 1 := by
        have hF4 : (univ.filter fun i : Fin 6 => (blkSet i).card = 4).card = 1 := by
          rw [← hn4_1]
          refine card_bij (fun i _ => blkSet i)
            (fun i hi => by
              have h4 := (mem_filter.mp hi).2
              have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at h4; rw [dif_neg hno, card_empty] at h4; omega
              obtain ⟨t, ht⟩ := hex; exact mem_filter.mpr ⟨hblkSet_eq i t ht ▸ t.2, h4⟩)
            (fun a ha b hb heq => by
              have ha4 := (mem_filter.mp ha).2; have hb4' := (mem_filter.mp hb).2
              have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; dsimp only [blkSet] at ha4; rw [dif_neg hno, card_empty] at ha4; omega
              have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; dsimp only [blkSet] at hb4'; rw [dif_neg hno, card_empty] at hb4'; omega
              obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
              rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
              exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
            (fun b hb => by
              obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
        have hpart4 : (univ.filter fun i : Fin 6 => (blkSet i).card = 4) =
            (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) ∪
            (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4) ∪
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) ∪
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4) := by
          ext i; simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
          constructor
          · intro h4
            have hlt : i.val < 5 := by
              by_contra hge; have hi5 : i = 5 := Fin.ext (by omega)
              rw [hi5, hblkSet_5, ht6_3] at h4; omega
            by_cases hR : i ∈ R <;> by_cases hS : col5 ⟨i.val, hlt⟩ ∈ S3
            · exact Or.inl (Or.inl (Or.inr ⟨hR, ⟨hlt, hS⟩, h4⟩))
            · exact Or.inl (Or.inl (Or.inl ⟨hR, ⟨hlt, hS⟩, h4⟩))
            · exact Or.inr ⟨hR, ⟨hlt, hS⟩, h4⟩
            · exact Or.inl (Or.inr ⟨hR, ⟨hlt, hS⟩, h4⟩)
          · rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> exact h
        rw [hpart4] at hF4
        have hd1 : Disjoint (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4)
            (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4) :=
          disjoint_filter.mpr fun _ _ ⟨⟨_, hn⟩, _⟩ ⟨⟨_, hm⟩, _⟩ => hn hm
        have hd2 : Disjoint ((R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) ∪
              (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4))
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) :=
          disjoint_union_left.mpr ⟨disjoint_filter_filter disjoint_sdiff_self_right,
            disjoint_filter_filter disjoint_sdiff_self_right⟩
        have hd3 : Disjoint (((R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) ∪
              (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4)) ∪
              ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4))
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4) :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_filter_filter disjoint_sdiff_self_right,
            disjoint_filter_filter disjoint_sdiff_self_right⟩,
            disjoint_filter.mpr fun _ _ ⟨⟨_, hn⟩, _⟩ ⟨⟨_, hm⟩, _⟩ => hn hm⟩
        rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hF4
        exact hF4
      let sR (v : Fin 13) : ℕ := if (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0
      let dR (v : Fin 13) : ℕ := (R.filter fun i => v ∈ blkSet i).card
      let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun i => v ∈ blkSet i).card
      let sIn (v : Fin 13) : ℕ := if v = s then 1 else 0
      let xIn (_v : Fin 13) : ℕ := 0
      let Wa (v : Fin 13) : ℕ := (R.filter fun i => i ∈ Sch v).card
      change r_out + k_s3 + r_6 = r at hpart
      change r_out ≤ 3 at hro3; change k_s3 ≤ 2 at hks32; change b_s3 ≤ k_s3 at hbs3_le
      change k4_ro ≤ r_out at hk4ro_le; change k4_sr ≤ b_s3 at hk4sr_le; change k4_ro + k4_sr ≤ 2 at hk4_le2
      change ∑ i ∈ R, (Sc6 i).card = (5 * r_out + k4_ro) + (2 * k_s3 + 3 * b_s3 + k4_sr) + 3 * r_6 at hsum_Sc
      change ∑ v ∈ Vout, sR v = 2 * r_out at hsum_sR
      change k4_ro + 2 * b_s3 + k4_sr ≤ ∑ v ∈ Vout, dR v at hdR_lo
      change k4_qo + 2 * b_s3_c + k4_sq ≤ ∑ v ∈ Vout, dRc v at hdRc_lo
      change k4_sq ≤ b_s3_c at hk4sq_le
      have hsum_load_eq : ∑ i ∈ R, load i = ∑ i ∈ R, (Sc6 i).card + ∑ v ∈ Vout, Wa v := by
        have h1 : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ Vout, Wa v := by
          calc ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card
              = ∑ v : Fin 13, Wa v := by dsimp only [Wa]; simp_rw [card_filter]; exact sum_comm
            _ = ∑ v ∈ Vout, Wa v := by
                symm; refine sum_subset (subset_univ Vout) fun v _ hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => ?_)
                have hc := hSch_card v; dsimp only [need6] at hc; rw [if_neg hv] at hc
                rw [card_eq_zero.mp hc] at hi; exact notMem_empty _ hi
        dsimp only [load]; rw [sum_add_distrib, h1, add_comm]
      have hd_split : ∀ v ∈ Vout, dR v + dRc v = dT v := fun v hv => by
        have h1 : dR v + dRc v = (univ.filter fun i : Fin 6 => v ∈ blkSet i).card := by
          dsimp only [dR, dRc]
          rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right)]
          congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
          by_cases h : i ∈ R <;> simp [h]
        rw [h1]; dsimp only [dT]
        refine card_bij (fun i _ => blkSet i)
          (fun i hi => by
            have hvi := (mem_filter.mp hi).2
            have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at hvi; rw [dif_neg hno] at hvi; exact notMem_empty _ hvi
            obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht]; exact mem_filter.mpr ⟨t.2, hblkSet_eq i t ht ▸ hvi⟩)
          (fun a ha b hb heq => by
            have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; have hv1 := (mem_filter.mp ha).2; dsimp only [blkSet] at hv1; rw [dif_neg hno] at hv1; exact notMem_empty _ hv1
            have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; have hv2 := (mem_filter.mp hb).2; dsimp only [blkSet] at hv2; rw [dif_neg hno] at hv2; exact notMem_empty _ hv2
            obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
            rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
            exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
          (fun b hb => by
            obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
            exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
      have hfbRc : ∀ v ∈ Vout, ((univ \ R).filter fun i => v ∈ Sc6 i).card = (1 - sR v) + dRc v := fun v hv => by
        have hne_ce : H.colOf v ≠ c_empty := fun h => hcol_Vout_notS3 v hv (h ▸ hc_empty_S3)
        obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) hne_ce
        have hsR_iff : sR v = 1 ↔ j₀.castSucc ∈ R := by
          dsimp only [sR]
          have hmem : (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty ↔ j₀.castSucc ∈ R := by
            constructor
            · rintro ⟨i, hi⟩; obtain ⟨hiR, hlt, hc⟩ := mem_filter.mp hi
              have : i = j₀.castSucc := Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (hc.symm.trans hj₀.symm)))
              rwa [← this]
            · intro h; exact ⟨j₀.castSucc, mem_filter.mpr ⟨h, j₀.isLt, hj₀.symm⟩⟩
          by_cases h : j₀.castSucc ∈ R
          · simp [hmem.mpr h, h]
          · simp [mt hmem.mp h, h]
        let A := (univ \ R).filter fun i => i = j₀.castSucc
        let B := (univ \ R).filter fun i => v ∈ blkSet i
        have hdj : Disjoint A B := disjoint_filter.mpr fun i _ hi hvb => by
          subst hi
          have hex : ∃ t : ↑T, f t = col6 j₀.castSucc := by by_contra hno; dsimp only [blkSet] at hvb; rw [dif_neg hno] at hvb; exact notMem_empty _ hvb
          obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq j₀.castSucc t ht] at hvb
          exact (mem_sdiff.mp (hfav t (col5 j₀) (ht.trans (hcol6_cast j₀)))).2 (mem_image.mpr ⟨v, hvb, hj₀.symm⟩)
        have hun : (univ \ R).filter (fun i => v ∈ Sc6 i) = A ∪ B := by
          ext i; simp only [A, B, mem_filter, mem_union]
          constructor
          · rintro ⟨hiRc, hvi⟩
            by_cases hlt : i.val < 5
            · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
              rcases (hmem_Sc6_lt v hv j).mp (hi ▸ hvi) with hc | hb
              · exact Or.inl ⟨hiRc, hi.trans (congrArg Fin.castSucc (hcol5_inj (hc.symm.trans hj₀.symm)))⟩
              · exact Or.inr ⟨hiRc, hi.symm ▸ hb⟩
            · have hi : i = 5 := Fin.ext (by omega); exact absurd (hi ▸ hvi) (disjoint_right.mp hSc6_5_disj_Vout hv)
          · rintro (⟨hiRc, rfl⟩ | ⟨hiRc, hvb⟩)
            · exact ⟨hiRc, (hmem_Sc6_lt v hv j₀).mpr (Or.inl hj₀.symm)⟩
            · refine ⟨hiRc, ?_⟩
              by_cases hlt : i.val < 5
              · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
                exact hi.symm ▸ (hmem_Sc6_lt v hv j).mpr (Or.inr (hi ▸ hvb))
              · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last, ← hblkSet_5]; exact hi ▸ hvb
        have hA_card : A.card = 1 - sR v := by
          by_cases h : j₀.castSucc ∈ R
          · have h1 : sR v = 1 := hsR_iff.mpr h
            have h0 : A = ∅ := filter_eq_empty_iff.mpr fun i hi e => (mem_sdiff.mp hi).2 (e ▸ h)
            rw [h1, h0, card_empty]
          · have h0 : sR v = 0 := by
              dsimp only [sR]; split_ifs with hne
              · exact absurd (hsR_iff.mp (by dsimp only [sR]; rw [if_pos hne])) h
              · rfl
            have h1 : A = {j₀.castSucc} := by
              ext i; simp only [A, mem_filter, mem_sdiff, mem_univ, true_and, mem_singleton]
              exact ⟨And.right, fun e => ⟨e ▸ h, e⟩⟩
            rw [h0, h1, card_singleton]
        rw [hun, card_union_of_disjoint hdj, hA_card]
      have hWa_prop : ∀ v ∈ Vout, Wa v = 0 ∨
          Wa v + q = (1 - sR v) + dRc v + (if xIn v = 1 then 2 else 4 - 2 * (dR v + dRc v) - q4 v - sIn v) := fun v hv => by
        by_cases hhit : (R.filter fun i => i ∈ Sch v).Nonempty
        · right
          obtain ⟨c₀, hc₀⟩ := hhit
          have hc₀R := (mem_filter.mp hc₀).1; have hc₀S := (mem_filter.mp hc₀).2
          have hRc_cov : univ \ R = ((univ \ R).filter fun i => i ∈ Sch v) ∪ ((univ \ R).filter fun i => v ∈ Sc6 i) := by
            ext i; simp only [mem_union, mem_filter]
            refine ⟨fun hi => ?_, fun h => h.elim And.left And.left⟩
            rcases hR_cl c₀ hc₀R v hc₀S i (mem_sdiff.mp hi).2 with hS | hF
            · exact Or.inl ⟨hi, hS⟩
            · exact Or.inr ⟨hi, (mem_filter.mp hF).2⟩
          have hdj_Rc : Disjoint ((univ \ R).filter fun i => i ∈ Sch v) ((univ \ R).filter fun i => v ∈ Sc6 i) :=
            disjoint_filter.mpr fun i _ hS hSc => hSch_notSc v i hS hSc
          have hq_eq : q = ((univ \ R).filter fun i => i ∈ Sch v).card + ((1 - sR v) + dRc v) := by
            calc q = (univ \ R).card := hRc_card.symm
              _ = ((univ \ R).filter fun i => i ∈ Sch v).card + ((univ \ R).filter fun i => v ∈ Sc6 i).card :=
                    (congrArg Finset.card hRc_cov).trans (card_union_of_disjoint hdj_Rc)
              _ = _ := by rw [hfbRc v hv]
          have hSch_sp : Wa v + ((univ \ R).filter fun i => i ∈ Sch v).card = need6 v := by
            dsimp only [Wa]
            rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right), ← hSch_card v]
            congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
            by_cases h : i ∈ R <;> simp [h]
          have hd1 := hall_d1 v hv; rw [hd_split v hv]
          dsimp only [need6, need0, sIn, xIn] at hSch_sp ⊢; rw [if_pos hv, if_pos hd1] at hSch_sp
          rw [if_neg (by omega : ¬ (0 = 1))]; omega
        · left; rw [not_nonempty_iff_eq_empty] at hhit; dsimp only [Wa]; rw [hhit, card_empty]
      have hsum_sIn : ∑ v ∈ Vout, sIn v = 1 := by
        dsimp only [sIn]; rw [← card_filter]
        have : Vout.filter (fun v => v = s) = {s} := by
          ext v; simp only [mem_filter, mem_singleton]; exact ⟨And.right, fun h => ⟨h ▸ hsVout, h⟩⟩
        rw [this, card_singleton]
      have hsum_xIn : ∑ v ∈ Vout, xIn v = 0 := by simp [xIn]
      have hsR_le1 : ∀ v : Fin 13, sR v ≤ 1 := fun v => by dsimp only [sR]; split_ifs <;> omega
      have hsIn_le1 : ∀ v : Fin 13, sIn v ≤ 1 := fun v => by dsimp only [sIn]; split_ifs <;> omega
      have hxIn_le1 : ∀ v : Fin 13, xIn v ≤ 1 := fun _ => by dsimp only [xIn]; omega
      have hxIn_prop : ∀ v ∈ Vout, xIn v = 1 → dR v + dRc v = 1 ∧ q4 v = 1 ∧ sIn v = 0 := fun _ _ h => by
        dsimp only [xIn] at h; omega
      have hb_s3_tot : 1 ≤ b_s3 + b_s3_c := by
        have hne : (T \ P4).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset (filter_subset _ _), hP4_4]; omega)
        obtain ⟨t5, ht5⟩ := hne
        have ht5T : t5 ∈ T := (mem_sdiff.mp ht5).1
        have ht5_nP4 : t5 ∉ P4 := (mem_sdiff.mp ht5).2
        obtain ⟨i5, hi5⟩ := hcol6_surj (f ⟨t5, ht5T⟩) (hf_ne_empty ⟨t5, ht5T⟩)
        have hlt5 : i5.val < 5 := by
          by_contra hge; have hi5_eq : i5 = 5 := Fin.ext (by omega)
          rw [hi5_eq, hcol6_last] at hi5
          have : t5 = t6 := congrArg Subtype.val (hfinj (hi5.symm.trans ht6_f.symm))
          exact ht5_nP4 (this ▸ ht6_P4)
        have hS3_i5 : col5 ⟨i5.val, hlt5⟩ ∈ S3 := by
          have hmem : f ⟨t5, ht5T⟩ ∈ S3.image Fin.castSucc := by
            by_contra hnS; exact ht5_nP4 ((hf_P4_iff ⟨t5, ht5T⟩).mpr hnS)
          obtain ⟨c, hcS, hceq⟩ := mem_image.mp hmem
          have hi5_eq : col6 i5 = (col5 ⟨i5.val, hlt5⟩).castSucc := by
            conv_lhs => rw [show i5 = (⟨i5.val, hlt5⟩ : Fin 5).castSucc from Fin.ext rfl]
            exact hcol6_cast _
          rw [← hi5, hi5_eq] at hceq
          exact Fin.castSucc_injective 6 hceq ▸ hcS
        have hblk_ne : (blkSet i5).Nonempty := by
          rw [hblkSet_eq i5 ⟨t5, ht5T⟩ hi5.symm]
          have h3 : 3 ≤ t5.card := (mem_filter.mp (mem_filter.mp (hT_sub ht5T)).1).2
          exact card_pos.mp (by dsimp only; omega)
        by_cases hiR : i5 ∈ R
        · have : 1 ≤ b_s3 := card_pos.mpr ⟨i5, mem_filter.mpr ⟨hiR, ⟨hlt5, hS3_i5⟩, hblk_ne⟩⟩; omega
        · have : 1 ≤ b_s3_c := card_pos.mpr ⟨i5, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hiR⟩, ⟨hlt5, hS3_i5⟩, hblk_ne⟩⟩; omega
      have hk4qo_le_rem : k4_qo + r_out ≤ 3 := by
        have hdj : Disjoint (R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3)
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4) :=
          disjoint_filter_filter disjoint_sdiff_self_right
        have hle3 : ((R.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∪
            ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∉ S3) ∧ (blkSet i).card = 4)).card ≤ 3 := by
          have hcard_comp : (univ \ S3 : Finset (Fin 6)).card = 3 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS3]
          rw [← hcard_comp]
          refine card_le_card_of_injOn (fun i : Fin 6 => if h : i.val < 5 then col5 ⟨i.val, h⟩ else c_empty) ?_ ?_
          · intro i hi
            rcases mem_union.mp (mem_coe.mp hi) with h1 | h2
            · obtain ⟨_, hlt, hn⟩ := mem_filter.mp h1; dsimp only; rw [dif_pos hlt]; exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
            · obtain ⟨_, ⟨hlt, hn⟩, _⟩ := mem_filter.mp h2; dsimp only; rw [dif_pos hlt]; exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
          · intro a ha b hb heq
            have ha1 : ∃ h : a.val < 5, col5 ⟨a.val, h⟩ ∉ S3 := by
              rcases mem_union.mp (mem_coe.mp ha) with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2.1
            have hb1 : ∃ h : b.val < 5, col5 ⟨b.val, h⟩ ∉ S3 := by
              rcases mem_union.mp (mem_coe.mp hb) with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2.1
            dsimp only at heq; rw [dif_pos ha1.1, dif_pos hb1.1] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj heq))
        rw [card_union_of_disjoint hdj] at hle3; change r_out + k4_qo ≤ 3 at hle3; omega
      -- Also ∑_{v ∈ Vout} dT v ≤ 6 (since dT ≤ 1 on Vout) and ∑_{v ∈ Vout} q4 v ≥ k4_ro + k4_qo + 3*(k4_sr + k4_sq)!
      have hsum_dT_le6 : ∑ v ∈ Vout, dR v + ∑ v ∈ Vout, dRc v ≤ 6 := by
        rw [← sum_add_distrib]
        calc ∑ v ∈ Vout, (dR v + dRc v) = ∑ v ∈ Vout, dT v := sum_congr rfl fun v hv => hd_split v hv
          _ ≤ ∑ _v ∈ Vout, 1 := sum_le_sum fun v hv => hall_d1 v hv
          _ = 6 := by rw [sum_const, smul_eq_mul, hVout_card, mul_one]
      have hsum_q4_lb : k4_ro + k4_qo + 3 * (k4_sr + k4_sq) ≤ ∑ v ∈ Vout, q4 v := by
        have heq : ∑ v ∈ Vout, q4 v = ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card := by
          dsimp only [q4]; simp_rw [card_filter]; exact sum_comm
        rw [heq]
        have hbij : ∑ b ∈ T.filter (fun b => b.card = 4), (Vout.filter fun v => v ∈ b).card =
            ∑ i ∈ univ.filter (fun i : Fin 6 => (blkSet i).card = 4), (Vout.filter fun v => v ∈ blkSet i).card := by
          symm; refine sum_bij (fun i _ => blkSet i)
            (fun i hi => by
              have h4 := (mem_filter.mp hi).2
              have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at h4; rw [dif_neg hno, card_empty] at h4; omega
              obtain ⟨t, ht⟩ := hex; exact mem_filter.mpr ⟨hblkSet_eq i t ht ▸ t.2, h4⟩)
            (fun a ha b hb heq => by
              have ha4 := (mem_filter.mp ha).2; have hb4' := (mem_filter.mp hb).2
              have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; dsimp only [blkSet] at ha4; rw [dif_neg hno, card_empty] at ha4; omega
              have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; dsimp only [blkSet] at hb4'; rw [dif_neg hno, card_empty] at hb4'; omega
              obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
              rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
              exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
            (fun b hb => by
              obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
              exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
            (fun _ _ => rfl)
        rw [hbij]
        -- Each 4-block in R_s3 or Rc_s3 has >= 3 vertices in Vout, each in R_out or Rc_out has >= 1!
        have hlb_pt : ∀ i ∈ univ.filter (fun i : Fin 6 => (blkSet i).card = 4),
            (if (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) then 3 else 1) ≤ (Vout.filter fun v => v ∈ blkSet i).card := fun i hi => by
          have h4 := (mem_filter.mp hi).2
          have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at h4; rw [dif_neg hno, card_empty] at h4; omega
          obtain ⟨t, ht⟩ := hex; rw [hblkSet_eq i t ht] at h4 ⊢
          have hsub_V' : t.1 ⊆ V' := fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub t.2)).2 (h ▸ hx), mem_univ x⟩
          have hfeq : Vout.filter (fun v => v ∈ t.1) = t.1 \ Vp := by
            ext x; simp only [Vout, mem_filter, mem_sdiff]
            exact ⟨fun ⟨⟨_, hn⟩, hx⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨⟨hsub_V' hx, hn⟩, hx⟩⟩
          have hsd := card_sdiff_add_card_inter t.1 Vp
          rw [hfeq]
          split_ifs with hS3i
          · obtain ⟨hlt, hmS⟩ := hS3i
            have ht_notP4 : t.1 ∈ T \ P4 := mem_sdiff.mpr ⟨t.2, fun hp4 => by
              have hi_eq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
              exact (hf_P4_iff t).mp hp4 (by rw [ht, hi_eq, hcol6_cast]; exact mem_image_of_mem _ hmS)⟩
            have : (t.1 ∩ Vp).card ≤ 1 := hout_inter1 t.1 ht_notP4; omega
          · by_cases hp4 : t.1 ∈ P4
            · have : (t.1 ∩ Vp).card = 3 := hP4_inter3 t.1 hp4; omega
            · have : (t.1 ∩ Vp).card ≤ 1 := hout_inter1 t.1 (mem_sdiff.mpr ⟨t.2, hp4⟩); omega
        have hsum_lb := sum_le_sum hlb_pt
        have hsum_eq : ∑ i ∈ univ.filter (fun i : Fin 6 => (blkSet i).card = 4),
            (if (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) then 3 else 1) =
            k4_ro + k4_qo + 3 * (k4_sr + k4_sq) := by
          have h1 : ∀ i ∈ univ.filter (fun i : Fin 6 => (blkSet i).card = 4),
              (if (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) then 3 else 1) =
              1 + if (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) then 2 else 0 := fun i _ => by split_ifs <;> omega
          rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul]
          have hF4_2 : (univ.filter fun i : Fin 6 => (blkSet i).card = 4).card = 1 := by
            rw [← hn4_1]
            refine card_bij (fun i _ => blkSet i)
              (fun i hi => by
                have h4 := (mem_filter.mp hi).2
                have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at h4; rw [dif_neg hno, card_empty] at h4; omega
                obtain ⟨t, ht⟩ := hex; exact mem_filter.mpr ⟨hblkSet_eq i t ht ▸ t.2, h4⟩)
              (fun a ha b hb heq => by
                have ha4 := (mem_filter.mp ha).2; have hb4' := (mem_filter.mp hb).2
                have h1 : ∃ t : ↑T, f t = col6 a := by by_contra hno; dsimp only [blkSet] at ha4; rw [dif_neg hno, card_empty] at ha4; omega
                have h2 : ∃ t : ↑T, f t = col6 b := by by_contra hno; dsimp only [blkSet] at hb4'; rw [dif_neg hno, card_empty] at hb4'; omega
                obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
                rw [hblkSet_eq a t1 ht1, hblkSet_eq b t2 ht2] at heq
                exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
              (fun b hb => by
                obtain ⟨i, hi⟩ := hcol6_surj (f ⟨b, (mem_filter.mp hb).1⟩) (hf_ne_empty ⟨b, (mem_filter.mp hb).1⟩)
                exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm]; exact (mem_filter.mp hb).2⟩, hblkSet_eq i ⟨b, (mem_filter.mp hb).1⟩ hi.symm⟩)
          have hS3_4 : ((univ.filter fun i : Fin 6 => (blkSet i).card = 4).filter fun i =>
              ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3).card = k4_sr + k4_sq := by
            have hdj : Disjoint (R.filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4)
                ((univ \ R).filter fun i => (∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ S3) ∧ (blkSet i).card = 4) :=
              disjoint_filter_filter disjoint_sdiff_self_right
            rw [← card_union_of_disjoint hdj]; congr 1; ext i
            simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
            by_cases h : i ∈ R <;> simp [h, and_comm]
          rw [hF4_2, hS3_4]; omega
        omega
      have hr6_le1 : r_6 ≤ 1 := by dsimp only [r_6]; split_ifs <;> decide
      have hr_eq : r + q = 6 := Nat.add_sub_of_le hr_le6
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
        have hq_le5 : q ≤ 5 := Nat.sub_le_sub_left hr_pos 6
        match q, hq_le5 with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
        | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
      · -- q = 0 (r = 6): Wa + 2*dR + q4 + sIn <= 4 + xIn!
        have hpt : ∀ v ∈ Vout, Wa v + 2 * dR v + q4 v + sIn v ≤ 4 + xIn v := fun v hv =>
          pt_c3_eq6_q0 (Wa v) (dR v) (dRc v) (q4 v) (sIn v) (xIn v)
            (by rw [hd_split v hv]; exact hall_d1 v hv)
            (by rw [hd_split v hv]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
            (hsIn_le1 v) (hxIn_le1 v) (hxIn_prop v hv) (by
              have hle : Wa v ≤ need6 v := by rw [← hSch_card v]; exact card_le_card fun i hi => (mem_filter.mp hi).2
              dsimp only [need6, need0, sIn, xIn] at hle ⊢
              rw [if_pos hv, if_pos (hall_d1 v hv)] at hle; rw [hd_split v hv]
              rw [if_neg (by omega : ¬ (0 = 1))]; exact hle)
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hVout_card] at hs
        have hRc_emp : univ \ R = ∅ := card_eq_zero.mp (hRc_card.trans hq0)
        have hk4_qo0 : k4_qo = 0 := by dsimp only [k4_qo]; rw [hRc_emp, filter_empty, card_empty]
        have hk4_sq0 : k4_sq = 0 := by dsimp only [k4_sq]; rw [hRc_emp, filter_empty, card_empty]
        have hb_s3_c0 : b_s3_c = 0 := by dsimp only [b_s3_c]; rw [hRc_emp, filter_empty, card_empty]
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hdR_lo, hsum_q4_lb, hsum_sIn, hsum_xIn, hpart, hro3, hks32, hbs3_le, hb_s3_tot, hb_s3_c0, hk4ro_le, hk4sr_le, hk4_le2, hk4_tot, hk4_qo0, hk4_sq0, hr6_le1, hr_eq, hq0, hs]
      · -- q = 1 (r = 5): Wa + sR + 2*dR + dRc + sIn <= 4!
        have hpt : ∀ v ∈ Vout, Wa v + sR v + 2 * dR v + dRc v + sIn v ≤ 4 := fun v hv =>
          pt_c3_eq6_q1 (Wa v) (sR v) (dR v) (dRc v) (q4 v) (sIn v) (xIn v)
            (hsR_le1 v) (by rw [hd_split v hv]; exact hall_d1 v hv)
            (by rw [hd_split v hv]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
            (hsIn_le1 v) (hxIn_le1 v) (hxIn_prop v hv) (hq1 ▸ hWa_prop v hv)
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hdRc_lo, hsum_sIn, hpart, hro3, hks32, hbs3_le, hb_s3_tot, hk4ro_le, hk4qo_le_rem, hk4sr_le, hk4_le2, hk4_tot, hk4sq_le, hr6_le1, hr_eq, hq1, hs]
      · -- q = 2 (r = 4): Wa + sR + 2*dR + dRc <= 3!
        have hpt : ∀ v ∈ Vout, Wa v + sR v + 2 * dR v + dRc v ≤ 3 := fun v hv =>
          pt_c3_eq6_q2 (Wa v) (sR v) (dR v) (dRc v) (q4 v) (sIn v) (xIn v)
            (hsR_le1 v) (by rw [hd_split v hv]; exact hall_d1 v hv)
            (by rw [hd_split v hv]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
            (hsIn_le1 v) (hxIn_le1 v) (hxIn_prop v hv) (hq2 ▸ hWa_prop v hv)
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hdRc_lo, hpart, hro3, hks32, hbs3_le, hb_s3_tot, hk4ro_le, hk4qo_le_rem, hk4sr_le, hk4_le2, hk4_tot, hk4sq_le, hr6_le1, hr_eq, hq2, hs]
      · -- q = 3 (r = 3): Wa + sR + dR + dRc <= 2!
        have hpt : ∀ v ∈ Vout, Wa v + sR v + dR v + dRc v ≤ 2 := fun v hv =>
          pt_c3_eq6_q3 (Wa v) (sR v) (dR v) (dRc v) (q4 v) (sIn v) (xIn v)
            (hsR_le1 v) (by rw [hd_split v hv]; exact hall_d1 v hv)
            (by rw [hd_split v hv]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
            (hsIn_le1 v) (hxIn_le1 v) (hxIn_prop v hv) (hq3 ▸ hWa_prop v hv)
        have hs := sum_le_sum hpt
        simp only [sum_add_distrib, sum_const, smul_eq_mul, hVout_card] at hs
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hdR_lo, hdRc_lo, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hk4_tot, hk4sq_le, hr6_le1, hr_eq, hq3, hs]
      · -- q = 4 (r = 2): if r_out = 2 then Wa + sR <= 1 (sum Wa <= 2, b_sum <= 12);
        -- else r_out <= 1: if P1 empty then Wa = 0, else s in P1 => Wa + dR + dRc + sIn <= 1!
        by_cases hro2 : r_out = 2
        · have hpt : ∀ v ∈ Vout, Wa v + sR v ≤ 1 := fun v hv => by
            have hW := hWa_prop v hv; rw [hq4] at hW; have := hsR_le1 v
            have hd1 := hall_d1 v hv; rw [← hd_split v hv] at hd1
            rcases hW with h0 | h
            · omega
            · by_cases h1 : xIn v = 1
              · have := hxIn_prop v hv h1; rw [if_pos h1] at h; omega
              · rw [if_neg h1] at h; omega
          have hs := sum_le_sum hpt
          rw [sum_add_distrib, sum_const, smul_eq_mul, hVout_card, mul_one] at hs
          linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hsum_sR, hpart, hro2, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq4, hs]
        · by_cases hP1_ne : ∃ u ∈ Vout, dT u = 0
          · obtain ⟨u0, hu0, hu0_0⟩ := hP1_ne
            have hs_d0 : dT s = 0 := by
              have hle := hs_max u0 (hP_eq.symm ▸ hu0)
              have hu0_n : need0 u0 = 4 := by
                have hq0 : q4 u0 = 0 := by have : q4 u0 ≤ dT u0 := card_le_card (filter_subset_filter _ (filter_subset _ _)); omega
                dsimp only [need0]; rw [if_pos (by omega), hu0_0, hq0]
              rw [hu0_n] at hle; dsimp only [need0] at hle; rw [if_pos hsd1] at hle; omega
            have hpt : ∀ v ∈ Vout, Wa v + dR v + dRc v + sIn v ≤ 1 := fun v hv => by
              have hW := hWa_prop v hv; rw [hq4] at hW; have := hsR_le1 v
              have hd1 := hall_d1 v hv; rw [← hd_split v hv] at hd1
              have hs_d : sIn v = 1 → dR v + dRc v = 0 := fun h => by
                dsimp only [sIn] at h; by_cases e : v = s
                · rw [e, hd_split s hsVout]; exact hs_d0
                · rw [if_neg e] at h; omega
              rcases hW with h0 | h
              · by_cases hs1 : sIn v = 1
                · have := hs_d hs1; omega
                · have := hsIn_le1 v; omega
              · by_cases h1 : xIn v = 1
                · have := hxIn_prop v hv h1; rw [if_pos h1] at h; omega
                · rw [if_neg h1] at h
                  by_cases hs1 : sIn v = 1
                  · have := hs_d hs1; omega
                  · have := hsIn_le1 v; omega
            have hs := sum_le_sum hpt
            simp only [sum_add_distrib, sum_const, smul_eq_mul, hVout_card, mul_one] at hs
            have hro_le1 : r_out ≤ 1 := by
              have hle2 : r_out ≤ 2 := by linarith [hpart, hr_eq, hq4]
              omega
            linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hdR_lo, hdRc_lo, hsum_sIn, hpart, hro_le1, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hk4_tot, hk4sq_le, hr6_le1, hr_eq, hq4, hs]
          · push Not at hP1_ne
            have hWa0 : ∑ v ∈ Vout, Wa v = 0 := sum_eq_zero fun v hv => by
              have hW := hWa_prop v hv; rw [hq4] at hW; have := hsR_le1 v
              have hd1 : dT v = 1 := by have := hall_d1 v hv; have := hP1_ne v hv; omega
              rw [← hd_split v hv] at hd1
              rcases hW with h0 | h
              · exact h0
              · by_cases h1 : xIn v = 1
                · rw [if_pos h1] at h; omega
                · rw [if_neg h1] at h; omega
            linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq4, hWa0]
      · -- q = 5 (r = 1): Wa = 0 on ALL Vout!
        have hWa0 : ∑ v ∈ Vout, Wa v = 0 := sum_eq_zero fun v hv => by
          have hW := hWa_prop v hv; rw [hq5] at hW; have := hsR_le1 v
          have hd1 := hall_d1 v hv; rw [← hd_split v hv] at hd1
          rcases hW with h0 | h
          · exact h0
          · by_cases h1 : xIn v = 1
            · rw [if_pos h1] at h; omega
            · rw [if_neg h1] at h; omega
        linarith [hsum_load_R, hsum_load_eq, hsum_Sc, hpart, hro3, hks32, hbs3_le, hk4ro_le, hk4sr_le, hk4_le2, hr6_le1, hr_eq, hq5, hWa0]
    -- ZERO PEELING! (Sch v_x).card = 1, and its color c_last6 cannot be the unique 4-block color cx ∈ forbid6 v_x!
    have hclast_ex : ∃ c_last6 ∈ Sch v_x, (Sc6 c_last6).card ≤ 5 := by
      have hcard1 : (Sch v_x).card = 1 := by
        rw [hSch_card v_x]; dsimp only [need6, need0]
        rw [if_pos hvxVout, if_pos (by omega : dT v_x ≤ 1), if_neg hvx_nes]; omega
      obtain ⟨ca, hca⟩ := card_pos.mp (by omega : 0 < (Sch v_x).card)
      refine ⟨ca, hca, ?_⟩
      by_contra hgt5
      have h4a : (blkSet ca).card = 4 := by
        have h6 : (Sc6 ca).card = 6 := by have := hSc6_le6 ca; omega
        have hlt : ca.val < 5 := by by_contra h; have hi5 : ca = 5 := Fin.ext (by omega); rw [hi5, hSc6_card_last] at h6; omega
        have hi_eq : ca = (⟨ca.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
        have hc := hSc6_card_lt ⟨ca.val, hlt⟩; rw [← hi_eq] at hc; omega
      obtain ⟨Bx, hBx_mem⟩ := card_pos.mp (by dsimp only [q4] at hvx_q4; omega : 0 < ((T.filter fun b => b.card = 4).filter fun b => v_x ∈ b).card)
      have hBxT := (mem_filter.mp (mem_filter.mp hBx_mem).1).1
      have hBx4 := (mem_filter.mp (mem_filter.mp hBx_mem).1).2
      have hvxBx := (mem_filter.mp hBx_mem).2
      obtain ⟨cx, hcx⟩ := hcol6_surj (f ⟨Bx, hBxT⟩) (hf_ne_empty ⟨Bx, hBxT⟩)
      have hcx_blk : blkSet cx = Bx := hblkSet_eq cx ⟨Bx, hBxT⟩ hcx.symm
      have hcx_forb : cx ∈ forbid6 v_x := mem_filter.mpr ⟨mem_univ _, by
        by_cases hlt : cx.val < 5
        · set j : Fin 5 := ⟨cx.val, hlt⟩; have heq : cx = j.castSucc := Fin.ext rfl
          rw [heq]; exact (hmem_Sc6_lt v_x hvxVout j).mpr (Or.inr (heq ▸ hcx_blk ▸ hvxBx))
        · have hi5 : cx = 5 := Fin.ext (by omega); rw [hi5, hSc6_last, ← hblkSet_5, ← hi5, hcx_blk]; exact hvxBx⟩
      have hca_ne : ca ≠ cx := fun h => disjoint_left.mp (hSch_disj v_x) hca (h ▸ hcx_forb)
      have h2_le1 : ({ca, cx} : Finset (Fin 6)).card ≤ 1 := by
        rw [← hn4_1]
        refine card_le_card_of_injOn blkSet
          (fun i hi => by
            simp only [mem_coe, mem_insert, mem_singleton] at hi
            have h4i : (blkSet i).card = 4 := by rcases hi with rfl | rfl; exact h4a; rw [hcx_blk]; exact hBx4
            have hex : ∃ t : ↑T, f t = col6 i := by by_contra hno; dsimp only [blkSet] at h4i; rw [dif_neg hno, card_empty] at h4i; omega
            obtain ⟨t, ht⟩ := hex; exact mem_coe.mpr (mem_filter.mpr ⟨hblkSet_eq i t ht ▸ t.2, h4i⟩))
          (fun i₁ h1 i₂ h2 heq => by
            have h4_1 : (blkSet i₁).card = 4 := by
              simp only [mem_coe, mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl; exact h4a; rw [hcx_blk]; exact hBx4
            have h4_2 : (blkSet i₂).card = 4 := by
              simp only [mem_coe, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl; exact h4a; rw [hcx_blk]; exact hBx4
            have hx1 : ∃ t : ↑T, f t = col6 i₁ := by by_contra hno; dsimp only [blkSet] at h4_1; rw [dif_neg hno, card_empty] at h4_1; omega
            have hx2 : ∃ t : ↑T, f t = col6 i₂ := by by_contra hno; dsimp only [blkSet] at h4_2; rw [dif_neg hno, card_empty] at h4_2; omega
            obtain ⟨t1, ht1⟩ := hx1; obtain ⟨t2, ht2⟩ := hx2
            rw [hblkSet_eq i₁ t1 ht1, hblkSet_eq i₂ t2 ht2] at heq
            exact hcol6_inj (ht1.symm.trans ((Subtype.ext heq) ▸ ht2)))
      rw [card_pair hca_ne] at h2_le1; omega
    obtain ⟨c_last6, hclast_S, hclast_b5⟩ := hclast_ex
    -- Order Fin 6 with c_last6 at position 5 (Equiv.swap c_last6 5)!
    let ord6 : Fin 6 ≃ Fin 6 := Equiv.swap c_last6 5
    have hord6_5 : ord6 5 = c_last6 := Equiv.swap_apply_right c_last6 5
    let ord7 (t : Fin 7) : Fin 7 := if h : t.val < 6 then col6 (ord6 ⟨t.val, h⟩) else c_empty.castSucc
    have hord7_inj : Function.Injective ord7 := fun t₁ t₂ h => by
      dsimp only [ord7] at h; split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val (ord6.injective (hcol6_inj h)))
      · exact absurd h (hcol6_ne _)
      · exact absurd h.symm (hcol6_ne _)
      · exact Fin.ext (by omega)
    let A7 (t : Fin 7) : Block13 :=
      if h : t.val < 6 then Vout.filter fun v => ord6 ⟨t.val, h⟩ ∈ Sch v else Vout.erase v_x
    let need7 (v : Fin 13) : ℕ := if v ∈ Vout then (if v = v_x then 0 else 1) + need6 v else 0
    have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
      dsimp only [need7]
      by_cases hv : v ∈ Vout
      · rw [if_pos hv]
        by_cases hx : v = v_x
        · rw [if_pos hx, zero_add]
          have hsub : (Sch v).image (fun i => (ord6.symm i).castSucc) ⊆ univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
            obtain ⟨i, hiS, rfl⟩ := mem_image.mp ht
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp only [A7]; rw [dif_pos (show ((ord6.symm i).castSucc : Fin 7).val < 6 from (ord6.symm i).isLt)]
            have heq : (⟨((ord6.symm i).castSucc : Fin 7).val, (ord6.symm i).isLt⟩ : Fin 6) = ord6.symm i := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv, hiS⟩
          calc need6 v = (Sch v).card := (hSch_card v).symm
            _ = ((Sch v).image fun i => (ord6.symm i).castSucc).card :=
                (card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))).symm
            _ ≤ _ := card_le_card hsub
        · rw [if_neg hx]
          have hsub : insert (6 : Fin 7) ((Sch v).image fun i => (ord6.symm i).castSucc) ⊆
              univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
            rcases mem_insert.mp ht with rfl | h2
            · exact mem_filter.mpr ⟨mem_univ _, by dsimp only [A7]; rw [dif_neg (by decide)]; exact mem_erase.mpr ⟨hx, hv⟩⟩
            · obtain ⟨i, hiS, rfl⟩ := mem_image.mp h2
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              dsimp only [A7]; rw [dif_pos (show ((ord6.symm i).castSucc : Fin 7).val < 6 from (ord6.symm i).isLt)]
              have heq : (⟨((ord6.symm i).castSucc : Fin 7).val, (ord6.symm i).isLt⟩ : Fin 6) = ord6.symm i := Fin.ext rfl
              rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv, hiS⟩
          have hnot6 : (6 : Fin 7) ∉ (Sch v).image fun i => (ord6.symm i).castSucc := fun hm => by
            obtain ⟨i, _, hi⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hi
          calc 1 + need6 v = 1 + (Sch v).card := by rw [hSch_card v]
            _ = (insert (6 : Fin 7) ((Sch v).image fun i => (ord6.symm i).castSucc)).card := by
                rw [card_insert_of_notMem hnot6,
                  card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))]; omega
            _ ≤ _ := card_le_card hsub
      · rw [if_neg hv]; exact Nat.zero_le _
    -- Staircase for all t : Fin 7 (ZERO peeling needed!)
    have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧
        A7 t = univ.image g ∧
        ∀ j : Fin r, j.val + 1 +
            min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
                (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.val < t'.val ∧ g j ∈ A7 t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
      intro t
      by_cases ht6 : t.val < 6
      · set t' : Fin 6 := ⟨t.val, ht6⟩; set i : Fin 6 := ord6 t'
        have hA_eq : A7 t = Vout.filter fun v => i ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht6]
        have hord_eq : ord7 t = col6 i := by dsimp only [ord7]; rw [dif_pos ht6]
        have hA_card : (A7 t).card = (univ.filter fun v => i ∈ Sch v).card := by
          rw [hA_eq]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
          exact ⟨And.right, fun hS => ⟨by
            by_contra hn; have hc := hSch_card v; dsimp only [need6] at hc; rw [if_neg hn] at hc
            rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS, hS⟩⟩
        have ha_le : (A7 t).card ≤ 7 - (Sc6 i).card := by
          rw [hA_card]; have := hload_le7 i; dsimp only [load] at this; omega
        let fut (v : Fin 13) : ℕ := (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card
        let avail_cnt (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
        let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1 - fut v)
        have hav_base : ∀ v ∈ A7 t, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + (Sc6 i).card := fun v hv => by
          have hvout := (mem_filter.mp (hA_eq ▸ hv)).1; have hiS := (mem_filter.mp (hA_eq ▸ hv)).2
          have hvne := (mem_erase.mp (mem_sdiff.mp hvout).1).1
          dsimp only [avail_cnt]; rw [hord_eq]
          by_cases hlt : i.val < 5
          · set j5 : Fin 5 := ⟨i.val, hlt⟩; have hi_eq : i = j5.castSucc := Fin.ext rfl
            rw [hi_eq, hSfull7_lt]
            have hv0_not : H.v0 ∉ Sc6 j5.castSucc := fun h => by
              rw [hSc6_lt] at h; rcases mem_union.mp h with h1 | h2
              · exact (mem_erase.mp h1).1 rfl
              · by_cases hex : ∃ t : ↑T, f t = col6 j5.castSucc
                · obtain ⟨tb, htb⟩ := hex; rw [hblkSet_eq j5.castSucc tb htb] at h2
                  exact (mem_filter.mp (hT_sub tb.2)).2 h2
                · dsimp only [blkSet] at h2; rw [dif_neg hex] at h2; exact notMem_empty _ h2
            have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc6 j5.castSucc)) v hvne
              (fun h => by rcases mem_insert.mp h with rfl | h2; exact hvne rfl; exact hSch_notSc v i hiS (hi_eq.symm ▸ h2))
            rw [erase_insert hv0_not] at hlb; omega
          · have hi5 : i = 5 := Fin.ext (by omega)
            rw [hi5, hcol6_last, hSfull7_last]
            exact avail_lb_no_v0 hlin (Sc6 5) v (hi5 ▸ hSch_notSc v i hiS)
        have hfut_le : ∀ v ∈ A7 t, fut v + 1 ≤ need7 v := fun v hv => by
          have hvout := (mem_filter.mp (hA_eq ▸ hv)).1; have hiS := (mem_filter.mp (hA_eq ▸ hv)).2
          have hnt : t ∉ univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := fun h => by
            have := (mem_filter.mp h).2.1; omega
          by_cases hx : v = v_x
          · have hsub : insert t (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'') ⊆
                (Sch v).image fun c => (ord6.symm c).castSucc := fun u hu => by
              rcases mem_insert.mp hu with rfl | hu2
              · refine mem_image.mpr ⟨i, hiS, Fin.ext ?_⟩; simp only [Fin.val_castSucc]; dsimp only [i]; rw [Equiv.symm_apply_apply]
              · have huA := (mem_filter.mp hu2).2.2
                by_cases hu6 : u.val < 6
                · dsimp only [A7] at huA; rw [dif_pos hu6] at huA
                  refine mem_image.mpr ⟨ord6 ⟨u.val, hu6⟩, (mem_filter.mp huA).2, Fin.ext ?_⟩
                  simp only [Fin.val_castSucc, Equiv.symm_apply_apply]
                · dsimp only [A7] at huA; rw [dif_neg hu6] at huA; exact absurd hx (mem_erase.mp huA).1
            have hle := card_le_card hsub
            rw [card_insert_of_notMem hnt, card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h)), hSch_card v] at hle
            dsimp only [need7, fut]; rw [if_pos hvout, if_pos hx, zero_add]; exact hle
          · have hsub : insert t (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'') ⊆
                insert (6 : Fin 7) ((Sch v).image fun c => (ord6.symm c).castSucc) := fun u hu => by
              rcases mem_insert.mp hu with rfl | hu2
              · refine mem_insert_of_mem (mem_image.mpr ⟨i, hiS, Fin.ext ?_⟩); simp only [Fin.val_castSucc]; dsimp only [i]; rw [Equiv.symm_apply_apply]
              · have huA := (mem_filter.mp hu2).2.2
                by_cases hu6 : u.val < 6
                · dsimp only [A7] at huA; rw [dif_pos hu6] at huA
                  refine mem_insert_of_mem (mem_image.mpr ⟨ord6 ⟨u.val, hu6⟩, (mem_filter.mp huA).2, Fin.ext ?_⟩)
                  simp only [Fin.val_castSucc, Equiv.symm_apply_apply]
                · exact (show u = 6 from Fin.ext (by omega)) ▸ mem_insert_self _ _
            have hnot6 : (6 : Fin 7) ∉ (Sch v).image fun c => (ord6.symm c).castSucc := fun hm => by
              obtain ⟨c, _, hc⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hc
            have hle := card_le_card hsub
            rw [card_insert_of_notMem hnt, card_insert_of_notMem hnot6,
              card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h)), hSch_card v] at hle
            dsimp only [need7, fut]; rw [if_pos hvout, if_neg hx]; omega
        have hsc_ge_nonx : ∀ v ∈ A7 t, v ≠ v_x → 7 - (Sc6 i).card ≤ sc v := fun v hv hvne_x => by
          have hvout := (mem_filter.mp (hA_eq ▸ hv)).1
          have hd1 := hall_d1 v hvout; have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hfut1 : 1 ≤ fut v := card_pos.mpr ⟨(6 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega,
            by dsimp only [A7]; rw [dif_neg (by decide)]; exact mem_erase.mpr ⟨hvne_x, hvout⟩⟩⟩
          have hfl := hfut_le v hv; have hav := hav_base v hv
          dsimp only [sc, need7, need6, need0] at hfl ⊢; rw [if_pos hvout, if_neg hvne_x, if_pos hvout, if_pos hd1] at hfl ⊢
          split_ifs at hfl ⊢ <;> omega
        have hsc_stair : ∀ b : ℕ, ((A7 t).filter fun v => sc v ≤ b).card ≤ b := fun b => by
          by_cases ht5 : t.val < 5
          · -- t < 5: even v_x has future ≥ 1 (at step 5, where ord6 5 = c_last6 ∈ Sch v_x)!
            have hsc_all : ∀ v ∈ A7 t, 7 - (Sc6 i).card ≤ sc v := fun v hv => by
              by_cases hx : v = v_x
              · subst hx
                have hfut1 : 1 ≤ fut v := card_pos.mpr ⟨(5 : Fin 7), mem_filter.mpr ⟨mem_univ _, ht5, by
                  dsimp only [A7]; rw [dif_pos (by decide : (5 : Fin 7).val < 6)]
                  exact mem_filter.mpr ⟨hvxVout, by change ord6 5 ∈ Sch v; rw [hord6_5]; exact hclast_S⟩⟩⟩
                have hd2 := hd2_formula v (mem_sdiff.mp hvxVout).1
                have hfl := hfut_le v hv; have hav := hav_base v hv
                dsimp only [sc, need7, need6, need0] at hfl ⊢
                rw [if_pos hvxVout, if_pos rfl, if_pos hvxVout, if_pos (by omega : dT v ≤ 1), if_neg hvx_nes] at hfl ⊢
                omega
              · exact hsc_ge_nonx v hv hx
            by_cases hb : b < 7 - (Sc6 i).card
            · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc_all v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          · -- t = 5: i = c_last6 has (Sc6 i).card ≤ 5! Every v ≠ v_x has sc ≥ 7 - b, and v_x has sc ≥ 6 - b ≥ 1!
            have hi_clast : i = c_last6 := by
              have ht'5 : t' = 5 := Fin.ext (show t.val = 5 by omega)
              dsimp only [i]; rw [ht'5, hord6_5]
            have hb5 : (Sc6 i).card ≤ 5 := hi_clast ▸ hclast_b5
            have hsc_x : ∀ hvxA : v_x ∈ A7 t, 6 - (Sc6 i).card ≤ sc v_x := fun hvxA => by
              have hd2 := hd2_formula v_x (mem_sdiff.mp hvxVout).1
              have hfl := hfut_le v_x hvxA; have hav := hav_base v_x hvxA
              dsimp only [sc, need7, need6, need0] at hfl ⊢
              rw [if_pos hvxVout, if_pos rfl, if_pos hvxVout, if_pos (by omega : dT v_x ≤ 1), if_neg hvx_nes] at hfl ⊢; omega
            by_cases hb1 : b < 6 - (Sc6 i).card
            · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by
                by_cases hx : v = v_x
                · subst hx; have := hsc_x hv; omega
                · have := hsc_ge_nonx v hv hx; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb2 : b = 6 - (Sc6 i).card
              · have hsub : (A7 t).filter (fun v => sc v ≤ b) ⊆ {v_x} := fun v hv => by
                  rw [mem_singleton]; by_contra hx
                  have := hsc_ge_nonx v (mem_filter.mp hv).1 hx; have := (mem_filter.mp hv).2; omega
                have hle := card_le_card hsub; rw [card_singleton] at hle; omega
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (A7 t) sc hsc_stair
        refine ⟨r, g, hginj, hA_im, fun j => ?_⟩
        have h1 := hsc_ge j
        calc j.val + 1 + min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ g j ∉ Sfull7 (ord7 t'')).card)
                (need7 (g j) - 1 - fut (g j))
            ≤ j.val + 1 + (need7 (g j) - 1 - fut (g j)) := Nat.add_le_add_left (min_le_right _ _) _
          _ ≤ avail_cnt (g j) := by dsimp only [sc] at h1; omega
      · -- t = 6 (c_empty LAST): A7 6 = Vout.erase v_x (size 5) -> [4,4,4,4,5]!
        have hA_eq : A7 t = Vout.erase v_x := by dsimp only [A7]; rw [dif_neg ht6]
        have hord_eq : ord7 t = c_empty.castSucc := by dsimp only [ord7]; rw [dif_neg ht6]
        let avail_cnt (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
        let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1)
        have hfut0 : ∀ v : Fin 13, (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card = 0 := fun v =>
          card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t'' _ h => by have := t''.isLt; omega)
        have hA5 : (Vout.erase v_x).card = 5 := by rw [card_erase_of_mem hvxVout, hVout_card]
        have hs_inA : s ∈ Vout.erase v_x := mem_erase.mpr ⟨hvx_nes.symm, hsVout⟩
        have hsc_base : ∀ v ∈ Vout.erase v_x, 4 + (if v = s then 1 else 0) ≤ sc v := fun v hvA => by
          have hvne_x := (mem_erase.mp hvA).1; have hvout := (mem_erase.mp hvA).2
          have hd1 := hall_d1 v hvout; have hvne := (mem_erase.mp (mem_sdiff.mp hvout).1).1
          have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hlb : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + 2 := by
            dsimp only [avail_cnt]; rw [hord_eq, hSfull7_empty]
            have h := H.avail_lb_v0 hlin (H.starTri c_empty) v hvne (fun hm =>
              hcol_Vout_notS3 v hvout (H.hcol_unique v hvne c_empty hm ▸ hc_empty_S3))
            rw [card_erase_of_mem (H.hstar_v0 c_empty), H.hstar_card] at h; omega
          dsimp only [sc, need7, need6, need0]; rw [if_pos hvout, if_neg hvne_x, if_pos hvout, if_pos hd1]
          split_ifs <;> omega
        have hsc_stair : ∀ b : ℕ, ((Vout.erase v_x).filter fun v => sc v ≤ b).card ≤ b := fun b => by
          by_cases hb4 : b < 4
          · have : (Vout.erase v_x).filter (fun v => sc v ≤ b) = ∅ :=
              filter_eq_empty_iff.mpr fun v hv => by have := hsc_base v hv; omega
            rw [this, card_empty]; exact Nat.zero_le _
          · by_cases hb4e : b = 4
            · have hsub : (Vout.erase v_x).filter (fun v => sc v ≤ b) ⊆ (Vout.erase v_x).erase s := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := hsc_base v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                  (mem_filter.mp hv).1⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hs_inA, hA5] at hle; omega
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (Vout.erase v_x) sc hsc_stair
        refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
        have h1 := hsc_ge j; rw [hfut0 (g j), Nat.sub_zero]
        calc j.val + 1 + min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ g j ∉ Sfull7 (ord7 t'')).card)
                (need7 (g j) - 1)
            ≤ j.val + 1 + (need7 (g j) - 1) := Nat.add_le_add_left (min_le_right _ _) _
          _ ≤ avail_cnt (g j) := by dsimp only [sc] at h1; omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
      build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
    refine close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match
      (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) hN0_pdisj s ?_ ?_
    · intro v hd3
      have hvP := hv_inP_of_d3 v hd3; have hvout := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      dsimp only [need7, need6, need0] at hcov_v; rw [if_pos hvout, if_pos hvout, if_pos hd1] at hcov_v
      by_cases hx : v = v_x
      · subst hx; rw [if_pos rfl, if_neg hvx_nes] at hcov_v; omega
      · rw [if_neg hx] at hcov_v; split_ifs at hcov_v <;> omega
    · intro v hge10 hnes
      have h12 := deg_le_12_any L hsize hlin hcov v
      have hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 := by omega
      have hvP := hv_inP_of_d3 v hd3; have hvout := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hvout).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      have hne_x : v ≠ v_x := fun h => by
        subst h
        have hvne : v ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hvxVout).1).1
        have h3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 + dT v := by
          have heq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) =
              insert (H.starTri (H.colOf v)) (T.filter fun b => v ∈ b) := by
            ext b; simp only [mem_filter, mem_insert, hT_def]
            constructor
            · rintro ⟨hb3, hvb⟩
              by_cases hv0 : H.v0 ∈ b
              · left; obtain ⟨c, rfl⟩ := H.hstar_all b (mem_filter.mpr hb3) hv0
                exact congrArg H.starTri (H.hcol_unique v hvne c hvb).symm
              · exact Or.inr ⟨⟨hb3, hv0⟩, hvb⟩
            · rintro (rfl | ⟨⟨hb3, _⟩, hvb⟩)
              · exact ⟨mem_filter.mp (H.hstar_mem _), H.hcol_mem v hvne⟩
              · exact ⟨hb3, hvb⟩
          have hnot : H.starTri (H.colOf v) ∉ T.filter fun b => v ∈ b := fun hm =>
            (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 _)
          rw [heq, card_insert_of_notMem hnot]; dsimp only [dT]; omega
        omega
      dsimp only [need7, need6, need0] at hcov_v
      rw [if_pos hvout, if_neg hne_x, if_pos hvout, if_pos hd1, if_neg hnes] at hcov_v; omega

end E19D6N4C3One

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hge11 hle12 _hLlo _hLhi _hW12 hex4 v0 hv0 hC3
  exfalso
  open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4C3One in
  have hrun : False := by
    obtain ⟨H, hv0_eq⟩ := build_D6Star L hlin v0 hv0
    subst hv0_eq
    obtain ⟨b₁, hb₁L, hb₁4, hother3⟩ := hex4
    have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
      by_cases h1 : b = b₁
      · subst h1; omega
      · have := hother3 b hb h1; omega
    let T : Finset Block13 := L3.filter fun b => H.v0 ∉ b
    have hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := rfl
    have hStar_T_card : (L3.filter fun b => H.v0 ∈ b).card + T.card = L3.card := by
      have hdj : Disjoint (L3.filter fun b => H.v0 ∈ b) T :=
        disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : (L3.filter fun b => H.v0 ∈ b) ∪ T = L3 := by
        ext b; simp only [mem_union, mem_filter, T]; exact ⟨fun h => h.elim And.left And.left, fun hb => by by_cases h : H.v0 ∈ b; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩⟩
      rw [← card_union_of_disjoint hdj, hun]
    have hT_ge5 : 5 ≤ T.card := by omega
    have hT_le6 : T.card ≤ 6 := by omega
    have hb₁_L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hb₁_nv0 : H.v0 ∉ b₁ := fun h => by
      obtain ⟨c, hc⟩ := H.hstar_all b₁ hb₁_L3 h
      have := H.hstar_card c; rw [hc] at this; omega
    have hT4_eq : T.filter (fun b => b.card = 4) = {b₁} := by
      ext b; simp only [mem_filter, mem_singleton, T, L3]
      constructor
      · rintro ⟨⟨⟨hbL, _⟩, _⟩, hb4'⟩
        by_contra hne; have := hother3 b hbL hne; omega
      · rintro rfl; exact ⟨⟨⟨hb₁L, by omega⟩, hb₁_nv0⟩, hb₁4⟩
    have hn4_1 : (T.filter fun b => b.card = 4).card = 1 := by rw [hT4_eq, card_singleton]
    obtain ⟨S3_blk, hS3_sub, hS3_3, hP4_4⟩ := hC3
    let S3 : Finset (Fin 6) := univ.filter fun c => H.starTri c ∈ S3_blk
    have hS3_card : S3.card = 3 := by
      rw [← hS3_3]
      exact card_bij (fun c _ => H.starTri c)
        (fun c hc => (mem_filter.mp hc).2)
        (fun _ _ _ _ h => H.hstar_inj h)
        (fun s hs => by
          have hs' := mem_filter.mp (hS3_sub hs)
          obtain ⟨c, hc⟩ := H.hstar_all s hs'.1 hs'.2
          exact ⟨c, mem_filter.mpr ⟨mem_univ c, hc ▸ hs⟩, hc⟩)
    have hC3' : 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card := by
      have hsub : L3.filter (fun t => H.v0 ∉ t ∧ ∀ s ∈ S3_blk, (s ∩ t).Nonempty) ⊆
          T.filter fun t => S3 ⊆ H.hit t := fun t ht => by
        obtain ⟨htL3, hnv0, hall⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨htL3, hnv0⟩, fun c hc => ?_⟩
        have hne := hall (H.starTri c) (mem_filter.mp hc).2
        rw [inter_comm] at hne
        exact (H.hit_mem_iff t hnv0 c).mpr hne
      convert hP4_4.trans (card_le_card hsub)
    exact close_k7_C3_le6_n4_1 H hsize hlin hcov hb4 hMcore T hT_def hT_ge5 hT_le6 hn4_1 S3 hS3_card hC3'
  exact hrun
