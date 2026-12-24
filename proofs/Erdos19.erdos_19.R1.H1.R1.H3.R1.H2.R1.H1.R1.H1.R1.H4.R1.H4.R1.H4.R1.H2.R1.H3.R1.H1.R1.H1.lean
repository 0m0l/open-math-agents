import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1` (`n = 13`, `n_4 = 2`, `Δ = 6`, `9 ≤ |L_3| ≤ 12`, `¬(|L_3| = 12 ∧ C2)`, `¬C3`)

Uses the shared `D6Star` engine, Hall-6 matching `exists_k6_l1`, and the `k = 6, m = 6`
precover closer `close_k6_m6_n4_2` to derive `False` from `hMcore`.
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

/-- Hall-6 matching for `|T| ≤ 6`, `n_4 ≤ 2`, `¬C2`, `¬C3`. -/
lemma exists_k6_l1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_le6 : T.card ≤ 6)
    (hn4 : (T.filter fun b => b.card = 4).card ≤ 2)
    (hnoC2 : T.card = 6 → ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => S3 ⊆ H.hit t).card ≤ 3) :
    ∃ f : ↑T → Fin 6, Function.Injective f ∧ ∀ t : ↑T, f t ∈ H.avail t.1 := by
  have hhall : ∀ A : Finset ↑T, A.card ≤ (A.biUnion fun t => H.avail t.1).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := subset_biUnion_of_mem (fun t : ↑T => H.avail t.1) ht0A
      have hav := H.avail_card_eq hlin t0.1 (hT_sub t0.2)
      have ht04 := hb4 t0.1 (mem_filter.mp (mem_filter.mp (hT_sub t0.2)).1).1
      have := card_le_card hsub; omega
    have hA_leT : A.card ≤ T.card := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
    rcases hU_cases with hU2 | hU3 | hU4 | hU5
    · -- |U| = 2, |A| >= 3 => every t in A has |avail t| <= 2 => t.card = 4 => >=3 four-blocks!
      have hsub4 : A.image Subtype.val ⊆ T.filter fun b => b.card = 4 := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav := H.avail_card_eq hlin t'.1 (hT_sub t'.2)
        have hleU := card_le_card (subset_biUnion_of_mem (fun x : ↑T => H.avail x.1) ht'A)
        have h4 := hb4 t'.1 (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).1
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).2
        change (H.avail t'.1).card ≤ U.card at hleU; omega
      have hc := (card_le_card hsub4).trans hn4
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 3, |A| >= 4 => S3 = univ \ U has card 3 and S3 ⊆ hit t for all t in A => C3!
      let S3 : Finset (Fin 6) := Finset.univ \ U
      have hS3 : S3.card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU3]
      have hsub : A.image Subtype.val ⊆ T.filter fun t => S3 ⊆ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, fun c hc => ?_⟩
        have hcnotU := (mem_sdiff.mp hc).2
        have hcnotav : c ∉ H.avail t'.1 := fun h => hcnotU (mem_biUnion.mpr ⟨t', ht'A, h⟩)
        simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav
        exact hcnotav
      have hc := (card_le_card hsub).trans (hnoC3 S3 hS3)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 4, |A| >= 5 => univ \ U = {c1, c2} => >=5 blocks hit c1 and c2!
      have hcomp2 : (Finset.univ \ U).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]
      obtain ⟨c₁, c₂, hcne, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mem_filter.mpr ⟨hT_sub t'.2,
          hnotU c₁ (hcomp_eq ▸ mem_insert_self c₁ {c₂}),
          hnotU c₂ (hcomp_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 5, |A| = 6 => T.card = 6, A = univ, univ \ U = {c0} => C2!
      have hT6 : T.card = 6 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe]; omega)
      have hcomp1 : (Finset.univ \ U).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT, hc0av⟩ := hnoC2 hT6 c0
      have hc0U : c0 ∈ U := mem_biUnion.mpr ⟨⟨t, htT⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U := (mem_sdiff.mp (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↑T => H.avail t.1)).mp hhall

end E19D6N4Color



/-
# Balanced `k = 6, m = 6` Closer for `n = 13`, `Δ_{L_3} = 6`, `n_4 ∈ {1, 2}`

Proves:
1. `card_P1_le_4`: `|P_1| ≤ 4` for `(n_4 = 2 ∧ |T| ≥ 3) ∨ (n_4 = 1 ∧ |T| ≥ 5)`.
2. `sum_deg_mul_pred_le`: `∑ v ∈ V', d_F(v) * (d_F(v) - 1) ≤ |F| * (|F| - 1)` for any `F ⊆ T`.
3. `sum_q4_mul_deg_le`: `∑ v ∈ V', q_4(v) * d_T(v) ≤ n_4 * (|T| + 3)`.
4. `k6_m6_max_load_le_8`: weighted balanced schedule on `Fin 6` satisfies `a(c) + b(c) ≤ 8` for all `c : Fin 6`.
5. `k6_m6_sum_le_46_of_n4_2`: total load `∑ (a(c) + b(c)) ≤ 46` when `n_4 = 2`.
6. `close_k6_m6_n4_2`: closes `|T| ≤ 6 ∧ ¬C2 ∧ ¬C3` for `n_4 = 2` via reverse peeling + `build_precover_dynamic_future` + `close_of_k6_precover`.
-/

namespace E19D6N4K6

open Finset E19D6N4Engine E19D6N4Color
open scoped Classical

/-- `|P_1| ≤ 4` when `(n_4 = 2 ∧ |T| ≥ 3)` or `(n_4 = 1 ∧ |T| ≥ 5)`. -/
lemma card_P1_le_4 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hcase : ((T.filter fun b => b.card = 4).card = 2 ∧ 3 ≤ T.card) ∨
             ((T.filter fun b => b.card = 4).card = 1 ∧ 5 ≤ T.card)) :
    ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card = 0).card ≤ 4 := by
  let V' := univ.erase H.v0
  let P1 := V'.filter fun v => (T.filter fun b => v ∈ b).card = 0
  let U := V' \ P1
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hU_card : U.card + P1.card = 12 := by
    have := card_sdiff_add_card_eq_card (filter_subset (fun v => (T.filter fun b => v ∈ b).card = 0) V')
    change U.card + P1.card = V'.card at this; omega
  have hT_subU : ∀ b ∈ T, b ⊆ U := by
    intro b hb v hvb
    have hvne : v ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hb)).2 (h ▸ hvb)
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvne, mem_univ v⟩, fun hP => ?_⟩
    have h0 := (mem_filter.mp hP).2
    have hpos : 0 < (T.filter fun t => v ∈ t).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩
    omega
  by_contra hgt4
  have hU_le7 : U.card ≤ 7 := by change ¬ (P1.card ≤ 4) at hgt4; omega
  rcases hcase with ⟨hn4_2, hT3⟩ | ⟨hn4_1, hT5⟩
  · -- n_4 = 2, |T| >= 3: two 4-blocks b1, b2 have |b1 ∪ b2| >= 7 => U = b1 ∪ b2 => 3rd block has card <= 2!
    obtain ⟨b₁, b₂, hb12, hT4_eq⟩ := card_eq_two.mp hn4_2
    have hb₁m : b₁ ∈ T.filter fun b => b.card = 4 := hT4_eq ▸ mem_insert_self b₁ {b₂}
    have hb₂m : b₂ ∈ T.filter fun b => b.card = 4 := hT4_eq ▸ mem_insert_of_mem (mem_singleton_self b₂)
    have hb₁T : b₁ ∈ T := (mem_filter.mp hb₁m).1
    have hb₂T : b₂ ∈ T := (mem_filter.mp hb₂m).1
    have hb₁4 : b₁.card = 4 := (mem_filter.mp hb₁m).2
    have hb₂4 : b₂.card = 4 := (mem_filter.mp hb₂m).2
    have hlin12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ (mem_filter.mp (mem_filter.mp (hT_sub hb₁T)).1).1
      b₂ (mem_filter.mp (mem_filter.mp (hT_sub hb₂T)).1).1 hb12
    have hun_ge7 : 7 ≤ (b₁ ∪ b₂).card := by
      have := card_union_add_card_inter b₁ b₂; omega
    have hun_sub : b₁ ∪ b₂ ⊆ U := union_subset (hT_subU b₁ hb₁T) (hT_subU b₂ hb₂T)
    have hun_eq : b₁ ∪ b₂ = U := eq_of_subset_of_card_le hun_sub (by omega)
    have hrem_pos : 0 < ((T.erase b₁).erase b₂).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb₂T⟩), card_erase_of_mem hb₁T]; omega
    obtain ⟨b₃, hb₃m⟩ := card_pos.mp hrem_pos
    have hb3_ne2 : b₃ ≠ b₂ := (mem_erase.mp hb₃m).1
    have hb3_ne1 : b₃ ≠ b₁ := (mem_erase.mp (mem_erase.mp hb₃m).2).1
    have hb₃T : b₃ ∈ T := mem_of_mem_erase (mem_of_mem_erase hb₃m)
    have hb₃3 : 3 ≤ b₃.card := (mem_filter.mp (mem_filter.mp (hT_sub hb₃T)).1).2
    have hsub3 : b₃ ⊆ (b₃ ∩ b₁) ∪ (b₃ ∩ b₂) := fun x hx => by
      have hxU : x ∈ b₁ ∪ b₂ := hun_eq.symm ▸ hT_subU b₃ hb₃T hx
      rcases mem_union.mp hxU with h1 | h2
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, h2⟩)
    have h1 := hlin b₃ (mem_filter.mp (mem_filter.mp (hT_sub hb₃T)).1).1
      b₁ (mem_filter.mp (mem_filter.mp (hT_sub hb₁T)).1).1 hb3_ne1
    have h2 := hlin b₃ (mem_filter.mp (mem_filter.mp (hT_sub hb₃T)).1).1
      b₂ (mem_filter.mp (mem_filter.mp (hT_sub hb₂T)).1).1 hb3_ne2
    have hc := (card_le_card hsub3).trans (card_union_le _ _); omega
  · -- n_4 = 1, |T| >= 5: |U \ b1| <= 3, each t in T.erase b1 has |t \ b1| >= 2 => <= 3 pairs => |T| <= 4!
    obtain ⟨b₁, hT4_eq⟩ := card_eq_one.mp hn4_1
    have hb₁m : b₁ ∈ T.filter fun b => b.card = 4 := hT4_eq ▸ mem_singleton_self b₁
    have hb₁T : b₁ ∈ T := (mem_filter.mp hb₁m).1
    have hb₁4 : b₁.card = 4 := (mem_filter.mp hb₁m).2
    let W := U \ b₁
    have hW_le3 : W.card ≤ 3 := by
      have := card_sdiff_add_card_eq_card (hT_subU b₁ hb₁T)
      change W.card + b₁.card = U.card at this; omega
    -- Each t in T.erase b₁ covers at least 2 ordered pairs in W.offDiag, pairwise disjoint!
    have hsub_off : ∀ t ∈ T.erase b₁, (t \ b₁).offDiag ⊆ W.offDiag := fun t ht p hp => by
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
      exact mem_offDiag.mpr ⟨mem_sdiff.mpr ⟨hT_subU t (mem_of_mem_erase ht) (mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩,
        mem_sdiff.mpr ⟨hT_subU t (mem_of_mem_erase ht) (mem_sdiff.mp h2).1, (mem_sdiff.mp h2).2⟩, hne⟩
    have hpw : ((T.erase b₁ : Finset Block13) : Set Block13).PairwiseDisjoint (fun t => (t \ b₁).offDiag) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨h1a, h1b, hpne⟩ := mem_offDiag.mp hp1
      obtain ⟨h2a, h2b, _⟩ := mem_offDiag.mp hp2
      have hsub : ({p.1, p.2} : Block13) ⊆ t₁ ∩ t₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp h1a).1, (mem_sdiff.mp h2a).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp h1b).1, (mem_sdiff.mp h2b).1⟩))
      have hc := (card_le_card hsub).trans (hlin t₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht₁))).1).1
        t₂ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht₂))).1).1 hne)
      rw [card_pair hpne] at hc; omega
    have hbi_le : ((T.erase b₁).biUnion fun t => (t \ b₁).offDiag).card ≤ W.offDiag.card :=
      card_le_card (biUnion_subset.mpr hsub_off)
    rw [card_biUnion hpw, offDiag_card] at hbi_le
    have hsum_ge : 2 * (T.erase b₁).card ≤ ∑ t ∈ T.erase b₁, ((t \ b₁).offDiag).card := by
      calc 2 * (T.erase b₁).card = ∑ _t ∈ T.erase b₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ T.erase b₁, ((t \ b₁).offDiag).card := sum_le_sum fun t ht => by
            have ht3 : 3 ≤ t.card := (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).2
            have hli : (t ∩ b₁).card ≤ 1 := hlin t (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).1
              b₁ (mem_filter.mp (mem_filter.mp (hT_sub hb₁T)).1).1 (mem_erase.mp ht).1
            have hsd : 2 ≤ (t \ b₁).card := by have := card_sdiff_add_card_inter t b₁; omega
            rw [offDiag_card]
            have hm : 2 ≤ (t \ b₁).card * ((t \ b₁).card - 1) := by
              have : 2 * 1 ≤ (t \ b₁).card * ((t \ b₁).card - 1) := Nat.mul_le_mul hsd (by omega)
              omega
            rw [Nat.mul_sub_left_distrib, mul_one] at hm; exact hm
    rw [card_erase_of_mem hb₁T] at hsum_ge
    have hW_off : W.card * W.card - W.card ≤ 6 := by
      have : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 ∨ W.card = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    omega

/-- Quadratic double-counting on any subfamily `F ⊆ T`: `∑_{v ≠ v0} d_F(v) * (d_F(v) - 1) ≤ |F| * (|F| - 1)`. -/
lemma sum_deg_mul_pred_le {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (F : Finset Block13)
    (hF_sub : F ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0,
      (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1) ≤
    F.card * (F.card - 1) := by
  have h1 : ∀ v ∈ univ.erase H.v0,
      (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1) =
      ∑ p ∈ F.offDiag, if v ∈ p.1 ∩ p.2 then 1 else 0 := fun v _ => by
    rw [← card_filter]
    have heq : (F.offDiag.filter fun p => v ∈ p.1 ∩ p.2) = (F.filter fun b => v ∈ b).offDiag := by
      ext p; simp only [mem_filter, mem_offDiag, mem_inter]; tauto
    rw [heq, offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc ∑ v ∈ univ.erase H.v0,
        (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1)
      = ∑ v ∈ univ.erase H.v0, ∑ p ∈ F.offDiag, if v ∈ p.1 ∩ p.2 then 1 else 0 := sum_congr rfl h1
    _ = ∑ p ∈ F.offDiag, ∑ v ∈ univ.erase H.v0, if v ∈ p.1 ∩ p.2 then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ F.offDiag, 1 := sum_le_sum fun p hp => by
        rw [← card_filter]
        have hsub : ((univ.erase H.v0).filter fun v => v ∈ p.1 ∩ p.2) ⊆ p.1 ∩ p.2 := fun v hv => (mem_filter.mp hv).2
        obtain ⟨h1F, h2F, hne⟩ := mem_offDiag.mp hp
        exact (card_le_card hsub).trans (hlin p.1 (mem_filter.mp (mem_filter.mp (hF_sub h1F)).1).1
          p.2 (mem_filter.mp (mem_filter.mp (hF_sub h2F)).1).1 hne)
    _ = F.offDiag.card := by simp
    _ = F.card * (F.card - 1) := by rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- Linearity bound for 4-blocks: `∑_{v ≠ v0} q_4(v) * d_T(v) ≤ n_4 * (|T| + 3)`. -/
lemma sum_q4_mul_deg_le {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0,
      ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card ≤
    (T.filter fun b => b.card = 4).card * (T.card + 3) := by
  let T4 := T.filter fun b => b.card = 4
  have h1 : ∀ v ∈ univ.erase H.v0,
      (T4.filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card =
      ∑ b ∈ T4, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := fun v _ => by
    rw [← sum_filter, sum_const, smul_eq_mul]
  have h2 : ∀ b ∈ T4, ∑ v ∈ univ.erase H.v0, (if v ∈ b then (T.filter fun t => v ∈ t).card else 0) ≤ T.card + 3 := by
    intro b hb
    have hbT : b ∈ T := (mem_filter.mp hb).1
    have hb4 : b.card = 4 := (mem_filter.mp hb).2
    have hb_sub : b ⊆ univ.erase H.v0 := fun v hv => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub hbT)).2 (h ▸ hv), mem_univ v⟩
    rw [← sum_filter, show (univ.erase H.v0).filter (fun v => v ∈ b) = b from by
      ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hb_sub hv]
    have hsplit : ∀ v ∈ b, (T.filter fun t => v ∈ t).card = 1 + ((T.erase b).filter fun t => v ∈ t).card := fun v hv => by
      have heq : T.filter (fun t => v ∈ t) = insert b ((T.erase b).filter fun t => v ∈ t) := by
        ext t; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨htT, hvt⟩; by_cases htb : t = b; exact Or.inl htb; exact Or.inr ⟨⟨htb, htT⟩, hvt⟩
        · rintro (rfl | ⟨⟨_, htT⟩, hvt⟩); exact ⟨hbT, hv⟩; exact ⟨htT, hvt⟩
      have hnot : b ∉ (T.erase b).filter fun t => v ∈ t := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      rw [heq, card_insert_of_notMem hnot]; omega
    calc ∑ v ∈ b, (T.filter fun t => v ∈ t).card
        = ∑ v ∈ b, (1 + ((T.erase b).filter fun t => v ∈ t).card) := sum_congr rfl hsplit
      _ = b.card + ∑ v ∈ b, ((T.erase b).filter fun t => v ∈ t).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = 4 + ∑ v ∈ b, ∑ t ∈ T.erase b, if v ∈ t then 1 else 0 := by
          rw [hb4]; congr 1; exact sum_congr rfl fun v _ => by rw [card_filter]
      _ = 4 + ∑ t ∈ T.erase b, ∑ v ∈ b, if v ∈ t then 1 else 0 := by rw [sum_comm]
      _ ≤ 4 + ∑ _t ∈ T.erase b, 1 := by
          gcongr with t ht
          rw [← card_filter]
          have hsub : b.filter (fun v => v ∈ t) ⊆ b ∩ t := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
          exact (card_le_card hsub).trans (hlin b (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).1
            t (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).1 (mem_erase.mp ht).1.symm)
      _ = 4 + (T.erase b).card := by simp
      _ = T.card + 3 := by rw [card_erase_of_mem hbT]; have := card_pos.mpr ⟨b, hbT⟩; omega
  calc ∑ v ∈ univ.erase H.v0, (T4.filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card
      = ∑ v ∈ univ.erase H.v0, ∑ b ∈ T4, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := sum_congr rfl h1
    _ = ∑ b ∈ T4, ∑ v ∈ univ.erase H.v0, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := sum_comm
    _ ≤ ∑ _b ∈ T4, (T.card + 3) := sum_le_sum h2
    _ = T4.card * (T.card + 3) := by rw [sum_const, smul_eq_mul]

/-- Exact sum of degrees on `V' = univ.erase v0` for any subfamily `F ⊆ T`. -/
lemma sum_deg_eq_cards {L : Finset Block13} (H : D6Star L)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (F : Finset Block13)
    (hF_sub : F ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0, (F.filter fun b => v ∈ b).card =
      3 * F.card + (F.filter fun b => b.card = 4).card := by
  calc ∑ v ∈ univ.erase H.v0, (F.filter fun b => v ∈ b).card
      = ∑ v ∈ univ.erase H.v0, ∑ b ∈ F, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
    _ = ∑ b ∈ F, ∑ v ∈ univ.erase H.v0, if v ∈ b then 1 else 0 := sum_comm
    _ = ∑ b ∈ F, b.card := sum_congr rfl fun b hb => by
        rw [← card_filter]
        have heq : (univ.erase H.v0).filter (fun v => v ∈ b) = b := by
          ext v; simp only [mem_filter, mem_erase, mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => (mem_filter.mp (hF_sub hb)).2 (heq ▸ h), h⟩⟩
        rw [heq]
    _ = ∑ b ∈ F, (3 + if b.card = 4 then 1 else 0) := sum_congr rfl fun b hb => by
        have h3 := (mem_filter.mp (mem_filter.mp (hF_sub hb)).1).2
        have h4 := hb4 b (mem_filter.mp (mem_filter.mp (hF_sub hb)).1).1
        split_ifs with h <;> omega
    _ = 3 * F.card + (F.filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]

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
lemma k6_m6_max_load_le_8 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_le6 : T.card ≤ 6)
    (hcase : ((T.filter fun b => b.card = 4).card = 2 ∧ 3 ≤ T.card) ∨
             ((T.filter fun b => b.card = 4).card = 1 ∧ 5 ≤ T.card))
    (f : ↑T → Fin 6) (hfinj : Function.Injective f) (hfav : ∀ t : ↑T, f t ∈ H.avail t.1)
    (s₁ s₂ : Fin 13) (hs₁V' : s₁ ∈ univ.erase H.v0) (hs₂V' : s₂ ∈ univ.erase H.v0) (hs12 : s₁ ≠ s₂)
    (hs_opt : ∀ v ∈ univ.erase H.v0, v ≠ s₁ → v ≠ s₂ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6) ≤ ((L.filter fun e => e.card = 2 ∧ s₁ ∈ e).card - 6) ∧
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6) ≤ ((L.filter fun e => e.card = 2 ∧ s₂ ∈ e).card - 6))
    (Sc : Fin 6 → Block13)
    (hSc_def : ∀ c : Fin 6, Sc c = (H.starTri c).erase H.v0 ∪ (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v : Fin 13, (Sch v).card =
      if v ∈ univ.erase H.v0 then
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if v = s₁ ∨ v = s₂ then 7 else 6)
      else 0)
    (hSch_disj : ∀ v : Fin 13, ∀ c ∈ Sch v, v ∉ Sc c)
    (hcut : ∀ c_hi c_lo : Fin 6,
      ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) ≥
      ((univ.filter fun v => c_lo ∈ Sch v).card + (Sc c_lo).card) + 2 →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ≥
          ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) - 1) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ v ∈ Sc c')) :
    ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 := by
  let V' := univ.erase H.v0
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let need0 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
  let need (v : Fin 13) : ℕ :=
    if v ∈ V' then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if v = s₁ ∨ v = s₂ then 7 else 6) else 0
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hneed0_eq : ∀ v ∈ V', need0 v = if dT v ≤ 1 then 4 - 2 * dT v - q4 v else 0 := fun v hv => by
    have := hd2_formula v hv
    have hq_le : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need0]; split_ifs <;> omega
  have hneed_eq : ∀ v ∈ V', need v = need0 v - (if v = s₁ ∨ v = s₂ then 1 else 0) := fun v hv => by
    dsimp only [need, need0]; rw [if_pos hv]; split_ifs <;> omega
  have hP1_le4 : (V'.filter fun v => dT v = 0).card ≤ 4 := card_P1_le_4 H hlin T hT_sub hcase
  -- For any color c : Fin 6, Sc c ⊆ V' and |Sc c| <= 6!
  have hSc_sub : ∀ c : Fin 6, Sc c ⊆ V' := fun c v hv => by
    rw [hSc_def c] at hv
    rcases mem_union.mp hv with h1 | h2
    · exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_univ v⟩
    · obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp h2
      dsimp only [id] at hvt
      exact mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub (mem_filter.mp ht).1)).2 (h ▸ hvt), mem_univ v⟩
  have hT_col_card : ∀ c : Fin 6, (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).card ≤ 1 := fun c => by
    refine card_le_one.mpr fun t₁ h1 t₂ h2 => ?_
    obtain ⟨ht₁, hf₁⟩ := (mem_filter.mp h1).2
    obtain ⟨ht₂, hf₂⟩ := (mem_filter.mp h2).2
    exact congrArg Subtype.val (hfinj (hf₁.trans hf₂.symm))
  have hSc_le6 : ∀ c : Fin 6, (Sc c).card ≤ 6 := fun c => by
    rw [hSc_def c]
    have h1 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    have h2 : ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id).card ≤ 4 := by
      refine card_biUnion_le.trans ?_
      calc ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card
          ≤ ∑ _t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, 4 := sum_le_sum fun t ht =>
            hb4 t (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp ht).1)).1).1
        _ = (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).card * 4 := by rw [sum_const, smul_eq_mul]
        _ ≤ 1 * 4 := Nat.mul_le_mul_right 4 (hT_col_card c)
        _ = 4 := by norm_num
    exact (card_union_le _ _).trans (by omega)
  -- For any v ∈ V', (v ∈ Sc c) iff (H.colOf v = c ∨ ∃ t ∈ T, v ∈ t ∧ f t = c), and those two are disjoint!
  have hmem_Sc_iff : ∀ v ∈ V', ∀ c : Fin 6,
      v ∈ Sc c ↔ H.colOf v = c ∨ ∃ t : ↑T, v ∈ t.1 ∧ f t = c := fun v hv c => by
    rw [hSc_def c, mem_union, mem_biUnion]
    have hvne : v ≠ H.v0 := (mem_erase.mp hv).1
    constructor
    · rintro (h1 | ⟨t, ht, hvt⟩)
      · exact Or.inl (H.hcol_unique v hvne c (mem_erase.mp h1).2)
      · obtain ⟨htT, ⟨_, hft⟩⟩ := mem_filter.mp ht
        exact Or.inr ⟨⟨t, htT⟩, hvt, hft⟩
    · rintro (rfl | ⟨⟨t, htT⟩, hvt, hft⟩)
      · exact Or.inl (mem_erase.mpr ⟨hvne, H.hcol_mem v hvne⟩)
      · exact Or.inr ⟨t, mem_filter.mpr ⟨htT, ⟨htT, hft⟩⟩, hvt⟩
  have hstar_T_disj : ∀ v ∈ V', ∀ t : ↑T, v ∈ t.1 → H.colOf v ≠ f t := fun v hv t hvt heq => by
    have hnot : f t ∉ H.hit t.1 := (mem_sdiff.mp (hfav t)).2
    exact hnot (mem_image.mpr ⟨v, hvt, heq⟩)
  -- Assume for contradiction that some c_hi has load >= 9!
  by_contra hnot
  push Not at hnot
  obtain ⟨c_hi, hhi9⟩ := hnot
  let load (c : Fin 6) : ℕ := (univ.filter fun v => c ∈ Sch v).card + (Sc c).card
  change 8 < load c_hi at hhi9
  -- Total load <= 48? Even simpler: either every c has load >= 8 (then R = univ => contradiction via total sum <= 48 - 1!),
  -- or some c_lo has load <= 7 => hcut gives nonempty proper R ⊂ Fin 6!
  have hcut_all : ∃ R : Finset (Fin 6), R.Nonempty ∧
      (∀ c ∈ R, 8 ≤ load c) ∧ (∃ c ∈ R, 9 ≤ load c) ∧
      (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ v ∈ Sc c') := by
    by_cases hall8 : ∀ c : Fin 6, 8 ≤ load c
    · exact ⟨univ, ⟨c_hi, mem_univ _⟩, fun c _ => hall8 c, ⟨c_hi, mem_univ _, by omega⟩,
        fun _ _ _ _ c' hc' => absurd (mem_univ c') hc'⟩
    · push Not at hall8
      obtain ⟨c_lo, hlo7⟩ := hall8
      obtain ⟨R, hc_hiR, _, hRge, hRcut⟩ := hcut c_hi c_lo (by dsimp only [load] at hhi9 hlo7; omega)
      exact ⟨R, ⟨c_hi, hc_hiR⟩, fun c hc => by have := hRge c hc; dsimp only [load] at hhi9 ⊢; omega,
        ⟨c_hi, hc_hiR, by omega⟩, hRcut⟩
  obtain ⟨R, hRne, hR8, ⟨c9, hc9R, h9⟩, hRcut⟩ := hcut_all
  -- Lower bound: ∑_{c ∈ R} load c >= 8 * R.card + 1!
  have hsum_R_ge : 8 * R.card + 1 ≤ ∑ c ∈ R, load c := by
    rw [← add_sum_erase R load hc9R]
    have hrest : 8 * (R.erase c9).card ≤ ∑ c ∈ R.erase c9, load c := by
      calc 8 * (R.erase c9).card = ∑ _c ∈ R.erase c9, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ R.erase c9, load c := sum_le_sum fun c hc => hR8 c (mem_of_mem_erase hc)
    rw [card_erase_of_mem hc9R] at hrest
    have hpos := card_pos.mpr hRne; omega
  -- Rewrite ∑_{c ∈ R} load c as ∑_{v ∈ V'} ((Sch v ∩ R).card + (R.filter (v ∈ Sc ·)).card)!
  have hsum_R_eq : ∑ c ∈ R, load c =
      ∑ v ∈ V', ((Sch v ∩ R).card + (R.filter fun c => v ∈ Sc c).card) := by
    have hA : ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', (Sch v ∩ R).card := by
      calc ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card
          = ∑ c ∈ R, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
        _ = ∑ v : Fin 13, ∑ c ∈ R, if c ∈ Sch v then 1 else 0 := sum_comm
        _ = ∑ v : Fin 13, (Sch v ∩ R).card := sum_congr rfl fun v _ => by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ V', (Sch v ∩ R).card := by
            rw [← sum_subset (subset_univ V') fun v _ hv => by
              have h0 : (Sch v).card = 0 := by rw [hSch_card v, if_neg hv]
              rw [card_eq_zero.mp h0, empty_inter, card_empty]]
    have hB : ∑ c ∈ R, (Sc c).card = ∑ v ∈ V', (R.filter fun c => v ∈ Sc c).card := by
      calc ∑ c ∈ R, (Sc c).card
          = ∑ c ∈ R, ∑ v ∈ V', if v ∈ Sc c then 1 else 0 := sum_congr rfl fun c _ => by
              rw [← card_filter]; congr 1; ext v; simp only [mem_filter]
              exact ⟨fun hv => ⟨hSc_sub c hv, hv⟩, fun h => h.2⟩
        _ = ∑ v ∈ V', ∑ c ∈ R, if v ∈ Sc c then 1 else 0 := sum_comm
        _ = ∑ v ∈ V', (R.filter fun c => v ∈ Sc c).card := sum_congr rfl fun v _ => by rw [card_filter]
    dsimp only [load]; rw [sum_add_distrib, sum_add_distrib, hA, hB]
  -- Define R-local quantities on V'
  let r := R.card
  let q := 6 - r
  have hr_le6 : r ≤ 6 := (card_le_card (subset_univ R)).trans (by simp)
  have hr_pos : 1 ≤ r := card_pos.mpr hRne
  have hRc_card : (univ \ R).card = q := by
    rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
  let TR : Finset Block13 := T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ ∈ R
  let TRc : Finset Block13 := T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ ∉ R
  have hTR_disj : Disjoint TR TRc := disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨ht1, h1'⟩ := (mem_filter.mp h1).2
    obtain ⟨ht2, h2'⟩ := (mem_filter.mp h2).2
    exact h2' h1'
  have hTR_un : TR ∪ TRc = T := by
    ext t; simp only [TR, TRc, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ht; by_cases hR : f ⟨t, ht⟩ ∈ R; exact Or.inl ⟨ht, ht, hR⟩; exact Or.inr ⟨ht, ht, hR⟩
  have hTR_le_r : TR.card ≤ r := by
    refine card_le_card_of_injOn (fun t => if h : t ∈ T then f ⟨t, h⟩ else 0)
      (fun t ht => by
        have ht' := mem_coe.mp ht; dsimp only
        rw [dif_pos (mem_filter.mp ht').1]
        obtain ⟨_, hR⟩ := (mem_filter.mp ht').2; exact mem_coe.mpr hR)
      (fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos (mem_filter.mp h1').1, dif_pos (mem_filter.mp h2').1] at heq
        exact congrArg Subtype.val (hfinj heq))
  have hTRc_le_q : TRc.card ≤ q := by
    have hle : TRc.card ≤ (univ \ R).card := card_le_card_of_injOn (fun t => if h : t ∈ T then f ⟨t, h⟩ else 0)
      (fun t ht => by
        have ht' := mem_coe.mp ht; dsimp only
        rw [dif_pos (mem_filter.mp ht').1]
        obtain ⟨_, hnR⟩ := (mem_filter.mp ht').2; exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_univ _, hnR⟩))
      (fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos (mem_filter.mp h1').1, dif_pos (mem_filter.mp h2').1] at heq
        exact congrArg Subtype.val (hfinj heq))
    rwa [hRc_card] at hle
  let dR (v : Fin 13) : ℕ := (TR.filter fun b => v ∈ b).card
  let dRc (v : Fin 13) : ℕ := (TRc.filter fun b => v ∈ b).card
  let sR (v : Fin 13) : ℕ := if H.colOf v ∈ R then 1 else 0
  let sRc (v : Fin 13) : ℕ := if H.colOf v ∉ R then 1 else 0
  have hd_split : ∀ v : Fin 13, dR v + dRc v = dT v := fun v => by
    dsimp only [dR, dRc, dT]
    rw [← card_union_of_disjoint (hTR_disj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1; ext b; simp only [mem_union, mem_filter]
    have hmem : b ∈ TR ∨ b ∈ TRc ↔ b ∈ T := by rw [← mem_union, hTR_un]
    tauto
  have hfbR_eq : ∀ v ∈ V', (R.filter fun c => v ∈ Sc c).card = sR v + dR v := fun v hv => by
    let Fstar := R.filter fun c => H.colOf v = c
    let Fblk := R.filter fun c => ∃ t : ↑T, v ∈ t.1 ∧ f t = c
    have hdj : Disjoint Fstar Fblk := disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨t, hvt, rfl⟩ := (mem_filter.mp h2).2
      exact hstar_T_disj v hv t hvt (mem_filter.mp h1).2
    have hun : R.filter (fun c => v ∈ Sc c) = Fstar ∪ Fblk := by
      ext c; simp only [Fstar, Fblk, mem_filter, mem_union, hmem_Sc_iff v hv c]; tauto
    have hc1 : Fstar.card = sR v := by
      dsimp only [Fstar, sR]
      by_cases h : H.colOf v ∈ R
      · rw [if_pos h]
        have heq : (R.filter fun c => H.colOf v = c) = {H.colOf v} := by
          ext c; simp only [mem_filter, mem_singleton]; exact ⟨fun a => a.2.symm, fun a => ⟨a ▸ h, a.symm⟩⟩
        rw [heq, card_singleton]
      · rw [if_neg h, card_eq_zero, eq_empty_iff_forall_notMem]
        intro c hc; exact h ((mem_filter.mp hc).2 ▸ (mem_filter.mp hc).1)
    have hc2 : Fblk.card = dR v := by
      refine card_bij (fun c hc => ((mem_filter.mp hc).2.choose).1) ?_ ?_ ?_
      · intro c hc
        set t := (mem_filter.mp hc).2.choose
        have ht := (mem_filter.mp hc).2.choose_spec
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨t.2, t.2, ht.2.symm ▸ (mem_filter.mp hc).1⟩, ht.1⟩
      · intro c₁ h1 c₂ h2 heq
        have ht1 := (mem_filter.mp h1).2.choose_spec
        have ht2 := (mem_filter.mp h2).2.choose_spec
        have hsub : (mem_filter.mp h1).2.choose = (mem_filter.mp h2).2.choose := Subtype.ext heq
        rw [← ht1.2, ← ht2.2, hsub]
      · intro b hb
        have hbT : b ∈ T := (mem_filter.mp (mem_filter.mp hb).1).1
        obtain ⟨_, hfR⟩ := (mem_filter.mp (mem_filter.mp hb).1).2
        have hvb : v ∈ b := (mem_filter.mp hb).2
        refine ⟨f ⟨b, hbT⟩, mem_filter.mpr ⟨hfR, ⟨⟨b, hbT⟩, hvb, rfl⟩⟩, ?_⟩
        have hspec := (mem_filter.mp (mem_filter.mpr ⟨hfR, ⟨⟨b, hbT⟩, hvb, rfl⟩⟩ : f ⟨b, hbT⟩ ∈ Fblk)).2.choose_spec
        exact congrArg Subtype.val (hfinj hspec.2)
    rw [hun, card_union_of_disjoint hdj, hc1, hc2]
  have hfbRc_eq : ∀ v ∈ V', ((univ \ R).filter fun c => v ∈ Sc c).card = sRc v + dRc v := fun v hv => by
    let Fstar := (univ \ R).filter fun c => H.colOf v = c
    let Fblk := (univ \ R).filter fun c => ∃ t : ↑T, v ∈ t.1 ∧ f t = c
    have hdj : Disjoint Fstar Fblk := disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨t, hvt, rfl⟩ := (mem_filter.mp h2).2
      exact hstar_T_disj v hv t hvt (mem_filter.mp h1).2
    have hun : (univ \ R).filter (fun c => v ∈ Sc c) = Fstar ∪ Fblk := by
      ext c; simp only [Fstar, Fblk, mem_filter, mem_union, hmem_Sc_iff v hv c]; tauto
    have hc1 : Fstar.card = sRc v := by
      dsimp only [Fstar, sRc]
      by_cases h : H.colOf v ∈ R
      · rw [if_neg (not_not.mpr h), card_eq_zero, eq_empty_iff_forall_notMem]
        intro c hc; exact (mem_sdiff.mp (mem_filter.mp hc).1).2 ((mem_filter.mp hc).2 ▸ h)
      · rw [if_pos h]
        have heq : ((univ \ R).filter fun c => H.colOf v = c) = {H.colOf v} := by
          ext c; simp only [mem_filter, mem_singleton, mem_sdiff, mem_univ, true_and]
          exact ⟨fun a => a.2.symm, fun a => ⟨a ▸ h, a.symm⟩⟩
        rw [heq, card_singleton]
    have hc2 : Fblk.card = dRc v := by
      refine card_bij (fun c hc => ((mem_filter.mp hc).2.choose).1) ?_ ?_ ?_
      · intro c hc
        set t := (mem_filter.mp hc).2.choose
        have ht := (mem_filter.mp hc).2.choose_spec
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨t.2, t.2, ht.2.symm ▸ (mem_sdiff.mp (mem_filter.mp hc).1).2⟩, ht.1⟩
      · intro c₁ h1 c₂ h2 heq
        have ht1 := (mem_filter.mp h1).2.choose_spec
        have ht2 := (mem_filter.mp h2).2.choose_spec
        have hsub : (mem_filter.mp h1).2.choose = (mem_filter.mp h2).2.choose := Subtype.ext heq
        rw [← ht1.2, ← ht2.2, hsub]
      · intro b hb
        have hbT : b ∈ T := (mem_filter.mp (mem_filter.mp hb).1).1
        obtain ⟨_, hfnR⟩ := (mem_filter.mp (mem_filter.mp hb).1).2
        have hvb : v ∈ b := (mem_filter.mp hb).2
        have hmem : f ⟨b, hbT⟩ ∈ Fblk := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hfnR⟩, ⟨⟨b, hbT⟩, hvb, rfl⟩⟩
        refine ⟨f ⟨b, hbT⟩, hmem, ?_⟩
        exact congrArg Subtype.val (hfinj (mem_filter.mp hmem).2.choose_spec.2)
    rw [hun, card_union_of_disjoint hdj, hc1, hc2]
  -- Pointwise upper bound on W_v := (Sch v ∩ R).card + (R.filter (v ∈ Sc ·)).card!
  let W (v : Fin 13) : ℕ := (Sch v ∩ R).card + (R.filter fun c => v ∈ Sc c).card
  have hW_le : ∀ v ∈ V',
      W v = sR v + dR v ∨ W v + q = sR v + dR v + sRc v + dRc v + need v := fun v hv => by
    dsimp only [W]; rw [hfbR_eq v hv]
    by_cases hempty : (Sch v ∩ R).card = 0
    · left; omega
    · right
      obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
      have hc0S : c0 ∈ Sch v := (mem_inter.mp hc0).1
      have hc0R : c0 ∈ R := (mem_inter.mp hc0).2
      have hpart : univ \ R = (Sch v \ R) ∪ ((univ \ R).filter fun c => v ∈ Sc c) := by
        ext c; simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_filter]
        constructor
        · intro hcnotR
          rcases hRcut c0 hc0R v hc0S c hcnotR with hS | hSc
          · exact Or.inl ⟨hS, hcnotR⟩
          · exact Or.inr ⟨hcnotR, hSc⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      have hdj_p : Disjoint (Sch v \ R) ((univ \ R).filter fun c => v ∈ Sc c) :=
        disjoint_left.mpr fun c h1 h2 => hSch_disj v c (mem_sdiff.mp h1).1 (mem_filter.mp h2).2
      have hq_eq : q = (Sch v \ R).card + (sRc v + dRc v) := by
        rw [← hRc_card, hpart, card_union_of_disjoint hdj_p, hfbRc_eq v hv]
      have hSch_split : (Sch v ∩ R).card + (Sch v \ R).card = need v := by
        rw [add_comm, card_sdiff_add_card_inter, hSch_card v]
      omega
  -- Global sums over V'
  have hsum_sR : ∑ v ∈ V', sR v = 2 * r := by
    have heq : ∑ v ∈ V', sR v = ∑ c ∈ R, ((H.starTri c).erase H.v0).card := by
      calc ∑ v ∈ V', sR v = ∑ v ∈ V', ∑ c ∈ R, if H.colOf v = c then 1 else 0 :=
            sum_congr rfl fun v _ => by
              dsimp only [sR]; rw [← card_filter]
              by_cases h : H.colOf v ∈ R
              · rw [if_pos h]
                have : (R.filter fun c => H.colOf v = c) = {H.colOf v} := by
                  ext c; simp only [mem_filter, mem_singleton]; exact ⟨fun a => a.2.symm, fun a => ⟨a ▸ h, a.symm⟩⟩
                rw [this, card_singleton]
              · rw [if_neg h]; symm; rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro c hc; exact h ((mem_filter.mp hc).2 ▸ (mem_filter.mp hc).1)
        _ = ∑ c ∈ R, ∑ v ∈ V', if H.colOf v = c then 1 else 0 := sum_comm
        _ = ∑ c ∈ R, ((H.starTri c).erase H.v0).card := sum_congr rfl fun c _ => by
            rw [← card_filter]; congr 1; ext v
            simp only [V', mem_filter, mem_erase, mem_univ, and_true]
            constructor
            · rintro ⟨hvne, rfl⟩; exact ⟨hvne, H.hcol_mem v hvne⟩
            · rintro ⟨hvne, hvs⟩; exact ⟨hvne, H.hcol_unique v hvne c hvs⟩
    rw [heq]
    calc ∑ c ∈ R, ((H.starTri c).erase H.v0).card = ∑ _c ∈ R, 2 := sum_congr rfl fun c _ => by
          rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
      _ = 2 * r := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_dR : ∑ v ∈ V', dR v = 3 * TR.card + (TR.filter fun b => b.card = 4).card :=
    sum_deg_eq_cards H hb4 TR ((filter_subset _ _).trans hT_sub)
  have hsum_dT : ∑ v ∈ V', dT v = 3 * T.card + (T.filter fun b => b.card = 4).card :=
    sum_deg_eq_cards H hb4 T hT_sub
  have hsum_dR2 : ∑ v ∈ V', dR v * (dR v - 1) ≤ TR.card * (TR.card - 1) :=
    sum_deg_mul_pred_le H hlin TR ((filter_subset _ _).trans hT_sub)
  have hsum_dT2 : ∑ v ∈ V', dT v * (dT v - 1) ≤ T.card * (T.card - 1) :=
    sum_deg_mul_pred_le H hlin T hT_sub
  have hn4_R_le : (TR.filter fun b => b.card = 4).card ≤ (T.filter fun b => b.card = 4).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hn4_R_le_TR : (TR.filter fun b => b.card = 4).card ≤ TR.card := card_le_card (filter_subset _ _)
  have hfbR_le_r : ∀ v ∈ V', sR v + dR v ≤ r := fun v hv => by
    rw [← hfbR_eq v hv]; exact card_le_card (filter_subset _ _)
  have hfbRc_le_q : ∀ v ∈ V', sRc v + dRc v ≤ q := fun v hv => by
    rw [← hfbRc_eq v hv]; rw [← hRc_card]; exact card_le_card (filter_subset _ _)
  have hs_sum : ∀ v ∈ V', sR v + sRc v = 1 := fun v _ => by dsimp only [sR, sRc]; split_ifs <;> omega
  -- Case split on q = 6 - r ∈ {0, 1, 2, 3, 4, 5}!
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  -- Note: if p1 >= 2 then both s₁, s₂ are in P_1 (since need0 = 4 on P_1 and <= 2 elsewhere)!
  let P1 := V'.filter fun v => dT v = 0
  have hp1_s : 2 ≤ P1.card → s₁ ∈ P1 ∧ s₂ ∈ P1 := fun h2 => by
    by_contra hnot
    have hex : ∃ v ∈ P1, v ≠ s₁ ∧ v ≠ s₂ := by
      have : (P1 \ {s₁, s₂}).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : P1 ⊆ {s₁, s₂} := sdiff_eq_empty_iff_subset.mp hemp
        have hcard : P1.card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _)
        have heq : P1 = {s₁, s₂} := eq_of_subset_of_card_le hsub (by rw [card_pair hs12]; omega)
        exact hnot ⟨heq ▸ mem_insert_self s₁ {s₂}, heq ▸ mem_insert_of_mem (mem_singleton_self s₂)⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨v, (mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_self _ _),
        fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    obtain ⟨v, hvP1, h1, h2'⟩ := hex
    have hopt := hs_opt v (mem_filter.mp hvP1).1 h1 h2'
    have hv4 : need0 v = 4 := by
      rw [hneed0_eq v (mem_filter.mp hvP1).1]; have hd0 := (mem_filter.mp hvP1).2
      have hq0 : q4 v = 0 := by
        have := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b : Block13 => b.card = 4) T))
        change q4 v ≤ dT v at this; omega
      simp [hd0, hq0]
    have hs1_P1 : s₁ ∈ P1 := by
      refine mem_filter.mpr ⟨hs₁V', ?_⟩
      have := hneed0_eq s₁ hs₁V'; change need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂ at hopt
      split_ifs at this with hle <;> omega
    have hs2_P1 : s₂ ∈ P1 := by
      refine mem_filter.mpr ⟨hs₂V', ?_⟩
      have := hneed0_eq s₂ hs₂V'; change need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂ at hopt
      split_ifs at this with hle <;> omega
    exact hnot ⟨hs1_P1, hs2_P1⟩
  let sIn (v : Fin 13) : ℕ := if v = s₁ ∨ v = s₂ then 1 else 0
  have hsum_sIn : ∑ v ∈ V', sIn v = 2 := by
    have heq : V'.filter (fun v => v = s₁ ∨ v = s₂) = {s₁, s₂} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ hs₁V') (fun e => e ▸ hs₂V'), h⟩⟩
    calc ∑ v ∈ V', sIn v = (V'.filter fun v => v = s₁ ∨ v = s₂).card := by rw [← card_filter]
      _ = ({s₁, s₂} : Block13).card := congrArg card heq
      _ = 2 := card_pair hs12
  have hW_need : ∀ v ∈ V',
      W v = sR v + dR v ∨ (dT v ≤ 1 ∧ W v + q = sR v + dR v + sRc v + dRc v + (4 - 2 * dT v - q4 v - sIn v)) := fun v hv => by
    by_cases hd1 : dT v ≤ 1
    · rcases hW_le v hv with h | h
      · exact Or.inl h
      · rw [hneed_eq v hv, hneed0_eq v hv, if_pos hd1] at h; exact Or.inr ⟨hd1, h⟩
    · left
      have h0 : need v = 0 := by rw [hneed_eq v hv, hneed0_eq v hv, if_neg hd1]; omega
      have hS0 : (Sch v ∩ R).card = 0 := by
        have hle := card_le_card (inter_subset_left (s₁ := Sch v) (s₂ := R))
        rw [hSch_card v] at hle; change (Sch v ∩ R).card ≤ need v at hle; omega
      dsimp only [W]; rw [hS0, zero_add, hfbR_eq v hv]
  have hsIn_le1 : ∀ v : Fin 13, sIn v ≤ 1 := fun v => by dsimp only [sIn]; split_ifs <;> omega
  have hT2_bd : ∀ k : ℕ, k ≤ 6 → k * (k - 1) ≤ if k = 6 then 30 else if k = 5 then 20 else if k = 4 then 12 else if k = 3 then 6 else if k = 2 then 2 else 0 := fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hT_sq : T.card * (T.card - 1) ≤ 30 := by
    have : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hTR_sq : TR.card * (TR.card - 1) ≤ r * (r - 1) :=
    Nat.mul_le_mul hTR_le_r (Nat.sub_le_sub_right hTR_le_r 1)
  have hsum_R_eq' : ∑ c ∈ R, load c = ∑ v ∈ V', W v := hsum_R_eq
  have hd0_s_of_lt2 : P1.card < 2 → ∀ v ∈ V', dT v = 0 → sIn v = 1 := fun hlt2 v hv hd0 => by
    have hmem : v = s₁ ∨ v = s₂ := by
      by_contra hnot; push Not at hnot
      have hopt := hs_opt v hv hnot.1 hnot.2
      have hq0 : q4 v = 0 := by
        have := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b : Block13 => b.card = 4) T))
        change q4 v ≤ dT v at this; omega
      have hv4 : need0 v = 4 := by rw [hneed0_eq v hv]; simp [hd0, hq0]
      have hs1_P1 : s₁ ∈ P1 := mem_filter.mpr ⟨hs₁V', by
        have := hneed0_eq s₁ hs₁V'; change need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂ at hopt
        split_ifs at this <;> omega⟩
      have hs2_P1 : s₂ ∈ P1 := mem_filter.mpr ⟨hs₂V', by
        have := hneed0_eq s₂ hs₂V'; change need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂ at hopt
        split_ifs at this <;> omega⟩
      have hsub : ({s₁, s₂} : Block13) ⊆ P1 := insert_subset hs1_P1 (singleton_subset_iff.mpr hs2_P1)
      have := card_le_card hsub; rw [card_pair hs12] at this; omega
    dsimp only [sIn]; rw [if_pos hmem]
  have hP1_le4_P1 : P1.card ≤ 4 := hP1_le4
  rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
  · -- q = 0 (r = 6, R = univ)
    by_cases hboth : dT s₁ ≤ 1 ∧ dT s₂ ≤ 1
    · have hs_d1 : ∀ v : Fin 13, sIn v = 1 → dT v ≤ 1 := fun v hs => by
        dsimp only [sIn] at hs
        by_cases hor : v = s₁ ∨ v = s₂
        · rcases hor with rfl | rfl
          · exact hboth.1
          · exact hboth.2
        · rw [if_neg hor] at hs; omega
      have hW0 : ∀ v ∈ V', W v = 1 + dT v ∨ (dT v ≤ 1 ∧ W v = 1 + dT v + (4 - 2 * dT v - q4 v - sIn v)) := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd := hd_split v
        have hfbRc := hfbRc_le_q v hv; rw [hq0] at hW hfbRc
        rcases hW with hW | ⟨h1, hW⟩
        · left; omega
        · right; exact ⟨h1, by omega⟩
      have hsum_q4 : ∑ v ∈ V', q4 v = 4 * (T.filter fun b => b.card = 4).card := by
        calc ∑ v ∈ V', q4 v = ∑ v ∈ V', ∑ b ∈ T.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 :=
              sum_congr rfl fun v _ => by dsimp only [q4]; rw [card_filter]
          _ = ∑ b ∈ T.filter (fun b => b.card = 4), ∑ v ∈ V', if v ∈ b then 1 else 0 := sum_comm
          _ = ∑ _b ∈ T.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => by
              rw [← card_filter]
              have heq : V'.filter (fun v => v ∈ b) = b := by
                ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
                exact ⟨fun h => h.2, fun h => ⟨fun heq => (mem_filter.mp (hT_sub (mem_filter.mp hb).1)).2 (heq ▸ h), h⟩⟩
              rw [heq, (mem_filter.mp hb).2]
          _ = 4 * (T.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsum_q4d : ∑ v ∈ V', q4 v * dT v ≤ (T.filter fun b => b.card = 4).card * (T.card + 3) :=
        sum_q4_mul_deg_le H hlin T hT_sub
      have hq4_le2 : ∀ v : Fin 13, q4 v ≤ 2 := fun v =>
        (card_le_card (filter_subset _ _)).trans (by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
      have hpt' : ∀ v ∈ V', 3 * W v + 3 * dT v + 3 * q4 v + 3 * sIn v ≤ 15 + dT v * (dT v - 1) + q4 v * dT v := fun v hv =>
        pt_q0_b (W v) (dT v) (q4 v) (sIn v) (by have := hd2_formula v hv; omega)
          (hq4_le2 v) (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v) (hs_d1 v) (hW0 v hv)
      have hsum' := sum_le_sum hpt'
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sIn, hsum_dT, hsum_q4] at hsum'
      have hT_cases : T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by
        rcases hcase with ⟨_, h3⟩ | ⟨_, h5⟩ <;> omega
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩
      · rw [hn4_2] at hsum' hsum_q4d
        rcases hT_cases with h | h | h | h <;> (rw [h] at hsum' hsum_dT2 hsum_q4d; norm_num at hsum' hsum_dT2 hsum_q4d; omega)
      · rw [hn4_1] at hsum' hsum_q4d
        rcases hT_cases with h | h | h | h <;> (rw [h] at hsum' hsum_dT2 hsum_q4d; norm_num at hsum' hsum_dT2 hsum_q4d; omega)
    · -- At least one of s₁, s₂ has dT >= 2 -> every v ∉ {s₁, s₂} has need v = 0 => ∑ W <= 32 + 6 = 38 <= 48!
      have hW_triv : ∀ v ∈ V', W v ≤ 1 + dT v + (if v = s₁ ∨ v = s₂ then 3 else 0) := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd := hd_split v
        have hfbRc := hfbRc_le_q v hv; rw [hq0] at hW hfbRc
        rcases hW with hW | ⟨h1, hW⟩
        · split_ifs <;> omega
        · split_ifs with h12
          · dsimp only [sIn] at hW; rw [if_pos h12] at hW; omega
          · push Not at h12
            have hopt := hs_opt v hv h12.1 h12.2
            have h12_s1 := hd2_formula s₁ hs₁V'; have h12_s2 := hd2_formula s₂ hs₂V'
            have hdv := hd2_formula v hv
            have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
            omega
      have hsum : ∑ v ∈ V', W v ≤ 12 + ∑ v ∈ V', dT v + ∑ v ∈ V', (if v = s₁ ∨ v = s₂ then 3 else 0) :=
        (sum_le_sum hW_triv).trans_eq (by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hV'12])
      rw [hsum_dT] at hsum
      have h3 : ∑ v ∈ V', (if v = s₁ ∨ v = s₂ then 3 else 0) ≤ 6 := by
        rw [← sum_filter, sum_const, smul_eq_mul]
        have hsub : V'.filter (fun v => v = s₁ ∨ v = s₂) ⊆ {s₁, s₂} := fun v hv => by
          rcases (mem_filter.mp hv).2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)
        have hle2 : (V'.filter (fun v => v = s₁ ∨ v = s₂)).card ≤ 2 := by
          have := card_le_card hsub; rw [card_pair hs12] at this; exact this
        omega
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
  · -- q = 1 (r = 5): need ∑ W <= 40!
    have hr5 : r = 5 := by omega
    have hTR_sq20 : TR.card * (TR.card - 1) ≤ 20 := by rw [hr5] at hTR_sq; exact hTR_sq
    by_cases hp2 : 2 ≤ P1.card
    · obtain ⟨hs1P1, hs2P1⟩ := hp1_s hp2
      have hpt : ∀ v ∈ V', 4 * W v + 4 * dT v + 4 * sIn v ≤ 16 + dR v * (dR v - 1) + dT v * (dT v - 1) := fun v hv =>
        pt_q1_hi (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hd2_formula v hv; omega)
          (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (fun hs => by
            dsimp only [sIn] at hs
            by_cases h : v = s₁ ∨ v = s₂
            · rcases h with rfl | rfl
              · exact (mem_filter.mp hs1P1).2
              · exact (mem_filter.mp hs2P1).2
            · rw [if_neg h] at hs; omega)
          (hq1 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sIn, hsum_dT] at hsum
      have hT_cases : T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by
        rcases hcase with ⟨_, h3⟩ | ⟨_, h5⟩ <;> omega
      have hTR_le_T : TR.card * (TR.card - 1) ≤ T.card * (T.card - 1) := by
        have hle : TR.card ≤ T.card := card_le_card (filter_subset _ _)
        exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩
      · rw [hn4_2] at hsum
        rcases hT_cases with h | h | h | h <;> (rw [h] at hsum hsum_dT2 hTR_le_T; norm_num at hsum hsum_dT2 hTR_le_T; omega)
      · rw [hn4_1] at hsum
        rcases hT_cases with h | h | h | h <;> (rw [h] at hsum hsum_dT2 hTR_le_T; norm_num at hsum hsum_dT2 hTR_le_T; omega)
    · let isP1 (v : Fin 13) : ℕ := if dT v = 0 then 1 else 0
      have hsum_P1 : ∑ v ∈ V', isP1 v = P1.card := by rw [← card_filter]
      have hpt : ∀ v ∈ V', 8 * W v ≤ 22 + 2 * dT v + dR v * (dR v - 1) + 2 * isP1 v := fun v hv =>
        pt_q1_lo (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hd2_formula v hv; omega)
          (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (hd0_s_of_lt2 (by omega) v hv) (hq1 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_dT, hsum_P1] at hsum
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
  · -- q = 2 (r = 4): need ∑ W <= 32!
    have hr4 : r = 4 := by omega
    have hTR_sq12 : TR.card * (TR.card - 1) ≤ 12 := by rw [hr4] at hTR_sq; exact hTR_sq
    by_cases hp2 : 2 ≤ P1.card
    · obtain ⟨hs1P1, hs2P1⟩ := hp1_s hp2
      let isP1 (v : Fin 13) : ℕ := if dT v = 0 then 1 else 0
      have hsum_P1 : ∑ v ∈ V', isP1 v = P1.card := by rw [← card_filter]
      have hpt : ∀ v ∈ V', 2 * W v + 2 * sIn v ≤ 4 + dR v * (dR v - 1) + 2 * isP1 v := fun v hv =>
        pt_q2_hi (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (fun hs => by
            dsimp only [sIn] at hs
            by_cases h : v = s₁ ∨ v = s₂
            · rcases h with rfl | rfl
              · exact (mem_filter.mp hs1P1).2
              · exact (mem_filter.mp hs2P1).2
            · rw [if_neg h] at hs; omega)
          (hq2 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sIn, hsum_P1] at hsum
      omega
    · have hpt : ∀ v ∈ V', 12 * W v ≤ 24 + 6 * dR v + dR v * (dR v - 1) := fun v hv =>
        pt_q2_lo (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (hd0_s_of_lt2 (by omega) v hv) (hq2 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_dR] at hsum
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
  · -- q = 3 (r = 3): need ∑ W <= 24!
    have hr3 : r = 3 := by omega
    have hTR_sq6 : TR.card * (TR.card - 1) ≤ 6 := by rw [hr3] at hTR_sq; exact hTR_sq
    by_cases hp2 : 2 ≤ P1.card
    · obtain ⟨hs1P1, hs2P1⟩ := hp1_s hp2
      let isP1 (v : Fin 13) : ℕ := if dT v = 0 then 1 else 0
      have hsum_P1 : ∑ v ∈ V', isP1 v = P1.card := by rw [← card_filter]
      have hpt : ∀ v ∈ V', 4 * W v + 4 * sIn v ≤ 4 + 2 * sR v + 2 * dR v + dR v * (dR v - 1) + 4 * isP1 v := fun v hv =>
        pt_q3_hi (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (fun hs => by
            dsimp only [sIn] at hs
            by_cases h : v = s₁ ∨ v = s₂
            · rcases h with rfl | rfl
              · exact (mem_filter.mp hs1P1).2
              · exact (mem_filter.mp hs2P1).2
            · rw [if_neg h] at hs; omega)
          (hq3 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sR, hsum_dR, hsum_sIn, hsum_P1] at hsum
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
    · have hpt : ∀ v ∈ V', 3 * W v ≤ 3 + 2 * sR v + 2 * dR v := fun v hv =>
        pt_q3_lo (W v) (sR v) (sRc v) (dR v) (dRc v) (dT v) (q4 v) (sIn v)
          (hs_sum v hv) (hd_split v) (by have := hfbR_le_r v hv; omega) (by have := hfbRc_le_q v hv; omega)
          (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hsIn_le1 v)
          (hd0_s_of_lt2 (by omega) v hv) (hq3 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sR, hsum_dR] at hsum
      rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
  · -- q = 4 (r = 2): W <= sR + dR + (if dT = 0 ∧ ¬(v=s₁∨v=s₂) then 1 else 0), sum <= 12 + 2 = 14 <= 16!
    let extra (v : Fin 13) : ℕ := if dT v = 0 ∧ ¬ (v = s₁ ∨ v = s₂) then 1 else 0
    have hpt : ∀ v ∈ V', W v ≤ sR v + dR v + extra v := fun v hv => by
      have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd := hd_split v
      have hq_le : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      rw [hq4] at hW
      rcases hW with hW | ⟨h1, hW⟩
      · omega
      · dsimp only [extra, sIn] at hW ⊢; split_ifs at hW ⊢ <;> omega
    have hsum_ex : ∑ v ∈ V', extra v ≤ 2 := by
      dsimp only [extra]; rw [← card_filter]
      by_cases hp2 : 2 ≤ P1.card
      · obtain ⟨hs1P1, hs2P1⟩ := hp1_s hp2
        have hsub : V'.filter (fun v => dT v = 0 ∧ ¬ (v = s₁ ∨ v = s₂)) ⊆ P1 \ {s₁, s₂} := fun v hv =>
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩, fun h => by
            rcases mem_insert.mp h with rfl | h2
            · exact (mem_filter.mp hv).2.2 (Or.inl rfl)
            · exact (mem_filter.mp hv).2.2 (Or.inr (mem_singleton.mp h2))⟩
        have hsub2 : ({s₁, s₂} : Block13) ⊆ P1 := insert_subset hs1P1 (singleton_subset_iff.mpr hs2P1)
        have hsd := card_sdiff_add_card_eq_card hsub2
        rw [card_pair hs12] at hsd
        exact (card_le_card hsub).trans (by omega)
      · have hsub : V'.filter (fun v => dT v = 0 ∧ ¬ (v = s₁ ∨ v = s₂)) ⊆ P1 := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
        exact (card_le_card hsub).trans (by omega)
    have hsum := sum_le_sum hpt
    simp only [sum_add_distrib, hsum_sR, hsum_dR] at hsum
    have hsum_R_eq' : ∑ c ∈ R, load c = ∑ v ∈ V', W v := hsum_R_eq
    rcases hcase with ⟨hn4_2, _⟩ | ⟨hn4_1, _⟩ <;> omega
  · -- q = 5 (r = 1): W <= sR + dR => sum <= 6 <= 8!
    have hpt : ∀ v ∈ V', W v ≤ sR v + dR v := fun v hv => by
      have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd := hd_split v
      rw [hq5] at hW
      rcases hW with hW | ⟨h1, hW⟩
      · omega
      · omega
    have hsum : ∑ v ∈ V', W v ≤ ∑ v ∈ V', sR v + ∑ v ∈ V', dR v :=
      (sum_le_sum hpt).trans_eq sum_add_distrib
    rw [hsum_sR, hsum_dR] at hsum
    have hsum_R_eq' : ∑ c ∈ R, load c = ∑ v ∈ V', W v := hsum_R_eq
    omega

/-- Total load `∑_{c : Fin 6} (a(c) + b(c)) ≤ 46` when `n_4 = 2`, `3 ≤ |T| ≤ 6`. -/
lemma k6_m6_sum_le_46_of_n4_2 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_ge3 : 3 ≤ T.card) (hT_le6 : T.card ≤ 6)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (f : ↑T → Fin 6) (hfinj : Function.Injective f) (hfav : ∀ t : ↑T, f t ∈ H.avail t.1)
    (s₁ s₂ : Fin 13) (hs₁V' : s₁ ∈ univ.erase H.v0) (hs₂V' : s₂ ∈ univ.erase H.v0) (hs12 : s₁ ≠ s₂)
    (hs_opt : ∀ v ∈ univ.erase H.v0, v ≠ s₁ → v ≠ s₂ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6) ≤ ((L.filter fun e => e.card = 2 ∧ s₁ ∈ e).card - 6) ∧
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6) ≤ ((L.filter fun e => e.card = 2 ∧ s₂ ∈ e).card - 6))
    (Sc : Fin 6 → Block13)
    (hSc_def : ∀ c : Fin 6, Sc c = (H.starTri c).erase H.v0 ∪ (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v : Fin 13, (Sch v).card =
      if v ∈ univ.erase H.v0 then
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if v = s₁ ∨ v = s₂ then 7 else 6)
      else 0) :
    ∑ c : Fin 6, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ≤ 46 := by
  let V' := univ.erase H.v0
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let need (v : Fin 13) : ℕ :=
    if v ∈ V' then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if v = s₁ ∨ v = s₂ then 7 else 6) else 0
  -- If |P| <= 1, direct trivial bound: ∑ need <= 4, ∑ Sc <= 12 + 3*6 + 2 = 32 => total <= 36 <= 46!
  -- General bound: use sIn(v) = 1_{v ∈ {s₁, s₂} ∧ need0(v) ≥ 1} -> wait: if need0(s₁) = 0 or need0(s₂) = 0,
  -- then EVERY v ∈ V' \ {s₁, s₂} has need0 = 0 (or we can just split on whether 2 ≤ |P|)!
  -- Even simpler: without hs_opt, just notice `3*(1 + dT + need) + 3*dT + 3*q4 <= 15 + dT*(dT-1) + q4*dT`
  -- ALREADY gives 3 * ∑(1 + dT + need) <= 156 + |T|*(|T|-8) <= 144 => ∑ <= 48!
  -- Wait: if |P| >= 2 AND s₁, s₂ ∈ P (need0 >= 1), we subtract 3*2 = 6 => 3*∑ <= 138 => ∑ <= 46!
  -- If |P| <= 1, ∑ need <= 4 => ∑ <= 32 + 4 = 36 <= 46!
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  -- Total ∑_c (|A_c| + |Sc c|) = ∑_{v ∈ V'} (need v + 1 + dT v)
  have hsum_A : ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', need v := by
    calc ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card
        = ∑ c : Fin 6, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
      _ = ∑ v : Fin 13, ∑ c : Fin 6, if c ∈ Sch v then 1 else 0 := sum_comm
      _ = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by rw [← card_filter]; simp
      _ = ∑ v ∈ V', (Sch v).card := by
          rw [← sum_subset (subset_univ V') fun v _ hv => by rw [hSch_card v, if_neg hv]]
      _ = ∑ v ∈ V', need v := sum_congr rfl fun v _ => hSch_card v
  have hsum_B : ∑ c : Fin 6, (Sc c).card = 12 + (3 * T.card + 2) := by
    have hpt : ∀ c : Fin 6, (Sc c).card = 2 + ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id).card := fun c => by
      rw [hSc_def c]
      have hdj : Disjoint ((H.starTri c).erase H.v0) ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id) :=
        disjoint_left.mpr fun v h1 h2 => by
          obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp h2
          obtain ⟨htT, _, hfc⟩ := mem_filter.mp ht
          have hnot : f ⟨t, htT⟩ ∉ H.hit t := (mem_sdiff.mp (hfav ⟨t, htT⟩)).2
          rw [hfc] at hnot
          exact hnot (mem_image.mpr ⟨v, hvt, H.hcol_unique v (mem_erase.mp h1).1 c (mem_erase.mp h1).2⟩)
      rw [card_union_of_disjoint hdj, card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    have hbi : ∀ c : Fin 6, ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id).card =
        ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card := fun c => by
      refine card_biUnion fun t₁ h1 t₂ h2 hne => ?_
      obtain ⟨ht₁, hf₁⟩ := (mem_filter.mp h1).2; obtain ⟨ht₂, hf₂⟩ := (mem_filter.mp h2).2
      exact absurd (congrArg Subtype.val (hfinj (hf₁.trans hf₂.symm))) hne
    calc ∑ c : Fin 6, (Sc c).card
        = ∑ c : Fin 6, (2 + ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card) :=
          sum_congr rfl fun c _ => by rw [hpt c, hbi c]
      _ = 12 + ∑ c : Fin 6, ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
      _ = 12 + ∑ t ∈ T, t.card := by
          congr 1
          calc ∑ c : Fin 6, ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card
              = ∑ c : Fin 6, ∑ t ∈ T, if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0 :=
                sum_congr rfl fun c _ => by rw [sum_filter]
            _ = ∑ t ∈ T, ∑ c : Fin 6, if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0 := sum_comm
            _ = ∑ t ∈ T, t.card := sum_congr rfl fun t ht => by
                have heq : ∑ c : Fin 6, (if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0) =
                    ∑ c : Fin 6, (if f ⟨t, ht⟩ = c then t.card else 0) :=
                  sum_congr rfl fun c _ => by congr 1; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨ht, h⟩⟩
                rw [heq, sum_ite_eq univ (f ⟨t, ht⟩), if_pos (mem_univ _)]
      _ = 12 + (3 * T.card + 2) := by
          congr 1
          have h1 := sum_deg_eq_cards H hb4 T hT_sub
          rw [hn4_2] at h1
          calc ∑ t ∈ T, t.card = ∑ t ∈ T, ∑ v ∈ V', if v ∈ t then 1 else 0 := sum_congr rfl fun t ht => by
                rw [← card_filter]; congr 1; ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
                exact ⟨fun h => ⟨fun heq => (mem_filter.mp (hT_sub ht)).2 (heq ▸ h), h⟩, fun h => h.2⟩
            _ = ∑ v ∈ V', ∑ t ∈ T, if v ∈ t then 1 else 0 := sum_comm
            _ = ∑ v ∈ V', (T.filter fun t => v ∈ t).card := sum_congr rfl fun v _ => by rw [← card_filter]
            _ = 3 * T.card + 2 := h1
  rw [sum_add_distrib, hsum_A, hsum_B]
  -- Now bound ∑_{v ∈ V'} need v!
  by_cases hboth : dT s₁ ≤ 1 ∧ dT s₂ ≤ 1
  · -- Both s₁, s₂ have dT <= 1, so BOTH save 1 from need0 (wait: need0 >= 1 on P)!
    let sIn (v : Fin 13) : ℕ := if v = s₁ ∨ v = s₂ then 1 else 0
    have hsum_sIn : ∑ v ∈ V', sIn v = 2 := by
      have heq : V'.filter (fun v => v = s₁ ∨ v = s₂) = {s₁, s₂} := by
        ext v; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ hs₁V') (fun e => e ▸ hs₂V'), h⟩⟩
      calc ∑ v ∈ V', sIn v = (V'.filter fun v => v = s₁ ∨ v = s₂).card := by rw [← card_filter]
        _ = 2 := by rw [heq, card_pair hs12]
    have hsum_dT : ∑ v ∈ V', dT v = 3 * T.card + 2 := by
      have := sum_deg_eq_cards H hb4 T hT_sub; rwa [hn4_2] at this
    have hsum_q4 : ∑ v ∈ V', q4 v = 8 := by
      calc ∑ v ∈ V', q4 v = ∑ v ∈ V', ∑ b ∈ T.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 :=
            sum_congr rfl fun v _ => by dsimp only [q4]; rw [card_filter]
        _ = ∑ b ∈ T.filter (fun b => b.card = 4), ∑ v ∈ V', if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ _b ∈ T.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => by
            rw [← card_filter]
            have heq : V'.filter (fun v => v ∈ b) = b := by
              ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
              exact ⟨fun h => h.2, fun h => ⟨fun heq => (mem_filter.mp (hT_sub (mem_filter.mp hb).1)).2 (heq ▸ h), h⟩⟩
            rw [heq, (mem_filter.mp hb).2]
        _ = 8 := by rw [sum_const, smul_eq_mul, hn4_2]
    have hsum_dT2 : ∑ v ∈ V', dT v * (dT v - 1) ≤ T.card * (T.card - 1) := sum_deg_mul_pred_le H hlin T hT_sub
    have hsum_q4d : ∑ v ∈ V', q4 v * dT v ≤ 2 * (T.card + 3) := by
      have := sum_q4_mul_deg_le H hlin T hT_sub; rwa [hn4_2] at this
    have hpt : ∀ v ∈ V', 3 * (1 + dT v + need v) + 3 * dT v + 3 * q4 v + 3 * sIn v ≤
        15 + dT v * (dT v - 1) + q4 v * dT v := fun v hv => by
      have hd2 := hd2_formula v hv
      have hq_le2 : q4 v ≤ 2 := (card_le_card (filter_subset _ _)).trans (le_of_eq hn4_2)
      have hq_led : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      have hneed_eq : need v = (if dT v ≤ 1 then 4 - 2 * dT v - q4 v else 0) - sIn v := by
        dsimp only [need, sIn]; rw [if_pos hv]; split_ifs <;> omega
      rw [hneed_eq]
      exact pt_sum46 (dT v) (q4 v) (sIn v) (by omega) hq_le2 hq_led
        (by dsimp only [sIn]; split_ifs <;> omega)
        (fun h => by
          dsimp only [sIn] at h
          by_cases hor : v = s₁ ∨ v = s₂
          · rcases hor with rfl | rfl
            · exact hboth.1
            · exact hboth.2
          · rw [if_neg hor] at h; omega)
    have hsum := sum_le_sum hpt
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_dT, hsum_q4, hsum_sIn] at hsum
    have hT_cases : T.card = 3 ∨ T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by omega
    rcases hT_cases with h | h | h | h <;> (rw [h] at hsum hsum_dT2 hsum_q4d ⊢; norm_num at hsum hsum_dT2 hsum_q4d ⊢; omega)
  · -- At least one of s₁, s₂ has dT >= 2 -> by hs_opt, every v ∉ {s₁, s₂} has need0 v = 0, so ∑ need <= 3!
    have hzero : ∀ v ∈ V', v ≠ s₁ → v ≠ s₂ → need v = 0 := fun v hv h1 h2 => by
      have hopt := hs_opt v hv h1 h2
      have h12_s1 := hd2_formula s₁ hs₁V'; have h12_s2 := hd2_formula s₂ hs₂V'
      dsimp only [need]; rw [if_pos hv]; split_ifs <;> omega
    have hsum_need : ∑ v ∈ V', need v ≤ 6 := by
      calc ∑ v ∈ V', need v = ∑ v ∈ ({s₁, s₂} : Block13), need v := by
            rw [← sum_subset (insert_subset hs₁V' (singleton_subset_iff.mpr hs₂V'))]
            intro v hv hnot
            exact hzero v hv (fun h => hnot (h ▸ mem_insert_self _ _))
              (fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        _ = need s₁ + need s₂ := sum_pair hs12
        _ ≤ 3 + 3 := by
            have h1 := hd2_formula s₁ hs₁V'; have h2 := hd2_formula s₂ hs₂V'
            dsimp only [need]; rw [if_pos hs₁V', if_pos hs₂V']; split_ifs <;> omega
        _ = 6 := by norm_num
    omega

/-- Consequence of `(E_1, E_2)`-minimality from `exists_weighted_lex_schedule`:
if `c₁ ∈ S v`, `c₂ ∉ S v`, `c₂ ∉ forbid v`, and `pen v c₂ < pen v c₁`, then `load c₁ ≤ load c₂`. -/
lemma lex_swap_load_le {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (hcut : ∀ c_hi c_lo : Fin k,
      ((univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
        (univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
      ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
          (univ.filter fun i => c ∈ S i).card + weight c) ∧
        (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i))
    (hmin2 : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
      ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c)
    (v : Fin m) (c₁ c₂ : Fin k)
    (hc₁ : c₁ ∈ S v) (hc₂notS : c₂ ∉ S v) (hc₂notF : c₂ ∉ forbid v)
    (hpen : pen v c₂ < pen v c₁) :
    (univ.filter fun i => c₁ ∈ S i).card + weight c₁ ≤
    (univ.filter fun i => c₂ ∈ S i).card + weight c₂ := by
  let load (c : Fin k) : ℕ := (univ.filter fun i => c ∈ S i).card + weight c
  have hle1 : load c₁ ≤ load c₂ + 1 := by
    by_contra hgt
    obtain ⟨R, h1R, h2nR, _, hRc⟩ := hcut c₁ c₂ (by dsimp only [load] at hgt; omega)
    rcases hRc c₁ h1R v hc₁ c₂ h2nR with h | h
    · exact hc₂notS h
    · exact hc₂notF h
  by_contra hgt
  have heq1 : load c₁ = load c₂ + 1 := by
    have : ¬ (load c₁ ≤ load c₂) := hgt
    omega
  have hne : c₁ ≠ c₂ := fun h => hc₂notS (h ▸ hc₁)
  let S' : Fin m → Finset (Fin k) := Function.update S v (insert c₂ ((S v).erase c₁))
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    dsimp only [S']; by_cases hi : i = v
    · subst hi; rw [Function.update_self]
      have hnot : c₂ ∉ (S i).erase c₁ := fun h => hc₂notS (mem_of_mem_erase h)
      rw [card_insert_of_notMem hnot, card_erase_of_mem hc₁, hSc i]
      have := card_pos.mpr ⟨c₁, hc₁⟩; rw [hSc i] at this; omega
    · rw [Function.update_of_ne hi, hSc i]
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    dsimp only [S']; by_cases hi : i = v
    · subst hi; rw [Function.update_self]
      exact disjoint_insert_left.mpr ⟨hc₂notF, (hSd i).mono_left (erase_subset _ _)⟩
    · rw [Function.update_of_ne hi]; exact hSd i
  have hcnt_other : ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ →
      (univ.filter fun i => c ∈ S' i) = (univ.filter fun i => c ∈ S i) := fun c h1 h2 => by
    ext i; simp only [mem_filter, mem_univ, true_and, S']
    by_cases hi : i = v
    · subst hi; rw [Function.update_self, mem_insert, mem_erase]; simp [h1, h2]
    · rw [Function.update_of_ne hi]
  have hcnt_c1 : (univ.filter fun i => c₁ ∈ S' i).card + 1 = (univ.filter fun i => c₁ ∈ S i).card := by
    have heq : (univ.filter fun i => c₁ ∈ S' i) = (univ.filter fun i => c₁ ∈ S i).erase v := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, S']
      by_cases hi : i = v
      · subst hi; rw [Function.update_self, mem_insert, mem_erase]; simp [hne]
      · rw [Function.update_of_ne hi]; simp [hi]
    have hmem_v : v ∈ univ.filter fun i => c₁ ∈ S i := mem_filter.mpr ⟨mem_univ v, hc₁⟩
    rw [heq, card_erase_of_mem hmem_v]
    have := card_pos.mpr ⟨v, hmem_v⟩; omega
  have hcnt_c2 : (univ.filter fun i => c₂ ∈ S' i).card = (univ.filter fun i => c₂ ∈ S i).card + 1 := by
    have heq : (univ.filter fun i => c₂ ∈ S' i) = insert v (univ.filter fun i => c₂ ∈ S i) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, S']
      by_cases hi : i = v
      · subst hi; rw [Function.update_self, mem_insert]; simp
      · rw [Function.update_of_ne hi]; simp [hi]
    have hnot_v : v ∉ univ.filter fun i => c₂ ∈ S i := fun h => hc₂notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot_v]
  have hE1_eq : ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 := by
    have hsplit : ∀ f : Fin k → ℕ, ∑ c : Fin k, f c = f c₁ + f c₂ + ∑ c ∈ (univ.erase c₁).erase c₂, f c := fun f => by
      rw [← add_sum_erase univ f (mem_univ c₁)]
      rw [← add_sum_erase (univ.erase c₁) f (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩)]
      ring
    rw [hsplit, hsplit]
    have hrest : ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hcnt_other c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    rw [hrest]
    have h1 : (univ.filter fun i => c₁ ∈ S' i).card + weight c₁ = load c₂ := by dsimp only [load] at heq1 ⊢; omega
    have h2 : (univ.filter fun i => c₂ ∈ S' i).card + weight c₂ = load c₁ := by dsimp only [load] at heq1 ⊢; omega
    rw [h1, h2]; dsimp only [load]; ring
  have hE2 := hmin2 S' hS'c hS'd hE1_eq
  rw [← add_sum_erase univ (fun i => ∑ c ∈ S i, pen i c) (mem_univ v),
      ← add_sum_erase univ (fun i => ∑ c ∈ S' i, pen i c) (mem_univ v)] at hE2
  have hrest2 : ∑ i ∈ univ.erase v, ∑ c ∈ S' i, pen i c = ∑ i ∈ univ.erase v, ∑ c ∈ S i, pen i c :=
    sum_congr rfl fun i hi => by dsimp only [S']; rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hrest2] at hE2
  have hv_le : ∑ c ∈ S v, pen v c ≤ ∑ c ∈ S' v, pen v c := by omega
  dsimp only [S'] at hv_le; rw [Function.update_self] at hv_le
  have hnot2 : c₂ ∉ (S v).erase c₁ := fun h => hc₂notS (mem_of_mem_erase h)
  rw [sum_insert hnot2, ← add_sum_erase (S v) (pen v) hc₁] at hv_le
  omega

/-- Generic back-to-front peeling: if every nonempty `U ⊆ univ` contains a color `c ∈ U`
that can be placed at the back of `U`, then there is a bijection `ord : Fin m ≃ Fin m`
putting each `ord t` at the back of `{ord j | j ≤ t}`. -/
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

/-- Main `k = 6, m = 6` closer for `n_4 = 2`, `3 ≤ |T| ≤ 6`, given a 1-to-1 matching `f : ↑T → Fin 6`
avoiding `H.hit`. Closes `hMcore` (`False`). -/
lemma close_k6_m6_n4_2 {L : Finset Block13} (H : D6Star L)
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
    (hT_ge3 : 3 ≤ T.card) (hT_le6 : T.card ≤ 6)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (f : ↑T → Fin 6) (hfinj : Function.Injective f) (hfav : ∀ t : ↑T, f t ∈ H.avail t.1) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' := univ.erase H.v0
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let need0 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
  obtain ⟨s₁, s₂, hs₁V', hs₂V', hs12, hs_opt⟩ := exists_two_tight V' (by omega) need0
  let need (v : Fin 13) : ℕ :=
    if v ∈ V' then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (if v = s₁ ∨ v = s₂ then 7 else 6) else 0
  let Sc (c : Fin 6) : Block13 :=
    (H.starTri c).erase H.v0 ∪ (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id
  let Sfull (c : Fin 6) : Block13 := insert H.v0 (Sc c)
  have hSc_sub : ∀ c : Fin 6, Sc c ⊆ V' := fun c v hv => by
    rcases mem_union.mp hv with h1 | h2
    · exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_univ v⟩
    · obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp h2; dsimp only [id] at hvt
      exact mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub (mem_filter.mp ht).1)).2 (h ▸ hvt), mem_univ v⟩
  have hSfull_erase : ∀ c : Fin 6, (Sfull c).erase H.v0 = Sc c := fun c => by
    have hnot : H.v0 ∉ Sc c := fun h => (mem_erase.mp (hSc_sub c h)).1 rfl
    exact erase_insert hnot
  -- Degree formula on V'
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hmem_Sc_iff : ∀ v ∈ V', ∀ c : Fin 6,
      v ∈ Sc c ↔ H.colOf v = c ∨ ∃ t : ↑T, v ∈ t.1 ∧ f t = c := fun v hv c => by
    dsimp only [Sc]; rw [mem_union, mem_biUnion]
    have hvne : v ≠ H.v0 := (mem_erase.mp hv).1
    constructor
    · rintro (h1 | ⟨t, ht, hvt⟩)
      · exact Or.inl (H.hcol_unique v hvne c (mem_erase.mp h1).2)
      · obtain ⟨htT, ⟨_, hft⟩⟩ := mem_filter.mp ht
        exact Or.inr ⟨⟨t, htT⟩, hvt, hft⟩
    · rintro (rfl | ⟨⟨t, htT⟩, hvt, hft⟩)
      · exact Or.inl (mem_erase.mpr ⟨hvne, H.hcol_mem v hvne⟩)
      · exact Or.inr ⟨t, mem_filter.mpr ⟨htT, ⟨htT, hft⟩⟩, hvt⟩
  have hstar_T_disj : ∀ v ∈ V', ∀ t : ↑T, v ∈ t.1 → H.colOf v ≠ f t := fun v hv t hvt heq => by
    have hnot : f t ∉ H.hit t.1 := (mem_sdiff.mp (hfav t)).2
    exact hnot (mem_image.mpr ⟨v, hvt, heq⟩)
  -- Define forbid, pen, and run exists_weighted_lex_schedule!
  let forbid (v : Fin 13) : Finset (Fin 6) := univ.filter fun c => v ∈ Sc c
  have hforb_card : ∀ v ∈ V', (forbid v).card = 1 + dT v := fun v hv => by
    have hvne : v ≠ H.v0 := (mem_erase.mp hv).1
    let Fblk := univ.filter fun c : Fin 6 => ∃ t : ↑T, v ∈ t.1 ∧ f t = c
    have heq : forbid v = insert (H.colOf v) Fblk := by
      ext c; simp only [forbid, Fblk, mem_filter, mem_univ, true_and, mem_insert, hmem_Sc_iff v hv c]; tauto
    have hnot : H.colOf v ∉ Fblk := by
      intro h; obtain ⟨t, hvt, hft⟩ := (mem_filter.mp h).2; exact hstar_T_disj v hv t hvt hft.symm
    have hFblk : Fblk.card = dT v := by
      refine card_bij (fun c hc => ((mem_filter.mp hc).2.choose).1) ?_ ?_ ?_
      · intro c hc; exact mem_filter.mpr ⟨(mem_filter.mp hc).2.choose.2, (mem_filter.mp hc).2.choose_spec.1⟩
      · intro c₁ h1 c₂ h2 heq'
        rw [← (mem_filter.mp h1).2.choose_spec.2, ← (mem_filter.mp h2).2.choose_spec.2]
        exact congrArg f (Subtype.ext heq')
      · intro b hb
        have hmem : f ⟨b, (mem_filter.mp hb).1⟩ ∈ Fblk :=
          mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, (mem_filter.mp hb).2, rfl⟩⟩
        exact ⟨f ⟨b, (mem_filter.mp hb).1⟩, hmem, congrArg Subtype.val (hfinj (mem_filter.mp hmem).2.choose_spec.2)⟩
    rw [heq, card_insert_of_notMem hnot, hFblk]; omega
  have hfeas : ∀ v : Fin 13, need v + (forbid v).card ≤ 6 := fun v => by
    by_cases hv : v ∈ V'
    · have h1 := hd2_formula v hv; have h2 := hforb_card v hv
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      dsimp only [need]; rw [if_pos hv]
      by_cases hd : dT v ≤ 1
      · split_ifs <;> omega
      · have : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6 := by omega
        have hfb_le : (forbid v).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
        split_ifs <;> omega
    · have h0 : need v = 0 := by dsimp only [need]; rw [if_neg hv]
      have hfb_le : (forbid v).card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
      omega
  -- Secondary penalty: 1 if v ∈ V' ∧ dT v = 1 and its unique block B_v is disjoint from Sc c!
  let pen (v : Fin 13) (c : Fin 6) : ℕ :=
    if h : v ∈ V' ∧ (T.filter fun b => v ∈ b).card = 1 then
      let Bv := (card_pos.mp (by omega : 0 < (T.filter fun b => v ∈ b).card)).choose
      if Disjoint Bv (Sc c) then 1 else 0
    else 0
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, hmin2⟩ :=
    exists_weighted_lex_schedule forbid need (fun c => (Sc c).card) pen hfeas
  have hSch_notSc : ∀ v : Fin 13, ∀ c ∈ Sch v, v ∉ Sc c := fun v c hc hvSc =>
    disjoint_left.mp (hSch_disj v) hc (mem_filter.mpr ⟨mem_univ c, hvSc⟩)
  have hload_le8 : ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 :=
    k6_m6_max_load_le_8 H hsize hlin hcov hb4 T hT_def hT_le6 (Or.inl ⟨hn4_2, hT_ge3⟩)
      f hfinj hfav s₁ s₂ hs₁V' hs₂V' hs12 hs_opt Sc (fun _ => rfl) Sch hSch_card hSch_notSc
      (fun c_hi c_lo hgap => by
        obtain ⟨R, h1, h2, h3, h4⟩ := hcut c_hi c_lo (by omega)
        exact ⟨R, h1, h2, h3, fun c hcR v hvS c' hc'nR => by
          rcases h4 c hcR v hvS c' hc'nR with h | h
          · exact Or.inl h
          · exact Or.inr (mem_filter.mp h).2⟩)
  have hsum_le46 : ∑ c : Fin 6, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ≤ 46 :=
    k6_m6_sum_le_46_of_n4_2 H hsize hlin hcov hb4 T hT_def hT_ge3 hT_le6 hn4_2
      f hfinj hfav s₁ s₂ hs₁V' hs₂V' hs12 hs_opt Sc (fun _ => rfl) Sch hSch_card
  let load (c : Fin 6) : ℕ := (univ.filter fun v => c ∈ Sch v).card + (Sc c).card
  let H8 : Finset (Fin 6) := univ.filter fun c => load c = 8
  -- Helper: |Sc c| <= 6 and |Sc c| = 2 + (if ∃ t, f t = c then |t| else 0)!
  have hSc_card_le6 : ∀ c : Fin 6, (Sc c).card ≤ 6 := fun c => by
    dsimp only [Sc]
    have h1 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    have htc : (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).card ≤ 1 := card_le_one.mpr fun t₁ h1 t₂ h2 =>
      congrArg Subtype.val (hfinj ((mem_filter.mp h1).2.choose_spec.trans (mem_filter.mp h2).2.choose_spec.symm))
    have h2 : ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id).card ≤ 4 :=
      card_biUnion_le.trans ((sum_le_sum fun t ht => hb4 t (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp ht).1)).1).1).trans
        (by rw [sum_const, smul_eq_mul]; omega))
    exact (card_union_le _ _).trans (by omega)
  have hSc_ge2 : ∀ c : Fin 6, 2 ≤ (Sc c).card := fun c => by
    have hsub : (H.starTri c).erase H.v0 ⊆ Sc c := subset_union_left
    have h1 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    exact h1 ▸ card_le_card hsub
  -- Prove no stuck nonempty subset U ⊆ univ under back-to-front peeling!
  -- CanLast U c := ∀ v ∈ A_c, ... => actually define directly via `exists_staircase_enum`!
  -- For any U ⊆ univ and c ∈ U, `CanLast U c` says:
  --   load c ≤ 7 ∨ ∃ v ∈ V', c ∈ Sch v ∧
  --     ((v = s₁ ∨ v = s₂) ∨ (∃ c' ∉ U, c' ∈ Sch v) ∨ (dT v = 1 ∧ pen v c = 0))
  let CanLast (U : Finset (Fin 6)) (c : Fin 6) : Prop :=
    load c ≤ 7 ∨ ∃ v ∈ V', c ∈ Sch v ∧
      ((v = s₁ ∨ v = s₂) ∨ (∃ c' ∉ U, c' ∈ Sch v) ∨ (dT v = 1 ∧ pen v c = 0))
  have hpeel : ∀ U : Finset (Fin 6), U.Nonempty → ∃ c ∈ U, CanLast U c := by
    intro U hUne
    by_contra hstuck
    dsimp only [CanLast] at hstuck
    push Not at hstuck
    -- Every c ∈ U has load c = 8 (hence U ⊆ H8), and every v with c ∈ Sch v has:
    --   v ∉ {s₁, s₂}, Sch v ⊆ U, and (dT v = 1 → pen v c = 1)!
    have hU_subH : U ⊆ H8 := fun c hcU => mem_filter.mpr ⟨mem_univ c, by
      have h1 := (hstuck c hcU).1; have h2 := hload_le8 c; dsimp only [load] at h1 ⊢; omega⟩
    let X : Finset (Fin 13) := V'.filter fun v => (Sch v ∩ U).Nonempty
    have hX_prop : ∀ v ∈ X, v ∉ ({s₁, s₂} : Block13) ∧ Sch v ⊆ U ∧
        (dT v = 1 → ∀ c ∈ Sch v, pen v c = 1) := by
      intro v hvX
      have hvV' : v ∈ V' := (mem_filter.mp hvX).1
      obtain ⟨c0, hc0⟩ := (mem_filter.mp hvX).2
      have hc0S : c0 ∈ Sch v := (mem_inter.mp hc0).1
      have hc0U : c0 ∈ U := (mem_inter.mp hc0).2
      have hbad := (hstuck c0 hc0U).2 v hvV' hc0S
      have hnotS : v ∉ ({s₁, s₂} : Block13) := fun h => by
        rcases mem_insert.mp h with rfl | h2
        · exact hbad.1.1 rfl
        · exact hbad.1.2 (mem_singleton.mp h2)
      have hsubU : Sch v ⊆ U := fun c' hc' => by
        by_contra hnotU; exact hbad.2.1 c' hnotU hc'
      refine ⟨hnotS, hsubU, fun hd1 c hcS => ?_⟩
      have hbadc := (hstuck c (hsubU hcS)).2 v hvV' hcS
      have hne0 : pen v c ≠ 0 := hbadc.2.2 hd1
      dsimp only [pen] at hne0 ⊢
      have hcond : v ∈ V' ∧ (T.filter fun b => v ∈ b).card = 1 := ⟨hvV', hd1⟩
      rw [dif_pos hcond] at hne0 ⊢
      split_ifs at hne0 ⊢ <;> omega
    -- Step 1: No v ∈ X can have dT v = 0 (P1)!
    have hX_dT1 : ∀ v ∈ X, dT v = 1 := by
      intro v hvX
      have hvV' : v ∈ V' := (mem_filter.mp hvX).1
      have hd2 := hd2_formula v hvV'
      have hpos : 0 < need v := by
        rw [← hSch_card v]
        obtain ⟨c0, hc0⟩ := (mem_filter.mp hvX).2
        exact card_pos.mpr ⟨c0, (mem_inter.mp hc0).1⟩
      have hd_le1 : dT v ≤ 1 := by
        dsimp only [need] at hpos; rw [if_pos hvV'] at hpos; split_ifs at hpos <;> omega
      by_contra hne1
      have hd0 : dT v = 0 := by omega
      have hq0 : q4 v = 0 := by
        have := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b : Block13 => b.card = 4) T))
        change q4 v ≤ dT v at this; omega
      have hv_notS := (hX_prop v hvX).1
      have hv_ne1 : v ≠ s₁ := fun h => hv_notS (h ▸ mem_insert_self _ _)
      have hv_ne2 : v ≠ s₂ := fun h => hv_notS (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hneedv4 : need v = 4 := by
        dsimp only [need]; rw [if_pos hvV', if_neg (fun h => h.elim hv_ne1 hv_ne2)]; omega
      have hU_ge4 : 4 ≤ U.card := by
        have hle := card_le_card (hX_prop v hvX).2.1; rw [hSch_card v, hneedv4] at hle; exact hle
      -- Meanwhile s₁ has need0 s₁ >= need0 v = 4 => need s₁ = 3, and s₁ ∉ X => Sch s₁ ⊆ univ \ U => |univ \ U| >= 3 => |U| <= 3!
      have hopt := hs_opt v hvV' hv_ne1 hv_ne2
      have hneeds1 : 3 ≤ need s₁ := by
        dsimp only [need, need0] at hopt ⊢; rw [if_pos hs₁V', if_pos (Or.inl rfl)]; omega
      have hs1_notX : s₁ ∉ X := fun h => (hX_prop s₁ h).1 (mem_insert_self _ _)
      have hs1_disj : Disjoint (Sch s₁) U := disjoint_left.mpr fun c h1 h2 =>
        hs1_notX (mem_filter.mpr ⟨hs₁V', ⟨c, mem_inter.mpr ⟨h1, h2⟩⟩⟩)
      have hs1_sub : Sch s₁ ⊆ univ \ U := fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hs1_disj hc⟩
      have hle_c := card_le_card hs1_sub
      rw [hSch_card s₁, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin] at hle_c
      omega
    -- Step 2: For every v ∈ X, its unique block B_v ∈ T satisfies:
    --   (H.hit B_v \ {H.colOf v}) ⊆ H8, disjoint from Sch v and forbid v, and |forbid v| = 2,
    --   |Sch v| + |H.hit B_v \ {H.colOf v}| = 4 => |H8| >= 4 and (univ \ H8) ⊆ forbid v!
    have hX_nonempty : X.Nonempty := by
      obtain ⟨c0, hc0U⟩ := hUne
      have hc08 : load c0 = 8 := (mem_filter.mp (hU_subH hc0U)).2
      have hbc0 := hSc_card_le6 c0
      have ha_pos : 0 < (univ.filter fun v => c0 ∈ Sch v).card := by dsimp only [load] at hc08; omega
      obtain ⟨v0, hv0⟩ := card_pos.mp ha_pos
      have hv0S : c0 ∈ Sch v0 := (mem_filter.mp hv0).2
      have hv0V' : v0 ∈ V' := by
        by_contra hnot
        have h0 : (Sch v0).card = 0 := by dsimp only [need] at hSch_card; rw [hSch_card v0, if_neg hnot]
        exact absurd hv0S (by rw [card_eq_zero.mp h0]; exact notMem_empty c0)
      exact ⟨v0, mem_filter.mpr ⟨hv0V', ⟨c0, mem_inter.mpr ⟨hv0S, hc0U⟩⟩⟩⟩
    have hX_forb_hit : ∀ v ∈ X, ∃ Bv ∈ T, v ∈ Bv ∧
        (∀ t ∈ T, v ∈ t → t = Bv) ∧
        (∀ c ∈ Sch v, Disjoint Bv (Sc c)) ∧
        (H.hit Bv).erase (H.colOf v) ⊆ H8 ∧
        univ \ H8 ⊆ forbid v := by
      intro v hvX
      have hvV' : v ∈ V' := (mem_filter.mp hvX).1
      have hd1 : dT v = 1 := hX_dT1 v hvX
      have hcond : v ∈ V' ∧ (T.filter fun b => v ∈ b).card = 1 := ⟨hvV', hd1⟩
      set Bv := (card_pos.mp (by omega : 0 < (T.filter fun b => v ∈ b).card)).choose
      have hBv_mem : Bv ∈ T.filter fun b => v ∈ b :=
        (card_pos.mp (by omega : 0 < (T.filter fun b => v ∈ b).card)).choose_spec
      have hBvT : Bv ∈ T := (mem_filter.mp hBv_mem).1
      have hvBv : v ∈ Bv := (mem_filter.mp hBv_mem).2
      have hBv_uniq : ∀ t ∈ T, v ∈ t → t = Bv := fun t ht hvt =>
        card_le_one.mp (le_of_eq hd1) t (mem_filter.mpr ⟨ht, hvt⟩) Bv hBv_mem
      have hBv_disj : ∀ c ∈ Sch v, Disjoint Bv (Sc c) := fun c hcS => by
        have hpen1 := (hX_prop v hvX).2.2 hd1 c hcS
        dsimp only [pen] at hpen1; rw [dif_pos hcond] at hpen1
        by_contra hndj; rw [if_neg hndj] at hpen1; omega
      have hhit_subH : (H.hit Bv).erase (H.colOf v) ⊆ H8 := by
        intro c' hc'
        have hc'ne : c' ≠ H.colOf v := (mem_erase.mp hc').1
        have hc'hit : c' ∈ H.hit Bv := mem_of_mem_erase hc'
        have hc'notf : c' ∉ forbid v := by
          intro hf
          have hvSc' : v ∈ Sc c' := (mem_filter.mp hf).2
          rcases (hmem_Sc_iff v hvV' c').mp hvSc' with heq | ⟨t, hvt, rfl⟩
          · exact hc'ne heq.symm
          · have htBv : t.1 = Bv := hBv_uniq t.1 t.2 hvt
            exact (mem_sdiff.mp (hfav t)).2 (htBv ▸ hc'hit)
        have hc'not_dj : ¬ Disjoint Bv (Sc c') := by
          obtain ⟨z, hzBv, hzc'⟩ := mem_image.mp hc'hit
          have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hzBv)
          have hzSc' : z ∈ Sc c' := mem_union_left _ (mem_erase.mpr ⟨hzne, hzc' ▸ H.hcol_mem z hzne⟩)
          exact not_disjoint_iff.mpr ⟨z, hzBv, hzSc'⟩
        have hc'notS : c' ∉ Sch v := fun hS => hc'not_dj (hBv_disj c' hS)
        have hpen0 : pen v c' = 0 := by
          dsimp only [pen]; rw [dif_pos hcond, if_neg hc'not_dj]
        obtain ⟨c0, hc0⟩ := (mem_filter.mp hvX).2
        have hc0S : c0 ∈ Sch v := (mem_inter.mp hc0).1
        have hc08 : load c0 = 8 := (mem_filter.mp (hU_subH (mem_inter.mp hc0).2)).2
        have hpen1 : pen v c0 = 1 := (hX_prop v hvX).2.2 hd1 c0 hc0S
        have hle := lex_swap_load_le forbid need (fun c => (Sc c).card) pen Sch hSch_card hSch_disj hcut hmin2
          v c0 c' hc0S hc'notS hc'notf (by omega)
        have hle8 := hload_le8 c'
        exact mem_filter.mpr ⟨mem_univ c', by dsimp only [load] at hc08 ⊢; omega⟩
      -- Count: forbid v (card 2), Sch v (card 2 or 1), (H.hit Bv).erase (H.colOf v) (card 2 or 3) are pairwise disjoint!
      have hforb2 : (forbid v).card = 2 := by rw [hforb_card v hvV', hd1]
      have hcol_hit : H.colOf v ∈ H.hit Bv := mem_image.mpr ⟨v, hvBv, rfl⟩
      have hhit_card : ((H.hit Bv).erase (H.colOf v)).card = Bv.card - 1 := by
        rw [card_erase_of_mem hcol_hit, H.hit_card_eq hlin Bv (hT_sub hBvT)]
      have hq4_eq : q4 v = if Bv.card = 4 then 1 else 0 := by
        dsimp only [q4]
        split_ifs with h4
        · have heq : ((T.filter fun b => b.card = 4).filter fun b => v ∈ b) = {Bv} := by
            ext b; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => hBv_uniq b h.1.1 h.2, fun hb => hb ▸ ⟨⟨hBvT, h4⟩, hvBv⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro b hb; have heq := hBv_uniq b (mem_filter.mp (mem_filter.mp hb).1).1 (mem_filter.mp hb).2
          exact h4 (heq ▸ (mem_filter.mp (mem_filter.mp hb).1).2)
      have hneed_add : (Sch v).card + ((H.hit Bv).erase (H.colOf v)).card = 4 := by
        rw [hSch_card v, hhit_card]
        have hd2 := hd2_formula v hvV'
        have hv_notS := (hX_prop v hvX).1
        have hne12 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim
          (fun e => hv_notS (e ▸ mem_insert_self _ _))
          (fun e => hv_notS (e ▸ mem_insert_of_mem (mem_singleton_self _)))
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).2
        have h4 := hb4 Bv (mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).1
        dsimp only [need]; rw [if_pos hvV', if_neg hne12]
        split_ifs at hq4_eq <;> omega
      have hdj_SH : Disjoint (Sch v) ((H.hit Bv).erase (H.colOf v)) := disjoint_left.mpr fun c hcS hch => by
        obtain ⟨z, hzBv, hzc⟩ := mem_image.mp (mem_of_mem_erase hch)
        have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hzBv)
        exact disjoint_left.mp (hBv_disj c hcS) hzBv (mem_union_left _ (mem_erase.mpr ⟨hzne, hzc ▸ H.hcol_mem z hzne⟩))
      have hdj_FH : Disjoint (forbid v) ((H.hit Bv).erase (H.colOf v)) := disjoint_left.mpr fun c hcf hch => by
        have hcne : c ≠ H.colOf v := (mem_erase.mp hch).1
        rcases (hmem_Sc_iff v hvV' c).mp (mem_filter.mp hcf).2 with heq | ⟨t, hvt, rfl⟩
        · exact hcne heq.symm
        · exact (mem_sdiff.mp (hfav t)).2 (hBv_uniq t.1 t.2 hvt ▸ mem_of_mem_erase hch)
      have hun_univ : forbid v ∪ (Sch v ∪ (H.hit Bv).erase (H.colOf v)) = univ := by
        refine eq_of_subset_of_card_le (subset_univ _) ?_
        rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨(hSch_disj v).symm, hdj_FH⟩),
            card_union_of_disjoint hdj_SH, hforb2, hneed_add, card_univ, Fintype.card_fin]
      have hcomp_sub : univ \ H8 ⊆ forbid v := fun c hc => by
        have hcnotH : c ∉ H8 := (mem_sdiff.mp hc).2
        have hcmem : c ∈ forbid v ∪ (Sch v ∪ (H.hit Bv).erase (H.colOf v)) := hun_univ.symm ▸ mem_univ c
        rcases mem_union.mp hcmem with hf | hrest
        · exact hf
        · rcases mem_union.mp hrest with hS | hh
          · exact absurd (hU_subH ((hX_prop v hvX).2.1 hS)) hcnotH
          · exact absurd (hhit_subH hh) hcnotH
      exact ⟨Bv, hBvT, hvBv, hBv_uniq, hBv_disj, hhit_subH, hcomp_sub⟩
    -- Step 3: Deduce |H8| ∈ {4, 5}, and prove |X| <= 2 with distinct blocks B_v!
    have hH8_ge4 : 4 ≤ H8.card := by
      obtain ⟨v0, hv0X⟩ := hX_nonempty
      obtain ⟨_, _, _, _, _, _, hcomp⟩ := hX_forb_hit v0 hv0X
      have hle := card_le_card hcomp
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          hforb_card v0 (mem_filter.mp hv0X).1, hX_dT1 v0 hv0X] at hle
      omega
    have hH8_le5 : H8.card ≤ 5 := by
      by_contra hgt5
      have hH6 : H8.card = 6 := by have : H8.card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp); omega
      have hHuniv : H8 = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hH6])
      have h48 : ∑ c : Fin 6, load c = 48 := by
        calc ∑ c : Fin 6, load c = ∑ _c : Fin 6, 8 := sum_congr rfl fun c _ => (mem_filter.mp (show c ∈ H8 from hHuniv.symm ▸ mem_univ c)).2
          _ = 48 := by simp
      change ∑ c : Fin 6, load c ≤ 46 at hsum_le46; omega
    -- Also prove that when |H8| = 5 (univ \ H8 = {c_lo}), c_lo CANNOT have a T-block!
    have hX_le2_and_disj : X.card ≤ 2 ∧
        (∀ v₁ ∈ X, ∀ v₂ ∈ X, v₁ ≠ v₂ → ∀ B₁ ∈ T, v₁ ∈ B₁ → ∀ B₂ ∈ T, v₂ ∈ B₂ → B₁ ≠ B₂) := by
      by_cases hH4 : H8.card = 4
      · have hcomp2 : (univ \ H8).card = 2 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hH4]
        obtain ⟨ca, cb, hcab, hcomp_eq⟩ := card_eq_two.mp hcomp2
        have hforb_eq : ∀ v ∈ X, forbid v = {ca, cb} := fun v hvX => by
          obtain ⟨_, _, _, _, _, _, hcomp⟩ := hX_forb_hit v hvX
          rw [hcomp_eq] at hcomp
          exact (eq_of_subset_of_card_le hcomp (by
            rw [card_pair hcab, hforb_card v (mem_filter.mp hvX).1, hX_dT1 v hvX])).symm
        -- Every v ∈ X has {H.colOf v, f B_v} = {ca, cb}!
        have hsplit : ∀ v ∈ X, (H.colOf v = ca ∧ ∃ t : ↑T, v ∈ t.1 ∧ f t = cb) ∨
            (H.colOf v = cb ∧ ∃ t : ↑T, v ∈ t.1 ∧ f t = ca) := fun v hvX => by
          have hvV' : v ∈ V' := (mem_filter.mp hvX).1
          have hfeq := hforb_eq v hvX
          have hca : v ∈ Sc ca := (mem_filter.mp (show ca ∈ forbid v from hfeq.symm ▸ mem_insert_self ca {cb})).2
          have hcb : v ∈ Sc cb := (mem_filter.mp (show cb ∈ forbid v from hfeq.symm ▸ mem_insert_of_mem (mem_singleton_self cb))).2
          rcases (hmem_Sc_iff v hvV' ca).mp hca with h1 | ⟨ta, h1, h1f⟩
          · rcases (hmem_Sc_iff v hvV' cb).mp hcb with h2 | ⟨tb, h2, h2f⟩
            · exact absurd (h1.symm.trans h2) hcab
            · exact Or.inl ⟨h1, tb, h2, h2f⟩
          · rcases (hmem_Sc_iff v hvV' cb).mp hcb with h2 | ⟨tb, h2, h2f⟩
            · exact Or.inr ⟨h2, ta, h1, h1f⟩
            · obtain ⟨Bv, _, _, huniq, _, _, _⟩ := hX_forb_hit v hvX
              have hta := huniq ta.1 ta.2 h1; have htb := huniq tb.1 tb.2 h2
              have : ta = tb := Subtype.ext (hta.trans htb.symm)
              exact absurd (h1f.symm.trans (this ▸ h2f)) hcab
        -- At most 1 vertex in each branch by linearity!
        let Xa := X.filter fun v => H.colOf v = ca
        let Xb := X.filter fun v => H.colOf v = cb
        have hXa_le1 : Xa.card ≤ 1 := card_le_one.mpr fun v₁ h1 v₂ h2 => by
          by_contra hne
          have h1X := (mem_filter.mp h1).1; have h2X := (mem_filter.mp h2).1
          have hc1 := (mem_filter.mp h1).2; have hc2 := (mem_filter.mp h2).2
          rcases hsplit v₁ h1X with ⟨_, t1, hv1t, hft1⟩ | ⟨hcb1, _⟩
          · rcases hsplit v₂ h2X with ⟨_, t2, hv2t, hft2⟩ | ⟨hcb2, _⟩
            · have ht12 : t1 = t2 := hfinj (hft1.trans hft2.symm)
              have hsub : ({v₁, v₂} : Block13) ⊆ H.starTri ca ∩ t1.1 :=
                insert_subset (mem_inter.mpr ⟨hc1 ▸ H.hcol_mem v₁ (mem_erase.mp (mem_filter.mp h1X).1).1, hv1t⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc2 ▸ H.hcol_mem v₂ (mem_erase.mp (mem_filter.mp h2X).1).1, ht12 ▸ hv2t⟩))
              have hne_b : H.starTri ca ≠ t1.1 := fun h => (mem_filter.mp (hT_sub t1.2)).2 (h ▸ H.hstar_v0 ca)
              have hc := (card_le_card hsub).trans (hlin (H.starTri ca) (mem_filter.mp (H.hstar_mem ca)).1
                t1.1 (mem_filter.mp (mem_filter.mp (hT_sub t1.2)).1).1 hne_b)
              rw [card_pair hne] at hc; omega
            · exact hcab (hc2.symm.trans hcb2)
          · exact hcab (hc1.symm.trans hcb1)
        have hXb_le1 : Xb.card ≤ 1 := card_le_one.mpr fun v₁ h1 v₂ h2 => by
          by_contra hne
          have h1X := (mem_filter.mp h1).1; have h2X := (mem_filter.mp h2).1
          have hc1 := (mem_filter.mp h1).2; have hc2 := (mem_filter.mp h2).2
          rcases hsplit v₁ h1X with ⟨hca1, _⟩ | ⟨_, t1, hv1t, hft1⟩
          · exact hcab (hca1.symm.trans hc1)
          · rcases hsplit v₂ h2X with ⟨hca2, _⟩ | ⟨_, t2, hv2t, hft2⟩
            · exact hcab (hca2.symm.trans hc2)
            · have ht12 : t1 = t2 := hfinj (hft1.trans hft2.symm)
              have hsub : ({v₁, v₂} : Block13) ⊆ H.starTri cb ∩ t1.1 :=
                insert_subset (mem_inter.mpr ⟨hc1 ▸ H.hcol_mem v₁ (mem_erase.mp (mem_filter.mp h1X).1).1, hv1t⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc2 ▸ H.hcol_mem v₂ (mem_erase.mp (mem_filter.mp h2X).1).1, ht12 ▸ hv2t⟩))
              have hne_b : H.starTri cb ≠ t1.1 := fun h => (mem_filter.mp (hT_sub t1.2)).2 (h ▸ H.hstar_v0 cb)
              have hc := (card_le_card hsub).trans (hlin (H.starTri cb) (mem_filter.mp (H.hstar_mem cb)).1
                t1.1 (mem_filter.mp (mem_filter.mp (hT_sub t1.2)).1).1 hne_b)
              rw [card_pair hne] at hc; omega
        have hX_sub : X ⊆ Xa ∪ Xb := fun v hv => by
          rcases hsplit v hv with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨hv, h1⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
        refine ⟨(card_le_card hX_sub).trans ((card_union_le _ _).trans (by omega)), ?_⟩
        intro v₁ h1 v₂ h2 hne B₁ hB1 hv1B1 B₂ hB2 hv2B2 heqB
        subst heqB
        rcases hsplit v₁ h1 with ⟨hca1, t1, hv1t, hft1⟩ | ⟨hcb1, t1, hv1t, hft1⟩
        · rcases hsplit v₂ h2 with ⟨hca2, _, _, _⟩ | ⟨hcb2, t2, hv2t, hft2⟩
          · exact hne (card_le_one.mp hXa_le1 v₁ (mem_filter.mpr ⟨h1, hca1⟩) v₂ (mem_filter.mpr ⟨h2, hca2⟩))
          · obtain ⟨_, _, _, huniq1, _, _, _⟩ := hX_forb_hit v₁ h1
            obtain ⟨_, _, _, huniq2, _, _, _⟩ := hX_forb_hit v₂ h2
            have heq1 : t1.1 = B₁ := (huniq1 t1.1 t1.2 hv1t).trans (huniq1 B₁ hB1 hv1B1).symm
            have heq2 : t2.1 = B₁ := (huniq2 t2.1 t2.2 hv2t).trans (huniq2 B₁ hB2 hv2B2).symm
            have : t1 = t2 := Subtype.ext (heq1.trans heq2.symm)
            exact hcab (hft2.symm.trans (this ▸ hft1))
        · rcases hsplit v₂ h2 with ⟨hca2, t2, hv2t, hft2⟩ | ⟨hcb2, _, _, _⟩
          · obtain ⟨_, _, _, huniq1, _, _, _⟩ := hX_forb_hit v₁ h1
            obtain ⟨_, _, _, huniq2, _, _, _⟩ := hX_forb_hit v₂ h2
            have heq1 : t1.1 = B₁ := (huniq1 t1.1 t1.2 hv1t).trans (huniq1 B₁ hB1 hv1B1).symm
            have heq2 : t2.1 = B₁ := (huniq2 t2.1 t2.2 hv2t).trans (huniq2 B₁ hB2 hv2B2).symm
            have : t1 = t2 := Subtype.ext (heq1.trans heq2.symm)
            exact hcab (hft1.symm.trans (this ▸ hft2))
          · exact hne (card_le_one.mp hXb_le1 v₁ (mem_filter.mpr ⟨h1, hcb1⟩) v₂ (mem_filter.mpr ⟨h2, hcb2⟩))
      · -- |H8| = 5: univ \ H8 = {c_lo}, load c_lo <= 6!
        have hH5 : H8.card = 5 := by omega
        have hcomp1 : (univ \ H8).card = 1 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hH5]
        obtain ⟨c_lo, hclo_eq⟩ := card_eq_one.mp hcomp1
        have hclo_notH : c_lo ∉ H8 := (mem_sdiff.mp (hclo_eq ▸ mem_singleton_self c_lo)).2
        have hH_eq : H8 = univ.erase c_lo := eq_of_subset_of_card_le
          (fun c hc => mem_erase.mpr ⟨fun h => hclo_notH (h ▸ hc), mem_univ c⟩)
          (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hH5])
        have hsum_H : ∑ c ∈ H8, load c = 40 := by
          calc ∑ c ∈ H8, load c = ∑ _c ∈ H8, 8 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
            _ = 40 := by rw [sum_const, smul_eq_mul, hH5]
        have hlo_le6 : load c_lo ≤ 6 := by
          have hs := add_sum_erase univ load (mem_univ c_lo)
          rw [← hH_eq, hsum_H] at hs; change ∑ c : Fin 6, load c ≤ 46 at hsum_le46; omega
        -- Prove c_lo has NO T-block!
        have hno_tlo : ∀ t : ↑T, f t ≠ c_lo := by
          intro t_lo hftlo
          have hSc_lo_eq : Sc c_lo = (H.starTri c_lo).erase H.v0 ∪ t_lo.1 := by
            dsimp only [Sc]; congr 1
            have heq : (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c_lo) = {t_lo.1} := by
              ext t; simp only [mem_filter, mem_singleton]
              exact ⟨fun ⟨_, _, hft⟩ => congrArg Subtype.val (hfinj (hft.trans hftlo.symm)),
                fun ht => ht ▸ ⟨t_lo.2, t_lo.2, hftlo⟩⟩
            rw [heq, singleton_biUnion]; rfl
          have hdj_lo : Disjoint ((H.starTri c_lo).erase H.v0) t_lo.1 := disjoint_left.mpr fun v h1 h2 => by
            have hnot : f t_lo ∉ H.hit t_lo.1 := (mem_sdiff.mp (hfav t_lo)).2
            rw [hftlo] at hnot
            exact hnot (mem_image.mpr ⟨v, h2, H.hcol_unique v (mem_erase.mp h1).1 c_lo (mem_erase.mp h1).2⟩)
          have hbc_lo : (Sc c_lo).card = 2 + t_lo.1.card := by
            rw [hSc_lo_eq, card_union_of_disjoint hdj_lo, card_erase_of_mem (H.hstar_v0 c_lo), H.hstar_card c_lo]
          have htlo3 : 3 ≤ t_lo.1.card := (mem_filter.mp (mem_filter.mp (hT_sub t_lo.2)).1).2
          have halo_le1 : (univ.filter fun v => c_lo ∈ Sch v).card ≤ 1 := by
            dsimp only [load] at hlo_le6; omega
          -- Every v ∈ V' \ Sc c_lo with c_lo ∉ Sch v has Sch v = ∅ (hence need v = 0)!
          have hzero_out : ∀ v ∈ V', v ∉ Sc c_lo → c_lo ∉ Sch v → need v = 0 := fun v hvV' hvnot hclonot => by
            rw [← hSch_card v, card_eq_zero, eq_empty_iff_forall_notMem]
            intro c hcS
            have hcne : c ≠ c_lo := fun h => hclonot (h ▸ hcS)
            have hcH : c ∈ H8 := hH_eq.symm ▸ mem_erase.mpr ⟨hcne, mem_univ c⟩
            have hc8 : load c = 8 := (mem_filter.mp hcH).2
            obtain ⟨R, hcR, hclonR, _, hRc⟩ := hcut c c_lo (by change load c_lo + 2 ≤ load c; omega)
            rcases hRc c hcR v hcS c_lo hclonR with h1 | h2
            · exact hclonot h1
            · exact hvnot (mem_filter.mp h2).2
          -- Total load = ∑_{c : Fin 6} load c = 40 + load c_lo >= 45!
          have hsum_ge45 : 45 ≤ ∑ c : Fin 6, load c := by
            have hs := add_sum_erase univ load (mem_univ c_lo)
            rw [← hH_eq, hsum_H] at hs; dsimp only [load] at hs ⊢; omega
          -- Compute ∑_c load c = ∑_{v ∈ V'} need v + (12 + 3*T.card + 2) <= ∑_{v ∈ V'} need v + 32!
          have hsum_A : ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', need v := by
            calc ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card
                = ∑ c : Fin 6, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
              _ = ∑ v : Fin 13, ∑ c : Fin 6, if c ∈ Sch v then 1 else 0 := sum_comm
              _ = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by rw [← card_filter]; simp
              _ = ∑ v ∈ V', need v := by
                  rw [← sum_subset (subset_univ V') fun v _ hv => by rw [hSch_card v]; dsimp only [need]; rw [if_neg hv]]
                  exact sum_congr rfl fun v _ => hSch_card v
          have hsum_B : ∑ c : Fin 6, (Sc c).card = 12 + (3 * T.card + 2) := by
            have hpt : ∀ c : Fin 6, (Sc c).card = 2 + ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card := fun c => by
              dsimp only [Sc]
              have hdj : Disjoint ((H.starTri c).erase H.v0) ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id) :=
                disjoint_left.mpr fun v h1 h2 => by
                  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp h2; obtain ⟨htT, _, hfc⟩ := mem_filter.mp ht
                  have hnot : f ⟨t, htT⟩ ∉ H.hit t := (mem_sdiff.mp (hfav ⟨t, htT⟩)).2
                  rw [hfc] at hnot
                  exact hnot (mem_image.mpr ⟨v, hvt, H.hcol_unique v (mem_erase.mp h1).1 c (mem_erase.mp h1).2⟩)
              rw [card_union_of_disjoint hdj, card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
              congr 1
              exact card_biUnion fun t₁ h1 t₂ h2 hne =>
                absurd (congrArg Subtype.val (hfinj ((mem_filter.mp h1).2.choose_spec.trans (mem_filter.mp h2).2.choose_spec.symm))) hne
            calc ∑ c : Fin 6, (Sc c).card
                = 12 + ∑ c : Fin 6, ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card := by
                    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
              _ = 12 + ∑ t ∈ T, t.card := by
                    congr 1
                    calc ∑ c : Fin 6, ∑ t ∈ T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c, t.card
                        = ∑ c : Fin 6, ∑ t ∈ T, if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0 := sum_congr rfl fun c _ => by rw [sum_filter]
                      _ = ∑ t ∈ T, ∑ c : Fin 6, if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0 := sum_comm
                      _ = ∑ t ∈ T, t.card := sum_congr rfl fun t ht => by
                          have heq : ∑ c : Fin 6, (if ∃ ht : t ∈ T, f ⟨t, ht⟩ = c then t.card else 0) =
                              ∑ c : Fin 6, (if f ⟨t, ht⟩ = c then t.card else 0) :=
                            sum_congr rfl fun c _ => by congr 1; exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨ht, h⟩⟩
                          rw [heq, sum_ite_eq univ (f ⟨t, ht⟩), if_pos (mem_univ _)]
              _ = 12 + (3 * T.card + 2) := by
                    congr 1
                    have h1 := sum_deg_eq_cards H hb4 T hT_sub; rw [hn4_2] at h1
                    calc ∑ t ∈ T, t.card = ∑ t ∈ T, ∑ v ∈ V', if v ∈ t then 1 else 0 := sum_congr rfl fun t ht => by
                          rw [← card_filter]; congr 1; ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
                          exact ⟨fun h => ⟨fun heq => (mem_filter.mp (hT_sub ht)).2 (heq ▸ h), h⟩, fun h => h.2⟩
                      _ = ∑ v ∈ V', (T.filter fun t => v ∈ t).card := by rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← card_filter]
                      _ = 3 * T.card + 2 := h1
          have hneed_ge : 45 ≤ ∑ v ∈ V', need v + (12 + (3 * T.card + 2)) := by
            have heq : ∑ c : Fin 6, load c = ∑ v ∈ V', need v + (12 + (3 * T.card + 2)) := by
              dsimp only [load]; rw [sum_add_distrib, hsum_A, hsum_B]
            omega
          -- Split on t_lo.1.card = 4 vs t_lo.1.card = 3!
          by_cases htlo4 : t_lo.1.card = 4
          · -- a(c_lo) = 0, so ALL v with need v > 0 are in Sc c_lo = P_{c_lo} ∪ t_lo!
            have ha0 : (univ.filter fun v => c_lo ∈ Sch v).card = 0 := by dsimp only [load] at hlo_le6; omega
            have hneed_le12 : ∑ v ∈ V', need v ≤ 12 := by
              have hclonot_all : ∀ v : Fin 13, c_lo ∉ Sch v := fun v h => by
                have hm : v ∈ univ.filter (fun v => c_lo ∈ Sch v) := mem_filter.mpr ⟨mem_univ v, h⟩
                rw [card_eq_zero.mp ha0] at hm; exact notMem_empty v hm
              have hsub : ∑ v ∈ V', need v = ∑ v ∈ Sc c_lo, need v := (sum_subset (hSc_sub c_lo) fun v hvV' hvnot =>
                hzero_out v hvV' hvnot (hclonot_all v)).symm
              rw [hsub, hSc_lo_eq, sum_union hdj_lo]
              have h1 : ∑ v ∈ (H.starTri c_lo).erase H.v0, need v ≤ 8 := by
                calc ∑ v ∈ (H.starTri c_lo).erase H.v0, need v
                    ≤ ∑ _v ∈ (H.starTri c_lo).erase H.v0, 4 := sum_le_sum fun v hv => by
                        have hvV' : v ∈ V' := mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ v⟩
                        have := hd2_formula v hvV'; dsimp only [need]; rw [if_pos hvV']; split_ifs <;> omega
                  _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (H.hstar_v0 c_lo), H.hstar_card c_lo]
              have h2 : ∑ v ∈ t_lo.1, need v ≤ 4 := by
                calc ∑ v ∈ t_lo.1, need v
                    ≤ ∑ _v ∈ t_lo.1, 1 := sum_le_sum fun v hv => by
                        have hvV' : v ∈ V' := hSc_sub c_lo (hSc_lo_eq.symm ▸ mem_union_right _ hv)
                        have hd1 : 1 ≤ dT v := card_pos.mpr ⟨t_lo.1, mem_filter.mpr ⟨t_lo.2, hv⟩⟩
                        have hq1 : 1 ≤ q4 v := card_pos.mpr ⟨t_lo.1, mem_filter.mpr ⟨mem_filter.mpr ⟨t_lo.2, htlo4⟩, hv⟩⟩
                        have := hd2_formula v hvV'; dsimp only [need]; rw [if_pos hvV']; split_ifs <;> omega
                  _ = 4 := by rw [sum_const, smul_eq_mul, htlo4, mul_one]
              omega
            omega
          · -- t_lo.1.card = 3: let Q_top = (H.starTri c_lo).erase v0 ∪ (univ.filter (c_lo ∈ Sch ·)) (card <= 3),
            -- and Q_low = t_lo.1.filter (dT · = 1)!
            have htlo_eq3 : t_lo.1.card = 3 := by
              have := hb4 t_lo.1 (mem_filter.mp (mem_filter.mp (hT_sub t_lo.2)).1).1; omega
            let Alo := V'.filter fun v => c_lo ∈ Sch v
            have hAlo_le1 : Alo.card ≤ 1 := (card_le_card (filter_subset_filter _ (subset_univ V'))).trans halo_le1
            let Qtop := (H.starTri c_lo).erase H.v0 ∪ Alo
            have hQtop_le3 : Qtop.card ≤ 3 := (card_union_le _ _).trans (by
              rw [card_erase_of_mem (H.hstar_v0 c_lo), H.hstar_card c_lo]; omega)
            have hQtop_sub : Qtop ⊆ V' := union_subset (fun v hv => mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ v⟩) (filter_subset _ _)
            let Qlow := t_lo.1.filter fun v => dT v = 1
            have hQlow_sub : Qlow ⊆ V' := fun v hv => hSc_sub c_lo (hSc_lo_eq.symm ▸ mem_union_right _ (mem_filter.mp hv).1)
            have hdj_QL : Disjoint Qtop Qlow := disjoint_left.mpr fun v h1 h2 => by
              have hvt : v ∈ t_lo.1 := (mem_filter.mp h2).1
              rcases mem_union.mp h1 with hst | ha
              · exact disjoint_left.mp hdj_lo hst hvt
              · exact hSch_notSc v c_lo (mem_filter.mp ha).2 (hSc_lo_eq.symm ▸ mem_union_right _ hvt)
            -- Every v ∈ V' \ (Qtop ∪ Qlow) has need v = 0!
            have hzero_rest : ∀ v ∈ V', v ∉ Qtop ∪ Qlow → need v = 0 := fun v hvV' hnot => by
              by_cases hvt : v ∈ t_lo.1
              · have hdge1 : 1 ≤ dT v := card_pos.mpr ⟨t_lo.1, mem_filter.mpr ⟨t_lo.2, hvt⟩⟩
                have hdne1 : dT v ≠ 1 := fun h1 => hnot (mem_union_right _ (mem_filter.mpr ⟨hvt, h1⟩))
                have := hd2_formula v hvV'; dsimp only [need]; rw [if_pos hvV']; split_ifs <;> omega
              · have hvnotSc : v ∉ Sc c_lo := fun h => by
                  rw [hSc_lo_eq] at h; rcases mem_union.mp h with h1 | h2
                  · exact hnot (mem_union_left _ (mem_union_left _ h1))
                  · exact hvt h2
                have hclonot : c_lo ∉ Sch v := fun h => hnot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvV', h⟩)))
                exact hzero_out v hvV' hvnotSc hclonot
            -- If T.card = 3: ∑ need <= 3*4 + 3*2 = 18 => Sum <= 23 + 18 = 41 < 45!
            by_cases hT3 : T.card = 3
            · have hsum_le18 : ∑ v ∈ V', need v ≤ 18 := by
                rw [← sum_subset (union_subset hQtop_sub hQlow_sub) hzero_rest, sum_union hdj_QL]
                have h1 : ∑ v ∈ Qtop, need v ≤ 12 := by
                  calc ∑ v ∈ Qtop, need v ≤ ∑ _v ∈ Qtop, 4 := sum_le_sum fun v hv => by
                        have := hd2_formula v (hQtop_sub hv); dsimp only [need]; rw [if_pos (hQtop_sub hv)]; split_ifs <;> omega
                    _ = 4 * Qtop.card := by rw [sum_const, smul_eq_mul, mul_comm]
                    _ ≤ 12 := by omega
                have h2 : ∑ v ∈ Qlow, need v ≤ 6 := by
                  have hQl3 : Qlow.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq htlo_eq3)
                  calc ∑ v ∈ Qlow, need v ≤ ∑ _v ∈ Qlow, 2 := sum_le_sum fun v hv => by
                        have hd1 := (mem_filter.mp hv).2; have := hd2_formula v (hQlow_sub hv)
                        dsimp only [need]; rw [if_pos (hQlow_sub hv)]; split_ifs <;> omega
                    _ = 2 * Qlow.card := by rw [sum_const, smul_eq_mul, mul_comm]
                    _ ≤ 6 := by omega
                omega
              omega
            · -- T.card >= 4: apply card_P1_le_4 to T' = T.erase t_lo (n_4 = 2, |T'| >= 3)!
              have hT4 : 4 ≤ T.card := by omega
              let T' := T.erase t_lo.1
              have hT'_sub : T' ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := (erase_subset _ _).trans hT_sub
              have hT'_n4 : (T'.filter fun b => b.card = 4).card = 2 := by
                have heq : T'.filter (fun b => b.card = 4) = T.filter fun b => b.card = 4 := by
                  ext b; simp only [T', mem_filter, mem_erase]
                  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun heq => by rw [heq] at h2; omega, h1⟩, h2⟩⟩
                rw [heq, hn4_2]
              have hT'_ge3 : 3 ≤ T'.card := by rw [card_erase_of_mem t_lo.2]; omega
              have hP1'_le4 := card_P1_le_4 H hlin T' hT'_sub (Or.inl ⟨hT'_n4, hT'_ge3⟩)
              let P1 := V'.filter fun v => dT v = 0
              have hP1_sub : P1 ⊆ Qtop := fun v hv => by
                by_contra hnot
                have hnz : need v ≠ 0 := by
                  have hvV' := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
                  have hq0 : q4 v = 0 := by
                    have := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b : Block13 => b.card = 4) T))
                    change q4 v ≤ dT v at this; omega
                  have := hd2_formula v hvV'; dsimp only [need]; rw [if_pos hvV']; split_ifs <;> omega
                exact hnz (hzero_rest v (mem_filter.mp hv).1 (fun h => by
                  rcases mem_union.mp h with h1 | h2
                  · exact hnot h1
                  · have := (mem_filter.mp hv).2; have := (mem_filter.mp h2).2; omega))
              have hP1Q_sub : P1 ∪ Qlow ⊆ V'.filter fun v => (T'.filter fun b => v ∈ b).card = 0 := by
                intro v hv
                rcases mem_union.mp hv with h1 | h2
                · refine mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_⟩
                  have hle : (T'.filter fun b => v ∈ b).card ≤ dT v := card_le_card (filter_subset_filter _ (erase_subset _ _))
                  have := (mem_filter.mp h1).2; omega
                · refine mem_filter.mpr ⟨hQlow_sub h2, ?_⟩
                  have hvt : v ∈ t_lo.1 := (mem_filter.mp h2).1
                  have hd1 : dT v = 1 := (mem_filter.mp h2).2
                  rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro b hb
                  have hbT : b ∈ T := mem_of_mem_erase (mem_filter.mp hb).1
                  have hbne : b ≠ t_lo.1 := (mem_erase.mp (mem_filter.mp hb).1).1
                  have hvb : v ∈ b := (mem_filter.mp hb).2
                  have hsub2 : ({b, t_lo.1} : Finset Block13) ⊆ T.filter fun t => v ∈ t :=
                    insert_subset (mem_filter.mpr ⟨hbT, hvb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨t_lo.2, hvt⟩))
                  have := card_le_card hsub2; rw [card_pair hbne] at this; change 2 ≤ dT v at this; omega
              have hdj_P1Q : Disjoint P1 Qlow := hdj_QL.mono_left hP1_sub
              have hP1Q_le4 : P1.card + Qlow.card ≤ 4 := by
                rw [← card_union_of_disjoint hdj_P1Q]; exact (card_le_card hP1Q_sub).trans hP1'_le4
              -- Bound ∑ need0 <= 2*Qtop.card + 2*(P1.card + Qlow.card) <= 14!
              have hsum_need0_le14 : ∑ v ∈ Qtop ∪ Qlow, need0 v ≤ 14 := by
                rw [sum_union hdj_QL]
                have h1 : ∑ v ∈ Qtop, need0 v ≤ 2 * Qtop.card + 2 * P1.card := by
                  have hpt : ∀ v ∈ Qtop, need0 v ≤ 2 + if v ∈ P1 then 2 else 0 := fun v hv => by
                    have := hd2_formula v (hQtop_sub hv); dsimp only [need0, P1]
                    split_ifs with h
                    · omega
                    · have hne0 : dT v ≠ 0 := fun h0 => h (mem_filter.mpr ⟨hQtop_sub hv, h0⟩)
                      omega
                  calc ∑ v ∈ Qtop, need0 v ≤ ∑ v ∈ Qtop, (2 + if v ∈ P1 then 2 else 0) := sum_le_sum hpt
                    _ = 2 * Qtop.card + 2 * (Qtop.filter fun v => v ∈ P1).card := by
                        rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
                    _ = 2 * Qtop.card + 2 * P1.card := by
                        congr 2; exact congrArg card (by ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hP1_sub h)
                have h2 : ∑ v ∈ Qlow, need0 v ≤ 2 * Qlow.card := by
                  calc ∑ v ∈ Qlow, need0 v ≤ ∑ _v ∈ Qlow, 2 := sum_le_sum fun v hv => by
                        have := hd2_formula v (hQlow_sub hv); have := (mem_filter.mp hv).2; dsimp only [need0]; omega
                    _ = 2 * Qlow.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              -- Subtract s₁, s₂! If (Qtop ∪ Qlow).card <= 2 then ∑ need <= 4*2 = 8!
              -- Otherwise, either both s₁, s₂ ∈ Qtop ∪ Qlow (saving 2 if need0 >= 1) -> wait:
              -- even simpler: if |{v ∈ Qtop ∪ Qlow | need0 v >= 1}| >= 2, then s₁, s₂ both have need0 >= 1
              -- (by hs_opt) and both are in Qtop ∪ Qlow (Wait: if s₁ ∉ Qtop ∪ Qlow then need s₁ = 0, so need0 s₁ <= 1;
              -- then if ANY v ∈ Qtop ∪ Qlow has need0 v >= 2, hs_opt forces need0 s₁ >= 2 => need s₁ >= 1 => s₁ ∈ Qtop ∪ Qlow!).
              have hsum_need_le12 : ∑ v ∈ V', need v ≤ 12 := by
                rw [← sum_subset (union_subset hQtop_sub hQlow_sub) hzero_rest]
                by_cases hboth : s₁ ∈ Qtop ∪ Qlow ∧ s₂ ∈ Qtop ∪ Qlow ∧ 1 ≤ need0 s₁ ∧ 1 ≤ need0 s₂
                · obtain ⟨h1m, h2m, h1p, h2p⟩ := hboth
                  have hpt : ∀ v ∈ Qtop ∪ Qlow, need v + (if v = s₁ ∨ v = s₂ then 1 else 0) ≤ need0 v := fun v hv => by
                    have hvV' := (union_subset hQtop_sub hQlow_sub) hv
                    dsimp only [need, need0] at h1p h2p ⊢; rw [if_pos hvV']; split_ifs with h
                    · rcases h with rfl | rfl <;> omega
                    · omega
                  have hs := sum_le_sum hpt
                  rw [sum_add_distrib, ← card_filter] at hs
                  have heq : ((Qtop ∪ Qlow).filter fun v => v = s₁ ∨ v = s₂) = {s₁, s₂} := by
                    ext v; simp only [mem_filter, mem_insert, mem_singleton]
                    exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ h1m) (fun e => e ▸ h2m), h⟩⟩
                  rw [heq, card_pair hs12] at hs; omega
                · -- At least one of s₁, s₂ has need0 <= 1 (or is outside Qtop ∪ Qlow => need = 0 => need0 <= 1)!
                  have hle1 : need0 s₁ ≤ 1 ∨ need0 s₂ ≤ 1 := by
                    by_contra hnot; push Not at hnot
                    have h1m : s₁ ∈ Qtop ∪ Qlow := by
                      by_contra hno
                      have hz := hzero_rest s₁ hs₁V' hno
                      dsimp only [need, need0] at hz hnot; rw [if_pos hs₁V', if_pos (Or.inl rfl)] at hz; omega
                    have h2m : s₂ ∈ Qtop ∪ Qlow := by
                      by_contra hno
                      have hz := hzero_rest s₂ hs₂V' hno
                      dsimp only [need, need0] at hz hnot; rw [if_pos hs₂V', if_pos (Or.inr rfl)] at hz; omega
                    exact hboth ⟨h1m, h2m, by omega, by omega⟩
                  -- By hs_opt, every v ∈ (Qtop ∪ Qlow) \ {s₁, s₂} has need0 v <= 1!
                  -- And |(Qtop ∪ Qlow)| <= 3 + 3 = 6! Wait: at most 1 of {s₁, s₂} has need0 <= 4 (need <= 3), rest have need <= 1 => 3 + 5 = 8 <= 12!
                  have hpt : ∀ v ∈ Qtop ∪ Qlow, need v ≤ if v = s₁ ∨ v = s₂ then 3 else 1 := fun v hv => by
                    have hvV' := (union_subset hQtop_sub hQlow_sub) hv
                    split_ifs with h
                    · have := hd2_formula v hvV'; dsimp only [need]; rw [if_pos hvV', if_pos h]; omega
                    · push Not at h
                      have hopt := hs_opt v hvV' h.1 h.2
                      dsimp only [need, need0] at hle1 hopt ⊢; rw [if_pos hvV', if_neg (fun e => e.elim h.1 h.2)]
                      rcases hle1 with h1 | h2 <;> omega
                  calc ∑ v ∈ Qtop ∪ Qlow, need v
                      ≤ ∑ v ∈ Qtop ∪ Qlow, (if v = s₁ ∨ v = s₂ then 3 else 1) := sum_le_sum hpt
                    _ = ∑ v ∈ Qtop ∪ Qlow, (1 + if v = s₁ ∨ v = s₂ then 2 else 0) :=
                        sum_congr rfl fun v _ => by split_ifs <;> omega
                    _ = (Qtop ∪ Qlow).card + 2 * ((Qtop ∪ Qlow).filter fun v => v = s₁ ∨ v = s₂).card := by
                        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
                    _ ≤ 6 + 2 * 2 := by
                        have hc1 : (Qtop ∪ Qlow).card ≤ 6 := (card_union_le _ _).trans (by
                          have : Qlow.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq htlo_eq3); omega)
                        have hc2 : ((Qtop ∪ Qlow).filter fun v => v = s₁ ∨ v = s₂).card ≤ 2 :=
                          (card_le_card (show _ ⊆ ({s₁, s₂} : Block13) from fun v hv => by
                            rcases (mem_filter.mp hv).2 with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _))).trans (card_insert_le _ _)
                        omega
                    _ = 10 := by norm_num
                    _ ≤ 12 := by omega
              omega
        -- Now c_lo has NO T-block, so Sc c_lo = (H.starTri c_lo).erase v0 (card 2)!
        have hSc_lo_eq : Sc c_lo = (H.starTri c_lo).erase H.v0 := by
          dsimp only [Sc]
          have hemp : (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c_lo) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro t ht
            obtain ⟨htT, _, hft⟩ := mem_filter.mp ht; exact hno_tlo ⟨t, htT⟩ hft
          rw [hemp, biUnion_empty, union_empty]
        have hX_sub_lo : X ⊆ (H.starTri c_lo).erase H.v0 := fun v hvX => by
          obtain ⟨_, _, _, _, _, _, hcomp⟩ := hX_forb_hit v hvX
          have hc_in : c_lo ∈ forbid v := hcomp (hclo_eq.symm ▸ mem_singleton_self c_lo)
          exact hSc_lo_eq ▸ (mem_filter.mp hc_in).2
        have hX_le2 : X.card ≤ 2 := (card_le_card hX_sub_lo).trans (by
          rw [card_erase_of_mem (H.hstar_v0 c_lo), H.hstar_card c_lo])
        refine ⟨hX_le2, fun v₁ h1 v₂ h2 hne B₁ hB1 hv1B1 B₂ hB2 hv2B2 heqB => ?_⟩
        subst heqB
        have hsub : ({v₁, v₂} : Block13) ⊆ H.starTri c_lo ∩ B₁ :=
          insert_subset (mem_inter.mpr ⟨(mem_erase.mp (hX_sub_lo h1)).2, hv1B1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp (hX_sub_lo h2)).2, hv2B2⟩))
        have hne_b : H.starTri c_lo ≠ B₁ := fun h => (mem_filter.mp (hT_sub hB1)).2 (h ▸ H.hstar_v0 c_lo)
        have hc := (card_le_card hsub).trans (hlin (H.starTri c_lo) (mem_filter.mp (H.hstar_mem c_lo)).1
          B₁ (mem_filter.mp (mem_filter.mp (hT_sub hB1)).1).1 hne_b)
        rw [card_pair hne] at hc; omega
    -- Step 4: Kill U from |X| <= 2 and distinct blocks B_v!
    obtain ⟨hX_le2, hX_disjB⟩ := hX_le2_and_disj
    have hsum_U_eq : ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ X, need v := by
      calc ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card
          = ∑ c ∈ U, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
        _ = ∑ v : Fin 13, ∑ c ∈ U, if c ∈ Sch v then 1 else 0 := sum_comm
        _ = ∑ v : Fin 13, (Sch v ∩ U).card := sum_congr rfl fun v _ => by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ X, (Sch v ∩ U).card := (sum_subset (subset_univ X) fun v _ hv => by
            by_cases hvV' : v ∈ V'
            · rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
              exact fun hne => hv (mem_filter.mpr ⟨hvV', hne⟩)
            · have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need]; rw [if_neg hvV']
              rw [card_eq_zero.mp h0, empty_inter, card_empty]).symm
        _ = ∑ v ∈ X, need v := sum_congr rfl fun v hvX => by
            rw [inter_eq_left.mpr (hX_prop v hvX).2.1, hSch_card v]
    have hU_lb : 2 * U.card ≤ ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card := sum_le_sum fun c hcU => by
            have hc8 : load c = 8 := (mem_filter.mp (hU_subH hcU)).2
            have hb6 := hSc_card_le6 c; dsimp only [load] at hc8; omega
    have hX_ub : ∑ v ∈ X, need v ≤ 2 * X.card := by
      calc ∑ v ∈ X, need v ≤ ∑ _v ∈ X, 2 := sum_le_sum fun v hvX => by
            have := hd2_formula v (mem_filter.mp hvX).1; have := hX_dT1 v hvX
            dsimp only [need]; rw [if_pos (mem_filter.mp hvX).1]; split_ifs <;> omega
        _ = 2 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hU_cases : U.card = 1 ∨ U.card = 2 := by have := card_pos.mpr hUne; omega
    rcases hU_cases with hU1 | hU2
    · -- |U| = 1 (U = {c1}): every v ∈ X has need v = 1 (so B_v is a 4-block!), |X| = 2,
      -- so BOTH 4-blocks are B_{v₁}, B_{v₂} (neither in c1!) => |Sc c1| <= 5 => a(c1) >= 3 > 2!
      obtain ⟨c₁, hc1_eq⟩ := card_eq_one.mp hU1
      have hc1U : c₁ ∈ U := hc1_eq ▸ mem_singleton_self c₁
      have hX_all1 : ∀ v ∈ X, need v = 1 := fun v hvX => by
        have hle := card_le_card (hX_prop v hvX).2.1
        rw [hSch_card v, hU1] at hle
        have hpos : 0 < need v := by
          rw [← hSch_card v]; obtain ⟨c, hc⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨c, (mem_inter.mp hc).1⟩
        omega
      have hsumX_eq : ∑ v ∈ X, need v = X.card := by
        calc ∑ v ∈ X, need v = ∑ _v ∈ X, 1 := sum_congr rfl hX_all1
          _ = X.card := by simp
      have hX2 : X.card = 2 := by omega
      obtain ⟨v₁, v₂, hv12, hX_eq⟩ := card_eq_two.mp hX2
      have hv1X : v₁ ∈ X := hX_eq ▸ mem_insert_self _ _
      have hv2X : v₂ ∈ X := hX_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨B₁, hB1T, hv1B1, huniq1, hdj1, _, _⟩ := hX_forb_hit v₁ hv1X
      obtain ⟨B₂, hB2T, hv2B2, huniq2, hdj2, _, _⟩ := hX_forb_hit v₂ hv2X
      have hB12 : B₁ ≠ B₂ := hX_disjB v₁ hv1X v₂ hv2X hv12 B₁ hB1T hv1B1 B₂ hB2T hv2B2
      have hB_card4 : ∀ v ∈ X, ∀ B ∈ T, v ∈ B → (∀ t ∈ T, v ∈ t → t = B) → B.card = 4 := fun v hvX B hBT hvB huniq => by
        have h1 := hX_all1 v hvX
        have hvV' := (mem_filter.mp hvX).1; have hd1 := hX_dT1 v hvX; have hd2 := hd2_formula v hvV'
        have hnotS := (hX_prop v hvX).1
        have hne12 : ¬ (v = s₁ ∨ v = s₂) := fun h => h.elim (fun e => hnotS (e ▸ mem_insert_self _ _)) (fun e => hnotS (e ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hq1 : q4 v = 1 := by dsimp only [need] at h1; rw [if_pos hvV', if_neg hne12] at h1; omega
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < q4 v)
        have hbeq : b = B := huniq b (mem_filter.mp (mem_filter.mp hb).1).1 (mem_filter.mp hb).2
        exact hbeq ▸ (mem_filter.mp (mem_filter.mp hb).1).2
      have hB1_4 : B₁.card = 4 := hB_card4 v₁ hv1X B₁ hB1T hv1B1 huniq1
      have hB2_4 : B₂.card = 4 := hB_card4 v₂ hv2X B₂ hB2T hv2B2 huniq2
      -- Therefore T.filter (card = 4) = {B₁, B₂}, and NEITHER can have f = c₁ (since c₁ ∈ Sch v_i)!
      have hT4_eq : T.filter (fun b => b.card = 4) = {B₁, B₂} := (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mpr ⟨hB1T, hB1_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB2T, hB2_4⟩)))
        (by rw [card_pair hB12, hn4_2])).symm
      have hSc1_le5 : (Sc c₁).card ≤ 5 := by
        dsimp only [Sc]
        have h1 : ((H.starTri c₁).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c₁), H.hstar_card c₁]
        have htc : (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c₁).card ≤ 1 := card_le_one.mpr fun t₁ h1 t₂ h2 =>
          congrArg Subtype.val (hfinj ((mem_filter.mp h1).2.choose_spec.trans (mem_filter.mp h2).2.choose_spec.symm))
        have h2 : ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c₁).biUnion id).card ≤ 3 := by
          refine card_biUnion_le.trans ?_
          calc ∑ t ∈ T.filter (fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c₁), t.card
              ≤ ∑ _t ∈ T.filter (fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c₁), 3 := sum_le_sum fun t ht => by
                  have htT := (mem_filter.mp ht).1
                  obtain ⟨_, hft⟩ := (mem_filter.mp ht).2
                  have hne4 : t.card ≠ 4 := fun h4 => by
                    have hm : t ∈ ({B₁, B₂} : Finset Block13) := hT4_eq ▸ mem_filter.mpr ⟨htT, h4⟩
                    rcases mem_insert.mp hm with rfl | h2'
                    · have hc1S : c₁ ∈ Sch v₁ := by
                        obtain ⟨c, hc⟩ := (mem_filter.mp hv1X).2
                        have : c = c₁ := mem_singleton.mp (hc1_eq ▸ (mem_inter.mp hc).2); exact this ▸ (mem_inter.mp hc).1
                      exact hSch_notSc v₁ c₁ hc1S (mem_union_right _ (mem_biUnion.mpr ⟨t, ht, hv1B1⟩))
                    · rw [mem_singleton.mp h2'] at ht
                      have hc1S : c₁ ∈ Sch v₂ := by
                        obtain ⟨c, hc⟩ := (mem_filter.mp hv2X).2
                        have : c = c₁ := mem_singleton.mp (hc1_eq ▸ (mem_inter.mp hc).2); exact this ▸ (mem_inter.mp hc).1
                      exact hSch_notSc v₂ c₁ hc1S (mem_union_right _ (mem_biUnion.mpr ⟨B₂, ht, hv2B2⟩))
                  have := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1; omega
            _ = (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c₁).card * 3 := by rw [sum_const, smul_eq_mul]
            _ ≤ 3 := by omega
        exact (card_union_le _ _).trans (by omega)
      have hc18 : load c₁ = 8 := (mem_filter.mp (hU_subH hc1U)).2
      have hsum_c1 : ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card = (univ.filter fun v => c₁ ∈ Sch v).card := by
        rw [hc1_eq, sum_singleton]
      dsimp only [load] at hc18; omega
    · -- |U| = 2 (U = {c₁, c₂}): 4 <= ∑_{c ∈ U} a(c) = ∑_{v ∈ X} need v <= 4 => |X| = 2,
      -- both v₁, v₂ ∈ P_{2,0} (need = 2, triples B₁ ≠ B₂), both Sc c₁, Sc c₂ have card 6 (4-blocks t₁, t₂)
      -- and BOTH Sc c₁, Sc c₂ are disjoint from B₁ ∪ B₂ (card >= 5) => |t₁ ∩ t₂| >= 3 > 1!
      obtain ⟨c₁, c₂, hc12, hU_eq⟩ := card_eq_two.mp hU2
      have hc1U : c₁ ∈ U := hU_eq ▸ mem_insert_self _ _
      have hc2U : c₂ ∈ U := hU_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hX2 : X.card = 2 := by omega
      obtain ⟨v₁, v₂, hv12, hX_eq⟩ := card_eq_two.mp hX2
      have hv1X : v₁ ∈ X := hX_eq ▸ mem_insert_self _ _
      have hv2X : v₂ ∈ X := hX_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hsum_eq4 : ∑ v ∈ X, need v = 4 := by omega
      have hneed_eq2 : need v₁ = 2 ∧ need v₂ = 2 := by
        rw [hX_eq, sum_pair hv12] at hsum_eq4
        have h1 : need v₁ ≤ 2 := by have := hd2_formula v₁ (mem_filter.mp hv1X).1; have := hX_dT1 v₁ hv1X; dsimp only [need]; rw [if_pos (mem_filter.mp hv1X).1]; split_ifs <;> omega
        have h2 : need v₂ ≤ 2 := by have := hd2_formula v₂ (mem_filter.mp hv2X).1; have := hX_dT1 v₂ hv2X; dsimp only [need]; rw [if_pos (mem_filter.mp hv2X).1]; split_ifs <;> omega
        omega
      have hSch_eqU : Sch v₁ = U ∧ Sch v₂ = U := ⟨
        eq_of_subset_of_card_le (hX_prop v₁ hv1X).2.1 (by rw [hSch_card v₁, hneed_eq2.1, hU2]),
        eq_of_subset_of_card_le (hX_prop v₂ hv2X).2.1 (by rw [hSch_card v₂, hneed_eq2.2, hU2])⟩
      obtain ⟨B₁, hB1T, hv1B1, _, hdj1, _, _⟩ := hX_forb_hit v₁ hv1X
      obtain ⟨B₂, hB2T, hv2B2, _, hdj2, _, _⟩ := hX_forb_hit v₂ hv2X
      have hB12 : B₁ ≠ B₂ := hX_disjB v₁ hv1X v₂ hv2X hv12 B₁ hB1T hv1B1 B₂ hB2T hv2B2
      have hSc_eq6 : (Sc c₁).card = 6 ∧ (Sc c₂).card = 6 := by
        have hsumU : (univ.filter fun v => c₁ ∈ Sch v).card + (univ.filter fun v => c₂ ∈ Sch v).card = 4 := by
          have hs : ∑ c ∈ U, (univ.filter fun v => c ∈ Sch v).card =
              (univ.filter fun v => c₁ ∈ Sch v).card + (univ.filter fun v => c₂ ∈ Sch v).card := by
            rw [hU_eq, sum_pair hc12]
          omega
        have h18 : load c₁ = 8 := (mem_filter.mp (hU_subH hc1U)).2
        have h28 : load c₂ = 8 := (mem_filter.mp (hU_subH hc2U)).2
        have h1b := hSc_card_le6 c₁; have h2b := hSc_card_le6 c₂
        dsimp only [load] at h18 h28; omega
      -- Both c₁ and c₂ have 4-blocks t₁, t₂ ∈ T!
      have hex_t4 : ∀ c : Fin 6, (Sc c).card = 6 → ∃ t : ↑T, f t = c ∧ t.1.card = 4 := fun c hc6 => by
        by_contra hno; push Not at hno
        have hle5 : (Sc c).card ≤ 5 := by
          dsimp only [Sc]
          have h1 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
          have htc : (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).card ≤ 1 := card_le_one.mpr fun t₁ h1 t₂ h2 =>
            congrArg Subtype.val (hfinj ((mem_filter.mp h1).2.choose_spec.trans (mem_filter.mp h2).2.choose_spec.symm))
          have h2 : ((T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).biUnion id).card ≤ 3 := by
            refine card_biUnion_le.trans ?_
            calc ∑ t ∈ T.filter (fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c), t.card
                ≤ ∑ _t ∈ T.filter (fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c), 3 := sum_le_sum fun t ht => by
                    have htT := (mem_filter.mp ht).1; obtain ⟨_, hft⟩ := (mem_filter.mp ht).2
                    have hne4 : t.card ≠ 4 := hno ⟨t, htT⟩ hft; have := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1; omega
              _ = (T.filter fun t => ∃ ht : t ∈ T, f ⟨t, ht⟩ = c).card * 3 := by rw [sum_const, smul_eq_mul]
              _ ≤ 3 := by omega
          exact (card_union_le _ _).trans (by omega)
        omega
      obtain ⟨t₁, hft1, ht1_4⟩ := hex_t4 c₁ hSc_eq6.1
      obtain ⟨t₂, hft2, ht2_4⟩ := hex_t4 c₂ hSc_eq6.2
      have ht12_ne : t₁.1 ≠ t₂.1 := fun h => hc12 (hft1.symm.trans (congrArg f (Subtype.ext h) |>.trans hft2))
      -- Both t₁.1, t₂.1, P_{c₁}, P_{c₂} are subsets of V' \ (B₁ ∪ B₂) (card <= 7)!
      have hB12_ge5 : 5 ≤ (B₁ ∪ B₂).card := by
        have h1 := (mem_filter.mp (mem_filter.mp (hT_sub hB1T)).1).2
        have h2 := (mem_filter.mp (mem_filter.mp (hT_sub hB2T)).1).2
        have hlin12 := hlin B₁ (mem_filter.mp (mem_filter.mp (hT_sub hB1T)).1).1
          B₂ (mem_filter.mp (mem_filter.mp (hT_sub hB2T)).1).1 hB12
        have := card_union_add_card_inter B₁ B₂; omega
      have hB12_subV' : B₁ ∪ B₂ ⊆ V' := union_subset
        (fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub hB1T)).2 (h ▸ hx), mem_univ x⟩)
        (fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub hB2T)).2 (h ▸ hx), mem_univ x⟩)
      let Wrem := V' \ (B₁ ∪ B₂)
      have hWrem_le7 : Wrem.card ≤ 7 := by
        have := card_sdiff_add_card_eq_card hB12_subV'; change Wrem.card + (B₁ ∪ B₂).card = V'.card at this; omega
      let P12 := (H.starTri c₁).erase H.v0 ∪ (H.starTri c₂).erase H.v0
      have hP12_card : P12.card = 4 := by
        have hdj : Disjoint ((H.starTri c₁).erase H.v0) ((H.starTri c₂).erase H.v0) := disjoint_left.mpr fun x h1 h2 =>
          hc12 ((H.hcol_unique x (mem_erase.mp h1).1 c₁ (mem_erase.mp h1).2).symm.trans
            (H.hcol_unique x (mem_erase.mp h2).1 c₂ (mem_erase.mp h2).2))
        rw [card_union_of_disjoint hdj, card_erase_of_mem (H.hstar_v0 c₁), H.hstar_card c₁,
            card_erase_of_mem (H.hstar_v0 c₂), H.hstar_card c₂]
      have hSc_subW : ∀ c ∈ U, Sc c ⊆ Wrem := fun c hcU x hx =>
        mem_sdiff.mpr ⟨hSc_sub c hx, fun hB => by
          rcases mem_union.mp hB with h1 | h2
          · exact disjoint_left.mp (hdj1 c (hSch_eqU.1.symm ▸ hcU)) h1 hx
          · exact disjoint_left.mp (hdj2 c (hSch_eqU.2.symm ▸ hcU)) h2 hx⟩
      have hP12_subW : P12 ⊆ Wrem := union_subset
        ((subset_union_left).trans (hSc_subW c₁ hc1U)) ((subset_union_left).trans (hSc_subW c₂ hc2U))
      have hW3_le3 : (Wrem \ P12).card ≤ 3 := by
        have := card_sdiff_add_card_eq_card hP12_subW; omega
      have ht1_subW : t₁.1 ⊆ Wrem :=
        (show t₁.1 ⊆ Sc c₁ from fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨t₁.1, mem_filter.mpr ⟨t₁.2, t₁.2, hft1⟩, hx⟩)).trans (hSc_subW c₁ hc1U)
      have ht2_subW : t₂.1 ⊆ Wrem :=
        (show t₂.1 ⊆ Sc c₂ from fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨t₂.1, mem_filter.mpr ⟨t₂.2, t₂.2, hft2⟩, hx⟩)).trans (hSc_subW c₂ hc2U)
      -- t₁ is disjoint from P_{c₁} and hits P_{c₂} in <= 1 vertex, so |t₁ \ P12| >= 3 => t₁ \ P12 = Wrem \ P12!
      have ht1_out : 3 ≤ (t₁.1 \ P12).card := by
        have hdj1' : Disjoint t₁.1 ((H.starTri c₁).erase H.v0) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (hfav t₁)).2 (hft1.symm ▸ mem_image.mpr ⟨x, h1, H.hcol_unique x (mem_erase.mp h2).1 c₁ (mem_erase.mp h2).2⟩)
        have hle1 : (t₁.1 ∩ P12).card ≤ 1 := by
          have hsub : t₁.1 ∩ P12 ⊆ t₁.1 ∩ H.starTri c₂ := fun x hx => by
            rcases mem_union.mp (mem_inter.mp hx).2 with h1 | h2
            · exact absurd h1 (disjoint_left.mp hdj1' (mem_inter.mp hx).1)
            · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp h2).2⟩
          have hne_s : t₁.1 ≠ H.starTri c₂ := fun h => (mem_filter.mp (hT_sub t₁.2)).2 (h ▸ H.hstar_v0 c₂)
          exact (card_le_card hsub).trans (hlin t₁.1 (mem_filter.mp (mem_filter.mp (hT_sub t₁.2)).1).1
            (H.starTri c₂) (mem_filter.mp (H.hstar_mem c₂)).1 hne_s)
        have := card_sdiff_add_card_inter t₁.1 P12; omega
      have ht2_out : 3 ≤ (t₂.1 \ P12).card := by
        have hdj2' : Disjoint t₂.1 ((H.starTri c₂).erase H.v0) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (hfav t₂)).2 (hft2.symm ▸ mem_image.mpr ⟨x, h1, H.hcol_unique x (mem_erase.mp h2).1 c₂ (mem_erase.mp h2).2⟩)
        have hle1 : (t₂.1 ∩ P12).card ≤ 1 := by
          have hsub : t₂.1 ∩ P12 ⊆ t₂.1 ∩ H.starTri c₁ := fun x hx => by
            rcases mem_union.mp (mem_inter.mp hx).2 with h1 | h2
            · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp h1).2⟩
            · exact absurd h2 (disjoint_left.mp hdj2' (mem_inter.mp hx).1)
          have hne_s : t₂.1 ≠ H.starTri c₁ := fun h => (mem_filter.mp (hT_sub t₂.2)).2 (h ▸ H.hstar_v0 c₁)
          exact (card_le_card hsub).trans (hlin t₂.1 (mem_filter.mp (mem_filter.mp (hT_sub t₂.2)).1).1
            (H.starTri c₁) (mem_filter.mp (H.hstar_mem c₁)).1 hne_s)
        have := card_sdiff_add_card_inter t₂.1 P12; omega
      have heq1 : t₁.1 \ P12 = Wrem \ P12 := eq_of_subset_of_card_le (sdiff_subset_sdiff ht1_subW Subset.rfl) (by omega)
      have heq2 : t₂.1 \ P12 = Wrem \ P12 := eq_of_subset_of_card_le (sdiff_subset_sdiff ht2_subW Subset.rfl) (by omega)
      have hsub12 : Wrem \ P12 ⊆ t₁.1 ∩ t₂.1 := fun x hx =>
        mem_inter.mpr ⟨(mem_sdiff.mp (heq1.symm ▸ hx)).1, (mem_sdiff.mp (heq2.symm ▸ hx)).1⟩
      have hc := (card_le_card hsub12).trans (hlin t₁.1 (mem_filter.mp (mem_filter.mp (hT_sub t₁.2)).1).1
        t₂.1 (mem_filter.mp (mem_filter.mp (hT_sub t₂.2)).1).1 ht12_ne)
      rw [← heq1] at hc; omega
  -- Obtain peeling order `ord : Fin 6 ≃ Fin 6` and apply `build_precover_dynamic_future` + `close_of_k6_precover`!
  obtain ⟨ord, hord⟩ := exists_peel_order CanLast hpeel
  let A : Fin 6 → Block13 := fun t => univ.filter fun v => ord t ∈ Sch v
  have hneed_cov : ∀ v : Fin 13, need v ≤ (univ.filter fun t : Fin 6 => v ∈ A t).card := fun v => by
    have heq : (univ.filter fun t : Fin 6 => v ∈ A t).card = (Sch v).card := by
      refine card_bij (fun t _ => ord t) (fun t ht => (mem_filter.mp (mem_filter.mp ht).2).2)
        (fun t1 _ t2 _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simp [hc]⟩⟩, ord.apply_symm_apply c⟩)
    rw [heq, hSch_card v]
  have hstair : ∀ t : Fin 6, ∃ (r : ℕ) (g : Fin r → Fin 13),
      Function.Injective g ∧ A t = univ.image g ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ g i ∉ Sfull (ord t')).card
          (need (g i) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ g i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ g i ∈ e).filter fun e => Disjoint e (Sfull (ord t))).card := by
    intro t
    let c := ord t
    let U := univ.filter fun c' : Fin 6 => (ord.symm c').1 ≤ t.1
    have hcan : CanLast U c := hord t
    let score (v : Fin 13) : ℕ :=
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull c)).card -
        min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ Sfull (ord t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card)
    -- Base lower bound: for every v ∈ A t, score v >= 7 - (Sc c).card, and avail >= loss!
    have havail_base : ∀ v ∈ A t,
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (Sc c).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull c)).card := fun v hv => by
      have hvS : c ∈ Sch v := (mem_filter.mp hv).2
      have hvV' : v ∈ V' := by
        by_contra hnot; have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need]; rw [if_neg hnot]
        exact absurd hvS (by rw [card_eq_zero.mp h0]; exact notMem_empty _)
      have hvnotS : v ∉ Sfull c := fun hm => by
        rcases mem_insert.mp hm with rfl | hm'
        · exact (mem_erase.mp hvV').1 rfl
        · exact hSch_notSc v c hvS hm'
      have h1 := H.avail_lb_v0 hlin (Sfull c) v (mem_erase.mp hvV').1 hvnotS
      rwa [hSfull_erase c] at h1
    have hfut_le : ∀ v ∈ A t,
        (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card + 1 ≤ need v := fun v hv => by
      have hsub : insert t (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t') ⊆
          univ.filter fun t' : Fin 6 => v ∈ A t' :=
        insert_subset (mem_filter.mpr ⟨mem_univ t, hv⟩)
          (fun t' ht' => mem_filter.mpr ⟨mem_univ t', (mem_filter.mp ht').2.2⟩)
      have hnot : t ∉ univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t' := fun hm =>
        Nat.lt_irrefl t.1 (mem_filter.mp hm).2.1
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      have heq_all : (univ.filter fun t' : Fin 6 => v ∈ A t').card = (Sch v).card := by
        refine card_bij (fun t' _ => ord t') (fun t' ht' => (mem_filter.mp (mem_filter.mp ht').2).2)
          (fun t1 _ t2 _ h => ord.injective h)
          (fun c' hc' => ⟨ord.symm c', mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simp [hc']⟩⟩, ord.apply_symm_apply c'⟩)
      rw [heq_all, hSch_card v] at hle; exact hle
    have hbase : ∀ v ∈ A t,
        7 - (Sc c).card + (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card +
          (if v = s₁ ∨ v = s₂ then 1 else 0) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull c)).card -
          (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) := fun v hv => by
      have hvS : c ∈ Sch v := (mem_filter.mp hv).2
      have hvV' : v ∈ V' := by
        by_contra hnot; have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need]; rw [if_neg hnot]
        exact absurd hvS (by rw [card_eq_zero.mp h0]; exact notMem_empty _)
      have hpos : 1 ≤ need v := by rw [← hSch_card v]; exact card_pos.mpr ⟨c, hvS⟩
      have hfl := hfut_le v hv
      have hav := havail_base v hv
      have hbc := hSc_card_le6 c
      dsimp only [need] at hpos hfl ⊢; rw [if_pos hvV'] at hpos hfl ⊢
      split_ifs at hpos hfl ⊢ <;> omega
    have hscore_ge : ∀ v ∈ A t, 7 - (Sc c).card ≤ score v := fun v hv => by
      have h1 := hbase v hv
      have hmin : min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ Sfull (ord t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) ≤
          need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card := Nat.min_le_right _ _
      dsimp only [score]; omega
    have hloss_le : ∀ v ∈ A t,
        min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ Sfull (ord t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull c)).card := fun v hv => by
      have hvS : c ∈ Sch v := (mem_filter.mp hv).2
      have hvV' : v ∈ V' := by
        by_contra hnot; have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need]; rw [if_neg hnot]
        exact absurd hvS (by rw [card_eq_zero.mp h0]; exact notMem_empty _)
      have hpos : 1 ≤ need v := by rw [← hSch_card v]; exact card_pos.mpr ⟨c, hvS⟩
      have hav := havail_base v hv; have hbc := hSc_card_le6 c
      have hmin : min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∉ Sfull (ord t')).card
            (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) ≤
          need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card := Nat.min_le_right _ _
      dsimp only [need] at hpos hmin ⊢; rw [if_pos hvV'] at hpos hmin ⊢
      split_ifs at hpos hmin ⊢ <;> omega
    have hex_st : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ A t = univ.image g ∧
        ∀ i : Fin r, i.1 + 1 ≤ score (g i) := by
      refine exists_staircase_enum (A t) score fun b => ?_
      rcases hcan with hle7 | ⟨vg, hvgV', hvgS, hgood⟩
      · -- load c <= 7 => EVERY v ∈ A t has score v >= 7 - b(c) >= (A t).card!
        by_cases hlt : b < (A t).card
        · have hemp : ((A t).filter fun v => score v ≤ b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro v hv
            have h1 := hscore_ge v (mem_filter.mp hv).1
            have h2 := (mem_filter.mp hv).2
            dsimp only [load, A, c] at hle7 hlt h1 ⊢; omega
          rw [hemp, card_empty]; omega
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · -- load c = 8: EVERY v ∈ A t has score v >= (A t).card - 1, and vg ∈ A t has score vg >= 8 - b(c) >= (A t).card!
        have hvgA : vg ∈ A t := mem_filter.mpr ⟨mem_univ vg, hvgS⟩
        have hvg_ge : 8 - (Sc c).card ≤ score vg := by
          have hmin : min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ vg ∉ Sfull (ord t')).card
                (need vg - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ vg ∈ A t').card) ≤
              need vg - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ vg ∈ A t').card := Nat.min_le_right _ _
          rcases hgood with hs12g | ⟨c', hc'nU, hc'S⟩ | ⟨hd1g, hpen0⟩
          · have h1 := hbase vg hvgA; rw [if_pos hs12g] at h1; dsimp only [score]; omega
          · have h1 := hbase vg hvgA
            have ht'gt : t.1 < (ord.symm c').1 := by
              by_contra hle; exact hc'nU (mem_filter.mpr ⟨mem_univ c', by omega⟩)
            have hfut_pos : 1 ≤ (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ vg ∈ A t').card :=
              card_pos.mpr ⟨ord.symm c', mem_filter.mpr ⟨mem_univ _, ht'gt, mem_filter.mpr ⟨mem_univ _, by simp [hc'S]⟩⟩⟩
            dsimp only [score]; omega
          · -- dT vg = 1 ∧ pen vg c = 0 => B_vg hits Sc c => avail_lb_v0_hit gives +1!
            have hcond : vg ∈ V' ∧ (T.filter fun b => vg ∈ b).card = 1 := ⟨hvgV', hd1g⟩
            dsimp only [pen] at hpen0; rw [dif_pos hcond] at hpen0
            have hndj : ¬ Disjoint (card_pos.mp (by omega : 0 < (T.filter fun b => vg ∈ b).card)).choose (Sc c) := by
              intro hdj; rw [if_pos hdj] at hpen0; omega
            set Bv := (card_pos.mp (by omega : 0 < (T.filter fun b => vg ∈ b).card)).choose
            have hBv_mem := (card_pos.mp (by omega : 0 < (T.filter fun b => vg ∈ b).card)).choose_spec
            have hBvT : Bv ∈ T := (mem_filter.mp hBv_mem).1
            have hvgBv : vg ∈ Bv := (mem_filter.mp hBv_mem).2
            obtain ⟨z, hzBv, hzSc⟩ := not_disjoint_iff.mp hndj
            have hzne : z ≠ H.v0 := (mem_erase.mp (hSc_sub c hzSc)).1
            have hvgnotS : vg ∉ Sfull c := fun hm => by
              rcases mem_insert.mp hm with rfl | hm'
              · exact (mem_erase.mp hvgV').1 rfl
              · exact hSch_notSc vg c hvgS hm'
            have hav1 := H.avail_lb_v0_hit hlin (Sfull c) vg (mem_erase.mp hvgV').1 hvgnotS
              Bv (mem_filter.mp (hT_sub hBvT)).1 hvgBv z hzBv (mem_erase.mpr ⟨hzne, mem_insert_of_mem hzSc⟩)
            rw [hSfull_erase c] at hav1
            have hpos : 1 ≤ need vg := by rw [← hSch_card vg]; exact card_pos.mpr ⟨c, hvgS⟩
            have hbc := hSc_card_le6 c
            dsimp only [score, need] at hpos hmin ⊢; rw [if_pos hvgV'] at hpos hmin ⊢
            split_ifs at hpos hmin ⊢ <;> omega
        have hle8 := hload_le8 c
        by_cases hlt : b + 1 < (A t).card
        · have hemp : ((A t).filter fun v => score v ≤ b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro v hv
            have h1 := hscore_ge v (mem_filter.mp hv).1
            have h2 := (mem_filter.mp hv).2
            dsimp only [A, c] at hle8 hlt h1 ⊢; omega
          rw [hemp, card_empty]; omega
        · by_cases heq : b + 1 = (A t).card
          · have hsub : ((A t).filter fun v => score v ≤ b) ⊆ (A t).erase vg := fun v hv =>
              mem_erase.mpr ⟨fun hveq => by
                have h2 := (mem_filter.mp hv).2; rw [hveq] at h2
                dsimp only [A, c] at hle8 heq hvg_ge ⊢; omega, (mem_filter.mp hv).1⟩
            have hc := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hvgA))
            omega
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
    obtain ⟨r, g, hginj, hgimg, hgsc⟩ := hex_st
    refine ⟨r, g, hginj, hgimg, fun i => ?_⟩
    have hgiA : g i ∈ A t := hgimg.symm ▸ mem_image_of_mem g (mem_univ i)
    have h1 := hgsc i; have h2 := hloss_le (g i) hgiA
    change (i.1 + 1) ≤ ((L.filter fun e => e.card = 2 ∧ g i ∈ e).filter fun e => Disjoint e (Sfull (ord t))).card -
      min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ g i ∉ Sfull (ord t')).card
          (need (g i) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ g i ∈ A t').card) at h1
    change min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ g i ∉ Sfull (ord t')).card
          (need (g i) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ g i ∈ A t').card) ≤
      ((L.filter fun e => e.card = 2 ∧ g i ∈ e).filter fun e => Disjoint e (Sfull (ord t))).card at h2
    omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull ord ord.injective need A hneed_cov hstair
  -- Build proper 6-coloring c3 : ↑L3 → Fin 6 matching Sfull!
  let c3 : ↑L3 → Fin 6 := fun b =>
    if hv0 : H.v0 ∈ b.1 then (H.hstar_all b.1 b.2 hv0).choose
    else f ⟨b.1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, hv0⟩⟩
  have hc3_sub : ∀ b : ↑L3, b.1 ⊆ Sfull (c3 b) := fun b => by
    dsimp only [c3]; split_ifs with hv0
    · have heq := (H.hstar_all b.1 b.2 hv0).choose_spec
      intro x hx; by_cases hxv0 : x = H.v0
      · exact hxv0 ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hxv0, heq.symm ▸ hx⟩))
    · intro x hx
      have hbT : b.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨b.2, hv0⟩
      exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨b.1, mem_filter.mpr ⟨hbT, hbT, rfl⟩, hx⟩))
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hAB ⟨x, hx⟩ hceq
    have hxA := (mem_inter.mp hx).1; have hxB := (mem_inter.mp hx).2
    dsimp only [c3] at hceq; split_ifs at hceq with hA hB hB
    · have h1 := (H.hstar_all A.1 A.2 hA).choose_spec
      have h2 := (H.hstar_all B.1 B.2 hB).choose_spec
      exact hAB (Subtype.ext (h1.symm.trans (hceq ▸ h2)))
    · have h1 := (H.hstar_all A.1 A.2 hA).choose_spec
      have hBT : B.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨B.2, hB⟩
      have hxne : x ≠ H.v0 := fun h => hB (h ▸ hxB)
      have hxc : H.colOf x = f ⟨B.1, hBT⟩ :=
        (H.hcol_unique x hxne _ (h1.symm ▸ hxA)).trans hceq
      exact (mem_sdiff.mp (hfav ⟨B.1, hBT⟩)).2 (hxc ▸ mem_image.mpr ⟨x, hxB, rfl⟩)
    · have h2 := (H.hstar_all B.1 B.2 hB).choose_spec
      have hAT : A.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨A.2, hA⟩
      have hxne : x ≠ H.v0 := fun h => hA (h ▸ hxA)
      have hxc : H.colOf x = f ⟨A.1, hAT⟩ :=
        (H.hcol_unique x hxne _ (h2.symm ▸ hxB)).trans hceq.symm
      exact (mem_sdiff.mp (hfav ⟨A.1, hAT⟩)).2 (hxc ▸ mem_image.mpr ⟨x, hxA, rfl⟩)
    · exact hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Block13) (hfinj hceq)))
  -- Apply close_of_k6_precover!
  refine close_of_k6_precover L hMcore c3 hc3_prop N0 hN0_match
    (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) s₁ s₂ ?_ ?_
  · intro v
    have hcov_v := hN0_cov v
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    by_cases hvV' : v ∈ V'
    · dsimp only [need] at hcov_v; rw [if_pos hvV'] at hcov_v; split_ifs at hcov_v <;> omega
    · have hvv0 : v = H.v0 := by by_contra hne; exact hvV' (mem_erase.mpr ⟨hne, mem_univ v⟩)
      subst hvv0
      have h0 : (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e).card = 0 := by
        have h12 := deg_le_12_any L hsize hlin hcov H.v0
        have h6 : 6 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card := by
          have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
            obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
          have hc := card_le_card hsub
          rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; exact hc
        omega
      omega
  · intro v h1 h2
    have hcov_v := hN0_cov v
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    by_cases hvV' : v ∈ V'
    · dsimp only [need] at hcov_v; rw [if_pos hvV', if_neg (fun h => h.elim h1 h2)] at hcov_v; omega
    · have hvv0 : v = H.v0 := by by_contra hne; exact hvV' (mem_erase.mpr ⟨hne, mem_univ v⟩)
      subst hvv0
      have h0 : (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e).card = 0 := by
        have h12 := deg_le_12_any L hsize hlin hcov H.v0
        have h6 : 6 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b).card := by
          have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
            obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
          have hc := card_le_card hsub
          rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; exact hc
        omega
      omega

end E19D6N4K6


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hge9 hle12 _hLlo _hLhi _hW12 hex4 v0 hv0 hnoC2 hnoC3
  exfalso
  open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 in
  have hrun : False := by
    obtain ⟨H, hv0_eq⟩ := build_D6Star L hlin v0 hv0
    subst hv0_eq
    obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hother3⟩ := hex4
    have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
      by_cases h1 : b = b₁
      · subst h1; omega
      · by_cases h2 : b = b₂
        · subst h2; omega
        · have := hother3 b hb h1 h2; omega
    let T : Finset Block13 := L3.filter fun b => H.v0 ∉ b
    have hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := rfl
    have hStar_T_card : (L3.filter fun b => H.v0 ∈ b).card + T.card = L3.card := by
      have hdj : Disjoint (L3.filter fun b => H.v0 ∈ b) T :=
        disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : (L3.filter fun b => H.v0 ∈ b) ∪ T = L3 := by
        ext b; simp only [mem_union, mem_filter, T]; exact ⟨fun h => h.elim And.left And.left, fun hb => by by_cases h : H.v0 ∈ b; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩⟩
      rw [← card_union_of_disjoint hdj, hun]
    have hT_ge3 : 3 ≤ T.card := by omega
    have hT_le6 : T.card ≤ 6 := by omega
    have hb₁_L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hb₂_L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
    have hb₁_nv0 : H.v0 ∉ b₁ := fun h => by
      obtain ⟨c, hc⟩ := H.hstar_all b₁ hb₁_L3 h
      have := H.hstar_card c; rw [hc] at this; omega
    have hb₂_nv0 : H.v0 ∉ b₂ := fun h => by
      obtain ⟨c, hc⟩ := H.hstar_all b₂ hb₂_L3 h
      have := H.hstar_card c; rw [hc] at this; omega
    have hT4_eq : T.filter (fun b => b.card = 4) = {b₁, b₂} := by
      ext b
      simp only [mem_filter, mem_insert, mem_singleton, T, L3]
      constructor
      · rintro ⟨⟨⟨hbL, _⟩, _⟩, hb4'⟩
        by_contra hne; push Not at hne
        have := hother3 b hbL hne.1 hne.2; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨hb₁L, by omega⟩, hb₁_nv0⟩, hb₁4⟩
        · exact ⟨⟨⟨hb₂L, by omega⟩, hb₂_nv0⟩, hb₂4⟩
    have hn4_2 : (T.filter fun b => b.card = 4).card = 2 := by
      rw [hT4_eq, card_pair hb12]
    have hnoC2' : T.card = 6 → ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t := by
      intro hT6 c
      have h12 : L3.card = 12 := by omega
      have hnot := hnoC2 h12
      by_contra hall; push Not at hall
      apply hnot
      refine ⟨H.starTri c, H.hstar_mem c, H.hstar_v0 c, fun t htL3 hnv0 => ?_⟩
      have htT : t ∈ T := mem_filter.mpr ⟨htL3, hnv0⟩
      have hnav : c ∉ H.avail t := hall t htT
      have hhit : c ∈ H.hit t := by
        by_contra hnh
        exact hnav (mem_sdiff.mpr ⟨mem_univ c, hnh⟩)
      have hne := (H.hit_mem_iff t hnv0 c).mp hhit
      rwa [inter_comm]
    have hnoC3' : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => S3 ⊆ H.hit t).card ≤ 3 := by
      intro S3 hS3
      by_contra hgt
      apply hnoC3
      refine ⟨S3.image H.starTri, ?_, ?_, ?_⟩
      · intro s hs
        obtain ⟨c, _, rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
      · rw [card_image_of_injective _ H.hstar_inj, hS3]
      · have hsub : T.filter (fun t => S3 ⊆ H.hit t) ⊆
            L3.filter (fun t => H.v0 ∉ t ∧ ∀ s ∈ S3.image H.starTri, (s ∩ t).Nonempty) := by
          intro t ht
          obtain ⟨htT, hS3h⟩ := mem_filter.mp ht
          obtain ⟨htL3, hnv0⟩ := mem_filter.mp htT
          refine mem_filter.mpr ⟨htL3, hnv0, fun s hs => ?_⟩
          obtain ⟨c, hcS3, rfl⟩ := mem_image.mp hs
          have hne := (H.hit_mem_iff t hnv0 c).mp (hS3h hcS3)
          rwa [inter_comm]
        have hle := card_le_card hsub
        change 4 ≤ (L3.filter fun t => H.v0 ∉ t ∧ ∀ s ∈ S3.image H.starTri, (s ∩ t).Nonempty).card
        omega
    obtain ⟨f, hfinj, hfav⟩ := exists_k6_l1 H hlin hb4 T (by rw [hT_def]) hT_le6 (by omega) hnoC2' hnoC3'
    exact close_k6_m6_n4_2 H hsize hlin hcov hb4 hMcore T hT_def hT_ge3 hT_le6 hn4_2 f hfinj hfav
  exact hrun
