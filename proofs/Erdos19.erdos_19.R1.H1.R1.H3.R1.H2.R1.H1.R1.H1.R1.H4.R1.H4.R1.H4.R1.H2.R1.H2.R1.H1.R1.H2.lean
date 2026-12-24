import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2` (`n = 13`, `n_4 = 1`, `Δ = 6`, `12 ≤ |L_3| ≤ 13`, `C2`)

Uses the shared `D6Star` engine, `d6_color`, `close_of_k7_precover_free4`,
`close_k7_C2_T7_n4_1`, and `close_k7_C2_T6_n4_1` to derive `False` from `hMcore`.
-/

namespace E19D6N4Engine
open Finset
open scoped Classical
abbrev Block13 := Finset (Fin 13)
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
def D6Star.hit {L : Finset Block13} (H : D6Star L) (t : Block13) : Finset (Fin 6) :=
  t.image H.colOf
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
namespace E19D6N4Color
open Finset E19D6N4Engine
open scoped Classical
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
    ·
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
    ·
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
    ·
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
private lemma match5_of_C2 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T5 : Finset Block13)
    (hT5_sub : T5 ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT5_card : T5.card = 5)
    (hn4 : (T5.filter fun b => b.card = 4).card ≤ 2)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T5, c0 ∈ H.hit t)
    (hno4 : ∀ ca cb : Fin 6, ca ≠ cb → ca ≠ c0 → cb ≠ c0 →
      (T5.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t).card ≤ 3) :
    ∃ f : ↑T5 → Fin 6, Function.Injective f ∧ ∀ t : ↑T5, f t ∈ H.avail t.1 := by
  have hhall : ∀ A : Finset ↑T5, A.card ≤ (A.biUnion fun t => H.avail t.1).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hc0_notU : c0 ∉ U := by
      intro hm; obtain ⟨t, _, hc0av⟩ := mem_biUnion.mp hm
      exact (mem_sdiff.mp hc0av).2 (hC2 t.1 t.2)
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := subset_biUnion_of_mem (fun t : ↑T5 => H.avail t.1) ht0A
      have hav := H.avail_card_eq hlin t0.1 (hT5_sub t0.2)
      have ht04 := hb4 t0.1 (mem_filter.mp (mem_filter.mp (hT5_sub t0.2)).1).1
      have := card_le_card hsub; omega
    have hA_le5 : A.card ≤ 5 := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hT5_card])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
    rcases hU_cases with h2 | h3 | h4
    · have hsub4 : A.image Subtype.val ⊆ T5.filter fun b => b.card = 4 := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav := H.avail_card_eq hlin t'.1 (hT5_sub t'.2)
        have hleU := card_le_card (subset_biUnion_of_mem (fun x : ↑T5 => H.avail x.1) ht'A)
        have h4 := hb4 t'.1 (mem_filter.mp (mem_filter.mp (hT5_sub t'.2)).1).1
        have h3 := (mem_filter.mp (mem_filter.mp (hT5_sub t'.2)).1).2
        change (H.avail t'.1).card ≤ U.card at hleU; omega
      have hc := (card_le_card hsub4).trans hn4
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    ·
      have hc0_in : c0 ∈ Finset.univ \ U := mem_sdiff.mpr ⟨mem_univ _, hc0_notU⟩
      have her2 : ((Finset.univ \ U).erase c0).card = 2 := by
        rw [card_erase_of_mem hc0_in, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h3]
      obtain ⟨ca, cb, hne, heq⟩ := card_eq_two.mp her2
      have hca_er : ca ∈ (Finset.univ \ U).erase c0 := heq ▸ mem_insert_self ca {cb}
      have hcb_er : cb ∈ (Finset.univ \ U).erase c0 := heq ▸ mem_insert_of_mem (mem_singleton_self cb)
      have hsub : A.image Subtype.val ⊆ T5.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mem_filter.mpr ⟨t'.2, hnotU ca (mem_of_mem_erase hca_er), hnotU cb (mem_of_mem_erase hcb_er)⟩
      have hc := (card_le_card hsub).trans (hno4 ca cb hne (mem_erase.mp hca_er).1 (mem_erase.mp hcb_er).1)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    ·
      have hc0_in : c0 ∈ Finset.univ \ U := mem_sdiff.mpr ⟨mem_univ _, hc0_notU⟩
      have her1 : ((Finset.univ \ U).erase c0).card = 1 := by
        rw [card_erase_of_mem hc0_in, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4]
      obtain ⟨ca, heq⟩ := card_eq_one.mp her1
      have hca_er : ca ∈ (Finset.univ \ U).erase c0 := heq ▸ mem_singleton_self ca
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c0 ∈ H.hit t ∧ ca ∈ H.hit t := by
        intro t ht; obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hca_notav : ca ∉ H.avail t'.1 := fun h => (mem_sdiff.mp (mem_of_mem_erase hca_er)).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
        simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hca_notav
        exact mem_filter.mpr ⟨hT5_sub t'.2, hC2 t'.1 t'.2, hca_notav⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin c0 ca (mem_erase.mp hca_er).1.symm)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↑T5 => H.avail t.1)).mp hhall
lemma exists_k7_1_2_of_C2 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4 : (T.filter fun b => b.card = 4).card ≤ 2)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t) :
    ∃ (t₁ t₂ : Block13), t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧ Disjoint t₁ t₂ ∧
      ∃ f : ↑((T.erase t₁).erase t₂) → Fin 6, Function.Injective f ∧
        ∀ t : ↑((T.erase t₁).erase t₂), f t ∈ H.avail t.1 := by
  have hP0_card : ((H.starTri c0).erase H.v0).card = 2 := by
    rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0]
  obtain ⟨u₀, u₁, hu01, hP0_eq⟩ := card_eq_two.mp hP0_card
  have hu_mem : ∀ x ∈ ({u₀, u₁} : Block13), x ≠ H.v0 ∧ x ∈ H.starTri c0 := fun x hx =>
    mem_erase.mp (hP0_eq ▸ hx)
  have hsplit_T : ∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t) := by
    intro t ht
    obtain ⟨x, hxt, hxcol⟩ := mem_image.mp (hC2 t ht)
    have hv0t : H.v0 ∉ t := (mem_filter.mp (hT_sub ht)).2
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    have hxs : x ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hxne, hxcol ▸ H.hcol_mem x hxne⟩
    rw [hP0_eq, mem_insert, mem_singleton] at hxs
    have hnotboth : ¬ (u₀ ∈ t ∧ u₁ ∈ t) := by
      rintro ⟨h0, h1⟩
      have htL := (mem_filter.mp (mem_filter.mp (hT_sub ht)).1).1
      have hsL := (mem_filter.mp (H.hstar_mem c0)).1
      have hts : t ≠ H.starTri c0 := fun h => hv0t (h ▸ H.hstar_v0 c0)
      have hsub : ({u₀, u₁} : Block13) ⊆ t ∩ H.starTri c0 :=
        insert_subset (mem_inter.mpr ⟨h0, (hu_mem u₀ (mem_insert_self _ _)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, (hu_mem u₁ (mem_insert_of_mem (mem_singleton_self _))).2⟩))
      have hc := (card_le_card hsub).trans (hlin t htL (H.starTri c0) hsL hts)
      rw [card_pair hu01] at hc; omega
    rcases hxs with rfl | rfl
    · exact Or.inl ⟨hxt, fun h1 => hnotboth ⟨hxt, h1⟩⟩
    · exact Or.inr ⟨hxt, fun h0 => hnotboth ⟨h0, hxt⟩⟩
  have hd_le5 : ∀ u : Fin 13, u ∈ H.starTri c0 → (T.filter fun t => u ∈ t).card ≤ 5 := by
    intro u hus
    have h12 := deg_le_12_any L hsize hlin hcov u
    have hsub : insert (H.starTri c0) (T.filter fun t => u ∈ t) ⊆
        (L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb'
      · exact mem_filter.mpr ⟨H.hstar_mem c0, hus⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hT_sub (mem_filter.mp hb').1)).1, (mem_filter.mp hb').2⟩
    have hnot : H.starTri c0 ∉ T.filter fun t => u ∈ t := fun hm =>
      (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 c0)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hc; omega
  have hcore : ∀ (u w : Fin 13), ({u, w} : Block13) = {u₀, u₁} → u ≠ w →
      4 ≤ (T.filter fun t => u ∈ t).card →
      ∃ (t₁ t₂ : Block13), t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧ Disjoint t₁ t₂ ∧
        ∃ f : ↑((T.erase t₁).erase t₂) → Fin 6, Function.Injective f ∧
          ∀ t : ↑((T.erase t₁).erase t₂), f t ∈ H.avail t.1 := by
    intro u w huw_eq huw hTu_ge4
    let Tu := T.filter fun t => u ∈ t
    let Tw := T.filter fun t => w ∈ t
    have hdisj_uw : Disjoint Tu Tw := disjoint_left.mpr fun t h1 h2 => by
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      have hu_in : u ∈ ({u₀, u₁} : Block13) := huw_eq ▸ mem_insert_self u {w}
      have hw_in : w ∈ ({u₀, u₁} : Block13) := huw_eq ▸ mem_insert_of_mem (mem_singleton_self w)
      rcases mem_insert.mp hu_in with rfl | hu1
      · rcases mem_insert.mp hw_in with rfl | hw1
        · exact huw rfl
        · have hw_eq : w = u₁ := mem_singleton.mp hw1
          rcases hsplit_T t h1'.1 with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact hnot (hw_eq ▸ h2'.2)
          · exact hnot h1'.2
      · have hu_eq : u = u₁ := mem_singleton.mp hu1
        rcases mem_insert.mp hw_in with rfl | hw1
        · rcases hsplit_T t h1'.1 with ⟨_, hnot⟩ | ⟨_, hnot⟩
          · exact hnot (hu_eq ▸ h1'.2)
          · exact hnot h2'.2
        · exact huw (hu_eq.trans (mem_singleton.mp hw1).symm)
    have hunion_uw : Tu ∪ Tw = T := by
      ext t; simp only [Tu, Tw, mem_union, mem_filter]
      constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht
        have hu_in : u ∈ ({u₀, u₁} : Block13) := huw_eq ▸ mem_insert_self u {w}
        have hw_in : w ∈ ({u₀, u₁} : Block13) := huw_eq ▸ mem_insert_of_mem (mem_singleton_self w)
        rcases hsplit_T t ht with ⟨h0, _⟩ | ⟨h1, _⟩
        · have h0in : u₀ ∈ ({u, w} : Block13) := huw_eq.symm ▸ mem_insert_self u₀ {u₁}
          rcases mem_insert.mp h0in with rfl | h0w
          · exact Or.inl ⟨ht, h0⟩
          · exact Or.inr ⟨ht, mem_singleton.mp h0w ▸ h0⟩
        · have h1in : u₁ ∈ ({u, w} : Block13) := huw_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u₁)
          rcases mem_insert.mp h1in with rfl | h1w
          · exact Or.inl ⟨ht, h1⟩
          · exact Or.inr ⟨ht, mem_singleton.mp h1w ▸ h1⟩
    have hsum7 : Tu.card + Tw.card = 7 := by
      rw [← card_union_of_disjoint hdisj_uw, hunion_uw, hT7]
    have hTu_ge4' : 4 ≤ Tu.card := hTu_ge4
    have hTu_le5 : Tu.card ≤ 5 := hd_le5 u (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2
    have hTw_ge2 : 2 ≤ Tw.card := by omega
    have hTw_le3 : Tw.card ≤ 3 := by omega
    have hmeet_le : ∀ y ∈ Tw, (Tu.filter fun x => ¬ Disjoint x y).card ≤ y.card - 1 := by
      intro y hyTw
      have hyT : y ∈ T := (mem_filter.mp hyTw).1
      have hwy : w ∈ y := (mem_filter.mp hyTw).2
      have huy : u ∉ y := fun h => disjoint_left.mp hdisj_uw (mem_filter.mpr ⟨hyT, h⟩) hyTw
      have hmap : ∀ x ∈ Tu.filter fun x => ¬ Disjoint x y, ∃ z ∈ y.erase w, z ∈ x := by
        intro x hx
        have hxTu : x ∈ Tu := (mem_filter.mp hx).1
        obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
        have hzw : z ≠ w := fun h => disjoint_left.mp hdisj_uw hxTu (mem_filter.mpr ⟨(mem_filter.mp hxTu).1, h ▸ hzx⟩)
        exact ⟨z, mem_erase.mpr ⟨hzw, hzy⟩, hzx⟩
      have hle : (Tu.filter fun x => ¬ Disjoint x y).card ≤ (y.erase w).card := by
        refine card_le_card_of_injOn (fun x => if h : x ∈ Tu.filter fun x => ¬ Disjoint x y then (hmap x h).choose else w)
          (fun x hx => by
            have hx' := mem_coe.mp hx; dsimp only; rw [dif_pos hx']; exact mem_coe.mpr (hmap x hx').choose_spec.1)
          (fun x1 h1 x2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
            dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            set z := (hmap x1 h1').choose
            have hz1 : z ∈ x1 := (hmap x1 h1').choose_spec.2
            have hz2 : z ∈ x2 := by have h := (hmap x2 h2').choose_spec.2; rwa [← heq] at h
            have hzy : z ∈ y := mem_of_mem_erase (hmap x1 h1').choose_spec.1
            have hzu : z ≠ u := fun h => huy (h ▸ hzy)
            have hx1Tu := (mem_filter.mp h1').1; have hx2Tu := (mem_filter.mp h2').1
            have hsub : ({u, z} : Block13) ⊆ x1 ∩ x2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp hx1Tu).2, (mem_filter.mp hx2Tu).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1, hz2⟩))
            have hc := (card_le_card hsub).trans (hlin x1 (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hx1Tu).1)).1).1
              x2 (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hx2Tu).1)).1).1 hne)
            rw [card_pair hzu.symm] at hc; omega)
      rwa [card_erase_of_mem hwy] at hle
    have hside_le2 : ∀ (Sside : Finset Block13) (v : Fin 13), Sside ⊆ T.filter (fun t => v ∈ t) →
        v ∈ H.starTri c0 → ∀ ca : Fin 6, ca ≠ c0 →
        (Sside.filter fun t => ca ∈ H.hit t).card ≤ 2 := by
      intro Sside v hSside hv_s ca hca0
      let Pca := (H.starTri ca).erase H.v0
      have hPca : Pca.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 ca), H.hstar_card ca]
      have hmap : ∀ t ∈ Sside.filter fun t => ca ∈ H.hit t, ∃ z ∈ Pca, z ∈ t := by
        intro t ht
        have htT := (mem_filter.mp (hSside (mem_filter.mp ht).1)).1
        obtain ⟨z, hzt, hzc⟩ := mem_image.mp (mem_filter.mp ht).2
        have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub htT)).2 (h ▸ hzt)
        exact ⟨z, mem_erase.mpr ⟨hzne, hzc ▸ H.hcol_mem z hzne⟩, hzt⟩
      have hle : (Sside.filter fun t => ca ∈ H.hit t).card ≤ Pca.card := by
        refine card_le_card_of_injOn (fun t => if h : t ∈ Sside.filter fun t => ca ∈ H.hit t then (hmap t h).choose else H.v0)
          (fun t ht => by
            have ht' := mem_coe.mp ht; dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hmap t ht').choose_spec.1)
          (fun t1 h1 t2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
            dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            set z := (hmap t1 h1').choose
            have hzP : z ∈ Pca := (hmap t1 h1').choose_spec.1
            have hz1 : z ∈ t1 := (hmap t1 h1').choose_spec.2
            have hz2 : z ∈ t2 := by have h := (hmap t2 h2').choose_spec.2; rwa [← heq] at h
            have hzv : z ≠ v := by
              intro rfl
              have h1c := H.hcol_unique z (mem_erase.mp hzP).1 ca (mem_erase.mp hzP).2
              have h2c := H.hcol_unique z (mem_erase.mp hzP).1 c0 hv_s
              exact hca0 (h1c.symm.trans h2c)
            have ht1 := hSside (mem_filter.mp h1').1; have ht2 := hSside (mem_filter.mp h2').1
            have hsub : ({v, z} : Block13) ⊆ t1 ∩ t2 :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1, hz2⟩))
            have hc := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp ht1).1)).1).1
              t2 (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp ht2).1)).1).1 hne)
            rw [card_pair hzv.symm] at hc; omega)
      omega
    have hfinish : ∀ x ∈ Tu, ∀ y ∈ Tw, Disjoint x y →
        (∀ ca cb : Fin 6, ca ≠ cb → ca ≠ c0 → cb ≠ c0 →
          (((T.erase x).erase y).filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t).card ≤ 3) →
        ∃ (t₁ t₂ : Block13), t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧ Disjoint t₁ t₂ ∧
          ∃ f : ↑((T.erase t₁).erase t₂) → Fin 6, Function.Injective f ∧
            ∀ t : ↑((T.erase t₁).erase t₂), f t ∈ H.avail t.1 := by
      intro x hxTu y hyTw hdj hno4
      have hxT : x ∈ T := (mem_filter.mp hxTu).1
      have hyT : y ∈ T := (mem_filter.mp hyTw).1
      have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_uw hxTu (h ▸ hyTw)
      have hT5_sub : (T.erase x).erase y ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b :=
        (erase_subset _ _).trans ((erase_subset _ _).trans hT_sub)
      have hT5_card : ((T.erase x).erase y).card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyT⟩), card_erase_of_mem hxT, hT7]
      have hn4' : (((T.erase x).erase y).filter fun b => b.card = 4).card ≤ 2 :=
        (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))).trans hn4
      have hC2' : ∀ t ∈ (T.erase x).erase y, c0 ∈ H.hit t := fun t ht =>
        hC2 t (mem_of_mem_erase (mem_of_mem_erase ht))
      obtain ⟨f, hfinj, hfav⟩ := match5_of_C2 H hlin hb4 _ hT5_sub hT5_card hn4' c0 hC2' hno4
      exact ⟨x, y, hxT, hyT, hxy, hdj, f, hfinj, hfav⟩
    by_cases hTw2 : Tw.card = 2
    · obtain ⟨y, hyTw⟩ := card_pos.mp (by omega : 0 < Tw.card)
      have hlt : (Tu.filter fun x => ¬ Disjoint x y).card < Tu.card := by
        have h1 := hmeet_le y hyTw
        have h2 := hb4 y (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hyTw).1)).1).1
        omega
      have hex_x : ∃ x ∈ Tu, Disjoint x y := by
        by_contra hall; push Not at hall
        have : Tu ⊆ Tu.filter fun x => ¬ Disjoint x y := fun x hx => mem_filter.mpr ⟨hx, hall x hx⟩
        have := card_le_card this; omega
      obtain ⟨x, hxTu, hdj⟩ := hex_x
      refine hfinish x hxTu y hyTw hdj fun ca cb _ hca0 _ => ?_
      let F := ((T.erase x).erase y).filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t
      have hF_sub : F ⊆ (Tu.filter fun t => ca ∈ H.hit t) ∪ (Tw.erase y) := by
        intro t ht
        have htT : t ∈ T := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp ht).1)
        have hty : t ≠ y := (mem_erase.mp (mem_filter.mp ht).1).1
        have hmem : t ∈ Tu ∪ Tw := hunion_uw.symm ▸ htT
        rcases mem_union.mp hmem with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨h1, (mem_filter.mp ht).2.1⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hty, h2⟩)
      have hc := (card_le_card hF_sub).trans (card_union_le _ _)
      have h1 := hside_le2 Tu u Subset.rfl (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2 ca hca0
      rw [card_erase_of_mem hyTw, hTw2] at hc
      change F.card ≤ 3; omega
    · have hTw3 : Tw.card = 3 := by omega
      have hTu4 : Tu.card = 4 := by omega
      by_cases hexF : ∃ ca cb : Fin 6, ca ≠ cb ∧ ca ≠ c0 ∧ cb ≠ c0 ∧
          4 ≤ (T.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t).card
      · obtain ⟨ca, cb, hcab, hca0, hcb0, hF4⟩ := hexF
        let F := T.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t
        have hFu_le2 : (F ∩ Tu).card ≤ 2 :=
          (card_le_card (show F ∩ Tu ⊆ Tu.filter fun t => ca ∈ H.hit t from fun t ht =>
            mem_filter.mpr ⟨(mem_inter.mp ht).2, (mem_filter.mp (mem_inter.mp ht).1).2.1⟩)).trans
            (hside_le2 Tu u Subset.rfl (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2 ca hca0)
        have hFw_le2 : (F ∩ Tw).card ≤ 2 :=
          (card_le_card (show F ∩ Tw ⊆ Tw.filter fun t => ca ∈ H.hit t from fun t ht =>
            mem_filter.mpr ⟨(mem_inter.mp ht).2, (mem_filter.mp (mem_inter.mp ht).1).2.1⟩)).trans
            (hside_le2 Tw w Subset.rfl (hu_mem w (huw_eq ▸ mem_insert_of_mem (mem_singleton_self w))).2 ca hca0)
        have hF_un : F = (F ∩ Tu) ∪ (F ∩ Tw) := by
          rw [← inter_union_distrib_left, hunion_uw, inter_eq_left.mpr (filter_subset _ _)]
        have hF_card : F.card = (F ∩ Tu).card + (F ∩ Tw).card := by
          calc F.card = ((F ∩ Tu) ∪ (F ∩ Tw)).card := congrArg card hF_un
            _ = (F ∩ Tu).card + (F ∩ Tw).card :=
              card_union_of_disjoint (hdisj_uw.mono inter_subset_right inter_subset_right)
        have hF4' : 4 ≤ F.card := hF4
        have hFu2 : (F ∩ Tu).card = 2 := by omega
        have hFw2 : (F ∩ Tw).card = 2 := by omega
        have hF_eq4 : F.card = 4 := by omega
        have hex_y : ∃ y ∈ F ∩ Tw, ∀ y' ∈ F ∩ Tw, y'.card = 4 → y.card = 4 := by
          by_cases h4 : ∃ y4 ∈ F ∩ Tw, y4.card = 4
          · obtain ⟨y4, hy4, hc4⟩ := h4; exact ⟨y4, hy4, fun _ _ _ => hc4⟩
          · push Not at h4
            obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < (F ∩ Tw).card)
            exact ⟨y0, hy0, fun y' hy' hc4 => absurd hc4 (h4 y' hy')⟩
        obtain ⟨y, hyFw, hy_pref⟩ := hex_y
        have hyF : y ∈ F := (mem_inter.mp hyFw).1
        have hyTw : y ∈ Tw := (mem_inter.mp hyFw).2
        have hy_hits_Fu : ∀ x ∈ F ∩ Tu, ¬ Disjoint x y := by
          intro x hxFu hdj
          have hFu_er : ((F ∩ Tu).erase x).card = 1 := by rw [card_erase_of_mem hxFu, hFu2]
          obtain ⟨x', hx'_eq⟩ := card_eq_one.mp hFu_er
          have hx'mem : x' ∈ (F ∩ Tu).erase x := hx'_eq ▸ mem_singleton_self x'
          have hxx' : x' ≠ x := (mem_erase.mp hx'mem).1
          have hx'Fu : x' ∈ F ∩ Tu := mem_of_mem_erase hx'mem
          obtain ⟨za, hzay, hzac⟩ := mem_image.mp (mem_filter.mp hyF).2.1
          obtain ⟨zb, hzby, hzbc⟩ := mem_image.mp (mem_filter.mp hyF).2.2
          have hzane : za ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp hyF).1)).2 (h ▸ hzay)
          have hzbne : zb ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp hyF).1)).2 (h ▸ hzby)
          have hza_s : za ∈ (H.starTri ca).erase H.v0 := mem_erase.mpr ⟨hzane, hzac ▸ H.hcol_mem za hzane⟩
          have hzb_s : zb ∈ (H.starTri cb).erase H.v0 := mem_erase.mpr ⟨hzbne, hzbc ▸ H.hcol_mem zb hzbne⟩
          have hza_notx : za ∉ x := fun h => disjoint_left.mp hdj h hzay
          have hzb_notx : zb ∉ x := fun h => disjoint_left.mp hdj h hzby
          obtain ⟨xa, hxax, hxac⟩ := mem_image.mp (mem_filter.mp (mem_inter.mp hxFu).1).2.1
          obtain ⟨xb, hxbx, hxbc⟩ := mem_image.mp (mem_filter.mp (mem_inter.mp hxFu).1).2.2
          obtain ⟨xa', hxa'x', hxa'c⟩ := mem_image.mp (mem_filter.mp (mem_inter.mp hx'Fu).1).2.1
          obtain ⟨xb', hxb'x', hxb'c⟩ := mem_image.mp (mem_filter.mp (mem_inter.mp hx'Fu).1).2.2
          have hxane : xa ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hxFu).1).1)).2 (h ▸ hxax)
          have hxbne : xb ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hxFu).1).1)).2 (h ▸ hxbx)
          have hxa'ne : xa' ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hx'Fu).1).1)).2 (h ▸ hxa'x')
          have hxb'ne : xb' ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hx'Fu).1).1)).2 (h ▸ hxb'x')
          have hxa_s : xa ∈ (H.starTri ca).erase H.v0 := mem_erase.mpr ⟨hxane, hxac ▸ H.hcol_mem xa hxane⟩
          have hxb_s : xb ∈ (H.starTri cb).erase H.v0 := mem_erase.mpr ⟨hxbne, hxbc ▸ H.hcol_mem xb hxbne⟩
          have hxa'_s : xa' ∈ (H.starTri ca).erase H.v0 := mem_erase.mpr ⟨hxa'ne, hxa'c ▸ H.hcol_mem xa' hxa'ne⟩
          have hxb'_s : xb' ∈ (H.starTri cb).erase H.v0 := mem_erase.mpr ⟨hxb'ne, hxb'c ▸ H.hcol_mem xb' hxb'ne⟩
          have hxa_ne_za : xa ≠ za := fun h => hza_notx (h ▸ hxax)
          have hxb_ne_zb : xb ≠ zb := fun h => hzb_notx (h ▸ hxbx)
          have hxa'_ne_xa : xa' ≠ xa := by
            intro h
            have hxu : u ∈ x := (mem_filter.mp (mem_inter.mp hxFu).2).2
            have hx'u : u ∈ x' := (mem_filter.mp (mem_inter.mp hx'Fu).2).2
            have hxau : xa ≠ u := fun heq => hca0 ((H.hcol_unique xa hxane ca (mem_erase.mp hxa_s).2).symm.trans
              (H.hcol_unique xa hxane c0 (heq ▸ (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2)))
            have hsub : ({u, xa} : Block13) ⊆ x' ∩ x :=
              insert_subset (mem_inter.mpr ⟨hx'u, hxu⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hxa'x', hxax⟩))
            have hc := (card_le_card hsub).trans (hlin x' (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hx'Fu).1).1)).1).1
              x (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hxFu).1).1)).1).1 hxx')
            rw [card_pair hxau.symm] at hc; omega
          have hxb'_ne_xb : xb' ≠ xb := by
            intro h
            have hxu : u ∈ x := (mem_filter.mp (mem_inter.mp hxFu).2).2
            have hx'u : u ∈ x' := (mem_filter.mp (mem_inter.mp hx'Fu).2).2
            have hxbu : xb ≠ u := fun heq => hcb0 ((H.hcol_unique xb hxbne cb (mem_erase.mp hxb_s).2).symm.trans
              (H.hcol_unique xb hxbne c0 (heq ▸ (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2)))
            have hsub : ({u, xb} : Block13) ⊆ x' ∩ x :=
              insert_subset (mem_inter.mpr ⟨hx'u, hxu⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hxb'x', hxbx⟩))
            have hc := (card_le_card hsub).trans (hlin x' (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hx'Fu).1).1)).1).1
              x (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hxFu).1).1)).1).1 hxx')
            rw [card_pair hxbu.symm] at hc; omega
          have hPca_eq : (H.starTri ca).erase H.v0 = {xa, za} := (eq_of_subset_of_card_le
            (insert_subset hxa_s (singleton_subset_iff.mpr hza_s))
            (by rw [card_pair hxa_ne_za, card_erase_of_mem (H.hstar_v0 ca), H.hstar_card ca])).symm
          have hPcb_eq : (H.starTri cb).erase H.v0 = {xb, zb} := (eq_of_subset_of_card_le
            (insert_subset hxb_s (singleton_subset_iff.mpr hzb_s))
            (by rw [card_pair hxb_ne_zb, card_erase_of_mem (H.hstar_v0 cb), H.hstar_card cb])).symm
          have hxa'_eq : xa' = za := by
            rw [hPca_eq, mem_insert, mem_singleton] at hxa'_s; exact hxa'_s.resolve_left hxa'_ne_xa
          have hxb'_eq : xb' = zb := by
            rw [hPcb_eq, mem_insert, mem_singleton] at hxb'_s; exact hxb'_s.resolve_left hxb'_ne_xb
          have hzab : za ≠ zb := fun h => hcab (hzac.symm.trans (h ▸ hzbc))
          have hx'y_ne : x' ≠ y := fun h => disjoint_left.mp hdisj_uw (mem_inter.mp hx'Fu).2 (h ▸ hyTw)
          have hsub : ({za, zb} : Block13) ⊆ x' ∩ y :=
            insert_subset (mem_inter.mpr ⟨hxa'_eq ▸ hxa'x', hzay⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxb'_eq ▸ hxb'x', hzby⟩))
          have hc := (card_le_card hsub).trans (hlin x' (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_inter.mp hx'Fu).1).1)).1).1
            y (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hyF).1)).1).1 hx'y_ne)
          rw [card_pair hzab] at hc; omega
        have hex_x : ∃ x ∈ Tu \ F, Disjoint x y := by
          by_contra hall; push Not at hall
          have hsub : Tu ⊆ Tu.filter fun x => ¬ Disjoint x y := fun x hx => by
            by_cases hxF : x ∈ F
            · exact mem_filter.mpr ⟨hx, hy_hits_Fu x (mem_inter.mpr ⟨hxF, hx⟩)⟩
            · exact mem_filter.mpr ⟨hx, hall x (mem_sdiff.mpr ⟨hx, hxF⟩)⟩
          have hc := (card_le_card hsub).trans (hmeet_le y hyTw)
          have hy4 := hb4 y (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hyTw).1)).1).1
          omega
        obtain ⟨x, hx_sdiff, hdj⟩ := hex_x
        have hxTu : x ∈ Tu := (mem_sdiff.mp hx_sdiff).1
        have hxnotF : x ∉ F := (mem_sdiff.mp hx_sdiff).2
        refine hfinish x hxTu y hyTw hdj fun cu cv hcuv hcu0 hcv0 => ?_
        by_contra hgt3
        let F' := ((T.erase x).erase y).filter fun t => cu ∈ H.hit t ∧ cv ∈ H.hit t
        have hF'_ge4 : 4 ≤ F'.card := by change ¬ (F'.card ≤ 3) at hgt3; omega
        have hF'_subT : F' ⊆ T := fun t ht => mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp ht).1)
        have hF'u_le2 : (F' ∩ Tu).card ≤ 2 :=
          (card_le_card (show F' ∩ Tu ⊆ Tu.filter fun t => cu ∈ H.hit t from fun t ht =>
            mem_filter.mpr ⟨(mem_inter.mp ht).2, (mem_filter.mp (mem_inter.mp ht).1).2.1⟩)).trans
            (hside_le2 Tu u Subset.rfl (hu_mem u (huw_eq ▸ mem_insert_self u {w})).2 cu hcu0)
        have hF'w_le2 : (F' ∩ Tw).card ≤ 2 :=
          (card_le_card (show F' ∩ Tw ⊆ Tw.filter fun t => cu ∈ H.hit t from fun t ht =>
            mem_filter.mpr ⟨(mem_inter.mp ht).2, (mem_filter.mp (mem_inter.mp ht).1).2.1⟩)).trans
            (hside_le2 Tw w Subset.rfl (hu_mem w (huw_eq ▸ mem_insert_of_mem (mem_singleton_self w))).2 cu hcu0)
        have hF'_un : F' = (F' ∩ Tu) ∪ (F' ∩ Tw) := by
          rw [← inter_union_distrib_left, hunion_uw, inter_eq_left.mpr hF'_subT]
        have hF'_card : F'.card = (F' ∩ Tu).card + (F' ∩ Tw).card := by
          calc F'.card = ((F' ∩ Tu) ∪ (F' ∩ Tw)).card := congrArg card hF'_un
            _ = (F' ∩ Tu).card + (F' ∩ Tw).card :=
              card_union_of_disjoint (hdisj_uw.mono inter_subset_right inter_subset_right)
        have hF'u2 : (F' ∩ Tu).card = 2 := by omega
        have hF'w2 : (F' ∩ Tw).card = 2 := by omega
        have hF'w_eq : F' ∩ Tw = Tw.erase y := eq_of_subset_of_card_le
          (fun t ht => mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp (mem_inter.mp ht).1).1).1, (mem_inter.mp ht).2⟩)
          (by rw [card_erase_of_mem hyTw, hTw3, hF'w2])
        obtain ⟨y2, hy2_mem⟩ := card_pos.mp (by rw [card_erase_of_mem hyFw, hFw2]; omega : 0 < ((F ∩ Tw).erase y).card)
        have hy2_ne_y : y2 ≠ y := (mem_erase.mp hy2_mem).1
        have hy2_Fw : y2 ∈ F ∩ Tw := mem_of_mem_erase hy2_mem
        have hy2_F' : y2 ∈ F' := (mem_inter.mp (hF'w_eq.symm ▸ mem_erase.mpr ⟨hy2_ne_y, (mem_inter.mp hy2_Fw).2⟩)).1
        have hTw_sdiff : (Tw \ F).card = 1 := by
          have := card_sdiff_add_card_inter Tw F; rw [inter_comm, hFw2, hTw3] at this; omega
        obtain ⟨z, hz_mem⟩ := card_pos.mp (by omega : 0 < (Tw \ F).card)
        have hzTw : z ∈ Tw := (mem_sdiff.mp hz_mem).1
        have hznotF : z ∉ F := (mem_sdiff.mp hz_mem).2
        have hz_ne_y : z ≠ y := fun h => hznotF (h ▸ hyF)
        have hz_F' : z ∈ F' := (mem_inter.mp (hF'w_eq.symm ▸ mem_erase.mpr ⟨hz_ne_y, hzTw⟩)).1
        have hex_w0 : ∃ w0 ∈ F' ∩ (F ∩ Tu), True := by
          by_contra hempty; push Not at hempty
          have hsub : F' ∩ Tu ⊆ (Tu \ F).erase x := fun t ht =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_inter.mp ht).1).1).2).1,
              mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun htF => hempty t (mem_inter.mpr ⟨(mem_inter.mp ht).1, mem_inter.mpr ⟨htF, (mem_inter.mp ht).2⟩⟩)⟩⟩
          have hTu_sdiff : (Tu \ F).card = 2 := by
            have := card_sdiff_add_card_inter Tu F; rw [inter_comm, hFu2, hTu4] at this; omega
          have hx_in : x ∈ Tu \ F := mem_sdiff.mpr ⟨hxTu, hxnotF⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem hx_in, hTu_sdiff, hF'u2] at hc; omega
        obtain ⟨w0, hw0_mem, _⟩ := hex_w0
        have hw0_F' : w0 ∈ F' := (mem_inter.mp hw0_mem).1
        have hw0_Fu : w0 ∈ F ∩ Tu := (mem_inter.mp hw0_mem).2
        have hex_cw : ∃ cw : Fin 6, cw ∈ ({cu, cv} : Finset (Fin 6)) ∧ cw ≠ c0 ∧ cw ≠ ca ∧ cw ≠ cb := by
          by_contra hall; push Not at hall
          have hcu_in : cu = ca ∨ cu = cb := by
            by_contra h; push Not at h; exact h.2 (hall cu (mem_insert_self _ _) hcu0 h.1)
          have hcv_in : cv = ca ∨ cv = cb := by
            by_contra h; push Not at h; exact h.2 (hall cv (mem_insert_of_mem (mem_singleton_self _)) hcv0 h.1)
          have hz_ab : ca ∈ H.hit z ∧ cb ∈ H.hit z := by
            have hz_uv := (mem_filter.mp hz_F').2
            rcases hcu_in with rfl | rfl <;> rcases hcv_in with rfl | rfl
            · exact absurd rfl hcuv
            · exact hz_uv
            · exact ⟨hz_uv.2, hz_uv.1⟩
            · exact absurd rfl hcuv
          exact hznotF (mem_filter.mpr ⟨(mem_filter.mp hzTw).1, hz_ab⟩)
        obtain ⟨cw, hcw_uv, hcw0, hcwa, hcwb⟩ := hex_cw
        have h4_of_both : ∀ t ∈ F, t ∈ F' → t.card = 4 := fun t htF htF' => by
          have htT : t ∈ T := (mem_filter.mp htF).1
          have hcw_hit : cw ∈ H.hit t := by
            rcases mem_insert.mp hcw_uv with rfl | hcv'
            · exact (mem_filter.mp htF').2.1
            · exact (mem_singleton.mp hcv') ▸ (mem_filter.mp htF').2.2
          have hsub4 : ({c0, ca, cb, cw} : Finset (Fin 6)) ⊆ H.hit t :=
            insert_subset (hC2 t htT) (insert_subset (mem_filter.mp htF).2.1
              (insert_subset (mem_filter.mp htF).2.2 (singleton_subset_iff.mpr hcw_hit)))
          have hc4 : ({c0, ca, cb, cw} : Finset (Fin 6)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcwb.symm]
            · simp [hcab, hcwa.symm]
            · simp [hca0.symm, hcb0.symm, hcw0.symm]
          have hle := (card_le_card hsub4).trans (le_of_eq (H.hit_card_eq hlin t (hT_sub htT)))
          have hle4 := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
          omega
        have hy2_4 : y2.card = 4 := h4_of_both y2 (mem_inter.mp hy2_Fw).1 hy2_F'
        have hy_4 : y.card = 4 := hy_pref y2 hy2_Fw hy2_4
        have hw0_4 : w0.card = 4 := h4_of_both w0 (mem_inter.mp hw0_Fu).1 hw0_F'
        have hw0_ne_y : w0 ≠ y := fun h => disjoint_left.mp hdisj_uw (mem_inter.mp hw0_Fu).2 (h ▸ hyTw)
        have hw0_ne_y2 : w0 ≠ y2 := fun h => disjoint_left.mp hdisj_uw (mem_inter.mp hw0_Fu).2 (h ▸ (mem_inter.mp hy2_Fw).2)
        have hsub3 : ({w0, y, y2} : Finset Block13) ⊆ T.filter fun b => b.card = 4 :=
          insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hw0_Fu).1).1, hw0_4⟩)
            (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hyTw).1, hy_4⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hy2_Fw).1).1, hy2_4⟩)))
        have hc3 : ({w0, y, y2} : Finset Block13).card = 3 := by
          rw [card_insert_of_notMem, card_pair hy2_ne_y.symm]
          simp [hw0_ne_y, hw0_ne_y2]
        have := (card_le_card hsub3).trans hn4; omega
      · push Not at hexF
        obtain ⟨y, hyTw⟩ := card_pos.mp (by omega : 0 < Tw.card)
        have hex_x : ∃ x ∈ Tu, Disjoint x y := by
          by_contra hall; push Not at hall
          have hsub : Tu ⊆ Tu.filter fun x => ¬ Disjoint x y := fun x hx => mem_filter.mpr ⟨hx, hall x hx⟩
          have hc := (card_le_card hsub).trans (hmeet_le y hyTw)
          have hy4 := hb4 y (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hyTw).1)).1).1
          omega
        obtain ⟨x, hxTu, hdj⟩ := hex_x
        refine hfinish x hxTu y hyTw hdj fun ca cb hcab hca0 hcb0 => ?_
        have hlt := hexF ca cb hcab hca0 hcb0
        have hsub : ((T.erase x).erase y).filter (fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t) ⊆
            T.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t :=
          filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _))
        have := card_le_card hsub; omega
  have hsum_T : (T.filter fun t => u₀ ∈ t).card + (T.filter fun t => u₁ ∈ t).card = 7 := by
    have hdj : Disjoint (T.filter fun t => u₀ ∈ t) (T.filter fun t => u₁ ∈ t) :=
      disjoint_left.mpr fun t h0 h1 => (hsplit_T t (mem_filter.mp h0).1).elim
        (fun h => h.2 (mem_filter.mp h1).2) (fun h => h.2 (mem_filter.mp h0).2)
    have hun : (T.filter fun t => u₀ ∈ t) ∪ (T.filter fun t => u₁ ∈ t) = T := by
      ext t; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
        fun ht => (hsplit_T t ht).elim (fun h => Or.inl ⟨ht, h.1⟩) (fun h => Or.inr ⟨ht, h.1⟩)⟩
    rw [← card_union_of_disjoint hdj, hun, hT7]
  by_cases h0 : 4 ≤ (T.filter fun t => u₀ ∈ t).card
  · exact hcore u₀ u₁ rfl hu01 h0
  · exact hcore u₁ u₀ (pair_comm u₁ u₀) hu01.symm (by omega)
end E19D6N4Color
namespace E19D6N4K6
open Finset E19D6N4Engine E19D6N4Color
open scoped Classical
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
lemma avail_lb_no_v0_hit {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (B A : Block13) (hAL : A ∈ L) (hA3 : 3 ≤ A.card)
    (v : Fin 13) (hvB : v ∉ B) (hvA : v ∈ A) (hAB : (A ∩ B).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card + B.card := by
  obtain ⟨w₀, hw₀⟩ := hAB
  have hw₀A := (mem_inter.mp hw₀).1; have hw₀B := (mem_inter.mp hw₀).2
  have hvw₀ : v ≠ w₀ := fun h => hvB (h ▸ hw₀B)
  let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  have hsp : (E2.filter fun e => Disjoint e B).card + (E2.filter fun e => ¬ Disjoint e B).card = E2.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
  suffices hle : (E2.filter fun e => ¬ Disjoint e B).card ≤ (B.erase w₀).card by
    have he := card_erase_of_mem hw₀B; have hpos : 1 ≤ B.card := card_pos.mpr ⟨w₀, hw₀B⟩
    dsimp only [E2] at hsp hle; omega
  have hex : ∀ e ∈ E2.filter (fun e => ¬ Disjoint e B), ∃ w ∈ B.erase w₀, w ∈ e := fun e he => by
    obtain ⟨w, hwe, hwB⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    have heL := (mem_filter.mp (mem_filter.mp he).1).1
    have he2 := (mem_filter.mp (mem_filter.mp he).1).2.1
    have hve := (mem_filter.mp (mem_filter.mp he).1).2.2
    have hww₀ : w ≠ w₀ := by
      intro h; subst w
      have hne_eA : e ≠ A := fun h => by rw [h] at he2; omega
      have hsub : ({v, w₀} : Finset (Fin 13)) ⊆ e ∩ A := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx2
        · exact mem_inter.mpr ⟨hve, hvA⟩
        · rw [mem_singleton.mp hx2]; exact mem_inter.mpr ⟨hwe, hw₀A⟩
      have h2c := card_le_card hsub; rw [card_pair hvw₀] at h2c
      have := hlin e heL A hAL hne_eA; omega
    exact ⟨w, mem_erase.mpr ⟨hww₀, hwB⟩, hwe⟩
  refine card_le_card_of_injOn (fun e => if h : ∃ w ∈ B.erase w₀, w ∈ e then h.choose else v)
    (fun e he => by
      have h := hex e (mem_coe.mp he)
      dsimp only; rw [dif_pos h]; exact mem_coe.mpr h.choose_spec.1)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h1 := hex e₁ (mem_coe.mp he₁); have h2 := hex e₂ (mem_coe.mp he₂)
      dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
      set w := h1.choose
      have hwB : w ∈ B := (mem_erase.mp h1.choose_spec.1).2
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
namespace E19D6N4C3One
open Finset E19D6N4Engine
open scoped Classical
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
end E19D6N4C3One
namespace E19D6N4Engine
open Finset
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
    False :=
  E19D6N4C3One.close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3 N0 hN0_sub hN0_match hN0_disjB hN0_pdisj s hP6
    (fun v h10 hne => hP5 v (by have := deg_le_12_any L hsize hlin hcov v; omega) hne)
end E19D6N4Engine
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6
open scoped Classical
namespace E19D6N4C2T7One
lemma c2_structure_n4_1 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_67 : T.card = 6 ∨ T.card = 7)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hno5 : T.card = 6 → ∀ u ∈ (H.starTri c0).erase H.v0, (T.filter fun b => u ∈ b).card ≤ 4) :
    ∃ u₀ u₁ : Fin 13, u₀ ≠ u₁ ∧ (H.starTri c0).erase H.v0 = {u₀, u₁} ∧
      (∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t)) ∧
      2 ≤ (T.filter fun b => u₀ ∈ b).card ∧
      2 ≤ (T.filter fun b => u₁ ∈ b).card ∧
      ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, (T.filter fun b => v ∈ b).card ≤ 2 := by
  have hP0_card : ((H.starTri c0).erase H.v0).card = 2 := by
    rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0]
  obtain ⟨u₀, u₁, hu01, hP0_eq⟩ := card_eq_two.mp hP0_card
  have hu_mem : ∀ x ∈ ({u₀, u₁} : Block13), x ≠ H.v0 ∧ x ∈ H.starTri c0 := fun x hx =>
    mem_erase.mp (hP0_eq ▸ hx)
  have hsplit_T : ∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t) := by
    intro t ht
    obtain ⟨x, hxt, hxcol⟩ := mem_image.mp (hC2 t ht)
    have hv0t : H.v0 ∉ t := (mem_filter.mp (hT_sub ht)).2
    have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    have hxs : x ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hxne, hxcol ▸ H.hcol_mem x hxne⟩
    rw [hP0_eq, mem_insert, mem_singleton] at hxs
    have hnotboth : ¬ (u₀ ∈ t ∧ u₁ ∈ t) := by
      rintro ⟨h0, h1⟩
      have htL := (mem_filter.mp (mem_filter.mp (hT_sub ht)).1).1
      have hsL := (mem_filter.mp (H.hstar_mem c0)).1
      have hts : t ≠ H.starTri c0 := fun h => hv0t (h ▸ H.hstar_v0 c0)
      have hsub : ({u₀, u₁} : Block13) ⊆ t ∩ H.starTri c0 :=
        insert_subset (mem_inter.mpr ⟨h0, (hu_mem u₀ (mem_insert_self _ _)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, (hu_mem u₁ (mem_insert_of_mem (mem_singleton_self _))).2⟩))
      have hc := (card_le_card hsub).trans (hlin t htL (H.starTri c0) hsL hts)
      rw [card_pair hu01] at hc; omega
    rcases hxs with rfl | rfl
    · exact Or.inl ⟨hxt, fun h1 => hnotboth ⟨hxt, h1⟩⟩
    · exact Or.inr ⟨hxt, fun h0 => hnotboth ⟨h0, hxt⟩⟩
  have hsum_u : (T.filter fun b => u₀ ∈ b).card + (T.filter fun b => u₁ ∈ b).card = T.card := by
    have hdj : Disjoint (T.filter fun b => u₀ ∈ b) (T.filter fun b => u₁ ∈ b) :=
      disjoint_left.mpr fun t h0 h1 => by
        rcases hsplit_T t (mem_filter.mp h0).1 with ⟨_, hn1⟩ | ⟨_, hn0⟩
        · exact hn1 (mem_filter.mp h1).2
        · exact hn0 (mem_filter.mp h0).2
    have hun : (T.filter fun b => u₀ ∈ b) ∪ (T.filter fun b => u₁ ∈ b) = T := by
      ext t; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1), fun ht =>
        (hsplit_T t ht).elim (fun a => Or.inl ⟨ht, a.1⟩) (fun a => Or.inr ⟨ht, a.1⟩)⟩
    rw [← card_union_of_disjoint hdj, hun]
  have hd_le5 : ∀ u : Fin 13, u ∈ H.starTri c0 → (T.filter fun b => u ∈ b).card ≤ 5 := by
    intro u hus
    have h12 := deg_le_12_any L hsize hlin hcov u
    have hsub : insert (H.starTri c0) (T.filter fun b => u ∈ b) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b :=
      insert_subset (mem_filter.mpr ⟨H.hstar_mem c0, hus⟩)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp (hT_sub (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩)
    have hnot : H.starTri c0 ∉ T.filter fun b => u ∈ b := fun hm =>
      (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 c0)
    have hc := card_le_card hsub; rw [card_insert_of_notMem hnot] at hc; omega
  have hdu0_le5 : (T.filter fun b => u₀ ∈ b).card ≤ 5 := hd_le5 u₀ (hu_mem u₀ (mem_insert_self _ _)).2
  have hdu1_le5 : (T.filter fun b => u₁ ∈ b).card ≤ 5 := hd_le5 u₁ (hu_mem u₁ (mem_insert_of_mem (mem_singleton_self _))).2
  let V10 := (univ.erase H.v0) \ {u₀, u₁}
  have hV10_card : V10.card = 10 := by
    have hsub : ({u₀, u₁} : Block13) ⊆ univ.erase H.v0 :=
      insert_subset (mem_erase.mpr ⟨(hu_mem u₀ (mem_insert_self _ _)).1, mem_univ _⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨(hu_mem u₁ (mem_insert_of_mem (mem_singleton_self _))).1, mem_univ _⟩))
    have hs := card_sdiff_add_card_eq_card hsub
    rw [card_pair hu01, card_erase_of_mem (mem_univ H.v0), card_univ, Fintype.card_fin] at hs
    change V10.card + 2 = 12 at hs; omega
  have hno5_if6 : T.card = 6 → ∀ u ∈ ({u₀, u₁} : Block13), (T.filter fun b => u ∈ b).card ≤ 4 := fun hT6 u hu => hno5 hT6 u (hP0_eq.symm ▸ hu)
  have hd_ge2 : 2 ≤ (T.filter fun b => u₀ ∈ b).card ∧ 2 ≤ (T.filter fun b => u₁ ∈ b).card := by
    rcases hT_67 with h6 | h7
    · have h0 := hno5_if6 h6 u₀ (mem_insert_self _ _)
      have h1 := hno5_if6 h6 u₁ (mem_insert_of_mem (mem_singleton_self _))
      omega
    · omega
  have hd_V10_le2 : ∀ v ∈ V10, (T.filter fun b => v ∈ b).card ≤ 2 := by
    intro v hv
    have hvne0 : v ≠ u₀ := fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_self _ _)
    have hvne1 : v ≠ u₁ := fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hsub : T.filter (fun b => v ∈ b) ⊆
        (T.filter fun b => u₀ ∈ b ∧ v ∈ b) ∪ (T.filter fun b => u₁ ∈ b ∧ v ∈ b) := fun b hb => by
      rcases hsplit_T b (mem_filter.mp hb).1 with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hb).1, h0, (mem_filter.mp hb).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hb).1, h1, (mem_filter.mp hb).2⟩)
    have hc1 : ∀ u : Fin 13, v ≠ u → (T.filter fun b => u ∈ b ∧ v ∈ b).card ≤ 1 := fun u hvu =>
      card_le_one.mpr fun b₁ h1 b₂ h2 => by
        by_contra hne
        have hsub2 : ({v, u} : Block13) ⊆ b₁ ∩ b₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩))
        have hc := (card_le_card hsub2).trans (hlin b₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp h1).1)).1).1
          b₂ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp h2).1)).1).1 hne)
        rw [card_pair hvu] at hc; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
      have := hc1 u₀ hvne0; have := hc1 u₁ hvne1; omega))
  exact ⟨u₀, u₁, hu01, hP0_eq, hsplit_T, hd_ge2.1, hd_ge2.2, hd_V10_le2⟩
private lemma pt_c2s5_q1 (W sR sRc dR dRc d6 q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd2 : dR + dRc + d6 ≤ 2) (_hd6 : d6 ≤ 1) (_hfbRc : sRc + dRc ≤ 1)
    (_hq : q4 ≤ dR + dRc + d6) (_hs : sIn ≤ 1) (hs_d1 : sIn = 1 → dR + dRc + d6 ≤ 1)
    (hW : W = sR + dR ∨ (dR + dRc + d6 ≤ 1 ∧ W + 1 = sR + dR + sRc + dRc + (4 - 2 * (dR + dRc + d6) - q4 - sIn))) :
    W + dR + 2 * dRc + 2 * d6 + sIn ≤ 4 + sR := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega
private lemma pt_c2s5_q2 (W sR sRc dR dRc d6 q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd2 : dR + dRc + d6 ≤ 2) (_hd6 : d6 ≤ 1) (_hfbRc : sRc + dRc ≤ 2)
    (_hq : q4 ≤ dR + dRc + d6) (_hs : sIn ≤ 1) (hs_d1 : sIn = 1 → dR + dRc + d6 ≤ 1)
    (hW : W = sR + dR ∨ (dR + dRc + d6 ≤ 1 ∧ W + 2 = sR + dR + sRc + dRc + (4 - 2 * (dR + dRc + d6) - q4 - sIn))) :
    W + dRc + d6 + sIn ≤ 3 := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega
private lemma pt_c2s5_q3 (W sR sRc dR dRc d6 q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd2 : dR + dRc + d6 ≤ 2) (_hd6 : d6 ≤ 1) (_hfbRc : sRc + dRc ≤ 3)
    (_hq : q4 ≤ dR + dRc + d6) (_hs : sIn ≤ 1) (hs_d1 : sIn = 1 → dR + dRc + d6 ≤ 1)
    (hW : W = sR + dR ∨ (dR + dRc + d6 ≤ 1 ∧ W + 3 = sR + dR + sRc + dRc + (4 - 2 * (dR + dRc + d6) - q4 - sIn))) :
    W + dRc + d6 + sIn ≤ 2 + sR := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega
private lemma pt_c2s5_q4 (W sR sRc dR dRc d6 q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd2 : dR + dRc + d6 ≤ 2) (_hd6 : d6 ≤ 1) (_hfbRc : sRc + dRc ≤ 4)
    (_hq : q4 ≤ dR + dRc + d6) (_hs : sIn ≤ 1) (hs_d1 : sIn = 1 → dR + dRc + d6 ≤ 1)
    (hW : W = sR + dR ∨ (dR + dRc + d6 ≤ 1 ∧ W + 4 = sR + dR + sRc + dRc + (4 - 2 * (dR + dRc + d6) - q4 - sIn))) :
    2 * W + dRc + d6 + sIn ≤ 2 + 2 * sR + dR := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega
lemma close_k7_C2_T7_n4_1 {L : Finset Block13} (H : D6Star L)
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
    (hT7 : T.card = 7)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' := univ.erase H.v0
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ H.v0), card_univ, Fintype.card_fin]
  obtain ⟨u₀, u₁, hu01, hP0_eq, hsplit_T, hdu0_ge2, hdu1_ge2, hd_V10_le2⟩ :=
    c2_structure_n4_1 H hsize hlin hcov hb4 T hT_sub (Or.inr hT7) c0 hC2 (fun h6 => by omega)
  let V10 := V' \ {u₀, u₁}
  have hu_mem_V' : ({u₀, u₁} : Block13) ⊆ V' := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp (hP0_eq.symm ▸ hx)).1, mem_univ x⟩
  have hV10_card : V10.card = 10 := by
    have hs := card_sdiff_add_card_eq_card hu_mem_V'
    rw [card_pair hu01] at hs; change V10.card + 2 = V'.card at hs; omega
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hsum_dT_V' : ∑ v ∈ V', dT v = 22 := by
    have h := sum_deg_eq_cards H hb4 T hT_sub; rw [hT7, hn4_1] at h; exact h
  have hsum_u : dT u₀ + dT u₁ = 7 := by
    have hdj : Disjoint (T.filter fun b => u₀ ∈ b) (T.filter fun b => u₁ ∈ b) :=
      disjoint_left.mpr fun t h0 h1 => by
        rcases hsplit_T t (mem_filter.mp h0).1 with ⟨_, hn1⟩ | ⟨_, hn0⟩
        · exact hn1 (mem_filter.mp h1).2
        · exact hn0 (mem_filter.mp h0).2
    have hun : (T.filter fun b => u₀ ∈ b) ∪ (T.filter fun b => u₁ ∈ b) = T := by
      ext t; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1), fun ht =>
        (hsplit_T t ht).elim (fun a => Or.inl ⟨ht, a.1⟩) (fun a => Or.inr ⟨ht, a.1⟩)⟩
    dsimp only [dT]; rw [← card_union_of_disjoint hdj, hun, hT7]
  have hsum_dT_V10 : ∑ v ∈ V10, dT v = 15 := by
    have hs := sum_sdiff hu_mem_V' (f := dT)
    rw [sum_pair hu01] at hs; change ∑ v ∈ V10, dT v + (dT u₀ + dT u₁) = ∑ v ∈ V', dT v at hs; omega
  let P := V10.filter fun v => dT v ≤ 1
  have hP_sum : ∑ v ∈ V10, (2 - dT v) = 5 := by
    have hadd : ∑ v ∈ V10, (2 - dT v) + ∑ v ∈ V10, dT v = ∑ _v ∈ V10, 2 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun v hv => by have h2 := hd_V10_le2 v hv; change dT v ≤ 2 at h2; omega
    rw [sum_const, smul_eq_mul, hV10_card, hsum_dT_V10] at hadd; omega
  have hP_card_le5 : P.card ≤ 5 := by
    calc P.card = ∑ _v ∈ P, 1 := by simp
      _ ≤ ∑ v ∈ P, (2 - dT v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
      _ ≤ ∑ v ∈ V10, (2 - dT v) := sum_le_sum_of_subset (filter_subset _ _)
      _ = 5 := hP_sum
  have hP_ne : P.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ v ∈ V10, (2 - dT v) = 0 := sum_eq_zero fun v hv => by
      have hge2 : ¬ (dT v ≤ 1) := fun hle => notMem_empty v (hemp ▸ mem_filter.mpr ⟨hv, hle⟩)
      omega
    omega
  let need0 (v : Fin 13) : ℕ := if dT v ≤ 1 then 4 - 2 * dT v - q4 v else 0
  obtain ⟨s, hsP, hs_max⟩ := exists_max_image P need0 hP_ne
  have hsV10 : s ∈ V10 := (mem_filter.mp hsP).1
  have hsd1 : dT s ≤ 1 := (mem_filter.mp hsP).2
  have hs_n0_ge1 : 1 ≤ need0 s := by
    have hq : q4 s ≤ dT s := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need0]; rw [if_pos hsd1]; omega
  obtain ⟨t₁, t₂, ht₁T, ht₂T, ht12_ne, hdj12, f, hfinj, hfav⟩ :=
    exists_k7_1_2_of_C2 H hsize hlin hcov hb4 T hT_sub hT7 (by omega) c0 hC2
  let T5 := (T.erase t₁).erase t₂
  have hT5_sub : T5 ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have hT5_card : T5.card = 5 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ht12_ne.symm, ht₂T⟩), card_erase_of_mem ht₁T, hT7]
  have hf_ne_c0 : ∀ t : ↑T5, f t ≠ c0 := fun t heq =>
    (mem_sdiff.mp (hfav t)).2 (heq ▸ hC2 t.1 (hT5_sub t.2))
  let col5 : Fin 5 → Fin 6 := c0.succAbove
  have hcol5_inj : Function.Injective col5 := Fin.succAbove_right_injective
  have hcol5_ne : ∀ i : Fin 5, col5 i ≠ c0 := Fin.succAbove_ne c0
  have hcol5_surj : ∀ c : Fin 6, c ≠ c0 → ∃ i : Fin 5, col5 i = c := fun c hc =>
    Fin.exists_succAbove_eq hc
  let f5 : ↑T5 → Fin 5 := fun t => (hcol5_surj (f t) (hf_ne_c0 t)).choose
  have hf5_eq : ∀ t : ↑T5, col5 (f5 t) = f t := fun t => (hcol5_surj (f t) (hf_ne_c0 t)).choose_spec
  have hf5_inj : Function.Injective f5 := fun a b h => hfinj ((hf5_eq a).symm.trans ((congrArg col5 h).trans (hf5_eq b)))
  have hf5_bij : Function.Bijective f5 :=
    (Fintype.bijective_iff_injective_and_card f5).mpr ⟨hf5_inj, by rw [Fintype.card_coe, hT5_card, Fintype.card_fin]⟩
  let blk5 (i : Fin 5) : ↑T5 := (hf5_bij.2 i).choose
  have hblk5_f : ∀ i : Fin 5, f5 (blk5 i) = i := fun i => (hf5_bij.2 i).choose_spec
  have hblk5_inj : Function.Injective blk5 := fun i j h => by rw [← hblk5_f i, ← hblk5_f j, h]
  have hblk5_col : ∀ i : Fin 5, f (blk5 i) = col5 i := fun i => by rw [← hf5_eq, hblk5_f]
  let Sc5 (i : Fin 5) : Block13 := (H.starTri (col5 i)).erase H.v0 ∪ (blk5 i).1
  have hdj_Sc5 : ∀ i : Fin 5, Disjoint ((H.starTri (col5 i)).erase H.v0) (blk5 i).1 := fun i =>
    disjoint_left.mpr fun v h1 h2 => by
      have hnot : f (blk5 i) ∉ H.hit (blk5 i).1 := (mem_sdiff.mp (hfav (blk5 i))).2
      rw [hblk5_col i] at hnot
      exact hnot (mem_image.mpr ⟨v, h2, H.hcol_unique v (mem_erase.mp h1).1 (col5 i) (mem_erase.mp h1).2⟩)
  have hSc5_card : ∀ i : Fin 5, (Sc5 i).card = 2 + (blk5 i).1.card := fun i => by
    rw [card_union_of_disjoint (hdj_Sc5 i), card_erase_of_mem (H.hstar_v0 (col5 i)), H.hstar_card (col5 i)]
  have hSc5_bounds : ∀ i : Fin 5, 5 ≤ (Sc5 i).card ∧ (Sc5 i).card ≤ 6 := fun i => by
    have h3 := (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).2
    have h4 := hb4 (blk5 i).1 (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).1
    rw [hSc5_card i]; omega
  let need5 (v : Fin 13) : ℕ := if v ∈ V10 then need0 v - (if v = s then 1 else 0) else 0
  let forbid5 (v : Fin 13) : Finset (Fin 5) := univ.filter fun i => v ∈ Sc5 i
  have hmem_Sc5_iff : ∀ v ∈ V10, ∀ i : Fin 5, v ∈ Sc5 i ↔ H.colOf v = col5 i ∨ v ∈ (blk5 i).1 := fun v hv i => by
    have hvne : v ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hv).1).1
    dsimp only [Sc5]; rw [mem_union]
    exact ⟨fun h => h.elim (fun a => Or.inl (H.hcol_unique v hvne (col5 i) (mem_erase.mp a).2)) Or.inr,
      fun h => h.elim (fun a => Or.inl (mem_erase.mpr ⟨hvne, a ▸ H.hcol_mem v hvne⟩)) Or.inr⟩
  have hcol_V10_ne : ∀ v ∈ V10, H.colOf v ≠ c0 := fun v hv heq => by
    have hvne : v ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hv).1).1
    have hmem : v ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hvne, heq ▸ H.hcol_mem v hvne⟩
    rw [hP0_eq] at hmem; exact (mem_sdiff.mp hv).2 hmem
  have hforb5_card : ∀ v ∈ V10, (forbid5 v).card = 1 + (T5.filter fun b => v ∈ b).card := fun v hv => by
    have hvne : v ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hv).1).1
    obtain ⟨i0, hi0⟩ := hcol5_surj (H.colOf v) (hcol_V10_ne v hv)
    let Fstar : Finset (Fin 5) := {i0}
    let Fblk : Finset (Fin 5) := univ.filter fun i => v ∈ (blk5 i).1
    have hdj : Disjoint Fstar Fblk := disjoint_singleton_left.mpr fun hm => by
      have hvb : v ∈ (blk5 i0).1 := (mem_filter.mp hm).2
      have hnot : f (blk5 i0) ∉ H.hit (blk5 i0).1 := (mem_sdiff.mp (hfav (blk5 i0))).2
      rw [hblk5_col i0, hi0] at hnot
      exact hnot (mem_image.mpr ⟨v, hvb, rfl⟩)
    have hun : forbid5 v = Fstar ∪ Fblk := by
      ext i; simp only [forbid5, Fstar, Fblk, mem_filter, mem_univ, true_and, mem_union, mem_singleton, hmem_Sc5_iff v hv i]
      exact ⟨fun h => h.elim (fun e => Or.inl (hcol5_inj (e.symm.trans hi0.symm))) Or.inr,
        fun h => h.elim (fun e => Or.inl (e ▸ hi0.symm)) Or.inr⟩
    have hblk_card : Fblk.card = (T5.filter fun b => v ∈ b).card := by
      refine card_bij (fun i _ => (blk5 i).1)
        (fun i hi => mem_filter.mpr ⟨(blk5 i).2, (mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h => hblk5_inj (Subtype.ext h))
        (fun b hb => ⟨f5 ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by
          have : blk5 (f5 ⟨b, (mem_filter.mp hb).1⟩) = ⟨b, (mem_filter.mp hb).1⟩ :=
            hf5_inj (hblk5_f _)
          rw [this]; exact (mem_filter.mp hb).2⟩, by
          have : blk5 (f5 ⟨b, (mem_filter.mp hb).1⟩) = ⟨b, (mem_filter.mp hb).1⟩ :=
            hf5_inj (hblk5_f _)
          exact congrArg Subtype.val this⟩)
    rw [hun, card_union_of_disjoint hdj, card_singleton, hblk_card]
  have hfeas : ∀ v : Fin 13, need5 v + (forbid5 v).card ≤ 5 := fun v => by
    by_cases hv : v ∈ V10
    · rw [hforb5_card v hv]; dsimp only [need5, need0]; rw [if_pos hv]
      have hle : (T5.filter fun b => v ∈ b).card ≤ dT v := card_le_card (filter_subset_filter _ hT5_sub)
      have hd2 : dT v ≤ 2 := hd_V10_le2 v hv
      split_ifs <;> omega
    · dsimp only [need5]; rw [if_neg hv, zero_add]
      exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  let pen (v : Fin 13) (i : Fin 5) : ℕ :=
    if h : v ∈ V10 ∧ dT v = 1 then
      let Bv := (card_pos.mp (by have := h.2; dsimp only [dT] at this; omega : 0 < (T.filter fun b => v ∈ b).card)).choose
      if Disjoint Bv (Sc5 i) then 1 else 0
    else 0
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, hmin2⟩ :=
    exists_weighted_lex_schedule forbid5 need5 (fun i => (Sc5 i).card) pen hfeas
  have hSch_notSc : ∀ (v : Fin 13) (i : Fin 5), i ∈ Sch v → v ∉ Sc5 i := fun v i hi hSc =>
    disjoint_left.mp (hSch_disj v) hi (mem_filter.mpr ⟨mem_univ i, hSc⟩)
  let load (i : Fin 5) : ℕ := (univ.filter fun v => i ∈ Sch v).card + (Sc5 i).card
  have hload_le8 : ∀ i : Fin 5, load i ≤ 8 := by
    by_contra hnot; push Not at hnot; obtain ⟨i_hi, hhi9⟩ := hnot
    have hcut_all : ∃ R : Finset (Fin 5), R.Nonempty ∧
        (∀ i ∈ R, 8 ≤ load i) ∧ (∃ i ∈ R, 9 ≤ load i) ∧
        (∀ i ∈ R, ∀ v : Fin 13, i ∈ Sch v → ∀ j ∉ R, j ∈ Sch v ∨ v ∈ Sc5 j) := by
      by_cases hall8 : ∀ i : Fin 5, 8 ≤ load i
      · exact ⟨univ, ⟨i_hi, mem_univ _⟩, fun i _ => hall8 i, ⟨i_hi, mem_univ _, by omega⟩,
          fun _ _ _ _ j hj => absurd (mem_univ j) hj⟩
      · push Not at hall8; obtain ⟨i_lo, hlo7⟩ := hall8
        obtain ⟨R, h1, _, hRge, hRcut⟩ := hcut i_hi i_lo (by dsimp only [load] at hhi9 hlo7; omega)
        exact ⟨R, ⟨i_hi, h1⟩, fun i hi => by have := hRge i hi; dsimp only [load] at hhi9 ⊢; omega,
          ⟨i_hi, h1, by omega⟩, fun i hi v hv j hj => by
            rcases hRcut i hi v hv j hj with hS | hF
            · exact Or.inl hS
            · exact Or.inr (mem_filter.mp hF).2⟩
    obtain ⟨R, hRne, hR8, ⟨i9, hi9R, h9⟩, hRcut⟩ := hcut_all
    let r := R.card; let q := 5 - r
    have hr_le5 : r ≤ 5 := (card_le_card (subset_univ R)).trans (by rw [card_univ, Fintype.card_fin])
    have hr_pos : 1 ≤ r := card_pos.mpr hRne
    have hRc_card : (univ \ R).card = q := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    have hsum_R_ge : 8 * r + 1 ≤ ∑ i ∈ R, load i := by
      rw [← add_sum_erase R load hi9R]
      have hrest : 8 * (R.erase i9).card ≤ ∑ i ∈ R.erase i9, load i := by
        calc 8 * (R.erase i9).card = ∑ _i ∈ R.erase i9, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ R.erase i9, load i := sum_le_sum fun i hi => hR8 i (mem_of_mem_erase hi)
      rw [card_erase_of_mem hi9R] at hrest; change 8 * (r - 1) ≤ _ at hrest; omega
    let W (v : Fin 13) : ℕ := (Sch v ∩ R).card + (R.filter fun i => v ∈ Sc5 i).card
    have hsum_R_eq : ∑ i ∈ R, load i = r + ∑ v ∈ V10, W v := by
      have hA : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ V10, (Sch v ∩ R).card := by
        calc ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card
            = ∑ i ∈ R, ∑ v : Fin 13, if i ∈ Sch v then 1 else 0 := sum_congr rfl fun _ _ => by rw [card_filter]
          _ = ∑ v : Fin 13, ∑ i ∈ R, if i ∈ Sch v then 1 else 0 := sum_comm
          _ = ∑ v : Fin 13, (Sch v ∩ R).card := sum_congr rfl fun v _ => by
              rw [← card_filter]; congr 1; ext i; simp [mem_filter, mem_inter, and_comm]
          _ = ∑ v ∈ V10, (Sch v ∩ R).card := (sum_subset (subset_univ V10) fun v _ hv => by
              have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need5]; rw [if_neg hv]
              rw [card_eq_zero.mp h0, empty_inter, card_empty]).symm
      have hB : ∑ i ∈ R, (Sc5 i).card = r + ∑ v ∈ V10, (R.filter fun i => v ∈ Sc5 i).card := by
        have hSc_split : ∀ i : Fin 5, (Sc5 i).card = 1 + (V10.filter fun v => v ∈ Sc5 i).card := fun i => by
          have hSc_sub_V' : Sc5 i ⊆ V' := union_subset
            (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩)
            (fun x hx => mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).2 (h0 ▸ hx), mem_univ x⟩)
          have hinter1 : (Sc5 i ∩ {u₀, u₁}).card = 1 := by
            rcases hsplit_T (blk5 i).1 (hT5_sub (blk5 i).2) with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
            · have heq : Sc5 i ∩ {u₀, u₁} = {u₀} := by
                ext x; simp only [mem_inter, mem_insert, mem_singleton]
                refine ⟨fun ⟨hxS, hx01⟩ => hx01.elim id fun h => ?_, fun h => ⟨h ▸ mem_union_right _ h0, Or.inl h⟩⟩
                subst x; rcases mem_union.mp hxS with hst | hbk
                · exact absurd (H.hcol_unique u₁ (mem_erase.mp hst).1 (col5 i) (mem_erase.mp hst).2 |>.symm.trans
                    (H.hcol_unique u₁ (mem_erase.mp (hP0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u₁))).1 c0
                      (mem_erase.mp (hP0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u₁))).2)) (hcol5_ne i)
                · exact absurd hbk hn1
              rw [heq, card_singleton]
            · have heq : Sc5 i ∩ {u₀, u₁} = {u₁} := by
                ext x; simp only [mem_inter, mem_insert, mem_singleton]
                refine ⟨fun ⟨hxS, hx01⟩ => hx01.elim (fun h => ?_) id, fun h => ⟨h ▸ mem_union_right _ h1, Or.inr h⟩⟩
                subst x; rcases mem_union.mp hxS with hst | hbk
                · exact absurd (H.hcol_unique u₀ (mem_erase.mp hst).1 (col5 i) (mem_erase.mp hst).2 |>.symm.trans
                    (H.hcol_unique u₀ (mem_erase.mp (hP0_eq.symm ▸ mem_insert_self u₀ {u₁})).1 c0
                      (mem_erase.mp (hP0_eq.symm ▸ mem_insert_self u₀ {u₁})).2)) (hcol5_ne i)
                · exact absurd hbk hn0
              rw [heq, card_singleton]
          have hsd := card_sdiff_add_card_inter (Sc5 i) {u₀, u₁}
          have heq_f : V10.filter (fun v => v ∈ Sc5 i) = Sc5 i \ {u₀, u₁} := by
            ext x; simp only [V10, mem_filter, mem_sdiff]
            exact ⟨fun ⟨⟨_, hnot⟩, hS⟩ => ⟨hS, hnot⟩, fun ⟨hS, hnot⟩ => ⟨⟨hSc_sub_V' hS, hnot⟩, hS⟩⟩
          rw [heq_f]; omega
        calc ∑ i ∈ R, (Sc5 i).card = ∑ i ∈ R, (1 + (V10.filter fun v => v ∈ Sc5 i).card) := sum_congr rfl fun i _ => hSc_split i
          _ = r + ∑ i ∈ R, (V10.filter fun v => v ∈ Sc5 i).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          _ = r + ∑ v ∈ V10, (R.filter fun i => v ∈ Sc5 i).card := by
              congr 1; simp_rw [card_filter]; exact sum_comm
      dsimp only [load, W]; rw [sum_add_distrib, hA, hB, sum_add_distrib]; ring
    let sR (v : Fin 13) : ℕ := if ∃ i ∈ R, col5 i = H.colOf v then 1 else 0
    let sRc (v : Fin 13) : ℕ := if ∃ i ∈ univ \ R, col5 i = H.colOf v then 1 else 0
    let dR (v : Fin 13) : ℕ := (R.filter fun i => v ∈ (blk5 i).1).card
    let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun i => v ∈ (blk5 i).1).card
    let d6 (v : Fin 13) : ℕ := (({t₁, t₂} : Finset Block13).filter fun b => v ∈ b).card
    let sIn (v : Fin 13) : ℕ := if v = s then 1 else 0
    have hs_sum : ∀ v ∈ V10, sR v + sRc v = 1 := fun v hv => by
      obtain ⟨i0, hi0⟩ := hcol5_surj (H.colOf v) (hcol_V10_ne v hv)
      dsimp only [sR, sRc]
      by_cases hiR : i0 ∈ R
      · rw [if_pos ⟨i0, hiR, hi0⟩, if_neg (fun ⟨j, hj, hj0⟩ => (mem_sdiff.mp hj).2 ((hcol5_inj (hj0.trans hi0.symm)) ▸ hiR))]
      · rw [if_neg (fun ⟨j, hj, hj0⟩ => hiR ((hcol5_inj (hj0.trans hi0.symm)) ▸ hj)), if_pos ⟨i0, mem_sdiff.mpr ⟨mem_univ _, hiR⟩, hi0⟩]
    have hd_split : ∀ v : Fin 13, dR v + dRc v + d6 v = dT v := fun v => by
      have h5_eq : dR v + dRc v = (T5.filter fun b => v ∈ b).card := by
        have hdj : Disjoint (R.filter fun i => v ∈ (blk5 i).1) ((univ \ R).filter fun i => v ∈ (blk5 i).1) :=
          disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hun : (R.filter fun i => v ∈ (blk5 i).1) ∪ ((univ \ R).filter fun i => v ∈ (blk5 i).1) =
            univ.filter fun i : Fin 5 => v ∈ (blk5 i).1 := by
          ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
        dsimp only [dR, dRc]; rw [← card_union_of_disjoint hdj, hun]
        refine card_bij (fun i _ => (blk5 i).1) (fun i hi => mem_filter.mpr ⟨(blk5 i).2, (mem_filter.mp hi).2⟩)
          (fun i₁ _ i₂ _ h => hblk5_inj (Subtype.ext h))
          (fun b hb => ⟨f5 ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by
            have : blk5 (f5 ⟨b, (mem_filter.mp hb).1⟩) = ⟨b, (mem_filter.mp hb).1⟩ := hf5_inj (hblk5_f _)
            rw [this]; exact (mem_filter.mp hb).2⟩, by
            have : blk5 (f5 ⟨b, (mem_filter.mp hb).1⟩) = ⟨b, (mem_filter.mp hb).1⟩ := hf5_inj (hblk5_f _)
            exact congrArg Subtype.val this⟩)
      have hdj56 : Disjoint (T5.filter fun b => v ∈ b) (({t₁, t₂} : Finset Block13).filter fun b => v ∈ b) :=
        disjoint_left.mpr fun b h5 h6 => by
          rcases mem_insert.mp (mem_filter.mp h6).1 with rfl | h2
          · exact (mem_erase.mp (mem_erase.mp (mem_filter.mp h5).1).2).1 rfl
          · exact (mem_erase.mp (mem_filter.mp h5).1).1 (mem_singleton.mp h2)
      have hun56 : (T5.filter fun b => v ∈ b) ∪ (({t₁, t₂} : Finset Block13).filter fun b => v ∈ b) = T.filter fun b => v ∈ b := by
        ext b; simp only [mem_union, mem_filter, T5, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (⟨⟨_, _, hT⟩, hv⟩ | ⟨rfl | rfl, hv⟩)
          · exact ⟨hT, hv⟩
          · exact ⟨ht₁T, hv⟩
          · exact ⟨ht₂T, hv⟩
        · rintro ⟨hT, hv⟩
          by_cases h2 : b = t₂
          · exact Or.inr ⟨Or.inr h2, hv⟩
          · by_cases h1 : b = t₁
            · exact Or.inr ⟨Or.inl h1, hv⟩
            · exact Or.inl ⟨⟨h2, h1, hT⟩, hv⟩
      rw [h5_eq]; dsimp only [d6, dT]; rw [← card_union_of_disjoint hdj56, hun56]
    have hd6_le1 : ∀ v : Fin 13, d6 v ≤ 1 := fun v =>
      card_le_one.mpr fun b₁ h1 b₂ h2 => by
        rcases mem_insert.mp (mem_filter.mp h1).1 with rfl | h1' <;>
        rcases mem_insert.mp (mem_filter.mp h2).1 with rfl | h2'
        · rfl
        · rw [mem_singleton.mp h2'] at h2; exact absurd (mem_filter.mp h2).2 (disjoint_left.mp hdj12 (mem_filter.mp h1).2)
        · rw [mem_singleton.mp h1'] at h1; exact absurd (mem_filter.mp h1).2 (disjoint_left.mp hdj12 (mem_filter.mp h2).2)
        · rw [mem_singleton.mp h1', mem_singleton.mp h2']
    have hfbR_eq : ∀ v ∈ V10, (R.filter fun i => v ∈ Sc5 i).card = sR v + dR v := fun v hv => by
      let Fs := R.filter fun i => col5 i = H.colOf v
      let Fb := R.filter fun i => v ∈ (blk5 i).1
      have hdj : Disjoint Fs Fb := disjoint_left.mpr fun i h1 h2 => by
        have hnot : f (blk5 i) ∉ H.hit (blk5 i).1 := (mem_sdiff.mp (hfav (blk5 i))).2
        rw [hblk5_col i, (mem_filter.mp h1).2] at hnot
        exact hnot (mem_image.mpr ⟨v, (mem_filter.mp h2).2, rfl⟩)
      have hun : (R.filter fun i => v ∈ Sc5 i) = Fs ∪ Fb := by
        ext i; simp only [Fs, Fb, mem_filter, mem_union, hmem_Sc5_iff v hv i, eq_comm]; tauto
      have hFs : Fs.card = sR v := by
        dsimp only [Fs, sR]; split_ifs with hex
        · obtain ⟨i0, hi0R, hi0⟩ := hex
          have heq : (R.filter fun i => col5 i = H.colOf v) = {i0} := by
            ext i; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => hcol5_inj (h.2.trans hi0.symm), fun h => ⟨h ▸ hi0R, h ▸ hi0⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro i hi; exact hex ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
      rw [hun, card_union_of_disjoint hdj, hFs]
    have hfbRc_eq : ∀ v ∈ V10, ((univ \ R).filter fun i => v ∈ Sc5 i).card = sRc v + dRc v := fun v hv => by
      let Fs := (univ \ R).filter fun i => col5 i = H.colOf v
      let Fb := (univ \ R).filter fun i => v ∈ (blk5 i).1
      have hdj : Disjoint Fs Fb := disjoint_left.mpr fun i h1 h2 => by
        have hnot : f (blk5 i) ∉ H.hit (blk5 i).1 := (mem_sdiff.mp (hfav (blk5 i))).2
        rw [hblk5_col i, (mem_filter.mp h1).2] at hnot
        exact hnot (mem_image.mpr ⟨v, (mem_filter.mp h2).2, rfl⟩)
      have hun : ((univ \ R).filter fun i => v ∈ Sc5 i) = Fs ∪ Fb := by
        ext i; simp only [Fs, Fb, mem_filter, mem_union, hmem_Sc5_iff v hv i, eq_comm]; tauto
      have hFs : Fs.card = sRc v := by
        dsimp only [Fs, sRc]; split_ifs with hex
        · obtain ⟨i0, hi0R, hi0⟩ := hex
          have heq : ((univ \ R).filter fun i => col5 i = H.colOf v) = {i0} := by
            ext i; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => hcol5_inj (h.2.trans hi0.symm), fun h => ⟨h ▸ hi0R, h ▸ hi0⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro i hi; exact hex ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
      rw [hun, card_union_of_disjoint hdj, hFs]
    have hfbRc_le_q : ∀ v ∈ V10, sRc v + dRc v ≤ q := fun v hv => by
      rw [← hfbRc_eq v hv, ← hRc_card]; exact card_le_card (filter_subset _ _)
    have hW_need : ∀ v ∈ V10,
        W v = sR v + dR v ∨ (dT v ≤ 1 ∧ W v + q = sR v + dR v + sRc v + dRc v + (4 - 2 * dT v - q4 v - sIn v)) := fun v hv => by
      dsimp only [W]; rw [hfbR_eq v hv]
      by_cases hempty : (Sch v ∩ R).card = 0
      · left; omega
      · right
        have hpos : 0 < need5 v := by
          have := (card_le_card (inter_subset_left (s₁ := Sch v) (s₂ := R))).trans (le_of_eq (hSch_card v)); omega
        have hd1 : dT v ≤ 1 := by dsimp only [need5, need0] at hpos; rw [if_pos hv] at hpos; split_ifs at hpos <;> omega
        obtain ⟨i0, hi0⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ R).card)
        have hpart : univ \ R = (Sch v \ R) ∪ ((univ \ R).filter fun i => v ∈ Sc5 i) := by
          ext i; simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_filter]
          exact ⟨fun hnR => (hRcut i0 (mem_inter.mp hi0).2 v (mem_inter.mp hi0).1 i hnR).elim
            (fun hS => Or.inl ⟨hS, hnR⟩) (fun hSc => Or.inr ⟨hnR, hSc⟩),
            fun h => h.elim (fun a => a.2) (fun a => a.1)⟩
        have hdj_p : Disjoint (Sch v \ R) ((univ \ R).filter fun i => v ∈ Sc5 i) :=
          disjoint_left.mpr fun i h1 h2 => hSch_notSc v i (mem_sdiff.mp h1).1 (mem_filter.mp h2).2
        have hq_eq : q = (Sch v \ R).card + (sRc v + dRc v) := by
          rw [← hRc_card, hpart, card_union_of_disjoint hdj_p, hfbRc_eq v hv]
        have hsp : (Sch v ∩ R).card + (Sch v \ R).card = need5 v := by
          rw [add_comm, card_sdiff_add_card_inter, hSch_card v]
        refine ⟨hd1, ?_⟩
        dsimp only [need5, need0, sIn] at hsp ⊢; rw [if_pos hv, if_pos hd1] at hsp; omega
    have hsum_sR : ∑ v ∈ V10, sR v = 2 * r := by
      have heq : ∑ v ∈ V10, sR v = ∑ i ∈ R, ((H.starTri (col5 i)).erase H.v0).card := by
        calc ∑ v ∈ V10, sR v = ∑ v ∈ V10, ∑ i ∈ R, if col5 i = H.colOf v then 1 else 0 :=
              sum_congr rfl fun v _ => by
                dsimp only [sR]; rw [← card_filter]
                by_cases hex : ∃ i ∈ R, col5 i = H.colOf v
                · obtain ⟨i0, hi0R, hi0⟩ := hex; rw [if_pos ⟨i0, hi0R, hi0⟩]
                  have : (R.filter fun i => col5 i = H.colOf v) = {i0} := by
                    ext i; simp only [mem_filter, mem_singleton]
                    exact ⟨fun h => hcol5_inj (h.2.trans hi0.symm), fun h => ⟨h ▸ hi0R, h ▸ hi0⟩⟩
                  rw [this, card_singleton]
                · rw [if_neg hex]; symm; rw [card_eq_zero, eq_empty_iff_forall_notMem]
                  intro i hi; exact hex ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
          _ = ∑ i ∈ R, ∑ v ∈ V10, if col5 i = H.colOf v then 1 else 0 := sum_comm
          _ = ∑ i ∈ R, ((H.starTri (col5 i)).erase H.v0).card := sum_congr rfl fun i _ => by
              rw [← card_filter]; congr 1; ext v; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true]
              constructor
              · rintro ⟨⟨hvne, _⟩, heq⟩; exact ⟨hvne, heq ▸ H.hcol_mem v hvne⟩
              · rintro ⟨hvne, hvs⟩
                have hcol : H.colOf v = col5 i := H.hcol_unique v hvne (col5 i) hvs
                refine ⟨⟨hvne, fun h01 => ?_⟩, hcol.symm⟩
                have hvs0 := (mem_erase.mp (hP0_eq.symm ▸ h01)).2
                exact hcol5_ne i (hcol.symm.trans (H.hcol_unique v hvne c0 hvs0))
      rw [heq]; calc ∑ i ∈ R, ((H.starTri (col5 i)).erase H.v0).card = ∑ _i ∈ R, 2 :=
            sum_congr rfl fun i _ => by rw [card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
        _ = 2 * r := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum_blk_V10 : ∀ S : Finset (Fin 5), 2 * S.card ≤ ∑ v ∈ V10, (S.filter fun i => v ∈ (blk5 i).1).card ∧
        ∑ v ∈ V10, (S.filter fun i => v ∈ (blk5 i).1).card ≤ 2 * S.card + 2 := fun S => by
      have heq : ∑ v ∈ V10, (S.filter fun i => v ∈ (blk5 i).1).card = ∑ i ∈ S, ((blk5 i).1.card - 1) := by
        calc ∑ v ∈ V10, (S.filter fun i => v ∈ (blk5 i).1).card
            = ∑ i ∈ S, (V10.filter fun v => v ∈ (blk5 i).1).card := by simp_rw [card_filter]; exact sum_comm
          _ = ∑ i ∈ S, ((blk5 i).1.card - 1) := sum_congr rfl fun i _ => by
              rcases hsplit_T (blk5 i).1 (hT5_sub (blk5 i).2) with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
              · have hf : V10.filter (fun v => v ∈ (blk5 i).1) = (blk5 i).1.erase u₀ := by
                  ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                  exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inl e), hx⟩,
                    fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).2 (h ▸ hx),
                      fun h => h.elim hne (fun e => hn1 (e ▸ hx))⟩, hx⟩⟩
                rw [hf, card_erase_of_mem h0]
              · have hf : V10.filter (fun v => v ∈ (blk5 i).1) = (blk5 i).1.erase u₁ := by
                  ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                  exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inr e), hx⟩,
                    fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).2 (h ▸ hx),
                      fun h => h.elim (fun e => hn0 (e ▸ hx)) hne⟩, hx⟩⟩
                rw [hf, card_erase_of_mem h1]
      rw [heq]
      constructor
      · calc 2 * S.card = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ S, ((blk5 i).1.card - 1) := sum_le_sum fun i _ => by
              have := (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).2; omega
      · have hle : ∑ i ∈ S, ((blk5 i).1.card - 1) ≤ ∑ i ∈ S, (2 + if (blk5 i).1.card = 4 then 1 else 0) :=
          sum_le_sum fun i _ => by
            have := hb4 (blk5 i).1 (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).1
            split_ifs <;> omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm S.card 2, ← card_filter] at hle
        have h4 : (S.filter fun i => (blk5 i).1.card = 4).card ≤ 1 := by
          rw [← hn4_1]
          exact card_le_card_of_injOn (fun i => (blk5 i).1)
            (fun i hi => mem_coe.mpr (mem_filter.mpr ⟨hT5_sub (blk5 i).2, (mem_filter.mp (mem_coe.mp hi)).2⟩))
            (fun i₁ _ i₂ _ h => hblk5_inj (Subtype.ext h))
        omega
    have hsum_dR := hsum_blk_V10 R
    have hsum_dRc := hsum_blk_V10 (univ \ R); rw [hRc_card] at hsum_dRc
    have hsum_d6_ge4 : 4 ≤ ∑ v ∈ V10, d6 v := by
      have heq : ∑ v ∈ V10, d6 v = (t₁.card - 1) + (t₂.card - 1) := by
        calc ∑ v ∈ V10, d6 v = ∑ b ∈ ({t₁, t₂} : Finset Block13), (V10.filter fun v => v ∈ b).card := by
              simp_rw [d6, card_filter]; exact sum_comm
          _ = (V10.filter fun v => v ∈ t₁).card + (V10.filter fun v => v ∈ t₂).card := sum_pair ht12_ne
          _ = (t₁.card - 1) + (t₂.card - 1) := by
              have hcard_V10 : ∀ b ∈ T, (V10.filter fun v => v ∈ b).card = b.card - 1 := fun b hbT => by
                rcases hsplit_T b hbT with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
                · have hf : V10.filter (fun v => v ∈ b) = b.erase u₀ := by
                    ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                    exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inl e), hx⟩,
                      fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub hbT)).2 (h ▸ hx),
                        fun h => h.elim hne (fun e => hn1 (e ▸ hx))⟩, hx⟩⟩
                  rw [hf, card_erase_of_mem h0]
                · have hf : V10.filter (fun v => v ∈ b) = b.erase u₁ := by
                    ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                    exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inr e), hx⟩,
                      fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub hbT)).2 (h ▸ hx),
                        fun h => h.elim (fun e => hn0 (e ▸ hx)) hne⟩, hx⟩⟩
                  rw [hf, card_erase_of_mem h1]
              rw [hcard_V10 t₁ ht₁T, hcard_V10 t₂ ht₂T]
      have h1 := (mem_filter.mp (mem_filter.mp (hT_sub ht₁T)).1).2
      have h2 := (mem_filter.mp (mem_filter.mp (hT_sub ht₂T)).1).2; omega
    have hsum_sIn : ∑ v ∈ V10, sIn v = 1 := by
      dsimp only [sIn]; rw [← card_filter]
      have : V10.filter (fun v => v = s) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hsV10, h⟩⟩
      rw [this, card_singleton]
    have hsum_dR' : 2 * r ≤ ∑ v ∈ V10, dR v ∧ ∑ v ∈ V10, dR v ≤ 2 * r + 2 := hsum_dR
    have hsum_dRc' : 2 * q ≤ ∑ v ∈ V10, dRc v ∧ ∑ v ∈ V10, dRc v ≤ 2 * q + 2 := hsum_dRc
    have hsIn_le1 : ∀ v : Fin 13, sIn v ≤ 1 := fun v => by dsimp only [sIn]; split_ifs <;> omega
    have hsIn_d1 : ∀ v : Fin 13, sIn v = 1 → dR v + dRc v + d6 v ≤ 1 := fun v h => by
      rw [hd_split v]; dsimp only [sIn] at h
      by_cases e : v = s
      · exact e ▸ hsd1
      · rw [if_neg e] at h; omega
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4
    · have hpt : ∀ v ∈ V10, W v + sIn v ≤ 2 * (2 - dT v) + (sR v + dR v) := fun v hv => by
        have hW1 : (Sch v ∩ R).card ≤ need5 v := by rw [← hSch_card v]; exact card_le_card inter_subset_left
        have hW2 : W v = (Sch v ∩ R).card + (sR v + dR v) := by dsimp only [W]; rw [hfbR_eq v hv]
        have hd2 : dT v ≤ 2 := hd_V10_le2 v hv
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        have hsd := hsIn_d1 v; rw [hd_split v] at hsd
        dsimp only [need5, need0, sIn] at hW1 hsd ⊢
        rw [if_pos hv] at hW1; split_ifs at hW1 hsd ⊢ <;> omega
      have hsum := sum_le_sum hpt
      have hdR_hi := hsum_dR'.2
      simp only [sum_add_distrib, ← mul_sum, hP_sum, hsum_sIn] at hsum; omega
    · have hpt : ∀ v ∈ V10, W v + dR v + 2 * dRc v + 2 * d6 v + sIn v ≤ 4 + sR v := fun v hv =>
        pt_c2s5_q1 (W v) (sR v) (sRc v) (dR v) (dRc v) (d6 v) (q4 v) (sIn v)
          (hs_sum v hv) (by rw [hd_split v]; exact hd_V10_le2 v hv) (hd6_le1 v)
          (by have := hfbRc_le_q v hv; omega)
          (by rw [hd_split v]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hsIn_le1 v) (hsIn_d1 v) (by rw [hd_split v]; exact hq1 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV10_card, hsum_sR, hsum_sIn] at hsum; omega
    · have hpt : ∀ v ∈ V10, W v + dRc v + d6 v + sIn v ≤ 3 := fun v hv =>
        pt_c2s5_q2 (W v) (sR v) (sRc v) (dR v) (dRc v) (d6 v) (q4 v) (sIn v)
          (hs_sum v hv) (by rw [hd_split v]; exact hd_V10_le2 v hv) (hd6_le1 v)
          (by have := hfbRc_le_q v hv; omega)
          (by rw [hd_split v]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hsIn_le1 v) (hsIn_d1 v) (by rw [hd_split v]; exact hq2 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, hV10_card, hsum_sIn] at hsum; omega
    · have hpt : ∀ v ∈ V10, W v + dRc v + d6 v + sIn v ≤ 2 + sR v := fun v hv =>
        pt_c2s5_q3 (W v) (sR v) (sRc v) (dR v) (dRc v) (d6 v) (q4 v) (sIn v)
          (hs_sum v hv) (by rw [hd_split v]; exact hd_V10_le2 v hv) (hd6_le1 v)
          (by have := hfbRc_le_q v hv; omega)
          (by rw [hd_split v]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hsIn_le1 v) (hsIn_d1 v) (by rw [hd_split v]; exact hq3 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, hV10_card, hsum_sR, hsum_sIn] at hsum; omega
    · have hpt : ∀ v ∈ V10, 2 * W v + dRc v + d6 v + sIn v ≤ 2 + 2 * sR v + dR v := fun v hv =>
        pt_c2s5_q4 (W v) (sR v) (sRc v) (dR v) (dRc v) (d6 v) (q4 v) (sIn v)
          (hs_sum v hv) (by rw [hd_split v]; exact hd_V10_le2 v hv) (hd6_le1 v)
          (by have := hfbRc_le_q v hv; omega)
          (by rw [hd_split v]; exact card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hsIn_le1 v) (hsIn_d1 v) (by rw [hd_split v]; exact hq4 ▸ hW_need v hv)
      have hsum := sum_le_sum hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV10_card, hsum_sR, hsum_sIn] at hsum; omega
  have hsum_need5_le9 : ∑ v ∈ V10, need5 v ≤ 9 := by
    have hpt : ∀ v ∈ V10, need5 v + (if v = s then 1 else 0) ≤ 2 * (2 - dT v) := fun v hv => by
      dsimp only [need5, need0]; rw [if_pos hv]
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      split_ifs with h1 h2 h2
      · omega
      · omega
      · subst h2; exact absurd hsd1 h1
      · omega
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, hP_sum, ← card_filter] at hs
    have heq : V10.filter (fun v => v = s) = {s} := by
      ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hsV10, h⟩⟩
    rw [heq, card_singleton] at hs; omega
  have hsum_b5_le26 : ∑ i : Fin 5, (Sc5 i).card ≤ 26 := by
    calc ∑ i : Fin 5, (Sc5 i).card = ∑ i : Fin 5, (2 + (blk5 i).1.card) := sum_congr rfl fun i _ => hSc5_card i
      _ = 10 + ∑ i : Fin 5, (blk5 i).1.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
      _ ≤ 10 + ∑ i : Fin 5, (3 + if (blk5 i).1.card = 4 then 1 else 0) :=
          Nat.add_le_add_left (sum_le_sum fun i _ => by
            have := hb4 (blk5 i).1 (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).1; split_ifs <;> omega) 10
      _ = 25 + (univ.filter fun i : Fin 5 => (blk5 i).1.card = 4).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, ← card_filter]; omega
      _ ≤ 26 := by
          have h4 : (univ.filter fun i : Fin 5 => (blk5 i).1.card = 4).card ≤ 1 := by
            rw [← hn4_1]
            exact card_le_card_of_injOn (fun i => (blk5 i).1)
              (fun i hi => mem_coe.mpr (mem_filter.mpr ⟨hT5_sub (blk5 i).2, (mem_filter.mp (mem_coe.mp hi)).2⟩))
              (fun i₁ _ i₂ _ h => hblk5_inj (Subtype.ext h))
          omega
  have hsum_load_le35 : ∑ i : Fin 5, load i ≤ 35 := by
    have hA : ∑ i : Fin 5, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ V10, need5 v := by
      calc ∑ i : Fin 5, (univ.filter fun v => i ∈ Sch v).card
          = ∑ v : Fin 13, (Sch v).card := by simp_rw [card_filter]; rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← card_filter]; simp
        _ = ∑ v ∈ V10, need5 v := by
            rw [← sum_subset (subset_univ V10) fun v _ hv => by rw [hSch_card v]; dsimp only [need5]; rw [if_neg hv]]
            exact sum_congr rfl fun v _ => hSch_card v
    dsimp only [load]; rw [sum_add_distrib, hA]; omega
  let CanLast (U : Finset (Fin 5)) (i : Fin 5) : Prop :=
    load i ≤ 7 ∨ ∃ v ∈ V10, i ∈ Sch v ∧
      (v = s ∨ (∃ j ∉ U, j ∈ Sch v) ∨ (dT v = 1 ∧ pen v i = 0))
  have hpeel : ∀ U : Finset (Fin 5), U.Nonempty → ∃ i ∈ U, CanLast U i := by
    intro U hUne; by_contra hstuck; dsimp only [CanLast] at hstuck; push Not at hstuck
    let H8 := univ.filter fun i : Fin 5 => load i = 8
    have hU_subH : U ⊆ H8 := fun i hiU => mem_filter.mpr ⟨mem_univ i, by
      have h1 := (hstuck i hiU).1; have h2 := hload_le8 i; dsimp only [load] at h1 h2 ⊢; omega⟩
    have hH8_le3 : H8.card ≤ 3 := by
      by_contra hgt
      have hsum_H : ∑ i ∈ H8, load i = 8 * H8.card := by
        calc ∑ i ∈ H8, load i = ∑ _i ∈ H8, 8 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 8 * H8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsum_R : 5 * (univ \ H8).card ≤ ∑ i ∈ univ \ H8, load i := by
        calc 5 * (univ \ H8).card = ∑ _i ∈ univ \ H8, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ univ \ H8, load i := sum_le_sum fun i _ => by have := (hSc5_bounds i).1; dsimp only [load]; omega
      have hsp := sum_sdiff (subset_univ H8) (f := load)
      have hsd := card_sdiff_of_subset (subset_univ H8); rw [card_univ, Fintype.card_fin] at hsd
      omega
    let X := V10.filter fun v => (Sch v ∩ U).Nonempty
    have hX_prop : ∀ v ∈ X, v ≠ s ∧ Sch v ⊆ U ∧ (dT v = 1 → ∀ i ∈ Sch v, pen v i = 1) := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
      have hbad := (hstuck i0 (mem_inter.mp hi0).2).2 v hv10 (mem_inter.mp hi0).1
      have hsubU : Sch v ⊆ U := fun j hj => by by_contra hnot; exact hbad.2.1 j hnot hj
      refine ⟨hbad.1, hsubU, fun hd1 i hi => ?_⟩
      have hne0 := (hstuck i (hsubU hi)).2 v hv10 hi |>.2.2 hd1
      dsimp only [pen] at hne0 ⊢; rw [dif_pos ⟨hv10, hd1⟩] at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
    have hX_dT1 : ∀ v ∈ X, dT v = 1 := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1
      have hpos : 0 < need5 v := by
        rw [← hSch_card v]; obtain ⟨i, hi⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨i, (mem_inter.mp hi).1⟩
      have hd1 : dT v ≤ 1 := by dsimp only [need5, need0] at hpos; rw [if_pos hv10] at hpos; split_ifs at hpos <;> omega
      by_contra hne1
      have hd0 : dT v = 0 := by omega
      have hq0 : q4 v = 0 := by
        have := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b : Block13 => b.card = 4) T))
        change q4 v ≤ dT v at this; omega
      have hneed4 : need5 v = 4 := by dsimp only [need5, need0]; rw [if_pos hv10, if_pos hd1, if_neg (hX_prop v hvX).1]; omega
      have hU4 : 4 ≤ U.card := by have := card_le_card (hX_prop v hvX).2.1; rw [hSch_card v, hneed4] at this; exact this
      have := card_le_card hU_subH; omega
    have hX_ne : X.Nonempty := by
      obtain ⟨i0, hi0U⟩ := hUne; have hi8 := (mem_filter.mp (hU_subH hi0U)).2
      have hpos : 0 < (univ.filter fun v => i0 ∈ Sch v).card := by have := (hSc5_bounds i0).2; dsimp only [load] at hi8; omega
      obtain ⟨v0, hv0⟩ := card_pos.mp hpos
      have hv010 : v0 ∈ V10 := by
        by_contra hnot; have h0 : (Sch v0).card = 0 := by rw [hSch_card v0]; dsimp only [need5]; rw [if_neg hnot]
        exact absurd (mem_filter.mp hv0).2 (by rw [card_eq_zero.mp h0]; exact notMem_empty _)
      exact ⟨v0, mem_filter.mpr ⟨hv010, ⟨i0, mem_inter.mpr ⟨(mem_filter.mp hv0).2, hi0U⟩⟩⟩⟩
    have hX_info : ∀ v ∈ X, ∃ Bv ∈ T, v ∈ Bv ∧ (∀ t ∈ T, v ∈ t → t = Bv) ∧
        (∀ i ∈ Sch v, Disjoint Bv (Sc5 i)) ∧ 3 ≤ H8.card := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; have hd1 := hX_dT1 v hvX
      have hpos_dT : 0 < (T.filter fun b => v ∈ b).card := by change 0 < dT v; omega
      set Bv := (card_pos.mp hpos_dT).choose
      have hBv_mem := (card_pos.mp hpos_dT).choose_spec
      have hBvT : Bv ∈ T := (mem_filter.mp hBv_mem).1
      have hvBv : v ∈ Bv := (mem_filter.mp hBv_mem).2
      have hBv_uniq : ∀ t ∈ T, v ∈ t → t = Bv := fun t ht hvt =>
        card_le_one.mp (le_of_eq hd1) t (mem_filter.mpr ⟨ht, hvt⟩) Bv hBv_mem
      have hBv_dj : ∀ i ∈ Sch v, Disjoint Bv (Sc5 i) := fun i hi => by
        have hp1 := (hX_prop v hvX).2.2 hd1 i hi
        dsimp only [pen] at hp1; rw [dif_pos ⟨hv10, hd1⟩] at hp1; by_contra hndj; rw [if_neg hndj] at hp1; omega
      let Hit5 := univ.filter fun i : Fin 5 => col5 i ∈ (H.hit Bv).erase (H.colOf v)
      have hHit5_subH : Hit5 ⊆ H8 := fun j hj => by
        have hje : col5 j ∈ (H.hit Bv).erase (H.colOf v) := (mem_filter.mp hj).2
        have hjnotf : j ∉ forbid5 v := fun hf => by
          rcases (hmem_Sc5_iff v hv10 j).mp (mem_filter.mp hf).2 with heq | hvb
          · exact (mem_erase.mp hje).1 heq.symm
          · have hbeq : (blk5 j).1 = Bv := hBv_uniq (blk5 j).1 (hT5_sub (blk5 j).2) hvb
            have hnot : f (blk5 j) ∉ H.hit (blk5 j).1 := (mem_sdiff.mp (hfav (blk5 j))).2
            rw [hblk5_col j, hbeq] at hnot; exact hnot (mem_of_mem_erase hje)
        have hjndj : ¬ Disjoint Bv (Sc5 j) := by
          obtain ⟨z, hzBv, hzcol⟩ := mem_image.mp (mem_of_mem_erase hje)
          have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hzBv)
          exact not_disjoint_iff.mpr ⟨z, hzBv, mem_union_left _ (mem_erase.mpr ⟨hzne, hzcol ▸ H.hcol_mem z hzne⟩)⟩
        have hjnotS : j ∉ Sch v := fun hS => hjndj (hBv_dj j hS)
        have hpen0 : pen v j = 0 := by dsimp only [pen]; rw [dif_pos ⟨hv10, hd1⟩, if_neg hjndj]
        obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
        have hi08 := (mem_filter.mp (hU_subH (mem_inter.mp hi0).2)).2
        have hp1 := (hX_prop v hvX).2.2 hd1 i0 (mem_inter.mp hi0).1
        have hle := lex_swap_load_le forbid5 need5 (fun i => (Sc5 i).card) pen Sch hSch_card hSch_disj hcut hmin2
          v i0 j (mem_inter.mp hi0).1 hjnotS hjnotf (by omega)
        have h8 := hload_le8 j; exact mem_filter.mpr ⟨mem_univ j, by dsimp only [load] at hi08 h8 ⊢; omega⟩
      have hHit5_card : Hit5.card = Bv.card - 2 := by
        have h1 : c0 ∈ (H.hit Bv).erase (H.colOf v) := mem_erase.mpr ⟨(hcol_V10_ne v hv10).symm, hC2 Bv hBvT⟩
        have h2 : H.colOf v ∈ H.hit Bv := mem_image.mpr ⟨v, hvBv, rfl⟩
        have hbij : Hit5.card = (((H.hit Bv).erase (H.colOf v)).erase c0).card := by
          refine card_bij (fun i _ => col5 i)
            (fun i hi => mem_erase.mpr ⟨hcol5_ne i, (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => hcol5_inj h)
            (fun c hc => by
              obtain ⟨i, hi⟩ := hcol5_surj c (mem_erase.mp hc).1
              exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi.symm ▸ (mem_erase.mp hc).2⟩, hi⟩)
        rw [hbij, card_erase_of_mem h1, card_erase_of_mem h2, H.hit_card_eq hlin Bv (hT_sub hBvT)]; omega
      have hdj_SH : Disjoint (Sch v) Hit5 := disjoint_left.mpr fun j hS hH => by
        obtain ⟨z, hzBv, hzcol⟩ := mem_image.mp (mem_of_mem_erase (mem_filter.mp hH).2)
        have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hzBv)
        exact disjoint_left.mp (hBv_dj j hS) hzBv (mem_union_left _ (mem_erase.mpr ⟨hzne, hzcol ▸ H.hcol_mem z hzne⟩))
      have hq4_eq : q4 v = if Bv.card = 4 then 1 else 0 := by
        dsimp only [q4]; split_ifs with h4
        · have heq : ((T.filter fun b => b.card = 4).filter fun b => v ∈ b) = {Bv} := by
            ext b; simp only [mem_filter, mem_singleton]
            exact ⟨fun h => hBv_uniq b h.1.1 h.2, fun h => h ▸ ⟨⟨hBvT, h4⟩, hvBv⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
          exact h4 ((hBv_uniq b (mem_filter.mp (mem_filter.mp hb).1).1 (mem_filter.mp hb).2) ▸ (mem_filter.mp (mem_filter.mp hb).1).2)
      have h34 := (mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).2
      have h44 := hb4 Bv (mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).1
      have hsum3 : (Sch v).card + Hit5.card = 3 := by
        rw [hSch_card v, hHit5_card]; dsimp only [need5, need0]; rw [if_pos hv10, if_pos (by omega : dT v ≤ 1), if_neg (hX_prop v hvX).1, hq4_eq]
        split_ifs <;> omega
      have hH3 : 3 ≤ H8.card := by
        rw [← hsum3, ← card_union_of_disjoint hdj_SH]
        exact card_le_card (union_subset ((hX_prop v hvX).2.1.trans hU_subH) hHit5_subH)
      exact ⟨Bv, hBvT, hvBv, hBv_uniq, hBv_dj, hH3⟩
    have hH8_eq3 : H8.card = 3 := by
      obtain ⟨v0, hv0X⟩ := hX_ne; obtain ⟨_, _, _, _, _, h3⟩ := hX_info v0 hv0X; omega
    have hcomp2 : (univ \ H8).card = 2 := by rw [card_sdiff_of_subset (subset_univ H8), card_univ, Fintype.card_fin, hH8_eq3]
    obtain ⟨c₁, c₂, hc12, hcomp_eq⟩ := card_eq_two.mp hcomp2
    have hlo_load6 : load c₁ ≤ 6 ∧ load c₂ ≤ 6 := by
      have hsp := sum_sdiff (subset_univ H8) (f := load)
      have hHsum : ∑ i ∈ H8, load i = 24 := by
        calc ∑ i ∈ H8, load i = ∑ _i ∈ H8, 8 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 24 := by rw [sum_const, smul_eq_mul, hH8_eq3]
      rw [hHsum, hcomp_eq, sum_pair hc12] at hsp
      have h1 := (hSc5_bounds c₁).1; have h2 := (hSc5_bounds c₂).1; dsimp only [load] at hsp hsum_load_le35 ⊢; omega
    have hX_forb12 : ∀ v ∈ X, c₁ ∈ forbid5 v ∧ c₂ ∈ forbid5 v := fun v hvX => by
      obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
      have hi08 := (mem_filter.mp (hU_subH (mem_inter.mp hi0).2)).2
      have hget : ∀ c ∈ ({c₁, c₂} : Finset (Fin 5)), c ∈ forbid5 v := fun c hc => by
        have hlc6 : load c ≤ 6 := by rcases mem_insert.mp hc with rfl | h2; exact hlo_load6.1; rw [mem_singleton.mp h2]; exact hlo_load6.2
        have hcnotU : c ∉ U := fun hm => by have := (mem_filter.mp (hU_subH hm)).2; omega
        obtain ⟨R, hi0R, hcnR, _, hRc⟩ := hcut i0 c (by dsimp only [load] at hi08 hlc6 ⊢; omega)
        rcases hRc i0 hi0R v (mem_inter.mp hi0).1 c hcnR with hS | hF
        · exact absurd ((hX_prop v hvX).2.1 hS) hcnotU
        · exact hF
      exact ⟨hget c₁ (mem_insert_self _ _), hget c₂ (mem_insert_of_mem (mem_singleton_self _))⟩
    have hX_sub_2 : ∀ v ∈ X, (H.colOf v = col5 c₁ ∧ v ∈ (blk5 c₂).1) ∨ (H.colOf v = col5 c₂ ∧ v ∈ (blk5 c₁).1) := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; obtain ⟨hf1, hf2⟩ := hX_forb12 v hvX
      rcases (hmem_Sc5_iff v hv10 c₁).mp (mem_filter.mp hf1).2 with h1s | h1b <;>
      rcases (hmem_Sc5_iff v hv10 c₂).mp (mem_filter.mp hf2).2 with h2s | h2b
      · exact absurd (hcol5_inj (h1s.symm.trans h2s)) hc12
      · exact Or.inl ⟨h1s, h2b⟩
      · exact Or.inr ⟨h2s, h1b⟩
      · obtain ⟨Bv, _, _, huniq, _, _⟩ := hX_info v hvX
        have e1 := huniq (blk5 c₁).1 (hT5_sub (blk5 c₁).2) h1b
        have e2 := huniq (blk5 c₂).1 (hT5_sub (blk5 c₂).2) h2b
        exact absurd (hblk5_inj (Subtype.ext (e1.trans e2.symm))) hc12
    have hX_le2 : X.card ≤ 2 := by
      let X1 := X.filter fun v => H.colOf v = col5 c₁ ∧ v ∈ (blk5 c₂).1
      let X2 := X.filter fun v => H.colOf v = col5 c₂ ∧ v ∈ (blk5 c₁).1
      have hsub : X ⊆ X1 ∪ X2 := fun v hv => (hX_sub_2 v hv).elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hv, h⟩))
      have hc1 : X1.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
        by_contra hne
        have ha10 := (mem_filter.mp (mem_filter.mp ha).1).1; have hb10 := (mem_filter.mp (mem_filter.mp hb).1).1
        have hsub2 : ({a, b} : Block13) ⊆ H.starTri (col5 c₁) ∩ (blk5 c₂).1 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2.1 ▸ H.hcol_mem a (mem_erase.mp (mem_sdiff.mp ha10).1).1, (mem_filter.mp ha).2.2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hb).2.1 ▸ H.hcol_mem b (mem_erase.mp (mem_sdiff.mp hb10).1).1, (mem_filter.mp hb).2.2⟩))
        have hne_s : H.starTri (col5 c₁) ≠ (blk5 c₂).1 := fun h => (mem_filter.mp (hT_sub (hT5_sub (blk5 c₂).2))).2 (h ▸ H.hstar_v0 _)
        have hc := (card_le_card hsub2).trans (hlin _ (mem_filter.mp (H.hstar_mem _)).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 c₂).2))).1).1 hne_s)
        rw [card_pair hne] at hc; omega
      have hc2 : X2.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
        by_contra hne
        have ha10 := (mem_filter.mp (mem_filter.mp ha).1).1; have hb10 := (mem_filter.mp (mem_filter.mp hb).1).1
        have hsub2 : ({a, b} : Block13) ⊆ H.starTri (col5 c₂) ∩ (blk5 c₁).1 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2.1 ▸ H.hcol_mem a (mem_erase.mp (mem_sdiff.mp ha10).1).1, (mem_filter.mp ha).2.2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hb).2.1 ▸ H.hcol_mem b (mem_erase.mp (mem_sdiff.mp hb10).1).1, (mem_filter.mp hb).2.2⟩))
        have hne_s : H.starTri (col5 c₂) ≠ (blk5 c₁).1 := fun h => (mem_filter.mp (hT_sub (hT5_sub (blk5 c₁).2))).2 (h ▸ H.hstar_v0 _)
        have hc := (card_le_card hsub2).trans (hlin _ (mem_filter.mp (H.hstar_mem _)).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 c₁).2))).1).1 hne_s)
        rw [card_pair hne] at hc; omega
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hU_b4 : ∀ i ∈ U, (blk5 i).1.card = 4 := fun i hi => by
      have hsubA : (univ.filter fun v => i ∈ Sch v) ⊆ X := fun v hv => by
        have hiS := (mem_filter.mp hv).2
        have hpos : 0 < need5 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i, hiS⟩
        have hv10 : v ∈ V10 := by by_contra hnot; dsimp only [need5] at hpos; rw [if_neg hnot] at hpos; omega
        exact mem_filter.mpr ⟨hv10, ⟨i, mem_inter.mpr ⟨hiS, hi⟩⟩⟩
      have ha_le2 : (univ.filter fun v => i ∈ Sch v).card ≤ 2 := (card_le_card hsubA).trans hX_le2
      have h8 := (mem_filter.mp (hU_subH hi)).2; have hsc := hSc5_card i; dsimp only [load] at h8
      have h4 := hb4 (blk5 i).1 (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).1).1; omega
    have hU_le1 : U.card ≤ 1 := by
      rw [← hn4_1]
      exact card_le_card_of_injOn (fun i => (blk5 i).1)
        (fun i hi => mem_coe.mpr (mem_filter.mpr ⟨hT5_sub (blk5 i).2, hU_b4 i (mem_coe.mp hi)⟩))
        (fun a _ b _ h => hblk5_inj (Subtype.ext h))
    obtain ⟨i₀, hi₀U⟩ := hUne
    have hne_i0 : c₁ ≠ i₀ ∧ c₂ ≠ i₀ :=
      ⟨fun h => by have := (mem_filter.mp (hU_subH (h ▸ hi₀U))).2; omega,
       fun h => by have := (mem_filter.mp (hU_subH (h ▸ hi₀U))).2; omega⟩
    have hc12_card3 : (blk5 c₁).1.card = 3 ∧ (blk5 c₂).1.card = 3 := by
      have h3of : ∀ c : Fin 5, c ≠ i₀ → (blk5 c).1.card = 3 := fun c hne => by
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 c).2))).1).2
        have h4 := hb4 (blk5 c).1 (mem_filter.mp (mem_filter.mp (hT_sub (hT5_sub (blk5 c).2))).1).1
        by_contra hne3
        have hc4 : (blk5 c).1.card = 4 := by omega
        have hsub2 : ({(blk5 c).1, (blk5 i₀).1} : Finset Block13) ⊆ T.filter fun b => b.card = 4 :=
          insert_subset (mem_filter.mpr ⟨hT5_sub (blk5 c).2, hc4⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hT5_sub (blk5 i₀).2, hU_b4 i₀ hi₀U⟩))
        have hne_b : (blk5 c).1 ≠ (blk5 i₀).1 := fun h => hne (hblk5_inj (Subtype.ext h))
        have hc := card_le_card hsub2; rw [card_pair hne_b, hn4_1] at hc; omega
      exact ⟨h3of c₁ hne_i0.1, h3of c₂ hne_i0.2⟩
    have hX_need2 : ∀ v ∈ X, need5 v = 2 := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; have hd1 := hX_dT1 v hvX
      obtain ⟨Bv, _, _, huniq, _, _⟩ := hX_info v hvX
      have hBv3 : Bv.card = 3 := by
        rcases hX_sub_2 v hvX with ⟨_, hb⟩ | ⟨_, hb⟩
        · have heq := huniq (blk5 c₂).1 (hT5_sub (blk5 c₂).2) hb; rw [← heq]; exact hc12_card3.2
        · have heq := huniq (blk5 c₁).1 (hT5_sub (blk5 c₁).2) hb; rw [← heq]; exact hc12_card3.1
      have hq0 : q4 v = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
        have heq := huniq b (mem_filter.mp (mem_filter.mp hb).1).1 (mem_filter.mp hb).2
        have h4 := (mem_filter.mp (mem_filter.mp hb).1).2; rw [heq] at h4; omega
      dsimp only [need5, need0]; rw [if_pos hv10, if_pos (by omega : dT v ≤ 1), if_neg (hX_prop v hvX).1]; omega
    obtain ⟨v0, hv0X⟩ := hX_ne
    have hU_ge2 := card_le_card (hX_prop v0 hv0X).2.1
    rw [hSch_card v0, hX_need2 v0 hv0X] at hU_ge2; omega
  obtain ⟨ord5, hord5⟩ := exists_peel_order CanLast hpeel
  let Sfull7 : Fin 7 → Block13 := fun c =>
    if h : c.1 < 6 then
      let c6 : Fin 6 := ⟨c.1, h⟩
      if hc0 : c6 = c0 then H.starTri c0
      else insert H.v0 (Sc5 (hcol5_surj c6 hc0).choose)
    else t₁ ∪ t₂
  have hSfull7_col5 : ∀ i : Fin 5, Sfull7 (col5 i).castSucc = insert H.v0 (Sc5 i) := fun i => by
    simp only [Sfull7, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, dif_neg (hcol5_ne i)]
    have heq : (hcol5_surj (col5 i) (hcol5_ne i)).choose = i :=
      hcol5_inj (hcol5_surj (col5 i) (hcol5_ne i)).choose_spec
    rw [heq]
  have hSfull7_c0 : Sfull7 c0.castSucc = H.starTri c0 := by
    simp only [Sfull7, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
  have hSfull7_6 : Sfull7 6 = t₁ ∪ t₂ := by
    dsimp only [Sfull7]; rw [dif_neg (by decide : ¬ (6 : Fin 7).1 < 6)]
  have hSfull7_erase : ∀ i : Fin 5, (Sfull7 (col5 i).castSucc).erase H.v0 = Sc5 i := fun i => by
    rw [hSfull7_col5 i, erase_insert (fun hm => by
      rcases mem_union.mp hm with h1 | h2
      · exact (mem_erase.mp h1).1 rfl
      · exact (mem_filter.mp (hT_sub (hT5_sub (blk5 i).2))).2 h2)]
  let ord7 : Fin 7 → Fin 7 := fun t =>
    if h5 : t.1 < 5 then (col5 (ord5 ⟨t.1, h5⟩)).castSucc
    else if t.1 = 5 then c0.castSucc
    else 6
  have hord7_inj : Function.Injective ord7 := fun a b hab => by
    dsimp only [ord7] at hab; split_ifs at hab with ha5 hb5 hb5 ha5' hb5' hb5'
    · exact Fin.ext (Fin.mk.inj (ord5.injective (hcol5_inj (Fin.castSucc_injective 6 hab))))
    · exact absurd (Fin.castSucc_injective 6 hab) (hcol5_ne _)
    · have := congrArg Fin.val hab; change (col5 _).1 = 6 at this; omega
    · exact absurd (Fin.castSucc_injective 6 hab.symm) (hcol5_ne _)
    · exact Fin.ext (by omega)
    · have := congrArg Fin.val hab; change c0.1 = 6 at this; omega
    · have := congrArg Fin.val hab; change 6 = (col5 _).1 at this; omega
    · have := congrArg Fin.val hab; change 6 = c0.1 at this; omega
    · exact Fin.ext (by have := a.2; have := b.2; omega)
  let A7 : Fin 7 → Block13 := fun t =>
    if h5 : t.1 < 5 then univ.filter fun v => ord5 ⟨t.1, h5⟩ ∈ Sch v
    else if t.1 = 5 then P
    else ∅
  let need7 (v : Fin 13) : ℕ := if v ∈ P then need5 v + 1 else 0
  have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
    by_cases hvP : v ∈ P
    · have hv10 := (mem_filter.mp hvP).1
      have h5_sub : (univ.filter fun t : Fin 5 => ord5 t ∈ Sch v).image (fun t : Fin 5 => (⟨t.1, by omega⟩ : Fin 7)) ⊆
          (univ.filter fun t : Fin 7 => v ∈ A7 t).erase ⟨5, by omega⟩ := fun x hx => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        refine mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        dsimp only [A7]; rw [dif_pos t.2]; exact mem_filter.mpr ⟨mem_univ v, (mem_filter.mp ht).2⟩
      have h5_mem : (⟨5, by omega⟩ : Fin 7) ∈ univ.filter fun t : Fin 7 => v ∈ A7 t :=
        mem_filter.mpr ⟨mem_univ _, by dsimp only [A7]; rw [dif_neg (by omega), if_pos rfl]; exact hvP⟩
      have h5_card : (univ.filter fun t : Fin 5 => ord5 t ∈ Sch v).card = (Sch v).card :=
        card_bij (fun t _ => ord5 t) (fun t ht => (mem_filter.mp ht).2)
          (fun _ _ _ _ h => ord5.injective h)
          (fun i hi => ⟨ord5.symm i, mem_filter.mpr ⟨mem_univ _, by simp [hi]⟩, ord5.apply_symm_apply i⟩)
      have hc := card_le_card h5_sub
      rw [card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)), h5_card, hSch_card v, card_erase_of_mem h5_mem] at hc
      have hpos : 1 ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := card_pos.mpr ⟨⟨5, by omega⟩, h5_mem⟩
      dsimp only [need7]; rw [if_pos hvP]; omega
    · dsimp only [need7]; rw [if_neg hvP]; omega
  have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13),
      Function.Injective g ∧ A7 t = univ.image g ∧
      ∀ j : Fin r,
        (j.1 + 1) + min
          (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ g j ∉ Sfull7 (ord7 t')).card
          (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g j ∈ A7 t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
    intro t
    by_cases ht5 : t.1 < 5
    · let t5 : Fin 5 := ⟨t.1, ht5⟩
      let i := ord5 t5
      have hAt_eq : A7 t = univ.filter fun v => i ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht5]
      have hord_eq : ord7 t = (col5 i).castSucc := by dsimp only [ord7]; rw [dif_pos ht5]
      let U := univ.filter fun j : Fin 5 => (ord5.symm j).1 ≤ t5.1
      have hcan : CanLast U i := hord5 t5
      let score (v : Fin 13) : ℕ :=
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card -
          min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
              (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card)
      have hv_inP : ∀ v ∈ A7 t, v ∈ P := fun v hv => by
        rw [hAt_eq] at hv; have hpos : 0 < need5 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i, (mem_filter.mp hv).2⟩
        have hv10 : v ∈ V10 := by by_contra h; dsimp only [need5] at hpos; rw [if_neg h] at hpos; omega
        have hd1 : dT v ≤ 1 := by dsimp only [need5, need0] at hpos; rw [if_pos hv10] at hpos; split_ifs at hpos <;> omega
        exact mem_filter.mpr ⟨hv10, hd1⟩
      have havail_base : ∀ v ∈ A7 t,
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (Sc5 i).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := fun v hv => by
        have hvP := hv_inP v hv; have hvV' := (mem_sdiff.mp (mem_filter.mp hvP).1).1
        rw [hAt_eq] at hv; have hvS : i ∈ Sch v := (mem_filter.mp hv).2
        rw [hord_eq]; have hvnotS : v ∉ Sfull7 (col5 i).castSucc := by
          rw [hSfull7_col5 i, mem_insert]; push Not
          exact ⟨(mem_erase.mp hvV').1, hSch_notSc v i hvS⟩
        have h1 := H.avail_lb_v0 hlin (Sfull7 (col5 i).castSucc) v (mem_erase.mp hvV').1 hvnotS
        rwa [hSfull7_erase i] at h1
      have hfut_ge1 : ∀ v ∈ A7 t,
          1 + (univ.filter fun t' : Fin 5 => t5.1 < t'.1 ∧ ord5 t' ∈ Sch v).card ≤
            (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card ∧
          (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card + 1 ≤ need7 v := fun v hv => by
        have hvP := hv_inP v hv
        let Sfut5 : Finset (Fin 7) := (univ.filter fun t' : Fin 5 => t5.1 < t'.1 ∧ ord5 t' ∈ Sch v).image (fun x => ⟨x.1, by omega⟩)
        have hsub : insert (⟨5, by omega⟩ : Fin 7) Sfut5 ⊆ univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t' :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, by omega, by dsimp only [A7]; rw [dif_neg (by omega), if_pos rfl]; exact hvP⟩)
            (fun x hx => by
              obtain ⟨t', ht', rfl⟩ := mem_image.mp hx
              refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.1, ?_⟩
              dsimp only [A7]; rw [dif_pos t'.2]; exact mem_filter.mpr ⟨mem_univ v, (mem_filter.mp ht').2.2⟩)
        have h5not : (⟨5, by omega⟩ : Fin 7) ∉ Sfut5 := fun hm => by
          obtain ⟨t', _, heq⟩ := mem_image.mp hm; have := congrArg Fin.val heq; dsimp only at this; omega
        have hlb := card_le_card hsub
        rw [card_insert_of_notMem h5not, card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h))] at hlb
        have hub_eq : (univ.filter fun t' : Fin 7 => v ∈ A7 t').card = need7 v := by
          have hsub_all : univ.filter (fun t' : Fin 7 => v ∈ A7 t') =
              insert ⟨5, by omega⟩ ((univ.filter fun t' : Fin 5 => ord5 t' ∈ Sch v).image fun x => ⟨x.1, by omega⟩) := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
            constructor
            · intro hx; dsimp only [A7] at hx; split_ifs at hx with h5' h5eq
              · exact Or.inr ⟨⟨x.1, h5'⟩, (mem_filter.mp hx).2, Fin.ext rfl⟩
              · exact Or.inl (Fin.ext h5eq)
              · exact absurd hx (notMem_empty v)
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · dsimp only [A7]; rw [dif_neg (by omega), if_pos rfl]; exact hvP
              · dsimp only [A7]; rw [dif_pos y.2]; exact mem_filter.mpr ⟨mem_univ v, hy⟩
          have h5n : (⟨5, by omega⟩ : Fin 7) ∉ (univ.filter fun t' : Fin 5 => ord5 t' ∈ Sch v).image (fun x : Fin 5 => (⟨x.1, by omega⟩ : Fin 7)) :=
            fun hm => by obtain ⟨y, _, heq⟩ := mem_image.mp hm; have := congrArg Fin.val heq; dsimp only at this; omega
          have h5c : (univ.filter fun t' : Fin 5 => ord5 t' ∈ Sch v).card = need5 v := by
            rw [← hSch_card v]
            exact card_bij (fun x _ => ord5 x) (fun x hx => (mem_filter.mp hx).2)
              (fun _ _ _ _ h => ord5.injective h)
              (fun j hj => ⟨ord5.symm j, mem_filter.mpr ⟨mem_univ _, by simp [hj]⟩, ord5.apply_symm_apply j⟩)
          rw [hsub_all, card_insert_of_notMem h5n, card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)), h5c]
          dsimp only [need7]; rw [if_pos hvP]
        have hsub2 : insert t (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t') ⊆ univ.filter fun t' : Fin 7 => v ∈ A7 t' :=
          insert_subset (mem_filter.mpr ⟨mem_univ t, hv⟩) (fun t' ht' => mem_filter.mpr ⟨mem_univ t', (mem_filter.mp ht').2.2⟩)
        have htnot : t ∉ univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t' := fun hm => Nat.lt_irrefl t.1 (mem_filter.mp hm).2.1
        have hub := card_le_card hsub2; rw [card_insert_of_notMem htnot, hub_eq] at hub
        exact ⟨by omega, hub⟩
      have hbase : ∀ v ∈ A7 t,
          7 - (Sc5 i).card + (univ.filter fun t' : Fin 5 => t5.1 < t'.1 ∧ ord5 t' ∈ Sch v).card +
            (if v = s then 1 else 0) ≤ score v := fun v hv => by
        have hvP := hv_inP v hv; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
        have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hav := havail_base v hv
        have hb := (hSc5_bounds i).2; obtain ⟨hf1, hf2⟩ := hfut_ge1 v hv
        have hsc_ge : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card -
            (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card) ≤ score v := by
          have hmin : min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
                (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card) ≤
              need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card := Nat.min_le_right _ _
          dsimp only [score]; omega
        dsimp only [need7, need5, need0] at hsc_ge hf2
        rw [if_pos hvP, if_pos hv10, if_pos hd1] at hsc_ge hf2
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        by_cases hvs : v = s
        · rw [if_pos hvs] at hsc_ge hf2 ⊢; omega
        · rw [if_neg hvs] at hsc_ge hf2 ⊢; omega
      have hloss_le : ∀ v ∈ A7 t,
          min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
              (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := fun v hv => by
        have hvP := hv_inP v hv; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
        have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hav := havail_base v hv
        have hb := (hSc5_bounds i).2; obtain ⟨hf1, hf2⟩ := hfut_ge1 v hv
        refine (Nat.min_le_right _ _).trans ?_
        dsimp only [need7, need5, need0] at hf2 ⊢
        rw [if_pos hvP, if_pos hv10, if_pos hd1] at hf2 ⊢
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        by_cases hvs : v = s
        · rw [if_pos hvs] at hf2 ⊢; omega
        · rw [if_neg hvs] at hf2 ⊢; omega
      obtain ⟨r, g, hginj, hgimg, hgsc⟩ := exists_staircase_enum (A7 t) score fun b => by
        rcases hcan with hle7 | ⟨vg, hvg10, hvgS, hgood⟩
        · by_cases hlt : b < (A7 t).card
          · have hemp : ((A7 t).filter fun v => score v ≤ b) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro v hv
              have h1 := hbase v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2
              rw [hAt_eq] at hlt; dsimp only [load, i] at hle7 h1 hlt; omega
            rw [hemp, card_empty]; omega
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · have hvgA : vg ∈ A7 t := hAt_eq ▸ mem_filter.mpr ⟨mem_univ vg, hvgS⟩
          have hvg_ge : 8 - (Sc5 i).card ≤ score vg := by
            rcases hgood with rfl | ⟨j, hjnU, hjS⟩ | ⟨hd1g, hpen0⟩
            · have h1 := hbase vg hvgA; rw [if_pos rfl] at h1; omega
            · have h1 := hbase vg hvgA
              have hgt : t5.1 < (ord5.symm j).1 := by by_contra hle; exact hjnU (mem_filter.mpr ⟨mem_univ j, by omega⟩)
              have hfp : 1 ≤ (univ.filter fun t' : Fin 5 => t5.1 < t'.1 ∧ ord5 t' ∈ Sch vg).card :=
                card_pos.mpr ⟨ord5.symm j, mem_filter.mpr ⟨mem_univ _, hgt, by simp [hjS]⟩⟩
              omega
            · have hpos_dT : 0 < (T.filter fun b => vg ∈ b).card := by change 0 < dT vg; omega
              dsimp only [pen] at hpen0; rw [dif_pos ⟨hvg10, hd1g⟩] at hpen0
              have hndj : ¬ Disjoint (card_pos.mp hpos_dT).choose (Sc5 i) :=
                fun hdj => by rw [if_pos hdj] at hpen0; omega
              set Bv := (card_pos.mp hpos_dT).choose
              have hBv_mem := (card_pos.mp hpos_dT).choose_spec
              obtain ⟨z, hzBv, hzSc⟩ := not_disjoint_iff.mp hndj
              have hvP := hv_inP vg hvgA; have hvgV' := (mem_sdiff.mp hvg10).1
              have hzne : z ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_filter.mp hBv_mem).1)).2 (h ▸ hzBv)
              have hvgnotS : vg ∉ Sfull7 (ord7 t) := by
                rw [hord_eq, hSfull7_col5 i, mem_insert]; push Not; exact ⟨(mem_erase.mp hvgV').1, hSch_notSc vg i hvgS⟩
              have hav1 := H.avail_lb_v0_hit hlin (Sfull7 (ord7 t)) vg (mem_erase.mp hvgV').1 hvgnotS
                Bv (mem_filter.mp (hT_sub (mem_filter.mp hBv_mem).1)).1 (mem_filter.mp hBv_mem).2 z hzBv
                (mem_erase.mpr ⟨hzne, by rw [hord_eq, hSfull7_col5 i]; exact mem_insert_of_mem hzSc⟩)
              rw [hord_eq, hSfull7_erase i] at hav1
              have hd2 := hd2_formula vg hvgV'; have hb := (hSc5_bounds i).2
              obtain ⟨hf1, hf2⟩ := hfut_ge1 vg hvgA
              have hsc_ge : ((L.filter fun e => e.card = 2 ∧ vg ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card -
                  (need7 vg - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ vg ∈ A7 t').card) ≤ score vg := by
                have hmin : min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ vg ∉ Sfull7 (ord7 t')).card
                      (need7 vg - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ vg ∈ A7 t').card) ≤
                    need7 vg - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ vg ∈ A7 t').card := Nat.min_le_right _ _
                dsimp only [score]; omega
              rw [hord_eq] at hsc_ge
              dsimp only [need7, need5, need0] at hsc_ge hf2
              rw [if_pos hvP, if_pos hvg10, if_pos (by omega : dT vg ≤ 1)] at hsc_ge hf2
              have hq : q4 vg ≤ dT vg := card_le_card (filter_subset_filter _ (filter_subset _ _))
              by_cases hvs : vg = s
              · rw [if_pos hvs] at hsc_ge hf2; omega
              · rw [if_neg hvs] at hsc_ge hf2; omega
          have hle8 := hload_le8 i
          by_cases hlt : b + 1 < (A7 t).card
          · have hemp : ((A7 t).filter fun v => score v ≤ b) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro v hv
              have h1 := hbase v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2
              rw [hAt_eq] at hlt; dsimp only [load, i] at hle8 h1 hlt; omega
            rw [hemp, card_empty]; omega
          · by_cases heq : b + 1 = (A7 t).card
            · have hsub : ((A7 t).filter fun v => score v ≤ b) ⊆ (A7 t).erase vg := fun v hv =>
                mem_erase.mpr ⟨fun e => by
                  have h2 := (mem_filter.mp hv).2; rw [e] at h2
                  rw [hAt_eq] at heq; dsimp only [load, i] at hle8 hvg_ge heq; omega, (mem_filter.mp hv).1⟩
              exact ((card_le_card hsub).trans (le_of_eq (card_erase_of_mem hvgA))).trans (by omega)
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
      refine ⟨r, g, hginj, hgimg, fun j => ?_⟩
      have h1 := hgsc j; have h2 := hloss_le (g j) (hgimg.symm ▸ mem_image_of_mem g (mem_univ j))
      dsimp only [score] at h1; omega
    · by_cases ht5eq : t.1 = 5
      ·
        have hAt_eq : A7 t = P := by dsimp only [A7]; rw [dif_neg ht5, if_pos ht5eq]
        have hord_eq : ord7 t = c0.castSucc := by dsimp only [ord7]; rw [dif_neg ht5, if_pos ht5eq]
        let score (v : Fin 13) : ℕ :=
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card -
            min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
                (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card)
        have hsc4 : ∀ v ∈ P, 4 + (if v = s then 1 else 0) ≤ score v ∧
            min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
                (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card) ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := fun v hvP => by
          have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
          have hvV' := (mem_sdiff.mp hv10).1; have hd2 := hd2_formula v hvV'
          have hvnot : v ∉ H.starTri c0 := fun hm => (mem_sdiff.mp hv10).2 (hP0_eq ▸ mem_erase.mpr ⟨(mem_erase.mp hvV').1, hm⟩)
          have hav := H.avail_lb_v0 hlin (H.starTri c0) v (mem_erase.mp hvV').1 hvnot
          rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0] at hav
          have hmin : min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∉ Sfull7 (ord7 t')).card
                (need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card) ≤
              need7 v - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A7 t').card := Nat.min_le_right _ _
          dsimp only [score]
          rw [hord_eq, hSfull7_c0]
          dsimp only [need7, need5, need0] at hmin ⊢
          rw [if_pos hvP, if_pos hv10, if_pos hd1] at hmin ⊢
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          by_cases hvs : v = s
          · rw [if_pos hvs] at hmin ⊢; exact ⟨by omega, by omega⟩
          · rw [if_neg hvs] at hmin ⊢; exact ⟨by omega, by omega⟩
        obtain ⟨r, g, hginj, hgimg, hgsc⟩ := exists_staircase_enum (A7 t) score fun b => by
          rw [hAt_eq]
          by_cases hb4 : b < 4
          · have hemp : (P.filter fun v => score v ≤ b) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro v hv
              have := (hsc4 v (mem_filter.mp hv).1).1; have := (mem_filter.mp hv).2; omega
            rw [hemp, card_empty]; omega
          · by_cases hb4e : b = 4
            · have hsub : P.filter (fun v => score v ≤ b) ⊆ P.erase s := fun v hv =>
                mem_erase.mpr ⟨fun h => by subst h; have := (hsc4 v (mem_filter.mp hv).1).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                  (mem_filter.mp hv).1⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hsP] at hle; omega
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
        refine ⟨r, g, hginj, hgimg, fun j => ?_⟩
        have hgjP : g j ∈ P := hAt_eq ▸ (hgimg.symm ▸ mem_image_of_mem g (mem_univ j))
        have h1 := hgsc j; have h2 := (hsc4 (g j) hgjP).2; dsimp only [score] at h1; omega
      ·
        have hAt_eq : A7 t = ∅ := by dsimp only [A7]; rw [dif_neg ht5, if_neg ht5eq]
        exact ⟨0, Fin.elim0, fun a => Fin.elim0 a, by rw [hAt_eq]; simp, fun j => Fin.elim0 j⟩
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
  let c3 : ↑L3 → Fin 7 := fun b =>
    if hv0 : H.v0 ∈ b.1 then ((H.hstar_all b.1 b.2 hv0).choose).castSucc
    else if h5 : b.1 ∈ T5 then (f ⟨b.1, h5⟩).castSucc
    else 6
  have hc3_sub : ∀ b : ↑L3, b.1 ⊆ Sfull7 (c3 b) := fun b => by
    dsimp only [c3]; split_ifs with hv0 h5
    · have heq := (H.hstar_all b.1 b.2 hv0).choose_spec
      set cs := (H.hstar_all b.1 b.2 hv0).choose
      by_cases hcs : cs = c0
      · rw [hcs] at heq; rw [hcs, hSfull7_c0, heq]
      · obtain ⟨i, hi⟩ := hcol5_surj cs hcs
        rw [← hi, hSfull7_col5 i]; intro x hx
        by_cases hx0 : x = H.v0
        · exact hx0 ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hx0, hi ▸ heq.symm ▸ hx⟩))
    · have hfne := hf_ne_c0 ⟨b.1, h5⟩
      have hbi : blk5 (f5 ⟨b.1, h5⟩) = ⟨b.1, h5⟩ := hf5_inj (hblk5_f _)
      rw [← hf5_eq ⟨b.1, h5⟩, hSfull7_col5 (f5 ⟨b.1, h5⟩)]
      intro x hx; exact mem_insert_of_mem (mem_union_right _ (by rw [hbi]; exact hx))
    · rw [hSfull7_6]
      have hbT : b.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨b.2, hv0⟩
      by_cases h1 : b.1 = t₁
      · exact h1 ▸ subset_union_left
      · have h2 : b.1 = t₂ := by
          by_contra hne2; exact h5 (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨h1, hbT⟩⟩)
        exact h2 ▸ subset_union_right
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hAB ⟨x, hx⟩ hceq
    have hxA := (mem_inter.mp hx).1; have hxB := (mem_inter.mp hx).2
    dsimp only [c3] at hceq
    by_cases hA : H.v0 ∈ A.1 <;> by_cases hB : H.v0 ∈ B.1
    · rw [dif_pos hA, dif_pos hB] at hceq
      exact hAB (Subtype.ext ((H.hstar_all A.1 A.2 hA).choose_spec.symm.trans
        ((Fin.castSucc_injective 6 hceq) ▸ (H.hstar_all B.1 B.2 hB).choose_spec)))
    · rw [dif_pos hA, dif_neg hB] at hceq
      by_cases hB5 : B.1 ∈ T5
      · rw [dif_pos hB5] at hceq
        have h1 := (H.hstar_all A.1 A.2 hA).choose_spec
        have hxne : x ≠ H.v0 := fun h => hB (h ▸ hxB)
        have hxc : H.colOf x = f ⟨B.1, hB5⟩ := (H.hcol_unique x hxne _ (h1.symm ▸ hxA)).trans (Fin.castSucc_injective 6 hceq)
        exact (mem_sdiff.mp (hfav ⟨B.1, hB5⟩)).2 (hxc ▸ mem_image.mpr ⟨x, hxB, rfl⟩)
      · rw [dif_neg hB5] at hceq
        have := congrArg Fin.val hceq; change (H.hstar_all A.1 A.2 hA).choose.1 = 6 at this; omega
    · rw [dif_neg hA, dif_pos hB] at hceq
      by_cases hA5 : A.1 ∈ T5
      · rw [dif_pos hA5] at hceq
        have h2 := (H.hstar_all B.1 B.2 hB).choose_spec
        have hxne : x ≠ H.v0 := fun h => hA (h ▸ hxA)
        have hxc : H.colOf x = f ⟨A.1, hA5⟩ := (H.hcol_unique x hxne _ (h2.symm ▸ hxB)).trans (Fin.castSucc_injective 6 hceq).symm
        exact (mem_sdiff.mp (hfav ⟨A.1, hA5⟩)).2 (hxc ▸ mem_image.mpr ⟨x, hxA, rfl⟩)
      · rw [dif_neg hA5] at hceq
        have := congrArg Fin.val hceq; change 6 = (H.hstar_all B.1 B.2 hB).choose.1 at this; omega
    · rw [dif_neg hA, dif_neg hB] at hceq
      by_cases hA5 : A.1 ∈ T5 <;> by_cases hB5 : B.1 ∈ T5
      · rw [dif_pos hA5, dif_pos hB5] at hceq
        exact hAB (Subtype.ext (congrArg (Subtype.val : ↑T5 → Block13) (hfinj (Fin.castSucc_injective 6 hceq))))
      · rw [dif_pos hA5, dif_neg hB5] at hceq
        have := congrArg Fin.val hceq; change (f ⟨A.1, hA5⟩).1 = 6 at this; omega
      · rw [dif_neg hA5, dif_pos hB5] at hceq
        have := congrArg Fin.val hceq; change 6 = (f ⟨B.1, hB5⟩).1 at this; omega
      · have hAT : A.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨A.2, hA⟩
        have hBT : B.1 ∈ T := by rw [hT_def]; exact mem_filter.mpr ⟨B.2, hB⟩
        have hA12 : A.1 = t₁ ∨ A.1 = t₂ := by
          by_contra h; push Not at h; exact hA5 (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, hAT⟩⟩)
        have hB12 : B.1 = t₁ ∨ B.1 = t₂ := by
          by_contra h; push Not at h; exact hB5 (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, hBT⟩⟩)
        rcases hA12 with hA1 | hA2 <;> rcases hB12 with hB1 | hB2
        · exact hAB (Subtype.ext (hA1.trans hB1.symm))
        · exact disjoint_left.mp hdj12 (hA1 ▸ hxA) (hB2 ▸ hxB)
        · exact disjoint_right.mp hdj12 (hA2 ▸ hxA) (hB1 ▸ hxB)
        · exact hAB (Subtype.ext (hA2.trans hB2.symm))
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
    have hdu0_2 : 2 ≤ dT u₀ := hdu0_ge2
    have hdu1_2 : 2 ≤ dT u₁ := hdu1_ge2
    have hv10 : v ∈ V10 := mem_sdiff.mpr ⟨hvV', fun hm => by
      change 2 ≤ dT u₀ at hdu0_ge2; change 2 ≤ dT u₁ at hdu1_ge2
      rcases mem_insert.mp hm with rfl | h2
      · omega
      · rw [mem_singleton.mp h2] at hd1; omega⟩
    exact mem_filter.mpr ⟨hv10, hd1⟩
  refine close_of_k7_precover_any L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match
    (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) hN0_pdisj s ?_ ?_
  · intro v hd3
    have hvP := hv_inP_of_d3 v hd3; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
    have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need7, need5, need0] at hcov_v; rw [if_pos hvP, if_pos hv10, if_pos hd1] at hcov_v
    split_ifs at hcov_v <;> omega
  · intro v hd3 hnes
    have hvP := hv_inP_of_d3 v hd3; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
    have hcov_v := hN0_cov v; have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need7, need5, need0] at hcov_v; rw [if_pos hvP, if_pos hv10, if_pos hd1, if_neg hnes] at hcov_v
    omega
end E19D6N4C2T7One
namespace E19D6N4C2T6One
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4C2T7One E19D6N4C3One
open scoped Classical
lemma close_of_k7_precover_path3 (L : Finset Block13)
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
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (s₁ s₂ u₁ : Fin 13)
    (hno_edge : ∀ e ∈ L, e.card = 2 → ¬ (s₁ ∈ e ∧ s₂ ∈ e))
    (hrem_le6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hrem_eq6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card = 6 →
      v = s₁ ∨ v = s₂ ∨ v = u₁) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨7, c3, N0, hc3, hN0_match, hN0_disjB, ?_, ?_⟩
  · intro v
    have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card :=
      card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) (Subset.refl _))
    have := hrem_le6 v; omega
  · intro B hB hBne
    have hB_sub3 : ∀ v ∈ B, v = s₁ ∨ v = s₂ ∨ v = u₁ := fun v hv => by
      have hm := (mem_filter.mp (hB hv)).2
      have hle : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card :=
        card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) (Subset.refl _))
      have h6 := hrem_le6 v
      exact hrem_eq6 v (by omega)
    by_cases hs1 : s₁ ∈ B
    · refine ⟨s₁, hs1, ?_⟩
      have hsub : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N0).filter
          fun e => s₁ ∈ e ∧ e ⊆ B) ⊆ {{s₁, u₁}} := fun e he => by
        obtain ⟨heM, hs1e, heB⟩ := mem_filter.mp he
        have heL : e ∈ L := hML (mem_filter.mp (mem_sdiff.mp heM).1).1
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heM).1).2
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
        rw [mem_singleton]
        rcases mem_insert.mp hs1e with rfl | hs1b
        · have hbB : b ∈ B := heB (mem_insert_of_mem (mem_singleton_self b))
          rcases hB_sub3 b hbB with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact absurd ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩ (hno_edge _ heL (card_pair hab))
          · rfl
        · have hbs : b = s₁ := (mem_singleton.mp hs1b).symm
          rw [hbs] at hab heL heB ⊢
          have haB : a ∈ B := heB (mem_insert_self a {s₁})
          rcases hB_sub3 a haB with rfl | rfl | rfl
          · exact absurd rfl hab
          · exact absurd ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩ (hno_edge _ heL (card_pair hab))
          · exact pair_comm a s₁
      exact (card_le_card hsub).trans (by rw [card_singleton])
    · by_cases hs2 : s₂ ∈ B
      · refine ⟨s₂, hs2, ?_⟩
        have hsub : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N0).filter
            fun e => s₂ ∈ e ∧ e ⊆ B) ⊆ {{s₂, u₁}} := fun e he => by
          obtain ⟨heM, hs2e, heB⟩ := mem_filter.mp he
          have heL : e ∈ L := hML (mem_filter.mp (mem_sdiff.mp heM).1).1
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp heM).1).2
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
          rw [mem_singleton]
          rcases mem_insert.mp hs2e with rfl | hs2b
          · have hbB : b ∈ B := heB (mem_insert_of_mem (mem_singleton_self b))
            rcases hB_sub3 b hbB with rfl | rfl | rfl
            · exact absurd ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩ (hno_edge _ heL (card_pair hab))
            · exact absurd rfl hab
            · rfl
          · have hbs : b = s₂ := (mem_singleton.mp hs2b).symm
            rw [hbs] at hab heL heB ⊢
            have haB : a ∈ B := heB (mem_insert_self a {s₂})
            rcases hB_sub3 a haB with rfl | rfl | rfl
            · exact absurd ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩ (hno_edge _ heL (card_pair hab))
            · exact absurd rfl hab
            · exact pair_comm a s₂
        exact (card_le_card hsub).trans (by rw [card_singleton])
      · obtain ⟨x, hxB⟩ := hBne
        refine ⟨x, hxB, ?_⟩
        have hB_le1 : B.card ≤ 1 := by
          have hsub : B ⊆ {u₁} := fun v hv => mem_singleton.mpr (by
            rcases hB_sub3 v hv with rfl | rfl | rfl
            · exact absurd hv hs1
            · exact absurd hv hs2
            · rfl)
          exact (card_le_card hsub).trans (by rw [card_singleton])
        have hemp : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N0).filter
            fun e => x ∈ e ∧ e ⊆ B) = ∅ := filter_eq_empty_iff.mpr fun e he ⟨_, heB⟩ => by
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he).1).2
          have := card_le_card heB; omega
        rw [hemp, card_empty]; omega
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private lemma close_k7_C2_T6_d5_helper {L : Finset Block13} (H : D6Star L)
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
    (hT6 : T.card = 6)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (c0 : Fin 6)
    (u₀ u₁ : Fin 13) (hu01 : u₀ ≠ u₁)
    (hP0_eq : (H.starTri c0).erase H.v0 = {u₀, u₁})
    (hsplit_T : ∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t))
    (hdu0_5 : (T.filter fun b => u₀ ∈ b).card = 5)
    (hdu1_1 : (T.filter fun b => u₁ ∈ b).card = 1) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' : Finset (Fin 13) := univ.erase H.v0
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hu_mem_V' : ({u₀, u₁} : Finset (Fin 13)) ⊆ V' := fun x hx => by
    rw [← hP0_eq] at hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
  let V10 : Finset (Fin 13) := V' \ {u₀, u₁}
  have hV10_card : V10.card = 10 := by rw [card_sdiff_of_subset hu_mem_V', hV'12, card_pair hu01]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  obtain ⟨b₁, hb1_eq⟩ := card_eq_one.mp hdu1_1
  have hb1_mem : b₁ ∈ T.filter fun b => u₁ ∈ b := hb1_eq ▸ mem_singleton_self b₁
  have hb1T : b₁ ∈ T := (mem_filter.mp hb1_mem).1
  have hu1_b1 : u₁ ∈ b₁ := (mem_filter.mp hb1_mem).2
  have hu0_nb1 : u₀ ∉ b₁ := by rcases hsplit_T b₁ hb1T with ⟨_, hn1⟩ | ⟨_, hn0⟩; exact absurd hu1_b1 hn1; exact hn0
  let T5 : Finset Block13 := T.erase b₁
  have hT5_card : T5.card = 5 := by rw [card_erase_of_mem hb1T, hT6]
  have hT5_u0 : ∀ t ∈ T5, u₀ ∈ t ∧ u₁ ∉ t := fun t ht => by
    have htT := mem_of_mem_erase ht; have hne := (mem_erase.mp ht).1
    rcases hsplit_T t htT with h | ⟨hu1t, _⟩
    · exact h
    · exfalso; have hm : t ∈ T.filter fun b => u₁ ∈ b := mem_filter.mpr ⟨htT, hu1t⟩
      rw [hb1_eq, mem_singleton] at hm; exact hne hm
  have hT5_dj : Set.PairwiseDisjoint (T5 : Set Block13) (fun t => t.erase u₀) := fun t₁ h₁ t₂ h₂ hne => by
    rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    have hsub : ({x, u₀} : Block13) ⊆ t₁ ∩ t₂ := fun y hy => by
      rcases mem_insert.mp hy with rfl | h2
      · exact mem_inter.mpr ⟨(mem_erase.mp hx₁).2, (mem_erase.mp hx₂).2⟩
      · rw [mem_singleton.mp h2]; exact mem_inter.mpr ⟨(hT5_u0 t₁ h₁).1, (hT5_u0 t₂ h₂).1⟩
    have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hx₁).1] at hc
    have := hlin t₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase h₁))).1).1
      t₂ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase h₂))).1).1 hne
    omega
  have hT5_sub_V10 : T5.biUnion (fun t => t.erase u₀) ⊆ V10 := by
    intro x hx; obtain ⟨t, ht5, hxt⟩ := mem_biUnion.mp hx
    have hne0 := (mem_erase.mp hxt).1; have hxt' := (mem_erase.mp hxt).2
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub (mem_of_mem_erase ht5))).2 (h0 ▸ hxt'), mem_univ x⟩, fun hm => ?_⟩
    rcases mem_insert.mp hm with rfl | h1
    · exact hne0 rfl
    · rw [mem_singleton.mp h1] at hxt'; exact (hT5_u0 t ht5).2 hxt'
  have hsum_T5_ge10 : 10 ≤ ∑ t ∈ T5, (t.erase u₀).card := by
    calc 10 = ∑ _t ∈ T5, 2 := by rw [sum_const, smul_eq_mul, hT5_card]
      _ ≤ ∑ t ∈ T5, (t.erase u₀).card := sum_le_sum fun t ht => by
          rw [card_erase_of_mem (hT5_u0 t ht).1]
          have := (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).2; omega
  have hbiU_card : (T5.biUnion fun t => t.erase u₀).card = ∑ t ∈ T5, (t.erase u₀).card := card_biUnion hT5_dj
  have hbiU_le10 : (T5.biUnion fun t => t.erase u₀).card ≤ 10 := by
    rw [← hV10_card]; exact card_le_card hT5_sub_V10
  have hT5_part : T5.biUnion (fun t => t.erase u₀) = V10 :=
    eq_of_subset_of_card_le hT5_sub_V10 (by omega)
  have hT5_card3 : ∀ t ∈ T5, t.card = 3 := fun t ht => by
    have h3 : 3 ≤ t.card := (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).2
    by_contra hne3
    have hgt : 3 ≤ (t.erase u₀).card := by rw [card_erase_of_mem (hT5_u0 t ht).1]; omega
    have hsp := add_sum_erase T5 (fun b => (b.erase u₀).card) ht
    have hrest : 8 ≤ ∑ b ∈ T5.erase t, (b.erase u₀).card := by
      calc 8 = ∑ _b ∈ T5.erase t, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem ht, hT5_card]
        _ ≤ ∑ b ∈ T5.erase t, (b.erase u₀).card := sum_le_sum fun b hb => by
            rw [card_erase_of_mem (hT5_u0 b (mem_of_mem_erase hb)).1]
            have := (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase (mem_of_mem_erase hb)))).1).2; omega
    omega
  have hb1_card4 : b₁.card = 4 := by
    obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (T.filter fun b => b.card = 4).card)
    have hqT := (mem_filter.mp hq).1; have hq4 := (mem_filter.mp hq).2
    by_cases heq : q = b₁
    · exact heq ▸ hq4
    · have h3 := hT5_card3 q (mem_erase.mpr ⟨heq, hqT⟩); omega
  have hV10_dT5 : ∀ v ∈ V10, (T5.filter fun b => v ∈ b).card = 1 := fun v hv => by
    rw [← hT5_part] at hv
    obtain ⟨t₀, ht₀, hvt₀⟩ := mem_biUnion.mp hv
    have heq : T5.filter (fun b => v ∈ b) = {t₀} := eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨ht₀, (mem_erase.mp hvt₀).2⟩, fun t ht => by
        by_contra hne
        have hvt : v ∈ t.erase u₀ := mem_erase.mpr ⟨(mem_erase.mp hvt₀).1, (mem_filter.mp ht).2⟩
        exact disjoint_left.mp (hT5_dj (mem_filter.mp ht).1 ht₀ hne) hvt hvt₀⟩
    rw [heq, card_singleton]
  have hb1_sub_V10 : b₁.erase u₁ ⊆ V10 := fun x hx => by
    have hne1 := (mem_erase.mp hx).1; have hxb := (mem_erase.mp hx).2
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub hb1T)).2 (h0 ▸ hxb), mem_univ x⟩, fun hm => ?_⟩
    rcases mem_insert.mp hm with rfl | h1
    · exact hu0_nb1 hxb
    · exact hne1 (mem_singleton.mp h1)
  let V7 : Finset (Fin 13) := V10 \ b₁
  have hV7_eq : V7 = V10 \ b₁.erase u₁ := by
    ext x; simp only [V7, mem_sdiff, mem_erase]
    constructor
    · rintro ⟨hx10, hxb⟩; exact ⟨hx10, fun h => hxb h.2⟩
    · rintro ⟨hx10, hnot⟩; refine ⟨hx10, fun hxb => hnot ⟨fun h1 => ?_, hxb⟩⟩
      subst h1; exact (mem_sdiff.mp hx10).2 (mem_insert_of_mem (mem_singleton_self _))
  have hV7_card : V7.card = 7 := by
    rw [hV7_eq, card_sdiff_of_subset hb1_sub_V10, hV10_card, card_erase_of_mem hu1_b1, hb1_card4]
  have hV7_dT1 : ∀ v ∈ V7, dT v = 1 ∧ q4 v = 0 := fun v hv => by
    have hv10 := (mem_sdiff.mp hv).1; have hvnb1 := (mem_sdiff.mp hv).2
    have hd1 : dT v = 1 := by
      have heq : T.filter (fun b => v ∈ b) = T5.filter fun b => v ∈ b := by
        ext b; simp only [T5, mem_filter, mem_erase]
        exact ⟨fun ⟨hbT, hvb⟩ => ⟨⟨fun h => hvnb1 (h ▸ hvb), hbT⟩, hvb⟩, fun ⟨⟨_, hbT⟩, hvb⟩ => ⟨hbT, hvb⟩⟩
      change (T.filter fun b => v ∈ b).card = 1; rw [heq]; exact hV10_dT5 v hv10
    have hq0 : q4 v = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb hvb => by
      have hbT := (mem_filter.mp hb).1; have hb4' := (mem_filter.mp hb).2
      by_cases heq : b = b₁
      · exact hvnb1 (heq ▸ hvb)
      · have := hT5_card3 b (mem_erase.mpr ⟨heq, hbT⟩); omega)
    exact ⟨hd1, hq0⟩
  have hu1_dT1_q4 : dT u₁ = 1 ∧ q4 u₁ = 1 := by
    refine ⟨hdu1_1, ?_⟩
    have heq : (T.filter fun b => b.card = 4).filter (fun b => u₁ ∈ b) = {b₁} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hb1T, hb1_card4⟩, hu1_b1⟩, fun b hb => by
        have hm : b ∈ T.filter fun t => u₁ ∈ t := mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
        rw [hb1_eq, mem_singleton] at hm; exact hm⟩
    change ((T.filter fun b => b.card = 4).filter fun b => u₁ ∈ b).card = 1; rw [heq, card_singleton]
  let col5 : Fin 5 → Fin 6 := c0.succAbove
  have hcol5_inj : Function.Injective col5 := Fin.succAbove_right_injective
  have hcol5_ne : ∀ j : Fin 5, col5 j ≠ c0 := fun j => Fin.succAbove_ne c0 j
  have hcol5_surj : ∀ c : Fin 6, c ≠ c0 → ∃ j : Fin 5, col5 j = c := fun c hc => Fin.exists_succAbove_eq hc
  let av5 (t : ↑T5) : Finset (Fin 5) := univ.filter fun j => col5 j ∈ H.avail t.1
  have hav5_card : ∀ t : ↑T5, (av5 t).card = 3 := fun t => by
    have htT := mem_of_mem_erase t.2
    have hav := H.avail_card_eq hlin t.1 (hT_sub htT)
    have h3 := hT5_card3 t.1 t.2
    have hc0_hit : c0 ∈ H.hit t.1 := by
      have hu0t := (hT5_u0 t.1 t.2).1
      have hu0_s : u₀ ∈ (H.starTri c0).erase H.v0 := hP0_eq.symm ▸ mem_insert_self u₀ {u₁}
      exact mem_image.mpr ⟨u₀, hu0t, H.hcol_unique u₀ (mem_erase.mp hu0_s).1 c0 (mem_erase.mp hu0_s).2⟩
    have hc0_nav : c0 ∉ H.avail t.1 := fun h => (mem_sdiff.mp h).2 hc0_hit
    have hbij : (av5 t).card = (H.avail t.1).card :=
      card_bij (fun j _ => col5 j) (fun j hj => (mem_filter.mp hj).2)
        (fun _ _ _ _ h => hcol5_inj h)
        (fun c hc => by
          obtain ⟨j, rfl⟩ := hcol5_surj c (fun h => hc0_nav (h ▸ hc))
          exact ⟨j, mem_filter.mpr ⟨mem_univ j, hc⟩, rfl⟩)
    omega
  have hhit5_le2 : ∀ j : Fin 5, (T5.filter fun t => col5 j ∈ H.hit t).card ≤ 2 := fun j => by
    have hsub_star : ∀ t ∈ T5.filter (fun t => col5 j ∈ H.hit t), ∃ x ∈ t.erase u₀, x ∈ (H.starTri (col5 j)).erase H.v0 := fun t ht => by
      have ht5 := (mem_filter.mp ht).1
      obtain ⟨x, hxt, hxc⟩ := mem_image.mp (mem_filter.mp ht).2
      have hxne0 : x ≠ H.v0 := fun h => (mem_filter.mp (hT_sub (mem_of_mem_erase ht5))).2 (h ▸ hxt)
      have hx_s : x ∈ (H.starTri (col5 j)).erase H.v0 := mem_erase.mpr ⟨hxne0, hxc ▸ H.hcol_mem x hxne0⟩
      have hx_ne_u0 : x ≠ u₀ := fun h => by
        subst h
        have hu0_s : x ∈ (H.starTri c0).erase H.v0 := hP0_eq.symm ▸ mem_insert_self x {u₁}
        exact hcol5_ne j ((H.hcol_unique x hxne0 (col5 j) (mem_erase.mp hx_s).2).symm.trans
          (H.hcol_unique x (mem_erase.mp hu0_s).1 c0 (mem_erase.mp hu0_s).2))
      exact ⟨x, mem_erase.mpr ⟨hx_ne_u0, hxt⟩, hx_s⟩
    have hcard_star : ((H.starTri (col5 j)).erase H.v0).card = 2 := by
      rw [card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
    rw [← hcard_star]
    refine card_le_card_of_injOn (fun t => if h : t ∈ T5.filter fun t => col5 j ∈ H.hit t then (hsub_star t h).choose else H.v0)
      (fun t ht => by
        have ht' := mem_coe.mp ht; simp only [dif_pos ht']
        exact mem_coe.mpr (hsub_star t ht').choose_spec.2)
      (fun t₁ h₁ t₂ h₂ heq => by
        have h₁' := mem_coe.mp h₁; have h₂' := mem_coe.mp h₂
        simp only [dif_pos h₁', dif_pos h₂'] at heq
        by_contra hne
        exact disjoint_left.mp (hT5_dj (mem_filter.mp h₁').1 (mem_filter.mp h₂').1 hne)
          (hsub_star t₁ h₁').choose_spec.1 (heq ▸ (hsub_star t₂ h₂').choose_spec.1))
  have hhall : ∀ A : Finset ↑T5, A.card ≤ (A.biUnion av5).card := fun A => by
    by_cases hA0 : A.card = 0
    · omega
    by_cases hA3 : A.card ≤ 3
    · obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
      have hsub : av5 t0 ⊆ A.biUnion av5 := subset_biUnion_of_mem av5 ht0A
      have := card_le_card hsub; rw [hav5_card t0] at this; omega
    · have huniv : A.biUnion av5 = univ := eq_univ_iff_forall.mpr fun j => by
        by_contra hnot
        have hsub : A.image Subtype.val ⊆ T5.filter fun t => col5 j ∈ H.hit t := fun t ht => by
          obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
          refine mem_filter.mpr ⟨t'.2, ?_⟩
          by_contra hnhit
          have hav : col5 j ∈ H.avail t'.1 := mem_sdiff.mpr ⟨mem_univ _, hnhit⟩
          exact hnot (mem_biUnion.mpr ⟨t', ht'A, mem_filter.mpr ⟨mem_univ _, hav⟩⟩)
        have hle := (card_le_card hsub).trans (hhit5_le2 j)
        rw [card_image_of_injective _ Subtype.val_injective] at hle; omega
      rw [huniv, card_univ, Fintype.card_fin]
      exact (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe, hT5_card])
  obtain ⟨f5, hf5_inj, hf5_av⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective av5).mp hhall
  have hf5_bij : Function.Bijective f5 := (Fintype.bijective_iff_injective_and_card f5).mpr
    ⟨hf5_inj, by rw [Fintype.card_coe, hT5_card, Fintype.card_fin]⟩
  let blk5 : Fin 5 → ↑T5 := fun j => (hf5_bij.2 j).choose
  have hblk5_f : ∀ j : Fin 5, f5 (blk5 j) = j := fun j => (hf5_bij.2 j).choose_spec
  have hblk5_inj : Function.Injective blk5 := fun a b h => by rw [← hblk5_f a, ← hblk5_f b, h]
  have hblk5_av : ∀ j : Fin 5, col5 j ∈ H.avail (blk5 j).1 := fun j => by
    have := (mem_filter.mp (hf5_av (blk5 j))).2; rwa [hblk5_f j] at this
  let Sc5 (j : Fin 5) : Block13 := (H.starTri (col5 j)).erase H.v0 ∪ (blk5 j).1
  have hdj_Sc5 : ∀ j : Fin 5, Disjoint ((H.starTri (col5 j)).erase H.v0) (blk5 j).1 := fun j =>
    disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hblk5_av j)).2 (mem_image.mpr ⟨v, h2, H.hcol_unique v (mem_erase.mp h1).1 (col5 j) (mem_erase.mp h1).2⟩)
  have hSc5_card : ∀ j : Fin 5, (Sc5 j).card = 5 := fun j => by
    rw [card_union_of_disjoint (hdj_Sc5 j), card_erase_of_mem (H.hstar_v0 _), H.hstar_card, hT5_card3 _ (blk5 j).2]
  obtain ⟨s, hsV7⟩ := card_pos.mp (by omega : 0 < V7.card)
  obtain ⟨w₀, hw0⟩ := card_pos.mp (by rw [card_erase_of_mem hsV7, hV7_card]; omega : 0 < (V7.erase s).card)
  have hw0V7 : w₀ ∈ V7 := mem_of_mem_erase hw0; have hw0_nes : w₀ ≠ s := (mem_erase.mp hw0).1
  obtain ⟨v₂, hv2⟩ := card_pos.mp (by rw [card_erase_of_mem hw0, card_erase_of_mem hsV7, hV7_card]; omega : 0 < ((V7.erase s).erase w₀).card)
  have hv2V7 : v₂ ∈ V7 := mem_of_mem_erase (mem_of_mem_erase hv2)
  have hv2_new0 : v₂ ≠ w₀ := (mem_erase.mp hv2).1
  have hv2_nes : v₂ ≠ s := (mem_erase.mp (mem_of_mem_erase hv2)).1
  obtain ⟨v₃, hv3⟩ := card_pos.mp (by rw [card_erase_of_mem hv2, card_erase_of_mem hw0, card_erase_of_mem hsV7, hV7_card]; omega : 0 < (((V7.erase s).erase w₀).erase v₂).card)
  have hv3V7 : v₃ ∈ V7 := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv3))
  have hv3_nev2 : v₃ ≠ v₂ := (mem_erase.mp hv3).1
  have hv3_new0 : v₃ ≠ w₀ := (mem_erase.mp (mem_of_mem_erase hv3)).1
  have hv3_nes : v₃ ≠ s := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hv3))).1
  let B4 : Finset (Fin 13) := {w₀, s, v₂, v₃}
  have hB4_sub : B4 ⊆ V7 := fun x hx => by
    simp only [B4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hB4_card : B4.card = 4 := by
    dsimp only [B4]
    rw [card_insert_of_notMem (by simp [hw0_nes, hv2_new0.symm, hv3_new0.symm]),
      card_insert_of_notMem (by simp [hv2_nes.symm, hv3_nes.symm]), card_pair hv3_nev2.symm]
  have hu1_notV7 : u₁ ∉ V7 := fun h => (mem_sdiff.mp h).2 hu1_b1
  let Act : Finset (Fin 13) := insert u₁ V7
  let need7 (v : Fin 13) : ℕ :=
    if v ∈ V7 then (if v = s then 2 else 3) else if v = u₁ then 1 else 0
  let need5 (v : Fin 13) : ℕ :=
    if v ∈ V7 then need7 v - (if v ≠ w₀ then 1 else 0) - (if v ∈ B4 then 1 else 0)
    else if v = u₁ then 1 else 0
  let forbid5 (v : Fin 13) : Finset (Fin 5) := univ.filter fun j => v ∈ Sc5 j
  have hcol_V10_ne : ∀ v ∈ V10, H.colOf v ≠ c0 := fun v hv heq => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    have hm : v ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hvne, heq ▸ H.hcol_mem v hvne⟩
    rw [hP0_eq] at hm; exact (mem_sdiff.mp hv).2 hm
  have hforb5_V7 : ∀ v ∈ V7, (forbid5 v).card = 2 := fun v hv => by
    have hv10 := (mem_sdiff.mp hv).1; have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
    obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) (hcol_V10_ne v hv10)
    have hdj : Disjoint ({j₀} : Finset (Fin 5)) (univ.filter fun j => v ∈ (blk5 j).1) :=
      disjoint_singleton_left.mpr fun hm =>
        (mem_sdiff.mp (hblk5_av j₀)).2 (mem_image.mpr ⟨v, (mem_filter.mp hm).2, hj₀.symm⟩)
    have hun : forbid5 v = {j₀} ∪ univ.filter fun j => v ∈ (blk5 j).1 := by
      ext j; simp only [forbid5, Sc5, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_erase]
      constructor
      · rintro (⟨_, hms⟩ | hmb)
        · left; exact hcol5_inj ((H.hcol_unique v hvne (col5 j) hms).symm.trans hj₀.symm)
        · right; exact hmb
      · rintro (rfl | hmb)
        · left; exact ⟨hvne, hj₀.symm ▸ H.hcol_mem v hvne⟩
        · right; exact hmb
    have h1 : (univ.filter fun j : Fin 5 => v ∈ (blk5 j).1).card = 1 := by
      rw [← hV10_dT5 v hv10]
      refine card_bij (fun j _ => (blk5 j).1) (fun j hj => mem_filter.mpr ⟨(blk5 j).2, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => hblk5_inj (Subtype.ext h))
        (fun b hb => ⟨f5 ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by
          have : (blk5 (f5 ⟨b, (mem_filter.mp hb).1⟩)).1 = b := congrArg Subtype.val (hf5_inj (hblk5_f _))
          rw [this]; exact (mem_filter.mp hb).2⟩, congrArg Subtype.val (hf5_inj (hblk5_f _))⟩)
    rw [hun, card_union_of_disjoint hdj, card_singleton, h1]
  have hforb5_u1 : forbid5 u₁ = ∅ := filter_eq_empty_iff.mpr fun j _ hm => by
    rcases mem_union.mp hm with h1 | h2
    · have hu1s : u₁ ∈ (H.starTri c0).erase H.v0 := hP0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self u₁)
      exact hcol5_ne j ((H.hcol_unique u₁ (mem_erase.mp h1).1 (col5 j) (mem_erase.mp h1).2).symm.trans
        (H.hcol_unique u₁ (mem_erase.mp hu1s).1 c0 (mem_erase.mp hu1s).2))
    · exact (hT5_u0 (blk5 j).1 (blk5 j).2).2 h2
  have hfeas : ∀ v : Fin 13, need5 v + (forbid5 v).card ≤ 5 := fun v => by
    dsimp only [need5, need7]
    by_cases hv : v ∈ V7
    · rw [if_pos hv, if_pos hv, hforb5_V7 v hv]; split_ifs <;> omega
    · rw [if_neg hv]
      by_cases h1 : v = u₁
      · subst h1; rw [if_pos rfl, hforb5_u1, card_empty]; omega
      · rw [if_neg h1, zero_add]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, _⟩ :=
    exists_weighted_lex_schedule forbid5 need5 (fun _ : Fin 5 => 0) (fun _ _ => 0) hfeas
  have hSch_notSc : ∀ v : Fin 13, ∀ j ∈ Sch v, v ∉ Sc5 j := fun v j hj => by
    have h := disjoint_left.mp (hSch_disj v) hj
    simp only [forbid5, mem_filter, mem_univ, true_and] at h; exact h
  let a5 (j : Fin 5) : ℕ := (univ.filter fun v => j ∈ Sch v).card
  have hsum_need5 : ∑ v : Fin 13, need5 v = 11 := by
    have hsub : ∑ v : Fin 13, need5 v = ∑ v ∈ Act, need5 v := by
      symm; refine sum_subset (subset_univ Act) fun v _ hnot => ?_
      have h1 : v ≠ u₁ := fun h => hnot (h ▸ mem_insert_self _ _)
      have h7 : v ∉ V7 := fun h => hnot (mem_insert_of_mem h)
      dsimp only [need5]; rw [if_neg h7, if_neg h1]
    rw [hsub, sum_insert hu1_notV7]
    have hu1_val : need5 u₁ = 1 := by dsimp only [need5]; rw [if_neg hu1_notV7, if_pos rfl]
    rw [hu1_val]
    have hV7_sum : ∑ v ∈ V7, need5 v = 10 := by
      have hpt : ∀ v ∈ V7, need5 v + (if v = s then 1 else 0) + (if v ≠ w₀ then 1 else 0) + (if v ∈ B4 then 1 else 0) = 3 := fun v hv => by
        dsimp only [need5, need7]; rw [if_pos hv, if_pos hv]
        by_cases hvs : v = s
        · subst hvs; have hsB4 : v ∈ B4 := mem_insert_of_mem (mem_insert_self _ _)
          rw [if_pos rfl, if_pos hw0_nes.symm, if_pos hsB4]; split_ifs <;> omega
        · rw [if_neg hvs]; split_ifs <;> omega
      have hs := sum_congr rfl hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, hV7_card] at hs
      have h1 : ∑ v ∈ V7, (if v = s then 1 else 0) = 1 := by
        rw [← card_filter]
        have : V7.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hsV7, rfl⟩, fun _ h => (mem_filter.mp h).2⟩
        rw [this, card_singleton]
      have h2 : ∑ v ∈ V7, (if v ≠ w₀ then 1 else 0) = 6 := by
        rw [← card_filter]
        have : V7.filter (fun v => v ≠ w₀) = V7.erase w₀ := by ext x; simp only [mem_filter, mem_erase, and_comm]
        rw [this, card_erase_of_mem hw0V7, hV7_card]
      have h3 : ∑ v ∈ V7, (if v ∈ B4 then 1 else 0) = 4 := by
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hB4_sub, hB4_card]
      omega
    omega
  have hsum_a5 : ∑ j : Fin 5, a5 j = 11 := by
    calc ∑ j : Fin 5, a5 j = ∑ v : Fin 13, (Sch v).card := by
          simp_rw [a5, card_filter]; rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← card_filter]; simp
      _ = ∑ v : Fin 13, need5 v := sum_congr rfl fun v _ => hSch_card v
      _ = 11 := hsum_need5
  have ha5_ge2 : ∀ j : Fin 5, 2 ≤ a5 j := by
    intro c_lo; by_contra hlt
    have hlo1 : a5 c_lo ≤ 1 := by omega
    have hex3 : ∃ c_hi : Fin 5, 3 ≤ a5 c_hi := by
      by_contra hall; push Not at hall
      have hle9 : ∑ j : Fin 5, a5 j ≤ 9 := by
        have hsp := add_sum_erase univ a5 (mem_univ c_lo)
        have hrest : ∑ j ∈ univ.erase c_lo, a5 j ≤ ∑ _j ∈ univ.erase c_lo, 2 :=
          sum_le_sum fun j _ => by have := hall j; omega
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hrest; omega
      omega
    obtain ⟨c_hi, hhi3⟩ := hex3
    obtain ⟨R, hhiR, hlo_nR, _, hR_cl⟩ := hcut c_hi c_lo (by dsimp only [a5] at hhi3 hlo1; omega)
    let Pos : Finset (Fin 13) := Act.erase s
    have hPos_card : Pos.card = 7 := by
      rw [card_erase_of_mem (mem_insert_of_mem hsV7), card_insert_of_notMem hu1_notV7, hV7_card]
    have hPos_need : ∀ v ∈ Pos, 1 ≤ need5 v := fun v hv => by
      have hnes := (mem_erase.mp hv).1; have hvA := mem_of_mem_erase hv
      rcases mem_insert.mp hvA with rfl | hv7
      · dsimp only [need5]; rw [if_neg hu1_notV7, if_pos rfl]
      · dsimp only [need5, need7]; rw [if_pos hv7, if_pos hv7, if_neg hnes]; split_ifs <;> omega
    have hforb_le4 : (Pos.filter fun v => c_lo ∈ forbid5 v).card ≤ 4 := by
      have hsub : Pos.filter (fun v => c_lo ∈ forbid5 v) ⊆ (Sc5 c_lo).erase u₀ := fun v hv => by
        have hvP := (mem_filter.mp hv).1; have hSc := (mem_filter.mp (mem_filter.mp hv).2).2
        refine mem_erase.mpr ⟨fun h0 => ?_, hSc⟩
        subst h0
        rcases mem_insert.mp (mem_of_mem_erase hvP) with h1 | h7
        · exact hu01 h1
        · exact (mem_sdiff.mp (mem_sdiff.mp h7).1).2 (mem_insert_self _ _)
      have hu0_in : u₀ ∈ Sc5 c_lo := mem_union_right _ (hT5_u0 (blk5 c_lo).1 (blk5 c_lo).2).1
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hu0_in, hSc5_card c_lo])
    have hhi_lb := hR_cl
    have hq_ge1 : 1 ≤ (univ \ R).card := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hlo_nR⟩⟩
    have hR_le4 : R.card ≤ 4 := by
      have := card_sdiff_of_subset (subset_univ R); rw [card_univ, Fintype.card_fin] at this; omega
    obtain ⟨R2, hhiR2, hlo_nR2, hR2_lb, hR2_cl⟩ := hcut c_hi c_lo (by dsimp only [a5] at hhi3 hlo1; omega)
    have hR2_sum_ge : 2 * R2.card + 1 ≤ ∑ c ∈ R2, a5 c := by
      have hsp := add_sum_erase R2 a5 hhiR2
      have hrest : ∑ _c ∈ R2.erase c_hi, 2 ≤ ∑ c ∈ R2.erase c_hi, a5 c :=
        sum_le_sum fun c hc => by have := hR2_lb c (mem_of_mem_erase hc); dsimp only [a5] at this hhi3 ⊢; omega
      rw [sum_const, smul_eq_mul, card_erase_of_mem hhiR2] at hrest; omega
    set q := (univ \ R2).card with hq_def
    have hR2_q : R2.card + q = 5 := by
      have hle5 : R2.card ≤ 5 := (card_le_card (subset_univ R2)).trans (by rw [card_univ, Fintype.card_fin])
      have := card_sdiff_of_subset (subset_univ R2); rw [card_univ, Fintype.card_fin] at this; omega
    have hq_pos : 1 ≤ q := card_pos.mpr ⟨c_lo, mem_sdiff.mpr ⟨mem_univ _, hlo_nR2⟩⟩
    have hsum_R2_eq : ∑ c ∈ R2, a5 c = ∑ v ∈ Pos, (Sch v ∩ R2).card := by
      calc ∑ c ∈ R2, a5 c = ∑ v : Fin 13, (Sch v ∩ R2).card := by
            simp_rw [a5, card_filter]; rw [sum_comm]
            exact sum_congr rfl fun v _ => by rw [← card_filter]; congr 1; ext c; simp only [mem_filter, mem_inter, and_comm]
        _ = ∑ v ∈ Pos, (Sch v ∩ R2).card := by
            symm; refine sum_subset (subset_univ Pos) fun v _ hnot => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => ?_)
            have hcS := (mem_inter.mp hc).1
            have h0 : need5 v = 0 := by
              by_cases hvs : v = s
              · subst hvs; dsimp only [need5, need7]; rw [if_pos hsV7, if_pos hsV7, if_pos rfl, if_pos hw0_nes.symm,
                  if_pos (mem_insert_of_mem (mem_insert_self _ _))]
              · have hvA : v ∉ Act := fun hm => hnot (mem_erase.mpr ⟨hvs, hm⟩)
                have hv7 : v ∉ V7 := fun h => hvA (mem_insert_of_mem h)
                have hvu1 : v ≠ u₁ := fun h => hvA (h ▸ mem_insert_self _ _)
                dsimp only [need5]; rw [if_neg hv7, if_neg hvu1]
            have hcard := hSch_card v; rw [h0] at hcard; rw [card_eq_zero.mp hcard] at hcS; exact notMem_empty _ hcS
    have hhit_eq : ∀ v ∈ Pos, (Sch v ∩ R2).Nonempty →
        (Sch v ∩ R2).card + q = need5 v + ((univ \ R2) ∩ forbid5 v).card := fun v _ hne => by
      obtain ⟨c0', hc0'⟩ := hne
      have hc0'S := (mem_inter.mp hc0').1; have hc0'R := (mem_inter.mp hc0').2
      have hcov_q : univ \ R2 = ((univ \ R2) ∩ Sch v) ∪ ((univ \ R2) ∩ forbid5 v) := by
        ext c; simp only [mem_union, mem_inter]
        exact ⟨fun hc => by rcases hR2_cl c0' hc0'R v hc0'S c (mem_sdiff.mp hc).2 with hS | hF; exact Or.inl ⟨hc, hS⟩; exact Or.inr ⟨hc, hF⟩,
          fun h => h.elim And.left And.left⟩
      have hdj_q : Disjoint ((univ \ R2) ∩ Sch v) ((univ \ R2) ∩ forbid5 v) :=
        disjoint_left.mpr fun c h1 h2 => disjoint_left.mp (hSch_disj v) (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hq_sp : q = ((univ \ R2) ∩ Sch v).card + ((univ \ R2) ∩ forbid5 v).card := by
        conv_lhs => rw [hq_def, hcov_q]
        exact card_union_of_disjoint hdj_q
      have hS_sp : (Sch v ∩ R2).card + ((univ \ R2) ∩ Sch v).card = need5 v := by
        have hun : (Sch v ∩ R2) ∪ ((univ \ R2) ∩ Sch v) = Sch v := by
          ext c; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.right, fun hc => if hR : c ∈ R2 then Or.inl ⟨hc, hR⟩ else Or.inr ⟨hR, hc⟩⟩
        rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).2), hun, hSch_card v]
      omega
    have hneed_le2 : ∀ v ∈ Pos, need5 v ≤ 2 := fun v _ => by
      dsimp only [need5, need7]
      by_cases hB : v ∈ B4
      · split_ifs <;> omega
      · have hw : v ≠ w₀ := fun h => hB (h ▸ mem_insert_self _ _)
        split_ifs <;> omega
    have hforb_le2 : ∀ v ∈ Pos, (forbid5 v).card ≤ 2 := fun v hv => by
      rcases mem_insert.mp (mem_of_mem_erase hv) with rfl | hv7
      · rw [hforb5_u1, card_empty]; omega
      · have := hforb5_V7 v hv7; omega
    have hq_le4 : q ≤ 4 := by have := card_pos.mpr ⟨c_hi, hhiR2⟩; omega
    have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq_cases with hq1 | hq2 | hq3 | hq4
    ·
      have hRc_eq : univ \ R2 = {c_lo} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, hlo_nR2⟩, fun c hc => by
          by_contra hne
          have h2 : 2 ≤ (univ \ R2).card := by
            have hsub : ({c, c_lo} : Finset (Fin 5)) ⊆ univ \ R2 := insert_subset hc (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hlo_nR2⟩))
            have := card_le_card hsub; rwa [card_pair hne] at this
          omega⟩
      have hsub_cov : Pos ⊆ (Pos.filter fun v => c_lo ∈ Sch v) ∪ (Pos.filter fun v => c_lo ∈ forbid5 v) := fun v hv => by
        by_cases hhit : (Sch v ∩ R2).Nonempty
        · obtain ⟨c0', hc0'⟩ := hhit
          rcases hR2_cl c0' (mem_inter.mp hc0').2 v (mem_inter.mp hc0').1 c_lo hlo_nR2 with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨hv, hS⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hv, hF⟩)
        · rw [not_nonempty_iff_eq_empty] at hhit
          obtain ⟨c, hcS⟩ := card_pos.mp (by rw [hSch_card v]; have := hPos_need v hv; omega)
          have hc_nR2 : c ∉ R2 := fun hR => by
            have : c ∈ Sch v ∩ R2 := mem_inter.mpr ⟨hcS, hR⟩; rw [hhit] at this; exact notMem_empty _ this
          have hc_eq : c = c_lo := mem_singleton.mp (hRc_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hc_nR2⟩)
          exact mem_union_left _ (mem_filter.mpr ⟨hv, hc_eq ▸ hcS⟩)
      have hsch_le1 : (Pos.filter fun v => c_lo ∈ Sch v).card ≤ 1 :=
        (card_le_card (filter_subset_filter _ (subset_univ Pos))).trans hlo1
      have h7le5 := (card_le_card hsub_cov).trans (card_union_le _ _)
      omega
    ·
      obtain ⟨c₁, c₂, hc12, hRc_eq⟩ := card_eq_two.mp hq2
      have hboth_le2 : (V10.filter fun v => v ∈ Sc5 c₁ ∧ v ∈ Sc5 c₂).card ≤ 2 := by
        have hsub : V10.filter (fun v => v ∈ Sc5 c₁ ∧ v ∈ Sc5 c₂) ⊆
            (H.starTri (col5 c₁) ∩ (blk5 c₂).1) ∪ (H.starTri (col5 c₂) ∩ (blk5 c₁).1) := fun v hv => by
          obtain ⟨hv10, h1, h2⟩ := mem_filter.mp hv
          have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
          rcases mem_union.mp h1 with hs1 | hb1
          · rcases mem_union.mp h2 with hs2 | hb2
            · exfalso; exact hc12 (hcol5_inj ((H.hcol_unique v hvne (col5 c₁) (mem_erase.mp hs1).2).symm.trans
                (H.hcol_unique v hvne (col5 c₂) (mem_erase.mp hs2).2)))
            · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hs1).2, hb2⟩)
          · rcases mem_union.mp h2 with hs2 | hb2
            · exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hs2).2, hb1⟩)
            · exfalso
              have hv_ne_u0 : v ≠ u₀ := fun h => (mem_sdiff.mp hv10).2 (h ▸ mem_insert_self _ _)
              exact disjoint_left.mp (hT5_dj (blk5 c₁).2 (blk5 c₂).2 (fun h => hc12 (hblk5_inj (Subtype.ext h))))
                (mem_erase.mpr ⟨hv_ne_u0, hb1⟩) (mem_erase.mpr ⟨hv_ne_u0, hb2⟩)
        have h1 := hlin _ (mem_filter.mp (H.hstar_mem (col5 c₁))).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 c₂).2))).1).1
          (fun h => (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 c₂).2))).2 (h ▸ H.hstar_v0 _))
        have h2 := hlin _ (mem_filter.mp (H.hstar_mem (col5 c₂))).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 c₁).2))).1).1
          (fun h => (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 c₁).2))).2 (h ▸ H.hstar_v0 _))
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have hpt : ∀ v ∈ Pos, (Sch v ∩ R2).card ≤
          (if v ∈ V10 ∧ v ∈ Sc5 c₁ ∧ v ∈ Sc5 c₂ then 1 else 0) + (if need5 v = 2 then 1 else 0) := fun v hv => by
        by_cases hne : (Sch v ∩ R2).Nonempty
        · have heq := hhit_eq v hv hne
          have hn2 := hneed_le2 v hv
          have hf_le : ((univ \ R2) ∩ forbid5 v).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
          by_cases hboth : v ∈ V10 ∧ v ∈ Sc5 c₁ ∧ v ∈ Sc5 c₂
          · rw [if_pos hboth]; split_ifs <;> omega
          · rw [if_neg hboth]
            have hf_le1 : ((univ \ R2) ∩ forbid5 v).card ≤ 1 := by
              by_contra hgt
              have h2f : ((univ \ R2) ∩ forbid5 v).card = 2 := by omega
              have heq_f : (univ \ R2) ∩ forbid5 v = {c₁, c₂} := eq_of_subset_of_card_le (hRc_eq ▸ inter_subset_left) (by rw [card_pair hc12, h2f])
              have h1f : c₁ ∈ forbid5 v := (mem_inter.mp (heq_f.symm ▸ mem_insert_self c₁ {c₂})).2
              have h2f' : c₂ ∈ forbid5 v := (mem_inter.mp (heq_f.symm ▸ mem_insert_of_mem (mem_singleton_self c₂))).2
              have hv10 : v ∈ V10 := by
                rcases mem_insert.mp (mem_of_mem_erase hv) with rfl | hv7
                · rw [hforb5_u1] at h1f; exact absurd h1f (notMem_empty _)
                · exact (mem_sdiff.mp hv7).1
              exact hboth ⟨hv10, (mem_filter.mp h1f).2, (mem_filter.mp h2f').2⟩
            split_ifs <;> omega
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      have hsum_le := sum_le_sum hpt
      rw [sum_add_distrib] at hsum_le
      have hsum1 : ∑ v ∈ Pos, (if v ∈ V10 ∧ v ∈ Sc5 c₁ ∧ v ∈ Sc5 c₂ then 1 else 0) ≤ 2 := by
        rw [← card_filter]
        exact (card_le_card fun v hv => by
          have ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2; exact mem_filter.mpr ⟨h1, h2, h3⟩).trans hboth_le2
      have hsum2 : ∑ v ∈ Pos, (if need5 v = 2 then 1 else 0) = 4 := by
        rw [← card_filter]
        have heq : Pos.filter (fun v => need5 v = 2) = ((V7.erase s).erase v₂).erase v₃ := by
          ext v; simp only [Pos, Act, mem_filter, mem_erase, mem_insert]
          constructor
          · rintro ⟨⟨hnes, rfl | hv7⟩, hn2⟩
            · dsimp only [need5] at hn2; rw [if_neg hu1_notV7, if_pos rfl] at hn2; omega
            · refine ⟨fun h3 => ?_, fun h2 => ?_, hnes, hv7⟩
              · subst h3; dsimp only [need5, need7] at hn2
                rw [if_pos hv7, if_pos hv7, if_neg hnes, if_pos hv3_new0, if_pos (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))] at hn2; omega
              · subst h2; dsimp only [need5, need7] at hn2
                rw [if_pos hv7, if_pos hv7, if_neg hnes, if_pos hv2_new0, if_pos (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))] at hn2; omega
          · rintro ⟨hn3, hn2, hnes, hv7⟩
            refine ⟨⟨hnes, Or.inr hv7⟩, ?_⟩
            dsimp only [need5, need7]; rw [if_pos hv7, if_pos hv7, if_neg hnes]
            by_cases hw : v = w₀
            · subst hw; rw [if_neg (not_not.mpr rfl), if_pos (mem_insert_self _ _)]
            · rw [if_pos hw, if_neg (by simp [B4, hw, hnes, hn2, hn3])]
        rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hv3_nev2, mem_erase.mpr ⟨hv3_nes, hv3V7⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hv2_nes, hv2V7⟩), card_erase_of_mem hsV7, hV7_card]
      omega
    ·
      have hpt : ∀ v ∈ Pos, (Sch v ∩ R2).card ≤ if need5 v = 2 then 1 else 0 := fun v hv => by
        by_cases hne : (Sch v ∩ R2).Nonempty
        · have heq := hhit_eq v hv hne
          have hn2 := hneed_le2 v hv
          have hf2 : ((univ \ R2) ∩ forbid5 v).card ≤ 2 := (card_le_card inter_subset_right).trans (hforb_le2 v hv)
          split_ifs <;> omega
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
      have hsum_le := sum_le_sum hpt
      have hsum2 : ∑ v ∈ Pos, (if need5 v = 2 then 1 else 0) ≤ 4 := by
        rw [← card_filter]
        have hsub : Pos.filter (fun v => need5 v = 2) ⊆ ((V7.erase s).erase v₂).erase v₃ := fun v hv => by
          obtain ⟨hvP, hn2⟩ := mem_filter.mp hv
          obtain ⟨hnes, hvA⟩ := mem_erase.mp hvP
          rcases mem_insert.mp hvA with rfl | hv7
          · dsimp only [need5] at hn2; rw [if_neg hu1_notV7, if_pos rfl] at hn2; omega
          · refine mem_erase.mpr ⟨fun h3 => ?_, mem_erase.mpr ⟨fun h2 => ?_, mem_erase.mpr ⟨hnes, hv7⟩⟩⟩
            · subst h3; dsimp only [need5, need7] at hn2
              rw [if_pos hv7, if_pos hv7, if_neg hnes, if_pos hv3_new0, if_pos (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))] at hn2; omega
            · subst h2; dsimp only [need5, need7] at hn2
              rw [if_pos hv7, if_pos hv7, if_neg hnes, if_pos hv2_new0, if_pos (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))] at hn2; omega
        exact (card_le_card hsub).trans (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hv3_nev2, mem_erase.mpr ⟨hv3_nes, hv3V7⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hv2_nes, hv2V7⟩), card_erase_of_mem hsV7, hV7_card])
      omega
    ·
      have hpt : ∀ v ∈ Pos, (Sch v ∩ R2).card = 0 := fun v hv => by
        by_cases hne : (Sch v ∩ R2).Nonempty
        · have heq := hhit_eq v hv hne
          have hn2 := hneed_le2 v hv
          have hf2 : ((univ \ R2) ∩ forbid5 v).card ≤ 2 := (card_le_card inter_subset_right).trans (hforb_le2 v hv)
          omega
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      have h0 : ∑ v ∈ Pos, (Sch v ∩ R2).card = 0 := sum_eq_zero hpt
      omega
  have hex_top : ∃ j_top : Fin 5, a5 j_top = 3 ∧ ∀ j : Fin 5, j ≠ j_top → a5 j = 2 := by
    have hex3 : ∃ j_top : Fin 5, 3 ≤ a5 j_top := by
      by_contra hall; push Not at hall
      have hle10 : ∑ j : Fin 5, a5 j ≤ 10 := by
        calc ∑ j : Fin 5, a5 j ≤ ∑ _j : Fin 5, 2 := sum_le_sum fun j _ => by have := hall j; omega
          _ = 10 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
      omega
    obtain ⟨j_top, hj_top⟩ := hex3
    have hsp := add_sum_erase univ a5 (mem_univ j_top)
    have hrest_ge8 : 8 ≤ ∑ j ∈ univ.erase j_top, a5 j := by
      calc 8 = ∑ _j ∈ univ.erase j_top, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        _ ≤ ∑ j ∈ univ.erase j_top, a5 j := sum_le_sum fun j _ => ha5_ge2 j
    refine ⟨j_top, by omega, fun j hne => ?_⟩
    have hsp2 := add_sum_erase (univ.erase j_top) a5 (mem_erase.mpr ⟨hne, mem_univ j⟩)
    have hrest2 : 6 ≤ ∑ k ∈ (univ.erase j_top).erase j, a5 k := by
      calc 6 = ∑ _k ∈ (univ.erase j_top).erase j, 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ j⟩),
              card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        _ ≤ ∑ k ∈ (univ.erase j_top).erase j, a5 k := sum_le_sum fun k _ => ha5_ge2 k
    have := ha5_ge2 j; omega
  obtain ⟨j_top, hj_top3, hj_other2⟩ := hex_top
  let ord5 : Fin 5 ≃ Fin 5 := Equiv.swap 0 j_top
  have hord5_0 : ord5 0 = j_top := Equiv.swap_apply_left 0 j_top
  let col6 : Fin 6 → Fin 7 := c0.castSucc.succAbove
  have hcol6_inj : Function.Injective col6 := Fin.succAbove_right_injective
  have hcol6_ne : ∀ i : Fin 6, col6 i ≠ c0.castSucc := fun i => Fin.succAbove_ne _ i
  have hcol6_cast : ∀ j : Fin 5, col6 j.castSucc = (col5 j).castSucc := fun j => by
    dsimp only [col6, col5]
    by_cases h : j.castSucc < c0
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h))]; rfl
  have hcol6_last : col6 5 = 6 := by
    dsimp only [col6]
    have hle : c0.castSucc ≤ (5 : Fin 6).castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; exact Nat.le_of_lt_succ c0.isLt
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
  let Sfull7 (c : Fin 7) : Block13 :=
    if hc0 : c = c0.castSucc then H.starTri c0
    else if h6 : c = 6 then b₁
    else
      let j := (hcol5_surj ⟨c.val, by have := c.isLt; have : c.val ≠ 6 := fun he => h6 (Fin.ext he); omega⟩
        (fun h => by
          have : c = c0.castSucc := Fin.ext (by simpa using congrArg Fin.val h)
          exact hc0 this)).choose
      insert H.v0 (Sc5 j)
  have hSfull7_c0 : Sfull7 c0.castSucc = H.starTri c0 := by dsimp only [Sfull7]; rw [dif_pos rfl]
  have hSfull7_6 : Sfull7 6 = b₁ := by
    have hne : (6 : Fin 7) ≠ c0.castSucc := fun h => Fin.castSucc_ne_last c0 h.symm
    dsimp only [Sfull7]; rw [dif_neg hne, dif_pos rfl]
  have hSfull7_j : ∀ j : Fin 5, Sfull7 (col5 j).castSucc = insert H.v0 (Sc5 j) := fun j => by
    dsimp only [Sfull7]
    have hne1 : (col5 j).castSucc ≠ c0.castSucc := fun h => hcol5_ne j (Fin.castSucc_injective 6 h)
    have hne2 : (col5 j).castSucc ≠ 6 := Fin.castSucc_ne_last _
    rw [dif_neg hne1, dif_neg hne2]
    generalize_proofs hlt hne'
    congr 2
    exact hcol5_inj (hne'.choose_spec.trans (Fin.ext rfl))
  let ord7 (t : Fin 7) : Fin 7 :=
    if h5 : t.val < 5 then (col5 (ord5 ⟨t.val, h5⟩)).castSucc
    else if t.val = 5 then 6
    else c0.castSucc
  have hord7_inj : Function.Injective ord7 := fun a b h => by
    dsimp only [ord7] at h
    split_ifs at h with ha5 hb5 hb5' ha5' hb5''
    · exact Fin.ext (by simpa using congrArg Fin.val (ord5.injective (hcol5_inj (Fin.castSucc_injective 6 h))))
    · exact absurd h (Fin.castSucc_ne_last _)
    · exact absurd (Fin.castSucc_injective 6 h) (hcol5_ne _)
    · exact absurd h.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by omega)
    · exact absurd h.symm (Fin.castSucc_ne_last _)
    · exact absurd (Fin.castSucc_injective 6 h.symm) (hcol5_ne _)
    · exact absurd h (Fin.castSucc_ne_last _)
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let A7 (t : Fin 7) : Block13 :=
    if h5 : t.val < 5 then Act.filter fun v => ord5 ⟨t.val, h5⟩ ∈ Sch v
    else if t.val = 5 then B4
    else V7.erase w₀
  have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
    by_cases hv7 : v ∈ V7
    · let S_pre : Finset (Fin 7) := (Sch v).image fun j => ⟨(ord5.symm j).val, by omega⟩
      let S_5 : Finset (Fin 7) := if v ∈ B4 then {5} else ∅
      let S_6 : Finset (Fin 7) := if v ≠ w₀ then {6} else ∅
      have hdj1 : Disjoint S_pre S_5 := disjoint_right.mpr fun t ht5 ht0 => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp ht0
        dsimp only [S_5] at ht5; split_ifs at ht5 with hB
        · have := congrArg Fin.val (mem_singleton.mp ht5); dsimp only at this; omega
        · exact notMem_empty _ ht5
      have hdj2 : Disjoint (S_pre ∪ S_5) S_6 := disjoint_right.mpr fun t ht6 ht01 => by
        dsimp only [S_6] at ht6; split_ifs at ht6 with hw
        · have ht_eq := mem_singleton.mp ht6; subst ht_eq
          rcases mem_union.mp ht01 with h0 | h5
          · obtain ⟨j, _, hj⟩ := mem_image.mp h0; have := congrArg Fin.val hj; dsimp only at this; omega
          · dsimp only [S_5] at h5; split_ifs at h5 with hB
            · have := congrArg Fin.val (mem_singleton.mp h5); omega
            · exact notMem_empty _ h5
        · exact notMem_empty _ ht6
      have hsub : (S_pre ∪ S_5) ∪ S_6 ⊆ univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_union.mp ht with h01 | h6
        · rcases mem_union.mp h01 with h0 | h5
          · obtain ⟨j, hjS, rfl⟩ := mem_image.mp h0
            dsimp only [A7]; rw [dif_pos (ord5.symm j).isLt]
            have heq : (⟨(ord5.symm j).val, (ord5.symm j).isLt⟩ : Fin 5) = ord5.symm j := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨mem_insert_of_mem hv7, hjS⟩
          · dsimp only [S_5] at h5; split_ifs at h5 with hB
            · rw [mem_singleton.mp h5]; dsimp only [A7]; rw [dif_neg (by decide), if_pos (by decide)]; exact hB
            · exact absurd h5 (notMem_empty _)
        · dsimp only [S_6] at h6; split_ifs at h6 with hw
          · rw [mem_singleton.mp h6]; dsimp only [A7]; rw [dif_neg (by decide), if_neg (by decide)]; exact mem_erase.mpr ⟨hw, hv7⟩
          · exact absurd h6 (notMem_empty _)
      have hc_pre : S_pre.card = need5 v := by
        rw [card_image_of_injective _ (fun a b h => ord5.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))), hSch_card v]
      have h5c : S_5.card = if v ∈ B4 then 1 else 0 := by dsimp only [S_5]; split_ifs <;> simp
      have h6c : S_6.card = if v ≠ w₀ then 1 else 0 := by dsimp only [S_6]; split_ifs <;> simp
      have htot := card_le_card hsub
      rw [card_union_of_disjoint hdj2, card_union_of_disjoint hdj1, hc_pre, h5c, h6c] at htot
      dsimp only [need5, need7] at htot ⊢; rw [if_pos hv7] at htot ⊢
      split_ifs at htot ⊢ <;> omega
    · by_cases h1 : v = u₁
      · rw [h1]
        have hsub : (Sch u₁).image (fun j => (⟨(ord5.symm j).val, by omega⟩ : Fin 7)) ⊆ univ.filter fun t : Fin 7 => u₁ ∈ A7 t := fun t ht => by
          obtain ⟨j, hjS, rfl⟩ := mem_image.mp ht
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp only [A7]; rw [dif_pos (ord5.symm j).isLt]
          have heq : (⟨(ord5.symm j).val, (ord5.symm j).isLt⟩ : Fin 5) = ord5.symm j := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨mem_insert_self _ _, hjS⟩
        have hc := card_le_card hsub
        rw [card_image_of_injective _ (fun a b h => ord5.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))), hSch_card u₁] at hc
        dsimp only [need7, need5] at hc ⊢; rw [if_neg hu1_notV7, if_pos rfl] at hc ⊢; exact hc
      · dsimp only [need7]; rw [if_neg hv7, if_neg h1]; exact Nat.zero_le _
  have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧
      A7 t = univ.image g ∧
      ∀ j : Fin r, j.val + 1 +
          min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
              (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.val < t'.val ∧ g j ∈ A7 t').card) ≤
        ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
    intro t
    by_cases ht0 : t.val = 0
    ·
      have ht5 : t.val < 5 := by omega
      have hA_eq : A7 t = Act.filter fun v => j_top ∈ Sch v := by
        dsimp only [A7]; rw [dif_pos ht5]
        have : (⟨t.val, ht5⟩ : Fin 5) = 0 := Fin.ext ht0; rw [this, hord5_0]
      have hord_eq : ord7 t = (col5 j_top).castSucc := by
        dsimp only [ord7]; rw [dif_pos ht5]
        have : (⟨t.val, ht5⟩ : Fin 5) = 0 := Fin.ext ht0; rw [this, hord5_0]
      have hA_card : (A7 t).card = 3 := by
        rw [hA_eq, ← hj_top3]; dsimp only [a5]
        congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hS => ⟨by
          by_contra hnot
          have h0 : need5 v = 0 := by
            have h7 : v ∉ V7 := fun h => hnot (mem_insert_of_mem h)
            have h1 : v ≠ u₁ := fun h => hnot (h ▸ mem_insert_self _ _)
            dsimp only [need5]; rw [if_neg h7, if_neg h1]
          have hc := hSch_card v; rw [h0] at hc; rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS, hS⟩⟩
      let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
      have hav_lb : ∀ v ∈ A7 t, (if v = u₁ then 2 else 3) ≤ av v := fun v hv => by
        have hvA := (mem_filter.mp (hA_eq ▸ hv)).1; have hjS := (mem_filter.mp (hA_eq ▸ hv)).2
        have hvne : v ≠ H.v0 := by
          rcases mem_insert.mp hvA with hvu1 | hv7
          · rw [hvu1]; exact (mem_erase.mp (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))).1
          · exact (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hv7).1).1).1
        have hvnotS : v ∉ insert H.v0 (Sc5 j_top) := fun hm => by
          rcases mem_insert.mp hm with rfl | h2; exact hvne rfl; exact hSch_notSc v j_top hjS h2
        have hv0_not : H.v0 ∉ Sc5 j_top := fun hm => by
          rcases mem_union.mp hm with h1 | h2
          · exact (mem_erase.mp h1).1 rfl
          · exact (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 j_top).2))).2 h2
        have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc5 j_top)) v hvne hvnotS
        rw [erase_insert hv0_not, hSc5_card j_top] at hlb
        have hav_eq : av v = ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (insert H.v0 (Sc5 j_top))).card := by
          dsimp only [av]; rw [hord_eq, hSfull7_j j_top]
        rcases mem_insert.mp hvA with hvu1 | hv7
        · rw [hvu1] at hlb hav_eq ⊢; rw [if_pos rfl]
          have hd2 := hd2_formula u₁ (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))
          rw [hu1_dT1_q4.1, hu1_dT1_q4.2] at hd2; omega
        · have hne1 : v ≠ u₁ := fun h => hu1_notV7 (h ▸ hv7)
          rw [if_neg hne1]
          have hd2 := hd2_formula v (mem_sdiff.mp (mem_sdiff.mp hv7).1).1
          rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2; omega
      have hsc_stair : ∀ b : ℕ, ((A7 t).filter fun v => av v ≤ b).card ≤ b := fun b => by
        by_cases hb2 : b < 2
        · have : (A7 t).filter (fun v => av v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by
            have := hav_lb v hv; split_ifs at this <;> omega
          rw [this, card_empty]; exact Nat.zero_le _
        · by_cases hb2e : b = 2
          · have hsub : (A7 t).filter (fun v => av v ≤ b) ⊆ {u₁} := fun v hv => by
              have hle := (mem_filter.mp hv).2; have hlb := hav_lb v (mem_filter.mp hv).1
              by_cases h1 : v = u₁; exact mem_singleton.mpr h1; rw [if_neg h1] at hlb; omega
            exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
      obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (A7 t) av hsc_stair
      refine ⟨r, g, hginj, hA_im, fun j => ?_⟩
      have h0 : (univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t' _ h => by omega)
      rw [h0, Nat.zero_min, add_zero]; exact hsc_ge j
    · by_cases ht5 : t.val < 5
      ·
        set j5 : Fin 5 := ord5 ⟨t.val, ht5⟩
        have hj5_ne : j5 ≠ j_top := fun h => ht0 (by
          have : (⟨t.val, ht5⟩ : Fin 5) = 0 := ord5.injective (h.trans hord5_0.symm)
          exact congrArg Fin.val this)
        have hA_eq : A7 t = Act.filter fun v => j5 ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht5]
        have hord_eq : ord7 t = (col5 j5).castSucc := by dsimp only [ord7]; rw [dif_pos ht5]
        have hA_card : (A7 t).card = 2 := by
          rw [hA_eq, ← hj_other2 j5 hj5_ne]; dsimp only [a5]
          congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
          exact ⟨And.right, fun hS => ⟨by
            by_contra hnot
            have h0 : need5 v = 0 := by
              have h7 : v ∉ V7 := fun h => hnot (mem_insert_of_mem h)
              have h1 : v ≠ u₁ := fun h => hnot (h ▸ mem_insert_self _ _)
              dsimp only [need5]; rw [if_neg h7, if_neg h1]
            have hc := hSch_card v; rw [h0] at hc; rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS, hS⟩⟩
        let fut (v : Fin 13) : ℕ := (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card
        let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
        let sc (v : Fin 13) : ℕ := av v - (need7 v - 1 - fut v)
        have hsc2 : ∀ v ∈ A7 t, 2 ≤ sc v := fun v hv => by
          have hvA := (mem_filter.mp (hA_eq ▸ hv)).1; have hjS := (mem_filter.mp (hA_eq ▸ hv)).2
          have hvne : v ≠ H.v0 := by
            rcases mem_insert.mp hvA with hvu1 | hv7
            · rw [hvu1]; exact (mem_erase.mp (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))).1
            · exact (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp hv7).1).1).1
          have hvnotS : v ∉ insert H.v0 (Sc5 j5) := fun hm => by
            rcases mem_insert.mp hm with rfl | h2; exact hvne rfl; exact hSch_notSc v j5 hjS h2
          have hv0_not : H.v0 ∉ Sc5 j5 := fun hm => by
            rcases mem_union.mp hm with h1 | h2
            · exact (mem_erase.mp h1).1 rfl
            · exact (mem_filter.mp (hT_sub (mem_of_mem_erase (blk5 j5).2))).2 h2
          have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc5 j5)) v hvne hvnotS
          rw [erase_insert hv0_not, hSc5_card j5] at hlb
          have hav_eq : av v = ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (insert H.v0 (Sc5 j5))).card := by
            dsimp only [av]; rw [hord_eq, hSfull7_j j5]
          rcases mem_insert.mp hvA with hvu1 | hv7
          · rw [hvu1] at hlb hav_eq ⊢
            have hd2 := hd2_formula u₁ (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))
            rw [hu1_dT1_q4.1, hu1_dT1_q4.2] at hd2
            dsimp only [sc, need7]; rw [if_neg hu1_notV7, if_pos rfl]; omega
          · have hd2 := hd2_formula v (mem_sdiff.mp (mem_sdiff.mp hv7).1).1
            rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2
            have hfut1 : 1 ≤ fut v := by
              by_cases hw : v = w₀
              · subst hw
                exact card_pos.mpr ⟨(5 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega, by
                  dsimp only [A7]; rw [dif_neg (by decide), if_pos (by decide)]; exact mem_insert_self _ _⟩⟩
              · exact card_pos.mpr ⟨(6 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega, by
                  dsimp only [A7]; rw [dif_neg (by decide), if_neg (by decide)]; exact mem_erase.mpr ⟨hw, hv7⟩⟩⟩
            dsimp only [sc, need7]; rw [if_pos hv7]; split_ifs <;> omega
        have hsc_stair : ∀ b : ℕ, ((A7 t).filter fun v => sc v ≤ b).card ≤ b := fun b => by
          by_cases hb2 : b < 2
          · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc2 v hv; omega
            rw [this, card_empty]; exact Nat.zero_le _
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
        obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (A7 t) sc hsc_stair
        refine ⟨r, g, hginj, hA_im, fun j => ?_⟩
        have h1 := hsc_ge j
        calc j.val + 1 + min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
                (need7 (g j) - 1 - fut (g j))
            ≤ j.val + 1 + (need7 (g j) - 1 - fut (g j)) := Nat.add_le_add_left (min_le_right _ _) _
          _ ≤ av (g j) := by dsimp only [sc] at h1; omega
      · by_cases ht5e : t.val = 5
        ·
          have hA_eq : A7 t = B4 := by dsimp only [A7]; rw [dif_neg ht5, if_pos ht5e]
          have hord_eq : ord7 t = 6 := by dsimp only [ord7]; rw [dif_neg ht5, if_pos ht5e]
          let fut (v : Fin 13) : ℕ := (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1 - fut v)
          have hsc_lb : ∀ v ∈ B4, (if v = w₀ then 2 else if v = s then 4 else 3) ≤ sc v := fun v hv => by
            have hv7 := hB4_sub hv
            have hd2 := hd2_formula v (mem_sdiff.mp (mem_sdiff.mp hv7).1).1
            rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2
            have hlb := avail_lb_no_v0 hlin b₁ v (mem_sdiff.mp hv7).2
            have hav_eq : av v = ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e b₁).card := by
              dsimp only [av]; rw [hord_eq, hSfull7_6]
            rw [hb1_card4] at hlb
            by_cases hw : v = w₀
            · subst hw; dsimp only [sc, need7]; rw [if_pos rfl, if_pos hv7, if_neg hw0_nes]; omega
            · have hfut1 : 1 ≤ fut v := card_pos.mpr ⟨(6 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega, by
                dsimp only [A7]; rw [dif_neg (by decide), if_neg (by decide)]; exact mem_erase.mpr ⟨hw, hv7⟩⟩⟩
              dsimp only [sc, need7]; rw [if_neg hw, if_pos hv7]; split_ifs <;> omega
          have hsc_stair : ∀ b : ℕ, (B4.filter fun v => sc v ≤ b).card ≤ b := fun b => by
            by_cases hb2 : b < 2
            · have : B4.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by
                have := hsc_lb v hv; split_ifs at this <;> omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb2e : b = 2
              · have hsub : B4.filter (fun v => sc v ≤ b) ⊆ {w₀} := fun v hv => by
                  have hle := (mem_filter.mp hv).2; have hlb := hsc_lb v (mem_filter.mp hv).1
                  by_cases hw : v = w₀; exact mem_singleton.mpr hw; rw [if_neg hw] at hlb; split_ifs at hlb <;> omega
                exact (card_le_card hsub).trans (by rw [card_singleton]; omega)
              · by_cases hb3e : b = 3
                · have hsub : B4.filter (fun v => sc v ≤ b) ⊆ B4.erase s := fun v hv =>
                    mem_erase.mpr ⟨fun h => by
                      subst h; have hle := (mem_filter.mp hv).2; have hlb := hsc_lb v (mem_filter.mp hv).1
                      rw [if_neg hw0_nes.symm, if_pos rfl] at hlb; omega, (mem_filter.mp hv).1⟩
                  exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hB4_card]; omega)
                · exact (card_le_card (filter_subset _ _)).trans (by rw [hB4_card]; omega)
          obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum B4 sc hsc_stair
          refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
          have h1 := hsc_ge j
          calc j.val + 1 + min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
                  (need7 (g j) - 1 - fut (g j))
              ≤ j.val + 1 + (need7 (g j) - 1 - fut (g j)) := Nat.add_le_add_left (min_le_right _ _) _
            _ ≤ av (g j) := by dsimp only [sc] at h1; omega
        ·
          have hA_eq : A7 t = V7.erase w₀ := by dsimp only [A7]; rw [dif_neg ht5, if_neg ht5e]
          have hord_eq : ord7 t = c0.castSucc := by dsimp only [ord7]; rw [dif_neg ht5, if_neg ht5e]
          have hfut0 : ∀ v : Fin 13, (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card = 0 := fun v =>
            card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t'' _ h => by have := t''.isLt; omega)
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
          have hsc5 : ∀ v ∈ V7.erase w₀, 5 + (if v = s then 1 else 0) ≤ sc v := fun v hv => by
            have hv7 := mem_of_mem_erase hv; have hv10 := (mem_sdiff.mp hv7).1
            have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
            have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
            rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2
            obtain ⟨Bv, hBv_mem⟩ := card_pos.mp (by rw [hV10_dT5 v hv10]; omega : 0 < (T5.filter fun b => v ∈ b).card)
            have hBv5 := (mem_filter.mp hBv_mem).1; have hvBv := (mem_filter.mp hBv_mem).2
            have hu0_S0 : u₀ ∈ (H.starTri c0).erase H.v0 := hP0_eq.symm ▸ mem_insert_self u₀ {u₁}
            have hlb := H.avail_lb_v0_hit hlin (H.starTri c0) v hvne
              (fun hm => hcol_V10_ne v hv10 (H.hcol_unique v hvne c0 hm))
              Bv (mem_filter.mp (hT_sub (mem_of_mem_erase hBv5))).1 hvBv u₀ (hT5_u0 Bv hBv5).1 hu0_S0
            rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0] at hlb
            have hav_eq : av v = ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
              dsimp only [av]; rw [hord_eq, hSfull7_c0]
            dsimp only [sc, need7]; rw [if_pos hv7]; split_ifs <;> omega
          have hsc_stair : ∀ b : ℕ, ((V7.erase w₀).filter fun v => sc v ≤ b).card ≤ b := fun b => by
            have hcard6 : (V7.erase w₀).card = 6 := by rw [card_erase_of_mem hw0V7, hV7_card]
            by_cases hb5 : b < 5
            · have : (V7.erase w₀).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc5 v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb5e : b = 5
              · have hsub : (V7.erase w₀).filter (fun v => sc v ≤ b) ⊆ (V7.erase w₀).erase s := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := hsc5 v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                    (mem_filter.mp hv).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hw0_nes.symm, hsV7⟩), hcard6]; omega)
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
          obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (V7.erase w₀) sc hsc_stair
          refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
          have h1 := hsc_ge j; rw [hfut0 (g j), Nat.sub_zero]
          calc j.val + 1 + min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card) (need7 (g j) - 1)
              ≤ j.val + 1 + (need7 (g j) - 1) := Nat.add_le_add_left (min_le_right _ _) _
            _ ≤ av (g j) := by dsimp only [sc] at h1; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
  let c3 : ↑L3 → Fin 7 := fun b =>
    if h0 : H.v0 ∈ b.1 then (H.hstar_all b.1 b.2 h0).choose.castSucc
    else if h1 : b.1 = b₁ then 6
    else (col5 (f5 ⟨b.1, mem_erase.mpr ⟨h1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h0⟩⟩⟩)).castSucc
  have hc3_sub : ∀ b : ↑L3, b.1 ⊆ Sfull7 (c3 b) := fun b => by
    dsimp only [c3]
    by_cases h0 : H.v0 ∈ b.1
    · rw [dif_pos h0]
      set c := (H.hstar_all b.1 b.2 h0).choose
      have hbc : b.1 = H.starTri c := (H.hstar_all b.1 b.2 h0).choose_spec.symm
      by_cases hc0 : c = c0
      · rw [hc0, hSfull7_c0, hbc, hc0]
      · obtain ⟨j, hj⟩ := hcol5_surj c hc0
        rw [← hj, hSfull7_j j, hbc, ← hj]
        intro x hx; by_cases hx0 : x = H.v0
        · exact hx0 ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hx0, hx⟩))
    · rw [dif_neg h0]
      by_cases h1 : b.1 = b₁
      · rw [dif_pos h1, hSfull7_6, h1]
      · rw [dif_neg h1, hSfull7_j]
        set bt : ↑T5 := ⟨b.1, mem_erase.mpr ⟨h1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h0⟩⟩⟩
        have hbeq : (blk5 (f5 bt)).1 = b.1 := congrArg Subtype.val (hf5_inj (hblk5_f (f5 bt)))
        intro x hx; exact mem_insert_of_mem (mem_union_right _ (hbeq.symm ▸ hx))
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter => by
    dsimp only [c3]
    by_cases hA0 : H.v0 ∈ A.1
    · by_cases hB0 : H.v0 ∈ B.1
      · rw [dif_pos hA0, dif_pos hB0]; intro heq
        exact hAB (Subtype.ext ((H.hstar_all A.1 A.2 hA0).choose_spec.symm.trans
          ((Fin.castSucc_injective 6 heq) ▸ (H.hstar_all B.1 B.2 hB0).choose_spec)))
      · rw [dif_pos hA0, dif_neg hB0]
        by_cases hB1 : B.1 = b₁
        · rw [dif_pos hB1]; exact Fin.castSucc_ne_last _
        · rw [dif_neg hB1]; intro heq
          set c := (H.hstar_all A.1 A.2 hA0).choose
          have hAc : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hA0).choose_spec
          set bt : ↑T5 := ⟨B.1, mem_erase.mpr ⟨hB1, by rw [hT_def]; exact mem_filter.mpr ⟨B.2, hB0⟩⟩⟩
          have hc_eq : c = col5 (f5 bt) := Fin.castSucc_injective 6 heq
          have hav := (mem_filter.mp (hf5_av bt)).2
          obtain ⟨w, hw⟩ := hinter
          have hwne : w ≠ H.v0 := fun h => hB0 (h ▸ (mem_inter.mp hw).2)
          exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).2, hc_eq ▸ H.hcol_unique w hwne c (hAc.symm ▸ (mem_inter.mp hw).1)⟩)
    · by_cases hB0 : H.v0 ∈ B.1
      · rw [dif_neg hA0, dif_pos hB0]
        by_cases hA1 : A.1 = b₁
        · rw [dif_pos hA1]; exact (Fin.castSucc_ne_last _).symm
        · rw [dif_neg hA1]; intro heq
          set c := (H.hstar_all B.1 B.2 hB0).choose
          have hBc : H.starTri c = B.1 := (H.hstar_all B.1 B.2 hB0).choose_spec
          set at' : ↑T5 := ⟨A.1, mem_erase.mpr ⟨hA1, by rw [hT_def]; exact mem_filter.mpr ⟨A.2, hA0⟩⟩⟩
          have hc_eq : col5 (f5 at') = c := Fin.castSucc_injective 6 heq
          have hav := (mem_filter.mp (hf5_av at')).2
          obtain ⟨w, hw⟩ := hinter
          have hwne : w ≠ H.v0 := fun h => hA0 (h ▸ (mem_inter.mp hw).1)
          exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).1, hc_eq.symm ▸ H.hcol_unique w hwne c (hBc.symm ▸ (mem_inter.mp hw).2)⟩)
      · rw [dif_neg hA0, dif_neg hB0]
        by_cases hA1 : A.1 = b₁
        · by_cases hB1 : B.1 = b₁
          · exact absurd (Subtype.ext (hA1.trans hB1.symm)) hAB
          · rw [dif_pos hA1, dif_neg hB1]; exact (Fin.castSucc_ne_last _).symm
        · by_cases hB1 : B.1 = b₁
          · rw [dif_neg hA1, dif_pos hB1]; exact Fin.castSucc_ne_last _
          · rw [dif_neg hA1, dif_neg hB1]; intro heq
            exact hAB (Subtype.ext (congrArg (fun x : ↑T5 => x.1) (hf5_inj (hcol5_inj (Fin.castSucc_injective 6 heq)))))
  have hd3_eq : ∀ v ∈ V', ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 + dT v := fun v hv => by
    have hvne := (mem_erase.mp hv).1
    have hdj : Disjoint ({H.starTri (H.colOf v)} : Finset Block13) (T.filter fun b => v ∈ b) :=
      disjoint_singleton_left.mpr fun hm => (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 _)
    have hun : ({H.starTri (H.colOf v)} : Finset Block13) ∪ (T.filter fun b => v ∈ b) =
        (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b := by
      ext b; simp only [mem_union, mem_singleton, mem_filter]
      constructor
      · rintro (rfl | ⟨hbT, hvb⟩)
        · exact ⟨mem_filter.mp (H.hstar_mem (H.colOf v)), H.hcol_mem v hvne⟩
        · exact ⟨mem_filter.mp (mem_filter.mp (hT_sub hbT)).1, hvb⟩
      · rintro ⟨hb3, hvb⟩
        by_cases h0 : H.v0 ∈ b
        · obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mpr hb3) h0
          left; rw [H.hcol_unique v hvne c (hc ▸ hvb), hc]
        · right; exact ⟨by rw [hT_def]; exact mem_filter.mpr ⟨mem_filter.mpr hb3, h0⟩, hvb⟩
    rw [← hun, card_union_of_disjoint hdj, card_singleton]
  have hv_act : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ∈ V7 ∨ v = u₁ := fun v hd3 => by
    have hvne : v ≠ H.v0 := by
      intro h0; subst h0
      have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
      have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; omega
    have hvV' : v ∈ V' := mem_erase.mpr ⟨hvne, mem_univ v⟩
    have h1 := hd3_eq v hvV'
    by_cases h1u : v = u₁
    · exact Or.inr h1u
    · by_cases h0u : v = u₀
      · subst h0u; change (T.filter fun b => v ∈ b).card = 5 at hdu0_5; dsimp only [dT] at h1; omega
      · have hv10 : v ∈ V10 := mem_sdiff.mpr ⟨hvV', fun hm => by rcases mem_insert.mp hm with rfl | h; exact h0u rfl; exact h1u (mem_singleton.mp h)⟩
        left; refine mem_sdiff.mpr ⟨hv10, fun hvb1 => ?_⟩
        have hdj : Disjoint ({b₁} : Finset Block13) (T5.filter fun b => v ∈ b) :=
          disjoint_singleton_left.mpr fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
        have hsub : {b₁} ∪ (T5.filter fun b => v ∈ b) ⊆ T.filter fun b => v ∈ b :=
          union_subset (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb1T, hvb1⟩))
            (filter_subset_filter _ (erase_subset _ _))
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdj, card_singleton, hV10_dT5 v hv10] at hc; dsimp only [dT] at h1; omega
  refine close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match
    (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) hN0_pdisj s ?_ ?_
  · intro v hd3
    have hcov_v := hN0_cov v
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    rcases hv_act v hd3 with hv7 | hvu1
    · have hd2 := hd2_formula v (mem_sdiff.mp (mem_sdiff.mp hv7).1).1
      rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2
      dsimp only [need7] at hcov_v; rw [if_pos hv7] at hcov_v; split_ifs at hcov_v <;> omega
    · rw [hvu1] at hcov_v hsd ⊢
      have hd2 := hd2_formula u₁ (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))
      rw [hu1_dT1_q4.1, hu1_dT1_q4.2] at hd2
      dsimp only [need7] at hcov_v; rw [if_neg hu1_notV7, if_pos rfl] at hcov_v; omega
  · intro v h10 hnes
    have hvne : v ≠ H.v0 := by
      intro h0; subst h0
      have h12 := deg_le_12_any L hsize hlin hcov H.v0
      have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
      have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; omega
    have h12 := deg_le_12_any L hsize hlin hcov v
    have hd3_le2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 := by omega
    have hcov_v := hN0_cov v
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    rcases hv_act v hd3_le2 with hv7 | hvu1
    · have hd2 := hd2_formula v (mem_sdiff.mp (mem_sdiff.mp hv7).1).1
      rw [(hV7_dT1 v hv7).1, (hV7_dT1 v hv7).2] at hd2
      dsimp only [need7] at hcov_v; rw [if_pos hv7, if_neg hnes] at hcov_v; omega
    · rw [hvu1] at h10 hcov_v hsd ⊢
      have hd2 := hd2_formula u₁ (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))
      rw [hu1_dT1_q4.1, hu1_dT1_q4.2] at hd2
      have h3 := hd3_eq u₁ (hu_mem_V' (mem_insert_of_mem (mem_singleton_self u₁)))
      rw [hu1_dT1_q4.1] at h3; omega
set_option maxHeartbeats 800000 in
private lemma build_k7_C2_T6_core_n4_1 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT6 : T.card = 6)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (u₀ u₁ : Fin 13) (hu01 : u₀ ≠ u₁)
    (hP0_eq : (H.starTri c0).erase H.v0 = {u₀, u₁})
    (hsplit_T : ∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t))
    (hd_V10_le2 : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, (T.filter fun b => v ∈ b).card ≤ 2)
    (s : Fin 13)
    (InC0 : Finset (Fin 13))
    (need6 need7 : Fin 13 → ℕ)
    (hInC0_sub : InC0 ⊆ ((univ.erase H.v0) \ {u₀, u₁}).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hneed6_le : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, need6 v ≤ 4 - 2 * (T.filter fun b => v ∈ b).card)
    (hneed6_out : ∀ v ∉ (univ.erase H.v0) \ {u₀, u₁}, need6 v = 0)
    (hneed7_eq : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, need7 v = (if v ∈ InC0 then 1 else 0) + need6 v)
    (hneed7_out : ∀ v ∉ (univ.erase H.v0) \ {u₀, u₁}, need7 v = 0)
    (hsum_n6 : ∑ v ∈ (univ.erase H.v0) \ {u₀, u₁}, need6 v ≤ 13 ∨
      (∑ v ∈ (univ.erase H.v0) \ {u₀, u₁}, need6 v = 14 ∧
        (((univ.erase H.v0) \ {u₀, u₁}).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card = 6 ∧
        ∀ v ∈ ((univ.erase H.v0) \ {u₀, u₁}).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1,
          2 ≤ need6 v ∧ ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0))
    (huniq_n1 : ((((univ.erase H.v0) \ {u₀, u₁}).erase s).filter fun v => need6 v = 1).card ≤ 1)
    (huniq_q4 : ((((univ.erase H.v0) \ {u₀, u₁}).erase s).filter fun v =>
      ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1 ∧ 0 < need6 v).card ≤ 1)
    (hs_drop_4 : s ∉ InC0 → need6 s = 4 ∨ need6 s = 0)
    (hd0_n6 : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, 0 < need6 v → (T.filter fun b => v ∈ b).card = 0 →
      (v = s ∧ v ∈ InC0) ∨ need6 v = 4)
    (hd1_n6 : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, 0 < need6 v → v ≠ s → (T.filter fun b => v ∈ b).card = 1 →
      (((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 ∧ need6 v = 2) ∨
      (((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1 ∧ need6 v = 1))
    (hbase_sc : ∀ v ∈ (univ.erase H.v0) \ {u₀, u₁}, 0 < need6 v →
      (if v ∈ InC0 then
        7 + (if v = s then 1 else 0) + (need7 v - 2) ≤ 10 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
      else
        7 + (need7 v - 1) ≤ 10 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card))
    (hstair_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ InC0 = univ.image g ∧
      ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
        ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card) :
    ∃ (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) (N0 : Fin 7 → Finset Block13),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need7 v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' : Finset (Fin 13) := univ.erase H.v0
  let V10 : Finset (Fin 13) := V' \ {u₀, u₁}
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hu_mem_V' : ({u₀, u₁} : Finset (Fin 13)) ⊆ V' := fun x hx => by
    rw [← hP0_eq] at hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
  have hV10_card : V10.card = 10 := by rw [card_sdiff_of_subset hu_mem_V', hV'12, card_pair hu01]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P : Finset (Fin 13) := V10.filter fun v => dT v ≤ 1
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hsum_dT_V' : ∑ v ∈ V', dT v = 19 := by
    have h := sum_deg_eq_cards H hb4 T hT_sub; rw [hT6, hn4_1] at h; exact h
  have hsum_u : dT u₀ + dT u₁ = 6 := by
    have hdj : Disjoint (T.filter fun b => u₀ ∈ b) (T.filter fun b => u₁ ∈ b) :=
      disjoint_filter.mpr fun b hb h0 h1 => by rcases hsplit_T b hb with ⟨_, hn1⟩ | ⟨_, hn0⟩; exact hn1 h1; exact hn0 h0
    have hun : (T.filter fun b => u₀ ∈ b) ∪ (T.filter fun b => u₁ ∈ b) = T := by
      ext b; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hb => by
        rcases hsplit_T b hb with ⟨h0, _⟩ | ⟨h1, _⟩; exact Or.inl ⟨hb, h0⟩; exact Or.inr ⟨hb, h1⟩⟩
    change (T.filter fun b => u₀ ∈ b).card + (T.filter fun b => u₁ ∈ b).card = 6
    rw [← card_union_of_disjoint hdj, hun, hT6]
  have hsum_dT_V10 : ∑ v ∈ V10, dT v = 13 := by
    have hsp := sum_sdiff hu_mem_V' (f := dT)
    rw [sum_pair hu01] at hsp; change ∑ v ∈ V10, dT v + (dT u₀ + dT u₁) = ∑ v ∈ V', dT v at hsp; omega
  obtain ⟨f, hfinj, hfav⟩ := exists_k7_1_1 H hlin hb4 T hT_sub (by omega) (by omega) (by omega)
  have hf_ne_c0 : ∀ t : ↑T, f t ≠ c0.castSucc := fun t h =>
    (mem_sdiff.mp (hfav t c0 h)).2 (hC2 t.1 t.2)
  let col6 : Fin 6 → Fin 7 := c0.castSucc.succAbove
  let col5 : Fin 5 → Fin 6 := c0.succAbove
  have hcol6_inj : Function.Injective col6 := Fin.succAbove_right_injective
  have hcol6_ne : ∀ i : Fin 6, col6 i ≠ c0.castSucc := fun i => Fin.succAbove_ne _ i
  have hcol6_surj : ∀ x : Fin 7, x ≠ c0.castSucc → ∃ i : Fin 6, col6 i = x := fun x hx => Fin.exists_succAbove_eq hx
  have hcol6_cast : ∀ j : Fin 5, col6 j.castSucc = (col5 j).castSucc := fun j => by
    dsimp only [col6, col5]
    by_cases h : j.castSucc < c0
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h))]; rfl
  have hcol6_last : col6 5 = 6 := by
    dsimp only [col6]
    have hle : c0.castSucc ≤ (5 : Fin 6).castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; exact Nat.le_of_lt_succ c0.isLt
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; rfl
  have hcol5_inj : Function.Injective col5 := Fin.succAbove_right_injective
  have hcol5_ne : ∀ j : Fin 5, col5 j ≠ c0 := fun j => Fin.succAbove_ne c0 j
  have hcol5_surj : ∀ c : Fin 6, c ≠ c0 → ∃ j : Fin 5, col5 j = c := fun c hc => Fin.exists_succAbove_eq hc
  let f6 : ↑T → Fin 6 := fun t => (hcol6_surj (f t) (hf_ne_c0 t)).choose
  have hf6_eq : ∀ t : ↑T, col6 (f6 t) = f t := fun t => (hcol6_surj (f t) (hf_ne_c0 t)).choose_spec
  have hf6_inj : Function.Injective f6 := fun t₁ t₂ h => hfinj (by rw [← hf6_eq t₁, ← hf6_eq t₂, h])
  have hf6_bij : Function.Bijective f6 := (Fintype.bijective_iff_injective_and_card f6).mpr
    ⟨hf6_inj, by rw [Fintype.card_coe, hT6, Fintype.card_fin]⟩
  let blk6 : Fin 6 → ↑T := fun i => (hf6_bij.2 i).choose
  have hblk6_f : ∀ i : Fin 6, f6 (blk6 i) = i := fun i => (hf6_bij.2 i).choose_spec
  have hblk6_inj : Function.Injective blk6 := fun i₁ i₂ h => by rw [← hblk6_f i₁, ← hblk6_f i₂, h]
  have hblk6_col : ∀ i : Fin 6, f (blk6 i) = col6 i := fun i => by rw [← hf6_eq, hblk6_f]
  have hblk6_av : ∀ j : Fin 5, col5 j ∈ H.avail (blk6 j.castSucc).1 := fun j =>
    hfav (blk6 j.castSucc) (col5 j) (by rw [hblk6_col, hcol6_cast])
  let Sc6 (i : Fin 6) : Block13 :=
    if h : i.val < 5 then (H.starTri (col5 ⟨i.val, h⟩)).erase H.v0 ∪ (blk6 i).1 else (blk6 i).1
  have hSc6_lt : ∀ j : Fin 5, Sc6 j.castSucc = (H.starTri (col5 j)).erase H.v0 ∪ (blk6 j.castSucc).1 := fun j => by
    dsimp only [Sc6]; rw [dif_pos (show j.castSucc.val < 5 from j.isLt)]; rfl
  have hSc6_last : Sc6 5 = (blk6 5).1 := by dsimp only [Sc6]; rw [dif_neg (by decide)]
  have hdj_Sc6_lt : ∀ j : Fin 5, Disjoint ((H.starTri (col5 j)).erase H.v0) (blk6 j.castSucc).1 := fun j =>
    disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hblk6_av j)).2 (mem_image.mpr ⟨v, h2, H.hcol_unique v (mem_erase.mp h1).1 (col5 j) (mem_erase.mp h1).2⟩)
  have hSc6_card_lt : ∀ j : Fin 5, (Sc6 j.castSucc).card = 2 + (blk6 j.castSucc).1.card := fun j => by
    rw [hSc6_lt, card_union_of_disjoint (hdj_Sc6_lt j), card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
  have hSc6_bounds_lt : ∀ j : Fin 5, 5 ≤ (Sc6 j.castSucc).card ∧ (Sc6 j.castSucc).card ≤ 6 := fun j => by
    have h3 := (mem_filter.mp (mem_filter.mp (hT_sub (blk6 j.castSucc).2)).1).2
    have h4 := hb4 (blk6 j.castSucc).1 (mem_filter.mp (mem_filter.mp (hT_sub (blk6 j.castSucc).2)).1).1
    rw [hSc6_card_lt]; omega
  have hSc6_bounds_last : 3 ≤ (Sc6 5).card ∧ (Sc6 5).card ≤ 4 := by
    rw [hSc6_last]
    exact ⟨(mem_filter.mp (mem_filter.mp (hT_sub (blk6 5).2)).1).2,
      hb4 (blk6 5).1 (mem_filter.mp (mem_filter.mp (hT_sub (blk6 5).2)).1).1⟩
  have hSc6_le6 : ∀ i : Fin 6, (Sc6 i).card ≤ 6 := fun i => by
    by_cases h : i.val < 5
    · have hi : i = (⟨i.val, h⟩ : Fin 5).castSucc := Fin.ext rfl; rw [hi]; exact (hSc6_bounds_lt _).2
    · have hi : i = 5 := Fin.ext (by omega); rw [hi]; have := hSc6_bounds_last.2; omega
  let forbid6 (v : Fin 13) : Finset (Fin 6) := univ.filter fun i => v ∈ Sc6 i
  have hcol_V10_ne : ∀ v ∈ V10, H.colOf v ≠ c0 := fun v hv heq => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    have hmem : v ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hvne, heq ▸ H.hcol_mem v hvne⟩
    rw [hP0_eq] at hmem; exact (mem_sdiff.mp hv).2 hmem
  have hmem_Sc6_lt : ∀ v ∈ V10, ∀ j : Fin 5, v ∈ Sc6 j.castSucc ↔ H.colOf v = col5 j ∨ v ∈ (blk6 j.castSucc).1 := fun v hv j => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    rw [hSc6_lt, mem_union, mem_erase]
    exact ⟨fun h => h.elim (fun h1 => Or.inl (H.hcol_unique v hvne (col5 j) h1.2)) Or.inr,
      fun h => h.elim (fun hc => Or.inl ⟨hvne, hc ▸ H.hcol_mem v hvne⟩) Or.inr⟩
  have hforb6_card : ∀ v ∈ V10, (forbid6 v).card = 1 + dT v := fun v hv => by
    obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) (hcol_V10_ne v hv)
    let Fstar : Finset (Fin 6) := {j₀.castSucc}
    let Fblk : Finset (Fin 6) := univ.filter fun i => v ∈ (blk6 i).1
    have hdj : Disjoint Fstar Fblk := disjoint_singleton_left.mpr fun hm =>
      (mem_sdiff.mp (hblk6_av j₀)).2 (mem_image.mpr ⟨v, (mem_filter.mp hm).2, hj₀.symm⟩)
    have hun : forbid6 v = Fstar ∪ Fblk := by
      ext i; simp only [forbid6, Fstar, Fblk, mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · intro hvi
        by_cases hlt : i.val < 5
        · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi] at hvi ⊢
          rcases (hmem_Sc6_lt v hv j).mp hvi with hc | hb
          · left; exact congrArg Fin.castSucc (hcol5_inj (hc.symm.trans hj₀.symm))
          · right; exact hb
        · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last] at hvi; rw [hi]; right; exact hvi
      · rintro (rfl | hb)
        · exact (hmem_Sc6_lt v hv j₀).mpr (Or.inl hj₀.symm)
        · by_cases hlt : i.val < 5
          · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
            rw [hi]; exact (hmem_Sc6_lt v hv j).mpr (Or.inr (hi ▸ hb))
          · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last]; exact hi ▸ hb
    have hblk_card : Fblk.card = dT v := by
      dsimp only [Fblk, dT]
      refine card_bij (fun i _ => (blk6 i).1)
        (fun i hi => mem_filter.mpr ⟨(blk6 i).2, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => hblk6_inj (Subtype.ext h))
        (fun b hb => ⟨f6 ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by
          have : (blk6 (f6 ⟨b, (mem_filter.mp hb).1⟩)).1 = b := congrArg Subtype.val (hf6_inj (hblk6_f _))
          rw [this]; exact (mem_filter.mp hb).2⟩, congrArg Subtype.val (hf6_inj (hblk6_f _))⟩)
    rw [hun, card_union_of_disjoint hdj, card_singleton, hblk_card]
  have hfeas : ∀ v : Fin 13, need6 v + (forbid6 v).card ≤ 6 := fun v => by
    by_cases hv : v ∈ V10
    · have h1 := hneed6_le v hv; have h2 := hforb6_card v hv; have h3 := hd_V10_le2 v hv; dsimp only [dT] at h2; omega
    · rw [hneed6_out v hv, zero_add]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  let pen (v : Fin 13) (i : Fin 6) : ℕ :=
    if h : v ∈ V10 ∧ dT v = 1 then
      let Bv := (card_pos.mp (by have := h.2; dsimp only [dT] at this; omega : 0 < (T.filter fun b => v ∈ b).card)).choose
      if Disjoint Bv (Sc6 i) then 1 else 0
    else 0
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, hmin2⟩ :=
    exists_weighted_lex_schedule forbid6 need6 (fun i => (Sc6 i).card) pen hfeas
  have hSch_notSc : ∀ v : Fin 13, ∀ i ∈ Sch v, v ∉ Sc6 i := fun v i hi => by
    have h := disjoint_left.mp (hSch_disj v) hi
    simp only [forbid6, mem_filter, mem_univ, true_and] at h; exact h
  let load (i : Fin 6) : ℕ := (univ.filter fun v => i ∈ Sch v).card + (Sc6 i).card
  have hSc_split : ∀ i : Fin 6, (Sc6 i).card = 1 + (V10.filter fun v => v ∈ Sc6 i).card := fun i => by
    have hSc_sub_V' : Sc6 i ⊆ V' := by
      by_cases hlt : i.val < 5
      · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_lt]
        exact union_subset (fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩)
          (fun x hx => mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub (blk6 _).2)).2 (h0 ▸ hx), mem_univ x⟩)
      · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last]
        exact fun x hx => mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub (blk6 5).2)).2 (h0 ▸ hx), mem_univ x⟩
    have hnot_star : ∀ (j : Fin 5) (x : Fin 13), x ∈ ({u₀, u₁} : Finset (Fin 13)) →
        x ∉ (H.starTri (col5 j)).erase H.v0 := fun j x hx hm => by
      have hx0 : x ∈ (H.starTri c0).erase H.v0 := hP0_eq.symm ▸ hx
      exact hcol5_ne j ((H.hcol_unique x (mem_erase.mp hm).1 (col5 j) (mem_erase.mp hm).2).symm.trans
        (H.hcol_unique x (mem_erase.mp hx0).1 c0 (mem_erase.mp hx0).2))
    have hinter1 : (Sc6 i ∩ {u₀, u₁}).card = 1 := by
      rcases hsplit_T (blk6 i).1 (blk6 i).2 with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
      · have heq : Sc6 i ∩ {u₀, u₁} = {u₀} := by
          ext x; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxS, h1 | h2⟩
            · exact h1
            · subst x; by_cases hlt : i.val < 5
              · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_lt] at hxS
                rcases mem_union.mp hxS with hst | hbk
                · exact absurd hst (hnot_star j u₁ (mem_insert_of_mem (mem_singleton_self u₁)))
                · exact absurd (hi ▸ hbk) hn1
              · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last] at hxS; exact absurd (hi ▸ hxS) hn1
          · rintro rfl; refine ⟨?_, Or.inl rfl⟩
            by_cases hlt : i.val < 5
            · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_lt]; exact mem_union_right _ (hi ▸ h0)
            · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last]; exact hi ▸ h0
        rw [heq, card_singleton]
      · have heq : Sc6 i ∩ {u₀, u₁} = {u₁} := by
          ext x; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxS, h1 | h2⟩
            · subst x; by_cases hlt : i.val < 5
              · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_lt] at hxS
                rcases mem_union.mp hxS with hst | hbk
                · exact absurd hst (hnot_star j u₀ (mem_insert_self u₀ {u₁}))
                · exact absurd (hi ▸ hbk) hn0
              · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last] at hxS; exact absurd (hi ▸ hxS) hn0
            · exact h2
          · rintro rfl; refine ⟨?_, Or.inr rfl⟩
            by_cases hlt : i.val < 5
            · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl; rw [hi, hSc6_lt]; exact mem_union_right _ (hi ▸ h1)
            · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last]; exact hi ▸ h1
        rw [heq, card_singleton]
    have hsd := card_sdiff_add_card_inter (Sc6 i) {u₀, u₁}
    have heq_f : V10.filter (fun v => v ∈ Sc6 i) = Sc6 i \ {u₀, u₁} := by
      ext x; simp only [V10, mem_filter, mem_sdiff]
      exact ⟨fun ⟨⟨_, hnot⟩, hS⟩ => ⟨hS, hnot⟩, fun ⟨hS, hnot⟩ => ⟨⟨hSc_sub_V' hS, hnot⟩, hS⟩⟩
    rw [heq_f]; omega
  have hload_le8 : ∀ i : Fin 6, load i ≤ 8 := by
    by_contra hnot; push Not at hnot
    obtain ⟨c_hi, hhi⟩ := hnot
    have hR_ex : ∃ R : Finset (Fin 6), R.Nonempty ∧
        (∀ c ∈ R, 8 ≤ load c) ∧ (∃ c ∈ R, 9 ≤ load c) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forbid6 v) := by
      by_cases hall : ∀ c : Fin 6, 8 ≤ load c
      · exact ⟨univ, univ_nonempty, fun c _ => hall c, ⟨c_hi, mem_univ _, hhi⟩, fun _ _ _ _ _ hc' => absurd (mem_univ _) hc'⟩
      · push Not at hall; obtain ⟨c_lo, hlo⟩ := hall
        obtain ⟨R, hhiR, _, hR_lb, hR_cl⟩ := hcut c_hi c_lo (by dsimp only [load] at hhi hlo; omega)
        exact ⟨R, ⟨c_hi, hhiR⟩, fun c hc => by have := hR_lb c hc; dsimp only [load] at hhi ⊢; omega, ⟨c_hi, hhiR, hhi⟩, hR_cl⟩
    obtain ⟨R, hRne, hR8, ⟨c9, hc9R, h9⟩, hR_cl⟩ := hR_ex
    set r := R.card with hr_def
    have hr_pos : 1 ≤ r := card_pos.mpr hRne
    have hr_le6 : r ≤ 6 := (card_le_card (subset_univ R)).trans (by rw [card_univ, Fintype.card_fin])
    set q := 6 - r with hq_def
    have hRc_card : (univ \ R).card = q := by rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    have hsum_load_R : 8 * r + 1 ≤ ∑ c ∈ R, load c := by
      have hsp := add_sum_erase R load hc9R
      have hrest : ∑ c ∈ R.erase c9, 8 ≤ ∑ c ∈ R.erase c9, load c := sum_le_sum fun c hc => hR8 c (mem_of_mem_erase hc)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hc9R] at hrest; omega
    let sR (v : Fin 13) : ℕ := if (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0
    let sRc (v : Fin 13) : ℕ := if ((univ \ R).filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0
    let dR (v : Fin 13) : ℕ := (R.filter fun i => v ∈ (blk6 i).1).card
    let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun i => v ∈ (blk6 i).1).card
    let W (v : Fin 13) : ℕ := (R.filter fun i => i ∈ Sch v).card + (R.filter fun i => v ∈ Sc6 i).card
    have hsum_load_eq : ∑ i ∈ R, load i = r + ∑ v ∈ V10, W v := by
      have h1 : ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ V10, (R.filter fun i => i ∈ Sch v).card := by
        calc ∑ i ∈ R, (univ.filter fun v => i ∈ Sch v).card
            = ∑ v : Fin 13, (R.filter fun i => i ∈ Sch v).card := by simp_rw [card_filter]; exact sum_comm
          _ = ∑ v ∈ V10, (R.filter fun i => i ∈ Sch v).card := by
              symm; refine sum_subset (subset_univ V10) fun v _ hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => ?_)
              have hc := hSch_card v; rw [hneed6_out v hv] at hc; rw [card_eq_zero.mp hc] at hi; exact notMem_empty _ hi
      have h2 : ∑ i ∈ R, (Sc6 i).card = r + ∑ v ∈ V10, (R.filter fun i => v ∈ Sc6 i).card := by
        calc ∑ i ∈ R, (Sc6 i).card = ∑ i ∈ R, (1 + (V10.filter fun v => v ∈ Sc6 i).card) := sum_congr rfl fun i _ => hSc_split i
          _ = r + ∑ i ∈ R, (V10.filter fun v => v ∈ Sc6 i).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          _ = r + ∑ v ∈ V10, (R.filter fun i => v ∈ Sc6 i).card := by congr 1; simp_rw [card_filter]; exact sum_comm
      dsimp only [load, W]; rw [sum_add_distrib, h1, h2, sum_add_distrib]; omega
    suffices hW_sum : ∑ v ∈ V10, W v ≤ 7 * r by omega
    have hs_sum : ∀ v ∈ V10, sR v + sRc v = 1 := fun v hv => by
      obtain ⟨j₀, hj₀⟩ := hcol5_surj (H.colOf v) (hcol_V10_ne v hv)
      have hmemR : (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty ↔ j₀.castSucc ∈ R :=
        ⟨fun ⟨i, hi⟩ => by
          obtain ⟨hiR, hlt, heq⟩ := mem_filter.mp hi
          have : i = j₀.castSucc := Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (heq.symm.trans hj₀.symm)))
          rwa [← this], fun h => ⟨j₀.castSucc, mem_filter.mpr ⟨h, j₀.isLt, hj₀.symm⟩⟩⟩
      have hmemRc : ((univ \ R).filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty ↔ j₀.castSucc ∉ R :=
        ⟨fun ⟨i, hi⟩ => by
          obtain ⟨hiRc, hlt, heq⟩ := mem_filter.mp hi
          have hiej : i = j₀.castSucc := Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (heq.symm.trans hj₀.symm)))
          intro hm; exact (mem_sdiff.mp hiRc).2 (hiej.symm ▸ hm),
         fun h => ⟨j₀.castSucc, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h⟩, j₀.isLt, hj₀.symm⟩⟩⟩
      dsimp only [sR, sRc]; simp only [hmemR, hmemRc]; by_cases h : j₀.castSucc ∈ R <;> simp [h]
    have hd_split : ∀ v : Fin 13, dR v + dRc v = dT v := fun v => by
      have h1 : dR v + dRc v = (univ.filter fun i : Fin 6 => v ∈ (blk6 i).1).card := by
        dsimp only [dR, dRc]; rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right)]
        congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; by_cases h : i ∈ R <;> simp [h]
      rw [h1]; dsimp only [dT]
      refine card_bij (fun i _ => (blk6 i).1) (fun i hi => mem_filter.mpr ⟨(blk6 i).2, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => hblk6_inj (Subtype.ext h))
        (fun b hb => ⟨f6 ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, by
          have : (blk6 (f6 ⟨b, (mem_filter.mp hb).1⟩)).1 = b := congrArg Subtype.val (hf6_inj (hblk6_f _))
          rw [this]; exact (mem_filter.mp hb).2⟩, congrArg Subtype.val (hf6_inj (hblk6_f _))⟩)
    have hfb_eq : ∀ (S : Finset (Fin 6)) (v : Fin 13), v ∈ V10 →
        (S.filter fun i => v ∈ Sc6 i).card =
          (if (S.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty then 1 else 0) +
          (S.filter fun i => v ∈ (blk6 i).1).card := fun S v hv => by
      let A := S.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩
      let B := S.filter fun i => v ∈ (blk6 i).1
      have hdj : Disjoint A B := disjoint_filter.mpr fun i _ ⟨hlt, hc⟩ hvb => by
        set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
        exact (mem_sdiff.mp (hblk6_av j)).2 (mem_image.mpr ⟨v, hi ▸ hvb, hc⟩)
      have hun : S.filter (fun i => v ∈ Sc6 i) = A ∪ B := by
        ext i; simp only [A, B, mem_filter, mem_union]
        constructor
        · rintro ⟨hiS, hvi⟩
          by_cases hlt : i.val < 5
          · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
            rcases (hmem_Sc6_lt v hv j).mp (hi ▸ hvi) with hc | hb
            · exact Or.inl ⟨hiS, hlt, hc⟩
            · exact Or.inr ⟨hiS, hi.symm ▸ hb⟩
          · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last] at hvi; exact Or.inr ⟨hiS, hi.symm ▸ hvi⟩
        · rintro (⟨hiS, hlt, hc⟩ | ⟨hiS, hvb⟩)
          · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
            exact ⟨hiS, hi.symm ▸ (hmem_Sc6_lt v hv j).mpr (Or.inl hc)⟩
          · refine ⟨hiS, ?_⟩
            by_cases hlt : i.val < 5
            · set j : Fin 5 := ⟨i.val, hlt⟩; have hi : i = j.castSucc := Fin.ext rfl
              exact hi.symm ▸ (hmem_Sc6_lt v hv j).mpr (Or.inr (hi ▸ hvb))
            · have hi : i = 5 := Fin.ext (by omega); rw [hi, hSc6_last]; exact hi ▸ hvb
      have hA_card : A.card = if A.Nonempty then 1 else 0 := by
        by_cases hne : A.Nonempty
        · rw [if_pos hne]; obtain ⟨i₀, hi₀⟩ := hne
          have hsub : A = {i₀} := eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun i hi => by
            obtain ⟨_, h1, hc1⟩ := mem_filter.mp hi₀; obtain ⟨_, h2, hc2⟩ := mem_filter.mp hi
            exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (hc2.symm.trans hc1)))⟩
          rw [hsub, card_singleton]
        · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]
      rw [hun, card_union_of_disjoint hdj, hA_card]
    have hfbR : ∀ v ∈ V10, (R.filter fun i => v ∈ Sc6 i).card = sR v + dR v := fun v hv => hfb_eq R v hv
    have hfbRc : ∀ v ∈ V10, ((univ \ R).filter fun i => v ∈ Sc6 i).card = sRc v + dRc v := fun v hv => hfb_eq (univ \ R) v hv
    have hW_need : ∀ v ∈ V10, W v = sR v + dR v ∨ W v + q ≤ 5 - dT v := fun v hv => by
      by_cases hhit : (R.filter fun i => i ∈ Sch v).Nonempty
      · right; obtain ⟨c₀, hc₀⟩ := hhit
        have hc₀R := (mem_filter.mp hc₀).1; have hc₀S := (mem_filter.mp hc₀).2
        have hRc_cov : univ \ R = ((univ \ R).filter fun i => i ∈ Sch v) ∪ ((univ \ R).filter fun i => v ∈ Sc6 i) := by
          ext i; simp only [mem_union, mem_filter]
          refine ⟨fun hi => ?_, fun h => h.elim And.left And.left⟩
          rcases hR_cl c₀ hc₀R v hc₀S i (mem_sdiff.mp hi).2 with hS | hF
          · exact Or.inl ⟨hi, hS⟩
          · exact Or.inr ⟨hi, (mem_filter.mp hF).2⟩
        have hdj_Rc : Disjoint ((univ \ R).filter fun i => i ∈ Sch v) ((univ \ R).filter fun i => v ∈ Sc6 i) :=
          disjoint_filter.mpr fun i _ hS hSc => hSch_notSc v i hS hSc
        have hq_eq : q = ((univ \ R).filter fun i => i ∈ Sch v).card + (sRc v + dRc v) := by
          conv_lhs => rw [← hRc_card, hRc_cov]
          rw [card_union_of_disjoint hdj_Rc, hfbRc v hv]
        have hSch_sp : (R.filter fun i => i ∈ Sch v).card + ((univ \ R).filter fun i => i ∈ Sch v).card = need6 v := by
          rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right), ← hSch_card v]
          congr 1; ext i; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; by_cases h : i ∈ R <;> simp [h]
        have hW_eq : W v = (R.filter fun i => i ∈ Sch v).card + (sR v + dR v) := by dsimp only [W]; rw [hfbR v hv]
        have hs1 := hs_sum v hv; have hds := hd_split v; have hd2 := hd_V10_le2 v hv; have hn6 := hneed6_le v hv
        dsimp only [dT] at hds hd2 ⊢; omega
      · left; rw [not_nonempty_iff_eq_empty] at hhit; dsimp only [W]; rw [hhit, card_empty, zero_add, hfbR v hv]
    have hsum_sR_le : ∑ v ∈ V10, sR v ≤ 2 * r := by
      have heq : ∑ v ∈ V10, sR v = ∑ i ∈ R.filter (fun i : Fin 6 => i.val < 5),
          (V10.filter fun v => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).card := by
        have h1 : ∀ v ∈ V10, sR v = (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).card := fun v _ => by
          dsimp only [sR]
          by_cases hne : (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).Nonempty
          · rw [if_pos hne]; obtain ⟨i₀, hi₀⟩ := hne
            have : (R.filter fun i => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩) = {i₀} :=
              eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun i hi => by
                obtain ⟨_, _, hc1⟩ := mem_filter.mp hi₀; obtain ⟨_, _, hc2⟩ := mem_filter.mp hi
                exact Fin.ext (by simpa using congrArg Fin.val (hcol5_inj (hc2.symm.trans hc1)))⟩
            rw [this, card_singleton]
          · rw [if_neg hne, not_nonempty_iff_eq_empty.mp hne, card_empty]
        rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]
        rw [← sum_subset (filter_subset (fun i : Fin 6 => i.val < 5) R) fun i hi hnot => by
          have hge : ¬ (i.val < 5) := fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
          exact sum_eq_zero fun v _ => if_neg (fun ⟨hlt, _⟩ => hge hlt)]
      rw [heq]
      calc ∑ i ∈ R.filter (fun i : Fin 6 => i.val < 5), (V10.filter fun v => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩).card
          ≤ ∑ _i ∈ R.filter (fun i : Fin 6 => i.val < 5), 2 := sum_le_sum fun i hi => by
            set j : Fin 5 := ⟨i.val, (mem_filter.mp hi).2⟩
            have hsub : V10.filter (fun v => ∃ h : i.val < 5, H.colOf v = col5 ⟨i.val, h⟩) ⊆ (H.starTri (col5 j)).erase H.v0 := fun v hv => by
              obtain ⟨hv10, _, hc⟩ := mem_filter.mp hv
              have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
              exact mem_erase.mpr ⟨hvne, hc ▸ H.hcol_mem v hvne⟩
            calc _ ≤ ((H.starTri (col5 j)).erase H.v0).card := card_le_card hsub
              _ = 2 := by rw [card_erase_of_mem (H.hstar_v0 _), H.hstar_card]
        _ = 2 * (R.filter fun i : Fin 6 => i.val < 5).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * r := Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _))
    have hsum_blk_V10 : ∀ S : Finset (Fin 6),
        2 * S.card ≤ ∑ v ∈ V10, (S.filter fun i => v ∈ (blk6 i).1).card ∧
        ∑ v ∈ V10, (S.filter fun i => v ∈ (blk6 i).1).card ≤ 2 * S.card + 1 := fun S => by
      have heq : ∑ v ∈ V10, (S.filter fun i => v ∈ (blk6 i).1).card = ∑ i ∈ S, ((blk6 i).1.card - 1) := by
        calc ∑ v ∈ V10, (S.filter fun i => v ∈ (blk6 i).1).card
            = ∑ i ∈ S, (V10.filter fun v => v ∈ (blk6 i).1).card := by simp_rw [card_filter]; exact sum_comm
          _ = ∑ i ∈ S, ((blk6 i).1.card - 1) := sum_congr rfl fun i _ => by
              rcases hsplit_T (blk6 i).1 (blk6 i).2 with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
              · have hf : V10.filter (fun v => v ∈ (blk6 i).1) = (blk6 i).1.erase u₀ := by
                  ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                  exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inl e), hx⟩,
                    fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub (blk6 i).2)).2 (h ▸ hx),
                      fun h => h.elim hne (fun e => hn1 (e ▸ hx))⟩, hx⟩⟩
                rw [hf, card_erase_of_mem h0]
              · have hf : V10.filter (fun v => v ∈ (blk6 i).1) = (blk6 i).1.erase u₁ := by
                  ext x; simp only [V10, V', mem_filter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                  exact ⟨fun ⟨⟨_, hnot⟩, hx⟩ => ⟨fun e => hnot (Or.inr e), hx⟩,
                    fun ⟨hne, hx⟩ => ⟨⟨fun h => (mem_filter.mp (hT_sub (blk6 i).2)).2 (h ▸ hx),
                      fun h => h.elim (fun e => hn0 (e ▸ hx)) hne⟩, hx⟩⟩
                rw [hf, card_erase_of_mem h1]
      rw [heq]
      constructor
      · calc 2 * S.card = ∑ _i ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ S, ((blk6 i).1.card - 1) := sum_le_sum fun i _ => by
              have := (mem_filter.mp (mem_filter.mp (hT_sub (blk6 i).2)).1).2; omega
      · calc ∑ i ∈ S, ((blk6 i).1.card - 1)
            ≤ ∑ i ∈ S, (2 + if (blk6 i).1.card = 4 then 1 else 0) := sum_le_sum fun i _ => by
              have := hb4 (blk6 i).1 (mem_filter.mp (mem_filter.mp (hT_sub (blk6 i).2)).1).1; split_ifs <;> omega
          _ = 2 * S.card + (S.filter fun i => (blk6 i).1.card = 4).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
          _ ≤ 2 * S.card + 1 := by
              have h4 : (S.filter fun i => (blk6 i).1.card = 4).card ≤ 1 := by
                rw [← hn4_1]
                exact card_le_card_of_injOn (fun i => (blk6 i).1)
                  (fun i hi => mem_coe.mpr (mem_filter.mpr ⟨(blk6 i).2, (mem_filter.mp (mem_coe.mp hi)).2⟩))
                  (fun _ _ _ _ h => hblk6_inj (Subtype.ext h))
              omega
    have hsum_dR := hsum_blk_V10 R
    have hsum_dRc := hsum_blk_V10 (univ \ R); rw [hRc_card] at hsum_dRc
    have hsum_dR' : 2 * r ≤ ∑ v ∈ V10, dR v ∧ ∑ v ∈ V10, dR v ≤ 2 * r + 1 := hsum_dR
    have hsum_dRc' : 2 * q ≤ ∑ v ∈ V10, dRc v ∧ ∑ v ∈ V10, dRc v ≤ 2 * q + 1 := hsum_dRc
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4 | hq5
    · have hpt : ∀ v ∈ V10, W v + dT v ≤ 5 := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd2 := hd_V10_le2 v hv; have hds := hd_split v
        rw [hq0] at hW; dsimp only [dT] at hd2 hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; rw [sum_add_distrib, sum_const, smul_eq_mul, hV10_card, hsum_dT_V10] at hs; omega
    · have hpt : ∀ v ∈ V10, 2 * W v + dR v + 2 * dRc v ≤ 8 := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd2 := hd_V10_le2 v hv; have hds := hd_split v
        rw [hq1] at hW; dsimp only [dT] at hd2 hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV10_card] at hs; omega
    · have hpt : ∀ v ∈ V10, W v + dRc v ≤ 3 := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd2 := hd_V10_le2 v hv; have hds := hd_split v
        rw [hq2] at hW; dsimp only [dT] at hd2 hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; simp only [sum_add_distrib, sum_const, smul_eq_mul, hV10_card] at hs; omega
    · have hpt : ∀ v ∈ V10, W v + dRc v ≤ 2 + sR v := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd2 := hd_V10_le2 v hv; have hds := hd_split v
        rw [hq3] at hW; dsimp only [dT] at hd2 hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; simp only [sum_add_distrib, sum_const, smul_eq_mul, hV10_card] at hs; omega
    · have hpt : ∀ v ∈ V10, 2 * W v + dRc v ≤ 2 + 2 * sR v + dR v := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hd2 := hd_V10_le2 v hv; have hds := hd_split v
        rw [hq4] at hW; dsimp only [dT] at hd2 hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV10_card] at hs; omega
    · have hpt : ∀ v ∈ V10, W v ≤ sR v + dR v := fun v hv => by
        have hW := hW_need v hv; have hs1 := hs_sum v hv; have hds := hd_split v
        rw [hq5] at hW; dsimp only [dT] at hds hW ⊢; rcases hW with hW | hW <;> omega
      have hs := sum_le_sum hpt; have hdR_hi := hsum_dR'.2; have hsR_hi := hsum_sR_le
      have hr1 : r = 1 := by omega
      conv_rhs at hs => rw [sum_add_distrib]
      omega
  have hsum_b6_eq29 : ∑ i : Fin 6, (Sc6 i).card = 29 := by
    have hsp := add_sum_erase (univ : Finset (Fin 6)) (fun i => (Sc6 i).card) (mem_univ (5 : Fin 6))
    have h5 : ∑ i ∈ (univ : Finset (Fin 6)).erase 5, (Sc6 i).card = ∑ j : Fin 5, (2 + (blk6 j.castSucc).1.card) := by
      refine sum_bij (fun i hi => ⟨i.val, by have := (mem_erase.mp hi).1; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.castSucc, mem_erase.mpr ⟨Fin.castSucc_ne_last j, mem_univ _⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < 5 := by have := (mem_erase.mp hi).1; have := i.isLt; omega
          have heq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
          conv_lhs => rw [heq]; exact hSc6_card_lt _)
    have hblks : ∑ i : Fin 6, (blk6 i).1.card = 19 := by
      calc ∑ i : Fin 6, (blk6 i).1.card = ∑ b ∈ T, b.card :=
            sum_bij (fun i _ => (blk6 i).1) (fun i _ => (blk6 i).2)
              (fun _ _ _ _ h => hblk6_inj (Subtype.ext h))
              (fun b hb => ⟨f6 ⟨b, hb⟩, mem_univ _, congrArg Subtype.val (hf6_inj (hblk6_f _))⟩)
              (fun _ _ => rfl)
        _ = 3 * T.card + (T.filter fun b => b.card = 4).card := by
            calc ∑ b ∈ T, b.card = ∑ b ∈ T, (3 + if b.card = 4 then 1 else 0) := sum_congr rfl fun b hb => by
                  have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).2
                  have h4 := hb4 b (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).1; split_ifs <;> omega
              _ = 3 * T.card + (T.filter fun b => b.card = 4).card := by
                  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
        _ = 19 := by rw [hT6, hn4_1]
    have hsp2 := add_sum_erase (univ : Finset (Fin 6)) (fun i => (blk6 i).1.card) (mem_univ (5 : Fin 6))
    have h5b : ∑ i ∈ (univ : Finset (Fin 6)).erase 5, (blk6 i).1.card = ∑ j : Fin 5, (blk6 j.castSucc).1.card :=
      sum_bij (fun i hi => ⟨i.val, by have := (mem_erase.mp hi).1; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.castSucc, mem_erase.mpr ⟨Fin.castSucc_ne_last j, mem_univ _⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < 5 := by have := (mem_erase.mp hi).1; have := i.isLt; omega
          have heq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl; conv_lhs => rw [heq])
    rw [h5, sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hSc6_last] at hsp
    rw [h5b] at hsp2; omega
  have hsum_load_eq : ∑ i : Fin 6, load i = ∑ v ∈ V10, need6 v + 29 := by
    have hA : ∑ i : Fin 6, (univ.filter fun v => i ∈ Sch v).card = ∑ v ∈ V10, need6 v := by
      calc ∑ i : Fin 6, (univ.filter fun v => i ∈ Sch v).card
          = ∑ v : Fin 13, (Sch v).card := by simp_rw [card_filter]; rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [← card_filter]; simp
        _ = ∑ v ∈ V10, need6 v := by
            rw [← sum_subset (subset_univ V10) fun v _ hv => by rw [hSch_card v, hneed6_out v hv]]
            exact sum_congr rfl fun v _ => hSch_card v
    dsimp only [load]; rw [sum_add_distrib, hA, hsum_b6_eq29]
  let CanLast (U : Finset (Fin 6)) (i : Fin 6) : Prop :=
    load i ≤ 7 ∨ ∃ v ∈ V10, i ∈ Sch v ∧
      ((v = s ∧ v ∈ InC0) ∨ (∃ j ∉ U, j ∈ Sch v) ∨ (dT v = 1 ∧ pen v i = 0))
  have hpeel : ∀ U : Finset (Fin 6), U.Nonempty → ∃ i ∈ U, CanLast U i := by
    intro U hUne; by_contra hstuck; dsimp only [CanLast] at hstuck; push Not at hstuck
    let H8 := univ.filter fun i : Fin 6 => load i = 8
    have hU_subH : U ⊆ H8 := fun i hiU => mem_filter.mpr ⟨mem_univ i, by
      have h1 := (hstuck i hiU).1; have h2 := hload_le8 i; dsimp only [load] at h1 h2 ⊢; omega⟩
    let X := V10.filter fun v => (Sch v ∩ U).Nonempty
    have hX_prop : ∀ v ∈ X, ¬(v = s ∧ v ∈ InC0) ∧ Sch v ⊆ U ∧ (dT v = 1 → ∀ i ∈ Sch v, pen v i = 1) := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
      have hi0S := (mem_inter.mp hi0).1; have hi0U := (mem_inter.mp hi0).2
      have hst0 := (hstuck i0 hi0U).2 v hv10 hi0S
      refine ⟨fun ⟨h1, h2⟩ => hst0.1 h1 h2, fun j hjS => by_contra fun hjU => hst0.2.1 j hjU hjS, fun hd1 j hjS => ?_⟩
      have hjU : j ∈ U := by_contra fun hjU => hst0.2.1 j hjU hjS
      have hne0 := ((hstuck j hjU).2 v hv10 hjS).2.2 hd1
      dsimp only [pen] at hne0 ⊢; rw [dif_pos ⟨hv10, hd1⟩] at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
    have hX_ge2 : 2 ≤ X.card := by
      obtain ⟨i0, hi0U⟩ := hUne
      have hload8 : load i0 = 8 := (mem_filter.mp (hU_subH hi0U)).2
      have ha2 : 2 ≤ (univ.filter fun v => i0 ∈ Sch v).card := by have := hSc6_le6 i0; dsimp only [load] at hload8; omega
      have hsubX : (univ.filter fun v => i0 ∈ Sch v) ⊆ X := fun v hv => by
        have hS := (mem_filter.mp hv).2
        have hv10 : v ∈ V10 := by
          by_contra hnot; have hc := hSch_card v; rw [hneed6_out v hnot] at hc; rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS
        exact mem_filter.mpr ⟨hv10, ⟨i0, mem_inter.mpr ⟨hS, hi0U⟩⟩⟩
      exact ha2.trans (card_le_card hsubX)
    have hkill_X_le2 : X.card ≤ 2 → False := fun hXle2 => by
      have hU_b4 : ∀ i ∈ U, (blk6 i).1.card = 4 := fun i hiU => by
        have h8 := (mem_filter.mp (hU_subH hiU)).2
        have hsubX : (univ.filter fun v => i ∈ Sch v) ⊆ X := fun v hv => by
          have hS := (mem_filter.mp hv).2
          have hv10 : v ∈ V10 := by
            by_contra hnot; have hc := hSch_card v; rw [hneed6_out v hnot] at hc; rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS
          exact mem_filter.mpr ⟨hv10, ⟨i, mem_inter.mpr ⟨hS, hiU⟩⟩⟩
        have ha_le2 : (univ.filter fun v => i ∈ Sch v).card ≤ 2 := (card_le_card hsubX).trans hXle2
        have hb6 : (Sc6 i).card = 6 := by have := hSc6_le6 i; dsimp only [load] at h8; omega
        have hlt : i.val < 5 := by
          by_contra hge; have hi5 : i = 5 := Fin.ext (by omega); have := hSc6_bounds_last.2; rw [hi5] at hb6; omega
        have hi_eq : i = (⟨i.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
        have hcard := hSc6_card_lt ⟨i.val, hlt⟩; rw [← hi_eq] at hcard; omega
      have hU_le1 : U.card ≤ 1 := by
        rw [← hn4_1]
        exact card_le_card_of_injOn (fun i => (blk6 i).1)
          (fun i hi => mem_coe.mpr (mem_filter.mpr ⟨(blk6 i).2, hU_b4 i (mem_coe.mp hi)⟩))
          (fun _ _ _ _ h => hblk6_inj (Subtype.ext h))
      have hX_sub_n1 : X ⊆ (V10.erase s).filter fun v => need6 v = 1 := fun v hvX => by
        have hv10 := (mem_filter.mp hvX).1; obtain ⟨hn, hSU, _⟩ := hX_prop v hvX
        have hpos : 0 < need6 v := by rw [← hSch_card v]; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
        have hle1 : need6 v ≤ 1 := by rw [← hSch_card v]; exact (card_le_card hSU).trans hU_le1
        have hnes : v ≠ s := fun h => by
          subst h; have hnotIn : v ∉ InC0 := fun hm => hn ⟨rfl, hm⟩
          rcases hs_drop_4 hnotIn with h4 | h0 <;> omega
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hnes, hv10⟩, by omega⟩
      have := (card_le_card hX_sub_n1).trans huniq_n1; omega
    have hlo_forb : ∀ c_lo : Fin 6, load c_lo ≤ 6 → ∀ v ∈ X, c_lo ∈ forbid6 v := fun c_lo hlo v hvX => by
      obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2
      have hi0S := (mem_inter.mp hi0).1; have hi0U := (mem_inter.mp hi0).2
      have h8 := (mem_filter.mp (hU_subH hi0U)).2
      obtain ⟨R, hi0R, hlo_notR, _, hR_cl⟩ := hcut i0 c_lo (by dsimp only [load] at h8 hlo; omega)
      rcases hR_cl i0 hi0R v hi0S c_lo hlo_notR with hS | hF
      · exfalso; have hc8 := (mem_filter.mp (hU_subH ((hX_prop v hvX).2.1 hS))).2; omega
      · exact hF
    have hX_d1_of_forb : ∀ v ∈ X, dT v ≤ 1 := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1
      have hpos : 0 < need6 v := by rw [← hSch_card v]; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
      have hle := hneed6_le v hv10; dsimp only [dT]; omega
    have hkill_5_and_lt : ∀ j : Fin 5, (∀ v ∈ X, (5 : Fin 6) ∈ forbid6 v ∧ j.castSucc ∈ forbid6 v) → False := fun j hboth => by
      have hsub : X ⊆ (blk6 5).1 ∩ H.starTri (col5 j) := fun v hvX => by
        have hv10 := (mem_filter.mp hvX).1
        have h5 := (mem_filter.mp (hboth v hvX).1).2; rw [hSc6_last] at h5
        have hj := (mem_filter.mp (hboth v hvX).2).2
        rcases (hmem_Sc6_lt v hv10 j).mp hj with hc | hb
        · exact mem_inter.mpr ⟨h5, hc ▸ H.hcol_mem v (mem_erase.mp (mem_sdiff.mp hv10).1).1⟩
        · exfalso
          have hne : (blk6 5).1 ≠ (blk6 j.castSucc).1 := fun h => Fin.castSucc_ne_last j (hblk6_inj (Subtype.ext h)).symm
          have h2 : 2 ≤ dT v := by
            have hsub2 : ({(blk6 5).1, (blk6 j.castSucc).1} : Finset Block13) ⊆ T.filter fun b => v ∈ b := fun b hb' => by
              rcases mem_insert.mp hb' with rfl | hb2; exact mem_filter.mpr ⟨(blk6 5).2, h5⟩
              rw [mem_singleton.mp hb2]; exact mem_filter.mpr ⟨(blk6 j.castSucc).2, hb⟩
            have hc := card_le_card hsub2; rwa [card_pair hne] at hc
          have := hX_d1_of_forb v hvX; omega
      have hne_bs : (blk6 5).1 ≠ H.starTri (col5 j) := fun h => (mem_filter.mp (hT_sub (blk6 5).2)).2 (h ▸ H.hstar_v0 (col5 j))
      have hle1 := (card_le_card hsub).trans (hlin (blk6 5).1 (mem_filter.mp (mem_filter.mp (hT_sub (blk6 5).2)).1).1
        (H.starTri (col5 j)) (mem_filter.mp (H.hstar_mem (col5 j))).1 hne_bs)
      omega
    have hkill_two_lt : ∀ (ja jb : Fin 5), ja ≠ jb → (∀ v ∈ X, ja.castSucc ∈ forbid6 v ∧ jb.castSucc ∈ forbid6 v) → False := fun ja jb hjab hboth => by
      have hX_sub2 : X ⊆ (H.starTri (col5 ja) ∩ (blk6 jb.castSucc).1) ∪ (H.starTri (col5 jb) ∩ (blk6 ja.castSucc).1) := fun v hvX => by
        have hv10 := (mem_filter.mp hvX).1; have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
        have hfa := (mem_filter.mp (hboth v hvX).1).2; have hfb := (mem_filter.mp (hboth v hvX).2).2
        rcases (hmem_Sc6_lt v hv10 ja).mp hfa with hca | hba
        · rcases (hmem_Sc6_lt v hv10 jb).mp hfb with hcb | hbb
          · exact absurd (hcol5_inj (hca.symm.trans hcb)) hjab
          · exact mem_union_left _ (mem_inter.mpr ⟨hca ▸ H.hcol_mem v hvne, hbb⟩)
        · rcases (hmem_Sc6_lt v hv10 jb).mp hfb with hcb | hbb
          · exact mem_union_right _ (mem_inter.mpr ⟨hcb ▸ H.hcol_mem v hvne, hba⟩)
          · exfalso
            have hne_blk : (blk6 ja.castSucc).1 ≠ (blk6 jb.castSucc).1 := fun h => hjab (Fin.castSucc_injective 5 (hblk6_inj (Subtype.ext h)))
            have h2 : 2 ≤ dT v := by
              have hsub : ({(blk6 ja.castSucc).1, (blk6 jb.castSucc).1} : Finset Block13) ⊆ T.filter fun b => v ∈ b := fun x hx => by
                rcases mem_insert.mp hx with rfl | h2; exact mem_filter.mpr ⟨(blk6 ja.castSucc).2, hba⟩
                rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨(blk6 jb.castSucc).2, hbb⟩
              have hc := card_le_card hsub; rwa [card_pair hne_blk] at hc
            have := hX_d1_of_forb v hvX; omega
      have h1 := hlin _ (mem_filter.mp (H.hstar_mem (col5 ja))).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (blk6 jb.castSucc).2)).1).1
        (fun h => (mem_filter.mp (hT_sub (blk6 jb.castSucc).2)).2 (h ▸ H.hstar_v0 _))
      have h2 := hlin _ (mem_filter.mp (H.hstar_mem (col5 jb))).1 _ (mem_filter.mp (mem_filter.mp (hT_sub (blk6 ja.castSucc).2)).1).1
        (fun h => (mem_filter.mp (hT_sub (blk6 ja.castSucc).2)).2 (h ▸ H.hstar_v0 _))
      exact hkill_X_le2 ((card_le_card hX_sub2).trans ((card_union_le _ _).trans (by omega)))
    have hkill_forb5 : (∀ v ∈ X, (5 : Fin 6) ∈ forbid6 v) → False := fun h5 => by
      have hX_sub5 : X ⊆ V10.filter fun v => v ∈ (blk6 5).1 := fun v hvX => by
        have hm := (mem_filter.mp (h5 v hvX)).2; rw [hSc6_last] at hm; exact mem_filter.mpr ⟨(mem_filter.mp hvX).1, hm⟩
      by_cases h3 : (blk6 5).1.card = 3
      · have h2c : (V10.filter fun v => v ∈ (blk6 5).1).card = 2 := by
          have := hSc_split 5; rw [hSc6_last, h3] at this; omega
        exact hkill_X_le2 ((card_le_card hX_sub5).trans (by omega))
      · have h4 : (blk6 5).1.card = 4 := by
          have h3' := hSc6_bounds_last.1; have h4' := hSc6_bounds_last.2; rw [hSc6_last] at h3' h4'; omega
        have hX_sub_q4 : X ⊆ (V10.erase s).filter fun v => q4 v = 1 ∧ 0 < need6 v := fun v hvX => by
          have hv10 := (mem_filter.mp hvX).1; have hvb := (mem_filter.mp (hX_sub5 hvX)).2
          have hpos : 0 < need6 v := by rw [← hSch_card v]; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
          have hd1 : dT v ≤ 1 := hX_d1_of_forb v hvX
          have hq1 : q4 v = 1 := by
            have hge1 : 1 ≤ q4 v := card_pos.mpr ⟨(blk6 5).1, mem_filter.mpr ⟨mem_filter.mpr ⟨(blk6 5).2, h4⟩, hvb⟩⟩
            have hle1 : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
            omega
          have hnes : v ≠ s := fun h => by
            subst h
            have hnotIn : v ∉ InC0 := fun hm => (hX_prop v hvX).1 ⟨rfl, hm⟩
            rcases hs_drop_4 hnotIn with h4n | h0n
            · have hle := hneed6_le v hv10; have hge1 : 1 ≤ dT v := card_pos.mpr ⟨(blk6 5).1, mem_filter.mpr ⟨(blk6 5).2, hvb⟩⟩
              dsimp only [dT] at hge1; omega
            · omega
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hnes, hv10⟩, hq1, hpos⟩
        have := (card_le_card hX_sub_q4).trans huniq_q4; omega
    have hsum_n6' : ∑ v ∈ V10, need6 v ≤ 13 ∨
        (∑ v ∈ V10, need6 v = 14 ∧ P.card = 6 ∧ ∀ v ∈ P, 2 ≤ need6 v ∧ q4 v = 0) := hsum_n6
    have hsum_load_le43 : ∑ i : Fin 6, load i ≤ 43 := by rcases hsum_n6' with h13 | ⟨h14, _, _⟩ <;> omega
    have hH8_le3 : H8.card ≤ 3 := by
      by_contra hgt
      have hsum_H : ∑ i ∈ H8, load i = 8 * H8.card := by
        calc ∑ i ∈ H8, load i = ∑ _i ∈ H8, 8 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 8 * H8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsp := sum_sdiff (subset_univ H8) (f := load)
      have hsd := card_sdiff_of_subset (subset_univ H8); rw [card_univ, Fintype.card_fin] at hsd
      have hH8_le6 : H8.card ≤ 6 := (card_le_card (subset_univ H8)).trans (by rw [card_univ, Fintype.card_fin])
      have hR_le11 : ∑ i ∈ univ \ H8, load i ≤ 11 := by omega
      have hH_cases : H8.card = 4 ∨ H8.card = 5 := by
        by_cases h6 : H8.card = 6; omega; omega
      rcases hH_cases with hH4 | hH5
      · have hR2 : (univ \ H8).card = 2 := by omega
        obtain ⟨c_a, c_b, hcab, hR_eq⟩ := card_eq_two.mp hR2
        have hsum2 : load c_a + load c_b ≤ 11 := by
          have := hR_le11; rw [hR_eq, sum_pair hcab] at this; exact this
        by_cases ha5 : c_a = 5
        · subst ha5
          have hltb : c_b.val < 5 := by have := c_b.isLt; omega
          set jb : Fin 5 := ⟨c_b.val, hltb⟩; have hcb : c_b = jb.castSucc := Fin.ext rfl
          have hge5 : 5 ≤ load c_b := by have := (hSc6_bounds_lt jb).1; dsimp only [load]; rw [hcb]; omega
          exact hkill_forb5 (hlo_forb 5 (by omega))
        · by_cases hb5 : c_b = 5
          · subst hb5
            have hlta : c_a.val < 5 := by have := c_a.isLt; omega
            set ja : Fin 5 := ⟨c_a.val, hlta⟩; have hca : c_a = ja.castSucc := Fin.ext rfl
            have hge5 : 5 ≤ load c_a := by have := (hSc6_bounds_lt ja).1; dsimp only [load]; rw [hca]; omega
            exact hkill_forb5 (hlo_forb 5 (by omega))
          · set ja : Fin 5 := ⟨c_a.val, by have := c_a.isLt; omega⟩
            set jb : Fin 5 := ⟨c_b.val, by have := c_b.isLt; omega⟩
            have hca : c_a = ja.castSucc := Fin.ext rfl; have hcb : c_b = jb.castSucc := Fin.ext rfl
            have hge5a : 5 ≤ load c_a := by have := (hSc6_bounds_lt ja).1; dsimp only [load]; rw [hca]; omega
            have hge5b : 5 ≤ load c_b := by have := (hSc6_bounds_lt jb).1; dsimp only [load]; rw [hcb]; omega
            exact hkill_two_lt ja jb (fun h => hcab (by rw [hca, hcb, h])) fun v hvX =>
              ⟨hca ▸ hlo_forb c_a (by omega) v hvX, hcb ▸ hlo_forb c_b (by omega) v hvX⟩
      · have hR1 : (univ \ H8).card = 1 := by omega
        obtain ⟨c_a, hR_eq⟩ := card_eq_one.mp hR1
        have hR_le3 : ∑ i ∈ univ \ H8, load i ≤ 3 := by omega
        have hle3 : load c_a ≤ 3 := by have := hR_le3; rw [hR_eq, sum_singleton] at this; omega
        have hca5 : c_a = 5 := by
          by_contra hne5
          have hlt : c_a.val < 5 := by have := c_a.isLt; omega
          have heq : c_a = (⟨c_a.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
          have := (hSc6_bounds_lt ⟨c_a.val, hlt⟩).1; dsimp only [load] at hle3; rw [heq] at hle3; omega
        subst hca5; exact hkill_forb5 (hlo_forb 5 (by omega))
    have hX_nes_dT1 : ∀ v ∈ X, v ≠ s ∧ dT v = 1 := fun v hvX => by
      have hv10 := (mem_filter.mp hvX).1; obtain ⟨hn, hSU, _⟩ := hX_prop v hvX
      have hpos : 0 < need6 v := by rw [← hSch_card v]; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvX).2; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
      have hle3 : need6 v ≤ 3 := by rw [← hSch_card v]; exact (card_le_card (hSU.trans hU_subH)).trans hH8_le3
      have hnes : v ≠ s := fun h => by
        subst h; have hnotIn : v ∉ InC0 := fun hm => hn ⟨rfl, hm⟩
        rcases hs_drop_4 hnotIn with h4 | h0 <;> omega
      have hd1 : dT v = 1 := by
        have hle1 := hX_d1_of_forb v hvX
        by_contra hne1
        have hd0 : dT v = 0 := by omega
        rcases hd0_n6 v hv10 hpos hd0 with ⟨hvs, _⟩ | h4
        · exact hnes hvs
        · omega
      exact ⟨hnes, hd1⟩
    obtain ⟨vx0, hvx0⟩ := card_pos.mp (by omega : 0 < X.card)
    have hH8_3 : H8.card = 3 := by
      have hv10 := (mem_filter.mp hvx0).1; obtain ⟨hnes, hd1⟩ := hX_nes_dT1 vx0 hvx0
      have hpos_dT : 0 < (T.filter fun b => vx0 ∈ b).card := by dsimp only [dT] at hd1; omega
      set Bv := (card_pos.mp hpos_dT).choose
      have hBv_mem := (card_pos.mp hpos_dT).choose_spec
      have hBvT := (mem_filter.mp hBv_mem).1; have hvBv := (mem_filter.mp hBv_mem).2
      have hBv_uniq : ∀ t ∈ T, vx0 ∈ t → t = Bv := fun t htT hvt => by
        by_contra hne
        have h2 : 2 ≤ dT vx0 := by
          have hsub : ({t, Bv} : Finset Block13) ⊆ T.filter fun b => vx0 ∈ b := fun x hx => by
            rcases mem_insert.mp hx with rfl | h2; exact mem_filter.mpr ⟨htT, hvt⟩; rw [mem_singleton.mp h2]; exact hBv_mem
          have hc := card_le_card hsub; rwa [card_pair hne] at hc
        omega
      have hBv_dj : ∀ i ∈ Sch vx0, Disjoint Bv (Sc6 i) := fun i hiS => by
        have hp1 := (hX_prop vx0 hvx0).2.2 hd1 i hiS
        dsimp only [pen] at hp1; rw [dif_pos ⟨hv10, hd1⟩] at hp1
        by_contra hnot; rw [if_neg hnot] at hp1; omega
      let Hit5 : Finset (Fin 6) := univ.filter fun i => ∃ h : i.val < 5, col5 ⟨i.val, h⟩ ∈ (H.hit Bv).erase (H.colOf vx0)
      have hHit5_subH : Hit5 ⊆ H8 := fun j hjH => by
        obtain ⟨_, hlt, hmem⟩ := mem_filter.mp hjH
        set j5 : Fin 5 := ⟨j.val, hlt⟩; have hj_eq : j = j5.castSucc := Fin.ext rfl
        have hj_ne_v : col5 j5 ≠ H.colOf vx0 := (mem_erase.mp hmem).1
        have hj_hit : col5 j5 ∈ H.hit Bv := (mem_erase.mp hmem).2
        have hne_Bv : (blk6 j).1 ≠ Bv := fun heq => (mem_sdiff.mp (hblk6_av j5)).2 (by rw [← hj_eq, heq]; exact hj_hit)
        have hj_notF : j ∉ forbid6 vx0 := fun hF => by
          rcases (hmem_Sc6_lt vx0 hv10 j5).mp (hj_eq ▸ (mem_filter.mp hF).2) with hc | hb
          · exact hj_ne_v hc.symm
          · exact hne_Bv (hBv_uniq (blk6 j).1 (blk6 j).2 (hj_eq.symm ▸ hb))
        have hnotdj : ¬ Disjoint Bv (Sc6 j) := by
          obtain ⟨w, hwB, hwc⟩ := mem_image.mp hj_hit
          have hwne : w ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hwB)
          rw [not_disjoint_iff]
          exact ⟨w, hwB, by rw [hj_eq, hSc6_lt]; exact mem_union_left _ (mem_erase.mpr ⟨hwne, hwc ▸ H.hcol_mem w hwne⟩)⟩
        have hpen0 : pen vx0 j = 0 := by dsimp only [pen]; rw [dif_pos ⟨hv10, hd1⟩, if_neg hnotdj]
        have hj_notS : j ∉ Sch vx0 := fun hjS => hnotdj (hBv_dj j hjS)
        obtain ⟨i0, hi0⟩ := (mem_filter.mp hvx0).2
        have hi0S := (mem_inter.mp hi0).1; have hi08 : load i0 = 8 := (mem_filter.mp (hU_subH (mem_inter.mp hi0).2)).2
        have hp_i0 : pen vx0 i0 = 1 := (hX_prop vx0 hvx0).2.2 hd1 i0 hi0S
        have hge8 : 8 ≤ load j := by
          have hle := lex_swap_load_le forbid6 need6 (fun c => (Sc6 c).card) pen Sch
            hSch_card hSch_disj hcut hmin2 vx0 i0 j hi0S hj_notS hj_notF (by omega)
          dsimp only [load] at hi08 ⊢; omega
        exact mem_filter.mpr ⟨mem_univ j, by have := hload_le8 j; omega⟩
      have hHit5_card : Hit5.card = Bv.card - 2 := by
        have hhit_card := H.hit_card_eq hlin Bv (hT_sub hBvT)
        have hc0_in : c0 ∈ (H.hit Bv).erase (H.colOf vx0) := mem_erase.mpr ⟨(hcol_V10_ne vx0 hv10).symm, hC2 Bv hBvT⟩
        have hv_in : H.colOf vx0 ∈ H.hit Bv := mem_image.mpr ⟨vx0, hvBv, rfl⟩
        have h2c : (((H.hit Bv).erase (H.colOf vx0)).erase c0).card = Bv.card - 2 := by
          rw [card_erase_of_mem hc0_in, card_erase_of_mem hv_in, hhit_card]; omega
        rw [← h2c]
        refine card_bij (fun i hi => col5 ⟨i.val, (mem_filter.mp hi).2.choose⟩)
          (fun i hi => mem_erase.mpr ⟨hcol5_ne _, (mem_filter.mp hi).2.choose_spec⟩)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val (hcol5_inj heq)))
          (fun c hc => by
            obtain ⟨j, rfl⟩ := hcol5_surj c (mem_erase.mp hc).1
            exact ⟨j.castSucc, mem_filter.mpr ⟨mem_univ _, j.isLt, (mem_erase.mp hc).2⟩, rfl⟩)
      have hdj_SH : Disjoint (Sch vx0) Hit5 := disjoint_right.mpr fun i hiH hiS => by
        obtain ⟨_, hlt, hmem⟩ := mem_filter.mp hiH
        set j5 : Fin 5 := ⟨i.val, hlt⟩; have hi_eq : i = j5.castSucc := Fin.ext rfl
        obtain ⟨w, hwB, hwc⟩ := mem_image.mp (mem_erase.mp hmem).2
        have hwne : w ≠ H.v0 := fun h => (mem_filter.mp (hT_sub hBvT)).2 (h ▸ hwB)
        exact disjoint_left.mp (hBv_dj i hiS) hwB
          (by rw [hi_eq, hSc6_lt]; exact mem_union_left _ (mem_erase.mpr ⟨hwne, hwc ▸ H.hcol_mem w hwne⟩))
      have hq4_eq : q4 vx0 = if Bv.card = 4 then 1 else 0 := by
        dsimp only [q4]
        by_cases h4 : Bv.card = 4
        · rw [if_pos h4]
          have : ((T.filter fun b => b.card = 4).filter fun b => vx0 ∈ b) = {Bv} :=
            eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hBvT, h4⟩, hvBv⟩,
              fun t ht => hBv_uniq t (mem_filter.mp (mem_filter.mp ht).1).1 (mem_filter.mp ht).2⟩
          rw [this, card_singleton]
        · rw [if_neg h4]; refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht hvt => h4 (hBv_uniq t (mem_filter.mp ht).1 hvt ▸ (mem_filter.mp ht).2))
      have h34 : 3 ≤ Bv.card ∧ Bv.card ≤ 4 := ⟨(mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).2,
        hb4 Bv (mem_filter.mp (mem_filter.mp (hT_sub hBvT)).1).1⟩
      have hpos : 0 < need6 vx0 := by rw [← hSch_card vx0]; obtain ⟨i0, hi0⟩ := (mem_filter.mp hvx0).2; exact card_pos.mpr ⟨i0, (mem_inter.mp hi0).1⟩
      have hle_H8 := card_le_card (union_subset ((hX_prop vx0 hvx0).2.1.trans hU_subH) hHit5_subH)
      rw [card_union_of_disjoint hdj_SH, hSch_card vx0, hHit5_card] at hle_H8
      rcases hd1_n6 vx0 hv10 hpos hnes hd1 with ⟨hq0, hn2⟩ | ⟨hq1, hn1⟩
      · dsimp only [q4] at hq4_eq; split_ifs at hq4_eq <;> omega
      · dsimp only [q4] at hq4_eq; split_ifs at hq4_eq <;> omega
    let Lo := (univ \ H8).filter fun i => load i ≤ 6
    by_cases hLo2 : 2 ≤ Lo.card
    · obtain ⟨c_a, hc_a, c_b, hc_b, hcab⟩ := one_lt_card.mp (by omega : 1 < Lo.card)
      have hlo_a := (mem_filter.mp hc_a).2; have hlo_b := (mem_filter.mp hc_b).2
      by_cases ha5 : c_a = 5
      · subst ha5; exact hkill_forb5 (hlo_forb 5 hlo_a)
      · by_cases hb5 : c_b = 5
        · subst hb5; exact hkill_forb5 (hlo_forb 5 hlo_b)
        · set ja : Fin 5 := ⟨c_a.val, by have := c_a.isLt; omega⟩
          set jb : Fin 5 := ⟨c_b.val, by have := c_b.isLt; omega⟩
          have hca : c_a = ja.castSucc := Fin.ext rfl; have hcb : c_b = jb.castSucc := Fin.ext rfl
          exact hkill_two_lt ja jb (fun h => hcab (by rw [hca, hcb, h])) fun v hvX =>
            ⟨hca ▸ hlo_forb c_a hlo_a v hvX, hcb ▸ hlo_forb c_b hlo_b v hvX⟩
    · have hsum_H : ∑ i ∈ H8, load i = 24 := by
        calc ∑ i ∈ H8, load i = ∑ _i ∈ H8, 8 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
          _ = 24 := by rw [sum_const, smul_eq_mul, hH8_3]
      have hsp := sum_sdiff (subset_univ H8) (f := load)
      have hsd := card_sdiff_of_subset (subset_univ H8); rw [card_univ, Fintype.card_fin, hH8_3] at hsd
      have hR_le19 : ∑ i ∈ univ \ H8, load i ≤ 19 := by omega
      have hLo_pos : 1 ≤ Lo.card := by
        by_contra h0
        have hge21 : 21 ≤ ∑ i ∈ univ \ H8, load i := by
          calc 21 = ∑ _i ∈ univ \ H8, 7 := by rw [sum_const, smul_eq_mul, hsd]
            _ ≤ ∑ i ∈ univ \ H8, load i := sum_le_sum fun i hi => by
                by_contra hlt7
                have hm : i ∈ Lo := mem_filter.mpr ⟨hi, by omega⟩
                have := card_pos.mpr ⟨i, hm⟩; omega
        omega
      have hLo1 : Lo.card = 1 := by omega
      obtain ⟨c_lo, hclo_eq⟩ := card_eq_one.mp hLo1
      have hclo_mem : c_lo ∈ univ \ H8 := (mem_filter.mp (hclo_eq ▸ mem_singleton_self c_lo)).1
      have hge14 : 14 ≤ ∑ i ∈ (univ \ H8).erase c_lo, load i := by
        calc 14 = ∑ _i ∈ (univ \ H8).erase c_lo, 7 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hclo_mem, hsd]
          _ ≤ ∑ i ∈ (univ \ H8).erase c_lo, load i := sum_le_sum fun i hi => by
              by_contra hlt7
              have hm : i ∈ Lo := mem_filter.mpr ⟨mem_of_mem_erase hi, by omega⟩
              rw [hclo_eq, mem_singleton] at hm; exact (mem_erase.mp hi).1 hm
      have hsp2 := add_sum_erase (univ \ H8) load hclo_mem
      by_cases hclo5 : c_lo = 5
      · subst hclo5; exact hkill_forb5 (hlo_forb 5 (by omega))
      ·
        have hlt : c_lo.val < 5 := by have := c_lo.isLt; omega
        have hclo_j : c_lo = (⟨c_lo.val, hlt⟩ : Fin 5).castSucc := Fin.ext rfl
        have hge5 : 5 ≤ (Sc6 c_lo).card := by rw [hclo_j]; exact (hSc6_bounds_lt ⟨c_lo.val, hlt⟩).1
        have hload_ge5 : 5 ≤ load c_lo := by dsimp only [load]; omega
        rcases hsum_n6' with h13 | ⟨h14, hP6, hP_n2⟩
        · have hR_le18 : ∑ i ∈ univ \ H8, load i ≤ 18 := by omega
          omega
        ·
          have hlo5 : load c_lo = 5 := by omega
          have ha0 : (univ.filter fun v => c_lo ∈ Sch v).card = 0 := by dsimp only [load] at hlo5; omega
          have hb5 : (Sc6 c_lo).card = 5 := by dsimp only [load] at hlo5; omega
          have hP_sub : P ⊆ V10.filter fun v => v ∈ Sc6 c_lo := fun v hvP => by
            have hv10 := (mem_filter.mp hvP).1
            have hn2 := (hP_n2 v hvP).1
            obtain ⟨i, hiS⟩ := card_pos.mp (by rw [hSch_card v]; omega)
            have hi_ne : i ≠ c_lo := fun h => by
              have hpos : 0 < (univ.filter fun u => c_lo ∈ Sch u).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h ▸ hiS⟩⟩
              omega
            have hi_ge7 : 7 ≤ load i := by
              by_cases hiH : i ∈ H8
              · have := (mem_filter.mp hiH).2; omega
              · by_contra hlt7
                have hm : i ∈ Lo := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hiH⟩, by omega⟩
                rw [hclo_eq, mem_singleton] at hm; exact hi_ne hm
            obtain ⟨R, hiR, hlo_nR, _, hR_cl⟩ := hcut i c_lo (by dsimp only [load] at hi_ge7 hlo5; omega)
            rcases hR_cl i hiR v hiS c_lo hlo_nR with hS | hF
            · exfalso
              have hpos : 0 < (univ.filter fun u => c_lo ∈ Sch u).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
              omega
            · exact mem_filter.mpr ⟨hv10, (mem_filter.mp hF).2⟩
          have h4 := hSc_split c_lo
          have h6le4 := card_le_card hP_sub; omega
  obtain ⟨ord6, hord6⟩ := exists_peel_order CanLast hpeel
  let Sfull7 (c : Fin 7) : Block13 :=
    if h : c = c0.castSucc then H.starTri c0
    else
      let i := (hcol6_surj c h).choose
      if hlt : i.val < 5 then insert H.v0 (Sc6 i) else Sc6 5
  have hSfull7_c0 : Sfull7 c0.castSucc = H.starTri c0 := by dsimp only [Sfull7]; rw [dif_pos rfl]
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
  let ord7 (t : Fin 7) : Fin 7 :=
    if h : t.val < 6 then col6 (ord6 ⟨t.val, h⟩) else c0.castSucc
  have hord7_inj : Function.Injective ord7 := fun t₁ t₂ h => by
    dsimp only [ord7] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (ord6.injective (hcol6_inj h)))
    · exact absurd h (hcol6_ne _)
    · exact absurd h.symm (hcol6_ne _)
    · exact Fin.ext (by omega)
  let A7 (t : Fin 7) : Block13 :=
    if h : t.val < 6 then V10.filter fun v => ord6 ⟨t.val, h⟩ ∈ Sch v else InC0
  have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
    by_cases hv10 : v ∈ V10
    · rw [hneed7_eq v hv10]
      let S_pre : Finset (Fin 7) := (Sch v).image fun i => (ord6.symm i).castSucc
      have hnot6 : (6 : Fin 7) ∉ S_pre := fun hm => by
        obtain ⟨i, _, hi⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last (ord6.symm i) hi
      have hc_pre : S_pre.card = need6 v := by
        rw [card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h)), hSch_card v]
      have hsub_pre : S_pre ⊆ univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
        obtain ⟨i, hiS, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [A7]; rw [dif_pos (show ((ord6.symm i).castSucc : Fin 7).val < 6 from (ord6.symm i).isLt)]
        have heq : (⟨((ord6.symm i).castSucc : Fin 7).val, (ord6.symm i).isLt⟩ : Fin 6) = ord6.symm i := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv10, hiS⟩
      by_cases hvIn : v ∈ InC0
      · rw [if_pos hvIn]
        have h6m : (6 : Fin 7) ∈ univ.filter fun t : Fin 7 => v ∈ A7 t :=
          mem_filter.mpr ⟨mem_univ _, by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvIn⟩
        have hle := card_le_card (insert_subset h6m hsub_pre)
        rw [card_insert_of_notMem hnot6, hc_pre] at hle; omega
      · rw [if_neg hvIn, zero_add, ← hc_pre]; exact card_le_card hsub_pre
    · rw [hneed7_out v hv10]; exact Nat.zero_le _
  have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧
      A7 t = univ.image g ∧
      ∀ j : Fin r, j.val + 1 +
          min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
              (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.val < t'.val ∧ g j ∈ A7 t').card) ≤
        ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
    intro t
    by_cases ht6 : t.val < 6
    · set t' : Fin 6 := ⟨t.val, ht6⟩
      set i : Fin 6 := ord6 t'
      have hA_eq : A7 t = V10.filter fun v => i ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht6]
      have hord_eq : ord7 t = col6 i := by dsimp only [ord7]; rw [dif_pos ht6]
      have hA_card : (A7 t).card = (univ.filter fun v => i ∈ Sch v).card := by
        rw [hA_eq]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hS => ⟨by
          by_contra hnot; have hc := hSch_card v; rw [hneed6_out v hnot] at hc; rw [card_eq_zero.mp hc] at hS; exact notMem_empty _ hS, hS⟩⟩
      let fut (v : Fin 13) : ℕ := (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card
      let avail_cnt (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
      let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1 - fut v)
      have hbase : ∀ v ∈ A7 t, 7 - (Sc6 i).card ≤ sc v ∧
          ((v = s ∧ v ∈ InC0) ∨ (∃ j ∉ (univ.filter fun c : Fin 6 => (ord6.symm c).val ≤ t'.val), j ∈ Sch v) ∨ (dT v = 1 ∧ pen v i = 0) →
            8 - (Sc6 i).card ≤ sc v) := fun v hv => by
        have hv10 := (mem_filter.mp (hA_eq ▸ hv)).1; have hiS := (mem_filter.mp (hA_eq ▸ hv)).2
        have hvne : v ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hv10).1).1
        have hpos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i, hiS⟩
        have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
        dsimp only [dT, q4] at hd2
        have hbase_v := hbase_sc v hv10 hpos
        have hn7 := hneed7_eq v hv10
        have hfut_le : fut v + 1 ≤ need7 v := by
          have hsub : insert t (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'') ⊆
              (if v ∈ InC0 then {(6 : Fin 7)} else ∅) ∪ ((Sch v).image fun c => (ord6.symm c).castSucc) := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx2
            · refine mem_union_right _ (mem_image.mpr ⟨i, hiS, Fin.ext ?_⟩)
              simp only [Fin.val_castSucc]; dsimp only [i]; rw [Equiv.symm_apply_apply]
            · have hxA := (mem_filter.mp hx2).2.2
              by_cases hx6 : x.val < 6
              · dsimp only [A7] at hxA; rw [dif_pos hx6] at hxA
                refine mem_union_right _ (mem_image.mpr ⟨ord6 ⟨x.val, hx6⟩, (mem_filter.mp hxA).2, Fin.ext ?_⟩)
                simp only [Fin.val_castSucc, Equiv.symm_apply_apply]
              · have hx_eq6 : x = 6 := Fin.ext (by omega)
                dsimp only [A7] at hxA; rw [dif_neg hx6] at hxA
                rw [hx_eq6, if_pos hxA]; exact mem_union_left _ (mem_singleton_self _)
          have hnt : t ∉ univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := fun h => by have := (mem_filter.mp h).2.1; omega
          have hdj : Disjoint (if v ∈ InC0 then {(6 : Fin 7)} else ∅) ((Sch v).image fun c => (ord6.symm c).castSucc) := by
            split_ifs
            · exact disjoint_singleton_left.mpr fun hm => by obtain ⟨c, _, hc⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hc
            · exact disjoint_empty_left _
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hnt, card_union_of_disjoint hdj,
            card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h)), hSch_card v] at hle
          by_cases hvIn : v ∈ InC0
          · rw [if_pos hvIn, card_singleton] at hle; rw [if_pos hvIn] at hn7; dsimp only [fut]; omega
          · rw [if_neg hvIn, card_empty, zero_add] at hle; rw [if_neg hvIn, zero_add] at hn7; dsimp only [fut]; omega
        have hav_base : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + (Sc6 i).card := by
          dsimp only [avail_cnt]; rw [hord_eq]
          by_cases hlt : i.val < 5
          · set j5 : Fin 5 := ⟨i.val, hlt⟩; have hi_eq : i = j5.castSucc := Fin.ext rfl
            rw [hi_eq, hSfull7_lt]
            have hv0_not : H.v0 ∉ Sc6 j5.castSucc := fun h => by
              rw [hSc6_lt] at h; rcases mem_union.mp h with h1 | h2
              · exact (mem_erase.mp h1).1 rfl
              · exact (mem_filter.mp (hT_sub (blk6 _).2)).2 h2
            have hvnotS : v ∉ insert H.v0 (Sc6 j5.castSucc) := fun h => by
              rcases mem_insert.mp h with rfl | h2; exact hvne rfl; exact hSch_notSc v i hiS (hi_eq.symm ▸ h2)
            have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc6 j5.castSucc)) v hvne hvnotS
            rw [erase_insert hv0_not] at hlb; omega
          · have hi5 : i = 5 := Fin.ext (by omega); rw [hi5, hcol6_last, hSfull7_last]
            exact avail_lb_no_v0 hlin (Sc6 5) v (hi5 ▸ hSch_notSc v i hiS)
        have hfut_inC0 : v ∈ InC0 → 1 ≤ fut v := fun hvIn =>
          card_pos.mpr ⟨(6 : Fin 7), mem_filter.mpr ⟨mem_univ _, by omega, by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvIn⟩⟩
        constructor
        · dsimp only [sc]; by_cases hvIn : v ∈ InC0
          · have := hfut_inC0 hvIn; rw [if_pos hvIn] at hbase_v hn7; split_ifs at hbase_v <;> omega
          · rw [if_neg hvIn] at hbase_v hn7; omega
        · rintro (⟨hvs, hvIn⟩ | ⟨j, hjU, hjS⟩ | ⟨hd1_eq, hp0⟩)
          · have := hfut_inC0 hvIn; dsimp only [sc]; rw [if_pos hvIn, if_pos hvs] at hbase_v; rw [if_pos hvIn] at hn7; omega
          · have hgt : t.val < ((ord6.symm j).castSucc : Fin 7).val := by
              have hnotle : ¬ ((ord6.symm j).val ≤ t'.val) := fun h => hjU (mem_filter.mpr ⟨mem_univ j, h⟩)
              have ht'_eq : t'.val = t.val := rfl; simp only [Fin.val_castSucc]; omega
            have hj_mem : (ord6.symm j).castSucc ∈ univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := by
              refine mem_filter.mpr ⟨mem_univ _, hgt, ?_⟩
              dsimp only [A7]; rw [dif_pos (show ((ord6.symm j).castSucc : Fin 7).val < 6 from (ord6.symm j).isLt)]
              have heq : (⟨((ord6.symm j).castSucc : Fin 7).val, (ord6.symm j).isLt⟩ : Fin 6) = ord6.symm j := Fin.ext rfl
              rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv10, hjS⟩
            by_cases hvIn : v ∈ InC0
            · have h2fut : 2 ≤ fut v := by
                have hsub : ({(6 : Fin 7), (ord6.symm j).castSucc} : Finset (Fin 7)) ⊆
                    univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' :=
                  insert_subset (mem_filter.mpr ⟨mem_univ _, by omega, by dsimp only [A7]; rw [dif_neg (by decide)]; exact hvIn⟩)
                    (singleton_subset_iff.mpr hj_mem)
                have hc := card_le_card hsub
                rwa [card_pair (show (6 : Fin 7) ≠ (ord6.symm j).castSucc from (Fin.castSucc_ne_last _).symm)] at hc
              dsimp only [sc]; rw [if_pos hvIn] at hbase_v hn7; split_ifs at hbase_v <;> omega
            · have h1fut : 1 ≤ fut v := card_pos.mpr ⟨_, hj_mem⟩
              dsimp only [sc]; rw [if_neg hvIn] at hbase_v hn7; omega
          · have hpos_dT : 0 < (T.filter fun b => v ∈ b).card := by dsimp only [dT] at hd1_eq; omega
            set Bv := (card_pos.mp hpos_dT).choose
            have hBv_mem := (card_pos.mp hpos_dT).choose_spec
            have hBvT := (mem_filter.mp hBv_mem).1; have hvBv := (mem_filter.mp hBv_mem).2
            have hnotdj : ¬ Disjoint Bv (Sc6 i) := by
              dsimp only [pen] at hp0; rw [dif_pos ⟨hv10, hd1_eq⟩] at hp0
              intro hdj; rw [if_pos hdj] at hp0; omega
            have hBvL3 := (mem_filter.mp (hT_sub hBvT)).1
            have hav_hit : (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ avail_cnt v + (Sc6 i).card := by
              dsimp only [avail_cnt]; rw [hord_eq]
              by_cases hlt : i.val < 5
              · set j5 : Fin 5 := ⟨i.val, hlt⟩; have hi_eq : i = j5.castSucc := Fin.ext rfl
                rw [hi_eq, hSfull7_lt]
                have hv0_not : H.v0 ∉ Sc6 j5.castSucc := fun h => by
                  rw [hSc6_lt] at h; rcases mem_union.mp h with h1 | h2
                  · exact (mem_erase.mp h1).1 rfl
                  · exact (mem_filter.mp (hT_sub (blk6 _).2)).2 h2
                have hvnotS : v ∉ insert H.v0 (Sc6 j5.castSucc) := fun h => by
                  rcases mem_insert.mp h with rfl | h2; exact hvne rfl; exact hSch_notSc v i hiS (hi_eq.symm ▸ h2)
                obtain ⟨z, hzBv, hzSc⟩ := not_disjoint_iff.mp (hi_eq ▸ hnotdj)
                have hlb := H.avail_lb_v0_hit hlin (insert H.v0 (Sc6 j5.castSucc)) v hvne hvnotS
                  Bv hBvL3 hvBv z hzBv (by rw [erase_insert hv0_not]; exact hzSc)
                rw [erase_insert hv0_not] at hlb; omega
              · have hi5 : i = 5 := Fin.ext (by omega); rw [hi5, hcol6_last, hSfull7_last]
                exact avail_lb_no_v0_hit hlin (Sc6 5) Bv (mem_filter.mp hBvL3).1 (mem_filter.mp hBvL3).2 v
                  (hi5 ▸ hSch_notSc v i hiS) hvBv
                  (not_disjoint_iff.mp (hi5 ▸ hnotdj) |> fun ⟨w, h1, h2⟩ => ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩)
            dsimp only [sc]; by_cases hvIn : v ∈ InC0
            · have := hfut_inC0 hvIn; rw [if_pos hvIn] at hbase_v hn7; split_ifs at hbase_v <;> omega
            · rw [if_neg hvIn] at hbase_v hn7; omega
      have hcan := hord6 t'
      have hsc_stair : ∀ b : ℕ, ((A7 t).filter fun v => sc v ≤ b).card ≤ b := fun b => by
        have hbi_le6 := hSc6_le6 i
        rcases hcan with hle7 | ⟨v_hi, hv10, hiS, hcond⟩
        · have ha_le : (A7 t).card ≤ 7 - (Sc6 i).card := by
            rw [hA_card]; change (univ.filter fun v => i ∈ Sch v).card + (Sc6 i).card ≤ 7 at hle7; omega
          by_cases hb : b < 7 - (Sc6 i).card
          · have : (A7 t).filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := (hbase v hv).1; omega
            rw [this, card_empty]; exact Nat.zero_le _
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · have hle8 := hload_le8 i
          have ha_le : (A7 t).card ≤ 8 - (Sc6 i).card := by rw [hA_card]; dsimp only [load] at hle8; omega
          have hv_hiA : v_hi ∈ A7 t := by rw [hA_eq]; exact mem_filter.mpr ⟨hv10, hiS⟩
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
    ·
      have hA_eq : A7 t = InC0 := by dsimp only [A7]; rw [dif_neg ht6]
      have hord_eq : ord7 t = c0.castSucc := by dsimp only [ord7]; rw [dif_neg ht6]
      have hfut0 : ∀ v : Fin 13, (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card = 0 := fun v =>
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t'' _ h => by have := t''.isLt; omega)
      obtain ⟨r, g, hginj, hA_im, hg⟩ := hstair_c0
      refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
      rw [hfut0 (g j), Nat.sub_zero, hord_eq, hSfull7_c0]
      exact (Nat.add_le_add_left (min_le_right _ _) _).trans (hg j)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
  let c3 : ↑L3 → Fin 7 := fun b =>
    if h : H.v0 ∈ b.1 then (H.hstar_all b.1 b.2 h).choose.castSucc
    else f ⟨b.1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h⟩⟩
  have hc3_sub : ∀ b : ↑L3, b.1 ⊆ Sfull7 (c3 b) := fun b => by
    dsimp only [c3]
    by_cases h0 : H.v0 ∈ b.1
    · rw [dif_pos h0]
      set c := (H.hstar_all b.1 b.2 h0).choose
      have hbc : b.1 = H.starTri c := (H.hstar_all b.1 b.2 h0).choose_spec.symm
      by_cases hc0 : c = c0
      · rw [hc0, hSfull7_c0, hbc, hc0]
      · obtain ⟨j, hj⟩ := hcol5_surj c hc0
        rw [← hj, ← hcol6_cast j, hSfull7_lt j, hbc, ← hj, hSc6_lt j]
        intro x hx; by_cases hx0 : x = H.v0
        · exact hx0 ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hx0, hx⟩))
    · rw [dif_neg h0]
      set bt : ↑T := ⟨b.1, by rw [hT_def]; exact mem_filter.mpr ⟨b.2, h0⟩⟩
      have hfeq : f bt = col6 (f6 bt) := (hf6_eq bt).symm
      have hbeq : (blk6 (f6 bt)).1 = b.1 := congrArg Subtype.val (hf6_inj (hblk6_f (f6 bt)))
      rw [hfeq]
      by_cases hlt : (f6 bt).val < 5
      · set j : Fin 5 := ⟨(f6 bt).val, hlt⟩; have hi : f6 bt = j.castSucc := Fin.ext rfl
        rw [hi, hSfull7_lt j, hSc6_lt j]
        intro x hx; exact mem_insert_of_mem (mem_union_right _ (by rw [← hi, hbeq]; exact hx))
      · have hi : f6 bt = 5 := Fin.ext (by omega)
        rw [hi, hcol6_last, hSfull7_last, hSc6_last, ← hi, hbeq]
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter => by
    dsimp only [c3]
    by_cases hA : H.v0 ∈ A.1
    · by_cases hB : H.v0 ∈ B.1
      · rw [dif_pos hA, dif_pos hB]; intro heq
        exact hAB (Subtype.ext ((H.hstar_all A.1 A.2 hA).choose_spec.symm.trans
          ((Fin.castSucc_injective 6 heq) ▸ (H.hstar_all B.1 B.2 hB).choose_spec)))
      · rw [dif_pos hA, dif_neg hB]; intro heq
        set c := (H.hstar_all A.1 A.2 hA).choose
        have hAc : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hA).choose_spec
        have hav := hfav ⟨B.1, by rw [hT_def]; exact mem_filter.mpr ⟨B.2, hB⟩⟩ c heq.symm
        obtain ⟨w, hw⟩ := hinter; have hwne : w ≠ H.v0 := fun h => hB (h ▸ (mem_inter.mp hw).2)
        exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).2, H.hcol_unique w hwne c (hAc.symm ▸ (mem_inter.mp hw).1)⟩)
    · by_cases hB : H.v0 ∈ B.1
      · rw [dif_neg hA, dif_pos hB]; intro heq
        set c := (H.hstar_all B.1 B.2 hB).choose
        have hBc : H.starTri c = B.1 := (H.hstar_all B.1 B.2 hB).choose_spec
        have hav := hfav ⟨A.1, by rw [hT_def]; exact mem_filter.mpr ⟨A.2, hA⟩⟩ c heq
        obtain ⟨w, hw⟩ := hinter; have hwne : w ≠ H.v0 := fun h => hA (h ▸ (mem_inter.mp hw).1)
        exact (mem_sdiff.mp hav).2 (mem_image.mpr ⟨w, (mem_inter.mp hw).1, H.hcol_unique w hwne c (hBc.symm ▸ (mem_inter.mp hw).2)⟩)
      · rw [dif_neg hA, dif_neg hB]; intro heq
        exact hAB (Subtype.ext (congrArg (fun x : ↑T => x.1) (hfinj heq)))
  exact ⟨c3, N0, hc3_prop, hN0_sub, hN0_match,
    fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A), hN0_pdisj, hN0_cov⟩
set_option maxHeartbeats 800000 in
private lemma close_k7_C2_T6_le4_n4_1 {L : Finset Block13} (H : D6Star L)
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
    (hT6 : T.card = 6)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t)
    (hno5 : ∀ u ∈ (H.starTri c0).erase H.v0, (T.filter fun b => u ∈ b).card ≤ 4) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' : Finset (Fin 13) := univ.erase H.v0
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  obtain ⟨u₀, u₁, hu01, hP0_eq, hsplit_T, hdu0_ge2, hdu1_ge2, hd_V10_le2⟩ :=
    c2_structure_n4_1 H hsize hlin hcov hb4 T hT_sub (Or.inl hT6) c0 hC2 (fun _ => hno5)
  let V10 : Finset (Fin 13) := V' \ {u₀, u₁}
  have hu_mem_V' : ({u₀, u₁} : Finset (Fin 13)) ⊆ V' := fun x hx => by
    rw [← hP0_eq] at hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
  have hV10_card : V10.card = 10 := by rw [card_sdiff_of_subset hu_mem_V', hV'12, card_pair hu01]
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P : Finset (Fin 13) := V10.filter fun v => dT v ≤ 1
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hsum_dT_V' : ∑ v ∈ V', dT v = 19 := by
    have h := sum_deg_eq_cards H hb4 T hT_sub; rw [hT6, hn4_1] at h; exact h
  have hsum_u : dT u₀ + dT u₁ = 6 := by
    have hdj : Disjoint (T.filter fun b => u₀ ∈ b) (T.filter fun b => u₁ ∈ b) :=
      disjoint_filter.mpr fun b hb h0 h1 => by rcases hsplit_T b hb with ⟨_, hn1⟩ | ⟨_, hn0⟩; exact hn1 h1; exact hn0 h0
    have hun : (T.filter fun b => u₀ ∈ b) ∪ (T.filter fun b => u₁ ∈ b) = T := by
      ext b; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hb => by
        rcases hsplit_T b hb with ⟨h0, _⟩ | ⟨h1, _⟩; exact Or.inl ⟨hb, h0⟩; exact Or.inr ⟨hb, h1⟩⟩
    change (T.filter fun b => u₀ ∈ b).card + (T.filter fun b => u₁ ∈ b).card = 6
    rw [← card_union_of_disjoint hdj, hun, hT6]
  have hsum_dT_V10 : ∑ v ∈ V10, dT v = 13 := by
    have hsp := sum_sdiff hu_mem_V' (f := dT)
    rw [sum_pair hu01] at hsp; change ∑ v ∈ V10, dT v + (dT u₀ + dT u₁) = ∑ v ∈ V', dT v at hsp; omega
  have hP_sum : ∑ v ∈ V10, (2 - dT v) = 7 := by
    have hadd : ∑ v ∈ V10, (2 - dT v) + ∑ v ∈ V10, dT v = ∑ _v ∈ V10, 2 := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun v hv => Nat.sub_add_cancel (hd_V10_le2 v hv)
    rw [sum_const, smul_eq_mul, hV10_card, hsum_dT_V10] at hadd; omega
  have hP_card_le7 : P.card ≤ 7 := by
    calc P.card = ∑ _v ∈ P, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ P, (2 - dT v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
      _ ≤ ∑ v ∈ V10, (2 - dT v) := sum_le_sum_of_subset (filter_subset _ _)
      _ = 7 := hP_sum
  have hP_ne : P.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ v ∈ V10, (2 - dT v) = 0 := sum_eq_zero fun v hv => by
      have : ¬ (dT v ≤ 1) := fun h => by have hm : v ∈ P := mem_filter.mpr ⟨hv, h⟩; rw [hemp] at hm; exact notMem_empty _ hm
      omega
    omega
  have hcol_V10_ne : ∀ v ∈ V10, H.colOf v ≠ c0 := fun v hv heq => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv).1).1
    have hmem : v ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hvne, heq ▸ H.hcol_mem v hvne⟩
    rw [hP0_eq] at hmem; exact (mem_sdiff.mp hv).2 hmem
  have hd3_eq_dT : ∀ v ∈ V', ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 + dT v := fun v hv => by
    have hvne := (mem_erase.mp hv).1
    have hdj : Disjoint ({H.starTri (H.colOf v)} : Finset Block13) (T.filter fun b => v ∈ b) :=
      disjoint_singleton_left.mpr fun hm => (mem_filter.mp (hT_sub (mem_filter.mp hm).1)).2 (H.hstar_v0 _)
    have hun : ({H.starTri (H.colOf v)} : Finset Block13) ∪ (T.filter fun b => v ∈ b) =
        (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b := by
      ext b; simp only [mem_union, mem_singleton, mem_filter]
      constructor
      · rintro (rfl | ⟨hbT, hvb⟩)
        · exact ⟨mem_filter.mp (H.hstar_mem (H.colOf v)), H.hcol_mem v hvne⟩
        · exact ⟨mem_filter.mp (mem_filter.mp (hT_sub hbT)).1, hvb⟩
      · rintro ⟨hb3, hvb⟩
        by_cases h0 : H.v0 ∈ b
        · obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mpr hb3) h0
          left; rw [H.hcol_unique v hvne c (hc ▸ hvb), hc]
        · right; exact ⟨by rw [hT_def]; exact mem_filter.mpr ⟨mem_filter.mpr hb3, h0⟩, hvb⟩
    rw [← hun, card_union_of_disjoint hdj, card_singleton]
  have hv_inP_of_d3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ∈ P := fun v hd3 => by
    have hvne : v ≠ H.v0 := by
      intro h0; subst h0
      have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
      have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc; omega
    have hvV' : v ∈ V' := mem_erase.mpr ⟨hvne, mem_univ v⟩
    have h1 := hd3_eq_dT v hvV'
    have hd1 : dT v ≤ 1 := by omega
    have hv10 : v ∈ V10 := mem_sdiff.mpr ⟨hvV', fun hm => by
      change 2 ≤ dT u₀ at hdu0_ge2; change 2 ≤ dT u₁ at hdu1_ge2
      rcases mem_insert.mp hm with rfl | h2; omega; rw [mem_singleton.mp h2] at hd1; omega⟩
    exact mem_filter.mpr ⟨hv10, hd1⟩
  have hc0_av_base : ∀ v ∈ V10, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card + 2 := fun v hv10 => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
    have h := H.avail_lb_v0 hlin (H.starTri c0) v hvne (fun hm => hcol_V10_ne v hv10 (H.hcol_unique v hvne c0 hm))
    rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0] at h; omega
  have hc0_av_d1 : ∀ v ∈ V10, dT v = 1 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card + 2 := fun v hv10 hd1 => by
    have hvne := (mem_erase.mp (mem_sdiff.mp hv10).1).1
    obtain ⟨Bv, hBv_mem⟩ := card_pos.mp (by dsimp only [dT] at hd1; omega : 0 < (T.filter fun b => v ∈ b).card)
    have hBvT := (mem_filter.mp hBv_mem).1; have hvBv := (mem_filter.mp hBv_mem).2
    have hBv_hit : ∃ z ∈ Bv, z ∈ (H.starTri c0).erase H.v0 := by
      rw [hP0_eq]; rcases hsplit_T Bv hBvT with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact ⟨u₀, h0, mem_insert_self u₀ {u₁}⟩
      · exact ⟨u₁, h1, mem_insert_of_mem (mem_singleton_self u₁)⟩
    obtain ⟨z, hzBv, hzS0⟩ := hBv_hit
    have h := H.avail_lb_v0_hit hlin (H.starTri c0) v hvne
      (fun hm => hcol_V10_ne v hv10 (H.hcol_unique v hvne c0 hm))
      Bv (mem_filter.mp (hT_sub hBvT)).1 hvBv z hzBv hzS0
    rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0] at h; omega
  have hclose_free4 : ∀ (s : Fin 13) (need7 : Fin 13 → ℕ),
      (∀ v ∈ P, need7 v = if dT v = 1 ∧ q4 v = 1 then 1 else 5 - 2 * dT v - q4 v - if v = s then 1 else 0) →
      (∃ (c3 : ↑L3 → Fin 7) (N0 : Fin 7 → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
        (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
        (∀ v : Fin 13, need7 v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card)) →
      False := fun s need7 hn7 ⟨c3, N0, hc3, hN0_sub, hN0_match, hN0_disj, hN0_pdisj, hN0_cov⟩ => by
    refine close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3 N0 hN0_sub hN0_match hN0_disj hN0_pdisj s ?_ ?_
    · intro v hd3
      have hvP := hv_inP_of_d3 v hd3; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; rw [hn7 v hvP] at hcov_v
      have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      split_ifs at hcov_v <;> omega
    · intro v h10 hnes
      have h12 := deg_le_12_any L hsize hlin hcov v
      have hd3_le2 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 := by omega
      have hvP := hv_inP_of_d3 v hd3_le2; have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
      have hcov_v := hN0_cov v; rw [hn7 v hvP] at hcov_v
      have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
      have h3 := hd3_eq_dT v (mem_sdiff.mp hv10).1
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      split_ifs at hcov_v with h11 <;> omega
  have hP_ge4 : 4 ≤ P.card := by
    have hsum_P : ∑ v ∈ P, (2 - dT v) = 7 := by
      rw [← hP_sum]; refine sum_subset (filter_subset _ _) fun v hv hnot => ?_
      have : ¬ (dT v ≤ 1) := fun h => hnot (mem_filter.mpr ⟨hv, h⟩)
      omega
    have hle : ∑ v ∈ P, (2 - dT v) ≤ 2 * P.card := by
      calc ∑ v ∈ P, (2 - dT v) ≤ ∑ _v ∈ P, 2 := sum_le_sum fun _ _ => by omega
        _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_q4_le3 : ∑ v ∈ V10, q4 v ≤ 3 := by
    obtain ⟨b4, hb4_eq⟩ := card_eq_one.mp hn4_1
    have hb4_m : b4 ∈ T.filter fun b => b.card = 4 := hb4_eq ▸ mem_singleton_self b4
    have hb4T : b4 ∈ T := (mem_filter.mp hb4_m).1
    have hb4c : b4.card = 4 := (mem_filter.mp hb4_m).2
    have hq_ind : ∀ v ∈ V10, q4 v = if v ∈ b4 then 1 else 0 := fun v _ => by
      dsimp only [q4]; rw [hb4_eq]
      by_cases hvb : v ∈ b4
      · rw [if_pos hvb]; have : ({b4} : Finset Block13).filter (fun b => v ∈ b) = {b4} :=
          eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_singleton_self _, hvb⟩, fun _ h => mem_singleton.mp (mem_filter.mp h).1⟩
        rw [this, card_singleton]
      · rw [if_neg hvb]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ h => by rw [mem_singleton.mp h]; exact hvb)
    rw [sum_congr rfl hq_ind, ← card_filter]
    rcases hsplit_T b4 hb4T with ⟨h0, _⟩ | ⟨h1, _⟩
    · have hsub : V10.filter (fun v => v ∈ b4) ⊆ b4.erase u₀ := fun x hx =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (h ▸ mem_insert_self _ _), (mem_filter.mp hx).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem h0, hb4c])
    · have hsub : V10.filter (fun v => v ∈ b4) ⊆ b4.erase u₁ := fun x hx =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hx).1).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)), (mem_filter.mp hx).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem h1, hb4c])
  have hP_q0_ne : (P.filter fun v => q4 v = 0).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hge4 : 4 ≤ ∑ v ∈ P, q4 v := by
      calc 4 ≤ P.card := hP_ge4
        _ = ∑ _v ∈ P, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ P, q4 v := sum_le_sum fun v hv => by
            by_contra h0; have : v ∈ P.filter fun v => q4 v = 0 := mem_filter.mpr ⟨hv, by omega⟩
            rw [hemp] at this; exact notMem_empty _ this
    have hle : ∑ v ∈ P, q4 v ≤ ∑ v ∈ V10, q4 v := sum_le_sum_of_subset (filter_subset _ _); omega
  by_cases hP5 : P.card ≤ 5
  ·
    obtain ⟨s, hsPq0⟩ := hP_q0_ne
    have hsP := (mem_filter.mp hsPq0).1; have hsq0 := (mem_filter.mp hsPq0).2
    have hsV10 := (mem_filter.mp hsP).1; have hsd1 := (mem_filter.mp hsP).2
    let need6 (v : Fin 13) : ℕ :=
      if v ∈ P then (if dT v = 1 ∧ q4 v = 1 then 0 else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) else 0
    let need7 (v : Fin 13) : ℕ := if v ∈ P then 1 + need6 v else 0
    have hsum13 : ∑ v ∈ V10, need6 v ≤ 13 := by
      have hpt : ∀ v ∈ V10, need6 v + (if v = s then 1 else 0) ≤ 2 * (2 - dT v) := fun v hv => by
        dsimp only [need6]
        by_cases hvP : v ∈ P
        · rw [if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          split_ifs with h11 hvs hvs
          · subst hvs; omega
          · omega
          · omega
          · omega
        · rw [if_neg hvP, if_neg (fun h : v = s => hvP (h ▸ hsP))]; omega
      have hs := sum_le_sum hpt; rw [sum_add_distrib, ← mul_sum, hP_sum, ← card_filter] at hs
      have : V10.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hsV10, rfl⟩, fun _ h => (mem_filter.mp h).2⟩
      rw [this, card_singleton] at hs; omega
    have hst_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ P = univ.image g ∧
        ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
          ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
      let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card
      let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
      have hsc4 : ∀ v ∈ P, 4 + (if v = s then 1 else 0) ≤ sc v := fun v hvP => by
        have hv10 := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
        have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hlb := hc0_av_base v hv10
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        dsimp only [sc, av, need7, need6]; rw [if_pos hvP, if_pos hvP]
        by_cases hvs : v = s
        · subst hvs; rw [if_pos rfl, if_neg (by omega)]; omega
        · rw [if_neg hvs]; split_ifs <;> omega
      obtain ⟨r, g, hginj, him, hge⟩ := exists_staircase_enum P sc fun b => by
        by_cases hb4 : b < 4
        · have : P.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc4 v hv; omega
          rw [this, card_empty]; exact Nat.zero_le _
        · by_cases hb4e : b = 4
          · have hsub : P.filter (fun v => sc v ≤ b) ⊆ P.erase s := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := hsc4 v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsP]; omega)
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
      exact ⟨r, g, hginj, him, fun j => by have := hge j; dsimp only [sc, av] at this; omega⟩
    refine hclose_free4 s need7 (fun v hvP => by
      dsimp only [need7, need6]; rw [if_pos hvP, if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      by_cases h11 : dT v = 1 ∧ q4 v = 1
      · rw [if_pos h11, if_pos h11]
      · rw [if_neg h11, if_neg h11]; split_ifs <;> omega) ?_
    refine build_k7_C2_T6_core_n4_1 H hsize hlin hcov hb4 T hT_def hT6 hn4_1 c0 hC2 u₀ u₁ hu01 hP0_eq hsplit_T hd_V10_le2 s P need6 need7
      (Subset.refl P) ?_ ?_ ?_ ?_ (Or.inl hsum13) ?_ ?_ ?_ ?_ ?_ ?_ hst_c0
    · intro v hv10; dsimp only [need6]; by_cases hvP : v ∈ P
      · rw [if_pos hvP]; have := (mem_filter.mp hvP).2; dsimp only [dT] at this ⊢; split_ifs <;> omega
      · rw [if_neg hvP]; omega
    · intro v hnot; dsimp only [need6]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
    · intro v hv10; dsimp only [need7]; by_cases hvP : v ∈ P
      · rw [if_pos hvP, if_pos hvP]
      · rw [if_neg hvP, if_neg hvP]; dsimp only [need6]; rw [if_neg hvP]
    · intro v hnot; dsimp only [need7]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
    · have hemp : ((V10.erase s).filter fun v => need6 v = 1) = ∅ := filter_eq_empty_iff.mpr fun v hv hn1 => by
        have hnes := (mem_erase.mp hv).1; dsimp only [need6] at hn1
        by_cases hvP : v ∈ P
        · rw [if_pos hvP] at hn1; have hd1 := (mem_filter.mp hvP).2
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          split_ifs at hn1 <;> omega
        · rw [if_neg hvP] at hn1; omega
      rw [hemp, card_empty]; omega
    · have hemp : ((V10.erase s).filter fun v => q4 v = 1 ∧ 0 < need6 v) = ∅ := filter_eq_empty_iff.mpr fun v hv ⟨hq1, hpos⟩ => by
        dsimp only [need6] at hpos
        by_cases hvP : v ∈ P
        · rw [if_pos hvP] at hpos; have hd1 := (mem_filter.mp hvP).2
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          rw [if_pos ⟨by omega, hq1⟩] at hpos; omega
        · rw [if_neg hvP] at hpos; omega
      rw [hemp, card_empty]; omega
    · intro hnot; exact absurd hsP hnot
    · intro v hv10 hpos hd0; dsimp only [need6] at hpos ⊢
      have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
      rw [if_pos hvP] at hpos ⊢
      by_cases hvs : v = s
      · exact Or.inl ⟨hvs, hvs ▸ hsP⟩
      · right; have hq0 : q4 v = 0 := by have : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _)); dsimp only [dT] at this; omega
        rw [if_neg (by dsimp only [dT]; omega), if_neg hvs]; dsimp only [dT, q4] at hd0 hq0 ⊢; omega
    · intro v hv10 hpos hnes hd1; dsimp only [need6] at hpos ⊢
      have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
      rw [if_pos hvP] at hpos ⊢
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      by_cases hq1 : q4 v = 1
      · rw [if_pos ⟨hd1, hq1⟩] at hpos; omega
      · left; rw [if_neg (fun h => hq1 h.2), if_neg hnes]; dsimp only [dT, q4] at hd1 hq hq1 ⊢; omega
    · intro v hv10 hpos
      have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
      rw [if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      dsimp only [need6] at hpos; dsimp only [need7, need6]; rw [if_pos hvP] at hpos; rw [if_pos hvP, if_pos hvP]
      by_cases h11 : dT v = 1 ∧ q4 v = 1
      · rw [if_pos h11] at hpos; omega
      · rw [if_neg h11]; dsimp only [dT, q4] at hd1 hq h11 ⊢; split_ifs <;> omega
  · by_cases hP6 : P.card = 6
    ·
      have hex_d0 : ∃ v0 ∈ P, dT v0 = 0 ∧ ∀ v ∈ P.erase v0, dT v = 1 := by
        have hsumP : ∑ v ∈ P, (2 - dT v) = 7 := by
          rw [← hP_sum]; refine sum_subset (filter_subset _ _) fun v hv hnot => by
            have : ¬ (dT v ≤ 1) := fun h => hnot (mem_filter.mpr ⟨hv, h⟩); omega
        have hex : ∃ v0 ∈ P, dT v0 = 0 := by
          by_contra hall; push Not at hall
          have hle6 : ∑ v ∈ P, (2 - dT v) ≤ 6 := by
            calc ∑ v ∈ P, (2 - dT v) ≤ ∑ _v ∈ P, 1 := sum_le_sum fun v hv => by have := hall v hv; have := (mem_filter.mp hv).2; omega
              _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hP6]
          omega
        obtain ⟨v0, hv0P, hv0d0⟩ := hex
        refine ⟨v0, hv0P, hv0d0, fun v hv => ?_⟩
        by_contra hne1
        have hvd0 : dT v = 0 := by have := (mem_filter.mp (mem_of_mem_erase hv)).2; omega
        have hsp1 := add_sum_erase P (fun u => 2 - dT u) hv0P
        have hsp2 := add_sum_erase (P.erase v0) (fun u => 2 - dT u) hv
        have hrest : 4 ≤ ∑ u ∈ (P.erase v0).erase v, (2 - dT u) := by
          calc 4 = ∑ _u ∈ (P.erase v0).erase v, 1 := by
                rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hv, card_erase_of_mem hv0P, hP6]
            _ ≤ ∑ u ∈ (P.erase v0).erase v, (2 - dT u) := sum_le_sum fun u hu => by
                have := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hu))).2; omega
        omega
      obtain ⟨v0, hv0P, hv0d0, hP_rest1⟩ := hex_d0
      have hv0V10 := (mem_filter.mp hv0P).1
      have hv0q0 : q4 v0 = 0 := by have : q4 v0 ≤ dT v0 := card_le_card (filter_subset_filter _ (filter_subset _ _)); omega
      by_cases hhasq4 : ∃ v1 ∈ P, q4 v1 = 1
      ·
        obtain ⟨v1, hv1P, hv1q1⟩ := hhasq4
        have hv1_ne0 : v1 ≠ v0 := fun h => by rw [h] at hv1q1; omega
        have hv1d1 : dT v1 = 1 := hP_rest1 v1 (mem_erase.mpr ⟨hv1_ne0, hv1P⟩)
        let need6 (v : Fin 13) : ℕ :=
          if v ∈ P then (if dT v = 1 ∧ q4 v = 1 then 0 else 4 - 2 * dT v - q4 v - if v = v0 then 1 else 0) else 0
        let need7 (v : Fin 13) : ℕ := if v ∈ P then 1 + need6 v else 0
        have hsum13 : ∑ v ∈ V10, need6 v ≤ 13 := by
          have hpt : ∀ v ∈ V10, need6 v + (if v = v0 then 1 else 0) ≤ 2 * (2 - dT v) := fun v hv => by
            dsimp only [need6]
            by_cases hvP : v ∈ P
            · rw [if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
              have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
              split_ifs with h11 hvs hvs
              · subst hvs; omega
              · omega
              · omega
              · omega
            · rw [if_neg hvP, if_neg (fun h : v = v0 => hvP (h ▸ hv0P))]; omega
          have hs := sum_le_sum hpt; rw [sum_add_distrib, ← mul_sum, hP_sum, ← card_filter] at hs
          have : V10.filter (fun v => v = v0) = {v0} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hv0V10, rfl⟩, fun _ h => (mem_filter.mp h).2⟩
          rw [this, card_singleton] at hs; omega
        have hst_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ P = univ.image g ∧
            ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
              ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
          have hsc5 : ∀ v ∈ P, 5 + (if v = v1 then 1 else 0) ≤ sc v := fun v hvP => by
            have hv10 := (mem_filter.mp hvP).1; have hd2 := hd2_formula v (mem_sdiff.mp hv10).1
            have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
            by_cases h0 : v = v0
            · subst h0; have hlb := hc0_av_base v hv10
              dsimp only [sc, av, need7, need6]; rw [if_pos hvP, if_pos hvP, if_neg hv1_ne0.symm, if_neg (by omega), if_pos rfl]; omega
            · have hd1 := hP_rest1 v (mem_erase.mpr ⟨h0, hvP⟩)
              have hlb := hc0_av_d1 v hv10 hd1
              dsimp only [sc, av, need7, need6]; rw [if_pos hvP, if_pos hvP]
              by_cases h1 : v = v1
              · subst h1; rw [if_pos rfl, if_pos ⟨hv1d1, hv1q1⟩]; omega
              · rw [if_neg h1, if_neg h0]; split_ifs <;> omega
          obtain ⟨r, g, hginj, him, hge⟩ := exists_staircase_enum P sc fun b => by
            by_cases hb5 : b < 5
            · have : P.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc5 v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb5e : b = 5
              · have hsub : P.filter (fun v => sc v ≤ b) ⊆ P.erase v1 := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := hsc5 v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                    (mem_filter.mp hv).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv1P, hP6]; omega)
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
          exact ⟨r, g, hginj, him, fun j => by have := hge j; dsimp only [sc, av] at this; omega⟩
        refine hclose_free4 v0 need7 (fun v hvP => by
          dsimp only [need7, need6]; rw [if_pos hvP, if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          by_cases h11 : dT v = 1 ∧ q4 v = 1
          · rw [if_pos h11, if_pos h11]
          · rw [if_neg h11, if_neg h11]; split_ifs <;> omega) ?_
        refine build_k7_C2_T6_core_n4_1 H hsize hlin hcov hb4 T hT_def hT6 hn4_1 c0 hC2 u₀ u₁ hu01 hP0_eq hsplit_T hd_V10_le2 v0 P need6 need7
          (Subset.refl P) ?_ ?_ ?_ ?_ (Or.inl hsum13) ?_ ?_ ?_ ?_ ?_ ?_ hst_c0
        · intro v hv10; dsimp only [need6]; by_cases hvP : v ∈ P
          · rw [if_pos hvP]; have := (mem_filter.mp hvP).2; dsimp only [dT] at this ⊢; split_ifs <;> omega
          · rw [if_neg hvP]; omega
        · intro v hnot; dsimp only [need6]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · intro v hv10; dsimp only [need7]; by_cases hvP : v ∈ P
          · rw [if_pos hvP, if_pos hvP]
          · rw [if_neg hvP, if_neg hvP]; dsimp only [need6]; rw [if_neg hvP]
        · intro v hnot; dsimp only [need7]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · have hemp : ((V10.erase v0).filter fun v => need6 v = 1) = ∅ := filter_eq_empty_iff.mpr fun v hv hn1 => by
            have hnes := (mem_erase.mp hv).1; dsimp only [need6] at hn1
            by_cases hvP : v ∈ P
            · rw [if_pos hvP] at hn1; have hd1 := (mem_filter.mp hvP).2
              have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
              split_ifs at hn1 <;> omega
            · rw [if_neg hvP] at hn1; omega
          rw [hemp, card_empty]; omega
        · have hemp : ((V10.erase v0).filter fun v => q4 v = 1 ∧ 0 < need6 v) = ∅ := filter_eq_empty_iff.mpr fun v hv ⟨hq1, hpos⟩ => by
            dsimp only [need6] at hpos
            by_cases hvP : v ∈ P
            · rw [if_pos hvP] at hpos; have hd1 := (mem_filter.mp hvP).2
              have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
              rw [if_pos ⟨by omega, hq1⟩] at hpos; omega
            · rw [if_neg hvP] at hpos; omega
          rw [hemp, card_empty]; omega
        · intro hnot; exact absurd hv0P hnot
        · intro v hv10 hpos hd0; dsimp only [need6] at hpos ⊢
          have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
          by_cases hvs : v = v0
          · exact Or.inl ⟨hvs, hvs ▸ hv0P⟩
          · have := hP_rest1 v (mem_erase.mpr ⟨hvs, hvP⟩); dsimp only [dT] at this; omega
        · intro v hv10 hpos hnes hd1; dsimp only [need6] at hpos ⊢
          have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
          rw [if_pos hvP] at hpos ⊢
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          by_cases hq1 : q4 v = 1
          · rw [if_pos ⟨hd1, hq1⟩] at hpos; omega
          · left; rw [if_neg (fun h => hq1 h.2), if_neg hnes]; dsimp only [dT, q4] at hd1 hq hq1 ⊢; omega
        · intro v hv10 hpos
          have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
          rw [if_pos hvP]; have hd1 := (mem_filter.mp hvP).2
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          dsimp only [need6] at hpos; dsimp only [need7, need6]; rw [if_pos hvP] at hpos; rw [if_pos hvP, if_pos hvP]
          by_cases h11 : dT v = 1 ∧ q4 v = 1
          · rw [if_pos h11] at hpos; omega
          · rw [if_neg h11]; dsimp only [dT, q4] at hd1 hq h11 ⊢; split_ifs <;> omega
      ·
        push Not at hhasq4
        have hP_q0 : ∀ v ∈ P, q4 v = 0 := fun v hv => by
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hd1 := (mem_filter.mp hv).2; have hne1 := hhasq4 v hv; omega
        let InC0 := P.erase v0
        let need6 (v : Fin 13) : ℕ := if v ∈ P then 4 - 2 * dT v else 0
        let need7 (v : Fin 13) : ℕ := if v ∈ P then (if v = v0 then 4 else 3) else 0
        have hsum14 : ∑ v ∈ V10, need6 v = 14 := by
          have h1 : ∀ v ∈ V10, need6 v = 2 * (2 - dT v) := fun v hv => by
            dsimp only [need6]
            by_cases hvP : v ∈ P
            · rw [if_pos hvP]; have := (mem_filter.mp hvP).2; omega
            · rw [if_neg hvP]; have := hd_V10_le2 v hv; have : ¬ (dT v ≤ 1) := fun h => hvP (mem_filter.mpr ⟨hv, h⟩); omega
          rw [sum_congr rfl h1, ← mul_sum, hP_sum]
          rfl
        have hst_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ InC0 = univ.image g ∧
            ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
              ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
          have hsc5 : ∀ v ∈ InC0, 5 ≤ sc v := fun v hv => by
            have hvP := mem_of_mem_erase hv; have hne0 := (mem_erase.mp hv).1
            have hv10 := (mem_filter.mp hvP).1; have hd1 := hP_rest1 v hv; have hq0 := hP_q0 v hvP
            have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hlb := hc0_av_d1 v hv10 hd1
            dsimp only [sc, av, need7]; rw [if_pos hvP, if_neg hne0]; omega
          have hcard5 : InC0.card = 5 := by rw [card_erase_of_mem hv0P, hP6]
          obtain ⟨r, g, hginj, him, hge⟩ := exists_staircase_enum InC0 sc fun b => by
            by_cases hb5 : b < 5
            · have : InC0.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc5 v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
          exact ⟨r, g, hginj, him, fun j => by have := hge j; dsimp only [sc, av] at this; omega⟩
        refine hclose_free4 v0 need7 (fun v hvP => by
          dsimp only [need7]; rw [if_pos hvP]; have hq0 := hP_q0 v hvP
          by_cases h0 : v = v0
          · subst h0; rw [if_pos rfl, if_neg (by omega), if_pos rfl]; omega
          · have hd1 := hP_rest1 v (mem_erase.mpr ⟨h0, hvP⟩)
            rw [if_neg h0, if_neg (by omega), if_neg h0]; omega) ?_
        refine build_k7_C2_T6_core_n4_1 H hsize hlin hcov hb4 T hT_def hT6 hn4_1 c0 hC2 u₀ u₁ hu01 hP0_eq hsplit_T hd_V10_le2 v0 InC0 need6 need7
          (erase_subset _ _) ?_ ?_ ?_ ?_ (Or.inr ⟨hsum14, hP6, fun v hvP => by
            refine ⟨?_, hP_q0 v hvP⟩; dsimp only [need6]; rw [if_pos hvP]; have := (mem_filter.mp hvP).2; dsimp only [dT] at this ⊢; omega⟩) ?_ ?_ ?_ ?_ ?_ ?_ hst_c0
        · intro v hv10; dsimp only [need6]; by_cases hvP : v ∈ P
          · rw [if_pos hvP]
          · rw [if_neg hvP]; omega
        · intro v hnot; dsimp only [need6]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · intro v hv10; dsimp only [need7, need6, InC0]
          by_cases hvP : v ∈ P
          · rw [if_pos hvP, if_pos hvP]; by_cases h0 : v = v0
            · subst h0; rw [if_pos rfl, if_neg (notMem_erase _ _)]; omega
            · have hd1 := hP_rest1 v (mem_erase.mpr ⟨h0, hvP⟩)
              rw [if_neg h0, if_pos (mem_erase.mpr ⟨h0, hvP⟩)]; omega
          · rw [if_neg hvP, if_neg hvP, if_neg (fun h => hvP (mem_of_mem_erase h))]
        · intro v hnot; dsimp only [need7]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · have hemp : ((V10.erase v0).filter fun v => need6 v = 1) = ∅ := filter_eq_empty_iff.mpr fun v hv hn1 => by
            dsimp only [need6] at hn1; split_ifs at hn1 <;> omega
          rw [hemp, card_empty]; omega
        · have hemp : ((V10.erase v0).filter fun v => q4 v = 1 ∧ 0 < need6 v) = ∅ := filter_eq_empty_iff.mpr fun v hv ⟨hq1, hpos⟩ => by
            have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
            have := hP_q0 v hvP; omega
          rw [hemp, card_empty]; omega
        · intro _; left; dsimp only [need6]; rw [if_pos hv0P, hv0d0]
        · intro v hv10 hpos hd0; right; have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
          dsimp only [need6]; rw [if_pos hvP]; dsimp only [dT]; omega
        · intro v hv10 hpos hnes hd1; left
          have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
          refine ⟨hP_q0 v hvP, ?_⟩; dsimp only [need6]; rw [if_pos hvP]; dsimp only [dT]; omega
        · intro v hv10 hpos
          have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
          have hq0 := hP_q0 v hvP
          by_cases h0 : v = v0
          · subst h0; rw [if_neg (notMem_erase _ _)]; dsimp only [need7]; rw [if_pos hv0P, if_pos rfl]
            dsimp only [dT, q4] at hv0d0 hq0; omega
          · have hd1 := hP_rest1 v (mem_erase.mpr ⟨h0, hvP⟩)
            rw [if_pos (mem_erase.mpr ⟨h0, hvP⟩), if_neg h0]; dsimp only [need7]; rw [if_pos hvP, if_neg h0]
            dsimp only [dT, q4] at hd1 hq0; omega
    ·
      have hP7 : P.card = 7 := by omega
      have hP_all1 : ∀ v ∈ P, dT v = 1 := fun v hvP => by
        by_contra hne1
        have hd0 : dT v = 0 := by have := (mem_filter.mp hvP).2; omega
        have hle : ∑ u ∈ P, (2 - dT u) ≤ ∑ u ∈ V10, (2 - dT u) := sum_le_sum_of_subset (filter_subset _ _)
        have hsp := add_sum_erase P (fun u => 2 - dT u) hvP
        have hrest : 6 ≤ ∑ u ∈ P.erase v, (2 - dT u) := by
          calc 6 = ∑ _u ∈ P.erase v, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hvP, hP7]
            _ ≤ ∑ u ∈ P.erase v, (2 - dT u) := sum_le_sum fun u hu => by have := (mem_filter.mp (mem_of_mem_erase hu)).2; omega
        omega
      by_cases hhasq4 : ∃ vx ∈ P, q4 vx = 1
      ·
        obtain ⟨vx, hvxP, hvxq1⟩ := hhasq4
        obtain ⟨s, hsPq0⟩ := hP_q0_ne
        have hsP := (mem_filter.mp hsPq0).1; have hsq0 := (mem_filter.mp hsPq0).2
        have hsV10 := (mem_filter.mp hsP).1; have hsd1 := hP_all1 s hsP
        have hvx_nes : vx ≠ s := fun h => by rw [h] at hvxq1; omega
        let InC0 := P.erase vx
        let need6 (v : Fin 13) : ℕ :=
          if v ∈ P then (if v = vx then 1 else if q4 v = 1 then 0 else if v = s then 1 else 2) else 0
        let need7 (v : Fin 13) : ℕ :=
          if v ∈ P then (if q4 v = 1 then 1 else if v = s then 2 else 3) else 0
        have hsum13 : ∑ v ∈ V10, need6 v ≤ 13 := by
          have hpt : ∀ v ∈ V10, need6 v + (if v = s then 1 else 0) ≤ 2 * (2 - dT v) := fun v hv => by
            dsimp only [need6]
            by_cases hvP : v ∈ P
            · have hd1 := hP_all1 v hvP; rw [if_pos hvP]; split_ifs with h1 h2 h3 h4 <;> omega
            · rw [if_neg hvP, if_neg (fun h : v = s => hvP (h ▸ hsP))]; omega
          have hs := sum_le_sum hpt; rw [sum_add_distrib, ← mul_sum, hP_sum, ← card_filter] at hs
          have : V10.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hsV10, rfl⟩, fun _ h => (mem_filter.mp h).2⟩
          rw [this, card_singleton] at hs; omega
        have hst_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ InC0 = univ.image g ∧
            ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
              ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
          have hsc5 : ∀ v ∈ InC0, 5 + (if v = s then 1 else 0) ≤ sc v := fun v hv => by
            have hvP := mem_of_mem_erase hv; have hv10 := (mem_filter.mp hvP).1; have hd1 := hP_all1 v hvP
            have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hlb := hc0_av_d1 v hv10 hd1
            have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
            dsimp only [sc, av, need7]; rw [if_pos hvP]
            by_cases hvs : v = s
            · subst hvs; rw [if_pos rfl, if_neg (by omega), if_pos rfl]; omega
            · rw [if_neg hvs]; split_ifs <;> omega
          have hcard6 : InC0.card = 6 := by rw [card_erase_of_mem hvxP, hP7]
          obtain ⟨r, g, hginj, him, hge⟩ := exists_staircase_enum InC0 sc fun b => by
            by_cases hb5 : b < 5
            · have : InC0.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc5 v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb5e : b = 5
              · have hsub : InC0.filter (fun v => sc v ≤ b) ⊆ InC0.erase s := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := hsc5 v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                    (mem_filter.mp hv).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hvx_nes.symm, hsP⟩), hcard6]; omega)
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
          exact ⟨r, g, hginj, him, fun j => by have := hge j; dsimp only [sc, av] at this; omega⟩
        refine hclose_free4 s need7 (fun v hvP => by
          have hd1 := hP_all1 v hvP; have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          dsimp only [need7]; rw [if_pos hvP]
          by_cases hq1 : q4 v = 1
          · rw [if_pos hq1, if_pos ⟨hd1, hq1⟩]
          · rw [if_neg hq1, if_neg (fun h : dT v = 1 ∧ q4 v = 1 => hq1 h.2)]; split_ifs <;> omega) ?_
        refine build_k7_C2_T6_core_n4_1 H hsize hlin hcov hb4 T hT_def hT6 hn4_1 c0 hC2 u₀ u₁ hu01 hP0_eq hsplit_T hd_V10_le2 s InC0 need6 need7
          (erase_subset _ _) ?_ ?_ ?_ ?_ (Or.inl hsum13) ?_ ?_ ?_ ?_ ?_ ?_ hst_c0
        · intro v hv10; dsimp only [need6]; by_cases hvP : v ∈ P
          · have hd1 := hP_all1 v hvP; rw [if_pos hvP]; split_ifs <;> dsimp only [dT] at hd1 <;> omega
          · rw [if_neg hvP]; omega
        · intro v hnot; dsimp only [need6]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · intro v hv10; dsimp only [need7, need6, InC0]
          by_cases hvP : v ∈ P
          · rw [if_pos hvP, if_pos hvP]
            by_cases hx : v = vx
            · subst hx; rw [if_pos hvxq1, if_neg (notMem_erase _ _), if_pos rfl]
            · rw [if_pos (mem_erase.mpr ⟨hx, hvP⟩), if_neg hx]; split_ifs <;> omega
          · rw [if_neg hvP, if_neg hvP, if_neg (fun h => hvP (mem_of_mem_erase h))]
        · intro v hnot; dsimp only [need7]; rw [if_neg fun h => hnot (mem_filter.mp h).1]
        · have hsub : ((V10.erase s).filter fun v => need6 v = 1) ⊆ {vx} := fun v hv => by
            have hnes := (mem_erase.mp (mem_filter.mp hv).1).1; have hn1 := (mem_filter.mp hv).2
            dsimp only [need6] at hn1; rw [mem_singleton]
            by_cases hvP : v ∈ P
            · rw [if_pos hvP] at hn1
              by_cases h1 : v = vx
              · exact h1
              · rw [if_neg h1] at hn1
                by_cases h2 : q4 v = 1
                · rw [if_pos h2] at hn1; omega
                · rw [if_neg h2, if_neg hnes] at hn1; omega
            · rw [if_neg hvP] at hn1; omega
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · have hsub : ((V10.erase s).filter fun v => q4 v = 1 ∧ 0 < need6 v) ⊆ {vx} := fun v hv => by
            have hq1 := (mem_filter.mp hv).2.1; have hpos := (mem_filter.mp hv).2.2
            dsimp only [need6] at hpos; rw [mem_singleton]
            by_cases hvP : v ∈ P
            · rw [if_pos hvP] at hpos; by_cases hx : v = vx
              · exact hx
              · rw [if_neg hx, if_pos hq1] at hpos; omega
            · rw [if_neg hvP] at hpos; omega
          exact (card_le_card hsub).trans (by rw [card_singleton])
        · intro hnot; exact absurd (mem_erase.mpr ⟨hvx_nes.symm, hsP⟩) hnot
        · intro v hv10 _ hd0; exfalso; have := hP_all1 v (mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩); dsimp only [dT] at this; omega
        · intro v hv10 hpos hnes hd1
          have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
          dsimp only [need6] at hpos ⊢; rw [if_pos hvP] at hpos ⊢
          by_cases hx : v = vx
          · right; subst hx; exact ⟨hvxq1, by rw [if_pos rfl]⟩
          · rw [if_neg hx] at hpos ⊢
            by_cases hq1 : q4 v = 1
            · rw [if_pos hq1] at hpos; omega
            · left; have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
              rw [if_neg hq1, if_neg hnes]; dsimp only [dT, q4] at hd1 hq hq1 ⊢; omega
        · intro v hv10 hpos
          have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
          have hd1 := hP_all1 v hvP; have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          dsimp only [need7, need6, InC0] at hpos ⊢; rw [if_pos hvP] at hpos ⊢
          by_cases hx : v = vx
          · subst hx; rw [if_neg (notMem_erase _ _), if_pos hvxq1]; dsimp only [dT, q4] at hd1 hvxq1; omega
          · rw [if_pos (mem_erase.mpr ⟨hx, hvP⟩)]; rw [if_neg hx] at hpos
            by_cases hq1 : q4 v = 1
            · rw [if_pos hq1] at hpos; omega
            · rw [if_neg hq1]; split_ifs <;> dsimp only [dT, q4] at hd1 hq hq1 <;> omega
      ·
        push Not at hhasq4
        have hP_q0 : ∀ v ∈ P, q4 v = 0 := fun v hv => by
          have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
          have hd1 := (mem_filter.mp hv).2; have hne1 := hhasq4 v hv; omega
        obtain ⟨b4, hb4_eq⟩ := card_eq_one.mp hn4_1
        have hb4_m : b4 ∈ T.filter fun b => b.card = 4 := hb4_eq ▸ mem_singleton_self b4
        have hb4T : b4 ∈ T := (mem_filter.mp hb4_m).1
        have hb4c : b4.card = 4 := (mem_filter.mp hb4_m).2
        have hb4_dj_P : Disjoint b4 P := disjoint_right.mpr fun v hvP hvb4 => by
          have hge1 : 1 ≤ q4 v := card_pos.mpr ⟨b4, mem_filter.mpr ⟨mem_filter.mpr ⟨hb4T, hb4c⟩, hvb4⟩⟩
          have := hP_q0 v hvP; omega
        have hb4_eq_comp : V10 \ P ⊆ b4 := by
          have hsub : b4 ∩ V10 ⊆ V10 \ P := fun x hx =>
            mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hP => disjoint_left.mp hb4_dj_P (mem_inter.mp hx).1 hP⟩
          have hcard_b4 : (b4 ∩ V10).card = 3 := by
            rcases hsplit_T b4 hb4T with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
            · have heq : b4 ∩ V10 = b4.erase u₀ := by
                ext x; simp only [V10, V', mem_inter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                exact ⟨fun ⟨hxb, _, hnot⟩ => ⟨fun e => hnot (Or.inl e), hxb⟩,
                  fun ⟨hne, hxb⟩ => ⟨hxb, fun h => (mem_filter.mp (hT_sub hb4T)).2 (h ▸ hxb), fun h => h.elim hne (fun e => hn1 (e ▸ hxb))⟩⟩
              rw [heq, card_erase_of_mem h0, hb4c]
            · have heq : b4 ∩ V10 = b4.erase u₁ := by
                ext x; simp only [V10, V', mem_inter, mem_sdiff, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
                exact ⟨fun ⟨hxb, _, hnot⟩ => ⟨fun e => hnot (Or.inr e), hxb⟩,
                  fun ⟨hne, hxb⟩ => ⟨hxb, fun h => (mem_filter.mp (hT_sub hb4T)).2 (h ▸ hxb), fun h => h.elim (fun e => hn0 (e ▸ hxb)) hne⟩⟩
              rw [heq, card_erase_of_mem h1, hb4c]
          have hcomp3 : (V10 \ P).card = 3 := by rw [card_sdiff_of_subset (filter_subset _ _), hV10_card, hP7]
          have heq := eq_of_subset_of_card_le hsub (by omega)
          rw [← heq]; exact inter_subset_left
        have hex_pair : ∃ (uB s₁ s₂ : Fin 13), uB ∈ ({u₀, u₁} : Finset (Fin 13)) ∧
            (∀ u ∈ ({u₀, u₁} : Finset (Fin 13)), u ≠ uB → u ∈ b4) ∧
            s₁ ∈ P ∧ s₂ ∈ P ∧ s₁ ≠ s₂ ∧ ∀ e ∈ L, e.card = 2 → ¬ (s₁ ∈ e ∧ s₂ ∈ e) := by
          have hfind : ∀ (uA uB : Fin 13), uA ≠ uB → ({u₀, u₁} : Finset (Fin 13)) = {uA, uB} →
              uA ∈ b4 → uB ∉ b4 → 2 ≤ (T.filter fun b => uA ∈ b).card →
              ∃ s₁ s₂ : Fin 13, s₁ ∈ P ∧ s₂ ∈ P ∧ s₁ ≠ s₂ ∧ ∀ e ∈ L, e.card = 2 → ¬ (s₁ ∈ e ∧ s₂ ∈ e) := by
            intro uA uB huAB hpair huAb4 huBnb4 hduA2
            have hne_t : ((T.filter fun b => uA ∈ b).erase b4).Nonempty :=
              card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hb4T, huAb4⟩)]; omega)
            obtain ⟨t, ht_mem⟩ := hne_t
            have ht_ne : t ≠ b4 := (mem_erase.mp ht_mem).1
            have htT : t ∈ T := (mem_filter.mp (mem_of_mem_erase ht_mem)).1
            have huAt : uA ∈ t := (mem_filter.mp (mem_of_mem_erase ht_mem)).2
            have ht_card3 : t.card = 3 := by
              have h3 := (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).2
              have h4 := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
              by_contra hne3
              have hm : t ∈ T.filter fun b => b.card = 4 := mem_filter.mpr ⟨htT, by omega⟩
              rw [hb4_eq, mem_singleton] at hm; exact ht_ne hm
            have hcard2 : (t.erase uA).card = 2 := by rw [card_erase_of_mem huAt, ht_card3]
            obtain ⟨s₁, s₂, hs12, hteq⟩ := card_eq_two.mp hcard2
            have hsubP : t.erase uA ⊆ P := fun x hx => by
              have hneA := (mem_erase.mp hx).1; have hxt := (mem_erase.mp hx).2
              have hneB : x ≠ uB := fun h => by
                subst h
                rcases hsplit_T t htT with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
                · have hA01 : uA ∈ ({u₀, u₁} : Finset (Fin 13)) := hpair.symm ▸ mem_insert_self _ _
                  have hB01 : x ∈ ({u₀, u₁} : Finset (Fin 13)) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
                  rcases mem_insert.mp hA01 with rfl | hA1
                  · rcases mem_insert.mp hB01 with rfl | hB1; exact hneA rfl; exact hn1 (mem_singleton.mp hB1 ▸ hxt)
                  · rw [mem_singleton.mp hA1] at huAt; exact hn1 huAt
                · have hA01 : uA ∈ ({u₀, u₁} : Finset (Fin 13)) := hpair.symm ▸ mem_insert_self _ _
                  have hB01 : x ∈ ({u₀, u₁} : Finset (Fin 13)) := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
                  rcases mem_insert.mp hA01 with rfl | hA1
                  · exact hn0 huAt
                  · rcases mem_insert.mp hB01 with rfl | hB1; exact hn0 hxt; exact hneA (mem_singleton.mp hB1 |>.trans (mem_singleton.mp hA1).symm)
              have hxV10 : x ∈ V10 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub htT)).2 (h0 ▸ hxt), mem_univ x⟩,
                fun hm => by rw [hpair] at hm; rcases mem_insert.mp hm with rfl | h; exact hneA rfl; exact hneB (mem_singleton.mp h)⟩
              by_contra hnotP
              have hxb4 : x ∈ b4 := hb4_eq_comp (mem_sdiff.mpr ⟨hxV10, hnotP⟩)
              have hsub2 : ({x, uA} : Block13) ⊆ t ∩ b4 := insert_subset (mem_inter.mpr ⟨hxt, hxb4⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨huAt, huAb4⟩))
              have hc := card_le_card hsub2; rw [card_pair hneA] at hc
              have := hlin t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
                b4 (mem_filter.mp (mem_filter.mp (hT_sub hb4T)).1).1 ht_ne; omega
            have hs1t : s₁ ∈ t := (mem_erase.mp (hteq.symm ▸ mem_insert_self s₁ {s₂})).2
            have hs2t : s₂ ∈ t := (mem_erase.mp (hteq.symm ▸ mem_insert_of_mem (mem_singleton_self s₂))).2
            refine ⟨s₁, s₂, hsubP (hteq.symm ▸ mem_insert_self _ _), hsubP (hteq.symm ▸ mem_insert_of_mem (mem_singleton_self _)), hs12,
              fun e heL he2 ⟨h1e, h2e⟩ => ?_⟩
            have hne_et : e ≠ t := fun h => by rw [h] at he2; omega
            have hsub2 : ({s₁, s₂} : Block13) ⊆ e ∩ t := insert_subset (mem_inter.mpr ⟨h1e, hs1t⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2e, hs2t⟩))
            have hc := card_le_card hsub2; rw [card_pair hs12] at hc
            have := hlin e heL t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1 hne_et; omega
          rcases hsplit_T b4 hb4T with ⟨h0, hn1⟩ | ⟨h1, hn0⟩
          · obtain ⟨s₁, s₂, h1P, h2P, hs12, hnoe⟩ := hfind u₀ u₁ hu01 rfl h0 hn1 hdu0_ge2
            exact ⟨u₁, s₁, s₂, mem_insert_of_mem (mem_singleton_self u₁),
              fun u hu hne => by rcases mem_insert.mp hu with rfl | h; exact h0; exact absurd (mem_singleton.mp h) hne, h1P, h2P, hs12, hnoe⟩
          · obtain ⟨s₁, s₂, h1P, h2P, hs12, hnoe⟩ := hfind u₁ u₀ hu01.symm (pair_comm u₀ u₁) h1 hn0 hdu1_ge2
            exact ⟨u₀, s₁, s₂, mem_insert_self u₀ {u₁},
              fun u hu hne => by rcases mem_insert.mp hu with rfl | h; exact absurd rfl hne; exact (mem_singleton.mp h) ▸ h1, h1P, h2P, hs12, hnoe⟩
        obtain ⟨uB, s₁, s₂, huB_mem, huA_b4, hs1P, hs2P, hs12, hno_edge⟩ := hex_pair
        have hs1V10 := (mem_filter.mp hs1P).1
        let InC0 := P.erase s₂
        let need6 (v : Fin 13) : ℕ := if v ∈ P then (if v = s₁ then 1 else 2) else 0
        let need7 (v : Fin 13) : ℕ := if v ∈ P then (if v = s₁ ∨ v = s₂ then 2 else 3) else 0
        have hsum13 : ∑ v ∈ V10, need6 v = 13 := by
          have hpt : ∀ v ∈ V10, need6 v + (if v = s₁ then 1 else 0) = 2 * (2 - dT v) := fun v hv => by
            dsimp only [need6]
            by_cases hvP : v ∈ P
            · have hd1 := hP_all1 v hvP; rw [if_pos hvP]; split_ifs <;> omega
            · rw [if_neg hvP, if_neg (fun h : v = s₁ => hvP (h ▸ hs1P))]; have := hd_V10_le2 v hv
              have : ¬ (dT v ≤ 1) := fun h => hvP (mem_filter.mpr ⟨hv, h⟩); omega
          have hs := sum_congr rfl hpt; rw [sum_add_distrib, ← mul_sum, hP_sum, ← card_filter] at hs
          have : V10.filter (fun v => v = s₁) = {s₁} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hs1V10, rfl⟩, fun _ h => (mem_filter.mp h).2⟩
          rw [this, card_singleton] at hs; omega
        have hst_c0 : ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧ InC0 = univ.image g ∧
            ∀ j : Fin r, j.val + 1 + (need7 (g j) - 1) ≤
              ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (H.starTri c0)).card := by
          let av (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (H.starTri c0)).card
          let sc (v : Fin 13) : ℕ := av v - (need7 v - 1)
          have hsc5 : ∀ v ∈ InC0, 5 + (if v = s₁ then 1 else 0) ≤ sc v := fun v hv => by
            have hvP := mem_of_mem_erase hv; have hv10 := (mem_filter.mp hvP).1
            have hd1 := hP_all1 v hvP; have hq0 := hP_q0 v hvP
            have hd2 := hd2_formula v (mem_sdiff.mp hv10).1; have hlb := hc0_av_d1 v hv10 hd1
            dsimp only [sc, av, need7]; rw [if_pos hvP]
            by_cases h1 : v = s₁
            · rw [if_pos h1, if_pos (Or.inl h1)]; omega
            · rw [if_neg h1, if_neg (by have hne2 := (mem_erase.mp hv).1; tauto)]; omega
          have hcard6 : InC0.card = 6 := by rw [card_erase_of_mem hs2P, hP7]
          obtain ⟨r, g, hginj, him, hge⟩ := exists_staircase_enum InC0 sc fun b => by
            by_cases hb5 : b < 5
            · have : InC0.filter (fun v => sc v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc5 v hv; omega
              rw [this, card_empty]; exact Nat.zero_le _
            · by_cases hb5e : b = 5
              · have hsub : InC0.filter (fun v => sc v ≤ b) ⊆ InC0.erase s₁ := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := hsc5 v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                    (mem_filter.mp hv).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_erase.mpr ⟨hs12, hs1P⟩), hcard6]; omega)
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
          exact ⟨r, g, hginj, him, fun j => by have := hge j; dsimp only [sc, av] at this; omega⟩
        obtain ⟨c3, N0, hc3, _, hN0_match, hN0_disj, _, hN0_cov⟩ :=
          build_k7_C2_T6_core_n4_1 H hsize hlin hcov hb4 T hT_def hT6 hn4_1 c0 hC2 u₀ u₁ hu01 hP0_eq hsplit_T hd_V10_le2 s₁ InC0 need6 need7
            (erase_subset _ _)
            (fun v hv10 => by
              dsimp only [need6]
              by_cases hvP : v ∈ P
              · have := hP_all1 v hvP; rw [if_pos hvP]; split_ifs <;> dsimp only [dT] at this <;> omega
              · rw [if_neg hvP]; omega)
            (fun v hnot => by dsimp only [need6]; rw [if_neg fun h => hnot (mem_filter.mp h).1])
            (fun v hv10 => by
              dsimp only [need7, need6, InC0]
              by_cases hvP : v ∈ P
              · rw [if_pos hvP, if_pos hvP]
                by_cases h2 : v = s₂
                · subst h2; rw [if_pos (Or.inr rfl), if_neg (notMem_erase _ _), if_neg hs12.symm]
                · rw [if_pos (mem_erase.mpr ⟨h2, hvP⟩)]; by_cases h1 : v = s₁
                  · subst h1; rw [if_pos (Or.inl rfl), if_pos rfl]
                  · rw [if_neg (by tauto), if_neg h1]
              · rw [if_neg hvP, if_neg hvP, if_neg (fun h => hvP (mem_of_mem_erase h))])
            (fun v hnot => by dsimp only [need7]; rw [if_neg fun h => hnot (mem_filter.mp h).1])
            (Or.inl (by dsimp only [V10, V'] at hsum13; omega))
            (by
              have hemp : ((V10.erase s₁).filter fun v => need6 v = 1) = ∅ := filter_eq_empty_iff.mpr fun v hv hn1 => by
                have hnes := (mem_erase.mp hv).1; dsimp only [need6] at hn1; split_ifs at hn1 <;> omega
              rw [hemp, card_empty]; omega)
            (by
              have hemp : ((V10.erase s₁).filter fun v => q4 v = 1 ∧ 0 < need6 v) = ∅ := filter_eq_empty_iff.mpr fun v hv ⟨hq1, hpos⟩ => by
                have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
                have := hP_q0 v hvP; omega
              rw [hemp, card_empty]; omega)
            (fun hnot => absurd (mem_erase.mpr ⟨hs12, hs1P⟩) hnot)
            (fun v hv10 _ hd0 => by exfalso; have := hP_all1 v (mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩); dsimp only [dT] at this; omega)
            (fun v hv10 hpos hnes hd1 => by
              have hvP : v ∈ P := mem_filter.mpr ⟨hv10, by dsimp only [dT]; omega⟩
              left; refine ⟨hP_q0 v hvP, ?_⟩; dsimp only [need6]; rw [if_pos hvP, if_neg hnes])
            (fun v hv10 hpos => by
              have hvP : v ∈ P := by by_contra hnot; dsimp only [need6] at hpos; rw [if_neg hnot] at hpos; omega
              have hd1 := hP_all1 v hvP; have hq0 := hP_q0 v hvP
              dsimp only [need7, InC0]; rw [if_pos hvP]
              by_cases h2 : v = s₂
              · subst h2; rw [if_neg (notMem_erase _ _), if_pos (Or.inr rfl)]; dsimp only [dT, q4] at hd1 hq0; omega
              · rw [if_pos (mem_erase.mpr ⟨h2, hvP⟩)]; by_cases h1 : v = s₁
                · subst h1; rw [if_pos rfl, if_pos (Or.inl rfl)]; dsimp only [dT, q4] at hd1 hq0; omega
                · rw [if_neg h1, if_neg (by tauto)]; dsimp only [dT, q4] at hd1 hq0; omega)
            hst_c0
        refine close_of_k7_precover_path3 L hMcore c3 hc3 N0 hN0_match hN0_disj s₁ s₂ uB hno_edge ?_ ?_
        · intro v
          by_cases hv0 : v = H.v0
          · subst hv0
            have h12 := deg_le_12_any L hsize hlin hcov H.v0
            have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
              obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
            have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc
            have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e) (univ.biUnion N0); omega
          · have hvV' : v ∈ V' := mem_erase.mpr ⟨hv0, mem_univ v⟩
            have hd2 := hd2_formula v hvV'
            have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
            have hcov_v := hN0_cov v
            by_cases hvP : v ∈ P
            · have hd1 := hP_all1 v hvP; have hq0 := hP_q0 v hvP
              dsimp only [need7] at hcov_v; rw [if_pos hvP] at hcov_v; split_ifs at hcov_v <;> omega
            · by_cases hv10 : v ∈ V10
              · have hd2v : 2 ≤ dT v := by by_contra h; exact hvP (mem_filter.mpr ⟨hv10, by omega⟩)
                omega
              · have hvu : v ∈ ({u₀, u₁} : Finset (Fin 13)) := by by_contra hnot; exact hv10 (mem_sdiff.mpr ⟨hvV', hnot⟩)
                have hd2u : 2 ≤ dT v := by
                  rcases mem_insert.mp hvu with rfl | h1; exact hdu0_ge2; rw [mem_singleton.mp h1]; exact hdu1_ge2
                omega
        · intro v hrem6
          by_contra hnot3; push Not at hnot3
          have hvne0 : v ≠ H.v0 := fun h => by
            subst h; have h12 := deg_le_12_any L hsize hlin hcov H.v0
            have hsub : univ.image H.starTri ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∈ b := fun b hb => by
              obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
            have hc := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hc
            have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e) (univ.biUnion N0); omega
          have hvV' : v ∈ V' := mem_erase.mpr ⟨hvne0, mem_univ v⟩
          have hd2 := hd2_formula v hvV'
          have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
          have hcov_v := hN0_cov v
          by_cases hvP : v ∈ P
          · have hd1 := hP_all1 v hvP; have hq0 := hP_q0 v hvP
            dsimp only [need7] at hcov_v; rw [if_pos hvP, if_neg (by tauto)] at hcov_v; omega
          · by_cases hv10 : v ∈ V10
            · have hd2v : 2 ≤ dT v := by by_contra h; exact hvP (mem_filter.mpr ⟨hv10, by omega⟩)
              have hvb4 : v ∈ b4 := hb4_eq_comp (mem_sdiff.mpr ⟨hv10, hvP⟩)
              have hq1 : 1 ≤ q4 v := card_pos.mpr ⟨b4, mem_filter.mpr ⟨mem_filter.mpr ⟨hb4T, hb4c⟩, hvb4⟩⟩
              omega
            · have hvu : v ∈ ({u₀, u₁} : Finset (Fin 13)) := by by_contra hnot; exact hv10 (mem_sdiff.mpr ⟨hvV', hnot⟩)
              have hd2u : 2 ≤ dT v := by
                rcases mem_insert.mp hvu with rfl | h1; exact hdu0_ge2; rw [mem_singleton.mp h1]; exact hdu1_ge2
              have hvb4 : v ∈ b4 := huA_b4 v hvu hnot3.2.2
              have hq1 : 1 ≤ q4 v := card_pos.mpr ⟨b4, mem_filter.mpr ⟨mem_filter.mpr ⟨hb4T, hb4c⟩, hvb4⟩⟩
              omega
lemma close_k7_C2_T6_n4_1 {L : Finset Block13} (H : D6Star L)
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
    (hT6 : T.card = 6)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (c0 : Fin 6) (hC2 : ∀ t ∈ T, c0 ∈ H.hit t) :
    False := by
  by_cases hno5 : ∀ u ∈ (H.starTri c0).erase H.v0, (T.filter fun b => u ∈ b).card ≤ 4
  · exact close_k7_C2_T6_le4_n4_1 H hsize hlin hcov hb4 hMcore T hT_def hT6 hn4_1 c0 hC2 hno5
  ·
    let L3 := L.filter fun b => 3 ≤ b.card
    have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
    have hP0_card : ((H.starTri c0).erase H.v0).card = 2 := by
      rw [card_erase_of_mem (H.hstar_v0 c0), H.hstar_card c0]
    obtain ⟨u₀, u₁, hu01, hP0_eq⟩ := card_eq_two.mp hP0_card
    have hsplit_T : ∀ t ∈ T, (u₀ ∈ t ∧ u₁ ∉ t) ∨ (u₁ ∈ t ∧ u₀ ∉ t) := by
      intro t ht
      obtain ⟨x, hxt, hxcol⟩ := mem_image.mp (hC2 t ht)
      have hv0t : H.v0 ∉ t := (mem_filter.mp (hT_sub ht)).2
      have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
      have hxs : x ∈ (H.starTri c0).erase H.v0 := mem_erase.mpr ⟨hxne, hxcol ▸ H.hcol_mem x hxne⟩
      rw [hP0_eq, mem_insert, mem_singleton] at hxs
      have hnotboth : ¬ (u₀ ∈ t ∧ u₁ ∈ t) := fun ⟨h0, h1⟩ => by
        have hts : t ≠ H.starTri c0 := fun h => hv0t (h ▸ H.hstar_v0 c0)
        have hsub : ({u₀, u₁} : Block13) ⊆ t ∩ H.starTri c0 :=
          insert_subset (mem_inter.mpr ⟨h0, (mem_erase.mp (hP0_eq.symm ▸ mem_insert_self _ _)).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1, (mem_erase.mp (hP0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩))
        have hc := (card_le_card hsub).trans (hlin t (mem_filter.mp (mem_filter.mp (hT_sub ht)).1).1
          (H.starTri c0) (mem_filter.mp (H.hstar_mem c0)).1 hts)
        rw [card_pair hu01] at hc; omega
      rcases hxs with rfl | rfl
      · exact Or.inl ⟨hxt, fun h1 => hnotboth ⟨hxt, h1⟩⟩
      · exact Or.inr ⟨hxt, fun h0 => hnotboth ⟨h0, hxt⟩⟩
    have hsum_u : (T.filter fun b => u₀ ∈ b).card + (T.filter fun b => u₁ ∈ b).card = 6 := by
      have hdj : Disjoint (T.filter fun b => u₀ ∈ b) (T.filter fun b => u₁ ∈ b) :=
        disjoint_filter.mpr fun b hb h0 h1 => by rcases hsplit_T b hb with ⟨_, hn1⟩ | ⟨_, hn0⟩; exact hn1 h1; exact hn0 h0
      have hun : (T.filter fun b => u₀ ∈ b) ∪ (T.filter fun b => u₁ ∈ b) = T := by
        ext b; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hb => by
          rcases hsplit_T b hb with ⟨h0, _⟩ | ⟨h1, _⟩; exact Or.inl ⟨hb, h0⟩; exact Or.inr ⟨hb, h1⟩⟩
      rw [← card_union_of_disjoint hdj, hun, hT6]
    have hle5 : ∀ u ∈ ({u₀, u₁} : Block13), (T.filter fun b => u ∈ b).card ≤ 5 := fun u hu => by
      by_contra hgt
      have h6 : (T.filter fun b => u ∈ b).card = 6 := by
        have := card_le_card (filter_subset (fun b : Block13 => u ∈ b) T); omega
      have hall : ∀ t ∈ T, u ∈ t := fun t ht => by
        have heq : T.filter (fun b => u ∈ b) = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hm : t ∈ T.filter fun b => u ∈ b := by rwa [heq]
        exact (mem_filter.mp hm).2
      have hdj : Set.PairwiseDisjoint (T : Set Block13) (fun t => t.erase u) := fun t₁ h₁ t₂ h₂ hne => by
        rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
        have hsub : ({x, u} : Block13) ⊆ t₁ ∩ t₂ := insert_subset (mem_inter.mpr ⟨(mem_erase.mp hx₁).2, (mem_erase.mp hx₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hall t₁ h₁, hall t₂ h₂⟩))
        have hc := card_le_card hsub; rw [card_pair (mem_erase.mp hx₁).1] at hc
        have := hlin t₁ (mem_filter.mp (mem_filter.mp (hT_sub h₁)).1).1 t₂ (mem_filter.mp (mem_filter.mp (hT_sub h₂)).1).1 hne; omega
      have hsub_V10 : T.biUnion (fun t => t.erase u) ⊆ (univ.erase H.v0) \ {u₀, u₁} := fun x hx => by
        obtain ⟨t, htT, hxt⟩ := mem_biUnion.mp hx
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h0 => (mem_filter.mp (hT_sub htT)).2 (h0 ▸ (mem_erase.mp hxt).2), mem_univ x⟩, fun hm => ?_⟩
        rcases mem_insert.mp hu with rfl | hu1
        · rcases mem_insert.mp hm with rfl | hx1
          · exact (mem_erase.mp hxt).1 rfl
          · rcases hsplit_T t htT with ⟨_, hn1⟩ | ⟨_, hn0⟩
            · exact hn1 (mem_singleton.mp hx1 ▸ (mem_erase.mp hxt).2)
            · exact hn0 (hall t htT)
        · rw [mem_singleton.mp hu1] at hall hxt
          rcases mem_insert.mp hm with rfl | hx1
          · rcases hsplit_T t htT with ⟨_, hn1⟩ | ⟨_, hn0⟩
            · exact hn1 (hall t htT)
            · exact hn0 (mem_erase.mp hxt).2
          · exact (mem_erase.mp hxt).1 (mem_singleton.mp hx1)
      have hge12 : 12 ≤ (T.biUnion fun t => t.erase u).card := by
        rw [card_biUnion hdj]
        calc 12 = ∑ _t ∈ T, 2 := by rw [sum_const, smul_eq_mul, hT6]
          _ ≤ ∑ t ∈ T, (t.erase u).card := sum_le_sum fun t ht => by
              rw [card_erase_of_mem (hall t ht)]
              have := (mem_filter.mp (mem_filter.mp (hT_sub ht)).1).2; omega
      have hle10 : (T.biUnion fun t => t.erase u).card ≤ 10 := by
        have hV'12 : (univ.erase H.v0 : Finset (Fin 13)).card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        have huV' : ({u₀, u₁} : Finset (Fin 13)) ⊆ univ.erase H.v0 := fun x hx => by
          rw [← hP0_eq] at hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
        have hc := card_le_card hsub_V10; rw [card_sdiff_of_subset huV', hV'12, card_pair hu01] at hc; exact hc
      omega
    push Not at hno5
    obtain ⟨u, huP0, hdu5⟩ := hno5
    rw [hP0_eq] at huP0
    have hu_le5 := hle5 u huP0
    rcases mem_insert.mp huP0 with hu0 | hu1
    · rw [hu0] at hdu5 hu_le5
      exact close_k7_C2_T6_d5_helper H hsize hlin hcov hb4 hMcore T hT_def hT6 hn4_1 c0 u₀ u₁ hu01 hP0_eq hsplit_T (by omega) (by omega)
    · rw [mem_singleton.mp hu1] at hdu5 hu_le5
      exact close_k7_C2_T6_d5_helper H hsize hlin hcov hb4 hMcore T hT_def hT6 hn4_1 c0 u₁ u₀ hu01.symm
        (hP0_eq.trans (pair_comm u₀ u₁)) (fun t ht => (hsplit_T t ht).symm) (by omega) (by omega)
end E19D6N4C2T6One
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hge12 hle13 _hLlo _hLhi _hW12 hex4 v0 hv0 hC2
  exfalso
  open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4C3One E19D6N4C2T7One E19D6N4C2T6One in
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
    obtain ⟨s, hsL3, hvs, hsall⟩ := hC2
    obtain ⟨c0, hc0⟩ := H.hstar_all s hsL3 hvs
    have hC2' : ∀ t ∈ T, c0 ∈ H.hit t := fun t htT => by
      obtain ⟨htL3, hnv0⟩ := mem_filter.mp htT
      have hne := hsall t htL3 hnv0
      rw [← hc0, inter_comm] at hne
      exact (H.hit_mem_iff t hnv0 c0).mpr hne
    by_cases hT7 : T.card = 7
    · exact close_k7_C2_T7_n4_1 H hsize hlin hcov hb4 hMcore T hT_def hT7 hn4_1 c0 hC2'
    · have hT6 : T.card = 6 := by omega
      exact close_k7_C2_T6_n4_1 H hsize hlin hcov hb4 hMcore T hT_def hT6 hn4_1 c0 hC2'
  exact hrun
