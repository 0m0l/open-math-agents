import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H4` (`n = 13`, `n_4 = 1`, `Δ = 6`, `|L_3| = 13`, `¬C2`, `OptA`)

Uses the shared `D6Star` engine, `exists_k6_l1`, `close_of_k7_precover_free4`,
`opta_max_load_le_8_n4_1`, `exists_good_triple_t0_n4_1`, `opta_choose_Out_s_n4_1`,
`opta_peel_fin6_n4_1`, and `close_k7_T7_notC2_n4_1` to derive `False` from `hMcore`.
-/

namespace E19D6N4Engine
open Finset
open scoped Classical
lemma mf1 {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} (h : a ∈ s.filter p) : a ∈ s ∧ p a := mem_filter.mp h
lemma mf2 {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} (h : a ∈ s ∧ p a) : a ∈ s.filter p := mem_filter.mpr h
lemma ms1 {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ s \ t) : a ∈ s ∧ a ∉ t := mem_sdiff.mp h
lemma ms2 {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ s ∧ a ∉ t) : a ∈ s \ t := mem_sdiff.mpr h
lemma me1 {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (h : a ∈ s.erase b) : a ≠ b ∧ a ∈ s := mem_erase.mp h
lemma me2 {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (h : a ≠ b ∧ a ∈ s) : a ∈ s.erase b := mem_erase.mpr h
lemma mi1 {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ s ∩ t) : a ∈ s ∧ a ∈ t := mem_inter.mp h
lemma mi2 {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ s ∧ a ∈ t) : a ∈ s ∩ t := mem_inter.mpr h
lemma mme {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (h : a ∈ s.erase b) : a ∈ s := mem_of_mem_erase h
lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card ≤ t.card := card_le_card h
lemma escl {α : Type*} {s t : Finset α} (h1 : s ⊆ t) (h2 : t.card ≤ s.card) : s = t := eq_of_subset_of_card_le h1 h2
lemma nme {α : Type*} (a : α) : a ∉ (∅ : Finset α) := notMem_empty a
lemma cem {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := card_erase_of_mem h
lemma cin {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (h : a ∉ s) : (insert a s).card = s.card + 1 := card_insert_of_notMem h
lemma cud {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := card_union_of_disjoint h
lemma css {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card = t.card - s.card := card_sdiff_of_subset h
lemma mg1 {α : Type*} {a b : α} (h : a ∈ ({b} : Finset α)) : a = b := mem_singleton.mp h
lemma mu1 {α : Type*} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ s ∪ t) : a ∈ s ∨ a ∈ t := mem_union.mp h
lemma mj1 {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β} {b : β} (h : b ∈ s.image f) : ∃ a ∈ s, f a = b := mem_image.mp h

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
      insert_subset (mi2 ⟨(mf1 ha).2, (mf1 hb).2⟩)
        (singleton_subset_iff.mpr (mi2 ⟨(me1 hxa).2, (me1 hxb).2⟩))
    have hle := (clc hsub).trans (hlin a (mf1 ha).1 b (mf1 hb).1 hne)
    rw [card_pair (me1 hxa).1.symm] at hle; omega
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
    rw [card_biUnion hpw, cem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mf1 h2).2.1
    have := (mf1 (mf1 h3).1).2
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
            rw [cem (mf1 hb).2.2, (mf1 hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mf1 (mf1 hb).1).2
            rw [cem (mf1 hb).2]; omega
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
      insert_subset (mi2 ⟨(mf1 ha).2, (mf1 hb).2⟩)
        (singleton_subset_iff.mpr (mi2 ⟨(me1 hxa).2, (me1 hxb).2⟩))
    have hle := (clc hsub).trans (hlin a (mf1 ha).1 b (mf1 hb).1 hne)
    rw [card_pair (me1 hxa).1.symm] at hle; omega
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
    rw [card_biUnion hpw, cem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  let B4 := (L.filter fun b => b.card = 4).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mf1 h2).2.1
    have := (mf1 (mf1 h3).1).2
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
            rw [cem (mf1 hb).2.2, (mf1 hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + B4.card := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b.card = 4 then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mf1 (mf1 hb).1).2
        have hle := hb4 b (mf1 (mf1 hb).1).1
        rw [cem (mf1 hb).2]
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
      insert_subset (mi2 ⟨(mf1 ha).2, (mf1 hb).2⟩)
        (singleton_subset_iff.mpr (mi2 ⟨(me1 hxa).2, (me1 hxb).2⟩))
    have hle := (clc hsub).trans (hlin a (mf1 (mf1 ha).1).1
      b (mf1 (mf1 hb).1).1 hne)
    rw [card_pair (me1 hxa).1.symm] at hle; omega
  have hsub_u : Star.biUnion (fun b => b.erase v0) ⊆ univ.erase v0 := fun x hx => by
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    exact me2 ⟨(me1 hxb).1, mem_univ x⟩
  have hsum_le : ∑ b ∈ Star, (b.erase v0).card ≤ 12 := by
    have hc := clc hsub_u
    rw [card_biUnion hpw, cem (mem_univ v0), card_univ, Fintype.card_fin] at hc
    exact hc
  have hge2 : ∀ b ∈ Star, 2 ≤ (b.erase v0).card := fun b hb => by
    have h1 := (mf1 (mf1 hb).1).2
    rw [cem (mf1 hb).2]; omega
  have heq2 : ∀ b ∈ Star, (b.erase v0).card = 2 := by
    intro b hb
    by_contra hne
    have hgt : 3 ≤ (b.erase v0).card := by have := hge2 b hb; omega
    have hsum_ge : 13 ≤ ∑ x ∈ Star, (x.erase v0).card := by
      rw [← add_sum_erase Star (fun x => (x.erase v0).card) hb]
      have hrest : 2 * (Star.erase b).card ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := by
        calc 2 * (Star.erase b).card = ∑ _x ∈ Star.erase b, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := sum_le_sum fun x hx => hge2 x (mme hx)
      rw [cem hb, hStar6] at hrest; omega
    omega
  have hcard3 : ∀ b ∈ Star, b.card = 3 := fun b hb => by
    have h1 := heq2 b hb
    rw [cem (mf1 hb).2] at h1
    have := (mf1 (mf1 hb).1).2; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = univ.erase v0 := by
    refine escl hsub_u ?_
    rw [card_biUnion hpw, cem (mem_univ v0), card_univ, Fintype.card_fin]
    have hsum12 : ∑ b ∈ Star, (b.erase v0).card = 12 := by
      calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => heq2 b hb
        _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
    omega
  have hcov_v : ∀ v : Fin 13, v ≠ v0 → ∃ c : Fin 6, v ∈ starTri c := by
    intro v hne
    have hvmem : v ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq.symm ▸ me2 ⟨hne, mem_univ v⟩
    obtain ⟨b, hbS, hvb⟩ := mem_biUnion.mp hvmem
    exact ⟨eqv.symm ⟨b, hbS⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]; exact (me1 hvb).2⟩
  let colOf : Fin 13 → Fin 6 := fun v => if h : v ≠ v0 then (hcov_v v h).choose else 0
  refine ⟨⟨v0, starTri, colOf,
    fun c => (mf1 (eqv c).2).1,
    fun c => hcard3 _ (eqv c).2,
    fun c => (mf1 (eqv c).2).2,
    fun c1 c2 h => eqv.injective (Subtype.ext h),
    fun b hbL3 hvb => ⟨eqv.symm ⟨b, mf2 ⟨hbL3, hvb⟩⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]⟩,
    fun v hv => by dsimp only [colOf]; rw [dif_pos hv]; exact (hcov_v v hv).choose_spec,
    fun v hv c hvc => by
      dsimp only [colOf]; rw [dif_pos hv]
      set c1 := (hcov_v v hv).choose
      have hvc1 : v ∈ starTri c1 := (hcov_v v hv).choose_spec
      by_contra hne
      have hst_ne : starTri c1 ≠ starTri c := fun h => hne (eqv.injective (Subtype.ext h))
      have hsub : ({v0, v} : Block13) ⊆ starTri c1 ∩ starTri c :=
        insert_subset (mi2 ⟨(mf1 (eqv c1).2).2, (mf1 (eqv c).2).2⟩)
          (singleton_subset_iff.mpr (mi2 ⟨hvc1, hvc⟩))
      have hle := (clc hsub).trans (hlin (starTri c1) (mf1 (mf1 (eqv c1).2).1).1
        (starTri c) (mf1 (mf1 (eqv c).2).1).1 hst_ne)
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
    obtain ⟨x, hxt, rfl⟩ := mj1 hc
    exact ⟨x, mi2 ⟨hxt, H.hcol_mem x (fun h => hv0t (h ▸ hxt))⟩⟩
  · rintro ⟨x, hx⟩
    have hxt := (mi1 hx).1
    have hxs := (mi1 hx).2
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
  have htL : t ∈ L := (mf1 (mf1 htT).1).1
  have hv0t : H.v0 ∉ t := (mf1 htT).2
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
    insert_subset (mi2 ⟨mem_coe.mp hx, hxs⟩)
      (singleton_subset_iff.mpr (mi2 ⟨mem_coe.mp hy, hys⟩))
  have hle := (clc hsub).trans (hlin t htL (H.starTri c) (mf1 (H.hstar_mem c)).1 hts)
  rw [card_pair hne] at hle; omega
lemma D6Star.avail_card_eq {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (t : Block13) (htT : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.avail t).card = 6 - t.card := by
  rw [D6Star.avail, css (subset_univ _), card_univ, Fintype.card_fin,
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
  have hP1 : P1.card = 2 := by rw [cem (H.hstar_v0 c₁), H.hstar_card c₁]
  have hP2 : P2.card = 2 := by rw [cem (H.hstar_v0 c₂), H.hstar_card c₂]
  have hpair : ∀ t ∈ F, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := by
    intro t ht
    have htT := (mf1 ht).1
    have hv0not : H.v0 ∉ t := (mf1 htT).2
    obtain ⟨x1, hx1t, hx1c⟩ := mj1 (mf1 ht).2.1
    obtain ⟨x2, hx2t, hx2c⟩ := mj1 (mf1 ht).2.2
    have hx1ne : x1 ≠ H.v0 := fun h => hv0not (h ▸ hx1t)
    have hx2ne : x2 ≠ H.v0 := fun h => hv0not (h ▸ hx2t)
    exact ⟨(x1, x2), mem_product.mpr ⟨me2 ⟨hx1ne, hx1c ▸ H.hcol_mem x1 hx1ne⟩,
      me2 ⟨hx2ne, hx2c ▸ H.hcol_mem x2 hx2ne⟩⟩, hx1t, hx2t⟩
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
          have h1c := H.hcol_unique p.1 (me1 (mem_product.mp hp1).1).1 c₁ (me1 (mem_product.mp hp1).1).2
          have h2c := H.hcol_unique p.2 (me1 (mem_product.mp hp1).2).1 c₂ (me1 (mem_product.mp hp1).2).2
          exact hne (h1c.symm.trans (hpeq ▸ h2c))
        have hsub : ({p.1, p.2} : Block13) ⊆ t1 ∩ t2 :=
          insert_subset (mi2 ⟨hp_in1.1, hp_in2.1⟩)
            (singleton_subset_iff.mpr (mi2 ⟨hp_in1.2, hp_in2.2⟩))
        have hc := (clc hsub).trans (hlin t1 (mf1 (mf1 (mf1 h1').1).1).1
          t2 (mf1 (mf1 (mf1 h2').1).1).1 htne)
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
    have heEv := (mf1 he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mf1 he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (escl
      (insert_subset (mf1 heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mf1 heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mf1 (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mf1 (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mf1 heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mi2 ⟨(mf1 heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mi2 ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (clc hsub).trans (hlin e (mf1 heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, me2 ⟨hwne_v0, hwSc⟩, he_eq⟩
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
    have heEv := (mf1 he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mf1 he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (escl
      (insert_subset (mf1 heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mf1 heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mf1 (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mf1 (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mf1 heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mi2 ⟨(mf1 heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mi2 ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (clc hsub).trans (hlin e (mf1 heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    have hwne_w0 : w ≠ w0 := by
      intro hww0
      have hBL : B ∈ L := (mf1 hBL3).1
      have hB3 : 3 ≤ B.card := (mf1 hBL3).2
      have hene : e ≠ B := fun h => by have := (mf1 heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ B :=
        insert_subset (mi2 ⟨(mf1 heEv).2.2, hvB⟩)
          (singleton_subset_iff.mpr (mi2 ⟨hwe, hww0.symm ▸ hw0B⟩))
      have hle := (clc hsub).trans (hlin e (mf1 heEv).1 B hBL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, me2 ⟨hwne_w0, me2 ⟨hwne_v0, hwSc⟩⟩, he_eq⟩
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
  rw [cem hw0Sc] at hbad_le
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
    exact ⟨∅, empty_subset E, fun _ h => absurd h (nme _), fun i => Fin.elim0 i⟩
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
      hM0match e₁ (mf1 h1).1 e₂ (mf1 h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mj1 hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mf2 ⟨heM0, ⟨f' i, mi2 ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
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
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mf1 he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := escl inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (clc hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mf1 h1).1
            have he2 := hE2 e₂ (mf1 h2).1
            have hvw : v ≠ w := (me1 hw1).1.symm
            have h1eq : e₁ = {v, w} := (escl
              (insert_subset (mf1 h1).2 (singleton_subset_iff.mpr (me1 hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (escl
              (insert_subset (mf1 h2).2 (singleton_subset_iff.mpr (me1 hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [cem (mf1 he).2, hE2 e (mf1 he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := clc (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mf1 hevw_Ev).1
      have hv_evw : v ∈ evw := (mf1 hevw_Ev).2
      have hvw_ne : v ≠ w := (me1 hw_er).1.symm
      have hw_evw : w ∈ evw := (me1 hw_er).2
      have hevw_eq : evw = {v, w} := (escl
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
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact ms2 ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset Block13 := insert ({v, w} : Block13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mme he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mme he) (me1 he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mme h1') e₂ (mme h2') hne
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
              have he_eq : e = {u, w} := (escl hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (me2 ⟨hene0, heM'⟩), hue⟩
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
        · exact absurd hc (nme e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (nme _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (nme e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mf1 ht).2.1; omega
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
      (mf1 (ms1 (mf1 he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mi1 he).2; exact ⟨i, hi⟩
      let g : Block13 → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mf1 (mi1 he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mf1 (mi1 (mem_coe.mp h1)).1).2.2 (mf1 (mi1 (mem_coe.mp h2)).1).2.2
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
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mf1 hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := ms1 he
        obtain ⟨he2v, hdj⟩ := mf1 heA
        obtain ⟨heL, hec2, hve⟩ := mf1 he2v
        exact mf2 ⟨mf2 ⟨ms2 ⟨mf2 ⟨heL, hec2⟩, fun hu => henotU (mi2 ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (ms2 ⟨he, h⟩)
        exact (clc hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert clc hsub_av using 2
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
      (ms1 (mf1 (hMnewE h1)).1).2 h2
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
        rw [hti]; exact (mf1 (hMnewE he)).2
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
            rw [mg1 h1] at h2; have := (mf1 h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, cud hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        clc (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mj1 (hAf ▸ hvA)
          have hiI : i ∈ Iact := mf2 ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (ms1 (mf1 (hMnewE heMnew)).1).1
            exact mf2 ⟨(mf1 heL2).1, (mf1 heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mi1 h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mi2 ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := clc hsub_ins
          rw [cin he_not_prev] at hinc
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
      obtain ⟨heE, hxe, heB⟩ := mf1 he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (escl
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (clc hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (clc (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (clc (mf1 he).2.2).trans hB1
      rw [hE2 e (mf1 he).1] at this; omega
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
    intro v hv; obtain ⟨j, hj, rfl⟩ := mj1 hv
    exact mf2 ⟨(e0 (perm j)).2, (hmono j i (mf1 hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mf1 hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mf2 ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (clc hsub_le).trans (hcnt i.1); omega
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
        fun hm => hv_notin t (mme hm)
      rw [cin hnot, cem (hv_in t), hSc (v t)]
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
        rw [hfilt, cem (mf2 ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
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
            intro hm; have := (mf1 hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, cin hnotmem]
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
            mf2 ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mf1 (me1 hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, cin hnotmem_in, cem hmem_out]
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
    exact card_pos.mpr ⟨v t0, mf2 ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (me2 ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (me2 ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (me1 hc).1
      have hne1 : c ≠ c_hi := (me1 (me1 hc).2).1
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
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (ms1 (hsub hc)).2 hcf⟩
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
  refine ⟨R, mf2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mf1 hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mf1 hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mf2 ⟨mem_univ _, Relation.ReflTransGen.tail (mf1 hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)
end E19D6N4Engine
namespace E19D6N4Color
open Finset E19D6N4Engine
open scoped Classical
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
      have ht04 := hb4 t0.1 (mf1 (mf1 (hT_sub t0.2)).1).1
      have := clc hsub; omega
    have hA_leT : A.card ≤ T.card := (clc (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
    rcases hU_cases with hU2 | hU3 | hU4 | hU5
    ·
      have hsub4 : A.image Subtype.val ⊆ T.filter fun b => b.card = 4 := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mj1 ht
        refine mf2 ⟨t'.2, ?_⟩
        have hav := H.avail_card_eq hlin t'.1 (hT_sub t'.2)
        have hleU := clc (subset_biUnion_of_mem (fun x : ↑T => H.avail x.1) ht'A)
        have h4 := hb4 t'.1 (mf1 (mf1 (hT_sub t'.2)).1).1
        have h3 := (mf1 (mf1 (hT_sub t'.2)).1).2
        change (H.avail t'.1).card ≤ U.card at hleU; omega
      have hc := (clc hsub4).trans hn4
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    ·
      let S3 : Finset (Fin 6) := Finset.univ \ U
      have hS3 : S3.card = 3 := by
        rw [css (subset_univ _), card_univ, Fintype.card_fin, hU3]
      have hsub : A.image Subtype.val ⊆ T.filter fun t => S3 ⊆ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mj1 ht
        refine mf2 ⟨t'.2, fun c hc => ?_⟩
        have hcnotU := (ms1 hc).2
        have hcnotav : c ∉ H.avail t'.1 := fun h => hcnotU (mem_biUnion.mpr ⟨t', ht'A, h⟩)
        simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav
        exact hcnotav
      have hc := (clc hsub).trans (hnoC3 S3 hS3)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    ·
      have hcomp2 : (Finset.univ \ U).card = 2 := by
        rw [css (subset_univ _), card_univ, Fintype.card_fin, hU4]
      obtain ⟨c₁, c₂, hcne, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mj1 ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (ms1 hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mf2 ⟨hT_sub t'.2,
          hnotU c₁ (hcomp_eq ▸ mem_insert_self c₁ {c₂}),
          hnotU c₂ (hcomp_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
      have hc := (clc hsub).trans (H.card_hit_two_le_four hlin c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    ·
      have hT6 : T.card = 6 := by omega
      have hAuniv : A = Finset.univ := escl (subset_univ A)
        (by rw [card_univ, Fintype.card_coe]; omega)
      have hcomp1 : (Finset.univ \ U).card = 1 := by
        rw [css (subset_univ _), card_univ, Fintype.card_fin, hU5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT, hc0av⟩ := hnoC2 hT6 c0
      have hc0U : c0 ∈ U := mem_biUnion.mpr ⟨⟨t, htT⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U := (ms1 (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↑T => H.avail t.1)).mp hhall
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
          exact ⟨fun h => h.2, fun h => ⟨fun heq => (mf1 (hF_sub hb)).2 (heq ▸ h), h⟩⟩
        rw [heq]
    _ = ∑ b ∈ F, (3 + if b.card = 4 then 1 else 0) := sum_congr rfl fun b hb => by
        have h3 := (mf1 (mf1 (hF_sub hb)).1).2
        have h4 := hb4 b (mf1 (mf1 (hF_sub hb)).1).1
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
  have hvne : v ≠ H.v0 := (me1 hv).1
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
  have hL3_eq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) =
      insert (H.starTri (H.colOf v)) (T.filter fun b => v ∈ b) := by
    ext b; simp only [mem_filter, mem_insert, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb3⟩, hvb⟩
      by_cases hv0b : H.v0 ∈ b
      · obtain ⟨c, rfl⟩ := H.hstar_all b (mf2 ⟨hbL, hb3⟩) hv0b
        exact Or.inl (congrArg H.starTri (H.hcol_unique v hvne c hvb).symm)
      · exact Or.inr ⟨⟨⟨hbL, hb3⟩, hv0b⟩, hvb⟩
    · rintro (rfl | ⟨⟨⟨hbL, hb3⟩, _⟩, hvb⟩)
      · exact ⟨mf1 (H.hstar_mem _), H.hcol_mem v hvne⟩
      · exact ⟨⟨hbL, hb3⟩, hvb⟩
  have hnot : H.starTri (H.colOf v) ∉ T.filter fun b => v ∈ b := fun h =>
    (mf1 (hT_sub (mf1 h).1)).2 (H.hstar_v0 _)
  have hL3_card : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card =
      1 + (T.filter fun b => v ∈ b).card := by
    rw [hL3_eq, cin hnot]; omega
  have hL4_eq : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) =
      (T.filter fun b => b.card = 4).filter fun b => v ∈ b := by
    ext b; simp only [mem_filter, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb4v⟩, hvb⟩
      refine ⟨⟨⟨⟨hbL, by omega⟩, fun hv0b => ?_⟩, hb4v⟩, hvb⟩
      obtain ⟨c, hc⟩ := H.hstar_all b (mf2 ⟨hbL, by omega⟩) hv0b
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
      have hnot : c₂ ∉ (S i).erase c₁ := fun h => hc₂notS (mme h)
      rw [cin hnot, cem hc₁, hSc i]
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
    have hmem_v : v ∈ univ.filter fun i => c₁ ∈ S i := mf2 ⟨mem_univ v, hc₁⟩
    rw [heq, cem hmem_v]
    have := card_pos.mpr ⟨v, hmem_v⟩; omega
  have hcnt_c2 : (univ.filter fun i => c₂ ∈ S' i).card = (univ.filter fun i => c₂ ∈ S i).card + 1 := by
    have heq : (univ.filter fun i => c₂ ∈ S' i) = insert v (univ.filter fun i => c₂ ∈ S i) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, S']
      by_cases hi : i = v
      · subst hi; rw [Function.update_self, mem_insert]; simp
      · rw [Function.update_of_ne hi]; simp [hi]
    have hnot_v : v ∉ univ.filter fun i => c₂ ∈ S i := fun h => hc₂notS (mf1 h).2
    rw [heq, cin hnot_v]
  have hE1_eq : ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 := by
    have hsplit : ∀ f : Fin k → ℕ, ∑ c : Fin k, f c = f c₁ + f c₂ + ∑ c ∈ (univ.erase c₁).erase c₂, f c := fun f => by
      rw [← add_sum_erase univ f (mem_univ c₁)]
      rw [← add_sum_erase (univ.erase c₁) f (me2 ⟨hne.symm, mem_univ c₂⟩)]
      ring
    rw [hsplit, hsplit]
    have hrest : ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hcnt_other c (me1 (me1 hc).2).1 (me1 hc).1]
    rw [hrest]
    have h1 : (univ.filter fun i => c₁ ∈ S' i).card + weight c₁ = load c₂ := by dsimp only [load] at heq1 ⊢; omega
    have h2 : (univ.filter fun i => c₂ ∈ S' i).card + weight c₂ = load c₁ := by dsimp only [load] at heq1 ⊢; omega
    rw [h1, h2]; dsimp only [load]; ring
  have hE2 := hmin2 S' hS'c hS'd hE1_eq
  rw [← add_sum_erase univ (fun i => ∑ c ∈ S i, pen i c) (mem_univ v),
      ← add_sum_erase univ (fun i => ∑ c ∈ S' i, pen i c) (mem_univ v)] at hE2
  have hrest2 : ∑ i ∈ univ.erase v, ∑ c ∈ S' i, pen i c = ∑ i ∈ univ.erase v, ∑ c ∈ S i, pen i c :=
    sum_congr rfl fun i hi => by dsimp only [S']; rw [Function.update_of_ne (me1 hi).1]
  rw [hrest2] at hE2
  have hv_le : ∑ c ∈ S v, pen v c ≤ ∑ c ∈ S' v, pen v c := by omega
  dsimp only [S'] at hv_le; rw [Function.update_self] at hv_le
  have hnot2 : c₂ ∉ (S v).erase c₁ := fun h => hc₂notS (mme h)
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
        obtain ⟨x, _, rfl⟩ := mj1 hy; exact ⟨x, rfl⟩⟩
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
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [cem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (me1 hm).1 heq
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
        · exact mme (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ me2 ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mj1 hx'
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
    rw [← cud (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
  suffices hle : (E2.filter fun e => ¬ Disjoint e B).card ≤ B.card by dsimp only [E2] at hsp hle; omega
  have hex : ∀ e ∈ E2.filter (fun e => ¬ Disjoint e B), ∃ w ∈ B, w ∈ e := fun e he => by
    obtain ⟨w, hwe, hwB⟩ := not_disjoint_iff.mp (mf1 he).2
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
      have hv1 := (mf1 (mf1 (mem_coe.mp he₁)).1).2.2
      have hv2 := (mf1 (mf1 (mem_coe.mp he₂)).1).2.2
      by_contra hne_e
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxw
        · exact mi2 ⟨hv1, hv2⟩
        · rw [mg1 hxw]; exact mi2 ⟨hwe1, hwe2⟩
      have h2c : 2 ≤ (e₁ ∩ e₂).card := by
        have := clc hsub; rwa [card_pair hne] at this
      have := hlin e₁ (mf1 (mf1 (mem_coe.mp he₁)).1).1
        e₂ (mf1 (mf1 (mem_coe.mp he₂)).1).1 hne_e
      omega)
lemma avail_lb_no_v0_hit {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (B A : Block13) (hAL : A ∈ L) (hA3 : 3 ≤ A.card)
    (v : Fin 13) (hvB : v ∉ B) (hvA : v ∈ A) (hAB : (A ∩ B).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card + B.card := by
  obtain ⟨w₀, hw₀⟩ := hAB
  have hw₀A := (mi1 hw₀).1; have hw₀B := (mi1 hw₀).2
  have hvw₀ : v ≠ w₀ := fun h => hvB (h ▸ hw₀B)
  let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  have hsp : (E2.filter fun e => Disjoint e B).card + (E2.filter fun e => ¬ Disjoint e B).card = E2.card := by
    rw [← cud (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
  suffices hle : (E2.filter fun e => ¬ Disjoint e B).card ≤ (B.erase w₀).card by
    have he := cem hw₀B; have hpos : 1 ≤ B.card := card_pos.mpr ⟨w₀, hw₀B⟩
    dsimp only [E2] at hsp hle; omega
  have hex : ∀ e ∈ E2.filter (fun e => ¬ Disjoint e B), ∃ w ∈ B.erase w₀, w ∈ e := fun e he => by
    obtain ⟨w, hwe, hwB⟩ := not_disjoint_iff.mp (mf1 he).2
    have heL := (mf1 (mf1 he).1).1
    have he2 := (mf1 (mf1 he).1).2.1
    have hve := (mf1 (mf1 he).1).2.2
    have hww₀ : w ≠ w₀ := by
      intro h; subst w
      have hne_eA : e ≠ A := fun h => by rw [h] at he2; omega
      have hsub : ({v, w₀} : Finset (Fin 13)) ⊆ e ∩ A := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx2
        · exact mi2 ⟨hve, hvA⟩
        · rw [mg1 hx2]; exact mi2 ⟨hwe, hw₀A⟩
      have h2c := clc hsub; rw [card_pair hvw₀] at h2c
      have := hlin e heL A hAL hne_eA; omega
    exact ⟨w, me2 ⟨hww₀, hwB⟩, hwe⟩
  refine card_le_card_of_injOn (fun e => if h : ∃ w ∈ B.erase w₀, w ∈ e then h.choose else v)
    (fun e he => by
      have h := hex e (mem_coe.mp he)
      dsimp only; rw [dif_pos h]; exact mem_coe.mpr h.choose_spec.1)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h1 := hex e₁ (mem_coe.mp he₁); have h2 := hex e₂ (mem_coe.mp he₂)
      dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
      set w := h1.choose
      have hwB : w ∈ B := (me1 h1.choose_spec.1).2
      have hwe1 : w ∈ e₁ := h1.choose_spec.2
      have hwe2 : w ∈ e₂ := heq ▸ h2.choose_spec.2
      have hne : v ≠ w := fun h => hvB (h ▸ hwB)
      have hv1 := (mf1 (mf1 (mem_coe.mp he₁)).1).2.2
      have hv2 := (mf1 (mf1 (mem_coe.mp he₂)).1).2.2
      by_contra hne_e
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxw
        · exact mi2 ⟨hv1, hv2⟩
        · rw [mg1 hxw]; exact mi2 ⟨hwe1, hwe2⟩
      have h2c : 2 ≤ (e₁ ∩ e₂).card := by
        have := clc hsub; rwa [card_pair hne] at this
      have := hlin e₁ (mf1 (mf1 (mem_coe.mp he₁)).1).1
        e₂ (mf1 (mf1 (mem_coe.mp he₂)).1).1 hne_e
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
    exact clc (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mf2 ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mf1 hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mf2 ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩, hNmax⟩ := hmax_ex
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_le_12_any L hsize hlin hcov v
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
      have := clc hsub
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
      obtain ⟨A, rfl, hvA⟩ := (mf1 h3).2
      obtain ⟨e, heN, hve⟩ := (mf1 h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mf1 hF).2
      rcases mu1 h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mf1 h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mf1 h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsum7 : CF.card + C3.card + C2.card = 7 := by
      have hc := congrArg Finset.card hunion
      rw [cud hdisjF, cud hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mf1 hb).1⟩)
        (fun b hb => mf2 ⟨mem_univ _, ⟨⟨b, (mf1 hb).1⟩, rfl, (mf1 hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mf1 h1).1⟩ ⟨b2, (mf1 h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mi2 ⟨(mf1 h1).2, (mf1 h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mf1 hc).2
          exact ⟨A.1, mf2 ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin 7, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mi1 he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mf2 ⟨mem_univ _, e, (hex_c e he).choose_spec, (mf1 (mi1 he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_match _ e1 (hex_c e1 h1).choose_spec e2 (heq ▸ (hex_c e2 h2).choose_spec) hne)
            (mf1 (mi1 h1).1).2.2 (mf1 (mi1 h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mf1 hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mi2 ⟨mf2 ⟨(mf1 heL2).1, (mf1 heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ c hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsum7
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v => rem N v = 6) → s ∈ e := by
    intro e he heT
    by_contra hsnot
    have heL2 := (ms1 he).1
    have henotN := (ms1 he).2
    have he2 : e.card = 2 := (mf1 heL2).2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
    have huT : rem N u = 6 := (mf1 (heT (mem_insert_self u {w}))).2
    have hwT : rem N w = 6 := (mf1 (heT (mem_insert_of_mem (mem_singleton_self w)))).2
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
      have hle7 : (Fu ∪ Fw).card ≤ 7 := (clc (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      exact card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hinter_pos
    obtain ⟨hcu, hcw⟩ := mi1 hc0
    obtain ⟨huA, huE⟩ := (mf1 hcu).2
    obtain ⟨hwA, hwE⟩ := (mf1 hcw).2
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
        exact (clc hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', cin henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    clc (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mf1 hv).2; have := hM_le v; have := hrem_le6 v
      exact mf2 ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mf1 (ms1 he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)
end E19D6N4C3One
namespace E19D6N4OptAOne
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6
open scoped Classical
set_option maxHeartbeats 1200000 in
lemma opta_pair_count_bounds_n4_1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1) :
    let V' := univ.erase H.v0
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := V'.filter fun v => dT v ≤ 1
    1 ≤ P.card ∧ P.card ≤ 7 ∧
    (P.card = 5 → 1 ≤ ∑ v ∈ P, dT v ∧ 3 ≤ ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v ∧
      4 ≤ 2 * (∑ v ∈ P, dT v) + 2 * ∑ v ∈ P, q4 v) ∧
    (P.card = 6 → 4 ≤ ∑ v ∈ P, dT v ∧ 9 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v ∧
      10 ≤ 2 * (∑ v ∈ P, dT v) + 2 * ∑ v ∈ P, q4 v) ∧
    (P.card = 7 → ∑ v ∈ P, dT v = 7 ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ ∑ v ∈ P, q4 v ≤ 3) ∧
    (P.card = 5 → ∑ v ∈ P, dT v = 1 → ∑ v ∈ P, q4 v = 1 →
      ∀ b4 ∈ T, b4.card = 4 → ∀ t ∈ T, t.card = 3 → (b4 ∩ t).Nonempty) := by
  intro V' dT q4 P
  have hV'12 : V'.card = 12 := by rw [cem (mem_univ _), card_univ, Fintype.card_fin]
  let Q := V' \ P
  have hP_sub : P ⊆ V' := filter_subset _ _
  have hPQ_card : P.card + Q.card = 12 := by
    have h := card_sdiff_add_card_eq_card hP_sub
    change Q.card + P.card = V'.card at h; omega
  let T4 := T.filter fun b => b.card = 4
  let T3 := T.filter fun b => b.card = 3
  have hT_part : T = T3 ∪ T4 := by
    ext b; simp only [T3, T4, mem_union, mem_filter]
    constructor
    · intro hb
      have h3 := (mf1 (mf1 (hT_sub hb)).1).2
      have h4 := hb4 b (mf1 (mf1 (hT_sub hb)).1).1
      by_cases h : b.card = 4
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdj_34 : Disjoint T3 T4 := disjoint_filter.mpr fun _ _ h3 h4 => by omega
  have hT3_6 : T3.card = 6 := by
    have := cud hdj_34
    rw [← hT_part, hT7, hn4_1] at this; omega
  have hT4_1 : T4.card = 1 := hn4_1
  obtain ⟨b4, hb4_eq⟩ := card_eq_one.mp hT4_1
  have hb4_T4 : b4 ∈ T4 := hb4_eq.symm ▸ mem_singleton_self b4
  have hb4_T : b4 ∈ T := (mf1 hb4_T4).1
  have hb4_4 : b4.card = 4 := (mf1 hb4_T4).2
  have hb4_L : b4 ∈ L := (mf1 (mf1 (hT_sub hb4_T)).1).1
  have hsum_dT_V' : ∑ v ∈ V', dT v = 22 := by
    have h1 := sum_deg_eq_cards H hb4 T hT_sub
    change ∑ v ∈ V', dT v = 3 * T.card + T4.card at h1; omega
  have hsum_q4_V' : ∑ v ∈ V', q4 v = 4 := by
    have h1 := sum_deg_eq_cards H hb4 T4 ((filter_subset _ _).trans hT_sub)
    have h44 : T4.filter (fun b => b.card = 4) = T4 := filter_true_of_mem fun b hb => (mf1 hb).2
    rw [h44] at h1; change ∑ v ∈ V', q4 v = 3 * T4.card + T4.card at h1; omega
  have hsum_dT_PQ : ∑ v ∈ P, dT v + ∑ v ∈ Q, dT v = 22 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_dT_V']
  have hsum_q4_PQ : ∑ v ∈ P, q4 v + ∑ v ∈ Q, q4 v = 4 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_q4_V']
  have hP_ge1 : 1 ≤ P.card := by
    have hQ2 : 2 * Q.card ≤ ∑ v ∈ Q, dT v := by
      calc 2 * Q.card = ∑ _v ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Q, dT v := sum_le_sum fun v hv => by
            have hnotP := (ms1 hv).2; have hvV' := (ms1 hv).1
            by_contra hlt; exact hnotP (mf2 ⟨hvV', by omega⟩)
    omega
  let SQ : Finset (Fin 6) := univ.filter fun c => (H.starTri c).erase H.v0 ⊆ Q
  have hmQ_lb : Q.card ≤ 6 + SQ.card := by
    have hpart : ∑ c : Fin 6, ((H.starTri c).erase H.v0 ∩ Q).card = Q.card := by
      have hpw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0 ∩ Q) := by
        intro c1 _ c2 _ hne
        refine disjoint_left.mpr fun x h1 h2 => hne ?_
        have hx1 := me1 (mi1 h1).1; have hx2 := me1 (mi1 h2).1
        exact (H.hcol_unique x hx1.1 c1 hx1.2).symm.trans (H.hcol_unique x hx1.1 c2 hx2.2)
      rw [← card_biUnion hpw]; congr 1; ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_erase]
      exact ⟨fun ⟨_, _, h⟩ => h, fun hxQ => let hxne := (me1 (ms1 hxQ).1).1; ⟨H.colOf x, ⟨hxne, H.hcol_mem x hxne⟩, hxQ⟩⟩
    rw [← hpart]
    calc ∑ c : Fin 6, ((H.starTri c).erase H.v0 ∩ Q).card
        ≤ ∑ c : Fin 6, (1 + if c ∈ SQ then 1 else 0) := sum_le_sum fun c _ => by
          have hle2 : ((H.starTri c).erase H.v0 ∩ Q).card ≤ 2 := by
            have := clc (inter_subset_left (s₁ := (H.starTri c).erase H.v0) (s₂ := Q))
            rw [cem (H.hstar_v0 c), H.hstar_card c] at this; omega
          by_cases hc : c ∈ SQ
          · rw [if_pos hc]; omega
          · rw [if_neg hc]
            have hlt : ((H.starTri c).erase H.v0 ∩ Q).card < 2 := by
              by_contra hge
              have heq2 : ((H.starTri c).erase H.v0 ∩ Q).card = ((H.starTri c).erase H.v0).card := by
                rw [cem (H.hstar_v0 c), H.hstar_card c]; omega
              exact hc (mf2 ⟨mem_univ _, (escl inter_subset_left (le_of_eq heq2.symm)) ▸ inter_subset_right⟩)
            omega
      _ = 6 + SQ.card := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  have hpair_sub : ∀ (S : Finset (Fin 13)) (F : Finset Block13), F ⊆ L →
      ∑ b ∈ F, (b ∩ S).card * ((b ∩ S).card - 1) ≤ S.card * (S.card - 1) := fun S F hFL => by
    let pairs (s : Finset (Fin 13)) : Finset (Fin 13 × Fin 13) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
    have hpairs_card : ∀ s : Finset (Fin 13), (pairs s).card = s.card * (s.card - 1) := fun s => by
      have hdiag : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, e⟩ => ⟨a, ha, rfl, e⟩, fun ⟨x, hx, e1, e2⟩ => ⟨⟨e1 ▸ hx, e2 ▸ hx⟩, e1.symm.trans e2⟩⟩
      have hdj_p : Disjoint (pairs s) ((s ×ˢ s).filter fun p => p.1 = p.2) := disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hun_p : pairs s ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
        ext p; simp only [pairs, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hp => by by_cases h : p.1 = p.2; exact Or.inr ⟨hp, h⟩; exact Or.inl ⟨hp, h⟩⟩
      have hc := cud hdj_p
      rw [hun_p, card_product, hdiag, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at hc
      cases hs : s.card with
      | zero => rw [hs] at hc; omega
      | succ k => rw [hs] at hc; simp only [Nat.add_sub_cancel]; nlinarith
    have hpw : (F : Set Block13).PairwiseDisjoint (fun b => pairs (b ∩ S)) := fun a ha b hb hne =>
      disjoint_left.mpr fun p hpa hpb => by
        have h1 := mf1 hpa; have h2 := mf1 hpb
        have hp1 : p.1 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).1).1, (mi1 (mem_product.mp h2.1).1).1⟩
        have hp2 : p.2 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).2).1, (mi1 (mem_product.mp h2.1).2).1⟩
        have hle := (clc (insert_subset hp1 (singleton_subset_iff.mpr hp2))).trans (hlin a (hFL ha) b (hFL hb) hne)
        rw [card_pair h1.2] at hle; omega
    have hsub : F.biUnion (fun b => pairs (b ∩ S)) ⊆ pairs S := fun p hp => by
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp; have h1 := mf1 hpb
      exact mf2 ⟨mem_product.mpr ⟨(mi1 (mem_product.mp h1.1).1).2,
        (mi1 (mem_product.mp h1.1).2).2⟩, h1.2⟩
    have hle := clc hsub; rw [card_biUnion hpw, hpairs_card S] at hle
    exact (sum_congr rfl fun b _ => (hpairs_card (b ∩ S)).symm) ▸ hle
  let StarQ := SQ.image H.starTri
  let AllQ := StarQ ∪ T
  have hdj_ST : Disjoint StarQ T := disjoint_left.mpr fun b hb1 hb2 => by
    obtain ⟨c, _, rfl⟩ := mj1 hb1; exact (mf1 (hT_sub hb2)).2 (H.hstar_v0 c)
  have hAllQ_sub : AllQ ⊆ L := union_subset
    (fun b hb => by obtain ⟨c, _, rfl⟩ := mj1 hb; exact (mf1 (H.hstar_mem c)).1)
    (fun b hb => (mf1 (mf1 (hT_sub hb)).1).1)
  have hpair_ub := hpair_sub Q AllQ hAllQ_sub
  have hStarQ_sum : ∑ b ∈ StarQ, (b ∩ Q).card * ((b ∩ Q).card - 1) = 2 * SQ.card := by
    rw [sum_image (fun c1 _ c2 _ h => H.hstar_inj h)]
    calc ∑ c ∈ SQ, (H.starTri c ∩ Q).card * ((H.starTri c ∩ Q).card - 1)
        = ∑ _c ∈ SQ, 2 := sum_congr rfl fun c hc => by
          have hsubQ : (H.starTri c).erase H.v0 ⊆ Q := (mf1 hc).2
          have heq : H.starTri c ∩ Q = (H.starTri c).erase H.v0 := by
            ext x; simp only [mem_inter, mem_erase]
            exact ⟨fun ⟨hx1, hx2⟩ => ⟨(me1 (ms1 hx2).1).1, hx1⟩, fun hx => ⟨hx.2, hsubQ (me2 hx)⟩⟩
          rw [heq, cem (H.hstar_v0 c), H.hstar_card c]
      _ = 2 * SQ.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_union hdj_ST, hStarQ_sum] at hpair_ub
  have hsum_bQ_T : ∑ b ∈ T, (b ∩ Q).card = ∑ v ∈ Q, dT v := by
    have h1 : ∀ b ∈ T, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
      congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun v _ => by dsimp only [dT]; rw [card_filter]
  have hsum_bQ_T4 : (b4 ∩ Q).card = ∑ v ∈ Q, q4 v := by
    have h1 : (b4 ∩ Q).card = ∑ b ∈ T4, (b ∩ Q).card := by rw [hb4_eq, sum_singleton]
    rw [h1]
    have h2 : ∀ b ∈ T4, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
      congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [sum_congr rfl h2]; simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun v _ => by dsimp only [q4]; rw [card_filter]
  have hT_split_Q : ∑ b ∈ T, (b ∩ Q).card = ∑ b ∈ T3, (b ∩ Q).card + (b4 ∩ Q).card := by
    rw [hT_part, sum_union hdj_34, hb4_eq, sum_singleton]
  have hT_split_p : ∑ b ∈ T, (b ∩ Q).card * ((b ∩ Q).card - 1) =
      ∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1) + (b4 ∩ Q).card * ((b4 ∩ Q).card - 1) := by
    rw [hT_part, sum_union hdj_34, hb4_eq, sum_singleton]
  have hineqA : 46 + 2 * SQ.card ≤ Q.card * (Q.card - 1) + 4 * ∑ v ∈ P, dT v := by
    have hpt : ∀ b ∈ T, 4 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
      have hle4 : (b ∩ Q).card ≤ 4 := (clc inter_subset_left).trans
        (hb4 b (mf1 (mf1 (hT_sub hb)).1).1)
      interval_cases (b ∩ Q).card <;> omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, hsum_bQ_T, sum_add_distrib, sum_const, hT7, smul_eq_mul] at hsum; omega
  have hineqB : 48 + 2 * SQ.card ≤ Q.card * (Q.card - 1) + 4 * ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v := by
    have hpt3 : ∀ b ∈ T3, 4 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
      have hle3 : (b ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hb).2)
      interval_cases (b ∩ Q).card <;> omega
    have hpt4 : 6 * (b4 ∩ Q).card ≤ (b4 ∩ Q).card * ((b4 ∩ Q).card - 1) + 12 := by
      have hle4 : (b4 ∩ Q).card ≤ 4 := (clc inter_subset_left).trans (le_of_eq hb4_4)
      interval_cases (b4 ∩ Q).card <;> omega
    have hs3 := sum_le_sum hpt3
    rw [← mul_sum, sum_add_distrib, sum_const, hT3_6, smul_eq_mul] at hs3; omega
  have hT3_lin : 4 * (∑ b ∈ T3, (b ∩ Q).card) ≤ ∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1) + 36 := by
    have hpt3 : ∀ b ∈ T3, 4 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
      have hle3 : (b ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hb).2)
      interval_cases (b ∩ Q).card <;> omega
    have hs3 := sum_le_sum hpt3
    rw [← mul_sum, sum_add_distrib, sum_const, hT3_6, smul_eq_mul] at hs3; exact hs3
  have hsum_dT_P_le : ∑ v ∈ P, dT v ≤ P.card := by
    calc ∑ v ∈ P, dT v ≤ ∑ _v ∈ P, 1 := sum_le_sum fun v hv => (mf1 hv).2
      _ = P.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hq_le_d : ∑ v ∈ P, q4 v ≤ ∑ v ∈ P, dT v := sum_le_sum fun v _ =>
    clc (filter_subset_filter _ (filter_subset _ _))
  have hP_le7 : P.card ≤ 7 := by
    by_contra hgt
    have hQ_ub : ∑ v ∈ Q, dT v ≤ 7 * Q.card := by
      calc ∑ v ∈ Q, dT v ≤ ∑ _v ∈ Q, 7 := sum_le_sum fun v _ => (clc (filter_subset _ _)).trans (le_of_eq hT7)
        _ = 7 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hQ04 : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 ∨ Q.card = 4 := by omega
    rcases hQ04 with hQ | hQ | hQ | hQ | hQ <;> rw [hQ] at hPQ_card hineqA hQ_ub <;> omega
  have hP5_sq0 : P.card = 5 → ∑ v ∈ P, q4 v = 0 → 3 ≤ ∑ v ∈ P, dT v := by
    intro hP5 hsq0
    have hQ7 : Q.card = 7 := by omega
    have hb4Q_card : (b4 ∩ Q).card = 4 := by omega
    have hb4_sub_Q : b4 ⊆ Q := escl (inter_subset_left (s₁ := b4) (s₂ := Q)) (by omega) ▸ inter_subset_right
    let Q3 := Q \ b4
    have hQ3_card : Q3.card = 3 := by rw [css hb4_sub_Q, hQ7, hb4_4]
    have hT3_L : T3 ⊆ L := fun b hb => (mf1 (mf1 (hT_sub (mf1 hb).1)).1).1
    have hp3 := hpair_sub Q3 T3 hT3_L
    rw [hQ3_card] at hp3
    have hpt_q3 : ∀ t ∈ T3, 2 * (3 - (t ∩ Q).card) + (t ∩ Q3).card * ((t ∩ Q3).card - 1) ≥ 2 := fun t ht => by
      have htT := (mf1 ht).1; have ht3 := (mf1 ht).2
      have htL := (mf1 (mf1 (hT_sub htT)).1).1
      have hne : t ≠ b4 := fun e => by rw [e, hb4_4] at ht3; omega
      have htb4 : (t ∩ b4).card ≤ 1 := hlin t htL b4 hb4_L hne
      have hsplit : t ∩ Q = (t ∩ Q3) ∪ (t ∩ b4) := by
        ext x; simp only [Q3, mem_inter, mem_union, mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ => if hb : x ∈ b4 then Or.inr ⟨h1, hb⟩ else Or.inl ⟨h1, h2, hb⟩,
          fun h => h.elim (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun ⟨h1, hb⟩ => ⟨h1, hb4_sub_Q hb⟩)⟩
      have hdj : Disjoint (t ∩ Q3) (t ∩ b4) := disjoint_left.mpr fun x h1 h2 => (ms1 (mi1 h1).2).2 (mi1 h2).2
      have hcu := cud hdj; rw [← hsplit] at hcu
      have hle3 : (t ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq ht3)
      by_cases h3 : (t ∩ Q).card = 3
      · have hge2 : 2 ≤ (t ∩ Q3).card := by omega
        have : 2 ≤ (t ∩ Q3).card * ((t ∩ Q3).card - 1) := by
          cases hn : (t ∩ Q3).card with
          | zero => omega
          | succ k => cases k with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
        omega
      · omega
    have hs := sum_le_sum hpt_q3
    rw [sum_const, hT3_6, smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
    have hsum_3m : ∑ t ∈ T3, (3 - (t ∩ Q).card) + ∑ t ∈ T3, (t ∩ Q).card = 18 := by
      rw [← sum_add_distrib]
      calc ∑ t ∈ T3, (3 - (t ∩ Q).card + (t ∩ Q).card)
          = ∑ _t ∈ T3, 3 := sum_congr rfl fun t ht => by
            have hle3 : (t ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 ht).2)
            omega
        _ = 18 := by rw [sum_const, hT3_6, smul_eq_mul]
    omega
  have hFano : P.card = 5 → ∑ v ∈ P, dT v = 1 → ∑ v ∈ P, q4 v = 1 →
      ∀ b4' ∈ T, b4'.card = 4 → ∀ t ∈ T, t.card = 3 → (b4' ∩ t).Nonempty := by
    intro hP5 hsd1 hsq1 b4' hb4'T hb4'4 t htT ht3
    have hb4'eq : b4' = b4 := mg1 (hb4_eq ▸ mf2 ⟨hb4'T, hb4'4⟩)
    rw [hb4'eq]
    have hQ7 : Q.card = 7 := by omega
    have hb4Q_3 : (b4 ∩ Q).card = 3 := by omega
    have hsum_T3_18 : ∑ b ∈ T3, (b ∩ Q).card = 18 := by omega
    have hall_T3_sub : ∀ b ∈ T3, b ⊆ Q := fun b hb => by
      have hle3 : ∀ x ∈ T3, (x ∩ Q).card ≤ 3 := fun x hx => (clc inter_subset_left).trans (le_of_eq (mf1 hx).2)
      have hge3 : (b ∩ Q).card = 3 := by
        by_contra hne
        have hlt : (b ∩ Q).card ≤ 2 := by have := hle3 b hb; omega
        have hrest : ∑ x ∈ T3.erase b, (x ∩ Q).card ≤ 15 := by
          calc ∑ x ∈ T3.erase b, (x ∩ Q).card ≤ ∑ _x ∈ T3.erase b, 3 := sum_le_sum fun x hx => hle3 x (mme hx)
            _ = 15 := by rw [sum_const, cem hb, hT3_6, smul_eq_mul]
        rw [← add_sum_erase T3 (fun x => (x ∩ Q).card) hb] at hsum_T3_18; omega
      exact (escl (inter_subset_left (s₁ := b) (s₂ := Q)) (by rw [(mf1 hb).2]; omega)) ▸ inter_subset_right
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    let Q4 := Q \ (b4 ∩ Q)
    have hQ4_4 : Q4.card = 4 := by rw [css inter_subset_right, hQ7, hb4Q_3]
    have hT3_L : T3 ⊆ L := fun b hb => (mf1 (mf1 (hT_sub (mf1 hb).1)).1).1
    have hp4 := hpair_sub Q4 T3 hT3_L; rw [hQ4_4] at hp4
    have ht_T3 : t ∈ T3 := mf2 ⟨htT, ht3⟩
    have ht_sub_Q4 : t ⊆ Q4 := fun x hx => ms2 ⟨hall_T3_sub t ht_T3 hx, fun hm => by
      have : x ∈ b4 ∩ t := mi2 ⟨(mi1 hm).1, hx⟩
      rw [hemp] at this; exact nme x this⟩
    have ht_val : (t ∩ Q4).card * ((t ∩ Q4).card - 1) = 6 := by
      rw [inter_eq_left.mpr ht_sub_Q4, ht3]
    have hrest : 10 ≤ ∑ b ∈ T3.erase t, (b ∩ Q4).card * ((b ∩ Q4).card - 1) := by
      calc 10 = ∑ _b ∈ T3.erase t, 2 := by rw [sum_const, cem ht_T3, hT3_6, smul_eq_mul]
        _ ≤ ∑ b ∈ T3.erase t, (b ∩ Q4).card * ((b ∩ Q4).card - 1) := sum_le_sum fun b hb => by
            have hbT3 := mme hb
            have hbT := (mf1 hbT3).1; have hb3 := (mf1 hbT3).2
            have hbL := (mf1 (mf1 (hT_sub hbT)).1).1
            have hne : b ≠ b4 := fun e => by rw [e, hb4_4] at hb3; omega
            have hbb4 : (b ∩ (b4 ∩ Q)).card ≤ 1 :=
              (clc (inter_subset_inter_left inter_subset_left)).trans (hlin b hbL b4 hb4_L hne)
            have hsplit : b = (b ∩ Q4) ∪ (b ∩ (b4 ∩ Q)) := by
              ext x; simp only [Q4, mem_union, mem_inter, mem_sdiff]
              exact ⟨fun hxb => if hm : x ∈ b4 ∧ x ∈ Q then Or.inr ⟨hxb, hm⟩ else Or.inl ⟨hxb, hall_T3_sub b hbT3 hxb, hm⟩,
                fun h => h.elim And.left And.left⟩
            have hdj : Disjoint (b ∩ Q4) (b ∩ (b4 ∩ Q)) :=
              disjoint_left.mpr fun x h1 h2 => (ms1 (mi1 h1).2).2 (mi1 h2).2
            have hcu := cud hdj; rw [← hsplit, hb3] at hcu
            have hge2 : 2 ≤ (b ∩ Q4).card := by omega
            cases hn : (b ∩ Q4).card with
            | zero => omega
            | succ k => cases k with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; nlinarith
    rw [← add_sum_erase T3 (fun b => (b ∩ Q4).card * ((b ∩ Q4).card - 1)) ht_T3, ht_val] at hp4
    omega
  refine ⟨hP_ge1, hP_le7, ?_, ?_, ?_, hFano⟩
  · intro hP5; have hQ7 : Q.card = 7 := by omega
    rw [hQ7] at hineqA hineqB hmQ_lb
    refine ⟨by omega, ?_, by omega⟩
    by_cases hsq0 : ∑ v ∈ P, q4 v = 0
    · have := hP5_sq0 hP5 hsq0; omega
    · omega
  · intro hP6; have hQ6 : Q.card = 6 := by omega
    rw [hQ6] at hineqA hineqB
    rw [hQ6] at hpair_ub
    have hsq_le4 : ∑ v ∈ P, q4 v ≤ 4 := by omega
    interval_cases hsq : ∑ v ∈ P, q4 v <;>
      (have hb4c : (b4 ∩ Q).card = 4 - ∑ v ∈ P, q4 v := by omega) <;>
      (rw [hsq] at hb4c; rw [hb4c] at hT_split_Q hT_split_p; omega)
  · intro hP7; have hQ5 : Q.card = 5 := by omega
    rw [hQ5] at hpair_ub hineqA hineqB
    have hT3_lin2 : 2 * (∑ b ∈ T3, (b ∩ Q).card) ≤ ∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1) + 12 := by
      have hpt : ∀ b ∈ T3, 2 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 2 := fun b hb => by
        have hle3 : (b ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hb).2)
        interval_cases (b ∩ Q).card <;> omega
      have hs := sum_le_sum hpt; rw [← mul_sum, sum_add_distrib, sum_const, hT3_6, smul_eq_mul] at hs; exact hs
    have hsq_le4 : ∑ v ∈ P, q4 v ≤ 4 := by omega
    interval_cases hsq : ∑ v ∈ P, q4 v <;>
      (have hb4c : (b4 ∩ Q).card = 4 - ∑ v ∈ P, q4 v := by omega) <;>
      (rw [hsq] at hb4c; rw [hb4c] at hT_split_Q hT_split_p; omega)
private lemma opta_n41_pt_r1 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hq4 : q4 ≤ dR + dRc + d0) (hout : outIn ≤ 1) (hsIn : sIn ≤ 1)
    (hforbRc : (1 - sR) + dRc ≤ 5) (hforbR : sR + dR ≤ 1)
    (hneed_def : (dR + dRc + d0 ≤ 1 ∧
      ((outIn = 1 ∧ dR + dRc + d0 = 1 ∧ need6 = 3 - 2 * q4 ∧ sIn = 0) ∨
       (outIn = 0 ∧ need6 = 4 - 2 * (dR + dRc + d0) - 2 * q4 - sIn ∧ sIn + q4 ≤ 1))) ∨
      (2 ≤ dR + dRc + d0 ∧ need6 = 0 ∧ outIn = 0 ∧ sIn = 0))
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧ Wa + (5 - (1 - sR) - dRc) = need6 ∧ Wa ≤ 1 - sR - dR)) :
    Wa = 0 := by
  rcases hWa_def with h | ⟨hd1, hcut, hwr⟩
  · exact h
  · rcases hneed_def with ⟨_, h1 | h2⟩ | ⟨h2, _⟩ <;> omega
private lemma opta_n41_pt_r2 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hq4 : q4 ≤ 1) (hout : outIn ≤ 1) (hsIn : sIn ≤ 1)
    (hforbRc : (1 - sR) + dRc ≤ 4) (hforbR : sR + dR ≤ 2)
    (hneed_def : (dR + dRc + d0 ≤ 1 ∧
      ((outIn = 1 ∧ dR + dRc + d0 = 1 ∧ need6 = 3 - 2 * q4 ∧ sIn = 0) ∨
       (outIn = 0 ∧ need6 = 4 - 2 * (dR + dRc + d0) - 2 * q4 - sIn ∧ sIn + q4 ≤ 1))) ∨
      (2 ≤ dR + dRc + d0 ∧ need6 = 0 ∧ outIn = 0 ∧ sIn = 0))
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧ Wa + (4 - (1 - sR) - dRc) = need6 ∧ Wa ≤ 2 - sR - dR)) :
    4 * Wa + sIn ≤ need6 + outIn * (1 - q4) := by
  rcases hWa_def with rfl | ⟨hd1, hcut, hwr⟩
  · rcases hneed_def with ⟨_, ⟨rfl, _, _, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨_, _, _, rfl⟩ <;> omega
  · rcases hneed_def with ⟨_, ⟨rfl, _, hn, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨h2, _⟩ <;> omega
private lemma opta_n41_pt_r3 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hq4 : q4 ≤ 1) (hout : outIn ≤ 1) (hsIn : sIn ≤ 1)
    (hforbRc : (1 - sR) + dRc ≤ 3) (hforbR : sR + dR ≤ 3)
    (hneed_def : (dR + dRc + d0 ≤ 1 ∧
      ((outIn = 1 ∧ dR + dRc + d0 = 1 ∧ need6 = 3 - 2 * q4 ∧ sIn = 0) ∨
       (outIn = 0 ∧ need6 = 4 - 2 * (dR + dRc + d0) - 2 * q4 - sIn ∧ sIn + q4 ≤ 1))) ∨
      (2 ≤ dR + dRc + d0 ∧ need6 = 0 ∧ outIn = 0 ∧ sIn = 0))
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧ Wa + (3 - (1 - sR) - dRc) = need6 ∧ Wa ≤ 3 - sR - dR)) :
    2 * Wa + sIn ≤ need6 + outIn * (1 - q4) := by
  rcases hWa_def with rfl | ⟨hd1, hcut, hwr⟩
  · rcases hneed_def with ⟨_, ⟨rfl, _, _, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨_, _, _, rfl⟩ <;> omega
  · rcases hneed_def with ⟨_, ⟨rfl, _, hn, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨h2, _⟩ <;> omega
private lemma opta_n41_pt_r4 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hq4 : q4 ≤ 1) (hout : outIn ≤ 1) (hsIn : sIn ≤ 1)
    (hforbRc : (1 - sR) + dRc ≤ 2) (hforbR : sR + dR ≤ 4)
    (hneed_def : (dR + dRc + d0 ≤ 1 ∧
      ((outIn = 1 ∧ dR + dRc + d0 = 1 ∧ need6 = 3 - 2 * q4 ∧ sIn = 0) ∨
       (outIn = 0 ∧ need6 = 4 - 2 * (dR + dRc + d0) - 2 * q4 - sIn ∧ sIn + q4 ≤ 1))) ∨
      (2 ≤ dR + dRc + d0 ∧ need6 = 0 ∧ outIn = 0 ∧ sIn = 0))
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧ Wa + (2 - (1 - sR) - dRc) = need6 ∧ Wa ≤ 4 - sR - dR)) :
    2 * Wa + 2 * sR + sIn ≤ 2 + need6 + outIn * (1 - q4) := by
  rcases hWa_def with rfl | ⟨hd1, hcut, hwr⟩
  · rcases hneed_def with ⟨_, ⟨rfl, _, _, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨_, _, _, rfl⟩ <;> omega
  · rcases hneed_def with ⟨_, ⟨rfl, _, hn, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨h2, _⟩ <;> omega
private lemma opta_n41_pt_r5 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hq4 : q4 ≤ 1) (hout : outIn ≤ 1) (hsIn : sIn ≤ 1)
    (hforbRc : (1 - sR) + dRc ≤ 1) (hforbR : sR + dR ≤ 5)
    (hneed_def : (dR + dRc + d0 ≤ 1 ∧
      ((outIn = 1 ∧ dR + dRc + d0 = 1 ∧ need6 = 3 - 2 * q4 ∧ sIn = 0) ∨
       (outIn = 0 ∧ need6 = 4 - 2 * (dR + dRc + d0) - 2 * q4 - sIn ∧ sIn + q4 ≤ 1))) ∨
      (2 ≤ dR + dRc + d0 ∧ need6 = 0 ∧ outIn = 0 ∧ sIn = 0))
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧ Wa + (1 - (1 - sR) - dRc) = need6 ∧ Wa ≤ 5 - sR - dR)) :
    4 * Wa + 4 * sR + sIn ≤ 4 + 2 * dRc + 3 * need6 + outIn * (1 - q4) := by
  rcases hWa_def with rfl | ⟨hd1, hcut, hwr⟩
  · rcases hneed_def with ⟨_, ⟨rfl, _, _, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨_, _, _, rfl⟩ <;> omega
  · rcases hneed_def with ⟨_, ⟨rfl, _, hn, rfl⟩ | ⟨rfl, hn, hsq⟩⟩ | ⟨h2, _⟩ <;> omega
set_option maxHeartbeats 1200000 in
lemma opta_max_load_le_8_n4_1 {L : Finset Block13} (H : D6Star L)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7) (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (t0 : Block13) (ht0T : t0 ∈ T) (ht0_3 : t0.card = 3)
    (blk : Fin 6 → Block13)
    (hblk_mem : ∀ c, blk c ∈ T.erase t0)
    (hblk_inj : Function.Injective blk)
    (hblk_disj : ∀ c, Disjoint (H.starTri c) (blk c))
    (s : Fin 13)
    (hsP : s ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hsq0 : ((T.filter fun b => b.card = 4).filter fun b => s ∈ b).card = 0)
    (Out : Finset (Fin 13))
    (hOut_sub : Out ⊆ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).erase s)
    (hOut_d1 : ∀ v ∈ Out, (T.filter fun b => v ∈ b).card = 1)
    (need6 : Fin 13 → ℕ)
    (hneed6_def : ∀ v, need6 v =
      if v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1) then
        if v ∈ Out then 3 - 2 * ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
        else 4 - 2 * (T.filter fun b => v ∈ b).card -
          2 * ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card - if v = s then 1 else 0
      else 0)
    (hsum_n15 : ∑ v ∈ univ.erase H.v0, need6 v ≤ 15)
    (hsum_n16 : ∑ v ∈ univ.erase H.v0, need6 v +
      (Out.filter fun v => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card ≤ 16)
    (hsum_3n46 : 3 * (∑ v ∈ univ.erase H.v0, need6 v) +
      (Out.filter fun v => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card ≤ 46)
    (Sc : Fin 6 → Block13)
    (hSc_def : ∀ c, Sc c = (H.starTri c).erase H.v0 ∪ blk c)
    (forb6 : Fin 13 → Finset (Fin 6))
    (hforb6_def : ∀ v, forb6 v = univ.filter fun c : Fin 6 => v ∈ Sc c)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v, (Sch v).card = need6 v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v))
    (hcut : ∀ c_hi c_lo : Fin 6,
      ((univ.filter fun v => c_lo ∈ Sch v).card + (Sc c_lo).card) + 2 ≤
        (univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) - 1 ≤
          (univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forb6 v)) :
    ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 := by
  let V' := univ.erase H.v0
  let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
  let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P := V'.filter fun v => dT v ≤ 1
  let load (c : Fin 6) : ℕ := (univ.filter fun v => c ∈ Sch v).card + (Sc c).card
  have hV'12 : V'.card = 12 := by rw [cem (mem_univ _), card_univ, Fintype.card_fin]
  have hblk_T : ∀ c, blk c ∈ T := fun c => mme (hblk_mem c)
  have hblk_im : (univ : Finset (Fin 6)).image blk = T.erase t0 := by
    have hT6 : (T.erase t0).card = 6 := by rw [cem ht0T, hT7]
    exact escl (image_subset_iff.mpr fun c _ => hblk_mem c)
      (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hT6])
  have hSc_card : ∀ c, (Sc c).card = 2 + (blk c).card := fun c => by
    rw [hSc_def c, cud ((hblk_disj c).mono_left (erase_subset _ _)),
      cem (H.hstar_v0 c), H.hstar_card c]
  have hsum_blk : ∑ c : Fin 6, (blk c).card = 19 := by
    have htot := sum_deg_eq_cards H hb4 T hT_sub
    have hT_sum : ∑ b ∈ T, b.card = 22 := by
      have h1 : ∑ b ∈ T, b.card = ∑ v ∈ V', dT v := by
        have hbV' : ∀ b ∈ T, b.card = (V'.filter fun v => v ∈ b).card := fun b hb => by
          congr 1; ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
          exact ⟨fun hv => ⟨fun e => (mf1 (hT_sub hb)).2 (e ▸ hv), hv⟩, And.right⟩
        rw [sum_congr rfl hbV']; simp_rw [card_filter]; rw [sum_comm]
        exact sum_congr rfl fun v _ => by dsimp only [dT]; rw [card_filter]
      rw [h1]; change ∑ v ∈ V', dT v = 3 * T.card + (T.filter fun b => b.card = 4).card at htot; omega
    have h2 : ∑ c : Fin 6, (blk c).card = ∑ b ∈ T.erase t0, b.card := by
      rw [← hblk_im, sum_image (fun a _ b _ h => hblk_inj h)]
    rw [h2]; have hsp := add_sum_erase T (fun b => b.card) ht0T; omega
  have hsum_Sc : ∑ c : Fin 6, (Sc c).card = 31 := by
    calc ∑ c : Fin 6, (Sc c).card = ∑ c : Fin 6, (2 + (blk c).card) := sum_congr rfl fun c _ => hSc_card c
      _ = 12 + 19 := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum_blk]
      _ = 31 := rfl
  have hSch_v0 : Sch H.v0 = ∅ := card_eq_zero.mp (by
    rw [hSch_card, hneed6_def]; rw [if_neg (fun hm => (me1 (mf1 hm).1).1 rfl)])
  have hsum_a : ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', need6 v := by
    simp_rw [card_filter]; rw [sum_comm]
    calc ∑ v : Fin 13, ∑ c : Fin 6, (if c ∈ Sch v then 1 else 0)
        = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ v ∈ V', (Sch v).card := by
          symm; refine sum_subset (subset_univ V') fun v _ hnot => ?_
          have hv0 : v = H.v0 := by by_contra hne; exact hnot (me2 ⟨hne, mem_univ v⟩)
          rw [hv0, hSch_v0, card_empty]
      _ = ∑ v ∈ V', need6 v := sum_congr rfl fun v _ => hSch_card v
  have hsum_load_le46 : ∑ c : Fin 6, load c ≤ 46 := by
    dsimp only [load]; rw [sum_add_distrib, hsum_a, hsum_Sc]; dsimp only [V'] at hsum_n15 ⊢; omega
  intro c_hi
  by_contra hgt
  have hhi9 : 9 ≤ load c_hi := by dsimp only [load]; omega
  have hex_lo : ∃ c_lo : Fin 6, load c_lo ≤ 7 := by
    by_contra hall; push Not at hall
    have hge48 : 48 ≤ ∑ c : Fin 6, load c := by
      calc 48 = ∑ _c : Fin 6, 8 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ c : Fin 6, load c := sum_le_sum fun c _ => hall c
    omega
  obtain ⟨c_lo, hlo7⟩ := hex_lo
  obtain ⟨R, hhiR, hlo_nR, hR_lb, hR_cl⟩ := hcut c_hi c_lo (by dsimp only [load] at hhi9 hlo7; omega)
  let r := R.card
  have hr_ge1 : 1 ≤ r := card_pos.mpr ⟨c_hi, hhiR⟩
  have hr_le5 : r ≤ 5 := by
    have hsub : R ⊆ univ.erase c_lo := fun c hc => me2 ⟨fun e => hlo_nR (e ▸ hc), mem_univ c⟩
    exact (clc hsub).trans (by rw [cem (mem_univ _), card_univ, Fintype.card_fin])
  have hload_R_ge : 8 * r + 1 ≤ ∑ c ∈ R, load c := by
    have hsp := add_sum_erase R load hhiR
    have hrest : 8 * (r - 1) ≤ ∑ c ∈ R.erase c_hi, load c := by
      calc 8 * (r - 1) = ∑ _c ∈ R.erase c_hi, 8 := by rw [sum_const, cem hhiR, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ R.erase c_hi, load c := sum_le_sum fun c hc => by
            have := hR_lb c (mme hc); dsimp only [load] at this hhi9 ⊢; omega
    omega
  let b4R := (R.filter fun c => (blk c).card = 4).card
  have hb4R_le1 : b4R ≤ 1 := by
    have him : (R.filter fun c => (blk c).card = 4).image blk ⊆ T.filter fun b => b.card = 4 := fun b hb => by
      obtain ⟨c, hc, rfl⟩ := mj1 hb; exact mf2 ⟨hblk_T c, (mf1 hc).2⟩
    have hc := clc him; rw [card_image_of_injective _ hblk_inj, hn4_1] at hc; exact hc
  have hsum_Sc_R : ∑ c ∈ R, (Sc c).card = 5 * r + b4R := by
    have hpt : ∀ c ∈ R, (Sc c).card = 5 + if (blk c).card = 4 then 1 else 0 := fun c _ => by
      rw [hSc_card c]
      have h3 := (mf1 (mf1 (hT_sub (hblk_T c))).1).2
      have h4 := hb4 (blk c) (mf1 (mf1 (hT_sub (hblk_T c))).1).1
      split_ifs <;> omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
  let sR (v : Fin 13) : ℕ := if H.colOf v ∈ R then 1 else 0
  let dR (v : Fin 13) : ℕ := (R.filter fun c => v ∈ blk c).card
  let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun c => v ∈ blk c).card
  let d0 (v : Fin 13) : ℕ := if v ∈ t0 then 1 else 0
  let sIn (v : Fin 13) : ℕ := if v = s then 1 else 0
  let outIn (v : Fin 13) : ℕ := if v ∈ Out then 1 else 0
  let Wa (v : Fin 13) : ℕ := (Sch v ∩ R).card
  have hsum_Wa : ∑ v ∈ V', Wa v = ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card := by
    calc ∑ v ∈ V', (Sch v ∩ R).card = ∑ v : Fin 13, (Sch v ∩ R).card := by
          refine sum_subset (subset_univ V') fun v _ hnot => ?_
          have hv0 : v = H.v0 := by by_contra hne; exact hnot (me2 ⟨hne, mem_univ v⟩)
          rw [hv0, hSch_v0, empty_inter, card_empty]
      _ = ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card := by
          have h1 : ∀ v : Fin 13, (Sch v ∩ R).card = ∑ c ∈ R, if c ∈ Sch v then 1 else 0 := fun v => by
            rw [← card_filter]; congr 1; ext c; simp only [mem_inter, mem_filter, and_comm]
          rw [sum_congr rfl fun v _ => h1 v, sum_comm]
          exact sum_congr rfl fun c _ => by rw [card_filter]
  have hsum_Wa_ge : 3 * r + 1 ≤ ∑ v ∈ V', Wa v + b4R := by
    dsimp only [load] at hload_R_ge; rw [sum_add_distrib, hsum_Sc_R, ← hsum_Wa] at hload_R_ge; omega
  have hsum_sR : ∑ v ∈ V', sR v = 2 * r := by
    have h1 : ∑ v ∈ V', sR v = (R.biUnion fun c => (H.starTri c).erase H.v0).card := by
      rw [sum_boole, Nat.cast_id]; congr 1; ext v
      simp only [V', mem_filter, mem_erase, mem_univ, and_true, mem_biUnion]
      constructor
      · rintro ⟨hne, hR⟩; exact ⟨H.colOf v, hR, hne, H.hcol_mem v hne⟩
      · rintro ⟨c, hcR, hne, hvc⟩; exact ⟨hne, (H.hcol_unique v hne c hvc) ▸ hcR⟩
    rw [h1, card_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun x hx1 hx2 =>
      hne ((H.hcol_unique x (me1 hx1).1 c1 (me1 hx1).2).symm.trans
        (H.hcol_unique x (me1 hx2).1 c2 (me1 hx2).2)))]
    calc ∑ c ∈ R, ((H.starTri c).erase H.v0).card
        = ∑ _c ∈ R, 2 := sum_congr rfl fun c _ => by rw [cem (H.hstar_v0 c), H.hstar_card c]
      _ = 2 * r := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_dR : ∑ v ∈ V', dR v = 3 * r + b4R := by
    have h1 : ∀ v ∈ V', dR v = ∑ c ∈ R, if v ∈ blk c then 1 else 0 := fun v _ => by dsimp only [dR]; rw [card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ c ∈ R, ∑ v ∈ V', (if v ∈ blk c then 1 else 0) = (blk c).card := fun c _ => by
      rw [← card_filter]; congr 1; ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨And.right, fun hv => ⟨fun e => (mf1 (hT_sub (hblk_T c))).2 (e ▸ hv), hv⟩⟩
    rw [sum_congr rfl h2]
    have h3 : ∑ c ∈ R, (2 + (blk c).card) = 5 * r + b4R := by
      rw [← hsum_Sc_R]; exact sum_congr rfl fun c _ => (hSc_card c).symm
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h3; omega
  have hsum_dRc : ∑ v ∈ V', dRc v = 19 - (3 * r + b4R) := by
    have h1 : ∀ v ∈ V', dRc v = ∑ c ∈ univ \ R, if v ∈ blk c then 1 else 0 := fun v _ => by dsimp only [dRc]; rw [card_filter]
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ c ∈ univ \ R, ∑ v ∈ V', (if v ∈ blk c then 1 else 0) = (blk c).card := fun c _ => by
      rw [← card_filter]; congr 1; ext v; simp only [V', mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨And.right, fun hv => ⟨fun e => (mf1 (hT_sub (hblk_T c))).2 (e ▸ hv), hv⟩⟩
    rw [sum_congr rfl h2]
    have hun : R ∪ (univ \ R) = univ := union_sdiff_of_subset (subset_univ R)
    have hsp := sum_union (disjoint_sdiff_self_right : Disjoint R (univ \ R)) (f := fun c => (blk c).card)
    rw [hun, hsum_blk] at hsp
    have hRblk : ∑ c ∈ R, (blk c).card = 3 * r + b4R := by
      have h3 : ∑ c ∈ R, (2 + (blk c).card) = 5 * r + b4R := by
        rw [← hsum_Sc_R]; exact sum_congr rfl fun c _ => (hSc_card c).symm
      rw [sum_add_distrib, sum_const, smul_eq_mul] at h3; omega
    omega
  have hsum_sIn : ∑ v ∈ V', sIn v = 1 := by
    rw [sum_boole, Nat.cast_id]
    have heq : V'.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr
      ⟨mf2 ⟨(mf1 hsP).1, rfl⟩, fun _ h => (mf1 h).2⟩
    rw [heq, card_singleton]
  have hsum_oq0 : ∑ v ∈ V', outIn v * (1 - q4 v) =
      (Out.filter fun v => q4 v = 0).card := by
    have hpt : ∀ v ∈ V', outIn v * (1 - q4 v) = if v ∈ Out ∧ q4 v = 0 then 1 else 0 := fun v _ => by
      dsimp only [outIn]
      have hq1 : q4 v ≤ 1 := (clc (filter_subset _ _)).trans (le_of_eq hn4_1)
      by_cases ho : v ∈ Out <;> by_cases hq : q4 v = 0 <;> simp [ho, hq] <;> omega
    rw [sum_congr rfl hpt, sum_boole, Nat.cast_id]
    congr 1; ext v; simp only [mem_filter]
    exact ⟨fun ⟨_, ho, hq⟩ => ⟨ho, hq⟩, fun ⟨ho, hq⟩ => ⟨(mf1 (mme (hOut_sub ho))).1, ho, hq⟩⟩
  have hd_split : ∀ v ∈ V', dR v + dRc v + d0 v = dT v := fun v _ => by
    have hdj1 : Disjoint (R.filter fun c => v ∈ blk c) ((univ \ R).filter fun c => v ∈ blk c) :=
      disjoint_filter_filter disjoint_sdiff_self_right
    have hun1 : (R.filter fun c => v ∈ blk c) ∪ ((univ \ R).filter fun c => v ∈ blk c) = univ.filter fun c => v ∈ blk c := by
      ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h => h.elim And.right And.right, fun hv => if hR : c ∈ R then Or.inl ⟨hR, hv⟩ else Or.inr ⟨hR, hv⟩⟩
    have h6 : dR v + dRc v = ((T.erase t0).filter fun b => v ∈ b).card := by
      dsimp only [dR, dRc]; rw [← cud hdj1, hun1]
      rw [← card_image_of_injective _ hblk_inj]; congr 1
      ext b; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c, hvc, rfl⟩; exact ⟨hblk_mem c, hvc⟩
      · rintro ⟨hb, hvb⟩
        obtain ⟨c, _, rfl⟩ := mj1 (hblk_im.symm ▸ hb); exact ⟨c, hvb, rfl⟩
    have hTsp : (T.filter fun b => v ∈ b).card = ((T.erase t0).filter fun b => v ∈ b).card + d0 v := by
      dsimp only [d0]
      by_cases hvt0 : v ∈ t0
      · rw [if_pos hvt0, ← card_erase_add_one (mf2 ⟨ht0T, hvt0⟩ : t0 ∈ T.filter fun b => v ∈ b)]
        congr 2; ext b; simp only [mem_erase, mem_filter]; tauto
      · rw [if_neg hvt0, add_zero]; congr 1; ext b; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun e => hvt0 (e ▸ hvb), hb⟩, hvb⟩, fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
    dsimp only [dT]; omega
  have hforb_split : ∀ v ∈ V', (forb6 v ∩ R).card = sR v + dR v ∧ (forb6 v ∩ (univ \ R)).card = (1 - sR v) + dRc v := fun v hv => by
    have hvne := (me1 hv).1
    have hmem_iff : ∀ c : Fin 6, c ∈ forb6 v ↔ c = H.colOf v ∨ v ∈ blk c := fun c => by
      rw [hforb6_def v, mem_filter, hSc_def c, mem_union, mem_erase]
      simp only [mem_univ, true_and]
      exact ⟨fun h => h.elim (fun ⟨_, hvc⟩ => Or.inl (H.hcol_unique v hvne c hvc).symm) Or.inr,
        fun h => h.elim (fun e => Or.inl ⟨hvne, e ▸ H.hcol_mem v hvne⟩) Or.inr⟩
    have hne_col_blk : ∀ c : Fin 6, c = H.colOf v → v ∉ blk c := fun c hc hvb =>
      disjoint_left.mp (hblk_disj c) (hc ▸ H.hcol_mem v hvne) hvb
    constructor
    · have heq : forb6 v ∩ R = (if H.colOf v ∈ R then {H.colOf v} else ∅) ∪ (R.filter fun c => v ∈ blk c) := by
        ext c; simp only [mem_inter, mem_union, mem_filter, hmem_iff]
        split_ifs with hR <;> simp only [mem_singleton, nme, false_or]
        · exact ⟨fun ⟨h, hcR⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨hcR, h2⟩), fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hR⟩) (fun ⟨hcR, h2⟩ => ⟨Or.inr h2, hcR⟩)⟩
        · exact ⟨fun ⟨h, hcR⟩ => h.elim (fun e => absurd (e ▸ hcR) hR) (fun h2 => ⟨hcR, h2⟩), fun ⟨hcR, h2⟩ => ⟨Or.inr h2, hcR⟩⟩
      have hdj : Disjoint (if H.colOf v ∈ R then {H.colOf v} else ∅) (R.filter fun c => v ∈ blk c) := by
        split_ifs with hR
        · exact disjoint_singleton_left.mpr fun hm => hne_col_blk _ rfl (mf1 hm).2
        · exact disjoint_empty_left _
      rw [heq, cud hdj]; dsimp only [sR, dR]; split_ifs <;> simp
    · have heq : forb6 v ∩ (univ \ R) = (if H.colOf v ∈ R then ∅ else {H.colOf v}) ∪ ((univ \ R).filter fun c => v ∈ blk c) := by
        ext c; simp only [mem_inter, mem_union, mem_filter, mem_sdiff, mem_univ, true_and, hmem_iff]
        by_cases hR : H.colOf v ∈ R
        · rw [if_pos hR]; simp only [nme, false_or]
          exact ⟨fun ⟨h, hcR⟩ => h.elim (fun e => absurd (e ▸ hR) hcR) (fun h2 => ⟨hcR, h2⟩), fun ⟨hcR, h2⟩ => ⟨Or.inr h2, hcR⟩⟩
        · rw [if_neg hR]; simp only [mem_singleton]
          exact ⟨fun ⟨h, hcR⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨hcR, h2⟩),
            fun h => h.elim (fun e => ⟨Or.inl e, e ▸ hR⟩) (fun ⟨hcR, h2⟩ => ⟨Or.inr h2, hcR⟩)⟩
      have hdj : Disjoint (if H.colOf v ∈ R then ∅ else {H.colOf v}) ((univ \ R).filter fun c => v ∈ blk c) := by
        by_cases hR : H.colOf v ∈ R
        · rw [if_pos hR]; exact disjoint_empty_left _
        · rw [if_neg hR]; exact disjoint_singleton_left.mpr fun hm => hne_col_blk _ rfl (mf1 hm).2
      rw [heq, cud hdj]; dsimp only [sR, dRc]; by_cases hR : H.colOf v ∈ R <;> simp [hR]
  have hWa_cond : ∀ v ∈ V',
      Wa v = 0 ∨ (dR v + dRc v + d0 v ≤ 1 ∧ Wa v + ((6 - r) - (1 - sR v) - dRc v) = need6 v ∧ Wa v ≤ r - sR v - dR v) := fun v hv => by
    by_cases h0 : Wa v = 0
    · exact Or.inl h0
    · right
      obtain ⟨c0, hc0⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have hc0S := (mi1 hc0).1; have hc0R := (mi1 hc0).2
      have hneed_pos : 0 < need6 v := by rw [← hSch_card v]; exact card_pos.mpr ⟨c0, hc0S⟩
      have hvP : v ∈ P := by
        by_contra hnot; rw [hneed6_def v, if_neg hnot] at hneed_pos; omega
      have hd1 : dR v + dRc v + d0 v ≤ 1 := by rw [hd_split v hv]; exact (mf1 hvP).2
      have hRc_card : (univ \ R).card = 6 - r := by
        rw [css (subset_univ R), card_univ, Fintype.card_fin]
      have hcov_Rc : univ \ R = (Sch v ∩ (univ \ R)) ∪ (forb6 v ∩ (univ \ R)) := by
        ext c; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun hc => (hR_cl c0 hc0R v hc0S c hc).elim (fun h => Or.inl ⟨h, hc⟩) (fun h => Or.inr ⟨h, hc⟩),
          fun h => h.elim And.right And.right⟩
      have hdj_Rc : Disjoint (Sch v ∩ (univ \ R)) (forb6 v ∩ (univ \ R)) :=
        disjoint_left.mpr fun c h1 h2 => disjoint_left.mp (hSch_disj v) (mi1 h1).1 (mi1 h2).1
      have hcard_Rc : (Sch v ∩ (univ \ R)).card + (forb6 v ∩ (univ \ R)).card = 6 - r := by
        rw [← cud hdj_Rc, ← hcov_Rc, hRc_card]
      have hS_sp : Wa v + (Sch v ∩ (univ \ R)).card = need6 v := by
        have hun : (Sch v ∩ R) ∪ (Sch v ∩ (univ \ R)) = Sch v := by
          ext c; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left And.left, fun hc => if hR : c ∈ R then Or.inl ⟨hc, hR⟩ else Or.inr ⟨hc, hR⟩⟩
        rw [← cud (disjoint_left.mpr fun c h1 h2 => (ms1 (mi1 h2).2).2 (mi1 h1).2), hun, hSch_card v]
      have hR_sub : (Sch v ∩ R) ∪ (forb6 v ∩ R) ⊆ R := union_subset inter_subset_right inter_subset_right
      have hdj_R : Disjoint (Sch v ∩ R) (forb6 v ∩ R) :=
        disjoint_left.mpr fun c h1 h2 => disjoint_left.mp (hSch_disj v) (mi1 h1).1 (mi1 h2).1
      have hle_r := clc hR_sub; rw [cud hdj_R] at hle_r
      have hfb := hforb_split v hv
      have hWa_eq : (Sch v ∩ R).card = Wa v := rfl
      have hr_eq : R.card = r := rfl
      omega
  have hneed_case : ∀ v ∈ V', (dR v + dRc v + d0 v ≤ 1 ∧
      ((outIn v = 1 ∧ dR v + dRc v + d0 v = 1 ∧ need6 v = 3 - 2 * q4 v ∧ sIn v = 0) ∨
       (outIn v = 0 ∧ need6 v = 4 - 2 * (dR v + dRc v + d0 v) - 2 * q4 v - sIn v ∧ sIn v + q4 v ≤ 1))) ∨
      (2 ≤ dR v + dRc v + d0 v ∧ need6 v = 0 ∧ outIn v = 0 ∧ sIn v = 0) := fun v hv => by
    have hds := hd_split v hv
    by_cases hvP : v ∈ P
    · left; have hd1 : dR v + dRc v + d0 v ≤ 1 := by rw [hds]; exact (mf1 hvP).2
      refine ⟨hd1, ?_⟩
      by_cases ho : v ∈ Out
      · left; have hnes : v ≠ s := (me1 (hOut_sub ho)).1
        refine ⟨by dsimp only [outIn]; rw [if_pos ho], by rw [hds]; exact hOut_d1 v ho, ?_, by dsimp only [sIn]; rw [if_neg hnes]⟩
        rw [hneed6_def v, if_pos hvP, if_pos ho]
      · right
        have hq1 : q4 v ≤ 1 := (clc (filter_subset _ _)).trans (le_of_eq hn4_1)
        refine ⟨by dsimp only [outIn]; rw [if_neg ho], ?_, ?_⟩
        · rw [hneed6_def v, if_pos hvP, if_neg ho, hds]
        · dsimp only [sIn]; split_ifs with hvs
          · subst hvs; dsimp only [q4]; omega
          · omega
    · right
      have hd2 : 2 ≤ dR v + dRc v + d0 v := by
        rw [hds]; by_contra hlt; exact hvP (mf2 ⟨hv, by omega⟩)
      have hno : v ∉ Out := fun ho => hvP (mme (hOut_sub ho))
      have hns : v ≠ s := fun e => hvP (e ▸ hsP)
      exact ⟨hd2, by rw [hneed6_def v, if_neg hvP], by dsimp only [outIn]; rw [if_neg hno], by dsimp only [sIn]; rw [if_neg hns]⟩
  have hforb_bds : ∀ v ∈ V', (1 - sR v) + dRc v ≤ 6 - r ∧ sR v + dR v ≤ r := fun v hv => by
    have hfb := hforb_split v hv
    constructor
    · rw [← hfb.2]; exact (clc inter_subset_right).trans (by rw [css (subset_univ R), card_univ, Fintype.card_fin])
    · rw [← hfb.1]; exact clc inter_subset_right
  have hq4_le1 : ∀ v ∈ V', q4 v ≤ 1 := fun v _ => (clc (filter_subset _ _)).trans (le_of_eq hn4_1)
  have hq4_led : ∀ v ∈ V', q4 v ≤ dR v + dRc v + d0 v := fun v hv => by
    rw [hd_split v hv]; exact clc (filter_subset_filter _ (filter_subset _ _))
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr_cases with hr | hr | hr | hr | hr
  · have hpt : ∀ v ∈ V', Wa v = 0 := fun v hv => by
      have hW := hWa_cond v hv; have hfb := hforb_bds v hv; rw [hr] at hW hfb
      exact opta_n41_pt_r1 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        (by dsimp only [sR]; split_ifs <;> omega) (by dsimp only [d0]; split_ifs <;> omega)
        (hq4_led v hv) (by dsimp only [outIn]; split_ifs <;> omega) (by dsimp only [sIn]; split_ifs <;> omega)
        hfb.1 hfb.2 (hneed_case v hv) hW
    have hs : ∑ v ∈ V', Wa v = 0 := sum_eq_zero hpt; rw [hr] at hsum_Wa_ge; omega
  · have hpt : ∀ v ∈ V', 4 * Wa v + sIn v ≤ need6 v + outIn v * (1 - q4 v) := fun v hv => by
      have hW := hWa_cond v hv; have hfb := hforb_bds v hv; rw [hr] at hW hfb
      exact opta_n41_pt_r2 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        (by dsimp only [sR]; split_ifs <;> omega) (by dsimp only [d0]; split_ifs <;> omega)
        (hq4_le1 v hv) (by dsimp only [outIn]; split_ifs <;> omega) (by dsimp only [sIn]; split_ifs <;> omega)
        hfb.1 hfb.2 (hneed_case v hv) hW
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hsum_sIn, hsum_oq0] at hs
    rw [hr] at hsum_Wa_ge; dsimp only [V', q4] at hsum_Wa_ge hsum_n16 hs ⊢; omega
  · have hpt : ∀ v ∈ V', 2 * Wa v + sIn v ≤ need6 v + outIn v * (1 - q4 v) := fun v hv => by
      have hW := hWa_cond v hv; have hfb := hforb_bds v hv; rw [hr] at hW hfb
      exact opta_n41_pt_r3 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        (by dsimp only [sR]; split_ifs <;> omega) (by dsimp only [d0]; split_ifs <;> omega)
        (hq4_le1 v hv) (by dsimp only [outIn]; split_ifs <;> omega) (by dsimp only [sIn]; split_ifs <;> omega)
        hfb.1 hfb.2 (hneed_case v hv) hW
    have hs := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hsum_sIn, hsum_oq0] at hs
    rw [hr] at hsum_Wa_ge; dsimp only [V', q4] at hsum_Wa_ge hsum_n16 hs ⊢; omega
  · have hpt : ∀ v ∈ V', 2 * Wa v + 2 * sR v + sIn v ≤ 2 + need6 v + outIn v * (1 - q4 v) := fun v hv => by
      have hW := hWa_cond v hv; have hfb := hforb_bds v hv; rw [hr] at hW hfb
      exact opta_n41_pt_r4 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        (by dsimp only [sR]; split_ifs <;> omega) (by dsimp only [d0]; split_ifs <;> omega)
        (hq4_le1 v hv) (by dsimp only [outIn]; split_ifs <;> omega) (by dsimp only [sIn]; split_ifs <;> omega)
        hfb.1 hfb.2 (hneed_case v hv) hW
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sR, hsum_sIn, hsum_oq0] at hs
    rw [hr] at hsum_Wa_ge hs; dsimp only [V', q4] at hsum_Wa_ge hsum_n16 hs ⊢; omega
  · have hpt : ∀ v ∈ V', 4 * Wa v + 4 * sR v + sIn v ≤ 4 + 2 * dRc v + 3 * need6 v + outIn v * (1 - q4 v) := fun v hv => by
      have hW := hWa_cond v hv; have hfb := hforb_bds v hv; rw [hr] at hW hfb
      exact opta_n41_pt_r5 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        (by dsimp only [sR]; split_ifs <;> omega) (by dsimp only [d0]; split_ifs <;> omega)
        (hq4_le1 v hv) (by dsimp only [outIn]; split_ifs <;> omega) (by dsimp only [sIn]; split_ifs <;> omega)
        hfb.1 hfb.2 (hneed_case v hv) hW
    have hs := sum_le_sum hpt
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hV'12, hsum_sR, hsum_sIn, hsum_dRc, hsum_oq0] at hs
    rw [hr] at hsum_Wa_ge hs; dsimp only [V', q4] at hsum_Wa_ge hsum_3n46 hs ⊢; omega
end E19D6N4OptAOne
namespace E19D6N4OptAT0One
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4OptAOne
open scoped Classical
set_option maxHeartbeats 1600000 in
lemma exists_good_triple_t0_n4_1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (b4 : Block13) (hb4_T : b4 ∈ T) (hb4_4 : b4.card = 4)
    (s0 : Fin 13)
    (hs0P : s0 ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) :
    let V' := univ.erase H.v0
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := V'.filter fun v => dT v ≤ 1
    let hitP := fun t0 : Block13 => (P \ t0).filter fun v =>
      dT v = 1 ∧ q4 v = 0 ∧ ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty
    ∃ t0 ∈ T, t0.card = 3 ∧ (t0 ∩ P).card ≤ 1 ∧
      (¬ (P.card = 6 ∧ ∑ v ∈ P, q4 v = 0) → P.card ≤ 6 → s0 ∉ t0) ∧
      (P.card = 6 → ∑ v ∈ P, q4 v = 0 → 2 ≤ (hitP t0).card) ∧
      (P.card = 7 → ∑ v ∈ P, q4 v = 1 → 2 ≤ (hitP t0).card) ∧
      (P.card = 7 → 2 ≤ ∑ v ∈ P, q4 v → (b4 ∩ t0).Nonempty) ∧
      ∃ f : ↑(T.erase t0) → Fin 6, Function.Injective f ∧ ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1 := by
  intro V' dT q4 P hitP
  have hV'12 : V'.card = 12 := by rw [cem (mem_univ _), card_univ, Fintype.card_fin]
  let Q := V' \ P
  have hP_sub : P ⊆ V' := filter_subset _ _
  have hPQ_card : P.card + Q.card = 12 := by
    have h := card_sdiff_add_card_eq_card hP_sub; change Q.card + P.card = V'.card at h; omega
  let T3 := T.filter fun b => b.card = 3
  let T4 := T.filter fun b => b.card = 4
  have hT4_eq : T4 = {b4} := eq_singleton_iff_unique_mem.mpr
    ⟨mf2 ⟨hb4_T, hb4_4⟩, fun b hb => by
      obtain ⟨x, hx⟩ := card_eq_one.mp hn4_1
      have h1 : b = x := mg1 (hx ▸ hb)
      have h2 : b4 = x := mg1 (hx ▸ mf2 ⟨hb4_T, hb4_4⟩)
      exact h1.trans h2.symm⟩
  have hT_part : T = T3 ∪ T4 := by
    ext b; simp only [T3, T4, mem_union, mem_filter]
    constructor
    · intro hb
      have h3 := (mf1 (mf1 (hT_sub hb)).1).2
      have h4 := hb4 b (mf1 (mf1 (hT_sub hb)).1).1
      by_cases h : b.card = 4
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdj_34 : Disjoint T3 T4 := disjoint_filter.mpr fun _ _ h3 h4 => by omega
  have hT3_6 : T3.card = 6 := by
    have := cud hdj_34; rw [← hT_part, hT7, hn4_1] at this; omega
  have hb4_L : b4 ∈ L := (mf1 (mf1 (hT_sub hb4_T)).1).1
  have hhit2_le4 : ∀ c1 c2 : Fin 6, c1 ≠ c2 →
      (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 4 := fun c1 c2 hne =>
    (clc (filter_subset_filter _ hT_sub)).trans (H.card_hit_two_le_four hlin c1 c2 hne)
  obtain ⟨_, hP_le7, _, hP6_bd, hP7_bd, _⟩ := opta_pair_count_bounds_n4_1 H hlin hb4 T hT_sub hT7 hn4_1
  change P.card ≤ 7 at hP_le7
  change P.card = 6 → 4 ≤ ∑ v ∈ P, dT v ∧ 9 ≤ 2 * ∑ v ∈ P, dT v + ∑ v ∈ P, q4 v ∧ 10 ≤ 2 * ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v at hP6_bd
  change P.card = 7 → ∑ v ∈ P, dT v = 7 ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ ∑ v ∈ P, q4 v ≤ 3 at hP7_bd
  have hpick_of_good : (∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => S3 ⊆ H.hit t).card ≤ 3) →
      ∀ Good ⊆ T3, 2 ≤ Good.card →
        ∃ t0 ∈ Good, ∃ f : ↑(T.erase t0) → Fin 6, Function.Injective f ∧ ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1 := by
    intro hnoC3 Good hGsub hG2
    let BadC2 := Good.filter fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t
    have hBadC2_le1 : BadC2.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < BadC2.card)
      obtain ⟨c1, hc1⟩ := (mf1 ht1).2
      obtain ⟨c2, hc2⟩ := (mf1 ht2).2
      have hc12 : c1 ≠ c2 := fun e => by
        obtain ⟨t_av, ht_avT, hc1_av⟩ := hnoC2 c1
        have hnot1 : t_av ∉ T.erase t1 := fun hm => (ms1 hc1_av).2 (hc1 t_av hm)
        have hnot2 : t_av ∉ T.erase t2 := fun hm => (ms1 hc1_av).2 (e ▸ hc2 t_av hm)
        have e1 : t_av = t1 := by by_contra hne; exact hnot1 (me2 ⟨hne, ht_avT⟩)
        have e2 : t_av = t2 := by by_contra hne; exact hnot2 (me2 ⟨hne, ht_avT⟩)
        exact ht12 (e1.symm.trans e2)
      have ht1T : t1 ∈ T := (mf1 (hGsub (mf1 ht1).1)).1
      have ht2T : t2 ∈ T := (mf1 (hGsub (mf1 ht2).1)).1
      have hsub5 : (T.erase t1).erase t2 ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
        have hne2 := (me1 ht).1; have ht1' := mme ht
        exact mf2 ⟨mme ht1', hc1 t ht1', hc2 t (me2 ⟨hne2, mme ht1'⟩)⟩
      have hle := (clc hsub5).trans (hhit2_le4 c1 c2 hc12)
      rw [cem (me2 ⟨ht12.symm, ht2T⟩), cem ht1T, hT7] at hle; omega
    have hrem_pos : 0 < (Good \ BadC2).card := by
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t) Good)
      change (Good \ BadC2).card + BadC2.card = Good.card at hsd; omega
    obtain ⟨t0, ht0_mem⟩ := card_pos.mp hrem_pos
    have ht0G := (ms1 ht0_mem).1; have ht0_nC2 := (ms1 ht0_mem).2
    have ht0T : t0 ∈ T := (mf1 (hGsub ht0G)).1
    let T' := T.erase t0
    have hT'_sub : T' ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := (erase_subset _ _).trans hT_sub
    have hT'6 : T'.card = 6 := by rw [cem ht0T, hT7]
    have hn4_T' : (T'.filter fun b => b.card = 4).card ≤ 2 :=
      (clc (filter_subset_filter _ (erase_subset _ _))).trans (by omega)
    have hnoC2' : T'.card = 6 → ∀ c : Fin 6, ∃ t ∈ T', c ∈ H.avail t := fun _ c => by
      by_contra hall; push Not at hall
      exact ht0_nC2 (mf2 ⟨ht0G, c, fun t ht => by
        by_contra hnh; exact hall t ht (ms2 ⟨mem_univ c, hnh⟩)⟩)
    have hnoC3' : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T'.filter fun t => S3 ⊆ H.hit t).card ≤ 3 := fun S3 hS3 =>
      (clc (filter_subset_filter _ (erase_subset t0 T))).trans (hnoC3 S3 hS3)
    obtain ⟨f, hfinj, hfav⟩ := exists_k6_l1 H hlin hb4 T' hT'_sub (le_of_eq hT'6) hn4_T' hnoC2' hnoC3'
    exact ⟨t0, ht0G, f, hfinj, hfav⟩
  by_cases hC3 : ∃ S3 : Finset (Fin 6), S3.card = 3 ∧ 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card
  · obtain ⟨S3, hS3, hP4_ge4⟩ := hC3
    let P4 := T.filter fun t => S3 ⊆ H.hit t
    let Vp := S3.biUnion fun c => (H.starTri c).erase H.v0
    have hVp6 : Vp.card = 6 := by
      have hpw : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0) := fun c1 _ c2 _ hne =>
        disjoint_left.mpr fun x h1 h2 => hne ((H.hcol_unique x (me1 h1).1 c1 (me1 h1).2).symm.trans
          (H.hcol_unique x (me1 h2).1 c2 (me1 h2).2))
      rw [card_biUnion hpw]
      calc _ = ∑ _c ∈ S3, 2 := sum_congr rfl fun c _ => by rw [cem (H.hstar_v0 c), H.hstar_card c]
        _ = 6 := by rw [sum_const, smul_eq_mul, hS3]
    have hP4_inter3 : ∀ t ∈ P4, (t ∩ Vp).card = 3 := fun t ht => by
      have htT := (mf1 ht).1; have hS3h := (mf1 ht).2
      have hnv0 := (mf1 (hT_sub htT)).2
      have h1 : ∀ c ∈ S3, ((H.starTri c).erase H.v0 ∩ t).card = 1 := fun c hc => by
        obtain ⟨x, hx⟩ := (H.hit_mem_iff t hnv0 c).mp (hS3h hc)
        have hxt := (mi1 hx).1; have hxc := (mi1 hx).2
        have hxne : x ≠ H.v0 := fun e => hnv0 (e ▸ hxt)
        have hge1 : 1 ≤ ((H.starTri c).erase H.v0 ∩ t).card := card_pos.mpr ⟨x, mi2 ⟨me2 ⟨hxne, hxc⟩, hxt⟩⟩
        have hle1 : ((H.starTri c).erase H.v0 ∩ t).card ≤ 1 :=
          (clc (inter_subset_inter_right (erase_subset _ _))).trans
            (hlin (H.starTri c) (mf1 (H.hstar_mem c)).1 t (mf1 (mf1 (hT_sub htT)).1).1
              (fun e => hnv0 (e ▸ H.hstar_v0 c)))
        omega
      have heq : t ∩ Vp = S3.biUnion fun c => (H.starTri c).erase H.v0 ∩ t := by
        ext x; simp only [Vp, mem_inter, mem_biUnion]; exact ⟨fun ⟨a, c, hc, b⟩ => ⟨c, hc, b, a⟩, fun ⟨c, hc, b, a⟩ => ⟨a, c, hc, b⟩⟩
      have hpw : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0 ∩ t) := fun c1 _ c2 _ hne =>
        disjoint_left.mpr fun x h1 h2 => hne ((H.hcol_unique x (me1 (mi1 h1).1).1 c1 (me1 (mi1 h1).1).2).symm.trans
          (H.hcol_unique x (me1 (mi1 h2).1).1 c2 (me1 (mi1 h2).1).2))
      rw [heq, card_biUnion hpw]
      calc _ = ∑ _c ∈ S3, 1 := sum_congr rfl h1
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hS3]
    obtain ⟨ca, hca, cb, hcb, hcab⟩ : ∃ ca ∈ S3, ∃ cb ∈ S3, ca ≠ cb := by
      obtain ⟨ca, hca⟩ := card_pos.mp (by omega : 0 < S3.card)
      obtain ⟨cb, hcb⟩ := card_pos.mp (by rw [cem hca]; omega : 0 < (S3.erase ca).card)
      exact ⟨ca, hca, cb, mme hcb, (me1 hcb).1.symm⟩
    have hP4_4 : P4.card = 4 := by
      have hsub : P4 ⊆ T.filter fun t => ca ∈ H.hit t ∧ cb ∈ H.hit t := fun t ht =>
        mf2 ⟨(mf1 ht).1, (mf1 ht).2 hca, (mf1 ht).2 hcb⟩
      have hle4 := (clc hsub).trans (hhit2_le4 ca cb hcab)
      change 4 ≤ P4.card at hP4_ge4; omega
    have hVp_deg2 : ∀ v ∈ Vp, 2 ≤ (P4.filter fun t => v ∈ t).card := fun v hv => by
      obtain ⟨c, hcS3, hvc⟩ := mem_biUnion.mp hv
      have h2 : ((H.starTri c).erase H.v0).card = 2 := by rw [cem (H.hstar_v0 c), H.hstar_card c]
      obtain ⟨v', hv'⟩ := card_pos.mp (by rw [cem hvc, h2]; omega : 0 < (((H.starTri c).erase H.v0).erase v).card)
      have hv'ne := (me1 hv').1; have hv'c := mme hv'
      have hv'_le2 : (P4.filter fun t => v' ∈ t).card ≤ 2 := by
        by_contra hgt3
        obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < (P4.filter fun t => v' ∈ t).card)
        obtain ⟨t3, ht3⟩ := card_pos.mp (by
          rw [cem (me2 ⟨ht12.symm, ht2⟩), cem ht1]; omega : 0 < (((P4.filter fun t => v' ∈ t).erase t1).erase t2).card)
        have h3ne2 := (me1 ht3).1; have h3ne1 := (me1 (mme ht3)).1
        have ht3' := mme (mme ht3)
        let F3 : Finset Block13 := {t1, t2, t3}
        have hF3_3 : F3.card = 3 := by
          rw [cin (by simp [ht12, h3ne1.symm]), card_pair h3ne2.symm]
        have hF3_sub : F3 ⊆ P4.filter fun t => v' ∈ t := by
          intro t ht; simp only [F3, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
        have hdj_F3 : (F3 : Set Block13).PairwiseDisjoint (fun t => (t ∩ Vp).erase v') := fun a ha b hb hne =>
          disjoint_left.mpr fun x h1 h2 => by
            have hxne := (me1 h1).1
            have haT := (mf1 (mf1 (hF3_sub ha)).1).1
            have hbT := (mf1 (mf1 (hF3_sub hb)).1).1
            have hsub2 : ({x, v'} : Block13) ⊆ a ∩ b := insert_subset
              (mi2 ⟨(mi1 (me1 h1).2).1, (mi1 (me1 h2).2).1⟩)
              (singleton_subset_iff.mpr (mi2 ⟨(mf1 (hF3_sub ha)).2, (mf1 (hF3_sub hb)).2⟩))
            have hc := clc hsub2; rw [card_pair hxne] at hc
            have := hlin a (mf1 (mf1 (hT_sub haT)).1).1 b (mf1 (mf1 (hT_sub hbT)).1).1 hne; omega
        have hbi_sub : F3.biUnion (fun t => (t ∩ Vp).erase v') ⊆ (Vp.erase v').erase v := fun x hx => by
          obtain ⟨t, htF3, hxt⟩ := mem_biUnion.mp hx
          have hxne' := (me1 hxt).1; have hxtV := (me1 hxt).2
          have hxv_ne : x ≠ v := fun e => by
            subst e
            have htT := (mf1 (mf1 (hF3_sub htF3)).1).1
            have hsub2 : ({x, v'} : Block13) ⊆ H.starTri c ∩ t := insert_subset
              (mi2 ⟨(me1 hvc).2, (mi1 hxtV).1⟩)
              (singleton_subset_iff.mpr (mi2 ⟨(me1 hv'c).2, (mf1 (hF3_sub htF3)).2⟩))
            have hc := clc hsub2; rw [card_pair hv'ne.symm] at hc
            have := hlin (H.starTri c) (mf1 (H.hstar_mem c)).1 t (mf1 (mf1 (hT_sub htT)).1).1
              (fun h => (mf1 (hT_sub htT)).2 (h ▸ H.hstar_v0 c)); omega
          exact me2 ⟨hxv_ne, me2 ⟨hxne', (mi1 hxtV).2⟩⟩
        have hge6 : 6 ≤ (F3.biUnion fun t => (t ∩ Vp).erase v').card := by
          rw [card_biUnion hdj_F3]
          calc 6 = ∑ _t ∈ F3, 2 := by rw [sum_const, smul_eq_mul, hF3_3]
            _ ≤ ∑ t ∈ F3, ((t ∩ Vp).erase v').card := sum_le_sum fun t ht => by
                have hv't : v' ∈ t ∩ Vp := mi2 ⟨(mf1 (hF3_sub ht)).2, mem_biUnion.mpr ⟨c, hcS3, hv'c⟩⟩
                rw [cem hv't, hP4_inter3 t (mf1 (hF3_sub ht)).1]
        have hle4 : ((Vp.erase v').erase v).card ≤ 4 := by
          rw [cem (me2 ⟨hv'ne.symm, hv⟩), cem (mem_biUnion.mpr ⟨c, hcS3, hv'c⟩), hVp6]
        have := clc hbi_sub; omega
      have hpart_P4 : P4 = (P4.filter fun t => v ∈ t) ∪ (P4.filter fun t => v' ∈ t) := by
        ext t; simp only [mem_union, mem_filter]
        constructor
        · intro ht; have htT := (mf1 ht).1
          obtain ⟨x, hx⟩ := (H.hit_mem_iff t (mf1 (hT_sub htT)).2 c).mp ((mf1 ht).2 hcS3)
          have hxt := (mi1 hx).1; have hxc := (mi1 hx).2
          have hx_er : x ∈ (H.starTri c).erase H.v0 := me2 ⟨fun e => (mf1 (hT_sub htT)).2 (e ▸ hxt), hxc⟩
          have hpair : (H.starTri c).erase H.v0 = {v, v'} := (escl
            (insert_subset hvc (singleton_subset_iff.mpr hv'c)) (by rw [card_pair hv'ne.symm, h2])).symm
          rw [hpair] at hx_er
          rcases mem_insert.mp hx_er with rfl | h2'; exact Or.inl ⟨ht, hxt⟩; exact Or.inr ⟨ht, mg1 h2' ▸ hxt⟩
        · exact fun h => h.elim And.left And.left
      have hdj_vv' : Disjoint (P4.filter fun t => v ∈ t) (P4.filter fun t => v' ∈ t) :=
        disjoint_filter.mpr fun t ht hvt hv't => by
          have htT := (mf1 ht).1
          have hsub2 : ({v, v'} : Block13) ⊆ H.starTri c ∩ t := insert_subset
            (mi2 ⟨(me1 hvc).2, hvt⟩) (singleton_subset_iff.mpr (mi2 ⟨(me1 hv'c).2, hv't⟩))
          have hc := clc hsub2; rw [card_pair hv'ne.symm] at hc
          have := hlin (H.starTri c) (mf1 (H.hstar_mem c)).1 t (mf1 (mf1 (hT_sub htT)).1).1
            (fun h => (mf1 (hT_sub htT)).2 (h ▸ H.hstar_v0 c)); omega
      have hcu := cud hdj_vv'; rw [← hpart_P4, hP4_4] at hcu; omega
    have hVp_sub_Q : Vp ⊆ Q := fun v hv => by
      obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
      refine ms2 ⟨me2 ⟨(me1 hvc).1, mem_univ v⟩, fun hvP => ?_⟩
      have hd1 := (mf1 hvP).2
      have hle : (P4.filter fun t => v ∈ t).card ≤ dT v :=
        clc (filter_subset_filter (fun t => v ∈ t) (filter_subset (fun t => S3 ⊆ H.hit t) T))
      have hge2 := hVp_deg2 v hv; dsimp only [dT] at hd1 hle; omega
    have hP_le6_C3 : P.card ≤ 6 := by have := clc hVp_sub_Q; omega
    have hnot_P6_sq0 : ¬ (P.card = 6 ∧ ∑ v ∈ P, q4 v = 0) := by
      rintro ⟨hP6, hsq0⟩
      have hQ6 : Q.card = 6 := by omega
      have hVp_eq_Q : Vp = Q := escl hVp_sub_Q (by omega)
      have hb4_sub_Q : b4 ⊆ Q := fun x hx => by
        have hxne : x ≠ H.v0 := fun e => (mf1 (hT_sub hb4_T)).2 (e ▸ hx)
        refine ms2 ⟨me2 ⟨hxne, mem_univ x⟩, fun hxP => ?_⟩
        have h1 : 1 ≤ q4 x := card_pos.mpr ⟨b4, mf2 ⟨mf2 ⟨hb4_T, hb4_4⟩, hx⟩⟩
        have hle := single_le_sum (fun v _ => Nat.zero_le (q4 v)) hxP; omega
      have hhit_sub : H.hit b4 ⊆ S3 := fun c hc => by
        obtain ⟨x, hx⟩ := (H.hit_mem_iff b4 (mf1 (hT_sub hb4_T)).2 c).mp hc
        have hxb4 := (mi1 hx).1; have hxc := (mi1 hx).2
        have hxVp : x ∈ Vp := hVp_eq_Q.symm ▸ hb4_sub_Q hxb4
        obtain ⟨c', hc'S3, hxc'⟩ := mem_biUnion.mp hxVp
        have heq : c = c' := (H.hcol_unique x (me1 hxc').1 c hxc).symm.trans (H.hcol_unique x (me1 hxc').1 c' (me1 hxc').2)
        exact heq ▸ hc'S3
      have hle := clc hhit_sub; rw [H.hit_card_eq hlin b4 (hT_sub hb4_T), hb4_4, hS3] at hle; omega
    have hP4_T3_ge3 : 3 ≤ (P4 ∩ T3).card := by
      have hsub : P4 \ T4 ⊆ P4 ∩ T3 := fun t ht => by
        have htP4 := (ms1 ht).1; have ht_n4 := (ms1 ht).2
        have htT := (mf1 htP4).1
        have h3 := (mf1 (mf1 (hT_sub htT)).1).2
        have h4 := hb4 t (mf1 (mf1 (hT_sub htT)).1).1
        exact mi2 ⟨htP4, mf2 ⟨htT, by by_contra hne; exact ht_n4 (mf2 ⟨htT, by omega⟩)⟩⟩
      have hsd := card_sdiff_add_card_inter P4 T4
      have hi_le1 : (P4 ∩ T4).card ≤ 1 := (clc inter_subset_right).trans (le_of_eq hn4_1)
      have := clc hsub; omega
    let BadC2 := (P4 ∩ T3).filter fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t
    have hBadC2_le1 : BadC2.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < BadC2.card)
      obtain ⟨c1, hc1⟩ := (mf1 ht1).2; obtain ⟨c2, hc2⟩ := (mf1 ht2).2
      have hc12 : c1 ≠ c2 := fun e => by
        obtain ⟨t_av, ht_avT, hc1_av⟩ := hnoC2 c1
        have e1 : t_av = t1 := by by_contra hne; exact (ms1 hc1_av).2 (hc1 t_av (me2 ⟨hne, ht_avT⟩))
        have e2 : t_av = t2 := by by_contra hne; exact (ms1 hc1_av).2 (e ▸ hc2 t_av (me2 ⟨hne, ht_avT⟩))
        exact ht12 (e1.symm.trans e2)
      have ht1T : t1 ∈ T := (mf1 (mi1 (mf1 ht1).1).1).1
      have ht2T : t2 ∈ T := (mf1 (mi1 (mf1 ht2).1).1).1
      have hsub5 : (T.erase t1).erase t2 ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht =>
        mf2 ⟨mme (mme ht), hc1 t (mme ht),
          hc2 t (me2 ⟨(me1 ht).1, mme (mme ht)⟩)⟩
      have hle := (clc hsub5).trans (hhit2_le4 c1 c2 hc12)
      rw [cem (me2 ⟨ht12.symm, ht2T⟩), cem ht1T, hT7] at hle; omega
    have hrem : 0 < ((P4 ∩ T3) \ BadC2).card := by
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t) (P4 ∩ T3))
      change ((P4 ∩ T3) \ BadC2).card + BadC2.card = (P4 ∩ T3).card at hsd; omega
    obtain ⟨t0, ht0_mem⟩ := card_pos.mp hrem
    have ht0_P4 := (mi1 (ms1 ht0_mem).1).1
    have ht0_T3 := (mi1 (ms1 ht0_mem).1).2
    have ht0_nC2 := (ms1 ht0_mem).2
    have ht0_T := (mf1 ht0_T3).1; have ht0_3 := (mf1 ht0_T3).2
    have ht0_sub_Vp : t0 ⊆ Vp := escl inter_subset_left (by rw [ht0_3, hP4_inter3 t0 ht0_P4]) ▸ inter_subset_right
    have ht0_disj_P : t0 ∩ P = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      (ms1 (hVp_sub_Q (ht0_sub_Vp (mi1 hv).1))).2 (mi1 hv).2
    have hs0_nt0 : s0 ∉ t0 := fun h => nme s0 (ht0_disj_P ▸ mi2 ⟨h, hs0P⟩)
    let T' := T.erase t0
    have hT'_sub : T' ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := (erase_subset _ _).trans hT_sub
    have hT'6 : T'.card = 6 := by rw [cem ht0_T, hT7]
    have hn4_T' : (T'.filter fun b => b.card = 4).card ≤ 2 :=
      (clc (filter_subset_filter _ (erase_subset _ _))).trans (by omega)
    have hnoC2' : T'.card = 6 → ∀ c : Fin 6, ∃ t ∈ T', c ∈ H.avail t := fun _ c => by
      by_contra hall; push Not at hall
      exact ht0_nC2 (mf2 ⟨(ms1 ht0_mem).1, c, fun t ht => by
        by_contra hnh; exact hall t ht (ms2 ⟨mem_univ c, hnh⟩)⟩)
    have hnoC3' : ∀ S3' : Finset (Fin 6), S3'.card = 3 → (T'.filter fun t => S3' ⊆ H.hit t).card ≤ 3 := fun S3' hS3' => by
      by_contra hgt3
      let P4' := T'.filter fun t => S3' ⊆ H.hit t
      have hP4'_ge4 : 4 ≤ P4'.card := by push Not at hgt3; exact hgt3
      by_cases hS_eq : S3' = S3
      · subst hS_eq
        have hsub : P4' ⊆ P4.erase t0 := fun t ht =>
          me2 ⟨(me1 (mf1 ht).1).1, mf2 ⟨mme (mf1 ht).1, (mf1 ht).2⟩⟩
        have hle := clc hsub; rw [cem ht0_P4, hP4_4] at hle; omega
      · have hinter_le2 : (S3 ∩ S3').card ≤ 2 := by
          by_contra hge3
          have heq1 : S3 ∩ S3' = S3 := escl inter_subset_left (by omega)
          have heq2 : S3 ∩ S3' = S3' := escl inter_subset_right (by omega)
          exact hS_eq (heq2.symm.trans heq1)
        by_cases h2 : (S3 ∩ S3').card = 2
        · obtain ⟨c1, c2, hc12, hI_eq⟩ := card_eq_two.mp h2
          have hc1_3 : c1 ∈ S3 := (mi1 (hI_eq ▸ mem_insert_self c1 {c2})).1
          have hc2_3 : c2 ∈ S3 := (mi1 (hI_eq ▸ mem_insert_of_mem (mem_singleton_self c2))).1
          have hc1_3' : c1 ∈ S3' := (mi1 (hI_eq ▸ mem_insert_self c1 {c2})).2
          have hc2_3' : c2 ∈ S3' := (mi1 (hI_eq ▸ mem_insert_of_mem (mem_singleton_self c2))).2
          have hsub_u : P4 ∪ P4' ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
            rcases mu1 ht with h | h
            · exact mf2 ⟨(mf1 h).1, (mf1 h).2 hc1_3, (mf1 h).2 hc2_3⟩
            · exact mf2 ⟨mme (mf1 h).1, (mf1 h).2 hc1_3', (mf1 h).2 hc2_3'⟩
          have hle4 := (clc hsub_u).trans (hhit2_le4 c1 c2 hc12)
          have hP4_sub_u : P4 ⊆ P4 ∪ P4' := subset_union_left
          have hP4'_sub_P4 : P4' ⊆ P4 := by
            have heq := escl hP4_sub_u (by omega); exact subset_union_right.trans heq.symm.subset
          have ht0_nP4' : t0 ∉ P4' := fun hm => (me1 (mf1 hm).1).1 rfl
          have hsub_er : P4' ⊆ P4.erase t0 := fun t ht => me2 ⟨fun e => ht0_nP4' (e ▸ ht), hP4'_sub_P4 ht⟩
          have hle := clc hsub_er; rw [cem ht0_P4, hP4_4] at hle; omega
        · have hun_ge5 : 5 ≤ (S3 ∪ S3').card := by have := card_union_add_card_inter S3 S3'; omega
          have hP4_inter_pos : 0 < (P4 ∩ P4').card := by
            have hsubT : P4 ∪ P4' ⊆ T := union_subset (filter_subset (fun t => S3 ⊆ H.hit t) T)
              ((filter_subset (fun t => S3' ⊆ H.hit t) T').trans (erase_subset t0 T))
            have hle := (clc hsubT).trans (le_of_eq hT7)
            have := card_union_add_card_inter P4 P4'; omega
          obtain ⟨t, ht⟩ := card_pos.mp hP4_inter_pos
          have hsub_hit : S3 ∪ S3' ⊆ H.hit t := union_subset (mf1 (mi1 ht).1).2 (mf1 (mi1 ht).2).2
          have hle := clc hsub_hit; have htT := (mf1 (mi1 ht).1).1
          rw [H.hit_card_eq hlin t (hT_sub htT)] at hle
          have := hb4 t (mf1 (mf1 (hT_sub htT)).1).1; omega
    obtain ⟨f, hfinj, hfav⟩ := exists_k6_l1 H hlin hb4 T' hT'_sub (le_of_eq hT'6) hn4_T' hnoC2' hnoC3'
    exact ⟨t0, ht0_T, ht0_3, by rw [ht0_disj_P, card_empty]; omega, fun _ _ => hs0_nt0,
      fun h6 hq0 => absurd ⟨h6, hq0⟩ hnot_P6_sq0, fun h7 _ => by omega, fun h7 _ => by omega, f, hfinj, hfav⟩
  push Not at hC3
  have hnoC3 : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => S3 ⊆ H.hit t).card ≤ 3 := fun S3 hS3 => by
    have := hC3 S3 hS3; omega
  by_cases hR1 : P.card ≤ 6 ∧ ¬ (P.card = 6 ∧ ∑ v ∈ P, q4 v = 0)
  · let Bad := T3.filter fun t => s0 ∈ t ∨ 2 ≤ (t ∩ P).card
    have hpw_P : (Bad : Set Block13).PairwiseDisjoint (fun t => t ∩ P) := fun t1 ht1 t2 ht2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        have hd1 := (mf1 (mi1 hv1).2).2
        have hsub : ({t1, t2} : Finset Block13) ⊆ T.filter fun b => v ∈ b :=
          insert_subset (mf2 ⟨(mf1 (mf1 ht1).1).1, (mi1 hv1).1⟩)
            (singleton_subset_iff.mpr (mf2 ⟨(mf1 (mf1 ht2).1).1, (mi1 hv2).1⟩))
        have hc2 := clc hsub; rw [card_pair hne] at hc2; dsimp only [dT] at hd1; omega
    have hBad_le3 : Bad.card ≤ 3 := by
      have hsum_le6 : ∑ t ∈ Bad, (t ∩ P).card ≤ 6 := by
        rw [← card_biUnion hpw_P]
        exact (clc (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans hR1.1
      by_cases hex_s : ∃ ts ∈ Bad, s0 ∈ ts
      · obtain ⟨ts, htsB, hsts⟩ := hex_s
        have hts_ge1 : 1 ≤ (ts ∩ P).card := card_pos.mpr ⟨s0, mi2 ⟨hsts, hs0P⟩⟩
        have hrest_ge2 : 2 * (Bad.erase ts).card ≤ ∑ t ∈ Bad.erase ts, (t ∩ P).card := by
          calc 2 * (Bad.erase ts).card = ∑ _t ∈ Bad.erase ts, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ t ∈ Bad.erase ts, (t ∩ P).card := sum_le_sum fun t ht => by
                have htB := mme ht; have hne := (me1 ht).1
                rcases (mf1 htB).2 with hst | hge2
                · exfalso; exact disjoint_left.mp (hpw_P htB htsB hne) (mi2 ⟨hst, hs0P⟩) (mi2 ⟨hsts, hs0P⟩)
                · exact hge2
        rw [← add_sum_erase Bad (fun t => (t ∩ P).card) htsB] at hsum_le6
        rw [cem htsB] at hrest_ge2; omega
      · push Not at hex_s
        have hge2 : 2 * Bad.card ≤ ∑ t ∈ Bad, (t ∩ P).card := by
          calc 2 * Bad.card = ∑ _t ∈ Bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ t ∈ Bad, (t ∩ P).card := sum_le_sum fun t ht => (mf1 ht).2.elim (fun h => absurd h (hex_s t ht)) id
        omega
    let Good := T3 \ Bad
    have hGood_ge3 : 3 ≤ Good.card := by
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t => s0 ∈ t ∨ 2 ≤ (t ∩ P).card) T3)
      change Good.card + Bad.card = T3.card at hsd; omega
    obtain ⟨t0, ht0G, f, hfinj, hfav⟩ := hpick_of_good hnoC3 Good sdiff_subset (by omega)
    have ht0T3 := (ms1 ht0G).1; have ht0nB := (ms1 ht0G).2
    have hnot_or : ¬ (s0 ∈ t0 ∨ 2 ≤ (t0 ∩ P).card) := fun h => ht0nB (mf2 ⟨ht0T3, h⟩)
    exact ⟨t0, (mf1 ht0T3).1, (mf1 ht0T3).2, by omega,
      fun _ _ => fun h => hnot_or (Or.inl h), fun h6 hq0 => absurd ⟨h6, hq0⟩ hR1.2,
      fun h7 _ => by omega, fun h7 _ => by omega, f, hfinj, hfav⟩
  have hsum_dT_V' : ∑ v ∈ V', dT v = 22 := by
    have h1 := sum_deg_eq_cards H hb4 T hT_sub
    change ∑ v ∈ V', dT v = 3 * T.card + T4.card at h1; have : T4.card = 1 := hn4_1; omega
  have hsum_q4_V' : ∑ v ∈ V', q4 v = 4 := by
    have h1 := sum_deg_eq_cards H hb4 T4 ((filter_subset _ _).trans hT_sub)
    have h44 : T4.filter (fun b => b.card = 4) = T4 := filter_true_of_mem fun b hb => (mf1 hb).2
    rw [h44] at h1; change ∑ v ∈ V', q4 v = 3 * T4.card + T4.card at h1; have : T4.card = 1 := hn4_1; omega
  have hsum_dT_PQ : ∑ v ∈ P, dT v + ∑ v ∈ Q, dT v = 22 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_dT_V']
  have hsum_q4_PQ : ∑ v ∈ P, q4 v + ∑ v ∈ Q, q4 v = 4 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_q4_V']
  have hsum_bQ_T3 : ∑ b ∈ T3, (b ∩ Q).card + (b4 ∩ Q).card = ∑ v ∈ Q, dT v := by
    have h1 : ∑ b ∈ T, (b ∩ Q).card = ∑ v ∈ Q, dT v := by
      have ha : ∀ b ∈ T, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
        congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
      rw [sum_congr rfl ha]; simp_rw [card_filter]; rw [sum_comm]
      exact sum_congr rfl fun v _ => by dsimp only [dT]; rw [card_filter]
    rw [← h1, hT_part, sum_union hdj_34, hT4_eq, sum_singleton]
  have hb4Q_eq : (b4 ∩ Q).card = ∑ v ∈ Q, q4 v := by
    have h1 : (b4 ∩ Q).card = ∑ b ∈ T4, (b ∩ Q).card := by rw [hT4_eq, sum_singleton]
    rw [h1]
    have ha : ∀ b ∈ T4, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
      congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [sum_congr rfl ha]; simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun v _ => by dsimp only [q4]; rw [card_filter]
  have hpair_T3 : ∀ S : Finset (Fin 13), ∑ b ∈ T3, (b ∩ S).card * ((b ∩ S).card - 1) ≤ S.card * (S.card - 1) := fun S => by
    let pairs (s : Finset (Fin 13)) : Finset (Fin 13 × Fin 13) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
    have hpairs_card : ∀ s : Finset (Fin 13), (pairs s).card = s.card * (s.card - 1) := fun s => by
      have hdiag : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, e⟩ => ⟨a, ha, rfl, e⟩, fun ⟨x, hx, e1, e2⟩ => ⟨⟨e1 ▸ hx, e2 ▸ hx⟩, e1.symm.trans e2⟩⟩
      have hdj_p : Disjoint (pairs s) ((s ×ˢ s).filter fun p => p.1 = p.2) := disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hun_p : pairs s ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
        ext p; simp only [pairs, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hp => by by_cases h : p.1 = p.2; exact Or.inr ⟨hp, h⟩; exact Or.inl ⟨hp, h⟩⟩
      have hc := cud hdj_p
      rw [hun_p, card_product, hdiag, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at hc
      cases hs : s.card with
      | zero => rw [hs] at hc; omega
      | succ k => rw [hs] at hc; simp only [Nat.add_sub_cancel]; nlinarith
    have hT3L : T3 ⊆ L := fun b hb => (mf1 (mf1 (hT_sub (mf1 hb).1)).1).1
    have hpw : (T3 : Set Block13).PairwiseDisjoint (fun b => pairs (b ∩ S)) := fun a ha b hb hne =>
      disjoint_left.mpr fun p hpa hpb => by
        have h1 := mf1 hpa; have h2 := mf1 hpb
        have hp1 : p.1 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).1).1, (mi1 (mem_product.mp h2.1).1).1⟩
        have hp2 : p.2 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).2).1, (mi1 (mem_product.mp h2.1).2).1⟩
        have hle := (clc (insert_subset hp1 (singleton_subset_iff.mpr hp2))).trans (hlin a (hT3L ha) b (hT3L hb) hne)
        rw [card_pair h1.2] at hle; omega
    have hsub : T3.biUnion (fun b => pairs (b ∩ S)) ⊆ pairs S := fun p hp => by
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp; have h1 := mf1 hpb
      exact mf2 ⟨mem_product.mpr ⟨(mi1 (mem_product.mp h1.1).1).2,
        (mi1 (mem_product.mp h1.1).2).2⟩, h1.2⟩
    have hle := clc hsub; rw [card_biUnion hpw, hpairs_card S] at hle
    exact (sum_congr rfl fun b _ => (hpairs_card (b ∩ S)).symm) ▸ hle
  have hT3_PQ : ∀ b ∈ T3, (b ∩ P).card + (b ∩ Q).card = 3 := fun b hb => by
    have hbT := (mf1 hb).1; have hb3 := (mf1 hb).2
    have hdj : Disjoint (b ∩ P) (b ∩ Q) := disjoint_left.mpr fun x h1 h2 => (ms1 (mi1 h2).2).2 (mi1 h1).2
    have hun : (b ∩ P) ∪ (b ∩ Q) = b := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff]
      exact ⟨fun h => h.elim And.left And.left, fun hx =>
        if hP : x ∈ P then Or.inl ⟨hx, hP⟩
        else Or.inr ⟨hx, me2 ⟨fun e => (mf1 (hT_sub hbT)).2 (e ▸ hx), mem_univ x⟩, hP⟩⟩
    rw [← cud hdj, hun, hb3]
  by_cases hR2 : P.card = 7 ∧ 2 ≤ ∑ v ∈ P, q4 v
  · obtain ⟨hP7, hsq2⟩ := hR2
    obtain ⟨hsd7, _, hsq_le3⟩ := hP7_bd hP7
    have hQ5 : Q.card = 5 := by omega
    have hb4Q_card : (b4 ∩ Q).card = 4 - ∑ v ∈ P, q4 v := by omega
    have hsum_T3Q : ∑ b ∈ T3, (b ∩ Q).card = 11 + ∑ v ∈ P, q4 v := by omega
    let Qb := Q \ (b4 ∩ Q)
    have hQb_card : Qb.card = 1 + ∑ v ∈ P, q4 v := by rw [css inter_subset_right, hQ5, hb4Q_card]; omega
    have hsum_Qb_ub : 4 * ∑ b ∈ T3, (b ∩ Qb).card ≤ Qb.card * (Qb.card - 1) + 36 := by
      have hpt : ∀ b ∈ T3, 4 * (b ∩ Qb).card ≤ (b ∩ Qb).card * ((b ∩ Qb).card - 1) + 6 := fun b hb => by
        have hle3 : (b ∩ Qb).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hb).2)
        interval_cases (b ∩ Qb).card <;> omega
      have hs := sum_le_sum hpt; rw [← mul_sum, sum_add_distrib, sum_const, hT3_6, smul_eq_mul] at hs
      exact hs.trans (Nat.add_le_add_right (hpair_T3 Qb) 36)
    have hsum_b4_split : ∑ b ∈ T3, (b ∩ Q).card = ∑ b ∈ T3, (b ∩ Qb).card + ∑ b ∈ T3, (b ∩ (b4 ∩ Q)).card := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
      have hdj : Disjoint (b ∩ Qb) (b ∩ (b4 ∩ Q)) := disjoint_left.mpr fun x h1 h2 => (ms1 (mi1 h1).2).2 (mi1 h2).2
      have hun : (b ∩ Qb) ∪ (b ∩ (b4 ∩ Q)) = b ∩ Q := by
        ext x; simp only [Qb, mem_union, mem_inter, mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨a, c, _⟩ => ⟨a, c⟩) (fun ⟨a, _, c⟩ => ⟨a, c⟩),
          fun ⟨a, c⟩ => if hm : x ∈ b4 ∧ x ∈ Q then Or.inr ⟨a, hm⟩ else Or.inl ⟨a, c, hm⟩⟩
      rw [← cud hdj, hun]
    have hhit_b4_ge : ∑ b ∈ T3, (b ∩ (b4 ∩ Q)).card ≤ (T3.filter fun b => (b4 ∩ b).Nonempty).card := by
      rw [card_filter]
      refine sum_le_sum fun b hb => ?_
      have hbT := (mf1 hb).1; have hb3 := (mf1 hb).2
      have hbL := (mf1 (mf1 (hT_sub hbT)).1).1
      have hne : b ≠ b4 := fun e => by rw [e, hb4_4] at hb3; omega
      have hle1 : (b ∩ (b4 ∩ Q)).card ≤ 1 :=
        (clc (inter_subset_inter_left inter_subset_left)).trans (hlin b hbL b4 hb4_L hne)
      by_cases hne2 : (b4 ∩ b).Nonempty
      · rw [if_pos hne2]; exact hle1
      · rw [if_neg hne2]; rw [not_nonempty_iff_eq_empty] at hne2
        have hemp : b ∩ (b4 ∩ Q) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
          nme x (hne2 ▸ mi2 ⟨(mi1 (mi1 hx).2).1, (mi1 hx).1⟩)
        rw [hemp, card_empty]
    have hc1_le : (T3.filter fun b => 2 ≤ (b ∩ P).card).card ≤ 3 - ∑ v ∈ P, q4 v := by
      have hpt : ∀ b ∈ T3, 4 * (b ∩ Q).card + 2 * (if 2 ≤ (b ∩ P).card then 1 else 0) ≤
          (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
        have hPQ3 := hT3_PQ b hb
        have hle3 : (b ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hb).2)
        interval_cases (b ∩ Q).card <;> split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, Nat.cast_id, sum_add_distrib, sum_const, hT3_6, smul_eq_mul] at hs
      have hpair_T := by
        have hp_all := hpair_T3 Q
        let pairs (s : Finset (Fin 13)) : Finset (Fin 13 × Fin 13) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
        have hpairs_card : ∀ s : Finset (Fin 13), (pairs s).card = s.card * (s.card - 1) := fun s => by
          have hdiag : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
            ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨ha, _⟩, e⟩ => ⟨a, ha, rfl, e⟩, fun ⟨x, hx, e1, e2⟩ => ⟨⟨e1 ▸ hx, e2 ▸ hx⟩, e1.symm.trans e2⟩⟩
          have hdj_p : Disjoint (pairs s) ((s ×ˢ s).filter fun p => p.1 = p.2) := disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
          have hun_p : pairs s ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
            ext p; simp only [pairs, mem_union, mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun hp => by by_cases h : p.1 = p.2; exact Or.inr ⟨hp, h⟩; exact Or.inl ⟨hp, h⟩⟩
          have hc := cud hdj_p
          rw [hun_p, card_product, hdiag, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at hc
          cases hs' : s.card with
          | zero => rw [hs'] at hc; omega
          | succ k => rw [hs'] at hc; simp only [Nat.add_sub_cancel]; nlinarith
        have hTL : T ⊆ L := fun b hb => (mf1 (mf1 (hT_sub hb)).1).1
        have hpw : (T : Set Block13).PairwiseDisjoint (fun b => pairs (b ∩ Q)) := fun a ha b hb hne =>
          disjoint_left.mpr fun p hpa hpb => by
            have h1 := mf1 hpa; have h2 := mf1 hpb
            have hp1 : p.1 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).1).1, (mi1 (mem_product.mp h2.1).1).1⟩
            have hp2 : p.2 ∈ a ∩ b := mi2 ⟨(mi1 (mem_product.mp h1.1).2).1, (mi1 (mem_product.mp h2.1).2).1⟩
            have hle := (clc (insert_subset hp1 (singleton_subset_iff.mpr hp2))).trans (hlin a (hTL ha) b (hTL hb) hne)
            rw [card_pair h1.2] at hle; omega
        have hsub : T.biUnion (fun b => pairs (b ∩ Q)) ⊆ pairs Q := fun p hp => by
          obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp; have h1 := mf1 hpb
          exact mf2 ⟨mem_product.mpr ⟨(mi1 (mem_product.mp h1.1).1).2,
            (mi1 (mem_product.mp h1.1).2).2⟩, h1.2⟩
        have hle := clc hsub; rw [card_biUnion hpw, hpairs_card Q, hQ5] at hle
        have hsp : ∑ b ∈ T, (b ∩ Q).card * ((b ∩ Q).card - 1) =
            ∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1) + (b4 ∩ Q).card * ((b4 ∩ Q).card - 1) := by
          rw [hT_part, sum_union hdj_34, hT4_eq, sum_singleton]
        have heq := (sum_congr rfl fun b _ => (hpairs_card (b ∩ Q)).symm) ▸ hle
        rw [hsp] at heq; exact heq
      have hsq23 : ∑ v ∈ P, q4 v = 2 ∨ ∑ v ∈ P, q4 v = 3 := by omega
      change 4 * (∑ b ∈ T3, (b ∩ Q).card) + 2 * (T3.filter fun b => 2 ≤ (b ∩ P).card).card ≤
        (∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1)) + 36 at hs
      rw [hb4Q_card] at hpair_T
      rcases hsq23 with h2 | h2 <;> rw [h2] at hpair_T hsum_T3Q ⊢ <;> omega
    let Good := T3.filter fun b => (b4 ∩ b).Nonempty ∧ (b ∩ P).card ≤ 1
    have hGood_ge2 : 2 ≤ Good.card := by
      have hsub : (T3.filter fun b => (b4 ∩ b).Nonempty) \ (T3.filter fun b => 2 ≤ (b ∩ P).card) ⊆ Good := fun b hb => by
        have h1 := mf1 (ms1 hb).1; have h2 := (ms1 hb).2
        exact mf2 ⟨h1.1, h1.2, by by_contra hgt; exact h2 (mf2 ⟨h1.1, by omega⟩)⟩
      have hsd := card_sdiff_add_card_inter (T3.filter fun b => (b4 ∩ b).Nonempty) (T3.filter fun b => 2 ≤ (b ∩ P).card)
      have hi_le : ((T3.filter fun b => (b4 ∩ b).Nonempty) ∩ (T3.filter fun b => 2 ≤ (b ∩ P).card)).card ≤
          (T3.filter fun b => 2 ≤ (b ∩ P).card).card := clc inter_subset_right
      have hle := clc hsub
      have hsq23 : ∑ v ∈ P, q4 v = 2 ∨ ∑ v ∈ P, q4 v = 3 := by omega
      rcases hsq23 with h2 | h3
      · rw [h2] at hQb_card hsum_T3Q hc1_le; rw [hQb_card] at hsum_Qb_ub; omega
      · rw [h3] at hQb_card hsum_T3Q hc1_le; rw [hQb_card] at hsum_Qb_ub; omega
    obtain ⟨t0, ht0G, f, hfinj, hfav⟩ := hpick_of_good hnoC3 Good (filter_subset _ _) hGood_ge2
    have ht0T3 := (mf1 ht0G).1; have ht0p := (mf1 ht0G).2
    exact ⟨t0, (mf1 ht0T3).1, (mf1 ht0T3).2, ht0p.2,
      fun _ h6 => by omega, fun h6 _ => by omega, fun _ hsq1 => by omega, fun _ _ => ht0p.1, f, hfinj, hfav⟩
  have hR3 : (P.card = 6 ∧ ∑ v ∈ P, q4 v = 0) ∨ (P.card = 7 ∧ ∑ v ∈ P, q4 v = 1) := by
    by_cases h7 : P.card = 7
    · right; have := hP7_bd h7; exact ⟨h7, by by_contra hne; exact hR2 ⟨h7, by omega⟩⟩
    · left; have hle6 : P.card ≤ 6 := by omega
      by_contra hnot; exact hR1 ⟨hle6, hnot⟩
  have hsum_T3Q_ge12 : 12 ≤ ∑ b ∈ T3, (b ∩ Q).card := by
    rcases hR3 with ⟨hP6, hsq0⟩ | ⟨hP7, hsq1⟩
    · have := hP6_bd hP6; have hsd_le6 : ∑ v ∈ P, dT v ≤ 6 := by
        calc ∑ v ∈ P, dT v ≤ ∑ _v ∈ P, 1 := sum_le_sum fun v hv => (mf1 hv).2
          _ = P.card := by rw [sum_const, smul_eq_mul, mul_one]
          _ = 6 := hP6
      omega
    · have := hP7_bd hP7; omega
  let Qb := Q \ (b4 ∩ Q)
  have hQb2 : Qb.card = 2 := by
    rw [css inter_subset_right]
    rcases hR3 with ⟨hP6, hsq0⟩ | ⟨hP7, hsq1⟩ <;> omega
  obtain ⟨q1, q2, hq12, hQb_eq⟩ := card_eq_two.mp hQb2
  have hq1_Qb : q1 ∈ Qb := hQb_eq.symm ▸ mem_insert_self q1 {q2}
  have hq2_Qb : q2 ∈ Qb := hQb_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q2)
  have hq1_Q : q1 ∈ Q := (ms1 hq1_Qb).1
  have hq2_Q : q2 ∈ Q := (ms1 hq2_Qb).1
  have hb_b4_le1 : ∀ b ∈ T3, (b ∩ (b4 ∩ Q)).card ≤ 1 := fun b hb => by
    have hbT := (mf1 hb).1; have hb3 := (mf1 hb).2
    have hbL := (mf1 (mf1 (hT_sub hbT)).1).1
    exact (clc (inter_subset_inter_left inter_subset_left)).trans (hlin b hbL b4 hb4_L (fun e => by rw [e, hb4_4] at hb3; omega))
  have hb_Q_sp : ∀ b ∈ T3, (b ∩ Q).card = (b ∩ Qb).card + (b ∩ (b4 ∩ Q)).card := fun b _ => by
    have hdj : Disjoint (b ∩ Qb) (b ∩ (b4 ∩ Q)) := disjoint_left.mpr fun x h1 h2 => (ms1 (mi1 h1).2).2 (mi1 h2).2
    have hun : (b ∩ Qb) ∪ (b ∩ (b4 ∩ Q)) = b ∩ Q := by
      ext x; simp only [Qb, mem_union, mem_inter, mem_sdiff]
      exact ⟨fun h => h.elim (fun ⟨a, c, _⟩ => ⟨a, c⟩) (fun ⟨a, _, c⟩ => ⟨a, c⟩),
        fun ⟨a, c⟩ => if hm : x ∈ b4 ∧ x ∈ Q then Or.inr ⟨a, hm⟩ else Or.inl ⟨a, c, hm⟩⟩
    rw [← cud hdj, hun]
  have hhitP_lb : ∀ t0 ∈ T3, ∀ F ⊆ T3.erase t0, (∀ b ∈ F, (b ∩ t0).Nonempty) →
      ∑ b ∈ F, (b ∩ P).card ≤ (hitP t0).card := fun t0 ht0 F hFsub hFhit => by
    have hpw : (F : Set Block13).PairwiseDisjoint (fun b => b ∩ P) := fun b1 hb1 b2 hb2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        have hd1 := (mf1 (mi1 hv1).2).2
        have hsub : ({b1, b2} : Finset Block13) ⊆ T.filter fun b => v ∈ b :=
          insert_subset (mf2 ⟨(mf1 (mme (hFsub hb1))).1, (mi1 hv1).1⟩)
            (singleton_subset_iff.mpr (mf2 ⟨(mf1 (mme (hFsub hb2))).1, (mi1 hv2).1⟩))
        have hc := clc hsub; rw [card_pair hne] at hc; dsimp only [dT] at hd1; omega
    rw [← card_biUnion hpw]
    refine clc fun v hv => ?_
    obtain ⟨b, hbF, hvbP⟩ := mem_biUnion.mp hv
    have hvb := (mi1 hvbP).1; have hvP := (mi1 hvbP).2
    have hb_er := hFsub hbF; have hbne := (me1 hb_er).1; have hbT3 := mme hb_er
    have hbT := (mf1 hbT3).1; have hb3 := (mf1 hbT3).2
    have hd1_le := (mf1 hvP).2
    have hd1 : dT v = 1 := by
      have hge1 : 1 ≤ dT v := card_pos.mpr ⟨b, mf2 ⟨hbT, hvb⟩⟩
      dsimp only [dT] at hd1_le hge1 ⊢; omega
    have hv_nt0 : v ∉ t0 := fun hvt0 => by
      have hsub : ({b, t0} : Finset Block13) ⊆ T.filter fun x => v ∈ x :=
        insert_subset (mf2 ⟨hbT, hvb⟩) (singleton_subset_iff.mpr (mf2 ⟨(mf1 ht0).1, hvt0⟩))
      have hc := clc hsub; rw [card_pair hbne] at hc; dsimp only [dT] at hd1; omega
    have hv_q0 : q4 v = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hxT4 := (mf1 hx).1; have hxv := (mf1 hx).2
      have hxb : x ≠ b := fun e => by have h4 := (mf1 hxT4).2; rw [e, hb3] at h4; omega
      have hsub : ({x, b} : Finset Block13) ⊆ T.filter fun y => v ∈ y :=
        insert_subset (mf2 ⟨(mf1 hxT4).1, hxv⟩) (singleton_subset_iff.mpr (mf2 ⟨hbT, hvb⟩))
      have hc := clc hsub; rw [card_pair hxb] at hc; dsimp only [dT] at hd1; omega)
    exact mf2 ⟨ms2 ⟨hvP, hv_nt0⟩, hd1, hv_q0, b, me2 ⟨hbne, hbT⟩, hvb, hFhit b hbF⟩
  let Tfull := T3.filter fun t => (t ∩ Q).card = 3
  have hTfull_le1 : Tfull.card ≤ 1 := by
    by_contra hgt
    obtain ⟨t1, ht1, t2, ht2, hne⟩ := one_lt_card.mp (by omega : 1 < Tfull.card)
    have hq_in : ∀ t ∈ Tfull, q1 ∈ t ∧ q2 ∈ t := fun t ht => by
      have htT3 := (mf1 ht).1; have ht3 := (mf1 ht).2
      have hsp := hb_Q_sp t htT3; have hb41 := hb_b4_le1 t htT3
      have hQb_ge2 : (t ∩ Qb).card = 2 := by have := clc (inter_subset_right (s₁ := t) (s₂ := Qb)); omega
      have hQb_sub : Qb ⊆ t := (escl (inter_subset_right (s₁ := t) (s₂ := Qb)) (by rw [hQb2, hQb_ge2])) ▸ inter_subset_left
      exact ⟨hQb_sub hq1_Qb, hQb_sub hq2_Qb⟩
    have h1 := hq_in t1 ht1; have h2 := hq_in t2 ht2
    have hsub : ({q1, q2} : Block13) ⊆ t1 ∩ t2 := insert_subset (mi2 ⟨h1.1, h2.1⟩) (singleton_subset_iff.mpr (mi2 ⟨h1.2, h2.2⟩))
    have hc := clc hsub; rw [card_pair hq12] at hc
    have := hlin t1 (mf1 (mf1 (hT_sub (mf1 (mf1 ht1).1).1)).1).1
      t2 (mf1 (mf1 (hT_sub (mf1 (mf1 ht2).1).1)).1).1 hne; omega
  let Good := T3.filter fun t0 => (t0 ∩ P).card ≤ 1 ∧ 2 ≤ (hitP t0).card
  have hGood_ge2 : 2 ≤ Good.card := by
    by_cases hfull0 : Tfull.card = 0
    ·
      have hall2 : ∀ t ∈ T3, (t ∩ Q).card = 2 ∧ (t ∩ P).card = 1 ∧ (q1 ∈ t ∨ q2 ∈ t) := fun t ht => by
        have hle2 : ∀ x ∈ T3, (x ∩ Q).card ≤ 2 := fun x hx => by
          have h3 : (x ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 hx).2)
          by_contra hgt; exact nme x ((card_eq_zero.mp hfull0) ▸ mf2 ⟨hx, by omega⟩)
        have h2 : (t ∩ Q).card = 2 := by
          by_contra hne
          have hlt : (t ∩ Q).card ≤ 1 := by have := hle2 t ht; omega
          have hrest : ∑ x ∈ T3.erase t, (x ∩ Q).card ≤ 10 := by
            calc ∑ x ∈ T3.erase t, (x ∩ Q).card ≤ ∑ _x ∈ T3.erase t, 2 := sum_le_sum fun x hx => hle2 x (mme hx)
              _ = 10 := by rw [sum_const, cem ht, hT3_6, smul_eq_mul]
          rw [← add_sum_erase T3 (fun x => (x ∩ Q).card) ht] at hsum_T3Q_ge12; omega
        have hP1 : (t ∩ P).card = 1 := by have := hT3_PQ t ht; omega
        have hQb1 : 1 ≤ (t ∩ Qb).card := by have := hb_Q_sp t ht; have := hb_b4_le1 t ht; omega
        obtain ⟨q, hq⟩ := card_pos.mp hQb1
        have hqt := (mi1 hq).1; have hqQb := (mi1 hq).2
        rw [hQb_eq] at hqQb
        rcases mem_insert.mp hqQb with rfl | hq2'; exact ⟨h2, hP1, Or.inl hqt⟩; exact ⟨h2, hP1, Or.inr (mg1 hq2' ▸ hqt)⟩
      have hun_q : T3 = (T3.filter fun t => q1 ∈ t) ∪ (T3.filter fun t => q2 ∈ t) := by
        ext t; simp only [mem_union, mem_filter]
        exact ⟨fun ht => (hall2 t ht).2.2.elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
      have hge3 : 3 ≤ (T3.filter fun t => q1 ∈ t).card ∨ 3 ≤ (T3.filter fun t => q2 ∈ t).card := by
        have := card_union_le (T3.filter fun t => q1 ∈ t) (T3.filter fun t => q2 ∈ t)
        rw [← hun_q, hT3_6] at this; omega
      have hsub_of_q : ∀ q : Fin 13, 3 ≤ (T3.filter fun t => q ∈ t).card → T3.filter (fun t => q ∈ t) ⊆ Good := fun q hq3 t0 ht0 => by
        have ht0T3 := (mf1 ht0).1; have hqt0 := (mf1 ht0).2
        refine mf2 ⟨ht0T3, by have := (hall2 t0 ht0T3).2.1; omega, ?_⟩
        let F := (T3.filter fun t => q ∈ t).erase t0
        have hFsub : F ⊆ T3.erase t0 := erase_subset_erase t0 (filter_subset _ _)
        have hlb := hhitP_lb t0 ht0T3 F hFsub fun b hb => ⟨q, mi2 ⟨(mf1 (mme hb)).2, hqt0⟩⟩
        have hFsum : ∑ b ∈ F, (b ∩ P).card = F.card := by
          calc ∑ b ∈ F, (b ∩ P).card = ∑ _b ∈ F, 1 := sum_congr rfl fun b hb => (hall2 b (mme (hFsub hb))).2.1
            _ = F.card := by rw [sum_const, smul_eq_mul, mul_one]
        rw [hFsum, cem ht0] at hlb; omega
      rcases hge3 with h1 | h2
      · exact (by omega : 2 ≤ (T3.filter fun t => q1 ∈ t).card).trans (clc (hsub_of_q q1 h1))
      · exact (by omega : 2 ≤ (T3.filter fun t => q2 ∈ t).card).trans (clc (hsub_of_q q2 h2))
    ·
      have hfull1 : Tfull.card = 1 := by omega
      obtain ⟨tf, htf_eq⟩ := card_eq_one.mp hfull1
      have htf_mem : tf ∈ Tfull := htf_eq.symm ▸ mem_singleton_self tf
      have htf_T3 : tf ∈ T3 := (mf1 htf_mem).1
      have htf_Q3 : (tf ∩ Q).card = 3 := (mf1 htf_mem).2
      have htf_P0 : (tf ∩ P).card = 0 := by have := hT3_PQ tf htf_T3; omega
      have htf_q12 : q1 ∈ tf ∧ q2 ∈ tf := by
        have hsp := hb_Q_sp tf htf_T3; have hb41 := hb_b4_le1 tf htf_T3
        have hQb_ge2 : (tf ∩ Qb).card = 2 := by have := clc (inter_subset_right (s₁ := tf) (s₂ := Qb)); omega
        have hQb_sub : Qb ⊆ tf := (escl (inter_subset_right (s₁ := tf) (s₂ := Qb)) (by rw [hQb2, hQb_ge2])) ▸ inter_subset_left
        exact ⟨hQb_sub hq1_Qb, hQb_sub hq2_Qb⟩
      let T5 := T3.erase tf
      have hT5_5 : T5.card = 5 := by rw [cem htf_T3, hT3_6]
      have hT5_le2 : ∀ t ∈ T5, (t ∩ Q).card ≤ 2 := fun t ht => by
        have htT3 := mme ht; have hne := (me1 ht).1
        have h3 : (t ∩ Q).card ≤ 3 := (clc inter_subset_left).trans (le_of_eq (mf1 htT3).2)
        by_contra hgt; exact hne (mg1 (htf_eq ▸ mf2 ⟨htT3, by omega⟩))
      have hT5_sum_ge9 : 9 ≤ ∑ t ∈ T5, (t ∩ Q).card := by
        rw [← add_sum_erase T3 (fun t => (t ∩ Q).card) htf_T3, htf_Q3] at hsum_T3Q_ge12; dsimp only [T5]; omega
      let T5_2 := T5.filter fun t => (t ∩ Q).card = 2
      have hT5_2_ge4 : 4 ≤ T5_2.card := by
        have hpt : ∀ t ∈ T5, (t ∩ Q).card ≤ 1 + if (t ∩ Q).card = 2 then 1 else 0 := fun t ht => by
          have := hT5_le2 t ht; split_ifs <;> omega
        have hs := sum_le_sum hpt; rw [sum_add_distrib, sum_const, hT5_5, smul_eq_mul, mul_one, sum_boole, Nat.cast_id] at hs
        change ∑ t ∈ T5, (t ∩ Q).card ≤ 5 + T5_2.card at hs; omega
      have htf_good : tf ∈ Good := by
        refine mf2 ⟨htf_T3, by omega, ?_⟩
        have hlb := hhitP_lb tf htf_T3 T5_2 (filter_subset _ _) fun b hb => by
          have hbT3 := mme (mf1 hb).1; have hb2 := (mf1 hb).2
          have hsp := hb_Q_sp b hbT3; have hb41 := hb_b4_le1 b hbT3
          obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (b ∩ Qb).card)
          have hqb := (mi1 hq).1; have hqQb := (mi1 hq).2; rw [hQb_eq] at hqQb
          rcases mem_insert.mp hqQb with hq1' | hq2'
          · exact ⟨q1, mi2 ⟨hq1' ▸ hqb, htf_q12.1⟩⟩
          · exact ⟨q2, mi2 ⟨mg1 hq2' ▸ hqb, htf_q12.2⟩⟩
        have hsum : ∑ b ∈ T5_2, (b ∩ P).card = T5_2.card := by
          calc ∑ b ∈ T5_2, (b ∩ P).card = ∑ _b ∈ T5_2, 1 := sum_congr rfl fun b hb => by
                have := hT3_PQ b (mme (mf1 hb).1); have := (mf1 hb).2; omega
            _ = T5_2.card := by rw [sum_const, smul_eq_mul, mul_one]
        rw [hsum] at hlb; omega
      have hex_second : ∃ ts ∈ T5_2, ts ∈ Good := by
        have h2_prop : ∀ t ∈ T5_2, (t ∩ P).card = 1 ∧ (q1 ∈ t ∨ q2 ∈ t) ∧ (t ∩ (b4 ∩ Q)).card = 1 := fun t ht => by
          have htT3 := mme (mf1 ht).1; have ht2 := (mf1 ht).2
          have hPQ := hT3_PQ t htT3; have hsp := hb_Q_sp t htT3; have hb41 := hb_b4_le1 t htT3
          have hQb1 : (t ∩ Qb).card ≤ 1 := by
            by_contra hgt
            have h2q : (t ∩ Qb).card = 2 := by have := clc (inter_subset_right (s₁ := t) (s₂ := Qb)); omega
            have hsub : Qb ⊆ t := (escl (inter_subset_right (s₁ := t) (s₂ := Qb)) (by rw [hQb2, h2q])) ▸ inter_subset_left
            have hp : ({q1, q2} : Block13) ⊆ t ∩ tf := insert_subset (mi2 ⟨hsub hq1_Qb, htf_q12.1⟩)
              (singleton_subset_iff.mpr (mi2 ⟨hsub hq2_Qb, htf_q12.2⟩))
            have hc := clc hp; rw [card_pair hq12] at hc
            have := hlin t (mf1 (mf1 (hT_sub (mf1 htT3).1)).1).1
              tf (mf1 (mf1 (hT_sub (mf1 htf_T3).1)).1).1 (me1 (mf1 ht).1).1; omega
          obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (t ∩ Qb).card)
          have hqt := (mi1 hq).1; have hqQb := (mi1 hq).2; rw [hQb_eq] at hqQb
          rcases mem_insert.mp hqQb with rfl | hq2'
          · exact ⟨by omega, Or.inl hqt, by omega⟩
          · exact ⟨by omega, Or.inr (mg1 hq2' ▸ hqt), by omega⟩
        by_cases hq3 : 3 ≤ (T5_2.filter fun t => q1 ∈ t).card ∨ 3 ≤ (T5_2.filter fun t => q2 ∈ t).card
        · have hofq : ∀ q : Fin 13, 3 ≤ (T5_2.filter fun t => q ∈ t).card → ∃ ts ∈ T5_2, ts ∈ Good := fun q h3 => by
            obtain ⟨ts, hts⟩ := card_pos.mp (by omega : 0 < (T5_2.filter fun t => q ∈ t).card)
            have hts2 := (mf1 hts).1; have hqts := (mf1 hts).2
            have htsT3 := mme (mf1 hts2).1
            refine ⟨ts, hts2, mf2 ⟨htsT3, by have := (h2_prop ts hts2).1; omega, ?_⟩⟩
            let F := (T5_2.filter fun t => q ∈ t).erase ts
            have hFsub : F ⊆ T3.erase ts := fun b hb => me2 ⟨(me1 hb).1, mme (mf1 (mf1 (mme hb)).1).1⟩
            have hlb := hhitP_lb ts htsT3 F hFsub fun b hb => ⟨q, mi2 ⟨(mf1 (mme hb)).2, hqts⟩⟩
            have hsum : ∑ b ∈ F, (b ∩ P).card = F.card := by
              calc ∑ b ∈ F, (b ∩ P).card = ∑ _b ∈ F, 1 := sum_congr rfl fun b hb => (h2_prop b (mf1 (mme hb)).1).1
                _ = F.card := by rw [sum_const, smul_eq_mul, mul_one]
            rw [hsum, cem hts] at hlb; omega
          rcases hq3 with h1 | h2; exact hofq q1 h1; exact hofq q2 h2
        ·
          push Not at hq3
          have hT5_2_un : T5_2 = (T5_2.filter fun t => q1 ∈ t) ∪ (T5_2.filter fun t => q2 ∈ t) := by
            ext t; simp only [mem_union, mem_filter]
            exact ⟨fun ht => (h2_prop t ht).2.1.elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
          have hT5_2_4 : T5_2.card = 4 := by
            have := card_union_le (T5_2.filter fun t => q1 ∈ t) (T5_2.filter fun t => q2 ∈ t)
            rw [← hT5_2_un] at this; omega
          have hq1_2 : (T5_2.filter fun t => q1 ∈ t).card = 2 := by
            have := card_union_le (T5_2.filter fun t => q1 ∈ t) (T5_2.filter fun t => q2 ∈ t)
            rw [← hT5_2_un, hT5_2_4] at this; omega
          have hq2_2 : (T5_2.filter fun t => q2 ∈ t).card = 2 := by
            have := card_union_le (T5_2.filter fun t => q1 ∈ t) (T5_2.filter fun t => q2 ∈ t)
            rw [← hT5_2_un, hT5_2_4] at this; omega
          have hdiff1 : (T5 \ T5_2).card = 1 := by
            have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t => (t ∩ Q).card = 2) T5)
            change (T5 \ T5_2).card + T5_2.card = T5.card at hsd; omega
          obtain ⟨t2, ht2_eq⟩ := card_eq_one.mp hdiff1
          have ht2_mem : t2 ∈ T5 \ T5_2 := ht2_eq.symm ▸ mem_singleton_self t2
          have ht2_T5 : t2 ∈ T5 := (ms1 ht2_mem).1
          have ht2_T3 : t2 ∈ T3 := mme ht2_T5
          have ht2_Q1 : (t2 ∩ Q).card = 1 := by
            have hle1 : (t2 ∩ Q).card ≤ 1 := by
              have hle2 := hT5_le2 t2 ht2_T5
              by_contra hgt; exact (ms1 ht2_mem).2 (mf2 ⟨ht2_T5, by omega⟩)
            have hsum4 : ∑ t ∈ T5_2, (t ∩ Q).card = 8 := by
              calc ∑ t ∈ T5_2, (t ∩ Q).card = ∑ _t ∈ T5_2, 2 := sum_congr rfl fun t ht => (mf1 ht).2
                _ = 8 := by rw [sum_const, hT5_2_4, smul_eq_mul]
            have hT5_sp : T5 = insert t2 T5_2 := by
              have hun := union_sdiff_of_subset (filter_subset (fun t => (t ∩ Q).card = 2) T5)
              change T5_2 ∪ (T5 \ T5_2) = T5 at hun; rw [ht2_eq, union_singleton] at hun; exact hun.symm
            rw [hT5_sp, sum_insert (ms1 ht2_mem).2, hsum4] at hT5_sum_ge9; omega
          have ht2_P2 : (t2 ∩ P).card = 2 := by have := hT3_PQ t2 ht2_T3; omega
          by_cases hhit_t2 : ∃ ts ∈ T5_2, (t2 ∩ ts).Nonempty
          · obtain ⟨ts, hts2, hne⟩ := hhit_t2
            have htsT3 := mme (mf1 hts2).1
            have ht2_nets : t2 ≠ ts := fun e => (ms1 ht2_mem).2 (e ▸ hts2)
            refine ⟨ts, hts2, mf2 ⟨htsT3, by have := (h2_prop ts hts2).1; omega, ?_⟩⟩
            have hlb := hhitP_lb ts htsT3 {t2} (singleton_subset_iff.mpr (me2 ⟨ht2_nets, ht2_T3⟩))
              (fun b hb => (mg1 hb) ▸ hne)
            rw [sum_singleton, ht2_P2] at hlb; exact hlb
          ·
            push Not at hhit_t2
            obtain ⟨x, hx_eq⟩ := card_eq_one.mp ht2_Q1
            have hx_t2 : x ∈ t2 := (mi1 (hx_eq.symm ▸ mem_singleton_self x)).1
            have hx_Q : x ∈ Q := (mi1 (hx_eq.symm ▸ mem_singleton_self x)).2
            have hx_not_T52 : ∀ t ∈ T5_2, x ∉ t := fun t ht hxt =>
              nme x ((hhit_t2 t ht) ▸ mi2 ⟨hx_t2, hxt⟩)
            have hx_not_Qb : x ∉ Qb := fun hxQb => by
              rw [hQb_eq] at hxQb
              rcases mem_insert.mp hxQb with h1 | h2
              · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (T5_2.filter fun t => q1 ∈ t).card)
                exact hx_not_T52 t (mf1 ht).1 (h1 ▸ (mf1 ht).2)
              · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (T5_2.filter fun t => q2 ∈ t).card)
                exact hx_not_T52 t (mf1 ht).1 (mg1 h2 ▸ (mf1 ht).2)
            have hx_b4Q : x ∈ b4 ∩ Q := by
              by_contra hnot; exact hx_not_Qb (ms2 ⟨hx_Q, hnot⟩)
            let B3 := (b4 ∩ Q).erase x
            have hB3_le3 : B3.card ≤ 3 := by
              rw [cem hx_b4Q]
              have := (clc (inter_subset_left (s₁ := b4) (s₂ := Q))).trans (le_of_eq hb4_4); omega
            have hmap : ∀ t ∈ T5_2, ∃ y ∈ B3, y ∈ t := fun t ht => by
              obtain ⟨y, hy⟩ := card_pos.mp (by rw [(h2_prop t ht).2.2]; omega : 0 < (t ∩ (b4 ∩ Q)).card)
              have hyt := (mi1 hy).1; have hyb := (mi1 hy).2
              exact ⟨y, me2 ⟨fun e => hx_not_T52 t ht (e ▸ hyt), hyb⟩, hyt⟩
            have hex_sh : ∃ ta ∈ T5_2, ∃ tb ∈ T5_2, ta ≠ tb ∧ ∃ y ∈ B3, y ∈ ta ∧ y ∈ tb := by
              by_contra hno; push Not at hno
              let g : Block13 → Fin 13 := fun t => if h : t ∈ T5_2 then (hmap t h).choose else H.v0
              have hg_sub : T5_2.image g ⊆ B3 := fun y hy => by
                obtain ⟨t, ht, rfl⟩ := mj1 hy; dsimp only [g]; rw [dif_pos ht]; exact (hmap t ht).choose_spec.1
              have hg_inj : Set.InjOn g T5_2 := fun t1 ht1 t2 ht2 heq => by
                have ht1' : t1 ∈ T5_2 := mem_coe.mp ht1; have ht2' : t2 ∈ T5_2 := mem_coe.mp ht2
                by_contra hne
                dsimp only [g] at heq; rw [dif_pos ht1', dif_pos ht2'] at heq
                exact hno t1 ht1' t2 ht2' hne _ (hmap t1 ht1').choose_spec.1 (hmap t1 ht1').choose_spec.2
                  (heq ▸ (hmap t2 ht2').choose_spec.2)
              have hc := clc hg_sub; rw [card_image_of_injOn hg_inj, hT5_2_4] at hc; omega
            obtain ⟨ta, hta2, tb, htb2, htab, y, hyB3, hyta, hytb⟩ := hex_sh
            have htaT3 := mme (mf1 hta2).1
            have htbT3 := mme (mf1 htb2).1
            have hfind_tc : ∀ q : Fin 13, q ∈ ta → (T5_2.filter fun t => q ∈ t).card = 2 → q ∉ B3 →
                ∃ tc ∈ T5_2, tc ≠ ta ∧ tc ≠ tb ∧ q ∈ tc := fun q hqta hq2c hqnB => by
              obtain ⟨tc, htc⟩ := card_pos.mp (by rw [cem (mf2 ⟨hta2, hqta⟩), hq2c]; omega :
                0 < ((T5_2.filter fun t => q ∈ t).erase ta).card)
              have htc_nea := (me1 htc).1
              have htc2 := (mf1 (mme htc)).1
              have hqtc := (mf1 (mme htc)).2
              have htc_neb : tc ≠ tb := fun e => by
                subst e
                have hqy : q ≠ y := fun e2 => hqnB (e2 ▸ hyB3)
                have hsub : ({q, y} : Block13) ⊆ ta ∩ tc := insert_subset (mi2 ⟨hqta, hqtc⟩)
                  (singleton_subset_iff.mpr (mi2 ⟨hyta, hytb⟩))
                have hc := clc hsub; rw [card_pair hqy] at hc
                have := hlin ta (mf1 (mf1 (hT_sub (mf1 htaT3).1)).1).1
                  tc (mf1 (mf1 (hT_sub (mf1 htbT3).1)).1).1 htab; omega
              exact ⟨tc, htc2, htc_nea, htc_neb, hqtc⟩
            have htc_ex : ∃ tc ∈ T5_2, tc ≠ ta ∧ tc ≠ tb ∧ (tc ∩ ta).Nonempty := by
              rcases (h2_prop ta hta2).2.1 with hq1ta | hq2ta
              · obtain ⟨tc, htc2, hna, hnb, hq1tc⟩ := hfind_tc q1 hq1ta hq1_2 (fun hm => (ms1 hq1_Qb).2 (mme hm))
                exact ⟨tc, htc2, hna, hnb, q1, mi2 ⟨hq1tc, hq1ta⟩⟩
              · obtain ⟨tc, htc2, hna, hnb, hq2tc⟩ := hfind_tc q2 hq2ta hq2_2 (fun hm => (ms1 hq2_Qb).2 (mme hm))
                exact ⟨tc, htc2, hna, hnb, q2, mi2 ⟨hq2tc, hq2ta⟩⟩
            obtain ⟨tc, htc2, htc_nea, htc_neb, htc_hit⟩ := htc_ex
            have htcT3 := mme (mf1 htc2).1
            refine ⟨ta, hta2, mf2 ⟨htaT3, by have := (h2_prop ta hta2).1; omega, ?_⟩⟩
            let F : Finset Block13 := {tb, tc}
            have hFsub : F ⊆ T3.erase ta := insert_subset (me2 ⟨htab.symm, htbT3⟩)
              (singleton_subset_iff.mpr (me2 ⟨htc_nea, htcT3⟩))
            have hlb := hhitP_lb ta htaT3 F hFsub fun b hb => by
              rcases mem_insert.mp hb with rfl | h2
              · exact ⟨y, mi2 ⟨hytb, hyta⟩⟩
              · exact (mg1 h2) ▸ htc_hit
            rw [sum_pair htc_neb.symm, (h2_prop tb htb2).1, (h2_prop tc htc2).1] at hlb; exact hlb
      obtain ⟨ts, hts2, htsG⟩ := hex_second
      have hts_ne : ts ≠ tf := (me1 (mf1 hts2).1).1
      have hsub2 : ({tf, ts} : Finset Block13) ⊆ Good := insert_subset htf_good (singleton_subset_iff.mpr htsG)
      have hc := clc hsub2; rw [card_pair hts_ne.symm] at hc; exact hc
  obtain ⟨t0, ht0G, f, hfinj, hfav⟩ := hpick_of_good hnoC3 Good (filter_subset _ _) hGood_ge2
  have ht0T3 := (mf1 ht0G).1; have ht0p := (mf1 ht0G).2
  exact ⟨t0, (mf1 ht0T3).1, (mf1 ht0T3).2, ht0p.1,
    fun hnot h6 => by rcases hR3 with ⟨hP6, hsq0⟩ | ⟨hP7, _⟩; exact absurd ⟨hP6, hsq0⟩ hnot; omega,
    fun _ _ => ht0p.2, fun _ _ => ht0p.2,
    fun h7 hsq2 => by rcases hR3 with ⟨hP6, _⟩ | ⟨_, hsq1⟩ <;> omega,
    f, hfinj, hfav⟩
set_option maxHeartbeats 1600000 in
lemma opta_choose_Out_s_n4_1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7) (hn4_1 : (T.filter fun b => b.card = 4).card = 1)
    (b4 : Block13) (hb4_T : b4 ∈ T) (hb4_4 : b4.card = 4)
    (t0 : Block13) (ht0T : t0 ∈ T) (ht0_3 : t0.card = 3)
    (ht0P_le1 : (t0 ∩ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)).card ≤ 1)
    (s0 : Fin 13)
    (hs0P : s0 ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hs0q0 : ((T.filter fun b => b.card = 4).filter fun b => s0 ∈ b).card = 0)
    (hs0_d0 : ∀ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
      (T.filter fun b => v ∈ b).card = 0 → (T.filter fun b => s0 ∈ b).card = 0)
    (hs0_nt0 : ¬ (((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card = 6 ∧
        ∑ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
          ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0) →
      ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card ≤ 6 → s0 ∉ t0)
    (hhit_P6 : ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card = 6 →
      ∑ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
        ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 →
      2 ≤ ((((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) \ t0).filter fun v =>
        (T.filter fun b => v ∈ b).card = 1 ∧ ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 ∧
        ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty).card)
    (hhit_P7_1 : ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card = 7 →
      ∑ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
        ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1 →
      2 ≤ ((((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) \ t0).filter fun v =>
        (T.filter fun b => v ∈ b).card = 1 ∧ ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 ∧
        ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty).card)
    (hb4_hit_P7_2 : ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card = 7 →
      2 ≤ ∑ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
        ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card →
      (b4 ∩ t0).Nonempty) :
    let V' := univ.erase H.v0
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := V'.filter fun v => dT v ≤ 1
    ∃ (s : Fin 13) (Out : Finset (Fin 13)),
      s ∈ P ∧ q4 s = 0 ∧ s ∉ t0 ∧
      ((∃ v ∈ P, dT v = 0) → ¬ (P.card = 6 ∧ ∑ v ∈ P, dT v = 5 ∧ ∑ v ∈ P, q4 v = 0) → dT s = 0) ∧
      Out ⊆ P.erase s ∧ Out.card ≤ 2 ∧ (P.card ≤ 5 → Out.card ≤ 1) ∧
      t0 ∩ P ⊆ Out ∧ (∀ v ∈ Out, dT v = 1) ∧
      (Out.filter fun v => q4 v = 0).card ≤ 1 ∧
      (∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0)) ≤ 15 ∧
      (∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0)) +
        (Out.filter fun v => q4 v = 0).card ≤ 16 ∧
      3 * (∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0)) +
        (Out.filter fun v => q4 v = 0).card ≤ 46 ∧
      let sc_t0 := fun v : Fin 13 =>
        if dT v = 0 then (if v = s then 4 else 3)
        else if q4 v = 1 then (if (b4 ∩ t0).Nonempty then 5 else 4)
        else if ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty then (if v = s then 5 else 4)
        else if v = s then 4 else 3
      ∀ b : ℕ, ((P \ Out).filter fun v => sc_t0 v ≤ b).card ≤ b := by
  intro V' dT q4 P
  obtain ⟨_, hP_le7, hP5_bd, hP6_bd, hP7_bd, hFano⟩ := opta_pair_count_bounds_n4_1 H hlin hb4 T hT_sub hT7 hn4_1
  change P.card ≤ 7 at hP_le7
  change P.card = 5 → 1 ≤ ∑ v ∈ P, dT v ∧ 3 ≤ ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v ∧ 4 ≤ 2 * ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v at hP5_bd
  change P.card = 6 → 4 ≤ ∑ v ∈ P, dT v ∧ 9 ≤ 2 * ∑ v ∈ P, dT v + ∑ v ∈ P, q4 v ∧ 10 ≤ 2 * ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v at hP6_bd
  change P.card = 7 → ∑ v ∈ P, dT v = 7 ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ ∑ v ∈ P, q4 v ≤ 3 at hP7_bd
  change P.card = 5 → ∑ v ∈ P, dT v = 1 → ∑ v ∈ P, q4 v = 1 → ∀ b4 ∈ T, b4.card = 4 → ∀ t ∈ T, t.card = 3 → (b4 ∩ t).Nonempty at hFano
  change (t0 ∩ P).card ≤ 1 at ht0P_le1
  change s0 ∈ P at hs0P
  change q4 s0 = 0 at hs0q0
  change ∀ v ∈ P, dT v = 0 → dT s0 = 0 at hs0_d0
  change ¬ (P.card = 6 ∧ ∑ v ∈ P, q4 v = 0) → P.card ≤ 6 → s0 ∉ t0 at hs0_nt0
  change P.card = 6 → ∑ v ∈ P, q4 v = 0 → 2 ≤ ((P \ t0).filter fun v => dT v = 1 ∧ q4 v = 0 ∧ ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty).card at hhit_P6
  change P.card = 7 → ∑ v ∈ P, q4 v = 1 → 2 ≤ ((P \ t0).filter fun v => dT v = 1 ∧ q4 v = 0 ∧ ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty).card at hhit_P7_1
  change P.card = 7 → 2 ≤ ∑ v ∈ P, q4 v → (b4 ∩ t0).Nonempty at hb4_hit_P7_2
  have hT4_eq : T.filter (fun b => b.card = 4) = {b4} := eq_singleton_iff_unique_mem.mpr
    ⟨mf2 ⟨hb4_T, hb4_4⟩, fun b hb => by
      obtain ⟨x, hx⟩ := card_eq_one.mp hn4_1
      exact (mg1 (hx ▸ hb)).trans (mg1 (hx ▸ mf2 ⟨hb4_T, hb4_4⟩)).symm⟩
  have hq4_le_dT : ∀ v, q4 v ≤ dT v := fun v => clc (filter_subset_filter _ (filter_subset _ _))
  have hq4_le1 : ∀ v, q4 v ≤ 1 := fun v => (clc (filter_subset _ _)).trans (le_of_eq hn4_1)
  have ht0_q0 : ∀ v ∈ t0 ∩ P, dT v = 1 ∧ q4 v = 0 := fun v hv => by
    have hvt0 := (mi1 hv).1; have hvP := (mi1 hv).2
    have hd1_le := (mf1 hvP).2
    have hge1 : 1 ≤ dT v := card_pos.mpr ⟨t0, mf2 ⟨ht0T, hvt0⟩⟩
    have hd1 : dT v = 1 := by dsimp only [dT] at hd1_le hge1 ⊢; omega
    have hq0 : q4 v = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb => by
      have hbT4 := (mf1 hb).1; have hvb := (mf1 hb).2
      have hne : b ≠ t0 := fun e => by have h4 := (mf1 hbT4).2; rw [e, ht0_3] at h4; omega
      have hsub : ({b, t0} : Finset Block13) ⊆ T.filter fun x => v ∈ x :=
        insert_subset (mf2 ⟨(mf1 hbT4).1, hvb⟩) (singleton_subset_iff.mpr (mf2 ⟨ht0T, hvt0⟩))
      have hc := clc hsub; rw [card_pair hne] at hc; dsimp only [dT] at hd1; omega)
    exact ⟨hd1, hq0⟩
  have hsum_need6 : ∀ (s : Fin 13) (Out : Finset (Fin 13)),
      s ∈ P → q4 s = 0 → Out ⊆ P.erase s → (∀ v ∈ Out, dT v = 1) →
      (∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0)) +
        2 * (∑ v ∈ P, dT v) + 2 * (∑ v ∈ P, q4 v) + 1 = 4 * P.card + Out.card := by
    intro s Out hsP hsq0 hOut_sub hOut_d1
    have hsubV : P ⊆ V' := filter_subset _ _
    have hsum_P : ∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0) =
        ∑ v ∈ P, (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) := by
      rw [← sum_subset hsubV (fun v _ hnot => if_neg hnot)]
      exact sum_congr rfl fun v hv => if_pos hv
    rw [hsum_P]
    have hpt : ∀ v ∈ P, (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) +
        2 * dT v + 2 * q4 v + (if v = s then 1 else 0) = 4 + if v ∈ Out then 1 else 0 := fun v hv => by
      have hd1 := (mf1 hv).2; have hqd := hq4_le_dT v; have hq1 := hq4_le1 v
      by_cases ho : v ∈ Out
      · have hnes : v ≠ s := (me1 (hOut_sub ho)).1
        have hd1e := hOut_d1 v ho
        rw [if_pos ho, if_neg hnes, if_pos ho]; dsimp only [dT, q4] at hd1e hq1 hqd ⊢; omega
      · rw [if_neg ho, if_neg ho]
        by_cases hvs : v = s
        · subst hvs; rw [if_pos rfl]; dsimp only [dT, q4] at hd1 hsq0 ⊢; omega
        · rw [if_neg hvs]; dsimp only [dT, q4] at hd1 hq1 hqd ⊢; omega
    have hs := sum_congr rfl hpt
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
    have h1 : ∑ v ∈ P, (if v = s then 1 else 0) = 1 := by
      rw [sum_boole, Nat.cast_id]
      have : P.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨hsP, rfl⟩, fun _ h => (mf1 h).2⟩
      rw [this, card_singleton]
    have h2 : ∑ v ∈ P, (if v ∈ Out then 1 else 0) = Out.card := by
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (hOut_sub.trans (erase_subset _ _))]
    rw [h1, h2] at hs; omega
  have hst_le4 : ∀ (s : Fin 13) (Out : Finset (Fin 13)),
      s ∈ P → q4 s = 0 → Out ⊆ P.erase s → (P \ Out).card ≤ 4 →
      let sc_t0 := fun v : Fin 13 =>
        if dT v = 0 then (if v = s then 4 else 3)
        else if q4 v = 1 then (if (b4 ∩ t0).Nonempty then 5 else 4)
        else if ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty then (if v = s then 5 else 4)
        else if v = s then 4 else 3
      ∀ b : ℕ, ((P \ Out).filter fun v => sc_t0 v ≤ b).card ≤ b := by
    intro s Out hsP hsq0 hOut_sub hle4 sc_t0 b
    have hsc3 : ∀ v ∈ P \ Out, 3 + (if v = s then 1 else 0) ≤ sc_t0 v := fun v _ => by
      dsimp only [sc_t0]; by_cases hvs : v = s
      · subst hvs; rw [if_pos rfl]; dsimp only [q4] at hsq0 ⊢; split_ifs <;> omega
      · rw [if_neg hvs]; split_ifs <;> omega
    have hsIn : s ∈ P \ Out := ms2 ⟨hsP, fun ho => (me1 (hOut_sub ho)).1 rfl⟩
    by_cases hb3 : b < 3
    · have : (P \ Out).filter (fun v => sc_t0 v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc3 v hv; omega
      rw [this, card_empty]; exact Nat.zero_le _
    · by_cases hb3e : b = 3
      · have hsub : (P \ Out).filter (fun v => sc_t0 v ≤ b) ⊆ (P \ Out).erase s := fun v hv =>
          me2 ⟨fun e => by subst e; have := hsc3 v (mf1 hv).1; rw [if_pos rfl] at this; have := (mf1 hv).2; omega,
            (mf1 hv).1⟩
        exact (clc hsub).trans (by rw [cem hsIn]; omega)
      · exact (clc (filter_subset _ _)).trans (by omega)
  have hst_5 : ∀ (s : Fin 13) (Out : Finset (Fin 13)),
      (P \ Out).card ≤ 5 →
      let sc_t0 := fun v : Fin 13 =>
        if dT v = 0 then (if v = s then 4 else 3)
        else if q4 v = 1 then (if (b4 ∩ t0).Nonempty then 5 else 4)
        else if ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty then (if v = s then 5 else 4)
        else if v = s then 4 else 3
      (∃ v5 ∈ P \ Out, ∃ v4 ∈ P \ Out, v5 ≠ v4 ∧ 5 ≤ sc_t0 v5 ∧ 4 ≤ sc_t0 v4) →
      ∀ b : ℕ, ((P \ Out).filter fun v => sc_t0 v ≤ b).card ≤ b := by
    intro s Out hle5 sc_t0 h54_ex b
    obtain ⟨v5, hv5, v4, hv4, h54, hsc5, hsc4⟩ := h54_ex
    have hsc3 : ∀ v ∈ P \ Out, 3 ≤ sc_t0 v := fun v _ => by dsimp only [sc_t0]; split_ifs <;> omega
    by_cases hb3 : b < 3
    · have : (P \ Out).filter (fun v => sc_t0 v ≤ b) = ∅ := filter_eq_empty_iff.mpr fun v hv => by have := hsc3 v hv; omega
      rw [this, card_empty]; exact Nat.zero_le _
    · by_cases hb3e : b = 3
      · have hsub : (P \ Out).filter (fun v => sc_t0 v ≤ b) ⊆ ((P \ Out).erase v5).erase v4 := fun v hv =>
          me2 ⟨fun e => by subst e; have := (mf1 hv).2; omega,
            me2 ⟨fun e => by subst e; have := (mf1 hv).2; omega, (mf1 hv).1⟩⟩
        exact (clc hsub).trans (by rw [cem (me2 ⟨h54.symm, hv4⟩), cem hv5]; omega)
      · by_cases hb4e : b = 4
        · have hsub : (P \ Out).filter (fun v => sc_t0 v ≤ b) ⊆ (P \ Out).erase v5 := fun v hv =>
            me2 ⟨fun e => by subst e; have := (mf1 hv).2; omega, (mf1 hv).1⟩
          exact (clc hsub).trans (by rw [cem hv5]; omega)
        · exact (clc (filter_subset _ _)).trans (by omega)
  have hsd_eq_card : ∑ v ∈ P, dT v = (P.filter fun v => dT v = 1).card := by
    rw [card_filter]; exact sum_congr rfl fun v hv => by have := (mf1 hv).2; split_ifs <;> omega
  have hsq_eq_card : ∑ v ∈ P, q4 v = (P.filter fun v => q4 v = 1).card := by
    rw [card_filter]; exact sum_congr rfl fun v hv => by have := hq4_le1 v; split_ifs <;> omega
  by_cases hP4 : P.card ≤ 4
  ·
    have hs0_nt : s0 ∉ t0 := hs0_nt0 (by omega) (by omega)
    let Out := t0 ∩ P
    have hOut_le1 : Out.card ≤ 1 := ht0P_le1
    have hOut_sub : Out ⊆ P.erase s0 := fun v hv => me2 ⟨fun e => hs0_nt (e ▸ (mi1 hv).1), (mi1 hv).2⟩
    have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => (ht0_q0 v hv).1
    have hsum := hsum_need6 s0 Out hs0P hs0q0 hOut_sub hOut_d1
    have hoq0_le : (Out.filter fun v => q4 v = 0).card ≤ Out.card := clc (filter_subset _ _)
    have hOut_le_sd : Out.card ≤ ∑ v ∈ P, dT v := by
      rw [hsd_eq_card]; exact clc fun v hv => mf2 ⟨(mi1 hv).2, hOut_d1 v hv⟩
    have hIn_le4 : (P \ Out).card ≤ 4 := (clc sdiff_subset).trans hP4
    refine ⟨s0, Out, hs0P, hs0q0, hs0_nt, fun ⟨v, hv, hd0⟩ _ => hs0_d0 v hv hd0,
      hOut_sub, by omega, fun _ => ht0P_le1, Subset.refl _, hOut_d1, by omega,
      by omega, by omega, by omega, hst_le4 s0 Out hs0P hs0q0 hOut_sub hIn_le4⟩
  · by_cases hP5 : P.card = 5
    ·
      have hs0_nt : s0 ∉ t0 := hs0_nt0 (by omega) (by omega)
      obtain ⟨hsd1, hsd2sq3, h2sd2sq4⟩ := hP5_bd hP5
      by_cases hF : ∑ v ∈ P, dT v = 1 ∧ ∑ v ∈ P, q4 v = 1
      ·
        have hb4_t0 : (b4 ∩ t0).Nonempty := hFano hP5 hF.1 hF.2 b4 hb4_T hb4_4 t0 ht0T ht0_3
        have ht0P_emp : t0 ∩ P = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have ⟨hd1, hq0⟩ := ht0_q0 v hv
          obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [← hsq_eq_card]; omega : 0 < (P.filter fun v => q4 v = 1).card)
          have hvqP := (mf1 hvq).1; have hvq1 := (mf1 hvq).2
          have hvq_d1 : dT vq = 1 := by have := (mf1 hvqP).2; have := hq4_le_dT vq; omega
          have hnev : v ≠ vq := fun e => by rw [e] at hq0; omega
          have hsub2 : ({v, vq} : Finset (Fin 13)) ⊆ P.filter fun x => dT x = 1 :=
            insert_subset (mf2 ⟨(mi1 hv).2, hd1⟩) (singleton_subset_iff.mpr (mf2 ⟨hvqP, hvq_d1⟩))
          have hc := clc hsub2; rw [card_pair hnev, ← hsd_eq_card] at hc; omega
        have hsum := hsum_need6 s0 ∅ hs0P hs0q0 (empty_subset _) (fun _ h => absurd h (nme _))
        rw [card_empty] at hsum
        obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [← hsq_eq_card]; omega : 0 < (P.filter fun v => q4 v = 1).card)
        have hvqP := (mf1 hvq).1; have hvq1 := (mf1 hvq).2
        have hvq_d1 : dT vq = 1 := by have := (mf1 hvqP).2; have := hq4_le_dT vq; omega
        have hvq_nes : vq ≠ s0 := fun e => by rw [e] at hvq1; omega
        have he0 : ((∅ : Finset (Fin 13)).filter fun v => q4 v = 0).card = 0 := rfl
        refine ⟨s0, ∅, hs0P, hs0q0, hs0_nt, fun ⟨v, hv, hd0⟩ _ => hs0_d0 v hv hd0,
          empty_subset _, by simp, fun _ => by simp, by rw [ht0P_emp],
          fun _ h => absurd h (nme _), by simp,
          by omega, by omega, by omega,
          hst_5 s0 ∅ (by rw [sdiff_empty, hP5]) ⟨vq, by rw [sdiff_empty]; exact hvqP, s0, by rw [sdiff_empty]; exact hs0P,
            hvq_nes, by dsimp only; rw [if_neg (by omega), if_pos hvq1, if_pos hb4_t0],
            by dsimp only; split_ifs <;> omega⟩⟩
      ·
        have hex_Out : ∃ Out : Finset (Fin 13), Out ⊆ P.erase s0 ∧ Out.card = 1 ∧ t0 ∩ P ⊆ Out ∧
            (∀ v ∈ Out, dT v = 1) ∧
            (Out.filter fun v => q4 v = 0).card ≤ 1 ∧
            (∑ v ∈ P, dT v) + (∑ v ∈ P, q4 v) ≥ 3 := by
          have hge3 : 3 ≤ (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v := by
            have hqd : ∑ v ∈ P, q4 v ≤ ∑ v ∈ P, dT v := sum_le_sum fun v _ => hq4_le_dT v
            by_cases hq0 : ∑ v ∈ P, q4 v = 0
            · omega
            · by_cases hq1 : ∑ v ∈ P, q4 v = 1
              · have : ∑ v ∈ P, dT v ≠ 1 := fun h => hF ⟨h, hq1⟩; omega
              · omega
          by_cases ht0ne : (t0 ∩ P).Nonempty
          · have h1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr ht0ne; omega
            refine ⟨t0 ∩ P, fun v hv => me2 ⟨fun e => hs0_nt (e ▸ (mi1 hv).1), (mi1 hv).2⟩,
              h1, Subset.refl _, fun v hv => (ht0_q0 v hv).1, (clc (filter_subset _ _)).trans (le_of_eq h1), hge3⟩
          · rw [not_nonempty_iff_eq_empty] at ht0ne
            by_cases hsq_pos : 1 ≤ ∑ v ∈ P, q4 v
            · obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [← hsq_eq_card]; omega : 0 < (P.filter fun v => q4 v = 1).card)
              have hvqP := (mf1 hvq).1; have hvq1 := (mf1 hvq).2
              have hvq_nes : vq ≠ s0 := fun e => by rw [e] at hvq1; omega
              have hvq_d1 : dT vq = 1 := by have := (mf1 hvqP).2; have := hq4_le_dT vq; omega
              refine ⟨{vq}, singleton_subset_iff.mpr (me2 ⟨hvq_nes, hvqP⟩), card_singleton vq,
                by rw [ht0ne]; exact empty_subset _, fun v hv => (mg1 hv) ▸ hvq_d1,
                (clc (filter_subset _ _)).trans (by rw [card_singleton]), hge3⟩
            · have hsd3 : 3 ≤ (P.filter fun v => dT v = 1).card := by rw [← hsd_eq_card]; omega
              obtain ⟨vx, hvx⟩ := card_pos.mp (by
                have := card_erase_le (a := s0) (s := P.filter fun v => dT v = 1)
                have hge2 : 2 ≤ ((P.filter fun v => dT v = 1).erase s0).card := by
                  by_cases hm : s0 ∈ P.filter fun v => dT v = 1
                  · rw [cem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                omega : 0 < ((P.filter fun v => dT v = 1).erase s0).card)
              have hvx_nes := (me1 hvx).1
              have hvxP := (mf1 (mme hvx)).1
              have hvx_d1 := (mf1 (mme hvx)).2
              refine ⟨{vx}, singleton_subset_iff.mpr (me2 ⟨hvx_nes, hvxP⟩), card_singleton vx,
                by rw [ht0ne]; exact empty_subset _, fun v hv => (mg1 hv) ▸ hvx_d1,
                (clc (filter_subset _ _)).trans (by rw [card_singleton]), hge3⟩
        obtain ⟨Out, hOut_sub, hOut1, ht0_sub, hOut_d1, hoq0, hge3⟩ := hex_Out
        have hsum := hsum_need6 s0 Out hs0P hs0q0 hOut_sub hOut_d1
        have hIn4 : (P \ Out).card ≤ 4 := by
          rw [css (hOut_sub.trans (erase_subset _ _)), hP5, hOut1]
        refine ⟨s0, Out, hs0P, hs0q0, hs0_nt, fun ⟨v, hv, hd0⟩ _ => hs0_d0 v hv hd0,
          hOut_sub, by omega, fun _ => by omega, ht0_sub, hOut_d1, hoq0,
          by omega, by omega, by omega, hst_le4 s0 Out hs0P hs0q0 hOut_sub hIn4⟩
    · by_cases hP6 : P.card = 6
      ·
        obtain ⟨hsd4, h2sd_sq9, h2sd_2sq10⟩ := hP6_bd hP6
        by_cases hsq0 : ∑ v ∈ P, q4 v = 0
        ·
          have hhit2 := hhit_P6 hP6 hsq0
          obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (((P \ t0).filter fun v =>
            dT v = 1 ∧ q4 v = 0 ∧ ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty)).card)
          have hv1_m := mf1 hv1; have hv2_m := mf1 hv2
          have hv1P := (ms1 hv1_m.1).1; have hv1_nt0 := (ms1 hv1_m.1).2
          have hv2P := (ms1 hv2_m.1).1; have hv2_nt0 := (ms1 hv2_m.1).2
          have hex_Out : ∃ Out : Finset (Fin 13), Out ⊆ (P.erase v1).erase v2 ∧ Out.card = 1 ∧
              t0 ∩ P ⊆ Out ∧ ∀ v ∈ Out, dT v = 1 := by
            by_cases ht0ne : (t0 ∩ P).Nonempty
            · have h1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr ht0ne; omega
              refine ⟨t0 ∩ P, fun v hv => me2 ⟨fun e => hv2_nt0 (e ▸ (mi1 hv).1),
                me2 ⟨fun e => hv1_nt0 (e ▸ (mi1 hv).1), (mi1 hv).2⟩⟩,
                h1, Subset.refl _, fun v hv => (ht0_q0 v hv).1⟩
            · rw [not_nonempty_iff_eq_empty] at ht0ne
              have hsd5 : 5 ≤ (P.filter fun v => dT v = 1).card := by rw [← hsd_eq_card]; omega
              have hge3 : 3 ≤ (((P.filter fun v => dT v = 1).erase v1).erase v2).card := by
                rw [cem (me2 ⟨hv12.symm, mf2 ⟨hv2P, hv2_m.2.1⟩⟩),
                  cem (mf2 ⟨hv1P, hv1_m.2.1⟩)]; omega
              obtain ⟨vx, hvx⟩ := card_pos.mp (by omega : 0 < (((P.filter fun v => dT v = 1).erase v1).erase v2).card)
              have hvx2 := (me1 hvx).1; have hvx1 := (me1 (mme hvx)).1
              have hvxP := (mf1 (mme (mme hvx))).1
              have hvxd1 := (mf1 (mme (mme hvx))).2
              exact ⟨{vx}, singleton_subset_iff.mpr (me2 ⟨hvx2, me2 ⟨hvx1, hvxP⟩⟩),
                card_singleton vx, by rw [ht0ne]; exact empty_subset _, fun v hv => (mg1 hv) ▸ hvxd1⟩
          obtain ⟨Out, hOut_sub2, hOut1, ht0_sub, hOut_d1⟩ := hex_Out
          have hOut_sub : Out ⊆ P.erase v1 := hOut_sub2.trans (erase_subset _ _)
          have hsum := hsum_need6 v1 Out hv1P hv1_m.2.2.1 hOut_sub hOut_d1
          have hoq0 : (Out.filter fun v => q4 v = 0).card ≤ 1 := (clc (filter_subset _ _)).trans (le_of_eq hOut1)
          have hv1In : v1 ∈ P \ Out := ms2 ⟨hv1P, fun ho => (me1 (hOut_sub ho)).1 rfl⟩
          have hv2In : v2 ∈ P \ Out := ms2 ⟨hv2P, fun ho => (me1 (hOut_sub2 ho)).1 rfl⟩
          have hIn5 : (P \ Out).card ≤ 5 := by rw [css (hOut_sub.trans (erase_subset _ _)), hP6, hOut1]
          have hno_d0 : (∃ v ∈ P, dT v = 0) → ¬ (P.card = 6 ∧ ∑ v ∈ P, dT v = 5 ∧ ∑ v ∈ P, q4 v = 0) → dT v1 = 0 := by
            rintro ⟨v, hvP, hvd0⟩ hnot
            exfalso
            have hsd_le5 : ∑ u ∈ P, dT u ≤ 5 := by
              rw [hsd_eq_card]
              have hsub : P.filter (fun u => dT u = 1) ⊆ P.erase v := fun u hu =>
                me2 ⟨fun e => by rw [← e] at hvd0; have := (mf1 hu).2; omega, (mf1 hu).1⟩
              exact (clc hsub).trans (by rw [cem hvP, hP6])
            exact hnot ⟨hP6, by omega, hsq0⟩
          refine ⟨v1, Out, hv1P, hv1_m.2.2.1, hv1_nt0, hno_d0, hOut_sub, by omega, fun h => by omega,
            ht0_sub, hOut_d1, hoq0, by omega, by omega, by omega,
            hst_5 v1 Out hIn5 ⟨v1, hv1In, v2, hv2In, hv12,
              by dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hv1_m.2.2.2, if_pos rfl],
              by dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hv2_m.2.2.2, if_neg hv12.symm]⟩⟩
        ·
          have hs0_nt : s0 ∉ t0 := hs0_nt0 (by omega) (by omega)
          obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [← hsq_eq_card]; omega : 0 < (P.filter fun v => q4 v = 1).card)
          have hvqP := (mf1 hvq).1; have hvq1 := (mf1 hvq).2
          have hvq_nes : vq ≠ s0 := fun e => by rw [e] at hvq1; omega
          have hvq_d1 : dT vq = 1 := by have := (mf1 hvqP).2; have := hq4_le_dT vq; omega
          have hvq_nt0 : vq ∉ t0 := fun hm => by have := (ht0_q0 vq (mi2 ⟨hm, hvqP⟩)).2; omega
          have hex_vx : ∃ vx ∈ (P.erase s0).erase vq, dT vx = 1 ∧ t0 ∩ P ⊆ {vq, vx} := by
            by_cases ht0ne : (t0 ∩ P).Nonempty
            · have h1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr ht0ne; omega
              obtain ⟨vx, hvx_eq⟩ := card_eq_one.mp h1
              have hvx_m : vx ∈ t0 ∩ P := hvx_eq.symm ▸ mem_singleton_self vx
              exact ⟨vx, me2 ⟨fun e => hvq_nt0 (e ▸ (mi1 hvx_m).1),
                me2 ⟨fun e => hs0_nt (e ▸ (mi1 hvx_m).1), (mi1 hvx_m).2⟩⟩,
                (ht0_q0 vx hvx_m).1, by rw [hvx_eq]; exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self vx))⟩
            · rw [not_nonempty_iff_eq_empty] at ht0ne
              have hsd4' : 4 ≤ (P.filter fun v => dT v = 1).card := by rw [← hsd_eq_card]; omega
              have hpos : 0 < (((P.filter fun v => dT v = 1).erase s0).erase vq).card := by
                have h1 : 3 ≤ ((P.filter fun v => dT v = 1).erase s0).card := by
                  by_cases hm : s0 ∈ P.filter fun v => dT v = 1
                  · rw [cem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                rw [cem (me2 ⟨hvq_nes, mf2 ⟨hvqP, hvq_d1⟩⟩)]; omega
              obtain ⟨vx, hvx⟩ := card_pos.mp hpos
              exact ⟨vx, me2 ⟨(me1 hvx).1, me2 ⟨(me1 (mme hvx)).1,
                (mf1 (mme (mme hvx))).1⟩⟩,
                (mf1 (mme (mme hvx))).2, by rw [ht0ne]; exact empty_subset _⟩
          obtain ⟨vx, hvx, hvx_d1, ht0_sub⟩ := hex_vx
          have hvx_neq : vx ≠ vq := (me1 hvx).1
          have hvx_nes : vx ≠ s0 := (me1 (mme hvx)).1
          have hvxP : vx ∈ P := mme (mme hvx)
          let Out : Finset (Fin 13) := {vq, vx}
          have hOut_sub : Out ⊆ P.erase s0 := insert_subset (me2 ⟨hvq_nes, hvqP⟩)
            (singleton_subset_iff.mpr (me2 ⟨hvx_nes, hvxP⟩))
          have hOut2 : Out.card = 2 := card_pair hvx_neq.symm
          have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => by
            rcases mem_insert.mp hv with rfl | h2; exact hvq_d1; exact (mg1 h2) ▸ hvx_d1
          have hoq0 : (Out.filter fun v => q4 v = 0).card ≤ 1 := by
            have hsub : Out.filter (fun v => q4 v = 0) ⊆ {vx} := fun v hv => by
              have hvO := (mf1 hv).1; have hv0 := (mf1 hv).2
              rcases mem_insert.mp hvO with rfl | h2
              · omega
              · exact h2
            exact (clc hsub).trans (by rw [card_singleton])
          have hsum := hsum_need6 s0 Out hs0P hs0q0 hOut_sub hOut_d1
          have hIn4 : (P \ Out).card ≤ 4 := by rw [css (hOut_sub.trans (erase_subset _ _)), hP6, hOut2]
          refine ⟨s0, Out, hs0P, hs0q0, hs0_nt, fun ⟨v, hv, hd0⟩ _ => hs0_d0 v hv hd0,
            hOut_sub, by omega, fun h => by omega, ht0_sub, hOut_d1, hoq0,
            by omega, by omega, by omega, hst_le4 s0 Out hs0P hs0q0 hOut_sub hIn4⟩
      ·
        have hP7 : P.card = 7 := by omega
        obtain ⟨hsd7, hsq_ge1, hsq_le3⟩ := hP7_bd hP7
        have hall_d1 : ∀ v ∈ P, dT v = 1 := fun v hv => by
          have h1 : P.filter (fun u => dT u = 1) = P := escl (filter_subset _ _) (by rw [← hsd_eq_card]; omega)
          have hv' : v ∈ P.filter (fun u => dT u = 1) := h1.symm ▸ hv
          exact (mf1 hv').2
        have hno_d0_vac : ∀ (s : Fin 13), (∃ v ∈ P, dT v = 0) → ¬ (P.card = 6 ∧ ∑ v ∈ P, dT v = 5 ∧ ∑ v ∈ P, q4 v = 0) → dT s = 0 := by
          rintro _ ⟨v, hvP, hvd0⟩ _; have := hall_d1 v hvP; omega
        by_cases hsq1 : ∑ v ∈ P, q4 v = 1
        ·
          have hhit2 := hhit_P7_1 hP7 hsq1
          obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (((P \ t0).filter fun v =>
            dT v = 1 ∧ q4 v = 0 ∧ ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty)).card)
          have hv1_m := mf1 hv1; have hv2_m := mf1 hv2
          have hv1P := (ms1 hv1_m.1).1; have hv1_nt0 := (ms1 hv1_m.1).2
          have hv2P := (ms1 hv2_m.1).1; have hv2_nt0 := (ms1 hv2_m.1).2
          obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [← hsq_eq_card, hsq1]; omega : 0 < (P.filter fun v => q4 v = 1).card)
          have hvqP := (mf1 hvq).1; have hvq1 := (mf1 hvq).2
          have hvq_ne1 : vq ≠ v1 := fun e => by rw [e] at hvq1; have := hv1_m.2.2.1; omega
          have hvq_ne2 : vq ≠ v2 := fun e => by rw [e] at hvq1; have := hv2_m.2.2.1; omega
          have hvq_nt0 : vq ∉ t0 := fun hm => by have := (ht0_q0 vq (mi2 ⟨hm, hvqP⟩)).2; omega
          have hex_vx : ∃ vx ∈ ((P.erase v1).erase v2).erase vq, t0 ∩ P ⊆ {vq, vx} := by
            by_cases ht0ne : (t0 ∩ P).Nonempty
            · have h1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr ht0ne; omega
              obtain ⟨vx, hvx_eq⟩ := card_eq_one.mp h1
              have hvx_m : vx ∈ t0 ∩ P := hvx_eq.symm ▸ mem_singleton_self vx
              exact ⟨vx, me2 ⟨fun e => hvq_nt0 (e ▸ (mi1 hvx_m).1),
                me2 ⟨fun e => hv2_nt0 (e ▸ (mi1 hvx_m).1),
                  me2 ⟨fun e => hv1_nt0 (e ▸ (mi1 hvx_m).1), (mi1 hvx_m).2⟩⟩⟩,
                by rw [hvx_eq]; exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self vx))⟩
            · rw [not_nonempty_iff_eq_empty] at ht0ne
              have hpos : 0 < (((P.erase v1).erase v2).erase vq).card := by
                rw [cem (me2 ⟨hvq_ne2, me2 ⟨hvq_ne1, hvqP⟩⟩),
                  cem (me2 ⟨hv12.symm, hv2P⟩), cem hv1P, hP7]; omega
              obtain ⟨vx, hvx⟩ := card_pos.mp hpos
              exact ⟨vx, hvx, by rw [ht0ne]; exact empty_subset _⟩
          obtain ⟨vx, hvx, ht0_sub⟩ := hex_vx
          have hvx_neq := (me1 hvx).1
          have hvx_ne2 := (me1 (mme hvx)).1
          have hvx_ne1 := (me1 (mme (mme hvx))).1
          have hvxP := mme (mme (mme hvx))
          let Out : Finset (Fin 13) := {vq, vx}
          have hOut_sub : Out ⊆ P.erase v1 := insert_subset (me2 ⟨hvq_ne1, hvqP⟩)
            (singleton_subset_iff.mpr (me2 ⟨hvx_ne1, hvxP⟩))
          have hOut2 : Out.card = 2 := card_pair hvx_neq.symm
          have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => hall_d1 v (mme (hOut_sub hv))
          have hoq0 : (Out.filter fun v => q4 v = 0).card ≤ 1 := by
            have hsub : Out.filter (fun v => q4 v = 0) ⊆ {vx} := fun v hv => by
              rcases mem_insert.mp (mf1 hv).1 with rfl | h2; have := (mf1 hv).2; omega; exact h2
            exact (clc hsub).trans (by rw [card_singleton])
          have hsum := hsum_need6 v1 Out hv1P hv1_m.2.2.1 hOut_sub hOut_d1
          have hv1In : v1 ∈ P \ Out := ms2 ⟨hv1P, fun ho => (me1 (hOut_sub ho)).1 rfl⟩
          have hv2In : v2 ∈ P \ Out := ms2 ⟨hv2P, fun ho => by
            rcases mem_insert.mp ho with rfl | h2; exact hvq_ne2 rfl; exact hvx_ne2 (mg1 h2).symm⟩
          have hIn5 : (P \ Out).card ≤ 5 := by rw [css (hOut_sub.trans (erase_subset _ _)), hP7, hOut2]
          refine ⟨v1, Out, hv1P, hv1_m.2.2.1, hv1_nt0, hno_d0_vac v1, hOut_sub, by omega, fun h => by omega,
            ht0_sub, hOut_d1, hoq0, by omega, by omega, by omega,
            hst_5 v1 Out hIn5 ⟨v1, hv1In, v2, hv2In, hv12,
              by dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hv1_m.2.2.2, if_pos rfl],
              by dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hv2_m.2.2.2, if_neg hv12.symm]⟩⟩
        ·
          have hsq2 : 2 ≤ ∑ v ∈ P, q4 v := by omega
          have hb4_t0 : (b4 ∩ t0).Nonempty := hb4_hit_P7_2 hP7 hsq2
          obtain ⟨vq1, hvq1, vq2, hvq2, hq12⟩ := one_lt_card.mp (by rw [← hsq_eq_card]; omega : 1 < (P.filter fun v => q4 v = 1).card)
          have hvq1P := (mf1 hvq1).1; have hvq1_1 := (mf1 hvq1).2
          have hvq2P := (mf1 hvq2).1; have hvq2_1 := (mf1 hvq2).2
          have hvq1_nt0 : vq1 ∉ t0 := fun hm => by have := (ht0_q0 vq1 (mi2 ⟨hm, hvq1P⟩)).2; omega
          have hvq2_nt0 : vq2 ∉ t0 := fun hm => by have := (ht0_q0 vq2 (mi2 ⟨hm, hvq2P⟩)).2; omega
          have hPq0_ge4 : 4 ≤ (P.filter fun v => q4 v = 0).card := by
            have hdj : Disjoint (P.filter fun v => q4 v = 0) (P.filter fun v => q4 v = 1) := disjoint_filter.mpr fun _ _ h0 h1 => by omega
            have hun : (P.filter fun v => q4 v = 0) ∪ (P.filter fun v => q4 v = 1) = P := by
              ext v; simp only [mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun hv => by have := hq4_le1 v; by_cases h0 : q4 v = 0; exact Or.inl ⟨hv, h0⟩; exact Or.inr ⟨hv, by omega⟩⟩
            have hcu := cud hdj; rw [hun, hP7, ← hsq_eq_card] at hcu; omega
          have hPq0_nt0_pos : 0 < ((P.filter fun v => q4 v = 0) \ (t0 ∩ P)).card := by
            have hsd := card_sdiff_add_card_inter (P.filter fun v => q4 v = 0) (t0 ∩ P)
            have hi := (clc (inter_subset_right (s₁ := P.filter fun v => q4 v = 0) (s₂ := t0 ∩ P))).trans ht0P_le1
            omega
          obtain ⟨s, hs⟩ := card_pos.mp hPq0_nt0_pos
          have hsP := (mf1 (ms1 hs).1).1; have hsq0 := (mf1 (ms1 hs).1).2
          have hs_nt0 : s ∉ t0 := fun hm => (ms1 hs).2 (mi2 ⟨hm, hsP⟩)
          have hq1_nes : vq1 ≠ s := fun e => by rw [e] at hvq1_1; omega
          have hq2_nes : vq2 ≠ s := fun e => by rw [e] at hvq2_1; omega
          have hex_vx : ∃ vx ∈ ((P.erase s).erase vq1).erase vq2, t0 ∩ P ⊆ {vq1, vx} := by
            by_cases ht0ne : (t0 ∩ P).Nonempty
            · have h1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr ht0ne; omega
              obtain ⟨vx, hvx_eq⟩ := card_eq_one.mp h1
              have hvx_m : vx ∈ t0 ∩ P := hvx_eq.symm ▸ mem_singleton_self vx
              exact ⟨vx, me2 ⟨fun e => hvq2_nt0 (e ▸ (mi1 hvx_m).1),
                me2 ⟨fun e => hvq1_nt0 (e ▸ (mi1 hvx_m).1),
                  me2 ⟨fun e => hs_nt0 (e ▸ (mi1 hvx_m).1), (mi1 hvx_m).2⟩⟩⟩,
                by rw [hvx_eq]; exact singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self vx))⟩
            · rw [not_nonempty_iff_eq_empty] at ht0ne
              have hpos : 0 < (((P.erase s).erase vq1).erase vq2).card := by
                rw [cem (me2 ⟨hq12.symm, me2 ⟨hq2_nes, hvq2P⟩⟩),
                  cem (me2 ⟨hq1_nes, hvq1P⟩), cem hsP, hP7]; omega
              obtain ⟨vx, hvx⟩ := card_pos.mp hpos
              exact ⟨vx, hvx, by rw [ht0ne]; exact empty_subset _⟩
          obtain ⟨vx, hvx, ht0_sub⟩ := hex_vx
          have hvx_ne2 := (me1 hvx).1
          have hvx_ne1 := (me1 (mme hvx)).1
          have hvx_nes := (me1 (mme (mme hvx))).1
          have hvxP := mme (mme (mme hvx))
          let Out : Finset (Fin 13) := {vq1, vx}
          have hOut_sub : Out ⊆ P.erase s := insert_subset (me2 ⟨hq1_nes, hvq1P⟩)
            (singleton_subset_iff.mpr (me2 ⟨hvx_nes, hvxP⟩))
          have hOut2 : Out.card = 2 := card_pair hvx_ne1.symm
          have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => hall_d1 v (mme (hOut_sub hv))
          have hoq0 : (Out.filter fun v => q4 v = 0).card ≤ 1 := by
            have hsub : Out.filter (fun v => q4 v = 0) ⊆ {vx} := fun v hv => by
              rcases mem_insert.mp (mf1 hv).1 with rfl | h2; have := (mf1 hv).2; omega; exact h2
            exact (clc hsub).trans (by rw [card_singleton])
          have hsum := hsum_need6 s Out hsP hsq0 hOut_sub hOut_d1
          have hsIn : s ∈ P \ Out := ms2 ⟨hsP, fun ho => (me1 (hOut_sub ho)).1 rfl⟩
          have hq2In : vq2 ∈ P \ Out := ms2 ⟨hvq2P, fun ho => by
            rcases mem_insert.mp ho with rfl | h2; exact hq12 rfl; exact hvx_ne2 (mg1 h2).symm⟩
          have hIn5 : (P \ Out).card ≤ 5 := by rw [css (hOut_sub.trans (erase_subset _ _)), hP7, hOut2]
          refine ⟨s, Out, hsP, hsq0, hs_nt0, hno_d0_vac s, hOut_sub, by omega, fun h => by omega,
            ht0_sub, hOut_d1, hoq0, by omega, by omega, by omega,
            hst_5 s Out hIn5 ⟨vq2, hq2In, s, hsIn, hq2_nes,
              by dsimp only; rw [if_neg (by have := hall_d1 vq2 hvq2P; omega), if_pos hvq2_1, if_pos hb4_t0],
              by dsimp only; split_ifs <;> omega⟩⟩
end E19D6N4OptAT0One
namespace E19D6N4OptAPeelOne
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4C3One E19D6N4OptAOne E19D6N4OptAT0One
open scoped Classical
lemma lex_2swap_pen_le {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (hmin2 : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
      ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c)
    (v w : Fin m) (hvw : v ≠ w) (c₁ c₂ : Fin k)
    (hvc₁ : c₁ ∈ S v) (hvc₂ : c₂ ∉ S v) (hvf₂ : c₂ ∉ forbid v)
    (hwc₂ : c₂ ∈ S w) (hwc₁ : c₁ ∉ S w) (hwf₁ : c₁ ∉ forbid w) :
    pen v c₁ + pen w c₂ ≤ pen v c₂ + pen w c₁ := by
  have hc12 : c₁ ≠ c₂ := fun h => hvc₂ (h ▸ hvc₁)
  let S' : Fin m → Finset (Fin k) :=
    Function.update (Function.update S v (insert c₂ ((S v).erase c₁))) w (insert c₁ ((S w).erase c₂))
  have hS'v : S' v = insert c₂ ((S v).erase c₁) := by
    dsimp only [S']; rw [Function.update_of_ne hvw, Function.update_self]
  have hS'w : S' w = insert c₁ ((S w).erase c₂) := by
    dsimp only [S']; rw [Function.update_self]
  have hS'o : ∀ i, i ≠ v → i ≠ w → S' i = S i := fun i hv hw => by
    dsimp only [S']; rw [Function.update_of_ne hw, Function.update_of_ne hv]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases hw : i = w
    · subst hw; rw [hS'w, cin (fun h => hwc₁ (mme h)), cem hwc₂, hSc i]
      have := card_pos.mpr ⟨c₂, hwc₂⟩; rw [hSc i] at this; omega
    · by_cases hv : i = v
      · subst hv; rw [hS'v, cin (fun h => hvc₂ (mme h)), cem hvc₁, hSc i]
        have := card_pos.mpr ⟨c₁, hvc₁⟩; rw [hSc i] at this; omega
      · rw [hS'o i hv hw, hSc i]
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases hw : i = w
    · subst hw; rw [hS'w]; exact disjoint_insert_left.mpr ⟨hwf₁, (hSd i).mono_left (erase_subset _ _)⟩
    · by_cases hv : i = v
      · subst hv; rw [hS'v]; exact disjoint_insert_left.mpr ⟨hvf₂, (hSd i).mono_left (erase_subset _ _)⟩
      · rw [hS'o i hv hw]; exact hSd i
  have hcnt : ∀ c : Fin k, (univ.filter fun i => c ∈ S' i).card = (univ.filter fun i => c ∈ S i).card := fun c => by
    by_cases h1 : c = c₁
    · subst h1
      have heq : (univ.filter fun i => c ∈ S' i) = insert w ((univ.filter fun i => c ∈ S i).erase v) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases hw : i = w
        · subst hw; rw [hS'w]; simp
        · by_cases hv : i = v
          · subst hv; rw [hS'v]; simp [hc12, hvw]
          · rw [hS'o i hv hw]; simp [hv, hw]
      have hwnot : w ∉ (univ.filter fun i => c ∈ S i).erase v := fun h => hwc₁ (mf1 (mme h)).2
      have hvmem : v ∈ univ.filter fun i => c ∈ S i := mf2 ⟨mem_univ v, hvc₁⟩
      rw [heq, cin hwnot, cem hvmem]
      have := card_pos.mpr ⟨v, hvmem⟩; omega
    · by_cases h2 : c = c₂
      · subst h2
        have heq : (univ.filter fun i => c ∈ S' i) = insert v ((univ.filter fun i => c ∈ S i).erase w) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hw : i = w
          · subst hw; rw [hS'w]; simp [hc12.symm, hvw.symm]
          · by_cases hv : i = v
            · subst hv; rw [hS'v]; simp
            · rw [hS'o i hv hw]; simp [hv, hw]
        have hvnot : v ∉ (univ.filter fun i => c ∈ S i).erase w := fun h => hvc₂ (mf1 (mme h)).2
        have hwmem : w ∈ univ.filter fun i => c ∈ S i := mf2 ⟨mem_univ w, hwc₂⟩
        rw [heq, cin hvnot, cem hwmem]
        have := card_pos.mpr ⟨w, hwmem⟩; omega
      · congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
        by_cases hw : i = w
        · subst hw; rw [hS'w, mem_insert, mem_erase]; simp [h1, h2]
        · by_cases hv : i = v
          · subst hv; rw [hS'v, mem_insert, mem_erase]; simp [h1, h2]
          · rw [hS'o i hv hw]
  have hE1_eq : ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 :=
    sum_congr rfl fun c _ => by rw [hcnt c]
  have hE2 := hmin2 S' hS'c hS'd hE1_eq
  have hsp : ∀ f : Fin m → ℕ, ∑ i : Fin m, f i = f v + f w + ∑ i ∈ (univ.erase v).erase w, f i := fun f => by
    rw [← add_sum_erase univ f (mem_univ v)]
    rw [← add_sum_erase (univ.erase v) f (me2 ⟨hvw.symm, mem_univ w⟩)]; ring
  rw [hsp, hsp] at hE2
  have hrest : ∑ i ∈ (univ.erase v).erase w, ∑ c ∈ S' i, pen i c =
      ∑ i ∈ (univ.erase v).erase w, ∑ c ∈ S i, pen i c :=
    sum_congr rfl fun i hi => by rw [hS'o i (me1 (mme hi)).1 (me1 hi).1]
  rw [hrest] at hE2
  rw [hS'v, sum_insert (fun h => hvc₂ (mme h)), hS'w, sum_insert (fun h => hwc₁ (mme h))] at hE2
  rw [← add_sum_erase (S v) (pen v) hvc₁, ← add_sum_erase (S w) (pen w) hwc₂] at hE2
  omega
set_option maxHeartbeats 2400000 in
lemma opta_peel_fin6_n4_1
    (P Out : Finset (Fin 13)) (s : Fin 13) (c4 : Fin 6)
    (dT q4 : Fin 13 → ℕ)
    (forb6 : Fin 13 → Finset (Fin 6))
    (hit6 : Fin 13 → Fin 6 → ℕ)
    (Sch : Fin 13 → Finset (Fin 6))
    (hP_le7 : P.card ≤ 7) (hsP : s ∈ P)
    (hOut_sub : Out ⊆ P.erase s) (hOut_le2 : Out.card ≤ 2)
    (hdT_le1 : ∀ v ∈ P, dT v ≤ 1) (hq4_le_dT : ∀ v ∈ P, q4 v ≤ dT v)
    (hsq0 : q4 s = 0) (hOut_d1 : ∀ v ∈ Out, dT v = 1)
    (hoq0_le1 : (Out.filter fun v => q4 v = 0).card ≤ 1)
    (hs_d0 : (∃ v ∈ P, dT v = 0) → ¬ (P.card = 6 ∧ ∑ v ∈ P, dT v = 5 ∧ ∑ v ∈ P, q4 v = 0) → dT s = 0)
    (hP7_bd : P.card = 7 → ∑ v ∈ P, dT v = 7 ∧ 1 ≤ ∑ v ∈ P, q4 v)
    (hsum_le15 : ∑ v ∈ P, (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) ≤ 15)
    (h3sum_le46 : 3 * (∑ v ∈ P, (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0)) +
      (Out.filter fun v => q4 v = 0).card ≤ 46)
    (hSch_card : ∀ v ∈ P, (Sch v).card = if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0)
    (hSch_disj : ∀ v ∈ P, Disjoint (Sch v) (forb6 v))
    (hload_le8 : ∀ c : Fin 6, (if c = c4 then 6 else 5) + (P.filter fun v => c ∈ Sch v).card ≤ 8)
    (hforb_d0 : ∀ v ∈ P, dT v = 0 → (forb6 v).card = 1)
    (hforb_d1 : ∀ v ∈ P, dT v = 1 → (forb6 v).card ≤ 2)
    (hforb_q1 : ∀ v ∈ P, q4 v = 1 → c4 ∈ forb6 v)
    (hhit_le1 : ∀ v c, hit6 v c ≤ 1)
    (hhit_nforb : ∀ v c, hit6 v c = 1 → c ∉ forb6 v)
    (hhit_lb : ∀ v ∈ P, dT v = 1 → 2 + q4 v ≤ (univ.filter fun c => hit6 v c = 1).card)
    (h1move : ∀ v ∈ P, ∀ c ∈ Sch v, ∀ c' : Fin 6, c' ∉ Sch v → c' ∉ forb6 v →
      (if c = c4 then 6 else 5) + (P.filter fun u => c ∈ Sch u).card ≤
      (if c' = c4 then 6 else 5) + (P.filter fun u => c' ∈ Sch u).card + 1)
    (hupg_load : ∀ v ∈ P, ∀ c ∈ Sch v, ∀ c' : Fin 6, c' ∉ Sch v → c' ∉ forb6 v →
      (if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c') else 1 - hit6 v c') <
      (if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c) →
      (if c = c4 then 6 else 5) + (P.filter fun u => c ∈ Sch u).card ≤
      (if c' = c4 then 6 else 5) + (P.filter fun u => c' ∈ Sch u).card)
    (h2swap : ∀ v ∈ P, ∀ w ∈ P, v ≠ w → ∀ c ∈ Sch v, ∀ c' ∈ Sch w,
      c' ∉ Sch v → c' ∉ forb6 v → c ∉ Sch w → c ∉ forb6 w →
      (if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c) +
      (if w = s ∨ dT w = 0 then 0 else if w ∈ Out then 10 * (1 - hit6 w c') else 1 - hit6 w c') ≤
      (if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c') else 1 - hit6 v c') +
      (if w = s ∨ dT w = 0 then 0 else if w ∈ Out then 10 * (1 - hit6 w c) else 1 - hit6 w c)) :
    ∀ U : Finset (Fin 6), U.Nonempty →
      ∃ c ∈ U, ∀ b : ℕ,
        ((P.filter fun v => c ∈ Sch v).filter fun v =>
          (if dT v = 0 then 6 else if q4 v = 1 then 3 + hit6 v c else 4 + hit6 v c) -
            (if c = c4 then 1 else 0) - (Sch v ∩ U).card ≤ b).card ≤ b := by
  let need6 := fun v : Fin 13 => if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0
  let pen := fun (v : Fin 13) (c : Fin 6) =>
    if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c
  let A := fun c : Fin 6 => P.filter fun v => c ∈ Sch v
  let load := fun c : Fin 6 => (if c = c4 then 6 else 5) + (A c).card
  let Hit1 := fun v : Fin 13 => univ.filter fun c => hit6 v c = 1
  let Out0 := Out.filter fun v => q4 v = 0
  let OutQ1 := Out.filter fun v => q4 v = 1
  let D0 := (P.erase s).filter fun v => dT v = 0
  let In1 := ((P \ Out).erase s).filter fun v => dT v = 1 ∧ q4 v = 0
  let H8 := univ.filter fun c : Fin 6 => load c = 8
  change Out0.card ≤ 1 at hoq0_le1
  change ∑ v ∈ P, need6 v ≤ 15 at hsum_le15
  change 3 * (∑ v ∈ P, need6 v) + Out0.card ≤ 46 at h3sum_le46
  change ∀ v ∈ P, (Sch v).card = need6 v at hSch_card
  change ∀ c : Fin 6, load c ≤ 8 at hload_le8
  change ∀ v ∈ P, dT v = 1 → 2 + q4 v ≤ (Hit1 v).card at hhit_lb
  change ∀ v ∈ P, ∀ c ∈ Sch v, ∀ c' : Fin 6, c' ∉ Sch v → c' ∉ forb6 v → load c ≤ load c' + 1 at h1move
  change ∀ v ∈ P, ∀ c ∈ Sch v, ∀ c' : Fin 6, c' ∉ Sch v → c' ∉ forb6 v → pen v c' < pen v c → load c ≤ load c' at hupg_load
  change ∀ v ∈ P, ∀ w ∈ P, v ≠ w → ∀ c ∈ Sch v, ∀ c' ∈ Sch w, c' ∉ Sch v → c' ∉ forb6 v → c ∉ Sch w → c ∉ forb6 w →
    pen v c + pen w c' ≤ pen v c' + pen w c at h2swap
  have hsum_a_eq : ∑ c : Fin 6, (A c).card = ∑ v ∈ P, need6 v := by
    calc ∑ c : Fin 6, (A c).card = ∑ c : Fin 6, ∑ v ∈ P, if c ∈ Sch v then 1 else 0 :=
          sum_congr rfl fun c _ => by dsimp only [A]; rw [card_filter]
      _ = ∑ v ∈ P, ∑ c : Fin 6, if c ∈ Sch v then 1 else 0 := sum_comm
      _ = ∑ v ∈ P, (Sch v).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext c; simp
      _ = ∑ v ∈ P, need6 v := sum_congr rfl hSch_card
  have hsum_load : ∑ c : Fin 6, load c = 31 + ∑ v ∈ P, need6 v := by
    have h1 : ∑ c : Fin 6, (if c = c4 then 6 else 5) = 31 := by
      have : ∀ c : Fin 6, (if c = c4 then 6 else 5) = 5 + if c = c4 then 1 else 0 := fun c => by split_ifs <;> omega
      simp_rw [this]; rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_eq' univ c4]
      simp
    calc ∑ c : Fin 6, load c = ∑ c : Fin 6, (if c = c4 then 6 else 5) + ∑ c : Fin 6, (A c).card := sum_add_distrib
      _ = 31 + ∑ v ∈ P, need6 v := by rw [h1, hsum_a_eq]
  have hneed_gt0 : ∀ v ∈ P, 0 < need6 v → v = s ∨ v ∈ D0 ∨ v ∈ Out0 ∨ v ∈ OutQ1 ∨ v ∈ In1 := fun v hvP hpos => by
    have hd1 := hdT_le1 v hvP; have hqd := hq4_le_dT v hvP
    by_cases hvs : v = s
    · exact Or.inl hvs
    · by_cases ho : v ∈ Out
      · by_cases hq0 : q4 v = 0
        · exact Or.inr (Or.inr (Or.inl (mf2 ⟨ho, hq0⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mf2 ⟨ho, by omega⟩))))
      · by_cases hd0 : dT v = 0
        · exact Or.inr (Or.inl (mf2 ⟨me2 ⟨hvs, hvP⟩, hd0⟩))
        · have hq0 : q4 v = 0 := by dsimp only [need6] at hpos; rw [if_neg ho, if_neg hvs] at hpos; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (mf2 ⟨me2 ⟨hvs, ms2 ⟨hvP, ho⟩⟩, by omega, hq0⟩))))
  have hA_pos : ∀ c v, v ∈ A c → 0 < need6 v := fun c v hv => by
    have hvP := (mf1 hv).1; rw [← hSch_card v hvP]; exact card_pos.mpr ⟨c, (mf1 hv).2⟩
  have hOut_card_sp : Out0.card + OutQ1.card = Out.card := by
    have hdj : Disjoint Out0 OutQ1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hun : Out0 ∪ OutQ1 = Out := by
      ext v; simp only [Out0, OutQ1, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun ho => by
        have hqd := hq4_le_dT v (mme (hOut_sub ho))
        have hd1 := hOut_d1 v ho
        by_cases h0 : q4 v = 0; exact Or.inl ⟨ho, h0⟩; exact Or.inr ⟨ho, by omega⟩⟩
    rw [← cud hdj, hun]
  have hAc_le3 : ∀ c : Fin 6, c ≠ c4 → (A c).card ≤ 3 := fun c hne => by have := hload_le8 c; dsimp only [load] at this; rw [if_neg hne] at this; omega
  have hAc4_le2 : (A c4).card ≤ 2 := by have := hload_le8 c4; dsimp only [load] at this; rw [if_pos rfl] at this; omega
  have hload_ge5 : ∀ c : Fin 6, 5 ≤ load c := fun c => by dsimp only [load]; split_ifs <;> omega
  have hload_c4_ge6 : 6 ≤ load c4 := by dsimp only [load]; rw [if_pos rfl]; omega
  have hupg : ∀ v ∈ P, v ≠ s → dT v = 1 → ∀ c ∈ Sch v, hit6 v c = 0 → ∀ c' ∈ Hit1 v, c' ∉ Sch v →
      load c ≤ load c' ∧
      ∀ w ∈ A c', w ∉ A c → c ∉ forb6 w →
        pen w c' + (if v ∈ Out then 10 else 1) ≤ pen w c := fun v hvP hvnes hvd1 c hcS hhc0 c' hc'H hc'nS => by
    have hc'1 : hit6 v c' = 1 := (mf1 hc'H).2
    have hc'nF : c' ∉ forb6 v := hhit_nforb v c' hc'1
    have hv_cond : ¬ (v = s ∨ dT v = 0) := fun h => h.elim hvnes (by omega)
    have hpen_lt : pen v c' < pen v c := by
      dsimp only [pen]; rw [if_neg hv_cond, if_neg hv_cond, hc'1, hhc0]; split_ifs <;> omega
    have hle := hupg_load v hvP c hcS c' hc'nS hc'nF hpen_lt
    refine ⟨hle, fun w hwA hwnA hwnF => ?_⟩
    have hwP := (mf1 hwA).1; have hwc' := (mf1 hwA).2
    have hwc_not : c ∉ Sch w := fun hm => hwnA (mf2 ⟨hwP, hm⟩)
    have hvw : v ≠ w := fun e => hwnA (e ▸ mf2 ⟨hvP, hcS⟩)
    have h2 := h2swap v hvP w hwP hvw c hcS c' hwc' hc'nS hc'nF hwc_not hwnF
    change pen v c + pen w c' ≤ pen v c' + pen w c at h2
    have hv_diff : pen v c = pen v c' + (if v ∈ Out then 10 else 1) := by
      dsimp only [pen]; rw [if_neg hv_cond, if_neg hv_cond, hc'1, hhc0]; split_ifs <;> omega
    omega
  have hforb_of_lo : ∀ v ∈ P, ∀ c ∈ Sch v, load c = 8 → ∀ c' : Fin 6, load c' ≤ 6 → c' ∉ Sch v → c' ∈ forb6 v :=
    fun v hvP c hcS hc8 c' hc'6 hc'nS => by
      by_contra hnf; have := h1move v hvP c hcS c' hc'nS hnf; change load c ≤ load c' + 1 at this; omega
  have hHit1_sub_H8_of_OutQ1 : ∀ v ∈ OutQ1, ∀ c ∈ Sch v, load c = 8 → hit6 v c = 0 →
      Hit1 v ⊆ (H8.erase c).erase c4 := fun v hv c hcS hc8 hh0 x hx => by
    have hvO := (mf1 hv).1; have hvq1 := (mf1 hv).2
    have hvP := mme (hOut_sub hvO); have hvnes := (me1 (hOut_sub hvO)).1
    have hvd1 := hOut_d1 v hvO
    have hx1 := (mf1 hx).2
    have hxn4 : x ≠ c4 := fun e => hhit_nforb v x hx1 (e ▸ hforb_q1 v hvP hvq1)
    have hxnc : x ≠ c := fun e => by rw [e, hh0] at hx1; omega
    have hxnS : x ∉ Sch v := fun hm => by
      have h1 : (Sch v).card = 1 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq1]
      have hpair : ({c, x} : Finset (Fin 6)) ⊆ Sch v := insert_subset hcS (singleton_subset_iff.mpr hm)
      have hc := clc hpair; rw [card_pair hxnc.symm, h1] at hc; omega
    have h8x : load x = 8 := by
      have h1 := (hupg v hvP hvnes hvd1 c hcS hh0 x hx hxnS).1
      have h2 := hload_le8 x; change load x ≤ 8 at h2; omega
    exact me2 ⟨hxn4, me2 ⟨hxnc, mf2 ⟨mem_univ x, h8x⟩⟩⟩
  have hno_OutQ1_if_H8_4_c4 : H8.card ≤ 4 → c4 ∈ H8 →
      ∀ v ∈ OutQ1, ∀ c ∈ Sch v, load c = 8 → hit6 v c = 0 → False := fun hH8 hc4H v hv c hcS hc8 hh0 => by
    have hvO := (mf1 hv).1; have hvq1 := (mf1 hv).2
    have hvP := mme (hOut_sub hvO); have hvd1 := hOut_d1 v hvO
    have hsub := hHit1_sub_H8_of_OutQ1 v hv c hcS hc8 hh0
    have hc_ne4 : c ≠ c4 := fun e => disjoint_left.mp (hSch_disj v hvP) hcS (e ▸ hforb_q1 v hvP hvq1)
    have hcH : c ∈ H8 := mf2 ⟨mem_univ c, hc8⟩
    have hle := clc hsub
    rw [cem (me2 ⟨hc_ne4.symm, hc4H⟩), cem hcH] at hle
    have h3 := hhit_lb v hvP hvd1; rw [hvq1] at h3; omega
  intro U hUne
  by_contra hno; push Not at hno
  let sc := fun (c : Fin 6) (v : Fin 13) =>
    (if dT v = 0 then 6 else if q4 v = 1 then 3 + hit6 v c else 4 + hit6 v c) -
      (if c = c4 then 1 else 0) - (Sch v ∩ U).card
  change ∀ c ∈ U, ∃ b : ℕ, b < ((A c).filter fun v => sc c v ≤ b).card at hno
  let U5 := U.erase c4
  have hU5_prop : ∀ c ∈ U5, load c = 8 ∧ (A c).card = 3 ∧ s ∉ A c ∧
      ∀ v ∈ A c, sc c v ≤ 2 ∧
        ((v ∈ D0 ∧ Sch v ⊆ U) ∨
         (v ∈ Out0 ∧ ((Sch v ⊆ U) ∨ ((Sch v ∩ U).card = 2 ∧ hit6 v c = 0))) ∨
         (v ∈ In1 ∧ Sch v ⊆ U ∧ hit6 v c = 0) ∨
         (v ∈ OutQ1 ∧ hit6 v c = 0)) := fun c hcU5 => by
    have hcne4 := (me1 hcU5).1; have hcU := mme hcU5
    obtain ⟨b, hb_gt⟩ := hno c hcU
    have hsc_ge1 : ∀ v ∈ A c, 1 ≤ sc c v := fun v hv => by
      have hvP := (mf1 hv).1; have hvc := (mf1 hv).2
      have hle_need : (Sch v ∩ U).card ≤ need6 v := (clc inter_subset_left).trans (le_of_eq (hSch_card v hvP))
      have hd1 := hdT_le1 v hvP; have hqd := hq4_le_dT v hvP
      dsimp only [sc, need6] at hle_need ⊢; rw [if_neg hcne4]
      by_cases hd0 : dT v = 0
      · rw [if_pos hd0]; split_ifs at hle_need <;> omega
      · rw [if_neg hd0]; by_cases hq1 : q4 v = 1
        · rw [if_pos hq1]; by_cases ho : v ∈ Out
          · rw [if_pos ho] at hle_need; omega
          · rw [if_neg ho] at hle_need; split_ifs at hle_need <;> omega
        · rw [if_neg hq1]; split_ifs at hle_need <;> omega
    have hsc_le1_sub : (A c).filter (fun v => sc c v ≤ 1) ⊆ Out0 := fun v hv => by
      have hvA := (mf1 hv).1; have hsc1 := (mf1 hv).2
      have hvP := (mf1 hvA).1; have hvc := (mf1 hvA).2
      have hle_need : (Sch v ∩ U).card ≤ need6 v := (clc inter_subset_left).trans (le_of_eq (hSch_card v hvP))
      have hd1 := hdT_le1 v hvP; have hqd := hq4_le_dT v hvP
      rcases hneed_gt0 v hvP (hA_pos c v hvA) with hvs | hD0 | hO0 | hOQ1 | hIn1
      · subst v
        dsimp only [sc, need6] at hsc1 hle_need; rw [if_neg hcne4] at hsc1
        have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
        rw [if_neg hsno, if_pos rfl, hsq0] at hle_need
        have hq1_n : q4 s ≠ 1 := by omega
        by_cases hd0 : dT s = 0
        · rw [if_pos hd0] at hsc1; rw [hd0] at hle_need; omega
        · rw [if_neg hd0, if_neg hq1_n] at hsc1
          have hds1' : dT s = 1 := by omega
          rw [hds1'] at hle_need; omega
      · have hd0 := (mf1 hD0).2; have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; omega
        dsimp only [sc, need6] at hsc1 hle_need; rw [if_neg hcne4, if_pos hd0] at hsc1
        rw [if_neg hvnO, hd0] at hle_need; omega
      · exact hO0
      · have ho := (mf1 hOQ1).1; have hq1 := (mf1 hOQ1).2; have hd1' := hOut_d1 v ho
        dsimp only [sc, need6] at hsc1 hle_need; rw [if_neg hcne4, if_neg (by omega), if_pos hq1] at hsc1
        rw [if_pos ho, hq1] at hle_need; omega
      · have hvno := (ms1 (mme (mf1 hIn1).1)).2
        have hvnes := (me1 (mf1 hIn1).1).1
        have hvd1 := (mf1 hIn1).2.1; have hvq0 := (mf1 hIn1).2.2
        dsimp only [sc, need6] at hsc1 hle_need; rw [if_neg hcne4, if_neg (by omega), if_neg (by omega)] at hsc1
        rw [if_neg hvno, if_neg hvnes, hvd1, hvq0] at hle_need; omega
    have hb_eq2 : b = 2 := by
      have hle3 : ((A c).filter fun v => sc c v ≤ b).card ≤ 3 := (clc (filter_subset _ _)).trans (hAc_le3 c hcne4)
      by_cases hb0 : b = 0
      · subst hb0; obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((A c).filter fun v => sc c v ≤ 0).card)
        have := hsc_ge1 v (mf1 hv).1; have := (mf1 hv).2; omega
      · by_cases hb1 : b = 1
        · subst hb1; have := (clc hsc_le1_sub).trans hoq0_le1; omega
        · omega
    subst hb_eq2
    have hAc3 : (A c).card = 3 := by
      have hle3 := hAc_le3 c hcne4
      have hge3 : 3 ≤ (A c).card := (by omega : 3 ≤ ((A c).filter fun v => sc c v ≤ 2).card).trans (clc (filter_subset _ _))
      omega
    have hload8 : load c = 8 := by dsimp only [load]; rw [if_neg hcne4, hAc3]
    have hall_le2 : ∀ v ∈ A c, sc c v ≤ 2 := fun v hv => by
      have heq : (A c).filter (fun v => sc c v ≤ 2) = A c := escl (filter_subset _ _) (by omega)
      have hv' : v ∈ (A c).filter fun v => sc c v ≤ 2 := heq.symm ▸ hv
      exact (mf1 hv').2
    have hclass : ∀ v ∈ A c, v ≠ s ∧
        ((v ∈ D0 ∧ Sch v ⊆ U) ∨
         (v ∈ Out0 ∧ ((Sch v ⊆ U) ∨ ((Sch v ∩ U).card = 2 ∧ hit6 v c = 0))) ∨
         (v ∈ In1 ∧ Sch v ⊆ U ∧ hit6 v c = 0) ∨
         (v ∈ OutQ1 ∧ hit6 v c = 0)) := fun v hv => by
      have hsc2 := hall_le2 v hv; have hvP := (mf1 hv).1
      have hle_need : (Sch v ∩ U).card ≤ need6 v := (clc inter_subset_left).trans (le_of_eq (hSch_card v hvP))
      have hh1 := hhit_le1 v c
      rcases hneed_gt0 v hvP (hA_pos c v hv) with hvs | hD0 | hO0 | hOQ1 | hIn1
      · exfalso; subst v
        have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
        dsimp only [sc, need6] at hsc2 hle_need; rw [if_neg hcne4] at hsc2
        rw [if_neg hsno, if_pos rfl, hsq0] at hle_need
        have hd1 := hdT_le1 s hsP
        have hq1_n : q4 s ≠ 1 := by omega
        by_cases hd0 : dT s = 0
        · rw [if_pos hd0] at hsc2; rw [hd0] at hle_need; omega
        · rw [if_neg hd0, if_neg hq1_n] at hsc2
          have hds1' : dT s = 1 := by omega
          rw [hds1'] at hle_need; omega
      · have hvnes := (me1 (mf1 hD0).1).1; have hd0 := (mf1 hD0).2
        have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; omega
        dsimp only [sc, need6] at hsc2 hle_need; rw [if_neg hcne4, if_pos hd0] at hsc2
        rw [if_neg hvnO, if_neg hvnes, hd0] at hle_need
        have hqd := hq4_le_dT v hvP
        have h4 : (Sch v ∩ U).card = (Sch v).card := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg hvnes, hd0]; omega
        exact ⟨hvnes, Or.inl ⟨hD0, (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right⟩⟩
      · have hvO := (mf1 hO0).1; have hvq0 := (mf1 hO0).2
        have hvnes := (me1 (hOut_sub hvO)).1; have hvd1 := hOut_d1 v hvO
        dsimp only [sc, need6] at hsc2 hle_need; rw [if_neg hcne4, if_neg (by omega), if_neg (by omega)] at hsc2
        rw [if_pos hvO, hvq0] at hle_need
        refine ⟨hvnes, Or.inr (Or.inl ⟨hO0, ?_⟩)⟩
        by_cases h3 : (Sch v ∩ U).card = 3
        · left; have hsc3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq0]
          exact (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right
        · right; omega
      · have hvO := (mf1 hOQ1).1; have hvq1 := (mf1 hOQ1).2
        have hvnes := (me1 (hOut_sub hvO)).1; have hvd1 := hOut_d1 v hvO
        dsimp only [sc, need6] at hsc2 hle_need; rw [if_neg hcne4, if_neg (by omega), if_pos hvq1] at hsc2
        rw [if_pos hvO, hvq1] at hle_need
        have hge1 : 1 ≤ (Sch v ∩ U).card := card_pos.mpr ⟨c, mi2 ⟨(mf1 hv).2, hcU⟩⟩
        exact ⟨hvnes, Or.inr (Or.inr (Or.inr ⟨hOQ1, by omega⟩))⟩
      · have hvnes := (me1 (mf1 hIn1).1).1
        have hvno := (ms1 (mme (mf1 hIn1).1)).2
        have hvd1 := (mf1 hIn1).2.1; have hvq0 := (mf1 hIn1).2.2
        dsimp only [sc, need6] at hsc2 hle_need; rw [if_neg hcne4, if_neg (by omega), if_neg (by omega)] at hsc2
        rw [if_neg hvno, if_neg hvnes, hvd1, hvq0] at hle_need
        have h2 : (Sch v ∩ U).card = 2 := by omega
        have hsc2' : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
        exact ⟨hvnes, Or.inr (Or.inr (Or.inl ⟨hIn1, (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right, by omega⟩))⟩
    exact ⟨hload8, hAc3, fun hsA => (hclass s hsA).1 rfl, fun v hv => ⟨hall_le2 v hv, (hclass v hv).2⟩⟩
  have hc4_prop : c4 ∈ U →
      (∃ v0 ∈ Out0, v0 ∈ A c4 ∧ Sch v0 ⊆ U ∧ hit6 v0 c4 = 0) ∨
      (load c4 = 8 ∧ (A c4).card = 2 ∧ s ∉ A c4 ∧
        ∀ v ∈ A c4,
          (v ∈ D0 ∧ Sch v ⊆ U) ∨
          (v ∈ Out0 ∧ ((Sch v ⊆ U) ∨ ((Sch v ∩ U).card = 2 ∧ hit6 v c4 = 0))) ∨
          (v ∈ In1 ∧ Sch v ⊆ U ∧ hit6 v c4 = 0)) := fun hc4U => by
    obtain ⟨b, hb_gt⟩ := hno c4 hc4U
    have hle2 : ((A c4).filter fun v => sc c4 v ≤ b).card ≤ 2 := (clc (filter_subset _ _)).trans hAc4_le2
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl
    · left
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((A c4).filter fun v => sc c4 v ≤ 0).card)
      have hvA := (mf1 hv).1; have hsc0 := (mf1 hv).2; have hvP := (mf1 hvA).1
      have hle_need : (Sch v ∩ U).card ≤ need6 v := (clc inter_subset_left).trans (le_of_eq (hSch_card v hvP))
      rcases hneed_gt0 v hvP (hA_pos c4 v hvA) with hvs | hD0 | hO0 | hOQ1 | hIn1
      · exfalso; subst v
        have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
        dsimp only [sc, need6] at hsc0 hle_need; rw [if_pos rfl] at hsc0
        rw [if_neg hsno, if_pos rfl, hsq0] at hle_need
        have hd1 := hdT_le1 s hsP
        have hq1_n : q4 s ≠ 1 := by omega
        by_cases hd0 : dT s = 0
        · rw [if_pos hd0] at hsc0; rw [hd0] at hle_need; omega
        · rw [if_neg hd0, if_neg hq1_n] at hsc0
          have hds1' : dT s = 1 := by omega
          rw [hds1'] at hle_need; omega
      · exfalso
        have hd0 := (mf1 hD0).2; have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; omega
        dsimp only [sc, need6] at hsc0 hle_need; rw [if_pos rfl, if_pos hd0] at hsc0
        rw [if_neg hvnO, hd0] at hle_need; omega
      · have hvO := (mf1 hO0).1; have hvq0 := (mf1 hO0).2; have hvd1 := hOut_d1 v hvO
        dsimp only [sc, need6] at hsc0 hle_need; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)] at hsc0
        rw [if_pos hvO, hvq0] at hle_need
        have hsc3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq0]
        exact ⟨v, hO0, hvA, (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right, by omega⟩
      · exfalso
        exact disjoint_left.mp (hSch_disj v hvP) (mf1 hvA).2 (hforb_q1 v hvP (mf1 hOQ1).2)
      · exfalso
        have hvnes := (me1 (mf1 hIn1).1).1
        have hvno := (ms1 (mme (mf1 hIn1).1)).2
        have hvd1 := (mf1 hIn1).2.1; have hvq0 := (mf1 hIn1).2.2
        dsimp only [sc, need6] at hsc0 hle_need; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)] at hsc0
        rw [if_neg hvno, if_neg hvnes, hvd1, hvq0] at hle_need; omega
    · right
      have hAc2 : (A c4).card = 2 := by
        have hge2 : 2 ≤ (A c4).card := (by omega : 2 ≤ ((A c4).filter fun v => sc c4 v ≤ 1).card).trans (clc (filter_subset _ _))
        omega
      have hall1 : ∀ v ∈ A c4, sc c4 v ≤ 1 := fun v hv => by
        have heq : (A c4).filter (fun v => sc c4 v ≤ 1) = A c4 := escl (filter_subset _ _) (by omega)
        have hv' : v ∈ (A c4).filter fun v => sc c4 v ≤ 1 := heq.symm ▸ hv
        exact (mf1 hv').2
      have hclass : ∀ v ∈ A c4, v ≠ s ∧
          ((v ∈ D0 ∧ Sch v ⊆ U) ∨
           (v ∈ Out0 ∧ ((Sch v ⊆ U) ∨ ((Sch v ∩ U).card = 2 ∧ hit6 v c4 = 0))) ∨
           (v ∈ In1 ∧ Sch v ⊆ U ∧ hit6 v c4 = 0)) := fun v hv => by
        have hsc1 := hall1 v hv; have hvP := (mf1 hv).1
        have hle_need : (Sch v ∩ U).card ≤ need6 v := (clc inter_subset_left).trans (le_of_eq (hSch_card v hvP))
        rcases hneed_gt0 v hvP (hA_pos c4 v hv) with hvs | hD0 | hO0 | hOQ1 | hIn1
        · exfalso; subst v
          have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
          dsimp only [sc, need6] at hsc1 hle_need; rw [if_pos rfl] at hsc1
          rw [if_neg hsno, if_pos rfl, hsq0] at hle_need
          have hd1 := hdT_le1 s hsP
          have hq1_n : q4 s ≠ 1 := by omega
          by_cases hd0 : dT s = 0
          · rw [if_pos hd0] at hsc1; rw [hd0] at hle_need; omega
          · rw [if_neg hd0, if_neg hq1_n] at hsc1
            have hds1' : dT s = 1 := by omega
            rw [hds1'] at hle_need; omega
        · have hvnes := (me1 (mf1 hD0).1).1; have hd0 := (mf1 hD0).2
          have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; omega
          dsimp only [sc, need6] at hsc1 hle_need; rw [if_pos rfl, if_pos hd0] at hsc1
          rw [if_neg hvnO, if_neg hvnes, hd0] at hle_need
          have hqd := hq4_le_dT v hvP
          have h4 : (Sch v ∩ U).card = (Sch v).card := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg hvnes, hd0]; omega
          exact ⟨hvnes, Or.inl ⟨hD0, (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right⟩⟩
        · have hvO := (mf1 hO0).1; have hvq0 := (mf1 hO0).2
          have hvnes := (me1 (hOut_sub hvO)).1; have hvd1 := hOut_d1 v hvO
          dsimp only [sc, need6] at hsc1 hle_need; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)] at hsc1
          rw [if_pos hvO, hvq0] at hle_need
          refine ⟨hvnes, Or.inr (Or.inl ⟨hO0, ?_⟩)⟩
          by_cases h3 : (Sch v ∩ U).card = 3
          · left; have hsc3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq0]
            exact (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right
          · right; omega
        · exfalso
          exact disjoint_left.mp (hSch_disj v hvP) (mf1 hv).2 (hforb_q1 v hvP (mf1 hOQ1).2)
        · have hvnes := (me1 (mf1 hIn1).1).1
          have hvno := (ms1 (mme (mf1 hIn1).1)).2
          have hvd1 := (mf1 hIn1).2.1; have hvq0 := (mf1 hIn1).2.2
          dsimp only [sc, need6] at hsc1 hle_need; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)] at hsc1
          rw [if_neg hvno, if_neg hvnes, hvd1, hvq0] at hle_need
          have hsc2' : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
          exact ⟨hvnes, Or.inr (Or.inr ⟨hIn1, (escl (inter_subset_left (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_right, by omega⟩)⟩
      exact ⟨by dsimp only [load]; rw [if_pos rfl, hAc2], hAc2, fun hsA => (hclass s hsA).1 rfl, fun v hv => (hclass v hv).2⟩
  have hU5_sub_H8 : U5 ⊆ H8 := fun c hc => mf2 ⟨mem_univ c, (hU5_prop c hc).1⟩
  have hSch_s_disj_U5 : Disjoint (Sch s) U5 := disjoint_left.mpr fun c hcs hcU5 => (hU5_prop c hcU5).2.2.1 (mf2 ⟨hsP, hcs⟩)
  have hIn1_H8 : H8.card ≤ 4 → ∀ v ∈ In1, Sch v ⊆ H8 → (∀ c ∈ Sch v, hit6 v c = 0) →
      H8.card = 4 ∧ Hit1 v = H8 \ Sch v ∧ Disjoint (forb6 v) H8 := fun hH8_le4 v hvIn hSvH hhit0 => by
    have hvnes := (me1 (mf1 hvIn).1).1
    have hvno := (ms1 (mme (mf1 hvIn).1)).2
    have hvP := (ms1 (mme (mf1 hvIn).1)).1
    have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
    have hSv2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
    have hdj_SH : Disjoint (Sch v) (Hit1 v) := disjoint_left.mpr fun c hcS hcH => by
      have := hhit0 c hcS; have := (mf1 hcH).2; omega
    obtain ⟨c0, hc0S⟩ := card_pos.mp (by omega : 0 < (Sch v).card)
    have hHit_sub : Hit1 v ⊆ H8 := fun c' hc'H => by
      have h8 := (hupg v hvP hvnes hvd1 c0 hc0S (hhit0 c0 hc0S) c' hc'H (disjoint_right.mp hdj_SH hc'H)).1
      have hc08 := (mf1 (hSvH hc0S)).2; have hle8 := hload_le8 c'; change load c' ≤ 8 at hle8
      exact mf2 ⟨mem_univ c', by omega⟩
    have hHit_ge2 : 2 ≤ (Hit1 v).card := by have := hhit_lb v hvP hvd1; rw [hvq0] at this; exact this
    have hun_sub : Sch v ∪ Hit1 v ⊆ H8 := union_subset hSvH hHit_sub
    have h4_le : 4 ≤ (Sch v ∪ Hit1 v).card := by rw [cud hdj_SH]; omega
    have hH8_4 : H8.card = 4 := by have := clc hun_sub; omega
    have hun_eq : Sch v ∪ Hit1 v = H8 := escl hun_sub (by omega)
    have hHit_eq : Hit1 v = H8 \ Sch v := by
      rw [← hun_eq, union_sdiff_cancel_left hdj_SH]
    have hdj_FH : Disjoint (forb6 v) H8 := by
      rw [← hun_eq, disjoint_union_right]
      exact ⟨(hSch_disj v hvP).symm, disjoint_left.mpr fun c hcF hcH => hhit_nforb v c (mf1 hcH).2 hcF⟩
    exact ⟨hH8_4, hHit_eq, hdj_FH⟩
  have hIn1_clone : H8.card ≤ 4 → ∀ v1 ∈ In1, ∀ v2 ∈ In1, Sch v1 ⊆ H8 → Sch v2 ⊆ H8 →
      (∀ c ∈ Sch v1, hit6 v1 c = 0) → (∀ c ∈ Sch v2, hit6 v2 c = 0) → Sch v1 = Sch v2 :=
    fun hH8_le4 v1 hv1 v2 hv2 hS1H hS2H hh1 hh2 => by
      by_contra hne
      have hv1P := (ms1 (mme (mf1 hv1).1)).1
      have hv1nes := (me1 (mf1 hv1).1).1
      have hv1no := (ms1 (mme (mf1 hv1).1)).2
      have hv1d1 := (mf1 hv1).2.1; have hv1q0 := (mf1 hv1).2.2
      have hv2P := (ms1 (mme (mf1 hv2).1)).1
      have hv2nes := (me1 (mf1 hv2).1).1
      have hv2no := (ms1 (mme (mf1 hv2).1)).2
      have hv2d1 := (mf1 hv2).2.1; have hv2q0 := (mf1 hv2).2.2
      have hS1_2 : (Sch v1).card = 2 := by rw [hSch_card v1 hv1P]; dsimp only [need6]; rw [if_neg hv1no, if_neg hv1nes, hv1d1, hv1q0]
      have hS2_2 : (Sch v2).card = 2 := by rw [hSch_card v2 hv2P]; dsimp only [need6]; rw [if_neg hv2no, if_neg hv2nes, hv2d1, hv2q0]
      have hsub_not : ¬ (Sch v1 ⊆ Sch v2) := fun hs => hne (escl hs (by omega))
      obtain ⟨c1, hc1_1, hc1_n2⟩ := not_subset.mp hsub_not
      have hsub_not2 : ¬ (Sch v2 ⊆ Sch v1) := fun hs => hne (escl hs (by omega)).symm
      obtain ⟨c2, hc2_2, hc2_n1⟩ := not_subset.mp hsub_not2
      obtain ⟨_, hHit1, _⟩ := hIn1_H8 hH8_le4 v1 hv1 hS1H hh1
      obtain ⟨_, _, hdj2⟩ := hIn1_H8 hH8_le4 v2 hv2 hS2H hh2
      have hc2_Hit1 : c2 ∈ Hit1 v1 := hHit1.symm ▸ ms2 ⟨hS2H hc2_2, hc2_n1⟩
      have hc1_nF2 : c1 ∉ forb6 v2 := disjoint_right.mp hdj2 (hS1H hc1_1)
      have hpen_le := (hupg v1 hv1P hv1nes hv1d1 c1 hc1_1 (hh1 c1 hc1_1) c2 hc2_Hit1 hc2_n1).2
        v2 (mf2 ⟨hv2P, hc2_2⟩) (fun hm => hc1_n2 (mf1 hm).2) hc1_nF2
      have hpen2_c2 : pen v2 c2 = 1 := by dsimp only [pen]; rw [if_neg (by omega), if_neg hv2no, hh2 c2 hc2_2]
      have hpen2_c1 : pen v2 c1 ≤ 1 := by dsimp only [pen]; rw [if_neg (by omega), if_neg hv2no]; omega
      rw [if_neg hv1no] at hpen_le; omega
  by_cases hU1 : U.card = 1
  · obtain ⟨c, rfl⟩ := card_eq_one.mp hU1
    by_cases hc4 : c = c4
    · subst hc4
      rcases hc4_prop (mem_singleton_self c) with ⟨v0, hv0O, _, hsub, _⟩ | ⟨_, hAc2, _, hcl⟩
      · have hv0P := mme (hOut_sub (mf1 hv0O).1)
        have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos (mf1 hv0O).1, (mf1 hv0O).2]
        have := clc hsub; rw [card_singleton] at this; omega
      · obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < (A c).card)
        have hvP := (mf1 hvA).1
        rcases hcl v hvA with ⟨hD0, hsub⟩ | ⟨hO0, hsub | ⟨h2, _⟩⟩ | ⟨hIn1, hsub, _⟩
        · have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
          have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
          have h4 : (Sch v).card = 4 := by
            rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg (me1 (mf1 hD0).1).1, (mf1 hD0).2, hq0]
          have := clc hsub; rw [card_singleton] at this; omega
        · have h3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos (mf1 hO0).1, (mf1 hO0).2]
          have := clc hsub; rw [card_singleton] at this; omega
        · have := clc (inter_subset_right (s₁ := Sch v) (s₂ := {c})); rw [card_singleton] at this; omega
        · have h2 : (Sch v).card = 2 := by
            rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hIn1).1)).2,
              if_neg (me1 (mf1 hIn1).1).1, (mf1 hIn1).2.1, (mf1 hIn1).2.2]
          have := clc hsub; rw [card_singleton] at this; omega
    · have hcU5 : c ∈ U5 := me2 ⟨hc4, mem_singleton_self c⟩
      obtain ⟨_, hAc3, _, hcl⟩ := hU5_prop c hcU5
      have hsub_oq : A c ⊆ OutQ1 := fun v hv => by
        have hvP := (mf1 hv).1
        rcases (hcl v hv).2 with ⟨hD0, hsub⟩ | ⟨hO0, hsub | ⟨h2, _⟩⟩ | ⟨hIn1, hsub, _⟩ | ⟨hOQ1, _⟩
        · have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
          have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
          have h4 : (Sch v).card = 4 := by
            rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg (me1 (mf1 hD0).1).1, (mf1 hD0).2, hq0]
          have := clc hsub; rw [card_singleton] at this; omega
        · have h3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos (mf1 hO0).1, (mf1 hO0).2]
          have := clc hsub; rw [card_singleton] at this; omega
        · have := clc (inter_subset_right (s₁ := Sch v) (s₂ := {c})); rw [card_singleton] at this; omega
        · have h2 : (Sch v).card = 2 := by
            rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hIn1).1)).2,
              if_neg (me1 (mf1 hIn1).1).1, (mf1 hIn1).2.1, (mf1 hIn1).2.2]
          have := clc hsub; rw [card_singleton] at this; omega
        · exact hOQ1
      have hle := clc hsub_oq; omega
  have hU_ge2 : 2 ≤ U.card := by have := card_pos.mpr hUne; omega
  have hU_le6 : U.card ≤ 6 := (clc (subset_univ U)).trans (by rw [card_univ, Fintype.card_fin])
  have hU5_card : U5.card = U.card - if c4 ∈ U then 1 else 0 := by
    dsimp only [U5]; split_ifs with h
    · rw [cem h]
    · rw [erase_eq_of_notMem h]; omega
  by_cases hU5_5 : U5.card = 5
  ·
    have hU5_eq : U5 = univ.erase c4 := escl (erase_subset_erase c4 (subset_univ U))
      (by rw [cem (mem_univ c4), card_univ, Fintype.card_fin]; omega)
    have hs_ge1 : 1 ≤ (Sch s).card := by
      have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
      rw [hSch_card s hsP]; dsimp only [need6]; rw [if_neg hsno, if_pos rfl, hsq0]
      have := hdT_le1 s hsP; omega
    obtain ⟨cs, hcs⟩ := card_pos.mp hs_ge1
    have hcs4 : cs = c4 := by
      by_contra hne; exact disjoint_left.mp hSch_s_disj_U5 hcs (hU5_eq.symm ▸ me2 ⟨hne, mem_univ cs⟩)
    have hsA4 : s ∈ A c4 := mf2 ⟨hsP, hcs4 ▸ hcs⟩
    have hc4_ge7 : 7 ≤ load c4 := by
      have h1 : 1 ≤ (A c4).card := card_pos.mpr ⟨s, hsA4⟩
      dsimp only [load]; rw [if_pos rfl]; omega
    have hsum_U5 : ∑ c ∈ U5, load c = 40 := by
      calc ∑ c ∈ U5, load c = ∑ _c ∈ U5, 8 := sum_congr rfl fun c hc => (hU5_prop c hc).1
        _ = 40 := by rw [sum_const, hU5_5, smul_eq_mul]
    rw [← add_sum_erase univ load (mem_univ c4), ← hU5_eq, hsum_U5] at hsum_load
    omega
  have hU5_le4 : U5.card ≤ 4 := by
    have hle5 : U5.card ≤ 5 := (clc (erase_subset_erase c4 (subset_univ U))).trans
      (by rw [cem (mem_univ c4), card_univ, Fintype.card_fin])
    omega
  have hH8_sum_bd : ∀ S : Finset (Fin 6), S ⊆ H8 →
      8 * S.card + 5 * (6 - S.card) + (if c4 ∈ S then 0 else 1) ≤ 31 + ∑ v ∈ P, need6 v := fun S hSH => by
    have h1 : ∑ c ∈ S, load c = 8 * S.card := by
      calc ∑ c ∈ S, load c = ∑ _c ∈ S, 8 := sum_congr rfl fun c hc => (mf1 (hSH hc)).2
        _ = 8 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : 5 * (univ \ S).card + (if c4 ∈ S then 0 else 1) ≤ ∑ c ∈ univ \ S, load c := by
      have hpt : ∀ c ∈ univ \ S, 5 + (if c = c4 then 1 else 0) ≤ load c := fun c _ => by
        dsimp only [load]; split_ifs <;> omega
      have hs := sum_le_sum hpt; rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hs
      have hite : ∑ c ∈ univ \ S, (if c = c4 then 1 else 0) = if c4 ∈ S then 0 else 1 := by
        rw [sum_ite_eq' (univ \ S) c4]; by_cases h : c4 ∈ S <;> simp [h]
      rw [hite] at hs; exact hs
    have hsp := sum_union (disjoint_sdiff_self_right : Disjoint S (univ \ S)) (f := load)
    rw [union_sdiff_of_subset (subset_univ S), hsum_load, h1] at hsp
    have hcs : (univ \ S).card = 6 - S.card := by
      rw [css (subset_univ S), card_univ, Fintype.card_fin]
    rw [hcs] at h2; omega
  have hIn1_Out0_le5 : In1.card + Out0.card ≤ 5 := by
    have hdj : Disjoint In1 Out0 := disjoint_left.mpr fun v h1 h2 =>
      (ms1 (mme (mf1 h1).1)).2 (mf1 h2).1
    have hun_sub : In1 ∪ Out0 ⊆ (P.erase s).filter fun v => q4 v = 0 := union_subset
      (fun v hv => mf2 ⟨me2 ⟨(me1 (mf1 hv).1).1,
        (ms1 (mme (mf1 hv).1)).1⟩, (mf1 hv).2.2⟩)
      (fun v hv => mf2 ⟨hOut_sub (mf1 hv).1, (mf1 hv).2⟩)
    rw [← cud hdj]
    by_cases hP7 : P.card = 7
    · obtain ⟨_, hsq1⟩ := hP7_bd hP7
      have hq_ex : ∃ vq ∈ P.erase s, q4 vq = 1 := by
        by_contra hnoq; push Not at hnoq
        have h0 : ∑ v ∈ P, q4 v = 0 := sum_eq_zero fun v hv => by
          by_cases hvs : v = s
          · exact hvs ▸ hsq0
          · have h1 := hq4_le_dT v hv; have h2 := hdT_le1 v hv; have hne := hnoq v (me2 ⟨hvs, hv⟩); omega
        omega
      obtain ⟨vq, hvq, hvq1⟩ := hq_ex
      have hsub2 : In1 ∪ Out0 ⊆ (P.erase s).erase vq := fun v hv =>
        me2 ⟨fun e => by have := (mf1 (hun_sub hv)).2; rw [e] at this; omega, (mf1 (hun_sub hv)).1⟩
      exact (clc hsub2).trans (by rw [cem hvq, cem hsP, hP7])
    · exact (clc (hun_sub.trans (filter_subset _ _))).trans (by rw [cem hsP]; omega)
  by_cases hds0 : dT s = 0
  · have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
    have hSch_s_3 : (Sch s).card = 3 := by rw [hSch_card s hsP]; dsimp only [need6]; rw [if_neg hsno, if_pos rfl, hds0, hsq0]
    have hforb_s_1 : (forb6 s).card = 1 := hforb_d0 s hsP hds0
    have hP_le6 : P.card ≤ 6 := by
      by_contra hgt; have hP7 : P.card = 7 := by omega
      obtain ⟨hsd7, _⟩ := hP7_bd hP7
      have hle6 : ∑ v ∈ P, dT v ≤ 6 := by
        rw [← add_sum_erase P dT hsP, hds0, zero_add]
        calc ∑ v ∈ P.erase s, dT v ≤ ∑ _v ∈ P.erase s, 1 := sum_le_sum fun v hv => hdT_le1 v (mme hv)
          _ = 6 := by rw [sum_const, cem hsP, hP7, smul_eq_mul, mul_one]
      omega
    have hU5_le3 : U5.card ≤ 3 := by
      have hsub : Sch s ⊆ univ \ U5 := fun c hc => ms2 ⟨mem_univ c, disjoint_left.mp hSch_s_disj_U5 hc⟩
      have hle := clc hsub; rw [css (subset_univ U5), card_univ, Fintype.card_fin, hSch_s_3] at hle; omega
    by_cases hU5_3 : U5.card = 3
    ·
      have hSch_s_eq : Sch s = univ \ U5 := escl
        (fun c hc => ms2 ⟨mem_univ c, disjoint_left.mp hSch_s_disj_U5 hc⟩)
        (by rw [css (subset_univ U5), card_univ, Fintype.card_fin, hU5_3, hSch_s_3])
      have hsA4 : s ∈ A c4 := mf2 ⟨hsP, hSch_s_eq.symm ▸ ms2 ⟨mem_univ c4, notMem_erase c4 U⟩⟩
      by_cases hc4U : c4 ∈ U
      ·
        rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, hv0U, _⟩ | ⟨_, _, hsn4, _⟩
        · have hv0O := (mf1 hv0O0).1; have hv0q0 := (mf1 hv0O0).2
          have hv0P := mme (hOut_sub hv0O); have hv0nes := (me1 (hOut_sub hv0O)).1
          have hAc4_eq : A c4 = {s, v0} := (escl
            (insert_subset hsA4 (singleton_subset_iff.mpr hv0A4)) (by rw [card_pair hv0nes.symm]; exact hAc4_le2)).symm
          have hload_c4 : load c4 = 8 := by dsimp only [load]; rw [if_pos rfl, hAc4_eq, card_pair hv0nes.symm]
          have hno_D0 : ∀ c ∈ U5, ∀ v ∈ A c, v ∉ D0 := fun c hcU5 v hvA hD0 => by
            rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · have hvP := (mf1 hvA).1; have hvnes := (me1 (mf1 hD0).1).1
              have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
              have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
              have h4 : (Sch v).card = 4 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg hvnes, (mf1 hD0).2, hq0]
              have hU4 : U.card = 4 := by rw [if_pos hc4U] at hU5_card; omega
              have heqU : Sch v = U := escl hsub (by omega)
              have hvA4 : v ∈ A c4 := mf2 ⟨hvP, heqU.symm ▸ hc4U⟩
              rw [hAc4_eq] at hvA4
              rcases mem_insert.mp hvA4 with rfl | h2; exact hvnes rfl; exact hvnO ((mg1 h2) ▸ hv0O)
            · exact (by have := hOut_d1 v (mf1 hO).1; have := (mf1 hD0).2; omega : False)
            · exact (by have := (mf1 hI).2.1; have := (mf1 hD0).2; omega : False)
            · exact (by have := hOut_d1 v (mf1 hQ).1; have := (mf1 hD0).2; omega : False)
          have hIn1_U5 : ∀ c ∈ U5, ∀ v ∈ A c, v ∈ In1 → Sch v ⊆ U5 := fun c hcU5 v hvA hIn => by
            have hsub : Sch v ⊆ U := by
              rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
              · exact absurd hD (hno_D0 c hcU5 v hvA)
              · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hIn).1)).2
              · exact hs
              · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hIn).1)).2
            intro x hx; refine me2 ⟨fun e => ?_, hsub hx⟩
            have hvA4 : v ∈ A c4 := mf2 ⟨(mf1 hvA).1, e ▸ hx⟩
            rw [hAc4_eq] at hvA4
            rcases mem_insert.mp hvA4 with rfl | h2
            · exact (me1 (mf1 hIn).1).1 rfl
            · exact (ms1 (mme (mf1 hIn).1)).2 ((mg1 h2) ▸ hv0O)
          let InU := In1.filter fun v => (Sch v ∩ U5).Nonempty
          have hInU_sub_U5 : ∀ v ∈ InU, Sch v ⊆ U5 := fun v hv => by
            obtain ⟨c, hc⟩ := (mf1 hv).2
            exact hIn1_U5 c (mi1 hc).2 v (mf2 ⟨(ms1 (mme (mf1 (mf1 hv).1).1)).1, (mi1 hc).1⟩) (mf1 hv).1
          have hv0_U5_2 : (Sch v0 ∩ U5).card = 2 := by
            have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0]
            have heq : Sch v0 ∩ U5 = (Sch v0).erase c4 := by
              ext x; simp only [U5, mem_inter, mem_erase]; exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b, hv0U a⟩⟩
            rw [heq, cem (mf1 hv0A4).2, h3]
          have h9_eq : 9 = 2 + 2 * InU.card + (OutQ1.filter fun v => (Sch v ∩ U5).Nonempty).card := by
            have hsum9 : ∑ c ∈ U5, (A c).card = 9 := by
              calc ∑ c ∈ U5, (A c).card = ∑ _c ∈ U5, 3 := sum_congr rfl fun c hc => (hU5_prop c hc).2.1
                _ = 9 := by rw [sum_const, hU5_3, smul_eq_mul]
            have hswap : ∑ c ∈ U5, (A c).card = ∑ v ∈ P, (Sch v ∩ U5).card := by
              calc ∑ c ∈ U5, (A c).card = ∑ c ∈ U5, ∑ v ∈ P, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by dsimp only [A]; rw [card_filter]
                _ = ∑ v ∈ P, ∑ c ∈ U5, if c ∈ Sch v then 1 else 0 := sum_comm
                _ = ∑ v ∈ P, (Sch v ∩ U5).card := sum_congr rfl fun v _ => by
                    rw [← card_filter]; congr 1; ext c; simp [and_comm]
            have hOut0_eq : Out0 = {v0} := eq_singleton_iff_unique_mem.mpr ⟨hv0O0, fun x hx => by
              by_contra hne; have hc := clc (insert_subset hv0O0 (singleton_subset_iff.mpr hx))
              rw [card_pair (Ne.symm hne)] at hc; omega⟩
            have hsp : ∑ v ∈ P, (Sch v ∩ U5).card = (Sch v0 ∩ U5).card + ∑ v ∈ InU, (Sch v ∩ U5).card +
                ∑ v ∈ OutQ1.filter (fun v => (Sch v ∩ U5).Nonempty), (Sch v ∩ U5).card := by
              let S1 := ({v0} : Finset (Fin 13)) ∪ InU ∪ OutQ1.filter (fun v => (Sch v ∩ U5).Nonempty)
              have hS1_sub : S1 ⊆ P := union_subset (union_subset (singleton_subset_iff.mpr hv0P)
                (fun v hv => (ms1 (mme (mf1 (mf1 hv).1).1)).1))
                (fun v hv => mme (hOut_sub (mf1 (mf1 hv).1).1))
              have hrest0 : ∀ v ∈ P, v ∉ S1 → (Sch v ∩ U5).card = 0 := fun v hvP hnot => by
                by_contra hpos; obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (Sch v ∩ U5).card)
                have hvA : v ∈ A c := mf2 ⟨hvP, (mi1 hc).1⟩
                have hcU5 := (mi1 hc).2
                rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO0, _⟩ | ⟨hIn, _, _⟩ | ⟨hOQ1, _⟩⟩
                · exact hno_D0 c hcU5 v hvA hD
                · rw [hOut0_eq] at hO0; exact hnot (mem_union_left _ (mem_union_left _ hO0))
                · exact hnot (mem_union_left _ (mem_union_right _ (mf2 ⟨hIn, c, hc⟩)))
                · exact hnot (mem_union_right _ (mf2 ⟨hOQ1, c, hc⟩))
              rw [← sum_subset hS1_sub hrest0]
              have hdj1 : Disjoint ({v0} : Finset (Fin 13)) InU := disjoint_singleton_left.mpr fun hm =>
                (ms1 (mme (mf1 (mf1 hm).1).1)).2 hv0O
              have hdj2 : Disjoint (({v0} : Finset (Fin 13)) ∪ InU) (OutQ1.filter fun v => (Sch v ∩ U5).Nonempty) :=
                disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr fun hm => by have := (mf1 (mf1 hm).1).2; omega,
                  disjoint_left.mpr fun v h1 h2 => (ms1 (mme (mf1 (mf1 h1).1).1)).2 (mf1 (mf1 h2).1).1⟩
              rw [sum_union hdj2, sum_union hdj1, sum_singleton]
            have hInU_sum : ∑ v ∈ InU, (Sch v ∩ U5).card = 2 * InU.card := by
              calc ∑ v ∈ InU, (Sch v ∩ U5).card = ∑ _v ∈ InU, 2 := sum_congr rfl fun v hv => by
                    rw [inter_eq_left.mpr (hInU_sub_U5 v hv)]
                    have hIn := (mf1 hv).1
                    have hvP := (ms1 (mme (mf1 hIn).1)).1
                    rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hIn).1)).2,
                      if_neg (me1 (mf1 hIn).1).1, (mf1 hIn).2.1, (mf1 hIn).2.2]
                _ = 2 * InU.card := by rw [sum_const, smul_eq_mul, mul_comm]
            have hOQ_sum : ∑ v ∈ OutQ1.filter (fun v => (Sch v ∩ U5).Nonempty), (Sch v ∩ U5).card =
                (OutQ1.filter fun v => (Sch v ∩ U5).Nonempty).card := by
              calc _ = ∑ _v ∈ OutQ1.filter (fun v => (Sch v ∩ U5).Nonempty), 1 := sum_congr rfl fun v hv => by
                    have hOQ := (mf1 hv).1; have hvO := (mf1 hOQ).1; have hvq1 := (mf1 hOQ).2
                    have hvP := mme (hOut_sub hvO)
                    have h1 : (Sch v).card = 1 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq1]
                    have hge1 := card_pos.mpr (mf1 hv).2
                    have hle1 := (clc (inter_subset_left (s₁ := Sch v) (s₂ := U5))).trans (le_of_eq h1); omega
                _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
            rw [hswap, hsp, hv0_U5_2, hInU_sum, hOQ_sum] at hsum9; omega
          have hOQ_le1 : OutQ1.card ≤ 1 := by
            have h1 : 1 ≤ Out0.card := card_pos.mpr ⟨v0, hv0O0⟩; omega
          have hOQU_1 : (OutQ1.filter fun v => (Sch v ∩ U5).Nonempty).card = 1 := by
            have := clc (filter_subset (fun v => (Sch v ∩ U5).Nonempty) OutQ1); omega
          have hInU_3 : InU.card = 3 := by omega
          obtain ⟨voq, hvoq⟩ := card_pos.mp (by omega : 0 < (OutQ1.filter fun v => (Sch v ∩ U5).Nonempty).card)
          have hvoqQ := (mf1 hvoq).1; have hvoqO := (mf1 hvoqQ).1; have hvoq1 := (mf1 hvoqQ).2
          have hvoqP := mme (hOut_sub hvoqO)
          obtain ⟨coq, hcoq⟩ := (mf1 hvoq).2
          have hcoqS := (mi1 hcoq).1; have hcoqU5 := (mi1 hcoq).2
          have hP_eq : P = ({s, v0, voq} : Finset (Fin 13)) ∪ InU := by
            have hsub : ({s, v0, voq} : Finset (Fin 13)) ∪ InU ⊆ P := union_subset
              (insert_subset hsP (insert_subset hv0P (singleton_subset_iff.mpr hvoqP)))
              (fun v hv => (ms1 (mme (mf1 (mf1 hv).1).1)).1)
            have hvoq_nes : voq ≠ s := (me1 (hOut_sub hvoqO)).1
            have hvoq_nev0 : voq ≠ v0 := fun e => by rw [e] at hvoq1; omega
            have h3 : ({s, v0, voq} : Finset (Fin 13)).card = 3 := by
              rw [cin (by simp [hv0nes.symm, hvoq_nes.symm]), card_pair hvoq_nev0.symm]
            have hdj : Disjoint ({s, v0, voq} : Finset (Fin 13)) InU := disjoint_left.mpr fun v h1 h2 => by
              have hIn := (mf1 h2).1
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl | rfl
              · exact (me1 (mf1 hIn).1).1 rfl
              · exact (ms1 (mme (mf1 hIn).1)).2 hv0O
              · exact (ms1 (mme (mf1 hIn).1)).2 hvoqO
            exact (escl hsub (by rw [cud hdj, h3, hInU_3]; omega)).symm
          have hload_out_6 : ∀ c ∉ U, load c = 6 := fun c hcnotU => by
            have hcne4 : c ≠ c4 := fun e => hcnotU (e ▸ hc4U)
            have hAc_sub : A c ⊆ {s} := fun v hv => by
              have hvP := (mf1 hv).1; have hvc := (mf1 hv).2
              rw [hP_eq] at hvP
              rcases mu1 hvP with h3 | hIn
              · simp only [mem_insert, mem_singleton] at h3
                rcases h3 with h1' | h2' | h3'
                · exact h1' ▸ mem_singleton_self _
                · exact absurd (hv0U (h2' ▸ hvc)) hcnotU
                · have h1 : (Sch voq).card = 1 := by rw [hSch_card voq hvoqP]; dsimp only [need6]; rw [if_pos hvoqO, hvoq1]
                  have heq : Sch voq = {coq} := eq_singleton_iff_unique_mem.mpr ⟨hcoqS, fun x hx => by
                    by_contra hne; have hc := clc (insert_subset hcoqS (singleton_subset_iff.mpr hx)); rw [card_pair (Ne.symm hne)] at hc; omega⟩
                  have heqc : c = coq := mg1 (heq ▸ (h3' ▸ hvc))
                  exact absurd (mme (heqc ▸ hcoqU5)) hcnotU
              · exact absurd (mme (hInU_sub_U5 v hIn hvc)) hcnotU
            have hs_in : s ∈ A c := mf2 ⟨hsP, hSch_s_eq.symm ▸ ms2 ⟨mem_univ c, fun h => hcnotU (mme h)⟩⟩
            have hAc1 : (A c).card = 1 := by
              have hle := clc hAc_sub; rw [card_singleton] at hle
              have hge := card_pos.mpr ⟨s, hs_in⟩; omega
            dsimp only [load]; rw [if_neg hcne4, hAc1]
          have hU4 : U.card = 4 := by rw [if_pos hc4U] at hU5_card; omega
          have hcomp2 : (univ \ U).card = 2 := by rw [css (subset_univ U), card_univ, Fintype.card_fin, hU4]
          have hsub_forb : insert c4 (univ \ U) ⊆ forb6 voq := insert_subset (hforb_q1 voq hvoqP hvoq1) fun c hc => by
            have hcnotU := (ms1 hc).2
            have h1 : (Sch voq).card = 1 := by rw [hSch_card voq hvoqP]; dsimp only [need6]; rw [if_pos hvoqO, hvoq1]
            have hc_nS : c ∉ Sch voq := fun hm => by
              have heq : Sch voq = {coq} := eq_singleton_iff_unique_mem.mpr ⟨hcoqS, fun x hx => by
                by_contra hne; have hc := clc (insert_subset hcoqS (singleton_subset_iff.mpr hx)); rw [card_pair (Ne.symm hne)] at hc; omega⟩
              exact hcnotU (mme ((mg1 (heq ▸ hm)) ▸ hcoqU5))
            exact hforb_of_lo voq hvoqP coq hcoqS (hU5_prop coq hcoqU5).1 c (by rw [hload_out_6 c hcnotU]) hc_nS
          have hle := clc hsub_forb
          rw [cin (fun hm => (ms1 hm).2 hc4U), hcomp2] at hle
          have := hforb_d1 voq hvoqP (hOut_d1 voq hvoqO); omega
        · exact hsn4 hsA4
      ·
        have hU_eq_U5 : U = U5 := by dsimp only [U5]; rw [erase_eq_of_notMem hc4U]
        obtain ⟨c, hc⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U5 (forb6 s)
          have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := forb6 s))).trans (le_of_eq hforb_s_1)
          omega : 0 < (U5 \ forb6 s).card)
        have hcU5 := (ms1 hc).1; have hcnFs := (ms1 hc).2
        have hex_In1 : ∃ v ∈ A c, v ∈ In1 := by
          by_contra hnoI; push Not at hnoI
          have hsub_O0 : A c ⊆ Out0 := fun v hv => by
            have hvP := (mf1 hv).1
            rcases (hU5_prop c hcU5).2.2.2 v hv with ⟨_, ⟨hD0, hsub⟩ | ⟨hO0, _⟩ | ⟨hIn, _, _⟩ | ⟨hOQ1, hh0⟩⟩
            · exfalso
              have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
              have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
              have h4 : (Sch v).card = 4 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg (me1 (mf1 hD0).1).1, (mf1 hD0).2, hq0]
              have := clc hsub; rw [hU_eq_U5, hU5_3] at this; omega
            · exact hO0
            · exact absurd hIn (hnoI v hv)
            · exfalso
              have hvO := (mf1 hOQ1).1; have hvq1 := (mf1 hOQ1).2
              have hvnes := (me1 (hOut_sub hvO)).1; have hvd1 := hOut_d1 v hvO
              have hsubH : Hit1 v ⊆ U5.erase c := fun x hx => by
                have hxne : x ≠ c := fun e => by have := (mf1 hx).2; rw [e, hh0] at this; omega
                have hxnS : x ∉ Sch v := fun hm => by
                  have h1 : (Sch v).card = 1 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq1]
                  have hc2 := clc (insert_subset (mf1 hv).2 (singleton_subset_iff.mpr hm)); rw [card_pair hxne.symm, h1] at hc2; omega
                refine me2 ⟨hxne, ?_⟩
                by_contra hxnU5
                have hxs : x ∈ Sch s := hSch_s_eq.symm ▸ ms2 ⟨mem_univ x, hxnU5⟩
                have hpen := (hupg v hvP hvnes hvd1 c (mf1 hv).2 hh0 x hx hxnS).2 s
                  (mf2 ⟨hsP, hxs⟩) (hU5_prop c hcU5).2.2.1 hcnFs
                simp only [pen, if_pos (Or.inl rfl), if_pos hvO] at hpen; omega
              have hle := clc hsubH; rw [cem hcU5, hU5_3] at hle
              have h3 := hhit_lb v hvP hvd1; rw [hvq1] at h3; omega
          have hle := (clc hsub_O0).trans hoq0_le1; have := (hU5_prop c hcU5).2.1; omega
        obtain ⟨v, hvA, hvIn⟩ := hex_In1
        have hvP := (mf1 hvA).1; have hvnes := (me1 (mf1 hvIn).1).1
        have hvno := (ms1 (mme (mf1 hvIn).1)).2
        have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
        have hSv_sub : Sch v ⊆ U5 := by
          rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, _⟩ | ⟨hQ, _⟩⟩
          · exact absurd (mf1 hD).2 (by omega)
          · exact absurd (mf1 hO).1 hvno
          · exact hU_eq_U5 ▸ hsub
          · exact absurd (mf1 hQ).1 hvno
        have hhh0 : ∀ x ∈ Sch v, hit6 v x = 0 := fun x hx => by
          rcases (hU5_prop x (hSv_sub hx)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
          · exact absurd (mf1 hD).2 (by omega)
          · exact absurd (mf1 hO).1 hvno
          · exact hh
          · exact absurd (mf1 hQ).1 hvno
        have hHit_sub : Hit1 v ⊆ U5 \ Sch v := fun x hx => by
          have hxnS : x ∉ Sch v := fun hm => by have := hhh0 x hm; have := (mf1 hx).2; omega
          refine ms2 ⟨?_, hxnS⟩
          by_contra hxnU5
          have hxs : x ∈ Sch s := hSch_s_eq.symm ▸ ms2 ⟨mem_univ x, hxnU5⟩
          have hpen := (hupg v hvP hvnes hvd1 c (mf1 hvA).2 (hhh0 c (mf1 hvA).2) x hx hxnS).2 s
            (mf2 ⟨hsP, hxs⟩) (hU5_prop c hcU5).2.2.1 hcnFs
          simp only [pen, if_pos (Or.inl rfl), if_neg hvno] at hpen; omega
        have hle := clc hHit_sub
        have hSv2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
        rw [css hSv_sub, hU5_3, hSv2] at hle
        have h2 := hhit_lb v hvP hvd1; rw [hvq0] at h2; omega
    ·
      have hU_le3 : U.card ≤ 3 := by by_cases h : c4 ∈ U <;> simp [h] at hU5_card <;> omega
      by_cases hU5_1 : U5.card = 1
      ·
        have hc4U : c4 ∈ U := by by_contra h; rw [if_neg h] at hU5_card; omega
        have hU2 : U.card = 2 := by rw [if_pos hc4U] at hU5_card; omega
        obtain ⟨c1, hU5_eq⟩ := card_eq_one.mp hU5_1
        have hc1U5 : c1 ∈ U5 := hU5_eq.symm ▸ mem_singleton_self c1
        have hc1ne4 := (me1 hc1U5).1
        have hU_eq : U = {c1, c4} := by
          have : U = insert c4 U5 := (insert_erase hc4U).symm
          rw [this, hU5_eq, pair_comm]
        rcases hc4_prop hc4U with ⟨v0, hv0O0, _, hsub, _⟩ | ⟨_, hAc4_2, hsn4, hcl4⟩
        · have hv0P := mme (hOut_sub (mf1 hv0O0).1)
          have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos (mf1 hv0O0).1, (mf1 hv0O0).2]
          have := clc hsub; omega
        ·
          have hU_disj_s : Disjoint U (Sch s) := disjoint_left.mpr fun c hcU hcs => by
            rw [hU_eq] at hcU; rcases mem_insert.mp hcU with rfl | h2
            · exact disjoint_left.mp hSch_s_disj_U5 hcs hc1U5
            · exact hsn4 (mf2 ⟨hsP, (mg1 h2) ▸ hcs⟩)
          obtain ⟨cg, hcg⟩ := card_pos.mp (by
            have hsd := card_sdiff_add_card_inter U (forb6 s)
            have hi := (clc (inter_subset_right (s₁ := U) (s₂ := forb6 s))).trans (le_of_eq hforb_s_1)
            omega : 0 < (U \ forb6 s).card)
          have hcgU := (ms1 hcg).1; have hcg_nFs := (ms1 hcg).2
          have hex_v : ∃ v ∈ A c4, v ∈ In1 := by
            by_contra hnoI; push Not at hnoI
            have hsub : A c4 ⊆ Out0 := fun v hv => by
              have hvP := (mf1 hv).1
              rcases hcl4 v hv with ⟨hD0, hsub'⟩ | ⟨hO0, _⟩ | ⟨hIn, _, _⟩
              · exfalso
                have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
                have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
                have h4 : (Sch v).card = 4 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg (me1 (mf1 hD0).1).1, (mf1 hD0).2, hq0]
                have := clc hsub'; omega
              · exact hO0
              · exact absurd hIn (hnoI v hv)
            have := (clc hsub).trans hoq0_le1; omega
          obtain ⟨v, hvA4, hvIn⟩ := hex_v
          have hvP := (mf1 hvA4).1; have hvnes := (me1 (mf1 hvIn).1).1
          have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
          have hv_prop : Sch v = U ∧ hit6 v c1 = 0 ∧ hit6 v c4 = 0 ∧ 2 ≤ (Hit1 v).card := by
            rcases hcl4 v hvA4 with ⟨hD0, _⟩ | ⟨hO0, _⟩ | ⟨_, hsub, hh4⟩
            · have := (mf1 hD0).2; omega
            · exact absurd (mf1 hO0).1 hvno
            · have h2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
              have hSv_eq : Sch v = U := escl hsub (by omega)
              have hh1 : hit6 v c1 = 0 := by
                rcases (hU5_prop c1 hc1U5).2.2.2 v (mf2 ⟨hvP, hSv_eq.symm ▸ (hU_eq.symm ▸ mem_insert_self c1 {c4})⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
                · have := (mf1 hD).2; omega
                · exact absurd (mf1 hO).1 hvno
                · exact hh
                · exact absurd (mf1 hQ).1 hvno
              have hlb := hhit_lb v hvP hvd1; rw [hvq0] at hlb
              exact ⟨hSv_eq, hh1, hh4, hlb⟩
          obtain ⟨hSv_eq, hh1, hh4, hlb2⟩ := hv_prop
          have hhhg : hit6 v cg = 0 := by rw [hU_eq] at hcgU; rcases mem_insert.mp hcgU with rfl | h2; exact hh1; exact (mg1 h2) ▸ hh4
          have hcg_nAs : s ∉ A cg := fun hm => disjoint_left.mp hU_disj_s hcgU (mf1 hm).2
          have hHit_sub : Hit1 v ⊆ univ \ (U ∪ Sch s) := fun x hx => by
            refine ms2 ⟨mem_univ x, fun hmem => ?_⟩
            rcases mu1 hmem with hxU | hxs
            · rw [hU_eq] at hxU; rcases mem_insert.mp hxU with rfl | h2
              · have := (mf1 hx).2; omega
              · have := (mf1 hx).2; rw [mg1 h2] at this; omega
            · have hxnS : x ∉ Sch v := fun hm => disjoint_left.mp hU_disj_s (hSv_eq ▸ hm) hxs
              have hpen := (hupg v hvP hvnes hvd1 cg (hSv_eq.symm ▸ hcgU) hhhg x hx hxnS).2 s (mf2 ⟨hsP, hxs⟩) hcg_nAs hcg_nFs
              simp only [pen, if_pos (Or.inl rfl), if_neg hvno] at hpen; omega
          have hle := clc hHit_sub
          rw [css (subset_univ _), card_univ, Fintype.card_fin, cud hU_disj_s, hU2, hSch_s_3] at hle
          omega
      ·
        have hU5_2 : U5.card = 2 := by
          have : 0 < U5.card := by by_contra h0; by_cases h : c4 ∈ U <;> simp [h] at hU5_card <;> omega
          omega
        obtain ⟨c1, hc1⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U5 (forb6 s)
          have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := forb6 s))).trans (le_of_eq hforb_s_1)
          omega : 0 < (U5 \ forb6 s).card)
        have hc1U5 := (ms1 hc1).1; have hc1_nFs := (ms1 hc1).2
        have hno_D0_U : ∀ v ∈ A c1, v ∉ D0 := fun v hv hD0 => by
          rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
          · have hvP := (mf1 hv).1
            have hvnO : v ∉ Out := fun ho => by have := hOut_d1 v ho; have := (mf1 hD0).2; omega
            have hq0 : q4 v = 0 := by have := hq4_le_dT v hvP; have := (mf1 hD0).2; omega
            have h4 : (Sch v).card = 4 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvnO, if_neg (me1 (mf1 hD0).1).1, (mf1 hD0).2, hq0]
            have := clc hsub; omega
          · have := hOut_d1 v (mf1 hO).1; have := (mf1 hD0).2; omega
          · have := (mf1 hI).2.1; have := (mf1 hD0).2; omega
          · have := hOut_d1 v (mf1 hQ).1; have := (mf1 hD0).2; omega
        have hno_OQ1_c1 : ∀ v ∈ A c1, v ∉ OutQ1 := fun v hv hOQ1 => by
          have hvP := (mf1 hv).1; have hvO := (mf1 hOQ1).1; have hvq1 := (mf1 hOQ1).2
          have hvnes := (me1 (hOut_sub hvO)).1; have hvd1 := hOut_d1 v hvO
          have hh0 : hit6 v c1 = 0 := by
            rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨_, hh⟩⟩
            · exact absurd hD (hno_D0_U v hv)
            · have := (mf1 hO).2; omega
            · exact absurd hvO (ms1 (mme (mf1 hI).1)).2
            · exact hh
          have hsubH : Hit1 v ⊆ univ \ insert c1 (Sch s) := fun x hx => by
            have hxne : x ≠ c1 := fun e => by have := (mf1 hx).2; rw [e, hh0] at this; omega
            have hxnS : x ∉ Sch v := fun hm => by
              have h1 : (Sch v).card = 1 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq1]
              have hc2 := clc (insert_subset (mf1 hv).2 (singleton_subset_iff.mpr hm)); rw [card_pair hxne.symm, h1] at hc2; omega
            refine ms2 ⟨mem_univ x, fun hm => ?_⟩
            rcases mem_insert.mp hm with rfl | hxs
            · exact hxne rfl
            · have hpen := (hupg v hvP hvnes hvd1 c1 (mf1 hv).2 hh0 x hx hxnS).2 s
                (mf2 ⟨hsP, hxs⟩) (hU5_prop c1 hc1U5).2.2.1 hc1_nFs
              simp only [pen, if_pos (Or.inl rfl), if_pos hvO] at hpen; omega
          have hle := clc hsubH
          rw [css (subset_univ _), card_univ, Fintype.card_fin,
            cin (disjoint_right.mp hSch_s_disj_U5 hc1U5), hSch_s_3] at hle
          have h3 := hhit_lb v hvP hvd1; rw [hvq1] at h3; omega
        have hIn1_c1_ge2 : 2 ≤ (A c1 ∩ In1).card := by
          have hsub : A c1 \ Out0 ⊆ A c1 ∩ In1 := fun v hv => by
            have hvA := (ms1 hv).1; have hvnO := (ms1 hv).2
            rcases (hU5_prop c1 hc1U5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · exact absurd hD (hno_D0_U v hvA)
            · exact absurd hO hvnO
            · exact mi2 ⟨hvA, hI⟩
            · exact absurd hQ (hno_OQ1_c1 v hvA)
          have hsd := card_sdiff_add_card_inter (A c1) Out0
          have hi := (clc (inter_subset_right (s₁ := A c1) (s₂ := Out0))).trans hoq0_le1
          have h3 := (hU5_prop c1 hc1U5).2.1
          have := clc hsub; omega
        obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (A c1 ∩ In1).card)
        have hIn1_hit_not_s : ∀ v ∈ A c1 ∩ In1, Sch v ⊆ U ∧ (∀ c' ∈ Hit1 v, c' ∈ Sch s → c' ∈ Sch v) ∧ hit6 v c1 = 0 := fun v hv => by
          have hvA := (mi1 hv).1; have hvIn := (mi1 hv).2
          have hvP := (mf1 hvA).1; have hvnes := (me1 (mf1 hvIn).1).1
          have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hvd1 := (mf1 hvIn).2.1
          rcases (hU5_prop c1 hc1U5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, hh1⟩ | ⟨hQ, _⟩⟩
          · exact absurd hD (hno_D0_U v hvA)
          · exact absurd (mf1 hO).1 hvno
          · refine ⟨hsub, fun c' hc'H hc's => ?_, hh1⟩
            by_contra hnot
            have hpen := (hupg v hvP hvnes hvd1 c1 (mf1 hvA).2 hh1 c' hc'H hnot).2 s
              (mf2 ⟨hsP, hc's⟩) (hU5_prop c1 hc1U5).2.2.1 hc1_nFs
            simp only [pen, if_pos (Or.inl rfl), if_neg hvno] at hpen; omega
          · exact absurd (mf1 hQ).1 hvno
        have hno_Sch_U5 : ∀ v ∈ A c1 ∩ In1, Sch v = U5 → False := fun v hv heq => by
          have hvA := (mi1 hv).1; have hvIn := (mi1 hv).2; have hvP := (mf1 hvA).1
          have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
          have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hsub : Hit1 v ⊆ univ \ (U5 ∪ Sch s) := fun x hx => by
            refine ms2 ⟨mem_univ x, fun hm => ?_⟩
            rcases mu1 hm with hxU5 | hxs
            · rcases (hU5_prop x hxU5).2.2.2 v (mf2 ⟨hvP, heq.symm ▸ hxU5⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
              · have := (mf1 hD).2; omega
              · exact hvno (mf1 hO).1
              · have := (mf1 hx).2; omega
              · exact hvno (mf1 hQ).1
            · exact disjoint_left.mp hSch_s_disj_U5 hxs (heq ▸ (hIn1_hit_not_s v hv).2.1 x hx hxs)
          have hle := clc hsub
          rw [css (subset_univ _), card_univ, Fintype.card_fin,
            cud hSch_s_disj_U5.symm, hU5_2, hSch_s_3] at hle
          have h2 := hhit_lb v hvP hvd1; rw [hvq0] at h2; omega
        by_cases hc4U : c4 ∈ U
        ·
          have hv_c4 : ∀ v ∈ A c1 ∩ In1, c4 ∈ Sch v := fun v hv => by
            by_contra hnc4
            have hvP := (mf1 (mi1 hv).1).1; have hvIn := (mi1 hv).2
            have h2 : (Sch v).card = 2 := by
              rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hvIn).1)).2,
                if_neg (me1 (mf1 hvIn).1).1, (mf1 hvIn).2.1, (mf1 hvIn).2.2]
            have hsub5 : Sch v ⊆ U5 := fun x hx => me2 ⟨fun e => hnc4 (e ▸ hx), (hIn1_hit_not_s v hv).1 hx⟩
            exact hno_Sch_U5 v hv (escl hsub5 (by omega))
          have hv1A4 : v1 ∈ A c4 := mf2 ⟨(mf1 (mi1 hv1).1).1, hv_c4 v1 hv1⟩
          have hv2A4 : v2 ∈ A c4 := mf2 ⟨(mf1 (mi1 hv2).1).1, hv_c4 v2 hv2⟩
          have hAc4_eq : A c4 = {v1, v2} := (escl
            (insert_subset hv1A4 (singleton_subset_iff.mpr hv2A4)) (by rw [card_pair hv12]; exact hAc4_le2)).symm
          rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, _, hsn4, hcl4⟩
          · rw [hAc4_eq] at hv0A4
            rcases mem_insert.mp hv0A4 with rfl | h2
            · exact (ms1 (mme (mf1 (mi1 hv1).2).1)).2 (mf1 hv0O0).1
            · exact (ms1 (mme (mf1 (mi1 hv2).2).1)).2 ((mg1 h2) ▸ (mf1 hv0O0).1)
          · have hv1In := (mi1 hv1).2; have hv1P := (mf1 (mi1 hv1).1).1
            have hv1no := (ms1 (mme (mf1 hv1In).1)).2
            have hv1d1 := (mf1 hv1In).2.1; have hv1q0 := (mf1 hv1In).2.2
            have hh4 : hit6 v1 c4 = 0 := by
              rcases hcl4 v1 hv1A4 with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩
              · have := (mf1 hD).2; omega
              · exact absurd (mf1 hO).1 hv1no
              · exact hh
            have hS1_eq : Sch v1 = {c1, c4} := by
              have h2 : (Sch v1).card = 2 := by rw [hSch_card v1 hv1P]; dsimp only [need6]; rw [if_neg hv1no, if_neg (me1 (mf1 hv1In).1).1, hv1d1, hv1q0]
              exact (escl (insert_subset (mf1 (mi1 hv1).1).2
                (singleton_subset_iff.mpr (hv_c4 v1 hv1))) (by rw [card_pair (me1 hc1U5).1, h2])).symm
            have hdj_s : Disjoint (Sch v1) (Sch s) := by
              rw [hS1_eq]; exact disjoint_insert_left.mpr ⟨disjoint_right.mp hSch_s_disj_U5 hc1U5,
                disjoint_singleton_left.mpr fun hm => hsn4 (mf2 ⟨hsP, hm⟩)⟩
            have hsubH : Hit1 v1 ⊆ univ \ (Sch v1 ∪ Sch s) := fun x hx => by
              refine ms2 ⟨mem_univ x, fun hm => ?_⟩
              rcases mu1 hm with hx1 | hxs
              · rw [hS1_eq] at hx1; rcases mem_insert.mp hx1 with rfl | h2
                · have := (hIn1_hit_not_s v1 hv1).2.2; have := (mf1 hx).2; omega
                · have := (mf1 hx).2; rw [mg1 h2] at this; omega
              · exact disjoint_left.mp hdj_s ((hIn1_hit_not_s v1 hv1).2.1 x hx hxs) hxs
            have hle := clc hsubH
            have h2s : (Sch v1).card = 2 := by rw [hS1_eq, card_pair (me1 hc1U5).1]
            rw [css (subset_univ _), card_univ, Fintype.card_fin,
              cud hdj_s, h2s, hSch_s_3] at hle
            have hlb := hhit_lb v1 hv1P hv1d1; rw [hv1q0] at hlb; omega
        ·
          have hv1P := (mf1 (mi1 hv1).1).1; have hv1In := (mi1 hv1).2
          have h2 : (Sch v1).card = 2 := by
            rw [hSch_card v1 hv1P]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv1In).1)).2,
              if_neg (me1 (mf1 hv1In).1).1, (mf1 hv1In).2.1, (mf1 hv1In).2.2]
          have hU_eq : U = U5 := by dsimp only [U5]; rw [erase_eq_of_notMem hc4U]
          exact hno_Sch_U5 v1 hv1 (escl (hU_eq ▸ (hIn1_hit_not_s v1 hv1).1) (by omega))
  have hds1 : dT s = 1 := by have := hdT_le1 s hsP; omega
  have hsno : s ∉ Out := fun ho => (me1 (hOut_sub ho)).1 rfl
  have hSch_s_1 : (Sch s).card = 1 := by rw [hSch_card s hsP]; dsimp only [need6]; rw [if_neg hsno, if_pos rfl, hds1, hsq0]
  have hforb_s_le2 : (forb6 s).card ≤ 2 := hforb_d1 s hsP hds1
  by_cases hD0_ne : D0.Nonempty
  ·
    obtain ⟨d0, hd0_mem⟩ := hD0_ne
    have hd0_nes := (me1 (mf1 hd0_mem).1).1
    have hd0P := mme (mf1 hd0_mem).1
    have hd0_0 := (mf1 hd0_mem).2
    have hP6_5_0 : P.card = 6 ∧ ∑ v ∈ P, dT v = 5 ∧ ∑ v ∈ P, q4 v = 0 := by
      by_contra hnot; have := hs_d0 ⟨d0, hd0P, hd0_0⟩ hnot; omega
    obtain ⟨hP6, hsd5, hsq0_all⟩ := hP6_5_0
    have hall_q0 : ∀ v ∈ P, q4 v = 0 := fun v hv => by
      have hle := single_le_sum (fun x _ => Nat.zero_le (q4 x)) hv; omega
    have hOQ1_emp : OutQ1 = ∅ := filter_eq_empty_iff.mpr fun v hv => by
      have := hall_q0 v (mme (hOut_sub hv)); omega
    have hOut_eq_O0 : Out = Out0 := (filter_true_of_mem fun v hv => hall_q0 v (mme (hOut_sub hv))).symm
    have hOut_le1 : Out.card ≤ 1 := by rw [hOut_eq_O0]; exact hoq0_le1
    have hD0_eq : D0 = {d0} := eq_singleton_iff_unique_mem.mpr ⟨hd0_mem, fun x hx => by
      by_contra hne
      have hxP := mme (mf1 hx).1; have hx0 := (mf1 hx).2
      have hle4 : ∑ v ∈ P, dT v ≤ 4 := by
        rw [← add_sum_erase P dT hd0P, hd0_0, zero_add, ← add_sum_erase (P.erase d0) dT (me2 ⟨hne, hxP⟩), hx0, zero_add]
        calc ∑ v ∈ (P.erase d0).erase x, dT v ≤ ∑ _v ∈ (P.erase d0).erase x, 1 :=
              sum_le_sum fun v hv => hdT_le1 v (mme (mme hv))
          _ = 4 := by rw [sum_const, cem (me2 ⟨hne, hxP⟩), cem hd0P, hP6, smul_eq_mul, mul_one]
      omega⟩
    have hd0_nO : d0 ∉ Out := fun ho => by have := hOut_d1 d0 ho; omega
    have hSch_d0_4 : (Sch d0).card = 4 := by rw [hSch_card d0 hd0P]; dsimp only [need6]; rw [if_neg hd0_nO, if_neg hd0_nes, hd0_0, hall_q0 d0 hd0P]
    have hforb_d0_1 : (forb6 d0).card = 1 := hforb_d0 d0 hd0P hd0_0
    have hsum_need_B2 : ∑ v ∈ P, need6 v = 13 + Out.card := by
      have hpt : ∀ v ∈ P, need6 v + 2 * dT v + (if v = s then 1 else 0) = 4 + if v ∈ Out then 1 else 0 := fun v hv => by
        have hq := hall_q0 v hv; have hd := hdT_le1 v hv
        dsimp only [need6]; by_cases ho : v ∈ Out
        · have hnes := (me1 (hOut_sub ho)).1; have hd1 := hOut_d1 v ho
          rw [if_pos ho, if_pos ho, if_neg hnes, hq, hd1]
        · rw [if_neg ho, if_neg ho]
          by_cases hvs : v = s
          · subst v; rw [if_pos rfl, hsq0]; omega
          · rw [if_neg hvs]; omega
      have hs := sum_congr rfl hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
      have h1 : ∑ v ∈ P, (if v = s then 1 else 0) = 1 := by
        rw [sum_boole, Nat.cast_id]
        have : P.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨hsP, rfl⟩, fun _ h => (mf1 h).2⟩
        rw [this, card_singleton]
      have h2 : ∑ v ∈ P, (if v ∈ Out then 1 else 0) = Out.card := by
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (hOut_sub.trans (erase_subset _ _))]
      rw [h1, h2, hsd5, hP6] at hs; omega
    by_cases hU3 : U.card ≤ 3
    · have hd0_nU5 : Disjoint (Sch d0) U5 := disjoint_left.mpr fun c hcD hcU5 => by
        rcases (hU5_prop c hcU5).2.2.2 d0 (mf2 ⟨hd0P, hcD⟩) with ⟨_, ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
        · have := clc hsub; omega
        · exact hd0_nO (mf1 hO).1
        · have := (mf1 hI).2.1; omega
        · exact hd0_nO (mf1 hQ).1
      have hU5_le2 : U5.card ≤ 2 := by
        have hsub : Sch d0 ⊆ univ \ U5 := fun c hc => ms2 ⟨mem_univ c, disjoint_left.mp hd0_nU5 hc⟩
        have hle := clc hsub; rw [css (subset_univ U5), card_univ, Fintype.card_fin, hSch_d0_4] at hle; omega
      by_cases hU5_2 : U5.card = 2
      · have hSch_d0_eq : Sch d0 = univ \ U5 := escl
          (fun c hc => ms2 ⟨mem_univ c, disjoint_left.mp hd0_nU5 hc⟩)
          (by rw [css (subset_univ U5), card_univ, Fintype.card_fin, hU5_2, hSch_d0_4])
        obtain ⟨c1, hc1⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U5 (forb6 d0)
          have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := forb6 d0))).trans (le_of_eq hforb_d0_1)
          omega : 0 < (U5 \ forb6 d0).card)
        have hc1U5 := (ms1 hc1).1; have hc1_nFd := (ms1 hc1).2
        have hIn1_ge2 : 2 ≤ (A c1 ∩ In1).card := by
          have hsub : A c1 \ Out0 ⊆ A c1 ∩ In1 := fun v hv => by
            have hvA := (ms1 hv).1; have hvnO := (ms1 hv).2
            rcases (hU5_prop c1 hc1U5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_eq] at hD; exact absurd (mg1 hD ▸ (mf1 hvA).2) (disjoint_right.mp hd0_nU5 hc1U5)
            · exact absurd hO hvnO
            · exact mi2 ⟨hvA, hI⟩
            · rw [hOQ1_emp] at hQ; exact absurd hQ (nme v)
          have hsd := card_sdiff_add_card_inter (A c1) Out0
          have hi := (clc (inter_subset_right (s₁ := A c1) (s₂ := Out0))).trans hoq0_le1
          have h3 := (hU5_prop c1 hc1U5).2.1
          have := clc hsub; omega
        obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (A c1 ∩ In1).card)
        have hv1A := (mi1 hv1).1; have hv1In := (mi1 hv1).2
        have hv1P := (mf1 hv1A).1; have hv1nes := (me1 (mf1 hv1In).1).1
        have hv1no := (ms1 (mme (mf1 hv1In).1)).2
        have hv1d1 := (mf1 hv1In).2.1; have hv1q0 := (mf1 hv1In).2.2
        have hS1_subU : Sch v1 ⊆ U := by
          rcases (hU5_prop c1 hc1U5).2.2.2 v1 hv1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, _⟩ | ⟨hQ, _⟩⟩
          · have := (mf1 hD).2; omega
          · exact absurd (mf1 hO).1 hv1no
          · exact hsub
          · exact absurd (mf1 hQ).1 hv1no
        have hv1_nc4 : c4 ∉ Sch v1 := fun hc4S => by
          have hc4U : c4 ∈ U := hS1_subU hc4S
          have hd0A4 : d0 ∈ A c4 := mf2 ⟨hd0P, hSch_d0_eq.symm ▸ ms2 ⟨mem_univ c4, notMem_erase c4 U⟩⟩
          rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, _, _, hcl4⟩
          · have hv0_ned : v0 ≠ d0 := fun e => hd0_nO (e ▸ (mf1 hv0O0).1)
            have hAc4_eq : A c4 = {d0, v0} := (escl
              (insert_subset hd0A4 (singleton_subset_iff.mpr hv0A4)) (by rw [card_pair hv0_ned.symm]; exact hAc4_le2)).symm
            have hm : v1 ∈ A c4 := mf2 ⟨hv1P, hc4S⟩
            rw [hAc4_eq] at hm; rcases mem_insert.mp hm with rfl | h2
            · omega
            · exact hv1no ((mg1 h2) ▸ (mf1 hv0O0).1)
          · rcases hcl4 d0 hd0A4 with ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩
            · have := clc hsub; omega
            · exact hd0_nO (mf1 hO).1
            · have := (mf1 hI).2.1; omega
        have hS1_eq : Sch v1 = U5 := escl (fun x hx => me2 ⟨fun e => hv1_nc4 (e ▸ hx), hS1_subU hx⟩)
          (by rw [hSch_card v1 hv1P]; dsimp only [need6]; rw [if_neg hv1no, if_neg hv1nes, hv1d1, hv1q0, hU5_2])
        have hHit_emp : Hit1 v1 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
          by_cases hxU5 : x ∈ U5
          · rcases (hU5_prop x hxU5).2.2.2 v1 (mf2 ⟨hv1P, hS1_eq.symm ▸ hxU5⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
            · have := (mf1 hD).2; omega
            · exact hv1no (mf1 hO).1
            · have := (mf1 hx).2; omega
            · exact hv1no (mf1 hQ).1
          · have hxd0 : x ∈ Sch d0 := hSch_d0_eq.symm ▸ ms2 ⟨mem_univ x, hxU5⟩
            have hh1 : hit6 v1 c1 = 0 := by
              rcases (hU5_prop c1 hc1U5).2.2.2 v1 hv1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
              · have := (mf1 hD).2; omega
              · exact absurd (mf1 hO).1 hv1no
              · exact hh
              · exact absurd (mf1 hQ).1 hv1no
            have hpen := (hupg v1 hv1P hv1nes hv1d1 c1 (mf1 hv1A).2 hh1 x hx (fun hm => hxU5 (hS1_eq ▸ hm))).2 d0
              (mf2 ⟨hd0P, hxd0⟩) (fun hm => disjoint_left.mp hd0_nU5 (mf1 hm).2 hc1U5) hc1_nFd
            simp only [pen, if_pos (Or.inr hd0_0), if_neg hv1no] at hpen; omega
        have h2 := hhit_lb v1 hv1P hv1d1; rw [hv1q0] at h2
        change 2 ≤ (Hit1 v1).card at h2; rw [hHit_emp, card_empty] at h2; omega
      ·
        have hc4U : c4 ∈ U := by by_contra h; rw [if_neg h] at hU5_card; omega
        have hU5_1 : U5.card = 1 := by rw [if_pos hc4U] at hU5_card; omega
        have hU2 : U.card = 2 := by rw [if_pos hc4U] at hU5_card; omega
        obtain ⟨c1, hU5_eq⟩ := card_eq_one.mp hU5_1
        have hc1U5 : c1 ∈ U5 := hU5_eq.symm ▸ mem_singleton_self c1
        have hU_eq : U = {c1, c4} := by have : U = insert c4 U5 := (insert_erase hc4U).symm; rw [this, hU5_eq, pair_comm]
        rcases hc4_prop hc4U with ⟨v0, hv0O0, _, hsub, _⟩ | ⟨_, hAc4_2, _, hcl4⟩
        · have hv0P := mme (hOut_sub (mf1 hv0O0).1)
          have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos (mf1 hv0O0).1, (mf1 hv0O0).2]
          have := clc hsub; omega
        · have hd0_n4 : d0 ∉ A c4 := fun hm => by
            rcases hcl4 d0 hm with ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩
            · have := clc hsub; omega
            · exact hd0_nO (mf1 hO).1
            · have := (mf1 hI).2.1; omega
          have hdj_d0U : Disjoint (Sch d0) U := disjoint_left.mpr fun c hcD hcU => by
            rw [hU_eq] at hcU; rcases mem_insert.mp hcU with rfl | h2
            · exact disjoint_left.mp hd0_nU5 hcD hc1U5
            · exact hd0_n4 (mf2 ⟨hd0P, (mg1 h2) ▸ hcD⟩)
          have hSch_d0_eq : Sch d0 = univ \ U := escl
            (fun c hc => ms2 ⟨mem_univ c, disjoint_left.mp hdj_d0U hc⟩)
            (by rw [css (subset_univ U), card_univ, Fintype.card_fin, hU2, hSch_d0_4])
          have hex_v : ∃ v ∈ A c4, v ∈ In1 := by
            by_contra hnoI; push Not at hnoI
            have hsub : A c4 ⊆ Out0 := fun v hv => by
              rcases hcl4 v hv with ⟨hD, hsub'⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩
              · rw [hD0_eq] at hD; exact absurd (mg1 hD ▸ hv) hd0_n4
              · exact hO
              · exact absurd hI (hnoI v hv)
            have := (clc hsub).trans hoq0_le1; omega
          obtain ⟨v, hvA4, hvIn⟩ := hex_v
          have hvP := (mf1 hvA4).1; have hvnes := (me1 (mf1 hvIn).1).1
          have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
          have hSv_eq : Sch v = U := by
            rcases hcl4 v hvA4 with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, _⟩
            · have := (mf1 hD).2; omega
            · exact absurd (mf1 hO).1 hvno
            · exact escl hsub (by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0, hU2])
          obtain ⟨cg, hcg⟩ := card_pos.mp (by
            have hsd := card_sdiff_add_card_inter U (forb6 d0)
            have hi := (clc (inter_subset_right (s₁ := U) (s₂ := forb6 d0))).trans (le_of_eq hforb_d0_1)
            omega : 0 < (U \ forb6 d0).card)
          have hcgU := (ms1 hcg).1; have hcg_nFd := (ms1 hcg).2
          have hhh_U : ∀ x ∈ U, hit6 v x = 0 := fun x hx => by
            rw [hU_eq] at hx; rcases mem_insert.mp hx with hx1 | h2
            · rw [hx1]
              rcases (hU5_prop c1 hc1U5).2.2.2 v (mf2 ⟨hvP, hSv_eq.symm ▸ (hU_eq.symm ▸ mem_insert_self c1 {c4})⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
              · have := (mf1 hD).2; omega
              · exact absurd (mf1 hO).1 hvno
              · exact hh
              · exact absurd (mf1 hQ).1 hvno
            · rw [mg1 h2]
              rcases hcl4 v hvA4 with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩
              · have := (mf1 hD).2; omega
              · exact absurd (mf1 hO).1 hvno
              · exact hh
          have hHit_emp : Hit1 v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
            by_cases hxU : x ∈ U
            · have := hhh_U x hxU; have := (mf1 hx).2; omega
            · have hxd0 : x ∈ Sch d0 := hSch_d0_eq.symm ▸ ms2 ⟨mem_univ x, hxU⟩
              have hpen := (hupg v hvP hvnes hvd1 cg (hSv_eq.symm ▸ hcgU) (hhh_U cg hcgU) x hx (fun hm => hxU (hSv_eq ▸ hm))).2 d0
                (mf2 ⟨hd0P, hxd0⟩) (fun hm => disjoint_left.mp hdj_d0U (mf1 hm).2 hcgU) hcg_nFd
              simp only [pen, if_pos (Or.inr hd0_0), if_neg hvno] at hpen; omega
          have h2 := hhit_lb v hvP hvd1; rw [hvq0] at h2
          change 2 ≤ (Hit1 v).card at h2; rw [hHit_emp, card_empty] at h2; omega
    ·
      have hkill_B2_H8_4 : H8.card ≤ 4 → 3 ≤ U5.card →
          (∀ c ∈ U5, ∀ v ∈ A c, v ∈ In1 → Sch v ⊆ H8 ∧ ∀ x ∈ Sch v, hit6 v x = 0) → False := fun hH8_4 hU5_3 hIn_good => by
        by_cases hexI : ∃ c ∈ U5, ∃ v ∈ A c, v ∈ In1
        · obtain ⟨c0, hc0U5, v0i, hv0iA, hv0iIn⟩ := hexI
          have hv0iP := (mf1 hv0iA).1
          have hS0_2 : (Sch v0i).card = 2 := by
            rw [hSch_card v0i hv0iP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv0iIn).1)).2,
              if_neg (me1 (mf1 hv0iIn).1).1, (mf1 hv0iIn).2.1, (mf1 hv0iIn).2.2]
          obtain ⟨cm, hcm⟩ := card_pos.mp (by
            have hsd := card_sdiff_add_card_inter U5 (Sch v0i)
            have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := Sch v0i))).trans (le_of_eq hS0_2)
            omega : 0 < (U5 \ Sch v0i).card)
          have hcmU5 := (ms1 hcm).1; have hcm_nS0 := (ms1 hcm).2
          have hsub : A cm ⊆ insert d0 Out0 := fun v hv => by
            rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_eq] at hD; exact mem_insert.mpr (Or.inl (mg1 hD))
            · exact mem_insert_of_mem hO
            · exfalso
              have heq := hIn1_clone hH8_4 v hI v0i hv0iIn (hIn_good cm hcmU5 v hv hI).1 (hIn_good c0 hc0U5 v0i hv0iA hv0iIn).1
                (hIn_good cm hcmU5 v hv hI).2 (hIn_good c0 hc0U5 v0i hv0iA hv0iIn).2
              exact hcm_nS0 (heq ▸ (mf1 hv).2)
            · rw [hOQ1_emp] at hQ; exact absurd hQ (nme v)
          have hle := clc hsub; have hle2 : (insert d0 Out0).card ≤ 2 := (card_insert_le d0 Out0).trans (by omega)
          have := (hU5_prop cm hcmU5).2.1; omega
        · push Not at hexI
          obtain ⟨cm, hcmU5⟩ := card_pos.mp (by omega : 0 < U5.card)
          have hsub : A cm ⊆ insert d0 Out0 := fun v hv => by
            rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_eq] at hD; exact mem_insert.mpr (Or.inl (mg1 hD))
            · exact mem_insert_of_mem hO
            · exact absurd hI (hexI cm hcmU5 v hv)
            · rw [hOQ1_emp] at hQ; exact absurd hQ (nme v)
          have hle := clc hsub; have hle2 : (insert d0 Out0).card ≤ 2 := (card_insert_le d0 Out0).trans (by omega)
          have := (hU5_prop cm hcmU5).2.1; omega
      by_cases hU5_4 : U5.card = 4
      ·
        have hsum_out : ∑ c ∈ univ \ U5, (A c).card = 1 + Out.card := by
          have hsum12 : ∑ c ∈ U5, (A c).card = 12 := by
            calc ∑ c ∈ U5, (A c).card = ∑ _c ∈ U5, 3 := sum_congr rfl fun c hc => (hU5_prop c hc).2.1
              _ = 12 := by rw [sum_const, hU5_4, smul_eq_mul]
          have hsp := sum_union (disjoint_sdiff_self_right : Disjoint U5 (univ \ U5)) (f := fun c => (A c).card)
          rw [union_sdiff_of_subset (subset_univ U5), hsum_a_eq, hsum_need_B2, hsum12] at hsp; omega
        have hcomp2 : (univ \ U5).card = 2 := by
          rw [css (subset_univ U5), card_univ, Fintype.card_fin, hU5_4]
        have hc4_in_comp : c4 ∈ univ \ U5 := ms2 ⟨mem_univ c4, notMem_erase c4 U⟩
        obtain ⟨co, hco_eq⟩ := card_eq_one.mp (by rw [cem hc4_in_comp, hcomp2] : ((univ \ U5).erase c4).card = 1)
        have hco_mem : co ∈ (univ \ U5).erase c4 := hco_eq.symm ▸ mem_singleton_self co
        have hco_ne4 := (me1 hco_mem).1
        have hco_nU5 := (ms1 (mme hco_mem)).2
        have hcomp_eq : univ \ U5 = {c4, co} := by rw [← insert_erase hc4_in_comp, hco_eq]
        have ha4_ao : (A c4).card + (A co).card = 1 + Out.card := by
          rw [hcomp_eq, sum_pair hco_ne4.symm] at hsum_out; exact hsum_out
        have hco_nH8 : co ∉ H8 := fun hm => by
          have h8 := (mf1 hm).2; dsimp only [load] at h8; rw [if_neg hco_ne4] at h8; omega
        by_cases hc4H : c4 ∈ H8
        ·
          have ha4_2 : (A c4).card = 2 := by have h8 := (mf1 hc4H).2; dsimp only [load] at h8; rw [if_pos rfl] at h8; omega
          have hao_0 : (A co).card = 0 := by omega
          have hOut1 : Out.card = 1 := by omega
          have hAco_emp : A co = ∅ := card_eq_zero.mp hao_0
          have hload_co5 : load co = 5 := by dsimp only [load]; rw [if_neg hco_ne4, hao_0]
          obtain ⟨cs, hcsS⟩ := card_pos.mp (by omega : 0 < (Sch s).card)
          have hcs4 : cs = c4 := by
            have hmem : cs ∈ univ \ U5 := ms2 ⟨mem_univ cs, disjoint_left.mp hSch_s_disj_U5 hcsS⟩
            rw [hcomp_eq] at hmem; rcases mem_insert.mp hmem with rfl | h2
            · rfl
            · exfalso; exact nme s (hAco_emp ▸ mf2 ⟨hsP, (mg1 h2) ▸ hcsS⟩)
          have hsA4 : s ∈ A c4 := mf2 ⟨hsP, hcs4 ▸ hcsS⟩
          have hco_Fs : co ∈ forb6 s := hforb_of_lo s hsP c4 (hcs4 ▸ hcsS) (mf1 hc4H).2 co (by omega)
            (fun hm => nme s (hAco_emp ▸ mf2 ⟨hsP, hm⟩))
          have hIn1_U5 : ∀ c ∈ U5, ∀ v ∈ A c, v ∈ In1 → Sch v ⊆ U5 ∧ ∀ x ∈ Sch v, hit6 v x = 0 := fun c hcU5 v hvA hvIn => by
            have hvP := (mf1 hvA).1; have hvno := (ms1 (mme (mf1 hvIn).1)).2
            have hsubU : Sch v ⊆ U := by
              rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
              · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
              · exact absurd (mf1 hO).1 hvno
              · exact hs
              · exact absurd (mf1 hQ).1 hvno
            have hnc4 : c4 ∉ Sch v := fun hc4S => by
              have hc4U : c4 ∈ U := hsubU hc4S
              rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, _, hsn4, _⟩
              · have hv0nes := (me1 (hOut_sub (mf1 hv0O0).1)).1
                have hAc4_eq : A c4 = {s, v0} := (escl
                  (insert_subset hsA4 (singleton_subset_iff.mpr hv0A4)) (by rw [card_pair hv0nes.symm]; exact hAc4_le2)).symm
                have hvA4 : v ∈ A c4 := mf2 ⟨hvP, hc4S⟩
                rw [hAc4_eq] at hvA4; rcases mem_insert.mp hvA4 with rfl | h2
                · exact (me1 (mf1 hvIn).1).1 rfl
                · exact hvno ((mg1 h2) ▸ (mf1 hv0O0).1)
              · exact hsn4 hsA4
            have hsub5 : Sch v ⊆ U5 := fun x hx => me2 ⟨fun e => hnc4 (e ▸ hx), hsubU hx⟩
            refine ⟨hsub5, fun x hx => ?_⟩
            rcases (hU5_prop x (hsub5 hx)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
            · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
            · exact absurd (mf1 hO).1 hvno
            · exact hh
            · exact absurd (mf1 hQ).1 hvno
          have hIn1_part_U5 : ∀ v ∈ In1, Sch v ⊆ U5 → (∀ x ∈ Sch v, hit6 v x = 0) →
              Hit1 v = U5 \ Sch v ∧ Disjoint (forb6 v) U5 := fun v hvIn hSv5 hhh0 => by
            have hvP := (ms1 (mme (mf1 hvIn).1)).1
            have hvnes := (me1 (mf1 hvIn).1).1
            have hvno := (ms1 (mme (mf1 hvIn).1)).2
            have hvd1 := (mf1 hvIn).2.1; have hvq0 := (mf1 hvIn).2.2
            have hSv2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
            have hdj_SH : Disjoint (Sch v) (Hit1 v) := disjoint_left.mpr fun x hxS hxH => by
              have := hhh0 x hxS; have := (mf1 hxH).2; omega
            have hHit_sub : Hit1 v ⊆ U5 := fun x hxH => by
              by_contra hxn5
              have hx_comp : x ∈ univ \ U5 := ms2 ⟨mem_univ x, hxn5⟩
              rw [hcomp_eq] at hx_comp
              rcases mem_insert.mp hx_comp with hx4 | h2
              ·
                rw [hx4] at hxH
                have hsubFs : insert co (Sch v) ⊆ forb6 s := insert_subset hco_Fs fun c hcS => by
                  by_contra hc_nFs
                  have hpen := (hupg v hvP hvnes hvd1 c hcS (hhh0 c hcS) c4 hxH (fun hm => notMem_erase c4 U (hSv5 hm))).2 s
                    hsA4 (hU5_prop c (hSv5 hcS)).2.2.1 hc_nFs
                  simp only [pen, if_pos (Or.inl rfl), if_neg hvno] at hpen; omega
                have hle := clc hsubFs
                rw [cin (fun hm => hco_nU5 (hSv5 hm)), hSv2] at hle; omega
              ·
                rw [mg1 h2] at hxH
                obtain ⟨c0, hc0S⟩ := card_pos.mp (by omega : 0 < (Sch v).card)
                have hle8 := (hupg v hvP hvnes hvd1 c0 hc0S (hhh0 c0 hc0S) co hxH (fun hm => hco_nU5 (hSv5 hm))).1
                have hc08 := (hU5_prop c0 (hSv5 hc0S)).1; omega
            have h2lb : 2 ≤ (Hit1 v).card := by have := hhit_lb v hvP hvd1; rw [hvq0] at this; exact this
            have hun_eq : Sch v ∪ Hit1 v = U5 := escl (union_subset hSv5 hHit_sub)
              (by rw [cud hdj_SH]; omega)
            exact ⟨by rw [← hun_eq, union_sdiff_cancel_left hdj_SH], by
              rw [← hun_eq, disjoint_union_right]
              exact ⟨(hSch_disj v hvP).symm, disjoint_left.mpr fun x hxF hxH => hhit_nforb v x (mf1 hxH).2 hxF⟩⟩
          by_cases hexI : ∃ c ∈ U5, ∃ v ∈ A c, v ∈ In1
          · obtain ⟨c0, hc0U5, v0i, hv0iA, hv0iIn⟩ := hexI
            have hv0iP := (mf1 hv0iA).1
            have hS0_2 : (Sch v0i).card = 2 := by
              rw [hSch_card v0i hv0iP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv0iIn).1)).2,
                if_neg (me1 (mf1 hv0iIn).1).1, (mf1 hv0iIn).2.1, (mf1 hv0iIn).2.2]
            obtain ⟨cm, hcm⟩ := card_pos.mp (by
              have hsd := card_sdiff_add_card_inter U5 (Sch v0i)
              have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := Sch v0i))).trans (le_of_eq hS0_2)
              omega : 0 < (U5 \ Sch v0i).card)
            have hcmU5 := (ms1 hcm).1; have hcm_nS0 := (ms1 hcm).2
            have hsub : A cm ⊆ insert d0 Out0 := fun v hv => by
              rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_eq] at hD; exact mem_insert.mpr (Or.inl (mg1 hD))
              · exact mem_insert_of_mem hO
              · exfalso
                have hneS : Sch v ≠ Sch v0i := fun e => hcm_nS0 (e ▸ (mf1 hv).2)
                have hvP := (mf1 hv).1; have hvnes := (me1 (mf1 hI).1).1
                have hvno := (ms1 (mme (mf1 hI).1)).2
                have hvd1 := (mf1 hI).2.1; have hvq0 := (mf1 hI).2.2
                have hSv2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, hvd1, hvq0]
                obtain ⟨c1, hc1_v, hc1_n0⟩ := not_subset.mp (fun hs => hneS (escl hs (by omega)))
                obtain ⟨c2, hc2_0, hc2_nv⟩ := not_subset.mp (fun hs => hneS (escl hs (by omega)).symm)
                obtain ⟨hSv5, hhSv⟩ := hIn1_U5 cm hcmU5 v hv hI
                obtain ⟨hS05, hhS0⟩ := hIn1_U5 c0 hc0U5 v0i hv0iA hv0iIn
                obtain ⟨hHit_v, _⟩ := hIn1_part_U5 v hI hSv5 hhSv
                obtain ⟨_, hdj0⟩ := hIn1_part_U5 v0i hv0iIn hS05 hhS0
                have hc2_Hv : c2 ∈ Hit1 v := hHit_v.symm ▸ ms2 ⟨hS05 hc2_0, hc2_nv⟩
                have hc1_nF0 : c1 ∉ forb6 v0i := disjoint_right.mp hdj0 (hSv5 hc1_v)
                have hpen := (hupg v hvP hvnes hvd1 c1 hc1_v (hhSv c1 hc1_v) c2 hc2_Hv hc2_nv).2
                  v0i (mf2 ⟨hv0iP, hc2_0⟩) (fun hm => hc1_n0 (mf1 hm).2) hc1_nF0
                have hp0_c2 : pen v0i c2 = 1 := by
                  dsimp only [pen]; rw [if_neg (by have := (me1 (mf1 hv0iIn).1).1; have := (mf1 hv0iIn).2.1; omega),
                    if_neg (ms1 (mme (mf1 hv0iIn).1)).2, hhS0 c2 hc2_0]
                have hp0_c1 : pen v0i c1 ≤ 1 := by
                  dsimp only [pen]; rw [if_neg (by have := (me1 (mf1 hv0iIn).1).1; have := (mf1 hv0iIn).2.1; omega),
                    if_neg (ms1 (mme (mf1 hv0iIn).1)).2]; omega
                rw [if_neg hvno] at hpen; omega
              · rw [hOQ1_emp] at hQ; exact absurd hQ (nme v)
            have hle := clc hsub; have hle2 : (insert d0 Out0).card ≤ 2 := (card_insert_le d0 Out0).trans (by omega)
            have := (hU5_prop cm hcmU5).2.1; omega
          · push Not at hexI
            obtain ⟨cm, hcmU5⟩ := card_pos.mp (by omega : 0 < U5.card)
            have hsub : A cm ⊆ insert d0 Out0 := fun v hv => by
              rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_eq] at hD; exact mem_insert.mpr (Or.inl (mg1 hD))
              · exact mem_insert_of_mem hO
              · exact absurd hI (hexI cm hcmU5 v hv)
              · rw [hOQ1_emp] at hQ; exact absurd hQ (nme v)
            have hle := clc hsub; have hle2 : (insert d0 Out0).card ≤ 2 := (card_insert_le d0 Out0).trans (by omega)
            have := (hU5_prop cm hcmU5).2.1; omega
        ·
          have hH8_eq : H8 = U5 := escl (fun c hc => by
            by_contra hcn5
            have hm : c ∈ univ \ U5 := ms2 ⟨mem_univ c, hcn5⟩
            rw [hcomp_eq] at hm; rcases mem_insert.mp hm with rfl | h2
            · exact hc4H hc
            · exact hco_nH8 ((mg1 h2) ▸ hc)) (clc hU5_sub_H8)
          refine hkill_B2_H8_4 (by rw [hH8_eq, hU5_4]) (by omega) fun c hcU5 v hvA hvIn => ?_
          have hvP := (mf1 hvA).1; have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hsubU : Sch v ⊆ U := by
            rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
            · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
            · exact absurd (mf1 hO).1 hvno
            · exact hs
            · exact absurd (mf1 hQ).1 hvno
          have hnc4 : c4 ∉ Sch v := fun hc4S => by
            have hc4U : c4 ∈ U := hsubU hc4S
            rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨h8, _, _, _⟩
            ·
              have hv_nev0 : v ≠ v0 := fun e => hvno (e ▸ (mf1 hv0O0).1)
              have hge2 : 2 ≤ (A c4).card := by
                have hc := clc (insert_subset (mf2 ⟨hvP, hc4S⟩) (singleton_subset_iff.mpr hv0A4))
                rw [card_pair hv_nev0] at hc; exact hc
              have hle2 := hAc4_le2
              exact hc4H (mf2 ⟨mem_univ c4, by dsimp only [load]; rw [if_pos rfl]; omega⟩)
            · exact hc4H (mf2 ⟨mem_univ c4, h8⟩)
          have hsub5 : Sch v ⊆ U5 := fun x hx => me2 ⟨fun e => hnc4 (e ▸ hx), hsubU hx⟩
          refine ⟨hH8_eq.symm ▸ hsub5, fun x hx => ?_⟩
          rcases (hU5_prop x (hsub5 hx)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
          · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
          · exact absurd (mf1 hO).1 hvno
          · exact hh
          · exact absurd (mf1 hQ).1 hvno
      ·
        have hc4U : c4 ∈ U := by by_contra h; rw [if_neg h] at hU5_card; omega
        have hU5_3 : U5.card = 3 := by rw [if_pos hc4U] at hU5_card; omega
        have hU4 : U.card = 4 := by rw [if_pos hc4U] at hU5_card; omega
        have hd0_hit_U5 : (Sch d0 ∩ U5).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hsub : Sch d0 ⊆ univ \ U5 := fun x hx => ms2 ⟨mem_univ x, fun h5 => nme x (hemp ▸ mi2 ⟨hx, h5⟩)⟩
          have hle := clc hsub; rw [css (subset_univ U5), card_univ, Fintype.card_fin, hU5_3, hSch_d0_4] at hle; omega
        obtain ⟨cd, hcd⟩ := hd0_hit_U5
        have hSch_d0_eq : Sch d0 = U := by
          rcases (hU5_prop cd (mi1 hcd).2).2.2.2 d0 (mf2 ⟨hd0P, (mi1 hcd).1⟩) with ⟨_, ⟨_, hsub⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
          · exact escl hsub (by omega)
          · exact absurd (mf1 hO).1 hd0_nO
          · have := (mf1 hI).2.1; omega
          · exact absurd (mf1 hQ).1 hd0_nO
        have hd0A4 : d0 ∈ A c4 := mf2 ⟨hd0P, hSch_d0_eq.symm ▸ hc4U⟩
        have hAc4_2 : (A c4).card = 2 := by
          rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, h2, _, _⟩
          · have hne : v0 ≠ d0 := fun e => hd0_nO (e ▸ (mf1 hv0O0).1)
            have hge2 := clc (insert_subset hd0A4 (singleton_subset_iff.mpr hv0A4)); rw [card_pair hne.symm] at hge2
            have := hAc4_le2; omega
          · exact h2
        have hload_c4_8 : load c4 = 8 := by dsimp only [load]; rw [if_pos rfl, hAc4_2]
        have hU_sub_H8 : U ⊆ H8 := fun c hc => by
          by_cases h4 : c = c4
          · exact mf2 ⟨mem_univ c, h4 ▸ hload_c4_8⟩
          · exact hU5_sub_H8 (me2 ⟨h4, hc⟩)
        have hH8_eq_U : H8 = U := by
          refine (escl hU_sub_H8 ?_).symm
          by_contra hgt; obtain ⟨c', hc'H, hc'nU⟩ := not_subset.mp (fun hs => hgt (clc hs))
          have hc'ne4 : c' ≠ c4 := fun e => hc'nU (e ▸ hc4U)
          have hAc'3 : (A c').card = 3 := by
            have h8 := (mf1 hc'H).2; dsimp only [load] at h8; rw [if_neg hc'ne4] at h8; omega
          have hsum_out : ∑ c ∈ univ \ U, (A c).card = 2 + Out.card := by
            have hsumU : ∑ c ∈ U, (A c).card = 11 := by
              rw [← add_sum_erase U (fun c => (A c).card) hc4U, hAc4_2]
              calc 2 + ∑ c ∈ U5, (A c).card = 2 + ∑ _c ∈ U5, 3 := by congr 1; exact sum_congr rfl fun c hc => (hU5_prop c hc).2.1
                _ = 11 := by rw [sum_const, hU5_3, smul_eq_mul]
            have hsp := sum_union (disjoint_sdiff_self_right : Disjoint U (univ \ U)) (f := fun c => (A c).card)
            rw [union_sdiff_of_subset (subset_univ U), hsum_a_eq, hsum_need_B2, hsumU] at hsp; omega
          have hcomp2 : (univ \ U).card = 2 := by rw [css (subset_univ U), card_univ, Fintype.card_fin, hU4]
          have hc'in : c' ∈ univ \ U := ms2 ⟨mem_univ c', hc'nU⟩
          obtain ⟨c'', hc''_eq⟩ := card_eq_one.mp (by rw [cem hc'in, hcomp2] : ((univ \ U).erase c').card = 1)
          have hc''m : c'' ∈ (univ \ U).erase c' := hc''_eq.symm ▸ mem_singleton_self c''
          have hne_cc : c'' ≠ c' := (me1 hc''m).1
          have hc''nU := (ms1 (mme hc''m)).2
          have hsp2 : (A c').card + (A c'').card = 2 + Out.card := by
            have heq : univ \ U = {c', c''} := by rw [← insert_erase hc'in, hc''_eq]
            rw [heq, sum_pair hne_cc.symm] at hsum_out; exact hsum_out
          have hAc''0 : A c'' = ∅ := card_eq_zero.mp (by omega)
          have hex_v : ∃ v ∈ A c', v ≠ s ∧ v ∉ Out0 := by
            by_contra hno; push Not at hno
            have hsub : A c' ⊆ insert s Out0 := fun v hv => by
              by_cases hvs : v = s
              · exact mem_insert.mpr (Or.inl hvs)
              · exact mem_insert_of_mem (hno v hv hvs)
            have hle2 : (A c').card ≤ 2 := (clc hsub).trans ((card_insert_le s Out0).trans (by omega))
            omega
          obtain ⟨v, hvA', hvnes, hvnO0⟩ := hex_v
          have hvP := (mf1 hvA').1; have hvc' := (mf1 hvA').2
          rcases hneed_gt0 v hvP (hA_pos c' v hvA') with rfl | hD0 | hO0 | hOQ1 | hIn1
          · exact hvnes rfl
          · rw [hD0_eq] at hD0; exact hc'nU (hSch_d0_eq ▸ (mg1 hD0 ▸ hvc'))
          · exact hvnO0 hO0
          · rw [hOQ1_emp] at hOQ1; exact absurd hOQ1 (nme v)
          ·
            have hvno := (ms1 (mme (mf1 hIn1).1)).2
            have h2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, (mf1 hIn1).2.1, (mf1 hIn1).2.2]
            obtain ⟨c2, hc2⟩ := card_pos.mp (by rw [cem hvc', h2]; omega : 0 < ((Sch v).erase c').card)
            have hc2ne := (me1 hc2).1; have hc2S := mme hc2
            have hc2U : c2 ∈ U := by
              by_contra hnU
              have hm : c2 ∈ (univ \ U).erase c' := me2 ⟨hc2ne, ms2 ⟨mem_univ c2, hnU⟩⟩
              rw [hc''_eq] at hm; exact nme v (hAc''0 ▸ mf2 ⟨hvP, (mg1 hm) ▸ hc2S⟩)
            by_cases hc24 : c2 = c4
            · rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, _, _, hcl4⟩
              · have hne : v0 ≠ d0 := fun e => hd0_nO (e ▸ (mf1 hv0O0).1)
                have hAc4_eq : A c4 = {d0, v0} := (escl
                  (insert_subset hd0A4 (singleton_subset_iff.mpr hv0A4)) (by rw [card_pair hne.symm]; exact hAc4_le2)).symm
                have hvA4 : v ∈ A c4 := mf2 ⟨hvP, hc24 ▸ hc2S⟩
                rw [hAc4_eq] at hvA4; rcases mem_insert.mp hvA4 with rfl | h2'
                · have := (mf1 hIn1).2.1; omega
                · exact hvno ((mg1 h2') ▸ (mf1 hv0O0).1)
              · rcases hcl4 v (mf2 ⟨hvP, hc24 ▸ hc2S⟩) with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, _⟩
                · have := (mf1 hD).2; have := (mf1 hIn1).2.1; omega
                · exact hvno (mf1 hO).1
                · exact hc'nU (hsub hvc')
            · rcases (hU5_prop c2 (me2 ⟨hc24, hc2U⟩)).2.2.2 v (mf2 ⟨hvP, hc2S⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsub, _⟩ | ⟨hQ, _⟩⟩
              · have := (mf1 hD).2; have := (mf1 hIn1).2.1; omega
              · exact hvno (mf1 hO).1
              · exact hc'nU (hsub hvc')
              · exact hvno (mf1 hQ).1
        refine hkill_B2_H8_4 (by rw [hH8_eq_U, hU4]) (by omega) fun c hcU5 v hvA hvIn => ?_
        have hvP := (mf1 hvA).1; have hvno := (ms1 (mme (mf1 hvIn).1)).2
        have hsubU : Sch v ⊆ U := by
          rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
          · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
          · exact absurd (mf1 hO).1 hvno
          · exact hs
          · exact absurd (mf1 hQ).1 hvno
        refine ⟨hH8_eq_U.symm ▸ hsubU, fun x hx => ?_⟩
        by_cases hx4 : x = c4
        · subst hx4
          rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, _, _, hcl4⟩
          · exfalso
            have hne : v0 ≠ d0 := fun e => hd0_nO (e ▸ (mf1 hv0O0).1)
            have hAc4_eq : A x = {d0, v0} := (escl
              (insert_subset hd0A4 (singleton_subset_iff.mpr hv0A4)) (by rw [card_pair hne.symm]; exact hAc4_le2)).symm
            have hvA4 : v ∈ A x := mf2 ⟨hvP, hx⟩
            rw [hAc4_eq] at hvA4; rcases mem_insert.mp hvA4 with rfl | h2'
            · have := (mf1 hvIn).2.1; omega
            · exact hvno ((mg1 h2') ▸ (mf1 hv0O0).1)
          · rcases hcl4 v (mf2 ⟨hvP, hx⟩) with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩
            · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
            · exact absurd (mf1 hO).1 hvno
            · exact hh
        · rcases (hU5_prop x (me2 ⟨hx4, hsubU hx⟩)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
          · have := (mf1 hD).2; have := (mf1 hvIn).2.1; omega
          · exact absurd (mf1 hO).1 hvno
          · exact hh
          · exact absurd (mf1 hQ).1 hvno
  ·
    rw [not_nonempty_iff_eq_empty] at hD0_ne
    have hall_d1 : ∀ v ∈ P, dT v = 1 := fun v hv => by
      by_cases hvs : v = s
      · exact hvs ▸ hds1
      · by_contra hne; have hd1 := hdT_le1 v hv
        exact nme v (hD0_ne ▸ mf2 ⟨me2 ⟨hvs, hv⟩, by omega⟩)
    have hsum_le13 : ∑ v ∈ P, need6 v ≤ 13 := by
      have hpt : ∀ v ∈ P, need6 v + 2 * q4 v + (if v = s then 1 else 0) = 2 + if v ∈ Out then 1 else 0 := fun v hv => by
        have hd1 := hall_d1 v hv; have hq1 := hq4_le_dT v hv
        dsimp only [need6]; by_cases ho : v ∈ Out
        · have hnes := (me1 (hOut_sub ho)).1
          rw [if_pos ho, if_pos ho, if_neg hnes]; omega
        · rw [if_neg ho, if_neg ho]
          by_cases hvs : v = s
          · subst v; rw [if_pos rfl, hsq0]; omega
          · rw [if_neg hvs]; omega
      have hs := sum_congr rfl hpt
      simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hs
      have h1 : ∑ v ∈ P, (if v = s then 1 else 0) = 1 := by
        rw [sum_boole, Nat.cast_id]
        have : P.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨hsP, rfl⟩, fun _ h => (mf1 h).2⟩
        rw [this, card_singleton]
      have h2 : ∑ v ∈ P, (if v ∈ Out then 1 else 0) = Out.card := by
        rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (hOut_sub.trans (erase_subset _ _))]
      rw [h1, h2] at hs
      by_cases hP7 : P.card = 7
      · obtain ⟨_, hsq1⟩ := hP7_bd hP7; omega
      · omega
    have hH8_le4 : H8.card ≤ 4 := by
      have hbd := hH8_sum_bd H8 (Subset.refl _)
      by_cases hc4H : c4 ∈ H8
      · rw [if_pos hc4H] at hbd; omega
      · rw [if_neg hc4H] at hbd; omega
    by_cases hU5_4 : U5.card = 4 ∧ c4 ∈ U
    · obtain ⟨hU5_4c, hc4U⟩ := hU5_4
      have hsum12 : ∑ c ∈ U5, (A c).card = 12 := by
        calc ∑ c ∈ U5, (A c).card = ∑ _c ∈ U5, 3 := sum_congr rfl fun c hc => (hU5_prop c hc).2.1
          _ = 12 := by rw [sum_const, hU5_4c, smul_eq_mul]
      have hsum_out_le1 : ∑ c ∈ univ \ U5, (A c).card ≤ 1 := by
        have hsp := sum_union (disjoint_sdiff_self_right : Disjoint U5 (univ \ U5)) (f := fun c => (A c).card)
        rw [union_sdiff_of_subset (subset_univ U5), hsum_a_eq, hsum12] at hsp; omega
      obtain ⟨cs, hcsS⟩ := card_pos.mp (by omega : 0 < (Sch s).card)
      have hcs_out : cs ∈ univ \ U5 := ms2 ⟨mem_univ cs, disjoint_left.mp hSch_s_disj_U5 hcsS⟩
      have hc4_out : c4 ∈ univ \ U5 := ms2 ⟨mem_univ c4, notMem_erase c4 U⟩
      rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, _, _⟩ | ⟨_, hAc4_2, hsn4, _⟩
      · have hv0nes := (me1 (hOut_sub (mf1 hv0O0).1)).1
        by_cases hcs4 : cs = c4
        · have hge2 : 2 ≤ (A c4).card := by
            have hc := clc (insert_subset (mf2 ⟨hsP, hcs4 ▸ hcsS⟩) (singleton_subset_iff.mpr hv0A4))
            rw [card_pair hv0nes.symm] at hc; exact hc
          have hle := single_le_sum (fun c _ => Nat.zero_le (A c).card) hc4_out; omega
        · have hge2 : (A c4).card + (A cs).card ≤ ∑ c ∈ univ \ U5, (A c).card := by
            have hsub : ({c4, cs} : Finset (Fin 6)) ⊆ univ \ U5 := insert_subset hc4_out (singleton_subset_iff.mpr hcs_out)
            calc (A c4).card + (A cs).card = ∑ c ∈ ({c4, cs} : Finset (Fin 6)), (A c).card := (sum_pair (f := fun c => (A c).card) (Ne.symm hcs4)).symm
              _ ≤ ∑ c ∈ univ \ U5, (A c).card := sum_le_sum_of_subset hsub
          have h1 : 1 ≤ (A c4).card := card_pos.mpr ⟨v0, hv0A4⟩
          have h2 : 1 ≤ (A cs).card := card_pos.mpr ⟨s, mf2 ⟨hsP, hcsS⟩⟩
          omega
      · have hle := single_le_sum (fun c _ => Nat.zero_le (A c).card) hc4_out; omega
    by_cases hU5_3 : 3 ≤ U5.card
    · by_cases hno_b0 : c4 ∉ U ∨ ¬ (∃ v0 ∈ Out0, v0 ∈ A c4 ∧ Sch v0 ⊆ U ∧ hit6 v0 c4 = 0)
      ·
        have hIn_good : ∀ c ∈ U5, ∀ v ∈ A c, v ∈ In1 → Sch v ⊆ H8 ∧ ∀ x ∈ Sch v, hit6 v x = 0 := fun c hcU5 v hvA hvIn => by
          have hvP := (mf1 hvA).1; have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hsubU : Sch v ⊆ U := by
            rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact absurd (mf1 hO).1 hvno
            · exact hs
            · exact absurd (mf1 hQ).1 hvno
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · by_cases hx4 : x = c4
            · subst hx4
              have hc4U : x ∈ U := hsubU hx
              rcases hno_b0 with hnc4 | hnb0
              · exact absurd hc4U hnc4
              · rcases hc4_prop hc4U with hb0 | ⟨h8, _, _, _⟩
                · exact absurd hb0 hnb0
                · exact mf2 ⟨mem_univ x, h8⟩
            · exact hU5_sub_H8 (me2 ⟨hx4, hsubU hx⟩)
          · by_cases hx4 : x = c4
            · subst hx4
              have hc4U : x ∈ U := hsubU hx
              rcases hno_b0 with hnc4 | hnb0
              · exact absurd hc4U hnc4
              · rcases hc4_prop hc4U with hb0 | ⟨_, _, _, hcl4⟩
                · exact absurd hb0 hnb0
                · rcases hcl4 v (mf2 ⟨hvP, hx⟩) with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩
                  · rw [hD0_ne] at hD; exact absurd hD (nme v)
                  · exact absurd (mf1 hO).1 hvno
                  · exact hh
            · rcases (hU5_prop x (me2 ⟨hx4, hsubU hx⟩)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 hvno
              · exact hh
              · exact absurd (mf1 hQ).1 hvno
        by_cases hexI : ∃ c ∈ U5, ∃ v ∈ A c, v ∈ In1
        · obtain ⟨c0, hc0U5, v0i, hv0iA, hv0iIn⟩ := hexI
          have hv0iP := (mf1 hv0iA).1
          have hS0_2 : (Sch v0i).card = 2 := by
            rw [hSch_card v0i hv0iP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv0iIn).1)).2,
              if_neg (me1 (mf1 hv0iIn).1).1, (mf1 hv0iIn).2.1, (mf1 hv0iIn).2.2]
          obtain ⟨cm, hcm⟩ := card_pos.mp (by
            have hsd := card_sdiff_add_card_inter U5 (Sch v0i)
            have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := Sch v0i))).trans (le_of_eq hS0_2)
            omega : 0 < (U5 \ Sch v0i).card)
          have hcmU5 := (ms1 hcm).1; have hcm_nS0 := (ms1 hcm).2
          have hsub : A cm ⊆ Out := fun v hv => by
            rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact (mf1 hO).1
            · exfalso
              have heq := hIn1_clone hH8_le4 v hI v0i hv0iIn (hIn_good cm hcmU5 v hv hI).1 (hIn_good c0 hc0U5 v0i hv0iA hv0iIn).1
                (hIn_good cm hcmU5 v hv hI).2 (hIn_good c0 hc0U5 v0i hv0iA hv0iIn).2
              exact hcm_nS0 (heq ▸ (mf1 hv).2)
            · exact (mf1 hQ).1
          have hle := (clc hsub).trans hOut_le2; have := (hU5_prop cm hcmU5).2.1; omega
        · push Not at hexI
          obtain ⟨cm, hcmU5⟩ := card_pos.mp (by omega : 0 < U5.card)
          have hsub : A cm ⊆ Out := fun v hv => by
            rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact (mf1 hO).1
            · exact absurd hI (hexI cm hcmU5 v hv)
            · exact (mf1 hQ).1
          have hle := (clc hsub).trans hOut_le2; have := (hU5_prop cm hcmU5).2.1; omega
      ·
        push Not at hno_b0
        obtain ⟨hc4U, v0, hv0O0, hv0A4, hv0U, _⟩ := hno_b0
        have hv0O := (mf1 hv0O0).1; have hv0q0 := (mf1 hv0O0).2
        have hv0P := mme (hOut_sub hv0O)
        have hOut0_eq : Out0 = {v0} := eq_singleton_iff_unique_mem.mpr ⟨hv0O0, fun x hx => by
          by_contra hne; have hc := clc (insert_subset hv0O0 (singleton_subset_iff.mpr hx))
          rw [card_pair (Ne.symm hne)] at hc; omega⟩
        have hOQ1_le1 : OutQ1.card ≤ 1 := by have h1 : 1 ≤ Out0.card := card_pos.mpr ⟨v0, hv0O0⟩; omega
        have hv0_U5_2 : (Sch v0 ∩ U5).card = 2 := by
          have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0]
          have heq : Sch v0 ∩ U5 = (Sch v0).erase c4 := by
            ext x; simp only [U5, mem_inter, mem_erase]; exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b, hv0U a⟩⟩
          rw [heq, cem (mf1 hv0A4).2, h3]
        obtain ⟨cno, hcno⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U5 (Sch v0)
          rw [inter_comm] at hsd; omega : 0 < (U5 \ Sch v0).card)
        have hcnoU5 := (ms1 hcno).1; have hcno_nv0 := (ms1 hcno).2
        have hex_v1 : ∃ v1 ∈ A cno, v1 ∈ In1 ∧ Sch v1 ⊆ U5 := by
          have hge2 : 2 ≤ (A cno ∩ In1).card := by
            have hsub : A cno \ OutQ1 ⊆ A cno ∩ In1 := fun v hv => by
              have hvA := (ms1 hv).1; have hvnQ := (ms1 hv).2
              rcases (hU5_prop cno hcnoU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · rw [hOut0_eq] at hO; exact absurd ((mg1 hO) ▸ (mf1 hvA).2) hcno_nv0
              · exact mi2 ⟨hvA, hI⟩
              · exact absurd hQ hvnQ
            have hsd := card_sdiff_add_card_inter (A cno) OutQ1
            have hi := (clc (inter_subset_right (s₁ := A cno) (s₂ := OutQ1))).trans hOQ1_le1
            have h3 := (hU5_prop cno hcnoU5).2.1; have := clc hsub; omega
          have hA4_in_le1 : ((A cno ∩ In1) ∩ A c4).card ≤ 1 := by
            have hsub : (A cno ∩ In1) ∩ A c4 ⊆ (A c4).erase v0 := fun v hv =>
              me2 ⟨fun e => (ms1 (mme (mf1 (mi1 (mi1 hv).1).2).1)).2 (e ▸ hv0O),
                (mi1 hv).2⟩
            exact (clc hsub).trans (by rw [cem hv0A4]; omega)
          have hpos : 0 < ((A cno ∩ In1) \ A c4).card := by
            have hsd := card_sdiff_add_card_inter (A cno ∩ In1) (A c4); omega
          obtain ⟨v1, hv1⟩ := card_pos.mp hpos
          have hv1A := (mi1 (ms1 hv1).1).1; have hv1In := (mi1 (ms1 hv1).1).2
          have hv1n4 := (ms1 hv1).2
          have hsubU : Sch v1 ⊆ U := by
            rcases (hU5_prop cno hcnoU5).2.2.2 v1 hv1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v1)
            · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hv1In).1)).2
            · exact hs
            · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hv1In).1)).2
          exact ⟨v1, hv1A, hv1In, fun x hx => me2 ⟨fun e => hv1n4 (mf2 ⟨(mf1 hv1A).1, e ▸ hx⟩), hsubU hx⟩⟩
        obtain ⟨v1, hv1A, hv1In, hS1_5⟩ := hex_v1
        have hv1P := (mf1 hv1A).1
        have hS1_2 : (Sch v1).card = 2 := by
          rw [hSch_card v1 hv1P]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv1In).1)).2,
            if_neg (me1 (mf1 hv1In).1).1, (mf1 hv1In).2.1, (mf1 hv1In).2.2]
        have hh1_0 : ∀ x ∈ Sch v1, hit6 v1 x = 0 := fun x hx => by
          rcases (hU5_prop x (hS1_5 hx)).2.2.2 v1 (mf2 ⟨hv1P, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v1)
          · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hv1In).1)).2
          · exact hh
          · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hv1In).1)).2
        obtain ⟨c3, hc3⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U5 (Sch v1)
          have hi := (clc (inter_subset_right (s₁ := U5) (s₂ := Sch v1))).trans (le_of_eq hS1_2)
          omega : 0 < (U5 \ Sch v1).card)
        have hc3U5 := (ms1 hc3).1; have hc3_nS1 := (ms1 hc3).2
        have hAc3_sub : A c3 ⊆ ({v0} : Finset (Fin 13)) ∪ OutQ1 ∪ (A c4).erase v0 := fun v hv => by
          have hvP := (mf1 hv).1
          rcases (hU5_prop c3 hc3U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, hsubU, _⟩ | ⟨hQ, _⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v)
          · rw [hOut0_eq] at hO; exact mem_union_left _ (mem_union_left _ hO)
          · refine mem_union_right _ (me2 ⟨fun e => (ms1 (mme (mf1 hI).1)).2 (e ▸ hv0O), ?_⟩)
            by_contra hvn4
            have hSv5 : Sch v ⊆ U5 := fun x hx => me2 ⟨fun e => hvn4 (mf2 ⟨hvP, e ▸ hx⟩), hsubU hx⟩
            have hh_v : ∀ x ∈ Sch v, hit6 v x = 0 := fun x hx => by
              rcases (hU5_prop x (hSv5 hx)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hI).1)).2
              · exact hh
              · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hI).1)).2
            have heq := hIn1_clone hH8_le4 v hI v1 hv1In (hSv5.trans hU5_sub_H8) (hS1_5.trans hU5_sub_H8) hh_v hh1_0
            exact hc3_nS1 (heq ▸ (mf1 hv).2)
          · exact mem_union_left _ (mem_union_right _ hQ)
        have hle3 := clc hAc3_sub
        have h3c := (hU5_prop c3 hc3U5).2.1
        have hcard_r : (({v0} : Finset (Fin 13)) ∪ OutQ1 ∪ (A c4).erase v0).card ≤ 1 + OutQ1.card + ((A c4).erase v0).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (by rw [card_singleton])) _)
        have her4 : ((A c4).erase v0).card = (A c4).card - 1 := by rw [cem hv0A4]
        have hAc4_2 : (A c4).card = 2 := by omega
        have hc4H : c4 ∈ H8 := mf2 ⟨mem_univ c4, by dsimp only [load]; rw [if_pos rfl, hAc4_2]⟩
        have hOQ_hit : 0 < (A c3 ∩ OutQ1).card := by
          by_contra h0; have hemp : A c3 ∩ OutQ1 = ∅ := card_eq_zero.mp (by omega)
          have hsub2 : A c3 ⊆ ({v0} : Finset (Fin 13)) ∪ (A c4).erase v0 := fun v hv => by
            rcases mu1 (hAc3_sub hv) with h1 | h2
            · rcases mu1 h1 with h1a | h1b
              · exact mem_union_left _ h1a
              · exact absurd (mi2 ⟨hv, h1b⟩) (hemp ▸ nme v)
            · exact mem_union_right _ h2
          have hle2' : (A c3).card ≤ 2 := (clc hsub2).trans ((card_union_le _ _).trans (by rw [card_singleton, her4]; omega))
          omega
        obtain ⟨voq, hvoq⟩ := card_pos.mp hOQ_hit
        have hvoqA := (mi1 hvoq).1; have hvoqQ := (mi1 hvoq).2
        have hhh0 : hit6 voq c3 = 0 := by
          rcases (hU5_prop c3 hc3U5).2.2.2 voq hvoqA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨_, hh⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme voq)
          · have := (mf1 hO).2; have := (mf1 hvoqQ).2; omega
          · exact absurd (mf1 hvoqQ).1 (ms1 (mme (mf1 hI).1)).2
          · exact hh
        exact hno_OutQ1_if_H8_4_c4 hH8_le4 hc4H voq hvoqQ c3 (mf1 hvoqA).2 (hU5_prop c3 hc3U5).1 hhh0
    by_cases hU5_1 : U5.card = 1
    · have hc4U : c4 ∈ U := by by_contra h; rw [if_neg h] at hU5_card; omega
      have hU2 : U.card = 2 := by rw [if_pos hc4U] at hU5_card; omega
      obtain ⟨c1, hU5_eq⟩ := card_eq_one.mp hU5_1
      have hc1U5 : c1 ∈ U5 := hU5_eq.symm ▸ mem_singleton_self c1
      have hU_eq : U = {c1, c4} := by have : U = insert c4 U5 := (insert_erase hc4U).symm; rw [this, hU5_eq, pair_comm]
      rcases hc4_prop hc4U with ⟨v0, hv0O0, _, hsub, _⟩ | ⟨hc4_8, _, _, _⟩
      · have hv0P := mme (hOut_sub (mf1 hv0O0).1)
        have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos (mf1 hv0O0).1, (mf1 hv0O0).2]
        have := clc hsub; omega
      · have hc4H : c4 ∈ H8 := mf2 ⟨mem_univ c4, hc4_8⟩
        have hsub : A c1 ⊆ A c4 := fun v hv => by
          have hvP := (mf1 hv).1
          rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, hsubU | ⟨h2, _⟩⟩ | ⟨hI, hsubU, _⟩ | ⟨hQ, hh0⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v)
          · have h3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos (mf1 hO).1, (mf1 hO).2]
            have := clc hsubU; omega
          · have hUsub : U ⊆ Sch v := (escl (inter_subset_right (s₁ := Sch v) (s₂ := U)) (by omega)) ▸ inter_subset_left
            exact mf2 ⟨hvP, hUsub hc4U⟩
          · have h2 : (Sch v).card = 2 := by
              rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hI).1)).2,
                if_neg (me1 (mf1 hI).1).1, (mf1 hI).2.1, (mf1 hI).2.2]
            have heq : Sch v = U := escl hsubU (by omega)
            exact mf2 ⟨hvP, heq.symm ▸ hc4U⟩
          · exact absurd (hno_OutQ1_if_H8_4_c4 hH8_le4 hc4H v hQ c1 (mf1 hv).2 (hU5_prop c1 hc1U5).1 hh0) id
        have hle := clc hsub; have := (hU5_prop c1 hc1U5).2.1; omega
    have hU5_2 : U5.card = 2 := by
      have : 0 < U5.card := by by_contra h0; by_cases h : c4 ∈ U <;> simp [h] at hU5_card <;> omega
      omega
    obtain ⟨c1, c2, hc12, hU5_eq⟩ := card_eq_two.mp hU5_2
    have hc1U5 : c1 ∈ U5 := hU5_eq.symm ▸ mem_insert_self c1 {c2}
    have hc2U5 : c2 ∈ U5 := hU5_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
    have hc1ne4 := (me1 hc1U5).1; have hc2ne4 := (me1 hc2U5).1
    by_cases hc4U : c4 ∈ U
    ·
      have hU3 : U.card = 3 := by rw [if_pos hc4U] at hU5_card; omega
      have hU_eq : U = {c4, c1, c2} := by have : U = insert c4 U5 := (insert_erase hc4U).symm; rw [this, hU5_eq]
      rcases hc4_prop hc4U with ⟨v0, hv0O0, hv0A4, hv0U, _⟩ | ⟨hc4_8, hAc4_2, _, hcl4⟩
      ·
        have hv0O := (mf1 hv0O0).1; have hv0q0 := (mf1 hv0O0).2
        have hv0P := mme (hOut_sub hv0O)
        have hOut0_eq : Out0 = {v0} := eq_singleton_iff_unique_mem.mpr ⟨hv0O0, fun x hx => by
          by_contra hne; have hc := clc (insert_subset hv0O0 (singleton_subset_iff.mpr hx))
          rw [card_pair (Ne.symm hne)] at hc; omega⟩
        have hOQ1_le1 : OutQ1.card ≤ 1 := by have h1 : 1 ≤ Out0.card := card_pos.mpr ⟨v0, hv0O0⟩; omega
        have hv0_eqU : Sch v0 = U := escl hv0U (by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0, hU3])
        by_cases hc4H : c4 ∈ H8
        ·
          have hAc4_2 : (A c4).card = 2 := by have h8 := (mf1 hc4H).2; dsimp only [load] at h8; rw [if_pos rfl] at h8; omega
          have hno_OQ : ∀ c ∈ U5, ∀ v ∈ A c, v ∉ OutQ1 := fun c hcU5 v hv hQ => by
            have hh0 : hit6 v c = 0 := by
              rcases (hU5_prop c hcU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨_, hh⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · have := (mf1 hO).2; have := (mf1 hQ).2; omega
              · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hI).1)).2
              · exact hh
            exact hno_OutQ1_if_H8_4_c4 hH8_le4 hc4H v hQ c (mf1 hv).2 (hU5_prop c hcU5).1 hh0
          by_cases hsA4 : s ∈ A c4
          ·
            have hv0nes := (me1 (hOut_sub hv0O)).1
            have hAc4_eq : A c4 = {v0, s} := (escl
              (insert_subset hv0A4 (singleton_subset_iff.mpr hsA4)) (by rw [card_pair hv0nes]; exact hAc4_le2)).symm
            have hpos : 0 < ((A c1).erase v0).card := by
              rw [cem (mf2 ⟨hv0P, hv0_eqU.symm ▸ mme hc1U5⟩), (hU5_prop c1 hc1U5).2.1]; omega
            obtain ⟨i1, hi1⟩ := card_pos.mp hpos
            have hi1_nev0 := (me1 hi1).1; have hi1A := mme hi1
            have hi1P := (mf1 hi1A).1
            have hi1_In : i1 ∈ In1 ∧ Sch i1 = U5 ∧ ∀ x ∈ Sch i1, hit6 i1 x = 0 := by
              rcases (hU5_prop c1 hc1U5).2.2.2 i1 hi1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, hsubU, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme i1)
              · rw [hOut0_eq] at hO; exact absurd (mg1 hO) hi1_nev0
              · have hnc4 : c4 ∉ Sch i1 := fun hc4S => by
                  have hm : i1 ∈ A c4 := mf2 ⟨hi1P, hc4S⟩
                  rw [hAc4_eq] at hm; rcases mem_insert.mp hm with rfl | h2
                  · exact hi1_nev0 rfl
                  · exact (me1 (mf1 hI).1).1 (mg1 h2)
                have h2 : (Sch i1).card = 2 := by
                  rw [hSch_card i1 hi1P]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hI).1)).2,
                    if_neg (me1 (mf1 hI).1).1, (mf1 hI).2.1, (mf1 hI).2.2]
                have heq5 : Sch i1 = U5 := escl (fun x hx => me2 ⟨fun e => hnc4 (e ▸ hx), hsubU hx⟩) (by omega)
                refine ⟨hI, heq5, fun x hx => ?_⟩
                rcases (hU5_prop x (heq5 ▸ hx)).2.2.2 i1 (mf2 ⟨hi1P, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
                · rw [hD0_ne] at hD; exact absurd hD (nme i1)
                · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hI).1)).2
                · exact hh
                · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hI).1)).2
              · exact absurd hQ (hno_OQ c1 hc1U5 i1 hi1A)
            obtain ⟨hi1In, hi1U5, hi1_hh0⟩ := hi1_In
            obtain ⟨hH8_4, hHit1, _⟩ := hIn1_H8 hH8_le4 i1 hi1In (hi1U5.symm ▸ hU5_sub_H8) hi1_hh0
            have hc4_Hit1 : c4 ∈ Hit1 i1 := hHit1.symm ▸ ms2 ⟨hc4H, fun hm => notMem_erase c4 U (show c4 ∈ U5 from hi1U5 ▸ hm)⟩
            have hi1nes := (me1 (mf1 hi1In).1).1
            have hi1no := (ms1 (mme (mf1 hi1In).1)).2
            have hi1d1 := (mf1 hi1In).2.1
            have hU5_Fs : U5 ⊆ forb6 s := fun c hcU5 => by
              by_contra hnf
              have hpen := (hupg i1 hi1P hi1nes hi1d1 c (hi1U5.symm ▸ hcU5) (hi1_hh0 c (hi1U5.symm ▸ hcU5)) c4 hc4_Hit1
                (fun hm => notMem_erase c4 U (show c4 ∈ U5 from hi1U5 ▸ hm))).2 s hsA4 (hU5_prop c hcU5).2.2.1 hnf
              simp only [pen, if_pos (Or.inl rfl), if_neg hi1no] at hpen; omega
            have hcomp2 : (univ \ H8).card = 2 := by rw [css (subset_univ H8), card_univ, Fintype.card_fin, hH8_4]
            have hsum_comp : ∑ c ∈ univ \ H8, load c ≤ 12 := by
              have hsumH : ∑ c ∈ H8, load c = 32 := by
                calc ∑ c ∈ H8, load c = ∑ _c ∈ H8, 8 := sum_congr rfl fun c hc => (mf1 hc).2
                  _ = 32 := by rw [sum_const, hH8_4, smul_eq_mul]
              have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := load)
              rw [union_sdiff_of_subset (subset_univ H8), hsum_load, hsumH] at hsp; omega
            have hex_lo : ∃ clo ∈ univ \ H8, load clo ≤ 6 := by
              by_contra hno; push Not at hno
              have hge14 : 14 ≤ ∑ c ∈ univ \ H8, load c := by
                calc 14 = ∑ _c ∈ univ \ H8, 7 := by rw [sum_const, hcomp2, smul_eq_mul]
                  _ ≤ ∑ c ∈ univ \ H8, load c := sum_le_sum fun c hc => by have := hno c hc; omega
              omega
            obtain ⟨clo, hclo, hclo6⟩ := hex_lo
            have hclo_nH8 := (ms1 hclo).2
            have hclo_nSs : clo ∉ Sch s := fun hm => by
              have hc := clc (insert_subset (mf1 hsA4).2 (singleton_subset_iff.mpr hm))
              have hne : c4 ≠ clo := fun e => hclo_nH8 (e ▸ hc4H)
              rw [card_pair hne, hSch_s_1] at hc; omega
            have hclo_Fs : clo ∈ forb6 s := hforb_of_lo s hsP c4 (mf1 hsA4).2 (mf1 hc4H).2 clo hclo6 hclo_nSs
            have hsub3 : insert clo U5 ⊆ forb6 s := insert_subset hclo_Fs hU5_Fs
            have hle := clc hsub3
            rw [cin (fun hm => hclo_nH8 (hU5_sub_H8 hm)), hU5_2] at hle; omega
          ·
            obtain ⟨i4, hi4⟩ := card_pos.mp (by rw [cem hv0A4, hAc4_2]; omega : 0 < ((A c4).erase v0).card)
            have hi4_nev0 := (me1 hi4).1; have hi4A4 := mme hi4; have hi4P := (mf1 hi4A4).1
            have hi4In : i4 ∈ In1 := by
              rcases hneed_gt0 i4 hi4P (hA_pos c4 i4 hi4A4) with rfl | hD | hO | hQ | hI
              · exact absurd hi4A4 hsA4
              · rw [hD0_ne] at hD; exact absurd hD (nme i4)
              · rw [hOut0_eq] at hO; exact absurd (mg1 hO) hi4_nev0
              · exact absurd (mf1 hi4A4).2 (disjoint_right.mp (hSch_disj i4 hi4P) (hforb_q1 i4 hi4P (mf1 hQ).2))
              · exact hI
            have hi4_2 : (Sch i4).card = 2 := by
              rw [hSch_card i4 hi4P]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hi4In).1)).2,
                if_neg (me1 (mf1 hi4In).1).1, (mf1 hi4In).2.1, (mf1 hi4In).2.2]
            have hex_co : ∃ co ∈ U5, co ∉ Sch i4 := by
              by_contra hall; push Not at hall
              have hsub3 : insert c4 U5 ⊆ Sch i4 := insert_subset (mf1 hi4A4).2 fun c hc => hall c hc
              have hc := clc hsub3; rw [cin (notMem_erase c4 U), hU5_2, hi4_2] at hc; omega
            obtain ⟨co, hcoU5, hco_ni4⟩ := hex_co
            obtain ⟨csame, hcsame_eq⟩ := card_eq_one.mp (by rw [cem hcoU5, hU5_2] : (U5.erase co).card = 1)
            have hcsameU5 : csame ∈ U5 := mme (hcsame_eq.symm ▸ mem_singleton_self csame)
            have hcsame_ne := (me1 (hcsame_eq.symm ▸ mem_singleton_self csame)).1
            have hAc4_eq : A c4 = {v0, i4} := (escl
              (insert_subset hv0A4 (singleton_subset_iff.mpr hi4A4)) (by rw [card_pair hi4_nev0.symm]; exact hAc4_le2)).symm
            have hco_sub_same : (A co).erase v0 ⊆ (A csame).erase v0 := fun v hv => by
              have hv_nev0 := (me1 hv).1; have hvA := mme hv; have hvP := (mf1 hvA).1
              have hvn4 : v ∉ A c4 := fun hm => by
                rw [hAc4_eq] at hm; rcases mem_insert.mp hm with rfl | h2
                · exact hv_nev0 rfl
                · exact hco_ni4 ((mg1 h2) ▸ (mf1 hvA).2)
              rcases (hU5_prop co hcoU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, hsubU, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · rw [hOut0_eq] at hO; exact absurd (mg1 hO) hv_nev0
              · have h2 : (Sch v).card = 2 := by
                  rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hI).1)).2,
                    if_neg (me1 (mf1 hI).1).1, (mf1 hI).2.1, (mf1 hI).2.2]
                have hsub5 : Sch v ⊆ U5 := fun x hx => me2 ⟨fun e => hvn4 (mf2 ⟨hvP, e ▸ hx⟩), hsubU hx⟩
                have heq5 : Sch v = U5 := escl hsub5 (by omega)
                exact me2 ⟨hv_nev0, mf2 ⟨hvP, heq5.symm ▸ hcsameU5⟩⟩
              · exact absurd hQ (hno_OQ co hcoU5 v hvA)
            by_cases hcsame_i4 : csame ∈ Sch i4
            · have hi4_not : i4 ∉ (A co).erase v0 := fun hm => hco_ni4 (mf1 (mme hm)).2
              have hsub3 : insert i4 ((A co).erase v0) ⊆ (A csame).erase v0 :=
                insert_subset (me2 ⟨hi4_nev0, mf2 ⟨hi4P, hcsame_i4⟩⟩) hco_sub_same
              have hle := clc hsub3
              rw [cin hi4_not, cem (mf2 ⟨hv0P, hv0_eqU.symm ▸ mme hcoU5⟩),
                cem (mf2 ⟨hv0P, hv0_eqU.symm ▸ mme hcsameU5⟩),
                (hU5_prop co hcoU5).2.1, (hU5_prop csame hcsameU5).2.1] at hle; omega
            ·
              obtain ⟨i1, hi1, i2, hi2, hi12⟩ := one_lt_card.mp (by
                rw [cem (mf2 ⟨hv0P, hv0_eqU.symm ▸ mme hcoU5⟩), (hU5_prop co hcoU5).2.1]
                omega : 1 < ((A co).erase v0).card)
              have hi1_nev0 := (me1 hi1).1; have hi1A := mme hi1; have hi1P := (mf1 hi1A).1
              have hi2_nev0 := (me1 hi2).1; have hi2A := mme hi2; have hi2P := (mf1 hi2A).1
              have hIn_of_co : ∀ v ∈ (A co).erase v0, v ∈ In1 ∧ Sch v = U5 ∧ ∀ x ∈ Sch v, hit6 v x = 0 := fun v hv => by
                have hv_nev0 := (me1 hv).1; have hvA := mme hv; have hvP := (mf1 hvA).1
                have hvn4 : v ∉ A c4 := fun hm => by
                  rw [hAc4_eq] at hm; rcases mem_insert.mp hm with rfl | h2
                  · exact hv_nev0 rfl
                  · exact hco_ni4 ((mg1 h2) ▸ (mf1 hvA).2)
                rcases (hU5_prop co hcoU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, hsubU, _⟩ | ⟨hQ, _⟩⟩
                · rw [hD0_ne] at hD; exact absurd hD (nme v)
                · rw [hOut0_eq] at hO; exact absurd (mg1 hO) hv_nev0
                · have h2 : (Sch v).card = 2 := by
                    rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hI).1)).2,
                      if_neg (me1 (mf1 hI).1).1, (mf1 hI).2.1, (mf1 hI).2.2]
                  have heq5 : Sch v = U5 := escl (fun x hx => me2 ⟨fun e => hvn4 (mf2 ⟨hvP, e ▸ hx⟩), hsubU hx⟩) (by omega)
                  refine ⟨hI, heq5, fun x hx => ?_⟩
                  rcases (hU5_prop x (heq5 ▸ hx)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
                  · rw [hD0_ne] at hD; exact absurd hD (nme v)
                  · exact absurd (mf1 hO).1 (ms1 (mme (mf1 hI).1)).2
                  · exact hh
                  · exact absurd (mf1 hQ).1 (ms1 (mme (mf1 hI).1)).2
                · exact absurd hQ (hno_OQ co hcoU5 v hvA)
              obtain ⟨hi1In, hi1U5, hi1_hh0⟩ := hIn_of_co i1 hi1
              obtain ⟨_, hi2U5, _⟩ := hIn_of_co i2 hi2
              obtain ⟨hH8_4, hHit1, _⟩ := hIn1_H8 hH8_le4 i1 hi1In (hi1U5.symm ▸ hU5_sub_H8) hi1_hh0
              have hU_sub_H8 : U ⊆ H8 := by rw [← insert_erase hc4U]; exact insert_subset hc4H hU5_sub_H8
              obtain ⟨c3, hc3_eq⟩ := card_eq_one.mp (by rw [css hU_sub_H8, hH8_4, hU3] : (H8 \ U).card = 1)
              have hc3_mem : c3 ∈ H8 \ U := hc3_eq.symm ▸ mem_singleton_self c3
              have hc3H := (ms1 hc3_mem).1; have hc3nU := (ms1 hc3_mem).2
              have hc3ne4 : c3 ≠ c4 := fun e => hc3nU (e ▸ hc4U)
              have hAc3_3 : (A c3).card = 3 := by have h8 := (mf1 hc3H).2; dsimp only [load] at h8; rw [if_neg hc3ne4] at h8; omega
              have hc3_Hit1 : c3 ∈ Hit1 i1 := hHit1.symm ▸ ms2 ⟨hc3H, fun hm => hc3nU (mme (hi1U5 ▸ hm))⟩
              have hcomp2 : (univ \ H8).card = 2 := by rw [css (subset_univ H8), card_univ, Fintype.card_fin, hH8_4]
              have hsum_comp : ∑ c ∈ univ \ H8, load c ≤ 12 := by
                have hsumH : ∑ c ∈ H8, load c = 32 := by
                  calc ∑ c ∈ H8, load c = ∑ _c ∈ H8, 8 := sum_congr rfl fun c hc => (mf1 hc).2
                    _ = 32 := by rw [sum_const, hH8_4, smul_eq_mul]
                have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := load)
                rw [union_sdiff_of_subset (subset_univ H8), hsum_load, hsumH] at hsp; omega
              have hsn3 : s ∉ A c3 := fun hs3 => by
                have hi1nes := (me1 (mf1 hi1In).1).1
                have hi1no := (ms1 (mme (mf1 hi1In).1)).2
                have hi1d1 := (mf1 hi1In).2.1
                have hU5_Fs : U5 ⊆ forb6 s := fun c hcU5 => by
                  by_contra hnf
                  have hpen := (hupg i1 hi1P hi1nes hi1d1 c (hi1U5.symm ▸ hcU5) (hi1_hh0 c (hi1U5.symm ▸ hcU5)) c3 hc3_Hit1
                    (fun hm => hc3nU (mme (hi1U5 ▸ hm)))).2 s hs3 (hU5_prop c hcU5).2.2.1 hnf
                  simp only [pen, if_pos (Or.inl rfl), if_neg hi1no] at hpen; omega
                have hex_lo : ∃ clo ∈ univ \ H8, load clo ≤ 6 := by
                  by_contra hno; push Not at hno
                  have hge14 : 14 ≤ ∑ c ∈ univ \ H8, load c := by
                    calc 14 = ∑ _c ∈ univ \ H8, 7 := by rw [sum_const, hcomp2, smul_eq_mul]
                      _ ≤ ∑ c ∈ univ \ H8, load c := sum_le_sum fun c hc => by have := hno c hc; omega
                  omega
                obtain ⟨clo, hclo, hclo6⟩ := hex_lo
                have hclo_nH8 := (ms1 hclo).2
                have hclo_nSs : clo ∉ Sch s := fun hm => by
                  have hc := clc (insert_subset (mf1 hs3).2 (singleton_subset_iff.mpr hm))
                  have hne : c3 ≠ clo := fun e => hclo_nH8 (e ▸ hc3H)
                  rw [card_pair hne, hSch_s_1] at hc; omega
                have hclo_Fs : clo ∈ forb6 s := hforb_of_lo s hsP c3 (mf1 hs3).2 (mf1 hc3H).2 clo hclo6 hclo_nSs
                have hle := clc (insert_subset hclo_Fs hU5_Fs)
                rw [cin (fun hm => hclo_nH8 (hU5_sub_H8 hm)), hU5_2] at hle; omega
              have h5_sub : ({s, v0, i1, i2, i4} : Finset (Fin 13)) ⊆ P :=
                insert_subset hsP (insert_subset hv0P (insert_subset hi1P (insert_subset hi2P (singleton_subset_iff.mpr hi4P))))
              have hv0nes := (me1 (hOut_sub hv0O)).1
              have hi1nes := (me1 (mf1 hi1In).1).1
              have hi2nes := (me1 (mf1 (hIn_of_co i2 hi2).1).1).1
              have hi4nes := (me1 (mf1 hi4In).1).1
              have hi1_nei4 : i1 ≠ i4 := fun e => hco_ni4 (e ▸ (mf1 hi1A).2)
              have hi2_nei4 : i2 ≠ i4 := fun e => hco_ni4 (e ▸ (mf1 hi2A).2)
              have h5_card : ({s, v0, i1, i2, i4} : Finset (Fin 13)).card = 5 := by
                rw [cin (by simp [hv0nes.symm, hi1nes.symm, hi2nes.symm, hi4nes.symm]),
                  cin (by simp [hi1_nev0.symm, hi2_nev0.symm, hi4_nev0.symm]),
                  cin (by simp [hi12, hi1_nei4]), card_pair hi2_nei4]
              have hAc3_sub : (A c3).erase i4 ⊆ P \ {s, v0, i1, i2, i4} := fun v hv => by
                have hv_nei4 := (me1 hv).1; have hvA3 := mme hv
                refine ms2 ⟨(mf1 hvA3).1, fun hm => ?_⟩
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl
                · exact hsn3 hvA3
                · exact hc3nU (hv0_eqU ▸ (mf1 hvA3).2)
                · exact hc3nU (mme (hi1U5 ▸ (mf1 hvA3).2))
                · exact hc3nU (mme (hi2U5 ▸ (mf1 hvA3).2))
                · exact hv_nei4 rfl
              have hle_rem := clc hAc3_sub
              rw [css h5_sub, h5_card] at hle_rem
              have her3_ge2 : 2 ≤ ((A c3).erase i4).card := by
                by_cases h43 : i4 ∈ A c3
                · rw [cem h43, hAc3_3]
                · rw [erase_eq_of_notMem h43, hAc3_3]; omega
              have hP7 : P.card = 7 := by omega
              have h43 : i4 ∈ A c3 := by
                by_contra hnot; rw [erase_eq_of_notMem hnot, hAc3_3] at hle_rem; omega
              have hrem_eq : (A c3).erase i4 = P \ {s, v0, i1, i2, i4} :=
                escl hAc3_sub (by rw [css h5_sub, h5_card, hP7, cem h43, hAc3_3])
              obtain ⟨_, hsq1⟩ := hP7_bd hP7
              have hex_vq : ∃ vq ∈ P, q4 vq = 1 := by
                by_contra hnoq; push Not at hnoq
                have h0 : ∑ v ∈ P, q4 v = 0 := sum_eq_zero fun v hv => by
                  have := hq4_le_dT v hv; have := hdT_le1 v hv; have := hnoq v hv; omega
                omega
              obtain ⟨vq, hvqP, hvq1⟩ := hex_vq
              have hvq_rem : vq ∈ (A c3).erase i4 := hrem_eq.symm ▸ ms2 ⟨hvqP, fun hm => by
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h1 | h2 | h3 | h4 | h5
                · rw [h1] at hvq1; omega
                · rw [h2] at hvq1; omega
                · have := (mf1 hi1In).2.2; rw [h3] at hvq1; omega
                · have := (mf1 (hIn_of_co i2 hi2).1).2.2; rw [h4] at hvq1; omega
                · have := (mf1 hi4In).2.2; rw [h5] at hvq1; omega⟩
              have hvqA3 : vq ∈ A c3 := mme hvq_rem
              have hvqO : vq ∈ Out := by
                by_contra hno
                have h0 : need6 vq = 0 := by
                  dsimp only [need6]; rw [if_neg hno, hall_d1 vq hvqP, hvq1]; split_ifs <;> omega
                have := hA_pos c3 vq hvqA3; omega
              have hex_lo : ∃ clo ∈ univ \ H8, load clo ≤ 6 := by
                by_contra hno; push Not at hno
                have hge14 : 14 ≤ ∑ c ∈ univ \ H8, load c := by
                  calc 14 = ∑ _c ∈ univ \ H8, 7 := by rw [sum_const, hcomp2, smul_eq_mul]
                    _ ≤ ∑ c ∈ univ \ H8, load c := sum_le_sum fun c hc => by have := hno c hc; omega
                omega
              obtain ⟨clo, hclo, hclo6⟩ := hex_lo
              have hclo_nH8 := (ms1 hclo).2
              have hvq_Sch1 : (Sch vq).card = 1 := by rw [hSch_card vq hvqP]; dsimp only [need6]; rw [if_pos hvqO, hvq1]
              have hclo_nSvq : clo ∉ Sch vq := fun hm => by
                have hc := clc (insert_subset (mf1 hvqA3).2 (singleton_subset_iff.mpr hm))
                have hne_c : c3 ≠ clo := fun e => hclo_nH8 (e ▸ hc3H)
                rw [card_pair hne_c, hvq_Sch1] at hc; omega
              have hclo_Fvq : clo ∈ forb6 vq := hforb_of_lo vq hvqP c3 (mf1 hvqA3).2 (mf1 hc3H).2 clo hclo6 hclo_nSvq
              have hU5_nHit : ∀ c ∈ U5, c ∉ Hit1 vq := fun c hcU5 hcH => by
                have hc1_v : hit6 vq c = 1 := (mf1 hcH).2
                have hcnF : c ∉ forb6 vq := hhit_nforb vq c hc1_v
                have hvnA : vq ∉ A c := fun hm => by
                  have hc2 := clc (insert_subset (mf1 hvqA3).2 (singleton_subset_iff.mpr (mf1 hm).2))
                  rw [card_pair (fun e => hc3nU (mme (e ▸ hcU5))), hvq_Sch1] at hc2; omega
                have hpen := (hupg i1 hi1P hi1nes (mf1 hi1In).2.1 c (hi1U5.symm ▸ hcU5) (hi1_hh0 c (hi1U5.symm ▸ hcU5))
                  c3 hc3_Hit1 (fun hm => hc3nU (mme (hi1U5 ▸ hm)))).2 vq hvqA3 hvnA hcnF
                have hvqnes := (me1 (hOut_sub hvqO)).1
                have hvq_cond : ¬ (vq = s ∨ dT vq = 0) := fun h => h.elim hvqnes (by have := hall_d1 vq hvqP; omega)
                simp only [pen, if_neg hvq_cond, if_pos hvqO, hc1_v,
                  if_neg (ms1 (mme (mf1 hi1In).1)).2] at hpen; omega
              have hHit_sub : Hit1 vq ⊆ univ \ insert clo (insert c4 U5) := fun x hx => by
                refine ms2 ⟨mem_univ x, fun hm => ?_⟩
                rcases mem_insert.mp hm with rfl | h2
                · exact hhit_nforb vq x (mf1 hx).2 hclo_Fvq
                · rcases mem_insert.mp h2 with rfl | h3
                  · exact hhit_nforb vq x (mf1 hx).2 (hforb_q1 vq hvqP hvq1)
                  · exact hU5_nHit x h3 hx
              have hle := clc hHit_sub
              have hc4_4 : (insert clo (insert c4 U5)).card = 4 := by
                rw [cin (fun hm => by
                  rcases mem_insert.mp hm with rfl | h2
                  · exact hclo_nH8 hc4H
                  · exact hclo_nH8 (hU5_sub_H8 h2)),
                  cin (notMem_erase c4 U), hU5_2]
              rw [css (subset_univ _), card_univ, Fintype.card_fin, hc4_4] at hle
              have h3 := hhit_lb vq hvqP (hall_d1 vq hvqP); rw [hvq1] at h3; omega
        ·
          have hAc4_1 : A c4 = {v0} := eq_singleton_iff_unique_mem.mpr ⟨hv0A4, fun v hv => by
            by_contra hne
            have hge2 := clc (insert_subset hv0A4 (singleton_subset_iff.mpr hv)); rw [card_pair (Ne.symm hne)] at hge2
            have := hAc4_le2; exact hc4H (mf2 ⟨mem_univ c4, by dsimp only [load]; rw [if_pos rfl]; omega⟩)⟩
          have hex_i1 : ∃ i1 ∈ A c1, i1 ∈ In1 := by
            by_contra hno; push Not at hno
            have hsub : A c1 ⊆ Out := fun v hv => by
              rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact (mf1 hO).1
              · exact absurd hI (hno v hv)
              · exact (mf1 hQ).1
            have := (clc hsub).trans hOut_le2; have := (hU5_prop c1 hc1U5).2.1; omega
          obtain ⟨i1, hi1A, hi1In⟩ := hex_i1
          have hi1P := (mf1 hi1A).1; have hi1nes := (me1 (mf1 hi1In).1).1
          have hi1no := (ms1 (mme (mf1 hi1In).1)).2
          have hi1d1 := (mf1 hi1In).2.1; have hi1q0 := (mf1 hi1In).2.2
          have hi1_U5 : Sch i1 = U5 := by
            rcases (hU5_prop c1 hc1U5).2.2.2 i1 hi1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsubU, _⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme i1)
            · exact absurd (mf1 hO).1 hi1no
            · have hnc4 : c4 ∉ Sch i1 := fun hc4S => by
                have hm : i1 ∈ A c4 := mf2 ⟨hi1P, hc4S⟩
                rw [hAc4_1] at hm; exact hi1no ((mg1 hm) ▸ hv0O)
              have h2 : (Sch i1).card = 2 := by rw [hSch_card i1 hi1P]; dsimp only [need6]; rw [if_neg hi1no, if_neg hi1nes, hi1d1, hi1q0]
              exact escl (fun x hx => me2 ⟨fun e => hnc4 (e ▸ hx), hsubU hx⟩) (by omega)
            · exact absurd (mf1 hQ).1 hi1no
          have hi1_hh0 : ∀ x ∈ Sch i1, hit6 i1 x = 0 := fun x hx => by
            rcases (hU5_prop x (hi1_U5 ▸ hx)).2.2.2 i1 (mf2 ⟨hi1P, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme i1)
            · exact absurd (mf1 hO).1 hi1no
            · exact hh
            · exact absurd (mf1 hQ).1 hi1no
          obtain ⟨hH8_4, hHit1, _⟩ := hIn1_H8 hH8_le4 i1 hi1In (hi1_U5.symm ▸ hU5_sub_H8) hi1_hh0
          have hsumH12 : ∑ c ∈ H8, (A c).card = 12 := by
            calc ∑ c ∈ H8, (A c).card = ∑ _c ∈ H8, 3 := sum_congr rfl fun c hc => by
                  have hne4 : c ≠ c4 := fun e => hc4H (e ▸ hc)
                  have h8 := (mf1 hc).2; dsimp only [load] at h8; rw [if_neg hne4] at h8; omega
              _ = 12 := by rw [sum_const, hH8_4, smul_eq_mul]
          have hcomp2 : (univ \ H8).card = 2 := by rw [css (subset_univ H8), card_univ, Fintype.card_fin, hH8_4]
          have hc4_comp : c4 ∈ univ \ H8 := ms2 ⟨mem_univ c4, hc4H⟩
          obtain ⟨c6, hc6_eq⟩ := card_eq_one.mp (by rw [cem hc4_comp, hcomp2] : ((univ \ H8).erase c4).card = 1)
          have hc6m : c6 ∈ (univ \ H8).erase c4 := hc6_eq.symm ▸ mem_singleton_self c6
          have hc6ne4 := (me1 hc6m).1; have hc6nH8 := (ms1 (mme hc6m)).2
          have hAc6_emp : A c6 = ∅ := card_eq_zero.mp (by
            have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := fun c => (A c).card)
            have heq : univ \ H8 = {c4, c6} := by rw [← insert_erase hc4_comp, hc6_eq]
            rw [union_sdiff_of_subset (subset_univ H8), hsum_a_eq, hsumH12, heq, sum_pair hc6ne4.symm, hAc4_1, card_singleton] at hsp
            omega)
          have hload_c6 : load c6 = 5 := by dsimp only [load]; rw [if_neg hc6ne4, hAc6_emp, card_empty]
          obtain ⟨cs, hcsS⟩ := card_pos.mp (by omega : 0 < (Sch s).card)
          have hcsH8 : cs ∈ H8 := by
            by_contra hnH
            have hm : cs ∈ univ \ H8 := ms2 ⟨mem_univ cs, hnH⟩
            have heq : univ \ H8 = {c4, c6} := by rw [← insert_erase hc4_comp, hc6_eq]
            rw [heq] at hm; rcases mem_insert.mp hm with hcs4' | h2
            · have : s ∈ A c4 := mf2 ⟨hsP, hcs4' ▸ hcsS⟩
              rw [hAc4_1] at this; exact (me1 (hOut_sub hv0O)).1 (mg1 this).symm
            · exact nme s (hAc6_emp ▸ mf2 ⟨hsP, (mg1 h2) ▸ hcsS⟩)
          have hcs_nU5 : cs ∉ U5 := disjoint_left.mp hSch_s_disj_U5 hcsS
          have hcs_Hit1 : cs ∈ Hit1 i1 := hHit1.symm ▸ ms2 ⟨hcsH8, fun hm => hcs_nU5 (hi1_U5 ▸ hm)⟩
          have hU5_Fs : U5 ⊆ forb6 s := fun c hcU5 => by
            by_contra hnf
            have hpen := (hupg i1 hi1P hi1nes hi1d1 c (hi1_U5.symm ▸ hcU5) (hi1_hh0 c (hi1_U5.symm ▸ hcU5)) cs hcs_Hit1
              (fun hm => hcs_nU5 (hi1_U5 ▸ hm))).2 s (mf2 ⟨hsP, hcsS⟩) (hU5_prop c hcU5).2.2.1 hnf
            simp only [pen, if_pos (Or.inl rfl), if_neg hi1no] at hpen; omega
          have hc6_Fs : c6 ∈ forb6 s := hforb_of_lo s hsP cs hcsS (mf1 hcsH8).2 c6 (by omega)
            (fun hm => nme s (hAc6_emp ▸ mf2 ⟨hsP, hm⟩))
          have hle := clc (insert_subset hc6_Fs hU5_Fs)
          rw [cin (fun hm => hc6nH8 (hU5_sub_H8 hm)), hU5_2] at hle; omega
      ·
        have hc4H : c4 ∈ H8 := mf2 ⟨mem_univ c4, hc4_8⟩
        have hIn_good : ∀ v ∈ In1, (Sch v ∩ U).Nonempty → Sch v ⊆ H8 ∧ ∀ x ∈ Sch v, hit6 v x = 0 := fun v hvIn hne => by
          obtain ⟨c, hc⟩ := hne
          have hvc := (mi1 hc).1; have hcU := (mi1 hc).2
          have hvP := (ms1 (mme (mf1 hvIn).1)).1
          have hvno := (ms1 (mme (mf1 hvIn).1)).2
          have hsubU : Sch v ⊆ U := by
            by_cases hc4e : c = c4
            · rcases hcl4 v (mf2 ⟨hvP, hc4e ▸ hvc⟩) with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 hvno
              · exact hs
            · rcases (hU5_prop c (me2 ⟨hc4e, hcU⟩)).2.2.2 v (mf2 ⟨hvP, hvc⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 hvno
              · exact hs
              · exact absurd (mf1 hQ).1 hvno
          have hU_sub_H8 : U ⊆ H8 := by rw [← insert_erase hc4U]; exact insert_subset hc4H hU5_sub_H8
          refine ⟨hsubU.trans hU_sub_H8, fun x hx => ?_⟩
          by_cases hx4 : x = c4
          · rcases hcl4 v (mf2 ⟨hvP, hx4 ▸ hx⟩) with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact absurd (mf1 hO).1 hvno
            · exact hx4.symm ▸ hh
          · rcases (hU5_prop x (me2 ⟨hx4, hsubU hx⟩)).2.2.2 v (mf2 ⟨hvP, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact absurd (mf1 hO).1 hvno
            · exact hh
            · exact absurd (mf1 hQ).1 hvno
        have hex_In : ∃ v ∈ A c4, v ∈ In1 := by
          by_contra hno; push Not at hno
          have hsub : A c4 ⊆ Out0 := fun v hv => by
            rcases hcl4 v hv with ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩
            · rw [hD0_ne] at hD; exact absurd hD (nme v)
            · exact hO
            · exact absurd hI (hno v hv)
          have := (clc hsub).trans hoq0_le1; omega
        obtain ⟨v0i, hv0iA, hv0iIn⟩ := hex_In
        have hv0iP := (mf1 hv0iA).1
        have hS0_2 : (Sch v0i).card = 2 := by
          rw [hSch_card v0i hv0iP]; dsimp only [need6]; rw [if_neg (ms1 (mme (mf1 hv0iIn).1)).2,
            if_neg (me1 (mf1 hv0iIn).1).1, (mf1 hv0iIn).2.1, (mf1 hv0iIn).2.2]
        obtain ⟨cm, hcm⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter U (Sch v0i)
          have hi := (clc (inter_subset_right (s₁ := U) (s₂ := Sch v0i))).trans (le_of_eq hS0_2)
          omega : 0 < (U \ Sch v0i).card)
        have hcmU := (ms1 hcm).1; have hcm_nS0 := (ms1 hcm).2
        have hcm_ne4 : cm ≠ c4 := fun e => hcm_nS0 (e ▸ (mf1 hv0iA).2)
        have hcmU5 : cm ∈ U5 := me2 ⟨hcm_ne4, hcmU⟩
        have hsub : A cm ⊆ Out0 := fun v hv => by
          rcases (hU5_prop cm hcmU5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, hh0⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v)
          · exact hO
          · exfalso
            have heq := hIn1_clone hH8_le4 v hI v0i hv0iIn
              (hIn_good v hI ⟨cm, mi2 ⟨(mf1 hv).2, hcmU⟩⟩).1
              (hIn_good v0i hv0iIn ⟨c4, mi2 ⟨(mf1 hv0iA).2, hc4U⟩⟩).1
              (hIn_good v hI ⟨cm, mi2 ⟨(mf1 hv).2, hcmU⟩⟩).2
              (hIn_good v0i hv0iIn ⟨c4, mi2 ⟨(mf1 hv0iA).2, hc4U⟩⟩).2
            exact hcm_nS0 (heq ▸ (mf1 hv).2)
          · exact absurd (hno_OutQ1_if_H8_4_c4 hH8_le4 hc4H v hQ cm (mf1 hv).2 (hU5_prop cm hcmU5).1 hh0) id
        have hle := (clc hsub).trans hoq0_le1; have := (hU5_prop cm hcmU5).2.1; omega
    ·
      have hU_eq : U = U5 := by dsimp only [U5]; rw [erase_eq_of_notMem hc4U]
      have hex_i1 : ∃ i1 ∈ A c1, i1 ∈ In1 := by
        by_contra hno; push Not at hno
        have hsub : A c1 ⊆ Out := fun v hv => by
          rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v)
          · exact (mf1 hO).1
          · exact absurd hI (hno v hv)
          · exact (mf1 hQ).1
        have := (clc hsub).trans hOut_le2; have := (hU5_prop c1 hc1U5).2.1; omega
      obtain ⟨i1, hi1A, hi1In⟩ := hex_i1
      have hi1P := (mf1 hi1A).1; have hi1nes := (me1 (mf1 hi1In).1).1
      have hi1no := (ms1 (mme (mf1 hi1In).1)).2
      have hi1d1 := (mf1 hi1In).2.1; have hi1q0 := (mf1 hi1In).2.2
      have hi1_U5 : Sch i1 = U5 := by
        rcases (hU5_prop c1 hc1U5).2.2.2 i1 hi1A with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsubU, _⟩ | ⟨hQ, _⟩⟩
        · rw [hD0_ne] at hD; exact absurd hD (nme i1)
        · exact absurd (mf1 hO).1 hi1no
        · have h2 : (Sch i1).card = 2 := by rw [hSch_card i1 hi1P]; dsimp only [need6]; rw [if_neg hi1no, if_neg hi1nes, hi1d1, hi1q0]
          exact escl (hU_eq ▸ hsubU) (by omega)
        · exact absurd (mf1 hQ).1 hi1no
      have hi1_hh0 : ∀ x ∈ Sch i1, hit6 i1 x = 0 := fun x hx => by
        rcases (hU5_prop x (hi1_U5 ▸ hx)).2.2.2 i1 (mf2 ⟨hi1P, hx⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, _, hh⟩ | ⟨hQ, _⟩⟩
        · rw [hD0_ne] at hD; exact absurd hD (nme i1)
        · exact absurd (mf1 hO).1 hi1no
        · exact hh
        · exact absurd (mf1 hQ).1 hi1no
      obtain ⟨hH8_4, hHit1, _⟩ := hIn1_H8 hH8_le4 i1 hi1In (hi1_U5.symm ▸ hU5_sub_H8) hi1_hh0
      have hcomp2 : (univ \ H8).card = 2 := by rw [css (subset_univ H8), card_univ, Fintype.card_fin, hH8_4]
      have hsum_comp_load : ∑ c ∈ univ \ H8, load c ≤ 12 := by
        have hsumH : ∑ c ∈ H8, load c = 32 := by
          calc ∑ c ∈ H8, load c = ∑ _c ∈ H8, 8 := sum_congr rfl fun c hc => (mf1 hc).2
            _ = 32 := by rw [sum_const, hH8_4, smul_eq_mul]
        have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := load)
        rw [union_sdiff_of_subset (subset_univ H8), hsum_load, hsumH] at hsp; omega
      have hs_not_H8 : ∀ c ∈ H8, s ∉ A c := fun c hcH hsA => by
        have hcn5 : c ∉ U5 := fun h5 => (hU5_prop c h5).2.2.1 hsA
        have hc_Hit1 : c ∈ Hit1 i1 := hHit1.symm ▸ ms2 ⟨hcH, fun hm => hcn5 (hi1_U5 ▸ hm)⟩
        have hU5_Fs : U5 ⊆ forb6 s := fun x hxU5 => by
          by_contra hnf
          have hpen := (hupg i1 hi1P hi1nes hi1d1 x (hi1_U5.symm ▸ hxU5) (hi1_hh0 x (hi1_U5.symm ▸ hxU5)) c hc_Hit1
            (fun hm => hcn5 (hi1_U5 ▸ hm))).2 s hsA (hU5_prop x hxU5).2.2.1 hnf
          simp only [pen, if_pos (Or.inl rfl), if_neg hi1no] at hpen; omega
        have hex_lo : ∃ clo ∈ univ \ H8, load clo ≤ 6 := by
          by_contra hno; push Not at hno
          have hge14 : 14 ≤ ∑ x ∈ univ \ H8, load x := by
            calc 14 = ∑ _x ∈ univ \ H8, 7 := by rw [sum_const, hcomp2, smul_eq_mul]
              _ ≤ ∑ x ∈ univ \ H8, load x := sum_le_sum fun x hx => by have := hno x hx; omega
          omega
        obtain ⟨clo, hclo, hclo6⟩ := hex_lo
        have hclo_nH8 := (ms1 hclo).2
        have hclo_nSs : clo ∉ Sch s := fun hm => by
          have hc := clc (insert_subset (mf1 hsA).2 (singleton_subset_iff.mpr hm))
          have hne_c : c ≠ clo := fun e => hclo_nH8 (e ▸ hcH)
          rw [card_pair hne_c, hSch_s_1] at hc; omega
        have hclo_Fs : clo ∈ forb6 s := hforb_of_lo s hsP c (mf1 hsA).2 (mf1 hcH).2 clo hclo6 hclo_nSs
        have hle := clc (insert_subset hclo_Fs hU5_Fs)
        rw [cin (fun hm => hclo_nH8 (hU5_sub_H8 hm)), hU5_2] at hle; omega
      obtain ⟨cs, hcsS⟩ := card_pos.mp (by omega : 0 < (Sch s).card)
      have hcs_nH8 : cs ∉ H8 := fun hcH => hs_not_H8 cs hcH (mf2 ⟨hsP, hcsS⟩)
      have hsumH_a : ∑ c ∈ H8, (A c).card = 12 - if c4 ∈ H8 then 1 else 0 := by
        have hpt : ∀ c ∈ H8, (A c).card + (if c = c4 then 1 else 0) = 3 := fun c hc => by
          have h8 := (mf1 hc).2; dsimp only [load] at h8; split_ifs at h8 ⊢ <;> omega
        have hs := sum_congr rfl hpt
        rw [sum_add_distrib, sum_const, hH8_4, smul_eq_mul, sum_ite_eq' H8 c4] at hs
        split_ifs at hs ⊢ <;> omega
      have hsum_comp_a : ∑ c ∈ univ \ H8, (A c).card ≤ 1 + if c4 ∈ H8 then 1 else 0 := by
        have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := fun c => (A c).card)
        rw [union_sdiff_of_subset (subset_univ H8), hsum_a_eq, hsumH_a] at hsp
        split_ifs at hsp ⊢ <;> omega
      have hex_clo : ∃ clo ∈ univ \ H8, load clo ≤ 6 ∧ ∀ w ∈ P, w ≠ s → clo ∉ Sch w := by
        obtain ⟨co, hco_eq⟩ := card_eq_one.mp (by rw [cem (ms2 ⟨mem_univ cs, hcs_nH8⟩), hcomp2] :
          ((univ \ H8).erase cs).card = 1)
        have hco_m : co ∈ (univ \ H8).erase cs := hco_eq.symm ▸ mem_singleton_self co
        have hco_ne := (me1 hco_m).1; have hco_nH8 := (ms1 (mme hco_m)).2
        have heq_comp : univ \ H8 = {cs, co} := by rw [← insert_erase (ms2 ⟨mem_univ cs, hcs_nH8⟩), hco_eq]
        rw [heq_comp, sum_pair hco_ne.symm] at hsum_comp_a
        have hAcs_ge1 : 1 ≤ (A cs).card := card_pos.mpr ⟨s, mf2 ⟨hsP, hcsS⟩⟩
        by_cases hco0 : (A co).card = 0
        · refine ⟨co, mme hco_m, by dsimp only [load]; rw [hco0]; split_ifs <;> omega,
            fun w hwP _ hm => nme w ((card_eq_zero.mp hco0) ▸ mf2 ⟨hwP, hm⟩)⟩
        ·
          have hc4H : c4 ∈ H8 := by by_contra h; rw [if_neg h] at hsum_comp_a; omega
          have hcs_ne4 : cs ≠ c4 := fun e => hcs_nH8 (e ▸ hc4H)
          have hAcs_eq : A cs = {s} := eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨hsP, hcsS⟩, fun w hw => by
            by_contra hne
            have hsub2 : ({s, w} : Finset (Fin 13)) ⊆ A cs := insert_subset (mf2 ⟨hsP, hcsS⟩) (singleton_subset_iff.mpr hw)
            have hc := clc hsub2
            rw [card_pair (Ne.symm hne)] at hc; rw [if_pos hc4H] at hsum_comp_a; omega⟩
          refine ⟨cs, ms2 ⟨mem_univ cs, hcs_nH8⟩, by dsimp only [load]; rw [if_neg hcs_ne4, hAcs_eq, card_singleton],
            fun w hwP hne hm => hne (mg1 (hAcs_eq ▸ mf2 ⟨hwP, hm⟩))⟩
      obtain ⟨clo, hclo_mem, hclo6, hclo_nS⟩ := hex_clo
      have hclo_nH8 := (ms1 hclo_mem).2
      have hH8_rem_eq : H8 \ U5 = Hit1 i1 := by rw [hHit1, hi1_U5]
      have hH8_rem2 : (H8 \ U5).card = 2 := by rw [css hU5_sub_H8, hH8_4, hU5_2]
      by_cases hO0_U : (Out0 ∩ A c1).Nonempty
      · obtain ⟨v0, hv0⟩ := hO0_U
        have hv0O0 := (mi1 hv0).1; have hv0A1 := (mi1 hv0).2
        have hv0O := (mf1 hv0O0).1; have hv0q0 := (mf1 hv0O0).2
        have hv0P := mme (hOut_sub hv0O); have hv0nes := (me1 (hOut_sub hv0O)).1
        have hOut0_eq : Out0 = {v0} := eq_singleton_iff_unique_mem.mpr ⟨hv0O0, fun x hx => by
          by_contra hne; have hc := clc (insert_subset hv0O0 (singleton_subset_iff.mpr hx))
          rw [card_pair (Ne.symm hne)] at hc; omega⟩
        have hOQ1_le1 : OutQ1.card ≤ 1 := by have h1 : 1 ≤ Out0.card := card_pos.mpr ⟨v0, hv0O0⟩; omega
        have hv0_U5_hh0 : U5 ⊆ Sch v0 ∧ hit6 v0 c1 = 0 ∧ hit6 v0 c2 = 0 := by
          rcases (hU5_prop c1 hc1U5).2.2.2 v0 hv0A1 with ⟨_, ⟨hD, _⟩ | ⟨_, hsubU | ⟨h2, hh1⟩⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v0)
          · have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0]
            have := clc hsubU; rw [hU_eq, hU5_2] at this; omega
          · have hUsub : U5 ⊆ Sch v0 := (escl (inter_subset_right (s₁ := Sch v0) (s₂ := U5)) (by rw [hU_eq] at h2; omega)) ▸ inter_subset_left
            have hh2 : hit6 v0 c2 = 0 := by
              rcases (hU5_prop c2 hc2U5).2.2.2 v0 (mf2 ⟨hv0P, hUsub hc2U5⟩) with ⟨_, ⟨hD, _⟩ | ⟨_, hsubU' | ⟨_, hh⟩⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v0)
              · have h3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0]
                have := clc hsubU'; rw [hU_eq, hU5_2] at this; omega
              · exact hh
              · exact absurd hv0O (ms1 (mme (mf1 hI).1)).2
              · have := (mf1 hQ).2; omega
            exact ⟨hUsub, hh1, hh2⟩
          · exact absurd hv0O (ms1 (mme (mf1 hI).1)).2
          · have := (mf1 hQ).2; omega
        obtain ⟨hv0_U5, hh0_1, hh0_2⟩ := hv0_U5_hh0
        have hv0_S3 : (Sch v0).card = 3 := by rw [hSch_card v0 hv0P]; dsimp only [need6]; rw [if_pos hv0O, hv0q0]
        have hHit_v0_pos : 0 < (Hit1 v0 \ Sch v0).card := by
          have hsub_i : Hit1 v0 ∩ Sch v0 ⊆ Sch v0 \ U5 := fun x hx =>
            ms2 ⟨(mi1 hx).2, fun h5 => by
              rw [hU5_eq] at h5; rcases mem_insert.mp h5 with rfl | h2
              · have := (mf1 (mi1 hx).1).2; omega
              · have := (mf1 (mi1 hx).1).2; rw [mg1 h2] at this; omega⟩
          have hi_le1 : (Hit1 v0 ∩ Sch v0).card ≤ 1 :=
            (clc hsub_i).trans (by rw [css hv0_U5, hv0_S3, hU5_2])
          have hsd := card_sdiff_add_card_inter (Hit1 v0) (Sch v0)
          have h2lb := hhit_lb v0 hv0P (hall_d1 v0 hv0P); rw [hv0q0] at h2lb; omega
        obtain ⟨c', hc'⟩ := card_pos.mp hHit_v0_pos
        have hc'H_v0 := (ms1 hc').1; have hc'_nSv0 := (ms1 hc').2
        have hc'H8 : c' ∈ H8 := mf2 ⟨mem_univ c', by
          have h1 := (hupg v0 hv0P hv0nes (hall_d1 v0 hv0P) c1 (hv0_U5 hc1U5) hh0_1 c' hc'H_v0 hc'_nSv0).1
          have hc18 := (hU5_prop c1 hc1U5).1; have hle := hload_le8 c'; change load c' ≤ 8 at hle; omega⟩
        have hAc'_sub : A c' ⊆ OutQ1 := fun w hw => by
          have hwP := (mf1 hw).1; have hwc' := (mf1 hw).2
          have hwnes : w ≠ s := fun e => hs_not_H8 c' hc'H8 (e ▸ hw)
          have hwnv0 : w ≠ v0 := fun e => hc'_nSv0 (e ▸ hwc')
          by_cases hwO : w ∈ Out
          · have hq1 : q4 w = 1 := by
              by_contra hne; have := hq4_le_dT w hwP; have := hall_d1 w hwP
              have hm : w ∈ Out0 := mf2 ⟨hwO, by omega⟩
              rw [hOut0_eq] at hm; exact hwnv0 (mg1 hm)
            exact mf2 ⟨hwO, hq1⟩
          · exfalso
            have hw_nU5 : ∀ c ∈ U5, w ∉ A c := fun c hcU5 hwc => by
              rcases (hU5_prop c hcU5).2.2.2 w hwc with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hsubU, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme w)
              · exact hwO (mf1 hO).1
              · exact hc'_nSv0 (hv0_U5 (hU_eq ▸ hsubU hwc'))
              · exact hwO (mf1 hQ).1
            have hU5_Fw : U5 ⊆ forb6 w := fun c hcU5 => by
              by_contra hnf
              have hh_c : hit6 v0 c = 0 := by rw [hU5_eq] at hcU5; rcases mem_insert.mp hcU5 with rfl | h2; exact hh0_1; exact (mg1 h2) ▸ hh0_2
              have hpen := (hupg v0 hv0P hv0nes (hall_d1 v0 hv0P) c (hv0_U5 hcU5) hh_c c' hc'H_v0 hc'_nSv0).2 w hw (hw_nU5 c hcU5) hnf
              dsimp only [pen] at hpen; rw [if_pos hv0O] at hpen
              have hle1 : (if w = s ∨ dT w = 0 then 0 else if w ∈ Out then 10 * (1 - hit6 w c) else 1 - hit6 w c) ≤ 1 := by
                rw [if_neg (by have := hall_d1 w hwP; omega), if_neg hwO]; omega
              omega
            have hclo_Fw : clo ∈ forb6 w := hforb_of_lo w hwP c' hwc' (mf1 hc'H8).2 clo hclo6 (hclo_nS w hwP hwnes)
            have hle := clc (insert_subset hclo_Fw hU5_Fw)
            rw [cin (fun hm => hclo_nH8 (hU5_sub_H8 hm)), hU5_2] at hle
            have := hforb_d1 w hwP (hall_d1 w hwP); omega
        have hle1 := (clc hAc'_sub).trans hOQ1_le1
        have hge2 : 2 ≤ (A c').card := by have h8 := (mf1 hc'H8).2; dsimp only [load] at h8; split_ifs at h8 <;> omega
        omega
      ·
        rw [not_nonempty_iff_eq_empty] at hO0_U
        have hO0_nU5 : ∀ v ∈ Out0, ∀ c ∈ U5, v ∉ A c := fun v hvO0 c hcU5 hvA => by
          have hvP := (mf1 hvA).1; have hvO := (mf1 hvO0).1; have hvq0 := (mf1 hvO0).2
          rcases (hU5_prop c hcU5).2.2.2 v hvA with ⟨_, ⟨hD, _⟩ | ⟨_, hsubU | ⟨h2, _⟩⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
          · rw [hD0_ne] at hD; exact absurd hD (nme v)
          · have h3 : (Sch v).card = 3 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos hvO, hvq0]
            have := clc hsubU; rw [hU_eq, hU5_2] at this; omega
          · have hUsub : U5 ⊆ Sch v := (escl (inter_subset_right (s₁ := Sch v) (s₂ := U5)) (by rw [hU_eq] at h2; omega)) ▸ inter_subset_left
            exact nme v (hO0_U ▸ mi2 ⟨hvO0, mf2 ⟨hvP, hUsub hc1U5⟩⟩)
          · exact absurd hvO (ms1 (mme (mf1 hI).1)).2
          · have := (mf1 hQ).2; omega
        by_cases hc4H : c4 ∈ H8
        ·
          have hclo_ne4 : clo ≠ c4 := fun e => hclo_nH8 (e ▸ hc4H)
          have hno_OQ_rem : ∀ c' ∈ H8 \ U5, ∀ oq ∈ OutQ1, oq ∉ A c' := fun c' hc' oq hoq hoqA => by
            have hc'H8 := (ms1 hc').1; have hc'n5 := (ms1 hc').2
            have hoqO := (mf1 hoq).1; have hoq1 := (mf1 hoq).2
            have hoqP := mme (hOut_sub hoqO); have hoqnes := (me1 (hOut_sub hoqO)).1
            have hc'_Hit1 : c' ∈ Hit1 i1 := hH8_rem_eq ▸ hc'
            have hoq_Sch1 : (Sch oq).card = 1 := by rw [hSch_card oq hoqP]; dsimp only [need6]; rw [if_pos hoqO, hoq1]
            have hU5_nHit : ∀ c ∈ U5, c ∉ Hit1 oq := fun c hcU5 hcH => by
              have hc1_v : hit6 oq c = 1 := (mf1 hcH).2
              have hcnF : c ∉ forb6 oq := hhit_nforb oq c hc1_v
              have hnA : oq ∉ A c := fun hm => by
                have hc2 := clc (insert_subset (mf1 hoqA).2 (singleton_subset_iff.mpr (mf1 hm).2))
                have hne_c : c' ≠ c := fun e => hc'n5 (e.symm ▸ hcU5)
                rw [card_pair hne_c, hoq_Sch1] at hc2; omega
              have hpen := (hupg i1 hi1P hi1nes hi1d1 c (hi1_U5.symm ▸ hcU5) (hi1_hh0 c (hi1_U5.symm ▸ hcU5)) c' hc'_Hit1
                (fun hm => hc'n5 (hi1_U5 ▸ hm))).2 oq hoqA hnA hcnF
              have hoq_cond : ¬ (oq = s ∨ dT oq = 0) := fun h => h.elim hoqnes (by have := hall_d1 oq hoqP; omega)
              simp only [pen, if_neg hoq_cond, if_pos hoqO, hc1_v, if_neg hi1no] at hpen; omega
            have hclo_F : clo ∈ forb6 oq := hforb_of_lo oq hoqP c' (mf1 hoqA).2 (mf1 hc'H8).2 clo hclo6 (hclo_nS oq hoqP hoqnes)
            have hHit_sub : Hit1 oq ⊆ univ \ insert clo (insert c4 U5) := fun x hx => by
              refine ms2 ⟨mem_univ x, fun hm => ?_⟩
              rcases mem_insert.mp hm with rfl | h2
              · exact hhit_nforb oq x (mf1 hx).2 hclo_F
              · rcases mem_insert.mp h2 with rfl | h3
                · exact hhit_nforb oq x (mf1 hx).2 (hforb_q1 oq hoqP hoq1)
                · exact hU5_nHit x h3 hx
            have hle := clc hHit_sub
            have h4c : (insert clo (insert c4 U5)).card = 4 := by
              rw [cin (fun hm => by rcases mem_insert.mp hm with rfl | h2; exact hclo_ne4 rfl; exact hclo_nH8 (hU5_sub_H8 h2)),
                cin (notMem_erase c4 U), hU5_2]
            rw [css (subset_univ _), card_univ, Fintype.card_fin, h4c] at hle
            have h3 := hhit_lb oq hoqP (hall_d1 oq hoqP); rw [hoq1] at h3; omega
          let InU := In1.filter fun v => c1 ∈ Sch v
          have hInU_eq : ∀ v ∈ In1, (c1 ∈ Sch v ∨ c2 ∈ Sch v) → Sch v = U5 := fun v hv hor => by
            have hvP := (ms1 (mme (mf1 hv).1)).1
            have hvno := (ms1 (mme (mf1 hv).1)).2
            have hvnes := (me1 (mf1 hv).1).1
            have h2 : (Sch v).card = 2 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_neg hvno, if_neg hvnes, (mf1 hv).2.1, (mf1 hv).2.2]
            rcases hor with h1 | h2'
            · rcases (hU5_prop c1 hc1U5).2.2.2 v (mf2 ⟨hvP, h1⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 hvno
              · exact escl (hU_eq ▸ hs) (by omega)
              · exact absurd (mf1 hQ).1 hvno
            · rcases (hU5_prop c2 hc2U5).2.2.2 v (mf2 ⟨hvP, h2'⟩) with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨_, hs, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd (mf1 hO).1 hvno
              · exact escl (hU_eq ▸ hs) (by omega)
              · exact absurd (mf1 hQ).1 hvno
          have hU5_cnt : 6 ≤ 2 * InU.card + OutQ1.card := by
            have h1 : A c1 ⊆ InU ∪ OutQ1.filter (fun v => c1 ∈ Sch v) := fun v hv => by
              rcases (hU5_prop c1 hc1U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd hv (hO0_nU5 v hO c1 hc1U5)
              · exact mem_union_left _ (mf2 ⟨hI, (mf1 hv).2⟩)
              · exact mem_union_right _ (mf2 ⟨hQ, (mf1 hv).2⟩)
            have h2 : A c2 ⊆ InU ∪ OutQ1.filter (fun v => c2 ∈ Sch v) := fun v hv => by
              rcases (hU5_prop c2 hc2U5).2.2.2 v hv with ⟨_, ⟨hD, _⟩ | ⟨hO, _⟩ | ⟨hI, _, _⟩ | ⟨hQ, _⟩⟩
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact absurd hv (hO0_nU5 v hO c2 hc2U5)
              · exact mem_union_left _ (mf2 ⟨hI, (hInU_eq v hI (Or.inr (mf1 hv).2)).symm ▸ hc1U5⟩)
              · exact mem_union_right _ (mf2 ⟨hQ, (mf1 hv).2⟩)
            have hdj_oq : Disjoint (OutQ1.filter fun v => c1 ∈ Sch v) (OutQ1.filter fun v => c2 ∈ Sch v) :=
              disjoint_filter.mpr fun v hv h1' h2' => by
                have hvP := mme (hOut_sub (mf1 hv).1)
                have hsc1 : (Sch v).card = 1 := by rw [hSch_card v hvP]; dsimp only [need6]; rw [if_pos (mf1 hv).1, (mf1 hv).2]
                have hc := clc (insert_subset h1' (singleton_subset_iff.mpr h2')); rw [card_pair hc12, hsc1] at hc; omega
            have hoq_le : (OutQ1.filter fun v => c1 ∈ Sch v).card + (OutQ1.filter fun v => c2 ∈ Sch v).card ≤ OutQ1.card := by
              rw [← cud hdj_oq]; exact clc (union_subset (filter_subset _ _) (filter_subset _ _))
            have hc1 := (clc h1).trans (card_union_le _ _)
            have hc2 := (clc h2).trans (card_union_le _ _)
            have ha1 := (hU5_prop c1 hc1U5).2.1; have ha2 := (hU5_prop c2 hc2U5).2.1; omega
          have hrem_cnt : 5 ≤ 2 * ((In1 \ InU).card + Out0.card) := by
            have hsum5 : ∑ c ∈ H8 \ U5, (A c).card = 5 := by
              have hsp := sum_union (disjoint_sdiff_self_right : Disjoint U5 (H8 \ U5)) (f := fun c => (A c).card)
              have hsumU5 : ∑ c ∈ U5, (A c).card = 6 := by
                rw [hU5_eq, sum_pair hc12, (hU5_prop c1 hc1U5).2.1, (hU5_prop c2 hc2U5).2.1]
              rw [union_sdiff_of_subset hU5_sub_H8, hsumH_a, if_pos hc4H, hsumU5] at hsp; omega
            have hsub_c : ∀ c ∈ H8 \ U5, A c ⊆ (In1 \ InU) ∪ Out0 := fun c hc v hv => by
              have hvP := (mf1 hv).1
              rcases hneed_gt0 v hvP (hA_pos c v hv) with rfl | hD | hO | hQ | hI
              · exact absurd hv (hs_not_H8 c (ms1 hc).1)
              · rw [hD0_ne] at hD; exact absurd hD (nme v)
              · exact mem_union_right _ hO
              · exact absurd hv (hno_OQ_rem c hc v hQ)
              · refine mem_union_left _ (ms2 ⟨hI, fun hm => ?_⟩)
                exact (ms1 hc).2 ((hInU_eq v hI (Or.inl (mf1 hm).2)) ▸ (mf1 hv).2)
            have hle := sum_le_sum fun c hc => (clc (hsub_c c hc)).trans (card_union_le _ _)
            rw [hsum5, sum_const, hH8_rem2, smul_eq_mul] at hle; exact hle
          have hIn1_sp : InU.card + (In1 \ InU).card = In1.card := by
            have h := card_sdiff_add_card_eq_card (filter_subset (fun v => c1 ∈ Sch v) In1)
            change (In1 \ InU).card + InU.card = In1.card at h; omega
          by_cases hOQ2 : OutQ1.card = 2
          · have hO0_0 : Out0.card = 0 := by omega
            have hIn1_le4 : In1.card ≤ 4 := by
              have hdj : Disjoint In1 OutQ1 := disjoint_left.mpr fun v h1 h2 =>
                (ms1 (mme (mf1 h1).1)).2 (mf1 h2).1
              have hsub : In1 ∪ OutQ1 ⊆ P.erase s := union_subset
                (fun v hv => me2 ⟨(me1 (mf1 hv).1).1, (ms1 (mme (mf1 hv).1)).1⟩)
                (fun v hv => hOut_sub (mf1 hv).1)
              have hc := clc hsub; rw [cud hdj, cem hsP] at hc; omega
            omega
          · omega
        ·
          have hsum_rem_eq1 : ∑ c ∈ univ \ H8, (A c).card = 1 := by
            rw [if_neg hc4H] at hsum_comp_a
            have hcs_pos : 1 ≤ (A cs).card := card_pos.mpr ⟨s, mf2 ⟨hsP, hcsS⟩⟩
            have hge1 : 1 ≤ ∑ c ∈ univ \ H8, (A c).card :=
              hcs_pos.trans (single_le_sum (fun c _ => Nat.zero_le (A c).card) (ms2 ⟨mem_univ cs, hcs_nH8⟩))
            omega
          have hOut0_emp : Out0 = ∅ := eq_empty_iff_forall_notMem.mpr fun v0 hv0 => by
            have hv0O := (mf1 hv0).1; have hv0q0 := (mf1 hv0).2
            have hv0P := mme (hOut_sub hv0O); have hv0nes := (me1 (hOut_sub hv0O)).1
            have hsub : Sch v0 ⊆ H8 \ U5 := fun c hc => by
              refine ms2 ⟨?_, fun h5 => hO0_nU5 v0 hv0 c h5 (mf2 ⟨hv0P, hc⟩)⟩
              by_contra hnH
              by_cases hccs : c = cs
              · have hsub2 : ({s, v0} : Finset (Fin 13)) ⊆ A cs :=
                  insert_subset (mf2 ⟨hsP, hcsS⟩) (singleton_subset_iff.mpr (mf2 ⟨hv0P, hccs ▸ hc⟩))
                have hge2 := clc hsub2; rw [card_pair hv0nes.symm] at hge2
                have hle := single_le_sum (fun x _ => Nat.zero_le (A x).card) (ms2 ⟨mem_univ cs, hcs_nH8⟩); omega
              · have hsub2 : ({cs, c} : Finset (Fin 6)) ⊆ univ \ H8 :=
                  insert_subset (ms2 ⟨mem_univ cs, hcs_nH8⟩) (singleton_subset_iff.mpr (ms2 ⟨mem_univ c, hnH⟩))
                have hge2 : (A cs).card + (A c).card ≤ ∑ x ∈ univ \ H8, (A x).card := by
                  rw [← sum_pair (f := fun x => (A x).card) (Ne.symm hccs)]; exact sum_le_sum_of_subset hsub2
                have h1 : 1 ≤ (A cs).card := card_pos.mpr ⟨s, mf2 ⟨hsP, hcsS⟩⟩
                have h2 : 1 ≤ (A c).card := card_pos.mpr ⟨v0, mf2 ⟨hv0P, hc⟩⟩; omega
            have hle := clc hsub
            rw [hH8_rem2, hSch_card v0 hv0P] at hle; dsimp only [need6] at hle; rw [if_pos hv0O, hv0q0] at hle; omega
          have hsum_need13 : ∑ v ∈ P, need6 v = 13 := by
            have hsp := sum_union (disjoint_sdiff_self_right : Disjoint H8 (univ \ H8)) (f := fun c => (A c).card)
            rw [union_sdiff_of_subset (subset_univ H8), hsum_a_eq, hsumH_a, if_neg hc4H, hsum_rem_eq1] at hsp; omega
          have hsum_ub : ∑ v ∈ P, need6 v ≤ 1 + 2 * In1.card + OutQ1.card := by
            have hpt : ∀ v ∈ P, need6 v ≤ (if v = s then 1 else 0) + (if v ∈ In1 then 2 else 0) + (if v ∈ OutQ1 then 1 else 0) := fun v hv => by
              by_cases hpos : 0 < need6 v
              · rcases hneed_gt0 v hv hpos with rfl | hD | hO | hQ | hI
                · rw [if_pos rfl]; dsimp only [need6]; rw [if_neg hsno, if_pos rfl, hds1, hsq0]; omega
                · rw [hD0_ne] at hD; exact absurd hD (nme v)
                · rw [hOut0_emp] at hO; exact absurd hO (nme v)
                · rw [if_pos hQ]; dsimp only [need6]; rw [if_pos (mf1 hQ).1, (mf1 hQ).2]; omega
                · rw [if_pos hI]; dsimp only [need6]
                  rw [if_neg (ms1 (mme (mf1 hI).1)).2,
                    if_neg (me1 (mf1 hI).1).1, (mf1 hI).2.1, (mf1 hI).2.2]; omega
              · omega
            have hs := sum_le_sum hpt
            simp only [sum_add_distrib] at hs
            have h1 : ∑ v ∈ P, (if v = s then 1 else 0) = 1 := by
              rw [sum_boole, Nat.cast_id]
              have : P.filter (fun v => v = s) = {s} := eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨hsP, rfl⟩, fun _ h => (mf1 h).2⟩
              rw [this, card_singleton]
            have h2 : ∑ v ∈ P, (if v ∈ In1 then 2 else 0) = 2 * In1.card := by
              have : ∀ v ∈ P, (if v ∈ In1 then 2 else 0) = 2 * if v ∈ In1 then 1 else 0 := fun v _ => by split_ifs <;> rfl
              rw [sum_congr rfl this, ← mul_sum, sum_boole, Nat.cast_id, filter_mem_eq_inter,
                inter_eq_right.mpr (fun v hv => (ms1 (mme (mf1 hv).1)).1)]
            have h3 : ∑ v ∈ P, (if v ∈ OutQ1 then 1 else 0) = OutQ1.card := by
              rw [sum_boole, Nat.cast_id, filter_mem_eq_inter,
                inter_eq_right.mpr (fun v hv => mme (hOut_sub (mf1 hv).1))]
            rw [h1, h2, h3] at hs; exact hs
          have hIn1_OQ_le6 : In1.card + OutQ1.card ≤ 6 := by
            have hdj : Disjoint In1 OutQ1 := disjoint_left.mpr fun v h1 h2 =>
              (ms1 (mme (mf1 h1).1)).2 (mf1 h2).1
            have hsub : In1 ∪ OutQ1 ⊆ P.erase s := union_subset
              (fun v hv => me2 ⟨(me1 (mf1 hv).1).1, (ms1 (mme (mf1 hv).1)).1⟩)
              (fun v hv => hOut_sub (mf1 hv).1)
            have hc := clc hsub; rw [cud hdj, cem hsP] at hc; omega
          have hIn1_le5 : In1.card ≤ 5 := by omega
          omega
end E19D6N4OptAPeelOne
namespace E19D6N4OptACloseOne
open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4C3One E19D6N4OptAOne E19D6N4OptAT0One E19D6N4OptAPeelOne
open scoped Classical
set_option maxHeartbeats 2400000 in
lemma close_k7_T7_notC2_n4_1 {L : Finset Block13} (H : D6Star L)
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
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t) : False := by
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' := univ.erase H.v0
  let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
  let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P := V'.filter fun v => dT v ≤ 1
  obtain ⟨b4, hb4_eq⟩ := card_eq_one.mp hn4_1
  have hb4_mem : b4 ∈ T.filter fun b => b.card = 4 := hb4_eq.symm ▸ mem_singleton_self b4
  have hb4_T : b4 ∈ T := (mf1 hb4_mem).1
  have hb4_4 : b4.card = 4 := (mf1 hb4_mem).2
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hd3_V' : ∀ v ∈ V', (L3.filter fun b => v ∈ b).card = 1 + dT v := fun v hv => by
    have hvne := (me1 hv).1
    have hdj : Disjoint (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) (T.filter fun b => v ∈ b) :=
      disjoint_left.mpr fun b h1 h2 => (mf1 (hT_sub (mf1 h2).1)).2 (mf1 h1).2.1
    have hun : (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) ∪ (T.filter fun b => v ∈ b) = L3.filter fun b => v ∈ b := by
      ext b; simp only [mem_union, mem_filter, hT_def, L3]
      constructor
      · rintro (⟨h1, _, h3⟩ | ⟨⟨h1, _⟩, h3⟩) <;> exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; by_cases hv0 : H.v0 ∈ b; exact Or.inl ⟨h1, hv0, h3⟩; exact Or.inr ⟨⟨h1, hv0⟩, h3⟩
    have hstar1 : (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) = {H.starTri (H.colOf v)} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨H.hstar_mem _, H.hstar_v0 _, H.hcol_mem v hvne⟩, fun b hb => ?_⟩
      obtain ⟨c, rfl⟩ := H.hstar_all b (mf1 hb).1 (mf1 hb).2.1
      rw [H.hcol_unique v hvne c (mf1 hb).2.2]
    rw [← hun, cud hdj, hstar1, card_singleton]
  have hd3_v0 : (L3.filter fun b => H.v0 ∈ b).card = 6 := by
    have heq : L3.filter (fun b => H.v0 ∈ b) = univ.image H.starTri := by
      ext b; simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; obtain ⟨c, hc⟩ := H.hstar_all b h1 h2; exact ⟨c, hc⟩
      · rintro ⟨c, rfl⟩; exact ⟨H.hstar_mem c, H.hstar_v0 c⟩
    rw [heq, card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin]
  have hd2_v0 : (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e).card = 0 := by
    have h := deg_le_12_any L hsize hlin hcov H.v0; change _ + 2 * (L3.filter fun b => H.v0 ∈ b).card ≤ 12 at h; rw [hd3_v0] at h; omega
  have hbuild_c3 : ∀ (t0 : Block13) (ht0T : t0 ∈ T) (f : ↑(T.erase t0) → Fin 6),
      Function.Injective f → (∀ t : ↑(T.erase t0), f t ∈ H.avail t.1) →
      ∃ (blk : Fin 6 → Block13) (c3 : ↑L3 → Fin 7),
        Function.Injective blk ∧ (∀ c : Fin 6, blk c ∈ T.erase t0) ∧ (∀ c : Fin 6, c ∈ H.avail (blk c)) ∧
        (∀ t ∈ T.erase t0, ∃ c : Fin 6, blk c = t) ∧
        (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ A : ↑L3, ∀ c : Fin 6, c3 A = c.castSucc → A.1 = H.starTri c ∨ A.1 = blk c) ∧
        (∀ A : ↑L3, c3 A = Fin.last 6 → A.1 = t0) := fun t0 ht0T f hfinj hfav => by
    have hT'6 : (T.erase t0).card = 6 := by rw [cem ht0T, hT7]
    have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_coe, hT'6, Fintype.card_fin]⟩
    let eqv : ↑(T.erase t0) ≃ Fin 6 := Equiv.ofBijective f hfbij
    let blk : Fin 6 → Block13 := fun c => (eqv.symm c).1
    have hblk_inj : Function.Injective blk := fun c1 c2 h => eqv.symm.injective (Subtype.ext h)
    have hblk_mem : ∀ c : Fin 6, blk c ∈ T.erase t0 := fun c => (eqv.symm c).2
    have hblk_av : ∀ c : Fin 6, c ∈ H.avail (blk c) := fun c => by
      have := hfav (eqv.symm c)
      have heq : f (eqv.symm c) = c := eqv.apply_symm_apply c
      rwa [heq] at this
    have hblk_surj : ∀ t ∈ T.erase t0, ∃ c : Fin 6, blk c = t := fun t ht => ⟨eqv ⟨t, ht⟩, by simp [blk]⟩
    let c3 : ↑L3 → Fin 7 := fun A =>
      if h0 : H.v0 ∈ A.1 then (H.hstar_all A.1 A.2 h0).choose.castSucc
      else if ht : A.1 = t0 then Fin.last 6
      else (f ⟨A.1, me2 ⟨ht, by rw [hT_def]; exact mf2 ⟨A.2, h0⟩⟩⟩).castSucc
    have hc3_star : ∀ A : ↑L3, ∀ h0 : H.v0 ∈ A.1, H.starTri (H.hstar_all A.1 A.2 h0).choose = A.1 :=
      fun A h0 => (H.hstar_all A.1 A.2 h0).choose_spec
    have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hne hceq => by
      dsimp only [c3] at hceq
      by_cases hA0 : H.v0 ∈ A.1
      · rw [dif_pos hA0] at hceq
        by_cases hB0 : H.v0 ∈ B.1
        · rw [dif_pos hB0] at hceq
          have hceq' := Fin.castSucc_inj.mp hceq
          exact hAB (Subtype.ext ((hc3_star A hA0).symm.trans (by rw [hceq', hc3_star B hB0])))
        · rw [dif_neg hB0] at hceq
          by_cases hBt : B.1 = t0
          · rw [dif_pos hBt] at hceq; exact (Fin.castSucc_ne_last _) hceq
          · rw [dif_neg hBt] at hceq
            have hceq' := Fin.castSucc_inj.mp hceq
            have hBav := hfav ⟨B.1, me2 ⟨hBt, by rw [hT_def]; exact mf2 ⟨B.2, hB0⟩⟩⟩
            rw [← hceq'] at hBav
            have hnhit := (ms1 hBav).2
            have hhit : (H.hstar_all A.1 A.2 hA0).choose ∈ H.hit B.1 :=
              (H.hit_mem_iff B.1 hB0 _).mpr (by rw [hc3_star A hA0, inter_comm]; exact hne)
            exact hnhit hhit
      · rw [dif_neg hA0] at hceq
        by_cases hAt : A.1 = t0
        · rw [dif_pos hAt] at hceq
          by_cases hB0 : H.v0 ∈ B.1
          · rw [dif_pos hB0] at hceq; exact (Fin.castSucc_ne_last _).symm hceq
          · rw [dif_neg hB0] at hceq
            by_cases hBt : B.1 = t0
            · exact hAB (Subtype.ext (hAt.trans hBt.symm))
            · rw [dif_neg hBt] at hceq; exact (Fin.castSucc_ne_last _).symm hceq
        · rw [dif_neg hAt] at hceq
          by_cases hB0 : H.v0 ∈ B.1
          · rw [dif_pos hB0] at hceq
            have hceq' := Fin.castSucc_inj.mp hceq
            have hAav := hfav ⟨A.1, me2 ⟨hAt, by rw [hT_def]; exact mf2 ⟨A.2, hA0⟩⟩⟩
            rw [hceq'] at hAav
            have hnhit := (ms1 hAav).2
            have hhit : (H.hstar_all B.1 B.2 hB0).choose ∈ H.hit A.1 :=
              (H.hit_mem_iff A.1 hA0 _).mpr (by rw [hc3_star B hB0]; exact hne)
            exact hnhit hhit
          · rw [dif_neg hB0] at hceq
            by_cases hBt : B.1 = t0
            · rw [dif_pos hBt] at hceq; exact (Fin.castSucc_ne_last _) hceq
            · rw [dif_neg hBt] at hceq
              have hceq' := Fin.castSucc_inj.mp hceq
              have := congrArg Subtype.val (hfinj hceq')
              exact hAB (Subtype.ext this)
    have hc3_c : ∀ A : ↑L3, ∀ c : Fin 6, c3 A = c.castSucc → A.1 = H.starTri c ∨ A.1 = blk c := fun A c hc => by
      dsimp only [c3] at hc; split_ifs at hc with h0 ht
      · left; have hce := Fin.castSucc_inj.mp hc; rw [← hce, hc3_star A h0]
      · exact absurd hc (Fin.castSucc_ne_last _).symm
      · right; have hce := Fin.castSucc_inj.mp hc
        have heq : (⟨A.1, me2 ⟨ht, by rw [hT_def]; exact mf2 ⟨A.2, h0⟩⟩⟩ : ↑(T.erase t0)) = eqv.symm c := by
          apply eqv.injective; simpa [eqv] using hce
        exact (congrArg Subtype.val heq)
    have hc3_last : ∀ A : ↑L3, c3 A = Fin.last 6 → A.1 = t0 := fun A hc => by
      dsimp only [c3] at hc; split_ifs at hc with h0 ht
      · exact absurd hc (Fin.castSucc_ne_last _)
      · exact ht
      · exact absurd hc (Fin.castSucc_ne_last _)
    exact ⟨blk, c3, hblk_inj, hblk_mem, hblk_av, hblk_surj, hc3_prop, hc3_c, hc3_last⟩
  by_cases hall_q1 : ∀ v ∈ P, q4 v = 1
  ·
    have hex_t0 : ∃ t0 ∈ T, t0.card = 3 ∧
        ∃ f : ↑(T.erase t0) → Fin 6, Function.Injective f ∧ ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1 := by
      by_cases hPne : P.Nonempty
      · obtain ⟨s0, hs0⟩ := hPne
        obtain ⟨t0, ht0T, ht03, _, _, _, _, _, f, hfi, hfa⟩ :=
          exists_good_triple_t0_n4_1 H hlin hb4 T hT_sub hT7 hn4_1 hnoC2 b4 hb4_T hb4_4 s0 hs0
        exact ⟨t0, ht0T, ht03, f, hfi, hfa⟩
      ·
        exfalso
        rw [not_nonempty_iff_eq_empty] at hPne
        have hge2 : ∀ v ∈ V', 2 ≤ dT v := fun v hv => by
          by_contra hlt; exact nme v (hPne ▸ mf2 ⟨hv, by omega⟩)
        have hsum22 : ∑ v ∈ V', dT v = 22 := by
          have h1 := sum_deg_eq_cards H hb4 T hT_sub
          change ∑ v ∈ V', dT v = 3 * T.card + (T.filter fun b => b.card = 4).card at h1; omega
        have hsum24 : 24 ≤ ∑ v ∈ V', dT v := by
          calc 24 = ∑ _v ∈ V', 2 := by rw [sum_const, cem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ v ∈ V', dT v := sum_le_sum hge2
        omega
    obtain ⟨t0, ht0T, ht03, f, hfinj, hfav⟩ := hex_t0
    obtain ⟨blk, c3, _, _, _, _, hc3_prop, hc3_c, hc3_last⟩ := hbuild_c3 t0 ht0T f hfinj hfav
    have ht0_neb4 : t0 ≠ b4 := fun e => by rw [e, hb4_4] at ht03; omega
    have hP_sub_b4 : P ⊆ b4 := fun v hv => by
      have hq1 := hall_q1 v hv
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < q4 v)
      have hxT4 := (mf1 hx).1; have hvx := (mf1 hx).2
      rw [hb4_eq] at hxT4; exact (mg1 hxT4) ▸ hvx
    have hP_le4 : P.card ≤ 4 := (clc hP_sub_b4).trans (le_of_eq hb4_4)
    have hP_disj_t0 : ∀ v ∈ P, v ∉ t0 := fun v hv hvt0 => by
      have hd1 := (mf1 hv).2
      have hsub : ({b4, t0} : Finset Block13) ⊆ T.filter fun b => v ∈ b :=
        insert_subset (mf2 ⟨hb4_T, hP_sub_b4 hv⟩) (singleton_subset_iff.mpr (mf2 ⟨ht0T, hvt0⟩))
      have hc := clc hsub; rw [card_pair ht0_neb4.symm] at hc; dsimp only [dT] at hd1; omega
    let S7 : Fin 7 → Block13 := fun c =>
      if h : c.1 < 6 then insert H.v0 ((H.starTri ⟨c.1, h⟩).erase H.v0 ∪ blk ⟨c.1, h⟩) else t0
    let cols1 : Fin 1 → Fin 7 := fun _ => Fin.last 6
    let A1 : Fin 1 → Block13 := fun _ => P
    let need1 : Fin 13 → ℕ := fun v => if v ∈ P then 1 else 0
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
      build_precover_dynamic_future L S7 cols1 (fun a b _ => Subsingleton.elim a b) need1 A1
        (fun v => by
          dsimp only [need1]; split_ifs with hvP
          · exact card_pos.mpr ⟨0, mf2 ⟨mem_univ _, hvP⟩⟩
          · exact Nat.zero_le _)
        (fun t => by
          obtain ⟨r, g, hginj, hgimg, hgsc⟩ := exists_staircase_enum P (fun _ => 4) fun b => by
            by_cases hb4' : b < 4
            · rw [filter_eq_empty_iff.mpr (fun _ _ => by omega), card_empty]; exact Nat.zero_le _
            · exact (clc (filter_subset _ _)).trans (by omega)
          refine ⟨r, g, hginj, hgimg, fun i => ?_⟩
          have hgiP : g i ∈ P := hgimg.symm ▸ mem_image_of_mem g (mem_univ i)
          have hgiV' := (mf1 hgiP).1
          have hq1 := hall_q1 (g i) hgiP
          have hd1 : dT (g i) = 1 := by
            have hle := (mf1 hgiP).2; have hge : 1 ≤ dT (g i) := card_pos.mpr ⟨b4, mf2 ⟨hb4_T, hP_sub_b4 hgiP⟩⟩
            dsimp only [dT] at hle hge ⊢; omega
          have hd2 := hd2_formula (g i) hgiV'
          have hav := avail_lb_no_v0 hlin t0 (g i) (hP_disj_t0 (g i) hgiP)
          have hSlast : S7 (cols1 t) = t0 := by dsimp only [S7, cols1]; rw [dif_neg (by simp)]
          have hmin0 : min (univ.filter fun t' : Fin 1 => t'.1 < t.1 ∧ g i ∉ S7 (cols1 t')).card
              (need1 (g i) - 1 - (univ.filter fun t' : Fin 1 => t.1 < t'.1 ∧ g i ∈ A1 t').card) = 0 := by
            have : need1 (g i) = 1 := if_pos hgiP; rw [this]; simp
          rw [hSlast, hmin0, add_zero]
          have hsc := hgsc i; omega)
    have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he => by
      have hdisj := (hN0_disjS (c3 A) e he).symm
      by_cases hlt : (c3 A).1 < 6
      · have hc : c3 A = (⟨(c3 A).1, hlt⟩ : Fin 6).castSucc := Fin.ext rfl
        have hS : S7 (c3 A) = insert H.v0 ((H.starTri ⟨(c3 A).1, hlt⟩).erase H.v0 ∪ blk ⟨(c3 A).1, hlt⟩) := by
          dsimp only [S7]; rw [dif_pos hlt]
        rw [hS] at hdisj
        rcases hc3_c A ⟨(c3 A).1, hlt⟩ hc with hA | hA
        · refine hdisj.mono_left fun x hx => ?_
          rw [hA] at hx; by_cases hx0 : x = H.v0
          · exact hx0 ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _ (me2 ⟨hx0, hx⟩))
        · exact hdisj.mono_left (hA ▸ fun x hx => mem_insert_of_mem (mem_union_right _ hx))
      · have hcl : c3 A = Fin.last 6 := Fin.ext (by have := (c3 A).2; change (c3 A).1 = 6; omega)
        have hS : S7 (c3 A) = t0 := by dsimp only [S7]; rw [dif_neg hlt]
        rw [hS] at hdisj; exact (hc3_last A hcl) ▸ hdisj
    refine close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match hN0_disjB hN0_pdisj H.v0 ?_ ?_
    · intro v hv3
      by_cases hv0 : v = H.v0
      · subst hv0; change (L3.filter fun b => H.v0 ∈ b).card ≤ 2 at hv3; omega
      · have hvV' : v ∈ V' := me2 ⟨hv0, mem_univ v⟩
        change (L3.filter fun b => v ∈ b).card ≤ 2 at hv3
        have h3 := hd3_V' v hvV'; have hvP : v ∈ P := mf2 ⟨hvV', by omega⟩
        have hq1 := hall_q1 v hvP
        have hd1 : dT v = 1 := by
          have hle := (mf1 hvP).2; have hge : 1 ≤ dT v := card_pos.mpr ⟨b4, mf2 ⟨hb4_T, hP_sub_b4 hvP⟩⟩
          dsimp only [dT] at hle hge ⊢; omega
        have hd2 := hd2_formula v hvV'
        have hcov1 := hN0_cov v; dsimp only [need1] at hcov1; rw [if_pos hvP] at hcov1
        have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
        omega
    · intro v h10 hvne
      have hvV' : v ∈ V' := me2 ⟨hvne, mem_univ v⟩
      change 10 ≤ (L3.filter fun b => v ∈ b).card + (L.filter fun e => e.card = 2 ∧ v ∈ e).card at h10
      have h3 := hd3_V' v hvV'; have hd2 := hd2_formula v hvV'
      have hvP : v ∈ P := mf2 ⟨hvV', by omega⟩
      have hq1 := hall_q1 v hvP
      have hqd : q4 v ≤ dT v := clc (filter_subset_filter _ (filter_subset _ _))
      omega
  push Not at hall_q1
  obtain ⟨v_q0, hvq0P, hvq0_ne1⟩ := hall_q1
  have hvq0_0 : q4 v_q0 = 0 := by
    have : q4 v_q0 ≤ 1 := (clc (filter_subset (fun b => v_q0 ∈ b) (T.filter fun b => b.card = 4))).trans (le_of_eq hn4_1)
    omega
  have hex_s0 : ∃ s0 ∈ P, q4 s0 = 0 ∧ ∀ v ∈ P, dT v = 0 → dT s0 = 0 := by
    by_cases hd0 : ∃ v ∈ P, dT v = 0
    · obtain ⟨u, huP, hu0⟩ := hd0
      have huq0 : q4 u = 0 := by have := clc (filter_subset_filter (fun b => u ∈ b) (filter_subset (fun b => b.card = 4) T)); dsimp only [dT, q4] at hu0 ⊢; omega
      exact ⟨u, huP, huq0, fun _ _ _ => hu0⟩
    · push Not at hd0; exact ⟨v_q0, hvq0P, hvq0_0, fun v hv h0 => absurd h0 (hd0 v hv)⟩
  obtain ⟨s0, hs0P, hs0q0, hs0_d0⟩ := hex_s0
  obtain ⟨t0, ht0T, ht03, ht0P_le1, hs0_nt0, hhit_P6, hhit_P7_1, hb4_hit_P7_2, f, hfinj, hfav⟩ :=
    exists_good_triple_t0_n4_1 H hlin hb4 T hT_sub hT7 hn4_1 hnoC2 b4 hb4_T hb4_4 s0 hs0P
  obtain ⟨s, Out, hsP, hsq0, hs_nt0, hs_d0, hOut_sub, hOut_le2, hOut_P5, ht0P_sub, hOut_d1, hoq0_le1,
      hsum_le15, hsum_oq0_le16, h3sum_le46, hst_t0⟩ :=
    opta_choose_Out_s_n4_1 H hlin hb4 T hT_sub hT7 hn4_1 b4 hb4_T hb4_4 t0 ht0T ht03 ht0P_le1
      s0 hs0P hs0q0 hs0_d0 hs0_nt0 hhit_P6 hhit_P7_1 hb4_hit_P7_2
  obtain ⟨blk, c3, hblk_inj, hblk_mem, hblk_av, hblk_surj, hc3_prop, hc3_c, hc3_last⟩ := hbuild_c3 t0 ht0T f hfinj hfav
  have ht0_neb4 : t0 ≠ b4 := fun e => by rw [e, hb4_4] at ht03; omega
  obtain ⟨c4, hc4_eq⟩ := hblk_surj b4 (me2 ⟨ht0_neb4.symm, hb4_T⟩)
  let Sc := fun c : Fin 6 => (H.starTri c).erase H.v0 ∪ blk c
  have hSc_card : ∀ c : Fin 6, (Sc c).card = if c = c4 then 6 else 5 := fun c => by
    have hdj : Disjoint ((H.starTri c).erase H.v0) (blk c) := disjoint_left.mpr fun x h1 h2 => by
      have hhit : c ∈ H.hit (blk c) := (H.hit_mem_iff (blk c) (mf1 (hT_sub (mme (hblk_mem c)))).2 c).mpr
        ⟨x, mi2 ⟨h2, (me1 h1).2⟩⟩
      exact (ms1 (hblk_av c)).2 hhit
    rw [cud hdj, cem (H.hstar_v0 c), H.hstar_card c]
    by_cases hc : c = c4
    · rw [if_pos hc, hc, hc4_eq, hb4_4]
    · rw [if_neg hc]
      have hne : blk c ≠ b4 := fun e => hc (hblk_inj (e.trans hc4_eq.symm))
      have h3 := (mf1 (mf1 (hT_sub (mme (hblk_mem c)))).1).2
      have h4 := hb4 (blk c) (mf1 (mf1 (hT_sub (mme (hblk_mem c)))).1).1
      have hne4 : (blk c).card ≠ 4 := fun h => hne (mg1 (hb4_eq ▸ mf2 ⟨mme (hblk_mem c), h⟩))
      omega
  let forb6 := fun v : Fin 13 => univ.filter fun c : Fin 6 => v ∈ Sc c
  let need6 := fun v : Fin 13 =>
    if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0
  let hit6 := fun (v : Fin 13) (c : Fin 6) =>
    if c ∈ forb6 v then 0 else if ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty then 1 else 0
  let pen := fun (v : Fin 13) (c : Fin 6) =>
    if v = s ∨ dT v = 0 then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c
  have hforb_d0 : ∀ v ∈ P, dT v = 0 → (forb6 v).card = 1 := fun v hv hd0 => by
    have hvne := (me1 (mf1 hv).1).1
    have heq : forb6 v = {H.colOf v} := eq_singleton_iff_unique_mem.mpr
      ⟨mf2 ⟨mem_univ _, mem_union_left _ (me2 ⟨hvne, H.hcol_mem v hvne⟩)⟩, fun c hc => by
        rcases mu1 (mf1 hc).2 with h1 | h2
        · exact (H.hcol_unique v hvne c (me1 h1).2).symm
        · exfalso; have hpos : 1 ≤ dT v := card_pos.mpr ⟨blk c, mf2 ⟨mme (hblk_mem c), h2⟩⟩; omega⟩
    rw [heq, card_singleton]
  have hforb_d1 : ∀ v ∈ P, dT v = 1 → (forb6 v).card ≤ 2 := fun v hv hd1 => by
    have hvne := (me1 (mf1 hv).1).1
    obtain ⟨B, hB_eq⟩ := card_eq_one.mp hd1
    have hBT : B ∈ T := (mf1 (hB_eq.symm ▸ mem_singleton_self B)).1
    by_cases hBt0 : B = t0
    · have heq : forb6 v = {H.colOf v} := eq_singleton_iff_unique_mem.mpr
        ⟨mf2 ⟨mem_univ _, mem_union_left _ (me2 ⟨hvne, H.hcol_mem v hvne⟩)⟩, fun c hc => by
          rcases mu1 (mf1 hc).2 with h1 | h2
          · exact (H.hcol_unique v hvne c (me1 h1).2).symm
          · exfalso
            have hbe : blk c = B := mg1 (hB_eq ▸ mf2 ⟨mme (hblk_mem c), h2⟩)
            exact (me1 (hblk_mem c)).1 (hbe.trans hBt0)⟩
      rw [heq, card_singleton]; omega
    · obtain ⟨cB, hcB⟩ := hblk_surj B (me2 ⟨hBt0, hBT⟩)
      have hsub : forb6 v ⊆ {H.colOf v, cB} := fun c hc => by
        rcases mu1 (mf1 hc).2 with h1 | h2
        · exact mem_insert.mpr (Or.inl (H.hcol_unique v hvne c (me1 h1).2).symm)
        · have hbe : blk c = B := mg1 (hB_eq ▸ mf2 ⟨mme (hblk_mem c), h2⟩)
          exact mem_insert_of_mem (mem_singleton.mpr (hblk_inj (hbe.trans hcB.symm)))
      exact (clc hsub).trans (card_le_two)
  have hforb_q1 : ∀ v ∈ P, q4 v = 1 → c4 ∈ forb6 v := fun v hv hq1 => by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < q4 v)
    have hx4 : x = b4 := mg1 (hb4_eq ▸ (mf1 hx).1)
    exact mf2 ⟨mem_univ c4, mem_union_right _ (hc4_eq.symm ▸ (hx4 ▸ (mf1 hx).2))⟩
  have hfeas : ∀ v : Fin 13, need6 v + (forb6 v).card ≤ 6 := fun v => by
    dsimp only [need6]
    by_cases hvP : v ∈ P
    · rw [if_pos hvP]
      by_cases ho : v ∈ Out
      · rw [if_pos ho]; have h1 := hforb_d1 v hvP (hOut_d1 v ho); omega
      · rw [if_neg ho]
        have hd1 := (mf1 hvP).2
        by_cases hd0 : dT v = 0
        · have h1 := hforb_d0 v hvP hd0; omega
        · have h1 := hforb_d1 v hvP (by omega); omega
    · rw [if_neg hvP, zero_add]
      exact (clc (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, hmin2⟩ :=
    exists_weighted_lex_schedule forb6 need6 (fun c => (Sc c).card) pen hfeas
  have hblk_disj : ∀ c : Fin 6, Disjoint (H.starTri c) (blk c) := fun c =>
    disjoint_iff_inter_eq_empty.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
      (ms1 (hblk_av c)).2 ((H.hit_mem_iff (blk c) (mf1 (hT_sub (mme (hblk_mem c)))).2 c).mpr
        ⟨x, by rwa [inter_comm]⟩))
  have hload_le8_univ : ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 :=
    opta_max_load_le_8_n4_1 H hb4 T hT_sub hT7 hn4_1 t0 ht0T ht03 blk hblk_mem hblk_inj hblk_disj
      s hsP hsq0 Out hOut_sub hOut_d1 need6 (fun _ => rfl)
      hsum_le15 hsum_oq0_le16 h3sum_le46 Sc (fun _ => rfl) forb6 (fun _ => rfl) Sch hSch_card hSch_disj hcut
  have hAc_eq_univ : ∀ c : Fin 6, P.filter (fun v => c ∈ Sch v) = univ.filter (fun v => c ∈ Sch v) := fun c => by
    ext v; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hvc; by_contra hnotP
    have h0 : (Sch v).card = 0 := by rw [hSch_card v]; dsimp only [need6]; rw [if_neg hnotP]
    exact nme c ((card_eq_zero.mp h0) ▸ hvc)
  have hload_eq : ∀ c : Fin 6, (if c = c4 then 6 else 5) + (P.filter fun v => c ∈ Sch v).card =
      (univ.filter fun v => c ∈ Sch v).card + (Sc c).card := fun c => by
    rw [hSc_card c, hAc_eq_univ c]; omega
  have hhit_lb : ∀ v ∈ P, dT v = 1 → 2 + q4 v ≤ (univ.filter fun c => hit6 v c = 1).card := fun v hvP hd1 => by
    have hvne := (me1 (mf1 hvP).1).1
    obtain ⟨B, hB_eq⟩ := card_eq_one.mp hd1
    have hBm : B ∈ T.filter fun b => v ∈ b := hB_eq.symm ▸ mem_singleton_self B
    have hBT := (mf1 hBm).1; have hvB := (mf1 hBm).2
    have hBnv0 := (mf1 (hT_sub hBT)).2
    have hBcard : B.card = 3 + q4 v := by
      have h3 := (mf1 (mf1 (hT_sub hBT)).1).2
      have h4 := hb4 B (mf1 (mf1 (hT_sub hBT)).1).1
      by_cases h4e : B.card = 4
      · have hq1 : q4 v = 1 := by
          have heq : (T.filter fun b => b.card = 4).filter (fun b => v ∈ b) = {B} :=
            eq_singleton_iff_unique_mem.mpr ⟨mf2 ⟨mf2 ⟨hBT, h4e⟩, hvB⟩, fun x hx =>
              mg1 (hB_eq ▸ mf2 ⟨(mf1 (mf1 hx).1).1, (mf1 hx).2⟩)⟩
          dsimp only [q4]; rw [heq, card_singleton]
        omega
      · have hq0 : q4 v = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => by
          have hxe : x = B := mg1 (hB_eq ▸ mf2 ⟨(mf1 (mf1 hx).1).1, (mf1 hx).2⟩)
          exact h4e (hxe ▸ (mf1 (mf1 hx).1).2))
        omega
    have hsub : (H.hit B).erase (H.colOf v) ⊆ univ.filter fun c => hit6 v c = 1 := fun c hc => by
      have hcne := (me1 hc).1; have hcH := mme hc
      obtain ⟨z, hz⟩ := (H.hit_mem_iff B hBnv0 c).mp hcH
      have hzB := (mi1 hz).1; have hzc := (mi1 hz).2
      have hzne0 : z ≠ H.v0 := fun e => hBnv0 (e ▸ hzB)
      have hc_nF : c ∉ forb6 v := fun hm => by
        rcases mu1 (mf1 hm).2 with h1 | h2
        · exact hcne (H.hcol_unique v hvne c (me1 h1).2).symm
        · have hbe : blk c = B := mg1 (hB_eq ▸ mf2 ⟨mme (hblk_mem c), h2⟩)
          exact (ms1 (hblk_av c)).2 (hbe.symm ▸ hcH)
      refine mf2 ⟨mem_univ c, ?_⟩
      dsimp only [hit6]; rw [if_neg hc_nF, if_pos ⟨B, hBT, hvB, z, mi2 ⟨hzB, mem_union_left _ (me2 ⟨hzne0, hzc⟩)⟩⟩]
    have hcol_in : H.colOf v ∈ H.hit B := (H.hit_mem_iff B hBnv0 _).mpr ⟨v, mi2 ⟨hvB, H.hcol_mem v hvne⟩⟩
    have hle := clc hsub
    rw [cem hcol_in, H.hit_card_eq hlin B (hT_sub hBT), hBcard] at hle; omega
  have hP7_bd' : P.card = 7 → ∑ v ∈ P, dT v = 7 ∧ 1 ≤ ∑ v ∈ P, q4 v := fun h7 => by
    obtain ⟨_, _, _, _, hP7, _⟩ := opta_pair_count_bounds_n4_1 H hlin hb4 T hT_sub hT7 hn4_1
    have h := hP7 h7; exact ⟨h.1, h.2.1⟩
  have hsum_P_eq : ∑ v ∈ P, (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) =
      ∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - 2 * q4 v else 4 - 2 * dT v - 2 * q4 v - if v = s then 1 else 0) else 0) := by
    rw [← sum_subset (filter_subset (fun v => dT v ≤ 1) V') (fun v _ hnot => if_neg hnot)]
    exact sum_congr rfl fun v hv => (if_pos hv).symm
  have hpeel_step : ∀ U : Finset (Fin 6), U.Nonempty → ∃ c ∈ U, ∀ b : ℕ,
      ((P.filter fun v => c ∈ Sch v).filter fun v =>
        (if dT v = 0 then 6 else if q4 v = 1 then 3 + hit6 v c else 4 + hit6 v c) -
          (if c = c4 then 1 else 0) - (Sch v ∩ U).card ≤ b).card ≤ b :=
    opta_peel_fin6_n4_1 P Out s c4 dT q4 forb6 hit6 Sch
      (by obtain ⟨_, hle7, _, _, _, _⟩ := opta_pair_count_bounds_n4_1 H hlin hb4 T hT_sub hT7 hn4_1; exact hle7)
      hsP hOut_sub hOut_le2 (fun v hv => (mf1 hv).2)
      (fun v _ => clc (filter_subset_filter _ (filter_subset _ _)))
      hsq0 hOut_d1 hoq0_le1 hs_d0 hP7_bd'
      (by rw [hsum_P_eq]; exact hsum_le15) (by rw [hsum_P_eq]; exact h3sum_le46)
      (fun v hv => by rw [hSch_card v]; dsimp only [need6]; rw [if_pos hv])
      (fun v _ => hSch_disj v)
      (fun c => by rw [hload_eq c]; have := hload_le8_univ c; omega)
      hforb_d0 hforb_d1 hforb_q1
      (fun v c => by dsimp only [hit6]; split_ifs <;> omega)
      (fun v c h1 hf => by dsimp only [hit6] at h1; rw [if_pos hf] at h1; omega)
      hhit_lb
      (fun v _ c hc c' hc'nS hc'nF => by
        rw [hload_eq c, hload_eq c']
        by_contra hgt
        obtain ⟨R, hcR, hc'nR, _, hRc⟩ := hcut c c' (by omega)
        rcases hRc c hcR v hc c' hc'nR with h | h; exact hc'nS h; exact hc'nF h)
      (fun v _ c hc c' hc'nS hc'nF hplt => by
        rw [hload_eq c, hload_eq c']
        exact lex_swap_load_le forb6 need6 (fun x => (Sc x).card) pen Sch hSch_card hSch_disj hcut hmin2 v c c' hc hc'nS hc'nF hplt)
      (fun v _ w _ hvw c hvc c' hwc' hc'nS hc'nF hcnS hcnF =>
        lex_2swap_pen_le forb6 need6 (fun x => (Sc x).card) pen Sch hSch_card hSch_disj hmin2 v w hvw c c' hvc hc'nS hc'nF hwc' hcnS hcnF)
  obtain ⟨ord6, hord6⟩ := exists_peel_order
    (fun U c => ∀ b : ℕ, ((P.filter fun v => c ∈ Sch v).filter fun v =>
      (if dT v = 0 then 6 else if q4 v = 1 then 3 + hit6 v c else 4 + hit6 v c) -
        (if c = c4 then 1 else 0) - (Sch v ∩ U).card ≤ b).card ≤ b)
    hpeel_step
  let Sfull7 : Fin 7 → Block13 := fun c =>
    if h : c.1 < 6 then insert H.v0 (Sc ⟨c.1, h⟩) else t0
  let cols7 : Fin 7 → Fin 7 := fun t =>
    if h : t.1 < 6 then (ord6 ⟨t.1, h⟩).castSucc else Fin.last 6
  have hcols7_inj : Function.Injective cols7 := fun t1 t2 heq => by
    dsimp only [cols7] at heq; split_ifs at heq with h1 h2
    · have h := ord6.injective (Fin.castSucc_inj.mp heq)
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · exact absurd heq (Fin.castSucc_ne_last _)
    · exact absurd heq (Fin.castSucc_ne_last _).symm
    · exact Fin.ext (by have := t1.2; have := t2.2; omega)
  let A7 : Fin 7 → Block13 := fun t =>
    if h : t.1 < 6 then P.filter fun v => ord6 ⟨t.1, h⟩ ∈ Sch v else P \ Out
  let need7 : Fin 13 → ℕ := fun v =>
    if v ∈ P then (if v ∈ Out then need6 v else need6 v + 1) else 0
  have hneed7_cnt : ∀ v : Fin 13, (univ.filter fun t : Fin 7 => v ∈ A7 t).card = need7 v := fun v => by
    by_cases hvP : v ∈ P
    · have h6cnt : (univ.filter fun t : Fin 6 => ord6 t ∈ Sch v).card = need6 v := by
        rw [← hSch_card v]
        exact card_bij (fun t _ => ord6 t) (fun t ht => (mf1 ht).2)
          (fun _ _ _ _ h => ord6.injective h)
          (fun c hc => ⟨ord6.symm c, mf2 ⟨mem_univ _, by simp [hc]⟩, ord6.apply_symm_apply c⟩)
      let S6 : Finset (Fin 7) := (univ.filter fun t : Fin 6 => ord6 t ∈ Sch v).image Fin.castSucc
      have hS6_card : S6.card = need6 v := by rw [card_image_of_injective _ (Fin.castSucc_injective 6), h6cnt]
      have hlast_not : Fin.last 6 ∉ S6 := fun hm => by
        obtain ⟨t, _, heq⟩ := mj1 hm; exact Fin.castSucc_ne_last t heq
      by_cases hvO : v ∈ Out
      · have heq : (univ.filter fun t : Fin 7 => v ∈ A7 t) = S6 := by
          ext t; simp only [mem_filter, mem_univ, true_and, S6, mem_image, A7]
          constructor
          · intro ht; split_ifs at ht with h6
            · exact ⟨⟨t.1, h6⟩, (mf1 ht).2, Fin.ext rfl⟩
            · exact absurd hvO (ms1 ht).2
          · rintro ⟨x, hx, rfl⟩
            have hx6 : (x.castSucc : Fin 7).1 < 6 := x.2
            rw [dif_pos hx6]; exact mf2 ⟨hvP, hx⟩
        rw [heq, hS6_card]; dsimp only [need7]; rw [if_pos hvP, if_pos hvO]
      · have heq : (univ.filter fun t : Fin 7 => v ∈ A7 t) = insert (Fin.last 6) S6 := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, S6, mem_image, A7]
          constructor
          · intro ht; split_ifs at ht with h6
            · exact Or.inr ⟨⟨t.1, h6⟩, (mf1 ht).2, Fin.ext rfl⟩
            · exact Or.inl (Fin.ext (by have := t.2; change t.1 = 6; omega))
          · rintro (rfl | ⟨x, hx, rfl⟩)
            · rw [dif_neg (by simp)]; exact ms2 ⟨hvP, hvO⟩
            · have hx6 : (x.castSucc : Fin 7).1 < 6 := x.2
              rw [dif_pos hx6]; exact mf2 ⟨hvP, hx⟩
        rw [heq, cin hlast_not, hS6_card]; dsimp only [need7]; rw [if_pos hvP, if_neg hvO]
    · have hemp : (univ.filter fun t : Fin 7 => v ∈ A7 t) = ∅ := filter_eq_empty_iff.mpr fun t _ => by
        dsimp only [A7]; split_ifs
        · exact fun hm => hvP (mf1 hm).1
        · exact fun hm => hvP (ms1 hm).1
      rw [hemp, card_empty]; dsimp only [need7]; rw [if_neg hvP]
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull7 cols7 hcols7_inj need7 A7
      (fun v => le_of_eq (hneed7_cnt v).symm)
      (fun t => by
        by_cases ht6 : t.1 < 6
        ·
          let t6 : Fin 6 := ⟨t.1, ht6⟩
          let c := ord6 t6
          let U : Finset (Fin 6) := univ.filter fun x => (ord6.symm x).1 ≤ t6.1
          have hAt_eq : A7 t = P.filter fun v => c ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht6]
          have hSfull_eq : Sfull7 (cols7 t) = insert H.v0 (Sc c) := by
            have hc6 : (c.castSucc : Fin 7).1 < 6 := c.2
            dsimp only [Sfull7, cols7]; rw [dif_pos ht6, dif_pos hc6]; rfl
          have hSfull_er : (Sfull7 (cols7 t)).erase H.v0 = Sc c := by
            rw [hSfull_eq, erase_insert (fun hm => by
              rcases mu1 hm with h1 | h2
              · exact (me1 h1).1 rfl
              · exact (mf1 (hT_sub (mme (hblk_mem c)))).2 h2)]
          let sc_exact := fun v : Fin 13 =>
            (if dT v = 0 then 6 else if q4 v = 1 then 3 + hit6 v c else 4 + hit6 v c) -
              (if c = c4 then 1 else 0) - (Sch v ∩ U).card
          obtain ⟨r, g, hginj, hgimg, hgsc⟩ := exists_staircase_enum (A7 t) sc_exact (hAt_eq ▸ hord6 t6)
          refine ⟨r, g, hginj, hgimg, fun i => ?_⟩
          have hvA : g i ∈ P.filter fun v => c ∈ Sch v := hAt_eq ▸ (hgimg.symm ▸ mem_image_of_mem g (mem_univ i))
          have hvP := (mf1 hvA).1; have hvc := (mf1 hvA).2
          have hvV' := (mf1 hvP).1; have hvne := (me1 hvV').1
          have hvc_nF : c ∉ forb6 (g i) := disjoint_left.mp (hSch_disj (g i)) hvc
          have hv_notS : g i ∉ Sfull7 (cols7 t) := by
            rw [hSfull_eq, mem_insert]; push Not
            exact ⟨hvne, fun hm => hvc_nF (mf2 ⟨mem_univ c, hm⟩)⟩
          have hav_lb : (L.filter fun e => e.card = 2 ∧ g i ∈ e).card + hit6 (g i) c ≤
              ((L.filter fun e => e.card = 2 ∧ g i ∈ e).filter fun e => Disjoint e (Sfull7 (cols7 t))).card + (Sc c).card := by
            by_cases hh1 : hit6 (g i) c = 1
            · rw [hh1]
              have hexB : ∃ B ∈ T, g i ∈ B ∧ (B ∩ Sc c).Nonempty := by
                dsimp only [hit6] at hh1; rw [if_neg hvc_nF] at hh1
                by_contra hnot; rw [if_neg hnot] at hh1; omega
              obtain ⟨B, hBT, hvB, z, hz⟩ := hexB
              have hzB := (mi1 hz).1; have hzSc := (mi1 hz).2
              have h1 := H.avail_lb_v0_hit hlin (Sfull7 (cols7 t)) (g i) hvne hv_notS B
                (mf1 (hT_sub hBT)).1 hvB z hzB (hSfull_er.symm ▸ hzSc)
              rw [hSfull_er] at h1; omega
            · have hh0 : hit6 (g i) c = 0 := by dsimp only [hit6] at hh1 ⊢; split_ifs at hh1 ⊢ <;> omega
              rw [hh0, add_zero]
              have h1 := H.avail_lb_v0 hlin (Sfull7 (cols7 t)) (g i) hvne hv_notS
              rw [hSfull_er] at h1; omega
          have hfut_eq : need7 (g i) - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g i ∈ A7 t').card = (Sch (g i) ∩ U).card - 1 := by
            have htot := hneed7_cnt (g i)
            have hdj_ft : Disjoint (univ.filter fun t' : Fin 7 => t'.1 ≤ t.1 ∧ g i ∈ A7 t')
                (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g i ∈ A7 t') :=
              disjoint_filter.mpr fun _ _ h1 h2 => by omega
            have hun_ft : (univ.filter fun t' : Fin 7 => t'.1 ≤ t.1 ∧ g i ∈ A7 t') ∪
                (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g i ∈ A7 t') = univ.filter fun t' : Fin 7 => g i ∈ A7 t' := by
              ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
              exact ⟨fun h => h.elim And.right And.right, fun hx => by by_cases hle : x.1 ≤ t.1; exact Or.inl ⟨hle, hx⟩; exact Or.inr ⟨by omega, hx⟩⟩
            have hsp := cud hdj_ft; rw [hun_ft, htot] at hsp
            have hle_eq : (univ.filter fun t' : Fin 7 => t'.1 ≤ t.1 ∧ g i ∈ A7 t').card = (Sch (g i) ∩ U).card := by
              refine card_bij (fun x hx => ord6 ⟨x.1, by have := (mf1 hx).2.1; omega⟩) ?_ ?_ ?_
              · intro x hx
                have hle := (mf1 hx).2.1; have hxm := (mf1 hx).2.2
                have hx6 : x.1 < 6 := by omega
                dsimp only [A7] at hxm; rw [dif_pos hx6] at hxm
                exact mi2 ⟨(mf1 hxm).2, mf2 ⟨mem_univ _, by simp [t6, hle]⟩⟩
              · intro x1 hx1 x2 hx2 heq
                have h := ord6.injective heq
                exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro y hy
                have hyS := (mi1 hy).1; have hyU := (mf1 (mi1 hy).2).2
                let x : Fin 7 := ⟨(ord6.symm y).1, by have := (ord6.symm y).2; omega⟩
                refine ⟨x, mf2 ⟨mem_univ x, hyU, ?_⟩, by simp [x]⟩
                dsimp only [A7]; rw [dif_pos (ord6.symm y).2]
                have hx_eq : (⟨x.1, (ord6.symm y).2⟩ : Fin 6) = ord6.symm y := Fin.ext rfl
                exact mf2 ⟨hvP, by rw [hx_eq, ord6.apply_symm_apply]; exact hyS⟩
            rw [hle_eq] at hsp
            have hpos_U : 1 ≤ (Sch (g i) ∩ U).card := card_pos.mpr ⟨c, mi2 ⟨hvc, mf2 ⟨mem_univ c, by simp [c]⟩⟩⟩
            omega
          have hmin_le : min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ g i ∉ Sfull7 (cols7 t')).card
              (need7 (g i) - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g i ∈ A7 t').card) ≤ (Sch (g i) ∩ U).card - 1 := by
            rw [← hfut_eq]; exact Nat.min_le_right _ _
          have hpos_U : 1 ≤ (Sch (g i) ∩ U).card := card_pos.mpr ⟨c, mi2 ⟨hvc, mf2 ⟨mem_univ c, by simp [c]⟩⟩⟩
          have hd2 := hd2_formula (g i) hvV'; have hSc_c := hSc_card c
          have hd1_le := (mf1 hvP).2; have hqd := clc (filter_subset_filter (fun b => g i ∈ b) (filter_subset (fun b => b.card = 4) T))
          have hsc_i := hgsc i; dsimp only [sc_exact] at hsc_i
          change i.1 + 1 ≤ _ at hsc_i
          by_cases hd0 : dT (g i) = 0
          · have hq0 : q4 (g i) = 0 := by dsimp only [dT, q4] at hd0 hqd ⊢; omega
            rw [if_pos hd0] at hsc_i; split_ifs at hsc_i hSc_c <;> omega
          · rw [if_neg hd0] at hsc_i
            have h1d : dT (g i) = 1 := by omega
            by_cases hq1 : q4 (g i) = 1
            · rw [if_pos hq1] at hsc_i
              have hcne4 : c ≠ c4 := fun e => hvc_nF (e ▸ hforb_q1 (g i) hvP hq1)
              rw [if_neg hcne4] at hsc_i hSc_c; omega
            · rw [if_neg hq1] at hsc_i
              have hq0 : q4 (g i) = 0 := by change q4 (g i) ≤ dT (g i) at hqd; omega
              split_ifs at hsc_i hSc_c <;> omega
        ·
          have ht_eq6 : t.1 = 6 := by have := t.2; omega
          have hAt_eq : A7 t = P \ Out := by dsimp only [A7]; rw [dif_neg ht6]
          have hSfull_eq : Sfull7 (cols7 t) = t0 := by dsimp only [Sfull7, cols7]; rw [dif_neg ht6, dif_neg (by simp)]
          let sc_t0 := fun v : Fin 13 =>
            if dT v = 0 then (if v = s then 4 else 3)
            else if q4 v = 1 then (if (b4 ∩ t0).Nonempty then 5 else 4)
            else if ∃ B ∈ T.erase t0, v ∈ B ∧ (B ∩ t0).Nonempty then (if v = s then 5 else 4)
            else if v = s then 4 else 3
          obtain ⟨r, g, hginj, hgimg, hgsc⟩ := exists_staircase_enum (A7 t) sc_t0 (hAt_eq ▸ hst_t0)
          refine ⟨r, g, hginj, hgimg, fun i => ?_⟩
          have hvIn : g i ∈ P \ Out := hAt_eq ▸ (hgimg.symm ▸ mem_image_of_mem g (mem_univ i))
          have hvP := (ms1 hvIn).1; have hvno := (ms1 hvIn).2
          have hvV' := (mf1 hvP).1
          have hv_nt0 : g i ∉ t0 := fun hm => hvno (ht0P_sub (mi2 ⟨hm, hvP⟩))
          have hmin_le : min (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ g i ∉ Sfull7 (cols7 t')).card
              (need7 (g i) - 1 - (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ g i ∈ A7 t').card) ≤ need6 (g i) := by
            refine (Nat.min_le_right _ _).trans ?_
            dsimp only [need7]; rw [if_pos hvP, if_neg hvno]; omega
          rw [hSfull_eq]
          have hd2 := hd2_formula (g i) hvV'
          have hav0 := avail_lb_no_v0 hlin t0 (g i) hv_nt0
          have hsc_i := hgsc i; dsimp only [sc_t0] at hsc_i; change i.1 + 1 ≤ _ at hsc_i
          have hd1_le := (mf1 hvP).2
          have hqd := clc (filter_subset_filter (fun b => g i ∈ b) (filter_subset (fun b => b.card = 4) T))
          have hn6 : need6 (g i) = 4 - 2 * dT (g i) - 2 * q4 (g i) - if g i = s then 1 else 0 := by
            dsimp only [need6]; rw [if_pos hvP, if_neg hvno]
          by_cases hd0 : dT (g i) = 0
          · have hq0 : q4 (g i) = 0 := by dsimp only [dT, q4] at hd0 hqd ⊢; omega
            rw [if_pos hd0] at hsc_i; split_ifs at hsc_i hn6 <;> omega
          · rw [if_neg hd0] at hsc_i
            have h1d : dT (g i) = 1 := by omega
            by_cases hq1 : q4 (g i) = 1
            · rw [if_pos hq1] at hsc_i
              have hnes : g i ≠ s := fun e => by rw [e] at hq1; change q4 s = 0 at hsq0; omega
              rw [if_neg hnes] at hn6
              by_cases hb4h : (b4 ∩ t0).Nonempty
              · rw [if_pos hb4h] at hsc_i
                have hvb4 : g i ∈ b4 := by
                  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < q4 (g i))
                  exact (mg1 (hb4_eq ▸ (mf1 hx).1)) ▸ (mf1 hx).2
                have hav1 := avail_lb_no_v0_hit hlin t0 b4 (mf1 (mf1 (hT_sub hb4_T)).1).1 (by omega)
                  (g i) hv_nt0 hvb4 hb4h
                omega
              · rw [if_neg hb4h] at hsc_i; omega
            · rw [if_neg hq1] at hsc_i
              have hq0 : q4 (g i) = 0 := by change q4 (g i) ≤ dT (g i) at hqd; omega
              by_cases hhitB : ∃ B ∈ T.erase t0, g i ∈ B ∧ (B ∩ t0).Nonempty
              · rw [if_pos hhitB] at hsc_i
                obtain ⟨B, hBT', hvB, hBt0⟩ := hhitB
                have hBT := mme hBT'
                have hav1 := avail_lb_no_v0_hit hlin t0 B (mf1 (mf1 (hT_sub hBT)).1).1
                  (mf1 (mf1 (hT_sub hBT)).1).2 (g i) hv_nt0 hvB hBt0
                split_ifs at hsc_i hn6 <;> omega
              · rw [if_neg hhitB] at hsc_i; split_ifs at hsc_i hn6 <;> omega)
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he => by
    have hdisj := (hN0_disjS (c3 A) e he).symm
    by_cases hlt : (c3 A).1 < 6
    · have hc : c3 A = (⟨(c3 A).1, hlt⟩ : Fin 6).castSucc := Fin.ext rfl
      have hS : Sfull7 (c3 A) = insert H.v0 (Sc ⟨(c3 A).1, hlt⟩) := by dsimp only [Sfull7]; rw [dif_pos hlt]
      rw [hS] at hdisj
      rcases hc3_c A ⟨(c3 A).1, hlt⟩ hc with hA | hA
      · refine hdisj.mono_left fun x hx => ?_
        rw [hA] at hx; by_cases hx0 : x = H.v0
        · exact hx0 ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (me2 ⟨hx0, hx⟩))
      · exact hdisj.mono_left (hA ▸ fun x hx => mem_insert_of_mem (mem_union_right _ hx))
    · have hcl : c3 A = Fin.last 6 := Fin.ext (by have := (c3 A).2; change (c3 A).1 = 6; omega)
      have hS : Sfull7 (c3 A) = t0 := by dsimp only [Sfull7]; rw [dif_neg hlt]
      rw [hS] at hdisj; exact (hc3_last A hcl) ▸ hdisj
  refine close_of_k7_precover_free4 L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match hN0_disjB hN0_pdisj s ?_ ?_
  · intro v hv3
    by_cases hv0 : v = H.v0
    · subst hv0; change (L3.filter fun b => H.v0 ∈ b).card ≤ 2 at hv3; omega
    · have hvV' : v ∈ V' := me2 ⟨hv0, mem_univ v⟩
      change (L3.filter fun b => v ∈ b).card ≤ 2 at hv3
      have h3 := hd3_V' v hvV'; have hvP : v ∈ P := mf2 ⟨hvV', by omega⟩
      have hd2 := hd2_formula v hvV'
      have hcov_v := hN0_cov v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hd1_le := (mf1 hvP).2
      have hqd := clc (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b => b.card = 4) T))
      dsimp only [need7, need6] at hcov_v; rw [if_pos hvP, if_pos hvP] at hcov_v
      by_cases ho : v ∈ Out
      · have hd1 := hOut_d1 v ho; rw [if_pos ho, if_pos ho] at hcov_v; dsimp only [dT, q4] at hd1 hqd hd2 hcov_v; omega
      · rw [if_neg ho, if_neg ho] at hcov_v; dsimp only [dT, q4] at hd1_le hqd hd2 hcov_v; split_ifs at hcov_v <;> omega
  · intro v h10 hvnes
    by_cases hv0 : v = H.v0
    · subst hv0; change 10 ≤ (L3.filter fun b => H.v0 ∈ b).card + (L.filter fun e => e.card = 2 ∧ H.v0 ∈ e).card at h10; omega
    · have hvV' : v ∈ V' := me2 ⟨hv0, mem_univ v⟩
      have h3 := hd3_V' v hvV'; have hd2 := hd2_formula v hvV'
      change 10 ≤ (L3.filter fun b => v ∈ b).card + (L.filter fun e => e.card = 2 ∧ v ∈ e).card at h10
      have hvP : v ∈ P := mf2 ⟨hvV', by omega⟩
      have hqd : q4 v ≤ dT v := clc (filter_subset_filter _ (filter_subset _ _))
      have hq0 : q4 v = 0 := by omega
      have hcov_v := hN0_cov v
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      dsimp only [need7, need6] at hcov_v; rw [if_pos hvP, if_pos hvP] at hcov_v
      by_cases ho : v ∈ Out
      · have hd1 := hOut_d1 v ho; change dT v = 1 at hd1; rw [if_pos ho, if_pos ho, hq0] at hcov_v; omega
      · rw [if_neg ho, if_neg ho, if_neg hvnes, hq0] at hcov_v; omega
end E19D6N4OptACloseOne
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro L L3 hsize hlin hcov hMcore h13 _hLlo _hLhi _hW12 hex4 v0 hv0 hnoC2
  exfalso
  open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4C3One E19D6N4OptAOne E19D6N4OptAT0One E19D6N4OptAPeelOne E19D6N4OptACloseOne in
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
      rw [← cud hdj, hun]
    have hT7 : T.card = 7 := by omega
    have hb₁_L3 : b₁ ∈ L3 := mf2 ⟨hb₁L, by omega⟩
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
    have hnoC2' : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t := fun c => by
      by_contra hall; push Not at hall
      apply hnoC2
      refine ⟨H.starTri c, H.hstar_mem c, H.hstar_v0 c, fun t htL3 hnv0 => ?_⟩
      have htT : t ∈ T := mf2 ⟨htL3, hnv0⟩
      have hnav : c ∉ H.avail t := hall t htT
      have hhit : c ∈ H.hit t := by by_contra hnh; exact hnav (ms2 ⟨mem_univ c, hnh⟩)
      have hne := (H.hit_mem_iff t hnv0 c).mp hhit
      rwa [inter_comm]
    exact close_k7_T7_notC2_n4_1 H hsize hlin hcov hb4 hMcore T hT_def hT7 hn4_1 hnoC2'
  exact hrun
