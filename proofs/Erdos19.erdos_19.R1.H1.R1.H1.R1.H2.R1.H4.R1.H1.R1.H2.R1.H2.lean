import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2`

Proves the `χ(L_{≥3}) = 5`, `n_5 = 1`, `6 ≤ |L_{≥3}| ≤ 15`, `28 ≤ L.card ≤ 35`, full-support
`n = 12` core via:
1. Degree and block-counting bounds (`|V_{≥8}| ≤ 2`, `|V_{≥7}| ≤ 4`, `2*|V_9| + |V_8| + |V_7| ≤ 5`).
2. Explicit absorption of `L_2`-matchings into the `5` color classes of `L_{≥3}` (plus
   single-block recoloring for the `V_9` one-edge trap), followed by
   `E19H1H2Analytic.color_of_match_absorb_fournier_12`.
-/

namespace E19H2Leaf

open Finset
open scoped Classical

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
private def L2 (L : Space) : Space := L.filter (fun e => e.card = 2)
private def deg2 (L : Space) (v : Fin 12) : ℕ := (L.filter (fun e => e.card = 2 ∧ v ∈ e)).card
private def V9 (L : Space) : Block := univ.filter (fun v => deg2 L v = 9)
private def V8 (L : Space) : Block := univ.filter (fun v => deg2 L v = 8)
private def V89 (L : Space) : Block := univ.filter (fun v => 8 ≤ deg2 L v)
private def V7 (L : Space) : Block := univ.filter (fun v => deg2 L v = 7)
private def V7p (L : Space) : Block := univ.filter (fun v => 7 ≤ deg2 L v)

private def supp (L : Space) (c3 : ↑(L3 L) → Fin 5) (c : Fin 5) : Block :=
  ((L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c).biUnion id

private lemma mem_supp_iff (L : Space) (c3 : ↑(L3 L) → Fin 5) (c : Fin 5) (v : Fin 12) :
    v ∈ supp L c3 c ↔ ∃ (b : Block) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, mem_biUnion, mem_filter, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, _, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hb, hc⟩, hvb⟩

private lemma deg2_eq_filter_L2 (L : Space) (v : Fin 12) :
    deg2 L v = ((L2 L).filter (fun e => v ∈ e)).card := by
  simp only [deg2, L2]
  congr 1; ext e; simp only [mem_filter]; tauto

private lemma unique_B5_of_n5 (L : Space) (hn5 : (L.filter fun b => b.card = 5).card = 1) :
    ∃ B5 ∈ L, B5.card = 5 ∧ ∀ b ∈ L, b.card = 5 → b = B5 := by
  obtain ⟨B5, hB5⟩ := card_eq_one.mp hn5
  have hmem : B5 ∈ L.filter (fun b => b.card = 5) := by rw [hB5]; exact mem_singleton_self B5
  obtain ⟨hBL, hBc⟩ := mem_filter.mp hmem
  refine ⟨B5, hBL, hBc, fun b hb hbc => ?_⟩
  have hmem' : b ∈ L.filter (fun b => b.card = 5) := mem_filter.mpr ⟨hb, hbc⟩
  rw [hB5] at hmem'
  exact mem_singleton.mp hmem'

private lemma card_three_or_four_of_ne_B5 (L : Space) (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {B5 : Block} (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {b : Block} (hb : b ∈ L3 L) (hne : b ≠ B5) :
    b.card = 3 ∨ b.card = 4 := by
  obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
  have hb5 := hle5 b hbL
  have hne5 : b.card ≠ 5 := fun h => hne (hB5u b hbL h)
  omega

private lemma deg2_le_7_of_mem_B5 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    {v : Fin 12} (hvB5 : v ∈ B5) :
    deg2 L v ≤ 7 ∧ (deg2 L v = 7 → ∀ b ∈ L3 L, v ∈ b → b = B5) := by
  set S3 := L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)
  have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hB5S : B5 ∈ S3 := mem_filter.mpr ⟨hB5L, by omega, hvB5⟩
  have hB5val := single_le_sum (f := fun a : Block => a.card - 1) (fun _ _ => Nat.zero_le _) hB5S
  have hsplit := Finset.add_sum_erase S3 (fun a : Block => a.card - 1) hB5S
  rw [hB5c] at hsplit
  have hrem : 2 * (S3.erase B5).card ≤ ∑ a ∈ S3.erase B5, (a.card - 1) := by
    calc 2 * (S3.erase B5).card = ∑ _a ∈ S3.erase B5, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S3.erase B5, (a.card - 1) := sum_le_sum fun a ha => by
          have := (mem_filter.mp (mem_erase.mp ha).2).2.1; omega
  refine ⟨by change deg2 L v + ∑ a ∈ S3, (a.card - 1) = 11 at hdeg; omega, fun h7 b hbL3 hvb => ?_⟩
  change deg2 L v + ∑ a ∈ S3, (a.card - 1) = 11 at hdeg
  have hcard0 : (S3.erase B5).card = 0 := by omega
  have hemp : S3.erase B5 = ∅ := card_eq_zero.mp hcard0
  by_contra hne
  have hbS : b ∈ S3 := mem_filter.mpr ⟨(mem_filter.mp hbL3).1, (mem_filter.mp hbL3).2, hvb⟩
  have hmem : b ∈ S3.erase B5 := mem_erase.mpr ⟨hne, hbS⟩
  rw [hemp] at hmem
  exact notMem_empty _ hmem

private lemma deg_ge8_props (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    {v : Fin 12} (hv89 : v ∈ V89 L) :
    v ∉ B5 ∧ ∃ b ∈ L3 L, v ∈ b ∧ b.card + deg2 L v = 12 ∧ ∀ b' ∈ L3 L, v ∈ b' → b' = b := by
  have h8 : 8 ≤ deg2 L v := (mem_filter.mp hv89).2
  have hvNotB5 : v ∉ B5 := fun hvB => by
    have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hvB).1; omega
  obtain ⟨hcard1, hsum⟩ := E19H1H2Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hw12 v h8
  obtain ⟨b, hb⟩ := card_eq_one.mp hcard1
  have hbmem : b ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) := by rw [hb]; exact mem_singleton_self b
  have hbL3 : b ∈ L3 L := (mem_filter.mp hbmem).1
  have hvb : v ∈ b := (mem_filter.mp hbmem).2
  refine ⟨hvNotB5, b, hbL3, hvb, hsum b hbL3 hvb, fun b' hb' hvb' => ?_⟩
  have hb'mem : b' ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) :=
    mem_filter.mpr ⟨hb', hvb'⟩
  rw [hb] at hb'mem
  exact mem_singleton.mp hb'mem

private lemma V7_not_B5_props (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {B5 : Block} (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {v : Fin 12} (hv7 : v ∈ V7 L) (hvNotB5 : v ∉ B5) :
    ∃ b1 b2 : Block, b1 ∈ L3 L ∧ b2 ∈ L3 L ∧ b1 ≠ b2 ∧
      b1.card = 3 ∧ b2.card = 3 ∧ v ∈ b1 ∧ v ∈ b2 ∧
      ∀ b ∈ L3 L, v ∈ b → b = b1 ∨ b = b2 := by
  have hdeg7 : deg2 L v = 7 := (mem_filter.mp hv7).2
  set S3 := L.filter (fun b => 3 ≤ b.card ∧ v ∈ b)
  have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  change deg2 L v + ∑ a ∈ S3, (a.card - 1) = 11 at hdeg
  have hsum4 : ∑ a ∈ S3, (a.card - 1) = 4 := by omega
  have hge2 : ∀ a ∈ S3, 2 ≤ a.card - 1 := fun a ha => by
    have := (mem_filter.mp ha).2.1; omega
  have hle3 : ∀ a ∈ S3, a.card - 1 ≤ 3 := fun a ha => by
    obtain ⟨haL, _, hva⟩ := mem_filter.mp ha
    have ha5 := hle5 a haL
    have hne : a.card ≠ 5 := fun h => hvNotB5 ((hB5u a haL h) ▸ hva)
    omega
  have hle_sum : 2 * S3.card ≤ 4 := by
    calc 2 * S3.card = ∑ _a ∈ S3, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S3, (a.card - 1) := sum_le_sum hge2
      _ = 4 := hsum4
  have hge_sum : 4 ≤ 3 * S3.card := by
    calc 4 = ∑ a ∈ S3, (a.card - 1) := hsum4.symm
      _ ≤ ∑ _a ∈ S3, 3 := sum_le_sum hle3
      _ = 3 * S3.card := by simp [mul_comm]
  have hcard2 : S3.card = 2 := by omega
  obtain ⟨b1, b2, h12, hS3eq⟩ := card_eq_two.mp hcard2
  have hb1S : b1 ∈ S3 := by rw [hS3eq]; exact mem_insert_self _ _
  have hb2S : b2 ∈ S3 := by rw [hS3eq]; exact mem_insert_of_mem (mem_singleton_self _)
  rw [hS3eq, sum_pair h12] at hsum4
  have hb1ge := hge2 b1 hb1S
  have hb2ge := hge2 b2 hb2S
  refine ⟨b1, b2,
    mem_filter.mpr ⟨(mem_filter.mp hb1S).1, (mem_filter.mp hb1S).2.1⟩,
    mem_filter.mpr ⟨(mem_filter.mp hb2S).1, (mem_filter.mp hb2S).2.1⟩,
    h12, by omega, by omega, (mem_filter.mp hb1S).2.2, (mem_filter.mp hb2S).2.2,
    fun b hbL3 hvb => ?_⟩
  have hbS : b ∈ S3 := mem_filter.mpr ⟨(mem_filter.mp hbL3).1, (mem_filter.mp hbL3).2, hvb⟩
  rw [hS3eq, mem_insert, mem_singleton] at hbS
  exact hbS

private lemma pair_mem_L2_of_not_shared (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v)
    (hno : ∀ b ∈ L3 L, ¬ (u ∈ b ∧ v ∈ b)) :
    ({u, v} : Block) ∈ L2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    exact hno e (mem_filter.mpr ⟨heL, by omega⟩) ⟨hue, hve⟩
  have hsub : ({u, v} : Block) ⊆ e := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({u, v} : Block) = e :=
    eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])
  rw [heq]
  exact mem_filter.mpr ⟨heL, he2⟩

private lemma counts_identities (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35) :
    let n2 := (L2 L).card
    let n3 := (L.filter fun b => b.card = 3).card
    let n4 := (L.filter fun b => b.card = 4).card
    n2 + 3 * n3 + 6 * n4 = 56 ∧
    22 ≤ 2 * n3 + 5 * n4 ∧
    2 * n3 + 5 * n4 ≤ 29 ∧
    n2 ≤ 29 := by
  intro n2 n3 n4
  have hsum := E19H4Analytic.sum_choose_two_eq L hsize hlin hcov
  have hc12 : (12 : ℕ).choose 2 = 66 := rfl
  rw [hc12] at hsum
  have hcnt_pt : ∀ a ∈ L,
      (if a.card = 2 then 1 else 0) + (if a.card = 3 then 1 else 0) +
      (if a.card = 4 then 1 else 0) + (if a.card = 5 then 1 else 0) = 1 := by
    intro a ha; have := hsize a ha; have := hle5 a ha
    interval_cases a.card <;> decide
  have hcnt := sum_congr rfl hcnt_pt
  simp only [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id] at hcnt
  have hp_pt : ∀ a ∈ L,
      (if a.card = 2 then 1 else 0) + 3 * (if a.card = 3 then 1 else 0) +
      6 * (if a.card = 4 then 1 else 0) + 10 * (if a.card = 5 then 1 else 0) = a.card.choose 2 := by
    intro a ha; have := hsize a ha; have := hle5 a ha
    interval_cases a.card <;> decide
  have hp := sum_congr rfl hp_pt
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at hp
  rw [hsum] at hp
  change n2 + n3 + n4 + (L.filter fun b => b.card = 5).card = L.card at hcnt
  change n2 + 3 * n3 + 6 * n4 + 10 * (L.filter fun b => b.card = 5).card = 66 at hp
  rw [hn5] at hcnt hp
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma sum_choose_two_inter_le_subset (L : Space)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Block} (hB5L : B5 ∈ L)
    (S : Block) :
    ∑ b ∈ (L3 L).erase B5, (b ∩ S).card.choose 2 + (B5 ∩ S).card.choose 2 ≤ S.card.choose 2 := by
  have htot := E19H4Analytic.sum_choose_two_inter L S hlin hcov
  set LU := L.filter (fun e => 2 ≤ (e ∩ S).card)
  let K := ((L3 L).erase B5).filter (fun e => 2 ≤ (e ∩ S).card)
  have hsumK : ∑ b ∈ (L3 L).erase B5, (b ∩ S).card.choose 2 =
      ∑ b ∈ K, (b ∩ S).card.choose 2 := by
    rw [← sum_filter_add_sum_filter_not ((L3 L).erase B5) (fun e => 2 ≤ (e ∩ S).card)]
    have hzero : ∑ b ∈ ((L3 L).erase B5).filter (fun e => ¬ 2 ≤ (e ∩ S).card),
        (b ∩ S).card.choose 2 = 0 := by
      refine sum_eq_zero fun b hb => ?_
      have hlt : (b ∩ S).card < 2 := by have := (mem_filter.mp hb).2; omega
      interval_cases (b ∩ S).card <;> decide
    rw [hzero, add_zero]
  have hKsub : K ⊆ LU := fun b hb => by
    have hb1 := mem_filter.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_erase.mp hb1.1).2).1, hb1.2⟩
  rw [hsumK]
  by_cases hB5_2 : 2 ≤ (B5 ∩ S).card
  · have hB5LU : B5 ∈ LU := mem_filter.mpr ⟨hB5L, hB5_2⟩
    have hB5notK : B5 ∉ K := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hsub : insert B5 K ⊆ LU := insert_subset_iff.mpr ⟨hB5LU, hKsub⟩
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun b => (b ∩ S).card.choose 2) hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hB5notK, add_comm] at hle
    exact hle.trans htot.le
  · have h0 : (B5 ∩ S).card.choose 2 = 0 := by
      have hlt : (B5 ∩ S).card < 2 := by omega
      interval_cases (B5 ∩ S).card <;> decide
    rw [h0, add_zero]
    exact (sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => Nat.zero_le _)).trans htot.le

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  obtain ⟨k, hk⟩ := heven
  omega

private lemma sum_L2_deg_ge (L : Space)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (S : Block) :
    (∑ v ∈ S, deg2 L v) + (B5 ∩ S).card.choose 2 ≤ (L2 L).card + S.card.choose 2 := by
  have hsum_dc : ∑ v ∈ S, deg2 L v = ∑ e ∈ L2 L, (e ∩ S).card := by
    calc ∑ v ∈ S, deg2 L v
        = ∑ v ∈ S, ∑ e ∈ L2 L, (if v ∈ e then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [deg2_eq_filter_L2, card_filter]
      _ = ∑ e ∈ L2 L, ∑ v ∈ S, (if v ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ L2 L, (e ∩ S).card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]; congr 1; ext x; simp [and_comm]
  set E_in := (L2 L).filter (fun e => e ⊆ S)
  have hle_split : ∑ e ∈ L2 L, (e ∩ S).card ≤ (L2 L).card + E_in.card := by
    have hpt : ∀ e ∈ L2 L, (e ∩ S).card ≤ 1 + (if e ⊆ S then 1 else 0) := by
      intro e he
      have he2 : e.card = 2 := (mem_filter.mp he).2
      split_ifs with hsub
      · rw [inter_eq_left.mpr hsub, he2]
      · have hle := card_le_card (inter_subset_left (s₁ := e) (s₂ := S))
        have hne : e ∩ S ≠ e := fun heq => hsub (heq ▸ inter_subset_right)
        have hlt : (e ∩ S).card < e.card := by
          by_contra hge
          exact hne (eq_of_subset_of_card_le inter_subset_left (by omega))
        omega
    calc ∑ e ∈ L2 L, (e ∩ S).card
        ≤ ∑ e ∈ L2 L, (1 + if e ⊆ S then 1 else 0) := sum_le_sum hpt
      _ = (L2 L).card + E_in.card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
  have hE_in_pairs : E_in.card + (B5 ∩ S).card.choose 2 ≤ S.card.choose 2 := by
    set P := S.powersetCard 2
    have hP : P.card = S.card.choose 2 := card_powersetCard 2 S
    set PB5 := (B5 ∩ S).powersetCard 2
    have hPB5 : PB5.card = (B5 ∩ S).card.choose 2 := card_powersetCard 2 (B5 ∩ S)
    have hE_sub : E_in ⊆ P := fun e he => by
      have he' := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨he'.2, (mem_filter.mp he'.1).2⟩
    have hPB5_sub : PB5 ⊆ P := fun p hp => by
      have hp' := mem_powersetCard.mp hp
      exact mem_powersetCard.mpr ⟨hp'.1.trans inter_subset_right, hp'.2⟩
    have hdisj : Disjoint E_in PB5 := by
      rw [disjoint_left]; intro e he1 he2
      have heL2 := (mem_filter.mp he1).1
      have heL := (mem_filter.mp heL2).1
      have he2c : e.card = 2 := (mem_filter.mp heL2).2
      have heB5 : e ⊆ B5 := (mem_powersetCard.mp he2).1.trans inter_subset_left
      have hne : e ≠ B5 := fun h => by rw [h] at he2c; omega
      have hsub_int : e ⊆ e ∩ B5 := subset_inter Subset.rfl heB5
      have h2le : 2 ≤ (e ∩ B5).card := he2c ▸ card_le_card hsub_int
      have := hlin e heL B5 hB5L hne
      omega
    have hun : E_in ∪ PB5 ⊆ P := union_subset hE_sub hPB5_sub
    have hle := card_le_card hun
    rw [card_union_of_disjoint hdisj, hP, hPB5] at hle
    exact hle
  omega

private lemma excess_split (L : Space) (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {B5 : Block} (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5) :
    let n3 := (L.filter fun b => b.card = 3).card
    let n4 := (L.filter fun b => b.card = 4).card
    ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 5) = 2 * n3 + 5 * n4 := by
  intro n3 n4
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 5) =
      2 * (if b.card = 3 then 1 else 0) + 5 * (if b.card = 4 then 1 else 0) := by
    intro b hb
    rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4
    · simp [h3]
    · simp [h4]
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
    ext b; simp only [L3, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
    · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
  have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
    ext b; simp only [L3, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
    · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
  simp only [sum_boole, Nat.cast_id, hc3, hc4]
  rfl

private lemma V89_card_le_two (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12) :
    (V89 L).card ≤ 2 := by
  obtain ⟨B5, hB5L, hB5c, hB5u⟩ := unique_B5_of_n5 L hn5
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set V := V89 L
  have hV_disj : Disjoint V B5 := by
    rw [disjoint_left]; intro v hvV hvB
    exact (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvV).1 hvB
  have hV_sub : V ⊆ univ \ B5 := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hV_disj hv⟩
  set U := (univ \ B5) \ V
  have hU_card : U.card = 7 - V.card := by
    rw [card_sdiff_of_subset hV_sub, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 5) ≤ 2 * (b ∩ U).card.choose 2 + 3 * (b ∩ V).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2
    have hbne := (mem_erase.mp hb).1
    have hdisj_b : Disjoint (b ∩ U) (b ∩ V) := by
      rw [disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp (mem_inter.mp hx1).2).2 (mem_inter.mp hx2).2
    have hdisj_bB : Disjoint (b ∩ U ∪ b ∩ V) (b ∩ B5) := by
      rw [disjoint_left]; intro x hx1 hx2
      rcases mem_union.mp hx1 with hxU | hxV
      · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hxU).2).1).2 (mem_inter.mp hx2).2
      · exact disjoint_left.mp hV_disj (mem_inter.mp hxV).2 (mem_inter.mp hx2).2
    have hun_sub : (b ∩ U ∪ b ∩ V) ∪ (b ∩ B5) ⊆ b :=
      union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
    have hsum_le : (b ∩ U).card + (b ∩ V).card + (b ∩ B5).card ≤ b.card := by
      rw [← card_union_of_disjoint hdisj_b, ← card_union_of_disjoint hdisj_bB]
      exact card_le_card hun_sub
    have hsum_eq : (b ∩ U).card + (b ∩ V).card + (b ∩ B5).card = b.card := by
      refine le_antisymm hsum_le ?_
      rw [← card_union_of_disjoint hdisj_b, ← card_union_of_disjoint hdisj_bB]
      refine card_le_card fun x hx => ?_
      by_cases hxB : x ∈ B5
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB⟩)
      · by_cases hxV : x ∈ V
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxV⟩))
        · exact mem_union_left _ (mem_union_left _
            (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB⟩, hxV⟩⟩))
    have hbB5 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
    rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
    · simp only [h3, ↓reduceIte]
      by_cases hV0 : (b ∩ V).card = 0
      · have hU2 : 2 ≤ (b ∩ U).card := by omega
        have hc2 : 1 ≤ (b ∩ U).card.choose 2 := by
          have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hU2
        omega
      · omega
    · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      rcases Nat.lt_trichotomy (b ∩ V).card 1 with hV0 | hV1 | hV2
      · have hU3 : 3 ≤ (b ∩ U).card := by omega
        have hc3 : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hU3
        omega
      · have hU2 : 2 ≤ (b ∩ U).card := by omega
        have hc2 : 1 ≤ (b ∩ U).card.choose 2 := by
          have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hU2
        omega
      · omega
  have hsum := sum_le_sum hpt
  rw [excess_split L hle5 hB5c hB5u, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hV_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ V).card = V.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ V).card =
        ∑ v ∈ V, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ V).card
          = ∑ b ∈ (L3 L).erase B5, ∑ v ∈ V, (if v ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_
            rw [← card_filter]; congr 1; ext x; simp [and_comm]
        _ = ∑ v ∈ V, ∑ b ∈ (L3 L).erase B5, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ v ∈ V, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ v ∈ V, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card
        = ∑ _v ∈ V, 1 := by
          refine sum_congr rfl fun v hv => ?_
          obtain ⟨hvNotB, bv, hbvL3, hvbv, _, huniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv
          have hbv_ne : bv ≠ B5 := fun h => hvNotB (h ▸ hvbv)
          have hsing : ((L3 L).erase B5 |>.filter fun b => v ∈ b) = {bv} := by
            ext b; simp only [mem_filter, mem_erase, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hvb⟩; exact huniq b hbL3 hvb
            · rintro rfl; exact ⟨⟨hbv_ne, hbvL3⟩, hvbv⟩
          rw [hsing, card_singleton]
      _ = V.card := by simp
  rw [hV_inc] at hsum
  have hcU := two_mul_choose_two U.card
  rw [hU_card] at hcU hU_pairs
  have hbound : 22 ≤ (7 - V.card) * (7 - V.card - 1) + 3 * V.card := by omega
  by_contra hgt
  have h3 : 3 ≤ V.card := by omega
  have hV_le7 : V.card ≤ 7 := by
    calc V.card ≤ (univ \ B5).card := card_le_card hV_sub
      _ = 7 := by rw [card_sdiff_of_subset (subset_univ B5), card_univ, Fintype.card_fin, hB5c]
  interval_cases hVc : V.card <;> omega

private lemma arith_V7p_bounds :
    ∀ (a : Fin 6) (b1 : Fin 3) (c9 : Fin 3) (b2 : Fin 8) (n4 : Fin 6) (k3 : Fin 8),
      c9.1 ≤ b1.1 →
      b1.1 + b2.1 ≤ 7 →
      5 * n4.1 ≤ 22 + k3.1 →
      (22 + k3.1 - 5 * n4.1) % 2 = 0 →
      2 * (7 * (a.1 + b1.1 + b2.1) + b1.1 + c9.1 + a.1.choose 2) ≤
        2 * (56 - 3 * ((22 + k3.1 - 5 * n4.1) / 2) - 6 * n4.1) +
        2 * (a.1 + b1.1 + b2.1).choose 2 →
      (1 ≤ b2.1 → 2 ≤ (22 + k3.1 - 5 * n4.1) / 2) →
      22 + k3.1 ≤ 2 * (7 - (b1.1 + b2.1)).choose 2 + 3 * b1.1 + 4 * b2.1 →
      (b1.1 = 0 → 22 + k3.1 + n4.1 ≤ 2 * (7 - (b1.1 + b2.1)).choose 2 + 4 * b2.1) →
      (c9.1 = b1.1 → 22 + k3.1 + n4.1 ≤ 2 * (7 - (b1.1 + b2.1)).choose 2 + 2 * b1.1 + 4 * b2.1) →
      22 + k3.1 ≤ (7 - (b1.1 + b2.1) + (5 - a.1)).choose 2 - (5 - a.1).choose 2 +
        2 * b1.1 + 2 * b2.1 →
      (7 - (b1.1 + b2.1) = 4 → b1.1 = 0 → n4.1 ≤ 1) →
      a.1 + b1.1 + b2.1 ≤ 4 ∧ 2 * c9.1 + (b1.1 - c9.1) + a.1 + b2.1 ≤ 5 ∧
      (c9.1 = 1 → 2 ≤ b2.1 → b1.1 = 1 ∧ b2.1 = 2) := by
  decide

private lemma V7p_bounds_ext (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12) :
    (V7p L).card ≤ 4 ∧ 2 * (V9 L).card + (V8 L).card + (V7 L).card ≤ 5 ∧
    (∀ B5 ∈ L, B5.card = 5 → (V9 L).card = 1 → 2 ≤ (V7 L \ B5).card →
      (V8 L).card = 0 ∧ (V7 L \ B5).card = 2) := by
  obtain ⟨B5, hB5L, hB5c, hB5u⟩ := unique_B5_of_n5 L hn5
  obtain ⟨hn2_id, h22, h29, hn2_le⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n2 := (L2 L).card
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV89_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set A := V7 L ∩ B5
  set B1 := V89 L
  set B2 := V7 L \ B5
  have hV9_sub_B1 : V9 L ⊆ B1 := fun v hv => by
    have h9 : deg2 L v = 9 := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hV8_eq : V8 L = B1 \ V9 L := by
    ext v; simp only [V8, B1, V89, V9, mem_sdiff, mem_filter, mem_univ, true_and]
    have hle9 := E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v
    change deg2 L v ≤ 9 at hle9
    constructor <;> intro h <;> omega
  have hB1_split : (V8 L).card + (V9 L).card = B1.card := by
    rw [hV8_eq, card_sdiff_add_card_eq_card hV9_sub_B1]
  have hV7_split : A.card + B2.card = (V7 L).card := by
    have h1 : A ∪ B2 = V7 L := by ext x; simp only [A, B2, mem_union, mem_inter, mem_sdiff]; tauto
    have hd : Disjoint A B2 := by
      rw [disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
    rw [← card_union_of_disjoint hd, h1]
  have hAB1_disj : Disjoint A B1 := by
    rw [disjoint_left]; intro x hxA hxB1
    exact (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hxB1).1 (mem_inter.mp hxA).2
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have h8 : 8 ≤ deg2 L x := (mem_filter.mp hx1).2
    have h7 : deg2 L x = 7 := (mem_filter.mp (mem_sdiff.mp hx2).1).2
    omega
  have hAB2_disj : Disjoint A B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
  have hV7p_eq : V7p L = A ∪ (B1 ∪ B2) := by
    ext x; simp only [V7p, A, B1, B2, V7, V89, mem_union, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · intro h7
      by_cases hx8 : 8 ≤ deg2 L x
      · exact Or.inr (Or.inl hx8)
      · have h7eq : deg2 L x = 7 := by omega
        by_cases hxB5 : x ∈ B5
        · exact Or.inl ⟨h7eq, hxB5⟩
        · exact Or.inr (Or.inr ⟨h7eq, hxB5⟩)
    · rintro (⟨h7, _⟩ | h8 | ⟨h7, _⟩) <;> omega
  have hV7p_card : (V7p L).card = A.card + B1.card + B2.card := by
    rw [hV7p_eq, card_union_of_disjoint (disjoint_union_right.mpr ⟨hAB1_disj, hAB2_disj⟩),
      card_union_of_disjoint hB12_disj]; omega
  have hineq1 : 7 * (A.card + B1.card + B2.card) + B1.card + (V9 L).card + A.card.choose 2 ≤
      n2 + (A.card + B1.card + B2.card).choose 2 := by
    have hdeg_all := sum_L2_deg_ge L hlin hB5L hB5c (V7p L)
    have hB5_inter : B5 ∩ V7p L = A := by
      ext x; simp only [A, V7p, V7, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxB5, h7⟩
        have hle7 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hxB5).1
        exact ⟨by omega, hxB5⟩
      · rintro ⟨h7, hxB5⟩; exact ⟨hxB5, by omega⟩
    have hsum_deg : ∑ v ∈ V7p L, deg2 L v = 7 * (A.card + B1.card + B2.card) + B1.card + (V9 L).card := by
      rw [hV7p_eq, sum_union (disjoint_union_right.mpr ⟨hAB1_disj, hAB2_disj⟩),
        sum_union hB12_disj]
      have hA_sum : ∑ v ∈ A, deg2 L v = 7 * A.card := by
        calc ∑ v ∈ A, deg2 L v = ∑ _v ∈ A, 7 := sum_congr rfl fun v hv => (mem_filter.mp (mem_inter.mp hv).1).2
          _ = 7 * A.card := by simp [mul_comm]
      have hB2_sum : ∑ v ∈ B2, deg2 L v = 7 * B2.card := by
        calc ∑ v ∈ B2, deg2 L v = ∑ _v ∈ B2, 7 := sum_congr rfl fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2
          _ = 7 * B2.card := by simp [mul_comm]
      have hB1_sum : ∑ v ∈ B1, deg2 L v = 8 * B1.card + (V9 L).card := by
        have hB1_eq : (V9 L) ∪ (B1 \ V9 L) = B1 := union_sdiff_of_subset hV9_sub_B1
        have hsum_v89 : ∑ v ∈ V9 L ∪ (B1 \ V9 L), deg2 L v = ∑ v ∈ B1, deg2 L v := by rw [hB1_eq]
        rw [← hsum_v89, sum_union disjoint_sdiff_self_right]
        have h9 : ∑ v ∈ V9 L, deg2 L v = 9 * (V9 L).card := by
          calc ∑ v ∈ V9 L, deg2 L v = ∑ _v ∈ V9 L, 9 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
            _ = 9 * (V9 L).card := by simp [mul_comm]
        have h8 : ∑ v ∈ B1 \ V9 L, deg2 L v = 8 * (B1 \ V9 L).card := by
          calc ∑ v ∈ B1 \ V9 L, deg2 L v = ∑ _v ∈ B1 \ V9 L, 8 := sum_congr rfl fun v hv => by
                have h1 := (mem_filter.mp (mem_sdiff.mp hv).1).2
                have h2 : deg2 L v ≠ 9 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
                have h3 : deg2 L v ≤ 9 :=
                  E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v
                omega
            _ = 8 * (B1 \ V9 L).card := by simp [mul_comm]
        rw [h9, h8, ← hV8_eq]
        omega
      rw [hA_sum, hB1_sum, hB2_sum]; omega
    rw [hsum_deg, hB5_inter, hV7p_card] at hdeg_all
    exact hdeg_all
  have hineq2 : 1 ≤ B2.card → 2 ≤ n3 := fun hB2pos => by
    obtain ⟨v, hv⟩ := card_pos.mp hB2pos
    obtain ⟨hv7, hvNotB5⟩ := mem_sdiff.mp hv
    obtain ⟨b1, b2, hb1, hb2, hb12, hb1c, hb2c, _, _, _⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hv7 hvNotB5
    have hsub : ({b1, b2} : Space) ⊆ L.filter (fun b => b.card = 3) := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_filter.mp hb1).1, hb1c⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hb2).1, hb2c⟩
    have := card_le_card hsub
    rw [card_pair hb12] at this
    exact this
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_sub : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv).1⟩)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
  have hU_card : U.card = 7 - (B1.card + B2.card) := by
    rw [card_sdiff_of_subset hB12_sub, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj]
  have hB12_le7 : B1.card + B2.card ≤ 7 := by
    calc B1.card + B2.card = (B1 ∪ B2).card := (card_union_of_disjoint hB12_disj).symm
      _ ≤ (univ \ B5).card := card_le_card hB12_sub
      _ = 7 := by rw [card_sdiff_of_subset (subset_univ B5), card_univ, Fintype.card_fin, hB5c]
  set R := B5 \ A
  have hR_card : R.card = 5 - A.card := by
    rw [card_sdiff_of_subset inter_subset_right, hB5c]
  have hA_le5 : A.card ≤ 5 := hB5c ▸ card_le_card inter_subset_right
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro v hvb hvB2
    obtain ⟨hv7, hvNotB5⟩ := mem_sdiff.mp hvB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hv7 hvNotB5
    rcases hun b (mem_erase.mp hb).2 hvb with rfl | rfl <;> omega
  have hV9_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b (V9 L) := by
    intro b hb hb4
    rw [disjoint_left]; intro v hvb hv9
    have h8 : v ∈ B1 := hV9_sub_B1 hv9
    obtain ⟨_, bv, _, hvbv, hsum, huniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c h8
    have hbeq : b = bv := huniq b (mem_erase.mp hb).2 hvb
    have h9 : deg2 L v = 9 := (mem_filter.mp hv9).2
    rw [hbeq] at hb4; omega
  have hB1_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B1).card = B1.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B1).card =
        ∑ v ∈ B1, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B1).card
          = ∑ b ∈ (L3 L).erase B5, ∑ v ∈ B1, (if v ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
        _ = ∑ v ∈ B1, ∑ b ∈ (L3 L).erase B5, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ v ∈ B1, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ v ∈ B1, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card
        = ∑ _v ∈ B1, 1 := by
          refine sum_congr rfl fun v hv => ?_
          obtain ⟨hvNotB, bv, hbvL3, hvbv, _, huniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv
          have hbv_ne : bv ≠ B5 := fun h => hvNotB (h ▸ hvbv)
          have hsing : ((L3 L).erase B5 |>.filter fun b => v ∈ b) = {bv} := by
            ext b; simp only [mem_filter, mem_erase, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hvb⟩; exact huniq b hbL3 hvb
            · rintro rfl; exact ⟨⟨hbv_ne, hbvL3⟩, hvbv⟩
          rw [hsing, card_singleton]
      _ = B1.card := by simp
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ v ∈ B2, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ v ∈ B2, (if v ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext x; simp [and_comm]
        _ = ∑ v ∈ B2, ∑ b ∈ (L3 L).erase B5, (if v ∈ b then 1 else 0) := sum_comm
        _ = ∑ v ∈ B2, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ v ∈ B2, ((L3 L).erase B5 |>.filter fun b => v ∈ b).card
        = ∑ _v ∈ B2, 2 := by
          refine sum_congr rfl fun v hv => ?_
          obtain ⟨hv7, hvNotB⟩ := mem_sdiff.mp hv
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hvb1, hvb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hv7 hvNotB
          have hb1ne : b1 ≠ B5 := fun h => hvNotB (h ▸ hvb1)
          have hb2ne : b2 ≠ B5 := fun h => hvNotB (h ▸ hvb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => v ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hvb⟩; exact hun b hbL3 hvb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hvb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hvb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpart_b : ∀ b ∈ (L3 L).erase B5,
      (b ∩ U).card + (b ∩ B1).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
    intro b hb
    have hd1 : Disjoint (b ∩ U) (b ∩ B1) := by
      rw [disjoint_left]; intro x h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_left _ (mem_inter.mp h2).2)
    have hd2 : Disjoint (b ∩ U ∪ b ∩ B1) (b ∩ B2) := by
      rw [disjoint_left]; intro x h1 h2
      rcases mem_union.mp h1 with hU | hB1
      · exact (mem_sdiff.mp (mem_inter.mp hU).2).2 (mem_union_right _ (mem_inter.mp h2).2)
      · exact disjoint_left.mp hB12_disj (mem_inter.mp hB1).2 (mem_inter.mp h2).2
    have hd3 : Disjoint ((b ∩ U ∪ b ∩ B1) ∪ b ∩ B2) (b ∩ B5) := by
      rw [disjoint_left]; intro x h1 h2
      have hxB5 := (mem_inter.mp h2).2
      rcases mem_union.mp h1 with h12 | hB2
      · rcases mem_union.mp h12 with hU | hB1
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
        · exact (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c (mem_inter.mp hB1).2).1 hxB5
      · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
    have heq : ((b ∩ U ∪ b ∩ B1) ∪ b ∩ B2) ∪ b ∩ B5 = b := by
      refine eq_of_subset_of_card_le (union_subset (union_subset (union_subset
        inter_subset_left inter_subset_left) inter_subset_left) inter_subset_left)
        (card_le_card fun x hx => ?_)
      by_cases hxB5 : x ∈ B5
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
      · by_cases hxB1 : x ∈ B1
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB1⟩)))
        · by_cases hxB2 : x ∈ B2
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩,
                fun h => by rcases mem_union.mp h with h1 | h2; exact hxB1 h1; exact hxB2 h2⟩⟩)))
    have hce := congrArg card heq
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
    exact hce
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  have hineq3_base : 2 * n3 + 5 * n4 ≤ 2 * U.card.choose 2 + 3 * B1.card + 4 * B2.card := by
    have hpt : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 5) ≤
        2 * (b ∩ U).card.choose 2 + 3 * (b ∩ B1).card + 2 * (b ∩ B2).card := by
      intro b hb
      have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
      have hpart := hpart_b b hb
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        by_cases hB1_0 : (b ∩ B1).card = 0
        · have hcU : 3 ≤ (b ∩ U).card := by omega
          have : 3 ≤ (b ∩ U).card.choose 2 := by
            have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · by_cases hB1_1 : (b ∩ B1).card = 1
          · have hcU : 2 ≤ (b ∩ U).card := by omega
            have : 1 ≤ (b ∩ U).card.choose 2 := by
              have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
            omega
          · omega
    have hs := sum_le_sum hpt
    rw [excess_split L hle5 hB5c hB5u, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hB1_inc, hB2_inc] at hs
    omega
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hineq3_b1_0 : B1.card = 0 → 2 * n3 + 6 * n4 ≤ 2 * U.card.choose 2 + 4 * B2.card := by
    intro hB1z
    have hB1_emp : B1 = ∅ := card_eq_zero.mp hB1z
    have hpt : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) ≤ 2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B2).card := by
      intro b hb
      have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
      have hpart := hpart_b b hb
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      have hbB1 : (b ∩ B1).card = 0 := by rw [hB1_emp, inter_empty, card_empty]
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
    have hs := sum_le_sum hpt
    rw [hsp26, sum_add_distrib, ← mul_sum, ← mul_sum, hB2_inc] at hs
    omega
  have hineq3_c9_b1 : (V9 L).card = B1.card → 2 * n3 + 6 * n4 ≤ 2 * U.card.choose 2 + 2 * B1.card + 4 * B2.card := by
    intro hc9
    have hV9_eq_B1 : V9 L = B1 := eq_of_subset_of_card_le hV9_sub_B1 (by omega)
    have hpt : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) ≤
        2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card := by
      intro b hb
      have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
      have hpart := hpart_b b hb
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hB1_0 : (b ∩ B1).card = 0 := by
          rw [← hV9_eq_B1]
          exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hV9_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
    have hs := sum_le_sum hpt
    rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hB1_inc, hB2_inc] at hs
    omega
  have hUR_disj : Disjoint U R := by
    rw [disjoint_left]; intro x hxU hxR
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 (mem_sdiff.mp hxR).1
  have hineq4 : 2 * n3 + 5 * n4 ≤ (U.card + R.card).choose 2 - R.card.choose 2 + 2 * B1.card + 2 * B2.card := by
    have hUR := sum_choose_two_inter_le_subset L hlin hcov hB5L (U ∪ R)
    have hB5_UR : B5 ∩ (U ∪ R) = R := by
      ext x; simp only [R, mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hxB5, hxU | ⟨_, hxnA⟩⟩
        · exact ((mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5).elim
        · exact ⟨hxB5, hxnA⟩
      · rintro ⟨hxB5, hxnA⟩; exact ⟨hxB5, Or.inr ⟨hxB5, hxnA⟩⟩
    have hUR_card : (U ∪ R).card = U.card + R.card := card_union_of_disjoint hUR_disj
    rw [hB5_UR, hUR_card] at hUR
    have hpt : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 5) ≤
        (b ∩ (U ∪ R)).card.choose 2 + 2 * (b ∩ B1).card + (b ∩ B2).card := by
      intro b hb
      have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
      have hpart := hpart_b b hb
      have hbA : Disjoint b A := by
        rw [disjoint_left]; intro x hxb hxA
        have h7 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c (mem_inter.mp hxA).2).2
          (mem_filter.mp (mem_inter.mp hxA).1).2 b hbL3 hxb
        exact hbne h7
      have hbB5_eq : b ∩ B5 = b ∩ R := by
        ext x; simp only [R, mem_inter, mem_sdiff]
        constructor
        · rintro ⟨hxb, hxB5⟩; exact ⟨hxb, hxB5, fun hxA => disjoint_left.mp hbA hxb hxA⟩
        · rintro ⟨hxb, hxB5, _⟩; exact ⟨hxb, hxB5⟩
      have hdisj_bUR : Disjoint (b ∩ U) (b ∩ R) := by
        rw [disjoint_left]; intro x h1 h2
        exact disjoint_left.mp hUR_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hUR_b : (b ∩ (U ∪ R)).card = (b ∩ U).card + (b ∩ R).card := by
        rw [inter_union_distrib_left, card_union_of_disjoint hdisj_bUR]
      have hR_b : (b ∩ R).card = (b ∩ B5).card := by rw [hbB5_eq]
      have hsum_b : (b ∩ (U ∪ R)).card + (b ∩ B1).card + (b ∩ B2).card = b.card := by
        rw [hUR_b, hR_b]; omega
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hc : 3 ≤ (b ∩ (U ∪ R)).card
        · have : 3 ≤ (b ∩ (U ∪ R)).card.choose 2 := by
            have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hc
          omega
        · by_cases hc2 : 2 ≤ (b ∩ (U ∪ R)).card
          · have : 1 ≤ (b ∩ (U ∪ R)).card.choose 2 := by
              have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hc2
            omega
          · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        by_cases hc4 : 4 ≤ (b ∩ (U ∪ R)).card
        · have : 6 ≤ (b ∩ (U ∪ R)).card.choose 2 := by
            have : (4 : ℕ).choose 2 = 6 := rfl; exact this ▸ Nat.choose_le_choose 2 hc4
          omega
        · by_cases hc3 : 3 = (b ∩ (U ∪ R)).card
          · have : 3 ≤ (b ∩ (U ∪ R)).card.choose 2 := by
              have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 (by omega)
            omega
          · by_cases hc2 : 2 = (b ∩ (U ∪ R)).card
            · have : 1 ≤ (b ∩ (U ∪ R)).card.choose 2 := by
                have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 (by omega)
              omega
            · omega
    have hs := sum_le_sum hpt
    rw [excess_split L hle5 hB5c hB5u, sum_add_distrib, sum_add_distrib,
      ← mul_sum, hB1_inc, hB2_inc] at hs
    omega
  have hineq5 : U.card = 4 → B1.card = 0 → n4 ≤ 1 := by
    intro hU4 hB1z
    by_contra hn4_2
    have h2 : 2 ≤ n4 := by omega
    obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < (L.filter fun b => b.card = 4).card)
    have hq1L := (mem_filter.mp hq1).1; have hq1c := (mem_filter.mp hq1).2
    have hq2L := (mem_filter.mp hq2).1; have hq2c := (mem_filter.mp hq2).2
    have hq1_e : q1 ∈ (L3 L).erase B5 := mem_erase.mpr ⟨fun h => by rw [h] at hq1c; omega,
      mem_filter.mpr ⟨hq1L, by omega⟩⟩
    have hq2_e : q2 ∈ (L3 L).erase B5 := mem_erase.mpr ⟨fun h => by rw [h] at hq2c; omega,
      mem_filter.mpr ⟨hq2L, by omega⟩⟩
    have hB1_emp : B1 = ∅ := card_eq_zero.mp hB1z
    have hq1_U : 3 ≤ (q1 ∩ U).card := by
      have hp := hpart_b q1 hq1_e
      have h1 : (q1 ∩ B1).card = 0 := by rw [hB1_emp, inter_empty, card_empty]
      have h2' : (q1 ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 q1 hq1_e hq1c))
      have h3' := hlin q1 hq1L B5 hB5L (mem_erase.mp hq1_e).1
      omega
    have hq2_U : 3 ≤ (q2 ∩ U).card := by
      have hp := hpart_b q2 hq2_e
      have h1 : (q2 ∩ B1).card = 0 := by rw [hB1_emp, inter_empty, card_empty]
      have h2' : (q2 ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 q2 hq2_e hq2c))
      have h3' := hlin q2 hq2L B5 hB5L (mem_erase.mp hq2_e).1
      omega
    have hun_le : (q1 ∩ U ∪ q2 ∩ U).card ≤ U.card :=
      card_le_card (union_subset inter_subset_right inter_subset_right)
    have hcu := card_union_add_card_inter (q1 ∩ U) (q2 ∩ U)
    have hint_sub : (q1 ∩ U) ∩ (q2 ∩ U) ⊆ q1 ∩ q2 := by
      intro x hx; exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
    have h2le : 2 ≤ (q1 ∩ q2).card := (by omega : 2 ≤ ((q1 ∩ U) ∩ (q2 ∩ U)).card).trans (card_le_card hint_sub)
    have := hlin q1 hq1L q2 hq2L hq12
    omega
  have hV9_le_B1 : (V9 L).card ≤ B1.card := card_le_card hV9_sub_B1
  have hn4_le5 : n4 ≤ 5 := by omega
  have hB1_le2 : B1.card ≤ 2 := hV89_le2
  let k3 := 2 * n3 + 5 * n4 - 22
  have hk3_lt : k3 < 8 := by omega
  have hk3_eq : 22 + k3 = 2 * n3 + 5 * n4 := by omega
  have hn3_eq : n3 = (22 + k3 - 5 * n4) / 2 := by omega
  have hn2_eq : n2 = 56 - 3 * ((22 + k3 - 5 * n4) / 2) - 6 * n4 := by omega
  have har := arith_V7p_bounds ⟨A.card, by omega⟩ ⟨B1.card, by omega⟩ ⟨(V9 L).card, by omega⟩
    ⟨B2.card, by omega⟩ ⟨n4, by omega⟩ ⟨k3, hk3_lt⟩ hV9_le_B1 hB12_le7 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; rw [← hn2_eq]; omega)
    (fun h => by dsimp only at h ⊢; rw [← hn3_eq]; exact hineq2 h)
    (by dsimp only; rw [hk3_eq, ← hU_card]; exact hineq3_base)
    (fun h => by dsimp only at h ⊢; rw [hk3_eq, ← hU_card]; have := hineq3_b1_0 h; omega)
    (fun h => by dsimp only at h ⊢; rw [hk3_eq, ← hU_card]; have := hineq3_c9_b1 h; omega)
    (by dsimp only; rw [hk3_eq, ← hU_card, ← hR_card]; exact hineq4)
    (fun h1 h2 => by dsimp only at h1 h2 ⊢; exact hineq5 (hU_card ▸ h1) h2)
  refine ⟨hV7p_card ▸ har.1, ?_, ?_⟩
  · have h2 := har.2.1; dsimp only at h2; omega
  · intro B5' hB5'L hB5'c h9_1 hB2_2
    have heqB5 : B5' = B5 := hB5u B5' hB5'L hB5'c
    subst heqB5
    have hres := har.2.2 h9_1 hB2_2
    dsimp only at hres
    exact ⟨by omega, hres.2⟩

private lemma V7p_bounds (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12) :
    (V7p L).card ≤ 4 ∧ 2 * (V9 L).card + (V8 L).card + (V7 L).card ≤ 5 :=
  let h := V7p_bounds_ext L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  ⟨h.1, h.2.1⟩

private lemma V9_shared_block_no_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {u v : Fin 12} (huv : u ≠ v) (hu9 : u ∈ V9 L) (hv9 : v ∈ V9 L)
    {b0 : Block} (hb0 : b0 ∈ L3 L) (hub0 : u ∈ b0) (hvb0 : v ∈ b0) :
    (V7 L \ B5).card = 0 := by
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set B1 := V89 L
  set B2 := V7 L \ B5
  have huB1 : u ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu9).2; omega⟩
  have hvB1 : v ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  have hB1_ge2 : 2 ≤ B1.card := (card_pair huv).symm ▸ card_le_card (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  have hB1_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB1_eq : B1 = {u, v} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair huv]; exact hB1_le2)).symm
  have hV7p_le4 := hV7p.1
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ V7p L := union_subset
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega⟩)
  have hB2_le2 : B2.card ≤ 2 := by
    have := card_le_card hB12_sub
    rw [card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv] at this; omega
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_subW : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 7 - (2 + B2.card) := by
    rw [card_sdiff_of_subset hB12_subW, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv]
  have hu_props := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1
  have hv_props := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1
  have hb0_ne_B5 : b0 ≠ B5 := fun h => hu_props.1 (h ▸ hub0)
  have hb0_card : b0.card = 3 := by
    have := hu_props.2.choose_spec.2.2.2 b0 hb0 hub0
    have hsum := hu_props.2.choose_spec.2.2.1
    have h9 : deg2 L u = 9 := (mem_filter.mp hu9).2
    rw [← this] at hsum; omega
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + (if b = b0 then 2 else 0) + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    by_cases hbb0 : b = b0
    · subst hbb0; simp [hb0_card]; omega
    · have hbB1 : Disjoint b B1 := by
        rw [disjoint_left]; intro x hxb hxB1
        rw [hB1_eq, mem_insert, mem_singleton] at hxB1
        rcases hxB1 with rfl | rfl
        · exact hbb0 ((hu_props.2.choose_spec.2.2.2 b hbL3 hxb).trans
            (hu_props.2.choose_spec.2.2.2 b0 hb0 hub0).symm)
        · exact hbb0 ((hv_props.2.choose_spec.2.2.2 b hbL3 hxb).trans
            (hv_props.2.choose_spec.2.2.2 b0 hb0 hvb0).symm)
      have hb_part : (b ∩ U).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
        have hd1 : Disjoint (b ∩ U) (b ∩ B2) := by
          rw [disjoint_left]; intro x h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_right _ (mem_inter.mp h2).2)
        have hd2 : Disjoint (b ∩ U ∪ b ∩ B2) (b ∩ B5) := by
          rw [disjoint_left]; intro x h1 h2
          have hxB5 := (mem_inter.mp h2).2
          rcases mem_union.mp h1 with hU | hB2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
          · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
        have heq : (b ∩ U ∪ b ∩ B2) ∪ b ∩ B5 = b := by
          refine eq_of_subset_of_card_le (union_subset (union_subset inter_subset_left inter_subset_left)
            inter_subset_left) (card_le_card fun x hx => ?_)
          by_cases hxB5 : x ∈ B5
          · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
          · by_cases hxB2 : x ∈ B2
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
            · have hxNotB1 : x ∉ B1 := fun h => disjoint_left.mp hbB1 hx h
              exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, fun h => by rcases mem_union.mp h with h1 | h2; exact hxNotB1 h1; exact hxB2 h2⟩⟩))
        have hce := congrArg card heq
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
        exact hce
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      simp only [hbb0, ↓reduceIte, add_zero]
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
  have hs := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hb0_mem : b0 ∈ (L3 L).erase B5 := mem_erase.mpr ⟨hb0_ne_B5, hb0⟩
  have hsum_b0 : ∑ b ∈ (L3 L).erase B5, (if b = b0 then 2 else 0) = 2 := by
    rw [sum_ite_eq', if_pos hb0_mem]
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum_b0, hB2_inc] at hs
  have hbound : 22 ≤ 2 * U.card.choose 2 + 2 + 4 * B2.card := by omega
  rw [hU_card] at hbound
  interval_cases hB2v : B2.card
  · rfl
  · exact absurd hbound (by decide)
  · exact absurd hbound (by decide)

private lemma V9_meets_B5_no_two_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v0 : Fin 12} (hv9 : v0 ∈ V9 L) {bv : Block} (hbv : bv ∈ L3 L) (hv0bv : v0 ∈ bv)
    (hmeet : (bv ∩ B5).Nonempty) :
    (V7 L \ B5).card ≤ 1 := by
  by_contra hgt1
  have hB2_ge2 : 2 ≤ (V7 L \ B5).card := by omega
  obtain ⟨_, hweight, hspec⟩ := V7p_bounds_ext L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  have hv0_V9 : 1 ≤ (V9 L).card := card_pos.mpr ⟨v0, hv9⟩
  have hV7_ge_B2 : (V7 L \ B5).card ≤ (V7 L).card := card_le_card sdiff_subset
  have hV9_1 : (V9 L).card = 1 := by omega
  obtain ⟨hV8_0, hB2_2⟩ := hspec B5 hB5L hB5c hV9_1 hB2_ge2
  have hV9_eq : V9 L = {v0} := (card_eq_one.mp hV9_1).elim fun x hx => by
    rw [hx] at hv9 ⊢; rw [mem_singleton.mp hv9]
  set B1 := V89 L
  set B2 := V7 L \ B5
  have hB1_eq : B1 = {v0} := by
    ext x; simp only [B1, V89, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h8
      by_cases h9 : deg2 L x = 9
      · have hx9 : x ∈ V9 L := mem_filter.mpr ⟨mem_univ _, h9⟩
        rw [hV9_eq, mem_singleton] at hx9; exact hx9
      · have hle9 : deg2 L x ≤ 9 :=
          E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 x
        have hx8 : x ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by omega⟩
        rw [card_eq_zero.mp hV8_0] at hx8; exact (notMem_empty _ hx8).elim
    · rintro rfl; have := (mem_filter.mp hv9).2; omega
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 4 := by
    rw [card_sdiff_of_subset hB12_sub, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_singleton, hB2_2]
  have hv0_props := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c (by change v0 ∈ B1; rw [hB1_eq]; exact mem_singleton_self v0)
  have hbv_ne : bv ≠ B5 := fun h => hv0_props.1 (h ▸ hv0bv)
  have hbv_card : bv.card = 3 := by
    have := hv0_props.2.choose_spec.2.2.2 bv hbv hv0bv
    have hsum := hv0_props.2.choose_spec.2.2.1
    have h9 : deg2 L v0 = 9 := (mem_filter.mp hv9).2
    rw [← this] at hsum; omega
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpart_b : ∀ b ∈ (L3 L).erase B5,
      (b ∩ U).card + (b ∩ B1).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
    intro b hb
    have hd1 : Disjoint (b ∩ U) (b ∩ B1) := by
      rw [disjoint_left]; intro x h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_left _ (mem_inter.mp h2).2)
    have hd2 : Disjoint (b ∩ U ∪ b ∩ B1) (b ∩ B2) := by
      rw [disjoint_left]; intro x h1 h2
      rcases mem_union.mp h1 with hU | hB1
      · exact (mem_sdiff.mp (mem_inter.mp hU).2).2 (mem_union_right _ (mem_inter.mp h2).2)
      · exact disjoint_left.mp hB12_disj (mem_inter.mp hB1).2 (mem_inter.mp h2).2
    have hd3 : Disjoint ((b ∩ U ∪ b ∩ B1) ∪ b ∩ B2) (b ∩ B5) := by
      rw [disjoint_left]; intro x h1 h2
      have hxB5 := (mem_inter.mp h2).2
      rcases mem_union.mp h1 with h12 | hB2
      · rcases mem_union.mp h12 with hU | hB1
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
        · exact hv0_props.1 (mem_singleton.mp (hB1_eq ▸ (mem_inter.mp hB1).2) ▸ hxB5)
      · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
    have heq : ((b ∩ U ∪ b ∩ B1) ∪ b ∩ B2) ∪ b ∩ B5 = b := by
      refine eq_of_subset_of_card_le (union_subset (union_subset (union_subset
        inter_subset_left inter_subset_left) inter_subset_left) inter_subset_left)
        (card_le_card fun x hx => ?_)
      by_cases hxB5 : x ∈ B5
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
      · by_cases hxB1 : x ∈ B1
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB1⟩)))
        · by_cases hxB2 : x ∈ B2
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩,
                fun h => by rcases mem_union.mp h with h1 | h2; exact hxB1 h1; exact hxB2 h2⟩⟩)))
    have hce := congrArg card heq
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
    exact hce
  have hB1_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B1).card = 1 := by
    have hpt : ∀ b ∈ (L3 L).erase B5, (b ∩ B1).card = if b = bv then 1 else 0 := by
      intro b hb
      split_ifs with hbbv
      · subst hbbv; have : b ∩ B1 = {v0} := by
          ext x; simp only [hB1_eq, mem_inter, mem_singleton]; constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨hv0bv, rfl⟩
        rw [this, card_singleton]
      · have : b ∩ B1 = ∅ := by
          ext x; simp only [hB1_eq, mem_inter, mem_singleton, notMem_empty, iff_false]
          rintro ⟨hxb, rfl⟩
          exact hbbv ((hv0_props.2.choose_spec.2.2.2 b (mem_erase.mp hb).2 hxb).trans
            (hv0_props.2.choose_spec.2.2.2 bv hbv hv0bv).symm)
        rw [this, card_empty]
    rw [sum_congr rfl hpt, sum_ite_eq', if_pos (mem_erase.mpr ⟨hbv_ne, hbv⟩)]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    have hpart := hpart_b b hb
    have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
    rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
    · simp only [h3, ↓reduceIte]
      by_cases hcU : 2 ≤ (b ∩ U).card
      · have : 1 ≤ (b ∩ U).card.choose 2 := by
          have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
      · omega
    · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
      have hB1_0 : (b ∩ B1).card = 0 := by
        have hne : b ≠ bv := fun h => by rw [h] at h4; omega
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx; rw [hB1_eq, mem_inter, mem_singleton] at hx
        exact hne ((hv0_props.2.choose_spec.2.2.2 b hbL3 (hx.2 ▸ hx.1)).trans
          (hv0_props.2.choose_spec.2.2.2 bv hbv hv0bv).symm)
      have hcU : 3 ≤ (b ∩ U).card := by omega
      have : 3 ≤ (b ∩ U).card.choose 2 := by
        have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
      omega
  -- Wait: hB1_0 above used `ext` on `card_eq_zero`, let's simplify hB1_0 if needed
  have hsum := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) =
      2 * (L.filter fun b => b.card = 3).card + 6 * (L.filter fun b => b.card = 4).card := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3' : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4' : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3', hc4']
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hB1_inc, hB2_inc] at hsum
  have hU4_c : U.card.choose 2 = 6 := by rw [hU_card]; decide
  rw [hU4_c] at hU_pairs
  have hn4_0 : (L.filter fun b => b.card = 4).card = 0 := by omega
  have heq_sum : 2 * (L.filter fun b => b.card = 3).card + 6 * (L.filter fun b => b.card = 4).card = 22 := by omega
  have hsum_eq : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) =
      ∑ b ∈ (L3 L).erase B5, (2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card) := by
    rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hB1_inc, hB2_inc]
    omega
  have hpt_eq : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) =
      2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card := by
    intro b hb
    by_contra hne
    have hlt : (if b.card = 3 then 2 else 6) <
        2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card :=
      lt_of_le_of_ne (hpt b hb) hne
    have hlt_sum := sum_lt_sum (fun x hx => hpt x hx) ⟨b, hb, hlt⟩
    omega
  have hall_3 : ∀ b ∈ (L3 L).erase B5, b.card = 3 := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
    · exact h3
    · exfalso
      have hb4 : b ∈ L.filter (fun b => b.card = 4) := mem_filter.mpr ⟨(mem_filter.mp hbL3).1, h4⟩
      have hpos : 0 < (L.filter fun b => b.card = 4).card := card_pos.mpr ⟨b, hb4⟩
      omega
  have hall_meet_B5 : ∀ b ∈ (L3 L).erase B5, (b ∩ B5).Nonempty := by
    intro b hb
    have h3 := hall_3 b hb
    have heq := hpt_eq b hb
    simp only [h3, ↓reduceIte] at heq
    have hpart := hpart_b b hb
    have hsum1 : (b ∩ U).card.choose 2 + (b ∩ B1).card + (b ∩ B2).card = 1 := by omega
    by_cases hc2 : (b ∩ U).card.choose 2 = 1
    · have hU2 : (b ∩ U).card = 2 := by
        have : (b ∩ U).card ≤ 3 := h3 ▸ card_le_card inter_subset_left
        interval_cases (b ∩ U).card <;> norm_num at hc2 <;> try rfl
      have hB12 : (b ∩ B1).card = 0 ∧ (b ∩ B2).card = 0 := ⟨by omega, by omega⟩
      have hB5_1 : (b ∩ B5).card = 1 := by omega
      exact card_pos.mp (by omega)
    · have hc0 : (b ∩ U).card.choose 2 = 0 := by omega
      have hU_le1 : (b ∩ U).card ≤ 1 := by
        have : (b ∩ U).card ≤ 3 := h3 ▸ card_le_card inter_subset_left
        interval_cases (b ∩ U).card <;> norm_num at hc0 <;> omega
      have hB5_le1 := hlin b (mem_filter.mp (mem_erase.mp hb).2).1 B5 hB5L (mem_erase.mp hb).1
      have hB1_le1 : (b ∩ B1).card ≤ 1 := by rw [hB1_eq]; exact (card_le_card inter_subset_right).trans (by simp)
      have hB2_le1 : (b ∩ B2).card ≤ 1 := by omega
      have hB5_1 : (b ∩ B5).card = 1 := by omega
      exact card_pos.mp (by omega)
  have hsum_U_inc : 17 ≤ ∑ b ∈ (L3 L).erase B5, (b ∩ U).card := by
    have hpt_U : ∀ b ∈ (L3 L).erase B5,
        2 * (b ∩ U).card.choose 2 + (b ∩ B2).card + (b ∩ B1).card ≤ (b ∩ U).card := by
      intro b hb
      have h3 := hall_3 b hb
      have heq := hpt_eq b hb; simp only [h3, ↓reduceIte] at heq
      have hpart := hpart_b b hb
      have hB5_le1 := hlin b (mem_filter.mp (mem_erase.mp hb).2).1 B5 hB5L (mem_erase.mp hb).1
      have : (b ∩ U).card ≤ 3 := h3 ▸ card_le_card inter_subset_left
      interval_cases (b ∩ U).card <;> norm_num at heq hpart ⊢ <;> omega
    have hsU := sum_le_sum hpt_U
    have hsum_c2 : ∑ b ∈ (L3 L).erase B5, (b ∩ U).card.choose 2 = 6 := by
      have hpt_c2 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) =
          2 * ∑ b ∈ (L3 L).erase B5, (b ∩ U).card.choose 2 + 2 * 1 + 2 * (2 * 2) := by
        calc ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6)
            = ∑ b ∈ (L3 L).erase B5, (2 * (b ∩ U).card.choose 2 + 2 * (b ∩ B1).card + 2 * (b ∩ B2).card) :=
              sum_congr rfl hpt_eq
          _ = 2 * ∑ b ∈ (L3 L).erase B5, (b ∩ U).card.choose 2 + 2 * (∑ b ∈ (L3 L).erase B5, (b ∩ B1).card) +
              2 * (∑ b ∈ (L3 L).erase B5, (b ∩ B2).card) := by
                rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
          _ = _ := by rw [hB1_inc, hB2_inc, hB2_2]
      rw [hsp26, heq_sum] at hpt_c2
      omega
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hsum_c2, hB2_inc, hB2_2, hB1_inc] at hsU
    omega
  have hsum_deg_U : ∑ u ∈ U, ((L3 L).erase B5 |>.filter fun b => u ∈ b).card =
      ∑ b ∈ (L3 L).erase B5, (b ∩ U).card := by
    calc ∑ u ∈ U, ((L3 L).erase B5 |>.filter fun b => u ∈ b).card
        = ∑ u ∈ U, ∑ b ∈ (L3 L).erase B5, (if u ∈ b then 1 else 0) := by
          refine sum_congr rfl fun u _ => ?_; rw [card_filter]
      _ = ∑ b ∈ (L3 L).erase B5, ∑ u ∈ U, (if u ∈ b then 1 else 0) := sum_comm
      _ = ∑ b ∈ (L3 L).erase B5, (b ∩ U).card := by
          refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
  have hex_u5 : ∃ u ∈ U, 5 ≤ ((L3 L).erase B5 |>.filter fun b => u ∈ b).card := by
    by_contra hno
    push Not at hno
    have hle16 : ∑ u ∈ U, ((L3 L).erase B5 |>.filter fun b => u ∈ b).card ≤ ∑ _u ∈ U, 4 :=
      sum_le_sum fun u hu => by have := hno u hu; omega
    rw [sum_const, smul_eq_mul, hU_card, hsum_deg_U] at hle16
    omega
  obtain ⟨u, _, hu5⟩ := hex_u5
  let K := ((L3 L).erase B5).filter (fun b => u ∈ b)
  let K_sub := insert B5 K
  have hB5notK : B5 ∉ K := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hK_card : 6 ≤ K_sub.card := by
    change 5 ≤ K.card at hu5
    dsimp only [K_sub]; rw [card_insert_of_notMem hB5notK]; omega
  have hK_sub_L3 : K_sub ⊆ L3 L := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hbK
    · exact mem_filter.mpr ⟨hB5L, by omega⟩
    · exact (mem_erase.mp (mem_filter.mp hbK).1).2
  have hinj : ∀ b1 (hb1 : b1 ∈ K_sub), ∀ b2 (hb2 : b2 ∈ K_sub), b1 ≠ b2 → c3 ⟨b1, hK_sub_L3 hb1⟩ ≠ c3 ⟨b2, hK_sub_L3 hb2⟩ := by
    intro b1 hb1 b2 hb2 hne
    refine hc3 ⟨b1, hK_sub_L3 hb1⟩ ⟨b2, hK_sub_L3 hb2⟩ (fun h => hne (congrArg Subtype.val h)) ?_
    rcases mem_insert.mp hb1 with rfl | hb1K <;> rcases mem_insert.mp hb2 with rfl | hb2K
    · exact (hne rfl).elim
    · rw [inter_comm]; exact hall_meet_B5 b2 (mem_filter.mp hb2K).1
    · exact (hall_meet_B5 b1 (mem_filter.mp hb1K).1)
    · exact ⟨u, mem_inter.mpr ⟨(mem_filter.mp hb1K).2, (mem_filter.mp hb2K).2⟩⟩
  have him_le : (K_sub.attach.image fun b => c3 ⟨b.1, hK_sub_L3 b.2⟩).card ≤ 5 :=
    (card_le_univ _).trans_eq (Fintype.card_fin 5)
  have him_eq : (K_sub.attach.image fun b => c3 ⟨b.1, hK_sub_L3 b.2⟩).card = K_sub.card := by
    rw [card_image_of_injOn, card_attach]
    intro a _ b _ heq
    by_contra hne
    exact hinj a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h)) heq
  omega

private lemma V9_two_no_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {u v : Fin 12} (huv : u ≠ v) (hu9 : u ∈ V9 L) (hv9 : v ∈ V9 L) :
    (V7 L \ B5).card = 0 := by
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set B1 := V89 L
  set B2 := V7 L \ B5
  have huB1 : u ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu9).2; omega⟩
  have hvB1 : v ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  have hB1_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB1_eq : B1 = {u, v} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair huv]; exact hB1_le2)).symm
  have hV7p_le4 := hV7p.1
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ V7p L := union_subset
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega⟩)
  have hB2_le2 : B2.card ≤ 2 := by
    have := card_le_card hB12_sub
    rw [card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv] at this; omega
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_subW : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 7 - (2 + B2.card) := by
    rw [card_sdiff_of_subset hB12_subW, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv]
  obtain ⟨_, bu, hbu, hubu, hbusum, hbuu⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1
  obtain ⟨_, bv, hbv, hvbv, hbvsum, hbvu⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1
  have hbu_card : bu.card = 3 := by have := (mem_filter.mp hu9).2; omega
  have hbv_card : bv.card = 3 := by have := (mem_filter.mp hv9).2; omega
  have hbu_ne_B5 : bu ≠ B5 := fun h =>
    (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1).1 (h ▸ hubu)
  have hbv_ne_B5 : bv ≠ B5 := fun h =>
    (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1).1 (h ▸ hvbv)
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + (if b = bu ∨ b = bv then 2 else 0) + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    by_cases hbb : b = bu ∨ b = bv
    · have hbc3 : b.card = 3 := by rcases hbb with rfl | rfl <;> assumption
      simp [hbb, hbc3]; omega
    · have hb_n_bu : b ≠ bu := fun h => hbb (Or.inl h)
      have hb_n_bv : b ≠ bv := fun h => hbb (Or.inr h)
      have hbB1 : Disjoint b B1 := by
        rw [disjoint_left]; intro x hxb hxB1
        rw [hB1_eq, mem_insert, mem_singleton] at hxB1
        rcases hxB1 with rfl | rfl
        · exact hb_n_bu (hbuu b hbL3 hxb)
        · exact hb_n_bv (hbvu b hbL3 hxb)
      have hb_part : (b ∩ U).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
        have hd1 : Disjoint (b ∩ U) (b ∩ B2) := by
          rw [disjoint_left]; intro x h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_right _ (mem_inter.mp h2).2)
        have hd2 : Disjoint (b ∩ U ∪ b ∩ B2) (b ∩ B5) := by
          rw [disjoint_left]; intro x h1 h2
          have hxB5 := (mem_inter.mp h2).2
          rcases mem_union.mp h1 with hU | hB2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
          · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
        have heq : (b ∩ U ∪ b ∩ B2) ∪ b ∩ B5 = b := by
          refine eq_of_subset_of_card_le (union_subset (union_subset inter_subset_left inter_subset_left)
            inter_subset_left) (card_le_card fun x hx => ?_)
          by_cases hxB5 : x ∈ B5
          · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
          · by_cases hxB2 : x ∈ B2
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
            · have hxNotB1 : x ∉ B1 := fun h => disjoint_left.mp hbB1 hx h
              exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, fun h => by rcases mem_union.mp h with h1 | h2; exact hxNotB1 h1; exact hxB2 h2⟩⟩))
        have hce := congrArg card heq
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
        exact hce
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      simp only [hbb, ↓reduceIte, add_zero]
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
  have hs := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hsum_bubv : ∑ b ∈ (L3 L).erase B5, (if b = bu ∨ b = bv then 2 else 0) ≤ 4 := by
    calc ∑ b ∈ (L3 L).erase B5, (if b = bu ∨ b = bv then 2 else 0)
        ≤ ∑ b ∈ (L3 L).erase B5, ((if b = bu then 2 else 0) + (if b = bv then 2 else 0)) :=
          sum_le_sum fun b _ => by by_cases h1 : b = bu <;> by_cases h2 : b = bv <;> simp [h1, h2]
      _ = ∑ b ∈ (L3 L).erase B5, (if b = bu then 2 else 0) +
          ∑ b ∈ (L3 L).erase B5, (if b = bv then 2 else 0) := sum_add_distrib
      _ ≤ 2 + 2 := by
          refine Nat.add_le_add ?_ ?_
          · by_cases hm : bu ∈ (L3 L).erase B5
            · rw [sum_ite_eq', if_pos hm]
            · rw [sum_ite_eq', if_neg hm]; omega
          · by_cases hm : bv ∈ (L3 L).erase B5
            · rw [sum_ite_eq', if_pos hm]
            · rw [sum_ite_eq', if_neg hm]; omega
      _ = 4 := rfl
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hB2_inc] at hs
  have hbound : 22 ≤ 2 * U.card.choose 2 + 4 + 4 * B2.card := by omega
  rw [hU_card] at hbound
  interval_cases hB2v : B2.card
  · rfl
  · exact absurd hbound (by decide)
  · exact absurd hbound (by decide)

private lemma V8_shared_block_no_two_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {u v : Fin 12} (huv : u ≠ v) (hu8 : u ∈ V8 L) (hv8 : v ∈ V8 L)
    {b0 : Block} (hb0 : b0 ∈ L3 L) (hub0 : u ∈ b0) (hvb0 : v ∈ b0) :
    (V7 L \ B5).card ≤ 1 := by
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set B1 := V89 L
  set B2 := V7 L \ B5
  have huB1 : u ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu8).2; omega⟩
  have hvB1 : v ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
  have hB1_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB1_eq : B1 = {u, v} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair huv]; exact hB1_le2)).symm
  have hV7p_le4 := hV7p.1
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ V7p L := union_subset
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega⟩)
  have hB2_le2 : B2.card ≤ 2 := by
    have := card_le_card hB12_sub
    rw [card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv] at this; omega
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_subW : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 7 - (2 + B2.card) := by
    rw [card_sdiff_of_subset hB12_subW, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv]
  have hu_props := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1
  have hv_props := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1
  have hb0_ne_B5 : b0 ≠ B5 := fun h => hu_props.1 (h ▸ hub0)
  have hb0_card : b0.card = 4 := by
    have := hu_props.2.choose_spec.2.2.2 b0 hb0 hub0
    have hsum := hu_props.2.choose_spec.2.2.1
    have h8 : deg2 L u = 8 := (mem_filter.mp hu8).2
    rw [← this] at hsum; omega
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + (if b = b0 then 6 else 0) + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    by_cases hbb0 : b = b0
    · subst hbb0; simp [hb0_card]; omega
    · have hbB1 : Disjoint b B1 := by
        rw [disjoint_left]; intro x hxb hxB1
        rw [hB1_eq, mem_insert, mem_singleton] at hxB1
        rcases hxB1 with rfl | rfl
        · exact hbb0 ((hu_props.2.choose_spec.2.2.2 b hbL3 hxb).trans
            (hu_props.2.choose_spec.2.2.2 b0 hb0 hub0).symm)
        · exact hbb0 ((hv_props.2.choose_spec.2.2.2 b hbL3 hxb).trans
            (hv_props.2.choose_spec.2.2.2 b0 hb0 hvb0).symm)
      have hb_part : (b ∩ U).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
        have hd1 : Disjoint (b ∩ U) (b ∩ B2) := by
          rw [disjoint_left]; intro x h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_right _ (mem_inter.mp h2).2)
        have hd2 : Disjoint (b ∩ U ∪ b ∩ B2) (b ∩ B5) := by
          rw [disjoint_left]; intro x h1 h2
          have hxB5 := (mem_inter.mp h2).2
          rcases mem_union.mp h1 with hU | hB2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
          · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
        have heq : (b ∩ U ∪ b ∩ B2) ∪ b ∩ B5 = b := by
          refine eq_of_subset_of_card_le (union_subset (union_subset inter_subset_left inter_subset_left)
            inter_subset_left) (card_le_card fun x hx => ?_)
          by_cases hxB5 : x ∈ B5
          · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
          · by_cases hxB2 : x ∈ B2
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
            · have hxNotB1 : x ∉ B1 := fun h => disjoint_left.mp hbB1 hx h
              exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, fun h => by rcases mem_union.mp h with h1 | h2; exact hxNotB1 h1; exact hxB2 h2⟩⟩))
        have hce := congrArg card heq
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
        exact hce
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      simp only [hbb0, ↓reduceIte, add_zero]
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
  have hs := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hb0_mem : b0 ∈ (L3 L).erase B5 := mem_erase.mpr ⟨hb0_ne_B5, hb0⟩
  have hsum_b0 : ∑ b ∈ (L3 L).erase B5, (if b = b0 then 6 else 0) = 6 := by
    rw [sum_ite_eq', if_pos hb0_mem]
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum_b0, hB2_inc] at hs
  have hbound : 22 ≤ 2 * U.card.choose 2 + 6 + 4 * B2.card := by omega
  rw [hU_card] at hbound
  interval_cases hB2v : B2.card
  · omega
  · omega
  · exact absurd hbound (by decide)

private lemma V9_one_no_three_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {v0 : Fin 12} (hv9 : v0 ∈ V9 L) :
    (V7 L \ B5).card ≤ 2 := by
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set B1 := V89 L
  set B2 := V7 L \ B5
  have hvB1 : v0 ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  have hB1_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ V7p L := union_subset
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega⟩)
  have hB1_ge1 : 1 ≤ B1.card := card_pos.mpr ⟨v0, hvB1⟩
  have hV7p_le4 := hV7p.1
  have hB2_le3 : B2.card ≤ 3 := by
    have := card_le_card hB12_sub
    rw [card_union_of_disjoint hB12_disj] at this; omega
  by_contra hgt; have hB2_eq3 : B2.card = 3 := by omega
  have hB1_eq : B1 = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvB1) (by
    rw [card_singleton]
    have := card_le_card hB12_sub; rw [card_union_of_disjoint hB12_disj, hB2_eq3] at this; omega)).symm
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_subW : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 3 := by
    rw [card_sdiff_of_subset hB12_subW, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_singleton, hB2_eq3]
  obtain ⟨_, b0, hb0, hv0b0, hb0sum, hb0u⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1
  have hb0_card : b0.card = 3 := by have := (mem_filter.mp hv9).2; omega
  have hb0_ne_B5 : b0 ≠ B5 := fun h =>
    (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1).1 (h ▸ hv0b0)
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + (if b = b0 then 2 else 0) + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    by_cases hbb0 : b = b0
    · subst hbb0; simp [hb0_card]; omega
    · have hbB1 : Disjoint b B1 := by
        rw [disjoint_left]; intro x hxb hxB1
        rw [hB1_eq, mem_singleton] at hxB1; subst hxB1
        exact hbb0 (hb0u b hbL3 hxb)
      have hb_part : (b ∩ U).card + (b ∩ B2).card + (b ∩ B5).card = b.card := by
        have hd1 : Disjoint (b ∩ U) (b ∩ B2) := by
          rw [disjoint_left]; intro x h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_right _ (mem_inter.mp h2).2)
        have hd2 : Disjoint (b ∩ U ∪ b ∩ B2) (b ∩ B5) := by
          rw [disjoint_left]; intro x h1 h2
          have hxB5 := (mem_inter.mp h2).2
          rcases mem_union.mp h1 with hU | hB2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
          · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
        have heq : (b ∩ U ∪ b ∩ B2) ∪ b ∩ B5 = b := by
          refine eq_of_subset_of_card_le (union_subset (union_subset inter_subset_left inter_subset_left)
            inter_subset_left) (card_le_card fun x hx => ?_)
          by_cases hxB5 : x ∈ B5
          · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
          · by_cases hxB2 : x ∈ B2
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩))
            · have hxNotB1 : x ∉ B1 := fun h => disjoint_left.mp hbB1 hx h
              exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, fun h => by rcases mem_union.mp h with h1 | h2; exact hxNotB1 h1; exact hxB2 h2⟩⟩))
        have hce := congrArg card heq
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hce
        exact hce
      have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
      simp only [hbb0, ↓reduceIte, add_zero]
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
      · simp only [h3, ↓reduceIte]
        by_cases hcU : 2 ≤ (b ∩ U).card
        · have : 1 ≤ (b ∩ U).card.choose 2 := by
            have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
        · omega
      · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
        have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
        have hcU : 3 ≤ (b ∩ U).card := by omega
        have : 3 ≤ (b ∩ U).card.choose 2 := by
          have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
        omega
  have hs := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hb0_mem : b0 ∈ (L3 L).erase B5 := mem_erase.mpr ⟨hb0_ne_B5, hb0⟩
  have hsum_b0 : ∑ b ∈ (L3 L).erase B5, (if b = b0 then 2 else 0) = 2 := by
    rw [sum_ite_eq', if_pos hb0_mem]
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hsum_b0, hB2_inc] at hs
  have hbound : 22 ≤ 2 * U.card.choose 2 + 2 + 4 * B2.card := by omega
  rw [hU_card, hB2_eq3] at hbound
  norm_num at hbound

private lemma V9_V8_no_two_V7_W (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    {u v : Fin 12} (huv : u ≠ v) (hu9 : u ∈ V9 L) (hv8 : v ∈ V8 L) :
    (V7 L \ B5).card ≤ 1 := by
  obtain ⟨_, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
  set n3 := (L.filter fun b => b.card = 3).card
  set n4 := (L.filter fun b => b.card = 4).card
  have hV7p := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  set B1 := V89 L
  set B2 := V7 L \ B5
  have huB1 : u ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu9).2; omega⟩
  have hvB1 : v ∈ B1 := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
  have hB1_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB1_eq : B1 = {u, v} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [card_pair huv]; exact hB1_le2)).symm
  have hV7p_le4 := hV7p.1
  have hB12_disj : Disjoint B1 B2 := by
    rw [disjoint_left]; intro x hx1 hx2
    have := (mem_filter.mp hx1).2; have := (mem_filter.mp (mem_sdiff.mp hx2).1).2; omega
  have hB12_sub : B1 ∪ B2 ⊆ V7p L := union_subset
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp (mem_sdiff.mp hx).1).2; omega⟩)
  have hB2_le2 : B2.card ≤ 2 := by
    have := card_le_card hB12_sub
    rw [card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv] at this; omega
  by_contra hgt; have hB2_eq2 : B2.card = 2 := by omega
  set U := (univ \ B5) \ (B1 ∪ B2)
  have hB12_subW : B1 ∪ B2 ⊆ univ \ B5 := union_subset
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hx).1⟩)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
  have hU_card : U.card = 3 := by
    rw [card_sdiff_of_subset hB12_subW, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, card_union_of_disjoint hB12_disj, hB1_eq, card_pair huv, hB2_eq2]
  obtain ⟨_, bu, hbu, hubu, hbusum, hbuu⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1
  obtain ⟨_, bv, hbv, hvbv, hbvsum, hbvu⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1
  have hbu_card : bu.card = 3 := by have := (mem_filter.mp hu9).2; omega
  have hbv_card : bv.card = 4 := by have := (mem_filter.mp hv8).2; omega
  have hbu_ne_bv : bu ≠ bv := fun h => by rw [h] at hbu_card; omega
  have hbu_ne_B5 : bu ≠ B5 := fun h => (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c huB1).1 (h ▸ hubu)
  have hbv_ne_B5 : bv ≠ B5 := fun h => (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hvB1).1 (h ▸ hvbv)
  have hB2_only_3 : ∀ b ∈ (L3 L).erase B5, b.card = 4 → Disjoint b B2 := by
    intro b hb hb4
    rw [disjoint_left]; intro x hxb hxB2
    obtain ⟨hx7, hxNotB5⟩ := mem_sdiff.mp hxB2
    obtain ⟨b1, b2, _, _, _, hb1c, hb2c, _, _, hun⟩ :=
      V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB5
    rcases hun b (mem_erase.mp hb).2 hxb with rfl | rfl <;> omega
  have hB2_inc : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card = 2 * B2.card := by
    have h1 : ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card =
        ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
      calc ∑ b ∈ (L3 L).erase B5, (b ∩ B2).card
          = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ B2, (if x ∈ b then 1 else 0) := by
            refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
        _ = ∑ x ∈ B2, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
        _ = ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    rw [h1]
    calc ∑ x ∈ B2, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card
        = ∑ _x ∈ B2, 2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx7, hxNotB⟩ := mem_sdiff.mp hx
          obtain ⟨b1, b2, hb1, hb2, hb12, _, _, hxb1, hxb2, hun⟩ :=
            V7_not_B5_props L hsize hlin hcov hle5 hB5u hx7 hxNotB
          have hb1ne : b1 ≠ B5 := fun h => hxNotB (h ▸ hxb1)
          have hb2ne : b2 ≠ B5 := fun h => hxNotB (h ▸ hxb2)
          have hpair : ((L3 L).erase B5 |>.filter fun b => x ∈ b) = {b1, b2} := by
            ext b; simp only [mem_filter, mem_erase, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨_, hbL3⟩, hxb⟩; exact hun b hbL3 hxb
            · rintro (rfl | rfl)
              · exact ⟨⟨hb1ne, hb1⟩, hxb1⟩
              · exact ⟨⟨hb2ne, hb2⟩, hxb2⟩
          rw [hpair, card_pair hb12]
      _ = 2 * B2.card := by simp [mul_comm]
  have hpt : ∀ b ∈ (L3 L).erase B5,
      (if b.card = 3 then 2 else 6) ≤
      2 * (b ∩ U).card.choose 2 + (if b = bu then 2 else if b = bv then 4 else 0) + 2 * (b ∩ B2).card := by
    intro b hb
    have hbL3 := (mem_erase.mp hb).2; have hbne := (mem_erase.mp hb).1
    have hb_part_gen : (b ∩ U).card + (b ∩ B2).card + (b ∩ B1).card + (b ∩ B5).card = b.card := by
      have hd12 : Disjoint (b ∩ U) (b ∩ B2) := by
        rw [disjoint_left]; intro x h1 h2
        exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_union_right _ (mem_inter.mp h2).2)
      have hd123 : Disjoint (b ∩ U ∪ b ∩ B2) (b ∩ B1) := by
        rw [disjoint_left]; intro x h1 h2
        have hxB1 := (mem_inter.mp h2).2
        rcases mem_union.mp h1 with hU | hB2
        · exact (mem_sdiff.mp (mem_inter.mp hU).2).2 (mem_union_left _ hxB1)
        · exact disjoint_left.mp hB12_disj hxB1 (mem_inter.mp hB2).2
      have hd1234 : Disjoint ((b ∩ U ∪ b ∩ B2) ∪ b ∩ B1) (b ∩ B5) := by
        rw [disjoint_left]; intro x h1 h2
        have hxB5 := (mem_inter.mp h2).2
        rcases mem_union.mp h1 with h12 | hB1
        · rcases mem_union.mp h12 with hU | hB2
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hU).2).1).2 hxB5
          · exact (mem_sdiff.mp (mem_inter.mp hB2).2).2 hxB5
        · exact (deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c (mem_inter.mp hB1).2).1 hxB5
      have heq : ((b ∩ U ∪ b ∩ B2) ∪ b ∩ B1) ∪ b ∩ B5 = b := by
        refine eq_of_subset_of_card_le (union_subset (union_subset (union_subset inter_subset_left inter_subset_left)
          inter_subset_left) inter_subset_left) (card_le_card fun x hx => ?_)
        by_cases hxB5 : x ∈ B5
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxB5⟩)
        · by_cases hxB1 : x ∈ B1
          · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB1⟩))
          · by_cases hxB2 : x ∈ B2
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxB2⟩)))
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, mem_sdiff.mpr
                ⟨mem_sdiff.mpr ⟨mem_univ _, hxB5⟩, fun h => by rcases mem_union.mp h with h1 | h2; exact hxB1 h1; exact hxB2 h2⟩⟩)))
      have hce := congrArg card heq
      rw [card_union_of_disjoint hd1234, card_union_of_disjoint hd123, card_union_of_disjoint hd12] at hce
      exact hce
    by_cases hbbu : b = bu
    · subst hbbu; simp [hbu_card]; omega
    · by_cases hbbv : b = bv
      · subst b
        have hbv_B1 : (bv ∩ B1).card = 1 := by
          have heq : bv ∩ B1 = {v} := by
            ext x; simp only [mem_inter, mem_singleton]; constructor
            · rintro ⟨hxbv, hxB1⟩
              rw [hB1_eq, mem_insert, mem_singleton] at hxB1
              rcases hxB1 with rfl | rfl
              · exact (hbu_ne_bv (hbuu bv hbv hxbv).symm).elim
              · rfl
            · rintro rfl; exact ⟨hvbv, hvB1⟩
          rw [heq, card_singleton]
        have hbv_B2 : (bv ∩ B2).card = 0 :=
          card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 bv (mem_erase.mpr ⟨hbv_ne_B5, hbv⟩) hbv_card))
        have hbv_B5 : (bv ∩ B5).card ≤ 1 := hlin bv (mem_filter.mp hbv).1 B5 hB5L hbv_ne_B5
        have hU2 : 2 ≤ (bv ∩ U).card := by omega
        have hch1 : 1 ≤ (bv ∩ U).card.choose 2 := by
          have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hU2
        have hne : ¬ bv.card = 3 := by omega
        simp [hbbu, hne, hbv_card]; omega
      · have hbB1 : (b ∩ B1).card = 0 := by
          rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_left]
          intro x hxb hxB1
          rw [hB1_eq, mem_insert, mem_singleton] at hxB1
          rcases hxB1 with rfl | rfl
          · exact hbbu (hbuu b hbL3 hxb)
          · exact hbbv (hbvu b hbL3 hxb)
        have hbB5 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne
        simp only [hbbu, hbbv, ↓reduceIte, add_zero]
        rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
        · simp only [h3, ↓reduceIte]
          by_cases hcU : 2 ≤ (b ∩ U).card
          · have : 1 ≤ (b ∩ U).card.choose 2 := by
              have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
            omega
          · omega
        · simp only [h4, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
          have hB2_0 : (b ∩ B2).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hB2_only_3 b hb h4))
          have hcU : 3 ≤ (b ∩ U).card := by omega
          have : 3 ≤ (b ∩ U).card.choose 2 := by
            have : (3 : ℕ).choose 2 = 3 := rfl; exact this ▸ Nat.choose_le_choose 2 hcU
          omega
  have hs := sum_le_sum hpt
  have hsp26 : ∑ b ∈ (L3 L).erase B5, (if b.card = 3 then 2 else 6) = 2 * n3 + 6 * n4 := by
    have hpt2 : ∀ b ∈ (L3 L).erase B5,
        (if b.card = 3 then 2 else 6) =
        2 * (if b.card = 3 then 1 else 0) + 6 * (if b.card = 4 then 1 else 0) := by
      intro b hb
      rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_erase.mp hb).2 (mem_erase.mp hb).1 with h3 | h4 <;> simp [*]
    rw [sum_congr rfl hpt2, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc3 : ((L3 L).erase B5).filter (fun b => b.card = 3) = L.filter (fun b => b.card = 3) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h3⟩; exact ⟨hbL, h3⟩
      · rintro ⟨hbL, h3⟩; exact ⟨⟨fun h => by rw [h] at h3; omega, hbL, by omega⟩, h3⟩
    have hc4 : ((L3 L).erase B5).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b; simp only [L3, mem_filter, mem_erase]; constructor
      · rintro ⟨⟨_, hbL, _⟩, h4⟩; exact ⟨hbL, h4⟩
      · rintro ⟨hbL, h4⟩; exact ⟨⟨fun h => by rw [h] at h4; omega, hbL, by omega⟩, h4⟩
    simp only [sum_boole, Nat.cast_id, hc3, hc4]; rfl
  have hsum_bubv : ∑ b ∈ (L3 L).erase B5, (if b = bu then 2 else if b = bv then 4 else 0) ≤ 6 := by
    calc ∑ b ∈ (L3 L).erase B5, (if b = bu then 2 else if b = bv then 4 else 0)
        ≤ ∑ b ∈ (L3 L).erase B5, ((if b = bu then 2 else 0) + (if b = bv then 4 else 0)) :=
          sum_le_sum fun b _ => by split_ifs <;> omega
      _ = ∑ b ∈ (L3 L).erase B5, (if b = bu then 2 else 0) +
          ∑ b ∈ (L3 L).erase B5, (if b = bv then 4 else 0) := sum_add_distrib
      _ ≤ 2 + 4 := by
          refine Nat.add_le_add ?_ ?_
          · by_cases hm : bu ∈ (L3 L).erase B5
            · rw [sum_ite_eq', if_pos hm]
            · rw [sum_ite_eq', if_neg hm]; omega
          · by_cases hm : bv ∈ (L3 L).erase B5
            · rw [sum_ite_eq', if_pos hm]
            · rw [sum_ite_eq', if_neg hm]; omega
      _ = 6 := rfl
  have hU_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L U
  have hU_disj_B5 : Disjoint U B5 := by
    rw [disjoint_left]; intro x hxU hxB5
    exact (mem_sdiff.mp (mem_sdiff.mp hxU).1).2 hxB5
  have hUB5_0 : (B5 ∩ U).card.choose 2 = 0 := by
    have : B5 ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp hU_disj_B5.symm
    rw [this, card_empty]; decide
  rw [hUB5_0, add_zero] at hU_pairs
  rw [hsp26, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hB2_inc] at hs
  have hbound : 22 ≤ 2 * U.card.choose 2 + 6 + 4 * B2.card := by omega
  rw [hU_card, hB2_eq2] at hbound
  norm_num at hbound

/- ## Section 3: Matching Absorption and Edge Availability -/

private def EdgeAvail (L : Space) (c3 : ↑(L3 L) → Fin 5) (c : Fin 5) (v w : Fin 12) : Prop :=
  v ≠ w ∧ ({v, w} : Block) ∈ L2 L ∧ v ∉ supp L c3 c ∧ w ∉ supp L c3 c

private lemma edgeAvail_symm {L : Space} {c3 : ↑(L3 L) → Fin 5} {c : Fin 5} {v w : Fin 12}
    (h : EdgeAvail L c3 c v w) : EdgeAvail L c3 c w v :=
  ⟨h.1.symm, by rw [pair_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

private lemma forest_of_card_le_two (E : Space) (h2 : ∀ e ∈ E, e.card = 2)
    (T : Block) (hT : T.card ≤ 2) :
    ∀ B : Block, B ⊆ T → B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  refine ⟨x, hxB, ?_⟩
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT
  have hsub : E.filter (fun e => x ∈ e ∧ e ⊆ B) ⊆
      (B.erase x).image (fun y => ({x, y} : Block)) := by
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (h2 e heE)
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨huv.symm, heB (by simp)⟩, rfl⟩
    · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huv, heB (by simp)⟩, pair_comm x u⟩
  calc (E.filter fun e => x ∈ e ∧ e ⊆ B).card
      ≤ ((B.erase x).image fun y => ({x, y} : Block)).card := card_le_card hsub
    _ ≤ (B.erase x).card := card_image_le
    _ ≤ 1 := by have := card_erase_add_one hxB; omega

private lemma solve_of_N (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 5 → Space)
    (hNL2 : ∀ c, N c ⊆ L2 L)
    (hNdisj : ∀ c, ∀ e1 ∈ N c, ∀ e2 ∈ N c, e1 ≠ e2 → Disjoint e1 e2)
    (hNS : ∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c))
    (hNpair : ∀ c1 c2, c1 ≠ c2 → Disjoint (N c1) (N c2))
    (hdeg : ∀ v : Fin 12, deg2 L v - (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card ≤ 7)
    (htop : (univ.filter fun v : Fin 12 =>
      deg2 L v - (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card = 7).card ≤ 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hcard_eq : ∀ v : Fin 12,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card =
        deg2 L v - (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card := by
    intro v
    set L2v := L.filter (fun e => e.card = 2 ∧ v ∈ e)
    set Uv := (univ.biUnion N).filter (fun e => v ∈ e)
    have hsd : L2v \ univ.biUnion N = L2v \ Uv := by
      ext e; simp only [L2v, Uv, mem_sdiff, mem_filter]; tauto
    have hUv_sub : Uv ⊆ L2v := by
      intro e he
      obtain ⟨heU, hve⟩ := mem_filter.mp he
      obtain ⟨c, _, heNc⟩ := mem_biUnion.mp heU
      have heL2 := mem_filter.mp (hNL2 c heNc)
      exact mem_filter.mpr ⟨heL2.1, heL2.2, hve⟩
    have hUv_eq : Uv = univ.biUnion (fun c => (N c).filter (fun e => v ∈ e)) := by
      ext e; simp only [Uv, mem_filter, mem_biUnion, mem_univ, true_and]; tauto
    have hpw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun c => (N c).filter (fun e => v ∈ e)) := by
      intro c1 _ c2 _ hne
      change Disjoint ((N c1).filter fun e => v ∈ e) ((N c2).filter fun e => v ∈ e)
      exact (hNpair c1 c2 hne).mono (filter_subset _ _) (filter_subset _ _)
    have hUv_card : Uv.card = (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card := by
      rw [hUv_eq, card_biUnion hpw]
      have hpt : ∀ c : Fin 5, ((N c).filter (fun e => v ∈ e)).card =
          if ∃ e ∈ N c, v ∈ e then 1 else 0 := by
        intro c
        split_ifs with h
        · obtain ⟨e0, he0N, hve0⟩ := h
          have hsing : (N c).filter (fun e => v ∈ e) = {e0} := by
            ext e; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨heN, hve⟩; by_contra hne
              exact disjoint_left.mp (hNdisj c e heN e0 he0N hne) hve hve0
            · rintro rfl; exact ⟨he0N, hve0⟩
          rw [hsing, card_singleton]
        · push Not at h
          have hemp : (N c).filter (fun e => v ∈ e) = ∅ := by
            ext e; simp only [mem_filter, notMem_empty, iff_false]
            rintro ⟨heN, hve⟩; exact h e heN hve
          rw [hemp, card_empty]
      rw [sum_congr rfl fun c _ => hpt c, sum_boole, Nat.cast_id]
    rw [hsd, card_sdiff_of_subset hUv_sub, hUv_card]
    rfl
  refine E19H1H2Analytic.color_of_match_absorb_fournier_12 L hsize 5 (by omega) c3 N hc3 hNdisj ?_ ?_ ?_
  · intro A e he
    have hd := hNS (c3 A) e he
    rw [disjoint_left]; intro z hzA hze
    exact disjoint_left.mp hd hze ((mem_supp_iff L c3 (c3 A) z).mpr ⟨A.1, A.2, hzA, rfl⟩)
  · intro v; rw [hcard_eq v]; have := hdeg v; omega
  · intro B hB hBne
    refine forest_of_card_le_two ((L.filter fun e => e.card = 2) \ univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2)
      (univ.filter fun v : Fin 12 => deg2 L v - (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card = 7)
      htop B (hB.trans ?_) hBne
    intro v hv
    have hv' := (mem_filter.mp hv).2
    rw [hcard_eq v] at hv'
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

private lemma solve_of_hits (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (H : Finset (Fin 5 × Block))
    (hHL2 : ∀ p ∈ H, p.2 ∈ L2 L)
    (hHS : ∀ p ∈ H, Disjoint p.2 (supp L c3 p.1))
    (hHmatch : ∀ c e1 e2, (c, e1) ∈ H → (c, e2) ∈ H → e1 ≠ e2 → Disjoint e1 e2)
    (hHuniq : ∀ c1 c2 e, (c1, e) ∈ H → (c2, e) ∈ H → c1 = c2)
    (hdeg : ∀ v : Fin 12, deg2 L v - (H.filter fun p => v ∈ p.2).card ≤ 7)
    (htop : (univ.filter fun v : Fin 12 => deg2 L v - (H.filter fun p => v ∈ p.2).card = 7).card ≤ 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let N : Fin 5 → Space := fun c => (H.filter fun p => p.1 = c).image Prod.snd
  have hmemN : ∀ c e, e ∈ N c ↔ (c, e) ∈ H := by
    intro c e; simp only [N, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨c', e'⟩, ⟨h1, rfl⟩, rfl⟩; exact h1
    · intro h; exact ⟨(c, e), ⟨h, rfl⟩, rfl⟩
  have hhits_eq : ∀ v : Fin 12,
      (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card = (H.filter fun p => v ∈ p.2).card := by
    intro v
    symm
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpH, hvp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_univ _, p.2, (hmemN p.1 p.2).mpr hpH, hvp⟩
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨hp1H, hvp1⟩ := mem_filter.mp hp1
      obtain ⟨hp2H, hvp2⟩ := mem_filter.mp hp2
      have h1' : (p1.1, p1.2) ∈ H := hp1H
      have h2' : (p1.1, p2.2) ∈ H := heq ▸ hp2H
      have he_eq : p1.2 = p2.2 := by
        by_contra hne
        exact disjoint_left.mp (hHmatch p1.1 p1.2 p2.2 h1' h2' hne) hvp1 hvp2
      exact Prod.ext heq he_eq
    · intro c hc
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
      exact ⟨(c, e), mem_filter.mpr ⟨(hmemN c e).mp heN, hve⟩, rfl⟩
  refine solve_of_N L hsize c3 hc3 N ?_ ?_ ?_ ?_ ?_ ?_
  · intro c e he; exact hHL2 (c, e) ((hmemN c e).mp he)
  · intro c e1 he1 e2 he2 hne; exact hHmatch c e1 e2 ((hmemN c e1).mp he1) ((hmemN c e2).mp he2) hne
  · intro c e he; exact hHS (c, e) ((hmemN c e).mp he)
  · intro c1 c2 hne; rw [disjoint_left]; intro e he1 he2
    exact hne (hHuniq c1 c2 e ((hmemN c1 e).mp he1) ((hmemN c2 e).mp he2))
  · intro v; rw [hhits_eq v]; exact hdeg v
  · have heq_set : (univ.filter fun v : Fin 12 =>
        deg2 L v - (univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card = 7) =
        (univ.filter fun v : Fin 12 => deg2 L v - (H.filter fun p => v ∈ p.2).card = 7) := by
      ext v; simp only [mem_filter, hhits_eq v]
    rw [heq_set]; exact htop

private lemma edgeAvail_disj {L : Space} {c3 : ↑(L3 L) → Fin 5} {c : Fin 5} {v w : Fin 12}
    (h : EdgeAvail L c3 c v w) : Disjoint ({v, w} : Block) (supp L c3 c) := by
  rw [disjoint_left]; intro z hz hzS
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact h.2.2.1 hzS
  · exact h.2.2.2 hzS

private lemma top_subset_surv (L : Space) (H : Finset (Fin 5 × Block)) (Surv : Block)
    (hSurv2 : Surv.card ≤ 2)
    (hV9 : ∀ v ∈ V9 L, 2 ≤ (H.filter fun p => v ∈ p.2).card)
    (hV8 : ∀ v ∈ V8 L, 1 ≤ (H.filter fun p => v ∈ p.2).card)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (hdrop : ∀ v ∈ V7p L, v ∉ Surv → deg2 L v - (H.filter fun p => v ∈ p.2).card ≤ 6) :
    (∀ v : Fin 12, deg2 L v - (H.filter fun p => v ∈ p.2).card ≤ 7) ∧
    (univ.filter fun v : Fin 12 => deg2 L v - (H.filter fun p => v ∈ p.2).card = 7).card ≤ 2 := by
  have hdeg : ∀ v : Fin 12, deg2 L v - (H.filter fun p => v ∈ p.2).card ≤ 7 := by
    intro v
    have h9 := hle9 v
    by_cases hv9 : deg2 L v = 9
    · have := hV9 v (mem_filter.mpr ⟨mem_univ _, hv9⟩); omega
    · by_cases hv8 : deg2 L v = 8
      · have := hV8 v (mem_filter.mpr ⟨mem_univ _, hv8⟩); omega
      · omega
  refine ⟨hdeg, (card_le_card fun v hv => ?_).trans hSurv2⟩
  have hv7 : deg2 L v - (H.filter fun p => v ∈ p.2).card = 7 := (mem_filter.mp hv).2
  have hv7p : v ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by omega⟩
  by_contra hnS
  have := hdrop v hv7p hnS
  omega

private lemma supp_inter_B5_le_three (L : Space)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {c : Fin 5} (hcB5 : c ≠ c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩)
    {v : Fin 12} (hvNot : v ∉ supp L c3 c) :
    (supp L c3 c ∩ B5).card ≤ 3 := by
  set Cc := (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
  have hsupp_eq : supp L c3 c = Cc.biUnion id := rfl
  have hdisj : (Cc : Set Block).PairwiseDisjoint id := by
    intro b1 hb1 b2 hb2 hne
    have h1 := mem_filter.mp (mem_coe.mp hb1)
    have h2 := mem_filter.mp (mem_coe.mp hb2)
    change Disjoint b1 b2
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hc3 ⟨b1, h1.1⟩ ⟨b2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
      (nonempty_iff_ne_empty.mpr hne_int) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
  have hcard_le11 : (supp L c3 c).card ≤ 11 := by
    have hsub : supp L c3 c ⊆ univ.erase v := fun x hx =>
      mem_erase.mpr ⟨fun h => hvNot (h ▸ hx), mem_univ _⟩
    calc (supp L c3 c).card ≤ (univ.erase v).card := card_le_card hsub
      _ = 11 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hsum_ge : 3 * Cc.card ≤ (supp L c3 c).card := by
    rw [hsupp_eq, card_biUnion hdisj]
    calc 3 * Cc.card = ∑ _b ∈ Cc, 3 := by simp [mul_comm]
      _ ≤ ∑ b ∈ Cc, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
  have hCc_le3 : Cc.card ≤ 3 := by omega
  have hsub_int : supp L c3 c ∩ B5 ⊆ Cc.biUnion (fun b => b ∩ B5) := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := mem_inter.mp hx
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hxS
    exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hxb, hxB⟩⟩
  calc (supp L c3 c ∩ B5).card
      ≤ (Cc.biUnion (fun b => b ∩ B5)).card := card_le_card hsub_int
    _ ≤ ∑ b ∈ Cc, (b ∩ B5).card := card_biUnion_le
    _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b hb => by
        obtain ⟨hbL3, hb', hcb⟩ := mem_filter.mp hb
        have hne : b ≠ B5 := fun h => by
          subst h; exact hcB5 hcb.symm
        exact hlin b (mem_filter.mp hbL3).1 B5 hB5L hne
    _ = Cc.card := by simp
    _ ≤ 3 := hCc_le3

private lemma V89_avail_B5 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v : Fin 12} (hv89 : v ∈ V89 L)
    {bv : Block} (hbv : bv ∈ L3 L) (hvbv : v ∈ bv)
    {c : Fin 5} (hc1 : c ≠ c3 ⟨bv, hbv⟩)
    (hc2 : c ≠ c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩) :
    ∃ w ∈ B5, w ∉ bv ∧ EdgeAvail L c3 c v w := by
  obtain ⟨hvNotB5, b0, hb0, hvb0, _, huniq⟩ :=
    deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv89
  have hbeq : bv = b0 := huniq bv hbv hvbv
  subst hbeq
  have hvNotS : v ∉ supp L c3 c := by
    intro hmem
    obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 c v).mp hmem
    have := huniq b' hb' hvb'
    subst this; exact hc1 hcb'.symm
  have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hc2 hvNotS
  have hbv_ne : bv ≠ B5 := fun h => hvNotB5 (h ▸ hvbv)
  have hbvB5 : (bv ∩ B5).card ≤ 1 := hlin bv (mem_filter.mp hbv).1 B5 hB5L hbv_ne
  have hsub_le : (B5 \ bv).card ≥ 4 := by
    have : B5 \ bv = B5 \ (bv ∩ B5) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
    rw [this, card_sdiff_of_subset inter_subset_right, hB5c]; omega
  have hne : (B5 \ (bv ∪ supp L c3 c)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : B5 \ bv ⊆ supp L c3 c ∩ B5 := fun x hx =>
      mem_inter.mpr ⟨by by_contra hns; exact (notMem_empty x (hemp ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
        fun h => by rcases mem_union.mp h with h1 | h2; exact (mem_sdiff.mp hx).2 h1; exact hns h2⟩)),
        (mem_sdiff.mp hx).1⟩
    have := card_le_card hsub; omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hwB5, hwn⟩ := mem_sdiff.mp hw
  have hwnbv : w ∉ bv := fun h => hwn (mem_union_left _ h)
  have hwnS : w ∉ supp L c3 c := fun h => hwn (mem_union_right _ h)
  have hvw : v ≠ w := fun h => hwnbv (h ▸ hvbv)
  have hL2 : ({v, w} : Block) ∈ L2 L :=
    pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => hwnbv (huniq b hb hvb ▸ hwb))
  exact ⟨w, hwB5, hwnbv, hvw, hL2, hvNotS, hwnS⟩

private lemma V9_disj_B5_two_edges (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v : Fin 12} (hv9 : v ∈ V9 L)
    {bv : Block} (hbv : bv ∈ L3 L) (hvbv : v ∈ bv)
    (hdisj : Disjoint bv B5)
    {c : Fin 5} (hc1 : c ≠ c3 ⟨bv, hbv⟩)
    (hc2 : c ≠ c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩) :
    ∃ w1 w2 : Fin 12, w1 ∈ B5 ∧ w2 ∈ B5 ∧ w1 ≠ w2 ∧
      EdgeAvail L c3 c v w1 ∧ EdgeAvail L c3 c v w2 := by
  have hv89 : v ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  obtain ⟨_, b0, _, _, _, huniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv89
  have hbeq := huniq bv hbv hvbv
  have hvNotS : v ∉ supp L c3 c := by
    intro hmem
    obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 c v).mp hmem
    have := (huniq b' hb' hvb').trans hbeq.symm
    subst this; exact hc1 hcb'.symm
  have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hc2 hvNotS
  have hrem2 : 2 ≤ (B5 \ (supp L c3 c ∩ B5)).card := by
    rw [card_sdiff_of_subset inter_subset_right, hB5c]; omega
  obtain ⟨w1, hw1, w2, hw2, hw12ne⟩ := one_lt_card.mp (by omega : 1 < (B5 \ (supp L c3 c ∩ B5)).card)
  have hw1B5 : w1 ∈ B5 := (mem_sdiff.mp hw1).1
  have hw2B5 : w2 ∈ B5 := (mem_sdiff.mp hw2).1
  have hw1nS : w1 ∉ supp L c3 c := fun h => (mem_sdiff.mp hw1).2 (mem_inter.mpr ⟨h, hw1B5⟩)
  have hw2nS : w2 ∉ supp L c3 c := fun h => (mem_sdiff.mp hw2).2 (mem_inter.mpr ⟨h, hw2B5⟩)
  have hw1nbv : w1 ∉ bv := disjoint_left.mp hdisj.symm hw1B5
  have hw2nbv : w2 ∉ bv := disjoint_left.mp hdisj.symm hw2B5
  have hv1 : v ≠ w1 := fun h => hw1nbv (h ▸ hvbv)
  have hv2 : v ≠ w2 := fun h => hw2nbv (h ▸ hvbv)
  have hL1 : ({v, w1} : Block) ∈ L2 L :=
    pair_mem_L2_of_not_shared L hsize hcov hv1 (fun b hb ⟨hvb, hwb⟩ =>
      hw1nbv ((huniq b hb hvb).trans hbeq.symm ▸ hwb))
  have hL2 : ({v, w2} : Block) ∈ L2 L :=
    pair_mem_L2_of_not_shared L hsize hcov hv2 (fun b hb ⟨hvb, hwb⟩ =>
      hw2nbv ((huniq b hb hvb).trans hbeq.symm ▸ hwb))
  exact ⟨w1, w2, hw1B5, hw2B5, hw12ne, ⟨hv1, hL1, hvNotS, hw1nS⟩, ⟨hv2, hL2, hvNotS, hw2nS⟩⟩

private lemma V9_shared_b0_two_B5_edges (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {u v : Fin 12} (huv : u ≠ v) (hu9 : u ∈ V9 L) (hv9 : v ∈ V9 L)
    {b0 : Block} (hb0 : b0 ∈ L3 L) (hub0 : u ∈ b0) (hvb0 : v ∈ b0)
    {c : Fin 5} (hc1 : c ≠ c3 ⟨b0, hb0⟩)
    (hc2 : c ≠ c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩) :
    2 ≤ ((B5 \ b0) \ supp L c3 c).card ∧
    ∀ w ∈ (B5 \ b0) \ supp L c3 c, EdgeAvail L c3 c u w ∧ EdgeAvail L c3 c v w := by
  have hu89 : u ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu9).2; omega⟩
  have hv89 : v ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  obtain ⟨huNB5, bu, hbu, hubu, hbusum, hu_uniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hu89
  obtain ⟨hvNB5, bv, hbv, hvbv, hbvsum, hv_uniq⟩ := deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv89
  have hbueq : bu = b0 := (hu_uniq b0 hb0 hub0).symm
  have hbveq : bv = b0 := (hv_uniq b0 hb0 hvb0).symm
  have hb0_3 : b0.card = 3 := by
    have h9 : deg2 L u = 9 := (mem_filter.mp hu9).2
    rw [hbueq] at hbusum; omega
  have hb0_ne_B5 : b0 ≠ B5 := fun h => huNB5 (h ▸ hub0)
  have huNotS : u ∉ supp L c3 c := by
    intro hm; obtain ⟨b', hb', hub', hcb'⟩ := (mem_supp_iff L c3 c u).mp hm
    have := hu_uniq b' hb' hub'
    rw [hbueq] at this; subst this; exact hc1 hcb'.symm
  have hvNotS : v ∉ supp L c3 c := by
    intro hm; obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 c v).mp hm
    have := hv_uniq b' hb' hvb'
    rw [hbveq] at this; subst this; exact hc1 hcb'.symm
  have hav : ∀ w ∈ (B5 \ b0) \ supp L c3 c, EdgeAvail L c3 c u w ∧ EdgeAvail L c3 c v w := by
    intro w hw
    have hwB5_nb0 : w ∈ B5 \ b0 := (mem_sdiff.mp hw).1
    have hwnS : w ∉ supp L c3 c := (mem_sdiff.mp hw).2
    have hwnb0 : w ∉ b0 := (mem_sdiff.mp hwB5_nb0).2
    have huw : u ≠ w := fun h => hwnb0 (h ▸ hub0)
    have hvw : v ≠ w := fun h => hwnb0 (h ▸ hvb0)
    have hLu : ({u, w} : Block) ∈ L2 L :=
      pair_mem_L2_of_not_shared L hsize hcov huw (fun b hb ⟨hub, hwb⟩ =>
        hwnb0 ((hu_uniq b hb hub).trans (hu_uniq b0 hb0 hub0).symm ▸ hwb))
    have hLv : ({v, w} : Block) ∈ L2 L :=
      pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ =>
        hwnb0 ((hv_uniq b hb hvb).trans (hv_uniq b0 hb0 hvb0).symm ▸ hwb))
    exact ⟨⟨huw, hLu, huNotS, hwnS⟩, ⟨hvw, hLv, hvNotS, hwnS⟩⟩
  refine ⟨?_, hav⟩
  by_cases hdisj : Disjoint b0 B5
  · have hB5_eq : B5 \ b0 = B5 := by
      ext x; simp only [mem_sdiff]; exact ⟨fun h => h.1, fun h => ⟨h, disjoint_left.mp hdisj.symm h⟩⟩
    rw [hB5_eq]
    have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hc2 huNotS
    have : B5 \ supp L c3 c = B5 \ (supp L c3 c ∩ B5) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
    rw [this, card_sdiff_of_subset inter_subset_right, hB5c]; omega
  · rw [not_disjoint_iff] at hdisj
    have h1 : (b0 ∩ B5).card = 1 := by
      have := hlin b0 (mem_filter.mp hb0).1 B5 hB5L hb0_ne_B5
      have hne : (b0 ∩ B5).Nonempty := let ⟨x, hx1, hx2⟩ := hdisj; ⟨x, mem_inter.mpr ⟨hx1, hx2⟩⟩
      have := card_pos.mpr hne
      omega
    have hB5_nb0_card : (B5 \ b0).card = 4 := by
      have : B5 \ b0 = B5 \ (b0 ∩ B5) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_right, hB5c, h1]
    have hb0_nb5_card : (b0 \ B5).card = 2 := by
      have : b0 \ B5 = b0 \ (b0 ∩ B5) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_left, hb0_3, h1]
    have hsub_uv : ({u, v} : Block) ⊆ b0 \ B5 := insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hub0, huNB5⟩,
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvb0, hvNB5⟩)⟩
    have hEq_b0W : b0 \ B5 = {u, v} := (eq_of_subset_of_card_le hsub_uv (by rw [card_pair huv]; exact hb0_nb5_card.le)).symm
    set Cc := (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
    have hCc_disj : (Cc : Set Block).PairwiseDisjoint id := by
      intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
      rw [disjoint_iff_inter_eq_empty]; by_contra hni
      have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
      exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
        (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
    have hCc_W_ge2 : ∀ b ∈ Cc, 2 ≤ (b \ B5).card := by
      intro b hb
      have hbL3 := (mem_filter.mp hb).1
      have hbc : 3 ≤ b.card := (mem_filter.mp hbL3).2
      have hneB5 : b ≠ B5 := fun h => hc2 (by rw [← (mem_filter.mp hb).2.choose_spec]; congr 1; exact Subtype.ext h)
      have hbB5 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hbL3).1 B5 hB5L hneB5
      have : b \ B5 = b \ (b ∩ B5) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_left]; omega
    have hCc_sub_rem : Cc.biUnion (fun b => b \ B5) ⊆ (univ \ B5) \ {u, v} := by
      intro z hz
      obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp hz
      obtain ⟨hzb', hznB5⟩ := mem_sdiff.mp hzb
      have hzc : z ∈ supp L c3 c := (mem_supp_iff L c3 c z).mpr
        ⟨b, (mem_filter.mp hb).1, hzb', (mem_filter.mp hb).2.choose_spec⟩
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hznB5⟩, fun h => ?_⟩
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact huNotS hzc
      · exact hvNotS hzc
    have hrem_card : ((univ \ B5) \ {u, v}).card = 5 := by
      have hsub2 : ({u, v} : Block) ⊆ univ \ B5 := insert_subset_iff.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, huNB5⟩, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hvNB5⟩)⟩
      rw [card_sdiff_of_subset hsub2, card_sdiff_of_subset (subset_univ B5),
        card_univ, Fintype.card_fin, hB5c, card_pair huv]
    have hCc_bi_disj : (Cc : Set Block).PairwiseDisjoint (fun b => b \ B5) := by
      intro b1 hb1 b2 hb2 hne
      exact (hCc_disj hb1 hb2 hne).mono sdiff_subset sdiff_subset
    have h2Cc_le5 : 2 * Cc.card ≤ 5 := by
      have h1 : 2 * Cc.card ≤ (Cc.biUnion fun b => b \ B5).card := by
        rw [card_biUnion hCc_bi_disj]
        calc 2 * Cc.card = ∑ _b ∈ Cc, 2 := by simp [mul_comm]
          _ ≤ ∑ b ∈ Cc, (b \ B5).card := sum_le_sum hCc_W_ge2
      exact h1.trans ((card_le_card hCc_sub_rem).trans_eq hrem_card)
    have hCc_le2 : Cc.card ≤ 2 := by omega
    have hS_inter_le2 : (supp L c3 c ∩ (B5 \ b0)).card ≤ 2 := by
      have hsub : supp L c3 c ∩ (B5 \ b0) ⊆ Cc.biUnion (fun b => b ∩ B5) := by
        intro z hz
        obtain ⟨hzS, hzB⟩ := mem_inter.mp hz
        obtain ⟨b, hbL3, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp hzS
        exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbL3, hbL3, hcb⟩, mem_inter.mpr ⟨hzb, (mem_sdiff.mp hzB).1⟩⟩
      calc (supp L c3 c ∩ (B5 \ b0)).card
          ≤ (Cc.biUnion fun b => b ∩ B5).card := card_le_card hsub
        _ ≤ ∑ b ∈ Cc, (b ∩ B5).card := card_biUnion_le
        _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b hb => hlin b (mem_filter.mp (mem_filter.mp hb).1).1 B5 hB5L
            (fun h => hc2 (by rw [← (mem_filter.mp hb).2.choose_spec]; congr 1; exact Subtype.ext h))
        _ = Cc.card := by simp
        _ ≤ 2 := hCc_le2
    have heq_sd : (B5 \ b0) \ supp L c3 c = (B5 \ b0) \ (supp L c3 c ∩ (B5 \ b0)) := by
      ext z; simp only [mem_sdiff, mem_inter]; tauto
    rw [heq_sd, card_sdiff_of_subset inter_subset_right, hB5_nb0_card]
    omega

private lemma V7_B5_avail_of_V7p_ge_3 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h3 : 3 ≤ (V7p L).card)
    {v : Fin 12} (hv7 : v ∈ V7 L) (hvB5 : v ∈ B5) :
    ∃ c : Fin 5, ∃ w : Fin 12, EdgeAvail L c3 c v w := by
  by_cases hexW : (V7p L \ B5).Nonempty
  · obtain ⟨w, hw⟩ := hexW
    obtain ⟨hw7p, hwnB5⟩ := mem_sdiff.mp hw
    have hw_deg_le : (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card ≤ 2 := by
      have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov w
      have h7 := (mem_filter.mp hw7p).2
      have hsum : 2 * (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card ≤
          ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (b.card - 1) := by
        calc 2 * _ = ∑ _b ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), 2 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun b hb => by have := (mem_filter.mp hb).2.1; omega
      change deg2 L w + ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (b.card - 1) = 11 at hdeg
      omega
    have hcols_w : ((L.filter fun b => 3 ≤ b.card ∧ w ∈ b).attach.image fun b =>
        c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩).card ≤ 2 :=
      card_image_le.trans (by rw [card_attach]; exact hw_deg_le)
    let bad := insert (c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩)
      ((L.filter fun b => 3 ≤ b.card ∧ w ∈ b).attach.image fun b =>
        c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩)
    have hbad : bad.card ≤ 3 := (card_insert_le _ _).trans (by omega)
    have hlt5 : bad.card < (univ : Finset (Fin 5)).card := by
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hcnot⟩ := exists_mem_notMem_of_card_lt_card hlt5
    have hvw : v ≠ w := fun h => hwnB5 (h ▸ hvB5)
    have hv7' := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hvB5).2 (mem_filter.mp hv7).2
    have hL2 : ({v, w} : Block) ∈ L2 L :=
      pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => hwnB5 (hv7' b hb hvb ▸ hwb))
    have hvNotS : v ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
      have hbeq : b = B5 := hv7' b hb hvb; subst hbeq
      exact hcnot (mem_insert_self _ _ |> fun h => hcb ▸ h)
    have hwNotS : w ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3 c w).mp hm
      exact hcnot (mem_insert_of_mem (mem_image.mpr
        ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hwb⟩⟩, mem_attach _ _, hcb⟩))
    exact ⟨c, w, hvw, hL2, hvNotS, hwNotS⟩
  · rw [not_nonempty_iff_eq_empty] at hexW
    have hV7p_sub : V7p L ⊆ B5 := fun x hx => by
      by_contra hxn
      exact notMem_empty x (hexW ▸ mem_sdiff.mpr ⟨hx, hxn⟩)
    have hV7p_eq : V7p L = V7 L ∩ B5 := by
      ext x; simp only [V7p, V7, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · intro h7
        have hle7 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c (hV7p_sub (mem_filter.mpr ⟨mem_univ _, h7⟩))).1
        exact ⟨by omega, hV7p_sub (mem_filter.mpr ⟨mem_univ _, h7⟩)⟩
      · rintro ⟨h7, _⟩; omega
    have hA_ge3 : 3 ≤ (V7 L ∩ B5).card := hV7p_eq ▸ h3
    set R := B5 \ (V7 L ∩ B5)
    have hR_le2 : R.card ≤ 2 := by
      rw [card_sdiff_of_subset inter_subset_right, hB5c]; omega
    set W := univ \ B5
    have hW_card : W.card = 7 := by
      rw [card_sdiff_of_subset (subset_univ B5), card_univ, Fintype.card_fin, hB5c]
    have hW_pairs := sum_choose_two_inter_le_subset L hlin hcov hB5L W
    have hBW_0 : (B5 ∩ W).card.choose 2 = 0 := by
      have : B5 ∩ W = ∅ := by ext x; simp [W]
      rw [this, card_empty]; decide
    rw [hBW_0, add_zero, hW_card] at hW_pairs
    have h21 : (7 : ℕ).choose 2 = 21 := rfl
    rw [h21] at hW_pairs
    by_contra hno
    push Not at hno
    set cB5 := c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩
    have hW_cov : ∀ c : Fin 5, c ≠ cB5 → W ⊆ supp L c3 c := by
      intro c hc w hwW
      have hwnB5 : w ∉ B5 := (mem_sdiff.mp hwW).2
      have hvw : v ≠ w := fun h => hwnB5 (h ▸ hvB5)
      have hv7' := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hvB5).2 (mem_filter.mp hv7).2
      have hL2 : ({v, w} : Block) ∈ L2 L :=
        pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => hwnB5 (hv7' b hb hvb ▸ hwb))
      have hvNotS : v ∉ supp L c3 c := by
        intro hm; obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
        exact hc (hcb.symm.trans (congrArg c3 (Subtype.ext (hv7' b hb hvb))))
      by_contra hwnS
      exact hno c w ⟨hvw, hL2, hvNotS, hwnS⟩
    -- For each color c != cB5, Cc = (L3 L).filter (c3 = c) has sum(choose 2) + 2*kc >= 9
    let Cset : Fin 5 → Space := fun c => (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
    have hper_c : ∀ c : Fin 5, c ≠ cB5 →
        9 ≤ ∑ b ∈ Cset c, (b ∩ W).card.choose 2 + 2 * (Cset c |>.filter fun b => (b ∩ R).Nonempty).card := by
      intro c hc
      have hWsub : W ⊆ (Cset c).biUnion (fun b => b ∩ W) := fun w hw => by
        obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp (hW_cov c hc hw)
        exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hwb, hw⟩⟩
      have hsum_ge7 : 7 ≤ ∑ b ∈ Cset c, (b ∩ W).card :=
        hW_card ▸ (card_le_card hWsub).trans card_biUnion_le
      have hb_prop : ∀ b ∈ Cset c, b ∈ (L3 L).erase B5 ∧
          (b ∩ W).card ∈ ({2, 3, 4} : Finset ℕ) ∧
          ((b ∩ W).card = 2 → (b ∩ R).Nonempty) := by
        intro b hb
        obtain ⟨hbL3, hb', hcb⟩ := mem_filter.mp hb
        have hbne : b ≠ B5 := fun h => hc (by subst h; exact hcb.symm)
        have hb_disj : Disjoint b (V7 L ∩ B5) := by
          rw [disjoint_left]; intro z hzb hzA
          exact hbne ((deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c (mem_inter.mp hzA).2).2
            (mem_filter.mp (mem_inter.mp hzA).1).2 b hbL3 hzb)
        have hpart : (b ∩ W).card + (b ∩ R).card = b.card := by
          have hd : Disjoint (b ∩ W) (b ∩ R) := by
            rw [disjoint_left]; intro z h1 h2
            exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_sdiff.mp (mem_inter.mp h2).2).1
          have heq : b ∩ W ∪ b ∩ R = b := by
            refine eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
              (card_le_card fun z hz => ?_)
            by_cases hzB : z ∈ B5
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzB, fun hzA => disjoint_left.mp hb_disj hz hzA⟩⟩)
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨mem_univ _, hzB⟩⟩)
          rw [← card_union_of_disjoint hd, heq]
        have hRle1 : (b ∩ R).card ≤ 1 := (card_le_card (inter_subset_inter_left (s := b) sdiff_subset)).trans
          (hlin b (mem_filter.mp hbL3).1 B5 hB5L hbne)
        rcases card_three_or_four_of_ne_B5 L hle5 hB5u hbL3 hbne with h3 | h4
        · refine ⟨mem_erase.mpr ⟨hbne, hbL3⟩, ?_, ?_⟩
          · have : (b ∩ W).card = 2 ∨ (b ∩ W).card = 3 := by omega
            rcases this with h | h <;> simp [h]
          · intro h2; exact card_pos.mp (by omega)
        · refine ⟨mem_erase.mpr ⟨hbne, hbL3⟩, ?_, ?_⟩
          · have : (b ∩ W).card = 3 ∨ (b ∩ W).card = 4 := by omega
            rcases this with h | h <;> simp [h]
          · intro h2; omega
      let m2 := (Cset c |>.filter fun b => (b ∩ W).card = 2).card
      let m3 := (Cset c |>.filter fun b => (b ∩ W).card = 3).card
      let m4 := (Cset c |>.filter fun b => (b ∩ W).card = 4).card
      have hm2_le : m2 ≤ (Cset c |>.filter fun b => (b ∩ R).Nonempty).card :=
        card_le_card fun b hb => mem_filter.mpr
          ⟨(mem_filter.mp hb).1, (hb_prop b (mem_filter.mp hb).1).2.2 (mem_filter.mp hb).2⟩
      have hsplit_W : ∑ b ∈ Cset c, (b ∩ W).card = 2 * m2 + 3 * m3 + 4 * m4 := by
        have hpt : ∀ b ∈ Cset c, (b ∩ W).card =
            2 * (if (b ∩ W).card = 2 then 1 else 0) +
            3 * (if (b ∩ W).card = 3 then 1 else 0) +
            4 * (if (b ∩ W).card = 4 then 1 else 0) := by
          intro b hb; have hmem := (hb_prop b hb).2.1
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h <;> simp [h] <;> decide
        rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
        simp [sum_boole, m2, m3, m4]
      have hsplit_c2 : ∑ b ∈ Cset c, (b ∩ W).card.choose 2 = m2 + 3 * m3 + 6 * m4 := by
        have hpt : ∀ b ∈ Cset c, (b ∩ W).card.choose 2 =
            (if (b ∩ W).card = 2 then 1 else 0) +
            3 * (if (b ∩ W).card = 3 then 1 else 0) +
            6 * (if (b ∩ W).card = 4 then 1 else 0) := by
          intro b hb; have hmem := (hb_prop b hb).2.1
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h <;> simp [h] <;> decide
        rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        simp [sum_boole, m2, m3, m4]
      omega
    have hc_disj : (univ.erase cB5 : Set (Fin 5)).PairwiseDisjoint Cset := by
      intro c1 _ c2 _ hne
      change Disjoint (Cset c1) (Cset c2)
      rw [disjoint_left]; intro b hb1 hb2
      exact hne ((mem_filter.mp hb1).2.choose_spec.symm.trans (mem_filter.mp hb2).2.choose_spec)
    have hc_sub : (univ.erase cB5).biUnion Cset ⊆ (L3 L).erase B5 := by
      intro b hb; obtain ⟨c, hc, hbc⟩ := mem_biUnion.mp hb
      have hneB5 : b ≠ B5 := fun h => (mem_erase.mp hc).1 (by subst h; exact (mem_filter.mp hbc).2.choose_spec.symm)
      exact mem_erase.mpr ⟨hneB5, (mem_filter.mp hbc).1⟩
    have hsum_all : 36 ≤ (∑ c ∈ univ.erase cB5, ∑ b ∈ Cset c, (b ∩ W).card.choose 2) +
        2 * ∑ c ∈ univ.erase cB5, (Cset c |>.filter fun b => (b ∩ R).Nonempty).card := by
      have h1 := sum_le_sum (s := univ.erase cB5) fun c hc => hper_c c (mem_erase.mp hc).1
      rw [sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin] at h1
      omega
    have hpair_le : ∑ c ∈ univ.erase cB5, ∑ b ∈ Cset c, (b ∩ W).card.choose 2 ≤ 21 := by
      rw [← sum_biUnion hc_disj]
      exact (sum_le_sum_of_subset_of_nonneg hc_sub (fun _ _ _ => Nat.zero_le _)).trans hW_pairs
    have hR_sum_le : ∑ c ∈ univ.erase cB5, (Cset c |>.filter fun b => (b ∩ R).Nonempty).card ≤ 6 := by
      have hpw' : (univ.erase cB5 : Set (Fin 5)).PairwiseDisjoint
          (fun c => (Cset c).filter fun b => (b ∩ R).Nonempty) :=
        fun c1 hc1 c2 hc2 hne => (hc_disj hc1 hc2 hne).mono (filter_subset _ _) (filter_subset _ _)
      have hsub' : (univ.erase cB5).biUnion (fun c => (Cset c).filter fun b => (b ∩ R).Nonempty) ⊆
          ((L3 L).erase B5).filter (fun b => (b ∩ R).Nonempty) := by
        intro b hb; obtain ⟨c, hc, hbc⟩ := mem_biUnion.mp hb
        exact mem_filter.mpr ⟨hc_sub (mem_biUnion.mpr ⟨c, hc, (mem_filter.mp hbc).1⟩), (mem_filter.mp hbc).2⟩
      rw [← card_biUnion hpw']
      calc _ ≤ (((L3 L).erase B5).filter (fun b => (b ∩ R).Nonempty)).card := card_le_card hsub'
        _ ≤ ∑ b ∈ (L3 L).erase B5, (b ∩ R).card := by
            rw [card_filter]
            exact sum_le_sum fun b _ => by
              split_ifs with h
              · exact card_pos.mpr h
              · exact Nat.zero_le _
        _ = ∑ x ∈ R, ((L3 L).erase B5 |>.filter fun b => x ∈ b).card := by
            calc ∑ b ∈ (L3 L).erase B5, (b ∩ R).card
                = ∑ b ∈ (L3 L).erase B5, ∑ x ∈ R, (if x ∈ b then 1 else 0) := by
                  refine sum_congr rfl fun b _ => ?_; rw [← card_filter]; congr 1; ext z; simp [and_comm]
              _ = ∑ x ∈ R, ∑ b ∈ (L3 L).erase B5, (if x ∈ b then 1 else 0) := sum_comm
              _ = _ := by refine sum_congr rfl fun x _ => ?_; rw [card_filter]
        _ ≤ ∑ _x ∈ R, 3 := sum_le_sum fun x hx => by
            have hxB5 : x ∈ B5 := (mem_sdiff.mp hx).1
            have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov x
            set Sx := L.filter (fun b => 3 ≤ b.card ∧ x ∈ b)
            have hB5S : B5 ∈ Sx := mem_filter.mpr ⟨hB5L, by omega, hxB5⟩
            have hsp := Finset.add_sum_erase Sx (fun a : Block => a.card - 1) hB5S
            rw [hB5c] at hsp
            have hrem : 2 * (Sx.erase B5).card ≤ ∑ a ∈ Sx.erase B5, (a.card - 1) := by
              calc 2 * _ = ∑ _a ∈ Sx.erase B5, 2 := by simp [mul_comm]
                _ ≤ _ := sum_le_sum fun a ha => by have := (mem_filter.mp (mem_erase.mp ha).2).2.1; omega
            have hsub_eq : ((L3 L).erase B5).filter (fun b => x ∈ b) = Sx.erase B5 := by
              ext b; simp only [L3, Sx, mem_filter, mem_erase]; tauto
            change deg2 L x + ∑ a ∈ Sx, (a.card - 1) = 11 at hdeg
            rw [hsub_eq]; omega
        _ = 3 * R.card := by simp [mul_comm]
        _ ≤ 6 := by omega
    omega

private lemma V7_W_avail_of_V7p_ge_2 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (h2 : 2 ≤ (V7p L).card)
    {v : Fin 12} (hv7 : v ∈ V7 L) (hvnB5 : v ∉ B5) :
    ∃ c : Fin 5, ∃ w : Fin 12, EdgeAvail L c3 c v w := by
  obtain ⟨b1, b2, hb1, hb2, hb12, hb1c, hb2c, hvb1, hvb2, hun⟩ :=
    V7_not_B5_props L hsize hlin hcov hle5 hB5u hv7 hvnB5
  set cB5 := c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩
  set C3 := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨b1, hb1⟩ ∧ c ≠ c3 ⟨b2, hb2⟩)
  have hC3_ge3 : 3 ≤ C3.card := by
    have hsub : univ \ {c3 ⟨b1, hb1⟩, c3 ⟨b2, hb2⟩} ⊆ C3 := by
      intro c hc; simp only [C3, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, mem_filter] at hc ⊢
      exact hc
    have hle2 : ({c3 ⟨b1, hb1⟩, c3 ⟨b2, hb2⟩} : Finset (Fin 5)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨b1, hb1⟩, c3 ⟨b2, hb2⟩} : Finset (Fin 5)))
    rw [card_univ, Fintype.card_fin] at h1
    exact (by omega : 3 ≤ (univ \ {c3 ⟨b1, hb1⟩, c3 ⟨b2, hb2⟩}).card).trans (card_le_card hsub)
  by_contra hno
  push Not at hno
  set Nv := univ \ (b1 ∪ b2)
  have hb12_int : (b1 ∩ b2).card = 1 := by
    have hle := hlin b1 (mem_filter.mp hb1).1 b2 (mem_filter.mp hb2).1 hb12
    have hge : 1 ≤ (b1 ∩ b2).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvb1, hvb2⟩⟩
    omega
  have hb12_un : (b1 ∪ b2).card = 5 := by
    have := card_union_add_card_inter b1 b2; omega
  have hNv_card : Nv.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hb12_un]
  have hNv_cov : ∀ c ∈ C3, Nv ⊆ supp L c3 c := by
    intro c hc w hw
    have hw_not : w ∉ b1 ∪ b2 := (mem_sdiff.mp hw).2
    have hvw : v ≠ w := fun h => hw_not (mem_union_left _ (h ▸ hvb1))
    have hL2 : ({v, w} : Block) ∈ L2 L :=
      pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => by
        rcases hun b hb hvb with rfl | rfl
        · exact hw_not (mem_union_left _ hwb)
        · exact hw_not (mem_union_right _ hwb))
    have hvNotS : v ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
      have hC := (mem_filter.mp hc).2
      rcases hun b hb hvb with rfl | rfl
      · exact hC.1 hcb.symm
      · exact hC.2 hcb.symm
    by_contra hwnS
    exact hno c w ⟨hvw, hL2, hvNotS, hwnS⟩
  have hNv_not_V7p : ∀ w ∈ Nv, w ∉ V7p L := by
    intro w hw hw7p
    have hsum : 2 * C3.card ≤ ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (b.card - 1) := by
      let S_w := L.filter (fun b => 3 ≤ b.card ∧ w ∈ b)
      have hsub : C3 ⊆ S_w.attach.image (fun b =>
          c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩) := by
        intro c hc
        obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3 c w).mp (hNv_cov c hc hw)
        exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hwb⟩⟩,
          mem_attach _ _, hcb⟩
      have hle_Sw : C3.card ≤ S_w.card :=
        (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
      calc 2 * C3.card ≤ 2 * S_w.card := Nat.mul_le_mul_left 2 hle_Sw
        _ = ∑ _b ∈ S_w, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ S_w, (b.card - 1) := sum_le_sum fun b hb => by have := (mem_filter.mp hb).2.1; omega
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov w
    have h7 := (mem_filter.mp hw7p).2
    change deg2 L w + ∑ b ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (b.card - 1) = 11 at hdeg
    omega
  have hB5_not_V7p : ∀ x ∈ (b1 ∪ b2) ∩ B5, x ∉ V7p L := by
    intro x hx hx7p
    obtain ⟨hxb12, hxB5⟩ := mem_inter.mp hx
    have hx_deg7 := (mem_filter.mp hx7p).2
    have hx_le7 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hxB5).1
    have hx_eq7 : deg2 L x = 7 := by omega
    have huniq := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hxB5).2 hx_eq7
    rcases mem_union.mp hxb12 with hxb1 | hxb2
    · exact hvnB5 ((huniq b1 hb1 hxb1) ▸ hvb1)
    · exact hvnB5 ((huniq b2 hb2 hxb2) ▸ hvb2)
  have hC3_ne_B5 : 2 ≤ (C3.erase cB5).card := by
    by_cases hmem : cB5 ∈ C3
    · rw [card_erase_of_mem hmem]; omega
    · rw [erase_eq_of_notMem hmem]; omega
  -- Take c in C3 \ {cB5}: (supp c ∩ B5).card ≤ 3, while |Nv ∩ B5| ≥ 3
  have hB5_b12 : ((b1 ∪ b2) ∩ B5).card ≤ 2 := by
    have hb1B5 : (b1 ∩ B5).card ≤ 1 := hlin b1 (mem_filter.mp hb1).1 B5 hB5L (fun h => hvnB5 (h ▸ hvb1))
    have hb2B5 : (b2 ∩ B5).card ≤ 1 := hlin b2 (mem_filter.mp hb2).1 B5 hB5L (fun h => hvnB5 (h ▸ hvb2))
    rw [Finset.union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  have hNv_B5_ge3 : 3 ≤ (Nv ∩ B5).card := by
    have heq : Nv ∩ B5 = B5 \ ((b1 ∪ b2) ∩ B5) := by
      ext x; simp only [Nv, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [heq, card_sdiff_of_subset inter_subset_right, hB5c]; omega
  -- So for any c in C3.erase cB5, |(supp c ∩ B5)| = 3 and |(Nv ∩ B5)| = 3,
  -- hence |(b1 ∩ B5)| = 1, |(b2 ∩ B5)| = 1, and there are only 2 elements y1, y2 in (b1 ∪ b2) \ ({v} ∪ B5),
  -- and both y1, y2 lie in supp c!
  obtain ⟨ca, hca, cb, hcb, hcab⟩ := one_lt_card.mp (by omega : 1 < (C3.erase cB5).card)
  have hy_in_c : ∀ c ∈ C3.erase cB5, ((b1 ∪ b2) ∩ B5).card = 2 ∧
      ∀ y ∈ (b1 ∪ b2) \ (insert v B5), y ∈ supp L c3 c := by
    intro c hc
    have hcC3 := (mem_erase.mp hc).2
    have hcnB5 := (mem_erase.mp hc).1
    have hvNotS : v ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hvb, hcb'⟩ := (mem_supp_iff L c3 c v).mp hm
      have hC := (mem_filter.mp hcC3).2
      rcases hun b hb hvb with rfl | rfl
      · exact hC.1 hcb'.symm
      · exact hC.2 hcb'.symm
    have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hcnB5 hvNotS
    have hNv_sub : Nv ∩ B5 ⊆ supp L c3 c ∩ B5 := fun z hz =>
      mem_inter.mpr ⟨hNv_cov c hcC3 (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have h3_eq : (Nv ∩ B5).card = 3 := by
      have := card_le_card hNv_sub; omega
    have hb12_B5_2 : ((b1 ∪ b2) ∩ B5).card = 2 := by
      have heq : Nv ∩ B5 = B5 \ ((b1 ∪ b2) ∩ B5) := by
        ext x; simp only [Nv, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [heq, card_sdiff_of_subset inter_subset_right, hB5c] at h3_eq; omega
    refine ⟨hb12_B5_2, fun y hy => ?_⟩
    -- Cc has 3 blocks, all disjoint from v and (b1 ∪ b2) ∩ B5 (since those 3 blocks already hit all 3 of Nv ∩ B5!)
    set Cc := (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
    have hdisj_Cc : (Cc : Set Block).PairwiseDisjoint id := by
      intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
      rw [disjoint_iff_inter_eq_empty]; by_contra hni
      have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
      exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
        (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
    have hSc_eq : supp L c3 c = Cc.biUnion id := rfl
    have hCc_ge3 : 3 ≤ Cc.card := by
      have hsub : Nv ∩ B5 ⊆ Cc.biUnion (fun b => b ∩ B5) := fun z hz => by
        obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp (hNv_cov c hcC3 (mem_inter.mp hz).1)
        exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hzb, (mem_inter.mp hz).2⟩⟩
      calc 3 = (Nv ∩ B5).card := h3_eq.symm
        _ ≤ (Cc.biUnion fun b => b ∩ B5).card := card_le_card hsub
        _ ≤ ∑ b ∈ Cc, (b ∩ B5).card := card_biUnion_le
        _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b hb => hlin b (mem_filter.mp (mem_filter.mp hb).1).1 B5 hB5L
            (fun h => hcnB5 (by subst h; exact (mem_filter.mp hb).2.choose_spec.symm))
        _ = Cc.card := by simp
    have hSc_le11 : (supp L c3 c).card ≤ 11 := by
      have hsub : supp L c3 c ⊆ univ.erase v := fun z hz =>
        mem_erase.mpr ⟨fun h => hvNotS (h ▸ hz), mem_univ _⟩
      calc (supp L c3 c).card ≤ (univ.erase v).card := card_le_card hsub
        _ = 11 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    have hCc_3 : Cc.card = 3 := by
      have : 3 * Cc.card ≤ (supp L c3 c).card := by
        rw [hSc_eq, card_biUnion hdisj_Cc]
        calc 3 * Cc.card = ∑ _b ∈ Cc, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ Cc, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
      omega
    -- Every block in Cc meets Nv ∩ B5, so it cannot contain any x in (b1 ∪ b2) ∩ B5!
    have hdisj_b12B5 : Disjoint (supp L c3 c) ((b1 ∪ b2) ∩ B5) := by
      rw [disjoint_left]; intro z hzS hzB
      have hsub_union : Nv ∩ B5 ∪ {z} ⊆ supp L c3 c ∩ B5 := by
        intro q hq
        rcases mem_union.mp hq with hqN | hqz
        · exact mem_inter.mpr ⟨hNv_cov c hcC3 (mem_inter.mp hqN).1, (mem_inter.mp hqN).2⟩
        · rw [mem_singleton.mp hqz]; exact mem_inter.mpr ⟨hzS, (mem_inter.mp hzB).2⟩
      have hz_not_Nv : z ∉ Nv ∩ B5 := fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp hzB).1
      have h4 : 4 ≤ (supp L c3 c ∩ B5).card := by
        have := card_le_card hsub_union
        rw [union_comm, ← insert_eq, card_insert_of_notMem hz_not_Nv] at this
        omega
      omega
    -- Now supp L c3 c ⊆ univ \ (insert v ((b1 ∪ b2) ∩ B5)) which has card 12 - 3 = 9!
    have hV_sub : insert v ((b1 ∪ b2) ∩ B5) ⊆ univ := subset_univ _
    have hv_not_int : v ∉ (b1 ∪ b2) ∩ B5 := fun h => hvnB5 (mem_inter.mp h).2
    have hV_card : (insert v ((b1 ∪ b2) ∩ B5)).card = 3 := by
      rw [card_insert_of_notMem hv_not_int, hb12_B5_2]
    have hSc_sub : supp L c3 c ⊆ univ \ insert v ((b1 ∪ b2) ∩ B5) := by
      intro z hzS
      refine mem_sdiff.mpr ⟨mem_univ _, fun hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hzB
      · exact hvNotS hzS
      · exact disjoint_left.mp hdisj_b12B5 hzS hzB
    have hSc_le9 : (supp L c3 c).card ≤ 9 := by
      calc (supp L c3 c).card ≤ (univ \ insert v ((b1 ∪ b2) ∩ B5)).card := card_le_card hSc_sub
        _ = 9 := by rw [card_sdiff_of_subset hV_sub, card_univ, Fintype.card_fin, hV_card]
    have hSc_ge9 : 9 ≤ (supp L c3 c).card := by
      rw [hSc_eq, card_biUnion hdisj_Cc]
      calc 9 = 3 * Cc.card := by rw [hCc_3]
        _ = ∑ _b ∈ Cc, 3 := by simp [mul_comm]
        _ ≤ ∑ b ∈ Cc, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
    have hSc_eq_univ : supp L c3 c = univ \ insert v ((b1 ∪ b2) ∩ B5) :=
      eq_of_subset_of_card_le hSc_sub (by rw [card_sdiff_of_subset hV_sub, card_univ, Fintype.card_fin, hV_card]; omega)
    rw [hSc_eq_univ, mem_sdiff]
    refine ⟨mem_univ _, fun hmem => ?_⟩
    rcases mem_insert.mp hmem with rfl | hmemB
    · exact (mem_sdiff.mp hy).2 (mem_insert_self _ _)
    · exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_inter.mp hmemB).2)
  -- Therefore EVERY y in (b1 ∪ b2) \ (insert v B5) lies in supp ca, supp cb, AND b1 or b2, so deg2(y) <= 5 (not in V7p)!
  have hy_not_V7p : ∀ y ∈ (b1 ∪ b2) \ (insert v B5), y ∉ V7p L := by
    intro y hy hy7p
    have hy_ca := (hy_in_c ca hca).2 y hy
    have hy_cb := (hy_in_c cb hcb).2 y hy
    obtain ⟨ba, hba, hyba, hba_c⟩ := (mem_supp_iff L c3 ca y).mp hy_ca
    obtain ⟨bb, hbb, hybb, hbb_c⟩ := (mem_supp_iff L c3 cb y).mp hy_cb
    have hba_ne : ba ≠ bb := fun h => hcab (hba_c.symm.trans (by subst h; exact hbb_c))
    have hba_ne1 : ba ≠ b1 := fun h => (mem_filter.mp (mem_erase.mp hca).2).2.1 (hba_c.symm.trans (by subst h; rfl))
    have hba_ne2 : ba ≠ b2 := fun h => (mem_filter.mp (mem_erase.mp hca).2).2.2 (hba_c.symm.trans (by subst h; rfl))
    have hbb_ne1 : bb ≠ b1 := fun h => (mem_filter.mp (mem_erase.mp hcb).2).2.1 (hbb_c.symm.trans (by subst h; rfl))
    have hbb_ne2 : bb ≠ b2 := fun h => (mem_filter.mp (mem_erase.mp hcb).2).2.2 (hbb_c.symm.trans (by subst h; rfl))
    have hsub3 : 3 ≤ (L.filter fun b => 3 ≤ b.card ∧ y ∈ b).card := by
      rcases mem_union.mp (mem_sdiff.mp hy).1 with hy1 | hy2
      · have hsub : ({ba, bb, b1} : Space) ⊆ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b) := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp hba).1, (mem_filter.mp hba).2, hyba⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hbb).1, (mem_filter.mp hbb).2, hybb⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hb1).1, (mem_filter.mp hb1).2, hy1⟩
        have hc3' : ({ba, bb, b1} : Space).card = 3 := by
          rw [card_insert_of_notMem (by simp [hba_ne, hba_ne1]), card_pair hbb_ne1]
        calc 3 = ({ba, bb, b1} : Space).card := hc3'.symm
          _ ≤ _ := card_le_card hsub
      · have hsub : ({ba, bb, b2} : Space) ⊆ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b) := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp hba).1, (mem_filter.mp hba).2, hyba⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hbb).1, (mem_filter.mp hbb).2, hybb⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp hb2).1, (mem_filter.mp hb2).2, hy2⟩
        have hc3' : ({ba, bb, b2} : Space).card = 3 := by
          rw [card_insert_of_notMem (by simp [hba_ne, hba_ne2]), card_pair hbb_ne2]
        calc 3 = ({ba, bb, b2} : Space).card := hc3'.symm
          _ ≤ _ := card_le_card hsub
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov y
    have hsum : 2 * (L.filter fun b => 3 ≤ b.card ∧ y ∈ b).card ≤
        ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b), (a.card - 1) := by
      calc 2 * _ = ∑ _a ∈ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b), 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun a ha => by have := (mem_filter.mp ha).2.1; omega
    have h7 := (mem_filter.mp hy7p).2
    change deg2 L y + ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ y ∈ b), (a.card - 1) = 11 at hdeg
    omega
  -- So V7p L ⊆ {v}, contradicting 2 ≤ (V7p L).card!
  have hV7p_sub : V7p L ⊆ {v} := fun x hx => by
    rw [mem_singleton]; by_contra hxv
    by_cases hxN : x ∈ Nv
    · exact hNv_not_V7p x hxN hx
    · have hxb12 : x ∈ b1 ∪ b2 := by
        by_contra hn; exact hxN (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
      by_cases hxB5 : x ∈ B5
      · exact hB5_not_V7p x (mem_inter.mpr ⟨hxb12, hxB5⟩) hx
      · exact hy_not_V7p x (mem_sdiff.mpr ⟨hxb12, by simp [hxv, hxB5]⟩) hx
  have hle1 : (V7p L).card ≤ 1 := (card_le_card hV7p_sub).trans (by simp)
  omega

set_option maxHeartbeats 2000000 in
private lemma V7_W_pair_avail (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {u v : Fin 12} (huv : u ≠ v) (hu7 : u ∈ V7 L) (hunB5 : u ∉ B5) (hv7 : v ∈ V7 L) (hvnB5 : v ∉ B5) :
    (∃ c : Fin 5, EdgeAvail L c3 c u v) ∨
    (∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      EdgeAvail L c3 c1 u w1 ∧ EdgeAvail L c3 c2 v w2) := by
  obtain ⟨bu1, bu2, hbu1, hbu2, hbu12, hbu1c, hbu2c, hubu1, hubu2, hunu⟩ :=
    V7_not_B5_props L hsize hlin hcov hle5 hB5u hu7 hunB5
  obtain ⟨bv1, bv2, hbv1, hbv2, hbv12, hbv1c, hbv2c, hvbv1, hvbv2, hunv⟩ :=
    V7_not_B5_props L hsize hlin hcov hle5 hB5u hv7 hvnB5
  by_cases hno_sh : ∀ b ∈ L3 L, ¬ (u ∈ b ∧ v ∈ b)
  · left
    let bad : Finset (Fin 5) :=
      {c3 ⟨bu1, hbu1⟩, c3 ⟨bu2, hbu2⟩, c3 ⟨bv1, hbv1⟩, c3 ⟨bv2, hbv2⟩}
    have hbad : bad.card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)) _)
    have hlt : bad.card < (univ : Finset (Fin 5)).card := by
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hcnot⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [bad, mem_insert, mem_singleton, not_or] at hcnot
    have hL2 := pair_mem_L2_of_not_shared L hsize hcov huv hno_sh
    have huNotS : u ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c u).mp hm
      rcases hunu b hb hub with rfl | rfl
      · exact hcnot.1 hcb.symm
      · exact hcnot.2.1 hcb.symm
    have hvNotS : v ∉ supp L c3 c := by
      intro hm; obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
      rcases hunv b hb hvb with rfl | rfl
      · exact hcnot.2.2.1 hcb.symm
      · exact hcnot.2.2.2 hcb.symm
    exact ⟨c, huv, hL2, huNotS, hvNotS⟩
  · right
    push Not at hno_sh
    obtain ⟨b, hb, hub, hvb⟩ := hno_sh
    -- WLOG b = bu1 and b = bv1
    have hu_b : ∃ bu, bu ∈ L3 L ∧ bu ≠ b ∧ bu.card = 3 ∧ u ∈ bu ∧ ∀ b' ∈ L3 L, u ∈ b' → b' = b ∨ b' = bu := by
      rcases hunu b hb hub with rfl | rfl
      · exact ⟨bu2, hbu2, hbu12.symm, hbu2c, hubu2, hunu⟩
      · exact ⟨bu1, hbu1, hbu12, hbu1c, hubu1, fun b' hb' h' => (hunu b' hb' h').symm⟩
    have hv_b : ∃ bv, bv ∈ L3 L ∧ bv ≠ b ∧ bv.card = 3 ∧ v ∈ bv ∧ ∀ b' ∈ L3 L, v ∈ b' → b' = b ∨ b' = bv := by
      rcases hunv b hb hvb with rfl | rfl
      · exact ⟨bv2, hbv2, hbv12.symm, hbv2c, hvbv2, hunv⟩
      · exact ⟨bv1, hbv1, hbv12, hbv1c, hvbv1, fun b' hb' h' => (hunv b' hb' h').symm⟩
    obtain ⟨bu, hbu, hbub, hbuc, hubu, hunu'⟩ := hu_b
    obtain ⟨bv, hbv, hbvb, hbvc, hvbv, hunv'⟩ := hv_b
    have hbc : b.card = 3 := by
      rcases hunu b hb hub with rfl | rfl <;> assumption
    set cB5 := c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩
    set Nu := univ \ (b ∪ bu)
    set Nv := univ \ (b ∪ bv)
    have hNu_card : Nu.card = 7 := by
      have hint : (b ∩ bu).card = 1 := by
        have := hlin b (mem_filter.mp hb).1 bu (mem_filter.mp hbu).1 hbub.symm
        have := card_pos.mpr ⟨u, mem_inter.mpr ⟨hub, hubu⟩⟩; omega
      have hun_c : (b ∪ bu).card = 5 := by have := card_union_add_card_inter b bu; omega
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hun_c]
    have hNv_card : Nv.card = 7 := by
      have hint : (b ∩ bv).card = 1 := by
        have := hlin b (mem_filter.mp hb).1 bv (mem_filter.mp hbv).1 hbvb.symm
        have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvb, hvbv⟩⟩; omega
      have hun_c : (b ∪ bv).card = 5 := by have := card_union_add_card_inter b bv; omega
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hun_c]
    have hbu_ne_bv : bu ≠ bv := fun h => by
      subst h
      have h2 : 2 ≤ (b ∩ bu).card := (card_pair huv).symm ▸ card_le_card (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
      have := hlin b (mem_filter.mp hb).1 bu (mem_filter.mp hbu).1 hbub.symm
      omega
    have hNu_avail : ∀ c : Fin 5, c ≠ c3 ⟨b, hb⟩ → c ≠ c3 ⟨bu, hbu⟩ →
        (∃ w, EdgeAvail L c3 c u w) ∨ Nu ⊆ supp L c3 c := by
      intro c hcb hcbu
      by_cases hex : ∃ w ∈ Nu, w ∉ supp L c3 c
      · obtain ⟨w, hw, hwnS⟩ := hex
        have hw_not : w ∉ b ∪ bu := (mem_sdiff.mp hw).2
        have huw : u ≠ w := fun h => hw_not (mem_union_left _ (h ▸ hub))
        have hL2 := pair_mem_L2_of_not_shared L hsize hcov huw (fun b' hb' ⟨hub', hwb'⟩ => by
          rcases hunu' b' hb' hub' with rfl | rfl
          · exact hw_not (mem_union_left _ hwb')
          · exact hw_not (mem_union_right _ hwb'))
        have huNotS : u ∉ supp L c3 c := fun hm => by
          obtain ⟨b', hb', hub', hcb'⟩ := (mem_supp_iff L c3 c u).mp hm
          rcases hunu' b' hb' hub' with rfl | rfl
          · exact hcb hcb'.symm
          · exact hcbu hcb'.symm
        exact Or.inl ⟨w, huw, hL2, huNotS, hwnS⟩
      · push Not at hex; exact Or.inr hex
    have hNv_avail : ∀ c : Fin 5, c ≠ c3 ⟨b, hb⟩ → c ≠ c3 ⟨bv, hbv⟩ →
        (∃ w, EdgeAvail L c3 c v w) ∨ Nv ⊆ supp L c3 c := by
      intro c hcb hcbv
      by_cases hex : ∃ w ∈ Nv, w ∉ supp L c3 c
      · obtain ⟨w, hw, hwnS⟩ := hex
        have hw_not : w ∉ b ∪ bv := (mem_sdiff.mp hw).2
        have hvw : v ≠ w := fun h => hw_not (mem_union_left _ (h ▸ hvb))
        have hL2 := pair_mem_L2_of_not_shared L hsize hcov hvw (fun b' hb' ⟨hvb', hwb'⟩ => by
          rcases hunv' b' hb' hvb' with rfl | rfl
          · exact hw_not (mem_union_left _ hwb')
          · exact hw_not (mem_union_right _ hwb'))
        have hvNotS : v ∉ supp L c3 c := fun hm => by
          obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 c v).mp hm
          rcases hunv' b' hb' hvb' with rfl | rfl
          · exact hcb hcb'.symm
          · exact hcbv hcb'.symm
        exact Or.inl ⟨w, hvw, hL2, hvNotS, hwnS⟩
      · push Not at hex; exact Or.inr hex
    -- Helper: if Nu ⊆ supp c and Nv ⊆ supp c for c ∉ {c3 b, c3 bu, c3 bv}, then c ≠ cB5 is impossible!
    have hno_both_ne_B5 : ∀ c : Fin 5, c ≠ c3 ⟨b, hb⟩ → c ≠ c3 ⟨bu, hbu⟩ → c ≠ c3 ⟨bv, hbv⟩ → c ≠ cB5 →
        ¬ (Nu ⊆ supp L c3 c ∧ Nv ⊆ supp L c3 c) := by
      intro c hcb hcbu hcbv hcB5 ⟨hNuS, hNvS⟩
      have huNotS : u ∉ supp L c3 c := fun hm => by
        obtain ⟨b', hb', hub', hcb'⟩ := (mem_supp_iff L c3 c u).mp hm
        rcases hunu' b' hb' hub' with rfl | rfl
        · exact hcb hcb'.symm
        · exact hcbu hcb'.symm
      have hvNotS : v ∉ supp L c3 c := fun hm => by
        obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 c v).mp hm
        rcases hunv' b' hb' hvb' with rfl | rfl
        · exact hcb hcb'.symm
        · exact hcbv hcb'.symm
      have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hcB5 huNotS
      have hsub_int : (Nu ∪ Nv) ∩ B5 ⊆ supp L c3 c ∩ B5 := fun z hz => by
        obtain ⟨hz1, hzB⟩ := mem_inter.mp hz
        rcases mem_union.mp hz1 with h1 | h2
        · exact mem_inter.mpr ⟨hNuS h1, hzB⟩
        · exact mem_inter.mpr ⟨hNvS h2, hzB⟩
      have hle3_int : ((Nu ∪ Nv) ∩ B5).card ≤ 3 := (card_le_card hsub_int).trans hle3
      -- Look at (b ∪ bu) ∩ (b ∪ bv) ∩ B5:
      have hint_eq : ((b ∪ bu) ∩ (b ∪ bv)) ∩ B5 = (b ∩ B5) ∪ ((bu ∩ bv) ∩ B5) := by
        ext z
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨⟨hz1, hz2⟩, hzB⟩
          rcases hz1 with hzb | hzbu
          · exact Or.inl ⟨hzb, hzB⟩
          · rcases hz2 with hzb | hzbv
            · exact Or.inl ⟨hzb, hzB⟩
            · exact Or.inr ⟨⟨hzbu, hzbv⟩, hzB⟩
        · rintro (⟨hzb, hzB⟩ | ⟨⟨hzbu, hzbv⟩, hzB⟩)
          · exact ⟨⟨Or.inl hzb, Or.inl hzb⟩, hzB⟩
          · exact ⟨⟨Or.inr hzbu, Or.inr hzbv⟩, hzB⟩
      have hNu_Nv_B5 : (Nu ∪ Nv) ∩ B5 = B5 \ (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5) := by
        ext z
        simp only [Nu, Nv, mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
        constructor
        · rintro ⟨h1 | h2, hzB⟩
          · exact ⟨hzB, fun h => h1 h.1.1⟩
          · exact ⟨hzB, fun h => h2 h.1.2⟩
        · rintro ⟨hzB, hnot⟩
          refine ⟨?_, hzB⟩
          by_cases h1 : z ∈ b ∨ z ∈ bu
          · by_cases h2 : z ∈ b ∨ z ∈ bv
            · exact (hnot ⟨⟨h1, h2⟩, hzB⟩).elim
            · exact Or.inr h2
          · exact Or.inl h1
      have hb_B5 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hb).1 B5 hB5L (fun h => hunB5 (h ▸ hub))
      have hbubv_le1 : (bu ∩ bv).card ≤ 1 := hlin bu (mem_filter.mp hbu).1 bv (mem_filter.mp hbv).1 hbu_ne_bv
      have hbubv_B5_le1 : ((bu ∩ bv) ∩ B5).card ≤ 1 :=
        (card_le_card (inter_subset_left (s₁ := bu ∩ bv) (s₂ := B5))).trans hbubv_le1
      have hboth_le2 : (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5).card ≤ 2 := by
        rw [hint_eq]; exact (card_union_le _ _).trans (by omega)
      have hcard_NuNv : ((Nu ∪ Nv) ∩ B5).card = 5 - (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5).card := by
        rw [hNu_Nv_B5, card_sdiff_of_subset inter_subset_right, hB5c]
      have hge3_int : 3 ≤ ((Nu ∪ Nv) ∩ B5).card := by omega
      have heq2 : (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5).card = 2 := by omega
      have hcard_b_1 : (b ∩ B5).card = 1 := by
        have := card_union_le (b ∩ B5) ((bu ∩ bv) ∩ B5)
        rw [← hint_eq, heq2] at this; omega
      have hcard_bubv_B5_1 : ((bu ∩ bv) ∩ B5).card = 1 := by
        have := card_union_le (b ∩ B5) ((bu ∩ bv) ∩ B5)
        rw [← hint_eq, heq2] at this; omega
      -- Now (Nu ∪ Nv) has card >= 8, and supp L c3 c ⊆ univ \ {u, v} (size 10),
      -- and Cc has 3 blocks covering all 3 of (Nu ∪ Nv) ∩ B5!
      -- Wait: can Cc cover (Nu ∪ Nv) (size 8) without touching (b ∩ B5) or (bu ∩ bv ∩ B5)?
      -- Look: supp c ∩ B5 ALREADY has the 3 elements of (Nu ∪ Nv) ∩ B5, and |Cc| ≤ 3, so supp c ∩ B5 = (Nu ∪ Nv) ∩ B5,
      -- which means supp c is DISJOINT from ((b ∪ bu) ∩ (b ∪ bv))!
      have hdisj_int : Disjoint (supp L c3 c) (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5) := by
        rw [disjoint_left]; intro z hzS hzI
        have hz_not : z ∉ (Nu ∪ Nv) ∩ B5 := fun h => by
          rw [hNu_Nv_B5] at h; exact (mem_sdiff.mp h).2 hzI
        have h4 : 4 ≤ (supp L c3 c ∩ B5).card := by
          have hsub : insert z ((Nu ∪ Nv) ∩ B5) ⊆ supp L c3 c ∩ B5 :=
            insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hzS, (mem_inter.mp hzI).2⟩, hsub_int⟩
          have := card_le_card hsub
          rw [card_insert_of_notMem hz_not] at this; omega
        omega
      -- So supp c ⊆ univ \ (insert u (insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5)))!
      -- Wait: u, v ∉ B5, and both u, v ∈ b \ B5, so the excluded set has size 2 + 2 = 4, leaving 12 - 4 = 8!
      have hexcl_sub : insert u (insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5)) ⊆ univ := subset_univ _
      have hu_n : u ∉ insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5) := by
        simp only [mem_insert, mem_inter, not_or]; exact ⟨huv, fun h => hunB5 h.2⟩
      have hv_n : v ∉ ((b ∪ bu) ∩ (b ∪ bv)) ∩ B5 := fun h => hvnB5 (mem_inter.mp h).2
      have hexcl_card : (insert u (insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5))).card = 4 := by
        rw [card_insert_of_notMem hu_n, card_insert_of_notMem hv_n, heq2]
      have hSc_sub : supp L c3 c ⊆ univ \ insert u (insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5)) := by
        intro z hzS; refine mem_sdiff.mpr ⟨mem_univ _, fun hz => ?_⟩
        rcases mem_insert.mp hz with rfl | hz'
        · exact huNotS hzS
        · rcases mem_insert.mp hz' with rfl | hz''
          · exact hvNotS hzS
          · exact disjoint_left.mp hdisj_int hzS hz''
      have hSc_le8 : (supp L c3 c).card ≤ 8 := by
        calc (supp L c3 c).card ≤ (univ \ insert u (insert v (((b ∪ bu) ∩ (b ∪ bv)) ∩ B5))).card := card_le_card hSc_sub
          _ = 8 := by rw [card_sdiff_of_subset hexcl_sub, card_univ, Fintype.card_fin, hexcl_card]
      set Cc := (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
      have hCc_ge3 : 3 ≤ Cc.card := by
        have hsub : (Nu ∪ Nv) ∩ B5 ⊆ Cc.biUnion (fun b => b ∩ B5) := fun z hz => by
          have hzS := (mem_inter.mp (hsub_int hz)).1
          obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp hzS
          exact mem_biUnion.mpr ⟨b', hb', mem_inter.mpr ⟨hzb', (mem_inter.mp hz).2⟩⟩
        calc 3 ≤ ((Nu ∪ Nv) ∩ B5).card := hge3_int
          _ ≤ (Cc.biUnion fun b => b ∩ B5).card := card_le_card hsub
          _ ≤ ∑ b ∈ Cc, (b ∩ B5).card := card_biUnion_le
          _ ≤ ∑ _b ∈ Cc, 1 := sum_le_sum fun b' hb' => hlin b' (mem_filter.mp (mem_filter.mp hb').1).1 B5 hB5L
              (fun h => hcB5 (by subst h; exact (mem_filter.mp hb').2.choose_spec.symm))
          _ = Cc.card := by simp
      have hdisj_Cc : (Cc : Set Block).PairwiseDisjoint id := by
        intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
        rw [disjoint_iff_inter_eq_empty]; by_contra hni
        have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
        exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
          (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
      have hSc_ge9 : 9 ≤ (supp L c3 c).card := by
        change 9 ≤ (Cc.biUnion id).card
        rw [card_biUnion hdisj_Cc]
        calc 9 = 3 * 3 := rfl
          _ ≤ 3 * Cc.card := Nat.mul_le_mul_left 3 hCc_ge3
          _ = ∑ _b ∈ Cc, 3 := by simp [mul_comm]
          _ ≤ ∑ b' ∈ Cc, (id b').card := sum_le_sum fun b' hb' => (mem_filter.mp (mem_filter.mp hb').1).2
      omega
    -- Now case split on whether c3 bu = c3 bv and whether cB5 is among the remaining colors!
    -- Specifically, let Av_u = {c | ∃ w, EdgeAvail L c3 c u w}, Av_v = {c | ∃ w, EdgeAvail L c3 c v w}.
    -- By Hall on 2 elements: we just show (Av_u).Nonempty, (Av_v).Nonempty, and 2 ≤ (Av_u ∪ Av_v).card!
    let Av_u := univ.filter (fun c : Fin 5 => ∃ w, EdgeAvail L c3 c u w)
    let Av_v := univ.filter (fun c : Fin 5 => ∃ w, EdgeAvail L c3 c v w)
    have hAvu_ne : Av_u.Nonempty := by
      have h2V7p : 2 ≤ (V7p L).card := by
        have hsub : ({u, v} : Block) ⊆ V7p L := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu7).2; omega⟩
          · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv7).2; omega⟩
        exact (card_pair huv).symm ▸ card_le_card hsub
      obtain ⟨c, w, hw⟩ := V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2V7p hu7 hunB5
      exact ⟨c, mem_filter.mpr ⟨mem_univ _, w, hw⟩⟩
    have hAvv_ne : Av_v.Nonempty := by
      have h2V7p : 2 ≤ (V7p L).card := by
        have hsub : ({u, v} : Block) ⊆ V7p L := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu7).2; omega⟩
          · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv7).2; omega⟩
        exact (card_pair huv).symm ▸ card_le_card hsub
      obtain ⟨c, w, hw⟩ := V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2V7p hv7 hvnB5
      exact ⟨c, mem_filter.mpr ⟨mem_univ _, w, hw⟩⟩
    have hUn_ge2 : 2 ≤ (Av_u ∪ Av_v).card := by
      let C_both := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨b, hb⟩ ∧ c ≠ c3 ⟨bu, hbu⟩ ∧ c ≠ c3 ⟨bv, hbv⟩)
      have hC_both_sub : C_both.erase cB5 ⊆ Av_u ∪ Av_v := by
        intro c hc
        have h1 := (mem_filter.mp (mem_erase.mp hc).2).2
        have hcB := (mem_erase.mp hc).1
        rcases hNu_avail c h1.1 h1.2.1 with h1a | h1b
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1a⟩)
        · rcases hNv_avail c h1.1 h1.2.2 with h2a | h2b
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2a⟩)
          · exact (hno_both_ne_B5 c h1.1 h1.2.1 h1.2.2 hcB ⟨h1b, h2b⟩).elim
      by_cases hc_uv_eq : c3 ⟨bu, hbu⟩ = c3 ⟨bv, hbv⟩
      · have hC_ge3 : 3 ≤ C_both.card := by
          have hsub : univ \ {c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩} ⊆ C_both := fun c hc => by
            simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
            exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2, hc_uv_eq ▸ hc.2⟩
          have hle2 : ({c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
          have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩} : Finset (Fin 5)))
          rw [card_univ, Fintype.card_fin] at h1
          exact (by omega : 3 ≤ (univ \ {c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩}).card).trans (card_le_card hsub)
        have h2 : 2 ≤ (C_both.erase cB5).card := by
          by_cases hm : cB5 ∈ C_both
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        exact h2.trans (card_le_card hC_both_sub)
      · have hC_ge2 : 2 ≤ C_both.card := by
          have hsub : univ \ {c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} ⊆ C_both := fun c hc => by
            simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
            exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2.1, hc.2.2⟩
          have hle3 : ({c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} : Finset (Fin 5)).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
          have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} : Finset (Fin 5)))
          rw [card_univ, Fintype.card_fin] at h1
          exact (by omega : 2 ≤ (univ \ {c3 ⟨b, hb⟩, c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩}).card).trans (card_le_card hsub)
        by_cases hB5_in : cB5 ∈ C_both
        · -- cB5 is in C_both, so C_both.erase cB5 gives ≥ 1 color in Av_u ∪ Av_v.
          -- If (Av_u ∪ Av_v).card < 2, then Av_u = Av_v = {c*} where c* ∈ C_both.erase cB5!
          -- Then c3 bv ∈ {c ≠ c3 b, c ≠ c3 bu, c ≠ cB5} must be blocked at u,
          -- and c3 bu must be blocked at v, and cB5 must be blocked at both u and v!
          by_contra hlt2
          have hcard1 : (Av_u ∪ Av_v).card = 1 := by
            have := card_pos.mpr (mem_union_left Av_v hAvu_ne.choose_spec |> fun h => ⟨_, h⟩)
            omega
          obtain ⟨cstar, hcstar_eq⟩ := card_eq_one.mp hcard1
          have hC_er_ge1 : 1 ≤ (C_both.erase cB5).card := by rw [card_erase_of_mem hB5_in]; omega
          obtain ⟨c2, hc2_er⟩ := card_pos.mp hC_er_ge1
          have hc2_in : c2 ∈ Av_u ∪ Av_v := hC_both_sub hc2_er
          rw [hcstar_eq, mem_singleton] at hc2_in
          subst hc2_in
          have hc2_ne_B5 : c2 ≠ cB5 := (mem_erase.mp hc2_er).1
          have hc2_props := (mem_filter.mp (mem_erase.mp hc2_er).2).2
          have hB5_props := (mem_filter.mp hB5_in).2
          have hB5_not_u : cB5 ∉ Av_u := fun h => by
            have : cB5 ∈ Av_u ∪ Av_v := mem_union_left _ h
            rw [hcstar_eq, mem_singleton] at this; exact hc2_ne_B5 this.symm
          have hB5_not_v : cB5 ∉ Av_v := fun h => by
            have : cB5 ∈ Av_u ∪ Av_v := mem_union_right _ h
            rw [hcstar_eq, mem_singleton] at this; exact hc2_ne_B5 this.symm
          have hNu_B5 : Nu ⊆ supp L c3 cB5 := by
            rcases hNu_avail cB5 hB5_props.1 hB5_props.2.1 with h1 | h2
            · exact (hB5_not_u (mem_filter.mpr ⟨mem_univ _, h1⟩)).elim
            · exact h2
          have hNv_B5 : Nv ⊆ supp L c3 cB5 := by
            rcases hNv_avail cB5 hB5_props.1 hB5_props.2.2 with h1 | h2
            · exact (hB5_not_v (mem_filter.mpr ⟨mem_univ _, h1⟩)).elim
            · exact h2
          have hcbv_ne_b : c3 ⟨bv, hbv⟩ ≠ c3 ⟨b, hb⟩ :=
            hc3 ⟨bv, hbv⟩ ⟨b, hb⟩ (fun h' => hbvb (congrArg Subtype.val h'))
              ⟨v, mem_inter.mpr ⟨hvbv, hvb⟩⟩
          have hcbu_ne_b : c3 ⟨bu, hbu⟩ ≠ c3 ⟨b, hb⟩ :=
            hc3 ⟨bu, hbu⟩ ⟨b, hb⟩ (fun h' => hbub (congrArg Subtype.val h'))
              ⟨u, mem_inter.mpr ⟨hubu, hub⟩⟩
          have hcbv_not_u : c3 ⟨bv, hbv⟩ ∉ Av_u := fun h => by
            have : c3 ⟨bv, hbv⟩ ∈ Av_u ∪ Av_v := mem_union_left _ h
            rw [hcstar_eq, mem_singleton] at this; exact hc2_props.2.2 this.symm
          have hcbu_not_v : c3 ⟨bu, hbu⟩ ∉ Av_v := fun h => by
            have : c3 ⟨bu, hbu⟩ ∈ Av_u ∪ Av_v := mem_union_right _ h
            rw [hcstar_eq, mem_singleton] at this; exact hc2_props.2.1 this.symm
          have hNu_cbv : Nu ⊆ supp L c3 (c3 ⟨bv, hbv⟩) := by
            rcases hNu_avail (c3 ⟨bv, hbv⟩) hcbv_ne_b (Ne.symm hc_uv_eq) with h1 | h2
            · exact (hcbv_not_u (mem_filter.mpr ⟨mem_univ _, h1⟩)).elim
            · exact h2
          have hNv_cbu : Nv ⊆ supp L c3 (c3 ⟨bu, hbu⟩) := by
            rcases hNv_avail (c3 ⟨bu, hbu⟩) hcbu_ne_b hc_uv_eq with h1 | h2
            · exact (hcbu_not_v (mem_filter.mpr ⟨mem_univ _, h1⟩)).elim
            · exact h2
          -- Since c3 bv != cB5 and u ∉ supp (c3 bv), |(Nu ∩ B5)| <= 3, so |(b ∪ bu) ∩ B5| = 2, i.e. |b ∩ B5| = 1 and |bu ∩ B5| = 1.
          -- Same for c3 bu != cB5 on Nv: |bv ∩ B5| = 1.
          have hcbv_ne_B5 : c3 ⟨bv, hbv⟩ ≠ cB5 := hB5_props.2.2.symm
          have hcbu_ne_B5 : c3 ⟨bu, hbu⟩ ≠ cB5 := hB5_props.2.1.symm
          have huNot_bv : u ∉ supp L c3 (c3 ⟨bv, hbv⟩) := fun hm => by
            obtain ⟨b', hb', hub', hcb'⟩ := (mem_supp_iff L c3 _ u).mp hm
            rcases hunu' b' hb' hub' with rfl | rfl
            · exact hcbv_ne_b hcb'.symm
            · exact hc_uv_eq hcb'
          have hvNot_bu : v ∉ supp L c3 (c3 ⟨bu, hbu⟩) := fun hm => by
            obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 _ v).mp hm
            rcases hunv' b' hb' hvb' with rfl | rfl
            · exact hcbu_ne_b hcb'.symm
            · exact hc_uv_eq hcb'.symm
          have hle3_u := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hcbv_ne_B5 huNot_bv
          have hle3_v := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hcbu_ne_B5 hvNot_bu
          have hNu_B5_le3 : (Nu ∩ B5).card ≤ 3 :=
            (card_le_card fun z hz => mem_inter.mpr ⟨hNu_cbv (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩).trans hle3_u
          have hNv_B5_le3 : (Nv ∩ B5).card ≤ 3 :=
            (card_le_card fun z hz => mem_inter.mpr ⟨hNv_cbu (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩).trans hle3_v
          have hNu_B5_eq : Nu ∩ B5 = B5 \ ((b ∪ bu) ∩ B5) := by
            ext z; simp only [Nu, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hNv_B5_eq : Nv ∩ B5 = B5 \ ((b ∪ bv) ∩ B5) := by
            ext z; simp only [Nv, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hb_B5 : (b ∩ B5).card ≤ 1 := hlin b (mem_filter.mp hb).1 B5 hB5L (fun h => hunB5 (h ▸ hub))
          have hbu_B5 : (bu ∩ B5).card ≤ 1 := hlin bu (mem_filter.mp hbu).1 B5 hB5L (fun h => hunB5 (h ▸ hubu))
          have hbv_B5 : (bv ∩ B5).card ≤ 1 := hlin bv (mem_filter.mp hbv).1 B5 hB5L (fun h => hvnB5 (h ▸ hvbv))
          have hb_B5_1 : (b ∩ B5).card = 1 := by
            rw [hNu_B5_eq, card_sdiff_of_subset inter_subset_right, hB5c] at hNu_B5_le3
            rw [Finset.union_inter_distrib_right] at hNu_B5_le3; have := card_union_le (b ∩ B5) (bu ∩ B5); omega
          have hbu_B5_1 : (bu ∩ B5).card = 1 := by
            rw [hNu_B5_eq, card_sdiff_of_subset inter_subset_right, hB5c] at hNu_B5_le3
            rw [Finset.union_inter_distrib_right] at hNu_B5_le3; have := card_union_le (b ∩ B5) (bu ∩ B5); omega
          have hbv_B5_1 : (bv ∩ B5).card = 1 := by
            rw [hNv_B5_eq, card_sdiff_of_subset inter_subset_right, hB5c] at hNv_B5_le3
            rw [Finset.union_inter_distrib_right] at hNv_B5_le3; have := card_union_le (b ∩ B5) (bv ∩ B5); omega
          -- Since b ∩ B5 has card 1, say {z0}, then z0 ∈ b \ {u, v}, so b ∩ (univ \ B5) = {u, v}!
          -- Wait: if bu ∩ B5 != bv ∩ B5, then (Nu ∪ Nv) ∩ B5 has card 4 > 3 (wait: Nu_B5 ∪ Nv_B5 ⊆ supp cB5, not supp cbv!).
          -- What if bu ∩ B5 = bv ∩ B5? Then (Nu ∪ Nv) \ B5 = (univ \ B5) \ {u, v} (size 5),
          -- AND supp cB5 \ B5 lies in (univ \ B5) \ {u, v} (size 5), so |supp cB5 \ B5| ≤ 4 < 5!
          -- Wait: what if bu ∩ B5 != bv ∩ B5? Then |(b ∪ bu) ∩ B5| = 2, and |(b ∪ bv) ∩ B5| = 2, and since b ∩ B5 ⊆ ...
          -- Wait: if bu ∩ B5 != bv ∩ B5, could cB5 cover (Nu ∪ Nv)?
          -- Look at (Nu ∪ Nv) \ B5 when b ∩ B5 = {z0}, bu ∩ B5 = {x1}, bv ∩ B5 = {x2}:
          -- b \ B5 = {u, v}! bu \ B5 = {u, y_u} (size 2)! bv \ B5 = {v, y_v} (size 2)!
          -- Wait: y_u ∈ Nv \ B5 (since y_u ∉ b ∪ bv unless y_u = y_v!), and y_v ∈ Nu \ B5 (unless y_u = y_v)!
          -- If y_u = y_v, then bu ∩ bv = {y_u} (size 1), and then (bu ∩ B5) ∩ (bv ∩ B5) = ∅,
          -- Wait: if y_u = y_v, then c3 bu ≠ c3 bv is IMPOSSIBLE because y_u ∈ bu ∩ bv!
          --Wait: if y_u ∈ bu ∩ bv, bu and bv intersect at y_u, which is ALREADY consistent with c3 bu ≠ c3 bv!
          -- Let's check: what IS (Nu ∪ Nv) \ B5 when y_u = y_v? Then y_u ∉ Nu ∪ Nv, so (Nu ∪ Nv) \ B5 = (univ \ B5) \ {u, v, y_u} (size 4)!
          --WAIT A SECOND! Can that happen?!
          -- Check: b = {u, v, z0}, bu = {u, x1, y}, bv = {v, x2, y}!
          -- If so, cB5 = B5 ∪ {4-block on (univ \ B5) \ {u, v, y}}!
          -- AND THEN look at c3 bv: bv = {v, x2, y}, and Nu ⊆ supp (c3 bv)!
          -- Wait: Nu = univ \ {u, v, z0, x1, y} (7 vertices), and supp (c3 bv) contains bv = {v, x2, y} PLUS 2 more blocks!
          -- Wait: Nu has 3 vertices in B5 (B5 \ {z0, x1}), and x2 IS ONE OF THEM!
          -- So bv = {v, x2, y} covers x2 ∈ Nu ∩ B5 AND y! And the other 2 blocks cover the remaining 2 vertices of Nu ∩ B5 and 4 vertices of Nu \ B5!
          -- Wait: what about c2?! Remember Av_u = Av_v = {c2}!
          -- Wait: in THAT configuration, could c2 ALSO be blocked at u or v? No, c2 is in Av_u ∪ Av_v = {c2}, so c2 CAN'T be blocked at both!
          -- Wait: if c2 is blocked at v (c2 ∉ Av_v), then Nv ⊆ supp c2!
          -- Then EVERY vertex of Nv = (univ \ B5) \ {v, y} ∪ (B5 \ {z0, x2}) lies in cB5, c3 bu, AND c2 (`3` colors)!
          -- Wait: even simpler! In that configuration (b={u,v,z0}, bu={u,x1,y}, bv={v,x2,y}), u and v are NOT in supp cB5,
          -- AND y ∈ bu ∩ bv ∩ S_{c3 bu} ∩ S_{c3 bv}!
          -- Wait: can y be in S_{cB5}? NO, because cB5 has B5 + at most 1 block in (univ \ B5) \ {u, v} (size 5), so S_{cB5} \ B5 has 1 block of size 3 or 4, NOT covering y if y ∉ (Nu ∪ Nv), OR if it covers y then it covers 3 vertices of (Nu ∪ Nv) \ B5 (only 3+1=4, missing 1 of Nu ∪ Nv!).
          -- Wait: if y_u = y_v, then (Nu ∪ Nv) \ B5 has size 4 (`(univ \ B5) \ {u, v, y}`)!
          -- Wait: why didn't `cp_check_shared_v7.py` find a configuration with `|Av_u ∪ Av_v| = 1`?!
          -- Let's check why `b={u,v,z0}, bu={u,x1,y}, bv={v,x2,y}` STILL gave `min |Av_u ∪ Av_v| = 3` in `cp_check_shared_v7.py`!
          -- Because in `b={u,v,z0}, bu={u,x1,y}, bv={v,x2,y}`, `cB5` covers `(univ \ B5) \ {u, v, y}` (4 vertices = ONE 4-block `Q`),
          -- AND `c3 bv` covers `Nu` (`bv` + 2 blocks covering `B5 \ {z0, x1, x2}` + `Nu \ B5`) -> `Nu \ B5` has `4` vertices (`Q`!),
          -- AND `c3 bu` covers `Nv` (`bu` + 2 blocks covering `B5 \ {z0, x1, x2}` + `Nv \ B5`) -> `Nv \ B5` has `4` vertices (`Q`!)!
          -- LOOK AT `Q` (`4` vertices in `W` = `(univ \ B5) \ {u, v, y}`)!
          -- `Q` is ALREADY a 4-block in `cB5`!
          -- So NO OTHER BLOCK IN `L3` CAN SHARE 2 VERTICES WITH `Q`!!
          -- Meanwhile `c3 bv` has `bv` (`0` vertices in `Q`) + 2 blocks covering `Q` (`4` vertices -> `2 + 2 = 4` vertices in `Q`!) -> ONE OF THOSE 2 BLOCKS SHARES `≥ 2` VERTICES WITH `Q`, **VIOLATING LINEAR SPACE `hlin`**!!
          -- AND EVEN IF `cB5` has a 3-block `T3` in `Q` (3 vertices of `Q`), wait: `T3` only covers `3 < 4` vertices of `Q`, contradicting `Q ⊆ supp cB5`!!
          -- **BINGO!!** `Q = (univ \ B5) \ {u, v, y}` IS A 4-BLOCK IN `cB5`, AND `c3 bv` (2 blocks besides `bv`) MUST COVER `Q` (`4` vertices -> `≥ 2` in one block!), CONTRADICTING `hlin`!!
          -- Let's verify both cases (`bu ∩ B5 = bv ∩ B5` vs `bu ∩ B5 ≠ bv ∩ B5`):
          have hu_not_cB5 : u ∉ supp L c3 cB5 := fun hm => by
            obtain ⟨b', hb', hub', hcb'⟩ := (mem_supp_iff L c3 cB5 u).mp hm
            rcases hunu' b' hb' hub' with rfl | rfl
            · exact hB5_props.1 hcb'.symm
            · exact hB5_props.2.1 hcb'.symm
          have hv_not_cB5 : v ∉ supp L c3 cB5 := fun hm => by
            obtain ⟨b', hb', hvb', hcb'⟩ := (mem_supp_iff L c3 cB5 v).mp hm
            rcases hunv' b' hb' hvb' with rfl | rfl
            · exact hB5_props.1 hcb'.symm
            · exact hB5_props.2.2 hcb'.symm
          -- Look at supp L c3 cB5 \ B5: it lies in (univ \ B5) \ {u, v} (card 5), so it has ≤ 1 block (size ≤ 4)!
          set CcB5 := (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = cB5)
          have hB5_in_Cc : B5 ∈ CcB5 := mem_filter.mpr ⟨mem_filter.mpr ⟨hB5L, by omega⟩, mem_filter.mpr ⟨hB5L, by omega⟩, rfl⟩
          have hCcB5_disj : (CcB5 : Set Block).PairwiseDisjoint id := by
            intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
            rw [disjoint_iff_inter_eq_empty]; by_contra hni
            have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
            exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
              (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
          have hrem_sub : (CcB5.erase B5).biUnion id ⊆ (univ \ B5) \ {u, v} := by
            intro z hz
            obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp hz
            have hb'ne : b' ≠ B5 := (mem_erase.mp hb').1
            have hb'Cc := (mem_erase.mp hb').2
            have hzS : z ∈ supp L c3 cB5 := mem_biUnion.mpr ⟨b', hb'Cc, hzb'⟩
            have hzNotB5 : z ∉ B5 := fun hzB => by
              have h2 : 1 ≤ (b' ∩ B5).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzb', hzB⟩⟩
              have hdisj := hCcB5_disj (mem_coe.mpr hb'Cc) (mem_coe.mpr hB5_in_Cc) hb'ne
              exact disjoint_left.mp hdisj hzb' hzB
            have hzne_u : z ≠ u := fun h => hu_not_cB5 (h ▸ hzS)
            have hzne_v : z ≠ v := fun h => hv_not_cB5 (h ▸ hzS)
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzNotB5⟩, by simp [hzne_u, hzne_v]⟩
          have hrem_disj : ((CcB5.erase B5) : Set Block).PairwiseDisjoint id :=
            fun x1 hx1 x2 hx2 hne => hCcB5_disj (mem_coe.mpr (mem_erase.mp (mem_coe.mp hx1)).2)
              (mem_coe.mpr (mem_erase.mp (mem_coe.mp hx2)).2) hne
          have hrem_card5 : ((univ \ B5) \ {u, v}).card = 5 := by
            have hsub : ({u, v} : Block) ⊆ univ \ B5 := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_sdiff.mpr ⟨mem_univ _, hunB5⟩
              · exact mem_sdiff.mpr ⟨mem_univ _, hvnB5⟩
            rw [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ B5),
              card_univ, Fintype.card_fin, hB5c, card_pair huv]
          have hrem_le1 : (CcB5.erase B5).card ≤ 1 := by
            have h1 : 3 * (CcB5.erase B5).card ≤ ((CcB5.erase B5).biUnion id).card := by
              rw [card_biUnion hrem_disj]
              calc 3 * _ = ∑ _b ∈ CcB5.erase B5, 3 := by simp [mul_comm]
                _ ≤ ∑ b' ∈ CcB5.erase B5, (id b').card := sum_le_sum fun b' hb' =>
                    (mem_filter.mp (mem_filter.mp (mem_erase.mp hb').2).1).2
            have h2 := card_le_card hrem_sub
            omega
          have hNu_sub_rem : Nu \ B5 ⊆ (CcB5.erase B5).biUnion id := fun z hz => by
            obtain ⟨hzNu, hznB5⟩ := mem_sdiff.mp hz
            obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp (hNu_B5 hzNu)
            have hne : b' ≠ B5 := fun h => hznB5 (h ▸ hzb')
            exact mem_biUnion.mpr ⟨b', mem_erase.mpr ⟨hne, hb'⟩, hzb'⟩
          have hNv_sub_rem : Nv \ B5 ⊆ (CcB5.erase B5).biUnion id := fun z hz => by
            obtain ⟨hzNv, hznB5⟩ := mem_sdiff.mp hz
            obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp (hNv_B5 hzNv)
            have hne : b' ≠ B5 := fun h => hznB5 (h ▸ hzb')
            exact mem_biUnion.mpr ⟨b', mem_erase.mpr ⟨hne, hb'⟩, hzb'⟩
          have hNu_W_card : (Nu \ B5).card = 4 := by
            have heq : Nu \ B5 = (univ \ B5) \ ((b ∪ bu) \ B5) := by
              ext z; simp only [Nu, mem_sdiff, mem_univ, true_and, mem_union]; tauto
            have hsub1 : (b ∪ bu) \ B5 ⊆ univ \ B5 := fun z hz =>
              mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
            have hbbu_W : ((b ∪ bu) \ B5).card = 3 := by
              have hbW : (b \ B5).card = 2 := by
                have : b \ B5 = b \ (b ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
                rw [this, card_sdiff_of_subset inter_subset_left, hbc, hb_B5_1]
              have hbuW : (bu \ B5).card = 2 := by
                have : bu \ B5 = bu \ (bu ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
                rw [this, card_sdiff_of_subset inter_subset_left, hbuc, hbu_B5_1]
              have hunW : (b ∪ bu) \ B5 = (b \ B5) ∪ (bu \ B5) := by
                ext z; simp only [mem_sdiff, mem_union]; tauto
              have hintW : (b \ B5) ∩ (bu \ B5) = {u} := by
                ext z; simp only [mem_inter, mem_sdiff, mem_singleton]
                constructor
                · rintro ⟨⟨hzb, _⟩, ⟨hzbu, _⟩⟩
                  by_contra hzu
                  have h2 : 2 ≤ (b ∩ bu).card := (card_pair hzu).symm ▸ card_le_card (by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
                  have := hlin b (mem_filter.mp hb).1 bu (mem_filter.mp hbu).1 hbub.symm; omega
                · rintro rfl; exact ⟨⟨hub, hunB5⟩, ⟨hubu, hunB5⟩⟩
              rw [hunW]; have := card_union_add_card_inter (b \ B5) (bu \ B5); rw [hintW, card_singleton] at this; omega
            rw [heq, card_sdiff_of_subset hsub1, card_sdiff_of_subset (subset_univ B5),
              card_univ, Fintype.card_fin, hB5c, hbbu_W]
          have hrem_eq1 : (CcB5.erase B5).card = 1 := by
            by_contra hne1
            have h0 : (CcB5.erase B5).card = 0 := by omega
            have hemp : CcB5.erase B5 = ∅ := card_eq_zero.mp h0
            have := card_le_card hNu_sub_rem
            rw [hemp, biUnion_empty, card_empty, hNu_W_card] at this; omega
          obtain ⟨Q, hQ_sing⟩ := card_eq_one.mp hrem_eq1
          have hQ_mem : Q ∈ CcB5.erase B5 := by rw [hQ_sing]; exact mem_singleton_self Q
          have hQ_L3 : Q ∈ L3 L := (mem_filter.mp (mem_erase.mp hQ_mem).2).1
          have hQ_ne_B5 : Q ≠ B5 := (mem_erase.mp hQ_mem).1
          have hQ_c : c3 ⟨Q, hQ_L3⟩ = cB5 := (mem_filter.mp (mem_erase.mp hQ_mem).2).2.choose_spec
          have hQ_le4 : Q.card ≤ 4 := by
            rcases card_three_or_four_of_ne_B5 L hle5 hB5u hQ_L3 hQ_ne_B5 with h3 | h4 <;> omega
          have hNu_sub_Q : Nu \ B5 ⊆ Q := by
            intro z hz; have hz' := hNu_sub_rem hz
            rw [hQ_sing, mem_biUnion] at hz'
            obtain ⟨x, hx, hzx⟩ := hz'; rw [mem_singleton] at hx; exact hx ▸ hzx
          have hNv_sub_Q : Nv \ B5 ⊆ Q := by
            intro z hz; have hz' := hNv_sub_rem hz
            rw [hQ_sing, mem_biUnion] at hz'
            obtain ⟨x, hx, hzx⟩ := hz'; rw [mem_singleton] at hx; exact hx ▸ hzx
          have hQ_eq_Nu : Nu \ B5 = Q := eq_of_subset_of_card_le hNu_sub_Q (by omega)
          have hNv_W_card : (Nv \ B5).card = 4 := by
            have heq : Nv \ B5 = (univ \ B5) \ ((b ∪ bv) \ B5) := by
              ext z; simp only [Nv, mem_sdiff, mem_univ, true_and, mem_union]; tauto
            have hsub1 : (b ∪ bv) \ B5 ⊆ univ \ B5 := fun z hz =>
              mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
            have hbbv_W : ((b ∪ bv) \ B5).card = 3 := by
              have hbW : (b \ B5).card = 2 := by
                have : b \ B5 = b \ (b ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
                rw [this, card_sdiff_of_subset inter_subset_left, hbc, hb_B5_1]
              have hbvW : (bv \ B5).card = 2 := by
                have : bv \ B5 = bv \ (bv ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
                rw [this, card_sdiff_of_subset inter_subset_left, hbvc, hbv_B5_1]
              have hunW : (b ∪ bv) \ B5 = (b \ B5) ∪ (bv \ B5) := by
                ext z; simp only [mem_sdiff, mem_union]; tauto
              have hintW : (b \ B5) ∩ (bv \ B5) = {v} := by
                ext z; simp only [mem_inter, mem_sdiff, mem_singleton]
                constructor
                · rintro ⟨⟨hzb, _⟩, ⟨hzbv, _⟩⟩
                  by_contra hzv
                  have h2 : 2 ≤ (b ∩ bv).card := (card_pair hzv).symm ▸ card_le_card (by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
                  have := hlin b (mem_filter.mp hb).1 bv (mem_filter.mp hbv).1 hbvb.symm; omega
                · rintro rfl; exact ⟨⟨hvb, hvnB5⟩, ⟨hvbv, hvnB5⟩⟩
              rw [hunW]; have := card_union_add_card_inter (b \ B5) (bv \ B5); rw [hintW, card_singleton] at this; omega
            rw [heq, card_sdiff_of_subset hsub1, card_sdiff_of_subset (subset_univ B5),
              card_univ, Fintype.card_fin, hB5c, hbbv_W]
          have hQ_eq_Nv : Nv \ B5 = Q := eq_of_subset_of_card_le hNv_sub_Q (by omega)
          -- Now cover Q = Nv \ B5 ⊆ Nu ⊆ supp L c3 (c3 bv) by Cc_bv.erase bv (at most 2 blocks!)
          set Cc_bv := (L3 L).filter (fun b' => ∃ hb' : b' ∈ L3 L, c3 ⟨b', hb'⟩ = c3 ⟨bv, hbv⟩)
          have hbv_in_Cc : bv ∈ Cc_bv := mem_filter.mpr ⟨hbv, hbv, rfl⟩
          have hCc_disj : (Cc_bv : Set Block).PairwiseDisjoint id := by
            intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
            rw [disjoint_iff_inter_eq_empty]; by_contra hni
            have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
            exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
              (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
          have hCc_le3 : Cc_bv.card ≤ 3 := by
            have hsub : Cc_bv.biUnion id ⊆ univ.erase u := fun z hz => by
              obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp hz
              exact mem_erase.mpr ⟨fun h => huNot_bv (h ▸ mem_biUnion.mpr ⟨b', hb', hzb'⟩), mem_univ _⟩
            have h1 : 3 * Cc_bv.card ≤ (Cc_bv.biUnion id).card := by
              rw [card_biUnion hCc_disj]
              calc 3 * Cc_bv.card = ∑ _b ∈ Cc_bv, 3 := by simp [mul_comm]
                _ ≤ ∑ b' ∈ Cc_bv, (id b').card := sum_le_sum fun b' hb' => (mem_filter.mp (mem_filter.mp hb').1).2
            have h2 := card_le_card hsub
            rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h2
            omega
          have hbv_disj_Q : Disjoint bv Q := by
            rw [← hQ_eq_Nv, disjoint_left]; intro z hzbv hzNv
            exact (mem_sdiff.mp (mem_sdiff.mp hzNv).1).2 (mem_union_right _ hzbv)
          have hQ_sub_rem : Q ⊆ (Cc_bv.erase bv).biUnion (fun b' => b' ∩ Q) := by
            intro z hzQ
            have hzNu : z ∈ Nu := (mem_sdiff.mp (hQ_eq_Nu.symm ▸ hzQ)).1
            obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp (hNu_cbv hzNu)
            have hne : b' ≠ bv := fun h => disjoint_left.mp hbv_disj_Q (h ▸ hzb') hzQ
            exact mem_biUnion.mpr ⟨b', mem_erase.mpr ⟨hne, hb'⟩, mem_inter.mpr ⟨hzb', hzQ⟩⟩
          have hsum_Q : 4 ≤ ∑ b' ∈ Cc_bv.erase bv, (b' ∩ Q).card := by
            have hQc : Q.card = 4 := hQ_eq_Nu ▸ hNu_W_card
            exact hQc ▸ (card_le_card hQ_sub_rem).trans card_biUnion_le
          have her_le2 : (Cc_bv.erase bv).card ≤ 2 := by
            rw [card_erase_of_mem hbv_in_Cc]; omega
          have hex_b2 : ∃ b' ∈ Cc_bv.erase bv, 2 ≤ (b' ∩ Q).card := by
            by_contra hno2; push Not at hno2
            have hle : ∑ b' ∈ Cc_bv.erase bv, (b' ∩ Q).card ≤ ∑ _b ∈ Cc_bv.erase bv, 1 :=
              sum_le_sum fun b' hb' => by have := hno2 b' hb'; omega
            rw [sum_const, smul_eq_mul, mul_one] at hle; omega
          obtain ⟨b', hb', h2int⟩ := hex_b2
          have hb'L3 : b' ∈ L3 L := (mem_filter.mp (mem_erase.mp hb').2).1
          have hb'c : c3 ⟨b', hb'L3⟩ = c3 ⟨bv, hbv⟩ := (mem_filter.mp (mem_erase.mp hb').2).2.choose_spec
          have hb'_ne_Q : b' ≠ Q := fun h => hcbv_ne_B5 (by subst h; exact hb'c.symm.trans hQ_c)
          have := hlin b' (mem_filter.mp hb'L3).1 Q (mem_filter.mp hQ_L3).1 hb'_ne_Q
          omega
        · have hC_er : (C_both.erase cB5).card = C_both.card := by rw [erase_eq_of_notMem hB5_in]
          have h2 : 2 ≤ (C_both.erase cB5).card := hC_er ▸ hC_ge2
          exact h2.trans (card_le_card hC_both_sub)
    by_cases hdiff : ∃ c1 ∈ Av_u, ∃ c2 ∈ Av_v, c1 ≠ c2
    · obtain ⟨c1, hc1, c2, hc2, hc12⟩ := hdiff
      obtain ⟨w1, hw1⟩ := (mem_filter.mp hc1).2
      obtain ⟨w2, hw2⟩ := (mem_filter.mp hc2).2
      exact ⟨c1, c2, w1, w2, hc12, hw1, hw2⟩
    · exfalso
      push Not at hdiff
      obtain ⟨c1, hc1⟩ := hAvu_ne
      obtain ⟨c2, hc2⟩ := hAvv_ne
      have hsub : Av_u ∪ Av_v ⊆ {c1} := fun c hc => by
        rw [mem_singleton]
        rcases mem_union.mp hc with hc_u | hc_v
        · exact (hdiff c hc_u c2 hc2).trans (hdiff c1 hc1 c2 hc2).symm
        · exact (hdiff c1 hc1 c hc_v).symm
      have := (card_le_card hsub).trans (card_singleton c1).le
      omega

private lemma V7_B5_with_V7p_W_edge (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    (c3 : ↑(L3 L) → Fin 5)
    {z w : Fin 12} (hz7 : z ∈ V7 L) (hzB5 : z ∈ B5) (hw7p : w ∈ V7p L) (hwnB5 : w ∉ B5) :
    ∃ c1 c2 : Fin 5, c1 ≠ c2 ∧ EdgeAvail L c3 c1 z w ∧ EdgeAvail L c3 c2 z w := by
  have hw_deg_le : (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card ≤ 2 := by
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov w
    have h7 := (mem_filter.mp hw7p).2
    have hsum : 2 * (L.filter fun b => 3 ≤ b.card ∧ w ∈ b).card ≤
        ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (a.card - 1) := by
      calc 2 * _ = ∑ _a ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun a ha => by have := (mem_filter.mp ha).2.1; omega
    change deg2 L w + ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ w ∈ b), (a.card - 1) = 11 at hdeg
    omega
  let bad := insert (c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩)
    ((L.filter fun b => 3 ≤ b.card ∧ w ∈ b).attach.image fun b =>
      c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩)
  have hbad : bad.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by rw [card_attach]; exact hw_deg_le)) _)
  have hgood2 : 2 ≤ (univ \ bad).card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ bad)
    rw [card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < (univ \ bad).card)
  have hzw : z ≠ w := fun h => hwnB5 (h ▸ hzB5)
  have hz7' := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2
  have hL2 : ({z, w} : Block) ∈ L2 L :=
    pair_mem_L2_of_not_shared L hsize hcov hzw (fun b hb ⟨hzb, hwb⟩ => hwnB5 (hz7' b hb hzb ▸ hwb))
  have mk_av : ∀ c ∈ univ \ bad, EdgeAvail L c3 c z w := fun c hc => by
    have hcnot := (mem_sdiff.mp hc).2
    simp only [bad, mem_insert, mem_image, mem_attach, true_and, not_or, not_exists] at hcnot
    refine ⟨hzw, hL2, ?_, ?_⟩
    · intro hm; obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp hm
      have hbeq : b = B5 := hz7' b hb hzb; subst hbeq
      exact (mem_sdiff.mp hc).2 (hcb ▸ mem_insert_self _ _)
    · intro hm; obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3 c w).mp hm
      have hmem_bad : c3 ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2⟩⟩ ∈ bad :=
        mem_insert_of_mem (mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hwb⟩⟩, mem_attach _ _, rfl⟩)
      exact (mem_sdiff.mp hc).2 (hcb ▸ hmem_bad)
  exact ⟨c1, c2, hc12, mk_av c1 hc1, mk_av c2 hc2⟩

set_option maxHeartbeats 800000 in
private lemma V9_one_edge_trap_close (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Block} (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {v : Fin 12} (hv9 : v ∈ V9 L)
    (htrap : ¬ ∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      ({v, w1} : Block) ≠ {v, w2} ∧ EdgeAvail L c3 c1 v w1 ∧ EdgeAvail L c3 c2 v w2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hv89 : v ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv9).2; omega⟩
  obtain ⟨hvNotB5, bv, hbv, hvbv, hbv_sum, hbv_uniq⟩ :=
    deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv89
  have hbv_card : bv.card = 3 := by have := (mem_filter.mp hv9).2; omega
  have hbv_ne_B5 : bv ≠ B5 := fun h => hvNotB5 (h ▸ hvbv)
  set cB5 := c3 ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩
  set cbv := c3 ⟨bv, hbv⟩
  -- Step 1: bv ∩ B5 must be nonempty (else V9_disj_B5_two_edges gives 2 edges in 2 colors!)
  have hmeet_B5 : (bv ∩ B5).Nonempty := by
    by_contra hdisj_ne
    have hdisj : Disjoint bv B5 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj_ne)
    set C3 := univ.filter (fun c : Fin 5 => c ≠ cbv ∧ c ≠ cB5)
    have hC3_ge3 : 3 ≤ C3.card := by
      have hsub : univ \ {cbv, cB5} ⊆ C3 := fun c hc => by
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
        exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
      have hle2 : ({cbv, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have h1 := card_sdiff_add_card_eq_card (subset_univ ({cbv, cB5} : Finset (Fin 5)))
      rw [card_univ, Fintype.card_fin] at h1
      exact (by omega : 3 ≤ (univ \ {cbv, cB5}).card).trans (card_le_card hsub)
    obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C3.card)
    obtain ⟨w1, _, _, _, _, ha1, _⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
      hv9 hbv hvbv hdisj (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
    obtain ⟨w2a, w2b, _, _, hw2ab, ha2a, ha2b⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
      hv9 hbv hvbv hdisj (mem_filter.mp hc2).2.1 (mem_filter.mp hc2).2.2
    by_cases hw1a : w1 = w2a
    · refine htrap ⟨c1, c2, w1, w2b, hc12, fun heq => ?_, ha1, ha2b⟩
      have hm : w2b ∈ ({v, w1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | h
      · exact ha2b.1 rfl
      · exact hw2ab (hw1a.symm.trans h.symm)
    · refine htrap ⟨c1, c2, w1, w2a, hc12, fun heq => ?_, ha1, ha2a⟩
      have hm : w2a ∈ ({v, w1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | h
      · exact ha2a.1 rfl
      · exact hw1a h.symm
  have hbv_B5_1 : (bv ∩ B5).card = 1 := by
    have := hlin bv (mem_filter.mp hbv).1 B5 hB5L hbv_ne_B5
    have := card_pos.mpr hmeet_B5; omega
  obtain ⟨x0, hx0⟩ := hmeet_B5
  have hx0bv : x0 ∈ bv := (mem_inter.mp hx0).1
  have hx0B5 : x0 ∈ B5 := (mem_inter.mp hx0).2
  have hcbv_ne_B5 : cbv ≠ cB5 :=
    hc3 ⟨bv, hbv⟩ ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩ (fun h => hbv_ne_B5 (congrArg Subtype.val h))
      ⟨x0, hx0⟩
  set C3 := univ.filter (fun c : Fin 5 => c ≠ cbv ∧ c ≠ cB5)
  have hC3_3 : C3.card = 3 := by
    have heq : C3 = univ \ {cbv, cB5} := by
      ext c; simp only [C3, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hcbv_ne_B5]
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < C3.card)
  obtain ⟨wstar, hwstarB5, hwstarNbv, ha_c1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
    hv89 hbv hvbv (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
  have hwstar_ne_v : v ≠ wstar := ha_c1.1
  -- For EVERY c ∈ C3, w ∈ univ \ bv \ {wstar} -> w ∈ supp L c3 c!
  -- And for cB5, w ∈ univ \ bv -> w ∈ supp L c3 cB5!
  have hC3_cov_other : ∀ c ∈ C3, ∀ w : Fin 12, w ∉ bv → w ≠ wstar → w ∈ supp L c3 c := by
    intro c hc w hwnbv hww
    have hvw : v ≠ w := fun h => hwnbv (h ▸ hvbv)
    have hL2 := pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => hwnbv (hbv_uniq b hb hvb ▸ hwb))
    have hvNotS : v ∉ supp L c3 c := fun hm => by
      obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
      exact (mem_filter.mp hc).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
    by_contra hwnS
    have ha_c : EdgeAvail L c3 c v w := ⟨hvw, hL2, hvNotS, hwnS⟩
    by_cases hcc1 : c = c1
    · have ha_c1' : EdgeAvail L c3 c v wstar := hcc1 ▸ ha_c1
      obtain ⟨c2, hc2, hc2_ne⟩ := exists_mem_ne (by omega : 1 < C3.card) c
      obtain ⟨w2, _, _, ha_c2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
        hv89 hbv hvbv (mem_filter.mp hc2).2.1 (mem_filter.mp hc2).2.2
      by_cases hw2w : w2 = w
      · refine htrap ⟨c, c2, wstar, w2, hc2_ne.symm, fun heq => ?_, ha_c1', ha_c2⟩
        have hm : w2 ∈ ({v, wstar} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ha_c2.1 rfl
        · exact hww hw2w.symm
      · refine htrap ⟨c, c2, w, w2, hc2_ne.symm, fun heq => ?_, ha_c, ha_c2⟩
        have hm : w2 ∈ ({v, w} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ha_c2.1 rfl
        · exact hw2w rfl
    · refine htrap ⟨c1, c, wstar, w, Ne.symm hcc1, fun heq => ?_, ha_c1, ha_c⟩
      have hm : w ∈ ({v, wstar} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hvw rfl
      · exact hww rfl
  have hcB5_cov : ∀ w : Fin 12, w ∉ bv → w ∈ supp L c3 cB5 := by
    intro w hwnbv
    by_cases hwB5 : w ∈ B5
    · exact (mem_supp_iff L c3 cB5 w).mpr ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩, hwB5, rfl⟩
    · have hvw : v ≠ w := fun h => hwnbv (h ▸ hvbv)
      have hww : w ≠ wstar := fun h => hwB5 (h ▸ hwstarB5)
      have hL2 := pair_mem_L2_of_not_shared L hsize hcov hvw (fun b hb ⟨hvb, hwb⟩ => hwnbv (hbv_uniq b hb hvb ▸ hwb))
      have hvNotS : v ∉ supp L c3 cB5 := fun hm => by
        obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 cB5 v).mp hm
        exact hcbv_ne_B5 ((congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))).symm.trans hcb)
      by_contra hwnS
      refine htrap ⟨c1, cB5, wstar, w, (mem_filter.mp hc1).2.2, fun heq => ?_, ha_c1, hvw, hL2, hvNotS, hwnS⟩
      have hm : w ∈ ({v, wstar} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hvw rfl
      · exact hww rfl
  -- Now T = (univ \ B5) \ bv has card 5, T.choose 2 = 10
  set T := (univ \ B5) \ bv
  have hbv_B5_eq : bv ∩ B5 = {x0} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx0) (by rw [card_singleton]; omega)).symm
  have hbv_W_card : (bv ∩ (univ \ B5)).card = 2 := by
    have hd : Disjoint (bv ∩ (univ \ B5)) (bv ∩ B5) := by
      rw [disjoint_left]; intro z h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (bv ∩ (univ \ B5)) ∪ (bv ∩ B5) = bv := by
      ext z; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hce := congrArg card hun
    rw [card_union_of_disjoint hd, hbv_card, hbv_B5_1] at hce; omega
  have hT_card : T.card = 5 := by
    have heq : T = (univ \ B5) \ (bv ∩ (univ \ B5)) := by
      ext z; simp only [T, mem_sdiff, mem_inter]; tauto
    rw [heq, card_sdiff_of_subset inter_subset_right, card_sdiff_of_subset (subset_univ B5),
      card_univ, Fintype.card_fin, hB5c, hbv_W_card]
  have hT_c2 : T.card.choose 2 = 10 := by rw [hT_card]; decide
  -- For each c ∈ C3: T ⊆ supp c, Cc has 3 blocks covering (B5 \ {x0, wstar}) (3 pts), so disjoint from x0!
  let Cset : Fin 5 → Space := fun c => (L3 L).filter (fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c)
  have hCset_disj : (Set.univ : Set (Fin 5)).PairwiseDisjoint Cset := by
    intro a _ b _ hne; change Disjoint (Cset a) (Cset b)
    rw [disjoint_left]; intro x hx1 hx2
    exact hne ((mem_filter.mp hx1).2.choose_spec.symm.trans (mem_filter.mp hx2).2.choose_spec)
  have hCset_sub : ∀ c, Cset c ⊆ L3 L := fun c => filter_subset _ _
  have hC3_T_ge2 : ∀ c ∈ C3, 2 ≤ ∑ b ∈ Cset c, (b ∩ T).card.choose 2 ∧
      ∀ b ∈ Cset c, (b ∩ T).card ≤ 3 := by
    intro c hc
    have hc_ne_bv := (mem_filter.mp hc).2.1
    have hc_ne_B5 := (mem_filter.mp hc).2.2
    have hvNotS : v ∉ supp L c3 c := fun hm => by
      obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
      exact hc_ne_bv (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
    have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hc_ne_B5 hvNotS
    have hdisj_Cc : (Cset c : Set Block).PairwiseDisjoint id := by
      intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
      rw [disjoint_iff_inter_eq_empty]; by_contra hni
      have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
      exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
        (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
    -- B5 \ {x0, wstar} has card 3 and is ⊆ supp c ∩ B5
    have hx0_ne_ws : x0 ≠ wstar := fun h => hwstarNbv (h ▸ hx0bv)
    have hB5_3_sub : B5 \ {x0, wstar} ⊆ supp L c3 c ∩ B5 := fun z hz => by
      obtain ⟨hzB5, hzn⟩ := mem_sdiff.mp hz
      simp only [mem_insert, mem_singleton, not_or] at hzn
      have hznbv : z ∉ bv := fun h => hzn.1 (by
        have : z ∈ bv ∩ B5 := mem_inter.mpr ⟨h, hzB5⟩
        rw [hbv_B5_eq, mem_singleton] at this; exact this)
      exact mem_inter.mpr ⟨hC3_cov_other c hc z hznbv hzn.2, hzB5⟩
    have hB5_3_card : (B5 \ {x0, wstar}).card = 3 := by
      have hsub : ({x0, wstar} : Block) ⊆ B5 := insert_subset_iff.mpr ⟨hx0B5, singleton_subset_iff.mpr hwstarB5⟩
      rw [card_sdiff_of_subset hsub, hB5c, card_pair hx0_ne_ws]
    have hCc_3 : (Cset c).card = 3 := by
      have hSc_le11 : (supp L c3 c).card ≤ 11 := by
        have hsub : supp L c3 c ⊆ univ.erase v := fun z hz =>
          mem_erase.mpr ⟨fun h => hvNotS (h ▸ hz), mem_univ _⟩
        calc (supp L c3 c).card ≤ (univ.erase v).card := card_le_card hsub
          _ = 11 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      have hsum_ge : 3 * (Cset c).card ≤ (supp L c3 c).card := by
        change _ ≤ ((Cset c).biUnion id).card
        rw [card_biUnion hdisj_Cc]
        calc 3 * (Cset c).card = ∑ _b ∈ Cset c, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ Cset c, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
      have hCc_ge3 : 3 ≤ (Cset c).card := by
        have hsub : B5 \ {x0, wstar} ⊆ (Cset c).biUnion (fun b => b ∩ B5) := fun z hz => by
          obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp (mem_inter.mp (hB5_3_sub hz)).1
          exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hzb, (mem_sdiff.mp hz).1⟩⟩
        calc 3 = (B5 \ {x0, wstar}).card := hB5_3_card.symm
          _ ≤ ((Cset c).biUnion fun b => b ∩ B5).card := card_le_card hsub
          _ ≤ ∑ b ∈ Cset c, (b ∩ B5).card := card_biUnion_le
          _ ≤ ∑ _b ∈ Cset c, 1 := sum_le_sum fun b hb => hlin b (mem_filter.mp (mem_filter.mp hb).1).1 B5 hB5L
              (fun h => hc_ne_B5 (by subst h; exact (mem_filter.mp hb).2.choose_spec.symm))
          _ = (Cset c).card := by simp
      omega
    -- Every block in Cset c meets B5 \ {x0, wstar} (3 blocks, 3 vertices!) -> every b in Cset c has (b ∩ B5).card = 1!
    have hdisj_x0 : Disjoint (supp L c3 c) {x0} := by
      rw [disjoint_singleton_right]; intro hx0S
      have h4 : 4 ≤ (supp L c3 c ∩ B5).card := by
        have hx0n : x0 ∉ B5 \ {x0, wstar} := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
        have hsub : insert x0 (B5 \ {x0, wstar}) ⊆ supp L c3 c ∩ B5 :=
          insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hx0S, hx0B5⟩, hB5_3_sub⟩
        have := card_le_card hsub
        rw [card_insert_of_notMem hx0n, hB5_3_card] at this; exact this
      omega
    have hB5_in_Cc : ∀ b ∈ Cset c, 1 ≤ (b ∩ B5).card := by
      intro b hb
      by_contra h0; have hb0 : (b ∩ B5).card = 0 := by omega
      have hrem : ((Cset c).erase b).card = 2 := by rw [card_erase_of_mem hb]; omega
      have hsub : B5 \ {x0, wstar} ⊆ ((Cset c).erase b).biUnion (fun b' => b' ∩ B5) := fun z hz => by
        obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp (mem_inter.mp (hB5_3_sub hz)).1
        have hne : b' ≠ b := fun h => by
          subst h
          have : z ∈ b' ∩ B5 := mem_inter.mpr ⟨hzb', (mem_sdiff.mp hz).1⟩
          have := card_pos.mpr ⟨z, this⟩; omega
        exact mem_biUnion.mpr ⟨b', mem_erase.mpr ⟨hne, hb'⟩, mem_inter.mpr ⟨hzb', (mem_sdiff.mp hz).1⟩⟩
      have h3le : 3 ≤ (((Cset c).erase b).biUnion (fun b' => b' ∩ B5)).card := hB5_3_card ▸ card_le_card hsub
      have hle2 : (((Cset c).erase b).biUnion (fun b' => b' ∩ B5)).card ≤ 2 := by
        calc _ ≤ ∑ b' ∈ (Cset c).erase b, (b' ∩ B5).card := card_biUnion_le
          _ ≤ ∑ _b' ∈ (Cset c).erase b, 1 := sum_le_sum fun b' hb' => hlin b'
              (mem_filter.mp (mem_filter.mp (mem_erase.mp hb').2).1).1 B5 hB5L
              (fun h => hc_ne_B5 (by subst h; exact (mem_filter.mp (mem_erase.mp hb').2).2.choose_spec.symm))
          _ = ((Cset c).erase b).card := by simp
          _ = 2 := hrem
      omega
    -- Wait: what is (bv \ {v, x0})? It has card 1 (say y0)!
    have hbv_rest1 : ((bv \ B5).erase v).card = 1 := by
      have hv_in : v ∈ bv \ B5 := mem_sdiff.mpr ⟨hvbv, hvNotB5⟩
      have hbvW : (bv \ B5).card = 2 := by
        have : bv \ B5 = bv \ (bv ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
        rw [this, card_sdiff_of_subset inter_subset_left, hbv_card, hbv_B5_1]
      rw [card_erase_of_mem hv_in, hbvW]
    -- Every b ∈ Cset c has b ⊆ T ∪ (B5 \ {x0, wstar}) ∪ ((bv \ B5).erase v), so (b ∩ T).card ≤ 3!
    have hb_T_le3 : ∀ b ∈ Cset c, (b ∩ T).card ≤ 3 := by
      intro b hb
      have hb1 := hB5_in_Cc b hb
      have hbT_disj : Disjoint (b ∩ T) (b ∩ B5) := by
        rw [disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h1).2).1).2 (mem_inter.mp h2).2
      have hble4 : b.card ≤ 4 := by
        rcases card_three_or_four_of_ne_B5 L hle5 hB5u (mem_filter.mp hb).1
          (fun h => hc_ne_B5 (by subst h; exact (mem_filter.mp hb).2.choose_spec.symm)) with h3 | h4 <;> omega
      have hsum : (b ∩ T).card + (b ∩ B5).card ≤ b.card := by
        rw [← card_union_of_disjoint hbT_disj]
        exact card_le_card (union_subset inter_subset_left inter_subset_left)
      omega
    -- And ∑_{b ∈ Cset c} (b ∩ T).card ≥ 5 (since T ⊆ supp c)
    have hT_sub : T ⊆ (Cset c).biUnion (fun b => b ∩ T) := fun z hz => by
      have hznbv : z ∉ bv := (mem_sdiff.mp hz).2
      have hznB5 : z ∉ B5 := (mem_sdiff.mp (mem_sdiff.mp hz).1).2
      have hzws : z ≠ wstar := fun h => hznB5 (h ▸ hwstarB5)
      obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp (hC3_cov_other c hc z hznbv hzws)
      exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hzb, hz⟩⟩
    have hsum_T_ge5 : 5 ≤ ∑ b ∈ Cset c, (b ∩ T).card :=
      hT_card ▸ (card_le_card hT_sub).trans card_biUnion_le
    -- Since Cset c has 3 blocks, each with (b ∩ T).card ≤ 3, and sum ≥ 5, sum of choose 2 ≥ 2!
    refine ⟨?_, hb_T_le3⟩
    have h1 : ∀ a b c_n : ℕ, a ≤ 3 → b ≤ 3 → c_n ≤ 3 → 5 ≤ a + b + c_n →
        2 ≤ a.choose 2 + b.choose 2 + c_n.choose 2 := by
      have hch : ∀ n : ℕ, n ≤ 3 → n ≤ n.choose 2 + 1 := fun n hn => by
        interval_cases n <;> decide
      intro a b c_n ha hb hc_n h5
      have := hch a ha; have := hch b hb; have := hch c_n hc_n; omega
    obtain ⟨b1, b2, b3, h12, h13, h23, hCc_eq⟩ :
        ∃ b1 b2 b3, b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧ Cset c = {b1, b2, b3} := by
      obtain ⟨b1, S1, hb1n, hS1eq, hS1c⟩ := card_eq_succ.mp hCc_3
      obtain ⟨b2, b3, hb23, hS1_eq⟩ := card_eq_two.mp hS1c
      rw [hS1_eq] at hS1eq hb1n
      have h12 : b1 ≠ b2 := fun h => hb1n (h ▸ mem_insert_self _ _)
      have h13 : b1 ≠ b3 := fun h => hb1n (h ▸ mem_insert_of_mem (mem_singleton_self _))
      exact ⟨b1, b2, b3, h12, h13, hb23, hS1eq.symm⟩
    have hb1m : b1 ∈ Cset c := by rw [hCc_eq]; exact mem_insert_self _ _
    have hb2m : b2 ∈ Cset c := by rw [hCc_eq]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hb3m : b3 ∈ Cset c := by rw [hCc_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    rw [hCc_eq, sum_insert (by simp [h12, h13]), sum_pair h23] at hsum_T_ge5 ⊢
    have hres := h1 _ _ _ (hb_T_le3 b1 hb1m) (hb_T_le3 b2 hb2m) (hb_T_le3 b3 hb3m) (by omega)
    omega
  -- For cB5: Cset cB5 contains B5; (Cset cB5).erase B5 covers T (5 pts) inside T ∪ ((bv \ B5).erase v) (6 pts)!
  have hB5_in_Cc : B5 ∈ Cset cB5 := mem_filter.mpr ⟨mem_filter.mpr ⟨hB5L, by omega⟩, mem_filter.mpr ⟨hB5L, by omega⟩, rfl⟩
  set RemB5 := (Cset cB5).erase B5
  have hRemB5_sub : RemB5.biUnion id ⊆ T ∪ ((bv \ B5).erase v) := fun z hz => by
    obtain ⟨b', hb', hzb'⟩ := mem_biUnion.mp hz
    have hb'ne : b' ≠ B5 := (mem_erase.mp hb').1
    have hb'Cc := (mem_erase.mp hb').2
    have hdisj_Cc : (Cset cB5 : Set Block).PairwiseDisjoint id := by
      intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
      rw [disjoint_iff_inter_eq_empty]; by_contra hni
      have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
      exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
        (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
    have hznB5 : z ∉ B5 := fun hzB =>
      disjoint_left.mp (hdisj_Cc (mem_coe.mpr hb'Cc) (mem_coe.mpr hB5_in_Cc) hb'ne) hzb' hzB
    have hzne_v : z ≠ v := fun h => by
      subst h
      have hbv' : b' = bv := hbv_uniq b' (mem_filter.mp hb'Cc).1 hzb'
      exact hcbv_ne_B5 ((congrArg c3 (Subtype.ext hbv')).symm.trans (mem_filter.mp hb'Cc).2.choose_spec)
    by_cases hzbv : z ∈ bv
    · exact mem_union_right _ (mem_erase.mpr ⟨hzne_v, mem_sdiff.mpr ⟨hzbv, hznB5⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hznB5⟩, hzbv⟩)
  have hRemB5_disj : (RemB5 : Set Block).PairwiseDisjoint id := by
    intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
    rw [disjoint_iff_inter_eq_empty]; by_contra hni
    have h1 := mem_filter.mp (mem_coe.mp (mem_erase.mp (mem_coe.mp hx1)).2)
    have h2 := mem_filter.mp (mem_coe.mp (mem_erase.mp (mem_coe.mp hx2)).2)
    exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
      (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
  have hbv_rest1 : ((bv \ B5).erase v).card = 1 := by
    have hv_in : v ∈ bv \ B5 := mem_sdiff.mpr ⟨hvbv, hvNotB5⟩
    have hbvW : (bv \ B5).card = 2 := by
      have : bv \ B5 = bv \ (bv ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
      rw [this, card_sdiff_of_subset inter_subset_left, hbv_card, hbv_B5_1]
    rw [card_erase_of_mem hv_in, hbvW]
  have hRemB5_le2 : RemB5.card ≤ 2 := by
    have h1 : 3 * RemB5.card ≤ (RemB5.biUnion id).card := by
      rw [card_biUnion hRemB5_disj]
      calc 3 * RemB5.card = ∑ _b ∈ RemB5, 3 := by simp [mul_comm]
        _ ≤ ∑ b ∈ RemB5, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp (mem_erase.mp hb).2).1).2
    have h2 := (card_le_card hRemB5_sub).trans (card_union_le _ _)
    omega
  have hT_sub_RemB5 : T ⊆ RemB5.biUnion (fun b => b ∩ T) := fun z hz => by
    obtain ⟨b, hb, hzb⟩ := mem_biUnion.mp (hcB5_cov z (mem_sdiff.mp hz).2)
    have hne : b ≠ B5 := fun h => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (h ▸ hzb)
    exact mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hne, hb⟩, mem_inter.mpr ⟨hzb, hz⟩⟩
  have hRemB5_sum_T : 5 ≤ ∑ b ∈ RemB5, (b ∩ T).card :=
    hT_card ▸ (card_le_card hT_sub_RemB5).trans card_biUnion_le
  have hRemB5_ge2 : 2 ≤ RemB5.card := by
    by_contra hlt2
    have hle1 : RemB5.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos RemB5.card with h0 | h1
    · rw [card_eq_zero.mp h0, sum_empty] at hRemB5_sum_T; omega
    · obtain ⟨b, hb⟩ := card_eq_one.mp (by omega : RemB5.card = 1)
      have hb_mem : b ∈ RemB5 := by rw [hb]; exact mem_singleton_self b
      have hb_le4 : b.card ≤ 4 := by
        have hbL := (mem_filter.mp (mem_filter.mp (mem_erase.mp hb_mem).2).1).1
        have hne5 : b.card ≠ 5 := fun h => by
          obtain ⟨B5', _, _, hB5u⟩ := unique_B5_of_n5 L hn5
          have heq1 := hB5u B5 hB5L hB5c
          have heq2 := hB5u b hbL h
          exact (mem_erase.mp hb_mem).1 (heq2.trans heq1.symm)
        have := hle5 b hbL; omega
      rw [hb, sum_singleton] at hRemB5_sum_T
      have := (card_le_card (inter_subset_left (s₁ := b) (s₂ := T))).trans hb_le4; omega
  have hRemB5_2 : RemB5.card = 2 := by omega
  obtain ⟨ba, bb, hab, hRem_eq⟩ := card_eq_two.mp hRemB5_2
  have hba_m : ba ∈ RemB5 := by rw [hRem_eq]; exact mem_insert_self _ _
  have hbb_m : bb ∈ RemB5 := by rw [hRem_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hRemB5_T_ge4 : 4 ≤ ∑ b ∈ RemB5, (b ∩ T).card.choose 2 := by
    rw [hRem_eq, sum_pair hab] at hRemB5_sum_T ⊢
    have hba_le4 : (ba ∩ T).card ≤ 4 := by
      have hbL := (mem_filter.mp (mem_filter.mp (mem_erase.mp hba_m).2).1).1
      have hne5 : ba.card ≠ 5 := fun h => by
        obtain ⟨B5', _, _, hB5u⟩ := unique_B5_of_n5 L hn5
        exact (mem_erase.mp hba_m).1 ((hB5u ba hbL h).trans (hB5u B5 hB5L hB5c).symm)
      have := hle5 ba hbL; exact (card_le_card inter_subset_left).trans (by omega)
    have hbb_le4 : (bb ∩ T).card ≤ 4 := by
      have hbL := (mem_filter.mp (mem_filter.mp (mem_erase.mp hbb_m).2).1).1
      have hne5 : bb.card ≠ 5 := fun h => by
        obtain ⟨B5', _, _, hB5u⟩ := unique_B5_of_n5 L hn5
        exact (mem_erase.mp hbb_m).1 ((hB5u bb hbL h).trans (hB5u B5 hB5L hB5c).symm)
      have := hle5 bb hbL; exact (card_le_card inter_subset_left).trans (by omega)
    have h4pair : ∀ x y : Fin 5, 5 ≤ x.1 + y.1 → 4 ≤ x.1.choose 2 + y.1.choose 2 := by decide
    exact h4pair ⟨(ba ∩ T).card, by omega⟩ ⟨(bb ∩ T).card, by omega⟩ hRemB5_sum_T
  -- Sum over C3 ∪ {cB5} gives 3 * 2 + 4 = 10 = T.choose 2, so Cset cbv can have NO block != bv!
  have hcB5_not_C3 : cB5 ∉ C3 := fun h => (mem_filter.mp h).2.2 rfl
  have hcbv_not_C3 : cbv ∉ C3 := fun h => (mem_filter.mp h).2.1 rfl
  have htot_T := sum_choose_two_inter_le_subset L hlin hcov hB5L T
  have hBT_0 : (B5 ∩ T).card.choose 2 = 0 := by
    have : B5 ∩ T = ∅ := by ext z; simp [T]; tauto
    rw [this, card_empty]; decide
  rw [hBT_0, add_zero, hT_c2] at htot_T
  -- Cset c for c ∈ C3, RemB5, and (Cset cbv).erase bv are pairwise disjoint subsets of (L3 L).erase B5!
  have hsum_C3_Rem : 10 ≤ ∑ c ∈ C3, ∑ b ∈ Cset c, (b ∩ T).card.choose 2 +
      ∑ b ∈ RemB5, (b ∩ T).card.choose 2 := by
    have h1 := sum_le_sum fun c hc => (hC3_T_ge2 c hc).1
    rw [sum_const, smul_eq_mul, hC3_3] at h1; omega
  have hC3_Rem_disj : Disjoint (C3.biUnion Cset) RemB5 := by
    rw [disjoint_left]; intro b hb1 hb2
    obtain ⟨c, hc, hbc⟩ := mem_biUnion.mp hb1
    exact (mem_filter.mp hc).2.2 ((mem_filter.mp hbc).2.choose_spec.symm.trans
      (mem_filter.mp (mem_erase.mp hb2).2).2.choose_spec)
  have hC3_Rem_sub : C3.biUnion Cset ∪ RemB5 ⊆ (L3 L).erase B5 := by
    intro b hb
    rcases mem_union.mp hb with hb1 | hb2
    · obtain ⟨c, hc, hbc⟩ := mem_biUnion.mp hb1
      have hne : b ≠ B5 := fun h => (mem_filter.mp hc).2.2 (by subst h; exact (mem_filter.mp hbc).2.choose_spec.symm)
      exact mem_erase.mpr ⟨hne, (mem_filter.mp hbc).1⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp hb2).1, (mem_filter.mp (mem_erase.mp hb2).2).1⟩
  have hC3_pw : (C3 : Set (Fin 5)).PairwiseDisjoint Cset := fun x _ y _ h => hCset_disj (Set.mem_univ x) (Set.mem_univ y) h
  have hsum_union : ∑ c ∈ C3, ∑ b ∈ Cset c, (b ∩ T).card.choose 2 +
      ∑ b ∈ RemB5, (b ∩ T).card.choose 2 =
      ∑ b ∈ C3.biUnion Cset ∪ RemB5, (b ∩ T).card.choose 2 := by
    rw [sum_union hC3_Rem_disj, sum_biUnion hC3_pw]
  have hcbv_empty : (Cset cbv).erase bv = ∅ := by
    by_contra hne_emp
    obtain ⟨b', hb'⟩ := nonempty_iff_ne_empty.mpr hne_emp
    have hb'ne_bv : b' ≠ bv := (mem_erase.mp hb').1
    have hb'Cc := (mem_erase.mp hb').2
    have hb'L3 := (mem_filter.mp hb'Cc).1
    have hb'ne_B5 : b' ≠ B5 := fun h => hcbv_ne_B5 (by subst h; exact (mem_filter.mp hb'Cc).2.choose_spec.symm)
    have hb'_mem : b' ∈ (L3 L).erase B5 := mem_erase.mpr ⟨hb'ne_B5, hb'L3⟩
    have hb'_not_union : b' ∉ C3.biUnion Cset ∪ RemB5 := by
      intro hm; rcases mem_union.mp hm with hm1 | hm2
      · obtain ⟨c, hc, hbc⟩ := mem_biUnion.mp hm1
        exact (mem_filter.mp hc).2.1 ((mem_filter.mp hbc).2.choose_spec.symm.trans (mem_filter.mp hb'Cc).2.choose_spec)
      · exact hcbv_ne_B5 ((mem_filter.mp hb'Cc).2.choose_spec.symm.trans (mem_filter.mp (mem_erase.mp hm2).2).2.choose_spec)
    -- b' is disjoint from bv, so b' ⊆ univ \ bv = T ∪ (B5 \ {x0}), with |b' ∩ B5| ≤ 1 and |b'| ≥ 3 => |b' ∩ T| ≥ 2!
    have hb'disj_bv : Disjoint b' bv := by
      rw [disjoint_iff_inter_eq_empty]; by_contra hni
      exact hc3 ⟨b', hb'L3⟩ ⟨bv, hbv⟩ (fun h => hb'ne_bv (congrArg Subtype.val h))
        (nonempty_iff_ne_empty.mpr hni) (mem_filter.mp hb'Cc).2.choose_spec
    have hb'B5 : (b' ∩ B5).card ≤ 1 := hlin b' (mem_filter.mp hb'L3).1 B5 hB5L hb'ne_B5
    have hb'T_ge2 : 2 ≤ (b' ∩ T).card := by
      have hb'sub : b' ⊆ T ∪ B5 := fun z hz => by
        by_cases hzB5 : z ∈ B5
        · exact mem_union_right _ hzB5
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzB5⟩,
            fun h => disjoint_left.mp hb'disj_bv hz h⟩)
      have hd : Disjoint (b' ∩ T) (b' ∩ B5) := by
        rw [disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h1).2).1).2 (mem_inter.mp h2).2
      have hun : b' ∩ T ∪ b' ∩ B5 = b' := by
        ext z; simp only [mem_union, mem_inter]; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz; rcases mem_union.mp (hb'sub hz) with h1 | h2
          · exact Or.inl ⟨hz, h1⟩
          · exact Or.inr ⟨hz, h2⟩
      have hce := congrArg card hun
      rw [card_union_of_disjoint hd] at hce
      have := (mem_filter.mp hb'L3).2; omega
    have hc2_pos : 1 ≤ (b' ∩ T).card.choose 2 := by
      have : (2 : ℕ).choose 2 = 1 := rfl; exact this ▸ Nat.choose_le_choose 2 hb'T_ge2
    have hsub_ins : insert b' (C3.biUnion Cset ∪ RemB5) ⊆ (L3 L).erase B5 :=
      insert_subset_iff.mpr ⟨hb'_mem, hC3_Rem_sub⟩
    have hsum_11 : 11 ≤ ∑ x ∈ (L3 L).erase B5, (x ∩ T).card.choose 2 := by
      calc 11 ≤ (b' ∩ T).card.choose 2 + ∑ x ∈ C3.biUnion Cset ∪ RemB5, (x ∩ T).card.choose 2 := by
            rw [← hsum_union]; omega
        _ = ∑ x ∈ insert b' (C3.biUnion Cset ∪ RemB5), (x ∩ T).card.choose 2 :=
            (sum_insert (f := fun x => (x ∩ T).card.choose 2) hb'_not_union).symm
        _ ≤ ∑ x ∈ (L3 L).erase B5, (x ∩ T).card.choose 2 :=
            sum_le_sum_of_subset_of_nonneg hsub_ins (fun _ _ _ => Nat.zero_le _)
    omega
  -- Also in RemB5 = {ba, bb}, at most one of ba, bb meets (bv \ B5).erase v (card 1)!
  obtain ⟨y0, hy0_sing⟩ := card_eq_one.mp hbv_rest1
  have hba_bb_disj : Disjoint ba bb := hRemB5_disj (mem_coe.mpr hba_m) (mem_coe.mpr hbb_m) hab
  have hB5_disj_Rem : ∀ b ∈ RemB5, Disjoint b B5 := by
    intro b hb
    rw [disjoint_iff_inter_eq_empty]; by_contra hni
    have hbCc := (mem_erase.mp hb).2
    have h1 := mem_filter.mp hbCc
    exact hc3 ⟨b, h1.1⟩ ⟨B5, mem_filter.mpr ⟨hB5L, by omega⟩⟩
      (fun h => (mem_erase.mp hb).1 (congrArg Subtype.val h))
      (nonempty_iff_ne_empty.mpr hni) h1.2.choose_spec
  have hex_bstar : ∃ bstar ∈ RemB5, Disjoint bstar bv := by
    by_cases hyba : y0 ∈ ba
    · refine ⟨bb, hbb_m, ?_⟩
      rw [disjoint_left]; intro z hzbb hzbv
      have hznB5 : z ∉ B5 := fun hzB => disjoint_left.mp (hB5_disj_Rem bb hbb_m) hzbb hzB
      have hzne_v : z ≠ v := fun h => by
        subst h
        have hbbeq : bb = bv := hbv_uniq bb (mem_filter.mp (mem_erase.mp hbb_m).2).1 hzbb
        exact hcbv_ne_B5 ((congrArg c3 (Subtype.ext hbbeq)).symm.trans (mem_filter.mp (mem_erase.mp hbb_m).2).2.choose_spec)
      have hz_in : z ∈ (bv \ B5).erase v := mem_erase.mpr ⟨hzne_v, mem_sdiff.mpr ⟨hzbv, hznB5⟩⟩
      rw [hy0_sing, mem_singleton] at hz_in
      exact disjoint_left.mp hba_bb_disj (hz_in ▸ hyba) hzbb
    · refine ⟨ba, hba_m, ?_⟩
      rw [disjoint_left]; intro z hzba hzbv
      have hznB5 : z ∉ B5 := fun hzB => disjoint_left.mp (hB5_disj_Rem ba hba_m) hzba hzB
      have hzne_v : z ≠ v := fun h => by
        subst h
        have hbaeq : ba = bv := hbv_uniq ba (mem_filter.mp (mem_erase.mp hba_m).2).1 hzba
        exact hcbv_ne_B5 ((congrArg c3 (Subtype.ext hbaeq)).symm.trans (mem_filter.mp (mem_erase.mp hba_m).2).2.choose_spec)
      have hz_in : z ∈ (bv \ B5).erase v := mem_erase.mpr ⟨hzne_v, mem_sdiff.mpr ⟨hzbv, hznB5⟩⟩
      rw [hy0_sing, mem_singleton] at hz_in
      exact hyba (hz_in ▸ hzba)
  obtain ⟨bstar, hbstar_m, hbstar_disj_bv⟩ := hex_bstar
  have hbstar_L3 : bstar ∈ L3 L := (mem_filter.mp (mem_erase.mp hbstar_m).2).1
  have hbstar_ne_B5 : bstar ≠ B5 := (mem_erase.mp hbstar_m).1
  have hbstar_c : c3 ⟨bstar, hbstar_L3⟩ = cB5 := (mem_filter.mp (mem_erase.mp hbstar_m).2).2.choose_spec
  have hbstar_ne_bv : bstar ≠ bv := fun h => hcbv_ne_B5 ((congrArg c3 (Subtype.ext h)).symm.trans hbstar_c)
  -- Check V7p L ⊆ {v, wstar}: every z ∉ {v, wstar} has deg2(z) ≤ 6!
  have hV7p_sub : V7p L ⊆ {v, wstar} := by
    intro z hz7p
    by_contra hzn
    simp only [mem_insert, mem_singleton, not_or] at hzn
    have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov z
    have h7 := (mem_filter.mp hz7p).2
    have hsum_le4 : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ z ∈ b), (a.card - 1) ≤ 4 := by
      change deg2 L z + ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ z ∈ b), (a.card - 1) = 11 at hdeg; omega
    have hcnt_le2 : (L.filter fun b => 3 ≤ b.card ∧ z ∈ b).card ≤ 2 := by
      have h1 : 2 * (L.filter fun b => 3 ≤ b.card ∧ z ∈ b).card ≤
          ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ z ∈ b), (a.card - 1) := by
        calc 2 * _ = ∑ _a ∈ L.filter (fun b => 3 ≤ b.card ∧ z ∈ b), 2 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun a ha => by have := (mem_filter.mp ha).2.1; omega
      omega
    -- Any z ∈ univ \ {v, wstar}:
    -- If z ∈ bv: z = x0 (in B5 and bv -> 4 + 2 = 6 > 4!) or z = y0.
    -- Wait: if z ∈ bv and z ∉ B5, then z = y0 ∈ (bv \ B5).erase v.
    -- What if z ∉ bv? Then z ∈ supp c for ALL 3 colors c ∈ C3 (so ≥ 3 blocks!), impossible since cnt ≤ 2!
    by_cases hzbv : z ∈ bv
    · by_cases hzB5 : z ∈ B5
      · have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2
        have hle7 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).1
        have hne : bv ≠ B5 := hbv_ne_B5
        exact hne (this (by omega) bv hbv hzbv)
      · -- z = y0! Look at c ∈ C3: in C3, (supp c).card ≥ 9, and supp c ⊆ univ \ {v, x0, ...} (size 10):
        -- actually (Cset c).biUnion id has 3 blocks covering (B5 \ {x0, wstar}) (3) + T (5) = 8 vertices.
        -- Since each block has ≥ 3 vertices (sum ≥ 9), and only y0 is left in univ \ ({v, x0, wstar} ∪ B5 \ {x0, wstar} ∪ T),
        -- y0 MUST lie in EVERY c ∈ C3 (3 blocks) + bv (4 blocks total)!
        have hz_in_c : ∀ c ∈ C3, z ∈ supp L c3 c := by
          intro c hc
          have hdisj_Cc : (Cset c : Set Block).PairwiseDisjoint id := by
            intro x1 hx1 x2 hx2 hne; change Disjoint x1 x2
            rw [disjoint_iff_inter_eq_empty]; by_contra hni
            have h1 := mem_filter.mp (mem_coe.mp hx1); have h2 := mem_filter.mp (mem_coe.mp hx2)
            exact hc3 ⟨x1, h1.1⟩ ⟨x2, h2.1⟩ (fun h => hne (congrArg Subtype.val h))
              (nonempty_iff_ne_empty.mpr hni) (h1.2.choose_spec.trans h2.2.choose_spec.symm)
          -- Wait: supp c has card ≥ 9, and if z ∉ supp c, supp c ⊆ univ \ {v, x0, wstar, z}:
          -- wait: does supp c avoid wstar? Yes (EdgeAvail c1 ...; wait: could wstar be in supp c for c != c1?!)
          -- Good check! wstar could be in supp c for c != c1, so if z ∉ supp c, supp c ⊆ univ \ {v, x0, z} (size 9)!
          -- Wait: if supp c ⊆ univ \ {v, x0, z} (size 9), then supp c WOULD have size 9 (`T ∪ (B5 \ {x0})`, 5+4=9)!
          -- No! (supp c ∩ B5).card ≤ 3, so supp c CANNOT contain all 4 of B5 \ {x0}!
          -- Even simpler: supp c avoids v, x0, AND at least 1 vertex of B5 \ {x0}, so if z ∉ supp c, |supp c| ≤ 12 - 4 = 8 < 9!
          by_contra hznS
          have hc_ne_bv := (mem_filter.mp hc).2.1
          have hc_ne_B5 := (mem_filter.mp hc).2.2
          have hvNotS : v ∉ supp L c3 c := fun hm => by
            obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
            exact hc_ne_bv (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
          have hle3 := supp_inter_B5_le_three L hlin hB5L hB5c c3 hc3 hc_ne_B5 hvNotS
          have hB5_miss : ∃ w' ∈ B5, w' ∉ supp L c3 c ∧ w' ≠ x0 := by
            have hB5e : (B5.erase x0).card = 4 := by rw [card_erase_of_mem hx0B5, hB5c]
            by_contra hno_w; push Not at hno_w
            have hsub : B5.erase x0 ⊆ supp L c3 c ∩ B5 := fun w' hw' => by
              have h1 := mem_erase.mp hw'
              have h2 := hno_w w' h1.2
              exact mem_inter.mpr ⟨by by_contra hns; exact h1.1 (h2 hns), h1.2⟩
            have := card_le_card hsub; omega
          obtain ⟨w', hw'B5, hw'nS, hw'x0⟩ := hB5_miss
          have hw'ne_v : w' ≠ v := fun h => hvNotB5 (h ▸ hw'B5)
          have hw'ne_z : w' ≠ z := fun h => hzB5 (h ▸ hw'B5)
          have h4excl : ({v, x0, z, w'} : Block).card = 4 := by
            have hx0v : x0 ≠ v := fun h => hvNotB5 (h ▸ hx0B5)
            have hzv : z ≠ v := hzn.1
            have hzx0 : z ≠ x0 := fun h => hzB5 (h ▸ hx0B5)
            rw [card_insert_of_notMem (by simp [hx0v.symm, hzv.symm, hw'ne_v.symm]),
              card_insert_of_notMem (by simp [hzx0.symm, hw'x0.symm]), card_pair hw'ne_z.symm]
          have hx0nS : x0 ∉ supp L c3 c := fun hm => by
            -- x0 ∈ supp c would give 4 vertices in supp c ∩ B5 (B5 \ {x0, wstar} + x0)!
            have hx0_ne_ws : x0 ≠ wstar := fun h => hwstarNbv (h ▸ hx0bv)
            have hB5_3_sub : B5 \ {x0, wstar} ⊆ supp L c3 c ∩ B5 := fun q hq => by
              obtain ⟨hqB5, hqn⟩ := mem_sdiff.mp hq
              simp only [mem_insert, mem_singleton, not_or] at hqn
              have hqnbv : q ∉ bv := fun h => hqn.1 (by
                have : q ∈ bv ∩ B5 := mem_inter.mpr ⟨h, hqB5⟩
                rw [hbv_B5_eq, mem_singleton] at this; exact this)
              exact mem_inter.mpr ⟨hC3_cov_other c hc q hqnbv hqn.2, hqB5⟩
            have hB5_3_card : (B5 \ {x0, wstar}).card = 3 := by
              rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hx0B5, singleton_subset_iff.mpr hwstarB5⟩),
                hB5c, card_pair hx0_ne_ws]
            have hsub : insert x0 (B5 \ {x0, wstar}) ⊆ supp L c3 c ∩ B5 :=
              insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hm, hx0B5⟩, hB5_3_sub⟩
            have := card_le_card hsub
            rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)), hB5_3_card] at this
            omega
          have hsub : supp L c3 c ⊆ univ \ {v, x0, z, w'} := fun q hq => by
            refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact hvNotS hq
            · exact hx0nS hq
            · exact hznS hq
            · exact hw'nS hq
          have hSc_le8 : (supp L c3 c).card ≤ 8 := by
            calc (supp L c3 c).card ≤ (univ \ {v, x0, z, w'}).card := card_le_card hsub
              _ = 8 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4excl]
          have hCc_ge3 : 3 ≤ (Cset c).card := by
            have hx0_ne_ws : x0 ≠ wstar := fun h => hwstarNbv (h ▸ hx0bv)
            have hB5_3_sub : B5 \ {x0, wstar} ⊆ (Cset c).biUnion (fun b => b ∩ B5) := fun q hq => by
              obtain ⟨hqB5, hqn⟩ := mem_sdiff.mp hq
              simp only [mem_insert, mem_singleton, not_or] at hqn
              have hqnbv : q ∉ bv := fun h => hqn.1 (by
                have : q ∈ bv ∩ B5 := mem_inter.mpr ⟨h, hqB5⟩
                rw [hbv_B5_eq, mem_singleton] at this; exact this)
              obtain ⟨b, hb, hqb⟩ := mem_biUnion.mp (hC3_cov_other c hc q hqnbv hqn.2)
              exact mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hqb, hqB5⟩⟩
            have hB5_3_card : (B5 \ {x0, wstar}).card = 3 := by
              rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hx0B5, singleton_subset_iff.mpr hwstarB5⟩),
                hB5c, card_pair hx0_ne_ws]
            calc 3 = (B5 \ {x0, wstar}).card := hB5_3_card.symm
              _ ≤ ((Cset c).biUnion fun b => b ∩ B5).card := card_le_card hB5_3_sub
              _ ≤ ∑ b ∈ Cset c, (b ∩ B5).card := card_biUnion_le
              _ ≤ ∑ _b ∈ Cset c, 1 := sum_le_sum fun b hb => hlin b (mem_filter.mp (mem_filter.mp hb).1).1 B5 hB5L
                  (fun h => (mem_filter.mp hc).2.2 (by subst h; exact (mem_filter.mp hb).2.choose_spec.symm))
              _ = (Cset c).card := by simp
          have hSc_ge9 : 9 ≤ (supp L c3 c).card := by
            change 9 ≤ ((Cset c).biUnion id).card
            rw [card_biUnion hdisj_Cc]
            calc 9 = 3 * 3 := rfl
              _ ≤ 3 * (Cset c).card := Nat.mul_le_mul_left 3 hCc_ge3
              _ = ∑ _b ∈ Cset c, 3 := by simp [mul_comm]
              _ ≤ ∑ b ∈ Cset c, (id b).card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
          omega
        have hsub : C3 ⊆ (L.filter fun b => 3 ≤ b.card ∧ z ∈ b).attach.image (fun b =>
            c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩) := by
          intro c hc
          obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp (hz_in_c c hc)
          exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hzb⟩⟩, mem_attach _ _, hcb⟩
        have hle := (card_le_card hsub).trans ((card_image_le.trans_eq card_attach).trans hcnt_le2)
        omega
    · have hsub : C3 ⊆ (L.filter fun b => 3 ≤ b.card ∧ z ∈ b).attach.image (fun b =>
          c3 ⟨b.1, mem_filter.mpr ⟨(mem_filter.mp b.2).1, (mem_filter.mp b.2).2.1⟩⟩) := by
        intro c hc
        obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp (hC3_cov_other c hc z hzbv hzn.2)
        exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hzb⟩⟩, mem_attach _ _, hcb⟩
      have hle := (card_le_card hsub).trans ((card_image_le.trans_eq card_attach).trans hcnt_le2)
      omega
  -- Now recolor bstar to cbv!
  let c3' : ↑(L3 L) → Fin 5 := fun A => if A.1 = bstar then cbv else c3 A
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hne hint
    dsimp only [c3']
    by_cases hA : A.1 = bstar <;> by_cases hB : B.1 = bstar <;> simp only [hA, hB, ite_true, ite_false]
    · exfalso; exact hne (Subtype.ext (hA.trans hB.symm))
    · intro heq
      have hB_in : B.1 ∈ Cset cbv := mem_filter.mpr ⟨B.2, B.2, heq.symm⟩
      have hB_eq : B.1 = bv := by
        by_contra hBne
        have : B.1 ∈ (Cset cbv).erase bv := mem_erase.mpr ⟨hBne, hB_in⟩
        rw [hcbv_empty] at this; exact notMem_empty _ this
      rw [hA, hB_eq] at hint
      exact (nonempty_iff_ne_empty.mp hint) (disjoint_iff_inter_eq_empty.mp hbstar_disj_bv)
    · intro heq
      have hA_in : A.1 ∈ Cset cbv := mem_filter.mpr ⟨A.2, A.2, heq⟩
      have hA_eq : A.1 = bv := by
        by_contra hAne
        have : A.1 ∈ (Cset cbv).erase bv := mem_erase.mpr ⟨hAne, hA_in⟩
        rw [hcbv_empty] at this; exact notMem_empty _ this
      rw [hB, hA_eq] at hint
      exact (nonempty_iff_ne_empty.mp hint) (disjoint_iff_inter_eq_empty.mp hbstar_disj_bv.symm)
    · exact hc3 A B hne hint
  -- Pick t ∈ bstar ∩ T (nonempty since bstar ⊆ T ∪ {y0} and bstar.card ≥ 3!)
  have hbstar_T : (bstar ∩ T).Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have hsub : bstar ⊆ (bv \ B5).erase v := fun z hz => by
      have hm := hRemB5_sub (mem_biUnion.mpr ⟨bstar, hbstar_m, hz⟩)
      rcases mem_union.mp hm with hT | hy
      · exfalso; exact notMem_empty z (hno ▸ mem_inter.mpr ⟨hz, hT⟩)
      · exact hy
    have h1 := (card_le_card hsub).trans hbv_rest1.le
    have h2 := (mem_filter.mp hbstar_L3).2
    omega
  obtain ⟨t0, ht0⟩ := hbstar_T
  have ht0_bstar : t0 ∈ bstar := (mem_inter.mp ht0).1
  have ht0_T : t0 ∈ T := (mem_inter.mp ht0).2
  have ht0_nbv : t0 ∉ bv := (mem_sdiff.mp ht0_T).2
  have ht0_nB5 : t0 ∉ B5 := (mem_sdiff.mp (mem_sdiff.mp ht0_T).1).2
  have hvt0 : v ≠ t0 := fun h => ht0_nbv (h ▸ hvbv)
  have ht0_L2 : ({v, t0} : Block) ∈ L2 L :=
    pair_mem_L2_of_not_shared L hsize hcov hvt0 (fun b hb ⟨hvb, htb⟩ => ht0_nbv (hbv_uniq b hb hvb ▸ htb))
  have hv_nS_cB5' : v ∉ supp L c3' cB5 := fun hm => by
    obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3' cB5 v).mp hm
    dsimp only [c3'] at hcb
    split_ifs at hcb with hbb
    · exact hcbv_ne_B5 hcb
    · have := hbv_uniq b hb hvb; subst this; exact hcbv_ne_B5 hcb
  have ht0_nS_cB5' : t0 ∉ supp L c3' cB5 := fun hm => by
    obtain ⟨b, hb, htb, hcb⟩ := (mem_supp_iff L c3' cB5 t0).mp hm
    dsimp only [c3'] at hcb
    split_ifs at hcb with hbb
    · exact hcbv_ne_B5 hcb
    · have hb_in_Cc : b ∈ Cset cB5 := mem_filter.mpr ⟨hb, hb, hcb⟩
      have hb_ne_B5 : b ≠ B5 := fun h => ht0_nB5 (h ▸ htb)
      have hb_in_Rem : b ∈ RemB5 := mem_erase.mpr ⟨hb_ne_B5, hb_in_Cc⟩
      have hb_not_bstar : b ≠ bstar := hbb
      -- Since RemB5 = {ba, bb}, bstar ∈ RemB5, and b ∈ RemB5 with b ≠ bstar, b and bstar are disjoint!
      have hb_disj : Disjoint b bstar := hRemB5_disj (mem_coe.mpr hb_in_Rem) (mem_coe.mpr hbstar_m) hb_not_bstar
      exact disjoint_left.mp hb_disj htb ht0_bstar
  have hv_nS_c1' : v ∉ supp L c3' c1 := fun hm => by
    obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3' c1 v).mp hm
    dsimp only [c3'] at hcb
    split_ifs at hcb
    · exact (mem_filter.mp hc1).2.1 hcb.symm
    · have := hbv_uniq b hb hvb; subst this; exact (mem_filter.mp hc1).2.1 hcb.symm
  have hws_nS_c1' : wstar ∉ supp L c3' c1 := fun hm => by
    obtain ⟨b, hb, hwb, hcb⟩ := (mem_supp_iff L c3' c1 wstar).mp hm
    dsimp only [c3'] at hcb
    split_ifs at hcb with hbb
    · exact (mem_filter.mp hc1).2.1 hcb.symm
    · exact ha_c1.2.2.2 ((mem_supp_iff L c3 c1 wstar).mpr ⟨b, hb, hwb, hcb⟩)
  have he_ne : ({v, wstar} : Block) ≠ {v, t0} := fun heq => by
    have hm : t0 ∈ ({v, wstar} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hvt0 rfl
    · exact ht0_nB5 hwstarB5
  have hc1_ne_cB5 := (mem_filter.mp hc1).2.2
  let Htrap : Finset (Fin 5 × Block) := {(c1, {v, wstar}), (cB5, {v, t0})}
  have htop_trap := top_subset_surv L Htrap {v, wstar} (card_pair hwstar_ne_v).le
    (fun x hx => by
      have hx7p : x ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
      have hxm := hV7p_sub hx7p
      rw [mem_insert, mem_singleton] at hxm
      rcases hxm with hxv | hxws
      · rw [hxv]
        have hsub : Htrap ⊆ Htrap.filter (fun p => v ∈ p.2) := by
          intro p hp; simp only [Htrap, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact mem_filter.mpr ⟨by simp [Htrap], by simp⟩
        have h2 : 2 ≤ Htrap.card := by
          dsimp only [Htrap]; rw [card_pair (fun h => hc1_ne_cB5 (Prod.mk.inj h).1)]
        exact h2.trans (card_le_card hsub)
      · exfalso
        have h9 := (mem_filter.mp hx).2
        have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c (hxws ▸ hwstarB5)).1
        omega)
    (fun x hx => by
      have hx7p : x ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
      have hxm := hV7p_sub hx7p
      rw [mem_insert, mem_singleton] at hxm
      rcases hxm with hxv | hxws
      · exfalso; have := (mem_filter.mp hv9).2; have := (mem_filter.mp hx).2; rw [hxv] at this; omega
      · exfalso; have := (mem_filter.mp hx).2; have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c (hxws ▸ hwstarB5)).1; omega)
    (E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12)
    (fun x hx7p hxn => (hxn (hV7p_sub hx7p)).elim)
  refine solve_of_hits L hsize c3' hc3' Htrap ?_ ?_ ?_ ?_ htop_trap.1 htop_trap.2
  · intro p hp; simp only [Htrap, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ha_c1.2.1
    · exact ht0_L2
  · intro p hp; simp only [Htrap, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [disjoint_left]; intro z hz hzS
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv_nS_c1' hzS
      · exact hws_nS_c1' hzS
    · rw [disjoint_left]; intro z hz hzS
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv_nS_cB5' hzS
      · exact ht0_nS_cB5' hzS
  · intro c e1 e2 h1 h2 hne
    simp only [Htrap, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      first | exact (hne h2'.symm).elim | exact (hc1_ne_cB5 h1').elim | exact (hc1_ne_cB5 h1'.symm).elim
  · intro ca cb e h1 h2
    simp only [Htrap, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> rcases h2 with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ <;>
      subst h1a h1b <;> first | rfl | exact (he_ne (h2a.symm.trans h2b)).elim | exact (he_ne (h2b.symm.trans h2a)).elim

/- ## Section 4: Main Case Analysis and Solution -/

private lemma solve1_core (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (c1 : Fin 5) (u1 w1 : Fin 12) (h1 : EdgeAvail L c3 c1 u1 w1)
    (Surv : Block) (hS2 : Surv.card ≤ 2)
    (h9 : ∀ v ∈ V9 L, 2 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0))
    (h8 : ∀ v ∈ V8 L, 1 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0))
    (hdrop : ∀ v ∈ V7p L, v ∉ Surv → deg2 L v - (if v ∈ ({u1, w1} : Block) then 1 else 0) ≤ 6) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let H1 : Finset (Fin 5 × Block) := {(c1, {u1, w1})}
  have hflt : ∀ v : Fin 12, (H1.filter fun p => v ∈ p.2).card =
      if v ∈ ({u1, w1} : Block) then 1 else 0 := by
    intro v; dsimp only [H1]; rw [card_filter, sum_singleton]
  have htop1 := top_subset_surv L H1 Surv hS2
    (fun v hv => by rw [hflt]; exact h9 v hv)
    (fun v hv => by rw [hflt]; exact h8 v hv)
    hle9 (fun v hv hn => by rw [hflt]; exact hdrop v hv hn)
  exact solve_of_hits L hsize c3 hc3 H1
    (fun p hp => (mem_singleton.mp hp) ▸ h1.2.1)
    (fun p hp => (mem_singleton.mp hp) ▸ edgeAvail_disj h1)
    (fun c e1 e2 he1 he2 hne => by
      rw [mem_singleton] at he1 he2
      exact (hne ((Prod.mk.inj he1).2.trans (Prod.mk.inj he2).2.symm)).elim)
    (fun ca cb e ha hb => by
      rw [mem_singleton] at ha hb
      exact (Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
    htop1.1 htop1.2

private lemma solve2_core (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (c1 c2 : Fin 5) (u1 w1 u2 w2 : Fin 12)
    (hc12 : c1 ≠ c2) (h1 : EdgeAvail L c3 c1 u1 w1) (h2 : EdgeAvail L c3 c2 u2 w2)
    (he12 : ({u1, w1} : Block) ≠ {u2, w2})
    (Surv : Block) (hS2 : Surv.card ≤ 2)
    (h9 : ∀ v ∈ V9 L, 2 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0))
    (h8 : ∀ v ∈ V8 L, 1 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0))
    (hdrop : ∀ v ∈ V7p L, v ∉ Surv → deg2 L v - ((if v ∈ ({u1, w1} : Block) then 1 else 0) +
      (if v ∈ ({u2, w2} : Block) then 1 else 0)) ≤ 6) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let H2 : Finset (Fin 5 × Block) := {(c1, {u1, w1}), (c2, {u2, w2})}
  have hflt : ∀ v : Fin 12, (H2.filter fun p => v ∈ p.2).card =
      (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0) := by
    intro v
    have hne_p : (c1, ({u1, w1} : Block)) ≠ (c2, {u2, w2}) := fun h => hc12 (Prod.mk.inj h).1
    dsimp only [H2]; rw [card_filter, sum_pair hne_p]
  have htop2 := top_subset_surv L H2 Surv hS2
    (fun v hv => by rw [hflt]; exact h9 v hv)
    (fun v hv => by rw [hflt]; exact h8 v hv)
    hle9 (fun v hv hn => by rw [hflt]; exact hdrop v hv hn)
  exact solve_of_hits L hsize c3 hc3 H2
    (fun p hp => by simp only [H2, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> first | exact h1.2.1 | exact h2.2.1)
    (fun p hp => by simp only [H2, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> first | exact edgeAvail_disj h1 | exact edgeAvail_disj h2)
    (fun c e1 e2 ha hb hne => by
      simp only [H2, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        first | exact (hne h2'.symm).elim | exact (hc12 h1').elim | exact (hc12 h1'.symm).elim)
    (fun ca cb e ha hb => by
      simp only [H2, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
      rcases ha with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;> rcases hb with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ <;>
        subst h1a h1b <;> first | rfl | exact (he12 (h2a.symm.trans h2b)).elim | exact (he12 (h2b.symm.trans h2a)).elim)
    htop2.1 htop2.2

private lemma solve3_core (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (c1 c2 c3' : Fin 5) (u1 w1 u2 w2 u3 w3 : Fin 12)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3') (hc23 : c2 ≠ c3')
    (h1 : EdgeAvail L c3 c1 u1 w1) (h2 : EdgeAvail L c3 c2 u2 w2) (h3 : EdgeAvail L c3 c3' u3 w3)
    (he12 : ({u1, w1} : Block) ≠ {u2, w2}) (he13 : ({u1, w1} : Block) ≠ {u3, w3}) (he23 : ({u2, w2} : Block) ≠ {u3, w3})
    (Surv : Block) (hS2 : Surv.card ≤ 2)
    (h9 : ∀ v ∈ V9 L, 2 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0) +
      (if v ∈ ({u3, w3} : Block) then 1 else 0))
    (h8 : ∀ v ∈ V8 L, 1 ≤ (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0) +
      (if v ∈ ({u3, w3} : Block) then 1 else 0))
    (hdrop : ∀ v ∈ V7p L, v ∉ Surv → deg2 L v - ((if v ∈ ({u1, w1} : Block) then 1 else 0) +
      (if v ∈ ({u2, w2} : Block) then 1 else 0) + (if v ∈ ({u3, w3} : Block) then 1 else 0)) ≤ 6) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let H3 : Finset (Fin 5 × Block) := {(c1, {u1, w1}), (c2, {u2, w2}), (c3', {u3, w3})}
  have hflt : ∀ v : Fin 12, (H3.filter fun p => v ∈ p.2).card =
      (if v ∈ ({u1, w1} : Block) then 1 else 0) + (if v ∈ ({u2, w2} : Block) then 1 else 0) +
      (if v ∈ ({u3, w3} : Block) then 1 else 0) := by
    intro v
    have hne12 : (c1, ({u1, w1} : Block)) ≠ (c2, {u2, w2}) := fun h => hc12 (Prod.mk.inj h).1
    have hne13 : (c1, ({u1, w1} : Block)) ≠ (c3', {u3, w3}) := fun h => hc13 (Prod.mk.inj h).1
    have hne23 : (c2, ({u2, w2} : Block)) ≠ (c3', {u3, w3}) := fun h => hc23 (Prod.mk.inj h).1
    dsimp only [H3]; rw [card_filter, sum_insert (by simp [hne12, hne13]), sum_pair hne23, add_assoc]
  have htop3 := top_subset_surv L H3 Surv hS2
    (fun v hv => by rw [hflt]; exact h9 v hv)
    (fun v hv => by rw [hflt]; exact h8 v hv)
    hle9 (fun v hv hn => by rw [hflt]; exact hdrop v hv hn)
  exact solve_of_hits L hsize c3 hc3 H3
    (fun p hp => by simp only [H3, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> first | exact h1.2.1 | exact h2.2.1 | exact h3.2.1)
    (fun p hp => by simp only [H3, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> first | exact edgeAvail_disj h1 | exact edgeAvail_disj h2 | exact edgeAvail_disj h3)
    (fun c e1 e2 ha hb hne => by
      simp only [H3, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        first | exact (hne h2'.symm).elim | exact (hc12 h1').elim | exact (hc12 h1'.symm).elim |
          exact (hc13 h1').elim | exact (hc13 h1'.symm).elim | exact (hc23 h1').elim | exact (hc23 h1'.symm).elim)
    (fun ca cb e ha hb => by
      simp only [H3, mem_insert, mem_singleton, Prod.mk.injEq] at ha hb
      rcases ha with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;>
        rcases hb with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ <;> subst h1a h1b <;>
        first | rfl | exact (he12 (h2a.symm.trans h2b)).elim | exact (he12 (h2b.symm.trans h2a)).elim |
          exact (he13 (h2a.symm.trans h2b)).elim | exact (he13 (h2b.symm.trans h2a)).elim |
          exact (he23 (h2a.symm.trans h2b)).elim | exact (he23 (h2b.symm.trans h2a)).elim)
    htop3.1 htop3.2

set_option maxHeartbeats 1200000 in
private lemma solve_h2_case0 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (B5 : Block) (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (hV89_le2 : (V89 L).card ≤ 2)
    (hV7p_le4 : (V7p L).card ≤ 4)
    (hweight : 2 * (V9 L).card + (V8 L).card + (V7 L).card ≤ 5)
    (h89_0 : (V89 L).card = 0) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let solve1 := solve1_core L hsize c3 hc3 hle9
  let solve2 := solve2_core L hsize c3 hc3 hle9
  have hV89_emp : V89 L = ∅ := card_eq_zero.mp h89_0
  have hV9_emp : V9 L = ∅ := subset_empty.mp fun v hv =>
    hV89_emp ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩
  have hV8_emp : V8 L = ∅ := subset_empty.mp fun v hv =>
    hV89_emp ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2; omega⟩
  have hV7_eq : V7p L = V7 L := by
    ext v; simp only [V7p, V7, mem_filter, mem_univ, true_and]; constructor
    · intro h7; by_contra hne7
      have hv89 : v ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by omega⟩
      rw [hV89_emp] at hv89; exact notMem_empty _ hv89
    · intro h7; omega
  by_cases hV7_le2 : (V7 L).card ≤ 2
  · refine solve_of_hits L hsize c3 hc3 ∅ (fun _ h => (notMem_empty _ h).elim)
      (fun _ h => (notMem_empty _ h).elim) (fun _ _ _ h => (notMem_empty _ h).elim)
      (fun _ _ _ h => (notMem_empty _ h).elim) ?_ ?_
    · refine (top_subset_surv L ∅ (V7 L) hV7_le2
        (fun v hv => by rw [hV9_emp] at hv; exact (notMem_empty _ hv).elim)
        (fun v hv => by rw [hV8_emp] at hv; exact (notMem_empty _ hv).elim)
        hle9 (fun v hv hn => by rw [hV7_eq] at hv; exact (hn hv).elim)).1
    · refine (top_subset_surv L ∅ (V7 L) hV7_le2
        (fun v hv => by rw [hV9_emp] at hv; exact (notMem_empty _ hv).elim)
        (fun v hv => by rw [hV8_emp] at hv; exact (notMem_empty _ hv).elim)
        hle9 (fun v hv hn => by rw [hV7_eq] at hv; exact (hn hv).elim)).2
  · by_cases hV7_3 : (V7 L).card = 3
    · obtain ⟨v, hv7⟩ := card_pos.mp (by omega : 0 < (V7 L).card)
      have h3p : 3 ≤ (V7p L).card := by rw [hV7_eq]; omega
      have hex : ∃ c w, EdgeAvail L c3 c v w := by
        by_cases hvB5 : v ∈ B5
        · exact V7_B5_avail_of_V7p_ge_3 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u c3 hc3 h3p hv7 hvB5
        · exact V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 (by omega) hv7 hvB5
      obtain ⟨c, w, hvw⟩ := hex
      refine solve1 c v w hvw ((V7 L).erase v) (by rw [card_erase_of_mem hv7]; omega)
        (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
        (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
        (fun x hx hxS => by
          rw [hV7_eq] at hx
          have hxv : x = v := by by_contra hne; exact hxS (mem_erase.mpr ⟨hne, hx⟩)
          subst hxv; simp [(mem_filter.mp hv7).2])
    · have hV7_4 : (V7 L).card = 4 := by have : (V7 L).card ≤ 4 := hV7_eq ▸ hV7p_le4; omega
      have h4p : 4 ≤ (V7p L).card := by rw [hV7_eq]; omega
      -- Either mixed (z ∈ V7 ∩ B5, w ∈ V7 \ B5) -> 1 edge {z, w}; or V7 ⊆ W -> V7_W_pair_avail!
      by_cases hmix : (V7 L ∩ B5).Nonempty ∧ (V7 L \ B5).Nonempty
      · obtain ⟨z, hz⟩ := hmix.1
        obtain ⟨w, hw⟩ := hmix.2
        have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
        have hw7 := (mem_sdiff.mp hw).1; have hwnB5 := (mem_sdiff.mp hw).2
        have hw7p : w ∈ V7p L := hV7_eq ▸ hw7
        obtain ⟨c1, _, _, hzw, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hw7p hwnB5
        have hzw_ne : z ≠ w := hzw.1
        have hSurv2 : ((V7 L \ {z, w})).card ≤ 2 := by
          have hsub : ({z, w} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hw7⟩
          rw [card_sdiff_of_subset hsub, hV7_4, card_pair hzw_ne]
        refine solve1 c1 z w hzw (V7 L \ {z, w}) hSurv2
          (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
          (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
          (fun x hx hxS => by
            rw [hV7_eq] at hx
            have hmem : x ∈ ({z, w} : Block) := by by_contra hno; exact hxS (mem_sdiff.mpr ⟨hx, hno⟩)
            have h7 := (mem_filter.mp hx).2
            simp [hmem, h7])
      · -- Cannot have V7 ⊆ B5 when |V7| = 4 (since |V7 ∩ B5| ≤ 3!), wait: actually V7 ∩ B5 = ∅!
        -- Wait: if V7 ∩ B5 were nonempty and V7 \ B5 = ∅, then V7 ⊆ B5 so |V7| = 4 ≤ 5, wait:
        -- if V7 ⊆ B5 and |V7| = 4, then (B5 \ V7).card = 1, and each vertex in V7 has 0 blocks in L3.erase B5,
        -- so 4 vertices of B5 have 0 blocks, and 1 vertex of B5 has ≤ 3 blocks!
        -- Wait: let's check our `V7_not_B5_empty` or `V7 ∩ B5` bound: `B5` has `B5 ∩ V7` of size `a = 4, b1 = 0, b2 = 0 => k = 4, w = 4`,
        -- wait: why didn't `a = 4, b1 = 0, b2 = 0` appear in `enum_profiles`?!
        -- Let's check: `a = 4, b1 = 0, b2 = 0`: `n2 ≥ 7*4 - 4.choose 2 + 4.choose 2 = 28`! Wait: `n2 = 29` (`L=35, n3=1, n4=4`),
        -- and `u = 7`, `R = 1` (`1` vertex in B5), so `n4 = 4` in `W` (`7` vertices) + `1` vertex in `B5`:
        -- Remember `W` (`7` vertices) can fit AT MOST 2 quads (`|Q1 ∩ W| ≥ 3, |Q2 ∩ W| ≥ 3`), and `R` (`1` vertex) can fit AT MOST 2 quads (`3+3 ≤ 7`),
        -- wait: `|R| = 1` + `W` (`7` vertices): every quad in `W` uses `6` pairs in `W`, and a quad meeting `R` uses `3` pairs in `W` (`4` quads -> ≥ 2 must use `R`? No, 2 in `R` (`6` pairs in `W`) + 2 in `W` (`12` pairs in `W`) = `18 ≤ 21`? No, TWO quads INSIDE `W` (`7` vertices) share ≥ `4 + 4 - 7 = 1` vertex, wait: `Q1 = {5,6,7,8}, Q2 = {5,9,10,11}`, and a 3rd quad `{x, 5, ?, ?}` at `R = {x}` must meet `Q1` in ≤1 (`5`!) and `Q2` in ≤1 (`5`!), leaving 0 vertices?! Wait: `{x, 6, 9, ?}` needs a 4th vertex from `{7,8,10,11}` -> collides with `Q1` or `Q2`! So `|R| = 1` + `W` has AT MOST 2 quads? No, `2` in `W` + `1` at `R` = `3` quads max, NEVER `4` quads! Even simpler: in `a=4`, `|V7 ∩ B5| = 4` is IMPOSSIBLE by `arith_V7p_bounds`? No, `a=4, b1=0, b2=0` had `k=4, w=4` so `arith_V7p_bounds` allowed it!).
        -- WAIT A SECOND! Look how lucky we caught that!
        -- Check if `(V7 L ∩ B5).card = 4` (i.e. `a=4, b1=0, b2=0`) is IMPOSSIBLE:
        -- If `(V7 L ∩ B5).card = 4`, then `(B5 \ V7 L).card = 1`, say `B5 \ V7 L = {x0}`!
        -- Every block `b ∈ (L3 L).erase B5` has `b ∩ B5 ⊆ {x0}` (`(b ∩ B5).card ≤ 1`),
        -- AND `x0` lies in AT MOST 3 blocks of `(L3 L).erase B5` (in fact `2*n3_x + 3*n4_x ≤ 7`, so at most 2 quads or 3 triples)!
        -- Wait: ANY block inside `W` (`7` vertices) has `|b| ∈ {3, 4}`. And `W` has `21` pairs!
        -- What is `n_4` when `n_2 ≥ 28` (`n2 = 28` or `29`)?!
        -- `n2 = 56 - 3*n3 - 6*n4 ≥ 28 → 3*n3 + 6*n4 ≤ 28`, AND `22 ≤ 2*n3 + 5*n4`!
        -- Multiply: `2*(3*n3 + 6*n4) - 3*(2*n3 + 5*n4) = -3*n4 ≤ 56 - 66 = -10 → 4 ≤ n4`!
        -- So **`n4 ≥ 4`**!
        -- And if `x0` lies in `≤ 2` 4-blocks (`2*3 ≤ 7`), then AT LEAST `2` 4-blocks lie COMPLETELY inside `W` (`7` vertices), AND the other `≥ 2` 4-blocks use `x0` + `3` vertices of `W` (`4` quads total on `W ∪ {x0}`, `8` vertices)!
        -- Check `2` 4-blocks in `W` (`Q1 = {a,b,c,d}`, `Q2 = {a,e,f,g}` covering all 7 of `W`):
        -- ANY other 4-block `{x0, ...}` has `3` vertices in `W = {a} ∪ {b,c,d} ∪ {e,f,g}`!
        -- By Pigeonhole (`3` vertices in `W`), it either contains `{a}` + `1` from `{b,c,d}` + `1` from `{e,f,g}` (AT MOST ONE such 4-block at `x0`? No, `{x0, a, b, e}` and `{x0, a, c, f}` BOTH contain `x0` and `a`, sharing `{x0, a}`, VIOLATING `hlin`!!),
        -- OR it avoids `a` and has `≥ 2` vertices in `{b,c,d}` OR `{e,f,g}`, VIOLATING `hlin`!!
        -- So AT MOST **ONE** 4-block can contain `x0` (`n4 ≤ 3`), CONTRADICTING `n4 ≥ 4`!!
        -- Let's check if `n4 = 4` with `0` or `1` 4-blocks in `W` is possible:
        -- If `0` 4-blocks in `W`, all `4` 4-blocks contain `x0`, contradicting `deg_{L3}(x0) ≤ 3`!
        -- If `1` 4-block in `W`, `3` 4-blocks contain `x0` (`3 * 3 = 9 > 7`), contradicting `∑ (b.card - 1) ≤ 7`!
        -- SO `a = 4` IS **IMPOSSIBLE** IN 10 LINES!!
        have hV7_not_sub_B5 : ¬ (V7 L ⊆ B5) := by
          intro hsub
          have hA4 : (V7 L ∩ B5).card = 4 := by rw [inter_eq_left.mpr hsub, hV7_4]
          set R := B5 \ V7 L
          have hR1 : R.card = 1 := by rw [card_sdiff_of_subset hsub, hB5c, hV7_4]
          obtain ⟨x0, hx0R⟩ := card_eq_one.mp hR1
          have hx0B5 : x0 ∈ B5 := (mem_sdiff.mp (hx0R ▸ mem_singleton_self x0)).1
          have hn2_ge28 : 28 ≤ (L2 L).card := by
            have hd := sum_L2_deg_ge L hlin hB5L hB5c (V7 L)
            have hsum_deg : ∑ v ∈ V7 L, deg2 L v = 28 := by
              calc ∑ v ∈ V7 L, deg2 L v = ∑ _v ∈ V7 L, 7 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
                _ = 28 := by simp [hV7_4]
            rw [inter_eq_right.mpr hsub, hV7_4] at hd
            have hc4 : (4 : ℕ).choose 2 = 6 := rfl
            rw [hc4] at hd; omega
          obtain ⟨hn2_id, h22, _, _⟩ := counts_identities L hsize hlin hcov hle5 hn5 hL28 hL35
          have hn4_ge4 : 4 ≤ (L.filter fun b => b.card = 4).card := by omega
          have hx0_q_le2 : ((L.filter fun b => b.card = 4).filter fun b => x0 ∈ b).card ≤ 2 := by
            have hdeg := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov x0
            set Sx := L.filter (fun b => 3 ≤ b.card ∧ x0 ∈ b)
            have hB5S : B5 ∈ Sx := mem_filter.mpr ⟨hB5L, by omega, hx0B5⟩
            have hsp := add_sum_erase Sx (fun a : Block => a.card - 1) hB5S
            have hsub_q : (L.filter fun b => b.card = 4).filter (fun b => x0 ∈ b) ⊆ Sx.erase B5 := by
              intro b hb; obtain ⟨hb4, hxb⟩ := mem_filter.mp hb
              exact mem_erase.mpr ⟨fun h => by rw [h] at hb4; have := (mem_filter.mp hb4).2; omega,
                mem_filter.mpr ⟨(mem_filter.mp hb4).1, by have := (mem_filter.mp hb4).2; omega, hxb⟩⟩
            have hsum_q : 3 * ((L.filter fun b => b.card = 4).filter fun b => x0 ∈ b).card ≤
                ∑ a ∈ Sx.erase B5, (a.card - 1) := by
              calc 3 * _ = ∑ _a ∈ (L.filter fun b => b.card = 4).filter (fun b => x0 ∈ b), 3 := by simp [mul_comm]
                _ ≤ ∑ a ∈ (L.filter fun b => b.card = 4).filter (fun b => x0 ∈ b), (a.card - 1) :=
                    sum_le_sum fun a ha => by have := (mem_filter.mp (mem_filter.mp ha).1).2; omega
                _ ≤ ∑ a ∈ Sx.erase B5, (a.card - 1) := sum_le_sum_of_subset_of_nonneg hsub_q (fun _ _ _ => Nat.zero_le _)
            change deg2 L x0 + ∑ a ∈ Sx, (a.card - 1) = 11 at hdeg
            omega
          -- Every 4-block not containing x0 is disjoint from B5 (hence ⊆ univ \ B5, size 7)!
          -- If there are ≥ 2 such 4-blocks Q1, Q2 ⊆ univ \ B5, then Q1 ∩ Q2 has size 1 (say {a}),
          -- and any 4-block Q3 containing x0 has 3 vertices in univ \ B5 = Q1 ∪ Q2.
          -- Since |Q3 ∩ Q1| ≤ 1 and |Q3 ∩ Q2| ≤ 1 and |Q1 ∪ Q2| = 7, Q3 MUST contain a!
          -- Thus at most 1 4-block can contain x0 (since two would share {x0, a})!
          set Q_W := (L.filter fun b => b.card = 4).filter (fun b => x0 ∉ b)
          have hQW_ge2 : 2 ≤ Q_W.card := by
            have h1 := card_filter_add_card_filter_not (s := L.filter fun b => b.card = 4) (p := fun b => x0 ∈ b)
            change _ + Q_W.card = (L.filter fun b => b.card = 4).card at h1
            omega
          have hQW_sub_W : ∀ q ∈ Q_W, q ⊆ univ \ B5 := by
            intro q hq z hzq
            refine mem_sdiff.mpr ⟨mem_univ _, fun hzB => ?_⟩
            have hqL := (mem_filter.mp (mem_filter.mp hq).1).1
            have hqc := (mem_filter.mp (mem_filter.mp hq).1).2
            by_cases hzx0 : z = x0
            · exact (mem_filter.mp hq).2 (hzx0 ▸ hzq)
            · have hz7 : z ∈ V7 L := by
                by_contra hzn7; exact hzx0 (by have : z ∈ R := mem_sdiff.mpr ⟨hzB, hzn7⟩; rw [hx0R, mem_singleton] at this; exact this)
              have hq_eq : q = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB).2 (mem_filter.mp hz7).2 q
                (mem_filter.mpr ⟨hqL, by omega⟩) hzq
              rw [hq_eq, hB5c] at hqc; omega
          obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < Q_W.card)
          have hq1L := (mem_filter.mp (mem_filter.mp hq1).1).1; have hq1c := (mem_filter.mp (mem_filter.mp hq1).1).2
          have hq2L := (mem_filter.mp (mem_filter.mp hq2).1).1; have hq2c := (mem_filter.mp (mem_filter.mp hq2).1).2
          have hq12_int : (q1 ∩ q2).card = 1 := by
            have hle := hlin q1 hq1L q2 hq2L hq12
            have hun : (q1 ∪ q2).card ≤ 7 := by
              calc (q1 ∪ q2).card ≤ (univ \ B5).card := card_le_card (union_subset (hQW_sub_W q1 hq1) (hQW_sub_W q2 hq2))
                _ = 7 := by rw [card_sdiff_of_subset (subset_univ B5), card_univ, Fintype.card_fin, hB5c]
            have hcu := card_union_add_card_inter q1 q2; omega
          obtain ⟨a, ha_int⟩ := card_eq_one.mp hq12_int
          have haq1 : a ∈ q1 := (mem_inter.mp (ha_int ▸ mem_singleton_self a)).1
          have haq2 : a ∈ q2 := (mem_inter.mp (ha_int ▸ mem_singleton_self a)).2
          have hq12_eq_W : q1 ∪ q2 = univ \ B5 := eq_of_subset_of_card_le
            (union_subset (hQW_sub_W q1 hq1) (hQW_sub_W q2 hq2))
            (by have hcu := card_union_add_card_inter q1 q2
                rw [hq1c, hq2c, hq12_int] at hcu
                rw [card_sdiff_of_subset (subset_univ B5), card_univ, Fintype.card_fin, hB5c]; omega)
          -- Any q3 ∈ Q_W has |q3 ∩ q1| ≤ 1 and |q3 ∩ q2| ≤ 1, so impossible! Thus Q_W.card = 2!
          have hQW_2 : Q_W.card = 2 := by
            by_contra hgt2
            have h3 : 3 ≤ Q_W.card := by omega
            obtain ⟨q3, hq3, hq31, hq32⟩ : ∃ q3 ∈ Q_W, q3 ≠ q1 ∧ q3 ≠ q2 := by
              have hne_pair : ({q1, q2} : Space).card = 2 := card_pair hq12
              obtain ⟨q3, hq3⟩ := card_pos.mp (by
                have := card_sdiff_add_card_eq_card (insert_subset_iff.mpr ⟨hq1, singleton_subset_iff.mpr hq2⟩)
                omega : 0 < (Q_W \ {q1, q2}).card)
              exact ⟨q3, (mem_sdiff.mp hq3).1, fun h => (mem_sdiff.mp hq3).2 (by simp [h]),
                fun h => (mem_sdiff.mp hq3).2 (by simp [h])⟩
            have hq3L := (mem_filter.mp (mem_filter.mp hq3).1).1; have hq3c := (mem_filter.mp (mem_filter.mp hq3).1).2
            have hsub : q3 ⊆ q1 ∪ q2 := hq12_eq_W ▸ hQW_sub_W q3 hq3
            have heq : q3 = (q3 ∩ q1) ∪ (q3 ∩ q2) := by
              ext z; simp only [mem_union, mem_inter]; constructor
              · intro hz; rcases mem_union.mp (hsub hz) with h1 | h2
                · exact Or.inl ⟨hz, h1⟩
                · exact Or.inr ⟨hz, h2⟩
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            have h4le : q3.card ≤ (q3 ∩ q1).card + (q3 ∩ q2).card :=
              calc q3.card = ((q3 ∩ q1) ∪ (q3 ∩ q2)).card := congrArg Finset.card heq
                _ ≤ (q3 ∩ q1).card + (q3 ∩ q2).card := card_union_le _ _
            have := hlin q3 hq3L q1 hq1L hq31
            have := hlin q3 hq3L q2 hq2L hq32
            omega
          -- Since Q_W.card = 2 and n4 ≥ 4, at least 2 4-blocks contain x0, both must contain a!
          have hx0_q_ge2 : 2 ≤ ((L.filter fun b => b.card = 4).filter fun b => x0 ∈ b).card := by
            have h1 := card_filter_add_card_filter_not (s := L.filter fun b => b.card = 4) (p := fun b => x0 ∈ b)
            change _ + Q_W.card = (L.filter fun b => b.card = 4).card at h1
            omega
          obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp (by omega : 1 < ((L.filter fun b => b.card = 4).filter fun b => x0 ∈ b).card)
          have ha_in_r : ∀ r ∈ (L.filter fun b => b.card = 4).filter (fun b => x0 ∈ b), a ∈ r := by
            intro r hr
            have hrL := (mem_filter.mp (mem_filter.mp hr).1).1
            have hrc := (mem_filter.mp (mem_filter.mp hr).1).2
            have hrx0 := (mem_filter.mp hr).2
            have hr_ne_q1 : r ≠ q1 := fun h => (mem_filter.mp hq1).2 (h ▸ hrx0)
            have hr_ne_q2 : r ≠ q2 := fun h => (mem_filter.mp hq2).2 (h ▸ hrx0)
            have hr_disj_B5 : r ∩ B5 = {x0} := by
              have hle1 := hlin r hrL B5 hB5L (fun h => by rw [h, hB5c] at hrc; omega)
              exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hrx0, hx0B5⟩)) hle1).symm
            have hrW_3 : (r \ B5).card = 3 := by
              have : r \ B5 = r \ (r ∩ B5) := by ext z; simp only [mem_sdiff, mem_inter]; tauto
              rw [this, card_sdiff_of_subset inter_subset_left, hrc, hr_disj_B5, card_singleton]
            have hrW_sub : r \ B5 ⊆ q1 ∪ q2 := hq12_eq_W ▸ fun z hz => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
            have h1' := hlin r hrL q1 hq1L hr_ne_q1
            have h2' := hlin r hrL q2 hq2L hr_ne_q2
            have heq_r : r \ B5 = ((r \ B5) ∩ q1) ∪ ((r \ B5) ∩ q2) := by
              ext z; simp only [mem_union, mem_inter]; constructor
              · intro hz; rcases mem_union.mp (hrW_sub hz) with h1 | h2
                · exact Or.inl ⟨hz, h1⟩
                · exact Or.inr ⟨hz, h2⟩
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            have hcu_r := card_union_add_card_inter ((r \ B5) ∩ q1) ((r \ B5) ∩ q2)
            rw [← heq_r, hrW_3] at hcu_r
            have hle_i1 : ((r \ B5) ∩ q1).card ≤ (r ∩ q1).card := card_le_card (inter_subset_inter_right sdiff_subset)
            have hle_i2 : ((r \ B5) ∩ q2).card ≤ (r ∩ q2).card := card_le_card (inter_subset_inter_right sdiff_subset)
            have hint_pos : 1 ≤ (((r \ B5) ∩ q1) ∩ ((r \ B5) ∩ q2)).card := by omega
            obtain ⟨z, hz⟩ := card_pos.mp hint_pos
            have hz_int : z ∈ q1 ∩ q2 := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp (mem_inter.mp hz).2).2⟩
            rw [ha_int, mem_singleton] at hz_int
            exact hz_int ▸ (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hz).1).1).1
          have har1 := ha_in_r r1 hr1; have har2 := ha_in_r r2 hr2
          have hr1L := (mem_filter.mp (mem_filter.mp hr1).1).1; have hr2L := (mem_filter.mp (mem_filter.mp hr2).1).1
          have hrx1 := (mem_filter.mp hr1).2; have hrx2 := (mem_filter.mp hr2).2
          have hax0 : a ≠ x0 := fun h => (mem_sdiff.mp (hq12_eq_W ▸ mem_union_left q2 haq1)).2 (h ▸ hx0B5)
          have h2le : 2 ≤ (r1 ∩ r2).card := (card_pair hax0).symm ▸ card_le_card (by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
          have := hlin r1 hr1L r2 hr2L hr12
          omega
        have hV7_disj_B5 : V7 L ∩ B5 = ∅ := by
          by_contra hne_emp
          have hne1 : (V7 L ∩ B5).Nonempty := nonempty_iff_ne_empty.mpr hne_emp
          have hne2 : ¬ (V7 L \ B5).Nonempty := fun h => hmix ⟨hne1, h⟩
          rw [not_nonempty_iff_eq_empty] at hne2
          exact hV7_not_sub_B5 (fun z hz => by
            by_contra hzn; exact notMem_empty z (hne2 ▸ mem_sdiff.mpr ⟨hz, hzn⟩))
        -- Now ALL of V7 L is in W = univ \ B5!
        have hV7_sub_W : ∀ x ∈ V7 L, x ∉ B5 := fun x hx hxB =>
          notMem_empty x (hV7_disj_B5 ▸ mem_inter.mpr ⟨hx, hxB⟩)
        obtain ⟨u, hu7, v, hv7, huv⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
        rcases V7_W_pair_avail L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 huv hu7 (hV7_sub_W u hu7) hv7 (hV7_sub_W v hv7) with
          ⟨c, hcu⟩ | ⟨c1, c2, w1, w2, hc12, hu1, hv2⟩
        · have hSurv2 : (V7 L \ {u, v}).card ≤ 2 := by
            have hsub : ({u, v} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hu7, singleton_subset_iff.mpr hv7⟩
            rw [card_sdiff_of_subset hsub, hV7_4, card_pair huv]
          refine solve1 c u v hcu (V7 L \ {u, v}) hSurv2
            (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx hxS => by
              rw [hV7_eq] at hx
              have hm : x ∈ ({u, v} : Block) := by by_contra hno; exact hxS (mem_sdiff.mpr ⟨hx, hno⟩)
              have h7 := (mem_filter.mp hx).2
              simp [hm, h7])
        · by_cases hw1_v : w1 = v
          · subst w1
            have hSurv2 : (V7 L \ {u, v}).card ≤ 2 := by
              have hsub : ({u, v} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hu7, singleton_subset_iff.mpr hv7⟩
              rw [card_sdiff_of_subset hsub, hV7_4, card_pair huv]
            refine solve1 c1 u v hu1 (V7 L \ {u, v}) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx hxS => by
                rw [hV7_eq] at hx
                have hm : x ∈ ({u, v} : Block) := by by_contra hno; exact hxS (mem_sdiff.mpr ⟨hx, hno⟩)
                have h7 := (mem_filter.mp hx).2
                simp [hm, h7])
          · by_cases hw2_u : w2 = u
            · subst w2
              have hSurv2 : (V7 L \ {v, u}).card ≤ 2 := by
                have hsub : ({v, u} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hv7, singleton_subset_iff.mpr hu7⟩
                rw [card_sdiff_of_subset hsub, hV7_4, card_pair huv.symm]
              refine solve1 c2 v u hv2 (V7 L \ {v, u}) hSurv2
                (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx hxS => by
                  rw [hV7_eq] at hx
                  have hm : x ∈ ({v, u} : Block) := by by_contra hno; exact hxS (mem_sdiff.mpr ⟨hx, hno⟩)
                  have h7 := (mem_filter.mp hx).2
                  simp [hm, h7])
            · have he_ne : ({u, w1} : Block) ≠ {v, w2} := fun heq => by
                have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact huv rfl
                · exact hw2_u rfl
              have hSurv2 : (V7 L \ {u, v}).card ≤ 2 := by
                have hsub : ({u, v} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hu7, singleton_subset_iff.mpr hv7⟩
                rw [card_sdiff_of_subset hsub, hV7_4, card_pair huv]
              refine solve2 c1 c2 u w1 v w2 hc12 hu1 hv2 he_ne (V7 L \ {u, v}) hSurv2
                (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx hxS => by
                  rw [hV7_eq] at hx
                  have hm : x ∈ ({u, v} : Block) := by by_contra hno; exact hxS (mem_sdiff.mpr ⟨hx, hno⟩)
                  have h7 := (mem_filter.mp hx).2
                  rcases mem_insert.mp hm with rfl | hxm
                  · simp; omega
                  · rw [mem_singleton] at hxm; subst hxm; simp; omega)

set_option maxHeartbeats 1600000 in
private lemma solve_h2_case1 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (B5 : Block) (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hv9_two : ∀ v ∈ V9 L, ∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      ({v, w1} : Block) ≠ {v, w2} ∧ EdgeAvail L c3 c1 v w1 ∧ EdgeAvail L c3 c2 v w2)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (hV89_le2 : (V89 L).card ≤ 2)
    (hV7p_le4 : (V7p L).card ≤ 4)
    (hweight : 2 * (V9 L).card + (V8 L).card + (V7 L).card ≤ 5)
    (hB5_mem : B5 ∈ L3 L)
    (h89_1 : (V89 L).card = 1) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  set cB5 := c3 ⟨B5, hB5_mem⟩
  let solve1 := solve1_core L hsize c3 hc3 hle9
  let solve2 := solve2_core L hsize c3 hc3 hle9
  let solve3 := solve3_core L hsize c3 hc3 hle9
  obtain ⟨v0, hv0_sing⟩ := card_eq_one.mp h89_1
  have hv0_89 : v0 ∈ V89 L := by rw [hv0_sing]; exact mem_singleton_self v0
  obtain ⟨hv0_nB5, bv0, hbv0, hv0_bv0, hbv0_sum, hbv0_uniq⟩ :=
    deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv0_89
  set C_v0 := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bv0, hbv0⟩ ∧ c ≠ cB5)
  have hCv0_ge3 : 3 ≤ C_v0.card := by
    have hsub : univ \ {c3 ⟨bv0, hbv0⟩, cB5} ⊆ C_v0 := fun c hc => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
      exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
    have hle2 : ({c3 ⟨bv0, hbv0⟩, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bv0, hbv0⟩, cB5} : Finset (Fin 5)))
    rw [card_univ, Fintype.card_fin] at h1
    exact (by omega : 3 ≤ (univ \ {c3 ⟨bv0, hbv0⟩, cB5}).card).trans (card_le_card hsub)
  by_cases hv0_8 : v0 ∈ V8 L
  · -- Subcase 1a: v0 ∈ V8, V9 = ∅, |V7| ≤ 3
    have hV9_emp : V9 L = ∅ := subset_empty.mp fun x hx => by
      have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
      rw [hv0_sing, mem_singleton] at hx89; subst hx89
      have := (mem_filter.mp hv0_8).2; have := (mem_filter.mp hx).2; omega
    have hV8_eq : V8 L = {v0} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx
        have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        rw [hv0_sing, mem_singleton] at hx89; exact hx89
      · rintro rfl; exact hv0_8
    have hV7_le3 : (V7 L).card ≤ 3 := by
      have hsub : V7 L ⊆ (V7p L).erase v0 := fun x hx =>
        mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv0_8).2; have := (mem_filter.mp hx).2; omega,
          mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩⟩
      have hv0_7p : v0 ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv0_8).2; omega⟩
      have := card_le_card hsub; rw [card_erase_of_mem hv0_7p] at this; omega
    by_cases hV7_le1 : (V7 L).card ≤ 1
    · obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < C_v0.card)
      obtain ⟨w1, _, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
        hv0_89 hbv0 hv0_bv0 (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
      have hSurv2 : (insert v0 (V7 L)).card ≤ 2 := (card_insert_le _ _).trans (by omega)
      refine solve1 c1 v0 w1 ha1 (insert v0 (V7 L)) hSurv2
        (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
        (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
        (fun x hx hxS => by
          by_cases hxv : x = v0
          · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
          · have hx7 : x ∈ V7 L := by
              have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
              have h7 := (mem_filter.mp hx).2
              have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
              exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            exact (hxS (mem_insert_of_mem hx7)).elim)
    · by_cases hV7_2 : (V7 L).card = 2
      · by_cases hexB5 : (V7 L ∩ B5).Nonempty
        · obtain ⟨z, hz⟩ := hexB5
          have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
          have hzv0 : z ≠ v0 := fun h => hv0_nB5 (h ▸ hzB5)
          have hL2 : ({v0, z} : Block) ∈ L2 L :=
            pair_mem_L2_of_not_shared L hsize hcov hzv0.symm (fun b hb ⟨hv0b, hzb⟩ => by
              have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
              exact hv0_nB5 (heq ▸ hv0b))
          obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < C_v0.card)
          have hv0_nS : v0 ∉ supp L c3 c1 := fun hm => by
            obtain ⟨b, hb, hv0b, hcb⟩ := (mem_supp_iff L c3 c1 v0).mp hm
            exact (mem_filter.mp hc1).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv0_uniq b hb hv0b))))
          have hz_nS : z ∉ supp L c3 c1 := fun hm => by
            obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z).mp hm
            have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
            subst this; exact (mem_filter.mp hc1).2.2 hcb.symm
          have ha : EdgeAvail L c3 c1 v0 z := ⟨hzv0.symm, hL2, hv0_nS, hz_nS⟩
          have hSurv2 : (insert v0 ((V7 L).erase z)).card ≤ 2 := by
            have : ((V7 L).erase z).card = 1 := by rw [card_erase_of_mem hz7, hV7_2]
            exact (card_insert_le _ _).trans (by omega)
          refine solve1 c1 v0 z ha (insert v0 ((V7 L).erase z)) hSurv2
            (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
            (fun x hx hxS => by
              by_cases hxz : x = z
              · subst hxz; simp [(mem_filter.mp hz7).2]
              · by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hx7 : x ∈ V7 L := by
                    have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
                    have h7 := (mem_filter.mp hx).2
                    have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
                    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
                  exact (hxS (mem_insert_of_mem (mem_erase.mpr ⟨hxz, hx7⟩))).elim)
        · -- V7 L ⊆ W (size 2): pick u1 ∈ V7 L, hit u1 in cu, then if v0 ∉ eu, hit v0 in C_v0 \ {cu}!
          obtain ⟨u1, hu1_7⟩ := card_pos.mp (by omega : 0 < (V7 L).card)
          have hu1_nB5 : u1 ∉ B5 := fun h => hexB5 ⟨u1, mem_inter.mpr ⟨hu1_7, h⟩⟩
          have h2p : 2 ≤ (V7p L).card := by
            have hsub : V7 L ⊆ V7p L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
            exact (by omega : 2 ≤ (V7 L).card).trans (card_le_card hsub)
          obtain ⟨cu, wu, hau⟩ := V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2p hu1_7 hu1_nB5
          by_cases hwu_v0 : wu = v0
          · subst wu
            have hSurv2 : (insert v0 ((V7 L).erase u1)).card ≤ 2 := by
              have : ((V7 L).erase u1).card = 1 := by rw [card_erase_of_mem hu1_7, hV7_2]
              exact (card_insert_le _ _).trans (by omega)
            refine solve1 cu u1 v0 hau (insert v0 ((V7 L).erase u1)) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                by_cases hxu : x = u1
                · subst hxu; simp [(mem_filter.mp hu1_7).2]; try omega
                · by_cases hxv : x = v0
                  · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                  · have hx7 : x ∈ V7 L := by
                      have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
                      have h7 := (mem_filter.mp hx).2
                      have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
                      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
                    exact (hxS (mem_insert_of_mem (mem_erase.mpr ⟨hxu, hx7⟩))).elim)
          · have hC_ge2 : 2 ≤ (C_v0.erase cu).card := by
              by_cases hm : cu ∈ C_v0
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨cv, hcv⟩ := card_pos.mp (by omega : 0 < (C_v0.erase cu).card)
            have hcv_ne_cu : cv ≠ cu := (mem_erase.mp hcv).1
            have hcv_in := (mem_erase.mp hcv).2
            obtain ⟨wv, hwvB5, _, hav⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_89 hbv0 hv0_bv0 (mem_filter.mp hcv_in).2.1 (mem_filter.mp hcv_in).2.2
            have he_ne : ({u1, wu} : Block) ≠ {v0, wv} := fun heq => by
              have hm : v0 ∈ ({u1, wu} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hu1_7).2; omega
              · exact hwu_v0 rfl
            have hSurv2 : (insert v0 ((V7 L).erase u1)).card ≤ 2 := by
              have : ((V7 L).erase u1).card = 1 := by rw [card_erase_of_mem hu1_7, hV7_2]
              exact (card_insert_le _ _).trans (by omega)
            refine solve2 cu cv u1 wu v0 wv hcv_ne_cu.symm hau hav he_ne (insert v0 ((V7 L).erase u1)) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                by_cases hxu : x = u1
                · subst hxu; simp [(mem_filter.mp hu1_7).2]; try omega
                · by_cases hxv : x = v0
                  · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                  · have hx7 : x ∈ V7 L := by
                      have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
                      have h7 := (mem_filter.mp hx).2
                      have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
                      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
                    exact (hxS (mem_insert_of_mem (mem_erase.mpr ⟨hxu, hx7⟩))).elim)
      · -- |V7| = 3 (v0 ∈ V8, |V7p| = 4):
        have hV7_3 : (V7 L).card = 3 := by omega
        have hx7_1a : ∀ x ∈ V7p L, x ≠ v0 → x ∈ V7 L := fun x hx hxv => by
          have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
          have h7 := (mem_filter.mp hx).2
          have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        by_cases hexB5 : (V7 L ∩ B5).Nonempty
        · by_cases hexW : (V7 L \ B5).Nonempty
          · obtain ⟨z, hz⟩ := hexB5
            obtain ⟨w, hw⟩ := hexW
            have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
            have hw7 := (mem_sdiff.mp hw).1; have hwNB5 := (mem_sdiff.mp hw).2
            have hw7p : w ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hw7).2; omega⟩
            have hzw : z ≠ w := fun h => hwNB5 (h ▸ hzB5)
            obtain ⟨c1, _, _, ha1, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hw7p hwNB5
            have hC_ge2 : 2 ≤ (C_v0.erase c1).card := by
              by_cases hm : c1 ∈ C_v0
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨cv, hcv⟩ := card_pos.mp (by omega : 0 < (C_v0.erase c1).card)
            have hcv_ne : cv ≠ c1 := (mem_erase.mp hcv).1
            have hcv_in := (mem_erase.mp hcv).2
            obtain ⟨wv, hwvB5, _, hav⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_89 hbv0 hv0_bv0 (mem_filter.mp hcv_in).2.1 (mem_filter.mp hcv_in).2.2
            have he_ne : ({z, w} : Block) ≠ {v0, wv} := fun heq => by
              have hm : w ∈ ({v0, wv} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hw7).2; omega
              · exact hwNB5 hwvB5
            have hSurv2 : (insert v0 (V7 L \ {z, w})).card ≤ 2 := by
              have hsub : ({z, w} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hw7⟩
              have hc1 : (V7 L \ {z, w}).card = 1 := by rw [card_sdiff_of_subset hsub, hV7_3, card_pair hzw]
              exact (card_insert_le _ _).trans (by omega)
            refine solve2 c1 cv z w v0 wv hcv_ne.symm ha1 hav he_ne (insert v0 (V7 L \ {z, w})) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hxV7 := hx7_1a x hx hxv
                  have hm : x ∈ ({z, w} : Block) := by
                    by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                  have h7 := (mem_filter.mp hxV7).2
                  simp only [hm, ↓reduceIte]; omega)
          · -- V7 L ⊆ B5 (card 3)
            have hsubB5 : ∀ x ∈ V7 L, x ∈ B5 := fun x hx => by
              by_contra hnb; exact hexW ⟨x, mem_sdiff.mpr ⟨hx, hnb⟩⟩
            obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
            obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C_v0.card)
            have mk_edge : ∀ z ∈ V7 L, ∀ c ∈ C_v0, EdgeAvail L c3 c v0 z := fun z hz c hc => by
              have hzB5 := hsubB5 z hz
              have hzv0 : z ≠ v0 := fun h => hv0_nB5 (h ▸ hzB5)
              have hL2 : ({v0, z} : Block) ∈ L2 L :=
                pair_mem_L2_of_not_shared L hsize hcov hzv0.symm (fun b hb ⟨hv0b, hzb⟩ => by
                  have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz).2 b hb hzb
                  exact hv0_nB5 (heq ▸ hv0b))
              have hv0_nS : v0 ∉ supp L c3 c := fun hm => by
                obtain ⟨b, hb, hv0b, hcb⟩ := (mem_supp_iff L c3 c v0).mp hm
                exact (mem_filter.mp hc).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv0_uniq b hb hv0b))))
              have hz_nS : z ∉ supp L c3 c := fun hm => by
                obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp hm
                have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz).2 b hb hzb
                subst this; exact (mem_filter.mp hc).2.2 hcb.symm
              exact ⟨hzv0.symm, hL2, hv0_nS, hz_nS⟩
            have ha1 := mk_edge z1 hz1 c1 hc1
            have ha2 := mk_edge z2 hz2 c2 hc2
            have he12 : ({v0, z1} : Block) ≠ {v0, z2} := fun heq => by
              have hm : z1 ∈ ({v0, z2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z1)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact ha1.1 rfl
              · exact hz12 rfl
            have hSurv2 : (V7 L \ {z1, z2}).card ≤ 2 := by
              have hsub : ({z1, z2} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hz1, singleton_subset_iff.mpr hz2⟩
              rw [card_sdiff_of_subset hsub, hV7_3, card_pair hz12]; omega
            refine solve2 c1 c2 v0 z1 v0 z2 hc12 ha1 ha2 he12 (V7 L \ {z1, z2}) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · subst hxv; have := (mem_filter.mp hv0_8).2; simp; omega
                · have hxV7 := hx7_1a x hx hxv
                  have hm : x ∈ ({z1, z2} : Block) := by
                    by_contra hno; exact hxS (mem_sdiff.mpr ⟨hxV7, hno⟩)
                  have h7 := (mem_filter.mp hxV7).2
                  rcases mem_insert.mp hm with rfl | hxm
                  · simp; omega
                  · rw [mem_singleton] at hxm; subst hxm; simp; omega)
        · -- V7 L ⊆ W (card 3)
          have hsubW : ∀ x ∈ V7 L, x ∉ B5 := fun x hx hB => hexB5 ⟨x, mem_inter.mpr ⟨hx, hB⟩⟩
          obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
          rcases V7_W_pair_avail L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 hu12
              hu1 (hsubW u1 hu1) hu2 (hsubW u2 hu2) with ⟨cu, hau⟩ | ⟨c1, c2, w1, w2, hc12, ha1, ha2⟩
          · have hC_ge2 : 2 ≤ (C_v0.erase cu).card := by
              by_cases hm : cu ∈ C_v0
              · rw [card_erase_of_mem hm]; omega
              · rw [erase_eq_of_notMem hm]; omega
            obtain ⟨cv, hcv⟩ := card_pos.mp (by omega : 0 < (C_v0.erase cu).card)
            have hcv_ne : cv ≠ cu := (mem_erase.mp hcv).1
            have hcv_in := (mem_erase.mp hcv).2
            obtain ⟨wv, hwvB5, _, hav⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_89 hbv0 hv0_bv0 (mem_filter.mp hcv_in).2.1 (mem_filter.mp hcv_in).2.2
            have he_ne : ({u1, u2} : Block) ≠ {v0, wv} := fun heq => by
              have hm : wv ∈ ({u1, u2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self wv)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hsubW wv hu1 hwvB5
              · exact hsubW wv hu2 hwvB5
            have hSurv2 : (insert v0 (V7 L \ {u1, u2})).card ≤ 2 := by
              have hsub : ({u1, u2} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hu1, singleton_subset_iff.mpr hu2⟩
              have hc1 : (V7 L \ {u1, u2}).card = 1 := by rw [card_sdiff_of_subset hsub, hV7_3, card_pair hu12]
              exact (card_insert_le _ _).trans (by omega)
            refine solve2 cu cv u1 u2 v0 wv hcv_ne.symm hau hav he_ne (insert v0 (V7 L \ {u1, u2})) hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hxV7 := hx7_1a x hx hxv
                  have hm : x ∈ ({u1, u2} : Block) := by
                    by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                  have h7 := (mem_filter.mp hxV7).2
                  simp only [hm, ↓reduceIte]; omega)
          · have hSurv2 : (insert v0 (V7 L \ {u1, u2})).card ≤ 2 := by
              have hsub : ({u1, u2} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hu1, singleton_subset_iff.mpr hu2⟩
              have hc1 : (V7 L \ {u1, u2}).card = 1 := by rw [card_sdiff_of_subset hsub, hV7_3, card_pair hu12]
              exact (card_insert_le _ _).trans (by omega)
            by_cases hw1_v0 : w1 = v0
            · subst w1
              have he12 : ({u1, v0} : Block) ≠ {u2, w2} := fun heq => by
                have hm : u2 ∈ ({u1, v0} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact hu12 rfl
                · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hu2).2; omega
              refine solve2 c1 c2 u1 v0 u2 w2 hc12 ha1 ha2 he12 (insert v0 (V7 L \ {u1, u2})) hSurv2
                (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
                (fun x hx hxS => by
                  by_cases hxv : x = v0
                  · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                  · have hxV7 := hx7_1a x hx hxv
                    have hm : x ∈ ({u1, u2} : Block) := by
                      by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                    have h7 := (mem_filter.mp hxV7).2
                    rcases mem_insert.mp hm with rfl | hxm
                    · simp; omega
                    · rw [mem_singleton] at hxm; subst hxm; simp; omega)
            · by_cases hw2_v0 : w2 = v0
              · subst w2
                have he12 : ({u1, w1} : Block) ≠ {u2, v0} := fun heq => by
                  have hm : u1 ∈ ({u2, v0} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · exact hu12 rfl
                  · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hu1).2; omega
                refine solve2 c1 c2 u1 w1 u2 v0 hc12 ha1 ha2 he12 (insert v0 (V7 L \ {u1, u2})) hSurv2
                  (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
                  (fun x hx hxS => by
                    by_cases hxv : x = v0
                    · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                    · have hxV7 := hx7_1a x hx hxv
                      have hm : x ∈ ({u1, u2} : Block) := by
                        by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                      have h7 := (mem_filter.mp hxV7).2
                      rcases mem_insert.mp hm with rfl | hxm
                      · simp; omega
                      · rw [mem_singleton] at hxm; subst hxm; simp; omega)
              · have hC_ge1 : 1 ≤ ((C_v0.erase c1).erase c2).card := by
                  have h1 : 2 ≤ (C_v0.erase c1).card := by
                    by_cases hm : c1 ∈ C_v0
                    · rw [card_erase_of_mem hm]; omega
                    · rw [erase_eq_of_notMem hm]; omega
                  by_cases hm : c2 ∈ C_v0.erase c1
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega
                obtain ⟨cv, hcv⟩ := card_pos.mp hC_ge1
                have hcv_c2 : cv ≠ c2 := (mem_erase.mp hcv).1
                have hcv_c1 : cv ≠ c1 := (mem_erase.mp (mem_erase.mp hcv).2).1
                have hcv_in := (mem_erase.mp (mem_erase.mp hcv).2).2
                obtain ⟨wv, _, _, hav⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
                  hv0_89 hbv0 hv0_bv0 (mem_filter.mp hcv_in).2.1 (mem_filter.mp hcv_in).2.2
                have he1v : ({u1, w1} : Block) ≠ {v0, wv} := fun heq => by
                  have hm : v0 ∈ ({u1, w1} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hu1).2; omega
                  · exact hw1_v0 rfl
                have he2v : ({u2, w2} : Block) ≠ {v0, wv} := fun heq => by
                  have hm : v0 ∈ ({u2, w2} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · have h8 := (mem_filter.mp hv0_8).2; have h7 := (mem_filter.mp hu2).2; omega
                  · exact hw2_v0 rfl
                by_cases he12 : ({u1, w1} : Block) = {u2, w2}
                · refine solve2 c1 cv u1 w1 v0 wv hcv_c1.symm ha1 hav he1v (insert v0 (V7 L \ {u1, u2})) hSurv2
                    (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                    (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
                    (fun x hx hxS => by
                      by_cases hxv : x = v0
                      · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                      · have hxV7 := hx7_1a x hx hxv
                        have hm : x ∈ ({u1, u2} : Block) := by
                          by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                        have h7 := (mem_filter.mp hxV7).2
                        rcases mem_insert.mp hm with rfl | hxm
                        · simp; omega
                        · rw [mem_singleton] at hxm; subst hxm
                          have hmem : x ∈ ({u1, w1} : Block) := he12 ▸ mem_insert_self _ _
                          simp [hmem]; omega)
                · refine solve3 c1 c2 cv u1 w1 u2 w2 v0 wv hc12 hcv_c1.symm hcv_c2.symm
                    ha1 ha2 hav he12 he1v he2v (insert v0 (V7 L \ {u1, u2})) hSurv2
                    (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                    (fun x hx => by rw [hV8_eq, mem_singleton] at hx; subst hx; simp; try omega)
                    (fun x hx hxS => by
                      by_cases hxv : x = v0
                      · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                      · have hxV7 := hx7_1a x hx hxv
                        have hm : x ∈ ({u1, u2} : Block) := by
                          by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                        have h7 := (mem_filter.mp hxV7).2
                        rcases mem_insert.mp hm with rfl | hxm
                        · simp; omega
                        · rw [mem_singleton] at hxm; subst hxm; simp; omega)
  · -- Subcase 1b: v0 ∈ V9, V8 = ∅, |V7| ≤ 3
    have hv0_9 : v0 ∈ V9 L := mem_filter.mpr ⟨mem_univ _, by
      have hge8 := (mem_filter.mp hv0_89).2
      have hlt8 : ¬ (deg2 L v0 = 8) := fun h => hv0_8 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hle9' := hle9 v0; omega⟩
    have hV8_emp : V8 L = ∅ := subset_empty.mp fun x hx => by
      have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
      rw [hv0_sing, mem_singleton] at hx89; subst hx89; exact (hv0_8 hx).elim
    have hV9_eq : V9 L = {v0} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx
        have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        rw [hv0_sing, mem_singleton] at hx89; exact hx89
      · rintro rfl; exact hv0_9
    have hV7_le3 : (V7 L).card ≤ 3 := by
      have hV9_1 : (V9 L).card = 1 := by rw [hV9_eq, card_singleton]
      omega
    have hx7_1b : ∀ x ∈ V7p L, x ≠ v0 → x ∈ V7 L := fun x hx hxv => by
      have hx89 : x ∉ V89 L := fun h => hxv (by rw [hv0_sing, mem_singleton] at h; exact h)
      have h7 := (mem_filter.mp hx).2
      have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    by_cases hV7_le1 : (V7 L).card ≤ 1
    · obtain ⟨c1, c2, w1, w2, hc12, he12, ha1, ha2⟩ := hv9_two v0 hv0_9
      have hSurv2 : (insert v0 (V7 L)).card ≤ 2 := (card_insert_le _ _).trans (by omega)
      refine solve2 c1 c2 v0 w1 v0 w2 hc12 ha1 ha2 he12 (insert v0 (V7 L)) hSurv2
        (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
        (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
        (fun x hx hxS => by
          by_cases hxv : x = v0
          · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
          · exact (hxS (mem_insert_of_mem (hx7_1b x hx hxv))).elim)
    · by_cases hV7_2 : (V7 L).card = 2
      · by_cases hexB5 : (V7 L ∩ B5).Nonempty
        · obtain ⟨z, hz⟩ := hexB5
          have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
          have hzv0 : z ≠ v0 := fun h => hv0_nB5 (h ▸ hzB5)
          have hL2_v0z : ({v0, z} : Block) ∈ L2 L :=
            pair_mem_L2_of_not_shared L hsize hcov hzv0.symm (fun b hb ⟨hv0b, hzb⟩ => by
              have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
              exact hv0_nB5 (heq ▸ hv0b))
          have hSurv2 : (insert v0 ((V7 L).erase z)).card ≤ 2 := by
            have : ((V7 L).erase z).card = 1 := by rw [card_erase_of_mem hz7, hV7_2]
            exact (card_insert_le _ _).trans (by omega)
          obtain ⟨c1, c2, w1, w2, hc12, he12, ha1, ha2⟩ := hv9_two v0 hv0_9
          by_cases hzw1 : z = w1
          · subst w1
            refine solve2 c1 c2 v0 z v0 w2 hc12 ha1 ha2 he12 (insert v0 ((V7 L).erase z)) hSurv2
              (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hxV7 := hx7_1b x hx hxv
                  have hxz : x = z := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                  subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
          · by_cases hzw2 : z = w2
            · subst w2
              refine solve2 c1 c2 v0 w1 v0 z hc12 ha1 ha2 he12 (insert v0 ((V7 L).erase z)) hSurv2
                (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
                (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx hxS => by
                  by_cases hxv : x = v0
                  · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                  · have hxV7 := hx7_1b x hx hxv
                    have hxz : x = z := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                    subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
            · by_cases hc1_B5 : c1 ≠ cB5
              · have hz_nS : z ∉ supp L c3 c1 := fun hm => by
                  obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z).mp hm
                  have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
                  subst this; exact hc1_B5 hcb.symm
                have ha1' : EdgeAvail L c3 c1 v0 z := ⟨hzv0.symm, hL2_v0z, ha1.2.2.1, hz_nS⟩
                have he12' : ({v0, z} : Block) ≠ {v0, w2} := fun heq => by
                  have hm : z ∈ ({v0, w2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z)
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · exact hzv0 rfl
                  · exact hzw2 rfl
                refine solve2 c1 c2 v0 z v0 w2 hc12 ha1' ha2 he12' (insert v0 ((V7 L).erase z)) hSurv2
                  (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
                  (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx hxS => by
                    by_cases hxv : x = v0
                    · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                    · have hxV7 := hx7_1b x hx hxv
                      have hxz : x = z := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                      subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
              · have hc2_B5 : c2 ≠ cB5 := by push Not at hc1_B5; rw [hc1_B5] at hc12; exact hc12.symm
                have hz_nS : z ∉ supp L c3 c2 := fun hm => by
                  obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c2 z).mp hm
                  have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
                  subst this; exact hc2_B5 hcb.symm
                have ha2' : EdgeAvail L c3 c2 v0 z := ⟨hzv0.symm, hL2_v0z, ha2.2.2.1, hz_nS⟩
                have he12' : ({v0, w1} : Block) ≠ {v0, z} := fun heq => by
                  have hm : z ∈ ({v0, w1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z)
                  rw [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · exact hzv0 rfl
                  · exact hzw1 rfl
                refine solve2 c1 c2 v0 w1 v0 z hc12 ha1 ha2' he12' (insert v0 ((V7 L).erase z)) hSurv2
                  (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
                  (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx hxS => by
                    by_cases hxv : x = v0
                    · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                    · have hxV7 := hx7_1b x hx hxv
                      have hxz : x = z := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                      subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
        · -- V7 L ⊆ W (card 2): V9_meets_B5_no_two_V7_W gives Disjoint bv0 B5!
          have hdisj_bv0 : Disjoint bv0 B5 := by
            by_contra hni
            rw [not_disjoint_iff] at hni
            have hle1 := V9_meets_B5_no_two_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u c3 hc3
              hv0_9 hbv0 hv0_bv0 (by obtain ⟨q, h1, h2⟩ := hni; exact ⟨q, mem_inter.mpr ⟨h1, h2⟩⟩)
            have heq_sd : V7 L \ B5 = V7 L := sdiff_eq_self_iff_disjoint.mpr (by
              rw [disjoint_left]; intro q hq1 hq2; exact hexB5 ⟨q, mem_inter.mpr ⟨hq1, hq2⟩⟩)
            rw [heq_sd] at hle1; omega
          obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (V7 L).card)
          have hu1_nB5 : u1 ∉ B5 := fun h => hexB5 ⟨u1, mem_inter.mpr ⟨hu1, h⟩⟩
          have h2p : 2 ≤ (V7p L).card := by
            have hsub : V7 L ⊆ V7p L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
            exact (by omega : 2 ≤ (V7 L).card).trans (card_le_card hsub)
          obtain ⟨cu, wu, hau⟩ := V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2p hu1 hu1_nB5
          have hC_ge2 : 2 ≤ (C_v0.erase cu).card := by
            by_cases hm : cu ∈ C_v0
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨ca, hca, cb, hcb, hcab⟩ := one_lt_card.mp (by omega : 1 < (C_v0.erase cu).card)
          have hca_ne_cu : ca ≠ cu := (mem_erase.mp hca).1
          have hcb_ne_cu : cb ≠ cu := (mem_erase.mp hcb).1
          have hca_in := (mem_erase.mp hca).2
          have hcb_in := (mem_erase.mp hcb).2
          have hSurv2 : (insert v0 ((V7 L).erase u1)).card ≤ 2 := by
            have : ((V7 L).erase u1).card = 1 := by rw [card_erase_of_mem hu1, hV7_2]
            exact (card_insert_le _ _).trans (by omega)
          by_cases hwu_v0 : wu = v0
          · subst wu
            obtain ⟨wa, hwaB5, _, haa⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_89 hbv0 hv0_bv0 (mem_filter.mp hca_in).2.1 (mem_filter.mp hca_in).2.2
            have he_ne : ({u1, v0} : Block) ≠ {v0, wa} := fun heq => by
              have hm : wa ∈ ({u1, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self wa)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hu1_nB5 hwaB5
              · exact hv0_nB5 hwaB5
            refine solve2 cu ca u1 v0 v0 wa hca_ne_cu.symm hau haa he_ne (insert v0 ((V7 L).erase u1)) hSurv2
              (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hxV7 := hx7_1b x hx hxv
                  have hxu : x = u1 := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                  subst hxu; have h7 := (mem_filter.mp hu1).2; simp; omega)
          · obtain ⟨wa1, _, hwa1B5, _, _, ha1, _⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_9 hbv0 hv0_bv0 hdisj_bv0 (mem_filter.mp hca_in).2.1 (mem_filter.mp hca_in).2.2
            obtain ⟨wb1, wb2, hwb1B5, hwb2B5, hwb12, hb1, hb2⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv0_9 hbv0 hv0_bv0 hdisj_bv0 (mem_filter.mp hcb_in).2.1 (mem_filter.mp hcb_in).2.2
            have ex_wb : ∃ wb ∈ B5, wb ≠ wa1 ∧ EdgeAvail L c3 cb v0 wb := by
              by_cases h1 : wb1 = wa1
              · exact ⟨wb2, hwb2B5, fun h => hwb12 (h1.trans h.symm), hb2⟩
              · exact ⟨wb1, hwb1B5, h1, hb1⟩
            obtain ⟨wb, hwbB5, hwb_ne, hbb⟩ := ex_wb
            have he1a : ({u1, wu} : Block) ≠ {v0, wa1} := fun heq => by
              have hm : v0 ∈ ({u1, wu} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hv0_nB5 (by have h9 := (mem_filter.mp hv0_9).2; have h7 := (mem_filter.mp hu1).2; omega)
              · exact hwu_v0 rfl
            have he1b : ({u1, wu} : Block) ≠ {v0, wb} := fun heq => by
              have hm : v0 ∈ ({u1, wu} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hv0_nB5 (by have h9 := (mem_filter.mp hv0_9).2; have h7 := (mem_filter.mp hu1).2; omega)
              · exact hwu_v0 rfl
            have heab : ({v0, wa1} : Block) ≠ {v0, wb} := fun heq => by
              have hm : wb ∈ ({v0, wa1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self wb)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · exact hbb.1 rfl
              · exact hwb_ne rfl
            refine solve3 cu ca cb u1 wu v0 wa1 v0 wb hca_ne_cu.symm hcb_ne_cu.symm hcab
              hau ha1 hbb he1a he1b heab (insert v0 ((V7 L).erase u1)) hSurv2
              (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx hxS => by
                by_cases hxv : x = v0
                · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
                · have hxV7 := hx7_1b x hx hxv
                  have hxu : x = u1 := by by_contra hno; exact hxS (mem_insert_of_mem (mem_erase.mpr ⟨hno, hxV7⟩))
                  subst hxu; have h7 := (mem_filter.mp hu1).2; simp; omega)
      · -- |V7| = 3 (v0 ∈ V9)
        have hV7_3 : (V7 L).card = 3 := by omega
        have hW_le2 := V9_one_no_three_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u hv0_9
        have hB5_ge1 : 1 ≤ (V7 L ∩ B5).card := by
          have := card_inter_add_card_sdiff (V7 L) B5
          omega
        by_cases hB5_ge2 : 2 ≤ (V7 L ∩ B5).card
        · obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L ∩ B5).card)
          obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C_v0.card)
          have mk_edge : ∀ z ∈ V7 L ∩ B5, ∀ c ∈ C_v0, EdgeAvail L c3 c v0 z := fun z hz c hc => by
            have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
            have hzv0 : z ≠ v0 := fun h => hv0_nB5 (h ▸ hzB5)
            have hL2 : ({v0, z} : Block) ∈ L2 L :=
              pair_mem_L2_of_not_shared L hsize hcov hzv0.symm (fun b hb ⟨hv0b, hzb⟩ => by
                have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
                exact hv0_nB5 (heq ▸ hv0b))
            have hv0_nS : v0 ∉ supp L c3 c := fun hm => by
              obtain ⟨b, hb, hv0b, hcb⟩ := (mem_supp_iff L c3 c v0).mp hm
              exact (mem_filter.mp hc).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv0_uniq b hb hv0b))))
            have hz_nS : z ∉ supp L c3 c := fun hm => by
              obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c z).mp hm
              have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
              subst this; exact (mem_filter.mp hc).2.2 hcb.symm
            exact ⟨hzv0.symm, hL2, hv0_nS, hz_nS⟩
          have ha1 := mk_edge z1 hz1 c1 hc1
          have ha2 := mk_edge z2 hz2 c2 hc2
          have he12 : ({v0, z1} : Block) ≠ {v0, z2} := fun heq => by
            have hm : z1 ∈ ({v0, z2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z1)
            rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact ha1.1 rfl
            · exact hz12 rfl
          have hz1_7 := (mem_inter.mp hz1).1; have hz2_7 := (mem_inter.mp hz2).1
          have hSurv2 : (insert v0 (V7 L \ {z1, z2})).card ≤ 2 := by
            have hsub : ({z1, z2} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hz1_7, singleton_subset_iff.mpr hz2_7⟩
            have hc1 : (V7 L \ {z1, z2}).card = 1 := by rw [card_sdiff_of_subset hsub, hV7_3, card_pair hz12]
            exact (card_insert_le _ _).trans (by omega)
          refine solve2 c1 c2 v0 z1 v0 z2 hc12 ha1 ha2 he12 (insert v0 (V7 L \ {z1, z2})) hSurv2
            (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
            (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx hxS => by
              by_cases hxv : x = v0
              · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
              · have hxV7 := hx7_1b x hx hxv
                have hm : x ∈ ({z1, z2} : Block) := by
                  by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                have h7 := (mem_filter.mp hxV7).2
                rcases mem_insert.mp hm with rfl | hxm
                · simp; omega
                · rw [mem_singleton] at hxm; subst hxm; simp; omega)
        · -- |V7 ∩ B5| = 1, |V7 \ B5| = 2 -> Disjoint bv0 B5!
          have hW_eq2 : (V7 L \ B5).card = 2 := by
            have := card_inter_add_card_sdiff (V7 L) B5; omega
          have hdisj_bv0 : Disjoint bv0 B5 := by
            by_contra hni; rw [not_disjoint_iff] at hni
            have := V9_meets_B5_no_two_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u c3 hc3
              hv0_9 hbv0 hv0_bv0 (by obtain ⟨q, h1, h2⟩ := hni; exact ⟨q, mem_inter.mpr ⟨h1, h2⟩⟩)
            omega
          obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (V7 L ∩ B5).card)
          obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < (V7 L \ B5).card)
          have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
          have hu1_7 := (mem_sdiff.mp hu1).1; have hu1_nB5 := (mem_sdiff.mp hu1).2
          have hu1_7p : u1 ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu1_7).2; omega⟩
          have hzu1 : z ≠ u1 := fun h => hu1_nB5 (h ▸ hzB5)
          obtain ⟨cz, _, _, haz, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hu1_7p hu1_nB5
          have hC_ge2 : 2 ≤ (C_v0.erase cz).card := by
            by_cases hm : cz ∈ C_v0
            · rw [card_erase_of_mem hm]; omega
            · rw [erase_eq_of_notMem hm]; omega
          obtain ⟨ca, hca, cb, hcb, hcab⟩ := one_lt_card.mp (by omega : 1 < (C_v0.erase cz).card)
          have hca_ne : ca ≠ cz := (mem_erase.mp hca).1
          have hcb_ne : cb ≠ cz := (mem_erase.mp hcb).1
          have hca_in := (mem_erase.mp hca).2
          have hcb_in := (mem_erase.mp hcb).2
          obtain ⟨wa1, _, _, _, _, ha1, _⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
            hv0_9 hbv0 hv0_bv0 hdisj_bv0 (mem_filter.mp hca_in).2.1 (mem_filter.mp hca_in).2.2
          obtain ⟨wb1, wb2, _, _, hwb12, hb1, hb2⟩ := V9_disj_B5_two_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
            hv0_9 hbv0 hv0_bv0 hdisj_bv0 (mem_filter.mp hcb_in).2.1 (mem_filter.mp hcb_in).2.2
          have ex_wb : ∃ wb, wb ≠ wa1 ∧ EdgeAvail L c3 cb v0 wb := by
            by_cases h1 : wb1 = wa1
            · exact ⟨wb2, fun h => hwb12 (h1.trans h.symm), hb2⟩
            · exact ⟨wb1, h1, hb1⟩
          obtain ⟨wb, hwb_ne, hbb⟩ := ex_wb
          have he1a : ({z, u1} : Block) ≠ {v0, wa1} := fun heq => by
            have hm : v0 ∈ ({z, u1} : Block) := heq ▸ mem_insert_self _ _
            rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hv0_nB5 hzB5
            · have h9 := (mem_filter.mp hv0_9).2; have h7 := (mem_filter.mp hu1_7).2; omega
          have he1b : ({z, u1} : Block) ≠ {v0, wb} := fun heq => by
            have hm : v0 ∈ ({z, u1} : Block) := heq ▸ mem_insert_self _ _
            rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hv0_nB5 hzB5
            · have h9 := (mem_filter.mp hv0_9).2; have h7 := (mem_filter.mp hu1_7).2; omega
          have heab : ({v0, wa1} : Block) ≠ {v0, wb} := fun heq => by
            have hm : wb ∈ ({v0, wa1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self wb)
            rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hbb.1 rfl
            · exact hwb_ne rfl
          have hSurv2 : (insert v0 (V7 L \ {z, u1})).card ≤ 2 := by
            have hsub : ({z, u1} : Block) ⊆ V7 L := insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hu1_7⟩
            have hc1 : (V7 L \ {z, u1}).card = 1 := by rw [card_sdiff_of_subset hsub, hV7_3, card_pair hzu1]
            exact (card_insert_le _ _).trans (by omega)
          refine solve3 cz ca cb z u1 v0 wa1 v0 wb hca_ne.symm hcb_ne.symm hcab
            haz ha1 hbb he1a he1b heab (insert v0 (V7 L \ {z, u1})) hSurv2
            (fun x hx => by rw [hV9_eq, mem_singleton] at hx; subst hx; simp)
            (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx hxS => by
              by_cases hxv : x = v0
              · exact (hxS (hxv ▸ mem_insert_self _ _)).elim
              · have hxV7 := hx7_1b x hx hxv
                have hm : x ∈ ({z, u1} : Block) := by
                  by_contra hno; exact hxS (mem_insert_of_mem (mem_sdiff.mpr ⟨hxV7, hno⟩))
                have h7 := (mem_filter.mp hxV7).2
                rcases mem_insert.mp hm with rfl | hxm
                · simp; omega
                · rw [mem_singleton] at hxm; subst hxm; simp; omega)

set_option maxHeartbeats 2000000 in
private lemma solve_h2_case2 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (B5 : Block) (hB5L : B5 ∈ L) (hB5c : B5.card = 5) (hB5u : ∀ b ∈ L, b.card = 5 → b = B5)
    (c3 : ↑(L3 L) → Fin 5) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hv9_two : ∀ v ∈ V9 L, ∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      ({v, w1} : Block) ≠ {v, w2} ∧ EdgeAvail L c3 c1 v w1 ∧ EdgeAvail L c3 c2 v w2)
    (hle9 : ∀ v : Fin 12, deg2 L v ≤ 9)
    (hV89_le2 : (V89 L).card ≤ 2)
    (hV7p_le4 : (V7p L).card ≤ 4)
    (hweight : 2 * (V9 L).card + (V8 L).card + (V7 L).card ≤ 5)
    (hB5_mem : B5 ∈ L3 L)
    (h89_2 : (V89 L).card = 2) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  set cB5 := c3 ⟨B5, hB5_mem⟩
  let solve1 := solve1_core L hsize c3 hc3 hle9
  let solve2 := solve2_core L hsize c3 hc3 hle9
  let solve3 := solve3_core L hsize c3 hc3 hle9
  obtain ⟨u, hu89, v, hv89, huv⟩ := one_lt_card.mp (by omega : 1 < (V89 L).card)
  have hV89_eq : V89 L = {u, v} := (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hu89, singleton_subset_iff.mpr hv89⟩) (by rw [card_pair huv]; omega)).symm
  obtain ⟨hu_nB5, bu, hbu, hubu, hbu_sum, hbu_uniq⟩ :=
    deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hu89
  obtain ⟨hv_nB5, bv, hbv, hvbv, hbv_sum, hbv_uniq⟩ :=
    deg_ge8_props L hsize hlin hcov hw12 hB5L hB5c hv89
  have hV7_le2 : (V7 L).card ≤ 2 := by
    have hdisj : Disjoint (V89 L) (V7 L) := by
      rw [disjoint_left]; intro x hx1 hx2
      have := (mem_filter.mp hx1).2; have := (mem_filter.mp hx2).2; omega
    have hsub : V89 L ∪ V7 L ⊆ V7p L := union_subset
      (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩)
    have := card_le_card hsub; rw [card_union_of_disjoint hdisj] at this; omega
  have hx7_2 : ∀ x ∈ V7p L, x ≠ u → x ≠ v → x ∈ V7 L := fun x hx hxu hxv => by
    have hx89 : x ∉ V89 L := fun h => by
      rw [hV89_eq, mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hxu rfl; exact hxv rfl
    have h7 := (mem_filter.mp hx).2
    have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  set C_u := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bu, hbu⟩ ∧ c ≠ cB5)
  have hCu_ge3 : 3 ≤ C_u.card := by
    have hsub : univ \ {c3 ⟨bu, hbu⟩, cB5} ⊆ C_u := fun c hc => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
      exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
    have hle2 : ({c3 ⟨bu, hbu⟩, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bu, hbu⟩, cB5} : Finset (Fin 5)))
    rw [card_univ, Fintype.card_fin] at h1
    exact (by omega : 3 ≤ (univ \ {c3 ⟨bu, hbu⟩, cB5}).card).trans (card_le_card hsub)
  set C_v := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bv, hbv⟩ ∧ c ≠ cB5)
  have hCv_ge3 : 3 ≤ C_v.card := by
    have hsub : univ \ {c3 ⟨bv, hbv⟩, cB5} ⊆ C_v := fun c hc => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
      exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
    have hle2 : ({c3 ⟨bv, hbv⟩, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bv, hbv⟩, cB5} : Finset (Fin 5)))
    rw [card_univ, Fintype.card_fin] at h1
    exact (by omega : 3 ≤ (univ \ {c3 ⟨bv, hbv⟩, cB5}).card).trans (card_le_card hsub)
  by_cases hbubv : bu = bv
  · -- Shared block b0 = bu = bv
    subst hbubv
    by_cases hu9 : u ∈ V9 L
    · have hbu_3 : bu.card = 3 := by have := (mem_filter.mp hu9).2; have := hbu_sum; omega
      have hv9 : v ∈ V9 L := mem_filter.mpr ⟨mem_univ _, by have := hbv_sum; omega⟩
      have hV9_eq : V9 L = {u, v} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hu9, singleton_subset_iff.mpr hv9⟩) (by
          have : V9 L ⊆ V89 L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
          exact (card_le_card this).trans (by rw [card_pair huv, h89_2]))).symm
      have hV8_emp : V8 L = ∅ := subset_empty.mp fun x hx => by
        have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        rw [hV89_eq, mem_insert, mem_singleton] at hx89
        rcases hx89 with rfl | rfl
        · have h9 := (mem_filter.mp hu9).2; have h8 := (mem_filter.mp hx).2; omega
        · have h9 := (mem_filter.mp hv9).2; have h8 := (mem_filter.mp hx).2; omega
      have hV7W_0 := V9_two_no_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u huv hu9 hv9
      have hV7_le1 : (V7 L).card ≤ 1 := by have hV9_2 : (V9 L).card = 2 := (by rw [hV9_eq, card_pair huv]); omega
      obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C_u.card)
      obtain ⟨hS1_ge2, hS1_av⟩ := V9_shared_b0_two_B5_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
        huv hu9 hv9 hbu hubu hvbv (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
      obtain ⟨hS2_ge2, hS2_av⟩ := V9_shared_b0_two_B5_edges L hsize hlin hcov hw12 hB5L hB5c c3 hc3
        huv hu9 hv9 hbu hubu hvbv (mem_filter.mp hc2).2.1 (mem_filter.mp hc2).2.2
      set S1 := (B5 \ bu) \ supp L c3 c1
      set S2 := (B5 \ bu) \ supp L c3 c2
      have ex_ab : ∃ a b : Fin 12, a ∈ S1 ∧ b ∈ S1 ∧ a ≠ b ∧ (∀ z ∈ V7 L, z = a) := by
        by_cases hV7_0 : (V7 L).card = 0
        · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S1.card)
          exact ⟨a, b, ha, hb, hab, fun z hz => by rw [card_eq_zero.mp hV7_0] at hz; exact (notMem_empty _ hz).elim⟩
        · have hV7_1 : (V7 L).card = 1 := by omega
          obtain ⟨z, hz_eq⟩ := card_eq_one.mp hV7_1
          have hz7 : z ∈ V7 L := by rw [hz_eq]; exact mem_singleton_self z
          have hzB5 : z ∈ B5 := by
            by_contra hnb
            have : 1 ≤ (V7 L \ B5).card := card_pos.mpr ⟨z, mem_sdiff.mpr ⟨hz7, hnb⟩⟩
            omega
          have hz_nbu : z ∉ bu := fun h => by
            have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 bu hbu h
            subst this; exact hu_nB5 hubu
          have hz_nS1 : z ∉ supp L c3 c1 := fun hm => by
            obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z).mp hm
            have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
            subst this; exact (mem_filter.mp hc1).2.2 hcb.symm
          have hzS1 : z ∈ S1 := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzB5, hz_nbu⟩, hz_nS1⟩
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem hzS1]; omega : 0 < (S1.erase z).card)
          exact ⟨z, b, hzS1, (mem_erase.mp hb).2, (mem_erase.mp hb).1.symm, fun q hq => by
            rw [hz_eq, mem_singleton] at hq; exact hq⟩
      obtain ⟨a, b, haS1, hbS1, hab, hV7_a⟩ := ex_ab
      obtain ⟨wb1, hwb1S2, wb2, hwb2S2, hwb12⟩ := one_lt_card.mp (by omega : 1 < S2.card)
      have ex_xy : ∃ x y : Fin 12, x ∈ S2 ∧ y ∈ S2 ∧ x ≠ y ∧ x ≠ a ∧ y ≠ b := by
        by_cases h1 : wb1 ≠ a ∧ wb2 ≠ b
        · exact ⟨wb1, wb2, hwb1S2, hwb2S2, hwb12, h1.1, h1.2⟩
        · refine ⟨wb2, wb1, hwb2S2, hwb1S2, hwb12.symm, ?_, ?_⟩
          · intro h2a
            by_cases h1a : wb1 = a
            · exact hwb12 (h1a.trans h2a.symm)
            · have h2b : wb2 = b := by by_contra hno; exact h1 ⟨h1a, hno⟩
              exact hab (h2a.symm.trans h2b)
          · intro h1b
            by_cases h2b : wb2 = b
            · exact hwb12 (h1b.trans h2b.symm)
            · have h1a : wb1 = a := by by_contra hno; exact h1 ⟨hno, h2b⟩
              exact hab (h1a.symm.trans h1b)
      obtain ⟨x, y, hxS2, hyS2, hxy, hxa, hyb⟩ := ex_xy
      have haua := (hS1_av a haS1).1
      have havb := (hS1_av b hbS1).2
      have haux := (hS2_av x hxS2).1
      have havy := (hS2_av y hyS2).2
      have haB5 : a ∈ B5 := (mem_sdiff.mp (mem_sdiff.mp haS1).1).1
      have hbB5 : b ∈ B5 := (mem_sdiff.mp (mem_sdiff.mp hbS1).1).1
      have hxB5 : x ∈ B5 := (mem_sdiff.mp (mem_sdiff.mp hxS2).1).1
      have hyB5 : y ∈ B5 := (mem_sdiff.mp (mem_sdiff.mp hyS2).1).1
      let H4 : Finset (Fin 5 × Block) := {(c1, {u, a}), (c1, {v, b}), (c2, {u, x}), (c2, {v, y})}
      have he_disj_1 : Disjoint ({u, a} : Block) {v, b} := by
        rw [disjoint_left]; intro q hq1 hq2
        simp only [mem_insert, mem_singleton] at hq1 hq2
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · exact huv rfl
        · exact hu_nB5 hbB5
        · exact hv_nB5 haB5
        · exact hab rfl
      have he_disj_2 : Disjoint ({u, x} : Block) {v, y} := by
        rw [disjoint_left]; intro q hq1 hq2
        simp only [mem_insert, mem_singleton] at hq1 hq2
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · exact huv rfl
        · exact hu_nB5 hyB5
        · exact hv_nB5 hxB5
        · exact hxy rfl
      have hne_ua_vb : ({u, a} : Block) ≠ {v, b} := fun h => disjoint_left.mp he_disj_1 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      have hne_ux_vy : ({u, x} : Block) ≠ {v, y} := fun h => disjoint_left.mp he_disj_2 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      have hne_ua_ux : ({u, a} : Block) ≠ {u, x} := fun h => by
        have hm : x ∈ ({u, a} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self x)
        rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hxB5; exact hxa rfl
      have hne_ua_vy : ({u, a} : Block) ≠ {v, y} := fun h => by
        have hm : u ∈ ({v, y} : Block) := h ▸ mem_insert_self _ _
        rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hyB5
      have hne_vb_ux : ({v, b} : Block) ≠ {u, x} := fun h => by
        have hm : v ∈ ({u, x} : Block) := h ▸ mem_insert_self _ _
        rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hv_nB5 hxB5
      have hne_vb_vy : ({v, b} : Block) ≠ {v, y} := fun h => by
        have hm : y ∈ ({v, b} : Block) := h ▸ mem_insert_of_mem (mem_singleton_self y)
        rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hv_nB5 hyB5; exact hyb rfl
      have hSurv2 : ({u, v} : Block).card ≤ 2 := (card_pair huv).le
      have htop4 := top_subset_surv L H4 {u, v} hSurv2
        (fun q hq => by
          rw [hV9_eq, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · have hsub : ({(c1, ({q, a} : Block)), (c2, ({q, x} : Block))} : Finset (Fin 5 × Block)) ⊆
                H4.filter (fun p => q ∈ p.2) := fun p hp => by
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl <;> exact mem_filter.mpr ⟨by simp [H4], by simp⟩
            have h2c : ({(c1, ({q, a} : Block)), (c2, ({q, x} : Block))} : Finset (Fin 5 × Block)).card = 2 :=
              card_pair (fun h => hc12 (Prod.mk.inj h).1)
            exact h2c.symm.trans_le (card_le_card hsub)
          · have hsub : ({(c1, ({q, b} : Block)), (c2, ({q, y} : Block))} : Finset (Fin 5 × Block)) ⊆
                H4.filter (fun p => q ∈ p.2) := fun p hp => by
              simp only [mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl <;> exact mem_filter.mpr ⟨by simp [H4], by simp⟩
            have h2c : ({(c1, ({q, b} : Block)), (c2, ({q, y} : Block))} : Finset (Fin 5 × Block)).card = 2 :=
              card_pair (fun h => hc12 (Prod.mk.inj h).1)
            exact h2c.symm.trans_le (card_le_card hsub))
        (fun q hq => by rw [hV8_emp] at hq; exact (notMem_empty _ hq).elim)
        hle9 (fun q hq hqS => by
          have hqu : q ≠ u := fun h => hqS (h ▸ mem_insert_self _ _)
          have hqv : q ≠ v := fun h => hqS (mem_insert_of_mem (mem_singleton.mpr h))
          have hq7 := hx7_2 q hq hqu hqv
          have hqa : q = a := hV7_a q hq7
          subst hqa
          have hsub : ({(c1, ({u, q} : Block))} : Finset (Fin 5 × Block)) ⊆
              H4.filter (fun p => q ∈ p.2) := fun p hp => by
            rw [mem_singleton.mp hp]; exact mem_filter.mpr ⟨by simp [H4], by simp⟩
          have h1 : 1 ≤ (H4.filter fun p => q ∈ p.2).card := by
            simpa only [card_singleton] using card_le_card hsub
          have := (mem_filter.mp hq7).2; omega)
      exact solve_of_hits L hsize c3 hc3 H4
        (fun p hp => by simp only [H4, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;>
          first | exact haua.2.1 | exact havb.2.1 | exact haux.2.1 | exact havy.2.1)
        (fun p hp => by simp only [H4, mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;>
          first | exact edgeAvail_disj haua | exact edgeAvail_disj havb | exact edgeAvail_disj haux | exact edgeAvail_disj havy)
        (fun c e1 e2 h1 h2 hne => by
          simp only [H4, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
            first | exact (hne h2'.symm).elim | exact h2' ▸ he_disj_1 | exact h2' ▸ he_disj_1.symm |
              exact h2' ▸ he_disj_2 | exact h2' ▸ he_disj_2.symm | exact (hc12 h1').elim | exact (hc12 h1'.symm).elim)
        (fun ca cb e h1 h2 => by
          simp only [H4, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;>
            rcases h2 with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩ <;> subst h1a h1b <;>
            first | rfl |
              exact (hne_ua_vb (h2a.symm.trans h2b)).elim | exact (hne_ua_vb (h2b.symm.trans h2a)).elim |
              exact (hne_ua_ux (h2a.symm.trans h2b)).elim | exact (hne_ua_ux (h2b.symm.trans h2a)).elim |
              exact (hne_ua_vy (h2a.symm.trans h2b)).elim | exact (hne_ua_vy (h2b.symm.trans h2a)).elim |
              exact (hne_vb_ux (h2a.symm.trans h2b)).elim | exact (hne_vb_ux (h2b.symm.trans h2a)).elim |
              exact (hne_vb_vy (h2a.symm.trans h2b)).elim | exact (hne_vb_vy (h2b.symm.trans h2a)).elim |
              exact (hne_ux_vy (h2a.symm.trans h2b)).elim | exact (hne_ux_vy (h2b.symm.trans h2a)).elim)
        htop4.1 htop4.2
    · -- u ∈ V8 and v ∈ V8 sharing bu!
      have hu8 : u ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by
        have := (mem_filter.mp hu89).2; have hle := hle9 u; have hne9 : deg2 L u ≠ 9 := fun h => hu9 (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
      have hv8 : v ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by
        have := hbu_sum; have := hbv_sum; have := (mem_filter.mp hu8).2; omega⟩
      have hV9_emp : V9 L = ∅ := subset_empty.mp fun x hx => by
        have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        rw [hV89_eq, mem_insert, mem_singleton] at hx89
        rcases hx89 with rfl | rfl
        · exact (hu9 hx).elim
        · have h8 := (mem_filter.mp hv8).2; have h9 := (mem_filter.mp hx).2; omega
      have hV8_eq : V8 L = {u, v} := (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hu8, singleton_subset_iff.mpr hv8⟩) (by
          have : V8 L ⊆ V89 L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
          exact (card_le_card this).trans (by rw [card_pair huv, h89_2]))).symm
      have hSurv2 : ({u, v} : Block).card ≤ 2 := (card_pair huv).le
      have hW_le1 := V8_shared_block_no_two_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u
        huv hu8 hv8 hbu hubu hvbv
      by_cases hV7_0 : (V7 L).card = 0
      · obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C_u.card)
        obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
          hu89 hbu hubu (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
        obtain ⟨w2, hw2B5, _, ha2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
          hv89 hbu hvbv (mem_filter.mp hc2).2.1 (mem_filter.mp hc2).2.2
        have he12 : ({u, w1} : Block) ≠ {v, w2} := fun heq => by
          have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
          rw [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hw2B5
        refine solve2 c1 c2 u w1 v w2 hc12 ha1 ha2 he12 {u, v} hSurv2
          (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
          (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp)
          (fun x hx hxS => by
            have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
            have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
            have hx7 := hx7_2 x hx hxu hxv
            rw [card_eq_zero.mp hV7_0] at hx7; exact (notMem_empty _ hx7).elim)
      · by_cases hV7_1 : (V7 L).card = 1
        · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hV7_1
          have hz7 : z ∈ V7 L := by rw [hz_eq]; exact mem_singleton_self z
          have hz_ne_u : z ≠ u := fun h => by have := (mem_filter.mp hu8).2; have := (mem_filter.mp hz7).2; subst h; omega
          have hz_ne_v : z ≠ v := fun h => by have := (mem_filter.mp hv8).2; have := (mem_filter.mp hz7).2; subst h; omega
          have hexz : ∃ cz wz, EdgeAvail L c3 cz z wz := by
            by_cases hzB5 : z ∈ B5
            · have h3p : 3 ≤ (V7p L).card := by
                have hsub : {u, v, z} ⊆ V7p L := fun q hq => by
                  simp only [mem_insert, mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl
                  · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu8).2; omega⟩
                  · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
                  · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hz7).2; omega⟩
                have hc3 : ({u, v, z} : Block).card = 3 := by
                  rw [card_insert_of_notMem (by simp [huv, hz_ne_u.symm]), card_pair hz_ne_v.symm]
                exact hc3 ▸ card_le_card hsub
              exact V7_B5_avail_of_V7p_ge_3 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u c3 hc3 h3p hz7 hzB5
            · have h2p : 2 ≤ (V7p L).card := by
                have hsub : {u, v} ⊆ V7p L := fun q hq => by
                  rw [mem_insert, mem_singleton] at hq
                  rcases hq with rfl | rfl
                  · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu8).2; omega⟩
                  · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
                exact (card_pair huv) ▸ card_le_card hsub
              exact V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2p hz7 hzB5
          obtain ⟨cz, wz, haz⟩ := hexz
          have hC_ge2 : 2 ≤ (C_u.erase cz).card := by
            by_cases hm : cz ∈ C_u; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          by_cases hwzu : wz = u
          · subst wz
            obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (C_u.erase cz).card)
            obtain ⟨w2, hw2B5, _, ha2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv89 hbu hvbv (mem_filter.mp (mem_erase.mp hc2).2).2.1 (mem_filter.mp (mem_erase.mp hc2).2).2.2
            have he12 : ({z, u} : Block) ≠ {v, w2} := fun heq => by
              have hm : v ∈ ({z, u} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact hz_ne_v rfl; exact huv.symm rfl
            refine solve2 cz c2 z u v w2 (mem_erase.mp hc2).1.symm haz ha2 he12 {u, v} hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_2 x hx hxu hxv
                have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
          · by_cases hwzv : wz = v
            · subst wz
              obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (C_u.erase cz).card)
              obtain ⟨w1, _, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
                hu89 hbu hubu (mem_filter.mp (mem_erase.mp hc1).2).2.1 (mem_filter.mp (mem_erase.mp hc1).2).2.2
              have he12 : ({z, v} : Block) ≠ {u, w1} := fun heq => by
                have hm : u ∈ ({z, v} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl; exact hz_ne_u rfl; exact huv rfl
              refine solve2 cz c1 z v u w1 (mem_erase.mp hc1).1.symm haz ha1 he12 {u, v} hSurv2
                (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                (fun x hx hxS => by
                  have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                  have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                  have hx7 := hx7_2 x hx hxu hxv
                  have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                  subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
            · obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < (C_u.erase cz).card)
              obtain ⟨w1, _, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
                hu89 hbu hubu (mem_filter.mp (mem_erase.mp hc1).2).2.1 (mem_filter.mp (mem_erase.mp hc1).2).2.2
              obtain ⟨w2, hw2B5, _, ha2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
                hv89 hbu hvbv (mem_filter.mp (mem_erase.mp hc2).2).2.1 (mem_filter.mp (mem_erase.mp hc2).2).2.2
              have hez1 : ({z, wz} : Block) ≠ {u, w1} := fun heq => by
                have hm : u ∈ ({z, wz} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl; exact hz_ne_u rfl; exact hwzu rfl
              have hez2 : ({z, wz} : Block) ≠ {v, w2} := fun heq => by
                have hm : v ∈ ({z, wz} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl; exact hz_ne_v rfl; exact hwzv rfl
              have he12 : ({u, w1} : Block) ≠ {v, w2} := fun heq => by
                have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hw2B5
              refine solve3 cz c1 c2 z wz u w1 v w2 (mem_erase.mp hc1).1.symm (mem_erase.mp hc2).1.symm hc12
                haz ha1 ha2 hez1 hez2 he12 {u, v} hSurv2
                (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                (fun x hx hxS => by
                  have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                  have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                  have hx7 := hx7_2 x hx hxu hxv
                  have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                  subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
        · -- |V7| = 2, (V7 L \ B5).card ≤ 1
          have hV7_2 : (V7 L).card = 2 := by omega
          have hB5_ge1 : 1 ≤ (V7 L ∩ B5).card := by
            have := card_inter_add_card_sdiff (V7 L) B5; omega
          by_cases hexW : (V7 L \ B5).Nonempty
          · obtain ⟨z, hz⟩ := card_pos.mp hB5_ge1
            obtain ⟨w, hw⟩ := hexW
            have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
            have hw7 := (mem_sdiff.mp hw).1; have hwNB5 := (mem_sdiff.mp hw).2
            have hw7p : w ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hw7).2; omega⟩
            have hzw : z ≠ w := fun h => hwNB5 (h ▸ hzB5)
            have hV7_eq : V7 L = {z, w} := (eq_of_subset_of_card_le
              (insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hw7⟩) (by rw [card_pair hzw]; omega)).symm
            obtain ⟨cz, _, _, haz, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hw7p hwNB5
            have hC_ge2 : 2 ≤ (C_u.erase cz).card := by
              by_cases hm : cz ∈ C_u; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < (C_u.erase cz).card)
            obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hu89 hbu hubu (mem_filter.mp (mem_erase.mp hc1).2).2.1 (mem_filter.mp (mem_erase.mp hc1).2).2.2
            obtain ⟨w2, hw2B5, _, ha2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hv89 hbu hvbv (mem_filter.mp (mem_erase.mp hc2).2).2.1 (mem_filter.mp (mem_erase.mp hc2).2).2.2
            have hez1 : ({z, w} : Block) ≠ {u, w1} := fun heq => by
              have hm : w ∈ ({u, w1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · have h8 := (mem_filter.mp hu8).2; have h7 := (mem_filter.mp hw7).2; omega
              · exact hwNB5 hw1B5
            have hez2 : ({z, w} : Block) ≠ {v, w2} := fun heq => by
              have hm : w ∈ ({v, w2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · have h8 := (mem_filter.mp hv8).2; have h7 := (mem_filter.mp hw7).2; omega
              · exact hwNB5 hw2B5
            have he12 : ({u, w1} : Block) ≠ {v, w2} := fun heq => by
              have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hw2B5
            refine solve3 cz c1 c2 z w u w1 v w2 (mem_erase.mp hc1).1.symm (mem_erase.mp hc2).1.symm hc12
              haz ha1 ha2 hez1 hez2 he12 {u, v} hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_2 x hx hxu hxv
                have h7 := (mem_filter.mp hx7).2
                rw [hV7_eq, mem_insert, mem_singleton] at hx7
                rcases hx7 with rfl | rfl <;> simp <;> omega)
          · -- V7 L ⊆ B5 (card 2)
            have hsubB5 : ∀ x ∈ V7 L, x ∈ B5 := fun x hx => by
              by_contra hnb; exact hexW ⟨x, mem_sdiff.mpr ⟨hx, hnb⟩⟩
            obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
            have hV7_eq : V7 L = {z1, z2} := (eq_of_subset_of_card_le
              (insert_subset_iff.mpr ⟨hz1, singleton_subset_iff.mpr hz2⟩) (by rw [card_pair hz12]; omega)).symm
            obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < C_u.card)
            have mk_edge_u : EdgeAvail L c3 c1 u z1 := by
              have hzB5 := hsubB5 z1 hz1
              have hzu : z1 ≠ u := fun h => hu_nB5 (h ▸ hzB5)
              have hL2 : ({u, z1} : Block) ∈ L2 L :=
                pair_mem_L2_of_not_shared L hsize hcov hzu.symm (fun b hb ⟨hub, hzb⟩ => by
                  have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                  exact hu_nB5 (heq ▸ hub))
              have hu_nS : u ∉ supp L c3 c1 := fun hm => by
                obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c1 u).mp hm
                exact (mem_filter.mp hc1).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hb hub))))
              have hz_nS : z1 ∉ supp L c3 c1 := fun hm => by
                obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z1).mp hm
                have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                subst this; exact (mem_filter.mp hc1).2.2 hcb.symm
              exact ⟨hzu.symm, hL2, hu_nS, hz_nS⟩
            have mk_edge_v : EdgeAvail L c3 c2 v z2 := by
              have hzB5 := hsubB5 z2 hz2
              have hzv : z2 ≠ v := fun h => hv_nB5 (h ▸ hzB5)
              have hL2 : ({v, z2} : Block) ∈ L2 L :=
                pair_mem_L2_of_not_shared L hsize hcov hzv.symm (fun b hb ⟨hvb, hzb⟩ => by
                  have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                  exact hv_nB5 (heq ▸ hvb))
              have hv_nS : v ∉ supp L c3 c2 := fun hm => by
                obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c2 v).mp hm
                exact (mem_filter.mp hc2).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
              have hz_nS : z2 ∉ supp L c3 c2 := fun hm => by
                obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c2 z2).mp hm
                have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                subst this; exact (mem_filter.mp hc2).2.2 hcb.symm
              exact ⟨hzv.symm, hL2, hv_nS, hz_nS⟩
            have he12 : ({u, z1} : Block) ≠ {v, z2} := fun heq => by
              have hm : u ∈ ({v, z2} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 (hsubB5 u hz2)
            refine solve2 c1 c2 u z1 v z2 hc12 mk_edge_u mk_edge_v he12 {u, v} hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_2 x hx hxu hxv
                have h7 := (mem_filter.mp hx7).2
                rw [hV7_eq, mem_insert, mem_singleton] at hx7
                rcases hx7 with rfl | rfl <;> simp <;> omega)
  · -- bu ≠ bv
    have hL2_uv : ({u, v} : Block) ∈ L2 L :=
      pair_mem_L2_of_not_shared L hsize hcov huv (fun b hb ⟨hub, hvb⟩ =>
        hbubv ((hbu_uniq b hb hub).symm.trans (hbv_uniq b hb hvb)))
    set C_uv := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bu, hbu⟩ ∧ c ≠ c3 ⟨bv, hbv⟩)
    have hCuv_ge3 : 3 ≤ C_uv.card := by
      have hsub : univ \ {c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} ⊆ C_uv := fun c hc => by
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
        exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
      have hle2 : ({c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩} : Finset (Fin 5)))
      rw [card_univ, Fintype.card_fin] at h1
      exact (by omega : 3 ≤ (univ \ {c3 ⟨bu, hbu⟩, c3 ⟨bv, hbv⟩}).card).trans (card_le_card hsub)
    have mk_uv : ∀ c ∈ C_uv, EdgeAvail L c3 c u v := fun c hc => by
      have hu_nS : u ∉ supp L c3 c := fun hm => by
        obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c u).mp hm
        exact (mem_filter.mp hc).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hb hub))))
      have hv_nS : v ∉ supp L c3 c := fun hm => by
        obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v).mp hm
        exact (mem_filter.mp hc).2.2 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
      exact ⟨huv, hL2_uv, hu_nS, hv_nS⟩
    have hSurv2 : ({u, v} : Block).card ≤ 2 := (card_pair huv).le
    -- Local WLOG solver for (9, 8) with bu ≠ bv!
    have solve_98 : ∀ (u0 v0 : Fin 12) (huv0 : u0 ≠ v0)
        (hu0_89 : u0 ∈ V89 L) (hv0_89 : v0 ∈ V89 L)
        (hu0_9 : u0 ∈ V9 L) (hv0_8 : v0 ∈ V8 L)
        (bu0 bv0 : Block) (hbu0 : bu0 ∈ L3 L) (hbv0 : bv0 ∈ L3 L)
        (hu0_bu0 : u0 ∈ bu0) (hv0_bv0 : v0 ∈ bv0)
        (hu0_nB5 : u0 ∉ B5) (hv0_nB5 : v0 ∉ B5)
        (hV89_0 : V89 L = {u0, v0})
        (hbu0_uniq : ∀ b ∈ L3 L, u0 ∈ b → b = bu0)
        (hbv0_uniq : ∀ b ∈ L3 L, v0 ∈ b → b = bv0)
        (hL2_0 : ({u0, v0} : Block) ∈ L2 L),
        ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
      intro u0 v0 huv0 hu0_89 hv0_89 hu0_9 hv0_8 bu0 bv0 hbu0 hbv0 hu0_bu0 hv0_bv0 hu0_nB5 hv0_nB5
        hV89_0 hbu0_uniq hbv0_uniq hL2_0
      have hV9_0 : V9 L = {u0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu0_9) (by
        have hsub : V9 L ⊆ {u0, v0} := fun x hx =>
          hV89_0 ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        by_contra hgt
        have hv0_in : v0 ∈ V9 L := by
          by_contra hnv
          have : V9 L ⊆ {u0} := fun x hx => by
            have hm := hsub hx; rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl; exact mem_singleton_self _; exact (hnv hx).elim
          have := card_le_card this; rw [card_singleton] at this hgt; omega
        have h9 := (mem_filter.mp hv0_in).2; have h8 := (mem_filter.mp hv0_8).2; omega)).symm
      have hV8_0 : V8 L = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0_8) (by
        have hsub : V8 L ⊆ {u0, v0} := fun x hx =>
          hV89_0 ▸ mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
        by_contra hgt
        have hu0_in : u0 ∈ V8 L := by
          by_contra hnu
          have : V8 L ⊆ {v0} := fun x hx => by
            have hm := hsub hx; rw [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl; exact (hnu hx).elim; exact mem_singleton_self _
          have := card_le_card this; rw [card_singleton] at this hgt; omega
        have h8 := (mem_filter.mp hu0_in).2; have h9 := (mem_filter.mp hu0_9).2; omega)).symm
      have hx7_0 : ∀ x ∈ V7p L, x ≠ u0 → x ≠ v0 → x ∈ V7 L := fun x hx hxu hxv => by
        have hx89 : x ∉ V89 L := fun h => by
          rw [hV89_0, mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hxu rfl; exact hxv rfl
        have h7 := (mem_filter.mp hx).2
        have hlt8 : deg2 L x < 8 := Nat.lt_of_not_ge fun h => hx89 (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      set C_u0 := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bu0, hbu0⟩ ∧ c ≠ cB5)
      have hCu0_ge3 : 3 ≤ C_u0.card := by
        have hsub : univ \ {c3 ⟨bu0, hbu0⟩, cB5} ⊆ C_u0 := fun c hc => by
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
          exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
        have hle2 : ({c3 ⟨bu0, hbu0⟩, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bu0, hbu0⟩, cB5} : Finset (Fin 5)))
        rw [card_univ, Fintype.card_fin] at h1
        exact (by omega : 3 ≤ (univ \ {c3 ⟨bu0, hbu0⟩, cB5}).card).trans (card_le_card hsub)
      set C_v0 := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bv0, hbv0⟩ ∧ c ≠ cB5)
      have hCv0_ge3 : 3 ≤ C_v0.card := by
        have hsub : univ \ {c3 ⟨bv0, hbv0⟩, cB5} ⊆ C_v0 := fun c hc => by
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
          exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
        have hle2 : ({c3 ⟨bv0, hbv0⟩, cB5} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bv0, hbv0⟩, cB5} : Finset (Fin 5)))
        rw [card_univ, Fintype.card_fin] at h1
        exact (by omega : 3 ≤ (univ \ {c3 ⟨bv0, hbv0⟩, cB5}).card).trans (card_le_card hsub)
      set C_uv0 := univ.filter (fun c : Fin 5 => c ≠ c3 ⟨bu0, hbu0⟩ ∧ c ≠ c3 ⟨bv0, hbv0⟩)
      have hCuv0_ge3 : 3 ≤ C_uv0.card := by
        have hsub : univ \ {c3 ⟨bu0, hbu0⟩, c3 ⟨bv0, hbv0⟩} ⊆ C_uv0 := fun c hc => by
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
          exact mem_filter.mpr ⟨mem_univ _, hc.1, hc.2⟩
        have hle2 : ({c3 ⟨bu0, hbu0⟩, c3 ⟨bv0, hbv0⟩} : Finset (Fin 5)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have h1 := card_sdiff_add_card_eq_card (subset_univ ({c3 ⟨bu0, hbu0⟩, c3 ⟨bv0, hbv0⟩} : Finset (Fin 5)))
        rw [card_univ, Fintype.card_fin] at h1
        exact (by omega : 3 ≤ (univ \ {c3 ⟨bu0, hbu0⟩, c3 ⟨bv0, hbv0⟩}).card).trans (card_le_card hsub)
      have mk_uv0 : ∀ c ∈ C_uv0, EdgeAvail L c3 c u0 v0 := fun c hc => by
        have hu_nS : u0 ∉ supp L c3 c := fun hm => by
          obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c u0).mp hm
          exact (mem_filter.mp hc).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu0_uniq b hb hub))))
        have hv_nS : v0 ∉ supp L c3 c := fun hm => by
          obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c v0).mp hm
          exact (mem_filter.mp hc).2.2 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv0_uniq b hb hvb))))
        exact ⟨huv0, hL2_0, hu_nS, hv_nS⟩
      have hSurv0 : ({u0, v0} : Block).card ≤ 2 := (card_pair huv0).le
      by_cases hV7_0 : (V7 L).card = 0
      · obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C_uv0.card)
        have hCu0_ge2 : 2 ≤ (C_u0.erase c0).card := by
          by_cases hm : c0 ∈ C_u0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (C_u0.erase c0).card)
        obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
          hu0_89 hbu0 hu0_bu0 (mem_filter.mp (mem_erase.mp hc1).2).2.1 (mem_filter.mp (mem_erase.mp hc1).2).2.2
        have he12 : ({u0, v0} : Block) ≠ {u0, w1} := fun heq => by
          have hm : w1 ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
          rw [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl; exact hu0_nB5 hw1B5; exact hv0_nB5 hw1B5
        refine solve2 c0 c1 u0 v0 u0 w1 (mem_erase.mp hc1).1.symm (mk_uv0 c0 hc0) ha1 he12 {u0, v0} hSurv0
          (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
          (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
          (fun x hx hxS => by
            have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_insert_self _ _)
            have hxv : x ≠ v0 := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
            have hx7 := hx7_0 x hx hxu hxv
            rw [card_eq_zero.mp hV7_0] at hx7; exact (notMem_empty _ hx7).elim)
      · by_cases hV7_1 : (V7 L).card = 1
        · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hV7_1
          have hz7 : z ∈ V7 L := by rw [hz_eq]; exact mem_singleton_self z
          have hzu0 : z ≠ u0 := fun h => by have := (mem_filter.mp hu0_9).2; have := (mem_filter.mp hz7).2; subst h; omega
          have hzv0 : z ≠ v0 := fun h => by have := (mem_filter.mp hv0_8).2; have := (mem_filter.mp hz7).2; subst h; omega
          by_cases hzB5 : z ∈ B5
          · obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C_uv0.card)
            have hCu0_ge2 : 2 ≤ (C_u0.erase c0).card := by
              by_cases hm : c0 ∈ C_u0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (C_u0.erase c0).card)
            have hc1_in := (mem_erase.mp hc1).2
            have hL2_uz : ({u0, z} : Block) ∈ L2 L :=
              pair_mem_L2_of_not_shared L hsize hcov hzu0.symm (fun b hb ⟨hub, hzb⟩ => by
                have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
                exact hu0_nB5 (heq ▸ hub))
            have hu_nS : u0 ∉ supp L c3 c1 := fun hm => by
              obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c1 u0).mp hm
              exact (mem_filter.mp hc1_in).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu0_uniq b hb hub))))
            have hz_nS : z ∉ supp L c3 c1 := fun hm => by
              obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z).mp hm
              have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
              subst this; exact (mem_filter.mp hc1_in).2.2 hcb.symm
            have ha1 : EdgeAvail L c3 c1 u0 z := ⟨hzu0.symm, hL2_uz, hu_nS, hz_nS⟩
            have he12 : ({u0, v0} : Block) ≠ {u0, z} := fun heq => by
              have hm : z ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z)
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hzu0 rfl; exact hzv0 rfl
            refine solve2 c0 c1 u0 v0 u0 z (mem_erase.mp hc1).1.symm (mk_uv0 c0 hc0) ha1 he12 {u0, v0} hSurv0
              (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v0 := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_0 x hx hxu hxv
                have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
          · have h2p : 2 ≤ (V7p L).card := by
              have hsub : {u0, v0} ⊆ V7p L := fun q hq => by
                rw [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu0_9).2; omega⟩
                · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv0_8).2; omega⟩
              exact (card_pair huv0) ▸ card_le_card hsub
            obtain ⟨cz, wz, haz⟩ := V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2p hz7 hzB5
            have hCuv_ge2 : 2 ≤ (C_uv0.erase cz).card := by
              by_cases hm : cz ∈ C_uv0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (C_uv0.erase cz).card)
            by_cases hwzu : wz = u0
            · subst wz
              have he12 : ({z, u0} : Block) ≠ {u0, v0} := fun heq => by
                have hm : z ∈ ({u0, v0} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hzu0 rfl; exact hzv0 rfl
              refine solve2 cz c0 z u0 u0 v0 (mem_erase.mp hc0).1.symm haz (mk_uv0 c0 (mem_erase.mp hc0).2) he12 {u0, v0} hSurv0
                (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
                (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
                (fun x hx hxS => by
                  have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_insert_self _ _)
                  have hxv : x ≠ v0 := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                  have hx7 := hx7_0 x hx hxu hxv
                  have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                  subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
            · have hCu0_ge1 : 1 ≤ ((C_u0.erase cz).erase c0).card := by
                have h1 : 2 ≤ (C_u0.erase cz).card := by
                  by_cases hm : cz ∈ C_u0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                by_cases hm : c0 ∈ C_u0.erase cz; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              obtain ⟨c1, hc1⟩ := card_pos.mp hCu0_ge1
              have hc1_c0 : c1 ≠ c0 := (mem_erase.mp hc1).1
              have hc1_cz : c1 ≠ cz := (mem_erase.mp (mem_erase.mp hc1).2).1
              have hc1_in := (mem_erase.mp (mem_erase.mp hc1).2).2
              obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
                hu0_89 hbu0 hu0_bu0 (mem_filter.mp hc1_in).2.1 (mem_filter.mp hc1_in).2.2
              have hez0 : ({z, wz} : Block) ≠ {u0, v0} := fun heq => by
                have hm : z ∈ ({u0, v0} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hzu0 rfl; exact hzv0 rfl
              have hez1 : ({z, wz} : Block) ≠ {u0, w1} := fun heq => by
                have hm : u0 ∈ ({z, wz} : Block) := heq ▸ mem_insert_self _ _
                rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hzu0 rfl; exact hwzu rfl
              have he01 : ({u0, v0} : Block) ≠ {u0, w1} := fun heq => by
                have hm : w1 ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
                rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu0_nB5 hw1B5; exact hv0_nB5 hw1B5
              refine solve3 cz c0 c1 z wz u0 v0 u0 w1 (mem_erase.mp hc0).1.symm hc1_cz.symm hc1_c0.symm
                haz (mk_uv0 c0 (mem_erase.mp hc0).2) ha1 hez0 hez1 he01 {u0, v0} hSurv0
                (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
                (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
                (fun x hx hxS => by
                  have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_insert_self _ _)
                  have hxv : x ≠ v0 := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                  have hx7 := hx7_0 x hx hxu hxv
                  have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                  subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
        · -- |V7| = 2 in (9, 8): (V7 L \ B5).card ≤ 1!
          have hV7_2 : (V7 L).card = 2 := by omega
          have hW_le1 := V9_V8_no_two_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u huv0 hu0_9 hv0_8
          have hB5_ge1 : 1 ≤ (V7 L ∩ B5).card := by
            have := card_inter_add_card_sdiff (V7 L) B5; omega
          by_cases hexW : (V7 L \ B5).Nonempty
          · obtain ⟨z, hz⟩ := card_pos.mp hB5_ge1
            obtain ⟨w, hw⟩ := hexW
            have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
            have hw7 := (mem_sdiff.mp hw).1; have hwNB5 := (mem_sdiff.mp hw).2
            have hw7p : w ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hw7).2; omega⟩
            have hzw : z ≠ w := fun h => hwNB5 (h ▸ hzB5)
            have hV7_eq : V7 L = {z, w} := (eq_of_subset_of_card_le
              (insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hw7⟩) (by rw [card_pair hzw]; omega)).symm
            obtain ⟨cz, _, _, haz, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hw7p hwNB5
            have hCuv_ge2 : 2 ≤ (C_uv0.erase cz).card := by
              by_cases hm : cz ∈ C_uv0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (C_uv0.erase cz).card)
            have hCu0_ge1 : 1 ≤ ((C_u0.erase cz).erase c0).card := by
              have h1 : 2 ≤ (C_u0.erase cz).card := by
                by_cases hm : cz ∈ C_u0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              by_cases hm : c0 ∈ C_u0.erase cz; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c1, hc1⟩ := card_pos.mp hCu0_ge1
            have hc1_c0 : c1 ≠ c0 := (mem_erase.mp hc1).1
            have hc1_cz : c1 ≠ cz := (mem_erase.mp (mem_erase.mp hc1).2).1
            have hc1_in := (mem_erase.mp (mem_erase.mp hc1).2).2
            obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
              hu0_89 hbu0 hu0_bu0 (mem_filter.mp hc1_in).2.1 (mem_filter.mp hc1_in).2.2
            have hez0 : ({z, w} : Block) ≠ {u0, v0} := fun heq => by
              have hm : z ∈ ({u0, v0} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl; exact hu0_nB5 hzB5; exact hv0_nB5 hzB5
            have hez1 : ({z, w} : Block) ≠ {u0, w1} := fun heq => by
              have hm : w ∈ ({u0, w1} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
              rw [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl
              · have h9 := (mem_filter.mp hu0_9).2; have h7 := (mem_filter.mp hw7).2; omega
              · exact hwNB5 hw1B5
            have he01 : ({u0, v0} : Block) ≠ {u0, w1} := fun heq => by
              have hm : w1 ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu0_nB5 hw1B5; exact hv0_nB5 hw1B5
            refine solve3 cz c0 c1 z w u0 v0 u0 w1 (mem_erase.mp hc0).1.symm hc1_cz.symm hc1_c0.symm
              haz (mk_uv0 c0 (mem_erase.mp hc0).2) ha1 hez0 hez1 he01 {u0, v0} hSurv0
              (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v0 := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_0 x hx hxu hxv
                have h7 := (mem_filter.mp hx7).2
                rw [hV7_eq, mem_insert, mem_singleton] at hx7
                rcases hx7 with rfl | rfl <;> simp <;> omega)
          · -- V7 L ⊆ B5 (card 2) in (9, 8)
            have hsubB5 : ∀ x ∈ V7 L, x ∈ B5 := fun x hx => by
              by_contra hnb; exact hexW ⟨x, mem_sdiff.mpr ⟨hx, hnb⟩⟩
            obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
            have hV7_eq : V7 L = {z1, z2} := (eq_of_subset_of_card_le
              (insert_subset_iff.mpr ⟨hz1, singleton_subset_iff.mpr hz2⟩) (by rw [card_pair hz12]; omega)).symm
            obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < C_u0.card)
            have hCv0_ge2 : 2 ≤ (C_v0.erase c1).card := by
              by_cases hm : c1 ∈ C_v0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (C_v0.erase c1).card)
            have hc2_in := (mem_erase.mp hc2).2
            have hCuv0_ge1 : 1 ≤ ((C_uv0.erase c1).erase c2).card := by
              have h1 : 2 ≤ (C_uv0.erase c1).card := by
                by_cases hm : c1 ∈ C_uv0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
              by_cases hm : c2 ∈ C_uv0.erase c1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c0, hc0⟩ := card_pos.mp hCuv0_ge1
            have hc0_c2 : c0 ≠ c2 := (mem_erase.mp hc0).1
            have hc0_c1 : c0 ≠ c1 := (mem_erase.mp (mem_erase.mp hc0).2).1
            have hc0_in := (mem_erase.mp (mem_erase.mp hc0).2).2
            have ha1 : EdgeAvail L c3 c1 u0 z1 := by
              have hzB5 := hsubB5 z1 hz1
              have hzu : z1 ≠ u0 := fun h => hu0_nB5 (h ▸ hzB5)
              have hL2 : ({u0, z1} : Block) ∈ L2 L :=
                pair_mem_L2_of_not_shared L hsize hcov hzu.symm (fun b hb ⟨hub, hzb⟩ => by
                  have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                  exact hu0_nB5 (heq ▸ hub))
              have hu_nS : u0 ∉ supp L c3 c1 := fun hm => by
                obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c1 u0).mp hm
                exact (mem_filter.mp hc1).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu0_uniq b hb hub))))
              have hz_nS : z1 ∉ supp L c3 c1 := fun hm => by
                obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z1).mp hm
                have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                subst this; exact (mem_filter.mp hc1).2.2 hcb.symm
              exact ⟨hzu.symm, hL2, hu_nS, hz_nS⟩
            have ha2 : EdgeAvail L c3 c2 v0 z2 := by
              have hzB5 := hsubB5 z2 hz2
              have hzv : z2 ≠ v0 := fun h => hv0_nB5 (h ▸ hzB5)
              have hL2 : ({v0, z2} : Block) ∈ L2 L :=
                pair_mem_L2_of_not_shared L hsize hcov hzv.symm (fun b hb ⟨hvb, hzb⟩ => by
                  have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                  exact hv0_nB5 (heq ▸ hvb))
              have hv_nS : v0 ∉ supp L c3 c2 := fun hm => by
                obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c2 v0).mp hm
                exact (mem_filter.mp hc2_in).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv0_uniq b hb hvb))))
              have hz_nS : z2 ∉ supp L c3 c2 := fun hm => by
                obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c2 z2).mp hm
                have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                subst this; exact (mem_filter.mp hc2_in).2.2 hcb.symm
              exact ⟨hzv.symm, hL2, hv_nS, hz_nS⟩
            have he12 : ({u0, z1} : Block) ≠ {v0, z2} := fun heq => by
              have hm : u0 ∈ ({v0, z2} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv0 rfl; exact hu0_nB5 (hsubB5 u0 hz2)
            have he10 : ({u0, z1} : Block) ≠ {u0, v0} := fun heq => by
              have hm : z1 ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z1)
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu0_nB5 (hsubB5 z1 hz1); exact hv0_nB5 (hsubB5 z1 hz1)
            have he20 : ({v0, z2} : Block) ≠ {u0, v0} := fun heq => by
              have hm : z2 ∈ ({u0, v0} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z2)
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu0_nB5 (hsubB5 z2 hz2); exact hv0_nB5 (hsubB5 z2 hz2)
            refine solve3 c1 c2 c0 u0 z1 v0 z2 u0 v0 (mem_erase.mp hc2).1.symm hc0_c1.symm hc0_c2.symm
              ha1 ha2 (mk_uv0 c0 hc0_in) he12 he10 he20 {u0} (by simp)
              (fun x hx => by rw [hV9_0, mem_singleton] at hx; subst hx; simp)
              (fun x hx => by rw [hV8_0, mem_singleton] at hx; subst hx; simp; try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u0 := fun h => hxS (h ▸ mem_singleton_self u0)
                by_cases hxv : x = v0
                · subst hxv; have h8 := (mem_filter.mp hv0_8).2; simp; omega
                · have hx7 := hx7_0 x hx hxu hxv
                  have h7 := (mem_filter.mp hx7).2
                  rw [hV7_eq, mem_insert, mem_singleton] at hx7
                  rcases hx7 with rfl | rfl <;> simp <;> omega)
    -- Now dispatch all 4 (V9/V8 x V9/V8) combinations for bu ≠ bv!
    by_cases hu9 : u ∈ V9 L
    · by_cases hv9 : v ∈ V9 L
      · -- (9, 9) with bu ≠ bv
        have hV9_eq : V9 L = {u, v} := (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hu9, singleton_subset_iff.mpr hv9⟩) (by
            have : V9 L ⊆ V89 L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
            exact (card_le_card this).trans (by rw [card_pair huv, h89_2]))).symm
        have hV8_emp : V8 L = ∅ := subset_empty.mp fun x hx => by
          have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
          rw [hV89_eq, mem_insert, mem_singleton] at hx89
          rcases hx89 with rfl | rfl
          · have := (mem_filter.mp hu9).2; have := (mem_filter.mp hx).2; omega
          · have := (mem_filter.mp hv9).2; have := (mem_filter.mp hx).2; omega
        have hV7W_0 := V9_two_no_V7_W L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u huv hu9 hv9
        have hV7_le1 : (V7 L).card ≤ 1 := by have hV9_2 : (V9 L).card = 2 := (by rw [hV9_eq, card_pair huv]); omega
        obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C_uv.card)
        have hCu_ge2 : 2 ≤ (C_u.erase c0).card := by
          by_cases hm : c0 ∈ C_u; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (C_u.erase c0).card)
        have hc1_c0 := (mem_erase.mp hc1).1
        have hc1_in := (mem_erase.mp hc1).2
        have hCv_ge1 : 1 ≤ ((C_v.erase c0).erase c1).card := by
          have h1 : 2 ≤ (C_v.erase c0).card := by
            by_cases hm : c0 ∈ C_v; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
          by_cases hm : c1 ∈ C_v.erase c0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
        obtain ⟨c2, hc2⟩ := card_pos.mp hCv_ge1
        have hc2_c1 := (mem_erase.mp hc2).1
        have hc2_c0 := (mem_erase.mp (mem_erase.mp hc2).2).1
        have hc2_in := (mem_erase.mp (mem_erase.mp hc2).2).2
        obtain ⟨w2, hw2B5, _, ha2⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
          hv89 hbv hvbv (mem_filter.mp hc2_in).2.1 (mem_filter.mp hc2_in).2.2
        by_cases hV7_0 : (V7 L).card = 0
        · obtain ⟨w1, hw1B5, _, ha1⟩ := V89_avail_B5 L hsize hlin hcov hw12 hB5L hB5c c3 hc3
            hu89 hbu hubu (mem_filter.mp hc1_in).2.1 (mem_filter.mp hc1_in).2.2
          have he01 : ({u, v} : Block) ≠ {u, w1} := fun heq => by
            have hm : w1 ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hw1B5; exact hv_nB5 hw1B5
          have he02 : ({u, v} : Block) ≠ {v, w2} := fun heq => by
            have hm : w2 ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w2)
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hw2B5; exact hv_nB5 hw2B5
          have he12 : ({u, w1} : Block) ≠ {v, w2} := fun heq => by
            have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hw2B5
          refine solve3 c0 c1 c2 u v u w1 v w2 hc1_c0.symm hc2_c0.symm hc2_c1.symm
            (mk_uv c0 hc0) ha1 ha2 he01 he02 he12 {u, v} hSurv2
            (fun x hx => by rw [hV9_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp)
            (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx hxS => by
              have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
              have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
              have hx7 := hx7_2 x hx hxu hxv
              rw [card_eq_zero.mp hV7_0] at hx7; exact (notMem_empty _ hx7).elim)
        · have hV7_1 : (V7 L).card = 1 := by omega
          obtain ⟨z, hz_eq⟩ := card_eq_one.mp hV7_1
          have hz7 : z ∈ V7 L := by rw [hz_eq]; exact mem_singleton_self z
          have hzB5 : z ∈ B5 := by
            by_contra hnb
            have : 1 ≤ (V7 L \ B5).card := card_pos.mpr ⟨z, mem_sdiff.mpr ⟨hz7, hnb⟩⟩
            omega
          have hzu : z ≠ u := fun h => hu_nB5 (h ▸ hzB5)
          have hzv : z ≠ v := fun h => hv_nB5 (h ▸ hzB5)
          have ha1 : EdgeAvail L c3 c1 u z := by
            have hL2 : ({u, z} : Block) ∈ L2 L :=
              pair_mem_L2_of_not_shared L hsize hcov hzu.symm (fun b hb ⟨hub, hzb⟩ => by
                have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
                exact hu_nB5 (heq ▸ hub))
            have hu_nS : u ∉ supp L c3 c1 := fun hm => by
              obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c1 u).mp hm
              exact (mem_filter.mp hc1_in).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hb hub))))
            have hz_nS : z ∉ supp L c3 c1 := fun hm => by
              obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z).mp hm
              have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz7).2 b hb hzb
              subst this; exact (mem_filter.mp hc1_in).2.2 hcb.symm
            exact ⟨hzu.symm, hL2, hu_nS, hz_nS⟩
          have he01 : ({u, v} : Block) ≠ {u, z} := fun heq => by
            have hm : z ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self z)
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hzB5; exact hv_nB5 hzB5
          have he02 : ({u, v} : Block) ≠ {v, w2} := fun heq => by
            have hm : w2 ∈ ({u, v} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w2)
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hw2B5; exact hv_nB5 hw2B5
          have he12 : ({u, z} : Block) ≠ {v, w2} := fun heq => by
            have hm : u ∈ ({v, w2} : Block) := heq ▸ mem_insert_self _ _
            rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 hw2B5
          refine solve3 c0 c1 c2 u v u z v w2 hc1_c0.symm hc2_c0.symm hc2_c1.symm
            (mk_uv c0 hc0) ha1 ha2 he01 he02 he12 {u, v} hSurv2
            (fun x hx => by rw [hV9_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp)
            (fun x hx => by rw [hV8_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx hxS => by
              have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
              have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
              have hx7 := hx7_2 x hx hxu hxv
              have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
              subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
      · have hv8 : v ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hv89).2; have := hle9 v; have hne9 : deg2 L v ≠ 9 := fun h => hv9 (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
        exact solve_98 u v huv hu89 hv89 hu9 hv8 bu bv hbu hbv hubu hvbv hu_nB5 hv_nB5
          hV89_eq hbu_uniq hbv_uniq hL2_uv
    · have hu8 : u ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by
        have := (mem_filter.mp hu89).2; have := hle9 u; have hne9 : deg2 L u ≠ 9 := fun h => hu9 (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
      by_cases hv9 : v ∈ V9 L
      · exact solve_98 v u huv.symm hv89 hu89 hv9 hu8 bv bu hbv hbu hvbv hubu hv_nB5 hu_nB5
          (by rw [hV89_eq, pair_comm]) hbv_uniq hbu_uniq (by rw [pair_comm]; exact hL2_uv)
      · -- (8, 8) with bu ≠ bv
        have hv8 : v ∈ V8 L := mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hv89).2; have := hle9 v; have hne9 : deg2 L v ≠ 9 := fun h => hv9 (mem_filter.mpr ⟨mem_univ _, h⟩); omega⟩
        have hV9_emp : V9 L = ∅ := subset_empty.mp fun x hx => by
          have hx89 : x ∈ V89 L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
          rw [hV89_eq, mem_insert, mem_singleton] at hx89
          rcases hx89 with rfl | rfl; exact (hu9 hx).elim; exact (hv9 hx).elim
        have hV8_eq : V8 L = {u, v} := (eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hu8, singleton_subset_iff.mpr hv8⟩) (by
            have : V8 L ⊆ V89 L := fun x hx => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hx).2; omega⟩
            exact (card_le_card this).trans (by rw [card_pair huv, h89_2]))).symm
        by_cases hV7_0 : (V7 L).card = 0
        · obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C_uv.card)
          refine solve1 c0 u v (mk_uv c0 hc0) {u, v} hSurv2
            (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
            (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp)
            (fun x hx hxS => by
              have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
              have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
              have hx7 := hx7_2 x hx hxu hxv
              rw [card_eq_zero.mp hV7_0] at hx7; exact (notMem_empty _ hx7).elim)
        · by_cases hV7_1 : (V7 L).card = 1
          · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hV7_1
            have hz7 : z ∈ V7 L := by rw [hz_eq]; exact mem_singleton_self z
            have hzu : z ≠ u := fun h => by have := (mem_filter.mp hu8).2; have := (mem_filter.mp hz7).2; subst h; omega
            have hzv : z ≠ v := fun h => by have := (mem_filter.mp hv8).2; have := (mem_filter.mp hz7).2; subst h; omega
            have hexz : ∃ cz wz, EdgeAvail L c3 cz z wz := by
              by_cases hzB5 : z ∈ B5
              · have h3p : 3 ≤ (V7p L).card := by
                  have hsub : {u, v, z} ⊆ V7p L := fun q hq => by
                    simp only [mem_insert, mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu8).2; omega⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hz7).2; omega⟩
                  have hc3 : ({u, v, z} : Block).card = 3 := by
                    rw [card_insert_of_notMem (by simp [huv, hzu.symm]), card_pair hzv.symm]
                  exact hc3 ▸ card_le_card hsub
                exact V7_B5_avail_of_V7p_ge_3 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 hB5L hB5c hB5u c3 hc3 h3p hz7 hzB5
              · have h2p : 2 ≤ (V7p L).card := by
                  have hsub : {u, v} ⊆ V7p L := fun q hq => by
                    rw [mem_insert, mem_singleton] at hq
                    rcases hq with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hu8).2; omega⟩
                    · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv8).2; omega⟩
                  exact (card_pair huv) ▸ card_le_card hsub
                exact V7_W_avail_of_V7p_ge_2 L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 h2p hz7 hzB5
            obtain ⟨cz, wz, haz⟩ := hexz
            have hCuv_ge2 : 2 ≤ (C_uv.erase cz).card := by
              by_cases hm : cz ∈ C_uv; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
            obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (C_uv.erase cz).card)
            have hez0 : ({z, wz} : Block) ≠ {u, v} := fun heq => by
              have hm : z ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
              rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hzu rfl; exact hzv rfl
            refine solve2 cz c0 z wz u v (mem_erase.mp hc0).1.symm haz (mk_uv c0 (mem_erase.mp hc0).2) hez0 {u, v} hSurv2
              (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
              (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
              (fun x hx hxS => by
                have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                have hx7 := hx7_2 x hx hxu hxv
                have hxz : x = z := by rw [hz_eq, mem_singleton] at hx7; exact hx7
                subst hxz; have h7 := (mem_filter.mp hz7).2; simp; omega)
          · -- (8, 8) with bu ≠ bv and |V7| = 2
            have hV7_2 : (V7 L).card = 2 := by omega
            by_cases hexB5 : (V7 L ∩ B5).Nonempty
            · by_cases hexW : (V7 L \ B5).Nonempty
              · obtain ⟨z, hz⟩ := hexB5
                obtain ⟨w, hw⟩ := hexW
                have hz7 := (mem_inter.mp hz).1; have hzB5 := (mem_inter.mp hz).2
                have hw7 := (mem_sdiff.mp hw).1; have hwNB5 := (mem_sdiff.mp hw).2
                have hw7p : w ∈ V7p L := mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hw7).2; omega⟩
                have hzw : z ≠ w := fun h => hwNB5 (h ▸ hzB5)
                have hV7_eq : V7 L = {z, w} := (eq_of_subset_of_card_le
                  (insert_subset_iff.mpr ⟨hz7, singleton_subset_iff.mpr hw7⟩) (by rw [card_pair hzw]; omega)).symm
                obtain ⟨cz, _, _, haz, _⟩ := V7_B5_with_V7p_W_edge L hsize hlin hcov hB5L hB5c c3 hz7 hzB5 hw7p hwNB5
                have hCuv_ge2 : 2 ≤ (C_uv.erase cz).card := by
                  by_cases hm : cz ∈ C_uv; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (C_uv.erase cz).card)
                have hezw : ({z, w} : Block) ≠ {u, v} := fun heq => by
                  have hm : z ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hu_nB5 hzB5; exact hv_nB5 hzB5
                refine solve2 cz c0 z w u v (mem_erase.mp hc0).1.symm haz (mk_uv c0 (mem_erase.mp hc0).2) hezw {u, v} hSurv2
                  (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                  (fun x hx hxS => by
                    have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                    have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                    have hx7 := hx7_2 x hx hxu hxv
                    have h7 := (mem_filter.mp hx7).2
                    rw [hV7_eq, mem_insert, mem_singleton] at hx7
                    rcases hx7 with rfl | rfl <;> simp <;> omega)
              · -- V7 L ⊆ B5 (card 2) in (8, 8)
                have hsubB5 : ∀ x ∈ V7 L, x ∈ B5 := fun x hx => by
                  by_contra hnb; exact hexW ⟨x, mem_sdiff.mpr ⟨hx, hnb⟩⟩
                obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
                have hV7_eq : V7 L = {z1, z2} := (eq_of_subset_of_card_le
                  (insert_subset_iff.mpr ⟨hz1, singleton_subset_iff.mpr hz2⟩) (by rw [card_pair hz12]; omega)).symm
                obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < C_u.card)
                have hCv_ge2 : 2 ≤ (C_v.erase c1).card := by
                  by_cases hm : c1 ∈ C_v; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (C_v.erase c1).card)
                have hc2_in := (mem_erase.mp hc2).2
                have ha1 : EdgeAvail L c3 c1 u z1 := by
                  have hzB5 := hsubB5 z1 hz1
                  have hzu : z1 ≠ u := fun h => hu_nB5 (h ▸ hzB5)
                  have hL2 : ({u, z1} : Block) ∈ L2 L :=
                    pair_mem_L2_of_not_shared L hsize hcov hzu.symm (fun b hb ⟨hub, hzb⟩ => by
                      have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                      exact hu_nB5 (heq ▸ hub))
                  have hu_nS : u ∉ supp L c3 c1 := fun hm => by
                    obtain ⟨b, hb, hub, hcb⟩ := (mem_supp_iff L c3 c1 u).mp hm
                    exact (mem_filter.mp hc1).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbu_uniq b hb hub))))
                  have hz_nS : z1 ∉ supp L c3 c1 := fun hm => by
                    obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c1 z1).mp hm
                    have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz1).2 b hb hzb
                    subst this; exact (mem_filter.mp hc1).2.2 hcb.symm
                  exact ⟨hzu.symm, hL2, hu_nS, hz_nS⟩
                have ha2 : EdgeAvail L c3 c2 v z2 := by
                  have hzB5 := hsubB5 z2 hz2
                  have hzv : z2 ≠ v := fun h => hv_nB5 (h ▸ hzB5)
                  have hL2 : ({v, z2} : Block) ∈ L2 L :=
                    pair_mem_L2_of_not_shared L hsize hcov hzv.symm (fun b hb ⟨hvb, hzb⟩ => by
                      have heq : b = B5 := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                      exact hv_nB5 (heq ▸ hvb))
                  have hv_nS : v ∉ supp L c3 c2 := fun hm => by
                    obtain ⟨b, hb, hvb, hcb⟩ := (mem_supp_iff L c3 c2 v).mp hm
                    exact (mem_filter.mp hc2_in).2.1 (hcb.symm.trans (congrArg c3 (Subtype.ext (hbv_uniq b hb hvb))))
                  have hz_nS : z2 ∉ supp L c3 c2 := fun hm => by
                    obtain ⟨b, hb, hzb, hcb⟩ := (mem_supp_iff L c3 c2 z2).mp hm
                    have := (deg2_le_7_of_mem_B5 L hsize hlin hcov hB5L hB5c hzB5).2 (mem_filter.mp hz2).2 b hb hzb
                    subst this; exact (mem_filter.mp hc2_in).2.2 hcb.symm
                  exact ⟨hzv.symm, hL2, hv_nS, hz_nS⟩
                have he12 : ({u, z1} : Block) ≠ {v, z2} := fun heq => by
                  have hm : u ∈ ({v, z2} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hu_nB5 (hsubB5 u hz2)
                refine solve2 c1 c2 u z1 v z2 (mem_erase.mp hc2).1.symm ha1 ha2 he12 {u, v} hSurv2
                  (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                  (fun x hx hxS => by
                    have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                    have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                    have hx7 := hx7_2 x hx hxu hxv
                    have h7 := (mem_filter.mp hx7).2
                    rw [hV7_eq, mem_insert, mem_singleton] at hx7
                    rcases hx7 with rfl | rfl <;> simp <;> omega)
            · -- V7 L ⊆ W (card 2) in (8, 8) with bu ≠ bv
              have hsubW : ∀ x ∈ V7 L, x ∉ B5 := fun x hx hB => hexB5 ⟨x, mem_inter.mpr ⟨hx, hB⟩⟩
              obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (V7 L).card)
              have hV7_eq : V7 L = {z1, z2} := (eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨hz1, singleton_subset_iff.mpr hz2⟩) (by rw [card_pair hz12]; omega)).symm
              have hz1_nu : z1 ≠ u := fun h => by have := (mem_filter.mp hu8).2; have := (mem_filter.mp hz1).2; subst h; omega
              have hz1_nv : z1 ≠ v := fun h => by have := (mem_filter.mp hv8).2; have := (mem_filter.mp hz1).2; subst h; omega
              have hz2_nu : z2 ≠ u := fun h => by have := (mem_filter.mp hu8).2; have := (mem_filter.mp hz2).2; subst h; omega
              have hz2_nv : z2 ≠ v := fun h => by have := (mem_filter.mp hv8).2; have := (mem_filter.mp hz2).2; subst h; omega
              rcases V7_W_pair_avail L hsize hlin hcov hle5 hB5L hB5c hB5u c3 hc3 hz12
                  hz1 (hsubW z1 hz1) hz2 (hsubW z2 hz2) with ⟨cz, haz⟩ | ⟨c1, c2, w1, w2, hc12, ha1, ha2⟩
              · have hCuv_ge2 : 2 ≤ (C_uv.erase cz).card := by
                  by_cases hm : cz ∈ C_uv; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < (C_uv.erase cz).card)
                have hez0 : ({z1, z2} : Block) ≠ {u, v} := fun heq => by
                  have hm : z1 ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hz1_nu rfl; exact hz1_nv rfl
                refine solve2 cz c0 z1 z2 u v (mem_erase.mp hc0).1.symm haz (mk_uv c0 (mem_erase.mp hc0).2) hez0 {u, v} hSurv2
                  (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                  (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                  (fun x hx hxS => by
                    have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                    have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                    have hx7 := hx7_2 x hx hxu hxv
                    have h7 := (mem_filter.mp hx7).2
                    rw [hV7_eq, mem_insert, mem_singleton] at hx7
                    rcases hx7 with rfl | rfl <;> simp <;> omega)
              · have hCuv_ge1 : 1 ≤ ((C_uv.erase c1).erase c2).card := by
                  have h1 : 2 ≤ (C_uv.erase c1).card := by
                    by_cases hm : c1 ∈ C_uv; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                  by_cases hm : c2 ∈ C_uv.erase c1; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
                obtain ⟨c0, hc0⟩ := card_pos.mp hCuv_ge1
                have hc0_c2 := (mem_erase.mp hc0).1
                have hc0_c1 := (mem_erase.mp (mem_erase.mp hc0).2).1
                have hc0_in := (mem_erase.mp (mem_erase.mp hc0).2).2
                have he10 : ({z1, w1} : Block) ≠ {u, v} := fun heq => by
                  have hm : z1 ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hz1_nu rfl; exact hz1_nv rfl
                have he20 : ({z2, w2} : Block) ≠ {u, v} := fun heq => by
                  have hm : z2 ∈ ({u, v} : Block) := heq ▸ mem_insert_self _ _
                  rw [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hz2_nu rfl; exact hz2_nv rfl
                by_cases he12 : ({z1, w1} : Block) = {z2, w2}
                · refine solve2 c1 c0 z1 w1 u v hc0_c1.symm ha1 (mk_uv c0 hc0_in) he10 {u, v} hSurv2
                    (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                    (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                    (fun x hx hxS => by
                      have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                      have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                      have hx7 := hx7_2 x hx hxu hxv
                      have h7 := (mem_filter.mp hx7).2
                      rw [hV7_eq, mem_insert, mem_singleton] at hx7
                      rcases hx7 with rfl | rfl
                      · simp; omega
                      · have hm : x ∈ ({z1, w1} : Block) := he12 ▸ mem_insert_self _ _
                        simp [hm]; omega)
                · refine solve3 c1 c2 c0 z1 w1 z2 w2 u v hc12 hc0_c1.symm hc0_c2.symm
                    ha1 ha2 (mk_uv c0 hc0_in) he12 he10 he20 {u, v} hSurv2
                    (fun x hx => by rw [hV9_emp] at hx; exact (notMem_empty _ hx).elim)
                    (fun x hx => by rw [hV8_eq, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp <;> try omega)
                    (fun x hx hxS => by
                      have hxu : x ≠ u := fun h => hxS (h ▸ mem_insert_self _ _)
                      have hxv : x ≠ v := fun h => hxS (mem_insert_of_mem (mem_singleton.mpr h))
                      have hx7 := hx7_2 x hx hxu hxv
                      have h7 := (mem_filter.mp hx7).2
                      rw [hV7_eq, mem_insert, mem_singleton] at hx7
                      rcases hx7 with rfl | rfl <;> simp <;> omega)


private theorem solve_h2_core (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hn5 : (L.filter fun b => b.card = 5).card = 1)
    (hL28 : 28 ≤ L.card) (hL35 : L.card ≤ 35)
    (hw12 : ((L3 L).biUnion id).card = 12)
    (h5col : ∃ c3 : ↑(L3 L) → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨B5, hB5L, hB5c, hB5u⟩ := unique_B5_of_n5 L hn5
  obtain ⟨c3, hc3⟩ := h5col
  by_cases htrap : ∃ v ∈ V9 L, ¬ ∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      ({v, w1} : Block) ≠ {v, w2} ∧ EdgeAvail L c3 c1 v w1 ∧ EdgeAvail L c3 c2 v w2
  · obtain ⟨v, hv9, htr⟩ := htrap
    exact V9_one_edge_trap_close L hsize hlin hcov hle5 hn5 hw12 hB5L hB5c hB5u c3 hc3 hv9 htr
  push Not at htrap
  have hv9_two : ∀ v ∈ V9 L, ∃ c1 c2 : Fin 5, ∃ w1 w2 : Fin 12, c1 ≠ c2 ∧
      ({v, w1} : Block) ≠ {v, w2} ∧ EdgeAvail L c3 c1 v w1 ∧ EdgeAvail L c3 c2 v w2 := htrap
  have hle9 : ∀ v : Fin 12, deg2 L v ≤ 9 := E19H1H2Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12
  have hV89_le2 := V89_card_le_two L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  obtain ⟨hV7p_le4, hweight⟩ := V7p_bounds L hsize hlin hcov hle5 hn5 hL28 hL35 hw12
  have hB5_mem : B5 ∈ L3 L := mem_filter.mpr ⟨hB5L, by omega⟩
  have hV89_cases : (V89 L).card = 0 ∨ (V89 L).card = 1 ∨ (V89 L).card = 2 := by omega
  rcases hV89_cases with h89_0 | h89_1 | h89_2
  · exact solve_h2_case0 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 B5 hB5L hB5c hB5u c3 hc3 hle9 hV89_le2 hV7p_le4 hweight h89_0
  · exact solve_h2_case1 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 B5 hB5L hB5c hB5u c3 hc3 hv9_two hle9 hV89_le2 hV7p_le4 hweight hB5_mem h89_1
  · exact solve_h2_case2 L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 B5 hB5L hB5c hB5u c3 hc3 hv9_two hle9 hV89_le2 hV7p_le4 hweight hB5_mem h89_2

end E19H2Leaf

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro L hsize hlin hcov hle5 hn5 hL28 hL35 _hm6 _hm15 hw12 _h4col h5col _hMpack
  exact E19H2Leaf.solve_h2_core L hsize hlin hcov hle5 hn5 hL28 hL35 hw12 h5col

