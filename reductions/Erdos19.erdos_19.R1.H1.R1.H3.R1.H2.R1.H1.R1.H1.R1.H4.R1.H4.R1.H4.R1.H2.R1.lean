import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1` (`n = 13`, `max|b| <= 4` without `3x4` disjoint)

Splits `P.H4.R1.H2` (`max|b| <= 4`, no three pairwise-disjoint 4-blocks, `12 <= |W|`, `hMcore`)
by the number of 4-blocks `n_4` with exact pair-count lower bounds on `|L_3|`:
- `H1`: `n_4 = 0` (`∀ b ∈ L, b.card ≤ 3`, `12 ≤ |L_3| ≤ 13`);
- `H2`: `n_4 = 1` (unique 4-block, all other blocks `≤ 3`, `11 ≤ |L_3| ≤ 13`);
- `H3`: `n_4 = 2` (exact two 4-blocks, all other blocks `≤ 3`, `9 ≤ |L_3| ≤ 13`);
- `H4`: `n_4 ≥ 3` (at least three 4-blocks, no three pairwise-disjoint, `5 ≤ |L_3| ≤ 13`).
-/

namespace E19H42Split

open Finset
open scoped Classical

/-- Pair-savings identity on `Fin 13`: `∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1) + L.card = 78`. -/
private lemma pair_savings_eq_78 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card * (b.card - 1) / 2 - 1)) + L.card = 78 := by
  let P : Finset (Finset (Fin 13)) := univ.powersetCard 2
  have hP_card : P.card = 78 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  have hP_eq : P = L.biUnion (fun b => b.powersetCard 2) := by
    ext s; simp only [P, mem_powersetCard, subset_univ, true_and, mem_biUnion]
    constructor
    · intro hs2
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hs2
      obtain ⟨e, heL, hi, hj⟩ := hcov i j hij
      exact ⟨e, heL, insert_subset hi (singleton_subset_iff.mpr hj), card_pair hij⟩
    · rintro ⟨_, _, _, hs2⟩; exact hs2
  have hpw : (L : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun s hsa hsb => ?_
    have h1 := mem_powersetCard.mp hsa
    have h2 := mem_powersetCard.mp hsb
    have hsub : s ⊆ a ∩ b := subset_inter h1.1 h2.1
    have hle := (card_le_card hsub).trans (hlin a ha b hb hne)
    rw [h1.2] at hle; omega
  have hsum78 : ∑ b ∈ L, b.card * (b.card - 1) / 2 = 78 := by
    have h1 := hP_card
    rw [hP_eq, card_biUnion hpw] at h1
    have h2 : ∑ b ∈ L, (b.powersetCard 2).card = ∑ b ∈ L, b.card * (b.card - 1) / 2 :=
      sum_congr rfl fun b _ => by rw [card_powersetCard, Nat.choose_two_right]
    rw [h2] at h1; exact h1
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let L2 := L \ L3
  have hL_eq : L = L3 ∪ L2 := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hsum_split : ∑ b ∈ L, b.card * (b.card - 1) / 2 =
      (∑ b ∈ L3, b.card * (b.card - 1) / 2) + L2.card := by
    rw [hL_eq, sum_union disjoint_sdiff_self_right]
    congr 1
    calc ∑ b ∈ L2, b.card * (b.card - 1) / 2 = ∑ _b ∈ L2, 1 := by
          refine sum_congr rfl fun b hb => ?_
          have hbL := (mem_sdiff.mp hb).1
          have hge2 := hsize b hbL
          have hlt3 : ¬ 3 ≤ b.card := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbL, h⟩)
          have h2 : b.card = 2 := by omega
          rw [h2]
      _ = L2.card := by simp
  have hL3_sum : (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L3.card =
      ∑ b ∈ L3, b.card * (b.card - 1) / 2 := by
    calc (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L3.card
        = (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + ∑ _b ∈ L3, 1 := by simp
      _ = ∑ b ∈ L3, ((b.card * (b.card - 1) / 2 - 1) + 1) := (sum_add_distrib).symm
      _ = ∑ b ∈ L3, b.card * (b.card - 1) / 2 := by
          refine sum_congr rfl fun b hb => ?_
          have hge3 : 3 ≤ b.card := (mem_filter.mp hb).2
          have hge2 : 2 ≤ b.card - 1 := by omega
          have h6 : 3 * 2 ≤ b.card * (b.card - 1) := Nat.mul_le_mul hge3 hge2
          omega
  have hLcard : L.card = L3.card + L2.card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hL_eq]
  change (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L.card = 78
  omega

/-- Linear relation `3 * n_4 + 2 * |L_3| + |L| = 78` when `∀ b ∈ L, b.card ≤ 4`. -/
lemma count_4_3_eq_78 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) :
    3 * (L.filter fun b => b.card = 4).card + 2 * (L.filter fun b => 3 ≤ b.card).card + L.card = 78 := by
  have h78 := pair_savings_eq_78 L hsize hlin hcov
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let L4 := L.filter (fun b => b.card = 4)
  let L3e := L.filter (fun b => b.card = 3)
  have hL3_eq : L3 = L4 ∪ L3e := by
    ext b; simp only [L3, L4, L3e, mem_union, mem_filter]
    constructor
    · rintro ⟨hbL, hge3⟩; have := hb4 b hbL
      by_cases h4 : b.card = 4
      · exact Or.inl ⟨hbL, h4⟩
      · exact Or.inr ⟨hbL, by omega⟩
    · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
  have hdisj : Disjoint L4 L3e := disjoint_left.mpr fun b h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsum : ∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1) = 5 * L4.card + 2 * L3e.card := by
    rw [hL3_eq, sum_union hdisj]
    have h4s : ∑ b ∈ L4, (b.card * (b.card - 1) / 2 - 1) = 5 * L4.card := by
      calc ∑ b ∈ L4, (b.card * (b.card - 1) / 2 - 1) = ∑ _b ∈ L4, 5 :=
            sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
        _ = 5 * L4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h3s : ∑ b ∈ L3e, (b.card * (b.card - 1) / 2 - 1) = 2 * L3e.card := by
      calc ∑ b ∈ L3e, (b.card * (b.card - 1) / 2 - 1) = ∑ _b ∈ L3e, 2 :=
            sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
        _ = 2 * L3e.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [h4s, h3s]
  have hcard : L3.card = L4.card + L3e.card := by rw [hL3_eq, card_union_of_disjoint hdisj]
  change (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L.card = 78 at h78
  rw [hsum] at h78
  change 3 * L4.card + 2 * L3.card + L.card = 78
  omega

end E19H42Split

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 0` (`∀ b ∈ L, b.card ≤ 3`, `12 ≤ |L_3| ≤ 13`), `12 ≤ |W|`, `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 1` (unique 4-block, `11 ≤ |L_3| ≤ 13`), `12 ≤ |W|`, `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `n_4 = 2` (exact two 4-blocks, `9 ≤ |L_3| ≤ 13`), `12 ≤ |W|`, `hMcore`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `n_4 ≥ 3` (at least three 4-blocks, no `3x4` disjoint, `5 ≤ |L_3| ≤ 13`), `12 ≤ |W|`, `hMcore`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  5 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  3 ≤ (L.filter fun b => b.card = 4).card →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge4 hle13 hLlo hLhi hW12 hb4 hno34
  have h78 := E19H42Split.count_4_3_eq_78 L hsize hlin hcov hb4
  set L4 := L.filter fun b => b.card = 4
  change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
  by_cases hn4_0 : L4.card = 0
  · have hb3 : ∀ b ∈ L, b.card ≤ 3 := by
      intro b hbL
      have hle4 := hb4 b hbL
      by_contra hgt
      have h4 : b.card = 4 := by omega
      have hmem : b ∈ L4 := mem_filter.mpr ⟨hbL, h4⟩
      have hpos : 0 < L4.card := card_pos.mpr ⟨b, hmem⟩
      omega
    exact h1 L hsize hlin hcov hMcore (by change 12 ≤ L3.card; omega) hle13 hLlo hLhi hW12 hb3
  · by_cases hn4_1 : L4.card = 1
    · obtain ⟨b₁, hb₁_eq⟩ := card_eq_one.mp hn4_1
      have hb₁_mem : b₁ ∈ L4 := hb₁_eq ▸ mem_singleton_self b₁
      have hb₁L : b₁ ∈ L := (mem_filter.mp hb₁_mem).1
      have hb₁4 : b₁.card = 4 := (mem_filter.mp hb₁_mem).2
      have hother3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3 := by
        intro b hbL hne
        have hle4 := hb4 b hbL
        by_contra hgt
        have h4 : b.card = 4 := by omega
        exact hne (mem_singleton.mp (hb₁_eq ▸ mem_filter.mpr ⟨hbL, h4⟩))
      exact h2 L hsize hlin hcov hMcore (by change 11 ≤ L3.card; omega) hle13 hLlo hLhi hW12 ⟨b₁, hb₁L, hb₁4, hother3⟩
    · by_cases hn4_2 : L4.card = 2
      · obtain ⟨b₁, b₂, hne12, h12_eq⟩ := card_eq_two.mp hn4_2
        have hb₁_mem : b₁ ∈ L4 := h12_eq ▸ mem_insert_self b₁ {b₂}
        have hb₂_mem : b₂ ∈ L4 := h12_eq ▸ mem_insert_of_mem (mem_singleton_self b₂)
        have hother3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3 := by
          intro b hbL hne1 hne2
          have hle4 := hb4 b hbL
          by_contra hgt
          have h4 : b.card = 4 := by omega
          have hmem : b ∈ ({b₁, b₂} : Finset (Finset (Fin 13))) := h12_eq ▸ mem_filter.mpr ⟨hbL, h4⟩
          rcases mem_insert.mp hmem with rfl | hmem2
          · exact hne1 rfl
          · exact hne2 (mem_singleton.mp hmem2)
        exact h3 L hsize hlin hcov hMcore (by change 9 ≤ L3.card; omega) hle13 hLlo hLhi hW12
          ⟨b₁, (mem_filter.mp hb₁_mem).1, b₂, (mem_filter.mp hb₂_mem).1, hne12,
           (mem_filter.mp hb₁_mem).2, (mem_filter.mp hb₂_mem).2, hother3⟩
      · have hge3 : 3 ≤ L4.card := by omega
        have hL3_ge5 : 5 ≤ L3.card := by
          have hsub : L4 ⊆ L3 := fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩
          have h43 := card_le_card hsub
          omega
        exact h4 L hsize hlin hcov hMcore hL3_ge5 hle13 hLlo hLhi hW12 hb4 hge3 hno34

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
