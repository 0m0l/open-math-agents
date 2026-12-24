import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1` (`n = 13`, `H4.R1.H4` split)

Splits the residual `n = 13` leaf (`1x5` with all 4-blocks hitting the 5-block, or `max|b| <= 4`)
into four disjoint structural sub-leaves with exact pair-count lower bounds on `|L_3|`:
- `H1`: unique 5-block plus at least two 4-blocks, every 4-block hitting the 5-block (`1x5 + >=2x4-hit`);
- `H2`: unique 5-block plus unique 4-block hitting it, all other blocks `<= 3`, with `7 <= |L_3| <= 13`;
- `H3`: unique 5-block plus only 3-blocks (`<= 3`), with `9 <= |L_3| <= 13`;
- `H4`: `max|b| <= 4` residual carrying `hMcore` and `12 <= |W|`.
-/

namespace E19H44Split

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

end E19H44Split

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, unique 5-block plus at least two 4-blocks, every 4-block hitting the 5-block. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 5 ∧ (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₂ ≠ b₃ ∧ b₂.card = 4 ∧ b₃.card = 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, unique 5-block plus unique 4-block hitting it, all other blocks `<= 3`, `7 <= |L_3| <= 13`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  7 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ (b₁ ∩ b₂).Nonempty ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, unique 5-block plus only `<= 3`-blocks, `9 <= |L_3| <= 13`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, b₁.card = 5 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `max|b| <= 4` residual carrying `hMcore` and `12 <= |W|`. -/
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
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge4 hle13 hLlo hLhi hW12 hb5 huniq5 h15h4
  by_cases hex5 : ∃ b₁ ∈ L, b₁.card = 5
  · obtain ⟨b₁, hb₁L, hb₁5⟩ := hex5
    have hother4 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 4 := by
      intro b hbL hne
      have h5 := hb5 b hbL
      by_contra hgt; exact hne (huniq5 b hbL b₁ hb₁L (by omega) hb₁5)
    have hhit5 : ∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty := h15h4 b₁ hb₁L hb₁5
    by_cases h24 : ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₂ ≠ b₃ ∧ b₂.card = 4 ∧ b₃.card = 4
    · exact h1 L hsize hlin hcov hge4 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁5, hother4, hhit5, h24⟩
    · have hsav := E19H44Split.pair_savings_eq_78 L hsize hlin hcov
      change (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L.card = 78 at hsav
      by_cases h14 : ∃ b₂ ∈ L, b₂.card = 4
      · obtain ⟨b₂, hb₂L, hb₂4⟩ := h14
        have hb₁_ne_b₂ : b₁ ≠ b₂ := fun h => by rw [h] at hb₁5; omega
        have hother3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3 := by
          intro b hbL hne1 hne2
          have h4 := hother4 b hbL hne1
          by_contra hgt; exact h24 ⟨b₂, hb₂L, b, hbL, hne2.symm, hb₂4, by omega⟩
        have hge7 : 7 ≤ L3.card := by
          have hb13 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
          have hb23 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
          have hsub : ({b₁, b₂} : Finset (Finset (Fin 13))) ⊆ L3 :=
            insert_subset hb13 (singleton_subset_iff.mpr hb23)
          have hsum_le : ∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1) ≤ 14 + 2 * (L3.card - 2) := by
            rw [← sum_sdiff hsub, sum_pair hb₁_ne_b₂, hb₁5, hb₂4]
            have hrem : ∑ b ∈ L3 \ {b₁, b₂}, (b.card * (b.card - 1) / 2 - 1) ≤
                ∑ _b ∈ L3 \ {b₁, b₂}, 2 := by
              refine sum_le_sum fun b hb => ?_
              have hbL3 := (mem_sdiff.mp hb).1
              have hnot := (mem_sdiff.mp hb).2
              have hne1 : b ≠ b₁ := fun h => hnot (by rw [h]; exact mem_insert_self _ _)
              have hne2 : b ≠ b₂ := fun h => hnot (by rw [h]; simp)
              have h3 := hother3 b (mem_filter.mp hbL3).1 hne1 hne2
              have hge3 := (mem_filter.mp hbL3).2
              have heq3 : b.card = 3 := by omega
              rw [heq3]
            have hcard_rem : (L3 \ {b₁, b₂}).card = L3.card - 2 := by
              rw [card_sdiff_of_subset hsub, card_pair hb₁_ne_b₂]
            rw [sum_const, smul_eq_mul, hcard_rem] at hrem
            norm_num; omega
          omega
        exact h2 L hsize hlin hcov hge7 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, hb₁5, hb₂4, hhit5 b₂ hb₂L hb₂4, hother3⟩
      · have hother3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3 := by
          intro b hbL hne1
          have h4 := hother4 b hbL hne1
          by_contra hgt; exact h14 ⟨b, hbL, by omega⟩
        have hge9 : 9 ≤ L3.card := by
          have hb13 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
          have hsum_le : ∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1) ≤ 9 + 2 * (L3.card - 1) := by
            rw [← add_sum_erase _ _ hb13, hb₁5]
            have hrem : ∑ b ∈ L3.erase b₁, (b.card * (b.card - 1) / 2 - 1) ≤
                ∑ _b ∈ L3.erase b₁, 2 := by
              refine sum_le_sum fun b hb => ?_
              have hne1 := (mem_erase.mp hb).1
              have hbL3 := (mem_erase.mp hb).2
              have h3 := hother3 b (mem_filter.mp hbL3).1 hne1
              have hge3 := (mem_filter.mp hbL3).2
              have heq3 : b.card = 3 := by omega
              rw [heq3]
            rw [sum_const, smul_eq_mul, card_erase_of_mem hb13] at hrem
            norm_num; omega
          omega
        exact h3 L hsize hlin hcov hge9 hle13 hLlo hLhi ⟨b₁, hb₁L, hb₁5, hother3⟩
  · have hb4 : ∀ b ∈ L, b.card ≤ 4 := by
      intro b hbL; have h5 := hb5 b hbL
      by_contra hgt; exact hex5 ⟨b, hbL, by omega⟩
    exact h4 L hsize hlin hcov hMcore hge4 hle13 hLlo hLhi hW12 hb4

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
