import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1` (`n = 13`, `1x5 + >=2x4-hit`)

Splits `n = 13`, `1x5 + >=2x4-hit` (unique 5-block `b_1`, every 4-block hitting `b_1`, at least two 4-blocks)
into four disjoint sub-leaves:
- `H1`: exists a pair of disjoint 4-blocks (`2x4-hit disj`);
- `H2`: every two 4-blocks intersect, and two distinct 4-blocks share a vertex of `b_1` (`2x4-hit share0`);
- `H3`: at least three 4-blocks, every two intersecting outside `b_1` (`>=3x4-hit share5`);
- `H4`: exact two 4-blocks intersecting outside `b_1`, all other blocks `<= 3`, with `6 <= |L_3| <= 13`.
-/

namespace E19H44H1Split

open Finset
open scoped Classical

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
    have hle := (card_le_card (subset_inter h1.1 h2.1)).trans (hlin a ha b hb hne)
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

end E19H44H1Split

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

open Finset
open scoped Classical

/-- H1: `1x5 + >=2x4-hit` with two disjoint 4-blocks. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    Disjoint b₂ b₃) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `1x5 + >=2x4-hit`, all 4-blocks pairwise intersecting, two 4-blocks sharing a vertex of `b_1`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₂ ≠ b₃ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) ∧
    (b₁ ∩ b₂ ∩ b₃).Nonempty) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `1x5 + >=3x4-hit`, every two 4-blocks intersecting outside `b_1`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  4 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₄.card = 4 ∧
    b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
    (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
    (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) ∧
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.card = 4 → b.card = 4 → Disjoint b₁ (a ∩ b))) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `1x5 + exact 2x4-hit` intersecting outside `b_1`, all other blocks `<= 3`, `6 <= |L_3| <= 13`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hge4 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, hb₁5, hother4, hhit5, b₂, hb₂L, b₃, hb₃L, hb23, hb₂4, hb₃4⟩ := hspec
  by_cases hdisj : ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b
  · obtain ⟨a, haL, b, hbL, ha4, hb4, hd⟩ := hdisj
    exact h1 L hsize hlin hcov hge4 hle13 hLlo hLhi ⟨b₁, hb₁L, a, haL, b, hbL, hb₁5, ha4, hb4, hother4, hhit5, hd⟩
  · have hall_hit : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty := by
      intro a ha b hb hc1 hc2
      rw [← not_disjoint_iff_nonempty_inter]
      intro hd; exact hdisj ⟨a, ha, b, hb, hc1, hc2, hd⟩
    by_cases hsh0 : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ a.card = 4 ∧ b.card = 4 ∧ (b₁ ∩ a ∩ b).Nonempty
    · obtain ⟨a, haL, b, hbL, hab, ha4, hb4, hsh⟩ := hsh0
      exact h2 L hsize hlin hcov hge4 hle13 hLlo hLhi
        ⟨b₁, hb₁L, a, haL, b, hbL, hb₁5, ha4, hb4, hab, hother4, hhit5, hall_hit, hsh⟩
    · have hno_sh0 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.card = 4 → b.card = 4 → Disjoint b₁ (a ∩ b) := by
        intro a ha b hb hab hc1 hc2
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        intro hne
        have hne' : (b₁ ∩ a ∩ b).Nonempty := by rw [inter_assoc]; exact hne
        exact hsh0 ⟨a, ha, b, hb, hab, hc1, hc2, hne'⟩
      by_cases h34 : ∃ b₄ ∈ L, b₄ ≠ b₂ ∧ b₄ ≠ b₃ ∧ b₄.card = 4
      · obtain ⟨b₄, hb₄L, h42, h43, hb₄4⟩ := h34
        exact h3 L hsize hlin hcov hge4 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
            hb23, h42.symm, h43.symm, hother4, hhit5, hall_hit, hno_sh0⟩
      · have hother3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3 := by
          intro b hbL h1' h2' h3'
          have h4' := hother4 b hbL h1'
          by_contra hgt; exact h34 ⟨b, hbL, h2', h3', by omega⟩
        have hb12 : b₁ ≠ b₂ := fun h => by rw [h] at hb₁5; omega
        have hb13 : b₁ ≠ b₃ := fun h => by rw [h] at hb₁5; omega
        have hge6 : 6 ≤ L3.card := by
          have hsav := E19H44H1Split.pair_savings_eq_78 L hsize hlin hcov
          change (∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1)) + L.card = 78 at hsav
          have hb13' : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
          have hb23' : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
          have hb33' : b₃ ∈ L3 := mem_filter.mpr ⟨hb₃L, by omega⟩
          let T3 : Finset (Finset (Fin 13)) := {b₁, b₂, b₃}
          have hsub : T3 ⊆ L3 :=
            insert_subset hb13' (insert_subset hb23' (singleton_subset_iff.mpr hb33'))
          have hT3_card : T3.card = 3 := by
            rw [card_insert_of_notMem (by simp [hb12, hb13]), card_pair hb23]
          have hT3_sum : ∑ b ∈ T3, (b.card * (b.card - 1) / 2 - 1) = 19 := by
            rw [sum_insert (by simp [hb12, hb13]), sum_pair hb23, hb₁5, hb₂4, hb₃4]; norm_num
          have hrem : ∑ b ∈ L3 \ T3, (b.card * (b.card - 1) / 2 - 1) ≤ ∑ _b ∈ L3 \ T3, 2 := by
            refine sum_le_sum fun b hb => ?_
            have hbL3 := (mem_sdiff.mp hb).1
            have hnot := (mem_sdiff.mp hb).2
            have hne1 : b ≠ b₁ := fun h => hnot (by rw [h]; exact mem_insert_self _ _)
            have hne2 : b ≠ b₂ := fun h => hnot (by rw [h]; simp [T3])
            have hne3 : b ≠ b₃ := fun h => hnot (by rw [h]; simp [T3])
            have h3' := hother3 b (mem_filter.mp hbL3).1 hne1 hne2 hne3
            have hge3 := (mem_filter.mp hbL3).2
            have heq3 : b.card = 3 := by omega
            rw [heq3]
          have hcard_rem : (L3 \ T3).card = L3.card - 3 := by
            rw [card_sdiff_of_subset hsub, hT3_card]
          rw [sum_const, smul_eq_mul, hcard_rem] at hrem
          have htot : ∑ b ∈ L3, (b.card * (b.card - 1) / 2 - 1) ≤ 19 + 2 * (L3.card - 3) := by
            rw [← sum_sdiff hsub, hT3_sum]; omega
          omega
        exact h4 L hsize hlin hcov hge6 hle13 hLlo hLhi
          ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂4, hb₃4, hb23,
            hhit5 b₂ hb₂L hb₂4, hhit5 b₃ hb₃L hb₃4, hall_hit b₂ hb₂L b₃ hb₃L hb₂4 hb₃4,
            hno_sh0 b₂ hb₂L b₃ hb₃L hb23 hb₂4 hb₃4, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
