import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2

open Finset

lemma sum_choose_two_eq {n : ℕ} (L : Finset (Finset (Fin n)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = n.choose 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpw : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa hpb
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a ha b hb hab
    omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/-- Excess-plus-cardinality identity: `∑_{a ∈ L} (C(|a|,2) - 1) + |L| = C(n, 2)`. -/
lemma sum_excess_add_card {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = n.choose 2 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  omega

/-- Cost arithmetic: for rows of size 3..5 the choose-cost matches the primitive
piecewise cost. -/
lemma choose_cost_eq (k : ℕ) (h3 : 3 ≤ k) (h5 : k ≤ 5) :
    k.choose 2 - 1 = if k = 3 then 2 else if k = 4 then 5 else 9 := by
  interval_cases k <;> rfl

def H1 : Prop := ∃ S : Finset (Finset (Finset (Fin 13))),
  (∀ F ∈ S, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
    (A ∈ F ∨ A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1) →
    (B ∈ F ∨ B.card = 2 ∧ ∀ U ∈ F, (B ∩ U).card ≤ 1) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) →
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) →
    (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    ∃ F ∈ S, ∃ π : Fin 13 → Fin 13, Function.Bijective π ∧
      W = F.image (fun u => u.image π)

def H2 : Prop := (∃ S : Finset (Finset (Finset (Fin 13))),
  (∀ F ∈ S, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
    (A ∈ F ∨ A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1) →
    (B ∈ F ∨ B.card = 2 ∧ ∀ U ∈ F, (B ∩ U).card ≤ 1) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) →
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) →
    (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    ∃ F ∈ S, ∃ π : Fin 13 → Fin 13, Function.Bijective π ∧
      W = F.image (fun u => u.image π))
  →
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 L hsize hlin hcov _hcore h55 hm6 hm11 hmax5 _hnot5 hW13
  classical
  have hsum := sum_excess_add_card L hsize hlin hcov
  have h78 : (13 : ℕ).choose 2 = 78 := rfl
  rw [h78] at hsum
  have hcostL : ∑ a ∈ L, (a.card.choose 2 - 1) ≤ 23 := by omega
  have hcostsub : (∑ a ∈ L.filter fun b => 3 ≤ b.card, (a.card.choose 2 - 1)) ≤
      ∑ a ∈ L, (a.card.choose 2 - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hcost : (∑ a ∈ L.filter fun b => 3 ≤ b.card, (a.card.choose 2 - 1)) ≤ 23 :=
    le_trans hcostsub hcostL
  set W := L.filter fun b => 3 ≤ b.card with hW
  have hvalid : (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have huL : u ∈ L := Finset.mem_of_mem_filter u hu
      have h3 : 3 ≤ u.card := (Finset.mem_filter.mp hu).2
      exact ⟨h3, hmax5 u huL⟩
    · intro u hu v hv hne
      exact hlin u (Finset.mem_of_mem_filter u hu) v (Finset.mem_of_mem_filter v hv) hne
    · have hcongr : (∑ u ∈ W, (u.card.choose 2 - 1)) =
          ∑ u ∈ W, (if u.card = 3 then 2 else if u.card = 4 then 5 else 9) := by
        apply Finset.sum_congr rfl
        intro u hu
        have huL : u ∈ L := Finset.mem_of_mem_filter u hu
        have h3 : 3 ≤ u.card := (Finset.mem_filter.mp hu).2
        exact choose_cost_eq u.card h3 (hmax5 u huL)
      rw [← hcongr]
      exact hcost
  have hsupport : 12 ≤ (W.biUnion id).card := by omega
  have hdims : 6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card :=
    ⟨hm6, hm11, hsupport⟩
  have key : ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := h2 h1 W hvalid hdims
  obtain ⟨c, hc⟩ := key
  refine ⟨fun X => c X.val, ?_⟩
  intro A B hne hinter
  have helig : ∀ X : L,
      (X.val ∈ W ∨ X.val.card = 2 ∧ ∀ U ∈ W, (X.val ∩ U).card ≤ 1) := by
    intro X
    by_cases h3 : 3 ≤ X.val.card
    · left
      rw [hW]
      exact Finset.mem_filter.mpr ⟨X.2, h3⟩
    · right
      have h2c : X.val.card = 2 := by
        have hge := hsize X.val X.2
        omega
      refine ⟨h2c, ?_⟩
      intro U hU
      have hUL : U ∈ L := Finset.mem_of_mem_filter U hU
      have hne2 : X.val ≠ U := by
        intro hEq
        rw [← hEq] at hU
        have h32 := (Finset.mem_filter.mp hU).2
        omega
      exact hlin X.val X.2 U hUL hne2
  apply hc A.val B.val (helig A) (helig B)
  · exact fun hEq => hne (Subtype.ext hEq)
  · exact hinter

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2
