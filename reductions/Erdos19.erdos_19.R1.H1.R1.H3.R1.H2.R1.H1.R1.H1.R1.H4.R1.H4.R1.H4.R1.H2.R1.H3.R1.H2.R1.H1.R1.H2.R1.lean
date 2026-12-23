import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open Finset
open scoped Classical

private lemma exists_max_sq_coloring {L3 : Finset (Finset (Fin 13))} {k : ℕ}
    (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3' : ↑L3 → Fin k,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B) ∧
      ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ →
        (Finset.univ.filter fun B : ↑L3 => c3' B = c₂).card ≤
          (Finset.univ.filter fun B : ↑L3 => c3' B = c₁).card →
        ∀ A : ↑L3, c3' A = c₂ →
          ∃ B : ↑L3, c3' B = c₁ ∧ (A.1 ∩ B.1).Nonempty := by
  let Valid : Finset (↑L3 → Fin k) :=
    Finset.univ.filter fun f => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B
  have hVne : Valid.Nonempty := ⟨c3, mem_filter.mpr ⟨mem_univ _, hc3⟩⟩
  let score (f : ↑L3 → Fin k) : ℕ :=
    ∑ c : Fin k, (Finset.univ.filter fun B : ↑L3 => f B = c).card ^ 2
  obtain ⟨f, hfV, hfmax⟩ := Finset.exists_max_image Valid score hVne
  have hfprop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B := (mem_filter.mp hfV).2
  refine ⟨f, hfprop, fun c₁ c₂ hne hle A hAc2 => ?_⟩
  by_contra hno
  push Not at hno
  let f' : ↑L3 → Fin k := fun X => if X = A then c₁ else f X
  have hf'V : f' ∈ Valid := by
    refine mem_filter.mpr ⟨mem_univ _, fun X Y hXY hneXY => ?_⟩
    dsimp only [f']
    by_cases hXA : X = A <;> by_cases hYA : Y = A
    · exact absurd (hXA.trans hYA.symm) hXY
    · rw [if_pos hXA, if_neg hYA]; subst hXA
      intro hYc1; exact hneXY.ne_empty (hno Y hYc1.symm)
    · rw [if_neg hXA, if_pos hYA]; subst hYA
      intro hXc1; exact hneXY.ne_empty (by rw [inter_comm]; exact hno X hXc1)
    · rw [if_neg hXA, if_neg hYA]; exact hfprop X Y hXY hneXY
  have hgt : score f < score f' := by
    let s1 := (Finset.univ.filter fun B : ↑L3 => f B = c₁).card
    let s2 := (Finset.univ.filter fun B : ↑L3 => f B = c₂).card
    have hc1' : (Finset.univ.filter fun B : ↑L3 => f' B = c₁).card = s1 + 1 := by
      have hEq : (Finset.univ.filter fun B : ↑L3 => f' B = c₁) =
          insert A (Finset.univ.filter fun B : ↑L3 => f B = c₁) := by
        ext X; simp only [f', mem_filter, mem_univ, true_and, mem_insert]
        by_cases hXA : X = A
        · subst hXA; simp
        · simp [hXA]
      have hnot : A ∉ (Finset.univ.filter fun B : ↑L3 => f B = c₁) := by
        simp [hAc2, hne.symm]
      rw [hEq, card_insert_of_notMem hnot]
    have hc2' : (Finset.univ.filter fun B : ↑L3 => f' B = c₂).card + 1 = s2 := by
      have hEq : (Finset.univ.filter fun B : ↑L3 => f B = c₂) =
          insert A (Finset.univ.filter fun B : ↑L3 => f' B = c₂) := by
        ext X; simp only [f', mem_filter, mem_univ, true_and, mem_insert]
        by_cases hXA : X = A
        · subst hXA; simp [hAc2, hne]
        · simp [hXA]
      have hnot : A ∉ (Finset.univ.filter fun B : ↑L3 => f' B = c₂) := by
        simp [f', hne]
      have hc := congrArg Finset.card hEq
      rw [card_insert_of_notMem hnot] at hc
      dsimp only [s2]; omega
    have hother : ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ →
        (Finset.univ.filter fun B : ↑L3 => f' B = c).card =
        (Finset.univ.filter fun B : ↑L3 => f B = c).card := by
      intro c hc1 hc2; congr 1; ext X
      simp only [f', mem_filter, mem_univ, true_and]
      by_cases hXA : X = A
      · subst hXA; simp [hc1.symm, hAc2, hc2.symm]
      · simp [hXA]
    have hsum_split : ∀ g : ↑L3 → Fin k,
        score g = (Finset.univ.filter fun B : ↑L3 => g B = c₁).card ^ 2 +
                  (Finset.univ.filter fun B : ↑L3 => g B = c₂).card ^ 2 +
                  ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (Finset.univ.filter fun B : ↑L3 => g B = c).card ^ 2 := by
      intro g
      dsimp only [score]
      rw [← Finset.add_sum_erase _ _ (mem_univ c₁)]
      rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩)]
      ring
    rw [hsum_split f, hsum_split f']
    have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (Finset.univ.filter fun B : ↑L3 => f' B = c).card ^ 2 =
        ∑ c ∈ (Finset.univ.erase c₁).erase c₂, (Finset.univ.filter fun B : ↑L3 => f B = c).card ^ 2 := by
      refine sum_congr rfl fun c hc => ?_
      have hc2 : c ≠ c₂ := (mem_erase.mp hc).1
      have hc1 : c ≠ c₁ := (mem_erase.mp (mem_erase.mp hc).2).1
      rw [hother c hc1 hc2]
    rw [hrest, hc1']
    have hpos : 1 ≤ s2 := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc2⟩⟩
    have hc2_eq : (Finset.univ.filter fun B : ↑L3 => f' B = c₂).card = s2 - 1 := by omega
    rw [hc2_eq]
    change s1 ^ 2 + s2 ^ 2 + _ < (s1 + 1) ^ 2 + (s2 - 1) ^ 2 + _
    have hle' : s2 ≤ s1 := hle
    have hsq : s1 ^ 2 + s2 ^ 2 < (s1 + 1) ^ 2 + (s2 - 1) ^ 2 := by
      obtain ⟨m, hm⟩ : ∃ m, s2 = m + 1 := ⟨s2 - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      have : m + 1 ≤ s1 := hm ▸ hle'
      nlinarith
    omega
  have := hfmax f' hf'V
  omega


private lemma card_univ_filter_eq_filter_exists {L3 : Finset (Finset (Fin 13))} {k : ℕ}
    (c3 : ↑L3 → Fin k) (c : Fin k) :
    (Finset.univ.filter fun B : ↑L3 => c3 B = c).card =
      (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card := by
  refine card_bij (fun B _ => B.1) ?_ ?_ ?_
  · intro B hB; exact mem_filter.mpr ⟨B.2, B.2, (mem_filter.mp hB).2⟩
  · intro B1 _ B2 _ heq; exact Subtype.ext heq
  · intro b hb; obtain ⟨hbL, _, hbc⟩ := mem_filter.mp hb
    exact ⟨⟨b, hbL⟩, mem_filter.mpr ⟨mem_univ _, hbc⟩, rfl⟩

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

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
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∃ c3 : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c : Fin 6, 1 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card) ∧
    (∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2) ∧
    (∀ c : Fin 6, 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card →
      ∀ A : ↑L3, c3 A ≠ c → ∃ B : ↑L3, c3 B = c ∧ (A.1 ∩ B.1).Nonempty)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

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
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∃ c3 : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ →
      (Finset.univ.filter fun B : ↑L3 => c3 B = c₂).card ≤ (Finset.univ.filter fun B : ↑L3 => c3 B = c₁).card →
      ∀ A : ↑L3, c3 A = c₂ → ∃ B : ↑L3, c3 B = c₁ ∧ (A.1 ∩ B.1).Nonempty) ∧
    ((∃ c : Fin 6, (Finset.univ.filter fun B : ↑L3 => c3 B = c).card = 0) ∨
     (∃ c : Fin 6, 3 ≤ (Finset.univ.filter fun B : ↑L3 => c3 B = c).card))) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 _hexD hleD hc6 _hNotInd3
  obtain ⟨c0, hc0⟩ := hc6
  obtain ⟨c3, hc3, hconv⟩ := exists_max_sq_coloring c0 hc0
  by_cases hcase : (∃ c : Fin 6, (Finset.univ.filter fun B : ↑L3 => c3 B = c).card = 0) ∨
      (∃ c : Fin 6, 3 ≤ (Finset.univ.filter fun B : ↑L3 => c3 B = c).card)
  · exact h2 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hleD ⟨c3, hc3, hconv, hcase⟩
  · push Not at hcase
    refine h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hleD ⟨c3, hc3, ?_, ?_, ?_⟩
    · intro c; rw [← card_univ_filter_eq_filter_exists]
      convert Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hcase.1 c))
    · intro c; rw [← card_univ_filter_eq_filter_exists]
      convert Nat.le_of_lt_succ (hcase.2 c)
    · intro c h2c A hne
      rw [← card_univ_filter_eq_filter_exists] at h2c
      have hcA : (Finset.univ.filter fun B : ↑L3 => c3 B = c3 A).card < 3 := by convert hcase.2 (c3 A)
      have hc2 : 2 ≤ (Finset.univ.filter fun B : ↑L3 => c3 B = c).card := by convert h2c
      have hleA : (Finset.univ.filter fun B : ↑L3 => c3 B = c3 A).card ≤
          (Finset.univ.filter fun B : ↑L3 => c3 B = c).card := by omega
      exact hconv c (c3 A) hne.symm hleA A rfl

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

end
