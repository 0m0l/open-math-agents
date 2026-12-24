import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

open Finset Function OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1 OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
open scoped Classical

def H1 : Prop :=
∀ (S : Fin 4 → Finset (Fin 13)) (E : Fin 4 → Finset (Finset (Fin 13))) (A : Finset (Fin 13)) (r : Fin 13 → ℕ),
  let av := fun v => (if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)
  5 ≤ A.card → A.card ≤ 8 →
  (∀ i, (S i).card = 6 ∧ ∀ e ∈ E i, e.card = 2 ∧ Disjoint e (S i)) →
  (∀ i, ∀ v ∈ A \ S i, 1 ≤ r v → r v + 1 ≤ ((E i).filter fun e => v ∈ e).card) →
  (∀ v ∈ A, r v ≤ 3 ∧ 2 ≤ av v ∧ r v ≤ av v ∧ (r v = 3 → av v = 4)) →
  ∑ v ∈ A, r v ≤ 13 → (A.filter fun v => r v = 3).card ≤ 3 →
  (A.filter fun v => 1 ≤ r v ∧ r v = av v).card = 0 →
  (A.filter fun v => r v = 2 ∧ av v ≤ 3).card ≤ 4 →
  (A.filter fun v => av v = 2).card ≤ 4 →
  (A.filter fun v => av v = 2).card + (A.filter fun v => r v = 2 ∧ av v = 3).card ≤
    4 + (if ∑ v ∈ A, r v ≤ 11 then 2 else 1) →
  (∀ i, (A ∩ S i).card ≤ 5 ∧ (A \ S i).card ≤ 7) →
  (∀ i j, i ≠ j → (A ∩ S i ∩ S j).card ≤ 3) →
  (∃ i0 : Fin 4, (∀ j : Fin 4, ((A.filter fun v => 1 ≤ r v) ∩ S j).card ≤ ((A.filter fun v => 1 ≤ r v) ∩ S i0).card) ∧
    1 ≤ ((A.filter fun v => 1 ≤ r v).filter fun v => r v = 2 ∧ v ∈ S i0 ∧ ∀ j, j ≠ i0 → v ∉ S j).card) →
  ∃ M : Fin 4 → Finset (Finset (Fin 13)),
    (∀ i, M i ⊆ E i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    ∀ v ∈ A, r v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0

def H2 : Prop :=
∀ (S : Fin 4 → Finset (Fin 13)) (E : Fin 4 → Finset (Finset (Fin 13))) (A : Finset (Fin 13)) (r : Fin 13 → ℕ),
  let av := fun v => (if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)
  5 ≤ A.card → A.card ≤ 8 →
  (∀ i, (S i).card = 6 ∧ ∀ e ∈ E i, e.card = 2 ∧ Disjoint e (S i)) →
  (∀ i, ∀ v ∈ A \ S i, 1 ≤ r v → r v + 1 ≤ ((E i).filter fun e => v ∈ e).card) →
  (∀ v ∈ A, r v ≤ 3 ∧ 2 ≤ av v ∧ r v ≤ av v ∧ (r v = 3 → av v = 4)) →
  ∑ v ∈ A, r v ≤ 13 → (A.filter fun v => r v = 3).card ≤ 3 →
  (A.filter fun v => 1 ≤ r v ∧ r v = av v).card = 0 →
  (A.filter fun v => r v = 2 ∧ av v ≤ 3).card ≤ 4 →
  (A.filter fun v => av v = 2).card ≤ 4 →
  (A.filter fun v => av v = 2).card + (A.filter fun v => r v = 2 ∧ av v = 3).card ≤
    4 + (if ∑ v ∈ A, r v ≤ 11 then 2 else 1) →
  (∀ i, (A ∩ S i).card ≤ 5 ∧ (A \ S i).card ≤ 7) →
  (∀ i j, i ≠ j → (A ∩ S i ∩ S j).card ≤ 3) →
  (∀ i0 : Fin 4, (∀ j : Fin 4, ((A.filter fun v => 1 ≤ r v) ∩ S j).card ≤ ((A.filter fun v => 1 ≤ r v) ∩ S i0).card) →
    ((A.filter fun v => 1 ≤ r v).filter fun v => r v = 2 ∧ v ∈ S i0 ∧ ∀ j, j ≠ i0 → v ∉ S j).card = 0) →
  ∃ M : Fin 4 → Finset (Finset (Fin 13)),
    (∀ i, M i ⊆ E i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    ∀ v ∈ A, r v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 S E A r
  dsimp only
  intro hA5 hA8 hSE hdeg hinv hsum13 hU3 hT0 hB23 hAv2 hWr hS5 hInter
  by_cases hex : ∃ i0 : Fin 4,
      (∀ j : Fin 4, ((A.filter fun v => 1 ≤ r v) ∩ S j).card ≤ ((A.filter fun v => 1 ≤ r v) ∩ S i0).card) ∧
      1 ≤ ((A.filter fun v => 1 ≤ r v).filter fun v => r v = 2 ∧ v ∈ S i0 ∧ ∀ j, j ≠ i0 → v ∉ S j).card
  · exact h1 S E A r hA5 hA8 hSE hdeg hinv hsum13 hU3 hT0 hB23 hAv2 hWr hS5 hInter hex
  · exact h2 S E A r hA5 hA8 hSE hdeg hinv hsum13 hU3 hT0 hB23 hAv2 hWr hS5 hInter
      (fun i0 hi0 => by by_contra hne; exact hex ⟨i0, hi0, by omega⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
