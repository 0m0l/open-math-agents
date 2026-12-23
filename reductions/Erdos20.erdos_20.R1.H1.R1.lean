import OMAReductions.R_Erdos20_erdos_20_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_Erdos20_erdos_20_R1_H1_R1

def H1 : Prop := ∀ (α : Type) (n : ℕ), 0 < n → n = 1 →
        ∀ (F : Finset (Finset α)), (∀ A ∈ F, A.card = n) →
          ∃ (c : α → Fin n) (G : Finset (Finset α)),
            G ⊆ F ∧
            (∀ A ∈ G, Function.Bijective (fun x : A => c x)) ∧
            F.card * n.factorial ≤ G.card * n ^ n
def H2 : Prop := ∀ (α : Type) (n : ℕ), 0 < n → n ≠ 1 →
        ∀ (F : Finset (Finset α)), (∀ A ∈ F, A.card = n) →
          ∃ (c : α → Fin n) (G : Finset (Finset α)),
            G ⊆ F ∧
            (∀ A ∈ G, Function.Bijective (fun x : A => c x)) ∧
            F.card * n.factorial ≤ G.card * n ^ n
theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1.H1 := by
  intro hA hB α n hn
  by_cases h : n = 1
  · exact hA α n hn h
  · exact hB α n hn h
end OMA.R_Erdos20_erdos_20_R1_H1_R1
