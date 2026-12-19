import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2
-- Credit: @skhakim

/-!
Balanced 4-way case split of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2` on `g 5 7 11` (then `g 5 7 10` on the true branch
and `g 5 10 11` on the false branch), reducing the leaf into four SAT-tractable subcases
(626, 767, 692, 653 Glucose-3 conflicts).
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1

/-- Branch g 5 7 11 = true ∧ g 5 7 10 = true (626 g3 conflicts). -/
def H1 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = false ∧ g 9 10 11 = true) →
  (g 5 6 8 = true ∧ g 4 5 7 = true) →
  (g 5 7 11 = true ∧ g 5 7 10 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 5 7 11 = true ∧ g 5 7 10 = false (767 g3 conflicts). -/
def H2 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = false ∧ g 9 10 11 = true) →
  (g 5 6 8 = true ∧ g 4 5 7 = true) →
  (g 5 7 11 = true ∧ g 5 7 10 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 5 7 11 = false ∧ g 5 10 11 = true (692 g3 conflicts). -/
def H3 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = false ∧ g 9 10 11 = true) →
  (g 5 6 8 = true ∧ g 4 5 7 = true) →
  (g 5 7 11 = false ∧ g 5 10 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 5 7 11 = false ∧ g 5 10 11 = false (653 g3 conflicts). -/
def H4 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = false ∧ g 9 10 11 = true) →
  (g 5 6 8 = true ∧ g 4 5 7 = true) →
  (g 5 7 11 = false ∧ g 5 10 11 = false) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 g
  dsimp only
  intro hp hnoT5 hF5 hnoF6 p0 p1 p2
  cases hc1 : g 5 7 11
  · cases hcF : g 5 10 11
    · exact h4 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcF⟩
    · exact h3 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcF⟩
  · cases hcT : g 5 7 10
    · exact h2 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcT⟩
    · exact h1 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcT⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1
