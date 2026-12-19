import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4
-- Credit: @bajisci

/-!
Splits `H4.R1.H4` (central packet `(T, T, F, F)` with `g 4 5 6 = true` and `g 9 10 11 = true`)
into three balanced subcases on `g 6 7 10` and `g 5 6 8` so each subcase admits a compact
single-file Sub-RUP + mono5 certificate well under the 512 KiB limit.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H4_R2

/-- Subcase `g 6 7 10 = false`. -/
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
  (g 4 5 6 = true ∧ g 9 10 11 = true) →
  g 6 7 10 = false →
  joined 4 4 ∨ joined 5 3

/-- Subcase `g 6 7 10 = true ∧ g 5 6 8 = false`. -/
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
  (g 4 5 6 = true ∧ g 9 10 11 = true) →
  (g 6 7 10 = true ∧ g 5 6 8 = false) →
  joined 4 4 ∨ joined 5 3

/-- Subcase `g 6 7 10 = true ∧ g 5 6 8 = true`. -/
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
  (g 4 5 6 = true ∧ g 9 10 11 = true) →
  (g 6 7 10 = true ∧ g 5 6 8 = true) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H4]
  intro g hp hno5 hm5 hno6 hcent hflank
  cases h6710 : g 6 7 10
  · exact h1 g hp hno5 hm5 hno6 hcent hflank h6710
  · cases h568 : g 5 6 8
    · exact h2 g hp hno5 hm5 hno6 hcent hflank ⟨h6710, h568⟩
    · exact h3 g hp hno5 hm5 hno6 hcent hflank ⟨h6710, h568⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H4_R2
