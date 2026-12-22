import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H3.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H3
-- Credit: @bajisci

/-!
From `packet`, `¬ mono true 5`, `g 8 9 10 = true`, and `g 10 11 12 = true`, derives
`g 9 10 11 = false` (else `{8, 9, 10, 11, 12}` forms a positive 5-set), then splits
the remaining configuration cleanly on `g 7 8 10` into two balanced subcases.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1

/-- Forced `g 9 10 11 = false` with `g 7 8 10 = false`. -/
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
  (g 6 7 8 = false ∧ g 7 8 9 = false) →
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true) →
  (g 9 10 11 = false ∧ g 7 8 10 = false) →
  joined 4 4 ∨ joined 5 3

/-- Forced `g 9 10 11 = false` with `g 7 8 10 = true`. -/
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
  (g 6 7 8 = false ∧ g 7 8 9 = false) →
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true) →
  (g 9 10 11 = false ∧ g 7 8 10 = true) →
  joined 4 4 ∨ joined 5 3

lemma packet_pair_true (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d : Fin 16} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = true) (h2 : g b c d = true) :
    g a b d = true ∧ g a c d = true := by
  have h := hp a b c d ab bc cd
  rw [h1, h2] at h
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨h3.symm, h4.symm.trans h3.symm⟩
  · exact ⟨h3.symm, h4⟩
  · exact ⟨h3.trans h4, h4⟩

lemma five_cup_89101112 (g : Fin 16 → Fin 16 → Fin 16 → Bool)
    (hp : ∀ a b c d, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    (h8 : g 8 9 10 = true) (h9 : g 9 10 11 = true) (h10 : g 10 11 12 = true) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = true := by
  have ⟨h8911, h81011⟩ := packet_pair_true g hp (by decide : (8 : Fin 16) < 9) (by decide) (by decide) h8 h9
  have ⟨h91012, h91112⟩ := packet_pair_true g hp (by decide : (9 : Fin 16) < 10) (by decide) (by decide) h9 h10
  have ⟨h8912, h81112⟩ := packet_pair_true g hp (by decide : (8 : Fin 16) < 9) (by decide) (by decide) h8911 h91112
  have ⟨h81012, _⟩ := packet_pair_true g hp (by decide : (8 : Fin 16) < 10) (by decide) (by decide) h81011 h10
  refine ⟨{8, 9, 10, 11, 12}, by decide, ?_⟩
  intro a ha b hb c hc ab bc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd ab (by decide)
    | exact absurd bc (by decide)
    | assumption

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H3]
  intro g hp hno5 hm5 hno6 hcent hflank
  have h91011 : g 9 10 11 = false := by
    cases h : g 9 10 11
    · rfl
    · exact absurd (five_cup_89101112 g hp hflank.2.1 h hflank.2.2.2) hno5
  cases h7810 : g 7 8 10
  · exact h1 g hp hno5 hm5 hno6 hcent hflank ⟨h91011, h7810⟩
  · exact h2 g hp hno5 hm5 hno6 hcent hflank ⟨h91011, h7810⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1
