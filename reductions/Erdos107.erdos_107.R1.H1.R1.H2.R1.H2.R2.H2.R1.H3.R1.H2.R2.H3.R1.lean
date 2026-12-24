import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2

/-! Four-way split of H3.R1.H2.R2.H3 on (g 7 8 10, g 8 9 10) and g 9 10 11,
eliminating the impossible (true, false) case directly by the packet axiom on
(7, 8, 9, 10) so every leaf has a compact low-RAM LRAT proof. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1

/-- Branch H1: g 7 8 10 = false, g 8 9 10 = false. -/
def H1 : Prop := ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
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
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true) →
  (g 3 5 6 = true ∧ g 8 10 11 = false) →
  (g 7 8 10 = false ∧ g 8 9 10 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch H2: g 7 8 10 = false, g 8 9 10 = true, g 9 10 11 = false. -/
def H2 : Prop := ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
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
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true) →
  (g 3 5 6 = true ∧ g 8 10 11 = false) →
  (g 7 8 10 = false ∧ g 8 9 10 = true ∧ g 9 10 11 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch H3: g 7 8 10 = true, g 8 9 10 = true. -/
def H3 : Prop := ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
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
  (g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = true ∧ g 6 8 9 = true ∧ g 3 4 5 = true) →
  (g 3 5 6 = true ∧ g 8 10 11 = false) →
  (g 7 8 10 = true ∧ g 8 9 10 = true) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2.H3 := by
  intro h1 h2 h3 g
  dsimp only
  intro hp hno5 hm5 hno6 hanc hsp1
  cases h7810 : g 7 8 10 <;> cases h8910 : g 8 9 10
  · exact h1 g hp hno5 hm5 hno6 hanc hsp1 ⟨h7810, h8910⟩
  · cases h91011 : g 9 10 11
    · exact h2 g hp hno5 hm5 hno6 hanc hsp1 ⟨h7810, h8910, h91011⟩
    · exfalso
      have hp8 := hp 8 9 10 11 (by decide) (by decide) (by decide)
      have h81011 : g 8 10 11 = false := hsp1.2
      rcases hp8 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
  · exfalso
    have hp7 := hp 7 8 9 10 (by decide) (by decide) (by decide)
    have h789 : g 7 8 9 = false := hanc.2.1
    rcases hp7 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
  · exact h3 g hp hno5 hm5 hno6 hanc hsp1 ⟨h7810, h8910⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2_H3_R1
