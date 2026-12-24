import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4.R1.H2.R2 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H3.R1.H4.R1.H2
-- Credit: @sdphadke

/- Split on the colour of the triple (5,7,9). The single resolution
certificate for this branch is 5356 rows and repeatedly exceeds the
30-minute checker limit; the two halves are 3392 and 3030 rows. -/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2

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
  packet →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = true ∧ g 9 10 11 = false) →
  (g 11 12 13 = false ∧ g 2 3 4 = false) →
  g 6 8 10 = false →
  g 5 7 9 = true →
  mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3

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
  packet →
  (g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false) →
  (g 4 5 6 = true ∧ g 9 10 11 = false) →
  (g 11 12 13 = false ∧ g 2 3 4 = false) →
  g 6 8 10 = false →
  g 5 7 9 = false →
  mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro pos neg g
  dsimp only
  intro hp ha hb hc hd
  cases hx : g 5 7 9
  · exact neg g hp ha hb hc hd hx
  · exact pos g hp ha hb hc hd hx

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2_R2
