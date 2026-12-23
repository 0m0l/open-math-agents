import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-! Four-way Fin.rev-symmetric split of H1.R1.H2 on (g 5 6 8, g 7 9 10) and
(on the asymmetric branch) g 8 10 11, keeping every leaf well under CI memory limits. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-- Branch H1: g 5 6 8 = false, g 7 9 10 = false. -/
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
  (g 6 7 8 = false ∧ g 7 8 9 = false) →
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false) →
  (g 5 6 8 = false ∧ g 7 9 10 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch H2: g 5 6 8 = false, g 7 9 10 = true, g 8 10 11 = false. -/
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
  (g 6 7 8 = false ∧ g 7 8 9 = false) →
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false) →
  (g 5 6 8 = false ∧ g 7 9 10 = true ∧ g 8 10 11 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch H3: g 5 6 8 = false, g 7 9 10 = true, g 8 10 11 = true. -/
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
  (g 6 7 8 = false ∧ g 7 8 9 = false) →
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false) →
  (g 5 6 8 = false ∧ g 7 9 10 = true ∧ g 8 10 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch H4: g 5 6 8 = true, g 7 9 10 = true. -/
def H4 : Prop := ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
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
  (g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false) →
  (g 5 6 8 = true ∧ g 7 9 10 = true) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 g
  dsimp only
  intro hp hno5 hm5 hno6 hcent hflank
  let grev : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g c.rev b.rev a.rev
  have hpR := packet_rev g hp
  have hno5R : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → grev a b c = true :=
    fun h => hno5 (mono_of_rev g true 5 h)
  have hm5R := mono_rev g false 5 hm5
  have hno6R : ¬ ∃ S : Finset (Fin 16), S.card = 6 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → grev a b c = false :=
    fun h => hno6 (mono_of_rev g false 6 h)
  have hcentR : grev 6 7 8 = false ∧ grev 7 8 9 = false := ⟨hcent.2, hcent.1⟩
  have hflankR : grev 5 6 7 = true ∧ grev 8 9 10 = true ∧
      grev 3 4 5 = false ∧ grev 10 11 12 = false :=
    ⟨hflank.2.1, hflank.1, hflank.2.2.2, hflank.2.2.1⟩
  have unrev :
      (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
          (∀ x ∈ A, a < x → x < c → x = b) → grev a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
          (∀ x ∈ B, a < x → x < c → x = b) → grev a b c = true) ∧
        A.card = 4 ∧ B.card = 4) ∨
      (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
          (∀ x ∈ A, a < x → x < c → x = b) → grev a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
          (∀ x ∈ B, a < x → x < c → x = b) → grev a b c = true) ∧
        A.card = 5 ∧ B.card = 3) →
      (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
          (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
          (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
        A.card = 4 ∧ B.card = 4) ∨
      (∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c →
          (∀ x ∈ A, a < x → x < c → x = b) → g a b c = false) ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c →
          (∀ x ∈ B, a < x → x < c → x = b) → g a b c = true) ∧
        A.card = 5 ∧ B.card = 3) :=
    fun h => h.elim (fun h44 => Or.inl (joined_of_rev g 4 4 h44))
                    (fun h53 => Or.inr (joined_of_rev g 5 3 h53))
  cases h568 : g 5 6 8 <;> cases h7910 : g 7 9 10
  · exact h1 g hp hno5 hm5 hno6 hcent hflank ⟨h568, h7910⟩
  · cases h81011 : g 8 10 11
    · exact h2 g hp hno5 hm5 hno6 hcent hflank ⟨h568, h7910, h81011⟩
    · exact h3 g hp hno5 hm5 hno6 hcent hflank ⟨h568, h7910, h81011⟩
  · cases h457 : g 4 5 7
    · exact unrev (h2 grev hpR hno5R hm5R hno6R hcentR hflankR ⟨h7910, h568, h457⟩)
    · exact unrev (h3 grev hpR hno5R hm5R hno6R hcentR hflankR ⟨h7910, h568, h457⟩)
  · exact h4 g hp hno5 hm5 hno6 hcent hflank ⟨h568, h7910⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
