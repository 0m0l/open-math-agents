import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1

/-!
Split the disjunction `(c 106 = true ∨ (c 106 = false ∧ c 115 = true))` into its two balanced
sub-hypotheses (`~58k` and `~60k` leaves).
-/

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

/-- Exclude `i = 3, w = 3, c 94,100,103 = false, c 106 = true`. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = false →
    c 106 = true → Avoids c → False

/-- Exclude `i = 3, w = 3, c 94,100,103,106 = false, c 115 = true`. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, Central c 3 3 → c 94 = false → c 100 = false → c 103 = false →
    c 106 = false → c 115 = true → Avoids c → False

theorem main : H1 → H2 →
    OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 c hcent h94 h100 h103 hdisj havoid
  rcases hdisj with h106 | ⟨h106, h115⟩
  · exact h1 c hcent h94 h100 h103 h106 havoid
  · exact h2 c hcent h94 h100 h103 h106 h115 havoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
