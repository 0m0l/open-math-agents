import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H4_R1_H2_R1
import Mathlib

/-! Split the remaining central word by the color at position 130. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 130 = false → c 114 = true → c 123 = true →
    (∀ j < 4, c (110+j) ≠ c (127-j)) →
    (∀ j < 4, c (110+j) = (11 : Nat).testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

def H2 : Prop :=
  ∀ c : Nat → Bool, c 130 = true → c 114 = true → c 123 = true →
    (∀ j < 4, c (110+j) ≠ c (127-j)) →
    (∀ j < 4, c (110+j) = (11 : Nat).testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1_H2_R1.H2 := by
  intro h1 h2 c hl hr hne bits avoid
  cases hb : c 130
  · exact h1 c hb hl hr hne bits avoid
  · exact h2 c hb hl hr hne bits avoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1_H2_R1_H2_R1
