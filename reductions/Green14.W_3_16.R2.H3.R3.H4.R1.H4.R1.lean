import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H4_R1
import Mathlib

/-! Check each central color word in a separate certificate. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1_H4_R1

/-- The central word 13 at reflection pair 5. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, c 115 = true → c 122 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ j < 5, c (110+j) = (13 : Nat).testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

/-- The central word 19 at reflection pair 5. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, c 115 = true → c 122 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ j < 5, c (110+j) = (19 : Nat).testBit j) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1.H4 := by
  intro h1 h2 c i w hc hl hr hne bits avoid
  rcases hc with ⟨hi, rfl | rfl⟩
  · exact h1 c (by simpa [hi] using hl) (by simpa [hi] using hr)
      (by simpa [hi] using hne) (by simpa [hi] using bits) avoid
  · exact h2 c (by simpa [hi] using hl) (by simpa [hi] using hr)
      (by simpa [hi] using hne) (by simpa [hi] using bits) avoid

end OMA.R_Green14_W_3_16_R2_H3_R3_H4_R1_H4_R1
