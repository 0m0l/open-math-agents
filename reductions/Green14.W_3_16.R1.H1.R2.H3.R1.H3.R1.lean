import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1
import Mathlib

/-! Check bounded groups of late central blue words. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H3_R1

private def NoRed (c : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+2*d < n → ¬ ∀ t : Fin 3, c (a+t.val*d) = true

private def NoBlue (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+15*d < 238 → ¬ ∀ t : Fin 16, c (a+t.val*d) = false

private def CentralPattern (c : Nat → Bool) (i w : Nat) (b : Bool) : Prop :=
  c (110+i) = b ∧ c (127-i) = b ∧
    ∀ j < i, c (110+j) = w.testBit j ∧ c (127-j) = !(w.testBit j)

def H1 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    ∀ w ∈ [45], CentralPattern c 6 w false → False

def H2 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    ∀ w ∈ [13, 41], CentralPattern c 6 w false → False

def H3 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    ∀ w ∈ [19, 37, 51], CentralPattern c 6 w false → False

def H4 : Prop :=
  ∀ c : Nat → Bool, c 0 = true → c 237 = true → NoRed c 238 → NoBlue c →
    (∀ w ∈ [1, 3, 5, 7, 9, 11, 15, 17, 21, 23, 25, 27, 29, 31, 33, 35, 39, 43, 47, 49, 53, 55, 57, 59, 61, 63], CentralPattern c 6 w false → False) ∧
    (∀ w : Nat, w < 128 → w % 2 = 1 → CentralPattern c 7 w false → False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 c l r hr hb i w hi hi' hw ho hc
  rcases (show i = 6 ∨ i = 7 by omega) with rfl | rfl
  · by_cases hA : w ∈ [45]
    · exact h1 c l r hr hb w hA hc
    by_cases hB : w ∈ [13, 41]
    · exact h2 c l r hr hb w hB hc
    by_cases hC : w ∈ [19, 37, 51]
    · exact h3 c l r hr hb w hC hc
    apply (h4 c l r hr hb).1 w _ hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA hB hC ⊢
    omega
  · exact (h4 c l r hr hb).2 w hw ho hc

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H3_R1
