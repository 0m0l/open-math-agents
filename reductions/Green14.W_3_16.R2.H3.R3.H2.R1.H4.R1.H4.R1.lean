import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1
import Mathlib

/-!
Separate the surviving word 27, which has a checked resolution certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1_H4_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110+i) = false ∧ c (127-i) = false ∧
  (∀ j < i, c (110+j) ≠ c (127-j)) ∧
  (∀ j < i, c (110+j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val+(if b then 2 else 15)*d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b

private def survivors : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [1, 2, 3, 4, 5, 6]
  | 4 => [2, 3, 4, 5, 6, 9, 10, 11, 12, 13]
  | 5 => [4, 5, 6, 9, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27]
  | 6 => [9, 11, 12, 13, 18, 19, 22, 25, 26, 27, 36, 37, 38, 41, 44, 45, 50, 51, 52, 54]
  | 7 => [19, 25, 26, 27, 37, 45, 51, 76, 82, 90, 100, 101, 102, 108]
  | _ => []

def H1 : Prop := ∀ c, Central c 7 27 → Avoids c → False

def H2 : Prop :=
  ∀ c w, w % 2 = 1 → w ∈ survivors 7 → w ≠ 25 → w ≠ 51 → w ≠ 27 →
    Central c 7 w → Avoids c → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1.H4 := by
  intro h1 h2 c w ho hm h25 hOther hc ha
  by_cases hw : w = 27
  · exact h1 c (hw ▸ hc) ha
  · exact h2 c w ho hm h25 hOther hw hc ha

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H4_R1_H4_R1
