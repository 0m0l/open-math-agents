import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [9, 11, 25, 27, 37] →
    (∀ j < 6, c (110+j) = w.testBit j) →
    c 116 = false → c 121 = false → c 110 = true →
    (∀ j < 6, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H2 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [13, 19] →
    (∀ j < 6, c (110+j) = w.testBit j) →
    c 116 = false → c 121 = false → c 110 = true →
    (∀ j < 6, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H3 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [41, 51] →
    (∀ j < 6, c (110+j) = w.testBit j) →
    c 116 = false → c 121 = false → c 110 = true →
    (∀ j < 6, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H4 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [45] →
    (∀ j < 6, c (110+j) = w.testBit j) →
    c 116 = false → c 121 = false → c 110 = true →
    (∀ j < 6, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr hFirst earlier avoid
  have redTriple (a d : Nat) (hd : 0 < d) (he : a+2*d < 238)
      (ha : c a = true) (hb : c (a+d) = true) (hc : c (a+2*d) = true) : False := by
    apply avoid true ⟨a,by omega⟩ ⟨d,by omega⟩ hd he
    intro t ht
    change t ≤ 2 at ht
    rcases show t=0 ∨ t=1 ∨ t=2 by omega with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · exact hc
  have opp (j : Nat) (hj : j < 6) : c (127-j) = !c (110+j) := by
    have hn := earlier j hj
    cases hl : c (110+j) <;> cases hr : c (127-j) <;> simp_all

  have right1 : c 126 = !c 111 := opp 1 (by decide)
  have right2 : c 125 = !c 112 := opp 2 (by decide)
  have right3 : c 124 = !c 113 := opp 3 (by decide)
  have right4 : c 123 = !c 114 := opp 4 (by decide)
  have right5 : c 122 = !c 115 := opp 5 (by decide)
  cases left1 : c 111 <;> cases left2 : c 112 <;> cases left3 : c 113 <;> cases left4 : c 114 <;> cases left5 : c 115
  · exact redTriple 122 1 (by decide) (by decide) (by simpa only [left5,Bool.not_false] using right5) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3)
  · exact redTriple 123 1 (by decide) (by decide) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2)
  · exact redTriple 122 2 (by decide) (by decide) (by simpa only [left5,Bool.not_false] using right5) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left1,Bool.not_false] using right1)
  · exact redTriple 124 1 (by decide) (by decide) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2) (by simpa only [left1,Bool.not_false] using right1)
  · apply h1 c 9 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · apply h3 c 41 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · apply h1 c 25 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · exact redTriple 113 1 (by decide) (by decide) left3 left4 left5
  · exact redTriple 122 1 (by decide) (by decide) (by simpa only [left5,Bool.not_false] using right5) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3)
  · apply h1 c 37 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · apply h2 c 13 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · apply h4 c 45 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · exact redTriple 122 1 (by decide) (by decide) (by simpa only [left5,Bool.not_false] using right5) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3)
  · exact redTriple 123 1 (by decide) (by decide) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2)
  · apply h2 c 19 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · apply h3 c 51 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · apply h1 c 11 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · exact redTriple 111 2 (by decide) (by decide) left1 left3 left5
  · apply h1 c 27 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4 | exact left5
  · exact redTriple 111 2 (by decide) (by decide) left1 left3 left5
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H3_R1
