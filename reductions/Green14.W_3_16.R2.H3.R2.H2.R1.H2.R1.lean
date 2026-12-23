import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [5, 13] →
    (∀ j < 5, c (110+j) = w.testBit j) →
    c 115 = false → c 122 = false → c 110 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H2 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [19, 27] →
    (∀ j < 5, c (110+j) = w.testBit j) →
    c 115 = false → c 122 = false → c 110 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H3 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [9, 11] →
    (∀ j < 5, c (110+j) = w.testBit j) →
    c 115 = false → c 122 = false → c 110 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

def H4 : Prop :=
  ∀ (c : Nat → Bool) (w : Nat), w ∈ [25] →
    (∀ j < 5, c (110+j) = w.testBit j) →
    c 115 = false → c 122 = false → c 110 = true →
    (∀ j < 5, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1.H2 := by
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
  have opp (j : Nat) (hj : j < 5) : c (127-j) = !c (110+j) := by
    have hn := earlier j hj
    cases hl : c (110+j) <;> cases hr : c (127-j) <;> simp_all

  have right1 : c 126 = !c 111 := opp 1 (by decide)
  have right2 : c 125 = !c 112 := opp 2 (by decide)
  have right3 : c 124 = !c 113 := opp 3 (by decide)
  have right4 : c 123 = !c 114 := opp 4 (by decide)
  cases left1 : c 111 <;> cases left2 : c 112 <;> cases left3 : c 113 <;> cases left4 : c 114
  · exact redTriple 123 1 (by decide) (by decide) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2)
  · exact redTriple 124 1 (by decide) (by decide) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2) (by simpa only [left1,Bool.not_false] using right1)
  · apply h3 c 9 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · apply h4 c 25 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · apply h1 c 5 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · apply h1 c 13 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · exact redTriple 110 2 (by decide) (by decide) hFirst left2 left4
  · exact redTriple 123 1 (by decide) (by decide) (by simpa only [left4,Bool.not_false] using right4) (by simpa only [left3,Bool.not_false] using right3) (by simpa only [left2,Bool.not_false] using right2)
  · apply h2 c 19 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · apply h3 c 11 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · apply h2 c 27 (by decide) _ hl hr hFirst earlier avoid
    intro j hj
    interval_cases j <;> first | exact hFirst | exact left1 | exact left2 | exact left3 | exact left4
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2
  · exact redTriple 110 1 (by decide) (by decide) hFirst left1 left2

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H2_R1
