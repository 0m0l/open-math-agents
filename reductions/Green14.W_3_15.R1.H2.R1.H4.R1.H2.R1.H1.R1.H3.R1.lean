import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 130) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 130) = false →
    r (Fin.ofNat 217 118) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 130) = false →
    r (Fin.ofNat 217 118) = false →
    r (Fin.ofNat 217 124) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 104) = true →
    r (Fin.ofNat 217 130) = false →
    r (Fin.ofNat 217 118) = false →
    r (Fin.ofNat 217 124) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro part1 part2 part3 part4 r midpoint picked earlier e1 e2 e3 noRed noBlue
  rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 130)) with e4 | e4
  · exact part1 r midpoint picked earlier e1 e2 e3 e4 noRed noBlue
  · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 118)) with e5 | e5
    · exact part2 r midpoint picked earlier e1 e2 e3 e4 e5 noRed noBlue
    · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 124)) with e6 | e6
      · exact part3 r midpoint picked earlier e1 e2 e3 e4 e5 e6 noRed noBlue
      · exact part4 r midpoint picked earlier e1 e2 e3 e4 e5 e6 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
