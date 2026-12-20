import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 98) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 128) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 98) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 128) = false →
    r (Fin.ofNat 217 134) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 98) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 128) = false →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 80) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 109) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 109 → r i = false) →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 98) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 116) = false →
    r (Fin.ofNat 217 122) = false →
    r (Fin.ofNat 217 128) = false →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 80) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro part1 part2 part3 part4 r midpoint picked earlier e1 e2 e3 e4 e5 e6 noRed noBlue
  rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 128)) with e7 | e7
  · exact part1 r midpoint picked earlier e1 e2 e3 e4 e5 e6 e7 noRed noBlue
  · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 134)) with e8 | e8
    · exact part2 r midpoint picked earlier e1 e2 e3 e4 e5 e6 e7 e8 noRed noBlue
    · rcases Bool.eq_false_or_eq_true (r (Fin.ofNat 217 80)) with e9 | e9
      · exact part3 r midpoint picked earlier e1 e2 e3 e4 e5 e6 e7 e8 e9 noRed noBlue
      · exact part4 r midpoint picked earlier e1 e2 e3 e4 e5 e6 e7 e8 e9 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
