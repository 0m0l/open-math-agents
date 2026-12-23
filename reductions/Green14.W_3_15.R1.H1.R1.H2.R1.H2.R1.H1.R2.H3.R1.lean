import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = true →
    r (Fin.ofNat 217 69) = true →
    r (Fin.ofNat 217 18) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = true →
    r (Fin.ofNat 217 69) = true →
    r (Fin.ofNat 217 18) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = true →
    r (Fin.ofNat 217 69) = false →
    r (Fin.ofNat 217 79) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = true →
    r (Fin.ofNat 217 69) = false →
    r (Fin.ofNat 217 79) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 h108 h112 gap noRed noBlue
  by_cases b69 : r (Fin.ofNat 217 69) = true
  · by_cases b18 : r (Fin.ofNat 217 18) = true
    · exact useH1 r p74 p77 b69 b18 h108 h112 gap noRed noBlue
    · exact useH2 r p74 p77 b69 (Bool.eq_false_iff.mpr b18) h108 h112 gap noRed noBlue
  · by_cases b79 : r (Fin.ofNat 217 79) = true
    · exact useH3 r p74 p77 (Bool.eq_false_iff.mpr b69) b79 h108 h112 gap noRed noBlue
    · exact useH4 r p74 p77 (Bool.eq_false_iff.mpr b69) (Bool.eq_false_iff.mpr b79) h108 h112 gap noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1
