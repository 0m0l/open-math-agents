import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1 of step Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 159) = true →
    r (Fin.ofNat 217 143) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 159) = true →
    r (Fin.ofNat 217 143) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 159) = false →
    r (Fin.ofNat 217 141) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 159) = false →
    r (Fin.ofNat 217 141) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro part1 part2 part3 part4 r hb108_hyp hr121_hyp hmid_hyp hb106_hyp noRed noBlue
  cases hp0 : r (Fin.ofNat 217 159) with
  | true =>
    cases hpL : r (Fin.ofNat 217 143) with
    | true => exact part1 r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hp0 hpL noRed noBlue
    | false => exact part2 r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hp0 hpL noRed noBlue
  | false =>
    cases hpR : r (Fin.ofNat 217 141) with
    | true => exact part3 r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hp0 hpR noRed noBlue
    | false => exact part4 r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hp0 hpR noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
