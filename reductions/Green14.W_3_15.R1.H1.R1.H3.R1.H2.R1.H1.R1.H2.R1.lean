import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Reduction Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @Goodideax

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = false →
    r (Fin.ofNat 217 153) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = false →
    r (Fin.ofNat 217 153) = false →
    r (Fin.ofNat 217 157) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = false →
    r (Fin.ofNat 217 153) = false →
    r (Fin.ofNat 217 157) = false →
    r (Fin.ofNat 217 135) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 119) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 119 → r i = false) →
    r (Fin.ofNat 217 106) = true →
    r (Fin.ofNat 217 120) = false →
    r (Fin.ofNat 217 153) = false →
    r (Fin.ofNat 217 157) = false →
    r (Fin.ofNat 217 135) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p1 p2 p3 p4 r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp noRed noBlue
  cases h153 : r (Fin.ofNat 217 153) with
  | true => exact p1 r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp h153 noRed noBlue
  | false =>
    cases h157 : r (Fin.ofNat 217 157) with
    | true => exact p2 r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp h153 h157 noRed noBlue
    | false =>
      cases h135 : r (Fin.ofNat 217 135) with
      | true => exact p3 r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp h153 h157 h135 noRed noBlue
      | false => exact p4 r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp h153 h157 h135 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
