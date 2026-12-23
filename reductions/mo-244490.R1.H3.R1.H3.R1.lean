import OMAReductions.R_mo_244490_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H3_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 0 ∨ (![0, 0, 0] : Cell) ∈ a 1 ∨ (![0, 0, 0] : Cell) ∈ a 2) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1960

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 0 ∨ (![0, 0, 0] : Cell) ∈ a 1 ∨ (![0, 0, 0] : Cell) ∈ a 2) ∧
    ((![0, 0, 0] : Cell) ∈ a 3 ∨ (![0, 0, 0] : Cell) ∈ a 5) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 2057

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 0 ∨ (![0, 0, 0] : Cell) ∈ a 1 ∨ (![0, 0, 0] : Cell) ∈ a 2) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 3 ∨ (![0, 0, 0] : Cell) ∈ a 5) ∧
    ((![0, 0, 0] : Cell) ∈ a 6 ∨ (![0, 0, 0] : Cell) ∈ a 7 ∨
      (![0, 0, 0] : Cell) ∈ a 8 ∨ (![0, 0, 0] : Cell) ∈ a 9) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1522

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 0 ∨ (![0, 0, 0] : Cell) ∈ a 1 ∨ (![0, 0, 0] : Cell) ∈ a 2) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 3 ∨ (![0, 0, 0] : Cell) ∈ a 5) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 6 ∨ (![0, 0, 0] : Cell) ∈ a 7 ∨
      (![0, 0, 0] : Cell) ∈ a 8 ∨ (![0, 0, 0] : Cell) ∈ a 9) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 2449

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  let X0 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let P1 (a : Fin 13 → Finset Cell) : Prop :=
    (![0, 0, 0] : Cell) ∈ a 0 ∨ (![0, 0, 0] : Cell) ∈ a 1 ∨ (![0, 0, 0] : Cell) ∈ a 2
  let P2 (a : Fin 13 → Finset Cell) : Prop :=
    (![0, 0, 0] : Cell) ∈ a 3 ∨ (![0, 0, 0] : Cell) ∈ a 5
  let P3 (a : Fin 13 → Finset Cell) : Prop :=
    (![0, 0, 0] : Cell) ∈ a 6 ∨ (![0, 0, 0] : Cell) ∈ a 7 ∨
      (![0, 0, 0] : Cell) ∈ a 8 ∨ (![0, 0, 0] : Cell) ∈ a 9
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let S1 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ P1 a ∧ Legal a}
  let S2 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ ¬ P1 a ∧ P2 a ∧ Legal a}
  let S3 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ ¬ P1 a ∧ ¬ P2 a ∧ P3 a ∧ Legal a}
  let S4 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ ¬ P1 a ∧ ¬ P2 a ∧ ¬ P3 a ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ Legal a}
  change Nat.card S1 = 1960 at h1
  change Nat.card S2 = 2057 at h2
  change Nat.card S3 = 1522 at h3
  change Nat.card S4 = 2449 at h4
  change Nat.card Target = 7988
  have : Finite S1 := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite S2 := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite S3 := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite S4 := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  let toTarget : ((S1 ⊕ S2) ⊕ S3) ⊕ S4 → Target
    | Sum.inl (Sum.inl (Sum.inl x)) => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2⟩
    | Sum.inl (Sum.inl (Sum.inr x)) => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2.2⟩
    | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2.2.2⟩
    | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.2.2.2⟩
  let fromTarget : Target → ((S1 ⊕ S2) ⊕ S3) ⊕ S4 := fun ⟨a, hx, hT, hL⟩ =>
    if hp1 : P1 a then
      Sum.inl (Sum.inl (Sum.inl ⟨a, hx, hT, hp1, hL⟩))
    else if hp2 : P2 a then
      Sum.inl (Sum.inl (Sum.inr ⟨a, hx, hT, hp1, hp2, hL⟩))
    else if hp3 : P3 a then
      Sum.inl (Sum.inr ⟨a, hx, hT, hp1, hp2, hp3, hL⟩)
    else
      Sum.inr ⟨a, hx, hT, hp1, hp2, hp3, hL⟩
  let e : ((S1 ⊕ S2) ⊕ S3) ⊕ S4 ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := by
        rintro (((⟨a, hx, hT, h1', hL⟩ | ⟨a, hx, hT, h1', h2', hL⟩) |
          ⟨a, hx, hT, h1', h2', h3', hL⟩) | ⟨a, hx, hT, h1', h2', h3', hL⟩)
        · simp [toTarget, fromTarget, h1']
        · simp [toTarget, fromTarget, h1', h2']
        · simp [toTarget, fromTarget, h1', h2', h3']
        · simp [toTarget, fromTarget, h1', h2', h3']
      right_inv := by
        rintro ⟨a, hx, hT, hL⟩
        by_cases hp1 : P1 a
        · simp [toTarget, fromTarget, hp1]
        · by_cases hp2 : P2 a
          · simp [toTarget, fromTarget, hp1, hp2]
          · by_cases hp3 : P3 a
            · simp [toTarget, fromTarget, hp1, hp2, hp3]
            · simp [toTarget, fromTarget, hp1, hp2, hp3] }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1_H3_R1
