import OMAReductions.R_mo_244490_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ¬ ((![0, 0, 0] : Cell) ∈ a 9 ∨ (![0, 0, 0] : Cell) ∈ a 10 ∨ (![0, 0, 0] : Cell) ∈ a 12) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 3

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 9 ∨ (![0, 0, 0] : Cell) ∈ a 10 ∨ (![0, 0, 0] : Cell) ∈ a 12) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 11

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 7988

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 7578

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1.H3 := by
  intro h1 h2 h3 h4
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let Xz (z : Fin 2) : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (z : ℤ)])
  let Q (a : Fin 13 → Finset Cell) : Prop :=
    (![0, 0, 0] : Cell) ∈ a 9 ∨ (![0, 0, 0] : Cell) ∈ a 10 ∨ (![0, 0, 0] : Cell) ∈ a 12
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let S1 := {a : Fin 13 → Finset Cell // a 4 = Xz 0 ∧ a 1 = T1 ∧ ¬ Q a ∧ Legal a}
  let S2 := {a : Fin 13 → Finset Cell // a 4 = Xz 0 ∧ a 1 = T1 ∧ Q a ∧ Legal a}
  let S3 := {a : Fin 13 → Finset Cell // a 4 = Xz 0 ∧ a 1 ≠ T1 ∧ Legal a}
  let S4 := {a : Fin 13 → Finset Cell // a 4 = Xz 1 ∧ Legal a}
  let Target := Σ z : Fin 2, {a : Fin 13 → Finset Cell // a 4 = Xz z ∧ Legal a}
  change Nat.card S1 = 3 at h1
  change Nat.card S2 = 11 at h2
  change Nat.card S3 = 7988 at h3
  change Nat.card S4 = 7578 at h4
  change Nat.card Target = 15580
  have : Finite S1 := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite S2 := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite S3 := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite S4 := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  let toTarget : ((S1 ⊕ S2) ⊕ S3) ⊕ S4 → Target
    | Sum.inl (Sum.inl (Sum.inl x)) => ⟨0, ⟨x.1, x.2.1, x.2.2.2.2⟩⟩
    | Sum.inl (Sum.inl (Sum.inr x)) => ⟨0, ⟨x.1, x.2.1, x.2.2.2.2⟩⟩
    | Sum.inl (Sum.inr x) => ⟨0, ⟨x.1, x.2.1, x.2.2.2⟩⟩
    | Sum.inr x => ⟨1, ⟨x.1, x.2⟩⟩
  let fromTarget : Target → ((S1 ⊕ S2) ⊕ S3) ⊕ S4 := fun ⟨z, ⟨a, ha⟩⟩ =>
    if hz : z = 0 then
      have hx0 : a 4 = Xz 0 := hz ▸ ha.1
      if hT : a 1 = T1 then
        if hQ : Q a then
          Sum.inl (Sum.inl (Sum.inr ⟨a, hx0, hT, hQ, ha.2⟩))
        else
          Sum.inl (Sum.inl (Sum.inl ⟨a, hx0, hT, hQ, ha.2⟩))
      else
        Sum.inl (Sum.inr ⟨a, hx0, hT, ha.2⟩)
    else
      have hz1 : z = 1 := by fin_cases z <;> first | contradiction | rfl
      have hx1 : a 4 = Xz 1 := hz1 ▸ ha.1
      Sum.inr ⟨a, hx1, ha.2⟩
  let e : ((S1 ⊕ S2) ⊕ S3) ⊕ S4 ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := by
        rintro (((⟨a, hx, hT, hQ, hL⟩ | ⟨a, hx, hT, hQ, hL⟩) | ⟨a, hx, hT, hL⟩) | ⟨a, hx, hL⟩)
        · simp [toTarget, fromTarget, hT, hQ]
        · simp [toTarget, fromTarget, hT, hQ]
        · simp [toTarget, fromTarget, hT]
        · simp [toTarget, fromTarget]
      right_inv := by
        rintro ⟨z, ⟨a, hx, hL⟩⟩
        fin_cases z
        · by_cases hT : a 1 = T1
          · by_cases hQ : Q a
            · simp [toTarget, fromTarget, hT, hQ]
            · simp [toTarget, fromTarget, hT, hQ]
          · simp [toTarget, fromTarget, hT]
        · simp [toTarget, fromTarget] }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1
