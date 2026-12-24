import OMAReductions.R_mo_244490_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H2_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 4

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∉ a 9 ∧
    (![0, 0, 0] : Cell) ∈ a 10 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 5

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∉ a 9 ∧
    (![0, 0, 0] : Cell) ∉ a 10 ∧
    (![0, 0, 0] : Cell) ∈ a 12 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 2

theorem main : H1 → H2 → H3 → OMA.R_mo_244490_R1_H3_R1.H2 := by
  intro h1 h2 h3
  let X0 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let Q (a : Fin 13 → Finset Cell) : Prop := c0 ∈ a 9 ∨ c0 ∈ a 10 ∨ c0 ∈ a 12
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let S1 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ Legal a}
  let S2 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∉ a 9 ∧ c0 ∈ a 10 ∧ Legal a}
  let S3 := {a : Fin 13 → Finset Cell //
    a 4 = X0 ∧ a 1 = T1 ∧ c0 ∉ a 9 ∧ c0 ∉ a 10 ∧ c0 ∈ a 12 ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ Q a ∧ Legal a}
  change Nat.card S1 = 4 at h1
  change Nat.card S2 = 5 at h2
  change Nat.card S3 = 2 at h3
  change Nat.card Target = 11
  have : Finite S1 := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite S2 := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite S3 := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  let toTarget : (S1 ⊕ S2) ⊕ S3 → Target
    | Sum.inl (Sum.inl x) => ⟨x.1, x.2.1, x.2.2.1, Or.inl x.2.2.2.1, x.2.2.2.2⟩
    | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1, x.2.2.1, Or.inr (Or.inl x.2.2.2.2.1), x.2.2.2.2.2⟩
    | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1, Or.inr (Or.inr x.2.2.2.2.2.1), x.2.2.2.2.2.2⟩
  let fromTarget : Target → (S1 ⊕ S2) ⊕ S3 := fun ⟨a, hx, hT, hQ, hL⟩ =>
    if h9 : c0 ∈ a 9 then
      Sum.inl (Sum.inl ⟨a, hx, hT, h9, hL⟩)
    else if h10 : c0 ∈ a 10 then
      Sum.inl (Sum.inr ⟨a, hx, hT, h9, h10, hL⟩)
    else
      have h12 : c0 ∈ a 12 := by rcases hQ with h | h | h <;> first | contradiction | exact h
      Sum.inr ⟨a, hx, hT, h9, h10, h12, hL⟩
  let e : (S1 ⊕ S2) ⊕ S3 ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := by
        rintro ((⟨a, hx, hT, h9, hL⟩ | ⟨a, hx, hT, h9, h10, hL⟩) | ⟨a, hx, hT, h9, h10, h12, hL⟩)
        · simp [toTarget, fromTarget, h9]
        · simp [toTarget, fromTarget, h9, h10]
        · simp [toTarget, fromTarget, h9, h10]
      right_inv := by
        rintro ⟨a, hx, hT, hQ, hL⟩
        by_cases h9 : c0 ∈ a 9
        · simp [toTarget, fromTarget, h9]
        · by_cases h10 : c0 ∈ a 10
          · simp [toTarget, fromTarget, h9, h10]
          · simp [toTarget, fromTarget, h9, h10] }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, h1, h2, h3]

end OMA.R_mo_244490_R1_H3_R1_H2_R1
