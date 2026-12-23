import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (![2, 0, 0] : Cell) ∈ a 0 ∧
    (![1, 3, 0] : Cell) ∈ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (![2, 0, 0] : Cell) ∈ a 0 ∧
    (![1, 3, 0] : Cell) ∉ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (![2, 0, 0] : Cell) ∉ a 0 ∧
    (![1, 3, 0] : Cell) ∈ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (![2, 0, 0] : Cell) ∉ a 0 ∧
    (![1, 3, 0] : Cell) ∉ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  let X0 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let c1 : Cell := ![2, 0, 0]
  let c2 : Cell := ![1, 3, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let S1 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ c1 ∈ a 0 ∧ c2 ∈ a 5 ∧ Legal a}
  let S2 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ c1 ∈ a 0 ∧ c2 ∉ a 5 ∧ Legal a}
  let S3 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ c1 ∉ a 0 ∧ c2 ∈ a 5 ∧ Legal a}
  let S4 := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ c1 ∉ a 0 ∧ c2 ∉ a 5 ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 = T1 ∧ c0 ∈ a 9 ∧ Legal a}
  change Nat.card S1 = 1 at h1
  change Nat.card S2 = 1 at h2
  change Nat.card S3 = 1 at h3
  change Nat.card S4 = 1 at h4
  change Nat.card Target = 4
  have : Finite S1 := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite S2 := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite S3 := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite S4 := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  let toTarget : (S1 ⊕ S2) ⊕ (S3 ⊕ S4) → Target
    | Sum.inl (Sum.inl ⟨a, hx, hT, h9, _, _, hL⟩) => ⟨a, hx, hT, h9, hL⟩
    | Sum.inl (Sum.inr ⟨a, hx, hT, h9, _, _, hL⟩) => ⟨a, hx, hT, h9, hL⟩
    | Sum.inr (Sum.inl ⟨a, hx, hT, h9, _, _, hL⟩) => ⟨a, hx, hT, h9, hL⟩
    | Sum.inr (Sum.inr ⟨a, hx, hT, h9, _, _, hL⟩) => ⟨a, hx, hT, h9, hL⟩
  let fromTarget : Target → (S1 ⊕ S2) ⊕ (S3 ⊕ S4) := fun ⟨a, hx, hT, h9, hL⟩ =>
    if hp1 : c1 ∈ a 0 then
      if hp2 : c2 ∈ a 5 then
        Sum.inl (Sum.inl ⟨a, hx, hT, h9, hp1, hp2, hL⟩)
      else
        Sum.inl (Sum.inr ⟨a, hx, hT, h9, hp1, hp2, hL⟩)
    else
      if hp2 : c2 ∈ a 5 then
        Sum.inr (Sum.inl ⟨a, hx, hT, h9, hp1, hp2, hL⟩)
      else
        Sum.inr (Sum.inr ⟨a, hx, hT, h9, hp1, hp2, hL⟩)
  let e : (S1 ⊕ S2) ⊕ (S3 ⊕ S4) ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := by
        rintro (((⟨a, hx, hT, h9, hp1, hp2, hL⟩) | (⟨a, hx, hT, h9, hp1, hp2, hL⟩)) |
                ((⟨a, hx, hT, h9, hp1, hp2, hL⟩) | (⟨a, hx, hT, h9, hp1, hp2, hL⟩)))
        · simp [toTarget, fromTarget, hp1, hp2]
        · simp [toTarget, fromTarget, hp1, hp2]
        · simp [toTarget, fromTarget, hp1, hp2]
        · simp [toTarget, fromTarget, hp1, hp2]
      right_inv := by
        rintro ⟨a, hx, hT, h9, hL⟩
        simp only [fromTarget]
        split <;> split <;> simp [toTarget] }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1
