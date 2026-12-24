import OMAReductions.R_mo_244490_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Split the assemblies by the piece that covers the corner cell `(0, 0, 0)`: piece 0, piece 1 or
piece 2. For piece 2, split again by whether the same piece covers the cell `(1, 0, 0)`. The four
cases are disjoint because every box cell is covered by exactly one piece.
-/

namespace OMA.R_mo_244490_R1_H3_R1_H4_R1_H1_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 0 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 288

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 1 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 224

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 2 ∧ (![1, 0, 0] : Cell) ∈ a 2) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 808

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 2 ∧ (![1, 0, 0] : Cell) ∉ a 2) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 732

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  let X1 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let c1 : Cell := ![1, 0, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let A (k : Fin 13) := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ c0 ∈ a k ∧ Legal a}
  let B := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ (c0 ∈ a 2 ∧ c1 ∈ a 2) ∧ Legal a}
  let C := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ (c0 ∈ a 2 ∧ c1 ∉ a 2) ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell //
    a 4 = X1 ∧ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ Legal a}
  change Nat.card (A 0) = 288 at h1
  change Nat.card (A 1) = 224 at h2
  change Nat.card B = 808 at h3
  change Nat.card C = 732 at h4
  change Nat.card Target = 2052
  have : Finite (A 0) := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite (A 1) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  have huniq : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ i j, c0 ∈ a i → c0 ∈ a j → i = j := by
    intro a hL i j hi hj
    obtain ⟨k, _, hk⟩ := hL.2 c0 ((hL.1 i).1 hi)
    exact (hk i hi).trans (hk j hj).symm
  let f : ((A 0 ⊕ A 1) ⊕ B) ⊕ C → Target
    | Sum.inl (Sum.inl (Sum.inl x)) => ⟨x.1, x.2.1, Or.inl x.2.2.1, x.2.2.2⟩
    | Sum.inl (Sum.inl (Sum.inr x)) => ⟨x.1, x.2.1, Or.inr (Or.inl x.2.2.1), x.2.2.2⟩
    | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1, Or.inr (Or.inr x.2.2.1.1), x.2.2.2⟩
    | Sum.inr x => ⟨x.1, x.2.1, Or.inr (Or.inr x.2.2.1.1), x.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) | ⟨a, ha⟩)
        (((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) | ⟨b, hb⟩) h <;>
        have hab : a = b := congrArg Subtype.val h <;> subst hab <;>
        first
          | rfl
          | exact absurd ha.2.1.2 hb.2.1.2
          | exact absurd hb.2.1.2 ha.2.1.2
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1 hb.2.1) (by decide)
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1 hb.2.1.1) (by decide)
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1.1 hb.2.1) (by decide)
    · rintro ⟨a, hX, h0 | h0 | h0, hL⟩
      · exact ⟨Sum.inl (Sum.inl (Sum.inl ⟨a, hX, h0, hL⟩)), rfl⟩
      · exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨a, hX, h0, hL⟩)), rfl⟩
      · by_cases h9 : c1 ∈ a 2
        · exact ⟨Sum.inl (Sum.inr ⟨a, hX, ⟨h0, h9⟩, hL⟩), rfl⟩
        · exact ⟨Sum.inr ⟨a, hX, ⟨h0, h9⟩, hL⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1_H4_R1_H1_R1
