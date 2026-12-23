import OMAReductions.R_mo_244490_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy

/-!
Split the assemblies by the piece that covers the corner cell `(0, 0, 0)`:
piece 6, piece 7, piece 8 or piece 9. Exactly one of the four cases holds because every box cell
is covered by exactly one piece.
-/

namespace OMA.R_mo_244490_R1_H3_R1_H3_R1_H3_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 6 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 125

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 7 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 638

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 8 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 125

def H4 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 ≠ (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 634

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_244490_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  let X0 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)])
  let T1 : Finset Cell := (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let A (k : Fin 13) := {a : Fin 13 → Finset Cell // a 4 = X0 ∧ a 1 ≠ T1 ∧ c0 ∈ a k ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell //
    a 4 = X0 ∧ a 1 ≠ T1 ∧ ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ ¬ (c0 ∈ a 3 ∨ c0 ∈ a 5) ∧
    (c0 ∈ a 6 ∨ c0 ∈ a 7 ∨ c0 ∈ a 8 ∨ c0 ∈ a 9) ∧ Legal a}
  change Nat.card (A 6) = 125 at h1
  change Nat.card (A 7) = 638 at h2
  change Nat.card (A 8) = 125 at h3
  change Nat.card (A 9) = 634 at h4
  change Nat.card Target = 1522
  have : Finite (A 6) := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite (A 7) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite (A 8) := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have : Finite (A 9) := Nat.finite_of_card_ne_zero (by rw [h4]; decide)
  have huniq : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ i j, c0 ∈ a i → c0 ∈ a j → i = j := by
    intro a hL i j hi hj
    obtain ⟨k, _, hk⟩ := hL.2 c0 ((hL.1 i).1 hi)
    exact (hk i hi).trans (hk j hj).symm
  have hno1 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k → 5 < k →
      ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) := by
    intro a k hL hk h5k h
    rcases h with h | h | h <;> have hk' := huniq a hL _ _ h hk <;> subst hk' <;>
      exact absurd h5k (by decide)
  have hno2 : ∀ (a : Fin 13 → Finset Cell) (k : Fin 13), Legal a → c0 ∈ a k → 5 < k →
      ¬ (c0 ∈ a 3 ∨ c0 ∈ a 5) := by
    intro a k hL hk h5k h
    rcases h with h | h <;> have hk' := huniq a hL _ _ h hk <;> subst hk' <;>
      exact absurd h5k (by decide)
  let f : ((A 6 ⊕ A 7) ⊕ A 8) ⊕ A 9 → Target
    | Sum.inl (Sum.inl (Sum.inl x)) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 6 x.2.2.2.2 x.2.2.2.1 (by decide), hno2 x.1 6 x.2.2.2.2 x.2.2.2.1 (by decide),
        Or.inl x.2.2.2.1, x.2.2.2.2⟩
    | Sum.inl (Sum.inl (Sum.inr x)) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 7 x.2.2.2.2 x.2.2.2.1 (by decide), hno2 x.1 7 x.2.2.2.2 x.2.2.2.1 (by decide),
        Or.inr (Or.inl x.2.2.2.1), x.2.2.2.2⟩
    | Sum.inl (Sum.inr x) => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 8 x.2.2.2.2 x.2.2.2.1 (by decide), hno2 x.1 8 x.2.2.2.2 x.2.2.2.1 (by decide),
        Or.inr (Or.inr (Or.inl x.2.2.2.1)), x.2.2.2.2⟩
    | Sum.inr x => ⟨x.1, x.2.1, x.2.2.1,
        hno1 x.1 9 x.2.2.2.2 x.2.2.2.1 (by decide), hno2 x.1 9 x.2.2.2.2 x.2.2.2.1 (by decide),
        Or.inr (Or.inr (Or.inr x.2.2.2.1)), x.2.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) | ⟨a, ha⟩)
        (((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) | ⟨b, hb⟩) h <;>
        have hab : a = b := congrArg Subtype.val h <;> subst hab <;>
        first
          | rfl
          | exact absurd (huniq a ha.2.2.2 _ _ ha.2.2.1 hb.2.2.1) (by decide)
    · rintro ⟨a, hX, hT, _, _, h0 | h0 | h0 | h0, hL⟩
      · exact ⟨Sum.inl (Sum.inl (Sum.inl ⟨a, hX, hT, h0, hL⟩)), rfl⟩
      · exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨a, hX, hT, h0, hL⟩)), rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨a, hX, hT, h0, hL⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, hX, hT, h0, hL⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_sum, Nat.card_sum,
    h1, h2, h3, h4]

end OMA.R_mo_244490_R1_H3_R1_H3_R1_H3_R1
