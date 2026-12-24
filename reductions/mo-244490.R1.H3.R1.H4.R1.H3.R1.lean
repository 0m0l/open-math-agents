import OMAReductions.R_mo_244490_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

/-!
Split the assemblies by the piece that covers the corner cell `(0, 0, 0)`: piece 8 or piece 9.
For piece 8, split again by whether the same piece covers the cell `(0, 2, 0)`. The three cases
are disjoint because every box cell is covered by exactly one piece. The condition that pieces
0, 1, 2, 6 and 7 miss the corner then holds automatically.
-/

namespace OMA.R_mo_244490_R1_H3_R1_H4_R1_H3_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

def H1 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 8 ∧ (![0, 2, 0] : Cell) ∈ a 8) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 630

def H2 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    ((![0, 0, 0] : Cell) ∈ a 8 ∧ (![0, 2, 0] : Cell) ∉ a 8) ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 845

def H3 : Prop :=
  Nat.card {a : Fin 13 → Finset Cell //
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)} = 803

theorem main : H1 → H2 → H3 → OMA.R_mo_244490_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3
  let X1 : Finset Cell := (pieces 4).image (fun p => p + ![0, 0, (1 : ℤ)])
  let c0 : Cell := ![0, 0, 0]
  let c1 : Cell := ![0, 2, 0]
  let Legal (a : Fin 13 → Finset Cell) : Prop :=
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)
  let A := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ (c0 ∈ a 8 ∧ c1 ∈ a 8) ∧ Legal a}
  let B := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ (c0 ∈ a 8 ∧ c1 ∉ a 8) ∧ Legal a}
  let C := {a : Fin 13 → Finset Cell // a 4 = X1 ∧ c0 ∈ a 9 ∧ Legal a}
  let Target := {a : Fin 13 → Finset Cell //
    a 4 = X1 ∧ ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7) ∧ (c0 ∈ a 8 ∨ c0 ∈ a 9) ∧ Legal a}
  change Nat.card A = 630 at h1
  change Nat.card B = 845 at h2
  change Nat.card C = 803 at h3
  change Nat.card Target = 2278
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [h3]; decide)
  have huniq : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ i j, c0 ∈ a i → c0 ∈ a j → i = j := by
    intro a hL i j hi hj
    obtain ⟨k, _, hk⟩ := hL.2 c0 ((hL.1 i).1 hi)
    exact (hk i hi).trans (hk j hj).symm
  have hno : ∀ (a : Fin 13 → Finset Cell), Legal a → ∀ k : Fin 13, 8 ≤ k → c0 ∈ a k →
      ¬ (c0 ∈ a 0 ∨ c0 ∈ a 1 ∨ c0 ∈ a 2) ∧ ¬ (c0 ∈ a 6 ∨ c0 ∈ a 7) := by
    intro a hL k hk hc
    refine ⟨?_, ?_⟩ <;> [rintro (h | h | h); rintro (h | h)]
    · exact absurd (huniq a hL _ _ h hc ▸ hk) (by decide)
    · exact absurd (huniq a hL _ _ h hc ▸ hk) (by decide)
    · exact absurd (huniq a hL _ _ h hc ▸ hk) (by decide)
    · exact absurd (huniq a hL _ _ h hc ▸ hk) (by decide)
    · exact absurd (huniq a hL _ _ h hc ▸ hk) (by decide)
  let f : (A ⊕ B) ⊕ C → Target
    | Sum.inl (Sum.inl x) =>
        ⟨x.1, x.2.1, (hno x.1 x.2.2.2 8 (by decide) x.2.2.1.1).1,
          (hno x.1 x.2.2.2 8 (by decide) x.2.2.1.1).2, Or.inl x.2.2.1.1, x.2.2.2⟩
    | Sum.inl (Sum.inr x) =>
        ⟨x.1, x.2.1, (hno x.1 x.2.2.2 8 (by decide) x.2.2.1.1).1,
          (hno x.1 x.2.2.2 8 (by decide) x.2.2.1.1).2, Or.inl x.2.2.1.1, x.2.2.2⟩
    | Sum.inr x =>
        ⟨x.1, x.2.1, (hno x.1 x.2.2.2 9 (by decide) x.2.2.1).1,
          (hno x.1 x.2.2.2 9 (by decide) x.2.2.1).2, Or.inr x.2.2.1, x.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ((⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩) ((⟨b, hb⟩ | ⟨b, hb⟩) | ⟨b, hb⟩) h <;>
        have hab : a = b := congrArg Subtype.val h <;> subst hab <;>
        first
          | rfl
          | exact absurd ha.2.1.2 hb.2.1.2
          | exact absurd hb.2.1.2 ha.2.1.2
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1 hb.2.1.1) (by decide)
          | exact absurd (huniq a ha.2.2 _ _ ha.2.1.1 hb.2.1) (by decide)
    · rintro ⟨a, hX, _, _, h0 | h0, hL⟩
      · by_cases h9 : c1 ∈ a 8
        · exact ⟨Sum.inl (Sum.inl ⟨a, hX, ⟨h0, h9⟩, hL⟩), rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨a, hX, ⟨h0, h9⟩, hL⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, hX, h0, hL⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_sum, h1, h2, h3]

end OMA.R_mo_244490_R1_H3_R1_H4_R1_H3_R1
