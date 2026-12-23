import OMAReductions.R_mo_487157_R3_H2_R1

namespace OMA.R_mo_487157_R3_H2_R1_H3_R1
open OMA.S_mo_487157

/-- Linear large-width exclusion, for every odd board size. -/
def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), Odd p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool) (d : ℕ), 0 < d ∧ 10*d + 2 < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
        q b - q a = (p : ℤ) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) →
    False

/-- Remaining tilings after excluding both large-width regimes and the preceding finite family. -/
def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime → 5 ≤ p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (¬ ∃ (i : Fin p) (vertical : Bool) (d : ℕ), 0 < d ∧ 2*d*d + 6*d < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
        q b - q a = (p : ℤ) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) →
    (¬ (p = 13 ∧ (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      q b - q a = 10 ∧ ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b))) →
    (¬ ∃ (i : Fin p) (vertical : Bool) (d : ℕ), 0 < d ∧ 10*d + 2 < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
        q b - q a = (p : ℤ) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) →
    ∀ i, Straight (tiles i)

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1.H3 := by
  intro hwide hremain p tiles hp hp5 ht hc hd hb hlong h13
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  by_cases hw : ∃ (i : Fin p) (vertical : Bool) (d : ℕ), 0 < d ∧ 10*d + 2 < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
        q b - q a = (p : ℤ) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b
  · exact False.elim (hwide p tiles hodd ht hc hd hb hw)
  · exact hremain p tiles hp hp5 ht hc hd hb hlong h13 hw

end OMA.R_mo_487157_R3_H2_R1_H3_R1
