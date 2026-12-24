import OMAReductions.R_mo_487157_R3

/-!
# Prime-square tiling: long-width and exact 13×13 exclusion reduction
H1 retains the existing unpublished long-width regime. H2 separately isolates
11-wide prototypes on the 13×13 board, for which a complete Lean 4.19 kernel
certificate exists; its upstream type transport and pinned 4.33.1 replay are
separate proof obligations. H3 is the exact complement of both exclusions.
The witnessed interval is the inclusive bounding-box length, on either axis.
This reduction does not assert either child proof or the whole conjecture.
-/

namespace OMA.R_mo_487157_R3_H2_R1
open OMA.S_mo_487157

/-- Long-width exclusion, strengthened to every odd size. -/
def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), Odd p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool) (d : ℕ), 0 < d ∧ 2*d*d + 6*d < p ∧
      ∃ a ∈ tiles i, ∃ b ∈ tiles i,
        let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
        q b - q a = (p : ℤ) - d - 1 ∧
        ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) →
    False

/-- Exclude all 11-wide connected 13-cell tiles, with either orientation;
this finite case is independently supported by a complete exact-cover certificate. -/
def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      q b - q a = 10 ∧ ∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) →
    False

/-- The remaining case: no bounding-box side lies in the excluded regime. -/
def H3 : Prop :=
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
    ∀ i, Straight (tiles i)

theorem main : H1 → H2 → H3 → OMA.R_mo_487157_R3.H2 := by
  intro hlong hthirteen hremaining p tiles hp hp5 htiles hcong hdisj hboard
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  apply hremaining p tiles hp hp5 htiles hcong hdisj hboard
  · exact fun hex => hlong p tiles hodd htiles hcong hdisj hboard hex
  · rintro ⟨hp13, hex⟩
    exact hthirteen p tiles hp13 htiles hcong hdisj hboard hex

end OMA.R_mo_487157_R3_H2_R1
