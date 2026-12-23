import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1

/-!
# Three-row, no-triple-column class: central-row population
The center is the integer coordinate one above an occupied lowest row and
one below an occupied highest row. Split its cell count at 5, 8, 10.
The 362 normalized candidates in the parent correspond to 92, 90, 70,
and 110 candidates respectively. Each is a smaller geometric class.
-/
namespace OMA.R_mo_487157_R3_H2_R1_H2_R1_H4_R1
open OMA.S_mo_487157

def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧ ¬ (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧ ¬
      (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f) ∧
      (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 5)) → False

def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧ ¬ (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧ ¬
      (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f) ∧
      ¬ (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 5) ∧ (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 8)) → False

def H3 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧ ¬ (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧ ¬
      (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f) ∧
      ¬ (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 8) ∧ (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 10)) → False

def H4 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p = 13 →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (vertical : Bool), ∃ a ∈ tiles i, ∃ b ∈ tiles i,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 ∧ (∀ z ∈ tiles i, q a ≤ q z ∧ q z ≤ q b) ∧
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧ ¬ (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧ ¬
      (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f) ∧
      ¬ (∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 10)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_487157_R3_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 p tiles hp hshape hcong hdisj hboard hw
  obtain ⟨i,vert,a,ha,b,hb,width,within,spread,nflat,ntriple⟩ := hw
  let r : Cell → ℤ := fun z => if vert then z.1 else z.2
  by_cases c5 : ∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 5
  · exact h1 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,spread,nflat,ntriple,c5⟩
  · by_cases c8 : ∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 8
    · exact h2 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,spread,nflat,ntriple,c5,c8⟩
    · by_cases c10 : ∃ y : ℤ, (∃ z ∈ tiles i, r z = y - 1) ∧
        (∃ z ∈ tiles i, r z = y + 1) ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 10
      · exact h3 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,spread,nflat,ntriple,c8,c10⟩
      · exact h4 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,spread,nflat,ntriple,c10⟩
end OMA.R_mo_487157_R3_H2_R1_H2_R1_H4_R1
