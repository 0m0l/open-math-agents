import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1_H2_R1

/-!
# Low-population two-row case: adjacent versus separated smaller-row cells
In the existing normalized census the adjacent pair occurs in 20 candidates
(5 reflection representatives and 733 rejection-tree nodes); other cases
give 90 candidates. Isolating this geometric feature avoids the heavy
monolithic checking resource limit.
-/
namespace OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1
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
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
      (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2) ∧
      (∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
        ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1)) → False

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
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
      (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2) ∧
      ¬ (∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
        ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1)) → False

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p tiles hp hshape hcong hdisj hboard hw
  obtain ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow⟩ := hw
  let q : Cell → ℤ := fun z => if vert then z.2 else z.1
  let r : Cell → ℤ := fun z => if vert then z.1 else z.2
  by_cases adj : ∃ y : ℤ, ((tiles i).filter (fun z => r z = y)).card = 2 ∧
    ∃ c ∈ tiles i, ∃ e ∈ tiles i, r c = y ∧ r e = y ∧ |q c-q e| = 1
  · exact h1 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow,adj⟩
  · exact h2 p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow,adj⟩
end OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1_H1_R1
