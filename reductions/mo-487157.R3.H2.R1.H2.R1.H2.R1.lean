import OMAReductions.R_mo_487157_R3_H2_R1_H2_R1

/-!
# Two-row width-11 case: smaller nonempty row populations
Distinguish smaller nonempty row size at most 2, between 3 and 4,
or at least 5. The 326 normalized candidates split into 110,108,108.
This is a geometric split to keep exact certificate replay bounded.
-/
namespace OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1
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
      (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2)) → False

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
      ¬ (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2) ∧ (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 4)) → False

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
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1) ∧
      ¬ (∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 4)) → False

theorem main : H1 → H2 → H3 → OMA.R_mo_487157_R3_H2_R1_H2_R1.H2 := by
  intro hl hm hh p tiles hp hshape hcong hdisj hboard hw
  obtain ⟨i,vert,a,ha,b,hb,width,within,hflat⟩ := hw
  let r : Cell → ℤ := fun z => if vert then z.1 else z.2
  by_cases hlow : ∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 2
  · exact hl p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow⟩
  · by_cases hmid : ∃ y : ℤ, 0 < ((tiles i).filter (fun z => r z = y)).card ∧ ((tiles i).filter (fun z => r z = y)).card ≤ 4
    · exact hm p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hlow,hmid⟩
    · exact hh p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hflat,hmid⟩
end OMA.R_mo_487157_R3_H2_R1_H2_R1_H2_R1
