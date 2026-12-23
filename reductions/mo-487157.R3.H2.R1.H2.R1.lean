import OMAReductions.R_mo_487157_R3_H2_R1

/-!
# Width-11 finite case: bounded perpendicular spread and three geometry classes
The geometric lemma H1 involves a single connected piece, not a tiling.
The remaining branches distinguish two-row pieces, pieces with a three-cell
column, and the remaining three-row pieces with no triple column. The
existing normalized candidate census for these branches has counts 326, 87,
and 362. The reduction asserts only that these four statements imply the
exact finite parent; their proofs are separate obligations.
-/

namespace OMA.R_mo_487157_R3_H2_R1_H2_R1
open OMA.S_mo_487157

/-- Width 11 consumes 11 distinct columns out of 13 cells, so a connected
piece spans at most three perpendicular rows. No tiling assumption is needed. -/
def H1 : Prop :=
  ∀ (piece : Finset Cell) (vertical : Bool), piece.card = 13 → SideConnected piece →
    ∀ a ∈ piece, ∀ b ∈ piece,
      let q : Cell → ℤ := fun z => if vertical then z.2 else z.1
      let r : Cell → ℤ := fun z => if vertical then z.1 else z.2
      q b - q a = 10 →
      (∀ z ∈ piece, q a ≤ q z ∧ q z ≤ q b) →
      ∀ c ∈ piece, ∀ e ∈ piece, |r c - r e| ≤ 2

/-- At most two perpendicular rows. -/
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
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1)) → False

/-- At most three perpendicular rows, including a triple column. -/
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
      (∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2) ∧
      (∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f)) → False

/-- Exactly three perpendicular rows and no triple column. -/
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
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_487157_R3_H2_R1.H2 := by
  intro hgeom hflat htriple hother p tiles hp hshape hcong hdisj hboard hw
  obtain ⟨i,vert,a,ha,b,hb,width,within⟩ := hw
  let q : Cell → ℤ := fun z => if vert then z.2 else z.1
  let r : Cell → ℤ := fun z => if vert then z.1 else z.2
  have hcard : (tiles i).card = 13 := (hshape i).1.trans hp
  have hs : ∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 2 :=
    hgeom (tiles i) vert hcard (hshape i).2 a ha b hb width within
  by_cases hf : ∀ c ∈ tiles i, ∀ e ∈ tiles i, |r c - r e| ≤ 1
  · exact hflat p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hf⟩
  · by_cases ht : ∃ c ∈ tiles i, ∃ e ∈ tiles i, ∃ f ∈ tiles i,
        c ≠ e ∧ c ≠ f ∧ e ≠ f ∧ q c = q e ∧ q c = q f
    · exact htriple p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hs,ht⟩
    · exact hother p tiles hp hshape hcong hdisj hboard ⟨i,vert,a,ha,b,hb,width,within,hs,hf,ht⟩

end OMA.R_mo_487157_R3_H2_R1_H2_R1
