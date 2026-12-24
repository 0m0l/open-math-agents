import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1

namespace OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1
open OMA.S_mo_487157

/-- A nonfull actual bounding rectangle with smaller side exceeding twice the maximum line deficit cannot occur in a prime-square tiling. -/
def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime → 5 ≤ p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (f x0 x1 y0 y1 : ℕ),
      x1 ≤ p ∧ y1 ≤ p ∧
      1 < x1-x0 ∧ x1-x0 < p ∧ 1 < y1-y0 ∧ y1-y0 < p ∧
      2*f < x1-x0 ∧ 2*f < y1-y0 ∧
      (∀ z ∈ tiles i, (x0 : ℤ) ≤ z.1 ∧ z.1 < (x1 : ℤ) ∧
        (y0 : ℤ) ≤ z.2 ∧ z.2 < (y1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1 = (x0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1+1 = (x1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2 = (y0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2+1 = (y1 : ℤ)) ∧
      (∃ (x y : ℕ), x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1 ∧
        ((x : ℤ), (y : ℤ)) ∉ tiles i) ∧
      (∀ y : ℕ, y0 ≤ y → y < y1 →
        ((Finset.Ico x0 x1).filter (fun x : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f) ∧
      (∀ x : ℕ, x0 ≤ x → x < x1 →
        ((Finset.Ico y0 y1).filter (fun y : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f)) → False

/-- Complement of the dense regime, retaining every preceding exclusion. -/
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
    ¬(∃ (i : Fin p) (f x0 x1 y0 y1 : ℕ),
      x1 ≤ p ∧ y1 ≤ p ∧
      1 < x1-x0 ∧ x1-x0 < p ∧ 1 < y1-y0 ∧ y1-y0 < p ∧
      2*f < x1-x0 ∧ 2*f < y1-y0 ∧
      (∀ z ∈ tiles i, (x0 : ℤ) ≤ z.1 ∧ z.1 < (x1 : ℤ) ∧
        (y0 : ℤ) ≤ z.2 ∧ z.2 < (y1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1 = (x0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1+1 = (x1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2 = (y0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2+1 = (y1 : ℤ)) ∧
      (∃ (x y : ℕ), x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1 ∧
        ((x : ℤ), (y : ℤ)) ∉ tiles i) ∧
      (∀ y : ℕ, y0 ≤ y → y < y1 →
        ((Finset.Ico x0 x1).filter (fun x : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f) ∧
      (∀ x : ℕ, x0 ≤ x → x < x1 →
        ((Finset.Ico y0 y1).filter (fun y : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f)) →
    ∀ i, Straight (tiles i)

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H3_R1.H2 := by
  intro hdense hremain p tiles hp hp5 ht hc hd hb hlong h13 hlin
  by_cases h : (∃ (i : Fin p) (f x0 x1 y0 y1 : ℕ),
      x1 ≤ p ∧ y1 ≤ p ∧
      1 < x1-x0 ∧ x1-x0 < p ∧ 1 < y1-y0 ∧ y1-y0 < p ∧
      2*f < x1-x0 ∧ 2*f < y1-y0 ∧
      (∀ z ∈ tiles i, (x0 : ℤ) ≤ z.1 ∧ z.1 < (x1 : ℤ) ∧
        (y0 : ℤ) ≤ z.2 ∧ z.2 < (y1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1 = (x0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.1+1 = (x1 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2 = (y0 : ℤ)) ∧
      (∃ z ∈ tiles i, z.2+1 = (y1 : ℤ)) ∧
      (∃ (x y : ℕ), x0 ≤ x ∧ x < x1 ∧ y0 ≤ y ∧ y < y1 ∧
        ((x : ℤ), (y : ℤ)) ∉ tiles i) ∧
      (∀ y : ℕ, y0 ≤ y → y < y1 →
        ((Finset.Ico x0 x1).filter (fun x : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f) ∧
      (∀ x : ℕ, x0 ≤ x → x < x1 →
        ((Finset.Ico y0 y1).filter (fun y : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f))
  · exact False.elim (hdense p tiles hp hp5 ht hc hd hb h)
  · exact hremain p tiles hp hp5 ht hc hd hb hlong h13 hlin h

end OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1
