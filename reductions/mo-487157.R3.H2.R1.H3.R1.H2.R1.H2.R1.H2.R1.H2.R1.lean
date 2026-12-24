import OMAReductions.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open scoped BigOperators

namespace OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_487157

/-- A tile with an injective diagonal projection must be a straight bar. -/
def H1 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p → Finset Cell), p.Prime → 5 ≤ p →
    (∀ i, (tiles i).card = p ∧ SideConnected (tiles i)) →
    (∀ i j, Congruent (tiles i) (tiles j)) →
    (∀ i j, i ≠ j → Disjoint (tiles i) (tiles j)) →
    (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ)) →
    (∃ (i : Fin p) (v : Bool), p ≤ ((tiles i).image (fun z => if v then z.1+z.2 else z.1-z.2)).card) →
    ∀ i, Straight (tiles i)

/-- Remaining tiles after the monotone path case. Board containment already implies both omitted bounding-box endpoint inequalities. -/
def H2 : Prop :=
  ∀ (p : ℕ) (tiles : Fin p→Finset Cell), p.Prime→5 ≤ p →
  (∀ i, (tiles i).card=p∧SideConnected (tiles i)) →
  (∀ i j, Congruent (tiles i) (tiles j)) →
  (∀ i j, i≠j→Disjoint (tiles i) (tiles j)) →
  (∀ z : Cell, (∃ i, z ∈ tiles i) ↔
   0 ≤ z.1∧z.1 < (p : ℤ)∧0 ≤ z.2∧z.2 < (p : ℤ)) →
  (¬∃ (i : Fin p) (v : Bool) (d : ℕ), 0<d∧
   (2*d*d+6*d<p∨10*d+2<p∨(p=13∧d=2))∧
   ∃ a∈tiles i,∃ b∈tiles i,
    let q : Cell→ℤ := fun z => if v then z.2 else z.1
    q b-q a=(p : ℤ)-d-1∧∀ z∈tiles i,q a≤q z∧q z≤q b) →
  ¬(∃ (i : Fin p) (f x0 x1 y0 y1 : ℕ),
   1 < x1-x0∧x1-x0 < p∧1 < y1-y0∧y1-y0 < p ∧
   2*f < x1-x0∧2*f < y1-y0 ∧
   (∀ z ∈ tiles i, (x0 : ℤ) ≤ z.1∧z.1 < (x1 : ℤ) ∧
    (y0 : ℤ) ≤ z.2∧z.2 < (y1 : ℤ)) ∧
   (∃ z ∈ tiles i, z.1=(x0 : ℤ)) ∧
   (∃ z ∈ tiles i, z.1+1=(x1 : ℤ)) ∧
   (∃ z ∈ tiles i, z.2=(y0 : ℤ)) ∧
   (∃ z ∈ tiles i, z.2+1=(y1 : ℤ)) ∧
   (∃ (x y : ℕ), x0 ≤ x∧x < x1∧y0 ≤ y∧y < y1 ∧
    ((x : ℤ), (y : ℤ)) ∉ tiles i) ∧
   (∀ y : ℕ, y0 ≤ y→y < y1 →
    ((Finset.Ico x0 x1).filter (fun x : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f) ∧
   (∀ x : ℕ, x0 ≤ x→x < x1 →
    ((Finset.Ico y0 y1).filter (fun y : ℕ => ((x : ℤ),(y : ℤ)) ∉ tiles i)).card ≤ f)) →
  ¬(∃ (i : Fin p) (m : ℕ), 1 < m∧m < p ∧
   ∀ j : ℕ, j < m →
    p/m ≤ ((tiles i).filter (fun z => z.1.toNat % m=j)).card ∧
    ((tiles i).filter (fun z => z.1.toNat % m=j)).card ≤ p/m+1 ∧
    p/m ≤ ((tiles i).filter (fun z => z.2.toNat % m=j)).card ∧
    ((tiles i).filter (fun z => z.2.toNat % m=j)).card ≤ p/m+1) →
  ¬(∃ (i : Fin p) (L : Type) (inst : Field L), letI := inst
    ∃ a b : L, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ sx sy : ℤ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
       ∀ swap : Bool,
         (∑ z ∈ tiles i,
           a ^ (if swap then sx * z.2 else sx * z.1) *
           b ^ (if swap then sy * z.1 else sy * z.2)) = 0) ∧
      ((a = 1 ∧ (p : L) ≠ 0) ∨ a ^ p ≠ 1) ∧
      ((b = 1 ∧ (p : L) ≠ 0) ∨ b ^ p ≠ 1)) →
  (∀ i (v : Bool), ((tiles i).image fun z=>if v then z.1+z.2 else z.1-z.2).card<p) →
  ∀ i, Straight (tiles i)

theorem main : H1 → H2 → OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hmono hremain p tiles hp hp5 ht hc hd hb hw hdense hbal hzero
  by_cases h : (∃ (i : Fin p) (v : Bool), p ≤ ((tiles i).image (fun z => if v then z.1+z.2 else z.1-z.2)).card)
  · exact hmono p tiles hp hp5 ht hc hd hb h
  · refine hremain p tiles hp hp5 ht hc hd hb hw ?_ hbal hzero ?_
    · rintro ⟨i,f,x0,x1,y0,y1, hxlo,hxhi,hylo,hyhi,hfx,hfy,hbounds,hleft,hright,hbottom,htop,hmiss,hrow,hcol⟩
      obtain ⟨zx,hzx,ex⟩ := hright
      obtain ⟨zy,hzy,ey⟩ := htop
      have hxb := (hb zx).1 ⟨i,hzx⟩
      have hyb := (hb zy).1 ⟨i,hzy⟩
      have hx1 : x1 ≤ p := by omega
      have hy1 : y1 ≤ p := by omega
      exact hdense ⟨i,f,x0,x1,y0,y1,hx1,hy1,hxlo,hxhi,hylo,hyhi,hfx,hfy,hbounds,hleft,⟨zx,hzx,ex⟩,hbottom,⟨zy,hzy,ey⟩,hmiss,hrow,hcol⟩
    · intro i v
      exact lt_of_not_ge (fun hge => h ⟨i,v,hge⟩)

end OMA.R_mo_487157_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
