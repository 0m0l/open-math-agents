import OMAReductions.R_mo_444983_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.ByContra

/-! Credit: @WahajAB. A rank-three collision must survive both an
absolute bound and an incompatible divisibility for the same content
product. D counts downward chains, C is the signed content moment. -/
namespace OMA.R_mo_444983_R3_H2_R1
open OMA.S_mo_444983 (ext)

/-- Orient a genuine collision to a positive common first moment;
the third moments must still differ. -/
def H1 : Prop :=
  let D (a : YoungDiagram) (k : ℕ) :=
    {p : Fin (k+1) → YoungDiagram | p 0 = a ∧ ∀ i : Fin k,
      p i.succ ≤ p i.castSucc ∧ (p i.castSucc).cells.card = (p i.succ).cells.card + 1}.ncard
  let C (a : YoungDiagram) (k : ℕ) := ∑ x ∈ a.cells, ((x.2:ℤ)-x.1)^k
  ∀ μ ν : YoungDiagram, (2,2) ∈ μ → (3,3) ∉ μ → (2,2) ∈ ν →
    (∀ k, ext μ k = ext ν k) → ν ≠ μ → ν ≠ μ.transpose →
    ∃ a b : YoungDiagram, (a = μ ∨ a = μ.transpose) ∧ (b = ν ∨ b = ν.transpose) ∧
      (2,2) ∈ a ∧ (3,3) ∉ a ∧ (2,2) ∈ b ∧
      a.cells.card = b.cells.card ∧ (∀ k, D a k = D b k) ∧
      0 < C a 1 ∧ C a 1 = C b 1 ∧ C b 3 ≠ C a 3

/-- Absolute bound from corner inequalities. -/
def H2 : Prop :=
  let D (a : YoungDiagram) (k : ℕ) :=
    {p : Fin (k+1) → YoungDiagram | p 0 = a ∧ ∀ i : Fin k,
      p i.succ ≤ p i.castSucc ∧ (p i.castSucc).cells.card = (p i.succ).cells.card + 1}.ncard
  let C (a : YoungDiagram) (k : ℕ) := ∑ x ∈ a.cells, ((x.2:ℤ)-x.1)^k
  ∀ a b : YoungDiagram, (2,2) ∈ a → (3,3) ∉ a → (2,2) ∈ b →
    a.cells.card = b.cells.card → (∀ k, D a k = D b k) →
    0 < C a 1 → C a 1 = C b 1 → C b 3 ≠ C a 3 →
    (C a 1 * (C b 3 - C a 3)).natAbs < 144000000000

/-- Divisibility from the factorial lattice and prime obstructions. -/
def H3 : Prop :=
  let D (a : YoungDiagram) (k : ℕ) :=
    {p : Fin (k+1) → YoungDiagram | p 0 = a ∧ ∀ i : Fin k,
      p i.succ ≤ p i.castSucc ∧ (p i.castSucc).cells.card = (p i.succ).cells.card + 1}.ncard
  let C (a : YoungDiagram) (k : ℕ) := ∑ x ∈ a.cells, ((x.2:ℤ)-x.1)^k
  ∀ a b : YoungDiagram, (2,2) ∈ a → (3,3) ∉ a → (2,2) ∈ b →
    a.cells.card = b.cells.card → (∀ k, D a k = D b k) →
    0 < C a 1 → C a 1 = C b 1 → C b 3 ≠ C a 3 →
    (219988969200:ℤ) ∣ C a 1 * (C b 3 - C a 3)

theorem main : H1 → H2 → H3 → OMA.R_mo_444983_R3.H2 := by
  intro orient bound lattice μ ν hm hn hm3 hs
  have small (a b : YoungDiagram) (h : (2,2) ∈ a) (h' : (3,3) ∉ a)
      (hh : (2,2) ∈ b) (he : ∀ k, ext a k = ext b k) : b = a ∨ b = a.transpose := by
    by_contra! ne
    obtain ⟨x,y,_,_,h0,h1,h2,hc,hD,hp,hC,h3⟩ := orient a b h h' hh he ne.1 ne.2
    have le := bound x y h0 h1 h2 hc hD hp hC h3
    have dv := lattice x y h0 h1 h2 hc hD hp hC h3
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (le.trans (by decide))
    exact h3 (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne'))
  rcases hm3 with h|h
  · exact small μ ν hm h hn hs
  · rcases small ν μ hn h hm (fun k => (hs k).symm) with e|e
    · exact Or.inl e.symm
    · exact Or.inr (YoungDiagram.transpose_eq_iff_eq_transpose.mp e.symm)

end OMA.R_mo_444983_R3_H2_R1
