import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/254144
Credit: @Kay0k1

Arity two, away from the prime two: compute the integral invariant
chain model for the symmetric square of the two-term free Moore
resolution Z --p--> Z, including the suspension sign. In degrees
0,1,2 the tensor differential is p(a+b), (-pc,pc); the involution
is multiplication by e, signed swap by e, multiplication by -e,
where e is the parity of the suspension. We fold by Bott parity.
The result is Z/(2p) in even parity for e=1 and Z/p in odd parity for e=-1.
The theorem exhibits complete residue invariants, with equality modulo
boundaries, not just the orders. For odd p both reduce to Z/p on
inverting two, where invariants compute derived coinvariants. This is
the algebraic calculation, not a construction of KU spectra, a
comparison theorem, or a claim about higher arities or the prime two.
-/

namespace OMA.S_mo_254144

structure Cycle (p e : ℤ) where
  lo : ℤ
  a : ℤ
  b : ℤ
  hi : ℤ
  fixed : e * lo = lo ∧ e * b = a ∧ e * a = b ∧ -e * hi = hi
  closed : p * (a + b) = 0 ∧ p * hi = 0

def Homologous {p e : ℤ} (x y : Cycle p e) : Prop :=
  ∃ a b c : ℤ, e * b = a ∧ e * a = b ∧ -e * c = c ∧
    x.lo - y.lo = p * (a + b) ∧ x.a - y.a = -(p * c) ∧
    x.b - y.b = p * c ∧ x.hi = y.hi

theorem main :
    ∀ p : ℤ, 0 < p →
    ((∀ x : Cycle p 1, x.a = 0 ∧ x.b = 0 ∧ x.hi = 0) ∧
     (∀ r : ℤ, ∃ x : Cycle p 1, x.lo = r) ∧
     (∀ x y : Cycle p 1, Homologous x y ↔ (2*p) ∣ x.lo - y.lo)) ∧
    ((∀ x : Cycle p (-1), x.lo = 0 ∧ x.b = -x.a ∧ x.hi = 0) ∧
     (∀ r : ℤ, ∃ x : Cycle p (-1), x.a = r) ∧
     (∀ x y : Cycle p (-1), Homologous x y ↔ p ∣ x.a - y.a)) := by
  sorry

end OMA.S_mo_254144
