import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/412335
Credit: @Kay0k1

Counterexample to the premise that arbitrary morphisms to a normal
projective variety induce integral pullback on Weil classes. Use the
standard fan description of toric divisors. The complete fan of the
weighted projective plane P(1,1,n) has primitive rays
v0 = (1,0), v1 = (-1,-n), v2 = (0,1), with all three adjacent pairs
as maximal cones. The orbit closure of v0 is the projective line:
the primitive rays in the quotient lattice are -1 and 1.

Invariant Weil divisors are triples of coefficients, modulo evaluations
of characters. Cartier data are integral linear forms p,q,r giving those
coefficients on cones 01,12,20 respectively. On restricting to the orbit
closure, subtract the common first coordinate times the first coordinate
form. This leaves slopes p.2 and r.2 on the two quotient cones, hence
degree r.2 - p.2 in Cl(P1) = Z. Note that v1 projects to -n, not -1.

We compute the class and Cartier tests and the degree, and prove there
is no additive pullback on the whole class group agreeing with those
degrees. This is the lattice computation under the toric dictionary,
independent of characteristic. It does not address a reformulation
using only curves in the smooth locus or rational coefficients.
-/

namespace OMA.S_mo_412335

abbrev M := ℤ × ℤ
abbrev Divisors := ℤ × ℤ × ℤ

def principal (n : ℤ) : M →+ Divisors where
  toFun m := (m.1, -m.1 - n * m.2, m.2)
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring

def weight (n : ℤ) : Divisors →+ ℤ where
  toFun d := d.1 + d.2.1 + n * d.2.2
  map_zero' := by simp
  map_add' := by intro x y; simp; ring

def charts (n : ℤ) (d : Divisors) (p q r : M) : Prop :=
  p.1 = d.1 ∧ -p.1 - n * p.2 = d.2.1 ∧
  -q.1 - n * q.2 = d.2.1 ∧ q.2 = d.2.2 ∧
  r.2 = d.2.2 ∧ r.1 = d.1

abbrev Cl (n : ℤ) := Divisors ⧸ (principal n).range

def cls (n : ℤ) : Divisors →+ Cl n := QuotientAddGroup.mk' _

theorem main :
    ∀ n : ℤ, 1 < n →
      (∀ d e, cls n d = cls n e ↔ weight n d = weight n e) ∧
      (∀ d, (∃ p q r, charts n d p q r) ↔ n ∣ weight n d) ∧
      (∀ d p q r, charts n d p q r → n * (r.2 - p.2) = weight n d) ∧
      ¬ ∃ pull : Cl n →+ ℤ, ∀ d p q r, charts n d p q r →
        pull (cls n d) = r.2 - p.2 := by
  sorry

end OMA.S_mo_412335
