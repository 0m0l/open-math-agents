import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/52975
Credit: @Kay0k1

Rank two divisor-class test for the logical gap between numerical and
homological equivalence and the Hodge sign. Work on the rational space
of classes modulo homological equivalence, in a basis starting with the
polarization. Its symmetric intersection matrix is ((a,b),(b,c)), a > 0.
Numerical triviality is orthogonality to all classes; primitivity means
orthogonality to the polarization. The signed Hodge condition for primitive
divisors is strict negativity of their self-intersection off zero.

We classify both conditions and exhibit the two possible signs even with
unimodular intersection matrix. This is a separation at the level of
intersection data only. No realization of the positive determinant example
by a variety, nor a disproof of the geometric standard conjecture, is claimed.
-/
namespace OMA.S_mo_52975

def pair (a b c x y u v : ℚ) := (a*x + b*y)*u + (b*x + c*y)*v

def D (a b c : ℚ) : Prop :=
  ∀ x y, (∀ u v, pair a b c x y u v = 0) → x = 0 ∧ y = 0

def Hodge (a b c : ℚ) : Prop :=
  ∀ x y, pair a b c x y 1 0 = 0 → (x ≠ 0 ∨ y ≠ 0) → pair a b c x y x y < 0

theorem main :
    (∀ a b c : ℚ, 0 < a →
      (D a b c ↔ a*c - b^2 ≠ 0) ∧ (Hodge a b c ↔ a*c - b^2 < 0)) ∧
    D 1 0 1 ∧ ¬ Hodge 1 0 1 ∧ D 1 0 (-1) ∧ Hodge 1 0 (-1) := by
  sorry

end OMA.S_mo_52975
