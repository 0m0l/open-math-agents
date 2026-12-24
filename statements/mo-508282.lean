import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Prod

/-!
# Involutions and idoneal numbers

Source: https://mathoverflow.net/questions/508282
Question by Euro Vidal Sampaio (CC BY-SA). Formalization by @MacChan1203.
The author removed the original post. The question is preserved at
https://lefttosolve.com/p/mo-508282 and in data/extra3.json.gz, row 508282.

The question asks for an explanation of the difficulty in extending the
Heath-Brown / Zagier method. Here is a precise obstruction to its fixed-point
argument. On x² + d yz, exchanging y and z gives the desired x² + d y².
Zagier's other involution has a linear branch (2y-x, y, z+x-y) for d = 4.
On its fixed plane x = y the form factors as y(y+4z), so one can count
fixed points at prime levels by factoring the prime.

We classify the coefficients for which a nonidentity integral linear
involution preserving the form can have both features of this branch.
One fixed vector must be nonzero and isotropic (the splitting condition).
Another must be positive with value coprime to d, as it would be at a
prime level away from d. Additivity on the integer lattice is equivalent
to integer linearity. The obstruction applies, for example, to d = 3 and
d = 12, covering the substitution of 2y for y in x² + 3y² as well.
The source asks for a reason, without specifying an
ansatz. The criterion below is our answer to that explanatory question.
It does not preclude different fixed-point arguments or imply that one
branch alone gives a representation theorem.
-/

namespace OMA.S_mo_508282

abbrev Triple := ℤ × ℤ × ℤ

def form (d : ℤ) (p : Triple) : ℤ := p.1 ^ 2 + d * p.2.1 * p.2.2

def HasSplitInvolution (d : ℤ) : Prop :=
  ∃ T : Triple →+ Triple, Function.Involutive T ∧
    (∀ p, form d (T p) = form d p) ∧ (∃ p, T p ≠ p) ∧
    (∃ p, p ≠ 0 ∧ T p = p ∧ form d p = 0) ∧
    ∃ w, 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2 ∧ T w = w ∧ IsCoprime (form d w) d

theorem main : ∀ d : ℤ, 0 < d →
    (HasSplitInvolution d ↔ ∃ m : ℤ, d = m ^ 2 ∨ (Odd m ∧ d = 2 * m ^ 2)) := by
  sorry

end OMA.S_mo_508282
