import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/167365
Credit: @Kay0k1

Where regularity matters for the local centralizer calculation in
GL(2,R). Write a matrix by rows (a,b),(c,d). Semisimple elliptic
modulo center means negative discriminant or a nonzero scalar.
Regularity excludes the latter. We characterize regularity within
this locus by two properties of the full commuting algebra: it is the
span of I and the given matrix, and every nonzero member has strictly
positive determinant. In particular the centralizer modulo scalars
cannot be treated by the same definite norm argument at a singular
elliptic element. This is a local obstruction, not a failure claim
about the trace formula or the support of smooth test functions.
-/

namespace OMA.S_mo_167365

def Central (a b c d x y z w : ℝ) : Prop :=
  b*z = y*c ∧ a*y+b*w = x*b+y*d ∧ c*x+d*z = z*a+w*c

theorem main :
    ∀ a b c d : ℝ, (a-d)^2 + 4*b*c < 0 ∨ (a = d ∧ b = 0 ∧ c = 0 ∧ a ≠ 0) →
    (((a-d)^2 + 4*b*c < 0) ↔
      ∀ x y z w : ℝ, Central a b c d x y z w →
        ∃ r s : ℝ, x = r+s*a ∧ y = s*b ∧ z = s*c ∧ w = r+s*d) ∧
    (((a-d)^2 + 4*b*c < 0) ↔
      ∀ x y z w : ℝ, Central a b c d x y z w →
        (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) → 0 < x*w-y*z) := by
  sorry

end OMA.S_mo_167365
