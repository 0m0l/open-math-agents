import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Abel

/-!
Source: https://mathoverflow.net/questions/270791
Credit: @Kay0k1

Integral K-theoretic obstruction for the phantom question. Write chi e x
for the Euler characteristic from x to e. An exceptional sequence gives
unit diagonal and vanishing from later to earlier terms. Strong
exceptionality imposes more, which is not needed. Generated means integral
span, written recursively. The maximal rank hypothesis is expressed by
spanning up to a nonzero integer multiple.

Every class has a unique integral projection onto the sequence with
left-orthogonal residual. At maximal rank the left Euler orthogonal is
exactly the torsion subgroup. Thus for a semiorthogonal splitting the
residual K0 cannot vanish if ambient K0 has torsion; maximal rank alone
does not justify the phantom inference. No existence claim about
nonzero geometric categories with zero K0 is made.
-/

namespace OMA.S_mo_270791

variable {K : Type} [AddCommGroup K]

def Generated : List K → K → Prop
  | [], x => x = 0
  | e :: es, x => ∃ (a : ℤ) (y : K), Generated es y ∧ x = a • e + y

def Exceptional (chi : K → K →ₗ[ℤ] ℤ) : List K → Prop
  | [] => True
  | e :: es => chi e e = 1 ∧ (∀ f ∈ es, chi e f = 0) ∧ Exceptional chi es

def Orth (chi : K → K →ₗ[ℤ] ℤ) (es : List K) (x : K) : Prop :=
  ∀ e ∈ es, chi e x = 0

theorem main :
    ∀ (K : Type) [AddCommGroup K] (chi : K → K →ₗ[ℤ] ℤ) (es : List K),
      Exceptional chi es →
      (∀ x, ∃! y, Generated es y ∧ Orth chi es (x - y)) ∧
      ((∀ x, ∃ n : ℤ, n ≠ 0 ∧ Generated es (n • x)) →
        ∀ x, Orth chi es x ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) := by
  sorry

end OMA.S_mo_270791
