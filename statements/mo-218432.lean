import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/218432
Credit: @Kay0k1

Generic irreducibility in the GL2 unramified Iwahori model, not the
general smooth representation theorem. In the induced affine Hecke
module with basis v,Tv, T satisfies (T+1)(T-q)=0 and X is the first
Bernstein generator, with Xv=av and XTv=bTv-(q-1)bv. We classify
reducibility by invariant lines (all proper nonzero subspaces in
dimension two). The exceptional divisors are precisely a=qb or b=qa.
The equivalence of categories with the Iwahori block is not formalized.
-/

namespace OMA.S_mo_218432

def HasLine (q a b : ℂ) : Prop :=
  ∃ x y t s : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧
    q*y = t*x ∧ x+(q-1)*y = t*y ∧
    a*x-(q-1)*b*y = s*x ∧ b*y = s*y

theorem main :
    ∀ q a b : ℂ, q ≠ 0 → a ≠ 0 → b ≠ 0 →
      (HasLine q a b ↔ a = q*b ∨ b = q*a) := by
  sorry

end OMA.S_mo_218432
