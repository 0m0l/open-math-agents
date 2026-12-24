import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/490371
Credit: @Kay0k1

Rank two over an ordered coefficient field. For Frobenius data with trace a
and determinant q satisfying the Weil bound in the chosen ordering, a prime
works exactly when the bound is strict. In particular a single good prime
whose norm is not a square in the field suffices, without Mumford-Tate.
This includes elliptic Frobenius data over the rationals. We take the
polynomial shape, bound and supply of places as inputs, not results about
reduction of abelian varieties. No higher rank existence claim is made.
-/

namespace OMA.S_mo_490371
open Polynomial

noncomputable def frob {E : Type} [Field E] (a q : E) : E[X] := X ^ 2 - C a * X + C q

theorem main :
    ∀ (E V : Type) [Field E] [LinearOrder E] [IsStrictOrderedRing E]
      (a q : V → E), (∀ v, a v ^ 2 ≤ 4 * q v) →
      (∀ v, Irreducible (frob (a v) (q v)) ↔ a v ^ 2 < 4 * q v) ∧
      ((∃ v, ¬ IsSquare (q v)) → ∃ v, Irreducible (frob (a v) (q v))) := by
  sorry

end OMA.S_mo_490371
