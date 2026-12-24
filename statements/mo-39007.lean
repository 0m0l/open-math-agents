import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Defs

/-!
Source: https://mathoverflow.net/questions/39007
Credit: @Kay0k1

Global sections for the rank-one flag variety SL2/B = P1 in arbitrary
characteristic, in two-chart Laurent coefficient coordinates. The tangent
bundle is O(2); choose the sign of the second fibre coordinate so its
transition is z^(-2). For O(d) a fibre monomial of degree j on the
second chart with base exponent k contributes exponent d-2j-k on the first.
Chart coefficients are extended by zero to negative base exponents.

We classify all matching pairs by unrestricted coefficients on the
triangle i+2j ≤ d, giving an explicit monomial parametrization. In
particular no finiteness condition on the input arrays is needed: matching
forces polynomial support, and negative weights have no nonzero sections.
This addresses the section question at the level of weight monomials,
not the full group action, higher rank flags or ampleness.
-/

namespace OMA.S_mo_39007

abbrev Triangle (d : ℤ) := {p : ℕ × ℤ // 0 ≤ p.2 ∧ p.2 + 2*(p.1 : ℤ) ≤ d}

abbrev Chart (K : Type) := ℕ → ℤ → K

def Matching {K : Type} [Zero K] (d : ℤ) (p : Chart K × Chart K) : Prop :=
  (∀ j i, i < 0 → p.1 j i = 0 ∧ p.2 j i = 0) ∧
  ∀ j i, p.1 j i = p.2 j (d - 2*(j : ℤ) - i)

theorem main :
    ∀ (K : Type) [Zero K] (d : ℤ),
    Function.Bijective (fun p : {p : Chart K × Chart K // Matching d p} =>
      fun t : Triangle d => p.val.1 t.val.1 t.val.2) := by
  sorry

end OMA.S_mo_39007
