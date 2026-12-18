import Mathlib

/-!
# Removing intermediate terms from a $10^{\text{th}}$-degree polynomial

Source: https://mathoverflow.net/questions/428329
Credit: @marcusbuffett

Read the requested substitution as an identity of rational functions
$f(x)=\widehat f(y(x))$, as needed to substitute into the inverse problem.
The equality is written using the polynomial fraction field.
-/

namespace OMA.S_mo_428329

open Polynomial

theorem main :
    ¬ ∀ f : ℂ[X], f.natDegree = 10 →
      ∃ (g : ℂ[X]) (y : RatFunc ℂ),
        g.Monic ∧ g.natDegree = 10 ∧
          ((Finset.Icc 1 9).filter (fun k => g.coeff k ≠ 0)).card ≤ 3 ∧
          aeval y g = algebraMap ℂ[X] (RatFunc ℂ) f := by
  sorry

end OMA.S_mo_428329
