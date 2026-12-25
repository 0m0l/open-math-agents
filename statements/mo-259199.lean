import Mathlib

/-!
Source: https://mathoverflow.net/questions/259199
Credit: @Kay0k1

Exact fixed-point / closure-ordinal theorem for normal ordinal functions,
modeling the recursive construction of large and recursively large ordinals
(e.g. epsilon numbers, admissible limits of admissibles, and aleph fixed points).

For any normal function f : Ordinal -> Ordinal (Order.IsNormal f, i.e. strictly
increasing and continuous at limit ordinals) and any starting ordinal beta:
define alpha := sup_{n : Nat} f^[n] beta.
We prove:
1. beta <= alpha.
2. f alpha = alpha (alpha is a fixed point of f).
3. Leastness: for any ordinal gamma with beta <= gamma and f gamma <= gamma,
   we have alpha <= gamma.
4. If beta < f beta, then alpha is strictly larger than beta and is a
   limit ordinal (Order.IsSuccLimit alpha).

Scope: exact general ordinal fixed-point theorem underlying recursively large
ordinal collapsing constructions; does not compare the full proof-theoretic
strength of large cardinal vs recursively large ordinal set theories.
-/

namespace OMA.S_mo_259199

theorem main :
  ∀ (f : Ordinal.{0} → Ordinal.{0}), Order.IsNormal f →
    ∀ β : Ordinal.{0},
      let α : Ordinal.{0} := ⨆ n : ℕ, f^[n] β
      β ≤ α ∧
      f α = α ∧
      (∀ γ : Ordinal.{0}, β ≤ γ → f γ ≤ γ → α ≤ γ) ∧
      (β < f β → β < α ∧ Order.IsSuccLimit α) := by
  sorry

end OMA.S_mo_259199
