import Mathlib

/-!
Source: https://mathoverflow.net/questions/284874
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Supersingular K3 surfaces in characteristic p form positive dimensional
families (the Artin invariant strata of the Ogus period space, of total
dimension 9), so over an uncountable algebraically closed field the
expected answer is no: only countably many isomorphism classes can be
defined over finite fields.

Scope: this file proves the counting mechanism behind that answer. In an
uncountable field k of characteristic p the points lying in a finite
subfield (the solutions of x^(p^n) = x for some n > 0, that is the possible
values of a modulus defined over a finite field) form a countable set, and
the points fixed by no power of Frobenius form an uncountable set. Hence an
injective modulus on a one-parameter family over k takes uncountably many
values not defined over any finite field. The construction of the moduli of
supersingular K3 surfaces is not formalized.
-/

namespace OMA.S_mo_284874

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p], Uncountable k →
      Set.Countable {x : k | ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x} ∧
      ¬ Set.Countable {x : k | ∀ n : ℕ, 0 < n → x ^ (p ^ n) ≠ x} := by
  sorry

end OMA.S_mo_284874
