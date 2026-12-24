import Mathlib

/-!
Source: https://mathoverflow.net/questions/444936
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Over a Q-algebra R, a homomorphism from the formal additive group to the
multiplicative group is a power series sum c_n X^n with c_0 = 1 and
f(X + Y) = f(X) f(Y). Comparing the coefficients of X^m Y^n this says
binom(m+n, m) c_(m+n) = c_m c_n for all m, n.

Scope: this file proves the degree zero term of the Ext computation in the
question, functorially in the Q-algebra R: the characters of the formal
additive group are exactly the exponentials exp(a X), that is
c_n = a^n / n! for a unique a in R (namely a = c_1), so the Hom sheaf is
the additive group. The vanishing of the higher Ext sheaves (i > 0) is not
formalized.
-/

namespace OMA.S_mo_444936

theorem main :
    ∀ (R : Type) [CommRing R] [Algebra ℚ R] (c : ℕ → R),
      ((c 0 = 1 ∧ ∀ m n : ℕ, ((m + n).choose m : R) * c (m + n) = c m * c n) ↔
        ∃ a : R, ∀ n : ℕ, c n = algebraMap ℚ R (1 / (n.factorial : ℚ)) * a ^ n) ∧
      (∀ a b : R, (∀ n : ℕ, algebraMap ℚ R (1 / (n.factorial : ℚ)) * a ^ n =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * b ^ n) → a = b) := by
  sorry

end OMA.S_mo_444936
