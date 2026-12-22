import Mathlib

/-!
# Collapse of a period-k "modular" second-order recurrence
Source: https://mathoverflow.net/questions/82793
The asker has a sequence f_n over a commutative ring (e.g. polynomials in x, with a = a(x), b = b(x)) with
f_n = a f_{n-1} + b f_{n-2} for n = 1 mod k, f_n = f_{n-1} + a b f_{n-2} for n = 2 mod k, and
f_n = f_{n-1} + b f_{n-2} otherwise.  He conjectures that it collapses to a single second-order recurrence
f_n = A_k f_{n-k} + B_k f_{n-2k} with coefficients independent of n and of the initial values.
Claim: for k >= 2 there are A, B with B = (-1)^(k+1) a b^k and the collapse holds for every sequence
satisfying the recurrence, for all n >= 2k.
-/

namespace OMA.S_mo_82793

theorem main : ∀ (R : Type) [CommRing R] (a b : R) (k : ℕ), 2 ≤ k →
    ∃ A B : R, B = (-1) ^ (k + 1) * a * b ^ k ∧
      ∀ f : ℕ → R,
        (∀ n : ℕ, 2 ≤ n → f n = (if n % k = 1 then a else 1) * f (n - 1) +
            (if n % k = 1 then b else if n % k = 2 % k then a * b else b) * f (n - 2)) →
        ∀ n : ℕ, 2 * k ≤ n → f n = A * f (n - k) + B * f (n - 2 * k) := by
  sorry

end OMA.S_mo_82793
