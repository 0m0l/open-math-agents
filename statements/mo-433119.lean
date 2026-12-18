import Mathlib

/-!
# Dirichlet's theorem on primes in arithmetic progressions

The question asks where Selberg's elementary proof of Dirichlet's theorem on arithmetic progressions
uses the existence of genera, as Cassels claims. Formalized here: the theorem that proof establishes:
if `q ≠ 0` and `a` is coprime to `q`, then for every `n` there is a prime `p > n` with
`p ≡ a (mod q)`.

Source: https://mathoverflow.net/questions/433119
-/

namespace OMA.S_mo_433119

theorem main : ∀ q a : ℕ, q ≠ 0 → Nat.Coprime a q → ∀ n : ℕ, ∃ p > n, Nat.Prime p ∧ p ≡ a [MOD q] := by
  sorry

end OMA.S_mo_433119
