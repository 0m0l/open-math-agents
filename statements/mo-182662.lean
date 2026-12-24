import Mathlib

/-!
# Cyclotomic Degrees, Independent `Z_p`-Extensions, and Iwasawa `mu`-Invariant Growth

Source: https://mathoverflow.net/q/182662 (question body on Iwasawa's `mu`-invariant
for noncyclotomic `Z_p`-extensions of `Q(mu_m)` and whether `mu(k_infty/k) ≤ mu(k'_infty/k')`
can differ by `1` when `p ∤ n/m`; answer score 2 on `r₂ + 1 = (p + 1)/2` independent
`Z_p`-extensions of `Q(zeta_p)` and the degree-`p` subfield `F ⊂ Q(zeta_q)` for `q ≡ 1 (mod p)`).

This statement formalizes four exact algebraic/number-theoretic facts directly
from the question and answer:

1. Signature and `Z_p`-extension count of `Q(zeta_p)` for odd primes `p`:
   `Nat.totient p = p - 1`, `r₂ = (p - 1) / 2`, `2 * r₂ = Nat.totient p`,
   and `r₂ + 1 = (p + 1) / 2` (matching answer `[2]`).
2. Cyclotomic degree ratio `[Q(zeta_n) : Q(zeta_m)] = phi(n) / phi(m)` when `m ∣ n`:
   - `Nat.totient m ∣ Nat.totient n` whenever `m ∣ n`.
   - For a prime `q ≡ 1 (mod p)` with `q ≠ p`, `p ∤ q`, yet `p ∣ Nat.totient (p * q) / Nat.totient p = q - 1`
     (showing why `p ∤ (n / m)` does NOT imply `p ∤ [k' : k]`, matching answer `[0]`'s remark!),
     with concrete instance `p = 3, m = 3, n = 21` (`phi(21) / phi(3) = 6`, `3 ∤ 7`, `3 ∣ 6`).
   - Conversely, when `q` is a prime with `q ≠ p` and `q % p ≠ 1`, `p ∤ (Nat.totient (p * q) / Nat.totient p)`.
3. Iwasawa `mu`-invariant monotonicity under divisibility and difference-1 realizability:
   for any prime `p` and nonzero `f, g ∈ Z[X]` with `f = p^{mu_f} * f₀`, `g = p^{mu_g} * g₀`
   (`p ∤ f₀`, `p ∤ g₀`), `f ∣ g → mu_f ≤ mu_g`, and moreover `mu(p * f) = mu(f) + 1`
   (algebraically realizing `mu_g - mu_f = 1`).
4. Existence of a prime `q ≡ 1 (mod p)` (used in answer `[2]` to form `F ⊂ Q(zeta_q)`
   of degree `p`): for every prime `p`, there exist infinitely many primes `q` with
   `q ≡ 1 (mod p)` (via prime divisors of `Phi_p(p * N)` — or Dirichlet's theorem in Mathlib!).

What is not formalized: Chevalley's ambiguous ideal formula for Iwasawa's
construction of `mu(L') > 0`, or the full question (2) asking whether
`mu(k'_infty / k') - mu(k_infty / k) = 1` occurs for a noncyclotomic `Z_p`-extension
with `p ∤ (n / m)`.

Credit: @yhay81
-/

namespace OMA.S_mo_182662

theorem main :
    (∀ p : ℕ, Nat.Prime p → Odd p →
      Nat.totient p = p - 1 ∧
      2 * ((p - 1) / 2) = Nat.totient p ∧
      (p - 1) / 2 + 1 = (p + 1) / 2) ∧
    ((∀ m n : ℕ, m ∣ n → Nat.totient m ∣ Nat.totient n) ∧
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
        Nat.totient (p * q) / Nat.totient p = q - 1 ∧
        (p ∣ Nat.totient (p * q) / Nat.totient p ↔ q % p = 1)) ∧
      (¬ (3 ∣ (21 / 3 : ℕ)) ∧ 3 ∣ (Nat.totient 21 / Nat.totient 3))) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (f g f₀ g₀ : Polynomial ℤ) (μf μg : ℕ),
      f ≠ 0 → g ≠ 0 → f ∣ g →
      f = ((p : ℤ) : Polynomial ℤ) ^ μf * f₀ → ¬ (((p : ℤ) : Polynomial ℤ) ∣ f₀) →
      g = ((p : ℤ) : Polynomial ℤ) ^ μg * g₀ → ¬ (((p : ℤ) : Polynomial ℤ) ∣ g₀) →
      μf ≤ μg ∧
      ((p : ℤ) : Polynomial ℤ) * f = ((p : ℤ) : Polynomial ℤ) ^ (μf + 1) * f₀) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ B : ℕ,
      ∃ q : ℕ, B ≤ q ∧ Nat.Prime q ∧ q % p = 1) := by
  sorry

end OMA.S_mo_182662
