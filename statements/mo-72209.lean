import Mathlib

/-!
# Genus-`2` Siegel Modular Forms: Saito-Kurokawa Spinor `L`-Factor and Maass Discriminant Invariance

Source: https://mathoverflow.net/questions/72209 (question body on the
Saito-Kurokawa lift and the Maass-Skoruppa lift mapping integral weight
modular forms on `SL(2, ℤ)` via Jacobi forms of weight `w - 2` to Siegel
modular forms of genus `2`, including `Δ` of weight `12` to the Igusa form
of weight `10`).

This statement formalizes four exact algebraic/arithmetic pillars of genus-`2`
Siegel modular forms in the Maass Spezialschar and Saito-Kurokawa lifts:

1. **Exact Saito-Kurokawa spinor Euler factor expansion and functional symmetry:**
   for any commutative ring `R` and `q, r, α, β, T : R` with `α * β = q * r`
   (matching `q = p^{k-1}, r = p^{k-2}, α * β = p^{2k-3}` for `f ∈ S_{2k-2}(SL_2(ℤ))`):
   setting `P(T) := (1 - q * T) * (1 - r * T) * (1 - α * T) * (1 - β * T)` and
   `λ := q + r + α + β`, we have
   `P(T) = 1 - λ * T + (2 * q * r + (q + r) * (α + β)) * T ^ 2 - q * r * λ * T ^ 3 + (q * r) ^ 2 * T ^ 4`!
   And over any field `K` with `q * r ≠ 0, T ≠ 0`, `P` satisfies the exact
   palindromic symmetry **`(q * r) ^ 2 * T ^ 4 * P((q * r * T)⁻¹) = P(T)`**!
2. **Exact `GL_2(ℤ)` unimodular invariance of the Fourier discriminant `4 n m - r^2`:**
   for any `a, b, c, d, n, r, m : ℤ`, transforming the binary quadratic form
   `Q(x, y) = n x^2 + r x y + m y^2` by `!![a, b; c, d]` gives
   `n' = n a^2 + r a c + m c^2`, `r' = 2 n a b + r (a d + b c) + 2 m c d`,
   `m' = n b^2 + r b d + m d^2` satisfying
   **`4 * n' * m' - r' ^ 2 = (a * d - b * c) ^ 2 * (4 * n * m - r ^ 2)`**
   — strictly invariant for every `!![a, b; c, d] ∈ GL_2(ℤ)` (`a d - b c = ±1`)!
3. **Exact Maass-Spezialschar primitive reduction (`gcd(n, r, m) = 1`):**
   for any `k : ℕ`, `c : ℕ → ℤ`, and `n, r, m : ℕ` with `4 * n * m ≥ r ^ 2`,
   defining `A := ∑ d ∈ (Nat.gcd n (Nat.gcd r m)).divisors, (d : ℤ) ^ (k - 1) * c ((4 * n * m - r ^ 2) / d ^ 2)`,
   whenever `Nat.gcd n (Nat.gcd r m) = 1`, we have **`A = c (4 * n * m - r ^ 2)`**!
4. **Weight shift `w ↦ w - 2` and positive-definiteness criterion:**
   for all `n, r, m : ℤ`, `(0 < n ∧ 0 < 4 * n * m - r ^ 2) → 0 < m`, and for
   `w = 12` (Ramanujan's `Δ`), `w - 2 = 10` (Igusa's cusp form `χ_10`),
   and `2 * 10 - 2 = 18`!

What is not formalized: motivic interpretations of Maass-Skoruppa lifts or
generalizations to congruence subgroups `Γ_0(N)`.

Credit: @yhay81
-/

namespace OMA.S_mo_72209

theorem main :
    (∀ (R : Type) [CommRing R] (q r α β T : R),
      α * β = q * r →
      let lam := q + r + α + β;
      (1 - q * T) * (1 - r * T) * (1 - α * T) * (1 - β * T) =
        1 - lam * T + (2 * q * r + (q + r) * (α + β)) * T ^ 2 -
          q * r * lam * T ^ 3 + (q * r) ^ 2 * T ^ 4) ∧
    (∀ (K : Type) [Field K] (q r α β T : K),
      α * β = q * r → q * r ≠ 0 → T ≠ 0 →
      let P : K → K := fun U ↦ (1 - q * U) * (1 - r * U) * (1 - α * U) * (1 - β * U);
      (q * r) ^ 2 * T ^ 4 * P ((q * r * T)⁻¹) = P T) ∧
    (∀ (a b c d n r m : ℤ),
      let n' := n * a ^ 2 + r * a * c + m * c ^ 2;
      let r' := 2 * n * a * b + r * (a * d + b * c) + 2 * m * c * d;
      let m' := n * b ^ 2 + r * b * d + m * d ^ 2;
      4 * n' * m' - r' ^ 2 = (a * d - b * c) ^ 2 * (4 * n * m - r ^ 2) ∧
      ((a * d - b * c = 1 ∨ a * d - b * c = -1) → 4 * n' * m' - r' ^ 2 = 4 * n * m - r ^ 2)) ∧
    ((∀ (k : ℕ) (c : ℕ → ℤ) (n r m : ℕ),
        Nat.gcd n (Nat.gcd r m) = 1 →
        (∑ d ∈ (Nat.gcd n (Nat.gcd r m)).divisors,
          (d : ℤ) ^ (k - 1) * c ((4 * n * m - r ^ 2) / d ^ 2)) = c (4 * n * m - r ^ 2)) ∧
      (∀ n r m : ℤ, 0 < n → 0 < 4 * n * m - r ^ 2 → 0 < m)) := by
  sorry

end OMA.S_mo_72209
