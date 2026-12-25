import Mathlib

/-!
# Shafarevich's Conductor Bound `2^8 3^5 d^2` and Weierstrass `S`-Integral Denominators

Source: https://mathoverflow.net/questions/37212 (question body recalling
Shafarevich's finiteness theorem, stating that elliptic curves over `ℚ` with
good reduction outside `S` have conductor dividing `2^8 3^5 d^2` where `d` is
the product of primes in `S` distinct from `2, 3`, and discussing Cremona-Lingham
via Siegel's theorem on `S`-integral points).

This statement formalizes four exact arithmetic pillars directly from the
question:

1. **Exact Shafarevich conductor bound `N ∣ 2^8 * 3^5 * d^2`:**
   for any finite set `S : Finset ℕ` and `N ≥ 1`, if every prime dividing `N`
   lies in `S`, `padicValNat 2 N ≤ 8`, `padicValNat 3 N ≤ 5`, and
   `∀ p ∈ S, 5 ≤ p → padicValNat p N ≤ 2`, then
   `N ∣ 2 ^ 8 * 3 ^ 5 * (∏ p ∈ S.filter (fun p ↦ p.Prime ∧ 5 ≤ p), p) ^ 2`!
2. **Exact finiteness and cardinality bound on candidate conductors:**
   setting `B := 2 ^ 8 * 3 ^ 5 * d ^ 2`, `{N : ℕ | N ∣ B}` is finite of
   cardinality `B.divisors.card` (`= 9 * 6 * 3 ^ S'.card` when `d = ∏ p ∈ S', p`
   with all `p ∈ S'` prime `≥ 5`).
3. **Denominator clearing for `S`-integral rationals:**
   for any finite set of primes `S : Finset ℕ` and coprime `a : ℤ`, `b : ℕ`
   (`1 ≤ b`, `Nat.Coprime a.natAbs b`) whose denominator primes all lie in `S`,
   setting `D := ∏ p ∈ S, p ^ padicValNat p b`, we have `b = D` (exact
   prime-power factorization of an `S`-unit denominator!).
4. **Exact Weierstrass denominator pole-order law (`v_p(u) = 2e, v_p(v) = 3e`):**
   for any `A, B, a, b : ℤ`, `u, v : ℕ` (`1 ≤ u`, `1 ≤ v`, `Nat.Coprime a.natAbs u`,
   `Nat.Coprime b.natAbs v`) satisfying `((b : ℚ) / v) ^ 2 = ((a : ℚ) / u) ^ 3 + A * ((a : ℚ) / u) + B`,
   for EVERY prime `p`:
   `(p ∣ u ↔ p ∣ v)` AND `3 * padicValNat p u = 2 * padicValNat p v`
   (forcing `∃ e : ℕ, padicValNat p u = 2 * e ∧ padicValNat p v = 3 * e`, i.e.
   `u` is a square and `v` is a cube at every prime `p`!!)!

What is not formalized: modularity of elliptic curves over `ℚ`, Mazur's
theorem on rational isogenies of prime degree, or Siegel's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_37212

theorem main :
    (∀ (S : Finset ℕ) (N : ℕ), 1 ≤ N →
      (∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) →
      padicValNat 2 N ≤ 8 → padicValNat 3 N ≤ 5 →
      (∀ p ∈ S, p.Prime → 5 ≤ p → padicValNat p N ≤ 2) →
      N ∣ 2 ^ 8 * 3 ^ 5 * (∏ p ∈ S.filter (fun p ↦ p.Prime ∧ 5 ≤ p), p) ^ 2) ∧
    (∀ (B : ℕ), 1 ≤ B → {N : ℕ | N ∣ B}.Finite ∧ Nat.card {N : ℕ | N ∣ B} = B.divisors.card) ∧
    (∀ (S : Finset ℕ) (b : ℕ), (∀ p ∈ S, p.Prime) → 1 ≤ b →
      (∀ q : ℕ, q.Prime → q ∣ b → q ∈ S) →
      b = ∏ p ∈ S, p ^ padicValNat p b) ∧
    (∀ (A B a b : ℤ) (u v : ℕ), 1 ≤ u → 1 ≤ v →
      Nat.Coprime a.natAbs u → Nat.Coprime b.natAbs v →
      ((b : ℚ) / (v : ℚ)) ^ 2 = ((a : ℚ) / (u : ℚ)) ^ 3 + (A : ℚ) * ((a : ℚ) / (u : ℚ)) + (B : ℚ) →
      ∀ p : ℕ, p.Prime →
        (p ∣ u ↔ p ∣ v) ∧
        3 * padicValNat p u = 2 * padicValNat p v ∧
        ∃ e : ℕ, padicValNat p u = 2 * e ∧ padicValNat p v = 3 * e) := by
  sorry

end OMA.S_mo_37212
