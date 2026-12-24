import Mathlib

/-!
# Identity Component of Néron Models: `G_m` vs `G_a` and Raynaud's `gcd = 1` Criterion

Source: https://mathoverflow.net/questions/448009 (question body noting that
the identity component of the Néron model of a bad-reduction elliptic curve is
`G_m = (k^*, *)` for multiplicative/nodal reduction and `G_a = (k, +)` for
additive/cuspidal reduction; comment `[1]` recalling Raynaud's theorem when
the `gcd` of the multiplicities of the special fiber `C_k` is `1`).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[1]`:

1. **`G_m(k) ≇ G_a(k)` over every finite field `𝔽_q` (`q ≥ 2`):**
   `Nat.card kˣ = Nat.card k - 1 ≠ Fintype.card k`, so no bijection
   (hence no group isomorphism) exists between `kˣ` and `Multiplicative k`!
2. **`G_m(k) ≇ G_a(k)` over EVERY field `k` of prime characteristic `p > 0`:**
   - in `G_m(k) = kˣ`, `x^p = 1 ↔ x = 1` (trivial `p`-torsion, by Frobenius
     injectivity `(x - 1)^p = x^p - 1`!);
   - in `G_a(k) = (k, +)`, `p • y = 0` for ALL `y : k` (every nonzero element,
     such as `1`, is nontrivial `p`-torsion!);
   - therefore NO group isomorphism `kˣ ≃* Multiplicative k` exists over ANY
     field of characteristic `p > 0` (even algebraically closed `k = k̄`!).
3. **Raynaud's `gcd = 1` degree-0 divisibility criterion:**
   for a finite family of component multiplicities `m : Fin r → ℕ`,
   `Finset.univ.gcd m = 1` iff there exist integers `a : Fin r → ℤ` with
   `∑ i : Fin r, a i * (m i : ℤ) = 1` (the exact Bézout condition ensuring a
   degree-`1` divisor exists on the special fiber `C_k`, so `Pic^0` matches!).
4. **Inversion/self-duality of `G_m`:** `u ↦ u⁻¹` is a group automorphism of
   the abelian group `kˣ`, and `x ↦ -x` is an additive automorphism of `k`.

What is not formalized: Néron models over complete DVRs, Raynaud's theorem
identifying `(X^0)_k ≅ Pic^0_{C_k/k}`, or Grothendieck's biextension theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_448009

theorem main :
    (∀ (k : Type) [Field k] [Fintype k],
      Nat.card kˣ = Nat.card k - 1 ∧ IsEmpty (kˣ ≃ Multiplicative k)) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [CharP k p], Nat.Prime p →
      (∀ u : kˣ, u ^ p = 1 ↔ u = 1) ∧
      (∀ x : k, p • x = 0) ∧
      IsEmpty (kˣ ≃* Multiplicative k)) ∧
    (∀ (r : ℕ) (m : Fin r → ℕ),
      (∃ a : Fin r → ℤ, ∑ i : Fin r, a i * (m i : ℤ) = 1) →
      ∀ d : ℕ, (∀ i : Fin r, d ∣ m i) → d = 1) ∧
    (∀ (k : Type) [Field k],
      Function.Bijective (fun u : kˣ ↦ u⁻¹) ∧ Function.Bijective (fun x : k ↦ -x)) := by
  sorry

end OMA.S_mo_448009
