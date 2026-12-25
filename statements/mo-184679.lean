import Mathlib

/-!
# Hodge-Tate Weight Symmetry, Self-Dual Multiplicities, and Tate Classes

Source: https://mathoverflow.net/questions/184679 (question body on Tate's
conjecture implying symmetry of Hodge-Tate weights of a `p`-adic representation
coming from geometry).

This statement formalizes three exact multiset/arithmetic consequences of
self-duality `V ≅ V*(-w)` on Hodge-Tate weights `W : Multiset ℤ`:
1. **Symmetric multiplicities (`count k = count (w - k)`):**
   if `W.map (fun k ↦ w - k) = W`, then for every `k : ℤ`,
   `W.count k = W.count (w - k)`, and `2 * W.sum = (W.card : ℤ) * w`.
2. **Weight-zero specialization (`H^{2r}(r)`):**
   if `W.map Neg.neg = W`, then `∀ k : ℤ, W.count k = W.count (-k)` and
   `W.sum = 0`; and if every weight equals `0` (all classes are Tate classes),
   then `W.count 0 = W.card` and `W.sum = 0`.
3. **Poincare duality pairing (`H^i` and `H^{2d - i}`):**
   for any `d, i : ℕ` with `i ≤ 2 * d`, `i + (2 * d - i) = 2 * d`, and if
   `W₂ = W₁.map (fun k ↦ (2 * d : ℤ) - k)`, then `W₂.card = W₁.card` and
   `W₁.sum + W₂.sum = (W₁.card : ℤ) * (2 * d : ℤ)`.

What is not formalized: Tate's conjecture or Bellaiche's notes on the
Bloch-Kato conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_184679

theorem main : (∀ (W : Multiset ℤ) (w : ℤ), W.map (fun k ↦ w - k) = W → (∀ k : ℤ, W.count k = W.count (w - k)) ∧ 2 * W.sum = (W.card : ℤ) * w) ∧ (∀ (W : Multiset ℤ), (W.map Neg.neg = W → (∀ k : ℤ, W.count k = W.count (-k)) ∧ W.sum = 0) ∧ ((∀ k ∈ W, k = 0) → W.count 0 = W.card ∧ W.sum = 0)) ∧ (∀ (W₁ : Multiset ℤ) (d : ℕ), let W₂ := W₁.map (fun k ↦ (2 * (d : ℤ)) - k); W₂.card = W₁.card ∧ W₁.sum + W₂.sum = (W₁.card : ℤ) * (2 * (d : ℤ))) := by sorry

end OMA.S_mo_184679
