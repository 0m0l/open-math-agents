import Mathlib

/-!
# Hodge-Tate Weight Calculus: Tate Twists, Duals, Tensors, and Hodge Symmetry

Source: https://mathoverflow.net/questions/351433 (question body on the
independence of `p` of Hodge-Tate weights of `H^i_{et}(X_{Qbar_p}, Q_p)`).

This statement formalizes four exact multiset identities governing the
Hodge-Tate weights `W : Multiset ℤ` of a `p`-adic representation:
1. **Tate twist shift:** `(W.map (· + j)).sum = W.sum + W.card * j` (and same cardinality).
2. **Dual negation:** `(W.map Neg.neg).sum = -W.sum`.
3. **Tensor product sum rule:**
   for any two weight multisets `W₁, W₂ : Multiset ℤ`,
   `(W₁.bind (fun a ↦ W₂.map (fun b ↦ a + b))).sum = (W₂.card : ℤ) * W₁.sum + (W₁.card : ℤ) * W₂.sum`.
4. **Hodge symmetry determinant weight formula:**
   if `W` is invariant under `k ↦ i - k` (i.e. `W.map (fun k ↦ i - k) = W`), then
   `2 * W.sum = (W.card : ℤ) * i` (so `det H^i` has Hodge-Tate weight `i * b_i / 2`).

What is not formalized: Faltings's Hodge-Tate comparison theorem or `p`-adic
period rings `B_HT`.

Credit: @yhay81
-/

namespace OMA.S_mo_351433

theorem main : (∀ (W : Multiset ℤ) (j : ℤ), (W.map (fun k ↦ k + j)).sum = W.sum + (W.card : ℤ) * j ∧ (W.map (fun k ↦ k + j)).card = W.card) ∧ (∀ W : Multiset ℤ, (W.map Neg.neg).sum = -W.sum) ∧ (∀ W₁ W₂ : Multiset ℤ, (W₁.bind (fun a ↦ W₂.map (fun b ↦ a + b))).sum = (W₂.card : ℤ) * W₁.sum + (W₁.card : ℤ) * W₂.sum) ∧ (∀ (W : Multiset ℤ) (i : ℤ), W.map (fun k ↦ i - k) = W → 2 * W.sum = (W.card : ℤ) * i) := by sorry

end OMA.S_mo_351433
