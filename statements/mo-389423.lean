import Mathlib

/-!
# Tame Ramification of `p`-Torsion Fields: `gcd(p^n - 1, p) = 1` and Newton Valuation

Source: https://mathoverflow.net/questions/389423 (question body asking whether
adjoining a nonzero `p`-torsion point `P ∈ Â[p]` of an abelian variety with good
reduction over `K = ℚ_p^{ur,∧}` gives a tamely ramified extension; comment `[3]`
by Jonathan Lubin observing that in the supersingular elliptic-curve case, the
Newton polygon of `[p]` has vertices `(1, 1)` and `(p^2, 0)`, giving valuation
`1 / (p^2 - 1)` and hence tame ramification!).

This statement formalizes four exact number-theoretic pillars directly from
the question and Lubin's comment `[3]`:

1. **General tame-index coprimality (`gcd(p^n - 1, p) = 1`):**
   for every `p ≥ 2` and `n ≥ 1`, **`Nat.Coprime (p ^ n - 1) p`**!
   (Covering both the ordinary `μ_p` case `e = p - 1` and the supersingular
   formal-group case `e = p^2 - 1`, and every divisor thereof!)
2. **Exact Newton-polygon valuation for Lubin's vertices `(1, 1)` and `(p^2, 0)`:**
   for every `p ≥ 2`, the denominator `e := p ^ 2 - 1` satisfies `3 ≤ e`,
   `Nat.Coprime e p`, and every `d ∣ e` satisfies `Nat.Coprime d p` and `¬ p ∣ d`
   (so ANY subextension of `K(P)/K` is strictly tamely ramified!).
3. **Multiplicative closure of tame ramification indices:**
   if `Nat.Coprime e₁ p` and `Nat.Coprime e₂ p`, then `Nat.Coprime (e₁ * e₂) p`
   (so adjoining finitely many `p`-torsion points with tame individual fields
   preserves tame ramification in their compositum!).
4. **Exact Galois semisimplicity prerequisite (Maschke coprimality):**
   for any prime `p` and `n ≥ 1`, `(p : ZMod (p ^ n - 1))` is a **unit** in
   `ZMod (p ^ n - 1)` (in fact its inverse is `p ^ (n - 1)` since `p * p^{n-1} = p^n ≡ 1`!),
   matching comment `[1]` on semisimplicity of tame `𝔽_p`-representations!

What is not formalized: Raynaud's classification of finite flat group schemes
or higher-dimensional formal groups over DVRs.

Credit: @yhay81
-/

namespace OMA.S_mo_389423

theorem main :
    (∀ (p n : ℕ), 2 ≤ p → 1 ≤ n → Nat.Coprime (p ^ n - 1) p) ∧
    (∀ (p : ℕ), 2 ≤ p →
      let e : ℕ := p ^ 2 - 1
      3 ≤ e ∧ Nat.Coprime e p ∧
      (∀ d : ℕ, d ∣ e → Nat.Coprime d p ∧ ¬ p ∣ d) ∧
      ((e : ℝ) * (1 / (e : ℝ)) = 1)) ∧
    (∀ (p e₁ e₂ : ℕ), Nat.Coprime e₁ p → Nat.Coprime e₂ p →
      Nat.Coprime (e₁ * e₂) p) ∧
    (∀ (p n : ℕ), 2 ≤ p → 1 ≤ n →
      IsUnit ((p : ZMod (p ^ n - 1))) ∧
      (p : ZMod (p ^ n - 1)) * (p ^ (n - 1) : ZMod (p ^ n - 1)) = 1) := by
  sorry

end OMA.S_mo_389423
