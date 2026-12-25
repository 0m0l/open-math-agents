import Mathlib

/-!
# BLGGT Hodge-Tate Weight Recipe from a Dominant Weight `μ` of `GL_n`

Source: https://mathoverflow.net/questions/324288 (question body asking for
the recipe extracting Hodge-Tate weights from a dominant weight `μ` of `GL_n`,
and comment citing BLGGT 2014 Theorem 2.1.1).

This statement formalizes three exact combinatorial properties of the BLGGT
recipe `HT(μ)(i) = μ i + (n - 1 - i : ℤ)` for `i : Fin n`:
1. **Regularity (strictly decreasing Hodge-Tate weights):**
   for any `n : ℕ` and any dominant (weakly decreasing) weight
   `μ : Fin n → ℤ` (`Antitone μ`), the sequence `i ↦ μ i + (n - 1 - i : ℤ)` is
   strictly decreasing (`StrictAnti`), hence all `n` Hodge-Tate weights are
   pairwise distinct!
2. **Exact weight sum (`ρ`-shift):**
   `∑ i : Fin n, (μ i + ((n : ℤ) - 1 - (i : ℤ))) = (∑ i : Fin n, μ i) + (n : ℤ) * ((n : ℤ) - 1) / 2`.
3. **Polarized / self-dual symmetry:**
   if `μ` is self-dual of weight `w : ℤ` (`∀ i : Fin n, μ i + μ i.rev = w`), then
   every dual pair of Hodge-Tate weights sums to the constant `w + (n - 1)`:
   `HT(μ)(i) + HT(μ)(i.rev) = w + ((n : ℤ) - 1)`.

What is not formalized: `(g, K)`-cohomology or the construction of Galois
representations attached to cohomological cuspidal automorphic representations.

Credit: @yhay81
-/

namespace OMA.S_mo_324288

theorem main : (∀ (n : ℕ) (μ : Fin n → ℤ), Antitone μ → StrictAnti (fun i : Fin n ↦ μ i + ((n : ℤ) - 1 - (i : ℤ)))) ∧ (∀ (n : ℕ) (μ : Fin n → ℤ), 2 * (∑ i : Fin n, (μ i + ((n : ℤ) - 1 - (i : ℤ)))) = 2 * (∑ i : Fin n, μ i) + (n : ℤ) * ((n : ℤ) - 1)) ∧ (∀ (n : ℕ) (μ : Fin n → ℤ) (w : ℤ), (∀ i : Fin n, μ i + μ i.rev = w) → ∀ i : Fin n, (μ i + ((n : ℤ) - 1 - (i : ℤ))) + (μ i.rev + ((n : ℤ) - 1 - (i.rev : ℤ))) = w + ((n : ℤ) - 1)) := by sorry

end OMA.S_mo_324288
