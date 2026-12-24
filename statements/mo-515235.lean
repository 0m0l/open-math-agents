import Mathlib

/-!
# Riemann-Hurwitz Formula, Hurwitz `84(g - 1)` Bound, and Moduli Dimension Bound

Source: https://mathoverflow.net/q/515235 (question body fixing `g ≥ 2` and a
finite group `G` acting on a closed oriented genus-`g` surface `Σ_g`, defining
`M_g(G) ⊆ M_g`; comment `[0]` describing the finite Hurwitz locus as the image
of a morphism `M_{h, r} → M_g` where `Σ_g / G ≅ Σ_h` has `r` branch points).

This statement formalizes three exact quantitative theorems governing the
branching data `(h, r, m_1, ..., m_r)` of a faithful `G`-action (`|G| = N`)
on a compact genus-`g` Riemann surface (`g ≥ 2`):

1. Full Hurwitz automorphism bound: if `N ≥ 1`, `g ≥ 2`, `h : ℕ`,
   `m : Fin r → ℕ` with `∀ i, 2 ≤ m i`, and the Riemann-Hurwitz identity
   `2g - 2 = N (2h - 2 + ∑ i, (1 - 1/m_i))` holds in `ℚ`, then
   `1 / 42 ≤ 2h - 2 + ∑ i, (1 - 1/m_i)` and hence **`N ≤ 84 * (g - 1)`**.
2. Sharpness of Hurwitz's bound: the branching signature `(h, r, m) = (0, 3, (2, 3, 7))`
   achieves `2h - 2 + ∑ (1 - 1/m_i) = 1 / 42`, giving `N = 84 * (g - 1)` (realized
   at `g = 3` by the Klein quartic with `|PSL_2(𝔽_7)| = 168`).
3. Moduli-space dimension bound for `M_{h, r} → M_g`: whenever `N ≥ 2`, `g ≥ 2`,
   and every branch index divides `N` (`∀ i, m i ∣ N`), we have
   `3h + r ≤ 3g` (i.e., `dim M_{h, r} = 3h - 3 + r ≤ 3g - 3 = dim M_g`, with
   equality for the hyperelliptic locus `h = 0, N = 2, r = 2g + 2`!).

What is not formalized: Zariski closedness of `M_g(G)` inside `M_g` or
compactification of Hurwitz schemes (Bertin).

Credit: @yhay81
-/

namespace OMA.S_mo_515235

theorem main :
    (∀ (g N h r : ℕ) (m : Fin r → ℕ),
      2 ≤ g → 1 ≤ N → (∀ i : Fin r, 2 ≤ m i) →
      (2 * (g : ℚ) - 2) =
        (N : ℚ) * (2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) →
      (1 : ℚ) / 42 ≤ 2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹) ∧
      N ≤ 84 * (g - 1)) ∧
    (2 * (0 : ℚ) - 2 + ∑ i : Fin 3, (1 - (((![2, 3, 7] : Fin 3 → ℕ) i : ℚ))⁻¹) = (1 : ℚ) / 42 ∧
      (∀ g : ℕ, 2 ≤ g →
        (2 * (g : ℚ) - 2) = ((84 * (g - 1) : ℕ) : ℚ) * ((1 : ℚ) / 42))) ∧
    (∀ (g N h r : ℕ) (m : Fin r → ℕ),
      2 ≤ g → 2 ≤ N → (∀ i : Fin r, 2 ≤ m i) → (∀ i : Fin r, m i ∣ N) →
      (2 * (g : ℚ) - 2) =
        (N : ℚ) * (2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - ((m i : ℚ))⁻¹)) →
      3 * h + r ≤ 3 * g) := by
  sorry

end OMA.S_mo_515235
