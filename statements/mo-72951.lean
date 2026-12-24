import Mathlib

/-!
# Heights on Moduli of Higher-Genus Curves, Igusa Invariants, and the Schottky Gap

Source: https://mathoverflow.net/questions/72951 (question body discussing
moduli spaces of higher-genus curves, Siegel modular forms, and genus-`2`
Igusa invariants; answer stating the moduli-height inequality
`ℋ(C) < c · H̄(C)` relating moduli height to minimal height).

This statement formalizes four exact arithmetic-geometric pillars directly
from the question and answer:

1. **Northcott finiteness of bounded-height integer tuples:**
   for any `n, B : ℕ`, the set `{v : Fin n → ℤ | ∀ i, |v i| ≤ (B : ℤ)}` is
   finite of exact cardinality `(2 * B + 1) ^ n`!
2. **Northcott transfer via the moduli-height inequality (`answer`):**
   for any type `C` and height functions `H Hbar : C → ℝ` with `c > 0`, if
   `∀ x, H x < c * Hbar x` and every sublevel set `{x | H x ≤ M}` is finite,
   then every sublevel set `{x | Hbar x ≤ B}` is **finite**!
3. **Weighted-projective scaling invariance of genus-`2` Igusa invariant ratios:**
   for any field `K`, nonzero `lam : K`, and invariants `J2 J6 J10 : K` with
   `J10 ≠ 0`, the absolute Igusa ratios `J2 ^ 5 / J10` and `J2 ^ 2 * J6 / J10`
   are strictly invariant under the weighted action
   `(J2, J6, J10) ↦ (lam ^ 2 * J2, lam ^ 6 * J6, lam ^ 10 * J10)`!
4. **Moduli dimension vs Siegel upper half-space dimension (Schottky gap):**
   for `g ≥ 2`, `dim ℳ_g = 3 * g - 3` and `dim 𝒜_g = g * (g + 1) / 2` satisfy
   equality **iff `g = 2` or `g = 3`**, and strict inequality
   `3 * g - 3 < g * (g + 1) / 2` for ALL `g ≥ 4`!

What is not formalized: Faltings' proof of the Mordell conjecture, Siegel
modular forms, or explicit minimal/moduli heights of curves.

Credit: @yhay81
-/

namespace OMA.S_mo_72951

theorem main :
    (∀ (n B : ℕ),
      {v : Fin n → ℤ | ∀ i : Fin n, |v i| ≤ (B : ℤ)}.Finite ∧
      Nat.card {v : Fin n → ℤ // ∀ i : Fin n, |v i| ≤ (B : ℤ)} = (2 * B + 1) ^ n) ∧
    (∀ (C : Type) (H Hbar : C → ℝ) (c B : ℝ),
      0 < c → (∀ x : C, H x < c * Hbar x) →
      (∀ M : ℝ, {x : C | H x ≤ M}.Finite) →
      {x : C | Hbar x ≤ B}.Finite) ∧
    (∀ (K : Type) [Field K] (lam J2 J6 J10 : K),
      lam ≠ 0 → J10 ≠ 0 →
      ((lam ^ 2 * J2) ^ 5 / (lam ^ 10 * J10) = J2 ^ 5 / J10) ∧
      ((lam ^ 2 * J2) ^ 2 * (lam ^ 6 * J6) / (lam ^ 10 * J10) = J2 ^ 2 * J6 / J10)) ∧
    (∀ g : ℕ, 2 ≤ g →
      (3 * g - 3 = g * (g + 1) / 2 ↔ g = 2 ∨ g = 3) ∧
      (4 ≤ g → 3 * g - 3 < g * (g + 1) / 2)) := by
  sorry

end OMA.S_mo_72951
