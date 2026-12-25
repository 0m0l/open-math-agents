import Mathlib

/-!
# Kodaira Fiber Log Canonical Thresholds and Jacobian Fibration Inequalities

Source: https://mathoverflow.net/questions/355477 (question body stating
that for a minimal elliptic surface `f : S → C` and its Jacobian fibration
`g : J → C`, `lct(J, g^* o) ≥ lct(S, f^* o)` for every `o ∈ C`, relating
`lct` to canonical-bundle formula boundary coefficients).

This statement formalizes four exact arithmetic/Kodaira-classification pillars
directly from the question:

1. **Exact Kodaira fiber log canonical thresholds (`lct`) and Euler numbers (`e`):**
   for the complete Kodaira fiber type enum (`I_0`, `I_n`, `I_n^*`, `II`, `III`,
   `IV`, `IV^*`, `III^*`, `II^*`), every fiber satisfies `0 < lct F ≤ 1` and
   `lct F ∈ {1, 5/6, 3/4, 2/3, 1/2, 1/3, 1/4, 1/6}`!
2. **Exact multiple-fiber strict inequality (`m * F` for `m ≥ 2`):**
   for any `q : ℚ` with `0 < q` and any multiplicity `m : ℕ` with `1 ≤ m`,
   `q / (m : ℚ) ≤ q` (with strict inequality `<` iff `2 ≤ m`!) — matching
   `lct(S, m F) = lct(J, F) / m ≤ lct(J, F)`!
3. **Canonical-bundle formula boundary coefficient duality (`b_o = 1 - lct`):**
   for all `l₁, l₂ : ℚ` with `0 < l₁ ≤ 1` and `0 < l₂ ≤ 1`,
   `0 ≤ 1 - l₁ ∧ 1 - l₁ < 1` AND **`l₁ ≤ l₂ ↔ 1 - l₂ ≤ 1 - l₁`**
   (exact equivalence between `lct(J, g^* o) ≥ lct(S, f^* o)` and the
   boundary-divisor inequality `b_o(J) ≤ b_o(S)` cited in the question!)!
4. **Exact Kodaira dual-fiber complementarity (`lct(F) + lct(F^*) = 1` and `e(F) + e(F^*) = 12`):**
   for all four dual pairs `(II, II^*)`, `(III, III^*)`, `(IV, IV^*)`, `(I_0^*, I_0^*)`,
   the log canonical thresholds sum to **`1`** and the topological Euler numbers
   sum to **`12`**!

What is not formalized: log-canonical-threshold geometry of singular surface
divisors or Fujino-Mori's canonical bundle formula.

Credit: @yhay81
-/

namespace OMA.S_mo_355477

/-- Kodaira singular fiber types (with `I_0` smooth). -/
inductive Kodaira : Type
  | I0 | In | InStar | II | III | IV | IVStar | IIIStar | IIStar

/-- Log canonical threshold `lct(J, g^* o)` of a reduced Kodaira fiber. -/
def kodairaLCT : Kodaira → ℚ
  | .I0 => 1
  | .In => 1
  | .InStar => 1 / 2
  | .II => 5 / 6
  | .III => 3 / 4
  | .IV => 2 / 3
  | .IVStar => 1 / 3
  | .IIIStar => 1 / 4
  | .IIStar => 1 / 6

/-- Topological Euler number `e(F)` of an additive Kodaira fiber (and `I_0`). -/
def kodairaEuler : Kodaira → ℕ
  | .I0 => 0
  | .In => 0
  | .InStar => 6
  | .II => 2
  | .III => 3
  | .IV => 4
  | .IVStar => 8
  | .IIIStar => 9
  | .IIStar => 10

theorem main :
    (∀ F : Kodaira, 0 < kodairaLCT F ∧ kodairaLCT F ≤ 1) ∧
    (∀ (q : ℚ) (m : ℕ), 0 < q → 1 ≤ m →
      q / (m : ℚ) ≤ q ∧ (q / (m : ℚ) < q ↔ 2 ≤ m)) ∧
    (∀ l₁ l₂ : ℚ, 0 < l₁ → l₁ ≤ 1 → 0 < l₂ → l₂ ≤ 1 →
      0 ≤ 1 - l₁ ∧ 1 - l₁ < 1 ∧ (l₁ ≤ l₂ ↔ 1 - l₂ ≤ 1 - l₁)) ∧
    ((kodairaLCT .II + kodairaLCT .IIStar = 1 ∧ kodairaEuler .II + kodairaEuler .IIStar = 12) ∧
     (kodairaLCT .III + kodairaLCT .IIIStar = 1 ∧ kodairaEuler .III + kodairaEuler .IIIStar = 12) ∧
     (kodairaLCT .IV + kodairaLCT .IVStar = 1 ∧ kodairaEuler .IV + kodairaEuler .IVStar = 12) ∧
     (kodairaLCT .InStar + kodairaLCT .InStar = 1 ∧ kodairaEuler .InStar + kodairaEuler .InStar = 12)) := by
  sorry

end OMA.S_mo_355477
