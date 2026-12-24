import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1
import Mathlib

/-!
# Step `Poincare…smooth_other_cases.R1.H4.R1.H2.R1`: halve the residue range mod 192

`H2` of that reduction: for even `n > 200` whose residue mod `192` avoids `72`, `144`, `168`, the smooth
conjecture fails at `n`:

    ∀ n, n > 200 → n % 2 = 0 → n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
      ¬ SmoothConjectureFor n

The conclusion is a **negation**, so the only safe axis is a case split that `main` can decide. Halve the residue
range mod `192`: `n % 192 < 96` versus `96 ≤ n % 192`.

* `H1` — the lower half of the residue range;
* `H2` — the upper half.

Both halves are nonempty (and each contains admissible residues after the three exclusions), they are disjoint and
exhaustive, and each is a materially smaller finite residue analysis: a proof typically proceeds residue class by
residue class, so halving the range halves the case work in each branch. The three exclusion hypotheses are
passed unchanged to whichever branch applies. `main` is `by_cases` on `n % 192 < 96`.
-/

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H4.R1.H2.R1 of step
-- PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H4.R1.H2
-- Credit: @thread3d

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1

open PoincareConjecture

/-- The lower half of the residue range mod 192. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 200 → n % 2 = 0 → n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    n % 192 < 96 → ¬ SmoothConjectureFor.{0} n

/-- The upper half of the residue range mod 192. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 200 → n % 2 = 0 → n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    96 ≤ n % 192 → ¬ SmoothConjectureFor.{0} n

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1.H2 := by
  intro h1 h2 n hgt hev h72 h144 h168
  by_cases h : n % 192 < 96
  · exact h1 n hgt hev h72 h144 h168 h
  · exact h2 n hgt hev h72 h144 h168 (by omega)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1
