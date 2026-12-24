import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1
import Mathlib

/-!
# Step `OeisA253187…R2.H1.R1.H2.R1`: refine the residue from mod 24 to mod 48 (composite case)

`H2` of that reduction is the composite counterpart of the three-square representation claim:

    ∀ d, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d → d ∉ {7,31,103,439,871,1615,1879,1951} →
      ∃ a b c, a % 6 = 5 ∧ b % 6 = 1 ∧ 2a² + 2b² + 3c² = d

As in the sibling prime case (`H1`, round 598), the residue `d % 24 = 7` refines into two classes modulo `48`:
`d % 48 = 7` (`d ≡ 7 mod 16`) and `d % 48 = 31` (`d ≡ 15 mod 16`). Both are reachable among squarefree composites in
the class after the eight exclusions, and together they exhaust `d % 24 = 7`.

The reason the refinement helps is the same: the form `2a² + 2b² + 3c²` takes different values modulo `16` in the two
classes, so the congruences `a ≡ 5`, `b ≡ 1 (mod 6)` interact differently — the representation search is genuinely
different in the two sub-classes.

**Note on the difference from `H1`:** there the hypothesis was `Nat.Prime d`, here it is `¬ Nat.Prime d` (composite).
The two are disjoint and together with the other hypotheses cover all squarefree `d ≡ 7 (mod 24)`, so the family's two
steps address the prime and composite halves of the same residue class. This reduction is independent of the prime
case.
-/

-- Reduction OeisA253187.conjecture_1.R2.H1.R1.H2.R1 of step OeisA253187.conjecture_1.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1

/-- The residue `d ≡ 7 (mod 48)`. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) → d % 48 = 7 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

/-- The residue `d ≡ 31 (mod 48)`. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 24 = 7 → ¬ Nat.Prime d →
    d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) → d % 48 ≠ 7 →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R1.H2 := by
  intro h1 h2 d hsq h24 hnp hex
  by_cases h : d % 48 = 7
  · exact h1 d hsq h24 hnp hex h
  · exact h2 d hsq h24 hnp hex h

end OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1
