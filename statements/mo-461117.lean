import Mathlib

open Complex

namespace OMA.S_mo_461117

/-- The indices of the displayed sum. -/
abbrev Index := {p : ℤ × ℤ // 0 < p.1 ∧ Odd p.1}

noncomputable def weight (k : ℕ) : ℝ := k + 1/2

/-- Signed Kronecker symbols for odd d: c is positive so (c/d) is
unchanged by the sign of d, while (-4/d) changes sign. At even d,
including zero, allow ANY complex value for the entire multiplier.
No value is assigned here to a negative half power of zero. -/
noncomputable def multiplier (u : ℤ → ℤ → ℂ) (k : ℕ) (c d : ℤ) : ℂ :=
  if Odd d then
    (jacobiSym c d.natAbs : ℂ) *
      ((if d < 0 then -1 else 1 : ℂ) * (jacobiSym (-4) d.natAbs : ℂ)) ^
        ((-weight k : ℝ) : ℂ)
  else u c d

noncomputable def term (u : ℤ → ℤ → ℂ) (k : ℕ) (z : ℂ) (p : Index) : ℂ :=
  multiplier u k p.val.1 p.val.2 *
    ((p.val.1 : ℂ) * z + p.val.2) ^ ((-weight k : ℝ) : ℂ)

noncomputable def q (z : ℂ) := exp (2 * Real.pi * I * z)

/-- Global ordinary q-series with a possible constant term. All complex powers
use the principal logarithm (argument in (-π,π]). -/
def AtInfinity (u : ℤ → ℤ → ℂ) (k : ℕ) : Prop :=
  ∃ a : ℕ → ℂ, ∀ z : ℂ, 0 < z.im → ∃ x : ℂ,
    HasSum (term u k z) x ∧ HasSum (fun n => a n * q z ^ n) x

/-- The second expression as printed, with the same conventions. -/
def AtZero (u : ℤ → ℤ → ℂ) (k : ℕ) : Prop :=
  ∃ b : ℕ → ℂ, ∀ z : ℂ, 0 < z.im → ∃ y : ℂ,
    HasSum (term u k (-1 / (4*z))) y ∧
    HasSum (fun n => b n * q z ^ n)
      ((-1 : ℂ) ^ (-(k : ℤ)) * I * z ^ ((-weight k : ℝ) : ℂ) * y)

/-- The printed pair is incompatible with ordinary q-expansions, regardless
of how the singular even-denominator terms are completed. In particular
the first index set cannot describe lower rows at infinity of Γ₀(4).
This conclusion concerns the displays, not a corrected modular series. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∀ u : ℤ → ℤ → ℂ,
    (∀ p : Index, ¬ (4 : ℤ) ∣ p.val.1) ∧ (¬ AtInfinity u k) ∧ (¬ AtZero u k) := by sorry

end OMA.S_mo_461117
