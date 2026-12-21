import Mathlib

/-!
# Stable generating polynomials and interlacing coefficient polynomials

Source: https://mathoverflow.net/questions/249290
Credit: @romechenko

A sufficient condition on a finite section of the bivariate generating
function is real stability in the two variables. Its nonzero coefficient
polynomials are then real-rooted, and consecutive coefficient polynomials
of degrees j and j + 1 have weakly interlacing roots.
-/

open Polynomial

namespace OMA.S_mo_249290

def StableSection (f : ℕ → ℝ[X]) (N : ℕ) : Prop :=
  ∀ z w : ℂ, 0 < z.im → 0 < w.im →
    (∑ j ∈ Finset.range (N + 1), (f j).eval₂ Complex.ofRealHom z * w ^ j) ≠ 0

def HasOrderedRoots (p : ℝ[X]) {d : ℕ} (r : Fin d → ℝ) : Prop :=
  Monotone r ∧ p = C p.leadingCoeff * ∏ i : Fin d, (X - C (r i))

theorem main :
    ∀ (f : ℕ → ℝ[X]) (N : ℕ),
      (∀ j, j ≤ N → f j ≠ 0 ∧ (f j).natDegree = j) →
      StableSection f N →
      (∀ j, j ≤ N → (f j).Splits) ∧
      ∀ j, j < N →
        ∃ (r : Fin j → ℝ) (s : Fin (j + 1) → ℝ),
          HasOrderedRoots (f j) r ∧ HasOrderedRoots (f (j + 1)) s ∧
            ∀ i : Fin j, s i.castSucc ≤ r i ∧ r i ≤ s i.succ := by
  sorry

end OMA.S_mo_249290
