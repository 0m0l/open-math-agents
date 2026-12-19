import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WithBot

/-!
# Smallest integral points of elliptic curves?

Source: https://mathoverflow.net/questions/93726

The post asks for the first cutoff at which the number of qualifying pairs exceeds
\(2rn\), or for a lower bound for that cutoff on average over \(n\). For any integer
\(N \ge k^{10}\) with \(k > 0\), at most \(25k^9/r\) integers \(n \in [N,2N)\)
reach the threshold by the cutoff \(k^{11}\). Taking \(k\) to be the integer tenth
root of \(N\) gives a lower bound of order \(N^{11/10}\) outside a proportion
\(O_r(N^{-1/10})\) of this interval.

The cutoff is an integer and the condition on the second coordinate is
strict. Positive integer coordinates are encoded by naturals. The two signs
form a union, so a pair satisfying both congruences is counted once. A
threshold that is never reached is represented by \(\top\).
-/

namespace OMA.S_mo_93726

/-- The signed cubic in the congruence. -/
def signedCubic (positive : Bool) (x : ℕ) : ℤ :=
  (if positive then 1 else -1) * (x : ℤ)^3 + (x : ℤ)

/-- The conditions for one sign before imposing the cutoff on \(y\). -/
def Valid (positive : Bool) (n x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ x.Coprime y ∧
    signedCubic positive x ≡ 2 * (n : ℤ) * (y : ℤ) [ZMOD (y : ℤ)^2]

/-- The pairs in \(S_X(n)\). -/
noncomputable def solutions (n X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range X).product (Finset.range X)).filter
    (fun p => ∃ positive : Bool, Valid positive n p.1 p.2)

/-- The first integer cutoff at which the count exceeds \(2rn\). -/
noncomputable def threshold (n : ℕ) (r : ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ X : ℕ, 2 * r * (n : ℝ) < (solutions n X).card then
    (Nat.find h : ℕ)
  else ⊤

/-- Integers in \([N,2N)\) whose threshold is at most \(X\). -/
noncomputable def earlyThresholds (N X : ℕ) (r : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ico N (2 * N)).filter (fun n => threshold n r ≤ (X : WithTop ℕ))

/-- A lower bound for the cutoff with a quantitative bound on the exceptions. -/
theorem main :
    ∀ (r : ℝ), 0 < r → r < 1 → ∀ (N k : ℕ), 0 < k → k^10 ≤ N →
      r * ((earlyThresholds N (k^11) r).card : ℝ) ≤ 25 * (k : ℝ)^9 := by sorry

end OMA.S_mo_93726
