import Mathlib

/-!
# On discriminants of elliptic curves

Source: https://mathoverflow.net/questions/218745 (Jackson Morrow, 20 September 2015)
Credit: @sobrien032

What percentage/proportion/density of elliptic curves have non-square discriminant?

`main` states the answer of 100% given by Jeremy Rouse in the comments, with
elliptic curves over ℚ ordered by naive height.

Conventions:
* Count ℚ-isomorphism classes. In characteristic zero each class has a unique
  integral short Weierstrass equation `y² = x³ + A x + B` for which there is
  no integer `d > 1` with both `d⁴ ∣ A` and `d⁶ ∣ B`. Short equations in
  a class differ by the scaling of the coefficients by fourth and sixth
  powers of a common nonzero rational. The condition `Δ ≠ 0` excludes
  singular equations.
* Use the naive coefficient height `max (|A|³) (|B|²)`. The question
  leaves the ordering implicit. At cutoff `H` both bounds are inclusive,
  using the largest integers whose cube and square respectively are at
  most `H`.
* Use Mathlib's Weierstrass discriminant. An integral discriminant is a
  square in ℚ exactly when it is a square in ℤ. A rational change of
  Weierstrass variables changes the discriminant by a twelfth power,
  so its square class is independent of the model.
* The division fields and their entanglement motivate the question.
  The question asks for the density of non-square discriminants.
-/

namespace OMA.S_mo_218745

/-- The short Weierstrass equation with coefficients `(A, B)`. -/
def shortModel (ab : ℤ × ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, ab.1, ab.2⟩

/-- The condition selecting an integral short model within its rational class. -/
def primitive (ab : ℤ × ℤ) : Prop :=
  ∀ d : ℕ, 1 < d → ¬ ((d : ℤ) ^ 4 ∣ ab.1 ∧ (d : ℤ) ^ 6 ∣ ab.2)

/-- The largest integer whose indicated power is at most the height cutoff. -/
def coefficientBound (k H : ℕ) : ℕ :=
  Nat.findGreatest (fun n => n ^ k ≤ H) H

/-- All integral pairs in the coefficient bounds. -/
noncomputable def coefficientBox (X Y : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(X : ℤ)) X) ×ˢ (Finset.Icc (-(Y : ℤ)) Y)

open Classical in
/-- The elliptic curves of naive height at most `H`, counted up to ℚ-isomorphism. -/
noncomputable def curves (H : ℕ) : Finset (ℤ × ℤ) :=
  (coefficientBox (coefficientBound 3 H) (coefficientBound 2 H)).filter
    (fun ab => (shortModel ab).Δ ≠ 0 ∧ primitive ab)

open Classical in
/-- The curves in the height cutoff whose discriminants are non-square in ℚ. -/
noncomputable def nonsquareCurves (H : ℕ) : Finset (ℤ × ℤ) :=
  (curves H).filter (fun ab => ¬ IsSquare (shortModel ab).Δ)

theorem main : Filter.Tendsto
    (fun H : ℕ => ((nonsquareCurves H).card : ℝ) / (curves H).card)
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_218745
