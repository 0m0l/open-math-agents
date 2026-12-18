import Mathlib

/-!
# Bilinear forms on C(X) x C(Y) need not be represented by a signed measure
Source: https://mathoverflow.net/questions/293899

For compact X in R^N and Y in R^M, a continuous bilinear form B on C(X) x C(Y) that is
nonnegative on nonnegative functions is given by a positive Radon measure on X x Y
(Tartar).  The asker wonders whether, dropping positivity, B is still represented by a
Radon measure (naturally a signed one).

Claim (answer: NO).  For every N, M >= 1 there are compact X in R^N, Y in R^M and a bilinear
form B on C(X) x C(Y), bounded with respect to the sup norms, such that there are NO finite
Borel measures mu, nu on X x Y (that is, no finite signed measure mu - nu; on compact metric
spaces these are the signed Radon measures) with
  B(u,v) = int u(x) v(y) dmu - int u(x) v(y) dnu   for all continuous u, v.
Boundedness is stated by: |u| <= a and |v| <= b imply |B(u,v)| <= C a b.
-/

namespace OMA.S_mo_293899

open MeasureTheory

theorem main : ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∃ (X : Set (EuclideanSpace ℝ (Fin N))) (Y : Set (EuclideanSpace ℝ (Fin M))),
      IsCompact X ∧ IsCompact Y ∧
      ∃ B : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) →ₗ[ℝ] ℝ,
        (∃ C : ℝ, ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)) (a b : ℝ),
          (∀ x, |u x| ≤ a) → (∀ y, |v y| ≤ b) → |B u v| ≤ C * a * b) ∧
        ¬ ∃ μ ν : Measure (X × Y), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
          ∀ (u : C(X, ℝ)) (v : C(Y, ℝ)),
            B u v = ∫ p, u p.1 * v p.2 ∂μ - ∫ p, u p.1 * v p.2 ∂ν := by
  sorry

end OMA.S_mo_293899
