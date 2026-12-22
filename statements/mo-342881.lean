import Mathlib

/-!
# Mesh-independent derivative error bounds for Type II spline interpolation

Source: https://mathoverflow.net/questions/342881
Credit: @matteson

The final displayed conjecture in the MathOverflow question is read
assertively, for arbitrary strictly increasing meshes, all m ≥ 1, and
0 ≤ r ≤ m. Constants depend only on m and r. In particular no lower bound
on the ratio of adjacent mesh widths is imposed.

Type II means Lidstone interpolation: a piecewise polynomial of degree at most
2m-1, with derivatives through order 2m-2 continuous at interior knots, matching
f at the knots and its even derivatives 2,4,...,2m-2 at both endpoints. This is
Hall--Meyer (1976), pp.115, equations (52)--(55), DOI 10.1016/0021-9045(76)90040-X.
Their original equation (86), p.121, uses r ≤ m-1 and an explicit Euler-spline
constant; here the derivative range r ≤ m and unspecified constants C_{m,r}
follow the queued MathOverflow question, rather than changing that question.

The derivative bound is written on each closed polynomial piece, including
one-sided values at knots. This gives the usual L∞ derivative norm, including
m=1 (piecewise linear interpolation). Derivatives of f are taken within the
whole interpolation interval, so its values off that interval are immaterial.

B is any upper bound for |f^(2m)|. The positive h is any upper bound on all
mesh widths; taking the largest width recovers the source exactly, and larger
h give the same assertion by monotonicity. These presentations avoid partial
suprema without changing the uniformity of the conjecture.
-/

namespace OMA.S_mo_342881

/-- Polynomial derivatives, including their one-sided endpoint values. -/
noncomputable def polyJet (k : ℕ) (p : Polynomial ℝ) (t : ℝ) : ℝ :=
  (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[k]) p).eval t

def interval {n : ℕ} (x : Fin (n + 1) → ℝ) : Set ℝ :=
  Set.Icc (x 0) (x (Fin.last n))

/-- A maximally smooth odd-degree spline with Type II endpoint data. -/
def IsTypeIIInterpolant (m : ℕ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (p : Fin n → Polynomial ℝ) : Prop :=
  (∀ i, (p i).natDegree ≤ 2 * m - 1) ∧
  (∀ i, (p i).eval (x i.castSucc) = f (x i.castSucc) ∧
    (p i).eval (x i.succ) = f (x i.succ)) ∧
  (∀ i j : Fin n, i.val + 1 = j.val → ∀ k ≤ 2 * m - 2,
    polyJet k (p i) (x i.succ) = polyJet k (p j) (x i.succ)) ∧
  ∀ (i : Fin n) (k : ℕ), k < m →
    (i.val = 0 → polyJet (2 * k) (p i) (x 0) =
      iteratedDerivWithin (2 * k) f (interval x) (x 0)) ∧
    (i.val + 1 = n → polyJet (2 * k) (p i) (x (Fin.last n)) =
      iteratedDerivWithin (2 * k) f (interval x) (x (Fin.last n)))

theorem main : ∀ m : ℕ, 1 ≤ m → ∀ r : ℕ, r ≤ m →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ x : Fin (n + 1) → ℝ, StrictMono x →
        ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * m) f (interval x) →
        ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
        ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
        ∀ B : ℝ, 0 ≤ B →
          (∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B) →
          ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
            |iteratedDerivWithin r f (interval x) t - polyJet r (p i) t| ≤
              C * B * h ^ (2 * m - r) := by
  sorry

end OMA.S_mo_342881
