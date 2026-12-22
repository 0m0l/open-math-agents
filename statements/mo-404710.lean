import Mathlib

/-!
# An explicit birational involution of the Randall surface
Source: https://mathoverflow.net/questions/404710
A Randall triple is a triple `(p,q,r)` with `(p^2-1)(q^2-1)(r^2-1) = 8pqr`.  The asker exhibits a rational
map `F` (`p' = F[p,q,r]`, `q' = F[q,r,p]`, `r' = F[r,p,q]`, with the explicit `F` below, taken from the
edit of the question) and states that such maps are birational, even involutions.
Claim proved (for real triples, wherever the denominators do not vanish):
1. the map `T(p,q,r) = (F p q r, F q r p, F r p q)` sends Randall triples to Randall triples;
2. `T` is an involution: applying `T` twice returns `(p,q,r)`; in particular `T` is birational on the
   surface (it is a birational involution of the whole space).
-/

namespace OMA.S_mo_404710

/-- numerator of the asker's `F` (the `-` sign is put in `F`). -/
def Nn (p q r : ℝ) : ℝ :=
  (q - 1) * (1 + p + q + p * q + 2 * p * r - 2 * p * q * r - r ^ 2 + p * r ^ 2 - q * r ^ 2 + p * q * r ^ 2)

/-- denominator of the asker's `F`. -/
def Dd (p q r : ℝ) : ℝ :=
  (1 + q) * (1 + p - q - p * q + 2 * r + 2 * q * r + r ^ 2 - p * r ^ 2 - q * r ^ 2 + p * q * r ^ 2)

/-- The asker's `F`: `-((-1+q)*(...))/((1+q)*(...))`. -/
noncomputable def F (p q r : ℝ) : ℝ := -(Nn p q r) / Dd p q r

theorem main : ∀ p q r : ℝ, Dd p q r ≠ 0 → Dd q r p ≠ 0 → Dd r p q ≠ 0 →
    ((p ^ 2 - 1) * (q ^ 2 - 1) * (r ^ 2 - 1) = 8 * p * q * r →
      ((F p q r) ^ 2 - 1) * ((F q r p) ^ 2 - 1) * ((F r p q) ^ 2 - 1)
        = 8 * F p q r * F q r p * F r p q) ∧
    (Dd (F p q r) (F q r p) (F r p q) ≠ 0 → Dd (F q r p) (F r p q) (F p q r) ≠ 0 →
      Dd (F r p q) (F p q r) (F q r p) ≠ 0 →
      F (F p q r) (F q r p) (F r p q) = p ∧ F (F q r p) (F r p q) (F p q r) = q ∧
        F (F r p q) (F p q r) (F q r p) = r) := by
  sorry

end OMA.S_mo_404710
