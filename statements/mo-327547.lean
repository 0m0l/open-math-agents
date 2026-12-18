import Mathlib.Tactic.Ring

namespace OMA.S_mo_327547

/-- Weierstrass invariant `c_4 = -48 A` of a short Weierstrass cubic `y^2 = x^3 + A x + B`. -/
def weierC4 (A : Int) : Int := -48 * A

/-- Weierstrass invariant `c_6 = -864 B` of a short Weierstrass cubic `y^2 = x^3 + A x + B`. -/
def weierC6 (B : Int) : Int := -864 * B

/-- Discriminant `Δ = -16 (4 A^3 + 27 B^2)` of a short Weierstrass cubic `y^2 = x^3 + A x + B`. -/
def weierDelta (A B : Int) : Int := -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- The `m`-series `[m]_{G_a}(x)` of the additive formal group law `F(x, y) = x + y`
    associated to the smooth locus of a cuspidal cubic `y^2 = x^3`. -/
def gaSeries : Nat → Int → Int
  | 0, _ => 0
  | m + 1, x => gaSeries m x + x

/-- The `m`-series `[m]_{G_m}(x)` of the multiplicative formal group law
    `F(x, y) = x + y + x y` associated to the smooth locus of a nodal cubic. -/
def gmSeries : Nat → Int → Int
  | 0, _ => 0
  | m + 1, x => gmSeries m x + x + gmSeries m x * x

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Coefficient of `x^d` in the `p`-series `[p]_{G_a}(x) = p x` of the additive
    formal group law at a cuspidal cubic. -/
def gaPSeriesCoeff (p d : Nat) : Int :=
  if d = 1 then (p : Int) else 0

/-- Coefficient of `x^d` in the `p`-series `[p]_{G_m}(x) = (1 + x)^p - 1` of the
    multiplicative formal group law at a nodal cubic. -/
def gmPSeriesCoeff (p d : Nat) : Int :=
  if d = 0 then 0 else (binom p d : Int)

/-- Finite-height criterion at `p`: a formal group `p`-series has finite height at `p`
    (required for Landweber-exact even-periodic cohomology theories such as TMF/Tmf)
    iff some `v_k`-coefficient at degree `p^k` (`k ≥ 1`) is not divisible by `p`. -/
def HasFiniteHeightAt (p : Nat) (coeff : Nat → Int) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ ¬ ((p : Int) ∣ coeff (p ^ k))

/-- MathOverflow 327547 (Obstruction to extending the TMF/Tmf sheaf to cuspidal curves):
    1. On the Weierstrass moduli of cubics `y^2 = x^3 + A x + B`, the discriminant
       satisfies `1728 Δ = c_4^3 - c_6^2`, and the cuspidal locus `A = B = 0` is
       precisely `c_4 = c_6 = 0` (equivalently `c_4 = Δ = 0`).
    2. The formal group `m`-series at the cusp (`G_a`) and node (`G_m`) satisfy
       `[m]_{G_a}(x) = m x` and `1 + [m]_{G_m}(x) = (1 + x)^m`.
    3. For every `p ≥ 2`, the multiplicative formal group at a nodal cubic has
       finite height (`1`), whereas the additive formal group at a cuspidal cubic
       has infinite height (every `p`-series coefficient vanishes mod `p`), blocking
       any Landweber-exact even-periodic extension of the Tmf sheaf across the cusp. -/
theorem main :
    (∀ A B : Int,
      1728 * weierDelta A B = weierC4 A ^ 3 - weierC6 B ^ 2 ∧
      ((weierC4 A = 0 ∧ weierC6 B = 0) ↔ (A = 0 ∧ B = 0)) ∧
      ((weierC4 A = 0 ∧ weierDelta A B = 0) ↔ (A = 0 ∧ B = 0))) ∧
    (∀ (m : Nat) (x : Int),
      gaSeries m x = (m : Int) * x ∧
      1 + gmSeries m x = (1 + x) ^ m) ∧
    (∀ p : Nat, 2 ≤ p →
      HasFiniteHeightAt p (gmPSeriesCoeff p) ∧
      ¬ HasFiniteHeightAt p (gaPSeriesCoeff p)) := by
  sorry

end OMA.S_mo_327547
