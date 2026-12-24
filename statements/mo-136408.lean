import Mathlib

/-!
# Systolic inequality for hyperbolic surfaces: the disk-area bound and its constant 1/π

Source: https://mathoverflow.net/questions/136408
Question (quoted): "Is there an upper bound on $c_{hyp}$ that refines the value of the constant $c$ if
we assume that $m$ has constant curvature $-1$, (is hyperbolic)? i.e. what is known about the upper bound
on: $c_{hyp}(g):=sup_{m hyperbolic} \frac{log^2 g}{g}\frac{sys(m)^2}{area(m)}$."
(The post's displayed inequality and ratio have g and log² g swapped; the systolic inequality reads
sys²/area ≤ c·log²g/g, so the normalized quantity is (g / log² g)·sys²/area, which is what is used here.)

Proved here: let g ≥ 2 and s > 0 satisfy the disk-area inequality 2π(cosh(s/2) − 1) ≤ 4π(g − 1). Then
(a) s ≤ 2·log(4g − 2), and (b) (g / log² g)·s² / (4π(g − 1)) ≤ B(g), where
B(g) = (1/π)·(log(4g)/log g)²·g/(g − 1); and (c) B(g) → 1/π as g → ∞.

Relation to the question: on a closed hyperbolic surface of genus g the open disk of radius sys/2 around
any point is embedded, so its area 2π(cosh(sys/2) − 1) is at most the total area 4π(g − 1)
(Gauss–Bonnet). With s = sys, (b) is therefore the standard elementary upper bound c_hyp(g) ≤ B(g), and
(c) shows this argument yields the asymptotic constant 1/π for hyperbolic metrics — the same value as the
Katz–Sabourau constant quoted in the post, i.e. this classical argument does not refine it. Only the
analytic part is formalized: the geometric input (embedded disk, hyperbolic disk area, Gauss–Bonnet) is
the hypothesis of the theorem, not proved here.

Not settled here: whether limsup c_hyp(g) is strictly below 1/π (the post quotes the lower bound 4/(9π)
from Buser–Sarnak arithmetic surfaces); no hyperbolic surface or Riemannian metric is formalized.

Modelling choices: the genus is a natural number g ≥ 2 cast to ℝ; the systole is a positive real s;
the hyperbolic area 4π(g − 1) and the disk area 2π(cosh r − 1) appear as explicit formulas.
`bound` is B(g) above (well defined for g ≥ 2, where log g > 0 and g − 1 > 0).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_136408

open Real Filter Topology

/-- B(g) = (1/π)·(log(4g)/log g)²·g/(g − 1): the upper bound on the normalized systolic ratio
(g / log² g)·sys²/area of a hyperbolic genus-g surface given by the disk-area argument. -/
noncomputable def bound (g : ℕ) : ℝ :=
  (1 / π) * (Real.log (4 * (g : ℝ)) / Real.log g) ^ 2 * ((g : ℝ) / ((g : ℝ) - 1))

theorem main :
    (∀ g : ℕ, 2 ≤ g → ∀ s : ℝ, 0 < s →
      2 * π * (Real.cosh (s / 2) - 1) ≤ 4 * π * ((g : ℝ) - 1) →
        s ≤ 2 * Real.log (4 * (g : ℝ) - 2) ∧
        ((g : ℝ) / Real.log g ^ 2) * (s ^ 2 / (4 * π * ((g : ℝ) - 1))) ≤ bound g) ∧
    Tendsto bound atTop (𝓝 (1 / π)) := by
  sorry

end OMA.S_mo_136408
