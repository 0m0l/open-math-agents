import Mathlib

/-!
# Detecting nonorientability
Source: https://mathoverflow.net/questions/378045

The question asks whether, for a nonorientable closed connected manifold,
the integral of a pulled-back Euclidean volume form on its nonvanishing locus
is nonzero for every orientation of that locus. The answer is no, even with
transverse zeros. A posted answer sketches a geometric deformation of a
Klein bottle projection. Here an explicit analytic map gives exact
cancellation by a half-period symmetry.

The Klein bottle is presented by the usual fundamental square, with deck
generators `twist` and `translate` acting on ℝ². A nowhere-zero continuous
coefficient of an orientation would be odd under the first generator and
even under the second. The statement verifies that no such coefficient
exists, and constructs a smooth map invariant under both generators.
`jac` is the coefficient of its pulled-back area form. Its regular
locus carries the orientation obtained from the one induced by that
form by multiplying by a locally constant sign invariant under both
generators. The signed area density in a fundamental rectangle is thus the
sign times the absolute Jacobian. The iterated integral of this density is
the oriented integral over the regular locus, since its density vanishes
at the excluded points and the edges have measure zero.

The cancellation here is exact by symmetry, so the example answers the
universal question (for maps with transverse zeros) but not the posted
answer's suggestion that the integral is nonzero for Baire-generic F.
-/

namespace OMA.S_mo_378045

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def twist (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 2 * Real.pi, -p.2)

noncomputable def translate (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + 2 * Real.pi)

noncomputable def jac (F : (ℝ × ℝ) → (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  let a := fderiv ℝ F p (1, 0)
  let b := fderiv ℝ F p (0, 1)
  a.1 * b.2 - a.2 * b.1

theorem main :
    (¬ ∃ a : (ℝ × ℝ) → ℝ, Continuous a ∧ (∀ p, a p ≠ 0) ∧
      (∀ p, a (twist p) = -a p) ∧ (∀ p, a (translate p) = a p)) ∧
    ∃ (F : (ℝ × ℝ) → (ℝ × ℝ)) (sign : (ℝ × ℝ) → ℝ),
      ContDiff ℝ ⊤ F ∧ (∀ p, F (twist p) = F p) ∧ (∀ p, F (translate p) = F p) ∧
      (∃ p, jac F p ≠ 0) ∧
      (∀ p, jac F p = 0 → fderiv ℝ (jac F) p ≠ 0) ∧
      (∀ p, sign (twist p) = sign p) ∧ (∀ p, sign (translate p) = sign p) ∧
      (∀ p, jac F p ≠ 0 → (sign p = 1 ∨ sign p = -1) ∧
        ∀ᶠ q in 𝓝 p, sign q = sign p) ∧
      (∀ x, IntervalIntegrable (fun y => sign (x, y) * |jac F (x, y)|)
        volume 0 (2 * Real.pi)) ∧
      IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..2 * Real.pi,
        sign (x, y) * |jac F (x, y)|) volume 0 (2 * Real.pi) ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        sign (x, y) * |jac F (x, y)|) = 0 := by
  sorry

end OMA.S_mo_378045
