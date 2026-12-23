import Mathlib

/-!
Source [MathOverflow 375398](https://mathoverflow.net/questions/375398).

This formalization answers the specific question for the first contour integral, `I_N`,
with unit circles about the origin. An exact identity for `I_{3m}` groups the variables
into three blocks of size `m`. The Fourier integral for the equal-degree coefficient
then involves only two relative angles. Its phase has a nondegenerate saddle point at
the origin, and the resulting two-dimensional Gaussian limit determines Stirling's
constant for the full sequence.
-/

open Complex Filter Finset MeasureTheory Set
open scoped Real Interval ENNReal Topology

namespace OMA.S_mo_375398

noncomputable def angular : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Ioc 0 (2 * Real.pi))

noncomputable def moment (n : ℕ) (r : ℝ) (c : ℂ) : ℂ :=
  ∫ t, exp (c * circleMap 0 r t) / circleMap 0 r t ^ n ∂angular

noncomputable def q (t : ℝ) : ℂ := circleMap 0 1 t

noncomputable def contour (n : ℕ) : ℂ :=
  ∫ w : Fin n → ℝ, (∑ j, q (w j)) ^ n * ∏ j, (q (w j))⁻¹
    ∂(Measure.pi fun _ => angular)

noncomputable def stirlingTerm (m : ℕ) : ℝ :=
  Real.sqrt (2*Real.pi*m) * ((m : ℝ) / Real.exp 1)^m

noncomputable def iteratedCircle : (n : ℕ) → ((Fin n → ℂ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | n+1, f =>
    (2 * (Real.pi : ℂ) * I)⁻¹ •
      ∮ z in C(0,1), z⁻¹ • (z⁻¹ * iteratedCircle n (fun w => f (Fin.cons z w)))

noncomputable def balanceKernel (m : ℕ) (u v : ℝ) : ℂ :=
  ((q u + q v + 1) / 3) ^ (3*m) / (q u * q v)^m

noncomputable def balanced (m : ℕ) : ℂ :=
  ∫ v, ∫ u, balanceKernel m u v ∂angular ∂angular

theorem main :
    (∀ m : ℕ, iteratedCircle (3*m) (fun w => (∑ j, w j)^(3*m)) =
      (3 : ℂ)^(3*m) * balanced m * (iteratedCircle m (fun w => (∑ j, w j)^m))^3) ∧
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℂ) * balanced (n+1)) atTop
      (𝓝 ((Real.sqrt 3 / (2*Real.pi) : ℝ) : ℂ)) ∧
    Tendsto (fun n : ℕ => iteratedCircle n (fun w => (∑ j, w j)^n) /
      (stirlingTerm n : ℂ)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_375398
