import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Removing the logarithm for a definite one-sided fold
Source: https://mathoverflow.net/questions/252758

Here is a sufficient condition permitting support across the fold.
Take z=(w,u,v) with w in ℝ^(d-1), phase x·(w,u²+v²), amplitude
a(x)b(z) with smooth compact factors. The left projection has the
standard definite fold in the two transverse variables at u=v=0.
One may also use smooth separated coordinate changes with bounded
Jacobian factors. Finite sums follow by the triangle inequality.

Put y=(w,r), r=u²+v²≥0. Write ν for uniform probability on the
angle and μ for dy on this half-space. Then dz=π dμ dν. Let f(y,θ)
be the input in these coordinates, F=b f, A and B uniform bounds
for |a| and |b|. With kernel k(x,y)=exp(iλ x·y) the post's integral
is π times T below. The sole Fourier input is scaled Plancherel on
zero extensions with C=(2π)^d λ^(-d), allowing restriction in x.
We factor the operator through the angular average, prove its squared
estimate and derive the no-log bound. After restoring π and using
‖input‖²=π∫∫ |f|², the norm bound is √π A B √C.
For smooth compact data the integrability inputs are automatic.
The estimate then extends by density. No claim for general folds.
-/

open MeasureTheory
namespace OMA.S_mo_252758

noncomputable def T {X Y S : Type} [MeasurableSpace Y] [MeasurableSpace S]
    (μ : Measure Y) (ν : Measure S) (k : X → Y → ℂ) (a : X → ℂ)
    (F : Y → S → ℂ) (x : X) :=
  a x * ∫ y, ∫ s, k x y * F y s ∂ν ∂μ

theorem main : ∀ {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (ρ : Measure X) (μ : Measure Y) (ν : Measure S)
    [IsProbabilityMeasure ν] (k : X → Y → ℂ) (a : X → ℂ)
    (f F : Y → S → ℂ) (A B C : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ C →
    (∀ x, ‖a x‖ ≤ A) → (∀ y s, ‖F y s‖ ≤ B*‖f y s‖) →
    (∀ y, Integrable (F y) ν) → (∀ y, Integrable (fun s => ‖f y s‖^2) ν) →
    Integrable (fun y => ∫ s, ‖f y s‖^2 ∂ν) μ →
    (∀ g : Y → ℂ, Integrable g μ → Integrable (fun y => ‖g y‖^2) μ →
      Integrable (fun x => ‖∫ y, k x y*g y ∂μ‖^2) ρ ∧
      (∫ x, ‖∫ y, k x y*g y ∂μ‖^2 ∂ρ) ≤ C * ∫ y, ‖g y‖^2 ∂μ) →
    Integrable (fun y => ∫ s, F y s ∂ν) μ → Measurable (T μ ν k a F) →
    (∫ x, ‖T μ ν k a F x‖^2 ∂ρ) ≤ A^2*C*B^2 * ∫ y, ∫ s, ‖f y s‖^2 ∂ν ∂μ := by
  sorry

end OMA.S_mo_252758
