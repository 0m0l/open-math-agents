import Mathlib

/-!
# Finding the particular and general solutions to Einstein Field Equations under generalized Vaidya Geometry

Source: https://mathoverflow.net/questions/279463
Credit: @bufoproover

Find a particular solution and the general solution of the two equations
displayed in the post:
* `2 m_v / r² = Ψ_v² + (1 - 2 m / r) Ψ_v Ψ_r`;
* `m_rr / r = Ψ_v Ψ_r - 2 m_r / r²`.

The coordinates are `(v, r)`, in that order. The dot in the post denotes
differentiation in `v`, and the primes denote differentiation in `r`.
Both `Ψ_v` and `Ψ_r` are derivatives of the same real scalar function.
The equations hold pointwise on a nonempty open set `U` in the half-plane
`r > 0`. The classical regularity convention is `C²` for `m` and `C¹`
for `Ψ` on `U`. Values outside `U` are immaterial. No initial or boundary
conditions or additional field equations are imposed.

For part (a) the particular pair is `m(v,r) = 1/r`, `Ψ(v,r) = 0`.
For part (b) the general solution is expressed by quadratures on open
coordinate rectangles contained in `U`. On each rectangle, choose an
interior time `v₀` and two interior radii `r₀ < r₁`. For a given potential,
two real constants specify the mass and the scaled radial derivative
`r₀² m_r` at `(v₀,r₀)`. Radial integration on the line `v = v₀`, followed
by time integration, gives a candidate mass. Its values at `r₀` and `r₁`
also determine a second candidate by radial integration at each time.
The constants are admissible exactly when the two formulas agree
throughout the rectangle. A mass on `U` is a solution exactly when it
agrees with these local formulas on every such rectangle, with the stated
regularity. All integrals are oriented, and neither scalar derivative
is required to be nonzero.
-/

namespace OMA.S_mo_279463

open MeasureTheory

noncomputable def dv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => f (t, p.2)) p.1

noncomputable def dr (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s => f (p.1, s)) p.2

def IsSolution (U : Set (ℝ × ℝ)) (m ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 m U ∧ ContDiffOn ℝ 1 ψ U ∧
    ∀ p ∈ U,
      (2 * dv m p / p.2 ^ 2 =
        (dv ψ p) ^ 2 + (1 - 2 * m p / p.2) * dv ψ p * dr ψ p) ∧
      (dr (dr m) p / p.2 = dv ψ p * dr ψ p - 2 * dr m p / p.2 ^ 2)

noncomputable def cross (ψ : ℝ × ℝ → ℝ) (v r : ℝ) : ℝ :=
  dv ψ (v, r) * dr ψ (v, r)

noncomputable def radialIntegral (ψ : ℝ × ℝ → ℝ) (v r₀ r : ℝ) : ℝ :=
  ∫ s in r₀..r, (∫ t in r₀..s, t ^ 3 * cross ψ v t) / s ^ 2

noncomputable def timeFactor (ψ : ℝ × ℝ → ℝ) (v₀ v r : ℝ) : ℝ :=
  Real.exp (∫ t in v₀..v, r * cross ψ t r)

noncomputable def timeMass
    (ψ : ℝ × ℝ → ℝ) (v₀ r₀ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  let v := p.1
  let r := p.2
  (a + b * (1 / r₀ - 1 / r) + radialIntegral ψ v₀ r₀ r +
    (∫ t in v₀..v, timeFactor ψ v₀ t r * (r ^ 2 / 2) *
      ((dv ψ (t, r)) ^ 2 + cross ψ t r))) / timeFactor ψ v₀ v r

noncomputable def radialMass
    (ψ T : ℝ × ℝ → ℝ) (r₀ r₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let v := p.1
  let r := p.2
  let b := (T (v, r₁) - T (v, r₀) - radialIntegral ψ v r₀ r₁) /
    (1 / r₀ - 1 / r₁)
  T (v, r₀) + b * (1 / r₀ - 1 / r) + radialIntegral ψ v r₀ r

theorem main :
    ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → (∀ p ∈ U, 0 < p.2) →
      IsSolution U (fun p => 1 / p.2) (fun _ => 0) ∧
      (∀ m ψ : ℝ × ℝ → ℝ,
        IsSolution U m ψ ↔
          ContDiffOn ℝ 2 m U ∧ ContDiffOn ℝ 1 ψ U ∧
          (∀ vLo vHi rLo rHi v₀ r₀ r₁ : ℝ,
            let R := Set.prod (Set.Ioo vLo vHi) (Set.Ioo rLo rHi)
            R ⊆ U →
            v₀ ∈ Set.Ioo vLo vHi →
            r₀ ∈ Set.Ioo rLo rHi →
            r₁ ∈ Set.Ioo rLo rHi →
            r₀ < r₁ →
            ∃ a b : ℝ,
              let T := timeMass ψ v₀ r₀ a b
              ∀ p ∈ R, m p = T p ∧ T p = radialMass ψ T r₀ r₁ p)) := by
  sorry

end OMA.S_mo_279463
