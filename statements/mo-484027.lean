import Mathlib

/-!
For the positive subcritical standing wave, use distance from its
symmetry center and write Q for its radial profile. Its radial equation
is the given semilinear elliptic equation in polar coordinates. The
positive tail limit established by Gidas, Ni and Nirenberg is input
data from the question. We compute its value by a single absolutely
convergent integral involving only Q, with a bound for finite-radius
quadrature. The last assertion records the change when measurements
along a ray use an origin displaced from the center.

Source: https://mathoverflow.net/questions/484027
Credit: @dzako.
-/

namespace OMA.S_mo_484027

noncomputable section

def tail (a : ℝ) (Q : ℝ → ℝ) (r : ℝ) := Real.exp r * r^a * Q r

def density (a p : ℝ) (Q : ℝ → ℝ) (r : ℝ) :=
  Real.sinh r * (r^a * (Q r)^(p-1) - a*(a-1)*r^(a-2)*Q r)

theorem main : ∀ (N : ℕ) (p μ : ℝ) (Q V : ℝ → ℝ), 2 ≤ N → 2 < p →
    (N = 2 ∨ p < 2*(N:ℝ)/((N:ℝ)-2)) → 0 < μ →
    (∀ r ≥ 0, 0 < Q r) → ContinuousOn Q (Set.Ici 0) → ContinuousOn V (Set.Ici 0) →
    (∀ r > 0, HasDerivAt Q (V r) r ∧
      HasDerivAt V (Q r-(Q r)^(p-1)-((N:ℝ)-1)/r*V r) r) →
    let a := ((N:ℝ)-1)/2
    Filter.Tendsto (tail a Q) Filter.atTop (nhds μ) →
    MeasureTheory.IntegrableOn (density a p Q) (Set.Ioi 0) ∧
    μ = ∫ s in Set.Ioi (0:ℝ), density a p Q s ∧
    (∃ B : ℝ, 0 < B ∧ ∀ r ≥ 1, tail a Q r ≤ B) ∧
    (∀ B R : ℝ, 0 < B → 1 ≤ R → (∀ r ≥ R, tail a Q r ≤ B) →
      |μ - ∫ s in (0:ℝ)..R, density a p Q s| ≤
        B/2 * (B^(p-2)*Real.exp (-(p-2)*R)/(p-2) + |a*(a-1)|/R)) ∧
    (∀ s : ℝ, Filter.Tendsto (fun r : ℝ ↦ Real.exp r*r^a*Q |r-s|)
      Filter.atTop (nhds (Real.exp s*μ))) := by
  sorry

end

end OMA.S_mo_484027
