import Mathlib

/-!
# An a priori bound in W^{1,p} does not control the interior L^{2(p-1)} norm by a boundary L^r norm

Source: https://mathoverflow.net/questions/401892

Answer: no. Take Ω the unit disk in the plane and p = 2, so that 2(p - 1) = 2 and the boundary
space W^{1-1/p,p} is H^{1/2} of the unit circle (Sobolev-Slobodeckij norm in the angle variable:
the chord between angles θ and α has length 2 |sin((θ - α)/2)|). There is a constant C such that
for every r ≥ 1 and every K there is a smooth function u on the plane satisfying the a priori
estimate ‖u‖_{H^1(Ω)}^2 ≤ C ‖u|_{∂Ω}‖_{H^{1/2}(∂Ω)}^2, and yet
‖u‖_{L^2(Ω)} > K ‖u|_{∂Ω}‖_{L^r(∂Ω)}.
-/

namespace OMA.S_mo_401892

/-- The open unit disk in the plane. -/
def unitDisk : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}

/-- The point of the unit circle at angle θ. -/
noncomputable def circlePoint (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The squared H^1 norm on the unit disk. -/
noncomputable def h1Sq (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in unitDisk, (u x ^ 2 + fderiv ℝ u x ((1 : ℝ), (0 : ℝ)) ^ 2 +
    fderiv ℝ u x ((0 : ℝ), (1 : ℝ)) ^ 2)

/-- The squared H^{1/2} (Sobolev-Slobodeckij) norm on the unit circle, in the angle variable. -/
noncomputable def hHalfSq (φ : ℝ → ℝ) : ℝ :=
  (∫ θ in Set.Icc 0 (2 * Real.pi), φ θ ^ 2) +
    ∫ θ in Set.Icc 0 (2 * Real.pi), ∫ α in Set.Icc 0 (2 * Real.pi),
      (φ θ - φ α) ^ 2 / (4 * Real.sin ((θ - α) / 2) ^ 2)

/-- The L^r norm on the unit circle (arc-length measure). -/
noncomputable def lrCircle (r : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ θ in Set.Icc 0 (2 * Real.pi), |φ θ| ^ r) ^ (1 / r)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ K : ℝ,
      ∃ u : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧
        h1Sq u ≤ C * hHalfSq (fun θ => u (circlePoint θ)) ∧
        K * lrCircle r (fun θ => u (circlePoint θ)) <
          (∫ x in unitDisk, u x ^ 2) ^ (1 / 2 : ℝ) := by
  sorry

end OMA.S_mo_401892
