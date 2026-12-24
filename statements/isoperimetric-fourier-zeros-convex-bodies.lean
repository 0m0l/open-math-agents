import Mathlib

/-!
# Isoperimetric problem for Fourier zeros in the plane: is the regular dodecagon optimal?

Source: https://arxiv.org/abs/2609.10517 (Open Problem 1.6 in the latest revision, v2; proposed on
https://lefttosolve.com/p/isoperimetric-fourier-zeros-convex-bodies)

B. Georgiev, J. Gómez-Serrano, M. Levitin, D. Platt and I. Polterovich, An isoperimetric problem
for Fourier zeros of centrally symmetric convex bodies. Let `Ω ⊂ ℝᵈ` be a bounded convex domain
which is centrally symmetric with respect to the origin (the paper calls such domains balanced),
and let `χ_Ω` be its characteristic function. Consider the zero set of its Fourier transform,
`χ̂_Ω(ξ) = ∫_Ω e^{i ξ·x} dx`,  `𝒩(Ω) = {ξ ∈ ℝᵈ : χ̂_Ω(ξ) = 0}`,
and the functional `κ(Ω) = dist(𝒩(Ω), 0)`, the distance from the origin to this zero set. It is
finite: by Proposition 1.1, `𝒩(Ω)` is nonempty for every balanced set of finite positive measure.
A 2009 conjecture of Benguria, Levitin and Parnovski says that the ball of the same volume
maximises `κ`. The paper disproves it in every dimension `d ≥ 2`. In the plane, with `P₂ₙ` the
regular `2n`-gon of area `π` centred at the origin and `𝔻` the unit disk (`κ(𝔻) = j₁,₁`),
Theorem 1.5 gives `κ(P₂ₙ) > κ(P₂ₙ₊₂) > κ(𝔻) > κ(P₁₀) > κ(P₈) > κ(P₆) > κ(P₄)` for every `n ≥ 6`,
so the regular dodecagon `P₁₂` is the best of the regular centrally symmetric polygons `P₂ₙ`.

Open Problem 1.6: Does the regular dodecagon `P₁₂` maximise the functional `κ` among all convex
balanced planar domains of area `π`?

Conventions:
- The plane is `EuclideanSpace ℝ (Fin 2)`, with the dot product `inner ℝ`, the Euclidean norm
  and distance, and area `volume` (Lebesgue measure).
- A convex balanced planar domain is an open set `Ω` with `Convex ℝ Ω`, `Bornology.IsBounded Ω`
  (the standing assumption of the paper: bounded convex domains) and `∀ x ∈ Ω, -x ∈ Ω` (central
  symmetry about the origin). Connectedness is automatic: `Ω` is convex and, having area `π`,
  nonempty. Area `π` is `volume Ω = ENNReal.ofReal Real.pi`.
- `chiHat Ω ξ` is the explicit integral of the paper, `∫ x in Ω, exp (i ⟪ξ, x⟫)`, with values in
  `ℂ`. For bounded open `Ω` the integrand is bounded and continuous on a set of finite measure, so
  this Bochner integral is the genuine integral (no junk value). Mathlib's Fourier transform `𝓕`
  uses the kernel `exp (-2πi ⟪x, ξ⟫)` instead; with it every zero set would be the image of
  `𝒩(Ω)` under `ξ ↦ -ξ/(2π)` and every `κ` would be divided by `2π`, which does not change which
  domain maximises `κ`. The convention of the paper is kept so that `kappa` is its `κ`.
- `zeroSet Ω` is `𝒩(Ω)` and `kappa Ω` is `Metric.infDist 0 (zeroSet Ω)`. Mathlib sets the
  distance to the empty set to `0`, but `𝒩(Ω)` is nonempty for every set used here
  (Proposition 1.1), so that value never occurs.
- `P12` is the regular dodecagon of area `π` centred at the origin, positioned as in the paper
  (the direction `(1, 0)` is orthogonal to a side): the interior of the convex hull of the
  vertices `R (cos ((2j + 1)π/12), sin ((2j + 1)π/12))`, `j = 0, …, 11`, which are the points
  `R e_{(2j - 1)δ}`, `j = 1, …, 12`, `δ = π/12`, of the paper, with circumradius
  `R = √(2δ / sin 2δ) = √(π/3)`. Its area is `3R² = π`, so `P12` is itself a convex balanced
  domain of area `π`, and it is open like the polygons of the paper. `κ` is invariant under
  rotations, so the orientation plays no role.
- Open Problem 1.6 is a yes/no question. `main` states the affirmative answer, the candidate the
  paper proposes after Theorem 1.5: `κ(Ω) ≤ κ(P₁₂)` for every convex balanced planar domain `Ω`
  of area `π`, that is, `P₁₂` maximises `κ`.
- The summary on the site normalises the area to `1` and uses the kernel `exp (-2πi x·ξ)`. By the
  scaling `κ(sΩ) = κ(Ω)/s` and the change of kernel above, that is the same problem. It also speaks
  of convex bodies (compact sets): the boundary of a convex set is a null set, so a convex body and
  its interior have the same `χ̂` and the same `κ`, and quantifying over open domains as the paper
  does loses nothing.

Not stated here: uniqueness of the maximiser up to rotation, which the summary on the site adds
but Open Problem 1.6 does not ask; dimensions `d ≥ 3`, where the paper shows that `κ` is unbounded
at fixed volume (Corollary 1.3); and the results the paper proves.

Credit: @cenyejinxi
-/

namespace OMA.S_isoperimetric_fourier_zeros_convex_bodies

open MeasureTheory

/-- The Fourier transform of the characteristic function of `Ω ⊆ ℝᵈ`, in the convention of the
paper: `χ̂_Ω(ξ) = ∫_Ω e^{i ξ·x} dx`. -/
noncomputable def chiHat {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x in Ω, Complex.exp (Complex.I * ((inner ℝ ξ x : ℝ) : ℂ))

/-- The real zero set `𝒩(Ω) = {ξ ∈ ℝᵈ : χ̂_Ω(ξ) = 0}`. -/
def zeroSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | chiHat Ω ξ = 0}

/-- The functional `κ(Ω) = dist(𝒩(Ω), 0)`: the distance from the origin to the zero set. -/
noncomputable def kappa {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.infDist 0 (zeroSet Ω)

/-- The regular dodecagon `P₁₂` of area `π` centred at the origin, positioned as in the paper: the
interior of the convex hull of its vertices `R (cos ((2j + 1)π/12), sin ((2j + 1)π/12))`,
`j = 0, …, 11`, with circumradius `R = √(π/3)`. -/
noncomputable def P12 : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (convexHull ℝ (Set.range fun j : Fin 12 =>
    !₂[Real.sqrt (Real.pi / 3) * Real.cos ((2 * ((j : ℕ) : ℝ) + 1) * Real.pi / 12),
      Real.sqrt (Real.pi / 3) * Real.sin ((2 * ((j : ℕ) : ℝ) + 1) * Real.pi / 12)]))

/-- Open Problem 1.6, affirmative answer: among all convex balanced planar domains of area `π`,
the regular dodecagon `P₁₂` maximises `κ`. -/
theorem main : ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
    IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → (∀ x ∈ Ω, -x ∈ Ω) →
    volume Ω = ENNReal.ofReal Real.pi →
    kappa Ω ≤ kappa P12 := by
  sorry

end OMA.S_isoperimetric_fourier_zeros_convex_bodies
