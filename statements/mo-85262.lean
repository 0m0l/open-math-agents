import Mathlib

/-!
MathOverflow 85262
Source: https://mathoverflow.net/questions/85262/degenerating-surface-ii
Credit: @asieke
-/

/-!
Conventions. `main` is the bare question, with these readings: arbitrary (not necessarily conformal)
parametrizations; convergence in `C²` on the closed disc, which is stronger than `C²_loc` on the open
disc; curvature of the boundary as a curve in three-space, not geodesic curvature; no condition that
the boundary curve be embedded. None of the other readings changes the answer: `solution_conformal` in
the proof file gives one sequence that satisfies all of them at once. Its header lists the exact extra
conclusions.
-/

namespace OMA.S_mo_85262

open Filter Topology Asymptotics

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed unit disc, the parameter domain. -/
def disc : Set ℂ := Metric.closedBall 0 1

/-- The cross product on Euclidean three-space. -/
noncomputable def cross (u v : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

/-- First partial derivative in the direction `v`, up to the boundary. -/
noncomputable def d1 (f : ℂ → E3) (v z : ℂ) : E3 := fderivWithin ℝ f disc z v

/-- Second partial derivative in the directions `v`, `w`, up to the boundary. -/
noncomputable def d2 (f : ℂ → E3) (v w z : ℂ) : E3 :=
  iteratedFDerivWithin ℝ 2 f disc z ![v, w]

/-- The unit normal of a parametrized surface. -/
noncomputable def unitNormal (f : ℂ → E3) (z : ℂ) : E3 :=
  ‖cross (d1 f 1 z) (d1 f Complex.I z)‖⁻¹ • cross (d1 f 1 z) (d1 f Complex.I z)

/-- Mean curvature, half the trace of the second fundamental form with respect to
the first one, in an arbitrary (not necessarily conformal) parametrization. -/
noncomputable def meanCurvature (f : ℂ → E3) (z : ℂ) : ℝ :=
  (inner ℝ (d1 f 1 z) (d1 f 1 z) * inner ℝ (d2 f Complex.I Complex.I z) (unitNormal f z)
    - 2 * inner ℝ (d1 f 1 z) (d1 f Complex.I z) * inner ℝ (d2 f 1 Complex.I z) (unitNormal f z)
    + inner ℝ (d1 f Complex.I z) (d1 f Complex.I z) * inner ℝ (d2 f 1 1 z) (unitNormal f z)) /
  (2 * (inner ℝ (d1 f 1 z) (d1 f 1 z) * inner ℝ (d1 f Complex.I z) (d1 f Complex.I z)
    - inner ℝ (d1 f 1 z) (d1 f Complex.I z) ^ 2))

/-- The differential has rank two at `z`. -/
def ImmersedAt (f : ℂ → E3) (z : ℂ) : Prop :=
  Function.Injective (fderivWithin ℝ f disc z)

/-- An immersion of the closed disc, `C²` up to the boundary. The source names no regularity class
other than `C²`, and two derivatives are what mean curvature and boundary curvature need. -/
def IsImmersion (f : ℂ → E3) : Prop := ContDiffOn ℝ 2 f disc ∧ ∀ z ∈ disc, ImmersedAt f z

/-- `p` is a branch point of `g` (the usual local condition): in a local `C¹` coordinate `φ`
centred at `p`, the map is `g p + L (φ ^ m)` with `m ≥ 2` and `L` linear of rank two, up to an
error `o(‖z - p‖ ^ m)`, and its first derivative agrees with that of this model up to
`o(‖z - p‖ ^ (m - 1))`. So to leading order `g` covers a plane like `w ↦ w ^ m`. It follows that
the differential vanishes at `p` and has rank two at all other points near `p`: the branch point
is genuine and isolated. The source's example `z ↦ z ^ (2 * k + 1)`, `k ≥ 1`, is the case
`m = 2 * k + 1`, `φ = id`, without error terms. Limits are taken within the closed disc, which
matters only if `p` is on the boundary. -/
def IsBranchPoint (g : ℂ → E3) (p : ℂ) : Prop :=
  p ∈ disc ∧
  ∃ m : ℕ, 2 ≤ m ∧ ∃ L : ℂ →L[ℝ] E3, Function.Injective L ∧
  ∃ φ : OpenPartialHomeomorph ℂ ℂ, p ∈ φ.source ∧ φ p = 0 ∧
    ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
    (fun z => g z - g p - L (φ z ^ m)) =o[𝓝[disc] p] (fun z => ‖z - p‖ ^ m) ∧
    (fun z => fderivWithin ℝ g disc z - L.comp (fderiv ℝ (fun w => φ w ^ m) z))
      =o[𝓝[disc] p] (fun z => ‖z - p‖ ^ (m - 1))

/-- A branched immersion of the closed disc, `C²` up to the boundary, that really is branched:
every point is an immersed point or a branch point, and there is a branch point in the open disc,
as in the source's example. Nothing else is required of `g`. -/
def IsGenuinelyBranchedImmersion (g : ℂ → E3) : Prop :=
  ContDiffOn ℝ 2 g disc ∧ (∀ z ∈ disc, ImmersedAt g z ∨ IsBranchPoint g z) ∧
    ∃ p ∈ Metric.ball (0 : ℂ) 1, IsBranchPoint g p

/-- Convergence in the `C²` topology on the closed disc. -/
def TendstoC2 (f : ℕ → ℂ → E3) (g : ℂ → E3) : Prop :=
  ∀ k ≤ 2, TendstoUniformlyOn (fun n z => iteratedFDerivWithin ℝ k (f n) disc z)
    (fun z => iteratedFDerivWithin ℝ k g disc z) atTop disc

/-- The boundary curve in three-space. -/
noncomputable def boundaryCurve (f : ℂ → E3) (θ : ℝ) : E3 := f (circleMap 0 1 θ)

/-- The integral of the curvature in three-space of the boundary curve with respect to arc
length: `κ = ‖γ' × γ''‖ / ‖γ'‖ ^ 3` and `dσ = ‖γ'‖ dθ`. This is the extrinsic curvature of the
curve, not its geodesic curvature in the surface, as the asker explains in a comment. For the
source's example `z ↦ z ^ (2 * k + 1)` it is `2π(2k + 1)`, the value given in that comment. -/
noncomputable def boundaryTotalCurvature (f : ℂ → E3) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖cross (deriv (boundaryCurve f) θ) (deriv (deriv (boundaryCurve f)) θ)‖ /
      ‖deriv (boundaryCurve f) θ‖ ^ 3 * ‖deriv (boundaryCurve f) θ‖

/-- There are `C²` immersions `f n` of the closed disc in three-space, each of constant nonzero
mean curvature `H n` and each with boundary curve of total curvature (in three-space) below `4π`,
that converge in the `C²` topology to a branched immersion `g` with a branch point. The curvature
condition is imposed on every surface `f n`, as in the source, and not on the limit `g`.
Conformality and embeddedness are not part of the source's condition and are not mentioned here. The
proof file shows more for the same sequence: the maps are conformal immersions, except at the branch
points of `g`, where the leading map is conformal too, and all the boundary curves are embedded. -/
theorem main :
    ∃ (f : ℕ → ℂ → E3) (H : ℕ → ℝ) (g : ℂ → E3),
      (∀ n, IsImmersion (f n)) ∧
      (∀ n, H n ≠ 0 ∧ ∀ z ∈ disc, meanCurvature (f n) z = H n) ∧
      IsGenuinelyBranchedImmersion g ∧
      TendstoC2 f g ∧
      (∀ n, boundaryTotalCurvature (f n) < 4 * Real.pi) := by
  sorry

end OMA.S_mo_85262
