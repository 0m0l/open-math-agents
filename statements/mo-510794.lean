import Mathlib

/-!
# Number of solutions to the Plateau problem for CMC surfaces

Source: https://mathoverflow.net/questions/510794/number-of-solutions-to-the-plateau-problem-for-cmc-surfaces
Author: Dorian (CC BY-SA 4.0)

Question: Given an immersed curve `γ : S¹ → S² ⊂ ℝ³` and a real number `H > 0`, suppose there
exists at least one immersed disk `u : D² → ℝ³` of constant mean curvature `H` with boundary
`u(S¹) = γ(S¹)`. Must there always exist another geometrically distinct immersed constant mean
curvature `H` disk with the same boundary image `γ(S¹)`?

Conventions:
* `D²` is `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` and `S¹` is its boundary sphere
  `Metric.sphere (0 : E2) 1`; `S²` is `Metric.sphere (0 : E3) 1`.
* An immersed curve `γ : S¹ → S²` is represented as a `1`-periodic smooth map `γ : ℝ → E3`
  taking values in `S²` with `deriv γ t ≠ 0` everywhere (not required to be injective).
* An immersed disk `u : D² → ℝ³` is a map extending smoothly to an open neighborhood of `D²`
  whose differential `fderiv ℝ u p` is injective at every `p ∈ D²` (so `u₀, u₁` are linearly
  independent and `E G - F² > 0`).
* Constant mean curvature `H` is expressed using the classical first and second fundamental forms:
  `|(E N - 2 F M + G L) / (2 (E G - F²))| = H` everywhere on `D²`. Taking the absolute value makes
  the condition independent of the orientation of the normal `ν = (u₀ × u₁) / √(E G - F²)`.
  On the unit round sphere `S²`, this yields `H = 1`.
* "Another solution" means a second immersed CMC-`H` disk `u₂` with `u₁ '' D² ≠ u₂ '' D²` (so
  mere reparametrizations of `u₁` do not count).
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_510794

open scoped ContDiff RealInnerProductSpace

/-- Domain plane `ℝ²` containing the closed unit disk `D²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Ambient Euclidean space `ℝ³` containing the unit sphere `S²`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed unit disk `D² ⊂ ℝ²`. -/
def D2 : Set E2 := Metric.closedBall 0 1

/-- The boundary circle `S¹ = ∂D²`. -/
def S1 : Set E2 := Metric.sphere 0 1

/-- The unit sphere `S² ⊂ ℝ³`. -/
def S2 : Set E3 := Metric.sphere 0 1

/-- Cross product in `ℝ³`. -/
noncomputable def cross3 (a b : E3) : E3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Coordinate partial derivative `∂_j u(p)` of a map `u : ℝ² → ℝ³`. -/
noncomputable def pderiv2 (j : Fin 2) (u : E2 → E3) (p : E2) : E3 :=
  fderiv ℝ u p (EuclideanSpace.single j 1)

/-- Unsigned mean curvature `|(E N - 2 F M + G L) / (2 (E G - F²))|` of an immersion `u : ℝ² → ℝ³`. -/
noncomputable def absMeanCurv (u : E2 → E3) (p : E2) : ℝ :=
  let u0 := pderiv2 0 u p
  let u1 := pderiv2 1 u p
  let u00 := pderiv2 0 (pderiv2 0 u) p
  let u01 := pderiv2 0 (pderiv2 1 u) p
  let u11 := pderiv2 1 (pderiv2 1 u) p
  let E := inner ℝ u0 u0
  let F := inner ℝ u0 u1
  let G := inner ℝ u1 u1
  let det1 := E * G - F ^ 2
  let ν := (1 / Real.sqrt det1) • cross3 u0 u1
  let L := inner ℝ u00 ν
  let M := inner ℝ u01 ν
  let N := inner ℝ u11 ν
  |(E * N - 2 * F * M + G * L) / (2 * det1)|

/-- `γ` represents a smooth immersed curve `S¹ = ℝ/ℤ → S² ⊂ ℝ³`. -/
def IsImmersedSphereCurve (γ : ℝ → E3) : Prop :=
  ContDiff ℝ ∞ γ ∧
  (∀ t : ℝ, γ (t + 1) = γ t) ∧
  (∀ t : ℝ, γ t ∈ S2) ∧
  (∀ t : ℝ, deriv γ t ≠ 0)

/-- `u` represents a smooth immersed CMC-`H` disk `D² → ℝ³` with boundary image `Set.range γ`. -/
def IsCMCDisk (H : ℝ) (γ : ℝ → E3) (u : E2 → E3) : Prop :=
  (∃ U : Set E2, IsOpen U ∧ D2 ⊆ U ∧ ContDiffOn ℝ ∞ u U) ∧
  (∀ p ∈ D2, Function.Injective (fderiv ℝ u p)) ∧
  (∀ p ∈ D2, absMeanCurv u p = H) ∧
  u '' S1 = Set.range γ

theorem main :
    ∀ (H : ℝ) (γ : ℝ → E3) (u₁ : E2 → E3),
      0 < H →
      IsImmersedSphereCurve γ →
      IsCMCDisk H γ u₁ →
      ∃ u₂ : E2 → E3, IsCMCDisk H γ u₂ ∧ u₁ '' D2 ≠ u₂ '' D2 := by
  sorry

end OMA.S_mo_510794
