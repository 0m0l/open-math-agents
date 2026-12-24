import Mathlib

/-!
# Seeking a Weyl tube formula for Whitney stratified spaces

Source: https://mathoverflow.net/questions/414836

Question. Weyl's tube formula: for a compact smooth submanifold `X` of `ℝ^n`, for all sufficiently
small `t > 0` the volume `V(X; t)` of the radius-`t` tube around `X` is a polynomial
`∑_{i=0}^n λ_i t^i` in `t`. (1) Is there a Weyl-type tube formula for compact Whitney stratified
subsets `X ⊂ ℝ^n`? (2) Failing this, can one at least get good bounds on the tube volume in terms
of the curvature measures of the strata?

Reading. (1) Every Weyl-type tube formula includes the statement that, for all sufficiently small
`t > 0`, the tube volume `vol {y : dist(y, X) < t}` is a polynomial in `t` of degree at most `n`.
The first conjunct of `main` says that this fails for some compact Whitney stratified set.
(2) The second conjunct is the curvature bound: for a compact `X` with a Whitney stratification
into strata `S_i` of dimensions `d_i`, and every radius `t > 0`,
`vol (tube_t X) ≤ ∑_i ∫_{p ∈ S_i} ∫_{ν ∈ N_p S_i, |ν| < t} |det (I - A_ν(p))| dν dH^{d_i}(p)`,
where `N_p S_i` is the normal space, `A_ν(p)` the shape operator of `S_i` at `p` in the normal
direction `ν`, `H^{d_i}` the `d_i`-dimensional (Euclidean normalised) Hausdorff measure, and `dν`
the `(n - d_i)`-dimensional Lebesgue measure of the normal space. The inner integrals are exactly
the (unsigned) curvature measures of the strata (point strata contribute `ω_n t^n`, open strata
their volume). It is stated in `ℝ≥0∞`, since the curvature integrals may be infinite.

Definitions.
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)` with its Lebesgue measure `volume`; the tube of radius `t`
  is `Metric.thickening t X`.
* A set `S` is an embedded `C^∞` submanifold of dimension `d` if near each of its points it is the
  zero set of a `C^∞` submersion to `ℝ^m` with `d + m = n`.
* The tangent space of a stratum `S` at `p` is the span of the tangent cone `tangentConeAt ℝ S p`
  (for a `C^1` submanifold the cone is already the tangent space); the normal space is its
  orthogonal complement.
* The shape operator `A_ν(p)` is the self-adjoint endomorphism of the tangent space with
  `⟨A_ν u, u⟩ = ⟨ν, γ''(0)⟩` for every `C^2` curve `γ` in `S` with `γ(0) = p`, `γ'(0) = u`
  (that is, `⟨A_ν u, w⟩ = ⟨II(u, w), ν⟩` for the second fundamental form `II`).
* A Whitney stratification of `X` is a finite partition of `X` into embedded `C^∞` submanifolds
  (strata) satisfying the frontier condition and Whitney's conditions (a) and (b) for every pair
  of distinct strata `S_i`, `S_j` at every point `y ∈ S_j ∩ closure S_i`, in the usual `ε`-`δ`
  form.
-/

namespace OMA.S_mo_414836

open MeasureTheory

/-- Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `S` is an embedded `C^∞` submanifold of `ℝ^n` of dimension `d`: locally the zero set of a
`C^∞` submersion `f : ℝ^n → ℝ^m` with `d + m = n`. -/
def IsSmoothSubmanifold (n d : ℕ) (S : Set (E n)) : Prop :=
  ∀ x ∈ S, ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧
    ∃ (m : ℕ) (f : E n → EuclideanSpace ℝ (Fin m)), d + m = n ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧
      (∀ y ∈ U, Function.Surjective (fderiv ℝ f y)) ∧
      S ∩ U = {y | y ∈ U ∧ f y = 0}

/-- Whitney's condition (a) for the pair of strata `(Sa, Sb)` at `y ∈ Sb`. -/
def WhitneyA {n : ℕ} (Sa Sb : Set (E n)) (y : E n) : Prop :=
  ∀ v ∈ tangentConeAt ℝ Sb y, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Sa, dist x y < δ →
    ∃ w ∈ tangentConeAt ℝ Sa x, ‖v - w‖ < ε

/-- Whitney's condition (b) for the pair of strata `(Sa, Sb)` at `y ∈ Sb`. -/
def WhitneyB {n : ℕ} (Sa Sb : Set (E n)) (y : E n) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Sa, ∀ z ∈ Sb, x ≠ z → dist x y < δ → dist z y < δ →
    ∃ w ∈ tangentConeAt ℝ Sa x, ‖(x - z) - w‖ < ε * ‖x - z‖

/-- The strata `S i` (of dimensions `dim i`) form a Whitney stratification of `X`. -/
def IsWhitneyStratification (n : ℕ) (X : Set (E n)) (k : ℕ) (S : Fin k → Set (E n))
    (dim : Fin k → ℕ) : Prop :=
  (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
  (⋃ i, S i) = X ∧
  (∀ i, IsSmoothSubmanifold n (dim i) (S i)) ∧
  (∀ i j, (closure (S i) ∩ S j).Nonempty → S j ⊆ closure (S i)) ∧
  (∀ i j, i ≠ j → ∀ y ∈ S j, y ∈ closure (S i) →
    WhitneyA (S i) (S j) y ∧ WhitneyB (S i) (S j) y)

/-- `X ⊂ ℝ^n` admits a Whitney stratification with finitely many strata. -/
def IsWhitneyStratified (n : ℕ) (X : Set (E n)) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Set (E n)) (dim : Fin k → ℕ), IsWhitneyStratification n X k S dim

/-- Tangent space of `S` at `p`. -/
def tangentSpace {n : ℕ} (S : Set (E n)) (p : E n) : Submodule ℝ (E n) :=
  Submodule.span ℝ (tangentConeAt ℝ S p)

/-- Normal space of `S` at `p`. -/
noncomputable def normalSpace {n : ℕ} (S : Set (E n)) (p : E n) : Submodule ℝ (E n) :=
  (tangentSpace S p)ᗮ

/-- `A` is the shape operator of `S` at `p` in the normal direction `ν`. -/
def IsShapeOperator {n : ℕ} (S : Set (E n)) (p ν : E n)
    (A : tangentSpace S p →ₗ[ℝ] tangentSpace S p) : Prop :=
  (∀ u w : tangentSpace S p, inner ℝ (A u : E n) (w : E n) = inner ℝ (u : E n) (A w : E n)) ∧
  ∀ (u : tangentSpace S p) (γ : ℝ → E n), ContDiff ℝ 2 γ → (∀ s, γ s ∈ S) → γ 0 = p →
    deriv γ 0 = u → inner ℝ (A u : E n) (u : E n) = inner ℝ ν (deriv (deriv γ) 0)

/-- The curvature integral of the stratum `S` (of dimension `d`) bounding its contribution to
the radius-`t` tube: `∫_{p ∈ S} ∫_{ν ∈ N_p S, |ν| < t} |det (I - A_ν(p))| dν dH^d(p)`. -/
noncomputable def curvatureTubeIntegral {n : ℕ} (d : ℕ) (S : Set (E n))
    (A : ∀ p _ : E n, tangentSpace S p →ₗ[ℝ] tangentSpace S p) (t : ℝ) : ENNReal :=
  ∫⁻ p in S, (∫⁻ ν in ((normalSpace S p : Set (E n)) ∩ Metric.ball 0 t),
    ENNReal.ofReal |LinearMap.det (LinearMap.id - A p ν)| ∂μHE[n - d]) ∂μHE[d]

/-- (1) No Weyl-type (polynomial) tube formula holds for all compact Whitney stratified sets;
(2) the tube volume is bounded by the curvature integrals of the strata. -/
theorem main :
    (¬ ∀ (n : ℕ) (X : Set (E n)), IsCompact X → IsWhitneyStratified n X →
      ∃ ε > (0 : ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) ε, (volume (Metric.thickening t X)).toReal = p.eval t) ∧
    (∀ (n : ℕ) (X : Set (E n)) (k : ℕ) (S : Fin k → Set (E n)) (dim : Fin k → ℕ),
      IsCompact X → IsWhitneyStratification n X k S dim →
      ∀ A : ∀ (i : Fin k) (p ν : E n), tangentSpace (S i) p →ₗ[ℝ] tangentSpace (S i) p,
      (∀ i, ∀ p ∈ S i, ∀ ν ∈ normalSpace (S i) p, IsShapeOperator (S i) p ν (A i p ν)) →
      ∀ t > (0 : ℝ), volume (Metric.thickening t X) ≤
        ∑ i, curvatureTubeIntegral (dim i) (S i) (A i) t) := by
  sorry

end OMA.S_mo_414836
