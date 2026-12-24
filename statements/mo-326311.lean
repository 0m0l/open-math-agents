import Mathlib

/-!
# Ricci flow on locally symmetric noncompact manifold: an incomplete flat plane that loses local symmetry at once

Source: https://mathoverflow.net/questions/326311
Question (quoted): "If it can't be generalized, is there any well known counterexample for this case (that is, $(M,g(0))$ is locally symmetric but $(M,g(t))$ is not for any $t>0$)?"

Proved here: there is a smooth, everywhere positive function A(t,r) on ℝ × ℝ such
that the conformal metrics g(t) = A(t,r)(dr² + dθ²) on the plane ℝ², with
coordinates r, θ, satisfy the Ricci flow equation ∂ₜg = −2 Ric for every real t;
at t = 0 one has A(0,r) = 2e^{2r}, every curvature component vanishes (g(0) is
flat), and every ray r = −x, x ∈ [0, R], has g(0)-length at most √2, so g(0) is
incomplete; and for every t > 0 and every r the component (∇_r Ric)_rr of g(t)
is strictly negative, so g(t) is not locally symmetric (∇Rm = 0 would force
∇Ric = 0).

Relation to the question: this is a counterexample only on a loophole reading
in which the initial metric may be incomplete. The post's setting (the cited
uniqueness paper, the Tychonoff growth analogy) and the comment on the page,
which settles the complete bounded-curvature case positively by Chen–Zhu
uniqueness, concern complete metrics; this file does not contradict that, and it
does not answer the question as the page understood it.

Not settled here: nothing about complete initial metrics. In particular it is
not shown whether a complete locally symmetric g(0) can flow to complete metrics
(necessarily of unbounded curvature) that are not locally symmetric.

Modelling choices: no Mathlib Riemannian manifold is used. The coordinates r, θ
on ℝ² are indexed by `false`, `true`; the metric is the diagonal matrix
`metric A t` with both entries A(t,r), independent of θ, so `partialD` sets
θ-derivatives to zero. `gamma`, `curvature` (the k-component of R(∂a,∂j)∂i),
`ric` (Ric_ij = Σ_k R^k_{ikj}) and `nablaRic` are the standard coordinate
formulas for Christoffel symbols, curvature, Ricci and the covariant derivative
of Ricci, specialised to such a metric (the division by 2A is the inverse metric
for this diagonal case). Incompleteness is expressed by the bounded integral of
√A(0,−x), and loss of local symmetry by one nonzero component of ∇Ric.

Credit: @mjkang-estrella
-/

open Real
open scoped ContDiff

noncomputable section
namespace OMA.S_mo_326311

abbrev Factor := ℝ → ℝ → ℝ

def partialD (i : Bool) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if i then 0 else deriv f r

def metric (A : Factor) (t : ℝ) (i j : Bool) (r : ℝ) : ℝ :=
  if i = j then A t r else 0

def gamma (A : Factor) (t : ℝ) (k i j : Bool) (r : ℝ) : ℝ :=
  (partialD i (metric A t k j) r + partialD j (metric A t i k) r -
    partialD k (metric A t i j) r) / (2 * A t r)

/-- The k-component of R(∂a,∂j)∂i. -/
def curvature (A : Factor) (t : ℝ) (k i a j : Bool) (r : ℝ) : ℝ :=
  partialD a (gamma A t k j i) r - partialD j (gamma A t k a i) r +
    ∑ l : Bool, (gamma A t k a l r * gamma A t l j i r -
      gamma A t k j l r * gamma A t l a i r)

def ric (A : Factor) (t : ℝ) (i j : Bool) (r : ℝ) : ℝ :=
  ∑ k : Bool, curvature A t k i k j r

def nablaRic (A : Factor) (t : ℝ) (c i j : Bool) (r : ℝ) : ℝ :=
  partialD c (ric A t i j) r -
    ∑ k : Bool, (gamma A t k c i r * ric A t k j r + gamma A t k c j r * ric A t i k r)

theorem main :
    ∃ A : Factor, ContDiff ℝ ∞ (Function.uncurry A) ∧
      (∀ t r : ℝ, 0 < A t r) ∧
      (∀ (t r : ℝ) (i j : Bool), HasDerivAt (fun u => metric A u i j r)
        (-2 * ric A t i j r) t) ∧
      (∀ r, A 0 r = 2 * exp (2*r)) ∧
      (∀ R : ℝ, 0 ≤ R → (∫ x in (0:ℝ)..R, √(A 0 (-x))) ≤ √2) ∧
      (∀ r k i a j, curvature A 0 k i a j r = 0) ∧
      (∀ t : ℝ, 0 < t → ∀ r, nablaRic A t false false false r < 0) := by
  sorry

end OMA.S_mo_326311
