import Mathlib

/-!
# Distributions taking values in a TVS which is not locally convex

Source: https://mathoverflow.net/questions/426108
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source asks two questions. First, Schwartz's papers on vector-valued
distributions treat only locally convex Hausdorff topological vector spaces, and
Lang's definition of derivative is given for maps between locally convex spaces;
is there a general notion of derivative for functions from `R^n` to a Hausdorff
topological vector space `V` not assumed locally convex, and can the same
definition of derivative be used for general topological vector spaces? Second,
how far can local convexity be relaxed while keeping a reasonable theory of
vector-valued distributions, and where is such an exploration published?

Reading choices, following the comments on the source question:

* The derivative notion is the Frechet derivative from a normed domain to a
  topological vector space range stated in the comments (Wengenroth): a
  continuous linear map `L` with `(f(y) - f(x) - L(y - x)) / ‖y - x‖ → 0` as
  `y → x`, `y ≠ x`. No local convexity, completeness, or separating-dual
  hypothesis is imposed on the range `V`; only that `V` is a Hausdorff
  topological vector space over the reals. The domain is `R^n`, read as
  `EuclideanSpace ℝ (Fin n)` as in the source.
* The first part of `main` asserts that this notion is unambiguous: a derivative
  at a point, when it exists, is unique. The second part asserts that it applies
  to the basic smooth examples `y ↦ φ(y) • a` for a differentiable scalar
  function `φ` and a fixed vector `a` in `V`, with derivative
  `h ↦ (Dφ(x) h) • a`. Together these say the definition from the comments is a
  general, well-defined notion of derivative into an arbitrary Hausdorff
  topological vector space, with no local convexity used.
* The distribution part is read through Mathlib's vector-valued distributions:
  an `F`-valued distribution on an open set `Ω` is a continuous linear map from
  real test functions `𝓓(Ω, ℝ)` to `F`. In Mathlib the derivative of such a
  distribution along a vector `v` is defined by the pairing formula
  `(∂_v T)(φ) = -T(∂_v φ)`, and its construction there needs only that `F` is a
  topological vector space (a topological additive group with continuous scalar
  multiplication), not local convexity. The third part of `main` asserts exactly
  this derivative formula for distributions valued in an arbitrary Hausdorff
  topological vector space `V`, with no local convexity assumption on `V`.
* What is not asserted: the comments note that completeness of `V` is a natural
  requirement for a fuller analytic theory, that Hahn-Banach based constructions
  such as fundamental solutions for constant coefficient equations are obstructed
  without local convexity, and that a point-separating dual would give more room
  (TaQ, suggesting Bastiani's theory of differentiable maps between convergence
  vector spaces as a basis). None of these is imposed or claimed here: the
  statements above are exactly the derivative notion and the distribution
  derivative, which need only the Hausdorff topological vector space axioms.
  The literature on differentiability into non-locally-convex spaces includes
  Bastiani's calculus on convergence vector spaces and Glockner's examples of
  differentiable mappings into non-locally-convex spaces (including pathologies
  such as smooth injections with identically zero derivative for suitable
  non-locally-convex ranges), which delimit what a fuller theory can expect.
-/

namespace OMA.S_mo_426108

open Filter Topology

/-- The Frechet derivative at `x` of a function from a finite dimensional real
normed space to a real topological vector space `V`, in the scaled-remainder
form: `(f(y) - f(x) - L(y - x)) / ‖y - x‖` tends to zero as `y` tends to `x`
with `y ≠ x`. No local convexity of `V` is assumed. -/
def HasVectorFrechetDerivativeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (f : E → V) (L : E →L[ℝ] V) (x : E) : Prop :=
  Filter.Tendsto (fun y => (‖y - x‖⁻¹ : ℝ) • (f y - f x - L (y - x))) (𝓝[≠] x) (𝓝 0)

/-- Derivative of functions into a Hausdorff topological vector space not
assumed locally convex, and derivative of distributions valued in such a space:
the derivative is unique when it exists, it exists for scalar-smooth functions
times a constant vector, and every vector-valued distribution has directional
derivatives given by the usual pairing formula. -/
theorem main :
    (∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
      (f : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n))
      (L L' : EuclideanSpace ℝ (Fin n) →L[ℝ] V),
      HasVectorFrechetDerivativeAt f L x → HasVectorFrechetDerivativeAt f L' x →
      L = L') ∧
    (∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      DifferentiableAt ℝ φ x → ∀ a : V,
      ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] V,
        HasVectorFrechetDerivativeAt (fun y => φ y • a) L x) ∧
    (∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
      (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (T : Distribution Ω V ⊤) (v : EuclideanSpace ℝ (Fin n)),
      ∃ T' : Distribution Ω V ⊤, ∀ φ : TestFunction Ω ℝ ⊤,
        T' φ = - T (TestFunction.lineDerivCLM ℝ v φ)) := by
  sorry

end OMA.S_mo_426108
