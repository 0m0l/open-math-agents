import Mathlib

/-!
# Clarification about extensions of Ornstein-Uhlenbeck operator

Source: https://mathoverflow.net/questions/385660 (user69642, 5 March 2021)
Credit: @sobrien032

Question: Do we have $\mathcal{L}_{p} = \mathcal{L}_{p,p}$ ?

`main` states the affirmative answer as an equality of graphs, which gives equality of domains
and of the operator values on that domain.

Conventions:
* `Space d` is real Euclidean `d`-space for a finite dimension `d`, and `gamma d` is
  Mathlib's standard Gaussian probability measure with mean zero and identity covariance.
  The definitions include the point space in dimension zero.
* `GaussianLp d p` consists of real-valued almost-everywhere equivalence classes. The conditions
  `1 < p` and `p ≠ ⊤` encode precisely the finite real exponents in the open interval in the source.
* `IsTest f` means that `f` is smooth and compactly supported. Its differential expression
  is the Euclidean Laplacian minus `Df(x)[x]`, the real inner product of `x` with the
  gradient. The graph on test functions uses almost-everywhere equality in both coordinates.
* The Mehler formula fixes the normalization of the Ornstein-Uhlenbeck semigroup. Its action
  on the dense test classes determines each bounded operator on the full space. The source
  gives a contractive Markov, strongly continuous semigroup and states that its generator
  extends the differential expression on the test functions. These are the setup for the
  comparison. Orbit continuity is encoded on real time by clamping negative times to zero.
  The generator graph uses the norm right derivative at zero.
* The minimal closed extension is the closure of the test graph in the product of two
  copies of the same `Lp` space, both with their norm topology. The integration-by-parts
  identity and the discussion of closability explain the setup in the source. The equality
  of the two extensions is the question's sole assertion.

Giorgio Metafune gave the affirmative core argument in the question's comments.
-/

open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology

namespace OMA.S_mo_385660

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev gamma (d : ℕ) : Measure (Space d) :=
  ProbabilityTheory.stdGaussian (Space d)

noncomputable abbrev GaussianLp (d : ℕ) (p : ℝ≥0∞) := Lp ℝ p (gamma d)

noncomputable def differential {d : ℕ} (f : Space d → ℝ) (x : Space d) : ℝ :=
  Laplacian.laplacian f x - fderiv ℝ f x x

def IsTest {d : ℕ} (f : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

def testGraph (d : ℕ) (p : ℝ≥0∞) : Set (GaussianLp d p × GaussianLp d p) :=
  {z | ∃ f : Space d → ℝ, IsTest f ∧ z.1 =ᵐ[gamma d] f ∧ z.2 =ᵐ[gamma d] differential f}

noncomputable def mehler {d : ℕ} (t : ℝ≥0) (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y, f (Real.exp (- (t : ℝ)) • x +
    Real.sqrt (1 - (Real.exp (- (t : ℝ))) ^ 2) • y) ∂(gamma d)

noncomputable def orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0 → E →L[ℝ] E) (x : E) (t : ℝ) : E :=
  T t.toNNReal x

def generatorGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0 → E →L[ℝ] E) : Set (E × E) :=
  {z | HasDerivWithinAt (orbit T z.1) z.2 (Ioi 0) 0}

structure IsOUSemigroup {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ℝ≥0 → GaussianLp d p →L[ℝ] GaussianLp d p) : Prop where
  zero_apply (x) : T 0 x = x
  add_apply (s t x) : T (s + t) x = T s (T t x)
  norm_le (t) : ‖T t‖ ≤ 1
  continuous_orbit (x) : Continuous (orbit T x)
  markov_nonneg (t : ℝ≥0) (x : GaussianLp d p) :
    (∀ᵐ a ∂(gamma d), 0 ≤ x a) → ∀ᵐ a ∂(gamma d), 0 ≤ T t x a
  markov_one (t : ℝ≥0) (x : GaussianLp d p) :
    (∀ᵐ a ∂(gamma d), x a = 1) → ∀ᵐ a ∂(gamma d), T t x a = 1
  mehler_apply (t : ℝ≥0) (x : GaussianLp d p) (f : Space d → ℝ) : IsTest f → x =ᵐ[gamma d] f → T t x =ᵐ[gamma d] mehler t f
  extends_test : testGraph d p ⊆ generatorGraph T

theorem main : ∀ (d : ℕ) (p : ℝ≥0∞) (hp : 1 < p), p ≠ ⊤ →
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∀ T : ℝ≥0 → GaussianLp d p →L[ℝ] GaussianLp d p,
      IsOUSemigroup T → generatorGraph T = closure (testGraph d p) := by
  sorry

end OMA.S_mo_385660
