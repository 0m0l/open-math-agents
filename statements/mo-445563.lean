import Mathlib

/-!
# Sensitivity of minimizers on manifolds and in one-dimensional Wasserstein space
Original question: https://mathoverflow.net/questions/445563/
Contributor: @jh005479-sudo

The positive statement differentiates a stationary covector in a pair of
manifold charts. The two derivative blocks are the mixed partial and the
state Hessian. At a critical point raising the index with the inverse metric
adds no derivative-of-metric term. The formula applies to a manifold of
parameters as well as to a Euclidean parameter. Geodesically convex objectives
satisfy the path condition when the domain admits smooth joining geodesics.

The counterexample uses the monotone quantile model of one-dimensional W₂.
Quantiles are in L² of the uniform interval. The law is the pushforward
of Lebesgue probability, and density means absolute continuity with respect
to Lebesgue measure on the line. With the quantile metric, the objective is
jointly C¹ and 1-strongly convex along every constant-speed geodesic.
Its unique minimizer is a translated uniform density with unequal left
and right speeds at zero.

For the quantile isometry see Bigot, Gouet, Klein and López, arXiv:1307.7721.
For Riemannian sensitivity formulas see Han, Mishra, Jawanpuria and Takeda,
arXiv:2402.03883. The formalization uses Mathlib's implicit function theorem.
-/

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace unitInterval Manifold


namespace OMA.S_mo_445563

section

noncomputable def shift (t : ℝ) : ℝ := if t ≤ 0 then t else t / 2

noncomputable def energy (t m : ℝ) : ℝ := (m ^ 2 + (max m 0) ^ 2) / 2 - t * m

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def meanShift (u e x : H) : ℝ := ⟪e, x - u⟫_ℝ

noncomputable def loss (u e : H) (t : ℝ) (x : H) : ℝ :=
  (‖x - u‖ ^ 2 + (max (meanShift u e x) 0)^2) / 2 - t * meanShift u e x

end

section

noncomputable abbrev QuantileSpace := Lp ℝ 2 (volume : Measure I)

def quantiles : Set QuantileSpace :=
  {x | ∃ g : I → ℝ, MonotoneOn g (Ioo 0 1) ∧ ⇑x =ᵐ[volume] g}

noncomputable def law (x : QuantileSpace) : Measure ℝ := Measure.map (⇑x) volume

def densityQuantiles : Set QuantileSpace := {x | x ∈ quantiles ∧ law x ≪ volume}

noncomputable def uniformQ : QuantileSpace :=
  (MemLp.of_bound (p := 2) (μ := (volume : Measure I))
    (f := fun x : I => (x : ℝ)) continuous_subtype_val.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg x.2.1] using x.2.2)).toLp _

noncomputable def oneQ : QuantileSpace := Lp.const 2 volume 1

end

section

variable {M N P E : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def ConvexPaths (c : OpenPartialHomeomorph N E) (f : N → ℝ) (x : N) : Prop :=
  ∀ y, ∃ g : ℝ → N, g 0 = x ∧ g 1 = y ∧ ContinuousAt g 0 ∧
    DifferentiableAt ℝ (c ∘ g) 0 ∧ ConvexOn ℝ (Icc 0 1) (f ∘ g)

noncomputable def station (p : OpenPartialHomeomorph M P) (c : OpenPartialHomeomorph N E)
    (F : M → N → ℝ) (v : P × E) : E →L[ℝ] ℝ := fderiv ℝ ((F (p.symm v.1)) ∘ c.symm) v.2

end

section

noncomputable def optimal (t : ℝ) : QuantileSpace := uniformQ + shift t • oneQ

end

theorem main :
    (∀ {P E M N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace P M] [TopologicalSpace N] [ChartedSpace E N]
    (F : M → N → ℝ) (best : M → N) (a : M)
    (hbest : ∀ b x, (∀ y, F b x ≤ F b y) ↔ x = best b)
    (hpath : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      ConvexPaths (chartAt E (best a)) (F ((chartAt P a).symm b)) ((chartAt E (best a)).symm z))
    (hsmooth : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      DifferentiableAt ℝ (F ((chartAt P a).symm b) ∘ (chartAt E (best a)).symm) z)
    (hf : ContDiffAt ℝ 2
      (fun v : P × E => F ((chartAt P a).symm v.1) ((chartAt E (best a)).symm v.2))
      (chartAt P a a, chartAt E (best a) (best a)))
    (J : P × E →L[ℝ] (E →L[ℝ] ℝ))
    (hJ : J = fderiv ℝ (station (chartAt P a) (chartAt E (best a)) F)
      (chartAt P a a, chartAt E (best a) (best a)))
    (hinv : (J ∘L .inr ℝ P E).IsInvertible),
    HasMFDerivAt 𝓘(ℝ,P) 𝓘(ℝ,E) best a
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E))) ∧
    (∀ {V D H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : V} {G : V → D →L[ℝ] H} {G' : V →L[ℝ] (D →L[ℝ] H)}
    {s : V → D} {J : V →L[ℝ] D}
    (hG : HasStrictFDerivAt G G' v) (hJ : HasStrictFDerivAt s J v) (hzero : s v = 0),
    HasStrictFDerivAt (fun w => G w (s w)) ((G v).comp J) v) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →L[ℝ] (H →L[ℝ] ℝ)) (hB : IsCoercive B),
    B.IsInvertible) ∧
    (ContDiff ℝ 1 (fun v : ℝ × ℝ => energy v.1 v.2) ∧
    (∀ t : ℝ, StrongConvexOn Set.univ 1 (energy t)) ∧
    (∀ t x : ℝ, (∀ y, energy t x ≤ energy t y) ↔ x = shift t) ∧
    ¬ DifferentiableAt ℝ shift 0) ∧
    ContDiff ℝ 1 (fun w : ℝ × QuantileSpace => loss uniformQ oneQ w.1 w.2) ∧
    (∀ t : ℝ, StrongConvexOn quantiles 1 (loss uniformQ oneQ t)) ∧
    (∀ (t r : ℝ) (hr : r ∈ Icc 0 1) {x y : QuantileSpace}
    (hx : x ∈ quantiles) (hy : y ∈ quantiles) (z : QuantileSpace)
    (h₀ : dist z x = r * dist y x) (h₁ : dist z y = (1-r) * dist y x),
    loss uniformQ oneQ t z ≤ (1-r)*loss uniformQ oneQ t x + r*loss uniformQ oneQ t y -
      r*(1-r)*dist x y ^2 / 2) ∧
    (∀ t : ℝ, optimal t ∈ densityQuantiles) ∧
    (∀ (t : ℝ) (x : QuantileSpace) (hx : x ∈ densityQuantiles),
    (∀ y ∈ densityQuantiles, loss uniformQ oneQ t x ≤ loss uniformQ oneQ t y) ↔ x = optimal t) ∧
    (¬ DifferentiableAt ℝ optimal 0) ∧
    (¬ ∃ v : ℝ, Tendsto (fun t : ℝ => dist (optimal t) (optimal 0) / |t|) (𝓝[≠] 0) (𝓝 v)) := by
  sorry

end OMA.S_mo_445563
