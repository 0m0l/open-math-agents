import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic coalescence of payoffs from the lower order statistics

MathOverflow question https://mathoverflow.net/questions/184217/asymptotic-results-for-functions-of-order-statistics

Write a and b for the lower and upper endpoints of the full support and g=F/f
for the increasing virtual-cost term. Its limit at a is zero. If it were
bounded below by epsilon>0 on (a,b), then f(z)≤F(x)/epsilon for a<z<x<b.
Integration would give F(x)≤(x−a)F(x)/epsilon, impossible when F(x)>0 and
x−a<epsilon. Monotonicity gives convergence to zero from this observation.

Every fixed lower order statistic tends to a almost surely. The formal proof
bounds the probability of a tail with no low draws by the corresponding
finite product, then places enough low draws among a finite prefix.
The two payoffs therefore tend to (1−a/r)^2 almost surely. Their boundedness
gives the same limit for their expectations, so the expected difference tends
to zero and the ratio of expected values tends to one.

There is a useful exact variance identity behind the difference. For the
quantile q, write g(u)=u q'(u). Conditional on the third uniform order
statistic U_3=u, the unordered first two uniforms are independent uniform
draws on [0,u]. The mean of q(V)+g(V) for such a draw V is q(u), because it
integrates the derivative of v*q(v). Its variance equals the mean of g(V)^2,
by integrating the derivative of v*(q(v)−q(u))^2. The proof checks both
calculus identities. The expected difference between the average of the two
squared virtual values and the first payoff is consequently
E[(1/U_3)*integral_0^U_3 g(v)^2 dv]/r^2.

If the density has finite positive lower-endpoint limit f_a, then g(u)~u/f_a.
The positive part in the second payoff is active except on an exponentially
small event, where U_2 stays above a fixed positive value. On the active
event its excess over the average square is
theta*(S_1−S_2)^2/(2*(1−theta)). Given U_2=u, U_1 is uniform on [0,u],
so the conditional squared spread is
(g(u)^2 + (1/u)*integral_0^u g(v)^2 dv)/r^2.
The second beta moments of U_3 and U_2 are respectively
12/((n+1)*(n+2)) and 6/((n+1)*(n+2)). Splitting the integrals at a small
fixed uniform coordinate and bounding the upper portion exponentially gives
n^2*E[Y−X] → 4/((1−theta)*r^2*f_a^2).

Finite-sample monotonicity of the expected gap can fail. For a,c>0 use
q_delta(u)=a+log(1+u/delta), g_delta(u)=u/(u+delta), and
r_delta=q_delta(1)+g_delta(1)+c. This gives an increasing virtual cost and a
positive endpoint density for every delta>0. At each fixed sample size the
baseline gap scaled by r_delta^2 tends to one as delta decreases to zero.
The scaled virtual values tend to c−log U_j. Their spread conditional on U_2
then has an independent exponential law. At fixed spread d, the additional
payoff is theta*d^2/(2*(1−theta)) minus the square of the positive part of
theta*d−(1−theta)*y divided by 2*(1−theta), where y is the lower virtual
value. The Lean proof checks that this increases in y and is strictly
increasing while that positive part is positive. Its average over the
exponential spread increases strictly in y, since the spread is unbounded.
Adding one uniform draw strictly lowers U_2 with positive probability, so
the limiting scaled gap strictly increases. The limit uses domination by a
constant times 1+log(U_1)^2. For every fixed n, a sufficiently small delta
therefore makes the expected gap increase from n to n+1.

The asymptotic rate and finite-sample example are given in prose using
standard uniform order-statistic laws. The general coalescence theorem and
the auxiliary calculus and positive-part identities are proved in Lean.
-/

namespace OMA.S_mo_184217

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- The largest observation on one finite subset of sample indices. -/
noncomputable def subsetMax (a : ℝ) (s : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs x else a

/-- The kth smallest of the first n draws, with multiplicities counted.
It is the minimum over the maxima of k-element subsets of sample indices. -/
noncomputable def lowerOrderStatistic (a : ℝ) (k n : ℕ) (x : ℕ → ℝ) : ℝ :=
  if hs : ((Finset.range n).powersetCard k).Nonempty then
    -((Finset.range n).powersetCard k).sup' hs (fun s ↦ -subsetMax a s x)
  else a

/-- The first payoff from the third-smallest draw. -/
noncomputable def thirdPayoff (r x : ℝ) : ℝ := (1 - x / r) ^ 2

/-- The transformed first and second draws in the second payoff. -/
noncomputable def virtualValue (F f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  1 - x / r - F x / (r * f x)

/-- The second payoff, including its positive-part term. -/
noncomputable def pairedPayoff (θ u v : ℝ) : ℝ :=
  (1 + θ) * u ^ 2 / 2 + (max (v - θ * u) 0) ^ 2 / (2 * (1 - θ))

/-- The first sequence of payoffs built from the finite sample. -/
noncomputable def firstPayoffSequence {Ω : Type*} (a r : ℝ) (C : ℕ → Ω → ℝ)
    (n : ℕ) (w : Ω) : ℝ :=
  thirdPayoff r (lowerOrderStatistic a 3 n (C · w))

/-- The second sequence of payoffs built from the finite sample. -/
noncomputable def secondPayoffSequence {Ω : Type*} (a r θ : ℝ) (F f : ℝ → ℝ) (C : ℕ → Ω → ℝ)
    (n : ℕ) (w : Ω) : ℝ :=
  pairedPayoff θ (virtualValue F f r (lowerOrderStatistic a 1 n (C · w)))
    (virtualValue F f r (lowerOrderStatistic a 2 n (C · w)))

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i)) (hInd : iIndepFun C μ)
        (a b r θ : ℝ) (ha : 0 < a) (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
        (F f : ℝ → ℝ) (hF : Monotone F) (hfMeas : Measurable f) (hf : Integrable f)
        (hIntegral : ∀ x ∈ Icc a b, F x = ∫ z in a..x, f z)
        (hmass : ∀ x ∈ Ioo a b, 0 < F x)
        (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
        (hMon : MonotoneOn (fun x ↦ F x / f x) (Icc a b))
        (hr : b + F b / f b < r)
        (hCDF : ∀ i z, μ (C i ⁻¹' Iic z) = ENNReal.ofReal (F z))
        (hRange : ∀ i, ∀ᵐ w ∂μ, C i w ∈ Icc a b),
        let X := firstPayoffSequence a r C
        let Y := secondPayoffSequence a r θ F f C
        let l := (1 - a / r) ^ 2
        (∀ᵐ w ∂μ, Tendsto (fun n ↦ X n w) atTop (𝓝 l) ∧
          Tendsto (fun n ↦ Y n w) atTop (𝓝 l)) ∧
        Tendsto (fun n ↦ ∫ w, X n w ∂μ) atTop (𝓝 l) ∧
        Tendsto (fun n ↦ ∫ w, Y n w ∂μ) atTop (𝓝 l) ∧
        Tendsto (fun n ↦ ∫ w, Y n w - X n w ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (∫ w, Y n w ∂μ) / (∫ w, X n w ∂μ)) atTop (𝓝 1)) ∧
    (∀ (q dq : ℝ → ℝ) (u m : ℝ), Continuous q → Continuous dq →
        (∀ z, HasDerivAt q (dq z) z) →
        (∫ z in 0..u, q z + z * dq z) = u * q u ∧
        (∫ z in 0..u, (q z + z * dq z - m) ^ 2) =
          u * (q u - m) ^ 2 + ∫ z in 0..u, (z * dq z) ^ 2) ∧
    (∀ (θ d : ℝ), θ < 1 →
        Monotone (fun y ↦ pairedPayoff θ (y + d) y - ((y + d) ^ 2 + y ^ 2) / 2) ∧
        ∀ y z : ℝ, y < z → 0 < θ * d - (1 - θ) * y →
          pairedPayoff θ (y + d) y - ((y + d) ^ 2 + y ^ 2) / 2 <
            pairedPayoff θ (z + d) z - ((z + d) ^ 2 + z ^ 2) / 2) := by
  sorry

end OMA.S_mo_184217
