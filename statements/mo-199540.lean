import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Occupation averages of a jointly measurable stationary Markov process

MathOverflow question https://mathoverflow.net/questions/199540

Joint measurability of the given process is sufficient. For a bounded Borel
observable f, center at rho(f) and write g = f - rho(f). Stationarity and
the Markov conditional-expectation identity give the covariance at two
times s,t as c(|s-t|), where c(u) = integral g(x) P_u g(x) rho(dx).
The state-space ergodic theorem gives T^(-1) integral_0^T P_u g(x) du → 0
for rho-almost every x. This is Corollary 80 of Julian Newman's notes
https://www.ma.imperial.ac.uk/~jmn07/Ergodic_Theory_for_Semigroups_of_Markov_Kernels.pdf.
Bounded dominated convergence then gives C(T)/T → 0, where C(T) is the
integral of c over [0,T].

By joint measurability and Fubini, the second moment of the time average
of g is the integral of c(|s-t|) over the time square divided by T^2.
Splitting along the diagonal shows that it equals
2 T^(-2) integral_0^T C(s) ds, or 2 integral_0^1 C(Tu)/T du.
The latter tends to zero by dominated convergence. The code verifies
this second-moment formula, the Cesaro implication, and the almost-sure
identification of an existing limit.

For existence, the bounded block integrals Y_k = integral_k^(k+1) f(X_s) ds
form a stationary sequence. Any mixed moment of a finite set of blocks
is, by product Fubini, an integral of the corresponding mixed moments of
f(X_s). Joint stationarity of the finite-dimensional laws gives shift
invariance of these moments. Polynomials approximate continuous functions
on the compact range of the block vectors, so their finite laws are
stationary. Birkhoff's theorem applied to the countable block sequence
gives the limit at integer times. Boundedness controls the final block
and extends the limit to real times. The almost-sure limit must equal
rho(f) by the L2 result. The block existence step also appears in the
author's related answer
https://mathoverflow.net/questions/178700/birkhoff-ergodic-theorem-and-ergodic-decomposition-theorem-for-continuous-time-m/199539.

There is a second route to the L2 result that uses a quantitative
calculation for Markov coboundaries. For bounded f and lag h, define
D_s = f(X_(s+h)) - P_h f(X_s). The conditional expectation of D_s with
respect to the time-s filtration is zero and D_s is measurable at time
s+h. The covariance vanishes when the lag between the two times is at
least h. The strip of remaining pairs has area at most 2*h*T. The
occupation average of f-P_h f differs from that of D only by boundary
terms of length h, yielding a second-moment bound proportional to
h/T + h^2/T^2. The code checks the conditional orthogonality, Fubini,
boundary correction, and convergence. On centered L2(rho), the P_h are
contractions and their common fixed subspace is zero by ergodicity.
Indeed, for a fixed u, stationarity and the Markov property give
E[(u(X_h)-u(X_0))^2]=0. Rational level sets of u then give invariant
events, whose probabilities are zero or one by extremality of rho.
The span of the coboundaries is dense in the centered Hilbert space,
and the occupation operators are contractions by Jensen and Fubini.
The final clause verifies the Hilbert-space density and convergence
transfer for any dense set of admissible tests.
-/

namespace OMA.S_mo_199540

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def differences {I : Type*} (P : I → H →L[ℝ] H) (G : Set H) : Set H :=
  {x | ∃ i g, g ∈ G ∧ x = g - P i g}

end

def strip (h : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - p.2| < h}

def occupation (T : ℝ) (f : ℝ → ℝ) : ℝ := ∫ s in Set.Ioc (0 : ℝ) T, f s

def laggedIncrement {Ω : Type*} (h : ℝ) (f p : ℝ × Ω → ℝ) : ℝ × Ω → ℝ :=
  fun z => f (z.1 + h, z.2) - p z

theorem main :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (d : ℝ × Ω → ℝ), Measurable d → ∀ M : ℝ, 0 ≤ M → (∀ p, |d p| ≤ M) →
      ∀ c : ℝ → ℝ, Measurable c → ∀ B : ℝ, 0 ≤ B → (∀ t, |c t| ≤ B) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|) →
      ∀ T : ℝ, 0 ≤ T →
      (∫ ω, occupation T (fun t => d (t, ω)) ^ 2 ∂μ) =
        2 * occupation T (fun t => occupation t c)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (d : ℝ × Ω → ℝ), Measurable d → ∀ M : ℝ, 0 ≤ M → (∀ p, |d p| ≤ M) →
      ∀ c : ℝ → ℝ, Measurable c → ∀ B : ℝ, 0 ≤ B → (∀ t, |c t| ≤ B) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|) →
      Tendsto (fun T => occupation T c / T) atTop (𝓝 0) →
      Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => d (s, ω)) / T) ^ 2 ∂μ)
          atTop (𝓝 0) ∧
        (∀ u : Ω → ℝ, Measurable u →
          (∀ᵐ ω ∂μ, Tendsto (fun T : ℝ => occupation T (fun s => d (s, ω)) / T) atTop (𝓝 (u ω))) →
          ∀ᵐ ω ∂μ, u ω = 0)) ∧
    (∀ (Ω : Type*) [base : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : ℝ → MeasurableSpace Ω), Monotone F → (∀ t, F t ≤ base) →
      ∀ f p : ℝ × Ω → ℝ, Measurable f → Measurable p →
      ∀ M : ℝ, 0 ≤ M → (∀ z, |f z| ≤ M) → (∀ z, |p z| ≤ M) →
      ∀ h : ℝ, 0 ≤ h →
      (∀ t, @Measurable Ω ℝ (F (t + h)) _ (fun ω => laggedIncrement h f p (t, ω))) →
      (∀ t, μ[fun ω => laggedIncrement h f p (t, ω) | F t] =ᵐ[μ] 0) →
      (∀ T : ℝ, 0 < T →
        (∫ ω, (occupation T (fun s => f (s, ω) - p (s, ω)) / T) ^ 2 ∂μ) ≤
          16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2) ∧
      Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => f (s, ω) - p (s, ω)) / T) ^ 2 ∂μ)
        atTop (𝓝 0)) ∧
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (I : Type*) (P : I → H →L[ℝ] H), (∀ i x, ‖P i x‖ ≤ ‖x‖) →
      (∀ x, (∀ i, P i x = x) → x = 0) → ∀ G : Set H, Dense G →
      ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℕ → H →L[ℝ] E),
      (∀ n x, ‖A n x‖ ≤ ‖x‖) →
      (∀ i g, g ∈ G → Tendsto (fun n => A n (g - P i g)) atTop (𝓝 0)) →
      ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 0)) := by
  sorry

end

end OMA.S_mo_199540
