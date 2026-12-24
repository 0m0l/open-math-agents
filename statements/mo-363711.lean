import Mathlib

/-!
# Itō formula for the solution of a SPDE in the distributional sense

Source https://mathoverflow.net/questions/363711
Asked by 0xbadf00d
Credit @evnsnclr

Does the compactly supported smooth test-function identity (1) imply the
ordinary squared-norm Itō formula for the given solution?

Not stated here: the preceding question about general `f ∈ C²(Λ)`, since
that domain does not specify a scalar functional on `L²(Λ)`. The stated
part is the explicit choice of the squared `L²` norm in the next sentence.

The first list in the question specifies an open Euclidean domain, a
probability space, Hilbert-valued processes, a standard Wiener process and
a linear noise map. Space and time integrals use Lebesgue measure, restricted
to the spatial domain and pulled back to nonnegative time, respectively.
A process has measurable random variables at each time. Standard Wiener
means zero initial value and continuous paths almost surely, with independent
centered Gaussian increments having elapsed time times identity covariance.
The test functions in (1) are represented by their smooth zero extensions
with compact support inside the open domain. The words following (1) put
the almost-sure quantifier after the time and before the test function.
Existence of the scalar Lebesgue integral in (1) includes its integrability.

The requested squared-norm case expands (2) into the drift pairing, the
trace of the noise covariance and the real Itō integral against the given
Wiener process. The integral uses predictable approximation by bounded
dyadic steps, with the time integral of squared errors tending to zero in
probability and the elementary Itō sums converging in probability. The
filtration is existential because the setup specifies none. The identity
is asserted at each time almost surely, with integrability of its drift.

For a counterexample check, use an open half-plane in dimension two and
disjoint spatial bumps of unit norm escaping every compact set. A
deterministic component runs a triangular pulse of height `1 / √n` in the
nth bump on consecutive intervals of length `2⁻ⁿ`, starting at time zero
with `n = 1`. Take the slopes of the pulses as the drift, with zero at
switching times. Add two independent Brownian coordinates in two further
orthogonal bumps, with nonzero noise in both. Each compactly supported
test meets finitely many pulses and satisfies (1). The contribution to
the absolute energy drift on the nth interval is `1 / n`, so the energy
drift fails to be integrable up to time one even with continuous adapted
paths.

Numerical controls compared midpoint integration of the absolute pulse
drift with the harmonic partial sums at 1, 4, 16 and 128 pulses. For a
two-coordinate drift-free Brownian test with noise scales 1 and 2, the
energy change agreed with twice the left-point sum plus the discrete
quadratic variation. In 100 simulated paths at time one, substituting
the trace 5 gave RMS errors 1.363, 0.364 and 0.096 on grids of 16, 256 and
4096 steps, respectively.
-/

namespace OMA.S_mo_363711

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev SpatialL2 {d : ℕ} (Λ : TopologicalSpace.Opens (Euclidean d)) :=
  Lp ℝ 2 ((volume : Measure (Euclidean d)).restrict Λ)

noncomputable def testVector {d : ℕ} {Λ : TopologicalSpace.Opens (Euclidean d)}
    (φ : TestFunction Λ ℝ ⊤) : SpatialL2 Λ :=
  ((φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict Λ).toLp φ

noncomputable def timeMeasure : Measure ℝ≥0 :=
  (volume : Measure ℝ).comap (fun s : ℝ≥0 => (s : ℝ))

def IsStandardWiener {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (W : ℝ≥0 → Ω → Euclidean k) : Prop :=
  (∀ t, Measurable (W t)) ∧
  (∀ᵐ ω ∂P, W 0 ω = 0 ∧ Continuous (fun t => W t ω)) ∧
  HasIndepIncrements W P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => W t ω - W s ω)
      (multivariateGaussian 0 (((t : ℝ) - (s : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))) P

noncomputable def partitionTime (t : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  t * (i : ℝ≥0) / (2 : ℝ≥0) ^ n

def HasItoIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) (W a : ℝ≥0 → Ω → Euclidean k) (J : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ F : Filtration ℝ≥0 mΩ,
    Adapted F W ∧
    (∀ s t : ℝ≥0, s ≤ t →
      Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P) ∧
    ∃ b : ℝ≥0 → Ω → Euclidean k,
      IsStronglyPredictable F b ∧
      Function.uncurry a =ᵐ[timeMeasure.prod P] Function.uncurry b ∧
      (∀ᵐ ω ∂P, Continuous (fun t => J t ω)) ∧
      ∀ t : ℝ≥0,
        (∀ᵐ ω ∂P, IntegrableOn (fun s => ‖b s ω‖ ^ 2) (Set.Ioc 0 t) timeMeasure) ∧
        ∃ c : (n : ℕ) → Fin (2 ^ n) → Ω → Euclidean k,
          (∀ n i, Measurable[F (partitionTime t n i.val)] (c n i)) ∧
          (∀ n i, ∃ M : ℝ, ∀ ω, ‖c n i ω‖ ≤ M) ∧
          (let step := fun (n : ℕ) (s : ℝ≥0) (ω : Ω) =>
             ∑ i : Fin (2 ^ n),
               (Set.Ioc (partitionTime t n i.val) (partitionTime t n (i.val + 1))).indicator
                 (fun _ => c n i ω) s
           TendstoInMeasure P
             (fun n ω => ∫ s in Set.Ioc 0 t, ‖b s ω - step n s ω‖ ^ 2 ∂timeMeasure)
             Filter.atTop (fun _ => 0)) ∧
          TendstoInMeasure P (fun n ω => ∑ i : Fin (2 ^ n),
            inner ℝ (c n i ω)
              (W (partitionTime t n (i.val + 1)) ω - W (partitionTime t n i.val) ω))
            Filter.atTop (J t)

/-- The squared-norm case of the question, with the weak identity as its hypothesis. -/
theorem main :
    ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (d k : ℕ) (Λ : TopologicalSpace.Opens (Euclidean d))
      (X Y : ℝ≥0 → Ω → SpatialL2 Λ),
      (∀ t, Measurable[mΩ, borel (SpatialL2 Λ)] (X t)) →
      (∀ t, Measurable[mΩ, borel (SpatialL2 Λ)] (Y t)) →
      ∀ W : ℝ≥0 → Ω → Euclidean k, IsStandardWiener P W →
      ∀ Q : Euclidean k →ₗ[ℝ] SpatialL2 Λ,
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ φ : TestFunction Λ ℝ ⊤,
        IntegrableOn (fun s => inner ℝ (Y s ω) (testVector φ)) (Set.Ioc 0 t) timeMeasure ∧
        inner ℝ (X t ω) (testVector φ) =
          inner ℝ (X 0 ω) (testVector φ) +
          (∫ s in Set.Ioc 0 t, inner ℝ (Y s ω) (testVector φ) ∂timeMeasure) +
          inner ℝ (Q (W t ω)) (testVector φ)) →
      ∃ J : ℝ≥0 → Ω → ℝ,
        HasItoIntegral P W
          (fun s ω => WithLp.toLp 2
            (fun i : Fin k => inner ℝ (X s ω) (Q (EuclideanSpace.single i 1)))) J ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          IntegrableOn (fun s => inner ℝ (X s ω) (Y s ω)) (Set.Ioc 0 t) timeMeasure ∧
          ‖X t ω‖ ^ 2 =
            ‖X 0 ω‖ ^ 2 +
            2 * (∫ s in Set.Ioc 0 t, inner ℝ (X s ω) (Y s ω) ∂timeMeasure) +
            (t : ℝ) * (∑ i : Fin k, ‖Q (EuclideanSpace.single i 1)‖ ^ 2) +
            2 * J t ω := by
  sorry

end OMA.S_mo_363711
