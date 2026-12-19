import Mathlib

namespace OMA.S_mo_255913

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Topology

universe u v

abbrev Time := ℝ≥0

abbrev TimeMark := Time × ℝ

noncomputable def offDiagonalRate {M : Type*} (Q : M → M → ℝ) (i j : M) : ℝ :=
  if i = j then 0 else Q i j

def IsRateMatrix {M : Type*} (Q : M → M → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧
  ∀ i, HasSum (offDiagonalRate Q i) (-Q i i)

noncomputable def intervalStart {M : Type*} (label : M ↪ ℕ) (Q : M → M → ℝ)
    (i j : M) : ℝ :=
  (∑' k : M, if label k < label i then -Q k k else 0) +
    ∑' k : M, if label k < label j then offDiagonalRate Q i k else 0

def markInterval {M : Type*} (label : M ↪ ℕ) (Q : M → M → ℝ) (i j : M) : Set ℝ :=
  Ico (intervalStart label Q i j) (intervalStart label Q i j + offDiagonalRate Q i j)

noncomputable def jumpSize {M : Type*} (label : M ↪ ℕ) (Q : M → M → ℝ)
    (i : M) (y : ℝ) : ℝ :=
  ∑' j : M, (markInterval label Q i j).indicator (fun _ ↦ (label j : ℝ) - label i) y

def HasJumpPath {M : Type*} (x xLeft : Time → M) : Prop :=
  (∀ t, ∃ ε > 0, ∀ s ∈ Ico t (t + ε), x s = x t) ∧
  (∀ t > 0, ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, x s = xLeft t)

abbrev history {Ω M : Type*} (X : Ω → Time → M) (s : Time) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {A | ∃ (t : Time) (_ : t ≤ s) (i : M), A = {ω | X ω t = i}}

def IsCTMC {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    (P : Measure Ω) (X : Ω → Time → M) (Q : M → M → ℝ) : Prop :=
  Measurable X ∧
  (∀ᵐ ω ∂P, ∃ xLeft, HasJumpPath (X ω) xLeft) ∧
  ∃ p : Time → M → M → ℝ,
    (∀ t i j, 0 ≤ p t i j) ∧
    (∀ t i, HasSum (p t i) 1) ∧
    (∀ i j, p 0 i j = if i = j then 1 else 0) ∧
    (∀ s t i j, HasSum (fun k : M ↦ p s i k * p t k j) (p (s + t) i j)) ∧
    (∀ s t j A, MeasurableSet[history X s] A →
      P (A ∩ {ω | X ω (s + t) = j}) = ∫⁻ ω in A, ENNReal.ofReal (p t (X ω s) j) ∂P) ∧
    (∀ i j, Tendsto (fun t : Time ↦ (p t i j - p 0 i j) / (t : ℝ)) (𝓝[>] 0) (𝓝 (Q i j)))

noncomputable def timeMarkIntensity : Measure TimeMark :=
  ((volume : Measure ℝ).comap ((↑) : Time → ℝ)).prod volume

def IsPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Ω → Measure TimeMark) : Prop :=
  (∀ A : Set TimeMark, MeasurableSet A → Measurable (fun ω ↦ ν ω A)) ∧
  (∀ A : Set TimeMark, MeasurableSet A → timeMarkIntensity A ≠ ∞ →
    HasLaw (fun ω ↦ ν ω A)
      ((poissonMeasure (timeMarkIntensity A).toNNReal).map ((↑) : ℕ → ℝ≥0∞)) P) ∧
  (∀ A : Set TimeMark, MeasurableSet A → timeMarkIntensity A = ∞ →
    ∀ᵐ ω ∂P, ν ω A = ∞) ∧
  ∀ (n : ℕ) (A : Fin n → Set TimeMark), (∀ i, MeasurableSet (A i)) →
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) → iIndepFun (fun i ω ↦ ν ω (A i)) P

def IsPoissonDriver {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (ν : Ω → Measure TimeMark) (F : Filtration Time m) : Prop :=
  (∀ (s : Time) (A : Set TimeMark), MeasurableSet A →
    A ⊆ (Iic s ×ˢ (univ : Set ℝ)) →
    Measurable[F s] (fun ω ↦ ν ω A)) ∧
  ∀ s : Time, Indep (F s)
    (MeasurableSpace.generateFrom
      {E : Set Ω | ∃ (A : Set TimeMark) (B : Set ℝ≥0∞),
        MeasurableSet A ∧ A ⊆ (Ioi s ×ˢ (univ : Set ℝ)) ∧ MeasurableSet B ∧
          E = (fun ω ↦ ν ω A) ⁻¹' B}) P

def SatisfiesEquation {Ω M : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (label : M ↪ ℕ) (Q : M → M → ℝ) (Y : Ω → Time → M)
    (ν : Ω → Measure TimeMark) : Prop :=
  ∀ᵐ ω ∂P, ∃ yLeft : Time → M, HasJumpPath (Y ω) yLeft ∧
    ∀ t : Time,
      let f : TimeMark → ℝ := fun z ↦ jumpSize label Q (yLeft z.1) z.2
      let μ := (ν ω).restrict (Ioc 0 t ×ˢ (univ : Set ℝ))
      Integrable f μ ∧ (label (Y ω t) : ℝ) - label (Y ω 0) = ∫ z, f z ∂μ

/--
Peixue, https://mathoverflow.net/questions/255913.

A continuous-time Markov chain on a countable state space with transition rate matrix Q
has a realization satisfying equation (1), driven by a Poisson random measure with
intensity Lebesgue time times Lebesgue mark measure.

The labels are consecutive positive integers, as in the displayed rows for Γ₁₂, Γ₂₁
and Γₙ₁. These labels also give the real differences j - i in h. The formula for
qᵢ gives the finite row sum and the negative diagonal. The transition rate matrix is
the derivative at zero of the time-homogeneous transition probabilities. The state space
has the discrete σ-algebra and left and right limits are understood in the discrete
topology, as in the jump-path description in https://mathoverflow.net/a/257796.

The first answer gives the distributional reading of equation (1). Thus the realization
has the same law as the entire process on the coordinate σ-algebra. The integral form,
also mentioned in the comments, uses the uncompensated random measure on (0,t] × ℝ
and holds almost surely for all t simultaneously. Time starts at zero and the left
limit at zero is immaterial to this integral.

For the SDE in (1), the realization and the driver share a filtration. The chain
is adapted, counts through time s are measurable at s, and the σ-algebra of
all counts strictly after s is independent of the filtration at s. This is
the filtration convention behind the conditional waiting times after the jump
times in https://mathoverflow.net/a/257796.

Not stated here: the assertion that the intervals cover ℝ. The displayed intervals and
the definition of h already give zero jump size at every mark outside their union.
The question asks for the representation in equation (1).

For the numerical controls, the three-state off-diagonal rows (2,1), (4,2) and
(0,3) gave successive intervals [0,2), [2,3), [3,7), [7,9), [9,9), [9,12).
Starting from state 1, the marks -1, 2, 8, 9, 7, 12, 11, 3 at successive
integer times gave states 1, 3, 3, 2, 3, 3, 2, 1. The sum of the jump sizes up
to each time equalled the corresponding state's label minus 1. For a rate-one
pure birth chain, checked the first five intervals against [i-1,i) and checked
the states and cumulative jump sizes for marks 5/2, 1/2, 1/2, 3/2, 2.
-/
theorem main : ∀ {Ω : Type u} {M : Type v} [MeasurableSpace Ω] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] [Countable M]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Time → M)
    (label : M ↪ ℕ) (Q : M → M → ℝ)
    (_ : ∀ i, 0 < label i)
    (_ : ∀ i n, 0 < n → n < label i → n ∈ range label),
    IsRateMatrix Q → IsCTMC P X Q →
    ∃ (Ω' : Type (max u v)) (m' : MeasurableSpace Ω') (P' : @Measure Ω' m')
      (Y : Ω' → Time → M) (ν : Ω' → Measure TimeMark) (F : Filtration Time m'),
      IsProbabilityMeasure P' ∧ Measurable Y ∧ P'.map Y = P.map X ∧
        IsPoissonRandomMeasure P' ν ∧ Adapted F (fun t ω ↦ Y ω t) ∧
        IsPoissonDriver P' ν F ∧ SatisfiesEquation P' label Q Y ν := by
  sorry

end OMA.S_mo_255913
