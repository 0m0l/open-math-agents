import Mathlib

namespace OMA.S_mo_288037

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

/-- Strong mixing for a measure-preserving transformation, expressed by the
correlations of measurable sets along forward iterates. -/
def StronglyMixing {S : Type*} [MeasurableSpace S] (T : S → S) (ν : Measure S) : Prop :=
  MeasurePreserving T ν ν ∧
    ∀ A B : Set S, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => ν ((T^[n]) ⁻¹' A ∩ B)) atTop (𝓝 (ν A * ν B))

/-- The skew product Θ from the question. -/
def skewProduct {Ω X : Type*} (θ : Ω → Ω) (φ : Ω × X → X) : Ω × X → Ω × X :=
  fun (ω, x) => (θ ω, φ (ω, x))

/-- The two-point motion Θ₂, advancing both fiber points over the same base point. -/
def twoPointMotion {Ω X : Type*} (θ : Ω → Ω) (φ : Ω × X → X) :
    Ω × (X × X) → Ω × (X × X) :=
  fun (ω, x, y) => (θ ω, φ (ω, x), φ (ω, y))

/--
Julian Newman, https://mathoverflow.net/questions/288037

For the skew product over a mixing, measurably invertible base, does
ergodicity of the shared-base two-point motion imply ergodicity of the
ordinary Cartesian square under the independent product measure?

The opening sentences specify Polish spaces and Borel measurability.
The base map is a measurable equivalence, and mixing means measure preservation
and convergence of measurable-set correlations along the natural-number iterates.
The sentence introducing φ assumes joint measurability.
The two displayed integral formulas use `Measure.compProd` with a Markov
kernel `κ` for the conditional probabilities and `κ.prod κ` for their
pointwise self-product. The conditional probabilities
are represented by a probability-valued version defined at every base point.
The paragraph introducing μ gives its probability and invariance assumptions.
The first blockquote question uses Mathlib's `Ergodic` for both maps and
specifies the ordinary product of μ with itself in the conclusion.

Not stated here: the conditional follow-up asking for natural additional
conditions, since the title asks for the unconditional implication.

Exact numerical controls used cylinder events for a two-sided fair-bit
Bernoulli base shift and a one-sided fair-bit fiber shift. The event that all
base and fiber bits at coordinate zero are one has mass 1/8 in the shared-base
motion and 1/16 in the Cartesian square. At lags 1 through 3, the intersection
with its iterated preimage had mass 1/64 and 1/256 respectively, the corresponding
squared masses. With a singleton base and a uniform two-point flip in the fiber,
the preimage of the diagonal equaled the diagonal and its mass was 1/2,
so the two-point ergodicity hypothesis fails in that control.
-/
theorem main :
    ∀ {Ω X : Type*}
      [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (P : Measure Ω) [IsProbabilityMeasure P] (θ : Ω ≃ᵐ Ω) (φ : Ω × X → X)
      (μ : Measure (Ω × X)) [IsProbabilityMeasure μ] (κ : Kernel Ω X) [IsMarkovKernel κ],
        StronglyMixing (θ : Ω → Ω) P →
        Measurable φ →
        MeasurePreserving (skewProduct θ φ) μ μ →
        μ = P.compProd κ →
        Ergodic (twoPointMotion θ φ) (P.compProd (κ.prod κ)) →
        Ergodic (Prod.map (skewProduct θ φ) (skewProduct θ φ)) (μ.prod μ) := by
  sorry

end OMA.S_mo_288037
