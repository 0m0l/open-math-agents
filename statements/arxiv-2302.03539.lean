import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Module.LinearMap.Defs

open scoped ENNReal

open MeasureTheory

namespace OMA.S_arxiv_2302_03539

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Graph (f : X → Y) := {p : X × Y // f p.1 = p.2}

def graphMap (f : X → Y) (x : X) : Graph f := ⟨(x, f x), rfl⟩

def first {f : X → Y} (p : Graph f) : X := p.val.1

variable {G H : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

def graphAction (ρ : G →* H) (f : X → Y)
    (hf : ∀ g : G, ∀ x, f (g • x) = ρ g • f x) (g : G) (p : Graph f) : Graph f :=
  ⟨(g • p.val.1, ρ g • p.val.2), (hf g p.val.1).trans (congrArg (ρ g • ·) p.property)⟩

/-- The density equation for a conformal probability measure. -/
def Conformal {D : Type*} [MeasurableSpace D] (action : G → D → D)
    (density : G → D → ℝ≥0∞) (μ : Measure D) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ g, μ.map (action g) = μ.withDensity (density g)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def weight (ψ : E →ₗ[ℝ] ℝ) (β : G → X → E) (g : G) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ψ (β g x)))

/-- Proposition 4.5 in measurable form. On the self-joining graph, the lifted linear
form evaluates the Busemann cocycle through its first coordinate. Graph pushforward
carries first-factor conformal probabilities to conformal probabilities for this lifted
form, and every such graph probability comes from the first factor. -/
theorem main : ∀ (ρ : G →* H) (f : X → Y) (hf : Measurable f)
    (heq : ∀ g : G, ∀ x, f (g • x) = ρ g • f x)
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (ψ : E →ₗ[ℝ] ℝ) (β : G → X → E), (∀ g, Measurable (weight ψ β g)) →
    (∀ μ : Measure X, Conformal (fun g x => g • x) (weight ψ β) μ →
      Conformal (graphAction ρ f heq) (fun g p => weight ψ β g (first p))
        (μ.map (graphMap f))) ∧
    (∀ ν : Measure (Graph f),
      Conformal (graphAction ρ f heq) (fun g p => weight ψ β g (first p)) ν →
      ∃ μ : Measure X, Conformal (fun g x => g • x) (weight ψ β) μ ∧
        μ.map (graphMap f) = ν) := by sorry

end OMA.S_arxiv_2302_03539
