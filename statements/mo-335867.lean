import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# An integral in topological vector spaces without local convexity

Source: https://mathoverflow.net/questions/335867
Credit: @PianothShaveck (astra63-statement-A, gpt-6.3-astra)

The question asks for a general theory, with scalar measure and vector integrand.
Here is one answer, a uniform version of integration by finite measurable partitions.
We use probability laws (rescale for finite positive measures) and arbitrary complete
Hausdorff real TVS, including underlying real spaces of complex TVS. No duals are used.
A partition is a measurable finite-range colouring. A quadrature can split the mass
of each colour in any way among finitely many points of that colour. One partition
must work for all laws at a given accuracy. We characterize precisely the domain of
this integral by a geometric oscillation condition on the function alone. In particular
one must control convex combinations, as emphasized in the discussion on MO.
This is not a claim about Grothendieck's historical construction.
-/

open Filter MeasureTheory Set Topology
noncomputable section
namespace OMA.S_mo_335867

abbrev Law (X : Type) [MeasurableSpace X] := {μ : Measure X // IsProbabilityMeasure μ}

structure Rule (X : Type) where
  ι : Type
  fin : Fintype ι
  w : ι → ℝ
  node : ι → X
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

instance {X : Type} (q : Rule X) : Fintype q.ι := q.fin

variable {X E : Type} [MeasurableSpace X] [AddCommGroup E] [Module ℝ E]

def Matches (μ : Law X) (p : SimpleFunc X ℕ) (q : Rule X) : Prop :=
  ∀ s : Set ℕ, (∑ i, s.indicator (fun _ => ENNReal.ofReal (q.w i)) (p (q.node i))) =
    μ.val (p ⁻¹' s)

def sample (f : X → E) (q : Rule X) : E := ∑ i, q.w i • f (q.node i)

variable [UniformSpace E]

def HasIntegral (f : X → E) (I : Law X → E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ p : SimpleFunc X ℕ, ∀ μ q, Matches μ p q → sample f q - I μ ∈ U

def Controlled (f : X → E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ p : SimpleFunc X ℕ,
    convexHull ℝ {z | ∃ x y, p x = p y ∧ f x - f y = z} ⊆ U

theorem main : ∀ (X E : Type) [MeasurableSpace X] [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [CompleteSpace E],
    (∀ f : X → E, Controlled f ↔ ∃! I, HasIntegral f I) ∧
    (∀ (p : SimpleFunc X ℕ) (g : ℕ → E),
      HasIntegral (g ∘ p) (fun μ => ∑ k ∈ p.range, μ.val.real (p ⁻¹' {k}) • g k)) ∧
    ∀ (f g : X → E) (I J : Law X → E) (a : ℝ), HasIntegral f I → HasIntegral g J →
      HasIntegral (fun x => a • f x + g x) (fun μ => a • I μ + J μ) := by
  sorry

end OMA.S_mo_335867
