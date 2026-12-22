import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MO 270431. A distributional Green kernel as a module retraction

https://mathoverflow.net/questions/270431

Fix an open real interval Ω with coordinate x. Adopt the right-inverse
convention with compactly supported smooth inputs, without boundary conditions.
Use kernels K = continuous maps from test functions into distributions,
linear over the reals. The identity kernel δ has pairing ∫ f(x)g(x)dx.
This pairing uses the coordinate density: intrinsically one must account
for the input density when writing the Schwartz kernel. Off-diagonal values
alone do not encode the diagonal source.

Take D to be the ring of analytic differential operators on Ω acting on K
in the output variable x. We prove a description valid for every such action,
even for any unital ring acting on K. A Green kernel is a retraction onto K
of the presentation (K ⊕ D)/D(δ,-P), evaluated at the added generator.
Indeed its value G gives the rule [(u,Q)] ↦ u + QG. The quotient by the
image of K is the cyclic presentation D/DP. We also identify exactly the
ambiguity between two kernels with Hom_D(D/DP,K). No existence or uniqueness
of a Green kernel without a choice of side, kernel class and boundary
conditions is presumed.
-/
open TopologicalSpace
open scoped Distributions
namespace OMA.S_mo_270431
abbrev Kern (Ω : Opens ℝ) := 𝓓'(Ω, 𝓓'(Ω, ℝ))
variable {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]

def Diagonal (δ : Kern Ω) : Prop :=
  ∀ f g : 𝓓(Ω, ℝ), δ f g = ∫ x : ℝ, f x * g x

def Green (P : D) (G : Kern Ω) : Prop :=
  ∀ f g : 𝓓(Ω, ℝ), (P • G) f g = ∫ x : ℝ, f x * g x

noncomputable abbrev Rel (P : D) (δ : Kern Ω) := Submodule.span D ({(δ, -P)} : Set (Kern Ω × D))
abbrev Cyclic (P : D) := Submodule.span D ({P} : Set D)

def Retracts (P : D) (δ G : Kern Ω) (r : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω) :=
  (∀ u, r ((Rel P δ).mkQ (u,0)) = u) ∧ r ((Rel P δ).mkQ (0,1)) = G

theorem main : ∀ {D : Type} [Ring D] (Ω : Opens ℝ) [Module D (Kern Ω)]
    (P : D) (δ : Kern Ω), Diagonal δ →
    (∀ G : Kern Ω, Green P G ↔ ∃! r, Retracts P δ G r) ∧
    (∀ G : Kern Ω, Green P G → ∀ H : Kern Ω,
      Green P H ↔ ∃! f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω,
        H = G + f ((Cyclic P).mkQ 1)) := by
  sorry
end OMA.S_mo_270431
