import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Orthogonality for a linearized semilinear Dirichlet problem

Source: https://mathoverflow.net/questions/133996 (Craig)
Credit: @samuelkahessay

The question in the last paragraph fixes λ and asks whether the asserted
solvability for every bounded f can be compatible with orthogonality to v.
We state the obstruction, allowing for the exception v = 0. No estimate in
the parameter is asked for. At fixed λ the weights are bounded above and
away from zero. We use the symmetric weak Dirichlet reading of the equation,
and the gradient inner product on H₀¹. Smooth boundary data here mean smooth
in Ω, continuous up to the boundary, with the indicated boundary values.

We characterize H₀¹(Ω) by its Hilbert completion property. The embedding J
into L²(Ω) contains every compactly supported smooth test function, these
tests are dense in H, and on them the Dirichlet inner product is specified
by Green's formula. This fixes the metric on the dense test space, hence
the entire completion up to isometry. All L² functions and integrals use
Lebesgue measure restricted to Ω. Since Ω is bounded, L∞ is represented
by exactly those L² classes whose essential supremum is finite.
-/

namespace OMA.S_mo_133996

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

abbrev Rn (n : ℕ) := Fin n → ℝ

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev vol (Ω : Set (Rn n)) := (volume : Measure (Rn n)).restrict Ω
abbrev Sq (Ω : Set (Rn n)) := Lp ℝ 2 (vol Ω)

def test (Ω : Set (Rn n)) (t : Rn n → ℝ) : Prop :=
  ContDiff ℝ ∞ t ∧ HasCompactSupport t ∧ tsupport t ⊆ Ω

/-- Minus the trace of the Hessian in standard coordinates. -/
def negLap (t : Rn n → ℝ) (x : Rn n) : ℝ :=
  -∑ i : Fin n, fderiv ℝ (fderiv ℝ t) x (Pi.single i 1) (Pi.single i 1)

def core (Ω : Set (Rn n)) (J : H →L[ℝ] Sq Ω) : Set H :=
  {u | ∃ t : Rn n → ℝ, test Ω t ∧ ⇑(J u) =ᵐ[vol Ω] t}

def dirichlet (Ω : Set (Rn n)) (J : H →L[ℝ] Sq Ω) : Prop :=
  Function.Injective J ∧
  (∀ t, test Ω t → ∃ u, ⇑(J u) =ᵐ[vol Ω] t) ∧
  Dense (core Ω J) ∧
  ∀ t, test Ω t → ∀ u, ⇑(J u) =ᵐ[vol Ω] t → ∀ w,
    inner ℝ u w = ∫ x, negLap t x * (J w) x ∂vol Ω

def form {Ω : Set (Rn n)} (J : H →L[ℝ] Sq Ω) (C : Rn n → ℝ) (u w : H) : ℝ :=
  inner ℝ u w - ∫ x, C x * (J u) x * (J w) x ∂vol Ω

theorem main : ∀ (n : ℕ), 0 < n → ∀ (Ω : Set (Rn n)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → 0 ∈ Ω →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : H →L[ℝ] Sq Ω), dirichlet Ω J →
    ∀ C : Rn n → ℝ, ContDiffOn ℝ ∞ C Ω → (∀ x ∈ Ω, 0 < C x) →
    ∀ (v : H) (V : Rn n → ℝ), ⇑(J v) =ᵐ[vol Ω] V →
      ContDiffOn ℝ ∞ V Ω → ContinuousOn V (closure Ω) → EqOn V 0 (frontier Ω) →
    (∀ f : Sq Ω, MemLp ⇑f ∞ (vol Ω) → ∃ u : H,
      inner ℝ u v = 0 ∧ ∀ w : H,
        Integrable (fun x => C x * (J u) x * (J w) x) (vol Ω) ∧
        form J C u w = inner ℝ f (J w)) →
    v = 0 := by
  sorry

end
end OMA.S_mo_133996
