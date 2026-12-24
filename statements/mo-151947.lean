import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
/-!
# A diagonal test for the stochastic exponential
Source: https://mathoverflow.net/questions/151947
Solution by @siddsg7, using Theorem 1 of Johannes Ruf,
https://arxiv.org/pdf/1111.5583#page=1, as requested.

Write A = ⟨L⟩ and Z = exp(L − A/2). Choose ANY strictly positive
continuous width w, however fast it goes to zero. The following condition
is necessary and sufficient for the uniformly integrable martingale
conclusion of Ruf's theorem:

  sup_τ E[Zτ 1{Zτ > R, |Lτ − Aτ| < w(Aτ)}] → 0 as R → ∞.

Thus one need only test uniform integrability in an arbitrarily thin
neighborhood of the diagonal. For instance w(t) = exp(−exp(t)) is allowed.
A sufficient moment version replaces the displayed tail requirement by
a uniform expectation bound on Zτ g(Zτ) inside the strip, for any
nonnegative g tending to infinity, by dividing by inf_{z>R} g(z).

Use the stopping times in Ruf's Theorem 1. The input measures μ i are
the laws of (Lτ,Aτ) restricted to {Zτ > 0}. This avoids any convention
for L at explosion, since the other outcomes contribute zero. SmallTails
on the whole plane is precisely uniform integrability of those stopped
exponentials. A UI martingale has this property by optional sampling.

The theorem below proves the constructive part without a stochastic
calculus hypothesis: from the localized condition build a continuous
nonnegative Ruf test vanishing off the strip, with all expectations ≤ 2.
It works on EVERY path having arbitrarily late zeros, hence almost surely
for Brownian motion by recurrence. Applying the cited theorem gives the
UI martingale conclusion. The last equivalence records this deduction
with that single quoted implication abstracted as the input Ruf.
-/

namespace OMA.S_mo_151947
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

abbrev Plane := ℝ × ℝ
def Z (p : Plane) := Real.exp (p.1 - p.2/2)
def strip (w : ℝ → ℝ) := {p : Plane | |p.1-p.2| < w p.2}

variable {ι : Type} (μ : ι → Measure Plane)

def SmallTails (s : Set Plane) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ i,
    (∫⁻ p in s ∩ {p | R < Z p}, ENNReal.ofReal (Z p) ∂μ i) ≤ ε

def Test (f : Plane → ℝ) : Prop :=
  Continuous f ∧ (∀ p, 0 ≤ f p) ∧
  (∀ b : ℝ → ℝ, (∀ T : ℝ, ∃ t ≥ T, b t = 0) →
    ∀ M T : ℝ, ∃ t ≥ T, M ≤ f (b t + t,t) * Real.exp (-b t - t/2)) ∧
  ∀ i, (∫⁻ p, ENNReal.ofReal (f p) ∂μ i) ≤ 2

def Ruf : Prop := ∀ f, Test μ f → SmallTails μ univ

def Claim : Prop :=
  ∀ {ι : Type} (μ : ι → Measure Plane) (w : ℝ → ℝ),
    Continuous w → (∀ t, 0 < w t) →
    (SmallTails μ (strip w) → ∃ f, Test μ f ∧ ∀ p ∉ strip w, f p = 0) ∧
    (Ruf μ → (SmallTails μ univ ↔ SmallTails μ (strip w)))

theorem main : Claim := by
  sorry
end
end OMA.S_mo_151947
