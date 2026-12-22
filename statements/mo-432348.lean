import Mathlib

/-!
# Can all marginal time moments determine the two competing-clock statistics?

Source: https://mathoverflow.net/questions/432348
Credit: @dr-jun

Both integrals in the original question assume independence. Fix the recovery
clock to have the uniform density on [0,1]. Even its entire known law, together
with all raw moments of a positive event time with a density, determines
neither integral. The same pair of densities separates both statistics.
All integrals here use elapsed time itself. Stieltjes' classical construction
is described in Remark 11.1 of https://doi.org/10.1214/10-PS160.
-/

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_432348

def density (f : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 ≤ f t) ∧ (∫ t in Ioi 0, f t) = 1 ∧
  ∀ k : ℕ, IntegrableOn (fun t : ℝ => t^k * f t) (Ioi 0)

def mom (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ t in Ioi 0, t^k * f t

/-- The survival probability for an independent uniform recovery time on [0,1]
is 1-t on that interval and zero afterwards. The weights k=0 and k=1 give
respectively the event probability and its unnormalized first time moment. -/
def event (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t^k * f t * (1-t)

theorem main : ∃ f g : ℝ → ℝ, density f ∧ density g ∧
    (∀ k, mom f k = mom g k) ∧ (∀ k, event f k < event g k) := by
  sorry

end OMA.S_mo_432348
