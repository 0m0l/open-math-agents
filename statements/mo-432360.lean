import Mathlib

/-!
# The cumulative disease-free error in the switching SIR question

Source: https://mathoverflow.net/questions/432360
Credit: @dr-jun

We answer the specific sufficiency question for the *unnormalized* integral in the
display attributed to Theorem 3.1 in the MathOverflow question. Specialize to one regime,
all five demographic/epidemic rates equal to one, and zero Brownian and jump coefficients.
Equivalently any finite regime chain may be used with these same coefficients in every
state. The expected integral is then the deterministic integral. The printed reproduction
number is 1/3, the printed minimum is 2, and its noise bound is zero.

The two-sided bound below applies for strictly positive initial data (1,1,1). It
separates accumulated error from its time average. A second, explicit disease-free
trajectory witnesses the obstruction on the boundary of the nonnegative cone as well.
The claim concerns the displayed question, not a differently normalized paper theorem.
-/

namespace OMA.S_mo_432360

open Filter
open scoped Topology

def SIR (S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    0 ≤ S t ∧ 0 ≤ I t ∧ 0 ≤ R t ∧
    HasDerivAt S (1 - S t * I t - S t) t ∧
    HasDerivAt I (S t * I t - 3 * I t) t ∧
    HasDerivAt R (I t - R t) t

noncomputable def cumulative (S I R : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((S t - 1)^2 + (I t)^2 + R t)

theorem main :
    (let r : ℝ := 1 * 1 / (1 * (1 + 1 + 1))
     0 < r ∧ r < 1 ∧
       min (2 : ℝ) (min (2 * (1 - r) * (2 + 1 + 1) / r) (2 * (1 + 1 + 1))) = 2) ∧
    (∀ S I R : ℝ → ℝ, SIR S I R → S 0 = 1 → I 0 = 1 → R 0 = 1 →
      (∀ T : ℝ, 0 ≤ T → 1 - Real.exp (-T) ≤ cumulative S I R T ∧
        cumulative S I R T ≤ 5 / 2) ∧
      Tendsto (fun T : ℝ => cumulative S I R T / T) atTop (𝓝 0) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, cumulative S I R T ≤ ε)) ∧
    (SIR (fun _ => 1) (fun _ => 0) (fun t => Real.exp (-t)) ∧
      ∀ T : ℝ, 0 ≤ T →
        cumulative (fun _ => 1) (fun _ => 0) (fun t => Real.exp (-t)) T =
          1 - Real.exp (-T)) := by
  sorry

end OMA.S_mo_432360
