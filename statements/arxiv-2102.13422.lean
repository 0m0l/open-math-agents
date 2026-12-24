import Mathlib

/-!
# Existence and multiplicity of bound state solutions to a Kirchhoff type equation with a general nonlinearity

Zhisu Liu, Haijun Luo and Jianjun Zhang, Remark following hypotheses (f1)-(f3)
in Section 1.1 (Our results).
https://arxiv.org/abs/2102.13422
Credit: @pankajarm

What is stated: the paper's remark that hypotheses (f1)-(f3) force 2 < μ ≤ p < 6.
Let p ∈ (2,6), μ > 2, and f : ℝ → ℝ continuous with
(f1) f(u)/u → 0 as u → 0,
(f2) limsup_{|u|→∞} |f(u)| / |u|^(p-1) < ∞, i.e. |f(u)|/|u|^(p-1) is bounded
above along the cocompact filter of ℝ,
(f3) u f(u) ≥ μ F(u) > 0 for u ≠ 0, where F(u) = ∫_0^u f(s) ds.
Then 2 < μ ≤ p < 6.
Reading choices: the limsup finiteness in (f2) is expressed as IsBoundedUnder (≤)
for the cocompact filter (|u| → ∞); F is the interval integral from 0 to u.
-/

namespace OMA.S_arxiv_2102_13422

open Filter Topology

theorem main : ∀ (p μ : ℝ) (f : ℝ → ℝ),
    2 < p → p < 6 → 2 < μ → Continuous f →
    Tendsto (fun u => f u / u) (𝓝[≠] 0) (𝓝 0) →
    IsBoundedUnder (· ≤ ·) (cocompact ℝ) (fun u => |f u| / |u| ^ (p - 1)) →
    (∀ u : ℝ, u ≠ 0 →
      u * f u ≥ μ * (∫ s in (0 : ℝ)..u, f s) ∧ μ * (∫ s in (0 : ℝ)..u, f s) > 0) →
    2 < μ ∧ μ ≤ p ∧ p < 6 := by
  sorry

end OMA.S_arxiv_2102_13422
