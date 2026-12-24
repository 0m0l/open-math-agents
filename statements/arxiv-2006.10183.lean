import Mathlib

/-!
# Limits of normalized maximal Young and Schur graph dimensions

Vasilii Duzhin and Nikolay Vasilyev, *Asymptotic behaviour of normalized
dimensions of standard and strict Young diagrams – growth and oscillations*,
§§1.1–1.2 and 5.3. The ordinary maximum is now covered by Aggarwal and
Elboim (arXiv:2605.25995, Theorem 1.1).

Source: https://arxiv.org/pdf/2006.10183#page=3
-/

namespace OMA.S_arxiv_2006_10183

open Filter
open scoped Topology

/-- A partition of n is represented by column heights in decreasing order,
with zero columns appended to length n. -/
def IsShape {n : ℕ} (h : Fin n → Fin (n + 1)) : Prop :=
  Antitone h ∧ ∑ i, (h i : ℕ) = n

/-- The hook length of box j in column i counts this box, the boxes above it
in its column, and the boxes in the same row in the columns to its right. -/
def hook {n : ℕ} (h : Fin n → Fin (n + 1)) (i : Fin n) (j : ℕ) : ℕ :=
  (h i : ℕ) - j + (Finset.univ.filter (fun k : Fin n => i < k ∧ j < (h k : ℕ))).card

/-- The maximum ordinary diagram dimension at level n of the Young graph,
using the hook-length formula. -/
noncomputable def ordinaryMax (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ h : Fin n → Fin (n + 1), IsShape h ∧
    d = (n.factorial : ℝ) /
      (∏ i : Fin n, ∏ j ∈ Finset.range (h i : ℕ), (hook h i j : ℝ))}

/-- The maximum Schur graph dimension at level n. A strict diagram is
specified by its set of distinct positive column heights. Each pair of
heights a > b contributes exactly one factor (a-b)/(a+b) in equation (1). -/
noncomputable def strictMax (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ s : Finset ℕ, (∀ a ∈ s, 0 < a) ∧ (∑ a ∈ s, a) = n ∧
    d = (n.factorial : ℝ) / (∏ a ∈ s, (a.factorial : ℝ)) *
      (∏ a ∈ s, ∏ b ∈ s.filter (· < a), ((a : ℝ) - b) / ((a : ℝ) + b))}

/-- The levelwise maxima in the ordinary and strict partition graphs each
have a finite normalized limit. The strict normalization is equation (2). -/
theorem main :
    (∃ c : ℝ, Tendsto (fun n : ℕ =>
      (Real.log (n.factorial : ℝ) / 2 - Real.log (ordinaryMax n)) / Real.sqrt n)
      atTop (𝓝 c)) ∧
    (∃ c : ℝ, Tendsto (fun n : ℕ =>
      (Real.log (n.factorial : ℝ) / 2 - (n : ℝ) * Real.log 2 / 2 -
        Real.log (strictMax n)) / Real.sqrt n) atTop (𝓝 c)) := by
  sorry

end OMA.S_arxiv_2006_10183
