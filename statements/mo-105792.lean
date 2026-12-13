import Mathlib

/-!
# A nonclosed weak graph limit of symmetric operators
Source: https://mathoverflow.net/questions/105792

The post asks for an example of symmetric operators whose weak graph limit exists as an
operator and is not closed. We use bounded rank-one operators and zero operators on complex
square-summable sequences with two coordinate sets. The limit acts by zero on its dense
nonclosed domain. The graph relation uses simultaneous weak convergence of the input and
output along the entire sequence, as defined by Reed and Simon, volume I, revised edition,
p. 294. The assertion in that edition and the comment on the post give no example.
-/

namespace OMA.S_mo_105792

open Filter
open scoped Topology

noncomputable abbrev H := lp (fun _ : ℕ ⊕ ℕ => ℂ) 2

def weakGraph (A : ℕ → H →L[ℂ] H) : Set (H × H) :=
  {p | ∃ u : ℕ → H,
    Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H p.1)) ∧
    Tendsto (fun n => toWeakSpace ℂ H (A n (u n))) atTop (𝓝 (toWeakSpace ℂ H p.2))}

theorem main : ∃ (A : ℕ → H →L[ℂ] H) (B : H →ₗ.[ℂ] H),
    (∀ n, (A n).toLinearMap.IsSymmetric) ∧ Dense (B.domain : Set H) ∧
    weakGraph A = (B.graph : Set (H × H)) ∧ ¬ IsClosed (B.graph : Set (H × H)) := by
  sorry

end OMA.S_mo_105792
