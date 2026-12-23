import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_136668

open scoped BigOperators

def circulation {I W : Type*} [Fintype I] [Fintype W]
    (inc : I ⊕ W → ℝ) (inside : I → ℝ) (wall : W → ℝ) : ℝ :=
  ∑ e, inc e * Sum.elim inside wall e

/-- Hao, https://mathoverflow.net/q/136668. Elcott, Tong, Kanso, Schröder and
Desbrun, https://geometry.caltech.edu/pubs/ETKSD07.pdf, sections 2.3 and 4.5.
The incidence coefficients encode the oriented segments of one dual face.
By the discrete Stokes rule the full sum is its integral vorticity. A zero
wall velocity gives zero wall circulation in the viscous case. In the
inviscid case the stored integral vorticity recovers the net wall contribution
by subtraction. A nonzero wall incidence makes the total underdetermined
by the interior edge integrals alone. The calculation starts from the
transported edge integrals and the stored face value. -/
theorem main : ∀ {I W : Type*} [Fintype I] [Fintype W]
    (inc : I ⊕ W → ℝ) (inside : I → ℝ),
    let known := ∑ i, inc (.inl i) * inside i
    circulation inc inside (fun _ => 0) = known ∧
    (∀ (wall : W → ℝ) (stored : ℝ), stored = circulation inc inside wall →
      (∑ j, inc (.inr j) * wall j) = stored - known ∧
      ∀ c : ℝ, stored = known + c → c = ∑ j, inc (.inr j) * wall j) ∧
    (∀ j : W, inc (.inr j) ≠ 0 →
      ∃ w v : W → ℝ, circulation inc inside w ≠ circulation inc inside v) := by
  sorry

end OMA.S_mo_136668
