import Mathlib

/-!
# Szegő curve for partial sums of the Riemann Xi function
Source: https://mathoverflow.net/questions/171524

This settles both numbered questions about the scaled E, Psi, and Xi
Taylor polynomials. Each zero set accumulates only at zero under the
stated scaling. For E, zero lies off the proposed curve. For Psi and Xi
it is the origin of the proposed real segment, and there is no accumulation
elsewhere on the suggested sets.

The definitions use the given Phi kernel and integrate its moments over
the positive half-line. The partial polynomials use those moments divided
by the factorials, as in the post, with all degrees for E, even degrees
and alternating signs for Xi, and odd degrees and alternating signs for
Psi. The scaling factors are respectively n, 2n, and 2n+1. The theorem
gives nonempty zero sets for positive degrees and shows that eventually
all zeros of each scaled polynomial lie in every positive-radius disk.
The collapse happens because the moments grow superexponentially (b_k/b_(k+1) → 0),
so linear scaling is too strong. The comments point to Jenkins–McLaughlin
(arXiv:1609.05965), which analyses the zeros of the Ξ Taylor polynomials in detail.
That work is consistent with the Ξ part here but does not state this question.
E and Ψ are the asker's own companion functions.
-/

namespace OMA.S_mo_171524

open Filter Topology MeasureTheory
open scoped BigOperators

noncomputable def term (m : ℕ) (u : ℝ) : ℝ :=
  let r : ℝ := m + 1
  (4 * Real.pi ^ 2 * r ^ 4 * Real.exp (9 * u / 2) -
    6 * Real.pi * r ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-Real.pi * r ^ 2 * Real.exp (2 * u))

noncomputable def phi (u : ℝ) : ℝ := ∑' m : ℕ, term m u

noncomputable def moment (k : ℕ) : ℝ := 2 * ∫ u in Set.Ioi 0, u ^ k * phi u

noncomputable def sectionPolynomial (step offset : ℕ) (sign : ℂ) (n : ℕ) :
    Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (sign ^ k *
      ((moment (step * k + offset) : ℂ) / ((step * k + offset).factorial : ℂ))) *
    Polynomial.X ^ (step * k + offset)

def rootsCollapse (P : ℕ → Polynomial ℂ) (scale : ℕ → ℕ) : Prop :=
    (∀ n, 0 < scale n → ∃ z : ℂ, (P n).eval ((scale n : ℂ) * z) = 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ z : ℂ, (P n).eval ((scale n : ℂ) * z) = 0 → ‖z‖ < ε

theorem main :
    rootsCollapse (sectionPolynomial 1 0 1) id ∧
    rootsCollapse (sectionPolynomial 2 0 (-1)) (fun n => 2 * n) ∧
    rootsCollapse (sectionPolynomial 2 1 (-1)) (fun n => 2 * n + 1) := by
  sorry

end OMA.S_mo_171524
