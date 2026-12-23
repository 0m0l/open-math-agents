import Mathlib

/-!
# Trigonometric polynomials are not dense in H¹(0, 1)

Source: https://mathoverflow.net/questions/200670 (Sobolev space for manifold with boundary;
unanswered). The question asks, for the closed interval [0, 1], for smooth functions that are
(1) orthogonal in L²_k for all k and (2) whose finite linear combinations approximate every
function of L²_k = H^k(0, 1) in the L²_k norm. A comment answers: for this special case it is
just e^{2πinx}.

The claim of the comment stated here is (2) for k = 1, tested on C¹ functions: every C¹
function f : ℝ → ℂ can be approximated on [0, 1] in the H¹ norm
‖f - P‖² = ∫₀¹ |f - P|² + ∫₀¹ |f' - P'|² by trigonometric polynomials
P(x) = Σ_{n ∈ S} c_n e^{2πinx} (S a finite set of integers). Density of these functions in
H¹(0, 1) would give this, since C¹ functions on [0, 1] lie in H¹(0, 1); density in H^k for
k ≥ 1 would give it too, since the H^k norm dominates the H¹ norm. Orthogonality (1) is not
in question here.

Credit: @yhay81
-/

namespace OMA.S_mo_200670

open Complex

/-- The trigonometric polynomial Σ_{n ∈ S} c_n e^{2πinx}. -/
noncomputable def trig (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ S, c n * exp (2 * Real.pi * I * n * x)

/-- The comment's claim (density in H¹(0, 1)), for C¹ functions. -/
theorem main : ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → ∀ ε : ℝ, 0 < ε →
    ∃ (S : Finset ℤ) (c : ℤ → ℂ),
      (∫ x in (0 : ℝ)..1, ‖f x - trig S c x‖ ^ 2) +
        (∫ x in (0 : ℝ)..1, ‖deriv f x - deriv (trig S c) x‖ ^ 2) < ε := by sorry

end OMA.S_mo_200670
