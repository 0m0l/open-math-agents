import Mathlib

/-!
# Uniform convergence of the best L_1 approximations by polynomials

Source: https://mathoverflow.net/questions/222829
Credit: @Aryan-Poonacha

The question (MathOverflow 222829), quoted:

  Let `P_n` be the vector space of real multivariate polynomials in `d` variables of total degree
  no more than `n` and let `f ∈ C(X)`, where `X ⊂ ℝ^d` is compact. Let `(p_n)_{n=1}^∞` be a
  sequence of the best `L_1` approximations of `f` from `P_n`, i.e.,
  `p_n ∈ argmin_{p ∈ P_n} ‖p - f‖_{L_1(X)}`.
  Does this sequence converge uniformly to `f` on `X`? If not in general, what further
  assumptions have to be made on `f` or `X` in order for uniform convergence to take place?

Answer: not in general. `main` states the negation of the claim as asked, for all compact `X`,
all continuous `f` and all sequences of best `L_1` approximations. (The counterexample used is
`d = 1`, `X = [-1,1] ∪ {2}`, `f(x) = max(0, x - 1)` and `p_n = 0`: the `L_1(X)` norm does not see
the isolated point `2`, where `f(2) = 1`. So some assumption on `X` is needed, for instance that
every nonempty relatively open subset of `X` has positive measure.)

Asks left out: the second question (which further assumptions on `f` or `X` give uniform
convergence), which is open-ended.

The question had no accepted answer (and no answer or comment at all) when read on 2026-11-29
(UTC). The answer and the proof here are this submission's own, not taken from the source.

Conventions:
* `ℝ^d` is `Fin d → ℝ`, and `‖g‖_{L_1(X)} = ∫_X |g|` for the Lebesgue measure restricted to `X`.
* `f ∈ C(X)`: `f` is given on all of `ℝ^d` and continuous on `X`; only its values on `X` matter.
* The sequence `(p_n)` starts at `n = 1`, as in the source.
-/

namespace OMA.S_mo_222829

open Filter MeasureTheory

theorem main : ¬ (∀ (d : ℕ) (X : Set (Fin d → ℝ)), IsCompact X →
    ∀ f : (Fin d → ℝ) → ℝ, ContinuousOn f X →
    ∀ p : ℕ → MvPolynomial (Fin d) ℝ,
      (∀ n : ℕ, 1 ≤ n → (p n).totalDegree ≤ n ∧
        ∀ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ n →
          (∫ x, |MvPolynomial.eval x (p n) - f x| ∂(volume.restrict X)) ≤
            ∫ x, |MvPolynomial.eval x q - f x| ∂(volume.restrict X)) →
      TendstoUniformlyOn (fun n x => MvPolynomial.eval x (p n)) f atTop X) := by
  sorry

end OMA.S_mo_222829
