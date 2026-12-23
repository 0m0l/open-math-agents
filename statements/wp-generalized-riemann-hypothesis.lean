import Mathlib

/-!
# The generalized Riemann hypothesis

Source: <https://en.wikipedia.org/wiki/Generalized_Riemann_hypothesis>
(reached from the Open Problem Garden / Wikipedia "not formalized" list).

The generalized Riemann hypothesis extends the Riemann hypothesis from the Riemann zeta
function to all Dirichlet L-functions: every nontrivial zero of every Dirichlet L-function
has real part `1 / 2`.

Modelling choices, all forced by the wording of the sources:

* A Dirichlet character modulo `N` is Mathlib's `DirichletCharacter ℂ N`, with `N ≥ 1`
  (the `NeZero N` instance). Mathlib's `DirichletCharacter.LFunction` is the analytic
  continuation of the Dirichlet series `∑ χ n / n ^ s`, which is the `L(χ, s)` of the
  statement; it agrees with the naive series on `1 < re s`.
* "Nontrivial zero" means a zero in the open critical strip `0 < re s < 1`, i.e. a zero
  that is not one of the trivial zeros at the nonpositive integers; the hypothesis
  `0 < s.re` and `s.re < 1` is exactly this.
* "Lies on the critical line" is `s.re = 1 / 2`.
* The statement is made for every modulus `N ≥ 1` and every character mod `N`, since the
  sources quantify over all Dirichlet characters. The case `N = 1` is the Riemann
  hypothesis itself (`LFunction` of the unique character mod `1` is `riemannZeta`).
-/

namespace OMA.S_wp_generalized_riemann_hypothesis

/-- The generalized Riemann hypothesis: every zero of the L-function of a Dirichlet
character in the open critical strip `0 < re s < 1` has real part `1 / 2`. -/
theorem main :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
  sorry

end OMA.S_wp_generalized_riemann_hypothesis
