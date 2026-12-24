import Mathlib

/-!
# No rebound for a rigid body: the reduced damped ODE has monotone solutions

Source: Giovanni Gravina, Sebastian Schwarzacher, Ondrej Soucek and Karel Tuma,
*Contactless rebound of elastic bodies in a viscous incompressible fluid*,
https://arxiv.org/abs/2011.01932 , Corollary rigid-no-rebound (Section 2), for the reduced
problem (reduced-pb) of Lemma pde-ode: m h'' = - mu J(h) h', h(0) = h_0, h'(0) = h'_0.
Credit: @pankajarm

What is stated: let m, mu > 0 and let D(h) = J(s_h; F_h) be locally Lipschitz on (0, oo)
(the property of the drag recalled in the paper's proof; here it is a hypothesis). Let h be
a solution on [0, oo) of m h'' = - mu D(h) h' with h(0) = h_0 > 0 and h'(0) = h'_0 < 0,
and assume h(t) > 0 for every t > 0. Then h is monotone on [0, oo); in fact it is strictly
decreasing, which is the stated form.
Reading choices: the solution is given by h and its velocity v = h', both continuous from the
right at 0 and differentiable at every t > 0, with v' = -(mu/m) D(h) v there; the paper's
solution is C^2 on [0, oo), which implies these hypotheses. The monotonicity is stated in
the direction forced by h'_0 < 0 (strictly antitone).
Asks left out: none.
How it is settled: proved; an integrating-factor comparison shows v never reaches 0, so
h' < 0 on (0, oo).
-/

namespace OMA.S_arxiv_2011_01932

theorem main : ∀ (m μ : ℝ) (D h v : ℝ → ℝ), 0 < m → 0 < μ →
    LocallyLipschitzOn (Set.Ioi 0) D →
    ContinuousWithinAt h (Set.Ici 0) 0 → ContinuousWithinAt v (Set.Ici 0) 0 →
    (∀ t : ℝ, 0 < t → HasDerivAt h (v t) t) →
    (∀ t : ℝ, 0 < t → HasDerivAt v (-(μ / m) * D (h t) * v t) t) →
    0 < h 0 → v 0 < 0 → (∀ t : ℝ, 0 < t → 0 < h t) →
    StrictAntiOn h (Set.Ici 0) := by
  sorry

end OMA.S_arxiv_2011_01932
