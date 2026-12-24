import Mathlib

/-!
# Bistable wavefronts in the delayed Belousov-Zhabotinsky reaction

Source: Karel Hasik, Jana Kopfova, Petra Nabelkova and Sergei Trofimchuk,
*Bistable wavefronts in the delayed Belousov-Zhabotinsky reaction*,
https://arxiv.org/abs/2305.07823 , Section 2 (the list of the 4 equilibria
of the perturbed system, label 2rr) and its appendix section labelled ApB
(Analysis of system 2hr with r > 1, epsilon > 0), which opens by restating it.

Credit: @pankajarm

What is stated: the perturbed homogeneous BZ system
  phi' = phi (1 - r - phi + r psi(t-h)),  psi' = (b phi - eps psi)(1 - psi)
has exactly four equilibria (constant solutions, so the delay h plays no role), namely
O = (0,0), beta = (1,1), alpha_1 = (0,1) and
alpha_2 = (eps (r-1)/(b r - eps), b (r-1)/(b r - eps)),
for r > 1, b > 0 and 0 < eps < b (the paper works with small eps > 0).
We also record that alpha_2 lies in the open square (0,1) x (0,1), which the paper uses
to split the phase space into the two invariant monostable regions.
Reading choices: an equilibrium is a point (phi, psi) of the real plane where both right-hand
sides vanish; the hypothesis eps < b is the small-eps regime of the paper (for eps = b the
points alpha_2 and beta coincide).
-/

namespace OMA.S_arxiv_2305_07823

theorem main : ∀ (r b ε : ℝ), 1 < r → 0 < b → 0 < ε → ε < b →
    {p : ℝ × ℝ | p.1 * (1 - r - p.1 + r * p.2) = 0 ∧ (b * p.1 - ε * p.2) * (1 - p.2) = 0} =
      {(0, 0), (1, 1), (0, 1), (ε * (r - 1) / (b * r - ε), b * (r - 1) / (b * r - ε))} ∧
    (0 < ε * (r - 1) / (b * r - ε) ∧ ε * (r - 1) / (b * r - ε) < 1 ∧
      0 < b * (r - 1) / (b * r - ε) ∧ b * (r - 1) / (b * r - ε) < 1) := by
  sorry

end OMA.S_arxiv_2305_07823
