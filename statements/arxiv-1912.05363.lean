import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_1912_05363

-- https://arxiv.org/abs/1912.05363

/-- The six coefficients of the linear-in-D summand in Proposition 6.4.
Products are computed after restriction to D. The class of a point there
is gamma times Gamma times P. -/
theorem main : ∀ {R : Type*} [CommRing R] (P gamma Gamma : R)
    (hg : gamma ^ 2 = -30 * gamma * P) (hG : Gamma ^ 2 = -30 * Gamma * P),
    let h := 6 * P
    let H := 6 * P
    let e := -gamma
    let E := -Gamma
    let f := -gamma * P
    let F := -Gamma * P
    let point := gamma * Gamma * P
    e ^ 2 * E = 30 * point ∧
    e * E ^ 2 = 30 * point ∧
    e * E * h = 6 * point ∧
    e * E * H = 6 * point ∧
    E * f = point ∧
    e * F = point := by
  sorry

end OMA.S_arxiv_1912_05363
