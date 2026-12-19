import Mathlib

/-!
# A generalized matrix logarithm in dimension two
Source: https://mathoverflow.net/questions/438917

The final question asks if every real two-by-two matrix of positive determinant
is the product of the exponential of some real matrix and the exponential of
half the difference between its transpose and itself. The answer is yes.
After normalizing the determinant, an angle chosen by the intermediate value
theorem produces the required logarithm. The rotation case uses a logarithm
of minus the identity, as in the question. The comment gives the geometric
motivation but there is no answer to the general two-by-two case on the page.
-/

namespace OMA.S_mo_438917

theorem main :
    ∀ G : Matrix (Fin 2) (Fin 2) ℝ, 0 < G.det →
      ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
        G = NormedSpace.exp B * NormedSpace.exp ((1 / 2 : ℝ) • (B.transpose - B)) := by
  sorry

end OMA.S_mo_438917
