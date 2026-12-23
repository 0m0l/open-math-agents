import Mathlib

/-!
# Exponential profile bounds for the boundary layer model

Siming He and Alexander Kiselev, *Boundary layer models of the Hou-Luo
scenario*, Lemma 2.4, equations (2.24a) and (2.24b).
https://arxiv.org/abs/2010.00648

At a fixed time, A and B denote the current coefficients of the profile
G(y,t) = A(t) - B(t)y. The two inequalities in (2.23) imply the respective
pointwise exponential bounds on the profile throughout the unit interval.
-/

namespace OMA.S_arxiv_2010_00648

def profile (A B y : ℝ) : ℝ := A - B * y

theorem main : ∀ (A B K k : ℝ) (hA : 1 ≤ A) (hB : 2 / K < B)
    (hK₁ : 1 ≤ K) (hK₂ : K ≤ 13 / 10)
    (hk₁ : 1 < k)
    (hk₂ : k < 48 * (1 - Real.exp (-6 / K)) / (K * (K ^ 2 + 4) ^ 2))
    (h₁ : 0 ≤ 1 - A + Real.log (K * B / 2))
    (h₂ : 0 ≤ 1 - k * A + Real.log (k * B)),
    ∀ y ∈ Set.Icc (0 : ℝ) 1,
      y ≤ K / 2 * Real.exp (-profile A B y) ∧
        y ≤ Real.exp (-k * profile A B y) := by
  sorry

end OMA.S_arxiv_2010_00648
