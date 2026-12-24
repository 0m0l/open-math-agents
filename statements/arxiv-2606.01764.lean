import Mathlib

/-!
# Five elementary real-analysis lemmas behind power-law stepsizes

Source: https://arxiv.org/abs/2606.01764, Lemmas A.1, A.2, A.4, A.5 and A.6 (Yue Wu, Weiqiang
Zheng, Yang Cai and Haipeng Luo, "Accelerating Min-Max Optimization via Power-Law Stepsizes")

The statement is the conjunction of five auxiliary lemmas of Appendix A of the paper, in order.

* Lemma A.1: for a, b, c > 0 the maximum over x > 0 of -a x^b + c ln x equals
  -(c ln(ab/c) + c)/b and is attained at x = (ab/c)^(-1/b). It is stated as an upper bound for
  every x > 0 together with positivity of that point and equality there.
* Lemma A.2: for real x and y in [0, 1), the distance from x to the ceiling of x - y is at most 1.
* Lemma A.4: for 0 < rho < (3 - sqrt 7)/2 the function f(z) = ln(1 + (rho - 2) z + z^2) is concave
  on [0, 1/2] and has derivative rho - 2 at 0.
* Lemma A.5: the zeta function, as the series of 1/n^z over n >= 1, is decreasing on (1, infinity)
  and satisfies zeta(z) < 1 + 1/(z - 1) there.
* Lemma A.6: for t > 0, ln((4t^2 + 1 + sqrt((4t^2 + 1)^2 - 4t))/2) >= -t.

Modelling notes. Powers with real exponents are Mathlib's real powers (`Real.rpow`). The zeta
function is the real series indexed from n = 0 with terms 1/(n + 1)^z, exactly the series the paper
writes; decreasing is stated in the strict sense (`StrictAntiOn`), which implies the weak one.
Concavity is `ConcaveOn` on the closed interval, and the derivative is Mathlib's `deriv`.
Lemma A.3 (an integral identity) and Lemma A.7 are not included. These are proved lemmas of the
paper; the open question recorded with this catalogue entry is not what is stated here.
-/

namespace OMA.S_arxiv_2606_01764

theorem main :
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      (∀ x : ℝ, 0 < x →
        -a * x ^ b + c * Real.log x ≤ -(c * Real.log (a * b / c) + c) / b) ∧
      0 < (a * b / c) ^ (-1 / b) ∧
      -a * ((a * b / c) ^ (-1 / b)) ^ b + c * Real.log ((a * b / c) ^ (-1 / b)) =
        -(c * Real.log (a * b / c) + c) / b) ∧
    (∀ x y : ℝ, 0 ≤ y → y < 1 → |(⌈x - y⌉ : ℝ) - x| ≤ 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < (3 - Real.sqrt 7) / 2 →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2))
        (fun z : ℝ => Real.log (1 + (ρ - 2) * z + z ^ 2)) ∧
      deriv (fun z : ℝ => Real.log (1 + (ρ - 2) * z + z ^ 2)) 0 = ρ - 2) ∧
    (StrictAntiOn (fun z : ℝ => ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ z) (Set.Ioi 1) ∧
      ∀ z : ℝ, 1 < z → ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ z < 1 + 1 / (z - 1)) ∧
    (∀ t : ℝ, 0 < t →
      -t ≤ Real.log ((4 * t ^ 2 + 1 + Real.sqrt ((4 * t ^ 2 + 1) ^ 2 - 4 * t)) / 2)) := by
  sorry

end OMA.S_arxiv_2606_01764
