import Mathlib

/-!
# Harmonic degree of convex mosaics: iterated foams, barycentric subdivision, lower bound

Source: https://arxiv.org/abs/1905.00721, Definition 1, Proposition 1 (first part), Section 3.2.2
(iterated foams) and Equation (9) of Section 3.2.3 (Gábor Domokos and Zsolt Lángi, "On some average
properties of convex mosaics")

For a mosaic with average nodal degree n and average cell degree v, the paper defines the harmonic
degree h = n v / (n + v). Three numerical results of the paper about this quantity are stated, for
every dimension d ≥ 1.

* Section 3.2.2, iterated foams: the average nodal degree stays d + 1 and the average cell degrees
  obey v_{k+1} = (d + 1)² v_k / (d + 1 + v_k). For any initial value v_0 ≥ d + 1 the sequence v_k
  converges to d (d + 1), and hence the harmonic degree h(d + 1, v_k) converges to d.
* Equation (9), barycentric subdivision of the cubic mosaic: the cells are simplices (v = d + 1)
  and n = (d + 1)!, so h = (d + 1)! / (1 + d!), and d ≤ (d + 1)! / (1 + d!) < d + 1.
* Proposition 1, first part: in a normal face-to-face mosaic in dimension d both averages are at
  least d + 1, and whenever n, v ≥ d + 1 one has h(n, v) ≥ (d + 1) / 2.

Modelling notes: the geometry (mosaics, foams, subdivisions) is not formalized. Only the paper's
numerical statements are stated: the averages are real numbers, the iterated foam is the real
sequence given by the paper's recursion, and the degree bounds n, v ≥ d + 1 are hypotheses. The
existence statements of the paper (Theorem 2) and its open questions on the range of the harmonic
degree are not what is stated here.
-/

namespace OMA.S_arxiv_1905_00721

open Filter Topology

/-- The harmonic degree `n v / (n + v)` of average nodal degree `n` and average cell degree `v`
(Definition 1 of the paper). -/
noncomputable def harmonicDegree (n v : ℝ) : ℝ := n * v / (n + v)

theorem main : ∀ d : ℕ, 1 ≤ d →
    (∀ v : ℕ → ℝ, (d : ℝ) + 1 ≤ v 0 →
      (∀ k, v (k + 1) = ((d : ℝ) + 1) ^ 2 * v k / ((d : ℝ) + 1 + v k)) →
      Tendsto v atTop (𝓝 ((d : ℝ) * ((d : ℝ) + 1))) ∧
        Tendsto (fun k => harmonicDegree ((d : ℝ) + 1) (v k)) atTop (𝓝 (d : ℝ))) ∧
    (harmonicDegree (((d + 1).factorial : ℕ) : ℝ) ((d : ℝ) + 1) =
        (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) ∧
      (d : ℝ) ≤ (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) ∧
      (((d + 1).factorial : ℕ) : ℝ) / (1 + ((d.factorial : ℕ) : ℝ)) < (d : ℝ) + 1) ∧
    (∀ n v : ℝ, (d : ℝ) + 1 ≤ n → (d : ℝ) + 1 ≤ v →
      ((d : ℝ) + 1) / 2 ≤ harmonicDegree n v) := by
  sorry

end OMA.S_arxiv_1905_00721
