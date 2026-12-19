import Mathlib

/-!
# Kolmogorov entropy of an ellipsoid in l^2
Source: https://mathoverflow.net/questions/499577

The asker considers the ellipsoid `E = {x in l^2 : sum a_i^2 x_i^2 <= 1}` (with `a_i > 0` growing)
and asks for asymptotic formulas for the Kolmogorov entropy `H_eps(E) = log N_eps(E)`, where
`N_eps(E)` is the least number of closed balls of radius `eps` (centres in `l^2`) covering `E`,
in terms of the products `prod a_i`.

The theorem below gives two-sided volumetric bounds (the classical Kolmogorov-Tikhomirov type
estimate) for nondecreasing `a_i -> infinity`: for every `n`,
`sum_{i<n} log (1/(a_i eps)) <= H_eps(E)`, and for every `n` with `a_n * eps >= 2`,
`H_eps(E) <= sum_{i<n} log (sqrt 2 * (1 + 5/(2 a_i eps)))`.
-/

namespace OMA.S_mo_499577

/-- The ellipsoid `{x in l^2 | sum a_i^2 x_i^2 <= 1}`. -/
def ellipsoid (a : ℕ → ℝ) : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | Summable (fun i => (a i * x i) ^ 2) ∧ ∑' i, (a i * x i) ^ 2 ≤ 1}

/-- `N_eps(K)`: least number of closed balls of radius `eps` (centres in `l^2`) covering `K`. -/
noncomputable def coveringNumber (K : Set (lp (fun _ : ℕ => ℝ) 2)) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ c : Fin m → lp (fun _ : ℕ => ℝ) 2, K ⊆ ⋃ j, Metric.closedBall (c j) ε}

/-- Kolmogorov `eps`-entropy `H_eps(K) = log N_eps(K)`. -/
noncomputable def kolmogorovEntropy (K : Set (lp (fun _ : ℕ => ℝ) 2)) (ε : ℝ) : ℝ :=
  Real.log (coveringNumber K ε)

theorem main : ∀ (a : ℕ → ℝ), (∀ i, 0 < a i) → Monotone a →
    Filter.Tendsto a Filter.atTop Filter.atTop → ∀ ε : ℝ, 0 < ε →
    (∀ n : ℕ, ∑ i ∈ Finset.range n, Real.log (1 / (a i * ε)) ≤
        kolmogorovEntropy (ellipsoid a) ε) ∧
    (∀ n : ℕ, 2 ≤ a n * ε →
        kolmogorovEntropy (ellipsoid a) ε ≤
          ∑ i ∈ Finset.range n, Real.log (Real.sqrt 2 * (1 + 5 / (2 * (a i * ε))))) := by
  sorry

end OMA.S_mo_499577
