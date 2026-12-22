import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R4 of Logarithmically Averaged Two-Point Chowla Theorem
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is the ordinary (Cesaro) two-point Chowla theorem for the Liouville function at every
-- positive shift: it is exactly step H2 of the merged reduction
-- reductions/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.lean.
-- H2 is the standard Abel/Kronecker transfer from Cesaro cancellation to logarithmic
-- cancellation: if the partial sums of a real sequence are o(N), then the harmonic-weighted
-- sums are o(log N).  It needs no boundedness of the sequence, only the convergence of the
-- partial sums themselves, and is proved by one summation by parts:
--   sum_{n<=N} f n / n = S N / N + sum_{n<N} S n / (n (n+1)),  S N = sum_{n<=N} f n,
-- and |S n| <= eps * n for n large gives sum_{n<N} S n / (n(n+1)) <= eps * log N.
-- main applies H2 to f n = lambda(n) lambda(n+a), whose Cesaro means vanish by H1.

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4

open Filter Topology Finset

/-- Ordinary two-point Chowla for every positive shift (the logarithmic weight removed). -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)) /
            (N : ℝ))
      Filter.atTop (nhds 0)

/-- Abel/Kronecker transfer: Cesaro cancellation implies logarithmic cancellation. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      Filter.atTop (nhds 0) →
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n / (n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro h1 h2 a ha
  exact h2 (fun n ↦
    (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)) (h1 a ha)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4
