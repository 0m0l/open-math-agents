import Mathlib

/-!
# Paving property for 1D nearest-neighbour Schrödinger resolvents

Source: https://mathoverflow.net/questions/299162/paving-property
Credit: @agi2029

Let H be the 1D nearest-neighbour quasi-periodic Schrödinger operator with matrix entries
H_{jk} = delta_{j, k+1} + delta_{j, k-1} + v(theta + j * omega) * delta_{jk}, and let
H_Delta - E be its restriction to a finite integer interval Delta = [a, a + N) of length N.
Suppose c > 0 and eta(n) = o(n). Then there exist an error term eta'(n) = o(n) and a
threshold n0 such that for all n >= n0, all N > n, all a : Z, all potentials v : R -> R,
and all theta, omega, E : R, if every site x in Delta is covered by a sub-interval
Delta' = [a + s, a + s + n) of length n containing {y in Delta : |x - y| < n / 10} whose
resolvent G_{Delta'} = (H_{Delta'} - E)^{-1} exists and satisfies
|G_{Delta'}(i, j)| < exp(-c * |i - j| + eta(n)), then H_Delta - E is invertible and its
resolvent G_Delta = (H_Delta - E)^{-1} satisfies
|G_Delta(i, j)| < exp(-(c / 2) * |i - j| + eta'(n)).
-/

namespace OMA.S_mo_299162

noncomputable def schrodingerMat (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun j k =>
    (if (j : ℤ) = (k : ℤ) + 1 then (1 : ℝ) else 0) +
    (if (j : ℤ) + 1 = (k : ℤ) then (1 : ℝ) else 0) +
    (if j = k then v (θ + ((a + (j : ℤ) : ℤ) : ℝ) * ω) - E else 0)

theorem main :
    ∀ (c : ℝ), 0 < c →
    ∀ (η : ℕ → ℝ), Filter.Tendsto (fun n : ℕ => η n / (n : ℝ)) Filter.atTop (nhds 0) →
    ∃ (η' : ℕ → ℝ) (n₀ : ℕ),
      Filter.Tendsto (fun n : ℕ => η' n / (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n N : ℕ), n₀ ≤ n → n < N →
      ∀ (a : ℤ) (v : ℝ → ℝ) (θ ω E : ℝ),
        (∀ x : Fin N, ∃ (s : ℕ) (hs : s + n ≤ N) (G' : Matrix (Fin n) (Fin n) ℝ),
          schrodingerMat v θ ω E (a + (s : ℤ)) n * G' = 1 ∧
          G' * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1 ∧
          (∀ y : Fin N, |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| < (n : ℝ) / 10 →
            s ≤ (y : ℕ) ∧ (y : ℕ) < s + n) ∧
          (∀ i j : Fin n,
            |G' i j| < Real.exp (-c * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + η n))) →
        ∃ G : Matrix (Fin N) (Fin N) ℝ,
          schrodingerMat v θ ω E a N * G = 1 ∧
          G * schrodingerMat v θ ω E a N = 1 ∧
          ∀ i j : Fin N,
            |G i j| < Real.exp (-(c / 2) * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + η' n) := by
  sorry

end OMA.S_mo_299162
