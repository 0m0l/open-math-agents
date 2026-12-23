import Mathlib

/-!
# Restricted Cauchy identity (sum of Schur products over a box)
Source: https://mathoverflow.net/questions/341995

The asker wants a closed form (or reference) for the restricted Cauchy sums
`∑_{ν ⊂ [1,n]×[1,m]} s_ν(x) s_ν(y) t^{|ν|}`, where `ν` runs over partitions with at most `n` rows
and every part at most `m`, and `s_ν` is the Schur function in `n` variables.

Schur functions are defined by the classical bialternant (Weyl) formula
`s_ν(x) = det(x_i ^ (ν_j + n - 1 - j)) / det(x_i ^ (n - 1 - j))`.

The claim: for every field, every `x y : Fin n → K` and every `t`,
`t^{n(n-1)/2} · Δ(x) · Δ(y) · ∑_{ν in the box} s_ν(x) s_ν(y) t^{|ν|}`
equals the determinant of the `n × n` matrix with entries the truncated geometric series
`∑_{c < n+m} (t x_i y_j)^c = (1 - (t x_i y_j)^(n+m)) / (1 - t x_i y_j)`,
where `Δ(x) = det(x_i ^ (n-1-j))` is the Vandermonde determinant.
No hypotheses (such as distinctness of the variables) are needed.
The weighted sum `∑ s_ν(x)s_ν(y)|ν|` is the `t`-derivative at `t = 1`.
This is a Cauchy-Binet evaluation of the restricted Cauchy sum.
-/

namespace OMA.S_mo_341995

/-- Alternant `det (x_i ^ c_j)`. -/
def alt {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K) (c : Fin n → ℕ) : K :=
  (Matrix.of fun i j => x i ^ c j).det

/-- The staircase exponents `δ_j = n - 1 - j`. -/
def stair (n : ℕ) : Fin n → ℕ := fun j => n - 1 - (j : ℕ)

/-- Schur function of the partition `ν` (at most `n` parts) in the `n` variables `x`,
by the bialternant formula. -/
noncomputable def schur {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (ν : Fin n → ℕ) : K :=
  alt x (fun j => ν j + stair n j) / alt x (stair n)

open scoped Classical in
/-- Partitions with at most `n` rows, each part at most `m`. -/
noncomputable def box (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter (fun ν => Antitone ν)

theorem main : ∀ (K : Type) [Field K] (n m : ℕ) (x y : Fin n → K) (t : K),
    t ^ (n * (n - 1) / 2) * (alt x (stair n) * alt y (stair n)) *
        (∑ ν ∈ box n m, schur x ν * schur y ν * t ^ (∑ j, ν j)) =
      (Matrix.of fun i j : Fin n => ∑ c ∈ Finset.range (n + m), (t * x i * y j) ^ c).det := by
  sorry

end OMA.S_mo_341995
