import OMAStatements.S_oeis_a378145

namespace OMA.R_oeis_a378145_R1

open OMA.S_oeis_a378145

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n k m : ℕ, k ≤ n → 0 < m → ∑ i ∈ Finset.range (n - k + 1), ((i + m - 1).choose i : ℤ) * T n (i + k) = T (n + m) (m + k))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((1 + k / 2 : ℕ) : ℤ) * T n k = (catalan (n + 1) : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378145.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a378145_R1
