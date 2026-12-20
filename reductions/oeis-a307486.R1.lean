import OMAStatements.S_oeis_a307486

-- Credit: @TheBeems
-- Simultaneous primality: desk #553238 and #2673932.
-- The thin region is motivated by Carl Pomerance's heuristic in OEIS A307486.
namespace OMA.R_oeis_a307486_R1

open OMA.S_oeis_a307486

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ D N : ℕ, 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∃ u v : ℕ, prod c n = D * 2 ^ u * 3 ^ v ∧ v * v ≤ u ∧ n ≤ 2 * u

def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ U : ℕ, ∀ u v : ℕ, U ≤ u → v * v ≤ u →
    ¬ ((1 + D * 2 ^ u * 3 ^ v * 2).Prime ∧ (1 + D * 2 ^ u * 3 ^ v * 3).Prime)

private theorem prime_before {P k : ℕ} (hk : 1 < k) (hlt : k < nextTerm P) :
    (1 + P * k).Prime := by
  unfold nextTerm at hlt
  by_contra hn
  exact Nat.find_min _ hlt ⟨hk, hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307486.main := by
  intro h1 h2 c hc
  obtain ⟨D, N, hd, shape⟩ := h1 c hc
  obtain ⟨U, exclude⟩ := h2 D hd
  apply (Set.finite_Iic (N + 2 * U + 1)).subset
  intro n hn
  change 3 < a c n at hn
  change n ≤ N + 2 * U + 1
  by_contra! hlarge
  obtain ⟨u, v, heq, hv, hu⟩ := shape n (by omega)
  rw [a, if_neg (show n ≠ 0 by omega), heq] at hn
  exact exclude u v (by omega) hv
    ⟨prime_before (by omega) (lt_trans (show 2 < 3 by omega) hn), prime_before (by omega) hn⟩

end OMA.R_oeis_a307486_R1
