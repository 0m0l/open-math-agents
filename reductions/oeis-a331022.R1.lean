import OMAStatements.S_oeis_a331022

-- Credit: @TheBeems
-- Moving modulus motivated by the fixed-modulus discussion in desk #669484.
namespace OMA.R_oeis_a331022_R1

-- Encode a subset of {1,...,m} by appending k minus its sum, m = floor(sqrt k).
-- For m >= 4 this last part exceeds m even for the full subset.
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k →
    Nonempty (Fin (2 ^ Nat.sqrt k) ↪ ↥(Nat.Partition.distincts k))

-- A single growing modulus, independent of the unknown exponent of a hit.
def H2 : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ¬ (2 ^ Nat.sqrt k ∣ (Nat.Partition.distincts k).card)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331022.main := by
  intro h1 h2
  obtain ⟨N, hn⟩ := h2
  change Set.Finite {k : ℕ | ∃ j : ℕ, (Nat.Partition.distincts k).card = 2 ^ j}
  apply (Set.finite_Iio (N + 16)).subset
  intro k hk
  obtain ⟨j, hj⟩ := hk
  change k < N + 16
  by_contra! h
  obtain ⟨e⟩ := h1 k (by omega)
  have hc : 2 ^ Nat.sqrt k ≤ (Nat.Partition.distincts k).card := by
    simpa using Fintype.card_le_of_injective e e.injective
  rw [hj] at hc
  have he : Nat.sqrt k ≤ j :=
    (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hc
  apply hn k (by omega)
  rw [hj]
  exact pow_dvd_pow 2 he

end OMA.R_oeis_a331022_R1
