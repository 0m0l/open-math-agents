import OMAReductions.R_oeis_a230546_R1

-- Reduction oeis-a230546.R1.H2.R1 of step oeis-a230546.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a230546_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n →
    ∃ k t : ℕ, 2 ≤ k ∧ n = k + t ^ 2 ∧
      ∀ d : ℕ, 2 ≤ d → d ^ 2 < 2 * k ^ 2 - 1 → ¬ d ∣ (2 * k ^ 2 - 1)

def H2 : Prop :=
  ∀ k p t : ℕ, 2 ≤ k → p.Prime → p ^ 2 + 1 = 2 * k ^ 2 →
    1001 < k + t ^ 2 →
      ∃ l u : ℕ, k + t ^ 2 = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230546_R1.H2 := by
  intro hSieve hPell n _ hn
  suffices h : ∃ l u : ℕ, n = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime by
    obtain ⟨l, u, he, hp⟩ := h
    have hl : 0 < l := by
      by_contra! h
      obtain rfl : l = 0 := by omega
      exact Nat.not_prime_zero hp
    refine ⟨l, hl, by omega, hp, ⟨u, ?_⟩⟩
    rw [he, Nat.add_sub_cancel_left, pow_two]
  obtain ⟨k, t, hk, hnkt, hNoDivisor⟩ := hSieve n hn
  let v := 2 * k ^ 2 - 1
  change ∀ d : ℕ, 2 ≤ d → d ^ 2 < v → ¬ d ∣ v at hNoDivisor
  have hv : 2 ≤ v := by
    have hkk : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    dsimp [v]
    rw [pow_two]
    omega
  by_cases hp : v.Prime
  · exact ⟨k, t, hnkt, hp⟩
  · have hMinPrime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hSqLe := Nat.minFac_sq_le_self (show 0 < v by omega) hp
    have hNotLt : ¬ v.minFac ^ 2 < v := fun hlt =>
      hNoDivisor _ hMinPrime.two_le hlt (Nat.minFac_dvd v)
    have hSq : v.minFac ^ 2 = v := by omega
    have hPellEq : v.minFac ^ 2 + 1 = 2 * k ^ 2 := by
      rw [hSq]
      dsimp [v] at hv ⊢
      omega
    have hn' : 1001 < k + t ^ 2 := hnkt ▸ hn
    rw [hnkt]
    exact hPell k v.minFac t hk hMinPrime hPellEq hn'

end OMA.R_oeis_a230546_R1_H2_R1
