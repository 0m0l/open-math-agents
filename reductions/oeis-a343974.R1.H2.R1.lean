import OMAReductions.R_oeis_a343974_R1

-- Reduction oeis-a343974.R1.H2.R1 of step oeis-a343974.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a343974_R1_H2_R1

open OMA.S_oeis_a343974

/-- For k = 6 * n + 12, the prime paired with the lower twin is 1 modulo 6. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ a b : ℕ, a + b = n ∧
    (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

/-- For k = 6 * n + 10, the prime paired with the lower twin is 5 modulo 6. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧
    (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

private theorem not_disjoint_of_prime_sum {k p q : ℕ}
    (hsum : p + q = k) (hp : p.Prime) (hq : q.Prime) (hq2 : (q + 2).Prime)
    (hpo : Odd p) (hqo : Odd q) :
    ¬ Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2)) := by
  have hq_pos := hq.pos
  have hpk : p < k := by omega
  have hqk : k - p = q := by omega
  have hqk2 : k + 2 - p = q + 2 := by omega
  have hqo2 : Odd (q + 2) := by
    have hqmod := Nat.odd_iff.mp hqo
    exact Nat.odd_iff.mpr (by omega)
  have hmem : p ∈ goldbachPrimes k := by
    simp only [goldbachPrimes, Finset.mem_filter, Finset.mem_range, hqk]
    exact ⟨hpk, hp, hpo, hq, hqo⟩
  have hmem2 : p ∈ goldbachPrimes (k + 2) := by
    simp only [goldbachPrimes, Finset.mem_filter, Finset.mem_range, hqk2]
    exact ⟨by omega, hp, hpo, hq2, hqo2⟩
  intro hd
  exact Finset.disjoint_left.mp hd hmem hmem2

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1.H2 := by
  intro h1 h2 k hk he hmod
  have hk2 := Nat.even_iff.mp he
  by_cases hp3 : (k - 3).Prime
  · exact not_disjoint_of_prime_sum (by omega) hp3 Nat.prime_three Nat.prime_five
      (Nat.odd_iff.mpr (by omega)) (by decide)
  have hkmod : k % 6 = 0 ∨ k % 6 = 4 := by omega
  rcases hkmod with h0 | h4
  · have hk12 : 12 ≤ k := by
      by_contra h
      have hk_eq : k = 6 := by omega
      subst k
      exact hp3 (by decide)
    obtain ⟨a, b, hab, hq, hq2, hp⟩ := h1 ((k - 12) / 6)
    exact not_disjoint_of_prime_sum (by omega) hp hq hq2
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
  · let n := (k - 10) / 6
    have hk_eq : k = 6 * n + 10 := by
      dsimp [n]
      omega
    have hsub : k - 3 = 6 * n + 7 := by omega
    have hn : ¬ (6 * n + 7).Prime := by simpa only [hsub] using hp3
    obtain ⟨a, b, hab, hq, hq2, hp⟩ := h2 n hn
    exact not_disjoint_of_prime_sum (by omega) hp hq hq2
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))

end OMA.R_oeis_a343974_R1_H2_R1
