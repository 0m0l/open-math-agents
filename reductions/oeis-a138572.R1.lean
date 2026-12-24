import OMAStatements.S_oeis_a138572

-- Credit: @TheBeems
-- Power-of-two windows motivated by Nick Hobson (OEIS A138572) and desk #2688177.
namespace OMA.R_oeis_a138572_R1

open OMA.S_oeis_a138572

-- A residue hit near a power of four, with no bound on the digit error.
def H1 : Prop :=
  ∀ M : ℕ, ∃ m k : ℕ, M ≤ m ∧ m ≤ k ∧ Odd k ∧
    4 ^ m ≤ k + m * 2 ^ m ∧ k ≤ 4 ^ m + m * 2 ^ m ∧
    3 * m * 2 ^ m ∣ (((Nat.digits 2 (k ^ k)).sum - m * k) +
      (m * k - (Nat.digits 2 (k ^ k)).sum))

-- Uniform concentration in the same windows, with no residue constraint.
def H2 : Prop :=
  ∃ N : ℕ, ∀ m k : ℕ, N ≤ m → m ≤ k → Odd k →
    4 ^ m ≤ k + m * 2 ^ m → k ≤ 4 ^ m + m * 2 ^ m →
    ((Nat.digits 2 (k ^ k)).sum - m * k) +
      (m * k - (Nat.digits 2 (k ^ k)).sum) < 3 * m * 2 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a138572.main := by
  intro h1 h2
  change Set.Infinite S
  intro hfin
  obtain ⟨B, hb⟩ := hfin.bddAbove
  obtain ⟨N, hn⟩ := h2
  obtain ⟨m, k, hm, hk, ho, hl, hu, hd⟩ := h1 (B + N + 1)
  have he := hn m k (by omega) hk ho hl hu
  have eq : (Nat.digits 2 (k ^ k)).sum = m * k := by
    by_contra h
    exact (not_le_of_gt he) (Nat.le_of_dvd (by omega) hd)
  have hmem : k ∈ S := by
    change 1 ≤ k ∧ k ∣ (Nat.digits 2 (k ^ k)).sum
    refine ⟨by omega, m, ?_⟩
    rw [eq, Nat.mul_comm m k]
  have hle : k ≤ B := hb hmem
  omega

end OMA.R_oeis_a138572_R1
