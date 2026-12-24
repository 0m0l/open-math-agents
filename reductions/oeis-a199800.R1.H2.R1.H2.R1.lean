import OMAReductions.R_oeis_a199800_R1_H2_R1

-- Reduction oeis-a199800.R1.H2.R1.H2.R1 of step oeis-a199800.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a199800_R1_H2_R1_H2_R1

open scoped Pointwise

private def oddPrimeIndices : Set ℕ := {a | (2 * a + 1).Prime}

private def oddCenterIndices : Set ℕ :=
  {b | (12 * b + 5).Prime ∧ (12 * b + 7).Prime}

private def evenCenterIndices : Set ℕ :=
  {b | (12 * b + 11).Prime ∧ (12 * b + 13).Prime}

/-- Additive coverage with odd centers, including the contribution from the prime 2. -/
def H1 : Prop :=
  Set.Ici 2500 ⊆ (oddPrimeIndices + oddCenterIndices) ∪
    {m | m - 1 ∈ evenCenterIndices}

/-- Additive coverage with positive even centers, including the contribution from the prime 2. -/
def H2 : Prop :=
  Set.Ici 2499 ⊆ (oddPrimeIndices + evenCenterIndices) ∪ oddCenterIndices

private theorem oddCenterWitness {b : ℕ} (hb : b ∈ oddCenterIndices) :
    (6 * (2 * b + 1) - 1).Prime ∧ (6 * (2 * b + 1) + 1).Prime := by
  change (12 * b + 5).Prime ∧ (12 * b + 7).Prime at hb
  rwa [show 6 * (2 * b + 1) - 1 = 12 * b + 5 by omega,
    show 6 * (2 * b + 1) + 1 = 12 * b + 7 by omega]

private theorem evenCenterWitness {b : ℕ} (hb : b ∈ evenCenterIndices) :
    (6 * (2 * b + 2) - 1).Prime ∧ (6 * (2 * b + 2) + 1).Prime := by
  change (12 * b + 11).Prime ∧ (12 * b + 13).Prime at hb
  rwa [show 6 * (2 * b + 2) - 1 = 12 * b + 11 by omega,
    show 6 * (2 * b + 2) + 1 = 12 * b + 13 by omega]

theorem main : H1 → H2 → OMA.R_oeis_a199800_R1_H2_R1.H2 := by
  intro hEven hOdd n _ hn
  by_cases h : n % 2 = 0
  · let m := (n - 2) / 2
    have hm : n = 2 * m + 2 := by
      dsimp [m]
      omega
    have hmLarge : 2500 ≤ m := by omega
    rcases hEven hmLarge with hSum | hTwo
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hSum
      exact ⟨2 * a + 1, 2 * b + 1, by omega, by omega, ha, oddCenterWitness hb⟩
    · have hb : m - 1 ∈ evenCenterIndices := hTwo
      exact ⟨2, 2 * (m - 1) + 2, by omega, by omega, Nat.prime_two, evenCenterWitness hb⟩
  · let m := (n - 3) / 2
    have hm : n = 2 * m + 3 := by
      dsimp [m]
      omega
    have hmLarge : 2499 ≤ m := by omega
    rcases hOdd hmLarge with hSum | hTwo
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hSum
      exact ⟨2 * a + 1, 2 * b + 2, by omega, by omega, ha, evenCenterWitness hb⟩
    · exact ⟨2, 2 * m + 1, by omega, by omega, Nat.prime_two, oddCenterWitness hTwo⟩

end OMA.R_oeis_a199800_R1_H2_R1_H2_R1
