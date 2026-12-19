import OMAReductions.R_Erdos376_erdos_376_R1

-- Reduction Erdos376.erdos_376.R1.H2.R1 of step Erdos376.erdos_376.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos376_erdos_376_R1_H2_R1

private def candidates (m : ℕ) : Finset ℕ :=
  (Finset.range (7 ^ m)).filter fun n =>
    (∀ j : Fin (2 * m), (n / 3 ^ (j : ℕ)) % 3 ≤ 1) ∧
    (∀ j : Fin (2 * m), (n / 5 ^ (j : ℕ)) % 5 ≤ 2)

private def retained (m : ℕ) : Finset ℕ :=
  (candidates m).filter fun n =>
    ∀ j : Fin m, (n / 7 ^ (j : ℕ)) % 7 ≤ 3

private theorem allDigits {b d m n : ℕ} (hb : 0 < b) (hn : n < b ^ m)
    (h : ∀ j : Fin m, (n / b ^ (j : ℕ)) % b ≤ d) :
    ∀ j : ℕ, (n / b ^ j) % b ≤ d := by
  intro j
  by_cases hj : j < m
  · exact h ⟨j, hj⟩
  · have hnlt : n < b ^ j :=
      hn.trans_le (Nat.pow_le_pow_right hb (Nat.le_of_not_gt hj))
    simp [Nat.div_eq_of_lt hnlt]

/-- The two-base count, weighted by the base-seven digit density, is unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B * 7 ^ m < 4 ^ m * (candidates m).card

/-- The base-seven filter retains at least a fixed positive fraction of its expected share. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m : ℕ,
    4 ^ m * (candidates m).card ≤ C * 7 ^ m * (retained m).card

theorem main : H1 → H2 → OMA.R_Erdos376_erdos_376_R1.H2 := by
  intro hGrowth hRetention N
  obtain ⟨C, hC⟩ := hRetention
  obtain ⟨m, hm⟩ := hGrowth (C * N)
  have hcard : N < (retained m).card := by
    by_contra! hle
    have hbound : C * 7 ^ m * (retained m).card ≤ (C * N) * 7 ^ m := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left (C * 7 ^ m) hle
    exact (lt_irrefl _) (hm.trans_le ((hC m).trans hbound))
  have hcards : (Finset.range N).card < (retained m).card := by
    simpa only [Finset.card_range] using hcard
  obtain ⟨n, hn, hnN⟩ := Finset.exists_mem_notMem_of_card_lt_card hcards
  obtain ⟨hnCandidates, h7⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnRange, h3, h5⟩ := Finset.mem_filter.mp hnCandidates
  have hn7 : n < 7 ^ m := Finset.mem_range.mp hnRange
  have hpow3 : (7 : ℕ) ^ m ≤ 3 ^ (2 * m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hpow5 : (7 : ℕ) ^ m ≤ 5 ^ (2 * m) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact ⟨n, Nat.le_of_not_gt (fun h => hnN (Finset.mem_range.mpr h)),
    allDigits (by decide) (hn7.trans_le hpow3) h3,
    allDigits (by decide) (hn7.trans_le hpow5) h5,
    allDigits (by decide) hn7 h7⟩

end OMA.R_Erdos376_erdos_376_R1_H2_R1
