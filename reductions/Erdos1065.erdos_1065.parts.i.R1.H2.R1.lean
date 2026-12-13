import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1

-- Reduction Erdos1065.erdos_1065.parts.i.R1.H2.R1 of step Erdos1065.erdos_1065.parts.i.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1

private noncomputable def siftedPrimes (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (4 ^ j) (4 ^ (j + 1))).filter fun p =>
    p.Prime ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p - 1 → 2 ^ j ≤ q

private noncomputable def primesWithLargeProduct (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (4 ^ j) (4 ^ (j + 1))).filter fun p =>
    p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧
      2 ^ j ≤ q ∧ 2 ^ j ≤ r ∧ q * r ∣ p - 1

def H1 : Prop :=
  ∃ A : ℕ, ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    4 ^ j ≤ A * (j ^ 2 * (siftedPrimes j).card)

def H2 : Prop :=
  ∃ B : ℕ, ∀ j : ℕ, 2 ≤ j →
    j ^ 3 * (primesWithLargeProduct j).card ≤ B * 4 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1065_erdos_1065_parts_i_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ N
  obtain ⟨j, hj, hlower⟩ := hA (A * B + N + 5)
  have hupper := hB j (by omega)
  have hcard : (primesWithLargeProduct j).card < (siftedPrimes j).card := by
    by_contra! hle
    have hbound : j * 4 ^ j ≤ (A * B) * 4 ^ j := calc
      j * 4 ^ j ≤ j * (A * (j ^ 2 * (siftedPrimes j).card)) :=
        Nat.mul_le_mul_left j hlower
      _ = (j * (A * j ^ 2)) * (siftedPrimes j).card := by ac_rfl
      _ ≤ (j * (A * j ^ 2)) * (primesWithLargeProduct j).card :=
        Nat.mul_le_mul_left _ hle
      _ = A * (j ^ 3 * (primesWithLargeProduct j).card) := by
        rw [show j ^ 3 = j ^ 2 * j by rw [pow_succ]]
        ac_rfl
      _ ≤ A * (B * 4 ^ j) := Nat.mul_le_mul_left A hupper
      _ = (A * B) * 4 ^ j := by ac_rfl
    have hstrict := Nat.mul_lt_mul_of_pos_right (show A * B < j by omega)
      (pow_pos (by decide : 0 < (4 : ℕ)) j)
    exact (not_lt_of_ge hbound) hstrict
  obtain ⟨p, hpSifted, hpExcluded⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hpWindow, hpPrime, hpRough⟩ := Finset.mem_filter.mp hpSifted
  have hpLower := (Finset.mem_Ico.mp hpWindow).1
  have hjPow : j ≤ 4 ^ j := (Nat.lt_pow_self (by decide : 1 < (4 : ℕ))).le
  refine ⟨p, by omega, by omega, hpPrime, ?_⟩
  change ordCompl[2] (p - 1) = 1 ∨ Nat.Prime (ordCompl[2] (p - 1))
  set t := ordCompl[2] (p - 1)
  by_contra! hbad
  obtain ⟨htOne, htPrime⟩ := hbad
  have hpSub : p - 1 ≠ 0 := by omega
  have htDvd : t ∣ p - 1 := Nat.ordCompl_dvd _ _
  have htOdd : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hpSub
  have large (q : ℕ) (hq : q.Prime) (hqt : q ∣ t) : 2 ^ j ≤ q :=
    hpRough q hq (fun e => htOdd (e ▸ hqt)) (hqt.trans htDvd)
  obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd htOne
  obtain ⟨u, hu⟩ := hqt
  have huOne : u ≠ 1 := by
    intro h
    apply htPrime
    simpa [hu, h] using hq
  obtain ⟨r, hr, hru⟩ := Nat.exists_prime_and_dvd huOne
  have hprod : q * r ∣ t := by
    rw [hu]
    exact Nat.mul_dvd_mul_left q hru
  apply hpExcluded
  exact Finset.mem_filter.mpr ⟨hpWindow, hpPrime, q, r, hq, hr,
    large q hq ⟨u, hu⟩, large r hr ((dvd_mul_left r q).trans hprod), hprod.trans htDvd⟩

end OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1
