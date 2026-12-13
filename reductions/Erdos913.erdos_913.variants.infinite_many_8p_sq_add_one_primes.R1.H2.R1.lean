import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1

/-!
We compare two counts on the intervals `[2^k, 2^(k+1))` at the scale
`2^k / (k+1)^(5/2)`, using natural-number inequalities after squaring.
-/

namespace OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1

private def primeInputs (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime

private def roughInputs (k : ℕ) : Finset ℕ :=
  (primeInputs k).filter fun p => 2 ^ k < (8 * p ^ 2 - 1).minFac

private def balancedProducts (k : ℕ) : Finset ℕ :=
  (primeInputs k).filter fun p =>
    ∃ a ∈ Finset.range (8 * p ^ 2), ∃ b ∈ Finset.range (8 * p ^ 2),
      a.Prime ∧ b.Prime ∧ 2 ^ k < a ∧ 2 ^ k < b ∧ 8 * p ^ 2 - 1 = a * b

/-- A lower bound for the rough inputs on arbitrarily large dyadic intervals. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    4 ^ k ≤ (k + 1) ^ 5 * (roughInputs k).card ^ 2

/-- An upper bound for inputs giving products of two large primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (k + 1) ^ 5 * (balancedProducts k).card ^ 2 < 4 ^ k

private theorem factor_of_rough_composite {x n : ℕ} (hn : 2 ≤ n)
    (hrough : x < n.minFac) (hsize : n < (x + 1) ^ 3)
    (hcomposite : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x < a ∧ x < b ∧ n = a * b := by
  have ha : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b
    · simp at hb
      omega
    · have heq : n = n.minFac := by simpa only [Nat.mul_one] using hb
      exact hcomposite (heq.symm ▸ ha)
  have hbdvd : b ∣ n := ⟨n.minFac, by simpa [Nat.mul_comm] using hb⟩
  have hblarge : x < b := hrough.trans_le (Nat.minFac_le_of_dvd hb2 hbdvd)
  have hbprime : b.Prime := by
    by_contra h
    have hmin : n.minFac ≤ b.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
        ((Nat.minFac_dvd b).trans hbdvd)
    have hsquare : (x + 1) ^ 2 ≤ b :=
      (Nat.pow_le_pow_left (by omega : x + 1 ≤ b.minFac) 2).trans
        (Nat.minFac_sq_le_self (by omega) h)
    have hcube : (x + 1) ^ 3 ≤ n := calc
      (x + 1) ^ 3 = (x + 1) * (x + 1) ^ 2 := by ring
      _ ≤ n.minFac * b := Nat.mul_le_mul (by omega) hsquare
      _ = n := hb.symm
    exact (Nat.not_le_of_lt hsize) hcube
  exact ⟨n.minFac, b, ha, hbprime, hrough, hblarge, hb⟩

theorem main :
    H1 → H2 → OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1.H2 := by
  intro hlower hupper N
  obtain ⟨K, hK⟩ := hupper
  obtain ⟨k, hk, hl⟩ := hlower (max (max K N) 5)
  have hu := hK k (by omega)
  have hNk : N ≤ k := by omega
  have hk5 : 5 ≤ k := by omega
  have hx : 32 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk5
  have hwitness : ∃ p ∈ roughInputs k, (8 * p ^ 2 - 1).Prime := by
    by_contra! hnone
    have hsubset : roughInputs k ⊆ balancedProducts k := by
      intro p hp
      obtain ⟨hinput, hrough⟩ := Finset.mem_filter.mp hp
      obtain ⟨hinterval, hprime⟩ := Finset.mem_filter.mp hinput
      have hlt : p < 2 * 2 ^ k := by
        simpa only [pow_succ'] using (Finset.mem_Ico.mp hinterval).2
      have hn : 2 ≤ 8 * p ^ 2 - 1 := by
        have hp2 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hprime.two_le 2
        omega
      have hsize : 8 * p ^ 2 - 1 < (2 ^ k + 1) ^ 3 := calc
        _ ≤ 8 * p ^ 2 := Nat.sub_le ..
        _ ≤ 8 * (2 * 2 ^ k) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hlt.le 2)
        _ = 32 * (2 ^ k) ^ 2 := by ring
        _ ≤ 2 ^ k * (2 ^ k) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (2 ^ k) ^ 3 := by ring
        _ < (2 ^ k + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      obtain ⟨a, b, ha, hb, hax, hbx, hab⟩ :=
        factor_of_rough_composite hn hrough hsize (hnone p hp)
      have hal : a ≤ 8 * p ^ 2 - 1 := Nat.le_of_dvd (by omega) ⟨b, hab⟩
      have hbl : b ≤ 8 * p ^ 2 - 1 :=
        Nat.le_of_dvd (by omega) ⟨a, by simpa only [Nat.mul_comm] using hab⟩
      exact Finset.mem_filter.mpr
        ⟨hinput, a, Finset.mem_range.mpr (by omega),
          b, Finset.mem_range.mpr (by omega), ha, hb, hax, hbx, hab⟩
    have hcard := Finset.card_le_card hsubset
    have hcounts := Nat.mul_le_mul_left ((k + 1) ^ 5) (Nat.pow_le_pow_left hcard 2)
    exact (Nat.not_le_of_lt hu) (hl.trans hcounts)
  obtain ⟨p, hp, hvalue⟩ := hwitness
  obtain ⟨hinterval, hprime⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hpN : N ≤ p :=
    hNk.trans (Nat.lt_two_pow_self.le.trans (Finset.mem_Ico.mp hinterval).1)
  have hsize : 3 * p < 8 * p ^ 2 - 1 := by
    have hp2 : 2 ≤ p := hprime.two_le
    have hpoly : 3 * p + 2 ≤ 8 * p ^ 2 := by nlinarith
    omega
  refine ⟨3 * p, Nat.mul_le_mul_left 3 (Nat.sInf_le (m := p) ?_)⟩
  refine ⟨hpN, hprime, ?_⟩
  intro q hq hqprime hdvd
  have hmin := Nat.minFac_le_of_dvd hqprime.two_le hdvd
  rw [hvalue.minFac_eq] at hmin
  omega

end OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1
