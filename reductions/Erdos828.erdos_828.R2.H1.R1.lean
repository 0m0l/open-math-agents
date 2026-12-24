import OMAReductions.R_Erdos828_erdos_828_R2

-- Reduction Erdos828.erdos_828.R2.H1.R1 of step Erdos828.erdos_828.R2.H1
-- Credit: @Alewawa

/-! The unit shift uses products of distinct primes. Larger shifts use a prime completion. -/

namespace OMA.R_Erdos828_erdos_828_R2_H1_R1

open scoped BigOperators

/-- For the unit shift, the finite prime sets cannot be supported on bounded primes. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧
    (∃ p ∈ s, B < p) ∧
    (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1

/-- For each larger shift, arbitrarily large odd cofactors admit a new largest prime. -/
def H2 : Prop :=
  ∀ a : ℕ, Odd a → 1 < a → ∀ B : ℕ, ∃ m q d : ℕ,
    B < m ∧ Odd m ∧ q * d = m + a ∧ m.totient ∣ m + d ∧
    a < q + 1 ∧ Nat.Prime (q + 1) ∧ (∀ p ∈ m.primeFactors, p < q + 1)

private theorem unit_witness {B : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p ∧ Odd p) (hlarge : ∃ p ∈ s, B < p)
    (hdvd : (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ n.totient ∣ n + 1 := by
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).1.pos
  have hodd : Odd (∏ p ∈ s, p) :=
    Finset.prod_induction (fun p => p) Odd (fun _ _ ha hb => ha.mul hb)
      odd_one (fun p hp => (hs p hp).2)
  have hfac := Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have htot : (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hfac]
    simp only [Nat.div_self hpos, one_mul]
  obtain ⟨p, hps, hpB⟩ := hlarge
  have hle : p ≤ ∏ t ∈ s, t :=
    Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun t => t) hps)
  exact ⟨_, hpB.trans_le hle, hodd, htot.symm ▸ hdvd⟩

private theorem complete_prime {a m q d : ℕ} (hfac : q * d = m + a)
    (hdvd : m.totient ∣ m + d) (hp : Nat.Prime (q + 1)) (hpm : ¬ (q + 1) ∣ m) :
    ((q + 1) * m).totient ∣ (q + 1) * m + a := by
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm, Nat.add_sub_cancel]
  calc
    q * m.totient ∣ q * (m + d) := Nat.mul_dvd_mul_left q hdvd
    _ = (q + 1) * m + a := by
      rw [Nat.mul_add, hfac]
      ring

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2.H1 := by
  intro h1 h2 a ha ha_pos
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have ha_odd : Odd a.toNat := by
    rw [← Int.odd_coe_nat, ha_cast]
    exact ha
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hnB, hnodd, hndvd⟩ :
      ∃ n : ℕ, B < n ∧ Odd n ∧ n.totient ∣ n + a.toNat := by
    by_cases h : a.toNat = 1
    · obtain ⟨s, hs, hlarge, hdvd⟩ := h1 B
      simpa only [h] using unit_witness hs hlarge hdvd
    · have ha_gt : 1 < a.toNat := by omega
      obtain ⟨m, q, d, hmB, hmodd, hfac, hdvd, hq, hp, hmax⟩ :=
        h2 a.toNat ha_odd ha_gt B
      have hpm : ¬ (q + 1) ∣ m := by
        intro hdiv
        have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩
        exact (lt_irrefl _) (hmax (q + 1) hmem)
      have hpodd : Odd (q + 1) := hp.odd_of_ne_two (by omega)
      have hle : m ≤ (q + 1) * m := Nat.le_mul_of_pos_left m (by omega)
      exact ⟨_, hmB.trans_le hle, hpodd.mul hmodd, complete_prime hfac hdvd hp hpm⟩
  have hcast : (n.totient : ℤ) ∣ (n : ℤ) + (a.toNat : ℤ) := by
    exact_mod_cast hndvd
  exact ⟨n, ⟨hnodd, by simpa only [ha_cast] using hcast⟩, hnB⟩

end OMA.R_Erdos828_erdos_828_R2_H1_R1
