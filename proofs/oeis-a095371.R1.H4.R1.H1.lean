import OMAReductions.R_oeis_a095371_R1_H4_R1

namespace A095371RecordGrowth

open OMA.S_oeis_a095371

private theorem repunit_pos {k : ℕ} (hk : 1 ≤ k) : 0 < repunit k := by
  have h : 10 ≤ (10 : ℕ) ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hk
  exact Nat.div_pos (by omega : 9 ≤ 10 ^ k - 1) (by decide)

/-- Each prime above ten divides the repunit at a multiple of its predecessor. -/
private theorem dvd_repunit {p k : ℕ} (hp : p.Prime) (hp10 : 10 < p)
    (hk : p - 1 ∣ k) : p ∣ repunit k := by
  have h10 : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hp10) (Nat.le_of_dvd (by decide : 0 < 10) h))
  have h9c : p.Coprime 9 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt (by omega : 9 < p)) (Nat.le_of_dvd (by decide : 0 < 9) h))
  have hpmod : (10 : ℕ) ^ k ≡ 1 [MOD p] := by
    obtain ⟨r, hr⟩ := hk
    rw [hr, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_card_sub_one_eq_one hp h10.symm).pow r
  have h9mod : (10 : ℕ) ^ k ≡ 1 [MOD 9] := by
    simpa only [one_pow] using (show (10 : ℕ) ≡ 1 [MOD 9] by decide).pow k
  have h9 : 9 ∣ 10 ^ k - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h9mod)
  have hpd : p ∣ 10 ^ k - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hpmod)
  have he : 9 * repunit k = 10 ^ k - 1 := Nat.mul_div_cancel' h9
  rw [← he] at hpd
  exact h9c.dvd_of_dvd_mul_left hpd

private theorem count_unbounded (M : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ M < (repunit k).primeFactors.card := by
  have hi : {p : ℕ | 10 < p ∧ p.Prime}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max (N + 1) 11)
    have hN := (le_max_left (N + 1) 11).trans hp
    have h11 := (le_max_right (N + 1) 11).trans hp
    exact ⟨p, ⟨by omega, hprime⟩, by omega⟩
  obtain ⟨P, hP, hcard⟩ := hi.exists_subset_card_eq (M + 1)
  let k := ∏ p ∈ P, (p - 1)
  have hlocal (p : ℕ) (hp : p ∈ P) : 10 < p ∧ p.Prime := hP hp
  have hk0 : 0 < k := Finset.prod_pos (s := P) (f := fun p : ℕ => p - 1) fun p hp => by
    have h := (hlocal p hp).1
    exact Nat.sub_pos_of_lt (by omega)
  have hk : 1 ≤ k := Nat.succ_le_of_lt hk0
  have hsub : P ⊆ (repunit k).primeFactors := by
    intro p hp
    obtain ⟨hbound, hprime⟩ := hlocal p hp
    exact hprime.mem_primeFactors
      (dvd_repunit hprime hbound (Finset.dvd_prod_of_mem (fun v => v - 1) hp))
      (repunit_pos hk).ne'
  have h := Finset.card_le_card hsub
  exact ⟨k, hk, by omega⟩

private theorem record_infinite : (Set.ofPred IsRecord).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let factorCount (k : ℕ) := (repunit k).primeFactors.card
  let bound := (Finset.range (N + 1)).sup factorCount
  have ex : ∃ k : ℕ, 1 ≤ k ∧ bound < factorCount k := count_unbounded bound
  let k := Nat.find ex
  have hk : 1 ≤ k ∧ bound < factorCount k := Nat.find_spec ex
  refine ⟨k, ⟨hk.1, ?_⟩, ?_⟩
  · intro j hj hjk
    have hle : factorCount j ≤ bound := by
      by_contra! hgt
      exact (Nat.find_min ex hjk) ⟨hj, hgt⟩
    exact hle.trans_lt hk.2
  · by_contra! hle
    have h : factorCount k ≤ bound :=
      Finset.le_sup (f := factorCount) (Finset.mem_range.mpr (by omega))
    omega

theorem growth : OMA.R_oeis_a095371_R1_H4_R1.H1 := by
  intro n m hn hnm
  have hi := Nat.nth_mem_of_infinite record_infinite (n - 1)
  have hj := Nat.nth_mem_of_infinite record_infinite (m - 1)
  have horder := Nat.nth_strictMono record_infinite (show n - 1 < m - 1 by omega)
  exact hj.2 _ hi.1 horder

end A095371RecordGrowth

theorem OMA.solution : OMA.R_oeis_a095371_R1_H4_R1.H1 := A095371RecordGrowth.growth
