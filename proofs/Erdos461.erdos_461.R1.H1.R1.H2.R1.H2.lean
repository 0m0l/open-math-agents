import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H2_R1.H2 := by
  intro q hq
  let K := 2 * q * (100 * (2 ^ q - 2) : ℕ)
  refine ⟨2 ^ ((q + 1) * K), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with t ht
  intro m hm hmt
  let S := m.primeFactors.filter fun p => t ≤ p ^ K
  have hprod : ∏ p ∈ S, p ≤ m :=
    Nat.le_of_dvd hm ((prod_dvd_prod_of_subset S m.primeFactors (fun p => p)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m))
  have htm : m ≤ t ^ (q + 1) := by
    have h : t ≤ t ^ q := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 1 ≤ q)
    rw [pow_succ]
    exact hmt.trans (calc
      t ^ q + t ≤ t ^ q * 2 := by omega
      _ ≤ t ^ q * t := Nat.mul_le_mul_left _ ht)
  have hcard : S.card ≤ (q + 1) * K := by
    apply (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp
    calc
      t ^ S.card = ∏ _p ∈ S, t := by simp
      _ ≤ ∏ p ∈ S, p ^ K := prod_le_prod' fun p hp => (mem_filter.mp hp).2
      _ = (∏ p ∈ S, p) ^ K := by rw [prod_pow]
      _ ≤ (t ^ (q + 1)) ^ K := Nat.pow_le_pow_left (hprod.trans htm) _
      _ = _ := (pow_mul _ _ _).symm
  refine le_trans (card_le_card (t := S.powerset.image (fun s => ∏ p ∈ s, p)) ?_) ?_
  · intro d hd
    obtain ⟨hd, hdvd⟩ := mem_filter.mp hd
    obtain ⟨hi, _, hn, hall⟩ := mem_filter.mp hd
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp hi).1; omega
    refine mem_image.mpr ⟨d.primeFactorsList.toFinset, mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hp' := List.mem_toFinset.mp hp
      obtain ⟨hprime, hdiv⟩ := (Nat.mem_primeFactorsList hd0).mp hp'
      refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdiv.trans hdvd, hm.ne'⟩, ?_⟩
      apply le_trans _ (hall p hp').2.1.le
      exact Nat.le_self_pow (by omega) _
    · rw [List.prod_toFinset _ hn]
      simpa using Nat.prod_primeFactorsList hd0
  · refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) hcard
