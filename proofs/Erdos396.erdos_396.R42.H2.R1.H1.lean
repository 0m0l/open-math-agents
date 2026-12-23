import OMAReductions.R_Erdos396_erdos_396_R42_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R42_H2_R1.H1 := by
  intro k n p hn hk hp hd
  let q := p ^ ((n.descFactorial (k + 1)).factorization p)
  have hq : q ∣ n.descFactorial (k + 1) := Nat.ordProj_dvd _ _
  rw [Nat.descFactorial_eq_prod_range] at hd hq
  obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hi' := mem_range.mp hi
  have hc : Nat.Coprime p (∏ j ∈ (range (k + 1)).erase i, (n - j)) := by
    rw [hp.coprime_iff_not_dvd, hp.prime.dvd_finsetProd_iff]
    rintro ⟨j, hj, hdj⟩
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    have hjk := mem_range.mp hj'
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.le_of_dvd (by omega : 0 < (n - j) - (n - i)) (Nat.dvd_sub hdj hdi)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < (n - i) - (n - j)) (Nat.dvd_sub hdi hdj)
      omega
  rw [← prod_erase_mul _ _ hi] at hq
  have hqi : q ∣ n - i := (hc.pow_left _).dvd_of_dvd_mul_left hq
  change n % q ≤ k
  calc
    n % q = ((n - i) + i) % q := by rw [Nat.sub_add_cancel (by omega : i ≤ n)]
    _ = i % q := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqi, zero_add, Nat.mod_mod]
    _ ≤ i := Nat.mod_le _ _
    _ ≤ k := by omega
