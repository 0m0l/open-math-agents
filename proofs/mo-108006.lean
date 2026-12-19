import OMAStatements.S_mo_108006

open Finset OMA.S_mo_108006

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  constructor
  · intro m n hnm
    have hm : m ≠ 0 := by omega
    obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
    have hK : HasLargePrime m n (p - m + 1) := by
      refine ⟨p, hp, by omega, ?_⟩
      have hmem : p - m ∈ range (p - m + 1) := mem_range.mpr (by omega)
      have heq : p = m + (p - m) := by omega
      calc p = m + (p - m) := heq
        _ ∣ ∏ j ∈ range (p - m + 1), (m + j) := dvd_prod_of_mem _ hmem
    have hex : ∃ k, HasLargePrime m n k := ⟨p - m + 1, hK⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
    · have := Nat.find_min' hex hK
      omega
    · intro j hj
      exact Nat.find_min hex hj
  · intro n p hn hp hnp _hp2n hmin
    constructor
    · refine ⟨p, hp, hnp, ?_⟩
      have hmem : p - n - 1 ∈ range (p - n) := mem_range.mpr (by omega)
      have heq : p = n + 1 + (p - n - 1) := by omega
      calc p = n + 1 + (p - n - 1) := heq
        _ ∣ ∏ j ∈ range (p - n), (n + 1 + j) := dvd_prod_of_mem _ hmem
    · intro j hj ⟨q, hq, hnq, hqdvd⟩
      obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finset_prod_iff _).mp hqdvd
      have hqp := hmin q hq hnq
      have hi' : i < j := mem_range.mp hi
      have hle : q ≤ n + 1 + i := Nat.le_of_dvd (by omega) hqi
      omega
