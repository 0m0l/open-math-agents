import OMAReductions.R_oeis_a211165_R2_H2_R1

-- Only five first primes and seven practical numbers are needed.
open OMA.S_oeis_a211165

private theorem bounded {s : Set (ℕ × ℕ × ℕ)} (n : ℕ)
    (h : ∀ x ∈ s, x.1 + x.2.1 + x.2.2 = n) : s.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  intro x hx
  have e := h x hx
  exact ⟨show x.1 ≤ n by omega, show x.2.1 ≤ n by omega, show x.2.2 ≤ n by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical_of_table (m : ℕ) (hm : 0 < m)
    (h : ∀ k : Fin ((∑ d ∈ m.divisors, d) + 1),
      ∃ s ∈ m.divisors.powerset, ∑ d ∈ s, d = k.val) : Practical m := by
  refine ⟨hm, ?_⟩
  intro k hk
  obtain ⟨s, hs, he⟩ := h ⟨k, Nat.lt_succ_of_le hk⟩
  exact ⟨s, Finset.mem_powerset.mp hs, he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical2 : Practical 2 :=
  practical_of_table 2 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical4 : Practical 4 :=
  practical_of_table 4 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical6 : Practical 6 :=
  practical_of_table 6 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical8 : Practical 8 :=
  practical_of_table 8 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical16 : Practical 16 :=
  practical_of_table 16 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical18 : Practical 18 :=
  practical_of_table 18 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical20 : Practical 20 :=
  practical_of_table 20 (by decide) (by decide +kernel)

private abbrev Row (i : ℕ) : Prop :=
  ∃ x : ℕ × ℕ × ℕ, P (2*i+1) x.1 x.2.1 x.2.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3 (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 17) : Row i := by
  interval_cases i
  · exact ⟨(3, 3, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 3, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 3, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 5, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 11, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 11, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 3, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 5, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 17, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 17, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 3, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 5, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 5, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 17, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 11, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases18 (i : ℕ) (lo : 18 ≤ i) (hi : i ≤ 32) : Row i := by
  interval_cases i
  · exact ⟨(3, 29, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(5, 29, 5), by decide, by decide, practical4, practical6, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 17, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 17, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 29, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 41, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 41, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(5, 41, 5), by decide, by decide, practical4, practical6, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 29, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 29, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 41, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(5, 41, 13), by decide, by decide, practical4, practical6, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 3, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 5, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 41, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases33 (i : ℕ) (lo : 33 ≤ i) (hi : i ≤ 47) : Row i := by
  interval_cases i
  · exact ⟨(3, 59, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 11, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 11, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 11, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 17, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 71, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 71, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(5, 71, 5), by decide, by decide, practical4, practical6, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 59, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 59, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 29, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 29, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 29, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(17, 71, 5), by decide, by decide, practical16, practical18, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 3, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases48 (i : ℕ) (lo : 48 ≤ i) (hi : i ≤ 62) : Row i := by
  interval_cases i
  · exact ⟨(3, 5, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 41, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 41, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 11, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 101, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 101, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 17, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 107, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 107, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 107, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 59, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 59, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 29, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 107, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 101, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases63 (i : ℕ) (lo : 63 ≤ i) (hi : i ≤ 77) : Row i := by
  interval_cases i
  · exact ⟨(5, 101, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 71, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 107, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 41, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(5, 41, 89), by decide, by decide, practical4, practical6, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(7, 41, 89), by decide, by decide, practical6, practical8, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(17, 101, 21), by decide, by decide, practical16, practical18, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 137, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 137, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 137, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(5, 137, 5), by decide, by decide, practical4, practical6, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(7, 137, 5), by decide, by decide, practical6, practical8, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 59, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 137, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 149, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases78 (i : ℕ) (lo : 78 ≤ i) (hi : i ≤ 92) : Row i := by
  interval_cases i
  · exact ⟨(3, 149, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 101, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 137, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 71, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 107, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 107, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 107, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(17, 149, 5), by decide, by decide, practical16, practical18, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 149, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 149, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(7, 149, 21), by decide, by decide, practical6, practical8, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(17, 107, 55), by decide, by decide, practical16, practical18, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(19, 107, 55), by decide, by decide, practical18, practical20, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 179, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 179, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases93 (i : ℕ) (lo : 93 ≤ i) (hi : i ≤ 107) : Row i := by
  interval_cases i
  · exact ⟨(3, 179, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(5, 179, 5), by decide, by decide, practical4, practical6, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(7, 179, 5), by decide, by decide, practical6, practical8, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 101, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 137, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 191, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 107, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 197, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 179, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 197, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 149, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 149, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 149, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 197, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 191, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases108 (i : ℕ) (lo : 108 ≤ i) (hi : i ≤ 122) : Row i := by
  interval_cases i
  · exact ⟨(5, 191, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(7, 191, 21), by decide, by decide, practical6, practical8, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 197, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(5, 197, 21), by decide, by decide, practical4, practical6, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(7, 197, 21), by decide, by decide, practical6, practical8, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(17, 197, 13), by decide, by decide, practical16, practical18, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 137, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 227, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 227, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 227, 5), by decide, by decide, practical2, practical4, by decide, by decide, 5, by norm_num⟩
  · exact ⟨(3, 179, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 3, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 5, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 227, 13), by decide, by decide, practical2, practical4, by decide, by decide, 7, by norm_num⟩
  · exact ⟨(3, 239, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases123 (i : ℕ) (lo : 123 ≤ i) (hi : i ≤ 137) : Row i := by
  interval_cases i
  · exact ⟨(3, 11, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 191, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 227, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 17, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 197, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 197, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 197, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(17, 11, 233), by decide, by decide, practical16, practical18, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 239, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 29, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(5, 29, 233), by decide, by decide, practical4, practical6, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(7, 29, 233), by decide, by decide, practical6, practical8, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 179, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 269, 1), by decide, by decide, practical2, practical4, by decide, by decide, 1, by norm_num⟩
  · exact ⟨(3, 269, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases138 (i : ℕ) (lo : 138 ≤ i) (hi : i ≤ 152) : Row i := by
  interval_cases i
  · exact ⟨(3, 41, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(5, 41, 233), by decide, by decide, practical4, practical6, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(7, 41, 233), by decide, by decide, practical6, practical8, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 191, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 227, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(3, 281, 3), by decide, by decide, practical2, practical4, by decide, by decide, 4, by norm_num⟩
  · exact ⟨(3, 197, 89), by decide, by decide, practical2, practical4, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(5, 197, 89), by decide, by decide, practical4, practical6, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 269, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩
  · exact ⟨(3, 59, 233), by decide, by decide, practical2, practical4, by decide, by decide, 13, by norm_num⟩
  · exact ⟨(3, 239, 55), by decide, by decide, practical2, practical4, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(5, 239, 55), by decide, by decide, practical4, practical6, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(7, 239, 55), by decide, by decide, practical6, practical8, by decide, by decide, 10, by norm_num⟩
  · exact ⟨(17, 197, 89), by decide, by decide, practical16, practical18, by decide, by decide, 11, by norm_num⟩
  · exact ⟨(3, 281, 21), by decide, by decide, practical2, practical4, by decide, by decide, 8, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 152) : Row i := by
  by_cases hb3 : i ≤ 17
  · exact cases3 i (by omega) hb3
  by_cases hb18 : i ≤ 32
  · exact cases18 i (by omega) hb18
  by_cases hb33 : i ≤ 47
  · exact cases33 i (by omega) hb33
  by_cases hb48 : i ≤ 62
  · exact cases48 i (by omega) hb48
  by_cases hb63 : i ≤ 77
  · exact cases63 i (by omega) hb63
  by_cases hb78 : i ≤ 92
  · exact cases78 i (by omega) hb78
  by_cases hb93 : i ≤ 107
  · exact cases93 i (by omega) hb93
  by_cases hb108 : i ≤ 122
  · exact cases108 i (by omega) hb108
  by_cases hb123 : i ≤ 137
  · exact cases123 i (by omega) hb123
  exact cases138 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a211165_R2_H2_R1.H1 := by
  intro n hl hu ho
  obtain ⟨i,hi⟩ := ho
  unfold a
  apply (Set.ncard_pos (bounded n (fun _ h => h.1))).2
  subst n
  exact allCases i (by omega) (by omega)
