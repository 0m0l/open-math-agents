import OMAReductions.R_oeis_a066868_R1

namespace OMA.F1A066868

open OMA.S_oeis_a066868

/-- A decision procedure for `IsSafePrime`: `p` odd, `(p - 1) / 2` prime and `p` prime. -/
instance decSafe : DecidablePred IsSafePrime := fun p =>
  decidable_of_iff (p % 2 = 1 ∧ Nat.Prime ((p - 1) / 2) ∧ Nat.Prime p) (by
    constructor
    · rintro ⟨hodd, hr, hp⟩
      exact ⟨hp, (p - 1) / 2, hr, by omega⟩
    · rintro ⟨hp, r, hr, rfl⟩
      refine ⟨by omega, ?_, hp⟩
      rwa [show (2 * r + 1 - 1) / 2 = r by omega])

/-- `nth IsSafePrime i = q` once `q` is a safe prime preceded by exactly `i` safe primes. -/
theorem nth_val (i q : ℕ) (hq : IsSafePrime q) (hc : Nat.count IsSafePrime q = i) :
    Nat.nth IsSafePrime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

theorem s0 : Nat.nth IsSafePrime 0 = 5 :=
  nth_val 0 5 (by decide +kernel) (by decide +kernel)

theorem s1 : Nat.nth IsSafePrime 1 = 7 :=
  nth_val 1 7 (by decide +kernel) (by decide +kernel)

theorem s2 : Nat.nth IsSafePrime 2 = 11 :=
  nth_val 2 11 (by decide +kernel) (by decide +kernel)

theorem s3 : Nat.nth IsSafePrime 3 = 23 :=
  nth_val 3 23 (by decide +kernel) (by decide +kernel)

theorem s4 : Nat.nth IsSafePrime 4 = 47 :=
  nth_val 4 47 (by decide +kernel) (by decide +kernel)

theorem s5 : Nat.nth IsSafePrime 5 = 59 :=
  nth_val 5 59 (by decide +kernel) (by decide +kernel)

theorem s6 : Nat.nth IsSafePrime 6 = 83 :=
  nth_val 6 83 (by decide +kernel) (by decide +kernel)

theorem s7 : Nat.nth IsSafePrime 7 = 107 :=
  nth_val 7 107 (by decide +kernel) (by decide +kernel)

theorem s8 : Nat.nth IsSafePrime 8 = 167 :=
  nth_val 8 167 (by decide +kernel) (by decide +kernel)

theorem s9 : Nat.nth IsSafePrime 9 = 179 :=
  nth_val 9 179 (by decide +kernel) (by decide +kernel)

theorem s10 : Nat.nth IsSafePrime 10 = 227 :=
  nth_val 10 227 (by decide +kernel) (by decide +kernel)

theorem s11 : Nat.nth IsSafePrime 11 = 263 :=
  nth_val 11 263 (by decide +kernel) (by decide +kernel)

theorem s12 : Nat.nth IsSafePrime 12 = 347 :=
  nth_val 12 347 (by decide +kernel) (by decide +kernel)

theorem s13 : Nat.nth IsSafePrime 13 = 359 :=
  nth_val 13 359 (by decide +kernel) (by decide +kernel)

theorem s14 : Nat.nth IsSafePrime 14 = 383 :=
  nth_val 14 383 (by decide +kernel) (by decide +kernel)

theorem s15 : Nat.nth IsSafePrime 15 = 467 :=
  nth_val 15 467 (by decide +kernel) (by decide +kernel)

theorem s16 : Nat.nth IsSafePrime 16 = 479 :=
  nth_val 16 479 (by decide +kernel) (by decide +kernel)

theorem p0 : ∑ i ∈ Finset.range 0, Nat.nth IsSafePrime i = 0 := rfl

theorem p1 : ∑ i ∈ Finset.range 1, Nat.nth IsSafePrime i = 5 := by
  rw [Finset.sum_range_succ, p0, s0]

theorem p2 : ∑ i ∈ Finset.range 2, Nat.nth IsSafePrime i = 12 := by
  rw [Finset.sum_range_succ, p1, s1]

theorem p3 : ∑ i ∈ Finset.range 3, Nat.nth IsSafePrime i = 23 := by
  rw [Finset.sum_range_succ, p2, s2]

theorem p4 : ∑ i ∈ Finset.range 4, Nat.nth IsSafePrime i = 46 := by
  rw [Finset.sum_range_succ, p3, s3]

theorem p5 : ∑ i ∈ Finset.range 5, Nat.nth IsSafePrime i = 93 := by
  rw [Finset.sum_range_succ, p4, s4]

theorem p6 : ∑ i ∈ Finset.range 6, Nat.nth IsSafePrime i = 152 := by
  rw [Finset.sum_range_succ, p5, s5]

theorem p7 : ∑ i ∈ Finset.range 7, Nat.nth IsSafePrime i = 235 := by
  rw [Finset.sum_range_succ, p6, s6]

theorem p8 : ∑ i ∈ Finset.range 8, Nat.nth IsSafePrime i = 342 := by
  rw [Finset.sum_range_succ, p7, s7]

theorem p9 : ∑ i ∈ Finset.range 9, Nat.nth IsSafePrime i = 509 := by
  rw [Finset.sum_range_succ, p8, s8]

theorem p10 : ∑ i ∈ Finset.range 10, Nat.nth IsSafePrime i = 688 := by
  rw [Finset.sum_range_succ, p9, s9]

theorem p11 : ∑ i ∈ Finset.range 11, Nat.nth IsSafePrime i = 915 := by
  rw [Finset.sum_range_succ, p10, s10]

theorem p12 : ∑ i ∈ Finset.range 12, Nat.nth IsSafePrime i = 1178 := by
  rw [Finset.sum_range_succ, p11, s11]

theorem p13 : ∑ i ∈ Finset.range 13, Nat.nth IsSafePrime i = 1525 := by
  rw [Finset.sum_range_succ, p12, s12]

theorem p14 : ∑ i ∈ Finset.range 14, Nat.nth IsSafePrime i = 1884 := by
  rw [Finset.sum_range_succ, p13, s13]

theorem p15 : ∑ i ∈ Finset.range 15, Nat.nth IsSafePrime i = 2267 := by
  rw [Finset.sum_range_succ, p14, s14]

theorem p16 : ∑ i ∈ Finset.range 16, Nat.nth IsSafePrime i = 2734 := by
  rw [Finset.sum_range_succ, p15, s15]

theorem p17 : ∑ i ∈ Finset.range 17, Nat.nth IsSafePrime i = 3213 := by
  rw [Finset.sum_range_succ, p16, s16]

/-- For each `n ≤ 60` an explicit number `k ≤ 17` of leading safe primes gives a prime. -/
theorem H1_holds : OMA.R_oeis_a066868_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨10, by norm_num, by rw [p10]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨12, by norm_num, by rw [p12]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [p3]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨7, by norm_num, by rw [p7]; norm_num⟩
  · exact ⟨12, by norm_num, by rw [p12]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨7, by norm_num, by rw [p7]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [p3]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [p6]; norm_num⟩
  · exact ⟨17, by norm_num, by rw [p17]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [p3]; norm_num⟩
  · exact ⟨6, by norm_num, by rw [p6]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [p3]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨11, by norm_num, by rw [p11]; norm_num⟩
  · exact ⟨12, by norm_num, by rw [p12]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [p1]; norm_num⟩
  · exact ⟨4, by norm_num, by rw [p4]; norm_num⟩
  · exact ⟨5, by norm_num, by rw [p5]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [p2]; norm_num⟩
  · exact ⟨3, by norm_num, by rw [p3]; norm_num⟩

end OMA.F1A066868

theorem OMA.solution : OMA.R_oeis_a066868_R1.H1 := OMA.F1A066868.H1_holds
