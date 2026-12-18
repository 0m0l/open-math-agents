import OMAStatements.S_oeis_a276069

/-!
# A276069: reflected-prime decompositions above the last listed exception

The 66 indices from 959 through 1024 each have an explicit pair of reflected
primes. The pair certificates verify the reflection exponent by inequalities
between consecutive powers of three. Only the finite classification through
958 and the tail beyond 1024 remain.

Source: https://oeis.org/A276069
Earlier work on the listed exceptions: @RicoMinovo, PR #162161.
-/

namespace OMA.R_oeis_a276069_R1

open OMA.S_oeis_a276069

private theorem certifies (p k reflected : ℕ) (hp : p.Prime)
    (hl : 3 ^ k ≤ 2 * p - 1) (hu : 2 * p - 1 < 3 ^ (k + 1))
    (hr : 2 * 3 ^ k - p = reflected) (hq : reflected.Prime) :
    inA274987 p := by
  exact ⟨hp, by rwa [Nat.log_eq_of_pow_le_of_lt_pow hl hu, hr]⟩

private theorem p3 : inA274987 3 :=
  certifies 3 1 3 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p5 : inA274987 5 :=
  certifies 5 2 13 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p7 : inA274987 7 :=
  certifies 7 2 11 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p11 : inA274987 11 :=
  certifies 11 2 7 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p13 : inA274987 13 :=
  certifies 13 2 5 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p17 : inA274987 17 :=
  certifies 17 3 37 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p23 : inA274987 23 :=
  certifies 23 3 31 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p31 : inA274987 31 :=
  certifies 31 3 23 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p37 : inA274987 37 :=
  certifies 37 3 17 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p53 : inA274987 53 :=
  certifies 53 4 109 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p59 : inA274987 59 :=
  certifies 59 4 103 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p61 : inA274987 61 :=
  certifies 61 4 101 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p73 : inA274987 73 :=
  certifies 73 4 89 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p83 : inA274987 83 :=
  certifies 83 4 79 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p101 : inA274987 101 :=
  certifies 101 4 61 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p103 : inA274987 103 :=
  certifies 103 4 59 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p109 : inA274987 109 :=
  certifies 109 4 53 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p139 : inA274987 139 :=
  certifies 139 5 347 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p193 : inA274987 193 :=
  certifies 193 5 293 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p307 : inA274987 307 :=
  certifies 307 5 179 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p359 : inA274987 359 :=
  certifies 359 5 127 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p397 : inA274987 397 :=
  certifies 397 6 1061 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p461 : inA274987 461 :=
  certifies 461 6 997 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p491 : inA274987 491 :=
  certifies 491 6 967 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p661 : inA274987 661 :=
  certifies 661 6 797 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1291 : inA274987 1291 :=
  certifies 1291 7 3083 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1487 : inA274987 1487 :=
  certifies 1487 7 2887 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1583 : inA274987 1583 :=
  certifies 1583 7 2791 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1621 : inA274987 1621 :=
  certifies 1621 7 2753 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1783 : inA274987 1783 :=
  certifies 1783 7 2591 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1823 : inA274987 1823 :=
  certifies 1823 7 2551 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1831 : inA274987 1831 :=
  certifies 1831 7 2543 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1871 : inA274987 1871 :=
  certifies 1871 7 2503 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1901 : inA274987 1901 :=
  certifies 1901 7 2473 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1907 : inA274987 1907 :=
  certifies 1907 7 2467 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1933 : inA274987 1933 :=
  certifies 1933 7 2441 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1951 : inA274987 1951 :=
  certifies 1951 7 2423 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1993 : inA274987 1993 :=
  certifies 1993 7 2381 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p1997 : inA274987 1997 :=
  certifies 1997 7 2377 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p2003 : inA274987 2003 :=
  certifies 2003 7 2371 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p2017 : inA274987 2017 :=
  certifies 2017 7 2357 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)
private theorem p2027 : inA274987 2027 :=
  certifies 2027 7 2347 (by norm_num) (by norm_num) (by norm_num) (by rfl) (by norm_num)

set_option maxHeartbeats 1000000 in
private theorem middle (n : ℕ) (h₁ : 959 ≤ n) (h₂ : n ≤ 1024) :
    HasDecomposition n := by
  interval_cases n
  · exact ⟨11, 1907, p11, p1907, rfl⟩
  · exact ⟨13, 1907, p13, p1907, rfl⟩
  · exact ⟨139, 1783, p139, p1783, rfl⟩
  · exact ⟨17, 1907, p17, p1907, rfl⟩
  · exact ⟨103, 1823, p103, p1823, rfl⟩
  · exact ⟨307, 1621, p307, p1621, rfl⟩
  · exact ⟨23, 1907, p23, p1907, rfl⟩
  · exact ⟨31, 1901, p31, p1901, rfl⟩
  · exact ⟨103, 1831, p103, p1831, rfl⟩
  · exact ⟨3, 1933, p3, p1933, rfl⟩
  · exact ⟨5, 1933, p5, p1933, rfl⟩
  · exact ⟨7, 1933, p7, p1933, rfl⟩
  · exact ⟨359, 1583, p359, p1583, rfl⟩
  · exact ⟨11, 1933, p11, p1933, rfl⟩
  · exact ⟨13, 1933, p13, p1933, rfl⟩
  · exact ⟨461, 1487, p461, p1487, rfl⟩
  · exact ⟨17, 1933, p17, p1933, rfl⟩
  · exact ⟨661, 1291, p661, p1291, rfl⟩
  · exact ⟨3, 1951, p3, p1951, rfl⟩
  · exact ⟨5, 1951, p5, p1951, rfl⟩
  · exact ⟨7, 1951, p7, p1951, rfl⟩
  · exact ⟨53, 1907, p53, p1907, rfl⟩
  · exact ⟨11, 1951, p11, p1951, rfl⟩
  · exact ⟨13, 1951, p13, p1951, rfl⟩
  · exact ⟨59, 1907, p59, p1907, rfl⟩
  · exact ⟨17, 1951, p17, p1951, rfl⟩
  · exact ⟨37, 1933, p37, p1933, rfl⟩
  · exact ⟨101, 1871, p101, p1871, rfl⟩
  · exact ⟨23, 1951, p23, p1951, rfl⟩
  · exact ⟨193, 1783, p193, p1783, rfl⟩
  · exact ⟨491, 1487, p491, p1487, rfl⟩
  · exact ⟨73, 1907, p73, p1907, rfl⟩
  · exact ⟨31, 1951, p31, p1951, rfl⟩
  · exact ⟨83, 1901, p83, p1901, rfl⟩
  · exact ⟨53, 1933, p53, p1933, rfl⟩
  · exact ⟨37, 1951, p37, p1951, rfl⟩
  · exact ⟨83, 1907, p83, p1907, rfl⟩
  · exact ⟨59, 1933, p59, p1933, rfl⟩
  · exact ⟨61, 1933, p61, p1933, rfl⟩
  · exact ⟨3, 1993, p3, p1993, rfl⟩
  · exact ⟨5, 1993, p5, p1993, rfl⟩
  · exact ⟨3, 1997, p3, p1997, rfl⟩
  · exact ⟨5, 1997, p5, p1997, rfl⟩
  · exact ⟨7, 1997, p7, p1997, rfl⟩
  · exact ⟨3, 2003, p3, p2003, rfl⟩
  · exact ⟨5, 2003, p5, p2003, rfl⟩
  · exact ⟨7, 2003, p7, p2003, rfl⟩
  · exact ⟨61, 1951, p61, p1951, rfl⟩
  · exact ⟨11, 2003, p11, p2003, rfl⟩
  · exact ⟨13, 2003, p13, p2003, rfl⟩
  · exact ⟨397, 1621, p397, p1621, rfl⟩
  · exact ⟨3, 2017, p3, p2017, rfl⟩
  · exact ⟨5, 2017, p5, p2017, rfl⟩
  · exact ⟨7, 2017, p7, p2017, rfl⟩
  · exact ⟨23, 2003, p23, p2003, rfl⟩
  · exact ⟨11, 2017, p11, p2017, rfl⟩
  · exact ⟨3, 2027, p3, p2027, rfl⟩
  · exact ⟨5, 2027, p5, p2027, rfl⟩
  · exact ⟨7, 2027, p7, p2027, rfl⟩
  · exact ⟨103, 1933, p103, p1933, rfl⟩
  · exact ⟨11, 2027, p11, p2027, rfl⟩
  · exact ⟨13, 2027, p13, p2027, rfl⟩
  · exact ⟨109, 1933, p109, p1933, rfl⟩
  · exact ⟨17, 2027, p17, p2027, rfl⟩
  · exact ⟨53, 1993, p53, p1993, rfl⟩
  · exact ⟨31, 2017, p31, p2017, rfl⟩


/-- Classify the zero indices up to and including the last listed exception. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 958 →
    (n ∈ ZeroIndices ↔ n ∈
      ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ))

/-- Find a reflected-prime decomposition for the remaining unbounded range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 < n → HasDecomposition n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276069.main := by
  intro finite tail
  ext n
  by_cases hn : n ≤ 958
  · exact finite n hn
  · constructor
    · intro hz
      have hex : HasDecomposition n := by
        by_cases hb : n ≤ 1024
        · exact middle n (by omega) hb
        · exact tail n (by omega)
      exact (hz.2 hex).elim
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega

end OMA.R_oeis_a276069_R1
