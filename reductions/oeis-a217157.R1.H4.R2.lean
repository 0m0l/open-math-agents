import OMAReductions.R_oeis_a217157_R1

-- Reduction oeis-a217157.R1.H4.R2 of step oeis-a217157.R1.H4
-- Credit: @MacChan1203

/-!
For n = a*x and a = 5 or 25, lift x one bit at a time. A residue modulo
2^(d+1) determines the last d+1 decimal digits of n^k whenever a^k supplies
the missing factor 5^(d+1). Discard a lift when the new pair agrees for
some admissible exponent. A length test rules out padded zeros.

For a = 25 the tree closes after 13 bits using only exponents up to 13. For endings
895, 905 and 945 we also retain x mod 25 throughout: the 905 branch
closes, and only 34 classes modulo 25*2^17 survive in the other two. For the remaining
endings we use the same lifting lemma with decimal digits.
-/

namespace OMA.R_oeis_a217157_R1_H4_R2

open OMA.S_oeis_a217157

/-- Certify the next pair of decimal digits from a lift modulo M*b.
The multiplier a supplies any missing prime factors of the decimal modulus. -/
lemma lift_step (x a b d M K : ℕ) {S : List ℕ} (T : List ℕ)
    (hd : 1 ≤ d) (hb : 0 < b) (hM : 0 < M) (big : 25 ≤ a * x)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ HasRepeatedDigit ((a * x) ^ k))
    (prev : x % M ∈ S)
    (cert : ∀ r ∈ S, ∀ j : ℕ, j < b →
      let y := r + M * j
      (∃ k : ℕ, k < K + 1 ∧ 1 ≤ k ∧ 10 ^ (d + 1) ∣ a ^ k * (M * b) ∧
        10 ^ d ≤ (max 25 (a * y)) ^ k ∧
        (a * y) ^ k / 10 ^ (d - 1) % 10 = (a * y) ^ k / 10 ^ d % 10) ∨ y ∈ T) :
    x % (M * b) ∈ T := by
  let y := x % (M * b)
  have hdiv : y / M < b := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
    rw [mul_comm]
    exact Nat.mod_lt _ (by positivity))
  have hv : y % M = x % M := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have he := Nat.mod_add_div y M
  rw [hv] at he
  have C := cert _ prev _ hdiv
  dsimp only at C
  rw [he] at C
  rcases C with ⟨k, hk, lo, dvd, len, h⟩ | h
  · have hm : Nat.ModEq (M * b) x y := by simp [Nat.ModEq, y]
    have m : Nat.ModEq (10 ^ (d + 1)) ((a * x) ^ k) ((a * y) ^ k) := by
      rw [mul_pow, mul_pow]
      exact ((hm.pow k).mul_left' (a ^ k)).of_dvd dvd
    have digit (i : ℕ) (hi : i ≤ d) :
        (a * x) ^ k / 10 ^ i % 10 = (a * y) ^ k / 10 ^ i % 10 := by
      have m2 : Nat.ModEq (10 ^ i * 10) ((a * x) ^ k) ((a * y) ^ k) :=
        m.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ (by omega))
      unfold Nat.ModEq at m2
      simpa only [Nat.mod_mul_right_div_self] using congrArg (fun u : ℕ => u / 10 ^ i) m2
    have ll : d - 1 + 1 < (Nat.digits 10 ((a * x) ^ k)).length := by
      rw [Nat.lt_digits_length_iff (by norm_num), show d - 1 + 1 = d by omega]
      exact len.trans (Nat.pow_le_pow_left (max_le big (Nat.mul_le_mul_left _ (Nat.mod_le _ _))) _)
    exfalso
    apply bad
    refine ⟨k, lo, by omega, d - 1, ll, ?_⟩
    rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega),
      OMA.R_oeis_a217157_R1.digit_eq _ _ ll, show d - 1 + 1 = d by omega,
      digit (d - 1) (by omega), digit d le_rfl]
    exact h
  · exact h

/- Every positive multiple of 25 admits an exponent at most 13. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem multiple_of_25 (x : ℕ) (big : 25 ≤ 25 * x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧ HasRepeatedDigit ((25 * x) ^ k) := by
  by_contra bad
  have h1 : x % 2 ^ 1 ∈ ([0, 1] : List ℕ) := by simp; omega
  have h2 := lift_step x 25 2 1 2 13
    [1, 3]
    (by decide) (by decide) (by decide) big bad h1 (by decide +kernel)
  have h3 := lift_step x 25 2 2 4 13
    [1, 3, 5, 7]
    (by decide) (by decide) (by decide) big bad h2 (by decide +kernel)
  have h4 := lift_step x 25 2 3 8 13
    [1, 3, 5, 7, 9, 11, 13, 15]
    (by decide) (by decide) (by decide) big bad h3 (by decide +kernel)
  have h5 := lift_step x 25 2 4 16 13
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
    (by decide) (by decide) (by decide) big bad h4 (by decide +kernel)
  have h6 := lift_step x 25 2 5 32 13
    [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49,
     51, 53, 55, 57, 59, 61, 63]
    (by decide) (by decide) (by decide) big bad h5 (by decide +kernel)
  have h7 := lift_step x 25 2 6 64 13
    [1, 9, 17, 23, 41, 43, 53, 55, 73, 75, 85, 87, 105, 111, 119, 127]
    (by decide) (by decide) (by decide) big bad h6 (by decide +kernel)
  have h8 := lift_step x 25 2 7 128 13
    [17, 23, 41, 43, 53, 87, 105, 151, 169, 203, 213, 215, 233, 239]
    (by decide) (by decide) (by decide) big bad h7 (by decide +kernel)
  have h9 := lift_step x 25 2 8 256 13
    [41, 43, 53, 87, 169, 213, 215, 297, 299, 343, 425, 459, 469, 471]
    (by decide) (by decide) (by decide) big bad h8 (by decide +kernel)
  have h10 := lift_step x 25 2 9 512 13
    [41, 43, 213, 215, 297, 299, 459, 471, 553, 565, 725, 727, 809, 811, 981, 983]
    (by decide) (by decide) (by decide) big bad h9 (by decide +kernel)
  have h11 := lift_step x 25 2 10 1024 13
    [41, 43, 299, 459, 471, 553, 565, 983, 1065, 1483, 1495, 1577, 1589, 1749, 2005, 2007]
    (by decide) (by decide) (by decide) big bad h10 (by decide +kernel)
  have h12 := lift_step x 25 2 11 2048 13
    [983, 1065, 3031, 3113]
    (by decide) (by decide) (by decide) big bad h11 (by decide +kernel)
  have h13 := lift_step x 25 2 12 4096 13
    []
    (by decide) (by decide) (by decide) big bad h12 (by decide +kernel)
  exact List.not_mem_nil h13

/-- The 34 surviving classes for the quotient, all giving 895 or 945. -/
def H1 : Prop :=
  ∀ x : ℕ, x % 3276800 ∈
      ([42189, 92979, 131789, 144589, 310579, 336589, 451789, 707379, 861389, 912179, 950989, 963789,
       1129779, 1155789, 1168589, 1270989, 1321779, 1526579, 1680589, 1731379, 1770189, 1782989,
       1948979, 1974989, 1987789, 2179789, 2345779, 2499789, 2589389, 2602189, 2794189, 2806989,
       2909389, 3164979] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * x) ^ k)

/-- The remaining 88 decimal classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 100000 ∈
      ([923, 946, 947, 1876, 3869, 5861, 6874, 6876, 6923, 7963, 10946, 13869, 14987, 16874, 17841,
       18963, 18987, 20923, 21874, 21876, 23932, 24909, 25946, 26876, 27963, 30923, 31874, 31876,
       34909, 34987, 35946, 36876, 36946, 37841, 37963, 38987, 40909, 40923, 40947, 41874, 42963,
       43869, 46874, 46876, 46923, 48932, 48963, 50946, 50947, 51876, 56874, 56876, 57987, 60909,
       60946, 61876, 61923, 61946, 63869, 64909, 64987, 65861, 67841, 68963, 68987, 70927, 71874,
       71876, 73932, 74909, 75946, 76876, 81874, 81876, 82963, 84909, 84987, 85946, 86876, 86923,
       86946, 87841, 90927, 91874, 93869, 96874, 96876, 98932] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma binary (h : H1) (x : ℕ) (big : 25 ≤ 5 * x)
    (r : (5 * x) % 1000 ∈ ([895, 905, 945] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * x) ^ k) := by
  by_contra bad
  have h3 : x % 200 ∈ ([179, 181, 189] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at r ⊢
    omega
  have h4 := lift_step x 5 2 3 200 15
    [179, 181, 189, 379, 381, 389]
    (by decide) (by decide) (by decide) big bad h3 (by decide +kernel)
  have h5 := lift_step x 5 2 4 400 15
    [179, 181, 189, 379, 381, 389, 579, 581, 589, 779, 781]
    (by decide) (by decide) (by decide) big bad h4 (by decide +kernel)
  have h6 := lift_step x 5 2 5 800 15
    [179, 181, 189, 389, 581, 589, 781, 979, 981, 989, 1181, 1189, 1379, 1381, 1389, 1581]
    (by decide) (by decide) (by decide) big bad h5 (by decide +kernel)
  have h7 := lift_step x 5 2 6 1600 15
    [179, 389, 589, 781, 979, 1389, 1581, 1779, 1781, 2181, 2189, 2381, 2579, 2989, 3181]
    (by decide) (by decide) (by decide) big bad h6 (by decide +kernel)
  have h8 := lift_step x 5 2 7 3200 15
    [179, 589, 1779, 2181, 2189, 2381, 3379, 3589, 3789, 4979, 5381, 5389, 5581]
    (by decide) (by decide) (by decide) big bad h7 (by decide +kernel)
  have h9 := lift_step x 5 2 8 6400 15
    [179, 589, 2381, 3379, 3789, 5581, 6579, 6989, 8781, 9779, 10189]
    (by decide) (by decide) (by decide) big bad h8 (by decide +kernel)
  have h10 := lift_step x 5 2 9 12800 15
    [2381, 3379, 3789, 5581, 9779, 12979, 16179, 16589, 18381, 19789, 22579, 22989]
    (by decide) (by decide) (by decide) big bad h9 (by decide +kernel)
  have h11 := lift_step x 5 2 10 25600 15
    [3379, 3789, 12979, 16179, 19789, 27981, 28979, 29389, 41779, 42189]
    (by decide) (by decide) (by decide) big bad h10 (by decide +kernel)
  have h12 := lift_step x 5 2 11 51200 15
    [3379, 29389, 42189, 54579, 64179, 70989, 79181, 80589, 92979, 93389]
    (by decide) (by decide) (by decide) big bad h11 (by decide +kernel)
  have h13 := lift_step x 5 2 12 102400 15
    [3379, 29389, 42189, 92979, 105779, 131789, 144589, 195379]
    (by decide) (by decide) (by decide) big bad h12 (by decide +kernel)
  have h14 := lift_step x 5 2 13 204800 15
    [42189, 92979, 131789, 144589, 297779, 310579, 336589, 349389]
    (by decide) (by decide) (by decide) big bad h13 (by decide +kernel)
  have h15 := lift_step x 5 2 14 409600 15
    [42189, 92979, 131789, 144589, 310579, 336589, 349389, 451789, 502579, 541389, 707379, 746189,
     758989]
    (by decide) (by decide) (by decide) big bad h14 (by decide +kernel)
  have h16 := lift_step x 5 2 15 819200 15
    [42189, 92979, 131789, 144589, 310579, 336589, 349389, 451789, 541389, 707379, 861389, 912179,
     950989, 963789, 1129779, 1155789, 1168589, 1270989, 1321779, 1526579]
    (by decide) (by decide) (by decide) big bad h15 (by decide +kernel)
  have h17 := lift_step x 5 2 16 1638400 15
    [42189, 92979, 131789, 144589, 310579, 336589, 451789, 707379, 861389, 912179, 950989, 963789,
     1129779, 1155789, 1168589, 1270989, 1321779, 1526579, 1680589, 1731379, 1770189, 1782989,
     1948979, 1974989, 1987789, 2179789, 2345779, 2499789, 2589389, 2602189, 2794189, 2806989,
     2909389, 3164979]
    (by decide) (by decide) (by decide) big bad h16 (by decide +kernel)
  exact bad (h x h17)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma decimal (h : H2) (x : ℕ) (big : 25 ≤ 1 * x)
    (h3 : x % 10 ^ 3 ∈ ([805, 818, 841, 845, 861, 869, 874, 876, 909, 923, 927, 932, 946, 947, 952, 963, 987] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((1 * x) ^ k) := by
  by_contra bad
  have h4 := lift_step x 1 10 3 1000 15
    [805, 861, 909, 923, 927, 946, 947, 1805, 1845, 1874, 1876, 1923, 1946, 2805, 2963, 3805, 3845,
     3869, 3932, 4805, 4818, 4909, 4987, 5805, 5845, 5861, 5927, 5946, 5947, 6805, 6874, 6876,
     6923, 6946, 7805, 7841, 7845, 7963, 7987, 8932, 8963, 8987, 9805, 9818, 9845, 9861]
    (by decide) (by decide) (by decide) big bad h3 (by decide +kernel)
  have h5 := lift_step x 1 10 4 10000 15
    [923, 946, 947, 1876, 3869, 5861, 6874, 6876, 6923, 7963, 10946, 13869, 14987, 16874, 17841,
     18963, 18987, 20923, 21874, 21876, 23932, 24909, 25946, 26876, 27963, 30923, 31874, 31876,
     34909, 34987, 35946, 36876, 36946, 37841, 37963, 38987, 40909, 40923, 40947, 41874, 42963,
     43869, 46874, 46876, 46923, 48932, 48963, 50946, 50947, 51876, 56874, 56876, 57987, 60909,
     60946, 61876, 61923, 61946, 63869, 64909, 64987, 65861, 67841, 68963, 68987, 70927, 71874,
     71876, 73932, 74909, 75946, 76876, 81874, 81876, 82963, 84909, 84987, 85946, 86876, 86923,
     86946, 87841, 90927, 91874, 93869, 96874, 96876, 98932]
    (by decide) (by decide) (by decide) big bad h4 (by decide +kernel)
  apply bad
  rw [one_mul]
  exact h x (by omega) h5

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1.H4 := by
  intro h1 h2 n _ hr
  have split : ∀ r ∈ ([805, 818, 825, 841, 845, 861, 869, 874, 875, 876, 895, 905, 909, 923, 925, 927, 932, 945, 946,
       947, 952, 963, 975, 987] : List ℕ),
      25 ≤ r ∧ (r % 25 = 0 ∨ (r % 5 = 0 ∧ r ∈ ([895, 905, 945] : List ℕ)) ∨
        r ∈ ([805, 818, 841, 845, 861, 869, 874, 876, 909, 923, 927, 932, 946, 947, 952, 963, 987] : List ℕ)) := by decide +kernel
  obtain ⟨lb, hc⟩ := split _ hr
  have big := lb.trans (Nat.mod_le _ _)
  rcases hc with c | ⟨c, r⟩ | c
  · have dvd : 25 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨x, rfl⟩ := dvd
    obtain ⟨k, k1, k13, hk⟩ := multiple_of_25 x big
    exact ⟨k, k1, by omega, hk⟩
  · have dvd : 5 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨x, rfl⟩ := dvd
    exact binary h1 x big r
  · simpa only [one_mul] using decimal h2 n (by omega) c

end OMA.R_oeis_a217157_R1_H4_R2
