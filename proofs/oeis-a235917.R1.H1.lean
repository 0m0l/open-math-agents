import OMAReductions.R_oeis_a235917_R1
import Mathlib

-- Proof of oeis-a235917.R1.H1: the statement for every n with 14 < n ≤ 500.
-- Credit: @bigdegenenergy
-- Method: for each n a witness k (list `K`) is checked by the kernel. The checker uses
-- `p = prime(k) + phi(n-k)/2` and the values p^2 - 1 - prime(p) and (p^2 - 1)/2 - prime(p), with
-- `prime(m)` read from a verified table `T` of the first 700 primes. Primality is a
-- Boolean trial division `isP` (divisors d with d * d ≤ p; sound for all p, complete
-- below 491401). The table is certified by consecutive gaps without primes, `Nat.count`
-- and `Nat.nth_count`.

namespace OMA.P_oeis_a235917_R1_H1

/-- Trial division from `m` upward with fuel `f`; `true` once `p < m * m` is reached. -/
private def td (p : ℕ) : ℕ → ℕ → Bool
  | m, 0 => decide (p < m * m)
  | m, f + 1 => if p < m * m then true else if p % m = 0 then false else td p (m + 1) f

private theorem td_sound (p f : ℕ) :
    ∀ m, td p m f = true → ∀ d, m ≤ d → d * d ≤ p → p % d ≠ 0 := by
  induction f with
  | zero =>
    intro m h d hmd hdd
    simp only [td, decide_eq_true_eq] at h
    exact absurd hdd (not_le.2 (lt_of_lt_of_le h (Nat.mul_le_mul hmd hmd)))
  | succ f ih =>
    intro m h d hmd hdd
    simp only [td] at h
    split_ifs at h with h1 h2
    · exact absurd hdd (not_le.2 (lt_of_lt_of_le h1 (Nat.mul_le_mul hmd hmd)))
    · rcases Nat.eq_or_lt_of_le hmd with rfl | hlt
      · exact h2
      · exact ih (m + 1) h d hlt hdd

private theorem td_complete (p : ℕ) (hp : ∀ d, 2 ≤ d → d < p → p % d ≠ 0) (f : ℕ) :
    ∀ m, 2 ≤ m → p < (m + f) * (m + f) → td p m f = true := by
  induction f with
  | zero =>
    intro m _ h
    simp only [td, decide_eq_true_eq]
    simpa using h
  | succ f ih =>
    intro m hm h
    simp only [td]
    split_ifs with h1 h2
    · rfl
    · have hmm : m * 2 ≤ m * m := Nat.mul_le_mul_left m hm
      have hle : m * m ≤ p := not_lt.1 h1
      generalize m * m = s at hmm hle
      exact absurd h2 (hp m hm (by omega))
    · exact ih (m + 1) (by omega) (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h)

/-- Trial division by `2, 3, ...` while `m * m ≤ p` (fuel 700, enough for `p < 702 * 702`). -/
private def isP (p : ℕ) : Bool := decide (2 ≤ p) && td p 2 700

private theorem isP_prime {p : ℕ} (_hp : p < 491401) (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h2 hm hd => ?_⟩
  exact td_sound p 700 2 h.2 m h2 (Nat.le_sqrt.1 hm) (Nat.mod_eq_zero_of_dvd hd)

private theorem prime_isP {p : ℕ} (hp : p < 491401) (h : Nat.Prime p) : isP p = true := by
  unfold isP
  have h' := Nat.prime_def_lt'.1 h
  rw [td_complete p (fun m h2 hlt hmod => h'.2 m h2 hlt (Nat.dvd_of_mod_eq_zero hmod)) 700 2
    (le_refl 2) (lt_of_lt_of_le hp (by norm_num)), Bool.and_true, decide_eq_true_eq]
  exact h'.1

/-- `noP s d`: none of `s, s + 1, ..., s + d - 1` passes `isP`. -/
private def noP (s : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => !isP s && noP (s + 1) d

private theorem count_noP : ∀ d s : ℕ, s + d < 491401 → noP s d = true →
    Nat.count Nat.Prime (s + d) = Nat.count Nat.Prime s
  | 0, s, _, _ => rfl
  | d + 1, s, hb, h => by
    have h' : (!isP s && noP (s + 1) d) = true := h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h'
    have hns : ¬ Nat.Prime s := fun hs => by rw [prime_isP (by omega) hs] at h'; exact Bool.noConfusion h'.1
    rw [show s + (d + 1) = (s + 1) + d by omega, count_noP d (s + 1) (by omega) h'.2, Nat.count_succ,
      if_neg hns, Nat.add_zero]

/-- Consecutive table entries: increasing, the next one prime, no prime in between. -/
private def gapsOk : List ℕ → Bool
  | a :: b :: t => decide (a < b) && decide (b < 491401) && isP b &&
      noP (a + 1) (b - a - 1) && gapsOk (b :: t)
  | _ => true

private theorem tab : ∀ (L : List ℕ) (a : ℕ), gapsOk (a :: L) = true → Nat.Prime a →
    ∀ j, j < L.length + 1 →
      Nat.nth Nat.Prime (Nat.count Nat.Prime a + j) = (a :: L).getD j 0
  | L, a, _, ha, 0, _ => by simpa using Nat.nth_count ha
  | [], _, _, _, j + 1, hj => absurd hj (by simp)
  | b :: t, a, h, ha, j + 1, hj => by
    have h' : (decide (a < b) && decide (b < 491401) && isP b &&
        noP (a + 1) (b - a - 1) && gapsOk (b :: t)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨⟨⟨hab, hb⟩, hpb⟩, hno⟩, hrest⟩ := h'
    have hbp : Nat.Prime b := isP_prime hb hpb
    have hcb : Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
      have := count_noP (b - a - 1) (a + 1) (by omega) hno
      rw [show a + 1 + (b - a - 1) = b by omega, Nat.count_succ, if_pos ha] at this
      exact this
    have hj' : j < t.length + 1 := by simp at hj; omega
    have := tab t b hrest hbp j hj'
    rw [hcb] at this
    rw [show Nat.count Nat.Prime a + (j + 1) = Nat.count Nat.Prime a + 1 + j by omega, this]
    rfl

/-- The first 700 primes. -/
private def T : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem T_gaps : gapsOk T = true := by decide +kernel

private theorem T_len : T.length = 700 := by decide +kernel

private theorem count_two : Nat.count Nat.Prime 2 = 0 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_zero, if_neg Nat.not_prime_zero,
    if_neg Nat.not_prime_one]

private theorem nthT (j : ℕ) (hj : j < 700) : Nat.nth Nat.Prime j = T.getD j 0 := by
  have h := tab T.tail 2 T_gaps Nat.prime_two j (by
    have : T.tail.length = 699 := by decide +kernel
    omega)
  rw [count_two, Nat.zero_add] at h
  exact h

/-- The check of one witness `k` for `n`. -/
private def ok (n k : ℕ) : Bool :=
  let p := T.getD (k - 1) 0 + Nat.totient (n - k) / 2
  let q := T.getD (p - 1) 0
  decide (0 < k) && decide (k < n - 2) && decide (k - 1 < 700) && decide (p - 1 < 700) &&
    decide (p < 491401) && isP p && decide (p ^ 2 - 1 - q < 491401) && isP (p ^ 2 - 1 - q) &&
    decide ((p ^ 2 - 1) / 2 - q < 491401) && isP ((p ^ 2 - 1) / 2 - q)

private def chkAll : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: t, n => ok n k && chkAll t (n + 1)

private theorem chkAll_sound : ∀ (L : List ℕ) (n : ℕ), chkAll L n = true →
    ∀ i, i < L.length → ok (n + i) (L.getD i 0) = true
  | [], _, _, i, hi => absurd hi (by simp)
  | k :: t, n, h, i, hi => by
    have h' : (ok n k && chkAll t (n + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      have := chkAll_sound t (n + 1) h'.2 i (by simp at hi; omega)
      rw [show n + (i + 1) = n + 1 + i by omega]
      simpa using this

/-- Witness `k` for `n = 15 + i` at position `i`. -/
private def K : List ℕ := [3, 3, 2, 2, 2, 1, 13, 2, 1, 1, 4, 2, 2, 1, 3, 4, 3, 2, 12, 2, 2, 2, 3, 12, 1, 4, 33, 2, 3, 18, 3, 2, 1, 6, 4, 2, 3, 2, 2, 12, 1, 4, 17, 17, 23, 4, 3, 2, 3, 9, 5, 2, 6, 2, 16, 2, 19, 17, 8, 4, 18, 4, 4, 17, 14, 20, 11, 2, 6, 1, 21, 57, 14, 4, 11, 5, 9, 17, 28, 4, 4, 20, 9, 2, 4, 15, 11, 11, 15, 2, 6, 11, 16, 7, 9, 13, 10, 8, 7, 27, 4, 17, 17, 5, 9, 8, 4, 2, 21, 9, 2, 14, 8, 6, 32, 6, 14, 1, 5, 12, 10, 12, 92, 8, 4, 28, 5, 5, 15, 14, 119, 11, 4, 8, 14, 4, 8, 3, 10, 9, 14, 4, 11, 14, 4, 6, 8, 5, 8, 8, 5, 2, 1, 16, 41, 9, 12, 25, 16, 5, 2, 8, 6, 2, 4, 26, 22, 14, 8, 12, 10, 4, 4, 8, 4, 31, 8, 6, 9, 4, 6, 14, 5, 12, 34, 39, 11, 2, 8, 6, 11, 3, 6, 12, 5, 9, 15, 10, 6, 54, 17, 8, 23, 3, 11, 4, 8, 2, 4, 6, 44, 4, 11, 21, 4, 13, 5, 4, 8, 22, 4, 7, 5, 4, 8, 32, 9, 5, 27, 16, 5, 5, 11, 2, 8, 15, 13, 4, 4, 10, 15, 4, 2, 2, 2, 10, 23, 5, 1, 3, 40, 2, 20, 8, 39, 11, 11, 3, 13, 2, 19, 15, 4, 42, 5, 7, 11, 24, 23, 14, 9, 11, 40, 8, 4, 4, 2, 5, 13, 8, 5, 4, 22, 21, 7, 4, 3, 2, 4, 3, 14, 12, 6, 4, 15, 5, 7, 4, 8, 4, 19, 8, 11, 8, 4, 8, 5, 2, 11, 28, 13, 33, 28, 6, 23, 5, 9, 2, 8, 18, 23, 4, 34, 11, 4, 22, 32, 2, 5, 8, 17, 36, 3, 2, 13, 15, 10, 3, 5, 4, 2, 18, 9, 8, 14, 9, 12, 11, 28, 23, 11, 17, 30, 4, 17, 4, 7, 22, 10, 4, 13, 4, 7, 27, 35, 8, 17, 5, 19, 3, 70, 2, 6, 15, 16, 3, 14, 20, 2, 22, 3, 7, 16, 8, 19, 4, 11, 14, 6, 8, 43, 5, 13, 6, 3, 2, 9, 40, 2, 9, 11, 3, 17, 11, 10, 1, 15, 10, 9, 12, 12, 22, 17, 8, 26, 9, 10, 27, 3, 5, 21, 4, 8, 11, 7, 7, 20, 4, 6, 3, 7, 17, 2, 4, 17, 13, 7, 19, 26, 4, 17, 5, 16, 8, 30, 3, 17, 5, 2, 1, 7, 4, 38, 32, 28, 5, 18, 4, 8, 14, 6, 23, 16, 19, 5, 9, 9, 2, 10, 22, 15, 9, 4, 7, 34, 8, 16, 17, 3, 10, 30, 7, 39, 13, 17, 5]

private theorem K_len : K.length = 486 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem K_ok : chkAll K 15 = true := by decide +kernel

end OMA.P_oeis_a235917_R1_H1

open OMA.P_oeis_a235917_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a235917_R1.H1 := by
  intro n h1 h2
  have hc := chkAll_sound K 15 K_ok (n - 15) (by rw [K_len]; omega)
  rw [show 15 + (n - 15) = n by omega] at hc
  generalize K.getD (n - 15) 0 = k at hc
  unfold ok at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hk1⟩, hp1⟩, hpl⟩, hpp⟩, hal⟩, hap⟩, hbl⟩, hbp⟩ := hc
  refine ⟨k, T.getD (k - 1) 0 + Nat.totient (n - k) / 2, hk0, hkn, by rw [nthT _ hk1],
    isP_prime hpl hpp, ?_, ?_⟩
  · rw [nthT _ hp1]
    exact isP_prime hal hap
  · rw [nthT _ hp1]
    exact isP_prime hbl hbp
