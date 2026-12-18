import OMAReductions.R_oeis_a165659_R1
import Mathlib

/-!
# Ratio bounds for A007504(n) / A033955(n+1) on 1 <= n <= 3000 (oeis-a165659.R1.H1)

Proves `OMA.R_oeis_a165659_R1.H1`: for every `1 ≤ n ≤ 3000` with `n ≠ 2`,
`2 ≤ ratio n ∧ ratio n < 3`. Certifies the first `3001` primes against `Nat.nth Nat.Prime`
via sound/complete ascending trial division (`isPrimeBool`), and verifies the integer
inequalities `2 * D ≤ S < 3 * D` across `61` bounded-depth kernel blocks.

Source: https://lefttosolve.com/p/oeis-a165659.R1.H1
-/

private def isPrimeAsc (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeAsc n (d + 1) rem'

private lemma isPrimeAsc_sound (n : ℕ) :
    ∀ d rem, isPrimeAsc n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeAsc] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeAsc_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private lemma isPrimeAsc_complete (n : ℕ) (hn : 2 ≤ n) :
    ∀ d rem, 2 ≤ d → isPrimeAsc n d rem = false → ¬ n.Prime
  | _, 0, _, h => by simp [isPrimeAsc] at h
  | d, rem + 1, hd2, h => by
    dsimp [isPrimeAsc] at h
    by_cases hgt : d * d > n
    · rw [if_pos hgt] at h; contradiction
    · rw [if_neg hgt, Bool.and_eq_false_iff] at h
      rcases h with hdiv | hrest
      · have hmod : n % d = 0 := by simpa using hdiv
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hd_lt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · exact isPrimeAsc_complete n hn (d + 1) rem (by omega) hrest

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 then true
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 then false
  else isPrimeAsc n 7 160

private lemma isPrimeBool_sound {n : ℕ} (hn : n ≤ 27556) (h : isPrimeBool n = true) :
    n.Prime := by
  dsimp [isPrimeBool] at h
  by_cases hlt : n < 2
  · rw [if_pos hlt] at h; contradiction
  rw [if_neg hlt] at h
  by_cases h235 : (n == 2 || n == 3 || n == 5) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at h235
    rcases h235 with (rfl | rfl) | rfl <;> norm_num
  rw [if_neg h235] at h
  by_cases hdiv : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0) = true
  · rw [if_pos hdiv] at h; contradiction
  rw [if_neg hdiv] at h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv
  have hnot2 : ¬ 2 ∣ n := fun hd => hdiv.1.1 (Nat.mod_eq_zero_of_dvd hd)
  have hnot3 : ¬ 3 ∣ n := fun hd => hdiv.1.2 (Nat.mod_eq_zero_of_dvd hd)
  have hnot5 : ¬ 5 ∣ n := fun hd => hdiv.2 (Nat.mod_eq_zero_of_dvd hd)
  clear hdiv
  have hn_gt1 : 1 < n := Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_of_not_lt hlt)
  by_contra hnp
  have hm_pr := Nat.minFac_prime (Nat.ne_of_gt hn_gt1)
  have hm_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (Nat.le_of_lt hn_gt1) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm_le : n.minFac ≤ 166 := by nlinarith [hm_pr.two_le]
  have hm_ge7 : 7 ≤ n.minFac := by
    have hnd2 : n.minFac ≠ 2 := fun h2 => hnot2 (h2 ▸ hm_dvd)
    have hnd3 : n.minFac ≠ 3 := fun h3 => hnot3 (h3 ▸ hm_dvd)
    have hnd5 : n.minFac ≠ 5 := fun h5 => hnot5 (h5 ▸ hm_dvd)
    have hge2 := hm_pr.two_le
    have hne4 : n.minFac ≠ 4 := by intro h4; rw [h4] at hm_pr; norm_num at hm_pr
    have hne6 : n.minFac ≠ 6 := by intro h6; rw [h6] at hm_pr; norm_num at hm_pr
    omega
  exact isPrimeAsc_sound n 7 160 h n.minFac hm_ge7 (by omega) hm_sq hm_dvd

private lemma isPrimeBool_complete {n : ℕ} (h : isPrimeBool n = false) : ¬ n.Prime := by
  dsimp [isPrimeBool] at h
  by_cases hlt : n < 2
  · intro hp; have := hp.two_le; omega
  rw [if_neg hlt] at h
  by_cases h235 : (n == 2 || n == 3 || n == 5) = true
  · rw [if_pos h235] at h; contradiction
  rw [if_neg h235] at h
  by_cases hdiv : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at h235 hdiv
    intro hp
    rcases hdiv with (h2 | h3) | h5
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h1 | hself
      · omega
      · exact h235 (Or.inl (Or.inl hself.symm))
    · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h1 | hself
      · omega
      · exact h235 (Or.inl (Or.inr hself.symm))
    · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5) with h1 | hself
      · omega
      · exact h235 (Or.inr hself.symm)
  rw [if_neg hdiv] at h
  exact isPrimeAsc_complete n (by omega) 7 160 (by omega) h

private def allComposite : ℕ → ℕ → Bool
  | _, 0 => true
  | m, rem + 1 => !isPrimeBool m && allComposite (m + 1) rem

private lemma allComposite_sound :
    ∀ m rem, allComposite m rem = true → ∀ x, m ≤ x → x < m + rem → ¬ x.Prime
  | _, 0, _, _, hx1, hx2 => by omega
  | m, rem + 1, h, x, hx1, hx2 => by
    dsimp [allComposite] at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hhead, hrest⟩
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · have hf : isPrimeBool m = false := by cases hb : isPrimeBool m <;> simp_all
      exact isPrimeBool_complete hf
    · exact allComposite_sound (m + 1) rem hrest x hlt (by omega)

private def checkPrimesChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: ps =>
    decide (prev < p) && decide (p ≤ 27556) && isPrimeBool p &&
      allComposite (prev + 1) (p - (prev + 1)) && checkPrimesChunk p ps

private lemma checkPrimesChunk_append :
    ∀ lo (a b : List ℕ), checkPrimesChunk lo a = true →
      checkPrimesChunk (a.getLastD lo) b = true →
      checkPrimesChunk lo (a ++ b) = true
  | _, [], _, _, hb => hb
  | lo, p :: as, b, ha, hb => by
    dsimp [checkPrimesChunk] at ha ⊢
    simp only [Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1, checkPrimesChunk_append p as b ha.2 ?_⟩
    cases as with
    | nil => simpa [List.getLastD] using hb
    | cons a as' => simpa [List.getLastD, List.getLast_cons] using hb

private def checkPrimesBlocks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | lo, blk :: rest => checkPrimesChunk lo blk && checkPrimesBlocks (blk.getLastD lo) rest

private lemma checkPrimesBlocks_sound :
    ∀ lo blks, checkPrimesBlocks lo blks = true → checkPrimesChunk lo blks.flatten = true
  | _, [], _ => rfl
  | lo, blk :: rest, h => by
    dsimp [checkPrimesBlocks] at h
    rw [Bool.and_eq_true] at h
    exact checkPrimesChunk_append lo blk rest.flatten h.1
      (checkPrimesBlocks_sound (blk.getLastD lo) rest h.2)

private lemma count_const_of_not_prime :
    ∀ d a, (∀ x, a ≤ x → x < a + d → ¬ x.Prime) → Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a
  | 0, _, _ => rfl
  | d + 1, a, h => by
    have hd := count_const_of_not_prime d a (fun x hx1 hx2 => h x hx1 (by omega))
    rw [Nat.add_succ, Nat.count_succ, if_neg (h (a + d) (by omega) (by omega)), Nat.add_zero, hd]

private lemma checkPrimesChunk_nth :
    ∀ (ps : List ℕ) (prev cnt : ℕ), checkPrimesChunk prev ps = true →
      Nat.count Nat.Prime (prev + 1) = cnt →
      ∀ i (hi : i < ps.length), Nat.nth Nat.Prime (cnt + i) = ps[i]
  | [], _, _, _, _, i, hi => by simp at hi
  | p :: rest, prev, cnt, h, hcnt, i, hi => by
    dsimp [checkPrimesChunk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hlt, hle⟩, hp_b⟩, hcomp⟩, hrest⟩
    have hp_pr : p.Prime := isPrimeBool_sound hle hp_b
    have hcnt_p : Nat.count Nat.Prime p = cnt := by
      have hdiff := count_const_of_not_prime (p - (prev + 1)) (prev + 1)
        (fun x hx1 hx2 => allComposite_sound (prev + 1) (p - (prev + 1)) hcomp x hx1 hx2)
      rw [show prev + 1 + (p - (prev + 1)) = p by omega] at hdiff
      rw [hdiff, hcnt]
    have hnth_p : Nat.nth Nat.Prime cnt = p := by
      rw [← hcnt_p]; exact Nat.nth_count hp_pr
    cases i with
    | zero => simpa using hnth_p
    | succ j =>
      have hcnt_next : Nat.count Nat.Prime (p + 1) = cnt + 1 := by
        rw [Nat.count_succ, if_pos hp_pr, hcnt_p]
      have hrec := checkPrimesChunk_nth rest p (cnt + 1) hrest hcnt_next j (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrec

private def pBlk0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
private lemma pBlk0_ok : checkPrimesChunk 1 pBlk0 = true := by decide +kernel

private def pBlk1 : List ℕ := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
private lemma pBlk1_ok : checkPrimesChunk 229 pBlk1 = true := by decide +kernel

private def pBlk2 : List ℕ := [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
private lemma pBlk2_ok : checkPrimesChunk 541 pBlk2 = true := by decide +kernel

private def pBlk3 : List ℕ := [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]
private lemma pBlk3_ok : checkPrimesChunk 863 pBlk3 = true := by decide +kernel

private def pBlk4 : List ℕ := [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583]
private lemma pBlk4_ok : checkPrimesChunk 1223 pBlk4 = true := by decide +kernel

private def pBlk5 : List ℕ := [1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
private lemma pBlk5_ok : checkPrimesChunk 1583 pBlk5 = true := by decide +kernel

private def pBlk6 : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357]
private lemma pBlk6_ok : checkPrimesChunk 1987 pBlk6 = true := by decide +kernel

private def pBlk7 : List ℕ := [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
private lemma pBlk7_ok : checkPrimesChunk 2357 pBlk7 = true := by decide +kernel

private def pBlk8 : List ℕ := [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181]
private lemma pBlk8_ok : checkPrimesChunk 2741 pBlk8 = true := by decide +kernel

private def pBlk9 : List ℕ := [3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571]
private lemma pBlk9_ok : checkPrimesChunk 3181 pBlk9 = true := by decide +kernel

private def pBlk10 : List ℕ := [3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989]
private lemma pBlk10_ok : checkPrimesChunk 3571 pBlk10 = true := by decide +kernel

private def pBlk11 : List ℕ := [4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409]
private lemma pBlk11_ok : checkPrimesChunk 3989 pBlk11 = true := by decide +kernel

private def pBlk12 : List ℕ := [4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831]
private lemma pBlk12_ok : checkPrimesChunk 4409 pBlk12 = true := by decide +kernel

private def pBlk13 : List ℕ := [4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]
private lemma pBlk13_ok : checkPrimesChunk 4831 pBlk13 = true := by decide +kernel

private def pBlk14 : List ℕ := [5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]
private lemma pBlk14_ok : checkPrimesChunk 5279 pBlk14 = true := by decide +kernel

private def pBlk15 : List ℕ := [5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]
private lemma pBlk15_ok : checkPrimesChunk 5693 pBlk15 = true := by decide +kernel

private def pBlk16 : List ℕ := [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571]
private lemma pBlk16_ok : checkPrimesChunk 6133 pBlk16 = true := by decide +kernel

private def pBlk17 : List ℕ := [6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997]
private lemma pBlk17_ok : checkPrimesChunk 6571 pBlk17 = true := by decide +kernel

private def pBlk18 : List ℕ := [7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499]
private lemma pBlk18_ok : checkPrimesChunk 6997 pBlk18 = true := by decide +kernel

private def pBlk19 : List ℕ := [7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]
private lemma pBlk19_ok : checkPrimesChunk 7499 pBlk19 = true := by decide +kernel

private def pBlk20 : List ℕ := [7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387]
private lemma pBlk20_ok : checkPrimesChunk 7919 pBlk20 = true := by decide +kernel

private def pBlk21 : List ℕ := [8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]
private lemma pBlk21_ok : checkPrimesChunk 8387 pBlk21 = true := by decide +kernel

private def pBlk22 : List ℕ := [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283]
private lemma pBlk22_ok : checkPrimesChunk 8831 pBlk22 = true := by decide +kernel

private def pBlk23 : List ℕ := [9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733]
private lemma pBlk23_ok : checkPrimesChunk 9283 pBlk23 = true := by decide +kernel

private def pBlk24 : List ℕ := [9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177]
private lemma pBlk24_ok : checkPrimesChunk 9733 pBlk24 = true := by decide +kernel

private def pBlk25 : List ℕ := [10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657]
private lemma pBlk25_ok : checkPrimesChunk 10177 pBlk25 = true := by decide +kernel

private def pBlk26 : List ℕ := [10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149]
private lemma pBlk26_ok : checkPrimesChunk 10657 pBlk26 = true := by decide +kernel

private def pBlk27 : List ℕ := [11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657]
private lemma pBlk27_ok : checkPrimesChunk 11149 pBlk27 = true := by decide +kernel

private def pBlk28 : List ℕ := [11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109]
private lemma pBlk28_ok : checkPrimesChunk 11657 pBlk28 = true := by decide +kernel

private def pBlk29 : List ℕ := [12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553]
private lemma pBlk29_ok : checkPrimesChunk 12109 pBlk29 = true := by decide +kernel

private def pBlk30 : List ℕ := [12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007]
private lemma pBlk30_ok : checkPrimesChunk 12553 pBlk30 = true := by decide +kernel

private def pBlk31 : List ℕ := [13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499]
private lemma pBlk31_ok : checkPrimesChunk 13007 pBlk31 = true := by decide +kernel

private def pBlk32 : List ℕ := [13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967]
private lemma pBlk32_ok : checkPrimesChunk 13499 pBlk32 = true := by decide +kernel

private def pBlk33 : List ℕ := [13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519]
private lemma pBlk33_ok : checkPrimesChunk 13967 pBlk33 = true := by decide +kernel

private def pBlk34 : List ℕ := [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947]
private lemma pBlk34_ok : checkPrimesChunk 14519 pBlk34 = true := by decide +kernel

private def pBlk35 : List ℕ := [14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401]
private lemma pBlk35_ok : checkPrimesChunk 14947 pBlk35 = true := by decide +kernel

private def pBlk36 : List ℕ := [15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881]
private lemma pBlk36_ok : checkPrimesChunk 15401 pBlk36 = true := by decide +kernel

private def pBlk37 : List ℕ := [15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381]
private lemma pBlk37_ok : checkPrimesChunk 15881 pBlk37 = true := by decide +kernel

private def pBlk38 : List ℕ := [16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903]
private lemma pBlk38_ok : checkPrimesChunk 16381 pBlk38 = true := by decide +kernel

private def pBlk39 : List ℕ := [16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389]
private lemma pBlk39_ok : checkPrimesChunk 16903 pBlk39 = true := by decide +kernel

private def pBlk40 : List ℕ := [17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891]
private lemma pBlk40_ok : checkPrimesChunk 17389 pBlk40 = true := by decide +kernel

private def pBlk41 : List ℕ := [17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313]
private lemma pBlk41_ok : checkPrimesChunk 17891 pBlk41 = true := by decide +kernel

private def pBlk42 : List ℕ := [18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899]
private lemma pBlk42_ok : checkPrimesChunk 18313 pBlk42 = true := by decide +kernel

private def pBlk43 : List ℕ := [18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423]
private lemma pBlk43_ok : checkPrimesChunk 18899 pBlk43 = true := by decide +kernel

private def pBlk44 : List ℕ := [19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891]
private lemma pBlk44_ok : checkPrimesChunk 19423 pBlk44 = true := by decide +kernel

private def pBlk45 : List ℕ := [19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357]
private lemma pBlk45_ok : checkPrimesChunk 19891 pBlk45 = true := by decide +kernel

private def pBlk46 : List ℕ := [20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897]
private lemma pBlk46_ok : checkPrimesChunk 20357 pBlk46 = true := by decide +kernel

private def pBlk47 : List ℕ := [20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383]
private lemma pBlk47_ok : checkPrimesChunk 20897 pBlk47 = true := by decide +kernel

private def pBlk48 : List ℕ := [21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841]
private lemma pBlk48_ok : checkPrimesChunk 21383 pBlk48 = true := by decide +kernel

private def pBlk49 : List ℕ := [21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307]
private lemma pBlk49_ok : checkPrimesChunk 21841 pBlk49 = true := by decide +kernel

private def pBlk50 : List ℕ := [22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817]
private lemma pBlk50_ok : checkPrimesChunk 22307 pBlk50 = true := by decide +kernel

private def pBlk51 : List ℕ := [22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321]
private lemma pBlk51_ok : checkPrimesChunk 22817 pBlk51 = true := by decide +kernel

private def pBlk52 : List ℕ := [23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827]
private lemma pBlk52_ok : checkPrimesChunk 23321 pBlk52 = true := by decide +kernel

private def pBlk53 : List ℕ := [23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281]
private lemma pBlk53_ok : checkPrimesChunk 23827 pBlk53 = true := by decide +kernel

private def pBlk54 : List ℕ := [24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877]
private lemma pBlk54_ok : checkPrimesChunk 24281 pBlk54 = true := by decide +kernel

private def pBlk55 : List ℕ := [24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391]
private lemma pBlk55_ok : checkPrimesChunk 24877 pBlk55 = true := by decide +kernel

private def pBlk56 : List ℕ := [25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913]
private lemma pBlk56_ok : checkPrimesChunk 25391 pBlk56 = true := by decide +kernel

private def pBlk57 : List ℕ := [25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399]
private lemma pBlk57_ok : checkPrimesChunk 25913 pBlk57 = true := by decide +kernel

private def pBlk58 : List ℕ := [26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891]
private lemma pBlk58_ok : checkPrimesChunk 26399 pBlk58 = true := by decide +kernel

private def pBlk59 : List ℕ := [26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449]
private lemma pBlk59_ok : checkPrimesChunk 26891 pBlk59 = true := by decide +kernel

private def pBlk60 : List ℕ := [27457]
private lemma pBlk60_ok : checkPrimesChunk 27449 pBlk60 = true := by decide +kernel

private def allPBlks : List (List ℕ) := [
  pBlk0, pBlk1, pBlk2, pBlk3, pBlk4, pBlk5, pBlk6, pBlk7, pBlk8, pBlk9,
  pBlk10, pBlk11, pBlk12, pBlk13, pBlk14, pBlk15, pBlk16, pBlk17, pBlk18, pBlk19,
  pBlk20, pBlk21, pBlk22, pBlk23, pBlk24, pBlk25, pBlk26, pBlk27, pBlk28, pBlk29,
  pBlk30, pBlk31, pBlk32, pBlk33, pBlk34, pBlk35, pBlk36, pBlk37, pBlk38, pBlk39,
  pBlk40, pBlk41, pBlk42, pBlk43, pBlk44, pBlk45, pBlk46, pBlk47, pBlk48, pBlk49,
  pBlk50, pBlk51, pBlk52, pBlk53, pBlk54, pBlk55, pBlk56, pBlk57, pBlk58, pBlk59,
  pBlk60
]

private lemma allPBlks_ok : checkPrimesBlocks 1 allPBlks = true := by
  dsimp [allPBlks]
  have hL0 : pBlk0.getLastD 1 = 229 := by decide +kernel
  rw [checkPrimesBlocks, pBlk0_ok, hL0, Bool.true_and]
  have hL1 : pBlk1.getLastD 229 = 541 := by decide +kernel
  rw [checkPrimesBlocks, pBlk1_ok, hL1, Bool.true_and]
  have hL2 : pBlk2.getLastD 541 = 863 := by decide +kernel
  rw [checkPrimesBlocks, pBlk2_ok, hL2, Bool.true_and]
  have hL3 : pBlk3.getLastD 863 = 1223 := by decide +kernel
  rw [checkPrimesBlocks, pBlk3_ok, hL3, Bool.true_and]
  have hL4 : pBlk4.getLastD 1223 = 1583 := by decide +kernel
  rw [checkPrimesBlocks, pBlk4_ok, hL4, Bool.true_and]
  have hL5 : pBlk5.getLastD 1583 = 1987 := by decide +kernel
  rw [checkPrimesBlocks, pBlk5_ok, hL5, Bool.true_and]
  have hL6 : pBlk6.getLastD 1987 = 2357 := by decide +kernel
  rw [checkPrimesBlocks, pBlk6_ok, hL6, Bool.true_and]
  have hL7 : pBlk7.getLastD 2357 = 2741 := by decide +kernel
  rw [checkPrimesBlocks, pBlk7_ok, hL7, Bool.true_and]
  have hL8 : pBlk8.getLastD 2741 = 3181 := by decide +kernel
  rw [checkPrimesBlocks, pBlk8_ok, hL8, Bool.true_and]
  have hL9 : pBlk9.getLastD 3181 = 3571 := by decide +kernel
  rw [checkPrimesBlocks, pBlk9_ok, hL9, Bool.true_and]
  have hL10 : pBlk10.getLastD 3571 = 3989 := by decide +kernel
  rw [checkPrimesBlocks, pBlk10_ok, hL10, Bool.true_and]
  have hL11 : pBlk11.getLastD 3989 = 4409 := by decide +kernel
  rw [checkPrimesBlocks, pBlk11_ok, hL11, Bool.true_and]
  have hL12 : pBlk12.getLastD 4409 = 4831 := by decide +kernel
  rw [checkPrimesBlocks, pBlk12_ok, hL12, Bool.true_and]
  have hL13 : pBlk13.getLastD 4831 = 5279 := by decide +kernel
  rw [checkPrimesBlocks, pBlk13_ok, hL13, Bool.true_and]
  have hL14 : pBlk14.getLastD 5279 = 5693 := by decide +kernel
  rw [checkPrimesBlocks, pBlk14_ok, hL14, Bool.true_and]
  have hL15 : pBlk15.getLastD 5693 = 6133 := by decide +kernel
  rw [checkPrimesBlocks, pBlk15_ok, hL15, Bool.true_and]
  have hL16 : pBlk16.getLastD 6133 = 6571 := by decide +kernel
  rw [checkPrimesBlocks, pBlk16_ok, hL16, Bool.true_and]
  have hL17 : pBlk17.getLastD 6571 = 6997 := by decide +kernel
  rw [checkPrimesBlocks, pBlk17_ok, hL17, Bool.true_and]
  have hL18 : pBlk18.getLastD 6997 = 7499 := by decide +kernel
  rw [checkPrimesBlocks, pBlk18_ok, hL18, Bool.true_and]
  have hL19 : pBlk19.getLastD 7499 = 7919 := by decide +kernel
  rw [checkPrimesBlocks, pBlk19_ok, hL19, Bool.true_and]
  have hL20 : pBlk20.getLastD 7919 = 8387 := by decide +kernel
  rw [checkPrimesBlocks, pBlk20_ok, hL20, Bool.true_and]
  have hL21 : pBlk21.getLastD 8387 = 8831 := by decide +kernel
  rw [checkPrimesBlocks, pBlk21_ok, hL21, Bool.true_and]
  have hL22 : pBlk22.getLastD 8831 = 9283 := by decide +kernel
  rw [checkPrimesBlocks, pBlk22_ok, hL22, Bool.true_and]
  have hL23 : pBlk23.getLastD 9283 = 9733 := by decide +kernel
  rw [checkPrimesBlocks, pBlk23_ok, hL23, Bool.true_and]
  have hL24 : pBlk24.getLastD 9733 = 10177 := by decide +kernel
  rw [checkPrimesBlocks, pBlk24_ok, hL24, Bool.true_and]
  have hL25 : pBlk25.getLastD 10177 = 10657 := by decide +kernel
  rw [checkPrimesBlocks, pBlk25_ok, hL25, Bool.true_and]
  have hL26 : pBlk26.getLastD 10657 = 11149 := by decide +kernel
  rw [checkPrimesBlocks, pBlk26_ok, hL26, Bool.true_and]
  have hL27 : pBlk27.getLastD 11149 = 11657 := by decide +kernel
  rw [checkPrimesBlocks, pBlk27_ok, hL27, Bool.true_and]
  have hL28 : pBlk28.getLastD 11657 = 12109 := by decide +kernel
  rw [checkPrimesBlocks, pBlk28_ok, hL28, Bool.true_and]
  have hL29 : pBlk29.getLastD 12109 = 12553 := by decide +kernel
  rw [checkPrimesBlocks, pBlk29_ok, hL29, Bool.true_and]
  have hL30 : pBlk30.getLastD 12553 = 13007 := by decide +kernel
  rw [checkPrimesBlocks, pBlk30_ok, hL30, Bool.true_and]
  have hL31 : pBlk31.getLastD 13007 = 13499 := by decide +kernel
  rw [checkPrimesBlocks, pBlk31_ok, hL31, Bool.true_and]
  have hL32 : pBlk32.getLastD 13499 = 13967 := by decide +kernel
  rw [checkPrimesBlocks, pBlk32_ok, hL32, Bool.true_and]
  have hL33 : pBlk33.getLastD 13967 = 14519 := by decide +kernel
  rw [checkPrimesBlocks, pBlk33_ok, hL33, Bool.true_and]
  have hL34 : pBlk34.getLastD 14519 = 14947 := by decide +kernel
  rw [checkPrimesBlocks, pBlk34_ok, hL34, Bool.true_and]
  have hL35 : pBlk35.getLastD 14947 = 15401 := by decide +kernel
  rw [checkPrimesBlocks, pBlk35_ok, hL35, Bool.true_and]
  have hL36 : pBlk36.getLastD 15401 = 15881 := by decide +kernel
  rw [checkPrimesBlocks, pBlk36_ok, hL36, Bool.true_and]
  have hL37 : pBlk37.getLastD 15881 = 16381 := by decide +kernel
  rw [checkPrimesBlocks, pBlk37_ok, hL37, Bool.true_and]
  have hL38 : pBlk38.getLastD 16381 = 16903 := by decide +kernel
  rw [checkPrimesBlocks, pBlk38_ok, hL38, Bool.true_and]
  have hL39 : pBlk39.getLastD 16903 = 17389 := by decide +kernel
  rw [checkPrimesBlocks, pBlk39_ok, hL39, Bool.true_and]
  have hL40 : pBlk40.getLastD 17389 = 17891 := by decide +kernel
  rw [checkPrimesBlocks, pBlk40_ok, hL40, Bool.true_and]
  have hL41 : pBlk41.getLastD 17891 = 18313 := by decide +kernel
  rw [checkPrimesBlocks, pBlk41_ok, hL41, Bool.true_and]
  have hL42 : pBlk42.getLastD 18313 = 18899 := by decide +kernel
  rw [checkPrimesBlocks, pBlk42_ok, hL42, Bool.true_and]
  have hL43 : pBlk43.getLastD 18899 = 19423 := by decide +kernel
  rw [checkPrimesBlocks, pBlk43_ok, hL43, Bool.true_and]
  have hL44 : pBlk44.getLastD 19423 = 19891 := by decide +kernel
  rw [checkPrimesBlocks, pBlk44_ok, hL44, Bool.true_and]
  have hL45 : pBlk45.getLastD 19891 = 20357 := by decide +kernel
  rw [checkPrimesBlocks, pBlk45_ok, hL45, Bool.true_and]
  have hL46 : pBlk46.getLastD 20357 = 20897 := by decide +kernel
  rw [checkPrimesBlocks, pBlk46_ok, hL46, Bool.true_and]
  have hL47 : pBlk47.getLastD 20897 = 21383 := by decide +kernel
  rw [checkPrimesBlocks, pBlk47_ok, hL47, Bool.true_and]
  have hL48 : pBlk48.getLastD 21383 = 21841 := by decide +kernel
  rw [checkPrimesBlocks, pBlk48_ok, hL48, Bool.true_and]
  have hL49 : pBlk49.getLastD 21841 = 22307 := by decide +kernel
  rw [checkPrimesBlocks, pBlk49_ok, hL49, Bool.true_and]
  have hL50 : pBlk50.getLastD 22307 = 22817 := by decide +kernel
  rw [checkPrimesBlocks, pBlk50_ok, hL50, Bool.true_and]
  have hL51 : pBlk51.getLastD 22817 = 23321 := by decide +kernel
  rw [checkPrimesBlocks, pBlk51_ok, hL51, Bool.true_and]
  have hL52 : pBlk52.getLastD 23321 = 23827 := by decide +kernel
  rw [checkPrimesBlocks, pBlk52_ok, hL52, Bool.true_and]
  have hL53 : pBlk53.getLastD 23827 = 24281 := by decide +kernel
  rw [checkPrimesBlocks, pBlk53_ok, hL53, Bool.true_and]
  have hL54 : pBlk54.getLastD 24281 = 24877 := by decide +kernel
  rw [checkPrimesBlocks, pBlk54_ok, hL54, Bool.true_and]
  have hL55 : pBlk55.getLastD 24877 = 25391 := by decide +kernel
  rw [checkPrimesBlocks, pBlk55_ok, hL55, Bool.true_and]
  have hL56 : pBlk56.getLastD 25391 = 25913 := by decide +kernel
  rw [checkPrimesBlocks, pBlk56_ok, hL56, Bool.true_and]
  have hL57 : pBlk57.getLastD 25913 = 26399 := by decide +kernel
  rw [checkPrimesBlocks, pBlk57_ok, hL57, Bool.true_and]
  have hL58 : pBlk58.getLastD 26399 = 26891 := by decide +kernel
  rw [checkPrimesBlocks, pBlk58_ok, hL58, Bool.true_and]
  have hL59 : pBlk59.getLastD 26891 = 27449 := by decide +kernel
  rw [checkPrimesBlocks, pBlk59_ok, hL59, Bool.true_and]
  have hL60 : pBlk60.getLastD 27449 = 27457 := by decide +kernel
  rw [checkPrimesBlocks, pBlk60_ok, hL60, Bool.true_and]
  rfl

private def primes3001 : List ℕ := allPBlks.flatten

private lemma primes3001_ok : checkPrimesChunk 1 primes3001 = true :=
  checkPrimesBlocks_sound 1 allPBlks allPBlks_ok

private lemma primes3001_len : primes3001.length = 3001 := by
  have hlen : allPBlks.map List.length = [
    50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 1] := by decide +kernel
  simp [primes3001, List.length_flatten, hlen]

private lemma getElem_congr_list : ∀ {l₁ l₂ : List ℕ}, l₁ = l₂ → ∀ {i : ℕ} (h1 : i < l₁.length) (h2 : i < l₂.length),
    l₁[i]'h1 = l₂[i]'h2
  | _, _, rfl, _, _, _ => rfl

private lemma my_getElem_congr_idx : ∀ {l : List ℕ} {i j : ℕ}, i = j → ∀ (h1 : i < l.length) (h2 : j < l.length),
    l[i]'h1 = l[j]'h2
  | _, _, _, rfl, _, _ => rfl

private lemma checkPrimesChunk_pos :
    ∀ (ps : List ℕ) (lo : ℕ), checkPrimesChunk lo ps = true → ∀ q ∈ ps, 0 < q
  | [], _, _, _, hq => by simp at hq
  | p :: rest, lo, h, q, hq => by
    dsimp [checkPrimesChunk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hlt, _⟩, _⟩, _⟩, hrest⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · omega
    · exact checkPrimesChunk_pos rest p hrest q hmem

private lemma nth_prime_eq (i : ℕ) (hi : i < 3001) :
    Nat.nth Nat.Prime i = primes3001[i]'(by rw [primes3001_len]; exact hi) := by
  have hcnt0 : Nat.count Nat.Prime (1 + 1) = 0 := by
    rw [Nat.count_eq_zero ⟨2, Nat.prime_two⟩, Nat.nth_prime_zero_eq_two]
  simpa using checkPrimesChunk_nth primes3001 1 0 primes3001_ok hcnt0 i (by rw [primes3001_len]; exact hi)

private lemma sum_range_eq_list_take (f : ℕ → ℕ) (l : List ℕ) :
    ∀ m (hm : m ≤ l.length), (∀ i (hi : i < m), f i = l[i]'(by omega)) →
      ∑ i ∈ Finset.range m, f i = (l.take m).sum
  | 0, _, _ => by simp
  | m + 1, hm, hf => by
    rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
    rw [sum_range_eq_list_take f l m (by omega) (fun i hi => hf i (by omega)), hf m (by omega)]

private lemma sum_range_map_eq_list_take (g : ℕ → ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    ∀ m (hm : m ≤ l.length), (∀ i (hi : i < m), f i = l[i]'(by omega)) →
      ∑ i ∈ Finset.range m, g (f i) = ((l.take m).map g).sum
  | 0, _, _ => by simp
  | m + 1, hm, hf => by
    rw [Finset.sum_range_succ, List.take_succ_eq_append_getElem (by omega),
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [sum_range_map_eq_list_take g f l m (by omega) (fun i hi => hf i (by omega)), hf m (by omega)]

private lemma sum_map_flatten (f : ℕ → ℕ) (blks : List (List ℕ)) :
    (blks.flatten.map f).sum = (blks.map (fun b => (b.map f).sum)).sum := by
  induction blks with
  | nil => rfl
  | cons b rest ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih]; simp

private lemma sum_map_flatten_reverse (f : ℕ → ℕ) (blks : List (List ℕ)) :
    (blks.reverse.flatten.map f).sum = (blks.flatten.map f).sum := by
  rw [sum_map_flatten, List.map_reverse, List.sum_reverse, ← sum_map_flatten]

private lemma sum_flatten_reverse (blks : List (List ℕ)) :
    blks.reverse.flatten.sum = blks.flatten.sum := by
  have h := sum_map_flatten_reverse id blks
  simp only [List.map_id] at h
  exact h

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def remSum5 (pn1 a b c d e : ℕ) : ℕ :=
  Nat.add (Nat.mod pn1 a)
    (Nat.add (Nat.mod pn1 b)
      (Nat.add (Nat.mod pn1 c)
        (Nat.add (Nat.mod pn1 d) (Nat.mod pn1 e))))

private def remSum10 (pn1 a b c d e f g h i j : ℕ) : ℕ :=
  Nat.add (remSum5 pn1 a b c d e) (remSum5 pn1 f g h i j)

private def remSumList (pn1 : ℕ) : List ℕ → ℕ
  | [] => 0
  | [a0] => Nat.mod pn1 a0
  | [a0, a1] => Nat.add (Nat.mod pn1 a0) (Nat.mod pn1 a1)
  | [a0, a1, a2] => Nat.add (Nat.mod pn1 a0) (Nat.add (Nat.mod pn1 a1) (Nat.mod pn1 a2))
  | [a0, a1, a2, a3] => Nat.add (Nat.mod pn1 a0) (Nat.add (Nat.mod pn1 a1) (Nat.add (Nat.mod pn1 a2) (Nat.mod pn1 a3)))
  | [a0, a1, a2, a3, a4] => remSum5 pn1 a0 a1 a2 a3 a4
  | [a0, a1, a2, a3, a4, a5] => Nat.add (remSum5 pn1 a0 a1 a2 a3 a4) (Nat.mod pn1 a5)
  | [a0, a1, a2, a3, a4, a5, a6] => Nat.add (remSum5 pn1 a0 a1 a2 a3 a4) (Nat.add (Nat.mod pn1 a5) (Nat.mod pn1 a6))
  | [a0, a1, a2, a3, a4, a5, a6, a7] => Nat.add (remSum5 pn1 a0 a1 a2 a3 a4) (Nat.add (Nat.mod pn1 a5) (Nat.add (Nat.mod pn1 a6) (Nat.mod pn1 a7)))
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8] => Nat.add (remSum5 pn1 a0 a1 a2 a3 a4) (Nat.add (Nat.mod pn1 a5) (Nat.add (Nat.mod pn1 a6) (Nat.add (Nat.mod pn1 a7) (Nat.mod pn1 a8))))
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: qs =>
    Nat.add (remSum10 pn1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) (remSumList pn1 qs)

private lemma remSumList_eq (pn1 : ℕ) (l : List ℕ) :
    remSumList pn1 l = (l.map (fun q => pn1 % q)).sum := by
  match l with
  | [] => rfl
  | [a0] => simp [remSumList, nat_mod_eq]
  | [a0, a1] => simp [remSumList, nat_mod_eq]
  | [a0, a1, a2] => simp [remSumList, nat_mod_eq]
  | [a0, a1, a2, a3] => simp [remSumList, nat_mod_eq]
  | [a0, a1, a2, a3, a4] => simp [remSumList, remSum5, nat_mod_eq]
  | [a0, a1, a2, a3, a4, a5] => simp [remSumList, remSum5, nat_mod_eq, Nat.add_assoc]
  | [a0, a1, a2, a3, a4, a5, a6] => simp [remSumList, remSum5, nat_mod_eq, Nat.add_assoc]
  | [a0, a1, a2, a3, a4, a5, a6, a7] => simp [remSumList, remSum5, nat_mod_eq, Nat.add_assoc]
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8] => simp [remSumList, remSum5, nat_mod_eq, Nat.add_assoc]
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: qs =>
    have ih := remSumList_eq pn1 qs
    simp only [remSumList, remSum10, remSum5, nat_add_eq, nat_mod_eq, List.map_cons, List.sum_cons]
    rw [ih]; omega

private lemma primes3001_pos : ∀ q ∈ primes3001, 0 < q :=
  checkPrimesChunk_pos primes3001 1 primes3001_ok

private def listMin (d : ℕ) : List ℕ → ℕ
  | [] => d
  | x :: xs => Nat.min x (listMin d xs)

private def listMax (d : ℕ) : List ℕ → ℕ
  | [] => d
  | x :: xs => Nat.max x (listMax d xs)

private lemma listMin_spec (d : ℕ) (l : List ℕ) :
    listMin d l ≤ d ∧ (∀ x ∈ l, listMin d l ≤ x) ∧ (0 < d → (∀ x ∈ l, 0 < x) → 0 < listMin d l) := by
  induction l with
  | nil => simp [listMin]
  | cons a as ih =>
    refine ⟨le_trans (Nat.min_le_right _ _) ih.1, ?_, fun hd hpos => ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Nat.min_le_left _ _
      · exact le_trans (Nat.min_le_right _ _) (ih.2.1 x hmem)
    · have ha : 0 < a := hpos a (by simp)
      have hrest : 0 < listMin d as := ih.2.2 hd (fun x hx => hpos x (by simp [hx]))
      exact Nat.lt_min.mpr ⟨ha, hrest⟩

private lemma listMax_spec (d : ℕ) (l : List ℕ) :
    d ≤ listMax d l ∧ ∀ x ∈ l, x ≤ listMax d l := by
  induction l with
  | nil => simp [listMax]
  | cons a as ih =>
    refine ⟨le_trans ih.1 (Nat.le_max_right _ _), ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact le_trans (ih.2 x hmem) (Nat.le_max_right _ _)

private inductive RemTree
  | leaf (lo hi len sm : ℕ) (ps : List ℕ)
  | node (lo hi len sm : ℕ) (l r : RemTree)

private def RemTree.lo : RemTree → ℕ
  | .leaf lo _ _ _ _ => lo
  | .node lo _ _ _ _ _ => lo

private def RemTree.hi : RemTree → ℕ
  | .leaf _ hi _ _ _ => hi
  | .node _ hi _ _ _ _ => hi

private def RemTree.len : RemTree → ℕ
  | .leaf _ _ len _ _ => len
  | .node _ _ len _ _ _ => len

private def RemTree.sm : RemTree → ℕ
  | .leaf _ _ _ sm _ => sm
  | .node _ _ _ sm _ _ => sm

private def RemTree.flatten : RemTree → List ℕ
  | .leaf _ _ _ _ ps => ps
  | .node _ _ _ _ l r => l.flatten ++ r.flatten

private def TreeInv : RemTree → Prop
  | .leaf lo hi len sm ps =>
    0 < lo ∧ (∀ q ∈ ps, lo ≤ q ∧ q ≤ hi) ∧ ps.length = len ∧ ps.sum = sm
  | .node lo hi len sm l r =>
    0 < lo ∧ (∀ q ∈ l.flatten ++ r.flatten, lo ≤ q ∧ q ≤ hi) ∧
    (l.flatten ++ r.flatten).length = len ∧ (l.flatten ++ r.flatten).sum = sm ∧
    TreeInv l ∧ TreeInv r

private lemma treeInv_bounds : ∀ t, TreeInv t → 0 < t.lo ∧ (∀ q ∈ t.flatten, t.lo ≤ q ∧ q ≤ t.hi) ∧ t.flatten.length = t.len ∧ t.flatten.sum = t.sm
  | .leaf _ _ _ _ _, h => h
  | .node _ _ _ _ _ _, ⟨h1, h2, h3, h4, _, _⟩ => ⟨h1, h2, h3, h4⟩

private def mkLeaf : List ℕ → RemTree
  | [] => .leaf 1 1 0 0 []
  | x :: xs => .leaf (listMin x xs) (listMax x xs) (x :: xs).length (x :: xs).sum (x :: xs)

private lemma mkLeaf_inv : ∀ ps, (∀ q ∈ ps, 0 < q) → TreeInv (mkLeaf ps) ∧ (mkLeaf ps).flatten = ps
  | [], _ => ⟨⟨Nat.zero_lt_one, fun q hq => by simp at hq, rfl, rfl⟩, rfl⟩
  | x :: xs, hpos => by
    have hx : 0 < x := hpos x (by simp)
    have hxs : ∀ q ∈ xs, 0 < q := fun q hq => hpos q (by simp [hq])
    have hmin := listMin_spec x xs
    have hmax := listMax_spec x xs
    refine ⟨⟨hmin.2.2 hx hxs, fun q hq => ?_, rfl, rfl⟩, rfl⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact ⟨hmin.1, hmax.1⟩
    · exact ⟨hmin.2.1 q hmem, hmax.2 q hmem⟩

private def mergeTree (t1 t2 : RemTree) : RemTree :=
  .node (Nat.min t1.lo t2.lo) (Nat.max t1.hi t2.hi)
    (Nat.add t1.len t2.len) (Nat.add t1.sm t2.sm) t1 t2

private lemma mergeTree_inv (t1 t2 : RemTree) (ht1 : TreeInv t1) (ht2 : TreeInv t2) :
    TreeInv (mergeTree t1 t2) ∧ (mergeTree t1 t2).flatten = t1.flatten ++ t2.flatten := by
  have hb1 := treeInv_bounds t1 ht1
  have hb2 := treeInv_bounds t2 ht2
  refine ⟨⟨Nat.lt_min.mpr ⟨hb1.1, hb2.1⟩, ?_, ?_, ?_, ht1, ht2⟩, rfl⟩
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq1 | hq2
    · exact ⟨le_trans (Nat.min_le_left _ _) (hb1.2.1 q hq1).1, le_trans (hb1.2.1 q hq1).2 (Nat.le_max_left _ _)⟩
    · exact ⟨le_trans (Nat.min_le_right _ _) (hb2.2.1 q hq2).1, le_trans (hb2.2.1 q hq2).2 (Nat.le_max_right _ _)⟩
  · simp [hb1.2.2.1, hb2.2.2.1]
  · simp [hb1.2.2.2, hb2.2.2.2]

private lemma map_sub_sum (pn1 c : ℕ) (ps : List ℕ) (hc : ∀ q ∈ ps, c * q ≤ pn1) :
    c * ps.sum ≤ ps.length * pn1 ∧ (ps.map (fun q => pn1 - c * q)).sum = ps.length * pn1 - c * ps.sum := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hcq : c * q ≤ pn1 := hc q (by simp)
    have ih' := ih (fun x hx => hc x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have := ih'.1
    refine ⟨by omega, ?_⟩
    rw [ih'.2]
    omega

private lemma rem_sum_shortcut {pn1 lo hi len sm : ℕ} {ps : List ℕ}
    (_hlo_pos : 0 < lo) (hbnd : ∀ q ∈ ps, lo ≤ q ∧ q ≤ hi)
    (hlen : ps.length = len) (hsm : ps.sum = sm)
    (hlt : pn1 < (pn1 / hi + 1) * lo) :
    len * pn1 - (pn1 / hi) * sm = (ps.map (fun q => pn1 % q)).sum := by
  set c := pn1 / hi
  have hcq_le : ∀ q ∈ ps, c * q ≤ pn1 := by
    intro q hq
    have hq2 := (hbnd q hq).2
    calc c * q ≤ c * hi := Nat.mul_le_mul_left c hq2
      _ ≤ pn1 := Nat.div_mul_le_self pn1 hi
  have hmod_map : ps.map (fun q => pn1 % q) = ps.map (fun q => pn1 - c * q) := by
    refine List.map_congr_left (fun q hq => ?_)
    have hq1 := (hbnd q hq).1
    have hle_cq := hcq_le q hq
    have hlt_cq : pn1 < c * q + q := by
      have h1 : (c + 1) * lo ≤ (c + 1) * q := Nat.mul_le_mul_left (c + 1) hq1
      have h2 : (c + 1) * q = c * q + q := by ring
      omega
    have hdiv : pn1 = q * c + (pn1 - c * q) := by
      rw [Nat.mul_comm q c]
      omega
    nth_rw 1 [hdiv]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_map, ← hlen, ← hsm]
  exact (map_sub_sum pn1 c ps hcq_le).2.symm

private def evalTree (pn1 : ℕ) : RemTree → ℕ
  | .leaf lo hi len sm ps =>
    let c := Nat.div pn1 hi
    if Nat.blt pn1 (Nat.mul (Nat.add c 1) lo) then
      Nat.sub (Nat.mul len pn1) (Nat.mul c sm)
    else remSumList pn1 ps
  | .node lo hi len sm l r =>
    let c := Nat.div pn1 hi
    if Nat.blt pn1 (Nat.mul (Nat.add c 1) lo) then
      Nat.sub (Nat.mul len pn1) (Nat.mul c sm)
    else Nat.add (evalTree pn1 l) (evalTree pn1 r)

private lemma evalTree_eq (pn1 : ℕ) :
    ∀ t, TreeInv t → evalTree pn1 t = (t.flatten.map (fun q => pn1 % q)).sum
  | .leaf lo hi len sm ps, ⟨hlo, hbnd, hlen, hsm⟩ => by
    dsimp [evalTree, RemTree.flatten]
    by_cases hlt : Nat.blt pn1 ((pn1.div hi + 1) * lo) = true
    · rw [if_pos hlt]
      have hlt' : pn1 < (pn1 / hi + 1) * lo := by
        simpa [nat_div_eq] using Nat.blt_eq.mp hlt
      simpa [nat_sub_eq, nat_mul_eq, nat_div_eq] using rem_sum_shortcut hlo hbnd hlen hsm hlt'
    · rw [if_neg hlt]
      exact remSumList_eq pn1 ps
  | .node lo hi len sm l r, ⟨hlo, hbnd, hlen, hsm, hl, hr⟩ => by
    dsimp [evalTree, RemTree.flatten]
    by_cases hlt : Nat.blt pn1 ((pn1.div hi + 1) * lo) = true
    · rw [if_pos hlt]
      have hlt' : pn1 < (pn1 / hi + 1) * lo := by
        simpa [nat_div_eq] using Nat.blt_eq.mp hlt
      simpa [nat_sub_eq, nat_mul_eq, nat_div_eq] using rem_sum_shortcut hlo hbnd hlen hsm hlt'
    · rw [if_neg hlt, evalTree_eq pn1 l hl, evalTree_eq pn1 r hr, List.map_append, List.sum_append]

private def treesFlatten : List (ℕ × RemTree) → List ℕ
  | [] => []
  | (_, t) :: rest => treesFlatten rest ++ t.flatten

private def TreesInv (ts : List (ℕ × RemTree)) : Prop := ∀ p ∈ ts, TreeInv p.2

private def treesEval (pn1 : ℕ) : List (ℕ × RemTree) → ℕ
  | [] => 0
  | (_, t) :: rest => Nat.add (evalTree pn1 t) (treesEval pn1 rest)

private lemma treesEval_eq (pn1 : ℕ) (ts : List (ℕ × RemTree)) (hts : TreesInv ts) :
    treesEval pn1 ts = ((treesFlatten ts).map (fun q => pn1 % q)).sum := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨r, t⟩
    have ht : TreeInv t := hts (r, t) (by simp)
    have hrest : TreesInv rest := fun q hq => hts q (by simp [hq])
    simp [treesEval, treesFlatten, evalTree_eq pn1 t ht, ih hrest, List.map_append, List.sum_append, Nat.add_comm]

private def pushTree : ℕ → RemTree → List (ℕ × RemTree) → List (ℕ × RemTree)
  | r, t, [] => [(r, t)]
  | r, t, (r', t') :: rest =>
    if r == r' then pushTree (r + 1) (mergeTree t' t) rest
    else (r, t) :: (r', t') :: rest

private lemma pushTree_spec :
    ∀ ts r t, TreeInv t → TreesInv ts →
      TreesInv (pushTree r t ts) ∧ treesFlatten (pushTree r t ts) = treesFlatten ts ++ t.flatten
  | [], r, t, ht, _ => by
    refine ⟨fun p hp => by simp [pushTree] at hp; subst hp; exact ht, by simp [pushTree, treesFlatten]⟩
  | (r', t') :: rest, r, t, ht, hts => by
    have ht' : TreeInv t' := hts (r', t') (by simp)
    have hrest : TreesInv rest := fun p hp => hts p (by simp [hp])
    dsimp [pushTree]
    by_cases heq : (r == r') = true
    · rw [if_pos heq]
      have hm := mergeTree_inv t' t ht' ht
      have hrec := pushTree_spec rest (r + 1) (mergeTree t' t) hm.1 hrest
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, hm.2]
      simp [treesFlatten, List.append_assoc]
    · rw [if_neg heq]
      refine ⟨fun p hp => ?_, rfl⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | (rfl | hp_r)
      · exact ht
      · exact ht'
      · exact hts p (by simp [hp_r])

private def pushChunks : List ℕ → List (ℕ × RemTree) → List (ℕ × RemTree)
  | [], st => st
  | [a], st => pushTree 0 (mkLeaf [a]) st
  | [a, b], st => pushTree 0 (mkLeaf [a, b]) st
  | [a, b, c], st => pushTree 0 (mkLeaf [a, b, c]) st
  | [a, b, c, d], st => pushTree 0 (mkLeaf [a, b, c, d]) st
  | a :: b :: c :: d :: e :: qs, st =>
    pushChunks qs (pushTree 0 (mkLeaf [a, b, c, d, e]) st)

private lemma pushChunks_spec :
    ∀ blk st, (∀ q ∈ blk, 0 < q) → TreesInv st →
      TreesInv (pushChunks blk st) ∧ treesFlatten (pushChunks blk st) = treesFlatten st ++ blk
  | [], st, _, hst => ⟨hst, by simp [pushChunks]⟩
  | [a], st, hpos, hst => by
    have hl := mkLeaf_inv [a] hpos
    have hpt := pushTree_spec st 0 (mkLeaf [a]) hl.1 hst
    simpa [pushChunks, hl.2] using hpt
  | [a, b], st, hpos, hst => by
    have hl := mkLeaf_inv [a, b] hpos
    have hpt := pushTree_spec st 0 (mkLeaf [a, b]) hl.1 hst
    simpa [pushChunks, hl.2] using hpt
  | [a, b, c], st, hpos, hst => by
    have hl := mkLeaf_inv [a, b, c] hpos
    have hpt := pushTree_spec st 0 (mkLeaf [a, b, c]) hl.1 hst
    simpa [pushChunks, hl.2] using hpt
  | [a, b, c, d], st, hpos, hst => by
    have hl := mkLeaf_inv [a, b, c, d] hpos
    have hpt := pushTree_spec st 0 (mkLeaf [a, b, c, d]) hl.1 hst
    simpa [pushChunks, hl.2] using hpt
  | a :: b :: c :: d :: e :: qs, st, hpos, hst => by
    have h5 : ∀ q ∈ [a, b, c, d, e], 0 < q := by
      intro q hq; apply hpos; simp only [List.mem_cons] at hq ⊢; tauto
    have hqs : ∀ q ∈ qs, 0 < q := fun q hq => hpos q (by simp [hq])
    have hl := mkLeaf_inv [a, b, c, d, e] h5
    have hpt := pushTree_spec st 0 (mkLeaf [a, b, c, d, e]) hl.1 hst
    have hrec := pushChunks_spec qs (pushTree 0 (mkLeaf [a, b, c, d, e]) st) hqs hpt.1
    refine ⟨hrec.1, ?_⟩
    dsimp [pushChunks]
    rw [hrec.2, hpt.2, hl.2]
    simp [List.append_assoc]

private def remSumAll (pn1 : ℕ) (fullTrees : List (ℕ × RemTree)) (curRev : List ℕ) : ℕ :=
  Nat.add (remSumList pn1 curRev) (treesEval pn1 fullTrees)

private lemma remSumAll_eq (pn1 : ℕ) (fullTrees : List (ℕ × RemTree)) (curRev : List ℕ)
    (hT : TreesInv fullTrees) :
    remSumAll pn1 fullTrees curRev =
      ((treesFlatten fullTrees ++ curRev.reverse).map (fun q => pn1 % q)).sum := by
  rw [remSumAll, nat_add_eq, remSumList_eq, treesEval_eq pn1 fullTrees hT, List.map_append, List.sum_append, Nat.add_comm]
  congr 1
  rw [List.map_reverse, List.sum_reverse]

private def skipBlks : ℕ → ℕ → List (ℕ × RemTree) → ℕ → List (List ℕ) → ℕ × List (ℕ × RemTree) × ℕ × List (List ℕ)
  | 0, n, fullTrees, sumP, remBlks => (n, fullTrees, sumP, remBlks)
  | _ + 1, n, fullTrees, sumP, [] => (n, fullTrees, sumP, [])
  | b + 1, n, fullTrees, sumP, blk :: rest =>
    skipBlks b (n + blk.length) (pushChunks blk fullTrees) (sumP + blk.sum) rest

private def BlkInv (n : ℕ) (fullTrees : List (ℕ × RemTree)) (sumP : ℕ) (remBlks : List (List ℕ)) : Prop :=
  treesFlatten fullTrees ++ remBlks.flatten = primes3001 ∧
  (treesFlatten fullTrees).length = n ∧
  sumP = (treesFlatten fullTrees).sum ∧
  TreesInv fullTrees

private lemma skipBlks_inv :
    ∀ b n fullTrees sumP remBlks, BlkInv n fullTrees sumP remBlks →
      let st := skipBlks b n fullTrees sumP remBlks
      BlkInv st.1 st.2.1 st.2.2.1 st.2.2.2 ∧ st.1 ≤ 3001
  | 0, n, fullTrees, sumP, remBlks, hinv => by
    refine ⟨hinv, ?_⟩
    rcases hinv with ⟨heq, hlen, _, _⟩
    have : (treesFlatten fullTrees).length ≤ primes3001.length := by
      rw [← heq]; simp
    rw [hlen, primes3001_len] at this; exact this
  | b + 1, n, fullTrees, sumP, [], hinv => by
    simpa [skipBlks] using skipBlks_inv 0 n fullTrees sumP [] hinv
  | b + 1, n, fullTrees, sumP, blk :: rest, hinv => by
    rcases hinv with ⟨heq, hlen, hsum, hT⟩
    have hblk_pos : ∀ q ∈ blk, 0 < q := by
      intro q hq
      apply primes3001_pos
      rw [← heq, List.mem_append, List.flatten_cons, List.mem_append]
      exact Or.inr (Or.inl hq)
    have hpc := pushChunks_spec blk fullTrees hblk_pos hT
    have hinv' : BlkInv (n + blk.length) (pushChunks blk fullTrees) (sumP + blk.sum) rest := by
      refine ⟨?_, ?_, ?_, hpc.1⟩
      · rw [hpc.2]; simpa [List.append_assoc, List.flatten_cons] using heq
      · simp [hpc.2, hlen]
      · simp [hpc.2, hsum]
    exact skipBlks_inv b (n + blk.length) (pushChunks blk fullTrees) (sumP + blk.sum) rest hinv'

private def checkCurBlk (n : ℕ) (fullTrees : List (ℕ × RemTree)) (curRev : List ℕ) (sumP : ℕ) : List ℕ → Bool
  | [] => true
  | pn1 :: rest =>
    let ok : Bool :=
      if n == 0 || n == 2 then true
      else
        let D := remSumAll pn1 fullTrees curRev
        Nat.ble (Nat.mul 2 D) sumP && Nat.ble (Nat.succ sumP) (Nat.mul 3 D)
    ok && checkCurBlk (n + 1) fullTrees (pn1 :: curRev) (sumP + pn1) rest

private def CurInv (n : ℕ) (fullTrees : List (ℕ × RemTree)) (curRev : List ℕ) (sumP : ℕ) (curTail restFlat : List ℕ) : Prop :=
  (treesFlatten fullTrees ++ curRev.reverse) ++ (curTail ++ restFlat) = primes3001 ∧
  (treesFlatten fullTrees ++ curRev.reverse).length = n ∧
  sumP = (treesFlatten fullTrees ++ curRev.reverse).sum ∧
  TreesInv fullTrees

private lemma checkCurBlk_sound :
    ∀ curTail n fullTrees curRev sumP restFlat,
      checkCurBlk n fullTrees curRev sumP curTail = true →
      CurInv n fullTrees curRev sumP curTail restFlat →
      ∀ m, n ≤ m → m < n + curTail.length → 1 ≤ m → m ≠ 2 →
        2 ≤ OMA.S_oeis_a165659.ratio m ∧ OMA.S_oeis_a165659.ratio m < 3
  | [], _, _, _, _, _, _, _, m, hm1, hm2, _, _ => by simp at hm2; omega
  | pn1 :: rest, n, fullTrees, curRev, sumP, restFlat, h, hinv, m, hm1, hm2, hm_ge1, hm_ne2 => by
    dsimp [checkCurBlk] at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hok, hrest⟩
    rcases hinv with ⟨heq, hlen, hsum, hT⟩
    have hm_lt3001 : m < 3001 := by
      have htot : (treesFlatten fullTrees ++ curRev.reverse).length + ((pn1 :: rest) ++ restFlat).length = 3001 := by
        rw [← List.length_append, heq, primes3001_len]
      rw [hlen] at htot
      simp only [List.length_append, List.length_cons] at htot hm2
      omega
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
    · have hm0 : (n == 0 || n == 2) = false := by
        simp [show n ≠ 0 by omega, hm_ne2]
      rw [hm0, if_neg Bool.false_ne_true] at hok
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hok
      rcases hok with ⟨hlo, hhi⟩
      have hhi' : sumP < 3 * remSumAll pn1 fullTrees curRev := by omega
      have htake : primes3001.take n = treesFlatten fullTrees ++ curRev.reverse := by
        rw [← heq, List.take_left' hlen]
      have hm_lt : n < primes3001.length := by rw [primes3001_len]; exact hm_lt3001
      have hlen_lhs : ((treesFlatten fullTrees ++ curRev.reverse) ++ (pn1 :: rest ++ restFlat)) = primes3001 := by
        simpa [List.append_assoc] using heq
      have hpn1_eq : pn1 = primes3001[n]'hm_lt := by
        have hget : ((treesFlatten fullTrees ++ curRev.reverse) ++ (pn1 :: rest ++ restFlat))[n]'(by rw [hlen_lhs]; exact hm_lt) = pn1 := by
          rw [List.getElem_append_right hlen.le]
          have hsub : n - (treesFlatten fullTrees ++ curRev.reverse).length = 0 := by omega
          exact (my_getElem_congr_idx hsub _ (by simp)).trans rfl
        exact hget.symm.trans (getElem_congr_list hlen_lhs _ hm_lt)
      have hnum_eq : ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a165659.p k = sumP := by
        rw [hsum, ← htake]
        have h1 : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [h1, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
        exact sum_range_eq_list_take (fun i => OMA.S_oeis_a165659.p (i + 1)) primes3001 n hm_lt.le
          (fun i hi => by
            dsimp only [OMA.S_oeis_a165659.p]
            rw [Nat.add_sub_cancel]
            exact nth_prime_eq i (by omega))
      have hden_eq : ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a165659.p (n + 1) % OMA.S_oeis_a165659.p k =
          remSumAll pn1 fullTrees curRev := by
        rw [remSumAll_eq pn1 fullTrees curRev hT, ← htake]
        have h1 : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        rw [h1, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
        have hpn1' : OMA.S_oeis_a165659.p (n + 1) = pn1 := by
          dsimp only [OMA.S_oeis_a165659.p]
          rw [Nat.add_sub_cancel, nth_prime_eq n hm_lt3001, ← hpn1_eq]
        rw [hpn1']
        exact sum_range_map_eq_list_take (fun q => pn1 % q)
          (fun i => OMA.S_oeis_a165659.p (i + 1)) primes3001 n hm_lt.le
          (fun i hi => by
            dsimp only [OMA.S_oeis_a165659.p]
            rw [Nat.add_sub_cancel]
            exact nth_prime_eq i (by omega))
      have hsum_pos : 0 < sumP := by
        rw [← hnum_eq]
        have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hm_ge1⟩
        have hp1 : OMA.S_oeis_a165659.p 1 = 2 := by
          dsimp [OMA.S_oeis_a165659.p]; exact Nat.nth_prime_zero_eq_two
        have hle1 : OMA.S_oeis_a165659.p 1 ≤ ∑ k ∈ Finset.Icc 1 n, OMA.S_oeis_a165659.p k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1
        omega
      have hD_pos : 0 < remSumAll pn1 fullTrees curRev := by omega
      dsimp [OMA.S_oeis_a165659.ratio]
      rw [hnum_eq, hden_eq]
      have hDR : (0 : ℚ) < (remSumAll pn1 fullTrees curRev : ℚ) := by exact_mod_cast hD_pos
      constructor
      · rw [le_div_iff₀ hDR]; exact_mod_cast hlo
      · rw [div_lt_iff₀ hDR]; exact_mod_cast hhi'
    · have hinv' : CurInv (n + 1) fullTrees (pn1 :: curRev) (sumP + pn1) rest restFlat := by
        refine ⟨?_, ?_, ?_, hT⟩
        · simpa [List.reverse_cons, List.append_assoc] using heq
        · simp only [List.length_append, List.length_reverse, List.length_cons] at hlen ⊢; omega
        · simp [hsum, Nat.add_comm, Nat.add_assoc]
      exact checkCurBlk_sound rest (n + 1) fullTrees (pn1 :: curRev) (sumP + pn1) restFlat hrest hinv'
        m hlt (by simp at hm2 ⊢; omega) hm_ge1 hm_ne2

private def checkBlockIdx (b lo len : ℕ) : Bool :=
  let st := skipBlks b 0 [] 0 allPBlks
  (st.1 == lo) &&
    match st.2.2.2 with
    | [] => false
    | curBlk :: _ => (curBlk.length == len) && checkCurBlk st.1 st.2.1 [] st.2.2.1 curBlk

private lemma checkBlockIdx_sound {b lo len : ℕ} (h : checkBlockIdx b lo len = true)
    {n : ℕ} (hn1 : lo ≤ n) (hn2 : n < lo + len) (h1 : 1 ≤ n) (h2 : n ≠ 2) :
    2 ≤ OMA.S_oeis_a165659.ratio n ∧ OMA.S_oeis_a165659.ratio n < 3 := by
  have hinv0 : BlkInv 0 [] 0 allPBlks := ⟨rfl, rfl, rfl, fun _ hq => by simp at hq⟩
  have hsb := (skipBlks_inv b 0 [] 0 allPBlks hinv0).1
  dsimp [checkBlockIdx] at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hst1, hrest⟩
  cases hrem : (skipBlks b 0 [] 0 allPBlks).2.2.2 with
  | nil => rw [hrem] at hrest; simp at hrest
  | cons curBlk restBlks =>
    rw [hrem] at hrest hsb
    dsimp only at hrest
    rw [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hlen, hcur⟩
    rcases hsb with ⟨heq, hblen, hsum, hT⟩
    have hc_inv : CurInv lo (skipBlks b 0 [] 0 allPBlks).2.1 [] (skipBlks b 0 [] 0 allPBlks).2.2.1 curBlk restBlks.flatten := by
      refine ⟨?_, ?_, ?_, hT⟩
      · simpa [List.reverse_nil, List.append_nil, List.flatten_cons] using heq
      · simpa [List.reverse_nil, List.append_nil, hst1] using hblen
      · simpa [List.reverse_nil, List.append_nil] using hsum
    rw [hst1] at hcur
    exact checkCurBlk_sound curBlk lo _ [] _ restBlks.flatten hcur hc_inv n hn1 (by omega) h1 h2

private lemma rBlk0 : checkBlockIdx 0 0 50 = true := by decide +kernel
private lemma rBlk1 : checkBlockIdx 1 50 50 = true := by decide +kernel
private lemma rBlk2 : checkBlockIdx 2 100 50 = true := by decide +kernel
private lemma rBlk3 : checkBlockIdx 3 150 50 = true := by decide +kernel
private lemma rBlk4 : checkBlockIdx 4 200 50 = true := by decide +kernel
private lemma rBlk5 : checkBlockIdx 5 250 50 = true := by decide +kernel
private lemma rBlk6 : checkBlockIdx 6 300 50 = true := by decide +kernel
private lemma rBlk7 : checkBlockIdx 7 350 50 = true := by decide +kernel
private lemma rBlk8 : checkBlockIdx 8 400 50 = true := by decide +kernel
private lemma rBlk9 : checkBlockIdx 9 450 50 = true := by decide +kernel
private lemma rBlk10 : checkBlockIdx 10 500 50 = true := by decide +kernel
private lemma rBlk11 : checkBlockIdx 11 550 50 = true := by decide +kernel
private lemma rBlk12 : checkBlockIdx 12 600 50 = true := by decide +kernel
private lemma rBlk13 : checkBlockIdx 13 650 50 = true := by decide +kernel
private lemma rBlk14 : checkBlockIdx 14 700 50 = true := by decide +kernel
private lemma rBlk15 : checkBlockIdx 15 750 50 = true := by decide +kernel
private lemma rBlk16 : checkBlockIdx 16 800 50 = true := by decide +kernel
private lemma rBlk17 : checkBlockIdx 17 850 50 = true := by decide +kernel
private lemma rBlk18 : checkBlockIdx 18 900 50 = true := by decide +kernel
private lemma rBlk19 : checkBlockIdx 19 950 50 = true := by decide +kernel
private lemma rBlk20 : checkBlockIdx 20 1000 50 = true := by decide +kernel
private lemma rBlk21 : checkBlockIdx 21 1050 50 = true := by decide +kernel
private lemma rBlk22 : checkBlockIdx 22 1100 50 = true := by decide +kernel
private lemma rBlk23 : checkBlockIdx 23 1150 50 = true := by decide +kernel
private lemma rBlk24 : checkBlockIdx 24 1200 50 = true := by decide +kernel
private lemma rBlk25 : checkBlockIdx 25 1250 50 = true := by decide +kernel
private lemma rBlk26 : checkBlockIdx 26 1300 50 = true := by decide +kernel
private lemma rBlk27 : checkBlockIdx 27 1350 50 = true := by decide +kernel
private lemma rBlk28 : checkBlockIdx 28 1400 50 = true := by decide +kernel
private lemma rBlk29 : checkBlockIdx 29 1450 50 = true := by decide +kernel
private lemma rBlk30 : checkBlockIdx 30 1500 50 = true := by decide +kernel
private lemma rBlk31 : checkBlockIdx 31 1550 50 = true := by decide +kernel
private lemma rBlk32 : checkBlockIdx 32 1600 50 = true := by decide +kernel
private lemma rBlk33 : checkBlockIdx 33 1650 50 = true := by decide +kernel
private lemma rBlk34 : checkBlockIdx 34 1700 50 = true := by decide +kernel
private lemma rBlk35 : checkBlockIdx 35 1750 50 = true := by decide +kernel
private lemma rBlk36 : checkBlockIdx 36 1800 50 = true := by decide +kernel
private lemma rBlk37 : checkBlockIdx 37 1850 50 = true := by decide +kernel
private lemma rBlk38 : checkBlockIdx 38 1900 50 = true := by decide +kernel
private lemma rBlk39 : checkBlockIdx 39 1950 50 = true := by decide +kernel
private lemma rBlk40 : checkBlockIdx 40 2000 50 = true := by decide +kernel
private lemma rBlk41 : checkBlockIdx 41 2050 50 = true := by decide +kernel
private lemma rBlk42 : checkBlockIdx 42 2100 50 = true := by decide +kernel
private lemma rBlk43 : checkBlockIdx 43 2150 50 = true := by decide +kernel
private lemma rBlk44 : checkBlockIdx 44 2200 50 = true := by decide +kernel
private lemma rBlk45 : checkBlockIdx 45 2250 50 = true := by decide +kernel
private lemma rBlk46 : checkBlockIdx 46 2300 50 = true := by decide +kernel
private lemma rBlk47 : checkBlockIdx 47 2350 50 = true := by decide +kernel
private lemma rBlk48 : checkBlockIdx 48 2400 50 = true := by decide +kernel
private lemma rBlk49 : checkBlockIdx 49 2450 50 = true := by decide +kernel
private lemma rBlk50 : checkBlockIdx 50 2500 50 = true := by decide +kernel
private lemma rBlk51 : checkBlockIdx 51 2550 50 = true := by decide +kernel
private lemma rBlk52 : checkBlockIdx 52 2600 50 = true := by decide +kernel
private lemma rBlk53 : checkBlockIdx 53 2650 50 = true := by decide +kernel
private lemma rBlk54 : checkBlockIdx 54 2700 50 = true := by decide +kernel
private lemma rBlk55 : checkBlockIdx 55 2750 50 = true := by decide +kernel
private lemma rBlk56 : checkBlockIdx 56 2800 50 = true := by decide +kernel
private lemma rBlk57 : checkBlockIdx 57 2850 50 = true := by decide +kernel
private lemma rBlk58 : checkBlockIdx 58 2900 50 = true := by decide +kernel
private lemma rBlk59 : checkBlockIdx 59 2950 50 = true := by decide +kernel
private lemma rBlk60 : checkBlockIdx 60 3000 1 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a165659_R1.H1 := by
  intro n hn1 hn3000 hn2
  by_cases h_1500 : n < 1500
  · by_cases h_750 : n < 750
    · by_cases h_350 : n < 350
      · by_cases h_150 : n < 150
        · by_cases h_50 : n < 50
          · exact checkBlockIdx_sound rBlk0 (by omega) (by omega) hn1 hn2
          · by_cases h_100 : n < 100
            · exact checkBlockIdx_sound rBlk1 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk2 (by omega) (by omega) hn1 hn2
        · by_cases h_250 : n < 250
          · by_cases h_200 : n < 200
            · exact checkBlockIdx_sound rBlk3 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk4 (by omega) (by omega) hn1 hn2
          · by_cases h_300 : n < 300
            · exact checkBlockIdx_sound rBlk5 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk6 (by omega) (by omega) hn1 hn2
      · by_cases h_550 : n < 550
        · by_cases h_450 : n < 450
          · by_cases h_400 : n < 400
            · exact checkBlockIdx_sound rBlk7 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk8 (by omega) (by omega) hn1 hn2
          · by_cases h_500 : n < 500
            · exact checkBlockIdx_sound rBlk9 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk10 (by omega) (by omega) hn1 hn2
        · by_cases h_650 : n < 650
          · by_cases h_600 : n < 600
            · exact checkBlockIdx_sound rBlk11 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk12 (by omega) (by omega) hn1 hn2
          · by_cases h_700 : n < 700
            · exact checkBlockIdx_sound rBlk13 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk14 (by omega) (by omega) hn1 hn2
    · by_cases h_1100 : n < 1100
      · by_cases h_900 : n < 900
        · by_cases h_800 : n < 800
          · exact checkBlockIdx_sound rBlk15 (by omega) (by omega) hn1 hn2
          · by_cases h_850 : n < 850
            · exact checkBlockIdx_sound rBlk16 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk17 (by omega) (by omega) hn1 hn2
        · by_cases h_1000 : n < 1000
          · by_cases h_950 : n < 950
            · exact checkBlockIdx_sound rBlk18 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk19 (by omega) (by omega) hn1 hn2
          · by_cases h_1050 : n < 1050
            · exact checkBlockIdx_sound rBlk20 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk21 (by omega) (by omega) hn1 hn2
      · by_cases h_1300 : n < 1300
        · by_cases h_1200 : n < 1200
          · by_cases h_1150 : n < 1150
            · exact checkBlockIdx_sound rBlk22 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk23 (by omega) (by omega) hn1 hn2
          · by_cases h_1250 : n < 1250
            · exact checkBlockIdx_sound rBlk24 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk25 (by omega) (by omega) hn1 hn2
        · by_cases h_1400 : n < 1400
          · by_cases h_1350 : n < 1350
            · exact checkBlockIdx_sound rBlk26 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk27 (by omega) (by omega) hn1 hn2
          · by_cases h_1450 : n < 1450
            · exact checkBlockIdx_sound rBlk28 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk29 (by omega) (by omega) hn1 hn2
  · by_cases h_2250 : n < 2250
    · by_cases h_1850 : n < 1850
      · by_cases h_1650 : n < 1650
        · by_cases h_1550 : n < 1550
          · exact checkBlockIdx_sound rBlk30 (by omega) (by omega) hn1 hn2
          · by_cases h_1600 : n < 1600
            · exact checkBlockIdx_sound rBlk31 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk32 (by omega) (by omega) hn1 hn2
        · by_cases h_1750 : n < 1750
          · by_cases h_1700 : n < 1700
            · exact checkBlockIdx_sound rBlk33 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk34 (by omega) (by omega) hn1 hn2
          · by_cases h_1800 : n < 1800
            · exact checkBlockIdx_sound rBlk35 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk36 (by omega) (by omega) hn1 hn2
      · by_cases h_2050 : n < 2050
        · by_cases h_1950 : n < 1950
          · by_cases h_1900 : n < 1900
            · exact checkBlockIdx_sound rBlk37 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk38 (by omega) (by omega) hn1 hn2
          · by_cases h_2000 : n < 2000
            · exact checkBlockIdx_sound rBlk39 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk40 (by omega) (by omega) hn1 hn2
        · by_cases h_2150 : n < 2150
          · by_cases h_2100 : n < 2100
            · exact checkBlockIdx_sound rBlk41 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk42 (by omega) (by omega) hn1 hn2
          · by_cases h_2200 : n < 2200
            · exact checkBlockIdx_sound rBlk43 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk44 (by omega) (by omega) hn1 hn2
    · by_cases h_2650 : n < 2650
      · by_cases h_2450 : n < 2450
        · by_cases h_2350 : n < 2350
          · by_cases h_2300 : n < 2300
            · exact checkBlockIdx_sound rBlk45 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk46 (by omega) (by omega) hn1 hn2
          · by_cases h_2400 : n < 2400
            · exact checkBlockIdx_sound rBlk47 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk48 (by omega) (by omega) hn1 hn2
        · by_cases h_2550 : n < 2550
          · by_cases h_2500 : n < 2500
            · exact checkBlockIdx_sound rBlk49 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk50 (by omega) (by omega) hn1 hn2
          · by_cases h_2600 : n < 2600
            · exact checkBlockIdx_sound rBlk51 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk52 (by omega) (by omega) hn1 hn2
      · by_cases h_2850 : n < 2850
        · by_cases h_2750 : n < 2750
          · by_cases h_2700 : n < 2700
            · exact checkBlockIdx_sound rBlk53 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk54 (by omega) (by omega) hn1 hn2
          · by_cases h_2800 : n < 2800
            · exact checkBlockIdx_sound rBlk55 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk56 (by omega) (by omega) hn1 hn2
        · by_cases h_2950 : n < 2950
          · by_cases h_2900 : n < 2900
            · exact checkBlockIdx_sound rBlk57 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk58 (by omega) (by omega) hn1 hn2
          · by_cases h_3000 : n < 3000
            · exact checkBlockIdx_sound rBlk59 (by omega) (by omega) hn1 hn2
            · exact checkBlockIdx_sound rBlk60 (by omega) (by omega) hn1 hn2
