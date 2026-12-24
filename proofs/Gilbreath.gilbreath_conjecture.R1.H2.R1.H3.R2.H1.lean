import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R2
import Mathlib

open Gilbreath

namespace S245Gilb

def isP (n : ℕ) : Bool :=
  2 ≤ n && (List.range 80).all (fun m => m < 2 || n < m * m || n % m != 0)

lemma isP_sound (n : ℕ) (hn : n < 6400) : isP n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hlt : n.minFac < 80 := by nlinarith
    have hd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall _ hlt with (h | h) | h
    · first | omega | (simp at h; omega)
    · first | nlinarith | (simp at h; nlinarith)
    · exact h hd
  · intro hp
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · left; left; simpa using h1
    by_cases h2 : n < m * m
    · left; right; simpa using h2
    right
    intro hmod
    have hd : m ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd m hd with h | h
    · omega
    · subst h; nlinarith

def gapOK (p q : ℕ) : Bool :=
  isP q && p < q && (List.range (q - p - 1)).all (fun k => !isP (p + 1 + k))

def chainOK : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (b < 6400 && gapOK a b) && chainOK (b :: t)

lemma nth_next (j p q : ℕ) (h : Nat.nth Nat.Prime j = p) (hpq : p < q) (hq : q.Prime)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) : Nat.nth Nat.Prime (j + 1) = q := by
  have hc : Nat.count Nat.Prime p = j := by
    rw [← h]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j
  have hpp : p.Prime := by rw [← h]; exact Nat.prime_nth_prime j
  have key : ∀ k, p + 1 + k ≤ q → Nat.count Nat.Prime (p + 1 + k) = j + 1 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.add_zero, Nat.count_succ, hc, if_pos hpp]
    | succ k ih =>
      intro hk
      rw [show p + 1 + (k + 1) = (p + 1 + k) + 1 by omega, Nat.count_succ, ih (by omega),
        if_neg (hgap _ (by omega) (by omega))]
  have hcq : Nat.count Nat.Prime q = j + 1 := by
    have := key (q - p - 1) (by omega)
    rwa [show p + 1 + (q - p - 1) = q by omega] at this
  rw [← hcq]; exact Nat.nth_count hq

lemma chain_sound : ∀ (l : List ℕ) (a j : ℕ), chainOK (a :: l) = true →
    Nat.nth Nat.Prime j = a → ∀ i, i < l.length + 1 → Nat.nth Nat.Prime (j + i) = (a :: l).getD i 0
  | [], a, j, _, h, i, hi => by
    have : i = 0 := by simp at hi; omega
    subst this; simpa using h
  | b :: t, a, j, hc, h, i, hi => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hb, hg⟩, hrest⟩ := hc
    simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hg
    obtain ⟨⟨hqb, hab⟩, hgap⟩ := hg
    have hnext : Nat.nth Nat.Prime (j + 1) = b := by
      refine nth_next j a b h hab ((isP_sound b hb).1 hqb) ?_
      intro m hm1 hm2 hmp
      have := hgap (m - a - 1) (by omega)
      rw [show a + 1 + (m - a - 1) = m by omega] at this
      have hm6 : m < 6400 := by omega
      rw [(isP_sound m hm6).2 hmp] at this
      exact Bool.noConfusion this
    rcases i with _ | i
    · simpa using h
    · have := chain_sound t b (j + 1) hrest hnext i (by simp at hi; omega)
      rw [show j + (i + 1) = j + 1 + i by omega, this]
      simp

def adist (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

def D (l : List ℕ) : List ℕ := List.zipWith adist l l.tail

lemma D_length (l : List ℕ) : (D l).length = l.length - 1 := by
  simp [D]

lemma D_getD (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length) :
    (D l).getD j 0 = Int.natAbs ((l.getD (j + 1) 0 : ℤ) - l.getD j 0) := by
  have hj' : j < (D l).length := by rw [D_length]; omega
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  simp only [D, List.getElem_zipWith, List.getElem_tail, adist]
  split_ifs <;> omega

lemma iter_length (l : List ℕ) (s : ℕ) : (D^[s] l).length = l.length - s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', D_length, ih]; omega

lemma rows (l : List ℕ) (h0 : ∀ j < l.length, d 0 j = l.getD j 0) :
    ∀ s j, j + s < l.length → d s j = (D^[s] l).getD j 0 := by
  intro s
  induction s with
  | zero => intro j hj; simpa using h0 j (by omega)
  | succ s ih =>
    intro j hj
    rw [Function.iterate_succ_apply', D_getD _ _ (by rw [iter_length]; omega),
      ← ih j (by omega), ← ih (j + 1) (by omega)]
    rfl

def chk : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, l => decide (l.getD 2 0 ≤ 4) && chk n (D l)

lemma chk_sound : ∀ (n : ℕ) (l : List ℕ), chk n l = true → ∀ i < n, (D^[i] l).getD 2 0 ≤ 4
  | 0, _, _, i, hi => by omega
  | n + 1, l, h, i, hi => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · rw [Function.iterate_succ_apply]
      exact chk_sound n (D l) h.2 i (by omega)

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233]

lemma hlen : P.length = 696 := by decide +kernel

lemma hchain : chainOK (2 :: P.tail) = true := by decide +kernel

lemma hP : P = 2 :: P.tail := by decide +kernel

lemma h0 : ∀ j < P.length, d 0 j = P.getD j 0 := by
  intro j hj
  have hlt : j < P.tail.length + 1 := by
    have := List.length_tail (l := P)
    rw [hlen] at this hj; omega
  have := chain_sound P.tail 2 0 hchain Nat.nth_prime_zero_eq_two j hlt
  rw [Nat.zero_add, ← hP] at this
  exact this

lemma hchk : chk 193 (D^[500] P) = true := by decide +kernel

end S245Gilb

open S245Gilb in
theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R2.H1 := by
  intro i h1 h2
  have hl := hlen
  rw [rows P h0 i 2 (by omega)]
  have := chk_sound 193 _ hchk (i - 500) (by omega)
  rwa [← Function.iterate_add_apply, show i - 500 + 500 = i by omega] at this
