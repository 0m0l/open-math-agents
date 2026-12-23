import OMAReductions.R_oeis_a102084_R1_H2_R1

-- Kernel prime-sieve toolkit (namespace KT) copied from proofs/OeisA130911.conjecture.R1.H1.lean, lines 24-433.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/OeisA130911.conjecture.R1.H1.lean#L24-L433 (via LTS Wiki)
namespace KT

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

/- ## Fast verified popcount: about `3 * w` big-`Nat` operations for any size.
For each residue `r < w`, `(x >>> r) &&& R` keeps one bit per `w`-bit field (`R` has a 1 at the
bottom of each field), and a number whose base-`2 ^ w` digits are 0/1 is congruent to its digit
sum modulo `2 ^ w - 1`. So one `%` counts the set bits at positions `≡ r mod w`. -/

end KT

/-! Segmented version of the KT sieve: each segment `[a, a + S)` is sieved with small
numbers (`S` bits), so that every segment is a separate kernel check. -/
namespace SegPi

open KT

def first (a p : ℕ) : ℕ := max (p * p) ((a + p - 1) / p * p)

theorem first_spec (a p : ℕ) (hp : 0 < p) :
    p ∣ first a p ∧ a ≤ first a p ∧ p * p ≤ first a p ∧
      ∀ m, p ∣ m → a ≤ m → p * p ≤ m → first a p ≤ m := by
  have hd := Nat.div_add_mod (a + p - 1) p
  have hr := Nat.mod_lt (a + p - 1) hp
  set c := (a + p - 1) / p
  set r := (a + p - 1) % p
  have hcp : c * p = p * c := Nat.mul_comm _ _
  refine ⟨?_, ?_, le_max_left _ _, ?_⟩
  · rcases le_total (p * p) (c * p) with h | h
    · rw [first, max_eq_right h]; exact Dvd.intro_left _ rfl
    · rw [first, max_eq_left h]; exact Dvd.intro _ rfl
  · have : a ≤ c * p := by rw [hcp]; omega
    exact le_trans this (le_max_right (p * p) (c * p))
  · intro m hm ham hpm
    obtain ⟨k, rfl⟩ := hm
    apply max_le hpm
    have : c ≤ k := by
      by_contra hck
      push_neg at hck
      have : p * (k + 1) ≤ p * c := Nat.mul_le_mul_left p hck
      rw [Nat.mul_succ] at this
      omega
    rw [hcp]; exact Nat.mul_le_mul_left p this

def smask (a S p : ℕ) : ℕ := if S ≤ first a p - a then 0 else dbl p (pj S p) <<< (first a p - a)

theorem smask_testBit (a S p i : ℕ) (hp : 0 < p) (hS : S ≤ p * 2 ^ pj S p) (hi : i < S) :
    (smask a S p).testBit i = decide (p ∣ a + i ∧ p * p ≤ a + i) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := first_spec a p hp
  unfold smask
  split_ifs with hbig
  · rw [Nat.zero_testBit]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega
  rw [Nat.testBit_shiftLeft, dbl_testBit p hp]
  by_cases hs : first a p - a ≤ i
  · have e : a + i = first a p + (i - (first a p - a)) := by omega
    have hiff : p ∣ a + i ↔ p ∣ i - (first a p - a) := by
      rw [e]; exact (Nat.dvd_add_right hf1)
    simp only [ge_iff_le, hs, decide_true, Bool.true_and]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨hiff.2 h1, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨hiff.1 h1, by omega⟩
  · have hs' : ¬ (i ≥ first a p - a) := by omega
    simp only [hs', decide_false, Bool.false_and]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega

def cmS (a S : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => smask a S p ||| cmS a S L

def segOK (S : ℕ) (L : List ℕ) : Bool :=
  L.all (fun p => decide (2 ≤ p) && decide (S ≤ p * 2 ^ pj S p))

theorem cmS_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S) :
    (cmS a S L).testBit i = decide (∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  induction L with
  | nil => simp [cmS]
  | cons p L ih =>
    simp only [segOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h2, hS⟩, hL⟩ := hL
    rw [cmS, Nat.testBit_or, smask_testBit a S p i (by omega) hS hi, ih hL]
    simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or]

def low (a : ℕ) : ℕ := if a = 0 then 2 ^ 2 - 1 else 0

def segBits (a S : ℕ) (L : List ℕ) : ℕ := (2 ^ S - 1) ^^^ ((cmS a S L ||| low a) &&& (2 ^ S - 1))

theorem segBits_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S)
    (ha : a = 0 ∨ 2 ≤ a) :
    (segBits a S L).testBit i = decide (2 ≤ a + i ∧ ¬ ∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  rw [segBits, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    cmS_testBit a S i L hL hi]
  have hlow : (low a).testBit i = decide (a = 0 ∧ i < 2) := by
    unfold low
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one]; simp [h]
    · simp [h]
  rw [hlow]
  have h2 : (2 ≤ a + i) ↔ ¬ (a = 0 ∧ i < 2) := by omega
  simp only [hi, decide_true, Bool.and_true, Bool.true_xor]
  have key : ∀ (X Y : Prop) [Decidable X] [Decidable Y], (2 ≤ a + i ↔ ¬Y) →
      (!(decide X || decide Y)) = decide (2 ≤ a + i ∧ ¬X) := by
    intro X Y _ _ h
    by_cases hX : X <;> by_cases hY : Y <;> simp [hX, hY, h]
  exact key _ _ h2

theorem prime_iff (L : List ℕ) (B n : ℕ) (hL2 : ∀ p ∈ L, 2 ≤ p)
    (hLc : ∀ p, p.Prime → p ≤ B → p ∈ L) (hn : n < (B + 1) ^ 2) :
    n.Prime ↔ (2 ≤ n ∧ ¬ ∃ p ∈ L, p ∣ n ∧ p * p ≤ n) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨p, hpL, hpd, hpp⟩
    have := hL2 p hpL
    rcases hp.eq_one_or_self_of_dvd p hpd with h | h
    · omega
    · subst h; nlinarith
  · rintro ⟨h2, hno⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hqB : n.minFac ≤ B := by
      by_contra h
      push_neg at h
      have : (B + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact hno ⟨n.minFac, hLc _ hq hqB, Nat.minFac_dvd n, by nlinarith⟩

/-- The list `L` is complete for the primes up to `B`, certified by one small segment. -/
def listOK (S0 B : ℕ) (L : List ℕ) : Bool :=
  segOK S0 L && decide (B < S0) &&
    ((List.range (B + 1)).filter (fun d => (segBits 0 S0 L).testBit d) == L)

theorem listOK_spec (S0 B : ℕ) (L : List ℕ) (h : listOK S0 B L = true) :
    (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L := by
  simp only [listOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hok, hB⟩, heq⟩ := h
  have hL2 : ∀ p ∈ L, 2 ≤ p := by
    intro p hp
    simp only [segOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (hok p hp).1
  refine ⟨hL2, fun p hp hpB => ?_⟩
  rw [← heq, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [segBits_testBit 0 S0 p L hok (by omega) (Or.inl rfl)]
  simp only [zero_add, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rintro ⟨q, hqL, hqd, hqq⟩
  have := hL2 q hqL
  rcases hp.eq_one_or_self_of_dvd q hqd with h | h
  · omega
  · subst h; nlinarith [hp.two_le]

end SegPi


namespace GB

open SegPi

def orShift (M D : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: Ps => (M >>> (D - p)) ||| orShift M D Ps

theorem orShift_testBit (M D j : ℕ) (Ps : List ℕ) :
    (orShift M D Ps).testBit j = decide (∃ p ∈ Ps, M.testBit (j + (D - p)) = true) := by
  induction Ps with
  | nil => simp [orShift]
  | cons p Ps ih =>
    rw [orShift, Nat.testBit_or, ih, Nat.testBit_shiftRight]
    by_cases h : M.testBit (D - p + j) = true <;> simp [h, Nat.add_comm]

def emask : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + 4 * emask h

theorem emask_eq (h : ℕ) : emask h * 3 + 1 = 4 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [emask, pow_succ]; omega

theorem emask_eq' (h : ℕ) : emask h = (4 ^ h - 1) / 3 := by
  have := emask_eq h; omega

theorem emask_testBit (h : ℕ) : ∀ j, (emask h).testBit j = decide (j % 2 = 0 ∧ j < 2 * h) := by
  induction h with
  | zero => intro j; simp [emask]
  | succ h ih =>
    intro j
    rw [emask]
    rcases j with _ | _ | j
    · have : (1 + 4 * emask h) % 2 = 1 := by omega
      simp [Nat.testBit_zero, this]
    · have : (1 + 4 * emask h) / 2 % 2 = 0 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, this]
    · have e : (1 + 4 * emask h) / 2 / 2 = emask h := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e, ih j]
      simp only [decide_eq_decide]
      omega

def gbChk (A D S : ℕ) (Ps L : List ℕ) : Bool :=
  ((4 ^ (S / 2) - 1) / 3 &&&
    ((2 ^ S - 1) ^^^ (orShift (segBits (A - D) (S + D) L) D Ps &&& (2 ^ S - 1)))) == 0

theorem gb_seg (A D S B : ℕ) (Ps L : List ℕ)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hok : segOK (S + D) L = true) (hA : D + 2 ≤ A) (hAe : A % 2 = 0) (hSe : S % 2 = 0)
    (hB : A + S ≤ (B + 1) ^ 2) (hPs : ∀ p ∈ Ps, p ≤ D)
    (hchk : gbChk A D S Ps L = true) :
    ∀ e, A ≤ e → e < A + S → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := by
  intro e he1 he2 he3
  have hj : e - A < S := by omega
  set j := e - A with hjdef
  have hc := congrArg (fun z => z.testBit j) (beq_iff_eq.1 hchk)
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj, decide_true,
    Nat.zero_testBit] at hc
  rw [← emask_eq', emask_testBit] at hc
  have hje : j % 2 = 0 ∧ j < 2 * (S / 2) := by omega
  rw [decide_eq_true hje] at hc
  cases hb : (orShift (segBits (A - D) (S + D) L) D Ps).testBit j with
  | false => rw [hb] at hc; simp at hc
  | true =>
  rw [orShift_testBit, decide_eq_true_eq] at hb
  obtain ⟨p, hp, hbit⟩ := hb
  refine ⟨p, hp, ?_⟩
  have hpD := hPs p hp
  have hi : j + (D - p) < S + D := by omega
  rw [segBits_testBit (A - D) (S + D) _ L hok hi (Or.inr (by omega)), decide_eq_true_eq] at hbit
  have e2 : A - D + (j + (D - p)) = e - p := by omega
  rw [e2] at hbit
  exact (prime_iff L B (e - p) hlist.1 hlist.2 (by omega)).2 hbit

end GB

namespace GBF

open SegPi GB

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]

def Ps : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829]

theorem lok : listOK 4128 4096 L = true := by decide +kernel

theorem hl : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ 4096 → p ∈ L := listOK_spec _ _ _ lok

theorem hok260142 : segOK 260972 L = true := by decide +kernel

theorem hok262144 : segOK 262974 L = true := by decide +kernel

theorem hPsD : ∀ p ∈ Ps, p ≤ 830 := by
  have : Ps.all (fun p => decide (p ≤ 830)) = true := by decide +kernel
  simpa using this

theorem hPs : ∀ p ∈ Ps, p.Prime := by
  intro p hp
  simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 0 in
theorem all : ∀ e, 2004 ≤ e → e < 16777218 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := by
  have h0 : ∀ e, 2004 ≤ e → e < 2004 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e h1 h2 _ => absurd h2 (by omega)
  have h1 : ∀ e, 2004 ≤ e → e < 264148 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 2004 then h0 e a1 hlt a3 else
    gb_seg 2004 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h2 : ∀ e, 2004 ≤ e → e < 526292 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 264148 then h1 e a1 hlt a3 else
    gb_seg 264148 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h3 : ∀ e, 2004 ≤ e → e < 788436 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 526292 then h2 e a1 hlt a3 else
    gb_seg 526292 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h4 : ∀ e, 2004 ≤ e → e < 1050580 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 788436 then h3 e a1 hlt a3 else
    gb_seg 788436 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h5 : ∀ e, 2004 ≤ e → e < 1312724 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 1050580 then h4 e a1 hlt a3 else
    gb_seg 1050580 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h6 : ∀ e, 2004 ≤ e → e < 1574868 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 1312724 then h5 e a1 hlt a3 else
    gb_seg 1312724 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h7 : ∀ e, 2004 ≤ e → e < 1837012 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 1574868 then h6 e a1 hlt a3 else
    gb_seg 1574868 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h8 : ∀ e, 2004 ≤ e → e < 2099156 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 1837012 then h7 e a1 hlt a3 else
    gb_seg 1837012 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h9 : ∀ e, 2004 ≤ e → e < 2361300 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 2099156 then h8 e a1 hlt a3 else
    gb_seg 2099156 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h10 : ∀ e, 2004 ≤ e → e < 2623444 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 2361300 then h9 e a1 hlt a3 else
    gb_seg 2361300 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h11 : ∀ e, 2004 ≤ e → e < 2885588 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 2623444 then h10 e a1 hlt a3 else
    gb_seg 2623444 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h12 : ∀ e, 2004 ≤ e → e < 3147732 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 2885588 then h11 e a1 hlt a3 else
    gb_seg 2885588 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h13 : ∀ e, 2004 ≤ e → e < 3409876 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 3147732 then h12 e a1 hlt a3 else
    gb_seg 3147732 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h14 : ∀ e, 2004 ≤ e → e < 3672020 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 3409876 then h13 e a1 hlt a3 else
    gb_seg 3409876 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h15 : ∀ e, 2004 ≤ e → e < 3934164 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 3672020 then h14 e a1 hlt a3 else
    gb_seg 3672020 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h16 : ∀ e, 2004 ≤ e → e < 4196308 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 3934164 then h15 e a1 hlt a3 else
    gb_seg 3934164 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h17 : ∀ e, 2004 ≤ e → e < 4458452 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 4196308 then h16 e a1 hlt a3 else
    gb_seg 4196308 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h18 : ∀ e, 2004 ≤ e → e < 4720596 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 4458452 then h17 e a1 hlt a3 else
    gb_seg 4458452 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h19 : ∀ e, 2004 ≤ e → e < 4982740 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 4720596 then h18 e a1 hlt a3 else
    gb_seg 4720596 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h20 : ∀ e, 2004 ≤ e → e < 5244884 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 4982740 then h19 e a1 hlt a3 else
    gb_seg 4982740 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h21 : ∀ e, 2004 ≤ e → e < 5507028 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 5244884 then h20 e a1 hlt a3 else
    gb_seg 5244884 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h22 : ∀ e, 2004 ≤ e → e < 5769172 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 5507028 then h21 e a1 hlt a3 else
    gb_seg 5507028 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h23 : ∀ e, 2004 ≤ e → e < 6031316 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 5769172 then h22 e a1 hlt a3 else
    gb_seg 5769172 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h24 : ∀ e, 2004 ≤ e → e < 6293460 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 6031316 then h23 e a1 hlt a3 else
    gb_seg 6031316 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h25 : ∀ e, 2004 ≤ e → e < 6555604 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 6293460 then h24 e a1 hlt a3 else
    gb_seg 6293460 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h26 : ∀ e, 2004 ≤ e → e < 6817748 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 6555604 then h25 e a1 hlt a3 else
    gb_seg 6555604 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h27 : ∀ e, 2004 ≤ e → e < 7079892 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 6817748 then h26 e a1 hlt a3 else
    gb_seg 6817748 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h28 : ∀ e, 2004 ≤ e → e < 7342036 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 7079892 then h27 e a1 hlt a3 else
    gb_seg 7079892 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h29 : ∀ e, 2004 ≤ e → e < 7604180 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 7342036 then h28 e a1 hlt a3 else
    gb_seg 7342036 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h30 : ∀ e, 2004 ≤ e → e < 7866324 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 7604180 then h29 e a1 hlt a3 else
    gb_seg 7604180 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h31 : ∀ e, 2004 ≤ e → e < 8128468 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 7866324 then h30 e a1 hlt a3 else
    gb_seg 7866324 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h32 : ∀ e, 2004 ≤ e → e < 8390612 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 8128468 then h31 e a1 hlt a3 else
    gb_seg 8128468 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h33 : ∀ e, 2004 ≤ e → e < 8652756 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 8390612 then h32 e a1 hlt a3 else
    gb_seg 8390612 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h34 : ∀ e, 2004 ≤ e → e < 8914900 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 8652756 then h33 e a1 hlt a3 else
    gb_seg 8652756 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h35 : ∀ e, 2004 ≤ e → e < 9177044 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 8914900 then h34 e a1 hlt a3 else
    gb_seg 8914900 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h36 : ∀ e, 2004 ≤ e → e < 9439188 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 9177044 then h35 e a1 hlt a3 else
    gb_seg 9177044 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h37 : ∀ e, 2004 ≤ e → e < 9701332 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 9439188 then h36 e a1 hlt a3 else
    gb_seg 9439188 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h38 : ∀ e, 2004 ≤ e → e < 9963476 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 9701332 then h37 e a1 hlt a3 else
    gb_seg 9701332 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h39 : ∀ e, 2004 ≤ e → e < 10225620 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 9963476 then h38 e a1 hlt a3 else
    gb_seg 9963476 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h40 : ∀ e, 2004 ≤ e → e < 10487764 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 10225620 then h39 e a1 hlt a3 else
    gb_seg 10225620 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h41 : ∀ e, 2004 ≤ e → e < 10749908 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 10487764 then h40 e a1 hlt a3 else
    gb_seg 10487764 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h42 : ∀ e, 2004 ≤ e → e < 11012052 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 10749908 then h41 e a1 hlt a3 else
    gb_seg 10749908 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h43 : ∀ e, 2004 ≤ e → e < 11274196 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 11012052 then h42 e a1 hlt a3 else
    gb_seg 11012052 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h44 : ∀ e, 2004 ≤ e → e < 11536340 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 11274196 then h43 e a1 hlt a3 else
    gb_seg 11274196 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h45 : ∀ e, 2004 ≤ e → e < 11798484 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 11536340 then h44 e a1 hlt a3 else
    gb_seg 11536340 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h46 : ∀ e, 2004 ≤ e → e < 12060628 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 11798484 then h45 e a1 hlt a3 else
    gb_seg 11798484 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h47 : ∀ e, 2004 ≤ e → e < 12322772 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 12060628 then h46 e a1 hlt a3 else
    gb_seg 12060628 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h48 : ∀ e, 2004 ≤ e → e < 12584916 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 12322772 then h47 e a1 hlt a3 else
    gb_seg 12322772 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h49 : ∀ e, 2004 ≤ e → e < 12847060 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 12584916 then h48 e a1 hlt a3 else
    gb_seg 12584916 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h50 : ∀ e, 2004 ≤ e → e < 13109204 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 12847060 then h49 e a1 hlt a3 else
    gb_seg 12847060 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h51 : ∀ e, 2004 ≤ e → e < 13371348 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 13109204 then h50 e a1 hlt a3 else
    gb_seg 13109204 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h52 : ∀ e, 2004 ≤ e → e < 13633492 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 13371348 then h51 e a1 hlt a3 else
    gb_seg 13371348 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h53 : ∀ e, 2004 ≤ e → e < 13895636 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 13633492 then h52 e a1 hlt a3 else
    gb_seg 13633492 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h54 : ∀ e, 2004 ≤ e → e < 14157780 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 13895636 then h53 e a1 hlt a3 else
    gb_seg 13895636 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h55 : ∀ e, 2004 ≤ e → e < 14419924 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 14157780 then h54 e a1 hlt a3 else
    gb_seg 14157780 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h56 : ∀ e, 2004 ≤ e → e < 14682068 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 14419924 then h55 e a1 hlt a3 else
    gb_seg 14419924 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h57 : ∀ e, 2004 ≤ e → e < 14944212 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 14682068 then h56 e a1 hlt a3 else
    gb_seg 14682068 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h58 : ∀ e, 2004 ≤ e → e < 15206356 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 14944212 then h57 e a1 hlt a3 else
    gb_seg 14944212 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h59 : ∀ e, 2004 ≤ e → e < 15468500 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 15206356 then h58 e a1 hlt a3 else
    gb_seg 15206356 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h60 : ∀ e, 2004 ≤ e → e < 15730644 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 15468500 then h59 e a1 hlt a3 else
    gb_seg 15468500 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h61 : ∀ e, 2004 ≤ e → e < 15992788 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 15730644 then h60 e a1 hlt a3 else
    gb_seg 15730644 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h62 : ∀ e, 2004 ≤ e → e < 16254932 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 15992788 then h61 e a1 hlt a3 else
    gb_seg 15992788 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h63 : ∀ e, 2004 ≤ e → e < 16517076 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 16254932 then h62 e a1 hlt a3 else
    gb_seg 16254932 830 262144 4096 Ps L hl hok262144 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  have h64 : ∀ e, 2004 ≤ e → e < 16777218 → e % 2 = 0 → ∃ p ∈ Ps, (e - p).Prime := fun e a1 a2 a3 =>
    if hlt : e < 16517076 then h63 e a1 hlt a3 else
    gb_seg 16517076 830 260142 4096 Ps L hl hok260142 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPsD (by decide +kernel) e (by omega) a2 a3
  exact h64

end GBF

theorem OMA.solution : OMA.R_oeis_a102084_R1_H2_R1.H1 := by
  intro n h1 h2
  obtain ⟨p, hp, hpr⟩ := GBF.all (2 * n) (by omega) (by omega) (by omega)
  have hpp := GBF.hPs p hp
  have hpD := GBF.hPsD p hp
  exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hpp, hpr⟩⟩

