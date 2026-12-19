import OMAReductions.R_oeis_a233183_R1
import Mathlib

/-! For each `3 ≤ n ≤ 1000` the table `a233183_ks` gives a `k` (all `k ≤ 32`), with `m = n - k`.
`Nat.nth Nat.Prime (m - 1)` is read from the list `a233183_P` of the first 999 primes, which one
kernel sweep over `j ≤ 7907` checks against `Nat.count` (`Nat.nth_count`). `choose (2k) k` is
computed from factorials. The value `choose (2k) k + nth Prime (m - 1)` is shown prime by trial
division when it is small, and otherwise by a chain of Lucas certificates (`lucas_primality`,
46 certificates up to `1832624140942595543`; the factors of each `p - 1` are themselves small or
certified earlier in the chain). Modular powers use repeated squaring (`a233183_pm`). -/

/-- `a233183_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a233183_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a233183_trial p fuel (d + 1))

theorem a233183_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a233183_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a233183_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a233183_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test by trial division, agreeing with `Nat.Prime`. -/
def a233183_isPrime (p : ℕ) : Bool := 2 ≤ p && a233183_trial p p 2

theorem a233183_isPrime_iff (p : ℕ) : a233183_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a233183_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a233183_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

theorem a233183_isPrime_false (p : ℕ) (h : ¬ p.Prime) : a233183_isPrime p = false := by
  cases hb : a233183_isPrime p
  · rfl
  · exact absurd ((a233183_isPrime_iff p).mp hb) h

/-! ### The primes `nth Nat.Prime i` for `i < 999` -/

/-- Walk `j` upwards with `c` = the number of primes below `j`; each prime met must be the
next entry of the list. -/
def a233183_sweep : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | f + 1, j, c, p :: t =>
    if a233183_isPrime j = true then p == j && a233183_sweep f (j + 1) (c + 1) t
    else a233183_sweep f (j + 1) c (p :: t)

theorem a233183_sweep_sound : ∀ f j (L : List ℕ),
    a233183_sweep f j (Nat.count Nat.Prime j) L = true →
      ∀ i, i < L.length → Nat.nth Nat.Prime (Nat.count Nat.Prime j + i) = L.getD i 0 := by
  intro f
  induction f with
  | zero =>
    intro j L h i hi
    cases L with
    | nil => simp at hi
    | cons p t => simp [a233183_sweep] at h
  | succ f ih =>
    intro j L h i hi
    cases L with
    | nil => simp at hi
    | cons p t =>
      by_cases hp : j.Prime
      · have hb := (a233183_isPrime_iff j).mpr hp
        simp only [a233183_sweep, hb, if_true, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h2⟩ := h
        have hc : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
          rw [Nat.count_succ, if_pos hp]
        rcases i with _ | i
        · simpa using Nat.nth_count hp
        · rw [← hc] at h2
          have := ih (p + 1) t h2 i (by simpa using hi)
          rw [hc] at this
          rw [show Nat.count Nat.Prime p + (i + 1) = Nat.count Nat.Prime p + 1 + i by omega, this]
          simp
      · have hb := a233183_isPrime_false j hp
        simp only [a233183_sweep, hb, Bool.false_eq_true, if_false] at h
        have hc : Nat.count Nat.Prime (j + 1) = Nat.count Nat.Prime j := by
          rw [Nat.count_succ, if_neg hp, Nat.add_zero]
        rw [← hc] at h
        have := ih (j + 1) (p :: t) h i hi
        rwa [hc] at this

/-! ### Fast modular powers and Lucas certificates -/

/-- `b ^ e % m` by repeated squaring, with fuel `f` (enough when `e < 2 ^ f`). -/
def a233183_pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else (if e % 2 = 1 then b else 1) * a233183_pm m f (b * b % m) (e / 2) % m

theorem a233183_pm_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → a233183_pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [a233183_pm]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0
      simp [a233183_pm]
    · simp only [a233183_pm, if_neg h0]
      rw [ih (b * b % m) (e / 2) (by rw [pow_succ] at he; omega)]
      have he2 : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [he2, ← Nat.pow_mod, Nat.mul_mod_mod]
      congr 2
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

/-- `∏ q ^ e` over a list of pairs `(q, e)`. -/
def a233183_prod : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: t => q ^ e * a233183_prod t

theorem a233183_prod_factor : ∀ (L : List (ℕ × ℕ)) (r : ℕ), r.Prime →
    (∀ x ∈ L, x.1.Prime) → r ∣ a233183_prod L → ∃ x ∈ L, x.1 = r := by
  intro L
  induction L with
  | nil =>
    intro r hr _ h
    simp only [a233183_prod, Nat.dvd_one] at h
    exact absurd h hr.one_lt.ne'
  | cons x t ih =>
    intro r hr hL h
    obtain ⟨q, e⟩ := x
    simp only [a233183_prod] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
    · have hq : q.Prime := hL (q, e) (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h1)
      exact ⟨(q, e), List.mem_cons_self .., this.symm⟩
    · obtain ⟨y, hy, hy2⟩ := ih r hr (fun y hy => hL y (List.mem_cons_of_mem _ hy)) h1
      exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩

/-- Lucas test: `a ^ (p - 1) = 1` and `a ^ ((p - 1) / q) ≠ 1` modulo `p` for every `q` in the
factorisation `L` of `p - 1`. -/
def a233183_lucas (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  2 ≤ p && p < 2 ^ 64 && a233183_prod L == p - 1 && a233183_pm p 64 a (p - 1) == 1 &&
    L.all (fun x => a233183_pm p 64 a ((p - 1) / x.1) != 1)

theorem a233183_lucas_sound (p a : ℕ) (L : List (ℕ × ℕ)) (h : a233183_lucas p a L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : p.Prime := by
  simp only [a233183_lucas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, h64⟩, hprod⟩, hpow⟩, hall⟩ := h
  have hcast : ∀ x : ℕ, x < 2 ^ 64 → (((a : ZMod p) ^ x = 1) ↔ a ^ x % p = 1) := by
    intro x _
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show 1 < p by omega)]
  apply lucas_primality p (a : ZMod p)
  · rw [hcast _ (by omega), ← a233183_pm_spec p 64 a (p - 1) (by omega)]
    exact hpow
  · intro r hr hdvd
    rw [← hprod] at hdvd
    obtain ⟨x, hx, rfl⟩ := a233183_prod_factor L r hr hL hdvd
    have hlt : (p - 1) / x.1 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [ne_eq, hcast _ hlt, ← a233183_pm_spec p 64 a _ hlt]
    exact hall x hx

/-- Membership in a list of naturals, as a `Bool`. -/
def a233183_mem : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: t, q => x == q || a233183_mem t q

theorem a233183_mem_sound : ∀ (K : List ℕ) q, a233183_mem K q = true → q ∈ K := by
  intro K
  induction K with
  | nil => intro q h; simp [a233183_mem] at h
  | cons x t ih =>
    intro q h
    simp only [a233183_mem, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih q h)

/-- A prime, either small enough for trial division or already in the list `K`. -/
def a233183_known (K : List ℕ) (q : ℕ) : Bool := a233183_mem K q || a233183_isPrime q

theorem a233183_known_sound (K : List ℕ) (hK : ∀ x ∈ K, x.Prime) (q : ℕ)
    (h : a233183_known K q = true) : q.Prime := by
  simp only [a233183_known, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hK q (a233183_mem_sound K q h)
  · exact (a233183_isPrime_iff q).mp h

/-- Check a chain of Lucas certificates `(p, a, L)`; every prime in `L` is either small or
certified earlier in the chain. -/
def a233183_chain : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | (p, a, L) :: t, K =>
    a233183_lucas p a L && L.all (fun x => a233183_known K x.1) && a233183_chain t (p :: K)

theorem a233183_chain_sound : ∀ (C : List (ℕ × ℕ × List (ℕ × ℕ))) (K : List ℕ),
    a233183_chain C K = true → (∀ x ∈ K, x.Prime) → ∀ x ∈ C, x.1.Prime := by
  intro C
  induction C with
  | nil => intro K _ _ x hx; simp at hx
  | cons c t ih =>
    intro K h hK x hx
    obtain ⟨p, a, L⟩ := c
    simp only [a233183_chain, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hl, hk⟩, ht⟩ := h
    have hp : p.Prime := a233183_lucas_sound p a L hl
      (fun y hy => a233183_known_sound K hK y.1 (hk y hy))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · refine ih (p :: K) ht ?_ x hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hp
      · exact hK y hy

/-! ### Central binomial coefficients -/

def a233183_cb (k : ℕ) : ℕ := (2 * k).factorial / (k.factorial * k.factorial)

theorem a233183_cb_eq (k : ℕ) : Nat.choose (2 * k) k = a233183_cb k := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * k - k = k by omega]
  rfl

/-! ### Data -/

/-- The first 999 primes. -/
def a233183_P : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
  3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
  3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
  4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
  4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
  4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
  4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
  5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
  5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
  5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
  5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
  6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
  6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
  6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
  6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
  6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
  6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
  7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
  7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
  7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
  7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853,
  7867, 7873, 7877, 7879, 7883, 7901, 7907]

/-- Lucas certificates `(p, a, factorisation of p - 1)`, each using only earlier entries. -/
def a233183_C : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (601080853, 2, [(2, 2), (3, 1), (67, 1), (257, 1), (2909, 1)]),
  (25853057, 3, [(2, 7), (17, 1), (109, 2)]),
  (155118343, 3, [(2, 1), (3, 1), (25853057, 1)]),
  (10402321, 7, [(2, 4), (3, 1), (5, 1), (89, 1), (487, 1)]),
  (2706167, 5, [(2, 1), (47, 1), (28789, 1)]),
  (40118731, 3, [(2, 1), (3, 1), (5, 1), (37, 1), (47, 1), (769, 1)]),
  (9730387, 3, [(2, 1), (3, 2), (540577, 1)]),
  (38921549, 2, [(2, 2), (9730387, 1)]),
  (77843099, 2, [(2, 1), (38921549, 1)]),
  (2104098965971, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (53, 1), (77843099, 1)]),
  (2706677, 3, [(2, 2), (7, 1), (96667, 1)]),
  (4411541, 2, [(2, 2), (5, 1), (7, 1), (31511, 1)]),
  (35345266493, 2, [(2, 2), (2003, 1), (4411541, 1)]),
  (35345266507, 2, [(2, 1), (3, 2), (11, 1), (43, 1), (397, 1), (10457, 1)]),
  (2333609287, 3, [(2, 1), (3, 1), (857, 1), (453833, 1)]),
  (40119767, 5, [(2, 1), (31, 1), (37, 1), (17489, 1)]),
  (9075138871, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (223, 1), (193789, 1)]),
  (6394513, 5, [(2, 4), (3, 1), (101, 1), (1319, 1)]),
  (601084223, 5, [(2, 1), (47, 1), (6394513, 1)]),
  (10404841, 13, [(2, 3), (3, 1), (5, 1), (31, 1), (2797, 1)]),
  (2708429, 2, [(2, 2), (677107, 1)]),
  (51996063631, 6, [(2, 1), (3, 1), (5, 1), (7, 1), (149, 1), (337, 1), (4931, 1)]),
  (789924198682153, 5, [(2, 3), (3, 2), (211, 1), (51996063631, 1)]),
  (3159696794728613, 2, [(2, 2), (789924198682153, 1)]),
  (916312070471297771, 2, [(2, 1), (5, 1), (29, 1), (3159696794728613, 1)]),
  (1832624140942595543, 5, [(2, 1), (916312070471297771, 1)]),
  (40121833, 7, [(2, 3), (3, 1), (47, 1), (35569, 1)]),
  (155123167, 3, [(2, 1), (3, 1), (11, 1), (37, 1), (139, 1), (457, 1)]),
  (14890171, 2, [(2, 1), (3, 1), (5, 1), (496339, 1)]),
  (416924789, 3, [(2, 2), (7, 1), (14890171, 1)]),
  (8233430733173, 2, [(2, 2), (4937, 1), (416924789, 1)]),
  (1336151, 11, [(2, 1), (5, 2), (26723, 1)]),
  (2672303, 5, [(2, 1), (1336151, 1)]),
  (9075140989, 2, [(2, 2), (3, 1), (283, 1), (2672303, 1)]),
  (216074801, 6, [(2, 4), (5, 2), (540187, 1)]),
  (9075141643, 3, [(2, 1), (3, 1), (7, 1), (216074801, 1)]),
  (40123219, 10, [(2, 1), (3, 1), (67, 1), (99809, 1)]),
  (601087231, 6, [(2, 1), (3, 5), (5, 1), (19, 1), (47, 1), (277, 1)]),
  (29918117, 2, [(2, 2), (571, 1), (13099, 1)]),
  (2333613127, 5, [(2, 1), (3, 1), (13, 1), (29918117, 1)]),
  (13203691, 2, [(2, 1), (3, 1), (5, 1), (67, 1), (6569, 1)]),
  (79222147, 2, [(2, 1), (3, 1), (13203691, 1)]),
  (13784653579, 2, [(2, 1), (3, 1), (29, 1), (79222147, 1)]),
  (137846535791, 23, [(2, 1), (5, 1), (13784653579, 1)]),
  (40123847, 5, [(2, 1), (7, 2), (383, 1), (1069, 1)]),
  (601088143, 12, [(2, 1), (3, 1), (17, 1), (19, 1), (43, 1), (7213, 1)])]

/-- The certified primes (the first components of `a233183_C`). -/
def a233183_B : List ℕ := [
  601080853, 25853057, 155118343, 10402321,
  2706167, 40118731, 9730387, 38921549,
  77843099, 2104098965971, 2706677, 4411541,
  35345266493, 35345266507, 2333609287, 40119767,
  9075138871, 6394513, 601084223, 10404841,
  2708429, 51996063631, 789924198682153, 3159696794728613,
  916312070471297771, 1832624140942595543, 40121833, 155123167,
  14890171, 416924789, 8233430733173, 1336151,
  2672303, 9075140989, 216074801, 9075141643,
  40123219, 601087231, 29918117, 2333613127,
  13203691, 79222147, 13784653579, 137846535791,
  40123847, 601088143]

/-- The witness `k` for `n = 3, 4, …, 1000`. -/
def a233183_ks : List ℕ := [
  1, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 2, 2, 3, 2, 1, 4, 2, 7, 2, 3, 1, 2, 1, 2, 3, 7, 4, 2,
  3, 1, 5, 2, 2, 5, 2, 2, 3, 1, 2, 1, 5, 4, 7, 1, 2, 4, 2, 5, 6, 2, 2, 2, 3, 2, 1, 5, 4, 7, 1, 2,
  3, 6, 2, 1, 2, 3, 2, 3, 2, 2, 6, 2, 4, 3, 6, 1, 8, 1, 5, 2, 5, 2, 3, 1, 2, 5, 5, 3, 3, 5, 4, 2,
  1, 5, 3, 2, 4, 2, 2, 16, 2, 6, 2, 2, 3, 2, 2, 1, 4, 4, 1, 2, 3, 2, 2, 3, 6, 6, 2, 4, 7, 5, 4, 6,
  2, 2, 4, 11, 2, 5, 4, 4, 5, 4, 1, 4, 1, 2, 1, 5, 7, 7, 1, 2, 3, 7, 1, 2, 4, 5, 3, 15, 4, 6, 5, 2,
  2, 3, 5, 2, 2, 3, 2, 5, 4, 2, 3, 1, 6, 2, 1, 4, 1, 5, 2, 5, 1, 2, 5, 2, 2, 3, 2, 2, 1, 4, 3, 5,
  4, 2, 2, 5, 3, 5, 2, 2, 8, 2, 6, 4, 1, 3, 3, 2, 3, 2, 1, 2, 3, 1, 3, 2, 5, 2, 2, 5, 5, 5, 4, 1,
  2, 3, 2, 3, 1, 8, 2, 5, 1, 2, 1, 2, 4, 2, 4, 5, 3, 3, 2, 4, 2, 4, 3, 6, 4, 8, 5, 2, 2, 3, 2, 11,
  2, 7, 5, 3, 1, 5, 4, 1, 10, 6, 1, 5, 3, 8, 2, 2, 2, 5, 2, 1, 4, 5, 13, 5, 3, 5, 5, 2, 1, 2, 1, 7,
  6, 8, 2, 2, 1, 3, 1, 7, 4, 2, 3, 2, 1, 2, 3, 8, 2, 1, 4, 4, 5, 4, 2, 1, 2, 1, 12, 4, 1, 5, 1, 5,
  2, 1, 5, 3, 5, 4, 7, 6, 2, 4, 1, 2, 14, 5, 1, 2, 3, 5, 2, 2, 4, 1, 5, 11, 2, 4, 2, 7, 2, 3, 2, 1,
  4, 2, 22, 2, 4, 2, 2, 3, 5, 2, 7, 3, 2, 5, 5, 4, 6, 5, 3, 2, 4, 2, 6, 1, 5, 7, 12, 4, 7, 4, 1, 2,
  3, 6, 2, 2, 1, 2, 3, 2, 3, 1, 6, 2, 1, 5, 3, 5, 4, 7, 4, 1, 3, 2, 1, 4, 19, 5, 19, 2, 3, 2, 5, 6,
  4, 5, 2, 2, 6, 7, 6, 7, 5, 2, 2, 6, 1, 6, 3, 11, 5, 5, 4, 5, 3, 2, 4, 5, 2, 5, 3, 6, 6, 5, 1, 5,
  3, 2, 7, 4, 2, 17, 3, 7, 1, 2, 1, 14, 4, 1, 4, 2, 2, 2, 7, 2, 3, 5, 6, 1, 4, 1, 7, 1, 5, 5, 2, 4,
  3, 5, 1, 2, 1, 5, 4, 8, 3, 2, 1, 2, 3, 2, 5, 2, 1, 6, 4, 1, 9, 6, 5, 2, 9, 2, 3, 2, 2, 4, 1, 2,
  3, 5, 2, 18, 4, 4, 7, 2, 2, 4, 2, 6, 6, 5, 5, 2, 1, 3, 5, 6, 1, 11, 4, 5, 4, 8, 4, 5, 2, 2, 5, 2,
  3, 16, 7, 4, 3, 1, 2, 3, 2, 2, 9, 2, 1, 4, 2, 7, 2, 1, 3, 2, 7, 1, 2, 7, 2, 3, 1, 7, 3, 9, 4, 2,
  3, 1, 5, 1, 7, 3, 2, 3, 1, 6, 11, 2, 5, 10, 1, 13, 3, 11, 2, 5, 12, 2, 6, 1, 5, 3, 2, 4, 2, 2, 1, 3,
  7, 6, 2, 1, 2, 4, 1, 6, 3, 2, 5, 5, 2, 2, 7, 1, 2, 3, 2, 3, 2, 2, 4, 2, 4, 6, 1, 3, 2, 7, 4, 4,
  6, 1, 2, 5, 2, 3, 6, 7, 4, 8, 7, 2, 4, 5, 2, 7, 1, 2, 3, 2, 3, 2, 1, 2, 3, 5, 2, 2, 8, 2, 3, 1,
  6, 4, 10, 3, 7, 8, 2, 1, 3, 2, 2, 2, 11, 2, 3, 6, 5, 4, 5, 3, 5, 1, 2, 4, 5, 4, 2, 7, 32, 2, 2, 3,
  8, 6, 4, 14, 2, 2, 2, 3, 2, 1, 4, 3, 2, 1, 4, 2, 5, 2, 2, 5, 1, 3, 3, 1, 3, 2, 6, 4, 2, 2, 5, 9,
  4, 5, 1, 7, 2, 1, 2, 1, 8, 5, 11, 2, 6, 8, 7, 2, 8, 3, 15, 2, 23, 4, 8, 4, 2, 2, 3, 2, 18, 8, 2, 5,
  2, 6, 2, 3, 1, 5, 4, 2, 5, 3, 7, 8, 6, 2, 8, 3, 7, 9, 2, 5, 2, 3, 2, 2, 1, 4, 6, 6, 3, 1, 5, 3,
  5, 3, 9, 1, 2, 3, 8, 2, 5, 7, 4, 5, 2, 2, 8, 2, 7, 1, 6, 5, 2, 2, 2, 3, 2, 7, 2, 3, 2, 2, 2, 6,
  5, 4, 2, 1, 4, 3, 5, 4, 5, 18, 4, 5, 1, 4, 3, 2, 5, 2, 6, 6, 5, 3, 5, 7, 2, 3, 3, 2, 1, 6, 1, 7,
  2, 7, 14, 4, 1, 4, 1, 7, 1, 7, 6, 6, 3, 2, 6, 6, 4, 2, 2, 3, 5, 7, 5, 6, 2, 1, 5, 1, 10, 2, 16, 2,
  2, 3, 2, 5, 6, 2, 17, 3, 7, 6, 4, 6, 4, 2, 5, 2, 7, 20, 8, 8, 8, 2, 3, 1, 6, 2, 5, 4, 2, 9, 2, 5,
  6, 1, 6, 8, 1, 5, 1, 5, 3, 7, 14, 2, 5, 4, 2, 5, 3, 5, 2, 4, 3, 7, 4, 2, 2, 5, 3, 2, 3, 1, 5, 8,
  7, 2, 2, 3, 5, 6, 5, 4, 9, 2, 5, 3, 6, 2, 6, 10, 4, 9, 2, 5, 6, 4, 1, 6, 4, 7, 4, 2, 2, 6, 5, 6,
  2, 1, 2, 7, 16, 2]

/-! ### The check -/

/-- `k` is a witness for `n`: `0 < k < n - k` and `choose (2k) k + P[n - k - 1]` is prime
(by trial division, or because it is in `K`). -/
def a233183_one (K : List ℕ) (n k : ℕ) : Bool :=
  0 < k && k < n - k && n - k - 1 < 999 &&
    a233183_known K (a233183_cb k + a233183_P.getD (n - k - 1) 0)

def a233183_go (K : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: t => a233183_one K n k && a233183_go K (n + 1) t

theorem a233183_one_sound (K : List ℕ) (hK : ∀ x ∈ K, x.Prime)
    (hP : ∀ i, i < 999 → Nat.nth Nat.Prime i = a233183_P.getD i 0) (n k : ℕ)
    (h : a233183_one K n k = true) :
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ n = k + m ∧
      Nat.Prime (Nat.choose (2 * k) k + Nat.nth Nat.Prime (m - 1)) := by
  simp only [a233183_one, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk0, hkm⟩, hi⟩, hv⟩ := h
  refine ⟨k, n - k, hk0, hkm, by omega, ?_⟩
  rw [a233183_cb_eq, hP _ hi]
  exact a233183_known_sound K hK _ hv

theorem a233183_go_sound (K : List ℕ) (hK : ∀ x ∈ K, x.Prime)
    (hP : ∀ i, i < 999 → Nat.nth Nat.Prime i = a233183_P.getD i 0) :
    ∀ (ks : List ℕ) n, a233183_go K n ks = true → ∀ n', n ≤ n' → n' < n + ks.length →
      ∃ k m : ℕ, 0 < k ∧ k < m ∧ n' = k + m ∧
        Nat.Prime (Nat.choose (2 * k) k + Nat.nth Nat.Prime (m - 1)) := by
  intro ks
  induction ks with
  | nil => intro n _ n' h1 h2; simp at h2; omega
  | cons k t ih =>
    intro n h n' h1 h2
    simp only [a233183_go, Bool.and_eq_true] at h
    by_cases hn : n' = n
    · subst hn
      exact a233183_one_sound K hK hP n' k h.1
    · exact ih (n + 1) h.2 n' (by omega) (by simp at h2; omega)

theorem a233183_len : a233183_P.length = 999 := by decide +kernel

theorem a233183_ks_len : a233183_ks.length = 998 := by decide +kernel

theorem a233183_sweep_ok : a233183_sweep 8000 0 0 a233183_P = true := by decide +kernel

theorem a233183_BC : a233183_B = a233183_C.map Prod.fst := by decide +kernel

theorem a233183_chain_ok : a233183_chain a233183_C [] = true := by decide +kernel

theorem a233183_go_ok : a233183_go a233183_B 3 a233183_ks = true := by decide +kernel

theorem a233183_nth (i : ℕ) (hi : i < 999) : Nat.nth Nat.Prime i = a233183_P.getD i 0 := by
  have h0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have h := a233183_sweep_sound 8000 0 a233183_P (by rw [h0]; exact a233183_sweep_ok) i
    (by rw [a233183_len]; exact hi)
  rwa [h0, Nat.zero_add] at h

theorem a233183_B_prime : ∀ x ∈ a233183_B, x.Prime := by
  intro x hx
  rw [a233183_BC, List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact a233183_chain_sound a233183_C [] a233183_chain_ok (by simp) c hc

theorem OMA.solution : OMA.R_oeis_a233183_R1.H1 := by
  unfold OMA.R_oeis_a233183_R1.H1
  intro n h2 h1000
  exact a233183_go_sound a233183_B a233183_B_prime a233183_nth a233183_ks 3 a233183_go_ok n
    (by omega) (by rw [a233183_ks_len]; omega)
