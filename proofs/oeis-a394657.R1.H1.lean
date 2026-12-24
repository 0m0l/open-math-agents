import OMAReductions.R_oeis_a394657_R1

-- Step oeis-a394657.R1.H1: hypothesis H1 of reduction oeis-a394657.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 10000 → ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n

-- Method: the greedy chain A393798 up to 20021 is checked step by step by a kernel walk,
-- and each 2n (3 ≤ n ≤ 10000) is written as p + q with p among the first 84 chain terms.
-- Heavy kernel checks sit in `PLift` definitions so they are checked one at a time
-- (trick from @Genbox, proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace OMA.A394657H1

open OMA.S_oeis_a394657

/-- Fuel-bounded test that `m` is `3`-smooth. -/
def sm : ℕ → ℕ → Bool
  | 0, m => m == 1
  | f + 1, m =>
    if m = 1 then true
    else if m % 2 = 0 ∧ m ≠ 0 then sm f (m / 2)
    else if m % 3 = 0 ∧ m ≠ 0 then sm f (m / 3)
    else false

theorem sm_sound : ∀ f m, sm f m = true → is3Smooth m
  | 0, m, h => by
    simp only [sm, beq_iff_eq] at h
    exact ⟨0, 0, by simp [h]⟩
  | f + 1, m, h => by
    simp only [sm] at h
    split_ifs at h with h1 h2 h3
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨a, b, hab⟩ := sm_sound f _ h
      refine ⟨a + 1, b, ?_⟩
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2.1), hab]
      ring
    · obtain ⟨a, b, hab⟩ := sm_sound f _ h
      refine ⟨a, b + 1, ?_⟩
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3.1), hab]
      ring

theorem sm_complete : ∀ f a b, a + b ≤ f → sm f (2 ^ a * 3 ^ b) = true
  | 0, a, b, h => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rfl
  | f + 1, a, b, h => by
    simp only [sm]
    have hne : 2 ^ a * 3 ^ b ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · have h1 : 3 ^ b ≠ 1 := (Nat.one_lt_pow (by omega) (by norm_num)).ne'
        have h2 : 3 ^ b % 2 ≠ 0 := by
          rw [Nat.pow_mod]; norm_num
        have h3 : 3 ^ b % 3 = 0 := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
          rw [pow_succ]; simp
        simp only [pow_zero, one_mul, h1, h2, h3, if_false, false_and, ne_eq, true_and]
        rw [if_pos (by positivity)]
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have := sm_complete f 0 c (by omega)
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        simpa using this
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      have h1 : 2 ^ (c + 1) * 3 ^ b ≠ 1 := by
        intro h
        have := Nat.eq_one_of_mul_eq_one_right h
        rw [pow_succ] at this
        omega
      have h2 : 2 ^ (c + 1) * 3 ^ b % 2 = 0 := by
        rw [pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]
      rw [if_neg h1, if_pos ⟨h2, hne⟩]
      have : 2 ^ (c + 1) * 3 ^ b / 2 = 2 ^ c * 3 ^ b := by
        rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
      rw [this]
      exact sm_complete f c b (by omega)

theorem not_smooth {m : ℕ} (h : sm m m = false) : ¬ is3Smooth m := by
  rintro ⟨a, b, rfl⟩
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hb : b < 3 ^ b := Nat.lt_pow_self (by norm_num)
  have : a + b ≤ 2 ^ a * 3 ^ b := by nlinarith
  rw [sm_complete _ a b this] at h
  exact Bool.noConfusion h

/-- No divisor `k` with `d ≤ k` and `k * k ≤ q`. -/
def noDiv (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if q < d * d then true else q % d != 0 && noDiv q f (d + 1)

theorem noDiv_sound (q : ℕ) : ∀ f d, noDiv q f d = true → ∀ k, d ≤ k → k * k ≤ q → q % k ≠ 0
  | 0, d, h => by simp [noDiv] at h
  | f + 1, d, h => by
    intro k hk hkq
    simp only [noDiv] at h
    split_ifs at h with h1
    · have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h.1
      · exact noDiv_sound q f (d + 1) h.2 k hlt hkq

def primeB (q : ℕ) : Bool := decide (2 ≤ q) && noDiv q q 2

theorem primeB_sound {q : ℕ} (h : primeB q = true) : q.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hp
  have hq1 : q ≠ 1 := by omega
  have hm := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have := noDiv_sound q q 2 h.2 q.minFac hm.two_le (by nlinarith)
  exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))

/-- Some divisor `k` with `d ≤ k` and `k * k ≤ r`. -/
def hasDiv (r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if r < d * d then false else r % d == 0 || hasDiv r f (d + 1)

theorem hasDiv_sound (r : ℕ) : ∀ f d, 2 ≤ d → hasDiv r f d = true → ¬ r.Prime
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    split_ifs at h with h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · intro hr
      rcases hr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h2 | h2
      · omega
      · subst h2; nlinarith
    · exact hasDiv_sound r f (d + 1) (by omega) h

def gapOK (p q : ℕ) : Bool :=
  (List.range' (p + 1) (q - p - 1)).all fun r => !sm (r - p) (r - p) || hasDiv r r 2

def stepOK (p q : ℕ) : Bool :=
  primeB q && decide (p < q) && sm (q - p) (q - p) && gapOK p q

theorem step_sound {p q : ℕ} (hp : InGrimm p) (h : stepOK p q = true) : InGrimm q := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine InGrimm.step p q hp (primeB_sound h1) h2 (sm_sound _ _ h3) ?_
  intro r hpr hrq hr
  simp only [gapOK, List.all_eq_true, List.mem_range'_1] at h4
  have := h4 r ⟨by omega, by omega⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h5 | h5
  · exact not_smooth h5
  · exact absurd hr (hasDiv_sound r r 2 le_rfl h5)

def chainOK : List ℕ → Bool
  | p :: q :: rest => stepOK p q && chainOK (q :: rest)
  | _ => true

theorem chain_sound : ∀ l p, InGrimm p → chainOK (p :: l) = true → ∀ x ∈ p :: l, InGrimm x
  | [], p, hp, _, x, hx => by simp at hx; subst hx; exact hp
  | q :: rest, p, hp, h, x, hx => by
    simp only [chainOK, Bool.and_eq_true] at h
    have hq := step_sound hp h.1
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hp
    · exact chain_sound rest q hq h.2 x hx

theorem all_range {f : ℕ → Bool} {s k : ℕ} (h : (List.range' s k).all f = true) :
    ∀ n, s ≤ n → n < s + k → f n = true := by
  intro n h1 h2
  simp only [List.all_eq_true, List.mem_range'_1] at h
  exact h n ⟨h1, h2⟩

def seg0 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 131, 137, 139, 151, 157, 163, 167, 173, 179, 181, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 283, 307, 311, 313, 317, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 421, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 563, 569, 571, 577, 593, 599, 601, 607, 613, 617, 619, 631, 643, 647, 653,
  659, 661, 673, 677, 683, 691, 709, 727, 733, 739, 743, 751, 757, 761, 769, 773, 797, 809, 811, 823,
  827, 829, 853, 857, 859, 863, 881, 883, 887, 911, 919, 937, 941, 947, 953, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117,
  1123, 1129, 1153, 1171, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1297, 1301,
  1303, 1307, 1319, 1321, 1327, 1381, 1399, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459,
  1471, 1483, 1487, 1489, 1493, 1499, 1511]

def segCheck0 : PLift (chainOK (2 :: seg0) = true) := ⟨by decide +kernel⟩

theorem seg_ok0 : ∀ x ∈ 2 :: seg0, InGrimm x :=
  chain_sound seg0 2 (InGrimm.start) segCheck0.down

def seg1 : List ℕ := [
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1663, 1667, 1669, 1693, 1697, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789,
  1801, 1873, 1877, 1879, 1933, 1949, 1951, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2029, 2053,
  2069, 2081, 2083, 2087, 2089, 2113, 2129, 2131, 2137, 2141, 2143, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2347, 2351,
  2357, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2441, 2447, 2459, 2467, 2473, 2477, 2531,
  2539, 2543, 2549, 2551, 2557, 2593, 2609, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683,
  2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2731, 2749, 2753, 2777, 2789, 2791, 2797, 2801,
  2803, 2819, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2903, 2909, 2917, 2953, 2957, 2963, 2969,
  2971, 3019, 3023, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3121, 3137, 3169, 3181, 3187, 3191,
  3203, 3209, 3217, 3221, 3229, 3253, 3257, 3259, 3271, 3307, 3313, 3319, 3323, 3329, 3331, 3343,
  3347, 3359, 3361, 3373, 3389, 3391, 3407, 3413, 3449, 3457, 3461, 3463, 3467, 3469, 3517, 3529,
  3533, 3539, 3541, 3547, 3559, 3571, 3583, 3607]

def segCheck1 : PLift (chainOK (1511 :: seg1) = true) := ⟨by decide +kernel⟩

theorem seg_ok1 : ∀ x ∈ 1511 :: seg1, InGrimm x :=
  chain_sound seg1 1511 (seg_ok0 1511 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck1.down

def seg2 : List ℕ := [
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3701, 3709, 3727, 3733, 3739, 3793,
  3797, 3803, 3821, 3823, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4051, 4057, 4073, 4079, 4091, 4093,
  4099, 4111, 4127, 4129, 4133, 4139, 4157, 4159, 4177, 4201, 4217, 4219, 4231, 4243, 4259, 4261,
  4273, 4289, 4297, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4507, 4513, 4517, 4519, 4523, 4547,
  4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4679,
  4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817,
  4871, 4877, 4889, 4937, 4943, 4951, 4957, 4969, 4973, 5009, 5011, 5023, 5039, 5051, 5059, 5077,
  5081, 5087, 5099, 5101, 5107, 5113, 5119, 5167, 5171, 5179, 5197, 5209, 5227, 5231, 5233, 5237,
  5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5351, 5387, 5393, 5399, 5407, 5413, 5417, 5419,
  5431, 5437, 5441, 5443, 5449, 5503, 5507, 5519, 5521, 5527, 5531, 5563, 5569, 5573, 5581, 5653,
  5657, 5659, 5683, 5689, 5693, 5701, 5717, 5741, 5743, 5749, 5813, 5821, 5827, 5839, 5843, 5849,
  5851, 5857, 5861, 5867, 5869, 5881, 5897, 5903]

def segCheck2 : PLift (chainOK (3607 :: seg2) = true) := ⟨by decide +kernel⟩

theorem seg_ok2 : ∀ x ∈ 3607 :: seg2, InGrimm x :=
  chain_sound seg2 3607 (seg_ok1 3607 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck2.down

def seg3 : List ℕ := [
  5927, 5939, 5987, 6011, 6029, 6037, 6043, 6047, 6053, 6089, 6091, 6163, 6199, 6203, 6211, 6217,
  6221, 6229, 6247, 6263, 6269, 6271, 6277, 6301, 6317, 6323, 6329, 6337, 6343, 6359, 6361, 6367,
  6373, 6379, 6397, 6421, 6427, 6451, 6469, 6473, 6481, 6529, 6547, 6551, 6553, 6569, 6571, 6577,
  6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6691, 6703, 6709, 6733, 6737, 6761,
  6763, 6779, 6781, 6793, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917,
  6949, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7079, 7103,
  7109, 7121, 7127, 7129, 7177, 7193, 7211, 7213, 7219, 7237, 7243, 7247, 7253, 7307, 7309, 7321,
  7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7507,
  7523, 7529, 7537, 7541, 7547, 7549, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7639, 7643,
  7649, 7673, 7681, 7687, 7691, 7699, 7703, 7727, 7759, 7823, 7829, 7841, 7853, 7877, 7879, 7883,
  7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 8011, 8017, 8053, 8059, 8123, 8147, 8171,
  8179, 8191, 8209, 8221, 8233, 8237, 8243, 8291, 8293, 8297, 8329, 8353, 8369, 8377, 8389, 8443,
  8447, 8501, 8513, 8521, 8527, 8539, 8543, 8597]

def segCheck3 : PLift (chainOK (5903 :: seg3) = true) := ⟨by decide +kernel⟩

theorem seg_ok3 : ∀ x ∈ 5903 :: seg3, InGrimm x :=
  chain_sound seg3 5903 (seg_ok2 5903 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck3.down

def seg4 : List ℕ := [
  8599, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719,
  8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8807, 8819, 8821, 8837, 8839, 8863, 8867, 8963,
  8969, 8971, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9067, 9091, 9103, 9109, 9127, 9133, 9137,
  9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9281, 9283, 9319, 9323,
  9341, 9343, 9349, 9397, 9403, 9419, 9421, 9433, 9437, 9439, 9463, 9467, 9473, 9479, 9491, 9497,
  9521, 9533, 9539, 9547, 9551, 9587, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9697,
  9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839,
  9851, 9857, 9859, 9871, 9883, 9887, 9923, 9929, 9931, 9949, 9967, 9973, 10009, 10333, 10337, 10343,
  10391, 10399, 10453, 10457, 10459, 10463, 10487, 10499, 10501, 10513, 10529, 10531, 10567, 10631,
  10639, 10651, 10657, 10663, 10667, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10771, 10789,
  10837, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10957, 10973, 10979, 10987,
  10993, 11047, 11059, 11071, 11083, 11087, 11093, 11117, 11119, 11131, 11149, 11161, 11173, 11177,
  11213, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11353, 11369, 11393, 11399,
  11411, 11423]

def segCheck4 : PLift (chainOK (8597 :: seg4) = true) := ⟨by decide +kernel⟩

theorem seg_ok4 : ∀ x ∈ 8597 :: seg4, InGrimm x :=
  chain_sound seg4 8597 (seg_ok3 8597 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck4.down

def seg5 : List ℕ := [
  11447, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11551, 11587, 11593, 11597, 11621,
  11633, 11657, 11681, 11689, 11701, 11717, 11719, 11731, 11743, 11779, 11783, 11789, 11801, 11807,
  11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11903, 11909, 11927, 11933, 11939, 11941,
  11953, 11959, 11971, 11987, 12011, 12043, 12049, 12073, 12097, 12101, 12107, 12109, 12113, 12119,
  12143, 12149, 12157, 12161, 12163, 12211, 12227, 12239, 12241, 12253, 12269, 12277, 12281, 12289,
  12301, 12373, 12377, 12379, 12391, 12409, 12413, 12421, 12433, 12437, 12473, 12479, 12487, 12491,
  12497, 12503, 12511, 12517, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12613, 12619,
  12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12721, 12739, 12743, 12791, 12799,
  12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953,
  12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13103,
  13109, 13121, 13127, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13219, 13267, 13291, 13297,
  13309, 13313, 13331, 13337, 13339, 13411, 13417, 13421, 13457, 13463, 13469, 13477, 13513, 13537,
  13553, 13577, 13613, 13619, 13627, 13633, 13649, 13681, 13687, 13691, 13693, 13697, 13709, 13711,
  13723, 13729, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13933, 13997, 13999,
  14011, 14029, 14033, 14051]

def segCheck5 : PLift (chainOK (11423 :: seg5) = true) := ⟨by decide +kernel⟩

theorem seg_ok5 : ∀ x ∈ 11423 :: seg5, InGrimm x :=
  chain_sound seg5 11423 (seg_ok4 11423 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck5.down

def seg6 : List ℕ := [
  14057, 14081, 14083, 14087, 14159, 14177, 14249, 14251, 14323, 14327, 14423, 14431, 14437, 14449,
  14461, 14479, 14503, 14519, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14627, 14629, 14633,
  14639, 14657, 14669, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779,
  14783, 14831, 14843, 14851, 14867, 14869, 14887, 14891, 14897, 14929, 14947, 14951, 14957, 14969,
  15017, 15053, 15061, 15073, 15077, 15083, 15091, 15107, 15131, 15137, 15139, 15187, 15193, 15199,
  15217, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15289, 15307, 15313, 15319, 15331, 15349,
  15361, 15373, 15377, 15383, 15391, 15427, 15439, 15443, 15451, 15467, 15473, 15497, 15551, 15559,
  15583, 15601, 15607, 15619, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15731, 15733,
  15737, 15739, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889,
  15901, 15907, 15913, 15919, 15923, 15959, 15971, 15973, 15991, 16007, 16061, 16063, 16067, 16069,
  16073, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16189, 16193, 16217, 16223, 16229, 16231,
  16249, 16253, 16301, 16319, 16427, 16433, 16451, 16453, 16477, 16481, 16487, 16493, 16529, 16547,
  16553, 16561, 16567, 16573, 16829, 16831, 16843, 16879, 16883, 16889, 16901, 16903, 16921, 16927,
  16931, 16937, 16943, 16979, 16981, 16987, 16993, 17011, 17027, 17029, 17033, 17041, 17047, 17053,
  17077, 17093, 17099, 17107]

def segCheck6 : PLift (chainOK (14051 :: seg6) = true) := ⟨by decide +kernel⟩

theorem seg_ok6 : ∀ x ∈ 14051 :: seg6, InGrimm x :=
  chain_sound seg6 14051 (seg_ok5 14051 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck6.down

def seg7 : List ℕ := [
  17123, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17257, 17293, 17299, 17317, 17321,
  17327, 17333, 17341, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443,
  17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17573, 17579, 17581, 17597, 17599,
  17623, 17627, 17659, 17683, 17707, 17713, 17729, 17737, 17749, 17761, 17923, 17929, 17977, 17981,
  17987, 17989, 18013, 18049, 18061, 18077, 18089, 18097, 18121, 18127, 18131, 18133, 18149, 18181,
  18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307,
  18311, 18313, 18329, 18341, 18353, 18371, 18379, 18397, 18401, 18413, 18461, 18493, 18517, 18521,
  18523, 18539, 18541, 18553, 18617, 18671, 18679, 18691, 18787, 18793, 18797, 18803, 18839, 18911,
  18913, 18917, 18919, 18973, 18979, 19051, 19069, 19073, 19079, 19081, 19087, 19141, 19157, 19163,
  19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19267, 19273, 19289, 19301, 19309,
  19333, 19381, 19387, 19391, 19403, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19463, 19469,
  19471, 19477, 19483, 19489, 19501, 19507, 19531, 19543, 19559, 19571, 19577, 19583, 19727, 19739,
  19751, 19753, 19759, 19763, 19891, 19927, 19963, 19979, 19991, 19993, 19997, 20021]

def segCheck7 : PLift (chainOK (17107 :: seg7) = true) := ⟨by decide +kernel⟩

theorem seg_ok7 : ∀ x ∈ 17107 :: seg7, InGrimm x :=
  chain_sound seg7 17107 (seg_ok6 17107 (List.mem_cons_of_mem _ (by decide +kernel))) segCheck7.down

def chain : List ℕ := 2 :: (seg0 ++ (seg1 ++ (seg2 ++ (seg3 ++ (seg4 ++ (seg5 ++ (seg6 ++ (seg7))))))))

theorem chain_mem {x : ℕ} (hx : x ∈ chain) : InGrimm x := by
  rw [chain, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact InGrimm.start
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok0 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok1 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok2 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok3 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok4 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok5 x (List.mem_cons_of_mem _ hx)
  rcases List.mem_append.1 hx with hx | hx
  · exact seg_ok6 x (List.mem_cons_of_mem _ hx)
  exact seg_ok7 x (List.mem_cons_of_mem _ hx)

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: l => 2 ^ x ||| maskOf l

theorem mem_of_mask : ∀ l x, (maskOf l).testBit x = true → x ∈ l
  | [], x, h => by simp [maskOf] at h
  | y :: l, x, h => by
    simp only [maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mask l x h)

def coverB (M n : ℕ) : Bool :=
  (chain.take 84).any fun p => decide (p ≤ 2 * n) && M.testBit (2 * n - p)

def cover0 : PLift ((List.range' 3 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover1 : PLift ((List.range' 1003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover2 : PLift ((List.range' 2003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover3 : PLift ((List.range' 3003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover4 : PLift ((List.range' 4003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover5 : PLift ((List.range' 5003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover6 : PLift ((List.range' 6003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover7 : PLift ((List.range' 7003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover8 : PLift ((List.range' 8003 1000).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩
def cover9 : PLift ((List.range' 9003 998).all (coverB (maskOf chain)) = true) :=
  ⟨by decide +kernel⟩

theorem coverAll (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 10000) : coverB (maskOf chain) n = true := by
  by_cases h0 : n < 1003
  · exact all_range cover0.down n (by omega) (by omega)
  by_cases h1 : n < 2003
  · exact all_range cover1.down n (by omega) (by omega)
  by_cases h2 : n < 3003
  · exact all_range cover2.down n (by omega) (by omega)
  by_cases h3 : n < 4003
  · exact all_range cover3.down n (by omega) (by omega)
  by_cases h4 : n < 5003
  · exact all_range cover4.down n (by omega) (by omega)
  by_cases h5 : n < 6003
  · exact all_range cover5.down n (by omega) (by omega)
  by_cases h6 : n < 7003
  · exact all_range cover6.down n (by omega) (by omega)
  by_cases h7 : n < 8003
  · exact all_range cover7.down n (by omega) (by omega)
  by_cases h8 : n < 9003
  · exact all_range cover8.down n (by omega) (by omega)
  exact all_range cover9.down n (by omega) (by omega)

end OMA.A394657H1

open OMA.S_oeis_a394657 OMA.A394657H1

theorem OMA.solution : OMA.R_oeis_a394657_R1.H1 := by
  intro n hn1 hn2
  have h' := coverAll n hn1 hn2
  simp only [coverB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨p, hp, hp2, hq⟩ := h'
  exact ⟨p, 2 * n - p, chain_mem (List.mem_of_mem_take hp),
    chain_mem (mem_of_mask _ _ hq), by omega⟩

