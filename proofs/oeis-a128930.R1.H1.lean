import OMAReductions.R_oeis_a128930_R1

namespace A128930Step

/-- Trial division: `true` once `d * d > n`, `false` if a divisor `d` is found or fuel runs out. -/
def td (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => Nat.blt n (d * d) || (Nat.blt 0 (n % d) && td n k (d + 1))

def isPr (n : ℕ) : Bool := Nat.ble 2 n && td n n 2

theorem td_sound (n : ℕ) : ∀ k d, td n k d = true → ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro k
  induction k with
  | zero => intro d h; simp [td] at h
  | succ k ih =>
    intro d h e hde hen
    simp only [td, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · omega
      · exact ih (d + 1) h2 e hlt hen

theorem td_complete (n : ℕ) : ∀ k d, (∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0) →
    n < (d + k) * (d + k) → td n (k + 1) d = true := by
  intro k
  induction k with
  | zero => intro d _ h; simp [td, Nat.blt_eq]; simpa using h
  | succ k ih =>
    intro d hd h
    rw [td]
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hdd : n < d * d
    · exact Or.inl hdd
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hd d le_rfl (by omega)), ih (d + 1) (fun e he => hd e (by omega)) ?_⟩
      rw [show d + 1 + k = d + (k + 1) by omega]; exact h

theorem isPr_iff (n : ℕ) : isPr n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPr, Bool.and_eq_true, Nat.ble_eq] at h
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have h2 := hmp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    exact td_sound n n 2 h.2 n.minFac h2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    have h2 := hp.two_le
    simp only [isPr, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨h2, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine td_complete _ k 2 ?_ (by nlinarith)
    intro e he hen hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · subst h; nlinarith

/-- Next prime after `x` (searching with fuel); `0` on failure. -/
def np : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if isPr (x + 1) then x + 1 else np k (x + 1)

theorem np_spec : ∀ k x, np k x ≠ 0 →
    (np k x).Prime ∧ x < np k x ∧ ∀ r, x < r → r < np k x → ¬ r.Prime := by
  intro k
  induction k with
  | zero => intro x h; simp [np] at h
  | succ k ih =>
    intro x h
    by_cases hp : isPr (x + 1) = true
    · simp only [np, hp, if_true] at h ⊢
      exact ⟨(isPr_iff _).mp hp, by omega, fun r h1 h2 => by omega⟩
    · simp only [np, hp, Bool.false_eq_true, if_false] at h ⊢
      obtain ⟨a1, a2, a3⟩ := ih (x + 1) h
      refine ⟨a1, by omega, fun r h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le (show x + 1 ≤ r by omega) with rfl | hlt
      · rw [← isPr_iff]; simpa using hp
      · exact a3 r hlt h2

/-- The primes below 3500. -/
def SP : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
  1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
  1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
  1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
  1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
  2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
  2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
  2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
  2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
  2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
  2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
  2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
  3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163,
  3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299,
  3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
  3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499]

theorem SP_complete : (List.range 3500).all (fun m => !isPr m || SP.elem m) = true := by
  decide +kernel

/-- No member of the list divides `n` (or it is above `√n`). -/
def tdL (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: t => (Nat.blt n (p * p) || Nat.blt 0 (n % p)) && tdL n t

theorem tdL_sound (n : ℕ) : ∀ L, tdL n L = true → ∀ p ∈ L, n < p * p ∨ 0 < n % p := by
  intro L
  induction L with
  | nil => intro _ p hp; simp at hp
  | cons a t ih =>
    intro h p hp
    simp only [tdL, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

def isPrF (n : ℕ) : Bool := Nat.ble 2 n && Nat.blt n 12250000 && tdL n SP

theorem isPrF_sound (n : ℕ) (h : isPrF n = true) : n.Prime := by
  simp only [isPrF, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hlt⟩, ht⟩ := h
  by_contra hp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hm : n.minFac < 3500 := by nlinarith
  have hin : n.minFac ∈ SP := by
    have := List.all_eq_true.mp SP_complete n.minFac (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.elem_iff] at this
    rcases this with h' | h'
    · rw [(isPr_iff _).mpr hmp] at h'; exact absurd h' (by decide)
    · exact h'
  rcases tdL_sound n SP ht _ hin with h' | h'
  · nlinarith
  · rw [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at h'; omega

/-- Some prime above `x` (searching with fuel, fast test); `0` on failure. -/
def npF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if isPrF (x + 1) then x + 1 else npF k (x + 1)

theorem npF_spec : ∀ k x, npF k x ≠ 0 → (npF k x).Prime ∧ x < npF k x := by
  intro k
  induction k with
  | zero => intro x h; simp [npF] at h
  | succ k ih =>
    intro x h
    by_cases hp : isPrF (x + 1) = true
    · simp only [npF, hp, if_true] at h ⊢
      exact ⟨isPrF_sound _ hp, by omega⟩
    · simp only [npF, hp, Bool.false_eq_true, if_false] at h ⊢
      obtain ⟨a1, a2⟩ := ih (x + 1) h
      exact ⟨a1, by omega⟩

theorem count_gap {q q' k : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = k)
    (hgap : ∀ r, q < r → r < q' → ¬ r.Prime) :
    ∀ m, q < m → m ≤ q' → Nat.count Nat.Prime m = k + 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h1 h2
    rw [Nat.count_succ]
    rcases Nat.eq_or_lt_of_le (show q ≤ m by omega) with rfl | hlt
    · simp [hq, hc]
    · rw [ih hlt (by omega), if_neg (hgap m hlt (by omega))]

theorem nth_next {k q q' : ℕ} (hk : Nat.nth Nat.Prime k = q) (hq' : q'.Prime) (hlt : q < q')
    (hgap : ∀ r, q < r → r < q' → ¬ r.Prime) : Nat.nth Nat.Prime (k + 1) = q' := by
  have hq : q.Prime := hk ▸ Nat.prime_nth_prime k
  have hc : Nat.count Nat.Prime q = k := hk ▸ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have := count_gap hq hc hgap q' hlt le_rfl
  rw [← this, Nat.nth_count hq']

def wk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, n, q, c =>
    Nat.blt 0 (np 200 q) && Nat.blt 0 (npF 3000 (q * c)) &&
      Nat.blt (npF 3000 (q * c)) (np 200 q * (if isPr (n + 1) then c + 1 else c)) &&
      wk k (n + 1) (np 200 q) (if isPr (n + 1) then c + 1 else c)

open OMA.S_oeis_a128930

theorem wk_sound : ∀ k n q c, 1 ≤ n → Nat.nth Nat.Prime (n - 1) = q →
    Nat.count Nat.Prime (n + 1) = c → wk k n q c = true →
    ∀ m, n ≤ m → m < n + k → ∃ p : ℕ, p.Prime ∧ a m < p ∧ p < a (m + 1) := by
  intro k
  induction k with
  | zero => intro n q c _ _ _ _ m h1 h2; omega
  | succ k ih =>
    intro n q c hn hq hc hw m h1 h2
    simp only [wk, Bool.and_eq_true, Nat.blt_eq] at hw
    obtain ⟨⟨⟨hq0, hp0⟩, hlt⟩, hrest⟩ := hw
    obtain ⟨sq1, sq2, sq3⟩ := np_spec 200 q (by omega)
    have hq' : Nat.nth Nat.Prime (n + 1 - 1) = np 200 q := by
      rw [show n + 1 - 1 = n - 1 + 1 by omega]
      exact nth_next hq sq1 sq2 sq3
    have hc' : Nat.count Nat.Prime (n + 1 + 1) = (if isPr (n + 1) then c + 1 else c) := by
      rw [Nat.count_succ, hc]
      by_cases hP : isPr (n + 1) = true
      · rw [if_pos hP, if_pos ((isPr_iff _).mp hP)]
      · rw [if_neg hP, if_neg (by rw [← isPr_iff]; exact hP)]; rfl
    rcases Nat.eq_or_lt_of_le h1 with rfl | hmlt
    · obtain ⟨sp1, sp2⟩ := npF_spec 3000 (q * c) (by omega)
      refine ⟨_, sp1, ?_, ?_⟩
      · simp only [a, prime, Nat.primeCounting, Nat.primeCounting', hq, hc]; exact sp2
      · simp only [a, prime, Nat.primeCounting, Nat.primeCounting', hq', hc']; exact hlt
    · exact ih (n + 1) _ _ (by omega) hq' hc' hrest m (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem wk_ok : wk 3000 1 2 0 = true := by decide +kernel

end A128930Step

open OMA.S_oeis_a128930 A128930Step in
theorem OMA.solution : OMA.R_oeis_a128930_R1.H1 := by
  intro n h1 h2
  refine wk_sound 3000 1 2 0 le_rfl (by simp) ?_ wk_ok n h1 (by omega)
  decide
