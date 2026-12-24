import OMAReductions.R_oeis_a232353_R1


namespace OMA.P_oeis_a232353_R1_H1

/-- Trial division of `m` by the members of `S` up to `√m`. -/
def td (S : List ℕ) (m : ℕ) : Bool := 2 ≤ m && S.all (fun d => m < d * d || m % d != 0)

theorem td_prime (S : List ℕ) (B : ℕ) (hS : ∀ d, d < B → d.Prime → d ∈ S) (m : ℕ)
    (hm : m < B * B) (h : td S m = true) : m.Prime := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < B := by
    by_contra hc
    have : B * B ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall _ (hS _ hlt hp) with h | h
  · rw [sq] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem prime_td (S : List ℕ) (hS : ∀ d ∈ S, d.Prime) (m : ℕ) (hm : m.Prime) : td S m = true := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  by_cases h : m < d * d
  · exact Or.inl h
  · right
    intro hmod
    have hd2 := (hS d hd).two_le
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd2
      omega

/-- Walk upwards from `v`, keeping `c = count Prime v`; the targets `t :: ts` are to be the
primes with indices `j, j + 1, ...`. -/
def walk (S : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, _, [] => true
  | f + 1, v, c, j, t :: ts =>
    if v = t then (c == j && td S v && walk S f (v + 1) (c + 1) (j + 1) ts)
    else if v < t then walk S f (v + 1) (c + if td S v then 1 else 0) j (t :: ts)
    else false

theorem walk_ok (S : List ℕ) (V : ℕ) (hS : ∀ x, x < V → (td S x = true ↔ x.Prime)) :
    ∀ f v c j ts, walk S f v c j ts = true → c = Nat.count Nat.Prime v → (∀ t ∈ ts, t < V) →
      ∀ i (hi : i < ts.length), Nat.nth Nat.Prime (j + i) = ts[i] := by
  intro f
  induction f with
  | zero => intro v c j ts h; simp [walk] at h
  | succ f ih =>
    intro v c j ts h hc hV i hi
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      have htV : t < V := hV t (by simp)
      simp only [walk] at h
      by_cases h1 : v = t
      · rw [if_pos h1] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hcj, htd⟩, hw⟩ := h
        subst h1
        have hp : v.Prime := (hS v htV).mp htd
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [← hcj, hc, Nat.nth_count hp]
        | succ i =>
          have := ih (v + 1) (c + 1) (j + 1) ts hw (by rw [Nat.count_succ, if_pos hp, hc])
            (fun t ht => hV t (List.mem_cons_of_mem _ ht)) i (by simp at hi; omega)
          rw [List.getElem_cons_succ, ← this]
          congr 1
          omega
      · rw [if_neg h1] at h
        by_cases h2 : v < t
        · rw [if_pos h2] at h
          have hvV : v < V := lt_trans h2 htV
          apply ih (v + 1) _ j (t :: ts) h _ hV i hi
          rw [Nat.count_succ, hc]
          by_cases hp : v.Prime
          · rw [if_pos hp, if_pos ((hS v hvV).mpr hp)]
          · rw [if_neg hp, if_neg (fun h => hp ((hS v hvV).mp h))]
        · rw [if_neg h2] at h
          exact absurd h Bool.false_ne_true

def SP0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

theorem SP0_complete : ∀ d, d < 80 → d.Prime → d ∈ SP0 := by decide +kernel

theorem SP0_prime : ∀ d ∈ SP0, d.Prime := by decide +kernel

theorem td0 (x : ℕ) (hx : x < 6400) : td SP0 x = true ↔ x.Prime :=
  ⟨td_prime SP0 80 SP0_complete x (by omega), prime_td SP0 SP0_prime x⟩

/-- The primes below 510. -/
def SPb : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

theorem SPb_eq : SPb = (List.range 510).filter (td SP0) := by decide +kernel

theorem SPb_complete : ∀ d, d < 510 → d.Prime → d ∈ SPb := fun d hd hp => by
  rw [SPb_eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, (td0 d (by omega)).mpr hp⟩

theorem tdb_prime (x : ℕ) (hx : x < 260100) (h : td SPb x = true) : x.Prime :=
  td_prime SPb 510 SPb_complete x (by omega) h

/-- The first 499 primes. -/
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559]

theorem PT_walk : walk SP0 3609 0 0 0 PT = true := by decide +kernel

theorem PT_lt : ∀ t ∈ PT, t < 6400 := by decide +kernel

theorem PT_len : PT.length = 499 := by decide +kernel

theorem nth_PT (i : ℕ) (hi : i < 499) : Nat.nth Nat.Prime i = PT.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [PT_len]; exact hi)]
  simpa using walk_ok SP0 6400 td0 3609 0 0 0 PT PT_walk (by simp) PT_lt i (by rw [PT_len]; exact hi)

/-- Witnesses `k` for `n = 8, ..., 400`. -/
def W : List ℕ := [2, 4, 3, 7, 3, 6, 4, 6, 4, 2, 2, 2, 5, 3, 2, 6, 6, 4, 2, 4, 7, 5, 4, 8, 2, 7, 2, 5, 2, 23, 3, 13, 4, 6, 2, 5, 7, 6, 4, 9, 3, 7, 2, 6, 7, 10, 6, 3, 27, 7, 6, 3, 3, 6, 2, 7, 6, 6, 6, 3, 3, 21, 7, 3, 12, 3, 10, 3, 6, 3, 6, 3, 10, 3, 10, 3, 6, 7, 11, 3, 6, 4, 6, 7, 16, 3, 6, 16, 6, 7, 4, 3, 10, 15, 12, 5, 5, 3, 6, 3, 3, 10, 6, 3, 10, 9, 8, 3, 6, 3, 6, 3, 2, 7, 24, 3, 6, 13, 28, 5, 17, 3, 10, 25, 4, 3, 10, 23, 6, 3, 6, 9, 4, 29, 7, 3, 15, 7, 6, 3, 5, 9, 6, 58, 17, 9, 20, 7, 6, 13, 27, 3, 5, 11, 6, 5, 4, 9, 4, 23, 24, 7, 4, 3, 52, 29, 6, 3, 44, 3, 20, 19, 5, 13, 7, 3, 13, 23, 6, 15, 5, 9, 7, 5, 14, 13, 26, 12, 4, 7, 9, 3, 26, 47, 13, 5, 3, 14, 20, 17, 4, 29, 3, 15, 16, 3, 12, 22, 6, 21, 20, 9, 7, 13, 3, 7, 16, 11, 18, 9, 10, 7, 5, 13, 7, 17, 8, 7, 5, 13, 7, 17, 8, 7, 18, 12, 4, 17, 19, 39, 18, 5, 9, 17, 11, 5, 10, 7, 12, 2, 2, 7, 12, 3, 12, 9, 29, 10, 4, 14, 36, 17, 8, 3, 27, 15, 2, 9, 10, 7, 18, 13, 6, 81, 10, 5, 36, 34, 8, 17, 3, 27, 14, 5, 42, 7, 18, 3, 10, 3, 8, 3, 32, 13, 12, 4, 16, 31, 4, 3, 35, 15, 16, 20, 25, 5, 9, 5, 24, 7, 3, 13, 10, 6, 2, 20, 18, 3, 17, 39, 16, 7, 10, 35, 30, 9, 10, 41, 11, 13, 30, 24, 7, 16, 2, 43, 28, 33, 20, 33, 26, 13, 10, 9, 10, 19, 18, 5, 8, 7, 7, 25, 10, 6, 12, 69, 18, 31, 15, 3, 3, 6, 6, 5, 48, 7, 30, 39, 10, 5, 12, 7, 30, 18, 10, 3, 12, 23, 2, 9, 10, 8, 40, 13, 5, 33, 10, 21, 14, 10, 22, 13, 13]

def chk (n k : ℕ) : Bool :=
  0 < k && k < n && 0 < (PT.getD (k - 1) 0 + Nat.totient (n - k)) && (PT.getD (k - 1) 0 + Nat.totient (n - k)) ≤ 499 && (PT.getD (k - 1) 0 + Nat.totient (n - k)) * ((PT.getD (k - 1) 0 + Nat.totient (n - k)) + 1) < 260100 &&
    td SPb (PT.getD (k - 1) 0 + Nat.totient (n - k)) && td SPb ((PT.getD (k - 1) 0 + Nat.totient (n - k)) * ((PT.getD (k - 1) 0 + Nat.totient (n - k)) + 1) - PT.getD ((PT.getD (k - 1) 0 + Nat.totient (n - k)) - 1) 0)

def chk0 : ∀ i < 20, chk (8 + i) (W.getD (0 + i) 0) = true := by decide +kernel

def chk1 : ∀ i < 20, chk (28 + i) (W.getD (20 + i) 0) = true := by decide +kernel

def chk2 : ∀ i < 20, chk (48 + i) (W.getD (40 + i) 0) = true := by decide +kernel

def chk3 : ∀ i < 20, chk (68 + i) (W.getD (60 + i) 0) = true := by decide +kernel

def chk4 : ∀ i < 20, chk (88 + i) (W.getD (80 + i) 0) = true := by decide +kernel

def chk5 : ∀ i < 20, chk (108 + i) (W.getD (100 + i) 0) = true := by decide +kernel

def chk6 : ∀ i < 20, chk (128 + i) (W.getD (120 + i) 0) = true := by decide +kernel

def chk7 : ∀ i < 20, chk (148 + i) (W.getD (140 + i) 0) = true := by decide +kernel

def chk8 : ∀ i < 20, chk (168 + i) (W.getD (160 + i) 0) = true := by decide +kernel

def chk9 : ∀ i < 20, chk (188 + i) (W.getD (180 + i) 0) = true := by decide +kernel

def chk10 : ∀ i < 20, chk (208 + i) (W.getD (200 + i) 0) = true := by decide +kernel

def chk11 : ∀ i < 20, chk (228 + i) (W.getD (220 + i) 0) = true := by decide +kernel

def chk12 : ∀ i < 20, chk (248 + i) (W.getD (240 + i) 0) = true := by decide +kernel

def chk13 : ∀ i < 20, chk (268 + i) (W.getD (260 + i) 0) = true := by decide +kernel

def chk14 : ∀ i < 20, chk (288 + i) (W.getD (280 + i) 0) = true := by decide +kernel

def chk15 : ∀ i < 20, chk (308 + i) (W.getD (300 + i) 0) = true := by decide +kernel

def chk16 : ∀ i < 20, chk (328 + i) (W.getD (320 + i) 0) = true := by decide +kernel

def chk17 : ∀ i < 20, chk (348 + i) (W.getD (340 + i) 0) = true := by decide +kernel

def chk18 : ∀ i < 20, chk (368 + i) (W.getD (360 + i) 0) = true := by decide +kernel

def chk19 : ∀ i < 13, chk (388 + i) (W.getD (380 + i) 0) = true := by decide +kernel

theorem chk_all (n : ℕ) (h1 : 8 ≤ n) (h2 : n ≤ 400) : chk n (W.getD (n - 8) 0) = true := by
  have hc : (n - 8) / 20 < 20 := by omega
  generalize hK : (n - 8) / 20 = c at hc
  interval_cases c
  · have := chk0 (n - 8) (by omega)
    rwa [show 8 + (n - 8) = n by omega, show 0 + (n - 8) = n - 8 by omega] at this
  · have := chk1 (n - 28) (by omega)
    rwa [show 28 + (n - 28) = n by omega, show 20 + (n - 28) = n - 8 by omega] at this
  · have := chk2 (n - 48) (by omega)
    rwa [show 48 + (n - 48) = n by omega, show 40 + (n - 48) = n - 8 by omega] at this
  · have := chk3 (n - 68) (by omega)
    rwa [show 68 + (n - 68) = n by omega, show 60 + (n - 68) = n - 8 by omega] at this
  · have := chk4 (n - 88) (by omega)
    rwa [show 88 + (n - 88) = n by omega, show 80 + (n - 88) = n - 8 by omega] at this
  · have := chk5 (n - 108) (by omega)
    rwa [show 108 + (n - 108) = n by omega, show 100 + (n - 108) = n - 8 by omega] at this
  · have := chk6 (n - 128) (by omega)
    rwa [show 128 + (n - 128) = n by omega, show 120 + (n - 128) = n - 8 by omega] at this
  · have := chk7 (n - 148) (by omega)
    rwa [show 148 + (n - 148) = n by omega, show 140 + (n - 148) = n - 8 by omega] at this
  · have := chk8 (n - 168) (by omega)
    rwa [show 168 + (n - 168) = n by omega, show 160 + (n - 168) = n - 8 by omega] at this
  · have := chk9 (n - 188) (by omega)
    rwa [show 188 + (n - 188) = n by omega, show 180 + (n - 188) = n - 8 by omega] at this
  · have := chk10 (n - 208) (by omega)
    rwa [show 208 + (n - 208) = n by omega, show 200 + (n - 208) = n - 8 by omega] at this
  · have := chk11 (n - 228) (by omega)
    rwa [show 228 + (n - 228) = n by omega, show 220 + (n - 228) = n - 8 by omega] at this
  · have := chk12 (n - 248) (by omega)
    rwa [show 248 + (n - 248) = n by omega, show 240 + (n - 248) = n - 8 by omega] at this
  · have := chk13 (n - 268) (by omega)
    rwa [show 268 + (n - 268) = n by omega, show 260 + (n - 268) = n - 8 by omega] at this
  · have := chk14 (n - 288) (by omega)
    rwa [show 288 + (n - 288) = n by omega, show 280 + (n - 288) = n - 8 by omega] at this
  · have := chk15 (n - 308) (by omega)
    rwa [show 308 + (n - 308) = n by omega, show 300 + (n - 308) = n - 8 by omega] at this
  · have := chk16 (n - 328) (by omega)
    rwa [show 328 + (n - 328) = n by omega, show 320 + (n - 328) = n - 8 by omega] at this
  · have := chk17 (n - 348) (by omega)
    rwa [show 348 + (n - 348) = n by omega, show 340 + (n - 348) = n - 8 by omega] at this
  · have := chk18 (n - 368) (by omega)
    rwa [show 368 + (n - 368) = n by omega, show 360 + (n - 368) = n - 8 by omega] at this
  · have := chk19 (n - 388) (by omega)
    rwa [show 388 + (n - 388) = n by omega, show 380 + (n - 388) = n - 8 by omega] at this

end OMA.P_oeis_a232353_R1_H1

theorem OMA.solution : OMA.R_oeis_a232353_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a232353_R1_H1.chk_all n (by omega) h2
  generalize OMA.P_oeis_a232353_R1_H1.W.getD (n - 8) 0 = k at h
  simp only [OMA.P_oeis_a232353_R1_H1.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hp0⟩, hp⟩, hb⟩, hp1⟩, hp2⟩ := h
  have e1 := OMA.P_oeis_a232353_R1_H1.nth_PT (k - 1) (by omega)
  refine ⟨k, n - k, _, hk0, by omega, by omega, rfl, ?_, ?_⟩
  · rw [e1]
    exact OMA.P_oeis_a232353_R1_H1.tdb_prime _ (by omega) hp1
  · rw [e1, OMA.P_oeis_a232353_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a232353_R1_H1.tdb_prime _ (by omega) hp2
