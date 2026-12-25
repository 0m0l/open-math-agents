import OMAReductions.R_oeis_a237614_R1_H2_R1
import Mathlib

-- Step oeis-a237614.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237614.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- For n from 1001 through 1300 the largest query is 10810359 at n = 1281.
-- Each of the 660 blocks has 16384 bits. The first also certifies the upper bound on k.

private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 58

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 3289) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 58 := by nlinarith
  exact isPrimeTinyAux_sound n 2 58 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

private lemma isPrimeTiny_complete (n : ℕ) (hn : 2 ≤ n) :
    ∀ d rem, 2 ≤ d → isPrimeTinyAux n d rem = false → ¬ n.Prime
  | _, 0, _, h => by simp [isPrimeTinyAux] at h
  | d, rem + 1, hd2, h => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · rw [if_pos hgt] at h; contradiction
    · rw [if_neg hgt, Bool.and_eq_false_iff] at h
      rcases h with hdiv | hrest
      · have hmod : n % d = 0 := by simpa using hdiv
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hd_lt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · exact isPrimeTiny_complete n hn (d + 1) rem (by omega) hrest

private lemma isPrimeTiny_false {n : ℕ} (h : isPrimeTiny n = false) : ¬ n.Prime := by
  dsimp [isPrimeTiny] at h
  cases hb : decide (2 ≤ n)
  · intro hp; have := hp.two_le; simp only [decide_eq_false_iff_not] at hb; omega
  · rw [hb, Bool.true_and] at h
    rw [decide_eq_true_eq] at hb
    exact isPrimeTiny_complete n hb 2 58 (by decide) h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
   1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
   1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447,
   2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
   2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
   2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061,
   3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203,
   3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271]

private lemma smallPrimes_complete :
    (List.range 3290).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 3289)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 3289 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 3289) : p ∈ smallPrimes := by
  have h := List.all_eq_true.mp smallPrimes_complete p (List.mem_range.mpr (by omega))
  have ht : isPrimeTiny p = true := by
    cases hb : isPrimeTiny p
    · exact absurd hp (isPrimeTiny_false hb)
    · rfl
  simp only [ht, Bool.not_true, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

private def doubleStep (step m : ℕ) : ℕ := m ||| (m <<< step)

private lemma doubleStep_sound {p step m : ℕ} (hstep : p ∣ step)
    (hm : ∀ j, m.testBit j = true → p ∣ j) :
    ∀ j, (doubleStep step m).testBit j = true → p ∣ j := by
  intro j hj
  rw [doubleStep, Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · exact hm j h1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hd := hm (j - step) h2.2
    rw [← Nat.sub_add_cancel h2.1]
    exact dvd_add hd hstep

private lemma doubleStep_covers {p step m : ℕ} (hstep : p ∣ step)
    (hm : ∀ j < step, p ∣ j → m.testBit j = true) :
    ∀ j < 2 * step, p ∣ j → (doubleStep step m).testBit j = true := by
  intro j hj hdiv
  rw [doubleStep, Nat.testBit_or, Bool.or_eq_true]
  by_cases hlt : j < step
  · exact Or.inl (hm j hlt hdiv)
  · right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, hm (j - step) (by omega) (Nat.dvd_sub hdiv hstep)⟩

private def makePeriodAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | t + 1, step, m =>
    match Nat.ble 19673 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 19673 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 19673 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 19673, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 19673 step
    · dsimp only
      have hpow' : 19673 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 19673 ≤ step := Nat.ble_eq.mp hble
      exact hm j (by omega) hdiv

private def makePeriodMask (p : ℕ) : ℕ := makePeriodAux 14 p 1

private lemma makePeriodMask_sound {p : ℕ} :
    ∀ j, (makePeriodMask p).testBit j = true → p ∣ j := by
  intro j hj
  refine makePeriodAux_sound 14 p 1 dvd_rfl (fun k hk => ?_) j hj
  have hk0 : k = 0 := by
    by_contra hne
    have hlt : (1 : ℕ) < 2 ^ k := one_lt_pow₀ (by decide) hne
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hf] at hk; contradiction
  subst hk0; exact dvd_zero p

private lemma makePeriodMask_covers {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ j < 19673, p ∣ j → (makePeriodMask p).testBit j = true := by
  refine makePeriodAux_covers 14 p 1 dvd_rfl (by nlinarith [show 2 ^ 14 = 16384 by decide]) (fun j hj hdiv => ?_)
  rcases hdiv with ⟨t, rfl⟩
  have ht0 : t = 0 := by
    cases t with
    | zero => rfl
    | succ u => nlinarith
  subst ht0; rw [Nat.mul_zero]; rfl

private def periodMasks : List (ℕ × ℕ) := smallPrimes.map (fun p => (p, makePeriodMask p))

private def WMask : ℕ := (1 <<< 16384) - 1

private lemma WMask_testBit (i : ℕ) : WMask.testBit i = decide (i < 16384) := by
  simp only [WMask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def sieveZeroAux : List (ℕ × ℕ) → ℕ
  | [] => 3
  | (p, pm) :: rest =>
    let twoP := Nat.mul 2 p
    ((pm >>> twoP) <<< twoP) ||| sieveZeroAux rest

private lemma testBit_three (i : ℕ) : (3 : ℕ).testBit i = decide (i < 2) := by
  rcases Nat.lt_trichotomy i 2 with h | rfl | h
  · interval_cases i <;> decide
  · have := Nat.testBit_lt_two_pow (show (3 : ℕ) < 2 ^ 2 by decide); simp [this]
  · have hlt : (3 : ℕ) < 2 ^ i := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h.le)
    have := Nat.testBit_lt_two_pow hlt; simp [this, show ¬ (i < 2) by omega]

private lemma sieveZeroAux_testBit (ps : List (ℕ × ℕ)) (i : ℕ) :
    (sieveZeroAux ps).testBit i = true ↔ i < 2 ∨ ∃ x ∈ ps, 2 * x.1 ≤ i ∧ x.2.testBit i = true := by
  induction ps with
  | nil => simp [sieveZeroAux, testBit_three]
  | cons x xs ih =>
    rcases x with ⟨p, pm⟩
    simp only [sieveZeroAux, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]
    have hshift : (((pm >>> (Nat.mul 2 p)) <<< (Nat.mul 2 p)).testBit i = true) ↔ 2 * p ≤ i ∧ pm.testBit i = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
      change 2 * p ≤ i ∧ pm.testBit (2 * p + (i - 2 * p)) = true ↔ 2 * p ≤ i ∧ pm.testBit i = true
      constructor
      · rintro ⟨hle, hb⟩; rw [show 2 * p + (i - 2 * p) = i by omega] at hb; exact ⟨hle, hb⟩
      · rintro ⟨hle, hb⟩; refine ⟨hle, ?_⟩; rw [show 2 * p + (i - 2 * p) = i by omega]; exact hb
    rw [hshift]
    tauto

private def segInvZero : ℕ := WMask ^^^ (sieveZeroAux periodMasks &&& WMask)

private lemma segInvZero_testBit {i : ℕ} (hi : i < 16384) :
    segInvZero.testBit i = true ↔ i.Prime := by
  have hw : WMask.testBit i = true := by simp [WMask_testBit, hi]
  have hxor : segInvZero.testBit i = true ↔ (sieveZeroAux periodMasks).testBit i = false := by
    simp only [segInvZero, Nat.testBit_xor, Nat.testBit_and, hw, Bool.and_true]
    cases (sieveZeroAux periodMasks).testBit i <;> decide
  rw [hxor]
  constructor
  · intro hfalse
    have hnot : ¬ (i < 2 ∨ ∃ x ∈ periodMasks, 2 * x.1 ≤ i ∧ x.2.testBit i = true) := by
      intro htr
      have := (sieveZeroAux_testBit periodMasks i).mpr htr
      rw [this] at hfalse; contradiction
    have hi2 : 2 ≤ i := by omega
    by_contra hnp
    have hq_pr := Nat.minFac_prime (n := i) (by omega)
    have hq_sq : i.minFac * i.minFac ≤ i := by
      simpa [sq] using Nat.minFac_sq_le_self (n := i) (by omega) hnp
    have hq_dvd := Nat.minFac_dvd i
    have hq_le : i.minFac ≤ 3289 := by nlinarith [hq_pr.two_le]
    have hq_mem : i.minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : (i.minFac, makePeriodMask i.minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨i.minFac, hq_mem, rfl⟩
    have hq_ne : i.minFac ≠ i := fun heq => hnp (heq ▸ hq_pr)
    have h2q : 2 * i.minFac ≤ i := by
      rcases hq_dvd with ⟨t, ht⟩
      have ht2 : 2 ≤ t := by
        cases t with
        | zero => simp at ht; omega
        | succ u =>
          cases u with
          | zero => simp at ht; exact absurd ht.symm hq_ne
          | succ _ => omega
      nlinarith
    have hcov := makePeriodMask_covers hq_pr.two_le i (by omega) hq_dvd
    exact hnot (Or.inr ⟨(i.minFac, makePeriodMask i.minFac), hpm_mem, h2q, hcov⟩)
  · intro hip
    cases hb : (sieveZeroAux periodMasks).testBit i
    · rfl
    · exfalso
      rcases (sieveZeroAux_testBit periodMasks i).mp hb with hi2 | ⟨⟨p, pm⟩, hmem, h2p, hbit⟩
      · have := hip.two_le; omega
      · rw [periodMasks, List.mem_map] at hmem
        rcases hmem with ⟨q, hq_mem, heq⟩
        injection heq with hpq hpm
        subst hpq hpm
        have hqp := (smallPrimes_spec hq_mem).1
        have hq2 := hqp.two_le
        have hdvd := makePeriodMask_sound i hbit
        rcases hip.eq_one_or_self_of_dvd q hdvd with h1 | hself
        · omega
        · omega

private lemma segInvZero_lt : segInvZero < 2 ^ 16384 := by
  have hmod : segInvZero % 2 ^ 16384 = segInvZero := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16384
    · simp [hi]
    · have hw : WMask.testBit i = false := by simp [WMask_testBit, hi]
      simp [hi, segInvZero, Nat.testBit_xor, Nat.testBit_and, hw]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

private def sieveHiAux (B : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, pm) :: rest => (pm >>> (Nat.mod B p)) ||| sieveHiAux B rest

private lemma sieveHiAux_testBit (B : ℕ) (ps : List (ℕ × ℕ)) (i : ℕ) :
    (sieveHiAux B ps).testBit i = true ↔ ∃ x ∈ ps, x.2.testBit (B % x.1 + i) = true := by
  induction ps with
  | nil => simp [sieveHiAux]
  | cons x xs ih =>
    rcases x with ⟨p, pm⟩
    simp only [sieveHiAux, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp,
      Nat.testBit_shiftRight]
    rfl

private def segInvHi (B : ℕ) : ℕ := WMask ^^^ (sieveHiAux B periodMasks &&& WMask)

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 10817521) (hi : i < 16384) :
    (segInvHi B).testBit i = true ↔ (B + i).Prime := by
  have hw : WMask.testBit i = true := by simp [WMask_testBit, hi]
  have hxor : (segInvHi B).testBit i = true ↔ (sieveHiAux B periodMasks).testBit i = false := by
    simp only [segInvHi, Nat.testBit_xor, Nat.testBit_and, hw, Bool.and_true]
    cases (sieveHiAux B periodMasks).testBit i <;> decide
  rw [hxor]
  constructor
  · intro hfalse
    have hnot : ¬ ∃ x ∈ periodMasks, x.2.testBit (B % x.1 + i) = true := by
      intro htr
      have := (sieveHiAux_testBit B periodMasks i).mpr htr
      rw [this] at hfalse; contradiction
    by_contra hnp
    have hq_pr := Nat.minFac_prime (n := B + i) (by omega)
    have hq_sq : (B + i).minFac * (B + i).minFac ≤ B + i := by
      simpa [sq] using Nat.minFac_sq_le_self (n := B + i) (by omega) hnp
    have hq_dvd := Nat.minFac_dvd (B + i)
    have hq_le : (B + i).minFac ≤ 3289 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 19673 := by
      have hm := Nat.mod_lt B hq_pr.pos
      omega
    have hcov := makePeriodMask_covers hq_pr.two_le (B % (B + i).minFac + i) hlt_rem hdvd_rem
    exact hnot ⟨((B + i).minFac, makePeriodMask (B + i).minFac), hpm_mem, hcov⟩
  · intro hbp
    cases hb : (sieveHiAux B periodMasks).testBit i
    · rfl
    · exfalso
      rcases (sieveHiAux_testBit B periodMasks i).mp hb with ⟨⟨p, pm⟩, hmem, hbit⟩
      rw [periodMasks, List.mem_map] at hmem
      rcases hmem with ⟨q, hq_mem, heq⟩
      injection heq with hpq hpm
      subst hpq hpm
      have hqspec := smallPrimes_spec hq_mem
      have hdvd_rem := makePeriodMask_sound (B % q + i) hbit
      have hdvd_sum : q ∣ B + i := by
        have hdm := Nat.div_add_mod B q
        have hsub : q * (B / q) + (B % q + i) = B + i := by omega
        rw [← hsub]
        exact dvd_add (dvd_mul_right _ _) hdvd_rem
      rcases hbp.eq_one_or_self_of_dvd q hdvd_sum with h1 | hself <;> omega

private lemma segInvHi_lt (B : ℕ) : segInvHi B < 2 ^ 16384 := by
  have hmod : segInvHi B % 2 ^ 16384 = segInvHi B := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16384
    · simp [hi]
    · have hw : WMask.testBit i = false := by simp [WMask_testBit, hi]
      simp [hi, segInvHi, Nat.testBit_xor, Nat.testBit_and, hw]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

private def doubleMask (P : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | t + 1, m => doubleMask (Nat.mul 2 P) t (m ||| (m <<< P))

private lemma doubleMask_lt :
    ∀ t P m, 0 < P → m < 2 ^ P → doubleMask P t m < 2 ^ (2 ^ t * P)
  | 0, P, m, _, hm => by simpa [doubleMask] using hm
  | t + 1, P, m, hP, hm => by
    dsimp [doubleMask]
    have hlt2 : (m ||| (m <<< P)) < 2 ^ (2 * P) := by
      have hmod : (m ||| (m <<< P)) % 2 ^ (2 * P) = (m ||| (m <<< P)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < 2 * P
        · simp [hi]
        · have h1 : m.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
          have h2 : (m <<< P).testBit i = false := by
            rw [Nat.testBit_shiftLeft]
            by_cases hpi : P ≤ i
            · have hm2 : m.testBit (i - P) = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hpi, hm2]
            · simp [hpi]
          simp [hi, Nat.testBit_or, h1, h2]
      rw [← hmod]
      exact Nat.mod_lt _ (by positivity)
    have hrec := doubleMask_lt t (2 * P) (m ||| (m <<< P)) (by omega) hlt2
    rwa [show 2 ^ t * (2 * P) = 2 ^ (t + 1) * P by rw [pow_succ']; ring] at hrec

private lemma doubleMask_testBit :
    ∀ t P m, 0 < P → m < 2 ^ P → ∀ j < 2 ^ t * P, (doubleMask P t m).testBit j = m.testBit (j % P)
  | 0, P, m, _, _, j, hj => by
    simp only [pow_zero, one_mul] at hj
    simp [doubleMask, Nat.mod_eq_of_lt hj]
  | t + 1, P, m, hP, hm, j, hj => by
    dsimp [doubleMask]
    have hlt2 : (m ||| (m <<< P)) < 2 ^ (2 * P) := by
      have h := doubleMask_lt 1 P m hP hm
      simpa [doubleMask] using h
    have hj' : j < 2 ^ t * (2 * P) := by rw [pow_succ'] at hj; linarith
    rw [doubleMask_testBit t (2 * P) (m ||| (m <<< P)) (by omega) hlt2 j hj']
    rw [Nat.testBit_or]
    have hjmod : j % (2 * P) < 2 * P := Nat.mod_lt j (by omega)
    by_cases hltP : j % (2 * P) < P
    · have hsr : (m <<< P).testBit (j % (2 * P)) = false := by
        rw [Nat.testBit_shiftLeft]
        simp [show ¬ (P ≤ j % (2 * P)) by omega]
      have hmodP : (j % (2 * P)) % P = j % P := Nat.mod_mod_of_dvd j ⟨2, Nat.mul_comm 2 P⟩
      have heq : j % (2 * P) = j % P := by rw [← Nat.mod_eq_of_lt hltP, hmodP]
      rw [hsr, Bool.or_false, heq]
    · have hgeP : P ≤ j % (2 * P) := by omega
      have hf : m.testBit (j % (2 * P)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hgeP))
      rw [hf, Bool.false_or, Nat.testBit_shiftLeft]
      simp only [hgeP, decide_true, Bool.true_and]
      have heq : j % (2 * P) - P = j % P := by
        have h1 : (j % (2 * P)) % P = j % P := Nat.mod_mod_of_dvd j ⟨2, Nat.mul_comm 2 P⟩
        have hdm := Nat.div_add_mod (j % (2 * P)) P
        have hdiv : (j % (2 * P)) / P = 1 := by
          have : 1 ≤ (j % (2 * P)) / P := Nat.div_pos hgeP hP
          have : (j % (2 * P)) / P < 2 := Nat.div_lt_iff_lt_mul hP |>.mpr (by linarith)
          omega
        rw [hdiv, Nat.mul_one, h1] at hdm
        rw [← hdm, Nat.add_sub_cancel_left]
      rw [heq]

private def mkSwarMask (k : ℕ) : ℕ :=
  let W := 2 ^ k
  doubleMask (2 * W) (13 - k) ((1 <<< W) - 1)

private lemma mkSwarMask_lt (k : ℕ) (hk : k ≤ 13) : mkSwarMask k < 2 ^ 16384 := by
  dsimp [mkSwarMask]
  have hlt_m : (1 <<< 2 ^ k) - 1 < 2 ^ (2 * 2 ^ k) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ 2 ^ k ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  have h := doubleMask_lt (13 - k) (2 * 2 ^ k) ((1 <<< 2 ^ k) - 1) (by positivity) hlt_m
  have hpow : 2 ^ (13 - k) * (2 * 2 ^ k) = 16384 := by
    calc
      2 ^ (13 - k) * (2 * 2 ^ k) = 2 * (2 ^ (13 - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ (13 - k + k) := by rw [← pow_add]
      _ = 2 * 2 ^ 13 := by rw [Nat.sub_add_cancel hk]
      _ = 16384 := by decide
  rwa [hpow] at h

private lemma mkSwarMask_testBit (k : ℕ) (hk : k ≤ 13) (j : ℕ) :
    (mkSwarMask k).testBit j = if j < 16384 then decide (j % (2 * 2 ^ k) < 2 ^ k) else false := by
  by_cases hj : j < 16384
  · rw [if_pos hj]
    dsimp [mkSwarMask]
    have hlt_m : (1 <<< 2 ^ k) - 1 < 2 ^ (2 * 2 ^ k) := by
      rw [Nat.shiftLeft_eq, one_mul]
      have h1 : 2 ^ 2 ^ k ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hpow : 2 ^ (13 - k) * (2 * 2 ^ k) = 16384 := by
      calc
        2 ^ (13 - k) * (2 * 2 ^ k) = 2 * (2 ^ (13 - k) * 2 ^ k) := by ring
        _ = 2 * 2 ^ (13 - k + k) := by rw [← pow_add]
        _ = 2 * 2 ^ 13 := by rw [Nat.sub_add_cancel hk]
        _ = 16384 := by decide
    rw [doubleMask_testBit (13 - k) (2 * 2 ^ k) ((1 <<< 2 ^ k) - 1) (by positivity) hlt_m j (by omega)]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  · rw [if_neg hj]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkSwarMask_lt k hk) (Nat.pow_le_pow_right (by decide) (by omega)))

private def swM0 : ℕ := mkSwarMask 0
private def swM1 : ℕ := mkSwarMask 1
private def swM2 : ℕ := mkSwarMask 2
private def swM3 : ℕ := mkSwarMask 3
private def swM4 : ℕ := mkSwarMask 4
private def swM5 : ℕ := mkSwarMask 5
private def swM6 : ℕ := mkSwarMask 6
private def swM7 : ℕ := mkSwarMask 7
private def swM8 : ℕ := mkSwarMask 8
private def swM9 : ℕ := mkSwarMask 9
private def swM10 : ℕ := mkSwarMask 10
private def swM11 : ℕ := mkSwarMask 11
private def swM12 : ℕ := mkSwarMask 12
private def swM13 : ℕ := mkSwarMask 13

private def swarStep (mask shift x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> shift) &&& mask)

private def swarMask : ℕ → ℕ
  | 0 => swM0 | 1 => swM1 | 2 => swM2 | 3 => swM3
  | 4 => swM4 | 5 => swM5 | 6 => swM6 | 7 => swM7
  | 8 => swM8 | 9 => swM9 | 10 => swM10 | 11 => swM11
  | 12 => swM12 | _ => swM13

private def swarShift : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | _ => 8192

private def swarRun (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => swarStep (swarMask k) (swarShift k) (swarRun x k)

private def swarPop (x : ℕ) : ℕ := swarRun x 14

private def laneSum (W : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | cnt + 1, x => x % 2 ^ W + laneSum W cnt (x >>> W)

private lemma shiftRight_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight, Nat.add_assoc]

private lemma laneSum_step_aux (W : ℕ) (hW : 0 < W) :
    ∀ cnt bound x mask,
      2 * bound < 2 ^ (2 * W) →
      x < 2 ^ (2 * W * cnt) →
      (∀ i < 2 * cnt, (x >>> (i * W)) % 2 ^ W ≤ bound) →
      (∀ j < 2 * W * cnt, mask.testBit j = decide (j % (2 * W) < W)) →
      (∀ j, 2 * W * cnt ≤ j → mask.testBit j = false) →
      let x' := swarStep mask W x
      x' < 2 ^ (2 * W * cnt) ∧
      (∀ i < cnt, (x' >>> (i * (2 * W))) % 2 ^ (2 * W) ≤ 2 * bound) ∧
      laneSum (2 * W) cnt x' = laneSum W (2 * cnt) x
  | 0, bound, x, mask, _, hx, _, _, hm_hi => by
    have hx0 : x = 0 := by simp at hx; exact hx
    have hm0 : mask = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simpa using hm_hi j (Nat.zero_le j)
    subst hx0 hm0
    simp [swarStep, laneSum]
  | cnt + 1, bound, x, mask, h2b, hx, hlanes, hm_lo, hm_hi => by
    set x_hi := x >>> (2 * W)
    set mask_hi := mask >>> (2 * W)
    have hx_hi_lt : x_hi < 2 ^ (2 * W * cnt) := by
      rw [show x_hi = x / 2 ^ (2 * W) from Nat.shiftRight_eq_div_pow x (2 * W)]
      apply Nat.div_lt_of_lt_mul
      rwa [← pow_add, show 2 * W + 2 * W * cnt = 2 * W * (cnt + 1) by ring]
    have hm_lo' : ∀ j < 2 * W * cnt, mask_hi.testBit j = decide (j % (2 * W) < W) := by
      intro j hj
      rw [show mask_hi = mask >>> (2 * W) from rfl, Nat.testBit_shiftRight]
      rw [hm_lo (2 * W + j) (by nlinarith)]
      simp [Nat.add_mod_left]
    have hm_hi' : ∀ j, 2 * W * cnt ≤ j → mask_hi.testBit j = false := by
      intro j hj
      rw [show mask_hi = mask >>> (2 * W) from rfl, Nat.testBit_shiftRight]
      exact hm_hi (2 * W + j) (by nlinarith)
    have hlanes_hi : ∀ i < 2 * cnt, (x_hi >>> (i * W)) % 2 ^ W ≤ bound := by
      intro i hi
      rw [show x_hi = x >>> (2 * W) from rfl, shiftRight_add,
        show 2 * W + i * W = (i + 2) * W by ring]
      exact hlanes (i + 2) (by omega)
    have hrec := laneSum_step_aux W hW cnt bound x_hi mask_hi h2b hx_hi_lt hlanes_hi hm_lo' hm_hi'
    rcases hrec with ⟨hx'_hi_lt, hlanes'_hi, hsum_hi⟩
    have hmodA : (x &&& mask) % 2 ^ (2 * W) = x % 2 ^ W := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_mod_two_pow]
      by_cases hj2 : j < 2 * W
      · have hm_j := hm_lo j (by nlinarith)
        rw [Nat.mod_eq_of_lt hj2] at hm_j
        rw [hm_j]
        by_cases hjW : j < W
        · simp [hj2, hjW]
        · simp [hj2, hjW]
      · simp [hj2, show ¬ (j < W) by omega]
    have hmodB : ((x >>> W) &&& mask) % 2 ^ (2 * W) = (x >>> W) % 2 ^ W := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_mod_two_pow]
      by_cases hj2 : j < 2 * W
      · have hm_j := hm_lo j (by nlinarith)
        rw [Nat.mod_eq_of_lt hj2] at hm_j
        rw [hm_j]
        by_cases hjW : j < W
        · simp [hj2, hjW]
        · simp [hj2, hjW]
      · simp [hj2, show ¬ (j < W) by omega]
    have hdivA : (x &&& mask) >>> (2 * W) = x_hi &&& mask_hi := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [x_hi, mask_hi, Nat.testBit_shiftRight, Nat.testBit_and]
    have hdivB : ((x >>> W) &&& mask) >>> (2 * W) = (x_hi >>> W) &&& mask_hi := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [x_hi, mask_hi, Nat.testBit_shiftRight, Nat.testBit_and,
        show W + (2 * W + j) = 2 * W + (W + j) by omega]
    have ha_le : x % 2 ^ W ≤ bound := by simpa using hlanes 0 (by omega)
    have hb_le : (x >>> W) % 2 ^ W ≤ bound := by simpa using hlanes 1 (by omega)
    have hsum_lo : x % 2 ^ W + (x >>> W) % 2 ^ W < 2 ^ (2 * W) := by omega
    have hsplitA : x &&& mask = 2 ^ (2 * W) * (x_hi &&& mask_hi) + x % 2 ^ W := by
      have hdm := Nat.div_add_mod (x &&& mask) (2 ^ (2 * W))
      rw [← Nat.shiftRight_eq_div_pow, hdivA, hmodA] at hdm
      exact hdm.symm
    have hsplitB : (x >>> W) &&& mask = 2 ^ (2 * W) * ((x_hi >>> W) &&& mask_hi) + (x >>> W) % 2 ^ W := by
      have hdm := Nat.div_add_mod ((x >>> W) &&& mask) (2 ^ (2 * W))
      rw [← Nat.shiftRight_eq_div_pow, hdivB, hmodB] at hdm
      exact hdm.symm
    have hxp : swarStep mask W x =
        2 ^ (2 * W) * swarStep mask_hi W x_hi + (x % 2 ^ W + (x >>> W) % 2 ^ W) := by
      dsimp [swarStep]
      rw [hsplitA, hsplitB]
      ring
    have hx'_mod : swarStep mask W x % 2 ^ (2 * W) = x % 2 ^ W + (x >>> W) % 2 ^ W := by
      rw [hxp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lo]
    have hx'_div : swarStep mask W x >>> (2 * W) = swarStep mask_hi W x_hi := by
      rw [Nat.shiftRight_eq_div_pow, hxp, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hsum_lo, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hxp, show 2 * W * (cnt + 1) = 2 * W + 2 * W * cnt by ring, pow_add]
      nlinarith [show 0 < 2 ^ (2 * W) by positivity]
    · intro i hi
      cases i with
      | zero => simpa [hx'_mod] using (by omega : x % 2 ^ W + (x >>> W) % 2 ^ W ≤ 2 * bound)
      | succ j =>
        rw [show (j + 1) * (2 * W) = 2 * W + j * (2 * W) by ring,
          ← shiftRight_add (swarStep mask W x) (2 * W) (j * (2 * W)), hx'_div]
        exact hlanes'_hi j (by omega)
    · dsimp [laneSum]
      rw [hx'_mod, hx'_div, hsum_hi]
      have hl_unfold : laneSum W (2 * (cnt + 1)) x =
          x % 2 ^ W + ((x >>> W) % 2 ^ W + laneSum W (2 * cnt) (x >>> (W + W))) := by
        rw [show 2 * (cnt + 1) = (2 * cnt + 1) + 1 by omega]
        dsimp [laneSum]
        rw [shiftRight_add x W W]
      have hxr : x_hi = x >>> (W + W) := congrArg (x >>> ·) (by omega)
      rw [hl_unfold, ← hxr]
      ring

private def popBits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => popBits x n + if x.testBit n then 1 else 0

private lemma popBits_shiftRight (x : ℕ) :
    ∀ n, popBits (x >>> 1) n + (if x.testBit 0 then 1 else 0) = popBits x (n + 1)
  | 0 => by simp [popBits]
  | n + 1 => by
    have ih := popBits_shiftRight x n
    have h1 : popBits (x >>> 1) (n + 1) =
        popBits (x >>> 1) n + if x.testBit (n + 1) then 1 else 0 := by
      rw [popBits, Nat.testBit_shiftRight, show 1 + n = n + 1 by omega]
    have h2 : popBits x (n + 2) = popBits x (n + 1) + if x.testBit (n + 1) then 1 else 0 := rfl
    rw [h1, h2, ← ih]
    omega

private lemma laneSum_one_eq_popBits : ∀ n x, laneSum 1 n x = popBits x n
  | 0, _ => rfl
  | n + 1, x => by
    dsimp [laneSum]
    have hx0 : x % 2 = if x.testBit 0 then 1 else 0 := by
      have htb := Nat.testBit_mod_two_pow x 1 0
      simp only [pow_one] at htb
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [h] at htb ⊢
      · simp [h] at htb ⊢
    rw [hx0, laneSum_one_eq_popBits n (x >>> 1)]
    calc (if x.testBit 0 then 1 else 0) + popBits (x >>> 1) n
        = popBits (x >>> 1) n + (if x.testBit 0 then 1 else 0) := Nat.add_comm _ _
      _ = popBits x (n + 1) := popBits_shiftRight x n

private lemma lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [pow_succ']
    omega

private lemma swar_stage (k : ℕ) (hk : k ≤ 13) (x : ℕ)
    (hx : x < 2 ^ 16384)
    (hlanes : ∀ i < 2 ^ (14 - k), (x >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) :
    let x' := swarStep (mkSwarMask k) (2 ^ k) x
    x' < 2 ^ 16384 ∧
    (∀ i < 2 ^ (13 - k), (x' >>> (i * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) ≤ 2 ^ (k + 1)) ∧
    laneSum (2 ^ (k + 1)) (2 ^ (13 - k)) x' = laneSum (2 ^ k) (2 ^ (14 - k)) x := by
  have hpow : 2 * 2 ^ k * 2 ^ (13 - k) = 16384 := by
    calc
      2 * 2 ^ k * 2 ^ (13 - k) = 2 * (2 ^ k * 2 ^ (13 - k)) := by ring
      _ = 2 * 2 ^ (k + (13 - k)) := by rw [← pow_add]
      _ = 2 * 2 ^ 13 := by rw [Nat.add_sub_cancel' hk]
      _ = 16384 := by decide
  have hexp : 2 * 2 ^ (13 - k) = 2 ^ (14 - k) := by
    rw [show 14 - k = (13 - k) + 1 by omega, pow_succ']
  have h2W : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  have hlt_bnd : 2 * 2 ^ k < 2 ^ (2 * 2 ^ k) := lt_two_pow_self (2 * 2 ^ k)
  have hx' : x < 2 ^ (2 * 2 ^ k * 2 ^ (13 - k)) := by rwa [hpow]
  have hm_lo : ∀ j < 2 * 2 ^ k * 2 ^ (13 - k),
      (mkSwarMask k).testBit j = decide (j % (2 * 2 ^ k) < 2 ^ k) := by
    intro j hj
    rw [hpow] at hj
    rw [mkSwarMask_testBit k hk j, if_pos hj]
  have hm_hi : ∀ j, 2 * 2 ^ k * 2 ^ (13 - k) ≤ j → (mkSwarMask k).testBit j = false := by
    intro j hj
    rw [hpow] at hj
    rw [mkSwarMask_testBit k hk j, if_neg (by omega)]
  have hlanes' : ∀ i < 2 * 2 ^ (13 - k), (x >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k := by
    intro i hi; exact hlanes i (by omega)
  have hres := laneSum_step_aux (2 ^ k) (by positivity) (2 ^ (13 - k)) (2 ^ k) x (mkSwarMask k)
    hlt_bnd hx' hlanes' hm_lo hm_hi
  rw [hpow, h2W, hexp] at hres
  exact hres

private lemma swarMask_eq (k : ℕ) (hk : k ≤ 13) : swarMask k = mkSwarMask k := by
  interval_cases k <;> rfl

private lemma swarShift_eq (k : ℕ) (hk : k ≤ 13) : swarShift k = 2 ^ k := by
  interval_cases k <;> rfl

private lemma swarRun_spec (x : ℕ) (hx : x < 2 ^ 16384) :
    ∀ k ≤ 14,
      swarRun x k < 2 ^ 16384 ∧
      (∀ i < 2 ^ (14 - k), (swarRun x k >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) ∧
      laneSum (2 ^ k) (2 ^ (14 - k)) (swarRun x k) = popBits x 16384
  | 0, _ => by
    refine ⟨hx, ?_, ?_⟩
    · intro i _
      have : (x >>> (i * 2 ^ 0)) % 2 ^ (2 ^ 0) < 2 := Nat.mod_lt _ (by decide)
      omega
    · dsimp [swarRun]
      exact laneSum_one_eq_popBits 16384 x
  | k + 1, hk => by
    obtain ⟨hxk, hlk, hsk⟩ := swarRun_spec x hx k (by omega)
    obtain ⟨hx', hl', hs'⟩ := swar_stage k (by omega) (swarRun x k) hxk hlk
    have hrun : swarRun x (k + 1) = swarStep (mkSwarMask k) (2 ^ k) (swarRun x k) := by
      dsimp [swarRun]
      rw [swarMask_eq k (by omega), swarShift_eq k (by omega)]
    have hsub : 14 - (k + 1) = 13 - k := by omega
    rw [hrun, hsub]
    exact ⟨hx', hl', by rw [hs', hsk]⟩

private lemma swarPop_eq {x : ℕ} (hx : x < 2 ^ 16384) : swarPop x = popBits x 16384 := by
  obtain ⟨h14, _, hsum⟩ := swarRun_spec x hx 14 le_rfl
  dsimp [swarPop]
  have hfinal : laneSum (2 ^ 14) (2 ^ 0) (swarRun x 14) = swarRun x 14 := by
    rw [pow_zero]
    dsimp [laneSum]
    exact Nat.mod_eq_of_lt h14
  rw [← hfinal, hsum]

private def countRange (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => countRange B len + if (B + len).Prime then 1 else 0

private lemma count_prime_add (B : ℕ) :
    ∀ len, Nat.count Nat.Prime (B + len) = Nat.count Nat.Prime B + countRange B len
  | 0 => rfl
  | len + 1 => by
    rw [← Nat.add_assoc, Nat.count_succ, count_prime_add B len, countRange, Nat.add_assoc]

private lemma popBits_mask_eq {B inv : ℕ} (hinv_lt : inv < 2 ^ 16384)
    (hinv_spec : ∀ i < 16384, inv.testBit i = true ↔ (B + i).Prime)
    {len : ℕ} (hlen : len ≤ 16384) :
    swarPop (inv &&& ((1 <<< len) - 1)) = countRange B len := by
  set y := inv &&& ((1 <<< len) - 1)
  have hy_lt : y < 2 ^ 16384 := by
    have hmod : y % 2 ^ 16384 = y := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 16384
      · simp [hi]
      · have hf : inv.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, y, Nat.testBit_and, hf]
    rw [← hmod]
    exact Nat.mod_lt _ (by positivity)
  rw [swarPop_eq hy_lt]
  have hpop : ∀ n ≤ 16384, popBits y n = countRange B (min n len) := by
    intro n hn
    induction n with
    | zero => simp [popBits, countRange]
    | succ m ih =>
      have ihm := ih (by omega)
      dsimp [popBits]
      rw [ihm]
      by_cases hml : m < len
      · have hmin : min (m + 1) len = m + 1 := by omega
        have hmin0 : min m len = m := by omega
        rw [hmin, hmin0, countRange]
        have hbit : y.testBit m = true ↔ (B + m).Prime := by
          simp only [y, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, _⟩; exact (hinv_spec m (by omega)).mp h1
          · intro hp; exact ⟨(hinv_spec m (by omega)).mpr hp, hml⟩
        by_cases hp : (B + m).Prime
        · have hb : y.testBit m = true := hbit.mpr hp
          simp [hp, hb]
        · have hb : y.testBit m = false := by cases hc : y.testBit m <;> simp_all
          simp [hp, hb]
      · have hmin : min (m + 1) len = len := by omega
        have hmin0 : min m len = len := by omega
        rw [hmin, hmin0]
        have hf : y.testBit m = false := by
          simp [y, Nat.shiftLeft_eq, one_mul, show ¬ (m < len) by omega]
        simp [hf]
  simpa [hlen] using hpop 16384 le_rfl

private lemma popBits_full_eq {B inv : ℕ} (hinv_lt : inv < 2 ^ 16384)
    (hinv_spec : ∀ i < 16384, inv.testBit i = true ↔ (B + i).Prime) :
    swarPop inv = countRange B 16384 := by
  rw [swarPop_eq hinv_lt]
  have hpop : ∀ n ≤ 16384, popBits inv n = countRange B n := by
    intro n hn
    induction n with
    | zero => simp [popBits, countRange]
    | succ m ih =>
      dsimp [popBits, countRange]
      rw [ih (by omega)]
      by_cases hp : (B + m).Prime
      · have hb : inv.testBit m = true := (hinv_spec m (by omega)).mpr hp
        simp [hp, hb]
      · have hb : inv.testBit m = false := by cases hc : inv.testBit m <;> simp_all
        simp [hp, hb]
  exact hpop 16384 le_rfl

private def segInv (b : ℕ) : ℕ :=
  if b == 0 then segInvZero else segInvHi (16384 * b)

private lemma segInv_spec {b : ℕ} (hb : b < 660) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 10817521 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

private def checkQueryList (inv cnt base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, k) :: rest =>
    let m := k * n
    let off := m - base
    let pc := cnt + swarPop (inv &&& ((1 <<< (off + 1)) - 1))
    Nat.ble base m && Nat.blt m (base + 16384) &&
    Nat.beq (pc % n) 0 && checkQueryList inv cnt base rest

private lemma checkQueryList_sound {b inv cnt : ℕ}
    (hb : b < 660) (hinv_eq : inv = segInv b)
    (hcnt : Nat.count Nat.Prime (16384 * b) = cnt) :
    ∀ qs : List (ℕ × ℕ), checkQueryList inv cnt (16384 * b) qs = true →
      ∀ p ∈ qs, p.1 ∣ Nat.primeCounting (p.2 * p.1)
  | [], _, _, hp => by simp at hp
  | (n, k) :: rest, hchk, p, hp => by
    dsimp [checkQueryList] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨hlo, hhi⟩, hdvd⟩, hrest⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · rcases segInv_spec hb with ⟨hlt, hspec⟩
      rw [← hinv_eq] at hlt hspec
      have hdiv : (cnt + swarPop (inv &&& ((1 <<< (k * n - 16384 * b + 1)) - 1))) % n = 0 :=
        Nat.eq_of_beq_eq_true hdvd
      have hpop := popBits_mask_eq hlt hspec (show k * n - 16384 * b + 1 ≤ 16384 by omega)
      have hpc : Nat.primeCounting (k * n) = cnt + swarPop (inv &&& ((1 <<< (k * n - 16384 * b + 1)) - 1)) := by
        rw [Nat.primeCounting, Nat.primeCounting',
          show k * n + 1 = 16384 * b + (k * n - 16384 * b + 1) by omega,
          count_prime_add, hcnt, hpop]
      rw [hpc]
      exact Nat.dvd_of_mod_eq_zero hdiv
    · exact checkQueryList_sound hb hinv_eq hcnt rest hrest p hp_rest

private def checkBuckets (b cnt : ℕ) : List (List (ℕ × ℕ)) → Option ℕ
  | [] => some cnt
  | qs :: rest =>
    let inv := segInv b
    if checkQueryList inv cnt (16384 * b) qs then
      checkBuckets (b + 1) (cnt + swarPop inv) rest
    else none

private lemma checkBuckets_append :
    ∀ b cnt A B out,
      checkBuckets b cnt A = some out →
      checkBuckets b cnt (A ++ B) = checkBuckets (b + A.length) out B
  | b, cnt, [], B, out, hA => by
    simp only [checkBuckets, Option.some.injEq] at hA
    subst hA
    simp
  | b, cnt, qs :: A', B, out, hA => by
    dsimp [checkBuckets] at hA ⊢
    by_cases hq : checkQueryList (segInv b) cnt (16384 * b) qs = true
    · rw [if_pos hq] at hA ⊢
      have hrec := checkBuckets_append (b + 1) (cnt + swarPop (segInv b)) A' B out hA
      simpa [Nat.add_assoc, Nat.add_comm 1 A'.length] using hrec
    · rw [if_neg hq] at hA
      contradiction

private lemma checkBuckets_sound :
    ∀ bs b cnt out,
      b + bs.length ≤ 660 →
      Nat.count Nat.Prime (16384 * b) = cnt →
      checkBuckets b cnt bs = some out →
      ∀ p ∈ bs.flatten, p.1 ∣ Nat.primeCounting (p.2 * p.1)
  | [], _, _, _, _, _, hchk, p, hp => by simp at hp
  | qs :: rest, b, cnt, out, hlen, hcnt, hchk, p, hp => by
    dsimp [checkBuckets] at hchk
    by_cases hq : checkQueryList (segInv b) cnt (16384 * b) qs = true
    · rw [if_pos hq] at hchk
      rcases segInv_spec (b := b) (by simp only [List.length_cons] at hlen; omega) with ⟨hlt, hspec⟩
      have hcnt' : Nat.count Nat.Prime (16384 * (b + 1)) = cnt + swarPop (segInv b) := by
        have hpop := popBits_full_eq hlt hspec
        rw [show 16384 * (b + 1) = 16384 * b + 16384 by ring, count_prime_add, hcnt, hpop]
      simp only [List.flatten_cons, List.mem_append] at hp
      rcases hp with hp_q | hp_r
      · exact checkQueryList_sound (b := b) (by simp only [List.length_cons] at hlen; omega) rfl hcnt qs hq p hp_q
      · exact checkBuckets_sound rest (b + 1) (cnt + swarPop (segInv b)) out (by simp only [List.length_cons] at hlen; omega) hcnt' hchk p hp_r
    · rw [if_neg hq] at hchk
      contradiction

private def checkKSmall : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, k) :: rest =>
    Nat.blt 0 k && Nat.blt k 16384 &&
    Nat.blt (swarPop (segInvZero &&& ((1 <<< (k + 1)) - 1))) n &&
    checkKSmall rest

private lemma count_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.count Nat.Prime a ≤ Nat.count Nat.Prime b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Nat.count_succ]; omega

private lemma lt_nth_prime_of_pc_lt {n k : ℕ} (hn : 0 < n) (hpc : Nat.primeCounting k < n) :
    k < Nat.nth Nat.Prime (n - 1) := by
  by_contra hle
  have hle' : Nat.nth Nat.Prime (n - 1) ≤ k := by omega
  have hcn : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n := by
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) ≤ Nat.count Nat.Prime (k + 1) :=
    count_le_of_le (by omega)
  rw [hcn] at hmono
  change n ≤ Nat.primeCounting k at hmono
  omega

private lemma checkKSmall_sound :
    ∀ qs : List (ℕ × ℕ), checkKSmall qs = true →
      ∀ p ∈ qs, 0 < p.1 → 0 < p.2 ∧ p.2 < Nat.nth Nat.Prime (p.1 - 1)
  | [], _, _, hp, _ => by simp at hp
  | (n, k) :: rest, hchk, p, hp, hpos => by
    dsimp [checkKSmall] at hchk
    simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨hk0, hk_lt⟩, hpc⟩, hrest⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · have hpop := popBits_mask_eq (B := 0) segInvZero_lt (fun i hi => by simpa using segInvZero_testBit hi) (show k + 1 ≤ 16384 by omega)
      have hcount0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
      have hpc' : Nat.primeCounting k < n := by
        rw [Nat.primeCounting, Nat.primeCounting', show k + 1 = 0 + (k + 1) by omega,
          count_prime_add 0 (k + 1), hcount0, Nat.zero_add, ← hpop]
        exact hpc
      exact ⟨hk0, lt_nth_prime_of_pc_lt hpos hpc'⟩
    · exact checkKSmall_sound rest hrest p hp_rest hpos

private def bChunk0 : List (List (ℕ × ℕ)) :=
  [[(1051, 8), (1053, 8), (1055, 8), (1057, 8), (1058, 8), (1059, 8)], [], [(1028, 38), (1031,
   38), (1032, 38), (1035, 38), (1036, 38), (1037, 38), (1038, 38), (1175, 28), (1176, 28),
   (1177, 28), (1185, 28), (1187, 28), (1201, 28)], [(1077, 60), (1080, 49), (1081, 49), (1082,
   49), (1293, 50), (1294, 50), (1295, 39), (1296, 39)], [(1256, 61)], [(1147, 83), (1149, 83),
   (1152, 83), (1197, 72), (1203, 72)], [(1085, 94), (1090, 94), (1092, 94), (1191, 95), (1193,
   95)], [(1224, 107)], [(1010, 140), (1012, 140), (1013, 140), (1016, 140), (1239, 119)],
   [(1240, 119), (1241, 131), (1242, 119), (1246, 131)], [(1156, 142), (1157, 142), (1158,
   142)], [(1065, 177), (1144, 166)], [(1048, 201), (1127, 178), (1206, 167), (1212, 167)],
   [(1011, 225), (1173, 191), (1174, 191), (1262, 180), (1264, 180)], [(1128, 215), (1233, 192),
   (1234, 192)], [(1104, 227), (1106, 227), (1188, 216), (1209, 204)]]

private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 23000 := by
  decide +kernel

private def bChunk1 : List (List (ℕ × ℕ)) :=
  [[(1067, 251), (1134, 240), (1138, 240)], [(1084, 264)], [(1117, 265), (1227, 242)], [(1004,
   325), (1039, 301), (1255, 255), (1257, 255)], [(1089, 302), (1159, 291), (1270, 268)],
   [(1100, 315), (1202, 292), (1204, 292), (1238, 280)], [(1103, 328), (1245, 293)], [(1078,
   353), (1207, 318)], [(1001, 402)], [(1290, 320)], [(1026, 416), (1087, 405), (1150, 381),
   (1186, 369), (1258, 345), (1263, 345)], [(1259, 358)], [], [(1003, 480), (1083, 444), (1179,
   408), (1180, 408)], [(1023, 494), (1107, 445), (1178, 421)], [(1043, 495)]]

private lemma chkB1 : checkBuckets 16 23000 bChunk1 = some 43390 := by
  decide +kernel

private def bChunk2 : List (List (ℕ × ℕ)) :=
  [[(1243, 423), (1284, 411)], [(1154, 473)], [(1019, 560), (1183, 474)], [(1073, 536), (1247,
   463)], [(1007, 599), (1093, 550), (1280, 464)], [(1027, 600), (1054, 588), (1230, 502)], [],
   [(1024, 627), (1079, 603), (1116, 578), (1148, 566)], [(1109, 591), (1137, 579), (1251,
   530)], [(1030, 654), (1112, 618)], [(1040, 668), (1131, 619), (1143, 606)], [(1074, 670),
   (1249, 570), (1285, 558)], [(1135, 646), (1223, 596), (1261, 584)], [(1049, 709), (1211,
   609)], [(1020, 748), (1129, 673)], [(1015, 761), (1029, 762), (1142, 687), (1195, 649)]]

private lemma chkB2 : checkBuckets 32 43390 bChunk2 = some 62946 := by
  decide +kernel

private def bChunk3 : List (List (ℕ × ℕ)) :=
  [[], [(1006, 801), (1139, 714), (1151, 701), (1194, 676)], [(1169, 702), (1217, 677), (1252,
   665), (1265, 652)], [(1165, 729), (1222, 691)], [(1111, 767)], [(1046, 831), (1110, 794)],
   [(1008, 883), (1076, 833), (1166, 770), (1208, 745)], [(1009, 897), (1291, 708)], [(1133,
   823), (1213, 759), (1248, 747)], [(1018, 925), (1108, 849)], [(1041, 927), (1098, 876)],
   [(1253, 775)], [(1099, 904), (1237, 802)], [(1119, 905), (1141, 879)], [], [(1097, 945),
   (1215, 856), (1216, 856)]]

private lemma chkB3 : checkBuckets 48 62946 bChunk3 = some 82025 := by
  decide +kernel

private def bChunk4 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [(1226, 912)], [(1025, 1106), (1068, 1068), (1105, 1029), (1113, 1030)],
   [(1287, 902)], [(1095, 1070), (1132, 1031), (1184, 993), (1244, 941)], [(1122, 1058)],
   [(1161, 1033), (1170, 1034)], [], [(1168, 1062)], [(1034, 1205), (1210, 1037)], [(1005,
   1258), (1292, 986)], [(1130, 1143)], []]

private lemma chkB4 : checkBuckets 64 82025 bChunk4 = some 100786 := by
  decide +kernel

private def bChunk5 : List (List (ℕ × ℕ)) :=
  [[], [(1136, 1172), (1205, 1107)], [(1071, 1265), (1120, 1213)], [(1172, 1161)], [], [(1056,
   1320), (1182, 1190)], [(1042, 1361)], [], [], [(1061, 1377), (1086, 1351)], [(1094, 1352)],
   [(1279, 1169)], [(1214, 1249)], [(1115, 1368), (1274, 1197)], [(1219, 1264), (1300, 1185)],
   [(1276, 1226)]]

private lemma chkB5 : checkBuckets 80 100786 bChunk5 = some 119268 := by
  decide +kernel

private def bChunk6 : List (List (ℕ × ℕ)) :=
  [[], [(1033, 1545)], [], [], [(1069, 1535)], [], [], [], [(1102, 1553)], [(1192, 1448), (1275,
   1355)], [], [(1268, 1383)], [(1088, 1638), (1288, 1385)], [], [(1017, 1787), (1278, 1413)],
   []]

private lemma chkB6 : checkBuckets 96 119268 bChunk6 = some 137524 := by
  decide +kernel

private def bChunk7 : List (List (ℕ × ℕ)) :=
  [[], [], [], [(1045, 1805)], [], [], [], [(1299, 1501)], [(1021, 1932), (1125, 1758)], [(1091,
   1826), (1155, 1718)], [(1229, 1639)], [(1044, 1935)], [], [(1297, 1588)], [(1002, 2074),
   (1126, 1845)], [(1066, 1953), (1260, 1657)]]

private lemma chkB7 : checkBuckets 112 137524 bChunk7 = some 155611 := by
  decide +kernel

private def bChunk8 : List (List (ℕ × ℕ)) :=
  [[], [], [], [(1072, 2012)], [(1124, 1932), (1269, 1716)], [], [], [(1118, 1990)], [], [(1289,
   1748)], [], [], [], [], [], [(1273, 1849)]]

private lemma chkB8 : checkBuckets 128 155611 bChunk8 = some 173514 := by
  decide +kernel

private def bChunk9 : List (List (ℕ × ℕ)) :=
  [[(1123, 2108)], [(1189, 2000)], [], [(1050, 2302)], [], [], [(1153, 2142), (1181, 2087)], [],
   [(1282, 1953)], [(1225, 2049)], [(1101, 2296)], [], [], [], [], []]

private lemma chkB9 : checkBuckets 144 173514 bChunk9 = some 191308 := by
  decide +kernel

private def bChunk10 : List (List (ℕ × ℕ)) :=
  [[(1052, 2494), (1160, 2261)], [], [], [], [(1070, 2512), (1236, 2183), (1267, 2128), (1272,
   2114)], [(1096, 2472), (1190, 2280)], [(1163, 2350)], [], [], [], [(1022, 2740), (1283,
   2175)], [(1140, 2465)], [], [(1114, 2549)], [], [(1062, 2703), (1221, 2359)]]

private lemma chkB10 : checkBuckets 160 191308 bChunk10 = some 209014 := by
  decide +kernel

private def bChunk11 : List (List (ℕ × ℕ)) :=
  [[], [(1199, 2430)], [(1298, 2251)], [(1063, 2763)], [(1171, 2530)], [(1145, 2600)], [], [],
   [(1064, 2838)], [(1286, 2369)], [], [], [], [(1232, 2525)], [], []]

private lemma chkB11 : checkBuckets 176 209014 bChunk11 = some 226549 := by
  decide +kernel

private def bChunk12 : List (List (ℕ × ℕ)) :=
  [[(1277, 2472)], [], [], [], [(1196, 2698)], [], [(1231, 2644)], [], [], [], [], [(1254,
   2663)], [], [], [], []]

private lemma chkB12 : checkBuckets 192 226549 bChunk12 = some 244069 := by
  decide +kernel

private def bChunk13 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [(1075, 3381)], [], []]

private lemma chkB13 : checkBuckets 208 244069 bChunk13 = some 261378 := by
  decide +kernel

private def bChunk14 : List (List (ℕ × ℕ)) :=
  [[(1200, 3061)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB14 : checkBuckets 224 261378 bChunk14 = some 278737 := by
  decide +kernel

private def bChunk15 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB15 : checkBuckets 240 278737 bChunk15 = some 295947 := by
  decide +kernel

private def bChunk16 : List (List (ℕ × ℕ)) :=
  [[], [], [(1121, 3772)], [], [], [], [], [], [(1047, 4134)], [], [(1146, 3810)], [(1060,
   4138), (1228, 3569)], [], [], [], []]

private lemma chkB16 : checkBuckets 256 295947 bChunk16 = some 313085 := by
  decide +kernel

private def bChunk17 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [(1235, 3708)], [], [], [], [], [], [], [], [(1014, 4644)]]

private lemma chkB17 : checkBuckets 272 313085 bChunk17 = some 330177 := by
  decide +kernel

private def bChunk18 : List (List (ℕ × ℕ)) :=
  [[], [(1198, 3960), (1218, 3888)], [(1266, 3761)], [], [], [], [], [], [(1164, 4167)], [], [],
   [], [], [], [], []]

private lemma chkB18 : checkBuckets 288 330177 bChunk18 = some 347259 := by
  decide +kernel

private def bChunk19 : List (List (ℕ × ℕ)) :=
  [[], [], [], [(1250, 4034)], [], [], [], [(1220, 4181)], [], [], [], [], [], [], [], []]

private lemma chkB19 : checkBuckets 304 347259 bChunk19 = some 364195 := by
  decide +kernel

private def bChunk20 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB20 : checkBuckets 320 364195 bChunk20 = some 381113 := by
  decide +kernel

private def bChunk21 : List (List (ℕ × ℕ)) :=
  [[], [], [(1162, 4769), (1271, 4365)], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB21 : checkBuckets 336 381113 bChunk21 = some 397906 := by
  decide +kernel

private def bChunk22 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB22 : checkBuckets 352 397906 bChunk22 = some 414771 := by
  decide +kernel

private def bChunk23 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB23 : checkBuckets 368 414771 bChunk23 = some 431502 := by
  decide +kernel

private def bChunk24 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB24 : checkBuckets 384 431502 bChunk24 = some 448182 := by
  decide +kernel

private def bChunk25 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB25 : checkBuckets 400 448182 bChunk25 = some 464881 := by
  decide +kernel

private def bChunk26 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB26 : checkBuckets 416 464881 bChunk26 = some 481615 := by
  decide +kernel

private def bChunk27 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB27 : checkBuckets 432 481615 bChunk27 = some 498177 := by
  decide +kernel

private def bChunk28 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB28 : checkBuckets 448 498177 bChunk28 = some 514705 := by
  decide +kernel

private def bChunk29 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB29 : checkBuckets 464 514705 bChunk29 = some 531252 := by
  decide +kernel

private def bChunk30 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB30 : checkBuckets 480 531252 bChunk30 = some 547712 := by
  decide +kernel

private def bChunk31 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB31 : checkBuckets 496 547712 bChunk31 = some 564163 := by
  decide +kernel

private def bChunk32 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB32 : checkBuckets 512 564163 bChunk32 = some 580619 := by
  decide +kernel

private def bChunk33 : List (List (ℕ × ℕ)) :=
  [[(1167, 7420)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB33 : checkBuckets 528 580619 bChunk33 = some 597016 := by
  decide +kernel

private def bChunk34 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB34 : checkBuckets 544 597016 bChunk34 = some 613334 := by
  decide +kernel

private def bChunk35 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB35 : checkBuckets 560 613334 bChunk35 = some 629686 := by
  decide +kernel

private def bChunk36 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB36 : checkBuckets 576 629686 bChunk36 = some 646005 := by
  decide +kernel

private def bChunk37 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB37 : checkBuckets 592 646005 bChunk37 = some 662226 := by
  decide +kernel

private def bChunk38 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB38 : checkBuckets 608 662226 bChunk38 = some 678426 := by
  decide +kernel

private def bChunk39 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB39 : checkBuckets 624 678426 bChunk39 = some 694716 := by
  decide +kernel

private def bChunk40 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB40 : checkBuckets 640 694716 bChunk40 = some 710976 := by
  decide +kernel

private def bChunk41 : List (List (ℕ × ℕ)) :=
  [[], [], [], [(1281, 8439)]]

private lemma chkB41 : checkBuckets 656 710976 bChunk41 = some 714998 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2 ++ (bChunk3 ++ (bChunk4 ++ (bChunk5 ++ (bChunk6 ++ (bChunk7
    ++ (bChunk8 ++ (bChunk9 ++ (bChunk10 ++ (bChunk11 ++ (bChunk12 ++ (bChunk13 ++ (bChunk14 ++
    (bChunk15 ++ (bChunk16 ++ (bChunk17 ++ (bChunk18 ++ (bChunk19 ++ (bChunk20 ++ (bChunk21 ++
    (bChunk22 ++ (bChunk23 ++ (bChunk24 ++ (bChunk25 ++ (bChunk26 ++ (bChunk27 ++ (bChunk28 ++
    (bChunk29 ++ (bChunk30 ++ (bChunk31 ++ (bChunk32 ++ (bChunk33 ++ (bChunk34 ++ (bChunk35 ++
    (bChunk36 ++ (bChunk37 ++ (bChunk38 ++ (bChunk39 ++ (bChunk40 ++
    (bChunk41)))))))))))))))))))))))))))))))))))))))))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 714998 := by
  dsimp [allBuckets]
  rw [checkBuckets_append 0 _ bChunk0 _ _ chkB0]
  rw [show 0 + bChunk0.length = 16 from rfl]
  rw [checkBuckets_append 16 _ bChunk1 _ _ chkB1]
  rw [show 16 + bChunk1.length = 32 from rfl]
  rw [checkBuckets_append 32 _ bChunk2 _ _ chkB2]
  rw [show 32 + bChunk2.length = 48 from rfl]
  rw [checkBuckets_append 48 _ bChunk3 _ _ chkB3]
  rw [show 48 + bChunk3.length = 64 from rfl]
  rw [checkBuckets_append 64 _ bChunk4 _ _ chkB4]
  rw [show 64 + bChunk4.length = 80 from rfl]
  rw [checkBuckets_append 80 _ bChunk5 _ _ chkB5]
  rw [show 80 + bChunk5.length = 96 from rfl]
  rw [checkBuckets_append 96 _ bChunk6 _ _ chkB6]
  rw [show 96 + bChunk6.length = 112 from rfl]
  rw [checkBuckets_append 112 _ bChunk7 _ _ chkB7]
  rw [show 112 + bChunk7.length = 128 from rfl]
  rw [checkBuckets_append 128 _ bChunk8 _ _ chkB8]
  rw [show 128 + bChunk8.length = 144 from rfl]
  rw [checkBuckets_append 144 _ bChunk9 _ _ chkB9]
  rw [show 144 + bChunk9.length = 160 from rfl]
  rw [checkBuckets_append 160 _ bChunk10 _ _ chkB10]
  rw [show 160 + bChunk10.length = 176 from rfl]
  rw [checkBuckets_append 176 _ bChunk11 _ _ chkB11]
  rw [show 176 + bChunk11.length = 192 from rfl]
  rw [checkBuckets_append 192 _ bChunk12 _ _ chkB12]
  rw [show 192 + bChunk12.length = 208 from rfl]
  rw [checkBuckets_append 208 _ bChunk13 _ _ chkB13]
  rw [show 208 + bChunk13.length = 224 from rfl]
  rw [checkBuckets_append 224 _ bChunk14 _ _ chkB14]
  rw [show 224 + bChunk14.length = 240 from rfl]
  rw [checkBuckets_append 240 _ bChunk15 _ _ chkB15]
  rw [show 240 + bChunk15.length = 256 from rfl]
  rw [checkBuckets_append 256 _ bChunk16 _ _ chkB16]
  rw [show 256 + bChunk16.length = 272 from rfl]
  rw [checkBuckets_append 272 _ bChunk17 _ _ chkB17]
  rw [show 272 + bChunk17.length = 288 from rfl]
  rw [checkBuckets_append 288 _ bChunk18 _ _ chkB18]
  rw [show 288 + bChunk18.length = 304 from rfl]
  rw [checkBuckets_append 304 _ bChunk19 _ _ chkB19]
  rw [show 304 + bChunk19.length = 320 from rfl]
  rw [checkBuckets_append 320 _ bChunk20 _ _ chkB20]
  rw [show 320 + bChunk20.length = 336 from rfl]
  rw [checkBuckets_append 336 _ bChunk21 _ _ chkB21]
  rw [show 336 + bChunk21.length = 352 from rfl]
  rw [checkBuckets_append 352 _ bChunk22 _ _ chkB22]
  rw [show 352 + bChunk22.length = 368 from rfl]
  rw [checkBuckets_append 368 _ bChunk23 _ _ chkB23]
  rw [show 368 + bChunk23.length = 384 from rfl]
  rw [checkBuckets_append 384 _ bChunk24 _ _ chkB24]
  rw [show 384 + bChunk24.length = 400 from rfl]
  rw [checkBuckets_append 400 _ bChunk25 _ _ chkB25]
  rw [show 400 + bChunk25.length = 416 from rfl]
  rw [checkBuckets_append 416 _ bChunk26 _ _ chkB26]
  rw [show 416 + bChunk26.length = 432 from rfl]
  rw [checkBuckets_append 432 _ bChunk27 _ _ chkB27]
  rw [show 432 + bChunk27.length = 448 from rfl]
  rw [checkBuckets_append 448 _ bChunk28 _ _ chkB28]
  rw [show 448 + bChunk28.length = 464 from rfl]
  rw [checkBuckets_append 464 _ bChunk29 _ _ chkB29]
  rw [show 464 + bChunk29.length = 480 from rfl]
  rw [checkBuckets_append 480 _ bChunk30 _ _ chkB30]
  rw [show 480 + bChunk30.length = 496 from rfl]
  rw [checkBuckets_append 496 _ bChunk31 _ _ chkB31]
  rw [show 496 + bChunk31.length = 512 from rfl]
  rw [checkBuckets_append 512 _ bChunk32 _ _ chkB32]
  rw [show 512 + bChunk32.length = 528 from rfl]
  rw [checkBuckets_append 528 _ bChunk33 _ _ chkB33]
  rw [show 528 + bChunk33.length = 544 from rfl]
  rw [checkBuckets_append 544 _ bChunk34 _ _ chkB34]
  rw [show 544 + bChunk34.length = 560 from rfl]
  rw [checkBuckets_append 560 _ bChunk35 _ _ chkB35]
  rw [show 560 + bChunk35.length = 576 from rfl]
  rw [checkBuckets_append 576 _ bChunk36 _ _ chkB36]
  rw [show 576 + bChunk36.length = 592 from rfl]
  rw [checkBuckets_append 592 _ bChunk37 _ _ chkB37]
  rw [show 592 + bChunk37.length = 608 from rfl]
  rw [checkBuckets_append 608 _ bChunk38 _ _ chkB38]
  rw [show 608 + bChunk38.length = 624 from rfl]
  rw [checkBuckets_append 624 _ bChunk39 _ _ chkB39]
  rw [show 624 + bChunk39.length = 640 from rfl]
  rw [checkBuckets_append 640 _ bChunk40 _ _ chkB40]
  rw [show 640 + bChunk40.length = 656 from rfl]
  exact chkB41

private lemma allBuckets_len : allBuckets.length = 660 := by decide +kernel

private def allWitnesses : List (ℕ × ℕ) := allBuckets.flatten

private lemma chkKSmall_ok : checkKSmall allWitnesses = true := by decide +kernel

private lemma allN_ok :
    (List.range' 1001 300).all (fun n => allWitnesses.any (fun p => p.1 == n)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a237614_R1_H2_R1.H1 := by
  intro n hn1 hn2
  have hmem : n ∈ List.range' 1001 300 := List.mem_range'.mpr ⟨n - 1001, by omega, by omega⟩
  have hany := List.all_eq_true.mp allN_ok n hmem
  rw [List.any_eq_true] at hany
  rcases hany with ⟨⟨m, k⟩, hmk, hmeq⟩
  have hmn : m = n := by simpa using hmeq
  subst hmn
  have hk := checkKSmall_sound allWitnesses chkKSmall_ok (m, k) hmk (by omega)
  have hdvd := checkBuckets_sound allBuckets 0 0 714998
    (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (m, k) hmk
  exact ⟨k, hk.1, hk.2, hdvd⟩
