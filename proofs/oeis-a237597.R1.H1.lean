import OMAReductions.R_oeis_a237597_R1
import Mathlib

/-!
# A237597 finite range 1 <= n <= 1000 (oeis-a237597.R1.H1)

Proves `OMA.R_oeis_a237597_R1.H1` by certifying primes up to `6,258,688` via a
16,384-bit segmented Eratosthenes bitmask sieve with 14-step SWAR popcount across 16 blocks.

Source: https://oeis.org/A237597
-/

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
  decide (2 ≤ n) && isPrimeTinyAux n 2 50

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 2503) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 50 := by nlinarith
  exact isPrimeTinyAux_sound n 2 50 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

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
    exact isPrimeTiny_complete n hb 2 50 (by decide) h

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

private lemma smallPrimes_complete :
    (List.range 2504).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 2503)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 2503 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 2503) : p ∈ smallPrimes := by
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
    match Nat.ble 18887 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 18887 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 18887 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 18887, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 18887 step
    · dsimp only
      have hpow' : 18887 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 18887 ≤ step := Nat.ble_eq.mp hble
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
    ∀ j < 18887, p ∣ j → (makePeriodMask p).testBit j = true := by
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
    have hq_le : i.minFac ≤ 2503 := by nlinarith [hq_pr.two_le]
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

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 6265009) (hi : i < 16384) :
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
    have hq_le : (B + i).minFac ≤ 2503 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 18887 := by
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

private lemma segInv_spec {b : ℕ} (hb : b < 382) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 6265009 := by omega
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
    (hb : b < 382) (hinv_eq : inv = segInv b)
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
      b + bs.length ≤ 382 →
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

private def bChunk0 : List (List (ℕ × ℕ)) := [[(1, 1), (2, 2), (3, 2), (4, 2), (5, 6), (6, 11), (7, 11), (8, 7), (9, 3), (10, 3), (11, 3), (12, 8), (13, 13), (14, 13), (15, 8), (16, 14), (17, 14), (18, 14), (19, 33), (20, 33), (21, 9), (22, 15), (23, 9), (24, 4), (25, 4), (26, 42), (27, 22), (28, 22), (29, 43), (30, 4), (31, 36), (32, 99), (33, 10), (34, 10), (35, 10), (36, 10), (37, 38), (38, 38), (39, 38), (40, 38), (41, 31), (42, 24), (43, 17), (44, 17), (45, 17), (46, 62), (47, 24), (48, 194), (49, 55), (50, 80), (51, 11), (52, 40), (53, 11), (54, 11), (55, 11), (56, 11), (57, 11), (58, 57), (59, 11), (60, 11), (61, 33), (62, 18), (63, 18), (64, 83), (65, 164), (66, 5), (67, 5), (68, 5), (69, 156), (70, 5), (71, 5), (72, 5), (73, 42), (74, 19), (75, 76), (76, 19), (77, 103), (78, 19), (79, 207), (80, 19), (81, 104), (82, 51), (83, 160), (84, 12), (85, 19), (86, 19), (87, 27), (88, 35), (89, 78), (90, 12), (91, 12), (92, 134), (93, 12), (94, 12), (95, 61), (96, 97), (97, 70), (98, 70), (99, 44), (100, 70), (103, 53), (104, 20), (106, 98), (109, 20), (110, 28), (112, 99), (113, 137), (117, 72), (119, 81), (120, 54), (121, 63), (124, 37), (125, 110), (126, 37), (127, 120), (129, 82), (130, 82), (131, 82), (133, 73), (134, 55), (135, 73), (139, 83), (140, 13), (141, 13), (146, 21), (147, 21), (150, 38), (151, 56), (153, 47), (154, 84), (155, 38), (156, 75), (157, 84), (159, 94), (167, 66), (168, 6), (178, 39), (180, 6), (182, 6), (184, 67), (186, 6), (187, 6), (188, 6), (189, 6), (195, 77), (196, 58), (197, 22), (198, 22), (199, 22), (208, 68), (209, 49), (211, 31), (212, 49), (219, 14), (220, 14), (221, 14), (234, 50), (237, 69), (254, 60), (258, 41), (259, 41), (260, 41), (261, 23), (262, 41), (263, 23), (265, 23), (308, 42), (309, 42), (311, 42), (314, 42), (334, 33), (336, 33), (337, 33), (351, 24), (353, 24), (373, 43), (416, 34), (437, 7), (438, 7), (439, 7), (440, 7), (441, 7), (442, 7), (468, 25), (469, 25), (529, 16), (832, 17)], [(101, 174), (102, 214), (105, 195), (108, 156), (111, 166), (116, 259), (118, 218), (122, 159), (128, 150), (137, 151), (138, 181), (142, 202), (144, 182), (145, 172), (158, 205), (160, 174), (162, 104), (164, 104), (165, 124), (166, 134), (173, 145), (174, 95), (176, 115), (181, 156), (183, 106), (190, 96), (191, 96), (200, 127), (202, 87), (203, 107), (204, 107), (216, 78), (225, 108), (236, 109), (249, 120), (251, 110), (270, 90), (284, 101), (288, 91), (289, 91), (300, 81), (301, 102), (318, 92), (324, 52), (328, 52), (330, 62), (366, 53), (371, 53), (372, 73), (406, 74), (409, 74), (427, 64), (450, 54), (502, 55), (509, 55), (511, 55), (523, 45), (540, 45), (636, 46), (648, 26), (656, 26), (675, 36), (812, 37), (818, 37), (900, 27)], [(107, 308), (115, 342), (123, 302), (132, 273), (136, 306), (148, 266), (163, 269), (169, 217), (171, 217), (172, 228), (177, 261), (207, 190), (213, 191), (214, 191), (224, 160), (227, 192), (229, 171), (230, 171), (235, 140), (244, 194), (245, 194), (246, 151), (257, 152), (266, 163), (271, 153), (272, 153), (275, 153), (276, 153), (278, 164), (279, 175), (280, 132), (292, 154), (294, 112), (296, 133), (327, 124), (344, 114), (345, 114), (346, 114), (355, 125), (392, 84), (395, 84), (414, 95), (415, 95), (454, 96), (477, 86), (479, 86), (488, 97), (490, 97), (492, 97), (493, 97), (514, 76), (516, 76), (518, 76), (519, 76), (531, 87), (560, 66), (561, 66), (583, 77), (584, 77), (588, 56), (687, 57), (688, 57), (690, 57), (692, 57), (709, 68), (907, 48), (908, 48), (911, 48)], [(114, 471), (152, 419), (161, 355), (179, 337), (185, 273), (194, 318), (201, 254), (210, 266), (222, 224), (223, 224), (233, 269), (238, 215), (250, 216), (295, 187), (317, 188), (333, 178), (338, 146), (339, 146), (342, 157), (349, 168), (359, 180), (360, 147), (364, 169), (367, 158), (370, 158), (388, 159), (402, 127), (431, 150), (432, 117), (460, 107), (461, 118), (470, 129), (497, 130), (500, 108), (541, 98), (553, 109), (591, 88), (605, 99), (647, 100), (666, 89), (718, 90), (719, 90), (734, 79), (735, 79), (740, 79), (809, 80), (813, 69), (922, 59), (923, 70)], [(143, 528), (149, 485), (206, 354), (215, 367), (217, 323), (218, 323), (226, 313), (228, 313), (231, 291), (247, 271), (252, 294), (286, 264), (302, 243), (315, 222), (325, 245), (326, 245), (332, 223), (352, 202), (357, 202), (374, 192), (428, 161), (453, 162), (457, 151), (491, 141), (572, 132), (628, 122), (629, 111), (630, 111), (701, 101), (702, 101), (704, 101), (714, 101), (797, 91), (799, 91), (876, 92), (905, 81), (906, 81)], [(192, 453), (205, 479), (232, 370), (240, 394), (243, 349), (253, 362), (268, 364), (273, 353), (287, 321), (291, 321), (304, 277), (329, 268), (375, 260), (383, 249), (384, 249), (399, 216), (401, 216), (434, 195), (464, 185), (480, 197), (527, 176), (551, 154), (576, 166), (585, 155), (625, 156), (658, 134), (681, 123), (847, 103), (853, 103), (854, 103), (938, 104), (975, 93)], [(175, 632), (193, 533), (285, 355), (290, 344), (306, 323), (321, 313), (323, 348), (343, 327), (350, 316), (358, 305), (397, 285), (481, 232), (545, 188), (546, 188), (700, 158), (773, 148), (789, 125), (790, 125), (793, 125), (811, 137), (962, 116), (969, 116)], [(241, 534), (255, 455), (269, 446), (277, 459), (293, 438), (297, 415), (298, 415), (310, 405), (312, 382), (313, 417), (322, 395), (347, 374), (379, 307), (385, 331), (408, 321), (418, 275), (475, 255), (482, 267), (537, 223), (538, 223), (549, 235), (573, 201), (574, 201), (612, 214), (623, 191), (624, 191), (635, 203), (637, 203), (686, 181), (914, 127), (939, 139)], [(256, 561), (274, 517), (281, 483), (335, 408), (393, 355), (413, 357), (419, 322), (435, 335), (473, 290), (483, 279), (505, 280), (506, 280), (508, 280), (520, 281), (552, 247), (589, 225), (619, 226), (663, 204), (669, 204), (670, 204), (671, 204), (723, 182), (725, 182), (766, 183), (838, 161), (843, 161), (889, 150), (949, 151)], [(170, 937), (248, 595), (305, 523), (368, 436), (376, 401), (463, 325), (507, 316), (522, 305), (559, 271), (562, 271), (581, 272), (599, 273), (600, 261), (601, 261), (620, 238), (621, 238), (651, 239), (736, 218), (741, 206), (742, 206)], [(264, 635), (348, 494), (386, 426), (422, 394), (456, 373), (498, 340), (558, 295), (578, 284), (579, 284), (615, 274), (844, 197)], [(242, 786), (303, 619), (363, 532), (389, 475), (458, 409), (484, 399), (567, 344), (568, 320), (592, 309), (639, 287), (664, 288), (726, 266), (839, 221), (882, 222), (940, 199)], [(299, 692), (316, 634), (354, 580), (365, 581), (377, 522), (390, 524), (404, 501), (407, 489), (424, 479), (448, 469), (472, 435), (524, 402), (598, 346), (603, 334), (606, 334), (633, 311), (679, 313), (707, 290), (708, 290), (784, 268), (786, 268)], [(380, 596), (391, 573), (411, 551), (425, 516), (459, 495), (587, 382), (609, 371), (631, 360), (632, 360), (697, 314), (721, 315), (772, 280), (850, 258), (965, 224)], [(267, 867), (282, 848), (361, 655), (398, 599), (443, 543), (489, 486), (564, 430), (617, 384), (627, 372), (650, 361), (815, 294), (893, 259), (918, 260)], [(239, 1081), (382, 646), (396, 648), (403, 612), (471, 546), (485, 535), (501, 499), (594, 432), (659, 374), (695, 376), (737, 353), (761, 329), (782, 330), (783, 330), (785, 330), (796, 318), (806, 306), (819, 319), (942, 273), (943, 273)], [(283, 947), (319, 833), (320, 858), (341, 800), (378, 720), (445, 593), (476, 584), (486, 560), (569, 480), (597, 445), (682, 400), (683, 400), (720, 377), (836, 332), (913, 297), (960, 286)], [(356, 791), (430, 666), (452, 631), (542, 528), (642, 448), (667, 437), (691, 426), (860, 333), (925, 310), (941, 298)], [(340, 914), (400, 775), (487, 611), (760, 392), (848, 358), (986, 312), (999, 300)], [(369, 845), (534, 603), (543, 579), (575, 569), (652, 499), (739, 441), (749, 429)], [(499, 675), (577, 569), (604, 546), (616, 547), (626, 548), (678, 488), (917, 373)], [(362, 995), (381, 910), (495, 700), (550, 630), (595, 596), (602, 584), (610, 572), (660, 525), (685, 514), (699, 515), (762, 455), (825, 420), (990, 350)], [(433, 844), (449, 821), (517, 716), (724, 504), (751, 480), (794, 470), (866, 422), (867, 422), (881, 410)], [(387, 976), (539, 706), (654, 589), (756, 519), (798, 483), (950, 400)]]
private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 33335 := by decide +kernel

private def bChunk1 : List (List (ℕ × ℕ)) := [[(394, 1016), (423, 945), (429, 947), (515, 767), (521, 755), (565, 696), (582, 685), (645, 627), (705, 567), (727, 556), (771, 520), (788, 508), (957, 413)], [(533, 770), (548, 759), (646, 653), (655, 628), (677, 617), (689, 605), (712, 581), (754, 545), (817, 510), (887, 462)], [(410, 1072), (421, 1035), (447, 989), (478, 904), (513, 832), (544, 797), (547, 785), (593, 738), (768, 559), (774, 559), (820, 536), (821, 536), (822, 536), (953, 452), (956, 452), (959, 452)], [(417, 1100), (426, 1076), (496, 907), (556, 825), (763, 584), (792, 560), (823, 549), (834, 550), (852, 538), (859, 525), (933, 490), (937, 477)], [(580, 815), (753, 623), (780, 599), (851, 551), (973, 479)], [(444, 1106), (446, 1067), (590, 816), (680, 708), (703, 684), (757, 636), (888, 553)], [(307, 1638), (614, 819), (869, 578), (996, 506)], [(638, 809), (710, 737), (828, 615), (845, 603), (884, 579)], [(722, 738), (791, 678), (862, 617), (901, 593)], [(466, 1177), (871, 631), (936, 582)], [(467, 1204), (649, 863), (693, 815), (745, 767)], [(530, 1084), (878, 671), (897, 646), (898, 646), (991, 585)], [(420, 1443), (462, 1295), (512, 1160), (571, 1051), (640, 928), (672, 892), (849, 709), (891, 672)], [(436, 1421), (465, 1309), (474, 1311), (586, 1053), (634, 967), (644, 955), (744, 833), (746, 820), (777, 796), (865, 710), (886, 698), (928, 661)], [(405, 1559), (504, 1265), (525, 1189), (731, 872), (765, 822), (829, 761), (879, 711)], [(331, 1956), (716, 911), (992, 652), (993, 652)], [(661, 998), (980, 678)], [(526, 1297), (566, 1198), (570, 1185), (778, 877), (855, 790), (896, 753)], [(528, 1311), (613, 1125), (674, 1040), (764, 916), (769, 903), (808, 853), (841, 829), (954, 730), (955, 730), (961, 717), (981, 705), (983, 705)], [(715, 991)], [(673, 1080), (775, 944), (776, 944)], [(827, 895), (872, 859), (916, 808), (951, 784), (963, 771), (972, 772)], [(510, 1496), (711, 1072), (816, 935)], [(728, 1074), (801, 974)]]
private lemma chkB1 : checkBuckets 24 33335 bChunk1 = some 62946 := by decide +kernel

private def bChunk2 : List (List (ℕ × ℕ)) := [[(412, 1912), (451, 1763), (563, 1413), (755, 1050)], [(503, 1602), (730, 1115), (920, 890), (929, 877)], [(622, 1343), (684, 1217), (944, 878)], [(455, 1846), (536, 1570), (555, 1520), (611, 1382), (833, 1018)], [(770, 1120), (842, 1019), (987, 868)], [(657, 1322), (831, 1045)], [(607, 1463), (837, 1073)], [(795, 1137), (874, 1036)], [(653, 1417), (662, 1405), (750, 1227)], [(554, 1698), (830, 1141), (978, 963)], [(676, 1422), (696, 1384), (743, 1295)], [(804, 1207), (875, 1105), (926, 1055), (979, 991)], [(668, 1476), (767, 1299)], [(787, 1274)], [(924, 1110), (968, 1059)], [(494, 2094), (608, 1712), (988, 1047)], [(890, 1190)], [], [(807, 1360), (863, 1270), (970, 1115)], [(535, 2053)], [(733, 1529), (966, 1156), (976, 1143)], [], [(643, 1790), (706, 1636), (835, 1378), (858, 1353), (964, 1198)], [(781, 1509)]]
private lemma chkB2 : checkBuckets 48 62946 bChunk2 = some 91465 := by decide +kernel

private def bChunk3 : List (List (ℕ × ℕ)) := [[(748, 1587)], [(868, 1396)], [], [(904, 1373)], [], [(532, 2401), (997, 1271)], [(948, 1350), (985, 1312)], [], [(856, 1549)], [(892, 1498)], [(557, 2439), (800, 1681), (826, 1629)], [(732, 1866)], [(857, 1606), (994, 1398)], [(931, 1503)], [], [], [(803, 1809), (883, 1638)], [], [], [(694, 2154), (814, 1839), (895, 1682)], [(902, 1683)], [(947, 1619)], [(885, 1752), (909, 1699), (952, 1634)], []]
private lemma chkB3 : checkBuckets 72 91465 bChunk3 = some 119268 := by decide +kernel

private def bChunk4 : List (List (ℕ × ℕ)) := [[], [], [], [(877, 1865)], [], [(641, 2582), (665, 2504), (919, 1815)], [(935, 1789)], [], [(779, 2204)], [(596, 2896), (946, 1834)], [], [], [(802, 2210)], [], [], [], [(618, 2991), (729, 2537)], [], [(864, 2179)], [], [(873, 2181)], [], [(759, 2559)], [(910, 2159)]]
private lemma chkB4 : checkBuckets 96 119268 bChunk4 = some 146605 := by decide +kernel

private def bChunk5 : List (List (ℕ × ℕ)) := [[], [(805, 2470)], [], [(932, 2163)], [], [(698, 2947)], [(713, 2908)], [(974, 2142)], [(738, 2858), (934, 2251), (998, 2117)], [], [(840, 2551)], [(967, 2228)], [(921, 2350), (995, 2189)], [], [], [], [(758, 2952), (870, 2573)], [(846, 2655)], [], [], [(899, 2565)], [], [], []]
private lemma chkB5 : checkBuckets 120 146605 bChunk5 = some 173514 := by decide +kernel

private def bChunk6 : List (List (ℕ × ℕ)) := [[(927, 2557)], [], [], [], [(894, 2726)], [], [], [(971, 2552)], [], [], [], [], [(989, 2600)], [], [], [(747, 3493)], [], [], [], [], [], [], [], []]
private lemma chkB6 : checkBuckets 144 173514 bChunk6 = some 200167 := by decide +kernel

private def bChunk7 : List (List (ℕ × ℕ)) := [[(880, 3136), (915, 3012)], [(717, 3866)], [(810, 3456)], [], [], [], [], [], [], [], [], [(958, 3067)], [], [(903, 3291)], [], [], [], [], [], [(861, 3577), (945, 3258)], [], [], [], []]
private lemma chkB7 : checkBuckets 168 200167 bChunk7 = some 226549 := by decide +kernel

private def bChunk8 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [(930, 3628)], [], [], [], [(982, 3492)], [], [], [], [], [], []]
private lemma chkB8 : checkBuckets 192 226549 bChunk8 = some 252687 := by decide +kernel

private def bChunk9 : List (List (ℕ × ℕ)) := [[], [], [(752, 4751)], [], [], [(912, 3984)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(977, 3975)], [], [(824, 4768)]]
private lemma chkB9 : checkBuckets 216 252687 bChunk9 = some 278737 := by decide +kernel

private def bChunk10 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private lemma chkB10 : checkBuckets 240 278737 bChunk10 = some 304473 := by decide +kernel

private def bChunk11 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private lemma chkB11 : checkBuckets 264 304473 bChunk11 = some 330177 := by decide +kernel

private def bChunk12 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(1000, 5085)], []]
private lemma chkB12 : checkBuckets 288 330177 bChunk12 = some 355720 := by decide +kernel

private def bChunk13 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private lemma chkB13 : checkBuckets 312 355720 bChunk13 = some 381113 := by decide +kernel

private def bChunk14 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private lemma chkB14 : checkBuckets 336 381113 bChunk14 = some 406315 := by decide +kernel

private def bChunk15 : List (List (ℕ × ℕ)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(984, 6355)]]
private lemma chkB15 : checkBuckets 360 406315 bChunk15 = some 429386 := by decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2 ++ (bChunk3 ++ (bChunk4 ++ (bChunk5 ++ (bChunk6 ++ (bChunk7 ++ (bChunk8 ++ (bChunk9 ++ (bChunk10 ++ (bChunk11 ++ (bChunk12 ++ (bChunk13 ++ (bChunk14 ++ (bChunk15)))))))))))))))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 429386 := by
  dsimp [allBuckets]
  rw [checkBuckets_append 0 _ bChunk0 _ _ chkB0]
  rw [show 0 + bChunk0.length = 24 from rfl]
  rw [checkBuckets_append 24 _ bChunk1 _ _ chkB1]
  rw [show 24 + bChunk1.length = 48 from rfl]
  rw [checkBuckets_append 48 _ bChunk2 _ _ chkB2]
  rw [show 48 + bChunk2.length = 72 from rfl]
  rw [checkBuckets_append 72 _ bChunk3 _ _ chkB3]
  rw [show 72 + bChunk3.length = 96 from rfl]
  rw [checkBuckets_append 96 _ bChunk4 _ _ chkB4]
  rw [show 96 + bChunk4.length = 120 from rfl]
  rw [checkBuckets_append 120 _ bChunk5 _ _ chkB5]
  rw [show 120 + bChunk5.length = 144 from rfl]
  rw [checkBuckets_append 144 _ bChunk6 _ _ chkB6]
  rw [show 144 + bChunk6.length = 168 from rfl]
  rw [checkBuckets_append 168 _ bChunk7 _ _ chkB7]
  rw [show 168 + bChunk7.length = 192 from rfl]
  rw [checkBuckets_append 192 _ bChunk8 _ _ chkB8]
  rw [show 192 + bChunk8.length = 216 from rfl]
  rw [checkBuckets_append 216 _ bChunk9 _ _ chkB9]
  rw [show 216 + bChunk9.length = 240 from rfl]
  rw [checkBuckets_append 240 _ bChunk10 _ _ chkB10]
  rw [show 240 + bChunk10.length = 264 from rfl]
  rw [checkBuckets_append 264 _ bChunk11 _ _ chkB11]
  rw [show 264 + bChunk11.length = 288 from rfl]
  rw [checkBuckets_append 288 _ bChunk12 _ _ chkB12]
  rw [show 288 + bChunk12.length = 312 from rfl]
  rw [checkBuckets_append 312 _ bChunk13 _ _ chkB13]
  rw [show 312 + bChunk13.length = 336 from rfl]
  rw [checkBuckets_append 336 _ bChunk14 _ _ chkB14]
  rw [show 336 + bChunk14.length = 360 from rfl]
  exact chkB15

private lemma allBuckets_len : allBuckets.length = 382 := by decide +kernel

private def allWitnesses : List (ℕ × ℕ) := allBuckets.flatten

private lemma chkKSmall_ok : checkKSmall allWitnesses = true := by decide +kernel

private lemma allN_ok :
    (List.range' 1 1000).all (fun n => allWitnesses.any (fun p => p.1 == n)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a237597_R1.H1 := by
  intro n hn1 hn2
  have hmem : n ∈ List.range' 1 1000 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  have hany := List.all_eq_true.mp allN_ok n hmem
  rw [List.any_eq_true] at hany
  rcases hany with ⟨⟨m, k⟩, hmk, hmeq⟩
  have hmn : m = n := by simpa using hmeq
  subst hmn
  have hk := checkKSmall_sound allWitnesses chkKSmall_ok (m, k) hmk hn1
  have hdvd := checkBuckets_sound allBuckets 0 0 429386 (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (m, k) hmk
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk.1, hk.2⟩, hdvd⟩⟩
