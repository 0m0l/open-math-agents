import OMAReductions.R_oeis_a237656_R1_H2_R1
import Mathlib

-- Step oeis-a237656.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237656.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- A single list of 771 certified values of π(k²) covers every residue for 151 ≤ n ≤ 200.
-- The bound π(835) = 145 implies 1667 < 2 * prime(n + 1) - 2 throughout.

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
  decide (2 ≤ n) && isPrimeTinyAux n 2 41

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 1669) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 41 := by nlinarith
  exact isPrimeTinyAux_sound n 2 41 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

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
    exact isPrimeTiny_complete n hb 2 41 (by decide) h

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
   1637, 1657, 1663, 1667, 1669]

private lemma smallPrimes_complete :
    (List.range 1670).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 1669)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 1669 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 1669) : p ∈ smallPrimes := by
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
    match Nat.ble 18053 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 18053 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 18053 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 18053, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 18053 step
    · dsimp only
      have hpow' : 18053 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 18053 ≤ step := Nat.ble_eq.mp hble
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
    ∀ j < 18053, p ∣ j → (makePeriodMask p).testBit j = true := by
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
    have hq_le : i.minFac ≤ 1669 := by nlinarith [hq_pr.two_le]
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

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 2785561) (hi : i < 16384) :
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
    have hq_le : (B + i).minFac ≤ 1669 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 18053 := by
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

private lemma segInv_spec {b : ℕ} (hb : b < 170) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 2785561 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

private def checkQueryList (inv cnt base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, k) :: rest =>
    let m := n ^ 2
    let off := m - base
    let pc := cnt + swarPop (inv &&& ((1 <<< (off + 1)) - 1))
    Nat.ble base m && Nat.blt m (base + 16384) &&
    Nat.beq pc k && checkQueryList inv cnt base rest

private lemma checkQueryList_sound {b inv cnt : ℕ}
    (hb : b < 170) (hinv_eq : inv = segInv b)
    (hcnt : Nat.count Nat.Prime (16384 * b) = cnt) :
    ∀ qs : List (ℕ × ℕ), checkQueryList inv cnt (16384 * b) qs = true →
      ∀ p ∈ qs, Nat.primeCounting (p.1 ^ 2) = p.2
  | [], _, _, hp => by simp at hp
  | (n, k) :: rest, hchk, p, hp => by
    dsimp [checkQueryList] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨hlo, hhi⟩, hbeq⟩, hrest⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · rcases segInv_spec hb with ⟨hlt, hspec⟩
      rw [← hinv_eq] at hlt hspec
      have heq : (cnt + swarPop (inv &&& ((1 <<< (n ^ 2 - 16384 * b + 1)) - 1))) = k :=
        Nat.eq_of_beq_eq_true hbeq
      have hpop := popBits_mask_eq hlt hspec (show n ^ 2 - 16384 * b + 1 ≤ 16384 by omega)
      have hpc : Nat.primeCounting (n ^ 2) = cnt + swarPop (inv &&& ((1 <<< (n ^ 2 - 16384 * b + 1)) - 1)) := by
        rw [Nat.primeCounting, Nat.primeCounting',
          show n ^ 2 + 1 = 16384 * b + (n ^ 2 - 16384 * b + 1) by omega,
          count_prime_add, hcnt, hpop]
      rw [hpc]
      exact heq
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
      b + bs.length ≤ 170 →
      Nat.count Nat.Prime (16384 * b) = cnt →
      checkBuckets b cnt bs = some out →
      ∀ p ∈ bs.flatten, Nat.primeCounting (p.1 ^ 2) = p.2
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

private lemma pc_small : Nat.primeCounting 835 = 145 := by
  have hpop := popBits_mask_eq (B := 0) segInvZero_lt
    (fun j hj => by simpa using segInvZero_testBit hj) (show 836 ≤ 16384 by decide)
  rw [Nat.primeCounting, Nat.primeCounting', show 835 + 1 = 0 + 836 by rfl,
    count_prime_add 0 836, Nat.count_zero, Nat.zero_add, ← hpop]
  decide +kernel

private def bChunk0 : List (List (ℕ × ℕ)) :=
  [[(1, 0), (2, 2), (3, 4), (4, 6), (5, 9), (6, 11), (7, 15), (8, 18), (9, 22), (10, 25), (11,
   30), (12, 34), (13, 39), (14, 44), (15, 48), (16, 54), (17, 61), (18, 66), (19, 72), (20,
   78), (21, 85), (22, 92), (23, 99), (24, 105), (25, 114), (26, 122), (27, 129), (28, 137),
   (29, 146), (30, 154), (31, 162), (32, 172), (33, 181), (34, 191), (35, 200), (36, 210), (37,
   219), (38, 228), (39, 240), (40, 251), (41, 263), (42, 274), (43, 283), (44, 295), (45, 306),
   (46, 319), (47, 329), (48, 342), (49, 357), (50, 367), (51, 378), (52, 393), (53, 409), (54,
   421), (55, 434), (56, 445), (57, 457), (58, 474), (59, 487), (60, 503), (61, 519), (62, 532),
   (63, 549), (64, 564), (65, 578), (66, 594), (67, 609), (68, 624), (69, 641), (70, 654), (71,
   675), (72, 690), (73, 705), (74, 722), (75, 739), (76, 757), (77, 779), (78, 793), (79, 811),
   (80, 834), (81, 847), (82, 867), (83, 886), (84, 906), (85, 923), (86, 939), (87, 960), (88,
   982), (89, 1000), (90, 1018), (91, 1038), (92, 1058), (93, 1077), (94, 1100), (95, 1121),
   (96, 1142), (97, 1163), (98, 1185), (99, 1208), (100, 1229), (101, 1252), (102, 1274), (103,
   1294), (104, 1315), (105, 1336), (106, 1357), (107, 1381), (108, 1400), (109, 1423), (110,
   1447), (111, 1471), (112, 1498), (113, 1523), (114, 1547), (115, 1572), (116, 1594), (117,
   1617), (118, 1646), (119, 1667), (120, 1686), (121, 1715), (122, 1743), (123, 1766), (124,
   1796), (125, 1821), (126, 1848), (127, 1877)], [(128, 1900), (129, 1924), (130, 1948), (131,
   1976), (132, 2004), (133, 2032), (134, 2057), (135, 2088), (136, 2118), (137, 2141), (138,
   2163), (139, 2190), (140, 2223), (141, 2248), (142, 2281), (143, 2310), (144, 2334), (145,
   2366), (146, 2392), (147, 2426), (148, 2456), (149, 2489), (150, 2515), (151, 2547), (152,
   2580), (153, 2607), (154, 2637), (155, 2672), (156, 2702), (157, 2729), (158, 2757), (159,
   2788), (160, 2818), (161, 2851), (162, 2883), (163, 2915), (164, 2951), (165, 2980), (166,
   3010), (167, 3043), (168, 3076), (169, 3107), (170, 3145), (171, 3178), (172, 3211), (173,
   3241), (174, 3274), (175, 3302), (176, 3338), (177, 3377), (178, 3407), (179, 3436), (180,
   3476), (181, 3512)], [(182, 3551), (183, 3585), (184, 3625), (185, 3656), (186, 3695), (187,
   3731), (188, 3765), (189, 3795), (190, 3834), (191, 3868), (192, 3908), (193, 3945), (194,
   3986), (195, 4018), (196, 4052), (197, 4089), (198, 4127), (199, 4164), (200, 4203), (201,
   4236), (202, 4271), (203, 4313), (204, 4352), (205, 4396), (206, 4436), (207, 4480), (208,
   4515), (209, 4551), (210, 4589), (211, 4627), (212, 4669), (213, 4707), (214, 4743), (215,
   4781), (216, 4821), (217, 4857), (218, 4899), (219, 4942), (220, 4978), (221, 5022)], [(222,
   5065), (223, 5106), (224, 5152), (225, 5191), (226, 5229), (227, 5274), (228, 5318), (229,
   5356), (230, 5397), (231, 5442), (232, 5483), (233, 5522), (234, 5570), (235, 5611), (236,
   5652), (237, 5698), (238, 5743), (239, 5792), (240, 5835), (241, 5882), (242, 5926), (243,
   5968), (244, 6018), (245, 6059), (246, 6101), (247, 6147), (248, 6186), (249, 6232), (250,
   6275), (251, 6320), (252, 6365), (253, 6414), (254, 6454), (255, 6495)], [(256, 6542), (257,
   6595), (258, 6636), (259, 6684), (260, 6735), (261, 6783), (262, 6823), (263, 6869), (264,
   6910), (265, 6960), (266, 7007), (267, 7057), (268, 7108), (269, 7161), (270, 7206), (271,
   7252), (272, 7300), (273, 7351), (274, 7399), (275, 7450), (276, 7499), (277, 7544), (278,
   7594), (279, 7650), (280, 7694), (281, 7743), (282, 7789), (283, 7842), (284, 7891), (285,
   7950), (286, 7999)], [(287, 8053), (288, 8103), (289, 8152), (290, 8198), (291, 8251), (292,
   8303), (293, 8354), (294, 8405), (295, 8452), (296, 8506), (297, 8555), (298, 8600), (299,
   8657), (300, 8713), (301, 8769), (302, 8821), (303, 8870), (304, 8928), (305, 8985), (306,
   9041), (307, 9089), (308, 9147), (309, 9205), (310, 9260), (311, 9309), (312, 9361), (313,
   9416)], [(314, 9466), (315, 9525), (316, 9580), (317, 9631), (318, 9685), (319, 9745), (320,
   9805), (321, 9855), (322, 9907), (323, 9964), (324, 10022), (325, 10077), (326, 10127), (327,
   10191), (328, 10238), (329, 10298), (330, 10353), (331, 10415), (332, 10466), (333, 10523),
   (334, 10580), (335, 10639), (336, 10690), (337, 10756), (338, 10811)], [(339, 10867), (340,
   10921), (341, 10987), (342, 11041), (343, 11098), (344, 11159), (345, 11214), (346, 11274),
   (347, 11335), (348, 11399), (349, 11460), (350, 11522), (351, 11578), (352, 11641), (353,
   11701), (354, 11762), (355, 11823), (356, 11882), (357, 11936), (358, 11998), (359, 12064),
   (360, 12131), (361, 12187), (362, 12248)], [(363, 12307), (364, 12366), (365, 12433), (366,
   12490), (367, 12553), (368, 12613), (369, 12677), (370, 12751), (371, 12813), (372, 12873),
   (373, 12934), (374, 12997), (375, 13062), (376, 13129), (377, 13196), (378, 13255), (380,
   13372), (381, 13435), (382, 13499), (383, 13566)], [(384, 13631), (385, 13692), (386, 13756),
   (387, 13829), (388, 13895), (389, 13960), (390, 14034), (391, 14100), (392, 14164), (393,
   14228), (394, 14293), (395, 14360), (396, 14420), (397, 14490), (398, 14552), (399, 14615),
   (400, 14683), (401, 14752), (402, 14818), (403, 14877), (404, 14951)], [(405, 15018), (406,
   15084), (407, 15146), (408, 15209), (409, 15283), (410, 15346), (411, 15406), (412, 15473),
   (413, 15548), (414, 15613), (415, 15687), (416, 15758), (417, 15823), (418, 15894), (419,
   15953), (420, 16030), (421, 16104), (422, 16165), (423, 16242), (424, 16318)], [(425, 16393),
   (426, 16449), (427, 16522), (428, 16594), (430, 16735), (431, 16813), (432, 16886), (433,
   16964), (434, 17027), (435, 17097), (436, 17175), (437, 17243), (438, 17317), (439, 17388),
   (440, 17463), (441, 17531), (442, 17607), (443, 17678)], [(444, 17746), (445, 17823), (446,
   17897), (447, 17969), (448, 18038), (449, 18108), (450, 18185), (451, 18259), (452, 18324),
   (453, 18399), (454, 18475), (455, 18549), (456, 18627), (457, 18707), (458, 18784), (459,
   18866), (460, 18942), (461, 19012)], [(462, 19084), (463, 19157), (464, 19231), (465, 19304),
   (466, 19373), (467, 19451), (468, 19530), (470, 19688), (471, 19765), (472, 19836), (473,
   19918), (474, 19993), (475, 20074), (476, 20148), (477, 20224), (478, 20301)], [(479, 20385),
   (480, 20476), (482, 20621), (484, 20768), (486, 20919), (488, 21068), (489, 21150), (490,
   21231), (491, 21310), (492, 21395), (493, 21470), (494, 21549), (495, 21634)], [(496, 21714),
   (498, 21876), (499, 21964), (500, 22044), (501, 22115), (502, 22204), (503, 22282), (504,
   22363), (505, 22441), (506, 22529), (507, 22599), (508, 22679), (509, 22765), (510, 22845),
   (511, 22925)]]

private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 23000 := by
  decide +kernel

private def bChunk1 : List (List (ℕ × ℕ)) :=
  [[(512, 23000), (513, 23079), (514, 23168), (515, 23247), (516, 23332), (517, 23415), (518,
   23511), (520, 23676), (521, 23760), (522, 23849), (523, 23925), (524, 24000), (525, 24091),
   (526, 24179), (527, 24258)], [(528, 24341), (529, 24421), (530, 24507), (531, 24601), (532,
   24684), (534, 24856), (535, 24933), (536, 25018), (537, 25089), (538, 25182), (539, 25267),
   (540, 25356), (542, 25516), (543, 25602)], [(544, 25684), (545, 25775), (546, 25855), (547,
   25936), (548, 26020), (549, 26112), (551, 26290), (552, 26380), (553, 26476), (554, 26565),
   (555, 26646), (556, 26734), (557, 26820)], [(558, 26906), (559, 26992), (560, 27082), (561,
   27177), (562, 27261), (564, 27445), (565, 27543), (566, 27641), (567, 27729), (568, 27820),
   (569, 27903), (570, 27996), (572, 28176)], [(573, 28274), (575, 28453), (576, 28546), (577,
   28632), (580, 28904), (581, 29001), (582, 29096), (584, 29269)], [(588, 29636), (589, 29731),
   (590, 29827), (592, 30010), (593, 30103), (594, 30201), (595, 30294), (596, 30397), (597,
   30482), (599, 30667)], [(601, 30835), (602, 30940), (603, 31033), (604, 31126), (605, 31221),
   (606, 31324), (608, 31497), (609, 31587), (610, 31675), (611, 31774), (612, 31864), (613,
   31973)], [(614, 32069), (615, 32157), (617, 32349), (620, 32637), (622, 32830), (623, 32917),
   (624, 33013), (625, 33118), (626, 33216)], [(629, 33525), (630, 33613), (631, 33713), (632,
   33813), (633, 33910), (635, 34094), (636, 34193), (637, 34286), (638, 34373), (639, 34478)],
   [(641, 34681), (642, 34786), (643, 34875), (644, 34978), (646, 35174), (647, 35278), (648,
   35383), (649, 35483), (651, 35684), (652, 35787)], [(653, 35880), (655, 36075), (657, 36287),
   (658, 36398), (659, 36503), (660, 36615), (661, 36714), (662, 36806), (663, 36903), (665,
   37115)], [(667, 37339), (669, 37525), (671, 37728), (674, 38030), (675, 38136), (676, 38236),
   (677, 38337)], [(679, 38538), (680, 38629), (681, 38734), (684, 39053), (685, 39164), (687,
   39387), (688, 39485), (689, 39596)], [(693, 40026), (694, 40132), (695, 40243), (697, 40433),
   (698, 40542)], [(702, 40978), (704, 41202), (707, 41527), (710, 41840), (712, 42065)], [(713,
   42169), (714, 42275), (718, 42701), (719, 42820), (721, 43048), (722, 43157)]]

private lemma chkB1 : checkBuckets 16 23000 bChunk1 = some 43390 := by
  decide +kernel

private def bChunk2 : List (List (ℕ × ℕ)) :=
  [[(725, 43491), (727, 43715), (728, 43823), (730, 44045), (731, 44155), (733, 44381), (734,
   44483)], [(738, 44921), (740, 45137), (742, 45364), (743, 45481), (745, 45704)], [(748,
   46029), (751, 46369), (754, 46706), (757, 47064)], [(758, 47173), (759, 47287), (760, 47406),
   (766, 48100), (767, 48233)], [(769, 48446), (770, 48561), (773, 48916), (774, 49030), (775,
   49145), (778, 49501)], [(784, 50203), (786, 50458), (788, 50685)], [(790, 50916), (792,
   51145), (795, 51489), (796, 51609), (797, 51730), (799, 51967)], [(800, 52074), (804, 52553),
   (805, 52676)], [(810, 53275), (811, 53397), (812, 53514), (814, 53761), (818, 54244)], [(821,
   54614), (823, 54858), (828, 55477)], [(830, 55729), (833, 56100), (837, 56585)], [(841,
   57097), (843, 57356), (844, 57482), (847, 57848), (848, 57963)], [(850, 58225), (854, 58733),
   (855, 58858)], [(860, 59502), (865, 60105), (866, 60236), (868, 60490)], [(871, 60872), (873,
   61145), (875, 61408), (877, 61670)], [(879, 61929), (881, 62182), (883, 62444)]]

private lemma chkB2 : checkBuckets 32 43390 bChunk2 = some 62946 := by
  decide +kernel

private def bChunk3 : List (List (ℕ × ℕ)) :=
  [[(890, 63363), (892, 63632)], [(901, 64820), (902, 64950)], [(906, 65479), (913, 66436)], [],
   [], [(932, 68991), (934, 69264), (938, 69813), (940, 70089)], [(945, 70774), (946, 70913)],
   [(955, 72170)], [(961, 72992)], [(967, 73843)], [(976, 75096), (978, 75374), (981, 75795)],
   [], [(996, 77928), (998, 78208)], [(1001, 78650), (1003, 78941), (1005, 79252)], [(1011,
   80131), (1012, 80273)], [(1016, 80848), (1020, 81433)]]

private lemma chkB3 : checkBuckets 48 62946 bChunk3 = some 82025 := by
  decide +kernel

private def bChunk4 : List (List (ℕ × ℕ)) :=
  [[(1029, 82755)], [], [(1047, 85450)], [(1048, 85597), (1050, 85897)], [(1061, 87572)], [],
   [(1071, 89093)], [(1085, 91282)], [], [], [], [], [], [], [(1135, 99206)], [(1141, 100157)]]

private lemma chkB4 : checkBuckets 64 82025 bChunk4 = some 100786 := by
  decide +kernel

private def bChunk5 : List (List (ℕ × ℕ)) :=
  [[(1150, 101621)], [], [], [(1173, 105383)], [], [], [(1188, 107904)], [], [], [], [], [],
   [(1228, 114739), (1234, 115771)], [], [], []]

private lemma chkB5 : checkBuckets 80 100786 bChunk5 = some 119268 := by
  decide +kernel

private def bChunk6 : List (List (ℕ × ℕ)) :=
  [[], [(1265, 121144)], [], [], [], [], [], [], [], [], [], [(1328, 132521)], [], [], [], []]

private lemma chkB6 : checkBuckets 96 119268 bChunk6 = some 137524 := by
  decide +kernel

private def bChunk7 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB7 : checkBuckets 112 137524 bChunk7 = some 155611 := by
  decide +kernel

private def bChunk8 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB8 : checkBuckets 128 155611 bChunk8 = some 173514 := by
  decide +kernel

private def bChunk9 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private lemma chkB9 : checkBuckets 144 173514 bChunk9 = some 191308 := by
  decide +kernel

private def bChunk10 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [], [], [], [], [(1667, 201942)]]

private lemma chkB10 : checkBuckets 160 191308 bChunk10 = some 202376 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2 ++ (bChunk3 ++ (bChunk4 ++ (bChunk5 ++ (bChunk6 ++ (bChunk7
    ++ (bChunk8 ++ (bChunk9 ++ (bChunk10))))))))))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 202376 := by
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
  exact chkB10

private lemma allBuckets_len : allBuckets.length = 170 := by decide +kernel

private def piSqList := allBuckets.flatten

private lemma piSq_sound {q : ℕ × ℕ} (hq : q ∈ piSqList) :
    Nat.primeCounting (q.1 ^ 2) = q.2 :=
  checkBuckets_sound allBuckets 0 0 202376 (by rw [allBuckets_len])
    (Nat.count_zero _) allBuckets_ok q hq

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/214068 (via LTS Wiki)
-- Credit: @Qwer2077
-- Adapt the residue mask to one common bound on k for the whole interval.
private def resMask (n lim : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (k, c) :: rest, acc =>
    if 1 ≤ k && k < lim then
      resMask n lim rest (acc ||| (1 <<< (c % n)))
    else acc

private theorem resMask_sound {n lim : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (acc r : ℕ),
      (∀ q ∈ L, Nat.primeCounting (q.1 ^ 2) = q.2) →
      (resMask n lim L acc).testBit r = true →
      acc.testBit r = true ∨
        ∃ k : ℕ, 1 ≤ k ∧ k < lim ∧ Nat.primeCounting (k ^ 2) % n = r
  | [], acc, _, _, h => Or.inl h
  | (k, c) :: rest, acc, r, hL, h => by
    simp only [resMask] at h
    split_ifs at h with hk
    · rcases resMask_sound rest _ r (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h with h1 | hex
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with ha | hb
        · exact Or.inl ha
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hreq : c % n = r := by
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
            by_contra hne
            cases hd : r - c % n with
            | zero => omega
            | succ m =>
              rw [hd, Nat.testBit_succ, Nat.div_eq_of_lt (by omega : 1 < 2), Nat.zero_testBit] at hb
              cases hb.2
          have hpc : Nat.primeCounting (k ^ 2) = c := hL (k, c) (List.mem_cons_self ..)
          exact Or.inr ⟨k, hk.1, hk.2, by rw [hpc, hreq]⟩
      · exact Or.inr hex
    · exact Or.inl h

private def checkOneN (n : ℕ) : Bool :=
  let lim := 1668
  let target := (1 <<< n) - 1
  (resMask n lim piSqList 0 &&& target) == target

private def checkRangeN : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => checkOneN n && checkRangeN (n + 1) k

private theorem checkRangeN_sound :
    ∀ (lo k : ℕ), checkRangeN lo k = true →
      ∀ n, lo ≤ n → n < lo + k → 150 < n →
        ∀ r < n, ∃ m : ℕ, 1 ≤ m ∧ m < 2 * Nat.nth Nat.Prime n - 2 ∧
          Nat.primeCounting (m ^ 2) % n = r
  | _, 0, _, _, h1, h2, _, _, _ => by omega
  | lo, k + 1, h, n, h1, h2, hn150, r, hr => by
    simp only [checkRangeN, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · have hc := h.1
      simp only [checkOneN, beq_iff_eq] at hc
      have hpn : 835 < Nat.nth Nat.Prime lo := by
        simpa using lt_nth_prime_of_pc_lt (n := lo + 1) (k := 835) (by omega)
          (by rw [pc_small]; omega)
      have htb_t : ((1 <<< lo) - 1).testBit r = true := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
      have htb_m : (resMask lo 1668 piSqList 0).testBit r = true := by
        have := congrArg (fun z => z.testBit r) hc
        rw [Nat.testBit_and, htb_t, Bool.and_true] at this
        exact this
      rcases resMask_sound piSqList 0 r (fun q hq => piSq_sound hq) htb_m with h0 | ⟨m, hm1, hm2, hm3⟩
      · simp at h0
      · exact ⟨m, hm1, by omega, hm3⟩
    · exact checkRangeN_sound (lo + 1) k h.2 n (by omega) (by omega) hn150 r hr

set_option maxRecDepth 16384 in
private theorem checkRangeN_ok : checkRangeN 151 50 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a237656_R1_H2_R1.H1 := by
  intro n hn hn' r hr
  exact checkRangeN_sound 151 50 checkRangeN_ok n (by omega) (by omega) hn r hr
