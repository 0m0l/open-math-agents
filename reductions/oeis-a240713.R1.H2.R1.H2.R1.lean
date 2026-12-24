import OMAReductions.R_oeis_a240713_R1_H2_R1

-- Reduction oeis-a240713.R1.H2.R1.H2.R1 of step oeis-a240713.R1.H2.R1.H2
-- Credit: @k-karthik-pai

/- Prove all 499000 cases from 1001 through 500000 simultaneously.
The sieve marks multiples by binary geometric series. A pair p < q of primes
at distance 6 or 12 covers the intersection of two shifts of the surviving
bits, cut off below 2q. Thus both complementary summands are prime and
each named smaller summand is indeed the smaller one.

The same certificate starts a sieve for every larger n by periodicity
through 17. At a later prime, distinguish a common obstruction on one
side from two obstructions on opposite sides. Both remaining conditions
are also necessary for the original tail. -/

namespace OMA.R_oeis_a240713_R1_H2_R1_H2_R1
open OMA.S_oeis_a240713

private theorem stripe {d k i : ℕ} (hd : 0 < d) (hi : i < k) :
    Nat.testBit ((2^(d*k)-1)/(2^d-1)) (d*i) = true := by
  let w := 2^d - 1
  let F := fun j : ℕ => (2^(d*j)-1)/w
  have ht : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have hw : 0 < w := by dsimp [w]; omega
  have ht' : 2^d = w+1 := by dsimp [w]; omega
  have step (j : ℕ) (ih : 2^(d*j) = w*F j + 1) : F (j+1) = 2^d * F j + 1 := by
    apply Nat.div_eq_of_eq_mul_right hw
    apply Nat.sub_eq_of_eq_add
    rw [Nat.mul_succ, pow_add, ih, ht']
    ring
  have eq (j : ℕ) : 2^(d*j) = w * F j + 1 := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [step j ih, Nat.mul_succ, pow_add, ih, ht']
      ring
  change (F k).testBit (d*i) = true
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.mul_zero, Nat.testBit_two_pow_mul_add _ ht, if_pos hd]
      decide
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step k (eq k), Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ,
        if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

private theorem seed_prime {p : ℕ} (hp : p < 10201)
    (h : (if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hc : p.Coprime (Nat.factorial 100) := of_decide_eq_true h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 101 ≤ p.minFac by omega) 2
    omega

private theorem marked {k i bad : ℕ} (lt : i < k) (hit : bad.testBit i = true)
    (survive : (((2^k-1 : ℕ) ^^^ bad).testBit i) = true) : False := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true lt, hit] at survive
  contradiction

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem finite_cover (n : ℕ) (lo : 1000 < n) (hi : n ≤ 500000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      (2*n-p).Prime ∧ (2*n-q).Prime := by
  let geo := fun d k : Nat => (2^(d*k)-1)/(2^d-1)
  let bad := (List.range 999).foldr (fun t u => geo (t+2) (1000000/(t+2)+1) ||| u) 0
  let good := ((2^1000001-1 : Nat) ^^^ bad)
  let rows : List Nat := [
    5, 6, 7, 8, 11, 12, 13, 17, 18, 20, 23, 30, 31, 32, 37, 41, 42, 47, 48, 53, 60, 61, 62, 67, 68,
    72, 73, 83, 90, 97, 98, 101, 102, 103, 107, 128, 131, 138, 140, 151, 152, 157, 167, 168, 173,
    180, 182, 191, 193, 200, 212, 223, 227, 228, 230, 233, 240, 251, 252, 257, 258, 263, 270, 271,
    272, 277, 282, 307, 311, 331, 338, 347, 348, 353, 367, 368, 373, 383, 390, 398, 410, 420, 422,
    432, 433, 443, 450, 457, 461, 468, 480, 488, 492, 503, 510, 541, 557, 558, 563, 571, 587, 588,
    593, 601, 602, 607, 608, 613, 620, 632, 641, 642, 647, 648, 653, 662, 677, 727, 728, 733, 740,
    751, 758, 762, 798, 810, 812, 821, 823, 828, 853, 857, 877, 881, 908, 930, 941, 942, 947, 971,
    972, 977, 991, 998, 1010, 1013, 1020, 1022, 1033, 1040, 1050, 1052, 1063, 1087, 1091, 1092,
    1097, 1098, 1103, 1117, 1118, 1123, 1152, 1181, 1182, 1187, 1202, 1217, 1218, 1223, 1231, 1238,
    1277, 1278, 1280, 1283, 1290, 1291, 1292, 1297, 1301, 1308, 1321, 1361, 1362, 1367, 1423, 1427,
    1428, 1433, 1440, 1447, 1448, 1453, 1460, 1472, 1481, 1482, 1483, 1487, 1488, 1493, 1500, 1512,
    1532, 1543, 1553, 1560, 1568, 1572, 1598, 1601, 1602, 1607, 1608, 1610, 1613, 1621, 1657, 1658,
    1663, 1693, 1698, 1710, 1722, 1741, 1742, 1747, 1748, 1753, 1777, 1778, 1783, 1790, 1812, 1861,
    1862, 1867, 1868, 1871, 1873, 1878, 1890, 1901, 1902, 1907, 1973, 1987, 1988, 1993, 1997, 2000,
    2011, 2018, 2028, 2063, 2070, 2081, 2083, 2088, 2100, 2130, 2131, 2132, 2137, 2142, 2207, 2237,
    2240, 2267, 2270, 2281, 2282, 2287, 2298, 2333, 2340, 2341, 2351, 2371, 2372, 2377, 2378, 2382,
    2383, 2393, 2400, 2411, 2412, 2417, 2441, 2448, 2467, 2532, 2540, 2543, 2551, 2580, 2610, 2622,
    2648, 2657, 2660, 2671, 2672, 2677, 2678, 2683, 2687, 2688, 2693, 2700, 2707, 2708, 2713, 2720,
    2730, 2742, 2778, 2790, 2791, 2792, 2797, 2837, 2851, 2897, 2898, 2903, 2928, 2957, 2958, 2963,
    3000, 3012, 3038, 3050, 3061, 3068, 3083, 3110, 3163, 3170, 3181, 3192, 3203, 3210, 3218, 3251,
    3253, 3260, 3301, 3302, 3307, 3308, 3313, 3320, 3323, 3332, 3348, 3360, 3362, 3407, 3450, 3457,
    3458, 3461, 3463, 3500, 3511, 3518, 3527, 3528, 3530, 3533, 3541, 3548, 3560, 3572, 3582, 3607,
    3631, 3632, 3637, 3660, 3671, 3691, 3698, 3727, 3728, 3733, 3761, 3768, 3797, 3822, 3847, 3852,
    3878, 3908, 3911, 3912, 3917, 3918, 3920, 3923, 3932, 3990, 4002, 4008, 4021, 4051, 4073, 4080,
    4093, 4100, 4128, 4133, 4153, 4211, 4220, 4230, 4232, 4242, 4260, 4262, 4272, 4328, 4338, 4391,
    4410, 4441, 4451, 4482, 4507, 4508, 4513, 4517, 4550, 4591, 4592, 4637, 4640, 4643, 4651, 4652,
    4657, 4673, 4692, 4722, 4783, 4790, 4802, 4903, 4931, 4937, 4958, 4988, 4993, 5010, 5081, 5088,
    5101, 5107, 5108, 5198, 5227, 5273, 5298, 5303, 5387, 5388, 5407, 5413, 5420, 5431, 5443, 5501,
    5557, 5563, 5570, 5640, 5641, 5647, 5653, 5743, 5840, 5850, 5868, 6067, 6080, 6152, 6218, 6258,
    6337, 6361, 6470, 6570, 6608, 6690, 6692, 6872, 6961, 7237, 7541, 7562, 7688, 7717, 7867, 8693,
    8963]
  let mask := fun t : Nat =>
    let p := if t%2=0 then t-1 else t
    let q := if t%2=0 then p+12 else p+6
    let both := (good <<< p) &&& (good <<< q)
    (both >>> (2*q)) <<< (2*q)
  let covered := rows.foldr (fun t u => mask t ||| u) 0
  let goal := geo 2 499000 <<< 2002
  have certified : goal &&& covered = goal := by decide +kernel

  let x := fun t : ℕ => if t%2=0 then t-1 else t
  let y := fun t : ℕ => if t%2=0 then x t+12 else x t+6
  let check := fun p : ℕ =>
    if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))
  have seeds : (rows.all fun t => decide (x t < 10201 ∧ y t < 10201 ∧
      check (x t) = true ∧ check (y t) = true)) = true := by decide +kernel
  have sound (m : ℕ) (hm : 1000 < m) (hu : m ≤ 1000000) (b : good.testBit m = true) :
      m.Prime := by
    by_contra hn
    let d := m.minFac
    have hd : 2 ≤ d := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    have hl : d ≤ 1000 := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < m) hn
      change d ^ 2 ≤ m at h
      by_contra! h'
      have := Nat.pow_le_pow_left (show 1001 ≤ d by omega) 2
      omega
    have hit : bad.testBit m = true := by
      apply (bit_union (List.range 999) (fun t => geo (t+2) (1000000/(t+2)+1)) m).mpr
      refine ⟨d-2, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hd]
      obtain ⟨i,ei⟩ := (show d ∣ m from Nat.minFac_dvd m)
      rw [ei] at hu ⊢
      exact stripe (by omega) (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr
        (by rwa [Nat.mul_comm])))
    exact marked (by omega : m < 1000001) hit b
  have hg : goal.testBit (2*n) = true := by
    change ((geo 2 499000 <<< 2002).testBit (2*n)) = true
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      show 2*n - 2002 = 2*(n-1001) by omega]
    exact ⟨by omega, stripe (by decide) (by omega)⟩
  have hc := congrArg (fun v : ℕ => v.testBit (2*n)) certified
  change (goal &&& covered).testBit (2*n) = goal.testBit (2*n) at hc
  rw [Nat.testBit_and, hg, Bool.true_and] at hc
  obtain ⟨t,ht,hbit⟩ := (bit_union rows mask (2*n)).mp hc
  have seed := List.all_eq_true.mp seeds t ht
  rw [decide_eq_true_eq] at seed
  obtain ⟨hx,hy,hp,hq⟩ := seed
  have gap : y t = x t + 6 ∨ y t = x t + 12 := by dsimp only [y]; split <;> simp
  change (((((good <<< x t) &&& (good <<< y t)) >>> (2*y t)) <<< (2*y t)).testBit (2*n)) = true at hbit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
  obtain ⟨hb,hboth⟩ := hbit
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hb, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true] at hboth
  exact ⟨x t, y t, seed_prime hx hp, seed_prime hy hq, gap, by omega,
    sound _ (by omega) (by omega) hboth.1.2, sound _ (by omega) (by omega) hboth.2.2⟩

/-- The certified interval contains a complete period of the initial sieve. -/
theorem initial (n : ℕ) (lo : 1000 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      ∀ s : ℕ, s.Prime → s ≤ 17 → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q := by
  let a := 1001 + (n-1001) % 255255
  let t := (n-1001) / 255255
  have ha : 1000 < a := by dsimp [a]; omega
  have hb : a ≤ 500000 := by dsimp [a]; omega
  have eq : n = a + 255255*t := by dsimp [a,t]; omega
  obtain ⟨p,q,hp,hq,gap,le,hu,hv⟩ := finite_cover a ha hb
  have primes : ((List.range 18).all fun r => decide (r.Prime → r ∣ 510510)) = true := by
    decide +kernel
  refine ⟨p,q,hp,hq,gap,by omega,?_⟩
  intro s hs hle
  have hdiv := List.all_eq_true.mp primes s (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hdiv
  have lift (x : ℕ) (hx : x ≤ a) (hpr : (2*a-x).Prime) : ¬ s ∣ 2*n-x := by
    intro h
    rw [show 2*n-x = (2*a-x) + 510510*t by omega] at h
    have hd := Nat.dvd_sub h (Nat.dvd_mul_right_of_dvd (hdiv hs) t)
    rw [Nat.add_sub_cancel] at hd
    have := hpr.eq_one_or_self_of_dvd s hd
    have := hs.two_le
    omega
  exact ⟨lift p (by omega) hu,lift q le hv⟩

/-- No new prime blocks all the currently eligible pairs on a single side. -/
def H1 : Prop := ∀ n r : ℕ, 500000 < n → r.Prime → 17 < r → r^2 ≤ 2*n →
  let C := fun p q : ℕ => p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
    ∀ s : ℕ, s.Prime → s < r → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q
  (∃ p q, C p q) →
    (∃ p q, C p q ∧ ¬ r ∣ 2*n-p) ∧ (∃ p q, C p q ∧ ¬ r ∣ 2*n-q)

/-- In the mixed case it suffices to escape two opposite divisibilities. -/
def H2 : Prop := ∀ n r : ℕ, 500000 < n → r.Prime → 17 < r → r^2 ≤ 2*n →
  let C := fun p q : ℕ => p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
    ∀ s : ℕ, s.Prime → s < r → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q
  (∃ p q, C p q ∧ r ∣ 2*n-p) → (∃ p q, C p q ∧ r ∣ 2*n-q) →
    ∃ p q, C p q ∧ ¬ r ∣ 2*n-p ∧ ¬ r ∣ 2*n-q

theorem lift_sieve (one : H1) (mixed : H2) (n : ℕ) (hn : 500000 < n) :
    ∀ b : ℕ, b^2 ≤ 2*n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      ∀ s : ℕ, s.Prime → s ≤ b → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    by_cases small : b ≤ 17
    · obtain ⟨p,q,hp,hq,hg,hl,ht⟩ := initial n (by omega)
      exact ⟨p,q,hp,hq,hg,hl,fun s hs h => ht s hs (h.trans small)⟩
    have big : 17 < b := by omega
    let C := fun p q : ℕ => p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      ∀ s : ℕ, s.Prime → s < b → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q
    have ex : ∃ p q, C p q := by
      obtain ⟨p,q,hp,hq,hg,hl,ht⟩ := ih (b-1) (by omega)
        ((Nat.pow_le_pow_left (Nat.sub_le b 1) 2).trans hb)
      exact ⟨p,q,hp,hq,hg,hl,fun s hs h => ht s hs (by omega)⟩
    by_cases prime : b.Prime
    · have step : ∃ p q, C p q ∧ ¬ b ∣ 2*n-p ∧ ¬ b ∣ 2*n-q := by
        obtain ⟨⟨p,q,hc,hp⟩,⟨u,v,hd,hv⟩⟩ := one n b hn prime big hb ex
        by_cases hq : b ∣ 2*n-q
        · by_cases hu : b ∣ 2*n-u
          · exact mixed n b hn prime big hb ⟨u,v,hd,hu⟩ ⟨p,q,hc,hq⟩
          · exact ⟨u,v,hd,hu,hv⟩
        · exact ⟨p,q,hc,hp,hq⟩
      obtain ⟨p,q,⟨hp,hq,hg,hl,ht⟩,hu,hv⟩ := step
      refine ⟨p,q,hp,hq,hg,hl,?_⟩
      intro s hs hle
      rcases lt_or_eq_of_le hle with lt|rfl
      · exact ht s hs lt
      · exact ⟨hu,hv⟩
    · obtain ⟨p,q,hp,hq,hg,hl,ht⟩ := ex
      refine ⟨p,q,hp,hq,hg,hl,?_⟩
      intro s hs hle
      exact ht s hs (lt_of_le_of_ne hle (fun h => prime (h ▸ hs)))

private theorem normalized (h : OMA.R_oeis_a240713_R1_H2_R1.H2)
    (n r : ℕ) (hn : 500000 < n) (hr : r^2 ≤ 2*n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      ∀ s : ℕ, s.Prime → s ≤ r → ¬ s ∣ 2*n-p ∧ ¬ s ∣ 2*n-q := by
  have small : r < n := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith
  have clear (x y : ℕ) (hy : y.Prime) (hle : x ≤ y) (eq : x+y = 2*n)
      (s : ℕ) (hs : s.Prime) (h : s ≤ r) : ¬ s ∣ 2*n-x := by
    rw [show 2*n-x=y by omega]
    intro hd
    have := hy.eq_one_or_self_of_dvd s hd
    have := hs.two_le
    omega
  obtain ⟨p,u,q,v,⟨hp,hu,hpu,eu⟩,⟨hq,hv,hqv,ev⟩,gap⟩ := h n (by omega)
  have order : (q=p+6 ∨ q=p+12) ∨ (p=q+6 ∨ p=q+12) := by
    rw [abs_eq_max_neg] at gap
    omega
  rcases order with a|a
  · exact ⟨p,q,hp,hq,a,by omega,fun s hs hle =>
      ⟨clear p u hu hpu eu s hs hle,clear q v hv hqv ev s hs hle⟩⟩
  · exact ⟨q,p,hq,hp,a,by omega,fun s hs hle =>
      ⟨clear q v hv hqv ev s hs hle,clear p u hu hpu eu s hs hle⟩⟩

theorem necessary (h : OMA.R_oeis_a240713_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n r hn hr _ hb C _
    obtain ⟨p,q,hp,hq,gap,le,ht⟩ := normalized h n r hn hb
    have hc : C p q := ⟨hp,hq,gap,le,fun s hs hl => ht s hs hl.le⟩
    exact ⟨⟨p,q,hc,(ht r hr le_rfl).1⟩,⟨p,q,hc,(ht r hr le_rfl).2⟩⟩
  · intro n r hn hr _ hb C _ _
    obtain ⟨p,q,hp,hq,gap,le,ht⟩ := normalized h n r hn hb
    have hc : C p q := ⟨hp,hq,gap,le,fun s hs hl => ht s hs hl.le⟩
    exact ⟨p,q,hc,ht r hr le_rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a240713_R1_H2_R1.H2 := by
  intro one mixed n hn
  have ex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q = p+6 ∨ q = p+12) ∧ q ≤ n ∧
      (2*n-p).Prime ∧ (2*n-q).Prime := by
    by_cases h : n ≤ 500000
    · exact finite_cover n hn h
    obtain ⟨p,q,hp,hq,gap,le,ht⟩ := lift_sieve one mixed n (by omega)
      (Nat.sqrt (2*n)) (Nat.sqrt_le' _)
    have factor (m : ℕ) (hlo : n ≤ m) (hhi : m ≤ 2*n) (hm : ¬ m.Prime) :
        m.minFac.Prime ∧ m.minFac ≤ Nat.sqrt (2*n) := by
      exact ⟨Nat.minFac_prime (by omega), Nat.le_sqrt'.mpr
        ((Nat.minFac_sq_le_self (by omega) hm).trans hhi)⟩
    refine ⟨p,q,hp,hq,gap,le,?_,?_⟩
    · by_contra bad
      obtain ⟨ha,hb⟩ := factor (2*n-p) (by omega) (by omega) bad
      exact (ht _ ha hb).1 (Nat.minFac_dvd _)
    · by_contra bad
      obtain ⟨ha,hb⟩ := factor (2*n-q) (by omega) (by omega) bad
      exact (ht _ ha hb).2 (Nat.minFac_dvd _)
  obtain ⟨p,q,hp,hq,gap,le,hu,hv⟩ := ex
  exact ⟨p,2*n-p,q,2*n-q,⟨hp,hu,by omega,by omega⟩,⟨hq,hv,by omega,by omega⟩,
    by rw [abs_eq_max_neg]; omega⟩

end OMA.R_oeis_a240713_R1_H2_R1_H2_R1
