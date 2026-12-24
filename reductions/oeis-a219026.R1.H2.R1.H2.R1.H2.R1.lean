import OMAReductions.R_oeis_a219026_R1_H2_R1_H2_R1

-- Reduction oeis-a219026.R1.H2.R1.H2.R1.H2.R1 of Sun's prime triples
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A219026
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352100
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351545

/- The two translated masks of odd primes intersect at n. The kernel checks
all n from 1151 through 1000000, with no parity condition. For larger n
a table modulo 105 makes BOTH translates rough through 23.
The rows separate squares of p-1, so each further prime can spoil
at most one entry even though it has two opportunities per entry. -/

namespace OMA.R_oeis_a219026_R1_H2_R1_H2_R1_H2_R1
open Finset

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
theorem finite_cover (n : ℕ) (lo : 1150 < n) (hi : n ≤ 1000000) :
    ∃ p : ℕ, p ≤ n ∧ p.Prime ∧ (2*n-p).Prime ∧ (2*n+p-2).Prime := by
  let geo := fun d j : ℕ => (2^(d*j)-1)/(2^d-1)
  -- Bit k represents the odd number 2k+1. The first composite crossed
  -- out for an odd divisor d is 3d, at bit d + d/2.
  let mult := fun d : ℕ => geo d (1005000/d+1) <<< (d + d/2)
  let bad := (List.range 708).foldr (fun t u => mult (2*t+3) ||| u) 0
  let good := ((2^1005001-1 : ℕ) ^^^ bad)
  let rows : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
    409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
    521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
    641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
    757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
    881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
    1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
    1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
    1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307,
    1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
    1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
    1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
    1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759,
    1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
    1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
    2011, 2017, 2027, 2029, 2039, 2053, 2069, 2081, 2083, 2087, 2089, 2111, 2129, 2131, 2137,
    2141, 2143, 2161, 2179, 2203, 2207, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2281, 2287,
    2293, 2297, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2389, 2411, 2417,
    2437, 2441, 2447, 2467, 2473, 2477, 2521, 2531, 2539, 2549, 2551, 2557, 2579, 2591, 2593,
    2617, 2621, 2647, 2657, 2671, 2677, 2687, 2707, 2711, 2731, 2741, 2767, 2791, 2797, 2801,
    2833, 2837, 2851, 2857, 2861, 2887, 2897, 2917, 2927, 2957, 2971, 3001, 3011, 3037, 3041,
    3049, 3061, 3067, 3121, 3137, 3163, 3181, 3187, 3191, 3217, 3221, 3257, 3271, 3307, 3319,
    3343, 3347, 3371, 3391, 3457, 3467, 3491, 3511, 3529, 3557, 3571, 3607, 3617, 3671, 3697,
    3727, 3761, 3767, 3847, 3911, 4231, 4271, 4327, 4397, 4561, 4621]
  let mask := fun p : ℕ =>
    let both := (good <<< (p/2+1)) &&& (good >>> (p/2-1))
    (both >>> p) <<< p
  let covered := rows.foldr (fun p u => mask p ||| u) 0
  let goal := geo 1 998850 <<< 1151
  have certified : goal &&& covered = goal := by decide +kernel
  have seeds : (rows.all fun p => decide (p ≤ 10000 ∧ 3 ≤ p ∧ p%2 = 1 ∧
      (if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))) = true)) =
      true := by decide +kernel
  have sound (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 2010000) (odd : m%2 = 1)
      (b : good.testBit (m/2) = true) : m.Prime := by
    by_contra hn
    let d := m.minFac
    have hd : 2 ≤ d := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
    have hl : d ≤ 1417 := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < m) hn
      change d ^ 2 ≤ m at h
      by_contra! h'
      have := Nat.pow_le_pow_left (show 1418 ≤ d by omega) 2
      omega
    have hit : bad.testBit (m/2) = true := by
      have lt : d < m := (Nat.not_prime_iff_minFac_lt hm).mp hn
      obtain ⟨i,ei⟩ := (show d ∣ m from Nat.minFac_dvd m)
      have parity : d%2 = 1 ∧ i%2 = 1 := by
        have h := odd
        rw [ei,Nat.mul_mod] at h
        rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with g|g <;> rw [g] at h <;> omega
      have hi' : 3 ≤ i := by
        by_contra! h
        have := Nat.mul_le_mul_left d (show i ≤ 1 by omega)
        omega
      have eq : m/2 = d + d/2 + d*(i/2-1) := by
        have e : m = 2*(d*(i/2))+d := by
          calc
            m = d*(2*(i/2)+1) := by rw [← show i = 2*(i/2)+1 by omega,← ei]
            _ = _ := by ring
        have ge := Nat.mul_le_mul_left d (show 1 ≤ i/2 by omega)
        rw [Nat.mul_sub,mul_one]
        omega
      have cap : i/2-1 ≤ 1005000/d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d),Nat.mul_comm]
        omega
      apply (bit_union (List.range 708) (fun t => mult (2*t+3)) (m/2)).mpr
      refine ⟨d/2-1,List.mem_range.mpr (by omega),?_⟩
      rw [show 2*(d/2-1)+3 = d by omega]
      change (geo d (1005000/d+1) <<< (d+d/2)).testBit (m/2) = true
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,eq,Nat.add_sub_cancel_left]
      exact ⟨by omega,stripe (by omega) (by omega)⟩
    exact marked (by omega : m/2 < 1005001) hit b
  have hg : goal.testBit n = true := by
    change ((geo 1 998850 <<< 1151).testBit n) = true
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [← one_mul (n-1151)]
    exact stripe (by decide) (by omega)
  have hc := congrArg (fun v : ℕ => v.testBit n) certified
  change (goal &&& covered).testBit n = goal.testBit n at hc
  rw [Nat.testBit_and,hg,Bool.true_and] at hc
  obtain ⟨p,hp,hb⟩ := (bit_union rows mask n).mp hc
  have hs := List.all_eq_true.mp seeds p hp
  rw [decide_eq_true_eq] at hs
  have prime := seed_prime (show p < 10201 by omega) hs.2.2.2
  change ((((good <<< (p/2+1)) &&& (good >>> (p/2-1))) >>> p) <<< p).testBit n = true at hb
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨le,both⟩ := hb
  rw [Nat.testBit_shiftRight,Nat.add_sub_of_le le,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_shiftRight,
    show n-(p/2+1) = (2*n-p)/2 by omega,
    show p/2-1+n = (2*n+p-2)/2 by omega] at both
  exact ⟨p,le,prime,sound (2*n-p) (by omega) (by omega) (by omega) both.1.2,
    sound (2*n+p-2) (by omega) (by omega) (by omega) both.2⟩

-- Six primes per row, stored in successive eleven-bit fields.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem table (a : ℕ) (ha : a < 105) :
    ∃ u : ℕ → ℕ, (∀ j < 6, (u j).Prime ∧ u j ≤ 1483 ∧
      (2*a+1680-u j).Coprime 210 ∧ (2*a+u j-2).Coprime 210) ∧
      ∀ j < 6, ∀ i < j, ((u j-1)^2-(u i-1)^2).Coprime 1062347 := by
  let rows : List ℕ := [
      53455846922684241933,
      53455846922684241933,
      52288643329085753361,
      3712356451356809223,
      46745838775104112707,
      53377317500620945419,
      53442547436721907785,
      32691969162247202883,
      46462531101228378115,
      36801893171209877961,
      29664600287003863371,
      18127639866412914691,
      42209377203033626901,
      53455850170208110605,
      38237412492092581905,
      53455846922684241933,
      53442547436721907785,
      31970935911072925827,
      43704743458051758087,
      42209377203033626901,
      49057873547155781635,
      53455846922684241933,
      32691969162247202883,
      47544666442250119191,
      42209377203033626901,
      46102805737705084941,
      53377317500620945419,
      36801893171209877961,
      38518814282191345683,
      38237412492092581905,
      53442547436721907785,
      29664600287003863371,
      49058193352937445387,
      3712356451356809223,
      36801893171209877961,
      46457681584934987779,
      53455846922684241933,
      36801893171209877961,
      46444163776515205143,
      46745838775104112707,
      29664600287003863371,
      49057873547155781635,
      32691969162247202883,
      38518814282191345683,
      52288643329085753361,
      29664600287003863371,
      46102805737705084941,
      31970935911072925827,
      53455850170208110605,
      32691969162247202883,
      46457681584934987779,
      53442547436721907785,
      42209377203033626901,
      43864238683915859971,
      42209377203033626901,
      53442547436721907785,
      46457681584934987779,
      32691969162247202883,
      53455850170208110605,
      31970935911072925827,
      46102805737705084941,
      29664600287003863371,
      52288643329085753361,
      38518814282191345683,
      32691969162247202883,
      49057873547155781635,
      29664600287003863371,
      46745838775104112707,
      46444163776515205143,
      36801893171209877961,
      53455846922684241933,
      46457681584934987779,
      36801893171209877961,
      3712356451356809223,
      49058193352937445387,
      29664600287003863371,
      53442547436721907785,
      38237412492092581905,
      38518814282191345683,
      36801893171209877961,
      53377317500620945419,
      46102805737705084941,
      42209377203033626901,
      47544666442250119191,
      32691969162247202883,
      53455846922684241933,
      49057873547155781635,
      42209377203033626901,
      43704743458051758087,
      31970935911072925827,
      53442547436721907785,
      53455846922684241933,
      38237412492092581905,
      53455850170208110605,
      42209377203033626901,
      18127639866412914691,
      29664600287003863371,
      36801893171209877961,
      46462531101228378115,
      32691969162247202883,
      53442547436721907785,
      53377317500620945419,
      46745838775104112707,
      3712356451356809223,
      52288643329085753361]
  let P := fun a j : ℕ => (rows[a]! >>> (11*j)) % 2048
  let check := fun p : ℕ =>
    if p ≤ 100 then decide p.Prime else decide (p.Coprime (Nat.factorial 100))
  let row := fun a : ℕ => (List.range 6).all fun j =>
    decide (check (P a j) = true ∧ P a j ≤ 1483 ∧ (2*a+1680-P a j).Coprime 210 ∧
      (2*a+P a j-2).Coprime 210) &&
      ((List.range j).all fun i => decide (((P a j-1)^2-(P a i-1)^2).Coprime 1062347))
  have cert : ((List.range 105).all row) = true := by decide +kernel
  have g := List.all_eq_true.mp cert a (List.mem_range.mpr ha)
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
  refine ⟨P a, ?_, fun j hj => (g j hj).2⟩
  intro j hj
  obtain ⟨hp,le,hc⟩ := (g j hj).1
  exact ⟨seed_prime (by omega : P a j < 10201) hp, le, hc⟩

private theorem same_gcd {x y : ℕ} (e : x%210 = y%210) (hy : y.Coprime 210) :
    x.Coprime 210 := by
  change Nat.gcd _ 210 = 1 at hy ⊢
  rw [Nat.gcd_comm,Nat.gcd_rec 210 x,e]
  rwa [Nat.gcd_comm,Nat.gcd_rec 210 y] at hy

private theorem obstruct {n p q : ℕ} (lo : 2 ≤ p) (le : p ≤ n)
    (h : q ∣ 2*n-p ∨ q ∣ 2*n+p-2) : Nat.ModEq q ((p-1)^2) ((2*n-1)^2) := by
  have e : (2*n-1)^2 = (p-1)^2+(2*n-p)*(2*n+p-2) := by
    zify [show 1 ≤ p by omega,show 1 ≤ 2*n by omega,show p ≤ 2*n by omega,
      show 2 ≤ 2*n+p by omega]
    ring
  rw [e]
  apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
  rw [Nat.add_sub_cancel_left]
  exact h.elim (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_right d _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sieve23 (n : ℕ) (hn : 1000000 < n) :
    ∃ p : ℕ, p ≤ 1483 ∧ p.Prime ∧ 23 < (2*n-p).minFac ∧ 23 < (2*n+p-2).minFac := by
  obtain ⟨u,hu,hpair⟩ := table (n%105) (by omega)
  let T := (range 24).filter fun q => q.Prime ∧ ¬ q ∣ 210
  have size : T.card < 6 := by decide +kernel
  have dvd : ∀ q ∈ T, q ∣ 1062347 := by decide +kernel
  have small (x : ℕ) (lo : 2 ≤ x) (clean : x.Coprime 210) (hi : x.minFac ≤ 23) :
      ∃ q : ↥T, q.val ∣ x := by
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    have hd := Nat.minFac_dvd x
    have ne : ¬ x.minFac ∣ 210 := fun d =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hp,hd,d⟩) clean
    exact ⟨⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ne⟩⟩,hd⟩
  by_contra! fail
  have blocked (j : Fin 6) : ∃ q : ↥T, Nat.ModEq q.val ((u j.val-1)^2) ((2*n-1)^2) := by
    obtain ⟨hp,le,hl,hr⟩ := hu j.val j.isLt
    have low := hp.two_le
    have e : 2*n-u j.val = 2*(n%105)+1680-u j.val + 210*(n/105-8) := by omega
    have g : 2*n+u j.val-2 = 2*(n%105)+u j.val-2 + 210*(n/105) := by omega
    have a : (2*n-u j.val).Coprime 210 :=
      same_gcd (by rw [e,Nat.add_mul_mod_self_left]) hl
    have b : (2*n+u j.val-2).Coprime 210 :=
      same_gcd (by rw [g,Nat.add_mul_mod_self_left]) hr
    by_cases h : 23 < (2*n-u j.val).minFac
    · obtain ⟨q,d⟩ := small _ (by omega) b (fail _ le hp h)
      exact ⟨q,obstruct low (by omega) (Or.inr d)⟩
    · obtain ⟨q,d⟩ := small _ (by omega) a (by omega)
      exact ⟨q,obstruct low (by omega) (Or.inl d)⟩
  choose f hf using blocked
  have clash (i j : Fin 6) (hij : i < j) (he : f i = f j) : False := by
    have di := hf i
    rw [he] at di
    have dd := (di.trans (hf j).symm).dvd'
    have hq := (mem_filter.mp (f j).property).2.1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨(f j).val,hq,dd,dvd _ (f j).property⟩) (hpair j.val j.isLt i.val hij)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_coe, Fintype.card_fin] using size)
  exact (lt_or_gt_of_ne hne).elim (fun h => clash i j h he) (fun h => clash j i h he.symm)

private theorem split_large (q k : ℕ) (hq : 2 ≤ q) (le : q ≤ k) (hn : ¬ q.Prime)
    (big : k < q.minFac^3) :
    ∃ s : ℕ, s.Prime ∧ q.minFac ≤ s ∧ q = q.minFac*s := by
  let r := q.minFac
  have hr : 2 ≤ r := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have lt : r < q := (Nat.not_prime_iff_minFac_lt hq).mp hn
  obtain ⟨s,he⟩ := (show r ∣ q from Nat.minFac_dvd q)
  have hs : 2 ≤ s := by
    by_contra! h
    have hh := Nat.mul_le_mul_left r (show s ≤ 1 by omega)
    omega
  have hm : r ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd s) (show s ∣ q from ⟨r,he.trans (Nat.mul_comm _ _)⟩))
  refine ⟨s, ?_, hm.trans (Nat.minFac_le (by omega)), he⟩
  by_contra hc
  have small : r^2 ≤ s := (Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < s) hc)
  have hle : r^3 ≤ k := calc
    r^3 = r*r^2 := by ring
    _ ≤ r*s := Nat.mul_le_mul_left _ small
    _ = q := he.symm
    _ ≤ k := le
  exact Nat.not_le_of_gt big hle

/-- Sieve step up to the cube root of the common upper bound 3n. -/
def H1 : Prop := ∀ n p a b r : ℕ, 1000000 < n → Even n → p ≤ n → p.Prime →
  ((a = 2*n-p ∧ b = 2*n+p-2) ∨ (b = 2*n-p ∧ a = 2*n+p-2)) →
  a.minFac = r → r ≤ b.minFac → 23 < r → r^3 ≤ 3*n →
  ∃ u : ℕ, u ≤ n ∧ u.Prime ∧ r < (2*n-u).minFac ∧ r < (2*n+u-2).minFac

/-- Beyond the cube root the bottleneck is rs. The opposite side is
either a prime or a product of two primes no smaller than r. -/
def H2 : Prop := ∀ n p r s b : ℕ, 1000000 < n → Even n → p ≤ n → p.Prime →
  ((r*s = 2*n-p ∧ b = 2*n+p-2) ∨ (b = 2*n-p ∧ r*s = 2*n+p-2)) →
  r.Prime → s.Prime → r ≤ s → 3*n < r^3 →
  (b.Prime ∨ ∃ t v : ℕ, t.Prime ∧ v.Prime ∧ r ≤ t ∧ t ≤ v ∧ b = t*v) →
  ∃ u : ℕ, u ≤ n ∧ u.Prime ∧ r < (2*n-u).minFac ∧ r < (2*n+u-2).minFac

theorem necessary (h : OMA.R_oeis_a219026_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  have finish (n r : ℕ) (big : 1000000 < n) (even : Even n) (small : r^2 ≤ 3*n) :
      ∃ u : ℕ, u ≤ n ∧ u.Prime ∧ r < (2*n-u).minFac ∧ r < (2*n+u-2).minFac := by
    have lt : r < n := by
      by_contra! ge
      have := Nat.pow_le_pow_left ge 2
      have hsq : 3*n < n^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    obtain ⟨u,le,hu,hl,hr⟩ := h n (by omega) (by omega) even
    exact ⟨u,le,hu,by rw [hl.minFac_eq]; omega,by rw [hr.minFac_eq]; omega⟩
  constructor
  · intro n p a b r big even le hp pair eq ord gt bd
    apply finish n r big even
    exact (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 2 ≤ 3)).trans bd
  · intro n p r s b big even le hp pair hr hs ord bd hb
    apply finish n r big even
    rw [sq]
    exact (Nat.mul_le_mul_left r ord).trans (by rcases pair with h|h <;> omega)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H2_R1_H2_R1.H2 := by
  intro early late n lo _ even
  by_cases hi : n ≤ 1000000
  · exact finite_cover n lo hi
  have big : 1000000 < n := by omega
  let S := fun r : ℕ => ∃ u : ℕ, u ≤ n ∧ u.Prime ∧
    r < (2*n-u).minFac ∧ r < (2*n+u-2).minFac
  have finish (p : ℕ) (le : p ≤ n) (hp : p.Prime)
      (hl : (2*n-p).Prime) (hr : (2*n+p-2).Prime) :
      ∃ u : ℕ, u ≤ n ∧ u.Prime ∧ (2*n-u).Prime ∧ (2*n+u-2).Prime :=
    ⟨p,le,hp,hl,hr⟩
  by_contra none
  have advance (p a b : ℕ) (le : p ≤ n) (hp : p.Prime)
      (pair : (a = 2*n-p ∧ b = 2*n+p-2) ∨ (b = 2*n-p ∧ a = 2*n+p-2))
      (ord : a.minFac ≤ b.minFac) (gt : 23 < a.minFac) : S a.minFac := by
    have bounds : n ≤ a ∧ a ≤ 3*n ∧ n ≤ b ∧ b ≤ 3*n := by
      rcases pair with h|h <;> omega
    have bad : ¬ a.Prime := by
      intro ha
      have hb : b.Prime := by
        by_contra h
        rw [ha.minFac_eq] at ord
        have e := Nat.minFac_sq_le_self (by omega : 0 < b) h
        have f := Nat.pow_le_pow_left (show n ≤ b.minFac by omega) 2
        have hsq : 3*n < n^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      apply none
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact finish p le hp ha hb
      · exact finish p le hp hb ha
    rcases le_or_gt (a.minFac^3) (3*n) with h|h
    · exact early n p a b a.minFac big even le hp pair rfl ord gt h
    obtain ⟨s,hs,ls,fac⟩ := split_large a (3*n) (by omega) bounds.2.1 bad h
    have side : b.Prime ∨ ∃ t v : ℕ, t.Prime ∧ v.Prime ∧ a.minFac ≤ t ∧ t ≤ v ∧ b = t*v := by
      by_cases hb : b.Prime
      · exact Or.inl hb
      have high := lt_of_lt_of_le h (Nat.pow_le_pow_left ord 3)
      obtain ⟨v,hv,lv,e⟩ := split_large b (3*n) (by omega) bounds.2.2.2 hb high
      exact Or.inr ⟨b.minFac,v,Nat.minFac_prime (by omega),hv,ord,lv,e⟩
    refine late n p a.minFac s b big even le hp ?_ (Nat.minFac_prime (by omega)) hs ls h side
    rw [← fac]
    exact pair
  have climb (k : ℕ) : S (23+k) := by
    induction k with
    | zero =>
      obtain ⟨p,le,hp,hl,hr⟩ := sieve23 n big
      exact ⟨p,by omega,hp,hl,hr⟩
    | succ k ih =>
      obtain ⟨p,le,hp,hl,hr⟩ := ih
      by_cases clean : 23+k.succ < (2*n-p).minFac ∧ 23+k.succ < (2*n+p-2).minFac
      · exact ⟨p,le,hp,clean⟩
      rcases le_total (2*n-p).minFac (2*n+p-2).minFac with ord|ord
      · rw [show 23+k.succ = (2*n-p).minFac by omega]
        exact advance p _ _ le hp (Or.inl ⟨rfl,rfl⟩) ord (by omega)
      · rw [show 23+k.succ = (2*n+p-2).minFac by omega]
        exact advance p _ _ le hp (Or.inr ⟨rfl,rfl⟩) ord (by omega)
  obtain ⟨p,le,hp,hl,hr⟩ := climb (3*n)
  have := Nat.minFac_le (by omega : 0 < 2*n-p)
  omega

end OMA.R_oeis_a219026_R1_H2_R1_H2_R1_H2_R1
