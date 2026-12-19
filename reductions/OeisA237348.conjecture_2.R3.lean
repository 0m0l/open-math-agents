import FormalConjectures.OEIS.«237348»

/-!
# A factor-switching sieve for A237348

The finite part certifies explicit witnesses. The two tail hypotheses are
one-sided estimates over products of balanced primes, not estimates of the
number of prime-prime representations. The rank inversion and the counting
argument are unconditional. The estimates themselves remain open.
-/

namespace OMA.R_OeisA237348_conjecture_2_R3

-- The local rank induction is adapted from the R1 certificate by Pixelstorm44.
theorem rank_table (f : ℕ → ℕ) (L : ℕ) (first : f 1 = 2)
    (steps : ∀ i : Fin L, let a := f (i.val+1); let b := f (i.val+2)
      a ≤ b ∧ b.Prime ∧ Nat.count (fun t => (a+t).Prime) (b-a) = 1)
    {k : ℕ} (lo : 0 < k) (hi : k ≤ L+1) :
    Nat.nth Nat.Prime (k-1) = f k := by
  have aux (i : ℕ) (hi : i ≤ L) :
      (f (i+1)).Prime ∧ Nat.count Nat.Prime (f (i+1)) = i := by
    induction i with
    | zero => rw [Nat.zero_add, first]; decide
    | succ i ih =>
      obtain ⟨hab, hp, hcount⟩ := steps ⟨i, by omega⟩
      refine ⟨hp, ?_⟩
      obtain ⟨_, prev⟩ := ih (by omega)
      have h := Nat.count_add Nat.Prime (f (i+1)) (f (i+2)-f (i+1))
      rw [Nat.add_sub_of_le hab, prev, hcount] at h
      exact h
  obtain ⟨hp, hc⟩ := aux (k-1) (by omega)
  rw [Nat.sub_add_cancel lo] at hp hc
  rw [← hc, Nat.nth_count hp]

theorem factorial_window {v b : ℕ} (hb : 1 < b) (hv : b < v ∧ v < (b+1)^2) :
    v.Coprime (Nat.factorial b) ↔ v.Prime := by
  constructor
  · intro hc
    have hfac := (Nat.coprime_factorial_iff (by omega : v ≠ 1)).mp hc
    by_contra h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) h
    have hle := Nat.pow_le_pow_left (by omega : b+1 ≤ v.minFac) 2
    omega
  · intro hp
    exact hp.coprime_factorial_of_lt hv.1

theorem fact_constant : Nat.factorial 64 = 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem finite_window (d : Fin 10) (n : ℕ) (hn : ![2,11,4,15,31,4,2,77,4,7] d < n)
    (hcap : n ≤ 128) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k+m ∧
      (Nat.nth Nat.Prime (k-1) + 2*(d.val+1)).Prime ∧
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (m-1)-1) + 2*(d.val+1)).Prime := by
  let T : Fin 10 → ℕ := ![2,11,4,15,31,4,2,77,4,7]
  let fast (v : ℕ) : Decidable (Nat.Prime v) :=
    if h : 64 < v ∧ v < 4225 then
      decidable_of_iff (v.Coprime 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000)
        (by rw [← fact_constant]; exact factorial_window (by decide) h)
    else Nat.decidablePrime v
  let a : Array (Array ℕ) := #[
    #[0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127],
    #[131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307],
    #[311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499],
    #[503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709],
    #[719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937],
    #[941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153],
    #[1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409],
    #[1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613],
    #[1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873],
    #[1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113],
    #[2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371],
    #[2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647],
    #[2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857],
    #[2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163],
    #[3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407],
    #[3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659],
    #[3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919],
    #[3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091]]
  let f := fun i : ℕ => (a[i/32]?.getD #[])[i%32]?.getD 0
  have steps : ∀ i : Fin 562, let u := f (i.val+1); let v := f (i.val+2)
      u ≤ v ∧ v.Prime ∧ Nat.count (fun t => (u+t).Prime) (v-u) = 1 := by decide
  have eqn {k : ℕ} (hk : 0 < k) (h : k ≤ 563) : Nat.nth Nat.Prime (k-1) = f k := by
    apply rank_table f 562 (by decide) _ hk h
    have same : fast = Nat.decidablePrime := Subsingleton.elim _ _
    rw [same] at steps
    exact steps
  have hb : ∀ m : Fin 104, 0 < m.val → 0 < f m.val ∧ f m.val ≤ 563 := by decide +kernel
  let w : Array (Array (Array ℕ)) := #[
    #[
    #[0,0,0,1,1,2,1,2,1,2,3,1,2,3,1,2,3,4,1,2,3,1,2,3,4,23,6,1,2,1,2,3],
    #[4,7,1,2,1,2,3,4,7,6,1,2,1,2,1,2,3,4,1,2,3,1,2,3,4,14,1,2,3,1,2,3],
    #[4,1,2,3,4,24,1,2,3,4,14,6,7,13,14,30,23,24,1,2,1,2,3,4,7,6,1,2,3,4,13,6],
    #[7,14,29,1,2,3,4,14,6,1,2,3,4,40,1,2,3,4,1,2,3,1,2,3,4,1,2,3,4,65,6,7],
    #[24]],
    #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,8,1,8,1,8,11,10,11,1,17,8,1,10,11,1,8,1,10,1,17],
    #[1,8,32,8,11,8,11,1,11,10,11,35,17,1,8,35,10,1,36,1,8,47,10,11,8,32,8,11,1,11,35,32],
    #[1,17,1,8,54,10,11,1,47,8,11,10,1,50,8,1,10,11,17,8,36,10,1,17,10,1,42,1,17,8,1,10],
    #[1,32,8,11,10,8,17,8,11,10,11,17,38,50,17,36,17,1,36,50,38,32,1,54,8,36,10,1,36,8,36,10],
    #[11]],
    #[
    #[0,0,0,0,0,2,2,2,2,2,3,2,3,2,2,2,3,2,2,3,2,2,3,2,3,2,3,2,2,2,2,3],
    #[4,5,2,3,4,5,2,2,3,2,2,3,4,2,2,3,4,5,2,2,3,2,3,4,2,2,2,3,2,2,3,4],
    #[5,2,2,3,4,2,3,2,3,2,3,2,2,3,2,3,4,5,6,9,8,9,2,3,2,3,2,2,3,4,5,6],
    #[8,8,2,3,4,5,2,3,2,2,3,2,3,2,2,3,2,2,2,3,4,5,2,3,2,2,3,4,5,2,3,4],
    #[5]],
    #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,1,1,2,3,1,2,3,7,1,2,1,2,3,14,7],
    #[22,1,2,3,1,2,3,7,14,1,2,3,1,2,3,7,22,14,7,27,1,2,3,23,40,1,1,2,3,29,22,7],
    #[7,14,23,27,65,29,14,14,29,1,2,3,60,53,1,2,1,2,3,27,1,2,3,71,1,2,3,14,60,1,2,1],
    #[2,3,74,7,23,7,23,60,1,1,2,3,14,1,1,2,3,103,22,7,7,14,14,27,1,2,3,14,100,1,2,1],
    #[2]],
    #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,11,12,1,5,12,1,1,18,16,5,1,26,11,12,5,11,1,12,1,18,5,1,5,18,26,5,1,12,11,1,5],
    #[1,12,5,36,5,1,12,1,11,5,11,1,1,16,36,5,5,1,12,1,16,1,1,5,18,1,5,11,12,5,12,11],
    #[1,12,16,11,5,16,1,18,16,31,5,1,26,51,26,5,1,12,26,31,1,11,1,18,5,26,5,1,18,37,1,5],
    #[1]],
    #[
    #[0,0,0,0,0,2,2,2,3,2,2,3,2,2,3,2,3,2,3,2,2,2,2,3,4,5,2,2,2,3,4,5],
    #[6,2,3,2,2,3,2,3,4,2,3,2,2,3,4,5,2,2,3,2,2,3,2,3,2,2,3,2,2,3,2,3],
    #[4,5,6,7,8,11,2,2,3,4,5,2,3,4,5,2,2,3,2,2,2,2,3,4,5,2,3,4,5,2,2,2],
    #[2,3,4,2,3,4,5,6,2,3,4,5,6,2,3,4,2,2,3,4,2,2,2,3,2,3,4,2,3,4,5,6],
    #[7]],
    #[
    #[0,0,0,1,1,2,4,4,1,2,1,1,2,4,4,13,1,1,1,2,4,4,7,7,1,1,2,4,4,13,7,1],
    #[2,9,1,2,1,2,28,4,1,2,1,2,9,4,1,2,7,4,1,2,7,4,9,20,1,1,1,2,4,4,7,1],
    #[2,9,4,1,2,7,4,9,1,1,2,4,4,1,2,7,4,9,1,2,13,4,20,1,1,2,4,4,20,7,7,9],
    #[9,25,1,2,13,4,30,1,1,2,4,4,1,1,1,2,4,4,1,2,7,4,9,1,2,1,2,20,1,2,13,4],
    #[20]],
    #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,12,8,8,15,16,1,12,19,15,5,16,1,8,19,1,5],
    #[12,38,5,15,16,1,1,19,45,5,1,1,8,8,5,1,12,8,8,5,1,12,1,19,5,15,1,8,19,8,5,12],
    #[38]],
    #[
    #[0,0,0,0,0,2,3,2,2,3,2,2,2,3,6,2,2,3,2,3,2,3,2,3,2,2,2,3,6,6,6,2],
    #[2,3,2,3,2,2,3,9,2,3,2,2,2,3,2,3,6,2,2,3,10,2,2,3,2,3,2,3,6,9,6,9],
    #[2,3,10,2,3,2,3,6,2,3,9,10,6,2,2,3,10,2,3,13,2,2,3,2,2,2,3,2,3,6,9,6],
    #[2,3,2,3,6,2,3,9,10,6,2,3,9,10,6,2,2,3,2,3,6,13,2,2,3,9,2,3,2,3,2,2],
    #[2]],
    #[
    #[0,0,0,0,0,0,0,0,1,4,1,4,3,4,1,6,1,1,1,3,3,4,6,6,1,1,3,3,4,1,6,3],
    #[4,1,1,3,3,4,6,6,7,1,1,3,1,4,3,4,7,6,7,28,9,13,13,1,1,1,3,3,4,6,6,1],
    #[9,1,4,1,4,3,1,7,1,1,3,3,4,6,1,7,1,4,1,4,3,4,7,1,7,3,4,14,1,1,3,3],
    #[4,1,6,1,4,3,4,1,6,3,4,9,1,1,1,3,3,4,6,6,7,1,9,3,1,13,3,4,22,6,7,20],
    #[9]]]
  let get := fun (i : Fin 10) (j : ℕ) =>
    (((w[i.val]?.getD #[])[j/32]?.getD #[])[j%32]?.getD 0)
  have cert : ∀ (i : Fin 10) (j : Fin 129), T i < j.val →
      let m := get i j.val
      0 < m ∧ m ≤ 103 ∧ m < j.val ∧ (f (j.val-m)+2*(i.val+1)).Prime ∧
        (f (f m)+2*(i.val+1)).Prime := by decide
  let m := get d n
  obtain ⟨hm, hmax, hmn, hp, hq⟩ := cert d ⟨n, by omega⟩ hn
  change 0 < m at hm
  change m ≤ 103 at hmax
  change m < n at hmn
  have hfm := hb ⟨m, by omega⟩ hm
  refine ⟨n-m, m, by omega, hm, by omega, ?_, ?_⟩
  · rw [eqn (by omega) (by omega)]
    exact hp
  · rw [eqn hm (by omega), eqn hfm.1 hfm.2]
    exact hq


/-
Both bounds below concern the level x^(2/5) sieve with a fixed pre-sieve
through 97. For a prime x the fixed cutoff is truncated at x-1. A surviving
composite is r*s with prime factors r ≤ s and s² < r³. Instead of testing
primality of both shifted values, each error estimate ranges over this
bilinear strip, with just the other coordinate subject to the rough sieve.
The rank of r*s-c is recovered by prime counting, twice on the nested side.
-/

-- Left-hand bilinear error, with the once-counted rank.
def H1 : Prop := ∀ (d : Fin 10) (n : ℕ), 128 < n →
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let c := 2*(d.val+1)
  let rough := fun x : ℕ => min 97 (x-1) < x.minFac ∧ x^2 < x.minFac^5
  let S := (Finset.Ico 1 n).filter fun k => rough (p k+c) ∧ rough (p (p (n-k))+c)
  let U := p n+c
  let E := ((Nat.primesLE U.sqrt).sigma fun r => Nat.primesLE (U/r)).filter fun z =>
    let x := z.1*z.2-c
    let k := x.primeCounting
    97 < z.1 ∧ z.1 ≤ z.2 ∧ z.2^2 < z.1^3 ∧
      x.Prime ∧ 0 < k ∧ k < n ∧ rough (p (p (n-k))+c)
  2*E.card < S.card

-- Right-hand bilinear error, with the twice-counted rank.
def H2 : Prop := ∀ (d : Fin 10) (n : ℕ), 128 < n →
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let c := 2*(d.val+1)
  let rough := fun x : ℕ => min 97 (x-1) < x.minFac ∧ x^2 < x.minFac^5
  let S := (Finset.Ico 1 n).filter fun k => rough (p k+c) ∧ rough (p (p (n-k))+c)
  let U := p (p n)+c
  let E := ((Nat.primesLE U.sqrt).sigma fun r => Nat.primesLE (U/r)).filter fun z =>
    let x := z.1*z.2-c
    let m := x.primeCounting.primeCounting
    97 < z.1 ∧ z.1 ≤ z.2 ∧ z.2^2 < z.1^3 ∧
      x.Prime ∧ x.primeCounting.Prime ∧ 0 < m ∧ m < n ∧ rough (p (n-m)+c)
  2*E.card ≤ S.card

theorem factor_strip {v : ℕ} (hv : 1 < v) (hcom : ¬v.Prime)
    (hrough : min 97 (v-1) < v.minFac ∧ v^2 < v.minFac^5) :
    let r := v.minFac
    let s := v/r
    r.Prime ∧ s.Prime ∧ 97 < r ∧ r ≤ s ∧ s^2 < r^3 ∧ r*s = v := by
  let r := v.minFac
  let s := v/r
  change r.Prime ∧ s.Prime ∧ 97 < r ∧ r ≤ s ∧ s^2 < r^3 ∧ r*s = v
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrpos := hr.pos
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hcom
  have hvrs : r*s = v := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have hsdiv : s ∣ v := ⟨r, by simpa only [Nat.mul_comm s r] using hvrs.symm⟩
  have hsb : s^2 < r^3 := by
    have hh : r^2*s^2 < r^2*r^3 := calc
      _ = v^2 := by rw [← mul_pow, hvrs]
      _ < r^5 := hrough.2
      _ = _ := by ring
    exact (Nat.mul_lt_mul_left (by positivity : 0 < r^2)).mp hh
  have hs2 : 2 ≤ s := hr.two_le.trans hrs
  have hs : s.Prime := by
    by_contra h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < s) h
    have hmin : r ≤ s.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
      ((Nat.minFac_dvd s).trans hsdiv)
    have hle : r^2 ≤ s := (Nat.pow_le_pow_left hmin 2).trans hsq
    have hh : r^3 ≤ s^2 := calc
      _ ≤ r^4 := Nat.pow_le_pow_right hrpos (by decide : 3 ≤ 4)
      _ = (r^2)^2 := by ring
      _ ≤ s^2 := Nat.pow_le_pow_left hle 2
    omega
  have hlt : r < v := by
    have he : r ≠ v := fun e => hcom (e ▸ hr)
    have hle : r ≤ v := Nat.minFac_le (by omega)
    omega
  have hpre : min 97 (v-1) < r := hrough.1
  exact ⟨hr, hs, by omega, hrs, hsb, hvrs⟩

-- This inequality is independent of both analytic hypotheses. Each excluded
-- rank actually injects into the indicated set of ordered prime factor pairs.
theorem switch_card (B : Finset ℕ) (F J : ℕ → ℕ) (c U : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (data : ∀ k ∈ B, let v := F k
      1 < v ∧ ¬v.Prime ∧ (min 97 (v-1) < v.minFac ∧ v^2 < v.minFac^5) ∧
        v ≤ U ∧ J (v-c) = k ∧ P (v-c)) :
    B.card ≤ (((Nat.primesLE U.sqrt).sigma fun r => Nat.primesLE (U/r)).filter fun z =>
      97 < z.1 ∧ z.1 ≤ z.2 ∧ z.2^2 < z.1^3 ∧ P (z.1*z.2-c)).card := by
  let pair (k : ℕ) : (r : ℕ) × ℕ := ⟨(F k).minFac, F k / (F k).minFac⟩
  have prod (k : ℕ) : (pair k).1 * (pair k).2 = F k :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  apply Finset.card_le_card_of_injOn pair
  · intro k hk
    obtain ⟨hv,hcomp,hr,hU,_,hp⟩ := data k hk
    obtain ⟨ha,hb,h97,hle,hbal,heq⟩ := factor_strip hv hcomp hr
    have haU : (F k).minFac ≤ U.sqrt := Nat.le_sqrt.mpr (by
      simpa only [← pow_two] using (Nat.minFac_sq_le_self (by omega) hcomp).trans hU)
    have hbU : F k / (F k).minFac ≤ U / (F k).minFac := Nat.div_le_div_right hU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨haU, ha⟩,
      Nat.mem_primesLE.mpr ⟨hbU, hb⟩⟩, h97, hle, hbal, ?_⟩
    simpa only [prod] using hp
  · intro a ha b hb he
    have h := congrArg (fun z : ((r : ℕ) × ℕ) => J (z.1*z.2-c)) he
    simpa only [prod, (data a ha).2.2.2.2.1, (data b hb).2.2.2.2.1] using h

theorem count_one_based {i : ℕ} (hi : 0 < i) :
    (Nat.nth Nat.Prime (i-1)).primeCounting = i := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (i-1)+1) = i
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime, Nat.sub_add_cancel hi]

theorem tail (left : H1) (right : H2) (d : Fin 10) (n : ℕ) (hn : 128 < n) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k+m ∧
      (Nat.nth Nat.Prime (k-1)+2*(d.val+1)).Prime ∧
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (m-1)-1)+2*(d.val+1)).Prime := by
  classical
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let c := 2*(d.val+1)
  let rough := fun x : ℕ => min 97 (x-1) < x.minFac ∧ x^2 < x.minFac^5
  let f := fun k => p k+c
  let g := fun k => p (p (n-k))+c
  let S := (Finset.Ico 1 n).filter fun k => rough (f k) ∧ rough (g k)
  let B := S.filter fun k => ¬(f k).Prime
  let C := S.filter fun k => ¬(g k).Prime
  have hmono : Monotone p :=
    fun _ _ h => (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hprime (k : ℕ) : (p k).Prime := Nat.prime_nth_prime _
  have hrank {k : ℕ} (hk : 0 < k) : (p k).primeCounting = k := count_one_based hk
  have info {k : ℕ} (hk : k ∈ S) : (1 ≤ k ∧ k < n) ∧ rough (f k) ∧ rough (g k) := by
    obtain ⟨h,hr⟩ := Finset.mem_filter.mp hk
    exact ⟨Finset.mem_Ico.mp h,hr⟩
  have hL : 2*B.card < S.card := by
    let P := fun x : ℕ => x.Prime ∧ 0 < x.primeCounting ∧ x.primeCounting < n ∧
      rough (p (p (n-x.primeCounting))+c)
    have hb := switch_card B f Nat.primeCounting c (p n+c) P (by
      intro k hk
      obtain ⟨hS,hbad⟩ := Finset.mem_filter.mp hk
      obtain ⟨⟨hk0,hkn⟩,hf,hg⟩ := info hS
      have hpk := (hprime k).two_le
      have hf' : f k-c = p k := Nat.add_sub_cancel ..
      refine ⟨by dsimp only [f]; omega, hbad, hf, Nat.add_le_add_right (hmono hkn.le) _, ?_, ?_⟩
      · rw [hf', hrank hk0]
      · change (f k-c).Prime ∧ 0 < (f k-c).primeCounting ∧ (f k-c).primeCounting < n ∧ _
        rw [hf', hrank hk0]
        exact ⟨hprime k,hk0,hkn,hg⟩)
    exact (Nat.mul_le_mul_left 2 hb).trans_lt (left d n hn)
  have hR : 2*C.card ≤ S.card := by
    let P := fun x : ℕ => x.Prime ∧ x.primeCounting.Prime ∧
      0 < x.primeCounting.primeCounting ∧ x.primeCounting.primeCounting < n ∧
        rough (p (n-x.primeCounting.primeCounting)+c)
    have hc := switch_card C g (fun x => n-x.primeCounting.primeCounting) c (p (p n)+c) P (by
      intro k hk
      obtain ⟨hS,hbad⟩ := Finset.mem_filter.mp hk
      obtain ⟨⟨hk0,hkn⟩,hf,hg⟩ := info hS
      have hm : 0 < n-k := by omega
      have hpm := (hprime (n-k)).pos
      have hppm := (hprime (p (n-k))).two_le
      have hg' : g k-c = p (p (n-k)) := Nat.add_sub_cancel ..
      refine ⟨by dsimp only [g]; omega, hbad, hg,
        Nat.add_le_add_right (hmono (hmono (Nat.sub_le ..))) _, ?_, ?_⟩
      · rw [hg', hrank hpm, hrank hm]
        omega
      · change (g k-c).Prime ∧ (g k-c).primeCounting.Prime ∧
          0 < (g k-c).primeCounting.primeCounting ∧ (g k-c).primeCounting.primeCounting < n ∧ _
        rw [hg', hrank hpm, hrank hm, show n-(n-k) = k by omega]
        exact ⟨hprime _,hprime _,hm,by omega,hf⟩)
    exact (Nat.mul_le_mul_left 2 hc).trans (right d n hn)
  by_contra h
  have cov : S ⊆ B ∪ C := by
    intro k hS
    obtain ⟨⟨hk0,hkn⟩,_,_⟩ := info hS
    by_cases hf : (f k).Prime
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hS,fun hg => h ⟨k,n-k,hk0,by omega,by omega,hf,hg⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hf⟩)
  have hs := (Finset.card_le_card cov).trans (Finset.card_union_le B C)
  omega


theorem main : H1 → H2 → type_of% @OeisA237348.conjecture_2 := by
  intro left right d n hn
  by_cases h : n ≤ 128
  · exact finite_window d n hn h
  · exact tail left right d n (by omega)

end OMA.R_OeisA237348_conjecture_2_R3
