import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Excluding small prime factors in the odd three-prime family

Enumerate the two smaller bases using the square congruence at the largest
prime. Then test all three placements of the fourth power, retaining
the full congruence at each prime. The kernel checks the prime table
and each block of the enumeration.
-/

namespace OddCheck

def powtest (x y z m : ℕ) : Bool :=
  ((x^(z-1)%m)^(y-1)) % m == 1

def allows (x y z k : ℕ) : Bool :=
  powtest x y z (z^k) || powtest y x z (z^k)

def third (x y z : ℕ) : Bool :=
  !(decide (x≠y) && decide (y<z) && allows z y x 2 && allows x z y 2 &&
    (allows x y z 4 || allows y z x 4 || allows x z y 4))

def pair (L : List ℕ) (x z : ℕ) : Bool :=
  !(decide (x<z) && (x^(z-1) % (z*z) == 1)) || L.all fun y => third x y z

def test (L : List ℕ) : Bool := L.all fun z => L.all fun x => pair L x z

def accept (D : List ℕ) (x : ℕ) : Bool :=
  decide (2<x) && D.all fun y => decide (y≤1) || decide (x≤y) || (x%y != 0)

def bases (D : List ℕ) (b : ℕ) : List ℕ := (List.range (b+1)).filter (accept D)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma mem {x b : ℕ} (hx : x.Prime) (op : 2<x) (hb : x≤b)
    (D : List ℕ) : x∈bases D b := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨op,fun y _ => ?_⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  by_cases h : x%y=0
  · have := hx.eq_one_or_self_of_dvd y (Nat.dvd_of_mod_eq_zero h)
    omega
  · exact Or.inr h

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma verify {x y z k : ℕ} (hx : x.Prime) (hz : z.Prime) (hk : k≥2)
    (h : z^k∣x^((z-1)*(y-1))-1) : powtest x y z (z^k)=true := by
  have pos : 1≤x^((z-1)*(y-1)) := pow_pos hx.pos _
  have lt : 1<z^k := one_lt_pow₀ hz.one_lt (by omega)
  have he := ((Nat.modEq_iff_dvd' pos).mpr h).symm
  rw [pow_mul] at he
  have hm : x^(z-1)%z^k ≡ x^(z-1) [MOD z^k] := by simp [Nat.ModEq]
  have e := (hm.pow (y-1)).trans he
  unfold powtest
  rw [beq_iff_eq]
  exact (show _=_ from e).trans (Nat.mod_eq_of_lt lt)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma acceptPair {x y z k j : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hk : k≥2) (le : k≤j)
    (h : z^j∣x^((z-1)*(y-1))-1 ∨ z^j∣y^((z-1)*(x-1))-1) :
    allows x y z k=true := by
  rw [allows,Bool.or_eq_true]
  exact h.imp (fun g => verify hx hz hk ((pow_dvd_pow _ le).trans g))
    (fun g => verify hy hz hk ((pow_dvd_pow _ le).trans g))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma swap (x y z k : ℕ) : allows x y z k=allows y x z k := by
  simp only [allows,Bool.or_comm]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma order {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (xz : x<z) (yz : y<z) (h : powtest x y z (z^2)=true) :
    x^(z-1)%(z*z)=1 := by
  have cp := (Nat.coprime_primes hx hz).mpr xz.ne
  have eq := Nat.ModEq.pow_totient cp
  rw [Nat.totient_prime hz] at eq
  have big : 1<x^(z-1) := one_lt_pow₀ hx.one_lt (by have := hz.one_lt;omega)
  have dv := (Nat.modEq_iff_dvd' big.le).mp eq.symm
  let t := x^(z-1)-1
  have te : 1+t=x^(z-1) := by unfold t;omega
  have line : (1+t)^(y-1) ≡ 1+t*(y-1) [MOD z^2] := by
    have e : (t:ZMod (z^2))*(t:ZMod (z^2))=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
      exact Nat.mul_dvd_mul dv dv
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    generalize y-1=n
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1+(t:ZMod (z^2))) n,ih,Nat.cast_succ]
      linear_combination (n:ZMod (z^2))*e
  have hm : x^(z-1)%z^2 ≡ x^(z-1) [MOD z^2] := by simp [Nat.ModEq]
  rw [powtest,beq_iff_eq] at h
  have e : (x^(z-1)%z^2)^(y-1) ≡ 1 [MOD z^2] :=
    h.trans (Nat.mod_eq_of_lt (one_lt_pow₀ hz.one_lt (by decide : 2≠0))).symm
  rw [te] at line
  have k := e.symm.trans ((hm.pow _).trans line)
  have w := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp k
  rw [Nat.add_sub_cancel_left] at w
  have co : z.Coprime (y-1) := hz.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hy.one_lt) (by omega))
  have dt : z^2∣t := (co.pow_left 2).dvd_of_dvd_mul_right w
  have goal := (Nat.modEq_iff_dvd' big.le).mpr dt
  rw [← pow_two]
  exact (show _=_ from goal.symm).trans (Nat.mod_eq_of_lt (one_lt_pow₀ hz.one_lt (by decide)))
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma fail {L : List ℕ} {x y z : ℕ} (ht : test L=true)
    (mx : x∈L) (my : y∈L) (mz : z∈L)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (xy : x≠y) (xz : x<z) (yz : y<z)
    (h : powtest x y z (z^2)=true) (a : allows z y x 2=true) (b : allows x z y 2=true)
    (c : allows x y z 4=true ∨ allows y z x 4=true ∨ allows x z y 4=true) : False := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp ht z mz) x mx
  have e := order hx hy hz xz yz h
  have H' : (L.all fun y => third x y z)=true := by
    simpa [pair,xz,e] using H
  have v := List.all_eq_true.mp H' y my
  have r : (allows x y z 4 || allows y z x 4 || allows x z y 4)=true := by
    simp only [Bool.or_eq_true,or_assoc,c]
  unfold third at v
  rw [r,a,b,decide_eq_true xy,decide_eq_true yz] at v
  contradiction

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private lemma exclude {L : List ℕ} {x y z : ℕ} (ht : test L=true)
    (mx : x∈L) (my : y∈L) (mz : z∈L)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (xy : x≠y) (xz : x<z) (yz : y<z)
    (h : allows x y z 2=true) (a : allows z y x 2=true) (b : allows x z y 2=true)
    (c : allows x y z 4=true ∨ allows y z x 4=true ∨ allows x z y 4=true) : False := by
  rw [allows,Bool.or_eq_true] at h
  rcases h with u|u
  · exact fail ht mx my mz hx hy hz xy xz yz u a b c
  · refine fail ht my mx mz hy hx hz xy.symm yz xz u ?_ ?_ ?_
    · rwa [swap]
    · rwa [swap]
    · rw [swap y x]
      tauto

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem bound (B : ℕ) (D : List ℕ) (ht : test (bases D B)=true) :
    ∀ (N p q r l : ℕ), p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p → 2<q →
    2≤l → N=p^(l+2)*q^2*r^2 →
    (∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1) →
    B < max p r := by
  intro N p q r l hp hq hr pq pr qr op oq le en testAll
  by_contra! h
  have mp := mem hp op (show p≤B by omega) D
  have mq := mem hq oq (show q≤B by omega) D
  have mr := mem hr (oq.trans qr) (show r≤B by omega) D
  have R := testAll p q r (l+2) 2 2 hp hq hr pq pr qr.ne (oq.trans qr) le_rfl en
  have Q := testAll p r q (l+2) 2 2 hp hr hq pr pq qr.ne' oq le_rfl (by rw [en,mul_right_comm])
  have P := testAll q r p 2 2 (l+2) hq hr hp qr.ne pq.symm pr.symm op (by omega)
    (by rw [en];ring)
  have pe := acceptPair hq hr hp (k:=2) le_rfl (by omega : 2≤l+2) P
  have qe := acceptPair hp hr hq (k:=2) le_rfl le_rfl Q
  have re := acceptPair hp hq hr (k:=2) le_rfl le_rfl R
  have high := acceptPair hq hr hp (k:=4) (by decide) (by omega : 4≤l+2) P
  rcases lt_or_gt_of_ne pr with u|u
  · exact exclude ht mp mq mr hp hq hr pq u qr re (by rwa [swap]) qe (.inr (.inl high))
  · exact exclude ht mq mr mp hq hr hp qr.ne (qr.trans u) u pe qe (by rwa [swap]) (.inl high)
def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
def block0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347]
def block1 : List ℕ := [349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773]
def block2 : List ℕ := [787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259]
def block3 : List ℕ := [1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753]
def block4 : List ℕ := [1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293]
def block5 : List ℕ := [2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803]
def block6 : List ℕ := [2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389]
def block7 : List ℕ := [3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929]
def block8 : List ℕ := [3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517]
def block9 : List ℕ := [4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999]
def table : List ℕ := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem tab : bases small 5000 = table := by decide +kernel
def part (L : List ℕ) : Bool := L.all fun z => table.all fun x => pair table x z
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok0 : part block0 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok1 : part block1 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok2 : part block2 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok3 : part block3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok4 : part block4 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok5 : part block5 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok6 : part block6 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok7 : part block7 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok8 : part block8 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem ok9 : part block9 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem passed : test table = true := by
  change part table=true
  have split (a b : List ℕ) : part (a++b) = (part a && part b) := List.all_append
  simp only [table,split,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,Bool.and_true]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem solve :
    ∀ (N p q r l : ℕ), p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r → 2<p → 2<q →
    2≤l → N=p^(l+2)*q^2*r^2 →
    (∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z^k∣x^((z-1)*(y-1))-1 ∨ z^k∣y^((z-1)*(x-1))-1) →
    5000 < max p r := bound 5000 small (by rw [tab,passed])

end OddCheck

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := OddCheck.solve
