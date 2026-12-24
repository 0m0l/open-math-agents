import OMAStatements.S_mo_67907

/-
MathOverflow 67907. The linear Jacobsthal sieve and the prime 2.
Credit: @Ho2ru
Statement formalized by @petepp2, after zeb's question of June 16, 2011.

For P the product of the first 450 primes, we prove
  jlin P ≤ 1614619 < 1614620 ≤ 4 * jlin (P / 2).

The even side uses the local improvement in Proposition 41 of
Zarathustra Elessar Brady's 2017 Stanford PhD thesis, pp. 104–105,
https://notzeb.com/phd-thesis.pdf . We recompute the bound with integer
rounding throughout, including the subtree at 59 * 41. The three special
primes are 41, 43, 47. With k of these present, the weight
1 - k/2 + [k = 3]/2 dominates [k = 0].

For related work on transfers and their obstructions see the research
notes of @albenweeks, @survexman, @AbelCz and @brennanmceachran and
the separate reductions by @perturbedmuffin and @Alexispap
(PRs #193578 and #277814).

The odd side uses a feasible solution with 62434 positive masses in a
compressed problem. Interpolating reciprocals at the endpoints of nine
groups of primes and rescaling gives honest masses on the odd divisors.
The very small slack before rescaling pays for all interpolation errors.

To verify the certificate, we check a directed graph of divisibilities.
Each row stores a divisor d, the sum above d, and one subtotal per prime
factor of d. The subtotals partition the sum by the least prime still to
be added. Counting incoming edges proves that no prime deletion is
missing. The tests also require every small extension by another prime.
This deals with divisors outside the graph.

The packing and graph generation code only proposes natural numbers.
The correctness argument works for arbitrary proposed data. Each interval
of rows is checked by kernel reduction, with a running edge count and
explicit boundaries. The first and last states close the count.
-/

/- PrimeBasis -/
section
namespace JSeven
open OMA.S_mo_67907

def ps : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
  443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
  821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
  911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
  1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201,
  1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
  1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
  1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709,
  1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
  1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609,
  2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
  2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797,
  2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
  2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037,
  3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181]

private def smallTest (x : ℕ) : Bool :=
  if x ≤ 56 then decide x.Prime else x.gcd (Nat.factorial 56) == 1

private theorem smallTest_spec {x : ℕ} (hx : x < 3182) :
    smallTest x = true ↔ x.Prime := by
  unfold smallTest
  split
  · exact decide_eq_true_iff
  · rw [beq_iff_eq]
    change x.Coprime (Nat.factorial 56) ↔ _
    rw [Nat.coprime_factorial_iff (by omega)]
    constructor
    · intro h
      by_contra hn
      have he := Nat.minFac_sq_le_self (show 0 < x by omega) hn
      have : 57 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    · intro h
      rw [h.minFac_eq]
      omega

private theorem basisEq :
    (List.range 3182).filter smallTest = 2 :: ps := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem basisProd (n : ℕ) (hn : n ≤ 3182) :
    let l := (List.range n).filter smallTest
    l.length = Nat.count Nat.Prime n ∧ l.prod = primorial' l.length := by
  induction n with
  | zero => simp [primorial']
  | succ n ih =>
    obtain ⟨hl, hp⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.filter_append, Nat.count_succ]
    by_cases h : n.Prime
    · have ht := (smallTest_spec (show n < 3182 by omega)).mpr h
      simp only [List.filter_cons, ht, ↓reduceIte, List.filter_nil, List.length_append,
        List.length_cons, List.length_nil, zero_add, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, hp, hl, if_pos h]
      simp [primorial', Finset.prod_range_succ, Nat.nth_count h]
    · have ht : smallTest n = false := Bool.eq_false_iff.mpr
        (fun hs => h ((smallTest_spec (by omega)).mp hs))
      simp [ht, h, hp, hl]

private theorem sortedBasis : (2 :: ps).Pairwise (· < ·) := by
  rw [← basisEq]
  exact List.pairwise_lt_range.filter _

theorem full_product : primorial' 450 = 2 * ps.prod := by
  have h := (basisProd 3182 le_rfl).2
  rw [basisEq, List.prod_cons] at h
  have he : (2 :: ps).length = 450 := by decide +kernel
  rw [he] at h
  exact h.symm

theorem ordered : ps.Pairwise (· < ·) :=
  (List.pairwise_cons.mp sortedBasis).2

theorem oddPrimes : ∀ p ∈ ps, Nat.Prime p ∧ 2 < p := by
  intro p hp
  have h : p ∈ 2 :: ps := List.mem_cons_of_mem _ hp
  rw [← basisEq] at h
  obtain ⟨hr, ht⟩ := List.mem_filter.mp h
  exact ⟨(smallTest_spec (List.mem_range.mp hr)).mp ht,
    (List.pairwise_cons.mp sortedBasis).1 p hp⟩

end JSeven
end

/- Sift -/
section
namespace JSeven
open OMA.S_mo_67907
open scoped Classical

def below (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | p::t => if p < c then p :: below c t else []

theorem below_filter (c : ℕ) (P : List ℕ) (h : P.Pairwise (· < ·)) :
    below c P = P.filter (· < c) := by
  induction P with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    by_cases v : a < c
    · simp [below, v, ih ht]
    · have hx : t.filter (· < c) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have := ha p hp
        simp [show ¬ p < c by omega]
      simp [below,v,hx]

def keep (P : List ℕ) (a c x : ℕ) : Prop :=
  a ∣ x ∧ ∀ p ∈ P, p < c → ¬ p ∣ x

noncomputable def sift (N : ℕ) (P : List ℕ) (w : ℕ → ℝ) (a c : ℕ) : ℝ :=
  ∑ x ∈ N.divisors, if keep P a c x then (100000000:ℝ)*w x else 0

theorem sift_nn {N : ℕ} {P : List ℕ} {w : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (a c : ℕ) : 0 ≤ sift N P w a c := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact mul_nonneg (by norm_num) (hw x)
  · exact le_rfl

theorem one_coord (P : List ℕ) (a c x : ℕ) (v : ℝ) :
    (if keep P a c x then v else 0) +
      (∑ p ∈ P.toFinset.filter (· < c), if keep P (a.lcm p) p x then v else 0)
    = if a ∣ x then v else 0 := by
  classical
  by_cases h : a ∣ x
  · rw [if_pos h]
    by_cases r : keep P a c x
    · rw [if_pos r, Finset.sum_eq_zero, add_zero]
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact if_neg fun z => r.2 p (List.mem_toFinset.mp h₁) h₂
        (dvd_trans (Nat.dvd_lcm_right _ _) z.1)
    rw [if_neg r, zero_add]
    let E := P.toFinset.filter fun p => p < c ∧ p ∣ x
    have hE : E.Nonempty := by
      by_contra hv
      exact r ⟨h,fun p hp lt dv => hv ⟨p,Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hp,lt,dv⟩⟩⟩
    let m := E.min' hE
    have mm : m ∈ E := E.min'_mem hE
    obtain ⟨hm,hmc,hmd⟩ := Finset.mem_filter.mp mm
    have hm' : m ∈ P.toFinset.filter (· < c) := Finset.mem_filter.mpr ⟨hm,hmc⟩
    have lm : ∀ p ∈ E, m ≤ p := fun p hp => E.min'_le p hp
    rw [Finset.sum_eq_single_of_mem m hm']
    · apply if_pos
      refine ⟨Nat.lcm_dvd h hmd, fun p hp lt dv => ?_⟩
      exact lt.not_ge (lm p (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hp,lt.trans hmc,dv⟩))
    intro p hp hne
    apply if_neg
    intro z
    obtain ⟨u,b⟩ := Finset.mem_filter.mp hp
    have dv := dvd_trans (Nat.dvd_lcm_right _ _) z.1
    exact z.2 m (List.mem_toFinset.mp hm) (lt_of_le_of_ne
      (lm p (Finset.mem_filter.mpr ⟨u,b,dv⟩)) (Ne.symm hne)) hmd
  rw [if_neg h, if_neg (fun z => h z.1), zero_add]
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg fun z => h (dvd_trans (Nat.dvd_lcm_left _ _) z.1)

theorem separate (N : ℕ) (P : List ℕ) (w : ℕ → ℝ) (a c : ℕ)
    (ord : P.Pairwise (· < ·)) :
    sift N P w a c + ((below c P).map (fun p => sift N P w (a.lcm p) p)).sum
      = sift N P w a 0 := by
  rw [below_filter c P ord, ← List.sum_toFinset _ (ord.nodup.filter _)]
  have he : (P.filter (· < c)).toFinset = P.toFinset.filter (· < c) := by
    ext x
    simp
  rw [he]
  unfold sift
  rw [Finset.sum_comm (s:=P.toFinset.filter (· < c)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [one_coord]
  simp [keep]

def lo (N a : ℕ) : ℤ :=
  if N % a = 0 then ((161461900000000 / a : ℕ) : ℤ) - 100000000 else 0

def hi (a : ℕ) : ℤ :=
  ((161461900000000 / a : ℕ) : ℤ) + 100000001

structure Fits (N : ℕ) (w : ℕ → ℝ) : Prop where
  pos : 0 < N
  nn : ∀ x, 0 ≤ w x
  one : w 1 = 0
  rows : ∀ d ∈ N.divisors,
    -1 ≤ (1614619 : ℝ) / d - ∑ D ∈ N.divisors.filter (d ∣ ·), w D ∧
    (1614619 : ℝ) / d - ∑ D ∈ N.divisors.filter (d ∣ ·), w D ≤ 1

theorem tick {N : ℕ} {w : ℕ → ℝ} (h : Fits N w) (P : List ℕ) (a : ℕ) :
    (lo N a : ℝ) ≤ sift N P w a 0 ∧ sift N P w a 0 ≤ (hi a : ℝ) := by
  have he : sift N P w a 0 =
      100000000 * ∑ D ∈ N.divisors.filter (a ∣ ·), w D := by
    simp [sift,keep,Finset.sum_filter,Finset.mul_sum]
  rw [he]
  by_cases hd : a ∣ N
  · have ha := Nat.pos_of_dvd_of_pos hd h.pos
    have hp : (0:ℝ) < a := by exact_mod_cast ha
    have h₁ : ((161461900000000 / a : ℕ) : ℝ) * a ≤ 161461900000000 := by
      exact_mod_cast Nat.div_mul_le_self 161461900000000 a
    have h₂ : (161461900000000:ℝ) < ((161461900000000 / a : ℕ) : ℝ) * a + a := by
      exact_mod_cast Nat.lt_div_mul_add ha (a:=161461900000000)
    have h₃ := (le_div_iff₀ hp).mpr h₁
    have h₄ : (161461900000000:ℝ) / a < ((161461900000000 / a : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp]
      linarith
    obtain ⟨r,s⟩ := h.rows a (Nat.mem_divisors.mpr ⟨hd,h.pos.ne'⟩)
    rw [lo, if_pos (Nat.mod_eq_zero_of_dvd hd),hi]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    have hn : (161461900000000:ℝ) / a = 100000000 * (1614619 / a : ℝ) := by ring
    constructor <;> linarith
  have he' : N.divisors.filter (a ∣ ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hD
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hD
    exact hd (he.trans (Nat.mem_divisors.mp hm).1)
  rw [he', lo, if_neg (mt Nat.dvd_of_mod_eq_zero hd),hi]
  simp only [Finset.sum_empty, mul_zero, Int.cast_zero, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat]
  exact ⟨le_rfl, by positivity⟩

end JSeven
end

/- FastWeights -/
section
namespace JSeven

def gate (b : ℕ) : ℕ :=
  if 134551 < b then (if 807309 < b then 2 else 3)
  else if 8970 < b then (if 26910 < b then 5 else 7)
  else if 1550 < b then (if 2970 < b then 11 else 13)
  else if 516 < b then (if 802 < b then 17 else 19)
  else if 193 < b then (if 316 < b then 23 else 29)
  else if 97 < b then (if 144 < b then 31 else 37)
  else if 73 < b then 41 else if 58 < b then 43 else 44

def upperScore (P : List ℕ) (f : ℕ → ℕ → ℤ) (b c : ℕ) : ℤ :=
  hi b - (((below (min (gate b) c) P).map fun q => f (b.lcm q) q).sum)

def lowerScore (N : ℕ) (P : List ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, c => lo N a -
      ((below c P).map fun p => upperScore P (lowerScore N P k) (a.lcm p) p).sum

def topScore (N : ℕ) (P : List ℕ) (p : ℕ) : ℤ :=
  if p = 59 then
    2 * upperScore P (lowerScore N P 4) 59 41 + hi 4888799 -
      lowerScore N P 4 2419 41 - lowerScore N P 4 2537 41 - lowerScore N P 4 2773 41
  else 2 * upperScore P (lowerScore N P 4) p p

def answer (N : ℕ) (P : List ℕ) : ℤ :=
  2 * lo N 1 - ((below 3185 P).map (topScore N P)).sum

end JSeven
end

/- FastCorrect -/
section
namespace JSeven
open scoped Classical

variable {P : List ℕ} {N : ℕ} {w : ℕ → ℝ}

lemma clipped {m c : ℕ} (hm : m ≤ c) (ord : P.Pairwise (· < ·))
    {f : ℕ → ℤ} {g : ℕ → ℝ} (h : ∀ p, (f p : ℝ) ≤ g p) (ng : ∀ p, 0 ≤ g p) :
    (((below m P).map f).sum : ℝ) ≤ ((below c P).map g).sum := by
  rw [below_filter m P ord, below_filter c P ord,
    ← List.sum_toFinset _ (ord.nodup.filter _),
    ← List.sum_toFinset _ (ord.nodup.filter _), Int.cast_sum]
  refine (Finset.sum_le_sum (g := g) fun p _ => h p).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.1,hp.2.trans_le hm⟩
  · exact fun p _ _ => ng p

theorem upper_valid (h : Fits N w) (ord : P.Pairwise (· < ·))
    {f : ℕ → ℕ → ℤ} (hf : ∀ a c, (f a c : ℝ) ≤ sift N P w a c) (b c : ℕ) :
    sift N P w b c ≤ (upperScore P f b c : ℝ) := by
  let u := fun q => f (b.lcm q) q
  have hg : ∀ q, 0 ≤ sift N P w (b.lcm q) q := fun q => sift_nn h.nn _ _
  have hu : ∀ q, (u q : ℝ) ≤ sift N P w (b.lcm q) q := fun q => hf _ _
  have hle := clipped (min_le_right (gate b) c) ord hu hg
  have z := separate N P w b c ord
  have ht := (tick h P b).2
  change _ ≤ ((hi b - ((below (min (gate b) c) P).map u).sum : ℤ) : ℝ)
  rw [Int.cast_sub]
  linarith only [z,hle,ht]

theorem lower_valid (h : Fits N w) (ord : P.Pairwise (· < ·)) (k : ℕ) :
    ∀ a c, (lowerScore N P k a c : ℝ) ≤ sift N P w a c := by
  induction k with
  | zero =>
    intro a c
    rw [lowerScore,Int.cast_zero]
    exact sift_nn h.nn _ _
  | succ k ih =>
    intro a c
    have hu := upper_valid h ord ih
    have hle : ((below c P).map fun p => sift N P w (a.lcm p) p).sum ≤
        ((below c P).map fun p => (upperScore P (lowerScore N P k) (a.lcm p) p : ℝ)).sum :=
      List.sum_le_sum (fun p _ => hu _ _)
    rw [lowerScore, Int.cast_sub, Int.cast_list_sum, List.map_map]
    simp only [Function.comp_def]
    linarith only [hle, separate N P w a c ord, (tick h P a).1]

end JSeven
end

/- CutSpecial -/
section
namespace JSeven
open scoped Classical

variable {P : List ℕ} {N : ℕ} {w : ℕ → ℝ}

private theorem point59 (h₁ : 41 ∈ P) (h₂ : 43 ∈ P) (h₃ : 47 ∈ P)
    (x : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    2 * (if keep P 59 59 x then v else 0) ≤
      2 * (if keep P 59 41 x then v else 0) -
        (if keep P 2419 41 x then v else 0) -
        (if keep P 2537 41 x then v else 0) -
        (if keep P 2773 41 x then v else 0) +
        (if keep P 4888799 0 x then v else 0) := by
  have hpos : 0 ≤ (if keep P 4888799 0 x then v else 0) := by split <;> simp [hv]
  by_cases z : keep P 59 59 x
  · have b : keep P 59 41 x := ⟨z.1,fun p h l => z.2 p h (l.trans (by decide))⟩
    rw [if_pos z, if_pos b,
      if_neg (fun h : keep P 2419 41 x => z.2 _ h₁ (by decide)
        (dvd_trans (by decide : 41 ∣ 2419) h.1)),
      if_neg (fun h : keep P 2537 41 x => z.2 _ h₂ (by decide)
        (dvd_trans (by decide : 43 ∣ 2537) h.1)),
      if_neg (fun h : keep P 2773 41 x => z.2 _ h₃ (by decide)
        (dvd_trans (by decide : 47 ∣ 2773) h.1))]
    linarith
  rw [if_neg z]
  by_cases b : keep P 59 41 x
  · rw [if_pos b]
    have tri : keep P 2419 41 x → keep P 2537 41 x → keep P 2773 41 x →
        keep P 4888799 0 x := by
      intro i j k
      refine ⟨?_, fun p _ lt => False.elim (Nat.not_lt_zero p lt)⟩
      rw [show 4888799 = (Nat.lcm 2419 2537).lcm 2773 by decide +kernel]
      exact Nat.lcm_dvd (Nat.lcm_dvd i.1 j.1) k.1
    split_ifs with i j k l
    all_goals first | linarith only [hv] | exact (l (tri i j k)).elim
  rw [if_neg b, if_neg (fun h : keep P 2419 41 x =>
          b ⟨dvd_trans (by decide : 59 ∣ 2419) h.1,h.2⟩),
        if_neg (fun h : keep P 2537 41 x =>
          b ⟨dvd_trans (by decide : 59 ∣ 2537) h.1,h.2⟩),
        if_neg (fun h : keep P 2773 41 x =>
          b ⟨dvd_trans (by decide : 59 ∣ 2773) h.1,h.2⟩)]
  linarith

theorem special (h₁ : 41 ∈ P) (h₂ : 43 ∈ P) (h₃ : 47 ∈ P) (h : Fits N w) :
    2 * sift N P w 59 59 ≤
      2 * sift N P w 59 41 - sift N P w 2419 41 - sift N P w 2537 41 -
      sift N P w 2773 41 + sift N P w 4888799 0 := by
  simp only [sift,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => point59 h₁ h₂ h₃ x _ (mul_nonneg (by norm_num) (h.nn x))

theorem top_valid (h₁ : 41 ∈ P) (h₂ : 43 ∈ P) (h₃ : 47 ∈ P)
    (h : Fits N w) (ord : P.Pairwise (· < ·)) (p : ℕ) :
    2 * sift N P w p p ≤ (topScore N P p : ℝ) := by
  have low := lower_valid h ord 4
  have high := upper_valid h ord low
  rw [topScore]
  split
  · subst p
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    linarith only [special h₁ h₂ h₃ h,high 59 41,low 2419 41,low 2537 41,low 2773 41,
      (tick h P 4888799).2]
  · rw [Int.cast_mul, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (high p p) (by norm_num)

theorem upperAnswer (h₁ : 41 ∈ P) (h₂ : 43 ∈ P) (h₃ : 47 ∈ P)
    (h : Fits N w) (ord : P.Pairwise (· < ·)) (van : sift N P w 1 3185 = 0) :
    (answer N P : ℝ) ≤ 0 := by
  have hs : ((below 3185 P).map (fun p => 2 * sift N P w p p)).sum ≤
      ((below 3185 P).map fun p => (topScore N P p : ℝ)).sum :=
    List.sum_le_sum (fun p _ => top_valid h₁ h₂ h₃ h ord p)
  have sep := separate N P w 1 3185 ord
  simp only [van,zero_add,Nat.lcm_one_left] at sep
  rw [answer,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_list_sum,List.map_map]
  have hd : ((below 3185 P).map fun p => 2 * sift N P w p p).sum =
      2 * ((below 3185 P).map fun p => sift N P w p p).sum := by
    generalize below 3185 P = L
    induction L with
    | nil => simp
    | cons p t ih => simp [ih,mul_add]
  rw [hd] at hs
  simp only [Function.comp_def]
  linarith only [hs,sep,(tick h P 1).1]

end JSeven
end

/- Tally -/
section
namespace JSeven

def seg0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
def seg1 : List ℕ := [37, 41, 43]
def seg2 : List ℕ := [47, 53]
def seg3 : List ℕ := [59, 61]
def seg4 : List ℕ := [67, 71, 73]
def seg5 : List ℕ := [79, 83, 89]
def seg6 : List ℕ := [97, 101, 103, 107]
def seg7 : List ℕ := [109, 113, 127, 131]
def seg8 : List ℕ := [137, 139, 149, 151, 157]
def seg9 : List ℕ := [163, 167, 173, 179, 181, 191]
def seg10 : List ℕ := [193, 197, 199, 211, 223, 227, 229, 233]
def seg11 : List ℕ := [239, 241, 251, 257, 263, 269, 271, 277]
def seg12 : List ℕ := [281, 283, 293, 307, 311, 313, 317, 331, 337, 347]
def seg13 : List ℕ := [349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]
def seg14 : List ℕ := [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487]
def seg15 : List ℕ := [491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593]
def seg16 : List ℕ := [599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]
def seg17 : List ℕ := [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
def seg18 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]
def seg19 : List ℕ := [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187]
def seg20 : List ℕ := [1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381]
def seg21 : List ℕ := [1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579]
def seg22 : List ℕ := [1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879]
def seg23 : List ℕ := [1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221]
def seg24 : List ℕ := [2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551]
def seg25 : List ℕ := [2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897]
def seg26 : List ℕ := [2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181]

theorem segCover : below 3185 (2 :: ps) = seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6 ++ seg7 ++ seg8 ++ seg9 ++ seg10 ++ seg11 ++ seg12 ++ seg13 ++ seg14 ++ seg15 ++ seg16 ++ seg17 ++ seg18 ++ seg19 ++ seg20 ++ seg21 ++ seg22 ++ seg23 ++ seg24 ++ seg25 ++ seg26 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem combinedValue : answer (2 * ps.prod) (2 :: ps) = 3586676 := by
  have val0 : (seg0.map (topScore (2 * ps.prod) (2 :: ps))).sum = 273780352813848 := by decide +kernel
  have val1 : (seg1.map (topScore (2 * ps.prod) (2 :: ps))).sum = 3915227301364 := by decide +kernel
  have val2 : (seg2.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2113687337876 := by decide +kernel
  have val3 : (seg3.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1784679058378 := by decide +kernel
  have val4 : (seg4.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2317414881750 := by decide +kernel
  have val5 : (seg5.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1979418398184 := by decide +kernel
  have val6 : (seg6.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2201738563530 := by decide +kernel
  have val7 : (seg7.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1907102280782 := by decide +kernel
  have val8 : (seg8.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1983753708552 := by decide +kernel
  have val9 : (seg9.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2021498849880 := by decide +kernel
  have val10 : (seg10.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2259358956294 := by decide +kernel
  have val11 : (seg11.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1900949783020 := by decide +kernel
  have val12 : (seg12.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2013098339992 := by decide +kernel
  have val13 : (seg13.map (topScore (2 * ps.prod) (2 :: ps))).sum = 2014663855986 := by decide +kernel
  have val14 : (seg14.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1729264043990 := by decide +kernel
  have val15 : (seg15.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1842470649016 := by decide +kernel
  have val16 : (seg16.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1798275942668 := by decide +kernel
  have val17 : (seg17.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1722630664770 := by decide +kernel
  have val18 : (seg18.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1931582623968 := by decide +kernel
  have val19 : (seg19.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1722826219548 := by decide +kernel
  have val20 : (seg20.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1499851912854 := by decide +kernel
  have val21 : (seg21.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1423311943326 := by decide +kernel
  have val22 : (seg22.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1785610094062 := by decide +kernel
  have val23 : (seg23.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1612902559324 := by decide +kernel
  have val24 : (seg24.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1453384174334 := by decide +kernel
  have val25 : (seg25.map (topScore (2 * ps.prod) (2 :: ps))).sum = 1355416090134 := by decide +kernel
  have val26 : (seg26.map (topScore (2 * ps.prod) (2 :: ps))).sum = 853125365894 := by decide +kernel
  rw [answer, segCover]
  simp only [List.map_append, List.sum_append, val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, val13, val14, val15, val16, val17, val18, val19, val20, val21, val22, val23, val24, val25, val26]
  decide +kernel
end JSeven
end

/- Finish -/
section
namespace JSeven
open OMA.S_mo_67907 ArithmeticFunction

private theorem vanishAux {l : List ℕ} {x : ℕ} (hx : x ∣ l.prod)
    (pr : ∀ p ∈ l, Nat.Prime p) (avoid : ∀ p ∈ l, ¬ p ∣ x) : x = 1 := by
  by_contra hn
  have hp := Nat.minFac_prime hn
  obtain ⟨p, hmem, hdp⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp
    (dvd_trans (Nat.minFac_dvd x) hx)
  have he : x.minFac = p := (Nat.dvd_prime (pr p hmem)).mp hdp |>.resolve_left hp.ne_one
  exact avoid p hmem (he ▸ Nat.minFac_dvd x)

theorem root_vanish (x : ℕ) (hx : x ∈ (2 * ps.prod).divisors)
    (avoid : ∀ p ∈ 2 :: ps, p < 3185 → ¬ p ∣ x) : x = 1 := by
  refine vanishAux (l := 2 :: ps) ?_ ?_ ?_
  · rw [List.prod_cons]
    exact (Nat.mem_divisors.mp hx).1
  · intro p h
    rcases List.mem_cons.mp h with rfl | hp
    · exact Nat.prime_two
    · exact (oddPrimes p hp).1
  · intro p h
    have hb : (2 :: ps).all (fun a => decide (a < 3185)) = true := by decide +kernel
    exact avoid p h (of_decide_eq_true (List.all_eq_true.mp hb p h))

private theorem mu_sum {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
      (f := fun i => if i = 1 then (1 : ℝ) else 0) (g := fun _ => 1)).mp
      (fun i hi => by simp [Nat.one_mem_divisors.mpr hi.ne']) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun i _ => (moebius i : ℝ) * 1)] at h
  simpa only [mul_one] using h

private theorem feasible_bound {m : ℕ} (hm : 0 < m) :
    BddAbove {t | Feasible m t} := by
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨(∑ d ∈ m.divisors, |(moebius d : ℝ)|) / ((m.totient : ℝ) / m), ?_⟩
  rintro t ⟨a, _, ha, hrow⟩
  have ht := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => (i.totient : ℝ))
      (g := fun i => (i : ℝ))).mp
      (fun i _ => by exact_mod_cast Nat.sum_totient i) m hm
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℝ) * (j : ℝ))] at ht
  have hmain : ∑ d ∈ m.divisors, (moebius d : ℝ) * (t / d) =
      t * ((m.totient : ℝ) / m) := by
    rw [← ht, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 hd0]
    field_simp
  have hzero : ∑ d ∈ m.divisors, (moebius d : ℝ) *
      (∑ D ∈ m.divisors.filter (d ∣ ·), a D) = 0 := by
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun D hD => ?_
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hm.ne' (Nat.mem_divisors.mp hD).1,
      ← Finset.sum_mul, mu_sum (Nat.pos_of_mem_divisors hD)]
    split
    · subst D; simp [ha]
    · exact zero_mul _
  apply (le_div_iff₀ (div_pos hφ hm')).mpr
  rw [← hmain, ← sub_zero (∑ d ∈ m.divisors, (moebius d : ℝ) * (t / d)), ← hzero,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hrow d hd))

private theorem jupper {m : ℕ} {y : ℝ} (hy : 0 < y) (hn : ¬ Feasible m y) :
    jlin m ≤ y := by
  have hz : Feasible m 0 := ⟨fun _ => 0, fun _ => le_rfl, rfl, fun _ _ => by simp⟩
  refine csSup_le (s := {t | Feasible m t}) ⟨0, hz⟩ ?_
  rintro t ⟨a, ha, h1, ht⟩
  by_contra! h
  have ht0 := hy.trans h
  have hk := div_pos hy ht0
  have hk' := (div_le_one ht0).mpr h.le
  apply hn
  refine ⟨fun D => y / t * a D, fun D => mul_nonneg hk.le (ha D), by simp [h1], ?_⟩
  intro d hd
  rw [← Finset.mul_sum, show y / d = y / t * (t / d) by field_simp, ← mul_sub]
  exact ⟨by nlinarith [(ht d hd).1], by nlinarith [(ht d hd).2]⟩

theorem contradiction (hF : ¬ Feasible (2 * ps.prod) 1614619)
    (hO : Feasible ps.prod 403655) :
    ¬ (∀ n : ℕ, 1 ≤ n → jlin (primorial' n) = 4 * jlin (primorial' n / 2)) := by
  intro h
  have hm : 0 < ps.prod := List.prod_pos fun p hp => (oddPrimes p hp).1.pos
  have lo : 403655 ≤ jlin ps.prod := le_csSup (feasible_bound hm) hO
  have hi := jupper (by norm_num) hF
  have he := h 450 (by decide)
  rw [full_product, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he
  linarith

end JSeven
end

/- FullLimit -/
section
namespace JSeven
open OMA.S_mo_67907
open scoped Classical

theorem full_impossible : ¬ Feasible (2 * ps.prod) 1614619 := by
  rintro ⟨w, nn, one, rows⟩
  have pos : 0 < ps.prod := List.prod_pos fun p hp => (oddPrimes p hp).1.pos
  have h : Fits (2 * ps.prod) w := ⟨Nat.mul_pos (by decide) pos,nn,one,rows⟩
  have ord : (2 :: ps).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun p hp => (oddPrimes p hp).2, ordered⟩
  have van : sift (2 * ps.prod) (2 :: ps) w 1 3185 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    split
    next e =>
      rw [root_vanish x hx e.2, one,mul_zero]
    · rfl
  have u := upperAnswer (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h ord van
  rw [combinedValue] at u
  norm_num at u

end JSeven
end

/- TriCheck -/
section
namespace JSeven.Tri

def guard (J S d w : ℕ) : Bool :=
  decide (J ≤ d * (w + S)) && decide (d * w ≤ J + d * S)

def canSkip (J S d : ℕ) : List ℕ → Bool
  | [] => true
  | p :: _ => decide (J ≤ d * p * S)

def next (J S d p : ℕ) (todo : List ℕ) (k : List ℕ → Bool) : Bool :=
  match todo with
  | [] => k []
  | q :: qs => if p = q then k qs else decide (J ≤ d * q * S) && k []

end JSeven.Tri
end

/- TriSemantic -/
section
namespace JSeven.Tri

def Valid (lo x : ℕ) : Prop :=
  x ∣ ps.prod ∧ ∀ q : ℕ, q.Prime → q ∣ x → lo < q

theorem Valid.no {x lo q : ℕ} (h : Valid lo x) (hq : q.Prime) (hl : q ≤ lo) :
    ¬ q ∣ x := fun hd => (h.2 q hq hd).not_ge hl

theorem Valid.step {x lo p : ℕ} (h : Valid p x) (hp : p ∈ ps) (hl : lo < p) :
    Valid lo (p*x) := by
  have pr := (oddPrimes p hp).1
  have hc := pr.coprime_iff_not_dvd.mpr (h.no pr le_rfl)
  refine ⟨hc.mul_dvd_of_dvd_of_dvd (List.dvd_prod hp) h.1, ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with he | he
  · have : q = p := ((Nat.dvd_prime pr).mp he).resolve_left hq.ne_one
    exact this.symm ▸ hl
  · exact hl.trans (h.2 q hq he)

theorem ps_sq : Squarefree ps.prod := by
  suffices ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ p ∈ l, Nat.Prime p) → Squarefree l.prod from
    this ps ordered (fun p hp => (oddPrimes p hp).1)
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hs hp
    have hpr := hp p List.mem_cons_self
    have hrest : ∀ q ∈ l, Nat.Prime q := fun q h => hp q (List.mem_cons_of_mem p h)
    have hc : p.Coprime l.prod := Nat.coprime_list_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hpr (hrest q h)).mpr ((List.pairwise_cons.mp hs).1 q h).ne
    rw [List.prod_cons, Nat.squarefree_mul hc]
    exact ⟨(Nat.prime_iff.mp hpr).squarefree, ih (List.pairwise_cons.mp hs).2 hrest⟩

theorem Valid.peel {p x : ℕ} (hp : p.Prime) (hd : p*x ∣ ps.prod)
    (hl : ∀ q : ℕ, q.Prime → q ∣ p*x → p ≤ q) : Valid p x := by
  refine ⟨dvd_trans (dvd_mul_left x p) hd, ?_⟩
  intro q hq h
  have hle := hl q hq (dvd_mul_of_dvd_right h p)
  apply lt_of_le_of_ne hle
  intro he
  subst q
  exact Nat.squarefree_iff_prime_squarefree.mp ps_sq p hp
    (dvd_trans (Nat.mul_dvd_mul_left p h) hd)

end JSeven.Tri
end

/- TriWeighted -/
section
namespace JSeven.Tri

def Compressed (R : List ℕ) (W : ℕ → ℕ) (J S K : ℕ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ D, 0 ≤ a D) ∧ a 1 = 0 ∧
    (∀ D ∈ ps.prod.divisors, a D ≠ 0 →
      (∀ p ∈ ps, 636 ≤ p → p ∣ D → p ∈ R) ∧
      (∀ p ∈ ps, 636 ≤ p → p ∣ D → ∀ q ∈ ps, 636 ≤ q → q ∣ D → p = q)) ∧
    (∀ d ∈ ps.prod.divisors, (∀ p ∈ ps, 636 ≤ p → ¬ p ∣ d) →
      |(J : ℝ) / S / d - ∑ D ∈ ps.prod.divisors.filter (d ∣ ·), a D| ≤ 1) ∧
    (∀ d ∈ ps.prod.divisors, (∀ p ∈ ps, 636 ≤ p → ¬ p ∣ d) →
      ∀ p ∈ R, 636 ≤ p →
        |((W p : ℝ) / K) * ((J : ℝ) / S / (p*d : ℕ)) -
          ∑ D ∈ ps.prod.divisors.filter ((p*d) ∣ ·), a D| ≤ (W p : ℝ) / K)

end JSeven.Tri
end

/- TriFacts -/
section
namespace JSeven.Tri

def Needed (R : List ℕ) (J S d lo q : ℕ) : Prop :=
  q.Prime ∧ q ∈ R ∧ lo < q ∧ d * q * S < J

structure Ready (R : List ℕ) (J S d lo : ℕ) (todo : List ℕ) : Prop where
  ord : todo.Pairwise (· < ·)
  mem : ∀ q, Needed R J S d lo q → q ∈ todo

variable {R : List ℕ} {J S d lo p : ℕ} {todo : List ℕ}

theorem Ready.skip (h : Ready R J S d lo todo) (hs : canSkip J S d todo = true) :
    ∀ q, ¬ Needed R J S d lo q := by
  intro q hq
  have hm := h.mem q hq
  cases todo with
  | nil => exact List.not_mem_nil hm
  | cons a l =>
    have he : a ≤ q := by
      rcases List.mem_cons.mp hm with rfl | hq'
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.ord).1 q hq').le
    have hle : J ≤ d * a * S := of_decide_eq_true hs
    exact hq.2.2.2.not_ge (hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)))

theorem Ready.next_ok (h : Ready R J S d lo todo) (hp : lo < p)
    {k : List ℕ → Bool} (hv : next J S d p todo k = true) :
    (∀ q, Needed R J S d lo q → p ≤ q) ∧
    ∃ qs, Ready R J S d p qs ∧ k qs = true := by
  have skip (hs : canSkip J S d todo = true) (hk : k [] = true) :
      (∀ q, Needed R J S d lo q → p ≤ q) ∧ ∃ qs, Ready R J S d p qs ∧ k qs = true := by
    refine ⟨fun q hq => (h.skip hs q hq).elim, [], ⟨(by simp), ?_⟩, hk⟩
    rintro q ⟨h1,h2,h3,h4⟩
    exact (h.skip hs q ⟨h1,h2,hp.trans h3,h4⟩).elim
  cases todo with
  | nil => exact skip rfl hv
  | cons a l =>
    by_cases he : p = a
    · subst a
      rw [next, if_pos rfl] at hv
      have hh := List.pairwise_cons.mp h.ord
      refine ⟨?_, l, ⟨hh.2, ?_⟩, hv⟩
      · intro q hq
        rcases List.mem_cons.mp (h.mem q hq) with rfl | hm
        · exact le_rfl
        · exact (hh.1 q hm).le
      · rintro q ⟨h1,h2,h3,h4⟩
        exact (List.mem_cons.mp (h.mem q ⟨h1,h2,hp.trans h3,h4⟩)).resolve_left h3.ne'
    · rw [next, if_neg he, Bool.and_eq_true] at hv
      exact skip hv.1 hv.2

private theorem mem_of_dvd {q : ℕ} (hp : q.Prime) (hd : q ∣ ps.prod) : q ∈ ps := by
  obtain ⟨r, hr, hdiv⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  have he : q = r := ((Nat.dvd_prime (oddPrimes r hr).1).mp hdiv).resolve_left hp.ne_one
  exact he.symm ▸ hr

def Tag (R : List ℕ) (j e : ℕ) : Prop :=
  (j = 1 ∨ j ∈ R ∧ 636 ≤ j ∧ j ∣ e) ∧ (∀ p ∈ ps, 636 ≤ p → p ∣ e → p = j)

theorem Tag.mem {j e q : ℕ} (ht : Tag R j e) (he : Valid lo e)
    (hsmall : ∀ p ∈ ps, p < 636 → p ∈ R) (hq : q.Prime) (hd : q ∣ e) : q ∈ R := by
  have hq' := mem_of_dvd hq (dvd_trans hd he.1)
  by_cases h : q < 636
  · exact hsmall q hq' h
  · have hh := ht.2 q hq' (le_of_not_gt h) hd
    rcases ht.1 with hj | hj
    · omega
    · exact hh.symm ▸ hj.1

end JSeven.Tri
end

/- TriCert -/
section
namespace JSeven.Tri

variable {R todo : List ℕ} {W : ℕ → ℕ} {J S K d lo : ℕ}

def weight (K : ℕ) (W : ℕ → ℕ) (j : ℕ) := if j = 1 then K else W j

theorem guard_zero {U : ℕ} (h : J ≤ d*S) : guard (J*U) (S*U) d 0 = true := by
  simpa [guard, Nat.mul_assoc] using Nat.mul_le_mul_right U h

theorem guard_castW {w U : ℕ} (hd : 0 < d) (hs : 0 < S) (hk : 0 < K)
    (h : guard (J*U) (S*U) d (w*K) = true) :
    |((U : ℝ) / K) * ((J : ℝ) / S / d) - w/S| ≤ (U : ℝ)/K := by
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (J : ℝ) * U ≤ d * ((w : ℝ) * K + S * (U : ℝ)) := by exact_mod_cast h.1
  have h2 : (d : ℝ) * (w * (K : ℝ)) ≤ (J : ℝ) * U + d * (S * (U : ℝ)) := by
    exact_mod_cast h.2
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end JSeven.Tri
end

/- Scatter -/
section
namespace JSeven.Tri
open scoped Classical

def largeSet := ps.toFinset.filter (636 ≤ ·)

def lowOnly (x : ℕ) : Prop := ∀ p ∈ largeSet, ¬ p ∣ x

lemma large_iff {p : ℕ} : p ∈ largeSet ↔ p ∈ ps ∧ 636 ≤ p := by
  simp only [largeSet, Finset.mem_filter, List.mem_toFinset]

lemma large_prime {p : ℕ} (hp : p ∈ largeSet) : p.Prime :=
  (oddPrimes _ (large_iff.mp hp).1).1

lemma mass_pos : 0 < ps.prod := List.prod_pos fun p hp => (oddPrimes p hp).1.pos

noncomputable def countRow (a : ℕ → ℝ) (d : ℕ) :=
  ∑ D ∈ ps.prod.divisors.filter (d ∣ ·), a D

structure Law (E : Finset ℕ) (a : ℕ → ℝ) : Prop where
  sub : E ⊆ largeSet
  nn : ∀ x, 0 ≤ a x
  zero : a 1 = 0
  only : ∀ x ∈ ps.prod.divisors, a x ≠ 0 →
    ∀ p ∈ largeSet, p ∣ x → p ∈ E ∧ lowOnly (x/p)

variable {E : Finset ℕ} {a : ℕ → ℝ} {d x p q : ℕ} {f : ℕ → ℕ → ℝ}

lemma supportLaw (sq : Squarefree ps.prod) {R : List ℕ} (hR : R.Sublist ps)
    (hn : ∀ x, 0 ≤ a x) (hz : a 1 = 0)
    (h : ∀ D ∈ ps.prod.divisors, a D ≠ 0 →
      (∀ p ∈ ps, 636 ≤ p → p ∣ D → p ∈ R) ∧
      (∀ p ∈ ps, 636 ≤ p → p ∣ D → ∀ q ∈ ps, 636 ≤ q → q ∣ D → p = q)) :
    Law (R.toFinset.filter (636 ≤ ·)) a := by
  refine ⟨?_,hn,hz,?_⟩
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    exact large_iff.mpr ⟨hR.subset (List.mem_toFinset.mp hp),he⟩
  intro x hx ha p hp hd
  obtain ⟨hp',hp''⟩ := large_iff.mp hp
  obtain ⟨m,v⟩ := h x hx ha
  refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (m p hp' hp'' hd),hp''⟩, ?_⟩
  intro q hq he
  obtain ⟨hq',hq''⟩ := large_iff.mp hq
  have hpx : p * (x / p) = x := Nat.mul_div_cancel' hd
  have hdq : p * q ∣ x := hpx ▸ Nat.mul_dvd_mul_left p he
  have eq := v p hp' hp'' hd q hq' hq'' (dvd_trans (dvd_mul_left _ _) hdq)
  subst q
  exact Nat.squarefree_iff_prime_squarefree.mp sq p (large_prime hp)
    (hdq.trans (Nat.mem_divisors.mp hx).1)

lemma spread_dvd (hq : q ∈ largeSet) (hx : x ∈ ps.prod.divisors)
    (hd : p ∣ x) (hl : lowOnly (x/p)) : q * (x/p) ∈ ps.prod.divisors := by
  have cop := (large_prime hq).coprime_iff_not_dvd.mpr (hl _ hq)
  exact Nat.mem_divisors.mpr ⟨cop.mul_dvd_of_dvd_of_dvd (List.dvd_prod (large_iff.mp hq).1)
    ((Nat.div_dvd_of_dvd hd).trans (Nat.mem_divisors.mp hx).1),
    mass_pos.ne'⟩

noncomputable def spread (E : Finset ℕ) (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (y : ℕ) : ℝ :=
    (if lowOnly y then a y else 0) +
      ∑ q ∈ largeSet, ∑ p ∈ E, f q p *
        ∑ x ∈ ps.prod.divisors.filter (p ∣ ·), if q * (x/p) = y then a x else 0

lemma spread_nn (h : Law E a) (hf : ∀ q ∈ largeSet, ∀ p ∈ E, 0 ≤ f q p)
    (y : ℕ) : 0 ≤ spread E f a y := by
  apply add_nonneg
  · split; exacts [h.nn y, le_rfl]
  refine Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun p hp =>
    mul_nonneg (hf q hq p hp) (Finset.sum_nonneg fun x _ => ?_)
  split; exacts [h.nn x,le_rfl]

lemma spread_one (h : Law E a) (f : ℕ → ℕ → ℝ) : spread E f a 1 = 0 := by
  unfold spread
  simp only [h.zero,ite_self,zero_add]
  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro x _
  exact if_neg fun eq => (large_prime hq).not_dvd_one ⟨_,eq.symm⟩

noncomputable def sliceMass (a : ℕ → ℝ) (d q p : ℕ) : ℝ :=
    ∑ x ∈ ps.prod.divisors.filter (p ∣ ·), if d ∣ q * (x/p) then a x else 0

lemma spread_row (h : Law E a) (f : ℕ → ℕ → ℝ) (d : ℕ) :
    countRow (spread E f a) d =
      (∑ x ∈ ps.prod.divisors.filter (d ∣ ·), if lowOnly x then a x else 0) +
      ∑ q ∈ largeSet, ∑ p ∈ E, f q p * sliceMass a d q p := by
  rw [countRow]
  simp only [spread, Finset.sum_add_distrib]
  rw [add_right_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (f q p * ·)
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
  by_cases z : a x = 0
  · simp [z]
  have hl := (h.only x hx z p (h.sub hp) hd).2
  have hy := spread_dvd hq hx hd hl
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,hy,true_and]

end JSeven.Tri
end

/- SmallMass -/
section
namespace JSeven.Tri
open scoped Classical
variable {E : Finset ℕ} {a : ℕ → ℝ} {d x p q : ℕ} {f : ℕ → ℕ → ℝ}

lemma small_quot (hd : lowOnly d) (hp : p ∈ largeSet) :
    d ∣ p * x ↔ d ∣ x := by
  have cop := ((large_prime hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  exact cop.dvd_mul_left

lemma row_twice (d p : ℕ) (a : ℕ → ℝ) :
    countRow a (p*d) =
      ∑ x ∈ ps.prod.divisors.filter (p ∣ ·), if p*d ∣ x then a x else 0 := by
  rw [countRow,Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · next hv => simp [dvd_trans (dvd_mul_right p d) hv]
  · simp_all only [ite_self]

lemma sMass_small (a : ℕ → ℝ) (hd : lowOnly d) (hp : p ∈ largeSet) (hq : q ∈ largeSet) :
    sliceMass a d q p = countRow a (p*d) := by
  rw [row_twice]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
  have em : p * d ∣ x ↔ d ∣ x / p := by
    simpa only [Nat.mul_div_cancel' he] using
      (mul_dvd_mul_iff_left (large_prime hp).pos.ne' : p*d ∣ p*(x/p) ↔ d ∣ x/p)
  simp only [em, small_quot hd hq]

lemma decompose (h : Law E a) (hd : lowOnly d) :
    (∑ x ∈ ps.prod.divisors.filter (d ∣ ·), if lowOnly x then a x else 0) +
      (∑ p ∈ E, countRow a (p*d)) = countRow a d := by
  have er : ∀ p ∈ E, countRow a (p*d) =
      ∑ x ∈ ps.prod.divisors.filter (d ∣ ·), if p ∣ x then a x else 0 := by
    intro p hp
    have cop := (large_prime (h.sub hp)).coprime_iff_not_dvd.mpr (hd p (h.sub hp))
    simp only [countRow,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have em : p*d ∣ x ↔ d ∣ x ∧ p ∣ x :=
      ⟨fun u => ⟨(dvd_mul_left _ _).trans u, (dvd_mul_right _ _).trans u⟩,
        fun u => cop.mul_dvd_of_dvd_of_dvd u.2 u.1⟩
    simp only [em, ite_and]
  rw [Finset.sum_congr rfl er,Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases za : a x = 0
  · simp [za]
  by_cases he : lowOnly x
  · rw [if_pos he, Finset.sum_eq_zero, add_zero]
    exact fun p hp => if_neg (he p (h.sub hp))
  rw [if_neg he, zero_add]
  unfold lowOnly at he
  push Not at he
  obtain ⟨p,hp,hdv⟩ := he
  obtain ⟨hp',hl⟩ := h.only x (Finset.mem_filter.mp hx).1 za p hp hdv
  rw [Finset.sum_eq_single_of_mem p hp', if_pos hdv]
  intro q hq hn
  apply if_neg
  intro dv
  have hv : q ∣ p*(x/p) := by rwa [Nat.mul_div_cancel' hdv]
  rcases (large_prime (h.sub hq)).dvd_mul.mp hv with hh | hh
  · exact hn (((Nat.dvd_prime (large_prime hp)).mp hh).resolve_left
      (large_prime (h.sub hq)).ne_one)
  exact hl q (h.sub hq) hh

lemma spread_low (h : Law E a) (hf : ∀ p ∈ E, ∑ q ∈ largeSet, f q p = 1)
    (hd : lowOnly d) : countRow (spread E f a) d = countRow a d := by
  rw [spread_row h, ← decompose h hd, add_right_inj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hz := fun q hq => sMass_small a hd (h.sub hp) (q := q) hq
  calc
    _ = ∑ q ∈ largeSet, f q p * countRow a (p*d) :=
      Finset.sum_congr rfl fun q hq => congrArg (f q p * ·) (hz q hq)
    _ = _ := by rw [← Finset.sum_mul,hf _ hp,one_mul]

end JSeven.Tri
end

/- HighMass -/
section
namespace JSeven.Tri
open scoped Classical
variable {E : Finset ℕ} {a : ℕ → ℝ} {d x p q r : ℕ} {f : ℕ → ℕ → ℝ}

lemma quot_mul (hp : p ∈ largeSet) (hx : p ∣ x) :
    p*d ∣ x ↔ d ∣ x/p := by
  simpa only [Nat.mul_div_cancel' hx] using
    (mul_dvd_mul_iff_left (large_prime hp).pos.ne' : p*d ∣ p*(x/p) ↔ d ∣ x/p)

lemma sMass_equal (a : ℕ → ℝ) (d : ℕ) (hp : p ∈ largeSet) (hq : q ∈ largeSet) :
    sliceMass a (q*d) q p = countRow a (p*d) := by
  rw [row_twice]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
  simp only [quot_mul hp he, mul_dvd_mul_iff_left (large_prime hq).pos.ne']

lemma sMass_diff (h : Law E a) (d : ℕ) (hp : p ∈ E) (hq : q ∈ largeSet)
    (hr : r ∈ largeSet) (hne : r ≠ q) :
    sliceMass a (q*d) r p = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  split
  next hv =>
    by_contra ha
    have hl := (h.only x hx ha p (h.sub hp) he).2
    rcases (large_prime hq).dvd_mul.mp ((dvd_mul_right _ _).trans hv) with v | v
    · exact hne (((Nat.dvd_prime (large_prime hr)).mp v).resolve_left (large_prime hq).ne_one).symm
    exact hl q hq v
  · rfl

lemma spread_high (h : Law E a) (f : ℕ → ℕ → ℝ) (d : ℕ) (hq : q ∈ largeSet) :
    countRow (spread E f a) (q*d) = ∑ p ∈ E, f q p * countRow a (p*d) := by
  rw [spread_row h,Finset.sum_eq_zero,zero_add,Finset.sum_eq_single_of_mem q hq]
  · exact Finset.sum_congr rfl fun p hp =>
      congrArg (f q p * ·) (sMass_equal a d (h.sub hp) hq)
  · intro r hr hn
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [sMass_diff h d hp hq hr hn,mul_zero]
  · intro x hx
    exact if_neg fun hl : lowOnly x => hl q hq
      ((dvd_mul_right q d).trans (Finset.mem_filter.mp hx).2)

lemma spread_many (h : Law E a) (f : ℕ → ℕ → ℝ)
    (hq : q ∈ largeSet) (hd : ¬ lowOnly d) :
    countRow (spread E f a) (q*d) = 0 := by
  rw [spread_high h f d hq]
  refine Finset.sum_eq_zero fun p hp => ?_
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  by_contra hn
  have px := (dvd_mul_right p d).trans he
  have hl := (h.only x hx hn p (h.sub hp) px).2
  exact hd fun r hr he' => hl r hr (he'.trans ((quot_mul (h.sub hp) px).mp he))

end JSeven.Tri
end

/- Average -/
section
namespace JSeven.Tri
open scoped Classical

structure Blend (E : Finset ℕ) (F : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ q ∈ largeSet, ∀ p ∈ E, 0 ≤ f q p
  col : ∀ p ∈ E, ∑ q ∈ largeSet, f q p = 1
  norm : ∀ q ∈ largeSet, ∑ p ∈ E, f q p * F p = 1
  inv : ∀ q ∈ largeSet, |(q : ℝ)⁻¹ - ∑ p ∈ E, f q p * F p * (p : ℝ)⁻¹| ≤
    1 / 100000000000000

variable {E : Finset ℕ} {a F : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {q d : ℕ} {u : ℝ}

lemma average_row (h : Blend E F f) (hq : q ∈ largeSet)
    (h₁ : 0 ≤ u) (h₂ : u ≤ 403656) (b : ℕ → ℝ)
    (hb : ∀ p ∈ E, |F p * (u / p) - b p| ≤ F p) :
    |u / q - ∑ p ∈ E, f q p * b p| ≤ 1 + 1 / 100000000 := by
  have ha : |u * ((q : ℝ)⁻¹ - ∑ p ∈ E, f q p * F p * (p : ℝ)⁻¹)| ≤
      1 / 100000000 := by
    rw [abs_mul, abs_of_nonneg h₁]
    exact (mul_le_mul h₂ (h.inv q hq) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : |∑ p ∈ E, f q p * (F p * (u / p) - b p)| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.norm q hq).le)
    refine Finset.sum_le_sum fun p hp => ?_
    rw [abs_mul, abs_of_nonneg (h.nn q hq p hp)]
    exact mul_le_mul_of_nonneg_left (hb p hp) (h.nn q hq p hp)
  have eq : u / q - ∑ p ∈ E, f q p * b p =
      u * ((q : ℝ)⁻¹ - ∑ p ∈ E, f q p * F p * (p : ℝ)⁻¹) +
      ∑ p ∈ E, f q p * (F p * (u / p) - b p) := by
    simp only [div_eq_mul_inv, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have ep : ∑ p ∈ E, u * (f q p * F p * (p : ℝ)⁻¹) =
        ∑ p ∈ E, f q p * (F p * (u * (p : ℝ)⁻¹)) := Finset.sum_congr rfl fun _ _ => by ring
    rw [ep]
    ring
  rw [eq, add_comm (1:ℝ)]
  exact (abs_add_le _ _).trans (add_le_add ha hc)

lemma uniform_row (h : Law E a) (hb : Blend E F f)
    (hu : 0 ≤ u) (hub : u ≤ 403656)
    (hs : ∀ d ∈ ps.prod.divisors, lowOnly d → |u / d - countRow a d| ≤ 1)
    (hi : ∀ d ∈ ps.prod.divisors, lowOnly d → ∀ p ∈ E,
      |F p * (u / (p*d : ℕ)) - countRow a (p*d)| ≤ F p)
    (hd : d ∈ ps.prod.divisors) :
    |u / d - countRow (spread E f a) d| ≤ 1 + 1 / 100000000 := by
  by_cases low : lowOnly d
  · rw [spread_low h hb.col low]
    exact (hs d hd low).trans (by norm_num)
  unfold lowOnly at low
  push Not at low
  obtain ⟨q,hq,⟨t,rfl⟩⟩ := low
  have ht := Nat.mem_divisors.mpr
    ⟨(dvd_mul_left t q).trans (Nat.mem_divisors.mp hd).1, mass_pos.ne'⟩
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_mem_divisors ht
  by_cases sm : lowOnly t
  · rw [spread_high h f t hq, Nat.cast_mul, mul_comm (q:ℝ), ← div_div]
    have le : u / t ≤ 403656 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < t)]
      linarith
    refine average_row hb hq (by positivity) le (fun p => countRow a (p*t)) ?_
    intro p hp
    have hh := hi t ht sm p hp
    rwa [Nat.cast_mul,mul_comm (p:ℝ),← div_div] at hh
  rw [spread_many h f hq sm, sub_zero, abs_of_nonneg (by positivity)]
  unfold lowOnly at sm
  push Not at sm
  obtain ⟨r,hr,hrt⟩ := sm
  have h₁ := (large_iff.mp hq).2
  have h₂ := (large_iff.mp hr).2.trans (Nat.le_of_dvd (Nat.pos_of_mem_divisors ht) hrt)
  have h₃ : (404496:ℝ) ≤ (↑(q*t) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul h₁ h₂
  exact (div_le_one (by linarith : (0:ℝ) < ↑(q*t))).mpr (by linarith) |>.trans (by norm_num)

theorem obtain_feasible {R : List ℕ} {W : ℕ → ℕ} {J S K : ℕ}
    (hR : R.Sublist ps) (hc : Compressed R W J S K)
    (hb : Blend (R.toFinset.filter (636 ≤ ·)) (fun p => (W p : ℝ)/K) f)
    (hJ : 403655 + 1/100 ≤ (J:ℝ)/S) (hub : (J:ℝ)/S ≤ 403656) :
    OMA.S_mo_67907.Feasible ps.prod 403655 := by
  obtain ⟨a,hn,hz,h,hs,hi⟩ := hc
  have law := supportLaw ps_sq hR hn hz h
  let b := spread (R.toFinset.filter (636 ≤ ·)) f a
  let u : ℝ := (J:ℝ)/S
  have hu : 0 < u := by dsimp [u]; linarith
  have hsmall : ∀ d, lowOnly d → ∀ p ∈ ps, 636 ≤ p → ¬p ∣ d :=
    fun _ hl p hp he => hl p (large_iff.mpr ⟨hp,he⟩)
  have hr : ∀ d ∈ ps.prod.divisors, |u / d - countRow b d| ≤ 1 + 1 / 100000000 :=
    fun d hd => uniform_row law hb hu.le hub
      (fun x hx l => hs x hx (hsmall x l))
      (fun x hx l p hp => hi x hx (hsmall x l) p
        (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2) hd
  have hf : 0 ≤ 403655 / u := by positivity
  refine ⟨fun x => (403655 / u) * b x,
    fun x => mul_nonneg hf (spread_nn law hb.nn x), ?_, ?_⟩
  · dsimp [b]; rw [spread_one law, mul_zero]
  intro d hd
  apply abs_le.mp
  rw [← Finset.mul_sum, show (403655:ℝ)/d = 403655/u * (u/d) by field_simp,
    ← mul_sub,abs_mul,abs_of_nonneg hf]
  apply (mul_le_mul_of_nonneg_left (hr d hd) hf).trans
  rw [div_mul_eq_mul_div,div_le_one hu]
  dsimp [u]
  linarith

end JSeven.Tri
end

/- Amounts -/
section
namespace JSeven.Tri

def denom : ℕ := 1099511627776

def ends : List ℕ := [641, 719, 727, 797, 809, 937, 941, 1471, 1481, 1549, 1553, 1747, 1753, 2441, 2447, 2969, 2971, 3181]

def reps := ps.filter (fun p => decide (p < 636) || ends.contains p)

def factorW (p : ℕ) : ℕ :=
  if p = 641 then 8081820867862 else
  if p = 719 then 6211830293226 else
  if p = 727 then 6581173260901 else
  if p = 797 then 5513454644635 else
  if p = 809 then 11682953675278 else
  if p = 937 then 10307278880242 else
  if p = 941 then 35885411651797 else
  if p = 1471 then 45478448803627 else
  if p = 1481 then 7211301352391 else
  if p = 1549 then 4883326553145 else
  if p = 1553 then 15607185603476 else
  if p = 1747 then 15179139974252 else
  if p = 1753 then 42524095705379 else
  if p = 2441 then 56431950794461 else
  if p = 2447 then 32521692249870 else
  if p = 2969 then 40046075183346 else
  if p = 2971 then 11693635755853 else
  if p = 3181 then 12495620055219 else
  0

def part (q p a b : ℕ) : ℕ :=
  let u := (2 * denom * a * (b - q) + q * (b - a)) / (2 * q * (b - a))
  if p = a then u else if p = b then denom-u else 0

def mixN (q p : ℕ) : ℕ :=
  if q ≤ 719 then part q p 641 719 else
  if q ≤ 797 then part q p 727 797 else
  if q ≤ 937 then part q p 809 937 else
  if q ≤ 1471 then part q p 941 1471 else
  if q ≤ 1549 then part q p 1481 1549 else
  if q ≤ 1747 then part q p 1553 1747 else
  if q ≤ 2441 then part q p 1753 2441 else
  if q ≤ 2969 then part q p 2447 2969 else
  if q ≤ 3181 then part q p 2971 3181 else
  0

def bigList := ps.filter (636 ≤ ·)

lemma rep_sub : reps.Sublist ps := List.filter_sublist

lemma rep_small : ∀ p ∈ ps, p < 636 → p ∈ reps := by
  intro p hp h
  simp [reps, hp, h]

lemma rep_ends : reps.filter (636 ≤ ·) = ends := by decide +kernel

lemma end_nodup : ends.Nodup := by decide +kernel

lemma big_nodup : bigList.Nodup := ordered.nodup.filter _

lemma wpos : ends.all (fun p => decide (0 < factorW p)) = true := by decide +kernel

end JSeven.Tri
end

/- Sums -/
section
namespace JSeven.Tri

def scaleInv (p : ℕ) : ℕ := 10000000000000000 / p

def columnOK (p : ℕ) : Bool :=
  decide ((bigList.map (fun q => mixN q p)).sum = factorW p)

def rowOK (q : ℕ) : Bool :=
  let c := denom * scaleInv q
  let d := (ends.map (fun p => mixN q p * scaleInv p)).sum
  decide ((ends.map (mixN q)).sum = denom) &&
  decide (c ≤ d + 50*denom) && decide (d ≤ c + 50*denom)

set_option maxHeartbeats 8000000 in
theorem cols_ok : ends.all columnOK = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem rows_ok : bigList.all rowOK = true := by decide +kernel

end JSeven.Tri
end

/- RoundInv -/
section
namespace JSeven.Tri
open scoped Classical

theorem ends_eq : reps.toFinset.filter (636 ≤ ·) = ends.toFinset := by
  rw [← rep_ends]
  ext p
  simp

theorem large_eq : largeSet = bigList.toFinset := by
  ext p
  simp [largeSet,bigList]

theorem ends_large : ends.toFinset ⊆ largeSet := by
  intro p hp
  rw [← ends_eq] at hp
  obtain ⟨u,v⟩ := Finset.mem_filter.mp hp
  exact large_iff.mpr ⟨rep_sub.subset (List.mem_toFinset.mp u),v⟩

theorem factor_pos {p : ℕ} (hp : p ∈ ends.toFinset) : (0:ℝ) < factorW p := by
  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp wpos p (List.mem_toFinset.mp hp))

theorem col_totals {p : ℕ} (hp : p ∈ ends.toFinset) :
    (∑ q ∈ largeSet, (mixN q p : ℝ)) = factorW p := by
  have h := of_decide_eq_true (List.all_eq_true.mp cols_ok p (List.mem_toFinset.mp hp))
  rw [← List.sum_toFinset _ big_nodup] at h
  rw [large_eq, ← Nat.cast_sum,h]

theorem row_totals {q : ℕ} (hq : q ∈ largeSet) :
    (∑ p ∈ ends.toFinset, (mixN q p : ℝ)) = denom ∧
    (denom : ℝ) * scaleInv q ≤
      (∑ p ∈ ends.toFinset, (mixN q p : ℝ) * scaleInv p) + 50 * denom ∧
    (∑ p ∈ ends.toFinset, (mixN q p : ℝ) * scaleInv p) ≤
      (denom : ℝ) * scaleInv q + 50 * denom := by
  rw [large_eq] at hq
  have h := List.all_eq_true.mp rows_ok q (List.mem_toFinset.mp hq)
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← List.sum_toFinset _ end_nodup,← List.sum_toFinset _ end_nodup] at h
  exact ⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2, by exact_mod_cast h.2⟩

lemma inv_close {p : ℕ} (hp : p ∈ largeSet) :
    (scaleInv p : ℝ) ≤ 10000000000000000 * (p:ℝ)⁻¹ ∧
    10000000000000000 * (p:ℝ)⁻¹ ≤ scaleInv p + 1 := by
  have pp := (large_prime hp).pos
  have pp' : (0:ℝ) < p := by exact_mod_cast pp
  rw [← div_eq_mul_inv, le_div_iff₀ pp', div_le_iff₀ pp']
  refine ⟨by exact_mod_cast Nat.div_mul_le_self 10000000000000000 p, ?_⟩
  rw [add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add pp (a:=10000000000000000)).le

lemma denom_pos : (0:ℝ) < denom := by norm_num [denom]

lemma inv_mean {q : ℕ} (hq : q ∈ largeSet) :
    |(q:ℝ)⁻¹ - (∑ p ∈ ends.toFinset, (mixN q p : ℝ) * (p:ℝ)⁻¹) / denom| ≤
    1 / 100000000000000 := by
  obtain ⟨tot,l,h⟩ := row_totals hq
  obtain ⟨t₁,t₂⟩ := inv_close hq
  let z := fun p => (mixN q p : ℝ)
  have e₁ : (∑ p ∈ ends.toFinset, z p * scaleInv p) ≤
      10000000000000000 * ∑ p ∈ ends.toFinset, z p * (p:ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (inv_close (ends_large hp)).1 (Nat.cast_nonneg _)
  have e₂ : 10000000000000000 * (∑ p ∈ ends.toFinset, z p * (p:ℝ)⁻¹) ≤
      (∑ p ∈ ends.toFinset, z p * scaleInv p) + denom := by
    rw [Finset.mul_sum,← tot,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_left_comm]
    have g := mul_le_mul_of_nonneg_left (inv_close (ends_large hp)).2 (Nat.cast_nonneg (α:=ℝ) (mixN q p))
    rwa [mul_add,mul_one] at g
  have hd := denom_pos
  rw [← mul_div_cancel_right₀ (q:ℝ)⁻¹ hd.ne',← sub_div,abs_div,abs_of_pos hd,
    div_le_iff₀ hd, abs_le]
  dsimp [z] at e₁ e₂
  have u := mul_le_mul_of_nonneg_left t₁ hd.le
  have v := mul_le_mul_of_nonneg_left t₂ hd.le
  constructor <;> linarith only [e₁,e₂,l,h,u,v,hd]

end JSeven.Tri
end

/- BlendProof -/
section
namespace JSeven.Tri

noncomputable def rates (q p : ℕ) : ℝ := (mixN q p : ℝ) / factorW p

lemma rates_weight (q p : ℕ) (hp : p ∈ ends.toFinset) :
    rates q p * ((factorW p : ℝ) / denom) = (mixN q p : ℝ) / denom := by
  rw [rates,← mul_div_assoc,div_mul_cancel₀ _ (factor_pos hp).ne']

lemma real_blend : Blend (reps.toFinset.filter (636 ≤ ·))
    (fun p => (factorW p : ℝ) / denom) rates := by
  rw [ends_eq]
  constructor
  · intro q _ p _
    unfold rates
    positivity
  · intro p hp
    simp only [rates,← Finset.sum_div,col_totals hp,div_self (factor_pos hp).ne']
  · intro q hq
    calc
      _ = ∑ p ∈ ends.toFinset, (mixN q p : ℝ) / denom :=
        Finset.sum_congr rfl fun p hp => rates_weight q p hp
      _ = _ := by rw [← Finset.sum_div,(row_totals hq).1,div_self denom_pos.ne']
  · intro q hq
    have he : (∑ p ∈ ends.toFinset, rates q p * ((factorW p : ℝ) / denom) * (p:ℝ)⁻¹) =
        (∑ p ∈ ends.toFinset, (mixN q p : ℝ) * (p:ℝ)⁻¹) / denom := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [rates_weight q p hp, div_mul_eq_mul_div]
    rw [he]
    exact inv_mean hq

theorem from_compressed
    (hc : Compressed reps factorW 6772207648768 16777216 denom) :
    ¬ (∀ n : ℕ, 1 ≤ n → OMA.S_mo_67907.jlin (OMA.S_mo_67907.primorial' n) =
      4 * OMA.S_mo_67907.jlin (OMA.S_mo_67907.primorial' n / 2)) := by
  apply JSeven.contradiction full_impossible
  exact obtain_feasible rep_sub hc real_blend (by norm_num) (by norm_num)

end JSeven.Tri
end

/- MomDefs -/
section
namespace JSeven.Tri

def MomCert (R : List ℕ) (W : ℕ → ℕ) (J S K : ℕ) : Prop :=
  ∃ (v : Finset ℕ) (a : ℕ → ℕ) (M : ℕ → ℕ → ℕ), 1 ∈ v ∧ a 1 = 0 ∧
    (∀ d ∈ v, d ∈ ps.prod.divisors ∧ ∃ j, Tag R j d ∧
      guard (J*weight K W j) (S*weight K W j) d (M d 1*K) = true) ∧
    (∀ d ∈ v, ∀ p ∈ R, p ∣ d → d/p ∈ v) ∧
    (∀ d ∈ v, ∀ p ∈ R, ¬ p ∣ d → d*p*S < J → d*p ∈ v) ∧
    (∀ d ∈ v, ∀ lo : ℕ, M d lo = a d +
      ∑ p ∈ R.toFinset.filter (fun p => lo < p ∧ d*p ∈ v), M (d*p) p)

end JSeven.Tri
end

/- MomProof -/
section
namespace JSeven.Tri
open scoped Classical

variable {R : List ℕ} {W : ℕ → ℕ} {J S K : ℕ}

private def Trail (d lo D : ℕ) := ∃ x, D = d*x ∧ Valid lo x

theorem MomCert.compressed (h : MomCert R W J S K)
    (hR : R.Sublist ps) (hsmall : ∀ p ∈ ps, p < 636 → p ∈ R)
    (hS : 0 < S) (hK : 0 < K) : Compressed R W J S K := by
  obtain ⟨v,a,M,h1,ha,hv,down,up,recM⟩ := h
  have pos : 0 < ps.prod := List.prod_pos fun q hq => (oddPrimes q hq).1.pos
  have vd (D) (hD : D ∈ v) : D ∣ ps.prod := (Nat.mem_divisors.mp (hv D hD).1).1
  have vp (D) (hD : D ∈ v) := Nat.pos_of_dvd_of_pos (vd D hD) pos
  have valid {D : ℕ} (hd : D ∣ ps.prod) : Valid 1 D := ⟨hd, fun _ hp _ => hp.one_lt⟩
  have prime (D) (hD : D ∈ v) (p : ℕ) (hp : p.Prime) (hd : p ∣ D) : p ∈ R := by
    obtain ⟨_,ht,_⟩ := (hv D hD).2
    exact ht.mem (valid (vd D hD)) hsmall hp hd
  have lower (d x) (hx : d*x ∈ v) : d ∈ v := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases e : x = 1
      · simpa [e] using hx
      obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd e
      have pd := dvd_mul_of_dvd_right hpx d
      have xpos := Nat.pos_of_dvd_of_pos (dvd_mul_left x d) (vp _ hx)
      apply ih (x/p) (Nat.div_lt_self xpos hp.one_lt)
      rw [← Nat.mul_div_assoc d hpx]
      exact down _ hx p (prime _ hx p hp pd) pd
  have covered (D : ℕ) (hd : D ∣ ps.prod)
      (hr : ∀ p : ℕ, p.Prime → p ∣ D → p ∈ R) (hs : D*S < J) : D ∈ v := by
    induction D using Nat.strong_induction_on with
    | h D ih =>
      by_cases e : D = 1
      · exact e.symm ▸ h1
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
      have lt := Nat.div_lt_self (Nat.pos_of_dvd_of_pos hd pos) hp.one_lt
      have dd := Nat.div_dvd_of_dvd hpd
      have hm := ih (D/p) lt (dd.trans hd) (fun q hq h => hr q hq (h.trans dd))
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ lt.le) hs)
      have hn : ¬ p ∣ D/p := by
        intro h'
        apply Nat.squarefree_iff_prime_squarefree.mp ps_sq p hp
        exact (Nat.mul_dvd_mul_left p h').trans (by rw [Nat.mul_div_cancel' hpd]; exact hd)
      simpa only [Nat.div_mul_cancel hpd] using up _ hm p (hr p hp hpd) hn
        (by rw [Nat.div_mul_cancel hpd]; exact hs)
  have branch (d lo D : ℕ) (hd : d ∈ v) (hD : D ∈ v) :
      (if D = d then a D else 0) +
        (∑ p ∈ R.toFinset.filter (fun p => lo < p ∧ d*p ∈ v),
          if Trail (d*p) p D then a D else 0) =
      if Trail d lo D then a D else 0 := by
    have mul (p) (hp : p ∈ R.toFinset.filter (fun p => lo < p ∧ d*p ∈ v)) :
        p ∈ ps ∧ lo < p := by
      obtain ⟨hm,hl,_⟩ := Finset.mem_filter.mp hp
      exact ⟨hR.subset (List.mem_toFinset.mp hm),hl⟩
    by_cases h : Trail d lo D
    · rw [if_pos h]
      obtain ⟨x,rfl,hx⟩ := h
      by_cases he : x = 1
      · subst x
        rw [Nat.mul_one, if_pos rfl, Finset.sum_eq_zero, add_zero]
        intro p hp
        apply if_neg
        rintro ⟨y,hdy,_⟩
        have h1 : 1 = p*y := Nat.eq_of_mul_eq_mul_left (vp _ hd)
          (by rw [Nat.mul_one, ← Nat.mul_assoc]; exact hdy)
        exact (oddPrimes p (mul p hp).1).1.not_dvd_one (h1.symm ▸ dvd_mul_right p y)
      have ne : d*x ≠ d := fun e => he (Nat.eq_of_mul_eq_mul_left (vp _ hd)
        (by rw [Nat.mul_one]; exact e))
      let q := x.minFac
      have hq : q.Prime := Nat.minFac_prime he
      have hdiv : q ∣ x := Nat.minFac_dvd x
      have hr := prime _ hD q hq (dvd_mul_of_dvd_right hdiv d)
      have hv' : d*q ∈ v := lower (d*q) (x/q)
        (by rwa [Nat.mul_assoc,Nat.mul_div_cancel' hdiv])
      have hm : q ∈ R.toFinset.filter (fun p => lo < p ∧ d*p ∈ v) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,hx.2 _ hq hdiv,hv'⟩
      rw [if_neg ne,zero_add,Finset.sum_eq_single_of_mem q hm]
      · apply if_pos
        refine ⟨x/q,by rw [Nat.mul_assoc,Nat.mul_div_cancel' hdiv],?_⟩
        apply Valid.peel hq
        · rw [Nat.mul_div_cancel' hdiv]; exact hx.1
        · rw [Nat.mul_div_cancel' hdiv]
          exact fun _ h' h'' => Nat.minFac_le_of_dvd h'.two_le h''
      · intro p hp hn
        apply if_neg
        rintro ⟨y,hdy,hy⟩
        have pr := (oddPrimes p (mul p hp).1).1
        have hxy : x = p*y := Nat.eq_of_mul_eq_mul_left (vp _ hd)
          (by rw [← Nat.mul_assoc]; exact hdy)
        have le : q ≤ p := Nat.minFac_le_of_dvd pr.two_le ⟨y,hxy⟩
        rw [hxy] at hdiv
        rcases hq.dvd_mul.mp hdiv with h | h
        · exact hn (((Nat.dvd_prime pr).mp h).resolve_left hq.ne_one).symm
        · exact hy.no hq le h
    · have ne : D ≠ d := by
        rintro rfl
        exact h ⟨1,by simp,one_dvd _,fun q hq hq' => (hq.not_dvd_one hq').elim⟩
      rw [if_neg ne,if_neg h,zero_add]
      refine Finset.sum_eq_zero fun p hp => if_neg ?_
      rintro ⟨x,rfl,hx⟩
      exact h ⟨p*x,Nat.mul_assoc _ _ _,hx.step (mul p hp).1 (mul p hp).2⟩
  have total (n : ℕ) (d : ℕ) (hd : d ∈ v) (ht : ps.prod < d+n) (lo : ℕ) :
      M d lo = ∑ D ∈ v, if Trail d lo D then a D else 0 := by
    induction n generalizing d lo with
    | zero => exact (ht.not_ge (Nat.le_of_dvd pos (vd d hd))).elim
    | succ n ih =>
      have step (p) (hp : p ∈ R.toFinset.filter (fun p => lo < p ∧ d*p ∈ v)) :
          M (d*p) p = ∑ D ∈ v, if Trail (d*p) p D then a D else 0 := by
        obtain ⟨hm,_,hm'⟩ := Finset.mem_filter.mp hp
        have lt := lt_mul_of_one_lt_right (vp d hd)
          (oddPrimes p (hR.subset (List.mem_toFinset.mp hm))).1.one_lt
        exact ih _ hm' (ht.trans_le (by rw [Nat.add_succ, ← Nat.succ_add]; exact Nat.add_le_add_right lt n)) _
      have one : a d = ∑ D ∈ v, if D = d then a D else 0 := by simp [hd]
      rw [recM _ hd,Finset.sum_congr rfl step,Finset.sum_comm,one,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D hD => branch _ _ D hd hD
  let b (D : ℕ) := if D ∈ v then a D else 0
  have main (d j : ℕ) (hd : d ∣ ps.prod) (tag : Tag R j d) :
      |((weight K W j : ℝ) / K) * ((J : ℝ) / S / d) -
        ∑ D ∈ ps.prod.divisors.filter (d ∣ ·), (b D : ℝ) / S| ≤
        (weight K W j : ℝ) / K := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    apply guard_castW (Nat.pos_of_dvd_of_pos hd pos) hS hK
    rw [Finset.sum_filter]
    have eq : (∑ D ∈ ps.prod.divisors, if d ∣ D then b D else 0) =
        ∑ D ∈ v, if Trail d 1 D then a D else 0 := by
      have sub : v ⊆ ps.prod.divisors := fun D hD => (hv D hD).1
      have zero : ∀ D ∈ ps.prod.divisors, D ∉ v → (if d ∣ D then b D else 0) = 0 := by
        intro D _ hD
        simp [b,hD]
      rw [← Finset.sum_subset sub zero]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hiff : Trail d 1 D ↔ d ∣ D := by
        constructor
        · rintro ⟨x,hx,_⟩; exact ⟨x,hx⟩
        · rintro ⟨x,rfl⟩
          exact ⟨x,rfl,valid ((dvd_mul_left x d).trans (vd _ hD))⟩
      simp only [hiff,b,if_pos hD]
    rw [eq]
    by_cases hm : d ∈ v
    · rw [← total ps.prod d hm (Nat.lt_add_of_pos_left (vp d hm))]
      obtain ⟨k,tk,hk⟩ := (hv d hm).2
      have heq : k = j := by
        rcases tk.1 with a | ⟨hp,hl,hp'⟩
        · rcases tag.1 with b | ⟨hp,hl,hp'⟩
          · exact a.trans b.symm
          · exact (tk.2 j (hR.subset hp) hl hp').symm
        · exact tag.2 k (hR.subset hp) hl hp'
      exact heq ▸ hk
    · have ge : J ≤ d*S := le_of_not_gt fun hlt => hm (covered d hd
        (fun _ hp hp' => tag.mem (valid hd) hsmall hp hp') hlt)
      have zero (D) (hD : D ∈ v) : (if Trail d 1 D then a D else 0) = 0 := by
        apply if_neg
        rintro ⟨x,rfl,_⟩
        exact hm (lower _ _ hD)
      rw [Finset.sum_eq_zero zero,zero_mul]
      exact guard_zero ge
  refine ⟨fun D => (b D : ℝ) / S, fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_, ?_, ?_⟩
  · simp [b,h1,ha]
  · intro D _ hD
    have hm : D ∈ v := by
      by_contra hn
      exact hD (by simp [b,hn])
    obtain ⟨_,hx,_⟩ := (hv D hm).2
    constructor
    · intro p hp hl hd
      have eq := hx.2 p hp hl hd
      rcases hx.1 with hj | hj
      · omega
      · exact eq.symm ▸ hj.1
    · exact fun p hp hl hd q hq hl' hd' => (hx.2 p hp hl hd).trans (hx.2 q hq hl' hd').symm
  · intro d hd hs
    have tag : Tag R 1 d := ⟨Or.inl rfl, fun q hq hl h => (hs q hq hl h).elim⟩
    simpa only [weight, if_true, div_self ((Nat.cast_pos.mpr hK : 0 < (K : ℝ)).ne'), one_mul]
      using main d 1 (Nat.mem_divisors.mp hd).1 tag
  · intro d hd hs p hp hl
    have hp' := hR.subset hp
    have hpr := (oddPrimes p hp').1
    have hcop := hpr.coprime_iff_not_dvd.mpr (hs p hp' hl)
    have hdiv := hcop.mul_dvd_of_dvd_of_dvd (List.dvd_prod hp') (Nat.mem_divisors.mp hd).1
    have tag : Tag R p (p*d) := by
      refine ⟨Or.inr ⟨hp, hl, dvd_mul_right p d⟩, ?_⟩
      intro q hq hl' hq'
      rcases (oddPrimes q hq).1.dvd_mul.mp hq' with h | h
      · exact ((Nat.dvd_prime hpr).mp h).resolve_left (oddPrimes q hq).1.ne_one
      · exact (hs q hq hl' h).elim
    simpa only [weight, if_neg hpr.ne_one] using main (p*d) p hdiv tag

end JSeven.Tri
end

/- GraphDefs -/
section
namespace JSeven.Tri

def GraphOK (R : List ℕ) (W : ℕ → ℕ) (J S K n : ℕ) (d a : ℕ → ℕ)
    (M : ℕ → ℕ → ℕ) (C : ℕ → Finset ℕ) (child : ℕ → ℕ → ℕ) : Prop :=
  0 < n ∧ d 0 = 1 ∧ a 0 = 0 ∧ (∀ i, i+1 < n → d i < d (i+1)) ∧
    (∑ i ∈ Finset.range n, (C i).card) =
      (∑ i ∈ Finset.range n, (R.toFinset.filter (· ∣ d i)).card) ∧
    (∀ i < n, d i ∈ ps.prod.divisors ∧ ∃ j, Tag R j (d i) ∧
      guard (J*weight K W j) (S*weight K W j) (d i) (M i 1*K) = true) ∧
    (∀ i < n, ∀ p ∈ C i, p ∈ R ∧ child i p < n ∧ d (child i p) = d i*p) ∧
    (∀ i < n, ∀ p ∈ R, ¬p ∣ d i → d i*p*S < J → p ∈ C i) ∧
    (∀ i < n, ∀ lo, M i lo = a i + ∑ p ∈ (C i).filter (lo < ·), M (child i p) p)

end JSeven.Tri
end

/- GraphProof -/
section
namespace JSeven.Tri

variable {R : List ℕ} {W d a : ℕ → ℕ} {J S K n : ℕ}
  {M child : ℕ → ℕ → ℕ} {C : ℕ → Finset ℕ}

private lemma ordered_inj (hs : ∀ i, i+1 < n → d i < d (i+1)) :
    ∀ i < n, ∀ j < n, d i = d j → i = j := by
  have step : ∀ i j, i < j → j < n → d i < d j := by
    intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hij hj
      rcases (Nat.le_of_lt_succ hij).eq_or_lt with eq | h
      · exact eq.symm ▸ hs j hj
      · exact (ih h (by omega)).trans (hs j hj)
  intro i hi j hj he
  rcases lt_trichotomy i j with u|u|u
  · exact (step i j u hj).ne he |>.elim
  · exact u
  exact ((step j i u hi).ne he.symm).elim

private lemma backward_edges
    (hp : ∀ p ∈ R, 0 < p)
    (inj : ∀ i < n, ∀ j < n, d i = d j → i = j)
    (he : ∀ i < n, ∀ p ∈ C i, p ∈ R ∧ child i p < n ∧ d (child i p) = d i*p)
    (hc : (∑ i ∈ Finset.range n, (C i).card) =
      (∑ i ∈ Finset.range n, (R.toFinset.filter (· ∣ d i)).card)) :
    ∀ i < n, ∀ p ∈ R, p ∣ d i → ∃ j < n, p ∈ C j ∧ child j p = i := by
  let E := (Finset.range n).sigma C
  let T := (Finset.range n).sigma fun i => R.toFinset.filter (· ∣ d i)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨child x.1 x.2,x.2⟩
  have hs : E.image f ⊆ T := by
    intro x hx
    obtain ⟨⟨i,p⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨il,ht⟩ := Finset.mem_sigma.mp h
    obtain ⟨hm,hl,eq⟩ := he i (Finset.mem_range.mp il) p ht
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hl,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, eq.symm ▸ dvd_mul_left p (d i)⟩⟩
  have hf : Set.InjOn f E := by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj e
    have hpq : p = q := congrArg Sigma.snd e
    subst q
    have ch : child i p = child j p := congrArg Sigma.fst e
    simp only [Finset.mem_coe,E,Finset.mem_sigma,Finset.mem_range] at hi hj
    obtain ⟨hpr,_,eq⟩ := he i hi.1 p hi.2
    have eq' := (he j hj.1 p hj.2).2.2
    rw [ch,eq'] at eq
    have hji := inj j hj.1 i hi.1 (Nat.eq_of_mul_eq_mul_right (hp p hpr) eq)
    subst j
    rfl
  have hall : E.image f = T := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [Finset.card_image_of_injOn hf]
    simpa only [E,T,Finset.card_sigma] using hc.ge
  intro i hi p hpr hd
  have hm : (⟨i,p⟩ : Σ _ : ℕ, ℕ) ∈ T := Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr hi,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpr,hd⟩⟩
  rw [← hall] at hm
  obtain ⟨⟨j,q⟩,hj,eq⟩ := Finset.mem_image.mp hm
  have hqp : q = p := congrArg Sigma.snd eq
  subst q
  obtain ⟨hl,he'⟩ := Finset.mem_sigma.mp hj
  exact ⟨j,Finset.mem_range.mp hl,he',congrArg Sigma.fst eq⟩

theorem GraphOK.mom (h : GraphOK R W J S K n d a M C child)
    (hR : R.Sublist ps) : MomCert R W J S K := by
  classical
  obtain ⟨hn,h1,h0,hs,hc,hg,he,hm,ha⟩ := h
  have hp : ∀ p ∈ R, 0 < p := fun p e => (oddPrimes p (hR.subset e)).1.pos
  have inj := ordered_inj hs
  have hb := backward_edges hp inj he hc
  let v := (Finset.range n).image d
  have iffV : ∀ x, x ∈ v ↔ ∃ i < n, d i = x := by
    intro x
    simp only [v,Finset.mem_image,Finset.mem_range]
  have hsel : ∀ x, ∃ i, x ∈ v → i < n ∧ d i = x := by
    intro x
    by_cases hv : x ∈ v
    · obtain ⟨i,ih⟩ := (iffV x).mp hv
      exact ⟨i,fun _ => ih⟩
    · exact ⟨0,fun h => (hv h).elim⟩
  choose ix ix_prop using hsel
  have inv : ∀ i < n, ix (d i) = i := by
    intro i hi
    obtain ⟨hi',he'⟩ := ix_prop (d i) ((iffV _).mpr ⟨i,hi,rfl⟩)
    exact inj _ hi' _ hi he'
  refine ⟨v,fun x => a (ix x), fun x => M (ix x), (iffV _).mpr ⟨0,hn,h1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [← h1,inv _ hn,h0]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (iffV _).mp hx
    dsimp only
    rw [inv _ hi]
    exact hg i hi
  · intro x hx p hpr hd
    obtain ⟨i,hi,rfl⟩ := (iffV _).mp hx
    obtain ⟨j,hj,hc',rfl⟩ := hb i hi p hpr hd
    apply (iffV _).mpr
    exact ⟨j,hj,by rw [(he _ hj _ hc').2.2, Nat.mul_div_cancel _ (hp p hpr)]⟩
  · intro x hx p hpr nd lt
    obtain ⟨i,hi,rfl⟩ := (iffV _).mp hx
    obtain ⟨_,ht⟩ := he i hi _ (hm i hi p hpr nd lt)
    exact (iffV _).mpr ⟨_,ht⟩
  intro x hx lo
  obtain ⟨i,hi,rfl⟩ := (iffV _).mp hx
  have eq : R.toFinset.filter (fun p => lo < p ∧ d i * p ∈ v) =
      (C i).filter (lo < ·) := by
    ext p
    simp only [Finset.mem_filter,List.mem_toFinset,iffV]
    constructor
    · rintro ⟨hpr,hl,j,hj,ej⟩
      obtain ⟨k,hk,pc,eq⟩ := hb j hj p hpr (ej.symm ▸ dvd_mul_left _ _)
      have hd := (he k hk p pc).2.2
      rw [eq,ej] at hd
      have eki := inj i hi k hk (Nat.eq_of_mul_eq_mul_right (hp p hpr) hd)
      exact ⟨eki.symm ▸ pc,hl⟩
    · rintro ⟨pc,hl⟩
      obtain ⟨pr,ht,et⟩ := he i hi p pc
      exact ⟨pr,hl,_,ht,et⟩
  dsimp only
  rw [inv _ hi,ha i hi,eq,add_right_inj]
  refine Finset.sum_congr rfl fun p hpc => ?_
  obtain ⟨_,hl,ec⟩ := he i hi p (Finset.mem_filter.mp hpc).1
  rw [← ec,inv _ hl]

end JSeven.Tri
end

/- GraphLocal -/
section
namespace JSeven.Tri

def Local (R : List ℕ) (W : ℕ → ℕ) (J S K n : ℕ) (d : ℕ → ℕ)
    (slot : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (i c : ℕ) : Prop :=
  ∃ (a : ℕ) (M : ℕ → ℕ) (C : Finset ℕ) (child pick : ℕ → ℕ),
    (d i ∈ ps.prod.divisors ∧ ∃ j, Tag R j (d i) ∧
      guard (J*weight K W j) (S*weight K W j) (d i) (M 1*K) = true) ∧
    (i = 0 → a = 0) ∧ (i+1 < n → d i < d (i+1)) ∧
    (R.toFinset.filter (· ∣ d i)).card = k i ∧ C.card = c ∧
    (∀ h < k i, M (slot i h % 4096) = slot i h / 4096) ∧
    (∀ p ∈ C, p ∈ R ∧ child p < n ∧ d (child p) = d i*p ∧
      pick p < k (child p) ∧ slot (child p) (pick p) % 4096 = p) ∧
    (∀ p ∈ R, ¬p ∣ d i → d i*p*S < J → p ∈ C) ∧
    (∀ lo, M lo = a + ∑ p ∈ C.filter (lo < ·), slot (child p) (pick p) / 4096)

end JSeven.Tri
end

/- GraphFac -/
section
namespace JSeven.Tri

theorem factor_sound {R : List ℕ} {d j : ℕ} {P : Finset ℕ}
    (hr : R.Sublist ps) (hm : ∀ p ∈ P, p ∈ R) (hd : ∏ p ∈ P, p = d)
    (hh : (∀ p ∈ P, 636 ≤ p → p = j) ∧ (j = 1 ∨ j ∈ P ∧ 636 ≤ j)) :
    d ∈ ps.prod.divisors ∧ Tag R j d ∧ R.toFinset.filter (· ∣ d) = P := by
  have hsub : P ⊆ ps.toFinset :=
    fun p h => List.mem_toFinset.mpr (hr.subset (hm p h))
  have pp : ∀ p ∈ P, Nat.Prime p :=
    fun p h => (oddPrimes p (hr.subset (hm p h))).1
  have e : ∀ p ∈ ps, p ∣ d → p ∈ P := by
    intro p hp hv
    rw [← hd] at hv
    have hpr := (oddPrimes p hp).1
    obtain ⟨q,hq,hdiv⟩ := ((Nat.prime_iff.mp hpr).dvd_finsetProd_iff (fun x => x)).mp hv
    have he : p = q := ((Nat.dvd_prime (pp q hq)).mp hdiv).resolve_left hpr.ne_one
    exact he.symm ▸ hq
  have v : ∀ p ∈ P, p ∣ d := by
    intro p hp
    rw [← hd]
    exact Finset.dvd_prod_of_mem (fun x => x) hp
  refine ⟨?_, ⟨?_, fun p hp hl h => hh.1 p (e p hp h) hl⟩, ?_⟩
  · apply Nat.mem_divisors.mpr
    refine ⟨?_, (List.prod_pos fun p hp => (oddPrimes p hp).1.pos).ne'⟩
    have hp : ∏ p ∈ ps.toFinset, p = ps.prod := by
      simpa using List.prod_toFinset (fun x => x) ordered.nodup
    rw [← hd,← hp]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  · exact hh.2.imp_right fun u => ⟨hm j u.1,u.2,v j u.1⟩
  ext p
  simp only [Finset.mem_filter,List.mem_toFinset]
  exact ⟨fun h => e p (hr.subset h.1) h.2,fun h => ⟨hm p h,v p h⟩⟩

end JSeven.Tri
end

/- Assemble -/
section
namespace JSeven.Tri

theorem assemble {R : List ℕ} {W : ℕ → ℕ} {J S K n : ℕ}
    {d : ℕ → ℕ} {slot : ℕ → ℕ → ℕ} {k c : ℕ → ℕ}
    (hn : 0 < n) (hd : d 0 = 1)
    (he : (∑ i ∈ Finset.range n, c i) = ∑ i ∈ Finset.range n, k i)
    (hl : ∀ i < n, Local R W J S K n d slot k i (c i)) :
    ∃ a M C child, GraphOK R W J S K n d a M C child := by
  classical
  unfold Local at hl
  choose! a M C child pick hl using hl
  refine ⟨a,M,C,child,hn,hd,(hl 0 hn).2.1 rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => (hl i (by omega)).2.2.1 hi
  · calc
      _ = ∑ i ∈ Finset.range n, c i := Finset.sum_congr rfl fun i h =>
        (hl i (Finset.mem_range.mp h)).2.2.2.2.1
      _ = ∑ i ∈ Finset.range n, k i := he
      _ = _ := Finset.sum_congr rfl fun i h =>
        (hl i (Finset.mem_range.mp h)).2.2.2.1.symm
  · exact fun i hi => (hl i hi).1
  · intro i hi p hp
    obtain ⟨pR,cn,cd,_⟩ := (hl i hi).2.2.2.2.2.2.1 p hp
    exact ⟨pR,cn,cd⟩
  · exact fun i hi => (hl i hi).2.2.2.2.2.2.2.1
  intro i hi lo
  rw [(hl i hi).2.2.2.2.2.2.2.2 lo, add_right_inj]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_,cn,_,pk,sq⟩ := (hl i hi).2.2.2.2.2.2.1 p (Finset.mem_filter.mp hp).1
  have eq := (hl _ cn).2.2.2.2.2.1 _ pk
  rw [sq] at eq
  exact eq.symm

end JSeven.Tri
end

/- GraphScan -/
section
namespace JSeven.Tri

def label (X : ℕ → ℕ) (i : ℕ) := X i % 1099511627776

def slot (X : ℕ → ℕ) (i h : ℕ) :=
  (X i >>> (96 + 60*h)) % 1152921504606846976

def arity (X : ℕ → ℕ) (i : ℕ) := ((X i >>> 88) % 256)

def total (X : ℕ → ℕ) (i : ℕ) := (X i >>> 40) % 281474976710656

def firstP (X : ℕ → ℕ) (i h : ℕ) : ℕ := slot X i h % 4096

def nextP (e : ℕ) : ℕ := e % 4096

def dest (e : ℕ) : ℕ := (e >>> 16) % 16777216

def pickH (e : ℕ) : ℕ := (e >>> 12) % 16

def memberP (B p : ℕ) : Bool := Nat.beq ((B >>> p) % 2) 1

def maskOK (B : ℕ) (R : List ℕ) : Prop :=
  ∀ p < 4096, memberP B p = true → p ∈ R

def topP (X : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 0 < arity X i ∧ 636 ≤ firstP X i (arity X i - 1)
  then firstP X i (arity X i - 1) else 1

def scan (J S n B : ℕ) (X : ℕ → ℕ) (i : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel+1, todo, lo, h, e, c, prod, u =>
    if h < arity X i ∧ (e = 0 ∨ firstP X i h < nextP e) then
      let p := firstP X i h
      decide (lo < p) && memberP B p &&
        decide (p < 636 ∨ p = topP X i) && decide (slot X i h / 4096 = u) &&
        next J S (label X i) p todo fun qs =>
          scan J S n B X i fuel qs p (h+1) e c (prod*p) u
    else if e = 0 then
      decide (prod = label X i) && decide (c = 0) &&
        decide (i ≠ 0 ∨ u = 0) && canSkip J S (label X i) todo
    else
      let p := nextP e
      let j := dest e
      let r := pickH e
      let v := slot X j r
      decide (lo < p) && memberP B p && decide (j < n) &&
        decide (label X j = label X i * p) && decide (r < arity X j) &&
        decide (v % 4096 = p) && decide (v / 4096 ≤ u) && decide (0 < c) &&
        next J S (label X i) p todo fun qs =>
          scan J S n B X i fuel qs p h (e >>> 40) (c-1) prod (u - v / 4096)

def row (J S K n : ℕ) (W : ℕ → ℕ) (R : List ℕ) (B : ℕ) (X : ℕ → ℕ) (i e c : ℕ) : Bool :=
  let U := weight K W (topP X i)
  decide (i+1 ≥ n ∨ label X i < label X (i+1)) &&
    guard (J*U) (S*U) (label X i) (total X i*K) &&
      scan J S n B X i 133 R 1 0 e c 1 (total X i)

end JSeven.Tri
end

/- GraphAccess -/
section
namespace JSeven.Tri

def packX (g : Array ℕ) : List ℕ := Id.run do
  let mut xs := []
  for j in [:512] do
    let mut x := 0
    for k in [:256] do
      let y := g[131071 - 256*j - k]?.getD 0
      x := (x <<< 512) + y
    xs := x :: xs
  return xs

namespace Access

abbrev t0 := ℕ
def d0 (l : List ℕ) := l.headD 0
def g0 (x : t0) (i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 512 (Nat.mod i 256))) (2^512-1)

abbrev t1 := t0 × t0
def d1 (x : List ℕ) := (d0 x, d0 (x.drop 1))
def g1 (x : t1) (i : ℕ) : ℕ :=
  g0 (cond (Nat.beq (Nat.land i 256) 0) x.1 x.2) i

abbrev t2 := t1 × t1
def d2 (x : List ℕ) := (d1 x, d1 (x.drop 2))
def g2 (x : t2) (i : ℕ) : ℕ :=
  g1 (cond (Nat.beq (Nat.land i 512) 0) x.1 x.2) i

abbrev t3 := t2 × t2
def d3 (x : List ℕ) := (d2 x, d2 (x.drop 4))
def g3 (x : t3) (i : ℕ) : ℕ :=
  g2 (cond (Nat.beq (Nat.land i 1024) 0) x.1 x.2) i

abbrev t4 := t3 × t3
def d4 (x : List ℕ) := (d3 x, d3 (x.drop 8))
def g4 (x : t4) (i : ℕ) : ℕ :=
  g3 (cond (Nat.beq (Nat.land i 2048) 0) x.1 x.2) i

abbrev t5 := t4 × t4
def d5 (x : List ℕ) := (d4 x, d4 (x.drop 16))
def g5 (x : t5) (i : ℕ) : ℕ :=
  g4 (cond (Nat.beq (Nat.land i 4096) 0) x.1 x.2) i

abbrev t6 := t5 × t5
def d6 (x : List ℕ) := (d5 x, d5 (x.drop 32))
def g6 (x : t6) (i : ℕ) : ℕ :=
  g5 (cond (Nat.beq (Nat.land i 8192) 0) x.1 x.2) i

end Access

end JSeven.Tri
end

/- GraphSound -/
section
namespace JSeven.Tri

variable {J S K n B i h lo c prod u p : ℕ} {R todo : List ℕ} {W : ℕ → ℕ}
  {X : ℕ → ℕ}

def rowMass (X : ℕ → ℕ) (a : ℕ) (C : Finset ℕ) (b r : ℕ → ℕ) (lo : ℕ) :=
  a + ∑ p ∈ C.filter (lo < ·), slot X (b p) (r p) / 4096

structure TailOK (J S n : ℕ) (R : List ℕ) (X : ℕ → ℕ) (i lo h c prod u : ℕ)
    (P C : Finset ℕ) (b r : ℕ → ℕ) (a : ℕ) : Prop where
  lb : ∀ p ∈ P, lo < p ∧ p ∈ R ∧ (p < 636 ∨ p = topP X i)
  fac : prod * ∏ p ∈ P, p = label X i
  atSlot : ∀ z, h ≤ z → z < arity X i →
    firstP X i z ∈ P ∧ rowMass X a C b r (firstP X i z) = slot X i z / 4096
  sizeP : h + P.card = arity X i
  sizeC : C.card = c
  child : ∀ p ∈ C, lo < p ∧ p ∈ R ∧ b p < n ∧ label X (b p) = label X i * p ∧
    r p < arity X (b p) ∧ firstP X (b p) (r p) = p
  needed : ∀ p, Needed R J S (label X i) lo p → p ∈ P ∨ p ∈ C
  root : i = 0 → a = 0
  mass : rowMass X a C b r lo = u

def Tail (J S n : ℕ) (R : List ℕ) (X : ℕ → ℕ) (i lo h c prod u : ℕ) : Prop :=
  ∃ P C b r a, TailOK J S n R X i lo h c prod u P C b r a

theorem bounds {X : ℕ → ℕ} {C : Finset ℕ} {l : ℕ}
    (h : ∀ x ∈ C, l < x) (hl : lo ≤ l) (a : ℕ) (b r : ℕ → ℕ) :
    rowMass X a C b r lo = rowMass X a C b r l := by
  rw [rowMass, rowMass, Finset.filter_true_of_mem (fun x hx => hl.trans_lt (h x hx)),
    Finset.filter_true_of_mem h]

theorem Tail.addSlot
    (ht : Tail J S n R X i p (h+1) c (prod*p) u)
    (hmin : ∀ q, Needed R J S (label X i) lo q → p ≤ q)
    (hl : lo < p) (hp : p ∈ R) (hi : p < 636 ∨ p = topP X i)
    (he : firstP X i h = p) (hm : slot X i h / 4096 = u) :
    Tail J S n R X i lo h c prod u := by
  obtain ⟨P,C,b,r,a,t⟩ := ht
  have hn : p ∉ P := fun h => (t.lb p h).1.false
  refine ⟨insert p P, C, b, r, a, ?_⟩
  constructor
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact ⟨hl,hp,hi⟩
    · exact ⟨hl.trans (t.lb q h).1,(t.lb q h).2⟩
  · rw [Finset.prod_insert hn, ← Nat.mul_assoc]
    exact t.fac
  · intro z hz hz'
    rcases hz.eq_or_lt with rfl | hz
    · exact ⟨he.symm ▸ Finset.mem_insert_self _ _, by rw [he,t.mass,hm]⟩
    · exact ⟨Finset.mem_insert_of_mem (t.atSlot z hz hz').1,(t.atSlot z hz hz').2⟩
  · rw [Finset.card_insert_of_notMem hn]
    have := t.sizeP
    omega
  · exact t.sizeC
  · exact fun q h => ⟨hl.trans (t.child q h).1,(t.child q h).2⟩
  · intro q hq
    rcases (hmin q hq).eq_or_lt with rfl | hh
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact (t.needed q ⟨hq.1,hq.2.1,hh,hq.2.2.2⟩).imp_left Finset.mem_insert_of_mem
  · exact t.root
  · exact (bounds (fun q h => (t.child q h).1) hl.le a b r).trans t.mass

theorem Tail.addChild {j z : ℕ}
    (ht : Tail J S n R X i p h (c-1) prod (u - slot X j z / 4096))
    (hmin : ∀ q, Needed R J S (label X i) lo q → p ≤ q)
    (hl : lo < p) (hp : p ∈ R) (hj : j < n) (hd : label X j = label X i * p)
    (hz : z < arity X j) (he : firstP X j z = p)
    (hu : slot X j z / 4096 ≤ u) (hc : 0 < c) :
    Tail J S n R X i lo h c prod u := by
  obtain ⟨P,C,b,r,a,t⟩ := ht
  have hn : p ∉ C := fun h => (t.child p h).1.false
  let b' := fun x => if x = p then j else b x
  let r' := fun x => if x = p then z else r x
  have eq (s : ℕ) : rowMass X a (insert p C) b' r' s =
      rowMass X a C b r s + if s < p then slot X j z / 4096 else 0 := by
    have hsum : ∑ x ∈ C.filter (s < ·), slot X (b' x) (r' x) / 4096 =
        ∑ x ∈ C.filter (s < ·), slot X (b x) (r x) / 4096 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne := (t.child x (Finset.mem_filter.mp hx).1).1.ne'
      simp [b',r',hne]
    rw [rowMass, rowMass, Finset.filter_insert]
    split
    · rw [Finset.sum_insert (fun h => hn (Finset.mem_filter.mp h).1), hsum]
      simp [b', r', add_comm, add_left_comm]
    · rw [hsum, add_zero]
  refine ⟨P, insert p C, b', r', a, ?_⟩
  constructor
  · exact fun q h => ⟨hl.trans (t.lb q h).1,(t.lb q h).2⟩
  · exact t.fac
  · intro x hx hx'
    obtain ⟨hx1,hx2⟩ := t.atSlot x hx hx'
    refine ⟨hx1, ?_⟩
    rw [eq, if_neg (t.lb _ hx1).1.not_gt, add_zero, hx2]
  · exact t.sizeP
  · rw [Finset.card_insert_of_notMem hn, t.sizeC]
    omega
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · simp only [b', r', if_true]
      exact ⟨hl,hp,hj,hd,hz,he⟩
    · have hne := (t.child q h).1.ne'
      simp only [b', r', if_neg hne]
      exact ⟨hl.trans (t.child q h).1,(t.child q h).2⟩
  · intro q hq
    rcases (hmin q hq).eq_or_lt with rfl | hh
    · exact Or.inr (Finset.mem_insert_self _ _)
    · exact (t.needed q ⟨hq.1,hq.2.1,hh,hq.2.2.2⟩).imp_right Finset.mem_insert_of_mem
  · exact t.root
  · rw [eq, if_pos hl, bounds (fun q h => (t.child q h).1) hl.le a b r, t.mass]
    exact Nat.sub_add_cancel hu

end JSeven.Tri
end

/- GraphFinal -/
section
namespace JSeven.Tri

variable {J S K n B i h lo c prod u : ℕ} {R todo : List ℕ} {W : ℕ → ℕ}
  {X : ℕ → ℕ}

theorem scan_sound (hb : maskOK B R) {fuel e : ℕ} (hh : h ≤ arity X i)
    (hr : Ready R J S (label X i) lo todo)
    (hs : scan J S n B X i fuel todo lo h e c prod u = true) :
    Tail J S n R X i lo h c prod u := by
  induction fuel generalizing todo lo h e c prod u with
  | zero => cases hs
  | succ fuel ih =>
    rw [scan] at hs
    split at hs
    · rename_i hfac
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hs
      obtain ⟨hl, qs, hr', ok⟩ := hr.next_ok h1 h5
      exact Tail.addSlot (ih hfac.1 hr' ok) hl h1
        (hb _ (Nat.mod_lt _ (by decide : 0 < 4096)) h2) h3 rfl h4
    · rename_i hfac
      split at hs
      · rename_i he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨hd,hc⟩,hu⟩,hg⟩ := hs
        have heq : h = arity X i := le_antisymm hh
          (le_of_not_gt fun h => hfac ⟨h,Or.inl he⟩)
        refine ⟨∅, ∅, (fun _ => 0), (fun _ => 0), u, ?_⟩
        constructor
        · simp
        · simpa using hd
        · exact fun z h1 h2 => (h2.not_ge (heq ▸ h1)).elim
        · simpa using heq
        · simp [hc]
        · simp
        · exact fun p hp => (hr.skip hg p hp).elim
        · exact fun h0 => hu.resolve_left (not_not.mpr h0)
        · simp [rowMass]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := hs
        obtain ⟨hl, qs, hr', ok⟩ := hr.next_ok h1 h9
        exact Tail.addChild (ih hh hr' ok) hl h1
          (hb _ (Nat.mod_lt _ (by decide : 0 < 4096)) h2) h3 h4 h5 h6 h7 h8

theorem row_local {e : ℕ} (hR : R.Sublist ps) (hb : maskOK B R)
    (hr : row J S K n W R B X i e c = true) :
    Local R W J S K n (label X) (slot X) (arity X) i c := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hinc, hg⟩, hs⟩ := hr
  have ready : Ready R J S (label X i) 1 R := ⟨ordered.sublist hR, fun _ h => h.2.1⟩
  obtain ⟨P,C,b,r,a,t⟩ := scan_sound hb (Nat.zero_le _) ready hs
  have fac : ∏ p ∈ P, p = label X i := by simpa only [one_mul] using t.fac
  have htag : topP X i = 1 ∨ topP X i ∈ P ∧ 636 ≤ topP X i := by
    unfold topP
    split
    · rename_i h
      exact Or.inr ⟨(t.atSlot _ (Nat.zero_le _) (Nat.sub_lt h.1 (by decide))).1, h.2⟩
    · exact Or.inl rfl
  obtain ⟨hd, tag, he⟩ := factor_sound hR (fun p hp => (t.lb p hp).2.1) fac
    ⟨fun p hp hl => (t.lb p hp).2.2.resolve_left hl.not_gt, htag⟩
  refine ⟨a, rowMass X a C b r, C,b,r, ⟨hd, topP X i, tag, ?_⟩, t.root,
    fun h => hinc.resolve_left h.not_ge, ?_, t.sizeC,
    fun z hz => (t.atSlot z (Nat.zero_le _) hz).2, fun p hp => (t.child p hp).2, ?_, fun _ => rfl⟩
  · rw [t.mass]
    exact hg
  · rw [he]
    simpa using t.sizeP
  · intro p hp hn ht
    have pr := (oddPrimes p (hR.subset hp)).1
    refine (t.needed p ⟨pr,hp,pr.one_lt,ht⟩).resolve_left ?_
    rw [← he]
    exact fun h => hn (Finset.mem_filter.mp h).2

end JSeven.Tri
end

/- Mask -/
section
namespace JSeven.Tri

def primeMask : ℕ := 0x20000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000000000000000000000000000220000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000200200000000000000000808000000000000000000200800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8

private def maskPack (L : List ℕ) := L.foldr (fun p b => (2:ℕ)^p ||| b) 0

theorem primeMask_ok : maskOK primeMask reps := by
  intro p _ h
  rw [memberP,Nat.beq_eq] at h
  have hh : primeMask.testBit p = true := by
    rw [Nat.testBit,Nat.one_and_eq_mod_two,h]
    rfl
  have aux (l : List ℕ) : (maskPack l).testBit p = true → p ∈ l := by
    induction l with
    | nil => simp [maskPack]
    | cons a l ih =>
      change ((2:ℕ)^a ||| maskPack l).testBit p = true → _
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      intro e
      exact List.mem_cons.mpr (e.imp Eq.symm ih)
  have he : primeMask = maskPack reps := by decide +kernel
  exact aux _ (he ▸ hh)

end JSeven.Tri
end

/- Data -/
section
namespace JSeven.Tri

/-- The input encodes a binary decision tree in preorder, with 44 bits of
lookahead at the end of each block. Internal nodes skip a run of primes,
then visit the branch containing the next prime before the branch excluding
it. Leaves encode integer masses at several possible precisions. -/
def packWords : Array ℕ := #[
0x353dc005ecf0e00079317039e06c380033be1c1604d26e0009f607040e95838009683dc20a8508e011ede170004103380ee5cedc0203a98e003585c7003586538644391003da2b9c2aa228550ea05604fb9c721142e8650421248c803d93c0704c8520f42e880228b1623c47e90123a011e9dcdc220844e82d07211451112b4628d12020088963a44002264071082d06a104248550e2234508c523a3b48e91116220440220eb670488320842284d0aa23487918a2e4668f521a4846e8950ba15462881042320e0d02a0841283507a1242c8851264548a0a3a4909211324828811e2266859501146e69c0a0340c81d0520d44510aa23889d15a2d4628cd1c2424848e915a264788d5109442e80056356e690120541482d0620d4228490aa1743486910a224508a917a3248e91924a4149284911228c879518444151964181a3727048090220640e8290520c41c839082144328690e21d44488d18a2945a8c518a2d48090521a4747aa9524764852120c051601780dab8140881903a084108250620d41e84909a1542e85d0da1e48c89522a2944f519a374748e121a0089163a4829291ea26a89c229a9b044980a7ede38003e2ff70480d0220440c81d04a074168350721242684d0a2194388710f22044088d132274588b117a314648d11da42488919242494929152423e4788a91ca1b42685953f49832cc0ace5f1c0d4703ae094d54d7000,
0x2742a801c8daf734a82aa44800d4587511a3f400e62c7a925015cde44e0550740e8510c21f4448a11aa3648e92521a01d831c9c9a1042e8751122a45c8cd1f2484928b9500083b71c120340c82509222c8650d21f44e8bd1a2282925242264448f5092240800679d1702883a0844b10ba1a43888110a2545c8d91ea47492896a4b464e80a0000fae1c0a0540a8210520c41e84909a1943687d112304888cd1c22d48091d2120247c8e52628c00a30fb7028090120440e831000c8b000d8b07a1342885d0d21c44088d2124745c91d1d245449924a3349483d26328680510144051016400054dd70280d032054108250520b4228510aa1743088f221448898a4646290d242424889252524a47a92d04a4b5180a2c000a8cbbd8de1de64840ca33320551814c609618ad16a2d45c8bd182314648cd1aa3646c8e11ca3b47a90520a4448c91d24a4a49a94128a524a69592c2594b6971302614ca9a13526b4da9b9382714e89d90f22d8538757552dc3aaf7d0e1d64be270e91ded387475ccdc3a75b8ee1cf6d5570dead0c386d09129c364c8a2e1aafd5570d11200b86826185c3105dace1781ffe70b8392d3854cf2b1c2a4afeae13ffbbc70975861b831887ddc21a6796e0e004ff700acb55382389c91c007217ae0686b63707f26463800f49a1c0025044e003bcbc7000712cb8007714dc001021ce002750a7001d3e938004353dc005ecf,
0xe004d0db70013b2a382a5ef31c1799932e0cd0780700daf1fb90802ff9c0ea11f4e00534ac70202490380cee7d1c2221883d07a000938e9c3208444d0aa20458801ffaa170882505a1042e8691223147a8038a01b70481d05a11426890a2a4688f524a494001ba62b8240881904a0f42a86512344cd1b23c4909211aa3340001f8438340a81904a0b41c8550d21f44e8a513b47e8f12023f460a80020322e1102a094168510ba184368791122b48a8e12124545291623e42e830007a4ddc4a0c41a84d0a21843489914a2c45e8c922a464929252524a440515a6c00095ad7803f0912a554aa816a61a4388750ea1e43e87d102214468911222544c8a114a2d45a8c118a324688d51ba3a4768f11ea3f4829092224448e92125a4e4a0941292524aa9552c2584b89652e25e4c698d32265433cbfd8e19b812a70ceb449b8665320dc32eb316e1996d3e70c9ec6e3862a44e5c30b37aae1721fa570bc604a38593a2c9c2b52b20e1557f3370a3bd4c3846b2499c1e8d796e0ea4880706f1fb2383316b75c23c8188e0a6ed1c7050cc0e3821543b9c270e182e0723095702eacc0b8000510dc0094362e06c951b7018f21eb80005f19c003e3e4e01a87be7001c18d3800bf409c01315c8e040739670014d5f380006031c1cc8d44e11709cf7035201638047a135c0ba177ce0b51d7f706c8348bf42e11d0140675c0c3a3418a9ba2742a801c8d,
0x841082124288510aa1642e8610ca1a4368750ea1f4428891222644e8a51522d45e8c11823446c8ed1ea3d47e9152524b49a93927a514a49512c2594b69712e25c4bc85c12701c2d9dc78e166614470af9858b8528b13dc28abdbae10b6812709514f2b846719a1c1c3d6aee0d707577035d109380329219c0dc2a58e0036644700fed2f3800988adc46e68e6e1601654700f7180380036129c0bbfc7ae129fe1570000839b80cea659c0731ae4e0818a3870008c1a388948be9c0a3d784e0594ee7707d091538440e85100f12daae1105a0d4288850006b304e0d1120e42286912a2f406bf6c8b8341082907a174328911823b482809ae1be70281d0620f44650f22745c8dd14949290d00043ae6e091064188450aa1b43e8911722747e9252523f540200ee070682910f4248510c21f4549191a24748e8a4a4146c830001d9bc83079c40a81d03a0741082504a0a41483106a0d41c839082114288510b2174308650d21b43a8790fa2044288d11a2544a8a11422b45a8b9182324668d51ba394768f51f24148892525a4c49c9452a2544aa9652ca5b4b69712ea5e4bc979005e8b0b5ccfdb85597655c175d208e13ddd16705dfa1eb84ac6139c47fae58e0d76a06707f50bf383ba9d31c2f65218e0a8bbbc7015b147b81ea1fddc0a0f74ae01e90237002f562b80bf57c5c1d09f34e0031c81706284f3380083311c11a5bf2e004d0db700,
0x74ba9712f25e4299e3aee223412d7098596bb8460e22dc374a606e09f493d70445a3fb8079f6c5c003b71ae2b2e31370019194b80075419c000e08ce002149f70817f673801dd9f1c00c97dae0ee4fa1706f029b380010484134f8240681102a0640e82504a0a41883508a1242484d0ba1a4368710fa1f4428911322a4c68b9182314668e52024f48891926a4e4a294d2b2594b69ad2ea5e44061c10e0eb36ca709428fc3843d5d4dc2025236e0d97a3d706a003b382676e21c0729c60e000dea37000c935380038455c003f2e6e17a829c70002a5ab800cc21dc0089c58e00e0be670689b573857ed8e9c6e2636ce472b735700029032ea9f028090120340a819032074108250520b41683506a0f42284509a1442a92d0c21a4368710ea204428012a589d1422945c8c919a3446e8e11da3d48091923a4a49a8d1272544b29652da5b4b89752f217c38de70b74141385b22b09c29ebe36e14b2cd7708feae9384415115c1d544c8e0c8ec0b70135511b80123e01c007cbd8e0076d9c7003d3c5382247fbdc0018d86e03388067002d12d380089bb9c08d53aae0f6a4b07118baf838614f4c1c27eaee0e106680c70481c3186d702a83f745f8e0591c410e3b2b385740591d44a882c8965ae3992f47c92124a012df201c1a0c7914a4749092124a34400033a37c17f028050120240681102a0540c8190423841682d06a0e41c84108212428,
0xa82505a0e4229210c21943a881162304648d91c23d4da9c12b2664ba9f1000134dac48f028090120641282d06a104268510da1c44488d17a3346a8e91e2414dc949322694d299933a0001d1b26bde0d1aa07442505a0e42292d0b2194b487930a264568b92524248692136a504e696d2e2684d09f53d24740004c86efcfc120240881506a0741683d0821242696129a1e43e88512a294668c919a674b692d2a2534e09712c26b4ce97d2c200b1165241e86d1020002e15ca63e0901a054108210520b41a83929a5c4308650d2214408911422a45c8c928a3c47c9112426e4ac8d12e25d4b681006404cc8021458991d2a007aaece08ef629700017b9fba5f028050120340a81d04a0b41883907a104228592ba1c43c87d122254528b117a334708e5212454da9bd35a5b4b497d30a5e4c094523a0e4d127703b0a2bb80490da1c0030130e002d7657000730f3800adcf9c00472d0e000309c33ffe0500a3240e81d04a0a416831072104268510b2184308691122544c8a114a2f4608f526a624809152324e4e09512b2604ca99d0200ca88568d9c5c1ddb8d4e0f8772570625883b81b1758dc07d41d6e060fe9670000584b800b4c05c02bb8cee001eda670014951b8582fd05c00077a825afc1a0440a81503a0841a83506a0e4248550aa144308650da1d43e88d12a2745a8a515a374708e51e23d4889192d24f4d89512b2574ba9712f25,
0x377dc8233988e4100b91720d7003b906cb489c6be42a8e425bd2772167b31b90c5fbd9c8691e78e4343e4c721a3057b90e35ce9c86d2ef6e43b62e9721ecbdeb90db41edc86affece43bde9b721cc734390f73169c879b990e43f68cb721ed2d43910338a5c8847776e4423cec72217ba039127c9d9c88b2958e448b34971b93c33391366c9dc882ba04e43ff56e721bc744b9119544dc89dae70e456f6f6722eab54b9199a081c8d193dce46e457971e99293b9297a76dc9550582e4c498f972650754b93321ab5c9bbf746e4feaed572876de7b94d8fce1c8a55e4ae54eecca72a82917396d75265cb39e308e4d30b61721e221f39969ceddceaa2544e6dd8e2272975cac397ba08d5cd0fdf92e6a70483732a7a75b80010d271f3e7f5e82a73d393b539cabdab5cef9ed12e7a8bb1f700023034493c000904f6eef34e0a90380011b63967e000468965cf82406870caedf7028c119237400031ef1b9fc2a06410829062000114fc88bec90520d41c86d24a16400031992c83d6a0440e83d2421442e8650e2244000321258e3c22054108292524f43086d0ea214568c50000bb73016f0280d02a094148390821a43a97d302614528c91da404000361e030bc0a0540c8f5062454248712fa2244a89d16a6647c9ad28200017a851d7e090220741282922a4742a85d1122644e98d172324789b1262574b88000749f4e47b146a82505a0e42,
0x20b41883907a0f420845092134288510b21743286d0e21b4388710ea1d43c87910a1e43e88110a2144488911a2444a8951322744e89d14a2b4588b516a2e45e8c51a23446c8d9073149b383a48a15c204f022e10079507097c6c8b850b6461c31614d0e14752b570db4ab83876e92cdc3777f92e20354f270e72a1238467e525c34c784ce193b84670c07da5385a29a91c2229664e0ac6c647036a7ed380dfbbddc0050bd8e0cb08307026e0d3381c21c85c005ee10e03300c870480054580005a2970a8210821a405580733824128310a21e44e80b207eb70681104a11428875142324708005897370481d000a2b11343488111a2e47892124a4540009b1f38541883d0b21843a89d0823648a921252304400358d370a81d0520b41c8450ca1f4488b11723648291924a0c470e8002a128e0510541484d11943a87d11a2b4668e521a454928a1a2a45e8b0003fed5c1a0641a8390921443e889122284548b91c24148e92523a29682910b498004c18367b3f4bd612ae32053ba70002af3b8ffc0010e3f060f0007606b6bfc002e23d111f000424b9183c0014f1714ff34a6765b80014eea165e00215e0c07f800c1edec4de000dfb2414f800475bc5cde0008801e8478002b5cd109e000a5161ef7800398f2c3be3efaa9371faf37a38fdc3929c7faed92e3fd55617200c28b38ffbf315c80738eee40893297204d0d8b902e377dc823398,
0x2206c97985c3a0d422869050de444e0d05a1242e881192000118d633e78140480d0220540e81d0420a41683907a10422800a45800bc58610d21a434800d4586d0e21d43c87d0f21f43e8891222444a89513a2843c8b115a2d4668e518a3546a82fe2bd5c1c765a8e22e673170e2071a384201345c12cb62ee19fd05470bf2def3858486f5c1627abee003888d70c620573860fe081c240b826e002ad4c704af631b80b54581c11d1d0ee007f32370281d0175b9fce210722c4051a4eab8244e8310aa1d4448a901913cbeeb104a1143689114234492800120bc70a821062114328711323247a91124a25440004d5c584de05012024088150320841282505a0c41a83d082104248510c2194328650da1c4388710f21e43c87d102214428891122344289502a284168a13921e45c8bd182384628bd076846e383439d6dc152709ce0de13c770e5020db83d7eb75c378983ae0c9ab0870d66014b819f2ae5c2ebdc68e13bda6a708729d3383f29eb5c3b5bdc2e2f5d915702ff737b85319d55c1962e84e02bd36b70065eb53854001441bb8841e807fabb370e84d0c21c404a30ca3834148310da1f4508b51ca01f95a9dc120441283d08a1a44c8bd1aa414948001bb2c70e83508aa468991924048e9192521944001f25270681d0320a4248610ea2354e11e24949292522a0764000640f6e23e0500a03406819032074108250520b41883907,
0xfa43c00094e5115f00029f7dcd3c0009cd4089f0002ac48e1fc0009b00711f0002c97a5ffc000c64a112f00039875adbc000e8ad1eff14c8000dfcf562faac800133d0371f1280008f58c8879a54b9900028f76757e699204180017559f04f38a33f64911420057160002d26d88bf75157400a22c528c117a2d41d59b4ee1b9e2767000180fa10df3086d103648109a284548b50da2f458830b98a1c2406ab0e129003d70b79de638000c63e8def9a468833a4488950f22c45e8bd1622d41eaf6c4e13ae35d70a9aedab84208b75c0c34642e08cd6cb700019d0adbff1e88622308610da20485d10a20444889132604508a92ba1c45e8a1002dcb10a5f85b84222af1c16b0f1ce11b302b7007351ab84a4b721c00bae10e015d33970245f27380080d41c000635d8d67d8a2c490a2154348690da1c43a8790fa2d4428892da254528ad15a2d45c8bd17a0cc30957076ae95b846f5431c25054bee0ba531d700303adb87181e69c1c6ef1ee0037bee70211d08b805ae71dc0375688e08ca32070c80003b7ec17be000458090120340c82504a0a418831072104248550b21843488d21c43c8750f21e440885112244488a5142294568b51722f4528bd1620d85d057058cc9438632dce9c28be5b0e1b010bd70345690b83a405fdc32f06b0e17a68cc70353129382b61019c063868ce103597b70049f0b381708795c12fdc6ae0502206c97985,
0x800f45839006b1b48e8908a18438899019dcdb8e0d02a0d42c87911a2d48680034f9b706a8a2174408ad1aa354928a51ea00028ef5c2a0b41c8555194508c921a494928a91aaa000b83bc96e7c0e84c2b8001e988f11e586dec1700020a9bcabc525668ce446781670006db4ee47c00307a87faf00037e77b33c0012598282f00023227f13c000b7ff82cf0002beaf5afc001003d8fef11a41e9b88ff0615c4861232e245a8b07125e0fcb89483b81c4a3132ae2581dc1712f74a5389a59b99c4e19d4ce274a995713a323ab89f18019c501dc5ce285a0da7148bc3038a5844a5c544d024e2a515567153883038abe0d65c563faa8e2b777ac71628833b8b229989c595095ae2ce68b5716b69bdb8b76dee1c5c532a4e2ea5df571748a12b8bbe5fe1c5dd637ce2f33d4a717ce4d7b8be61849c613eec8e30b30127188390c38c4c1b39c634f406e3248102719113e9b8c888951c665ffb4e34ce78a71ace3b1b8dfd9cd5c70e1692e38a12c471cc480c38f18729dc7cdb3a4e3ee5a0271fef80d390536089c83f24b8e443191b72326005b91fab8c5c976d840e3fe0fd87273f3403943092a1caf997c6e54336dd72d00f09b9a76205dcbd1d5dce641648773114233b94ce889dcd939806e69878d17360f99939b470281ced0a1e6e797fc0173afb5d139d6942e9ce1387c6e6f0cecf700020978e43c0009567a17f0002599fa43c00094e,
0x84d0aa184348710ea1d464891a2444a89913a2944e8951122040fabddce19cbc7a7067c808b82d6dea9c0018f40e0e4cb53702a7b07380c6c38dc15bbf5ee0e5765670001b59fe56f028090220541082505a0c41a839092174308690d21b4388750f21f44088510a2444889513a2442889912a31444820b84b1c1233004e18ba62f7043cf67382920b51c07fc50ae0f9b5a7706e41b3b82e2e3b1c314700ae047d212708cfaa5b83aad779c2a67856e090220c40413f0e39b43c84510a0000f85c840f8240681102a0841482d0620e41c8410921442e8610d21b4368690ea1e43c87d0fa214428891220049162645082d07a2c42888511a00fff6108a98e703b647fb833096c1c0d711c8e13d616c7014046d38514322dc23c222ae170d4447030240d388d4e8ddc1ed7408e0c03e2c7056b61eb82827fedc20087c4e0b9ceaf74681d01376940e2507a134388105c1157428350a2184448d500014b16e050220b400362c00562c428a917a3b4928f900008b7e55dbc12034068110320741482d0620d42084d0a21542e85d0ca1a4368710ea1d43c8750f21e44488911a2348489513a284a0891092264328550fa2140e7b82ce06dfba77035aa0c3826a91a1c0c14530e1655cc3701f1fdb3851e45b5c26d2b18e127040870cd85ae38b45061dc22609a8e1d8576f70a413afb826cf2f5c005de14e0484bdf74280047d9773e800f4583900,
0x25183f57129c9d6b8970f32dc4c071fce2631f457133ecacb89b61cd1c4ed7756e274bdc9713fd50238a160d15c50da7d2e29e477c7151cf6a38ab8e4a5c5696dfce2c3f11771640f32b8b54d591c5a4d42ae2df2a8371763dc4b8bd3f275c5ff62b8e3090e697181f8d8b8c2894d5c6447f46e341071671a039c638d3f2ca9c6c032b0e3648f8a71bb8a9fb8e2d9db1c73b4e30e3c4bdf571de41c838f85d119c7ef02f8e404fb4b72106fd4391c2dbf9c9750db2e4d1b31a7264be39b93888515c976b6fae5446c3e729d8c57b96adb169ca222e1ee6024a7b7327875c39b449be1cd1a69a2e603da06736dcce039d94e739c0008697b88f000218de667c0008a6d8e6f000257321dfc0008a37ddbf0002524a547c000983d30af0002bfbc6dbc000a488fc6f0002ea6604fc000cd339d1f0003731045fc432000388b0ec3e1ba0003b60846bccb200047f26fd3de32368300029d3f933e69d2744000ae91b6e7dc64012c588a20036962440f46b8ce0002b731775e9913a2744288d0ea077003470004a87b8000afa003978e434830f447d11a2644c89d1322544486d03b1dccb8172ec25c0fe27c0e1295349700016fba52af02885b200062c46d0da1c43a8851b2234488951322944c8993ca22400722c0f078e6e0fdbc54703d4499b807ed7cdc10316aee0b0efcc70010166b8000b5bc5d2f824180a2108210620d42084d0aa18434,
0xa86d0e21e4408851da27444885503f219270001085660bf0280903a084168390ba544348710ea1d4408891224745094112a25440d886e5c0200248e046d57d7000a6b7b800085b03ebf8140681903a0c41a91509a1a4388750ea1e44088912a2645089d2aa2143a81ee9ed9c072a060e010f8647012694738256ac35c00587cee00029a0b663e0d0220540c8e50520d4208490aa184328710e21d43e8851222444c8991422b42889110236440df106e01cd6347043505c38011bd29c08dbf16e065bec27036ddc9b8060c2e1c288b65ee1638d9c71480002f445f41e0d01a0540c81d0420c42284909a144568690ea204468750f21f44288511a244508a913a2644e8590ba050f7b5701efd43b8070acb5c208cc2ae23e5541708ad27e380b5fcc1c13cd78ee06dcb3d703000ef381b0cfa5c380e1bee19c029870c825b758870281105a1940dda8b4b824148450aa1e4628e1000276750a7ff1c030290c13030bf3864b8a6f1e75c0010d80034f0009ca2e45bc000b55e9d1f0003e201863cedcd72ae0004dd5945f80012934ffbe0006c77f587877f4809c3d033cee1e6e05170f63d85b87c41a61c3eb7ba4e1f8af7f70fed1833880b1599c414d586e21011527109aa35b8855053dc436c9e4e21cc98a7111c40db88a4f9e5c45a446ee2351cfc711cc41ab88e7e8adc47e8f84e2402520712328c93893afc71c4a11994e25183f57129,
0x750328c59230678c28b3278f5e7b9c3070cdcd93cd38e00052e97bcf85b8dcbdc2e554cce174c9a870bc8966b85ee6e89c2fc8bbce180863570c1af46b86296ae1c31ca34ae191b2e570ca18c03865f2225c33f12dce1a4d65b70d486ddb86db55b1c3739dbee1c4253a70e4d2333873066a5c3aaa9fce1d81c6570f10112b87befd4dc3e67cfae1f30a8f70fb5e1d3880a2361c40d845ae20f17eb7109f13938850e8ddc4351f06e21f27b9711166a7b88aa4641c4598056e231be32711b0806388f4eb19c47cdba4e24430d6712465f9b891feea1c49247e6e247d53771273e4b3893122d5c4a4b4e8e252b0ac7129820fb894ff959c4ce2136e273efb9713b1066b89fbcff9c4feafb6e286760371466a1a38a8334d1c554fcf2e2bd7c497161c73bb8b3ce029c5b33250e2df307f717ccdfd38cc8c659c7caec5ee3632e9c71f7dcc338e1a47adc23e1642e3f87c3c71ede486b900faf75c6f5ecbae4606682727827ba392acbf7dc9fbba36e542798e72572433b95b3bfe9cabffb06e58eb49b72f14da2b9bdff511cceb6256e70fbdc1735d4c13b9ff20d61ce6bcff0e7f056347000218f9503c3cfbf5ae00051463c0fbc40002ab975cfc3b2000365fd5c7c0a212830001cc65debe0594942e890a23e88000fcd6edaf8aa80188b00008b1522144689d13a00021f0a561e750f22044689114225440008656de4f8242a86d0e21e44,
0xac9225c465d48ae234e732711df45eb890da5e9c4979464e24a682e7124eda2b89242ff5c49ef54ce25334ce7129299fb8943d505c4b3e096e25fe2db71325175b89bb4a35c4f11838e27c7cae713e89d7389f092adc506a648e2894657714af674b8a99949dc59b752ce2d9957f717723d7b8bec90fdc5c213ece330394371be384338da3edd9c7094d16e3cb842471f51612b91673219c997b678e4607f23722032d83939e4d69cab5348ee2d5139b721fe727396fa112dcbdd221ae5c09c5072c61ba639c890201ccc36a5ce7118bf57363e130b9bafef51cbc24fc0ebd0000a6c6ea7f0002e174877caa200029e9d8b3c1a064768007c58008c585d0da1c40c8000673fb9a782410888a17400662c36875001e4b12226400037d3db23c0a0240a88821443686d00a2044489114a2640003659763bc1220a81d04a0c4268650da1d43c87d11a2445089950001d2a1ad9e0501a0641c8690921642e8690e21e44299d11a2645089225d4078020ae02545c070000e6e380007c426acf8440a8c90521342e8610d21d43687910a2244c89d14a25e882302303805b0d31c049e492e0cde9e37017a87bb8000a4bbc1df8240681503a0941883d0821642e86d0da1f45a88510a2244689912a0b44c8510b21726ed0702098be380bdc431c006d364e08e9d3470303fb4380884291c0f10ef4e13f99a6704800105c635127924108750328c5923,
0x46010d16218f1e4710d8ca7b887e96edc45c87dce2366347711cf5dd3890540adc48a81e2e245789f71236fd0b8925d925c49aa4b4e24ed64d71269e643894609ddc49fed8ae2bb7ce4712f93f1b89be2cddc4ea49f4e27c6cd3713ff7df38a10bfa1c3ada794e29151267149acf138a755535c55e1e4ce2bb40a471721d5e38bbc3485c666060ce341f9ba71bde73938e962161c8fff9d6e3ef5d197253b1cfb92f0d2e1c998a85ee466087a7295ea533958e1dedcbaaf5cee5fa496172d9fa743929a618dcb52cd72e69f9599700020a6c0c3c4200010152b4de000c58111aa0f424800bc5800051a93447834128290721643088d1820001362ffa9e190620e4248690ea2846a8910000ac19851f148350a21643489113a3344c8a128a0001531ecb5e051720440e82105a1243087118a274408dd1da4944c8710a204922f870000ce80196f0a82104a0c41a8410c21b4468ad1723447e89913a13540bc9589c002593ee000f08fdfeb7a10182666102181f460b6182be611d195d29a534a89552b2564ae9612d25a4b69712ea5e46098d31a194573470cc6b3b3867a76c9c344e8f0e1a8853270d67a39386e19f45c37e39eee1be82b670e0b2863872e1fa9c3a4efaee1d5ecfb70eeaf69387750641c3d27a14e1ed597070fd40e738810c599c4129b40e21415f8710b5805b8862b769c43822d6e223f5cd7114fced388ac9225c465d,
0xc8dc0170e48e3083125718ea9aeb89f7c8a5c7376f0ee3b83b157215791eb912e958dc1012700e4924855725fbb56b94bcd471cbc2aa90e56641f373848c2638343efb376b8003960a42686e4148970681506a1746c80004a2c6007844148350aa204528dd00039d7710dbe88cc46d42cdb22354d49a9034cc5088510a2144e88d1222544c89d14a294548ad16a2e4648c91aa3c4708ed1d23c48090520a4248a91d2424a494939272524aa9592ba594b297d2e25f4c0989312654ce9bd3626d4de9d13c2794f69f53f20409810860439811a623409130250c09530260c0a1300a98b0234c49db140e24fbc11712a39813895c7435c4c247f6e26e79957138b0ef389e45051c50a66c8e24e514a714a822138a57dcf5c004a894e33b48d57188f5f3b8c903031c66ded7ce360dd8671b6016e38e9c9529c83faa72e4690754724808b639305c621c9b49efce3ac002d731c3273b95998ff1cdf3dc78e7e4abaa702821000089b5c5ef0880032583d0ca00010702be5e050420a4248751321e5b9461c120441083d0921b44e8c11b21febc185c0a0641283d08a1643e88916a3b48c9b92b2000b5c32bd07df219b0fe9812c60981812e6075181c660c298ed1ca3a4868f11ea3e47e9012124448891923a49496941282544aa9592ba584c69812e25d4ba97d30a614c498d32a664d29a93626e4e09c51f2754ee9e93da7b4fe81046010d1621,
0xa484929412aa554ae9692d25b4c297d322644ce9a53526c4e48f53d27c4fa810a604318114604818126604c9813e60509815a605719f10204c0c130364c0e1303a0c0eb3034cc102303ecc10531ac738038f21e881c86b290ae44103a772211326391a4bdd9c9789634e55587aa700082247e67fdae310fcc3da30218c144325a8c12e303f4d40502a404148310620c41a8390720f42084509a124268510b2174348691121d43c87d1122344889512a264508a915a2c4588bd1823246a8d91c23a4768f51fa4248891923a4b4a494d2aa554ae8b52f25f4c09893a2654d09a937a6f4e49d13b2774f6810a604398114604598126604a98122604519f102a4c0b0302ccc09732b2065181a26074981e8607998168606e98b651af9c68a552ce33ecaf671bc131fb8f68c19dc8178b32e3e1f79a722d6377b91a83b09c96b226ae5ceb414736c5c76b8642bd97fdb8141284100034b8ff92bc388c45902c48c311711a8908d4c90ea4b496814e61943486d0da1c43a8890f21f4428891122344889913a2b4568b917a304768cd1a2374708e51d23c47c8fd20a414889152424b49893d292534aa9752c25a4b69712f2604c6995332674d89c138a754ec9d93ca7c4fe8108604218110604318118604798122605018144604a9814c60511816260429814c6045981926019b1605e18a0b07b1c51c31aee298643c714ae91d38b86ac8dc0170e48,
0x91d2424c49c9412925845e97934a624d29a135a384fe9d91f27d4928110604718124604b1815260569816863f40c0302e8c0df3029cc03fa2c10930484c13430544c000ca547123d1f0c18530818ce5d32bb0c3c630e08c15b386028090120340681103a0741082d0520b41883507a10420845092134288550b2184308690e21d43e88110a2344889d1423245c8b517a3446c8d91c23e48490d22a4849293127a524ae9612d25c4aa97938a6a4d69b136a334749d93ea0401810a604518106604b181326554086302e8c0bb30310c0b430338c0d83037cc0f6318a020f16024d160741826c607b980ba458002bdc1dae7e8f1892acc15530784c28033654c980a0140480901a034088210320740e8210420a41683506a0f420845092134288590ba174308690da1c43a8751022044489112a274528a9162304608c919a3446e90d1fa4048290d24a4e49e9452a2554ae9652da5f4c0989322644cc8ad172744ee9e13ea0401810860441811860491813067c40a53029cc0ae302d0c0b130348c0c230378c0e2303a8c423e60641807b25820c607f182286022956448333671fed66938001b3553d27e77189366218330974ce1732d2cc0c73d0c40681102a0540c81903a074108250520b41683106a0e42484509a1442a8590ba1843486d0e21c43e87d1022244489112a274528a91622e45e8c519a3646e8e51d23d47e91523a484929412a,
0x40813021cc08a30238cc2814e60449817a6000965b0fa5f5fc619d985e060969a8b14c388a0a4648a8a3a25c9491baab491122aa50ea0aec0500a0440c81112a074188250520b41a839092134268510c21b4388750fa204448951522b4588bd18a324688e92124348c91d27a504aa9612d25d4c498d1a2354e09d10208c08630228cae8122604d9814a62d40ba30328c0cf300062f5465cfa7830b58c14b310ca9889f0c948ad13254792b222c8ad163ac0503202408819032074128250520b41883907a104228490a21643486d0da1c44289112a264528a51622e4628d91ba3a4948f51fa4649c94129a544b88b517a6a4c699d352364e89d93da7f408e30250c09630274c0a03029cc0913312065181ba607199d900050bb3e17f82730ca8c427306b4c185305a0c233319a27452d13b45682d272a648d9012240c84a6ca5012034168112720646e8250520c41a83907a1042484d0a21542e8650ea1e43c881122284508a91622d45e8c91aa3a4768f92024148692d29a554ae95d3025e4c099133a6a4de9c13c27a4fa8106604a18132604e1814460531815860401819260671812c6071181f2608d98001aee6aef791899bd0655d9838261d1987104a4c7e83c860b758120240680d0320640e81d0420941482d0620c41c875082124248510aa164308650da1d43c87910a2344e8a115a2a45e8d91a2364708e51e23f48491d2424c49c,
0x220c252120540a8210420a414831072114228510aa1642e8711122344a89915a2d4608d11ba3c4829092624e4a889d312654ce9851ba7240004d665703ebe0c32730cecc19a308a0c20b30a80d4e912b48a834a44d520a2a49a88ca644588e524a3c48c8ed222acce98a0c81360680d01a0440e8290520b41a83907a1142685d0ba1a4368710f2234528a91622d4668d11c23d4809152524c4ac8ad2da6e4d28dd372734ea9e90218c000901ec99bec70c33230e48c1ca307b4c17a30a88d45922a2cf9192a788f1141448914154d10fa3374bd0f32c110120540c81d0420b41c83907a1142484d0aa174368710f2204428951422e4648c519a394748fd21a4649694529a594b697d312374749d13ca7b408030228c09630003678b371fb5b3119f1838660e71834860ea9875155490aa1a494868112926842888127a24889d2aba788ed1520241b328c050120340881103a084168310620d4228510a21a4308610d21f43c88911a264508a11523046e8e11da3c48691124a4e4a49592d25a4c298d33a6a4ee9f11f2464928116604c18144605618001a3084827db91858861ef182e860b998398609e98352f26342090d95e49293664425123552d91d5980a0240c8110320640c8210520d41c8390821342c85d0c21a4388750fa2144a89914a2a4568b519a3a4788f920247490935292554b49712ea324cc801ac59b93da4040813021cc0,
0xa2a096d2e24c4b896d2d24744812da5249e8652825a49a90128a26089ca4b44ad26a2a69750ca4a41a9a5164b51ba1464edd0149a8112da0740e810e60f4228490a2154328690f22144689d15a2d4688d91da3f4b895100026623e1bf1a7305dcc28f32ca5b4a29512c25b4b69712e25c4a29692aa044a69791d25e44c11ba5a46c98526a5f4a89491526445c94917a2855a11221c4d698d13849c92d1fa4b458d14549a8b512c54c55024068191ba4541482905a1042a8550ba1843a87910a2544e8ad17a314728ed202444c49612d2000803520ebe33061441b63097ccb49051825b4b09452a2564b490d27a4f4649592aa284a83256470897226e925d2f4508a0a0e4b88f916a194768c90825b544155a44c514b4180a0340881d0820a41683106a1142c85d0ca1a43e88111a274528b518a364768f521a474ac8b51722f40007a621c5fce44c1b030788c18130a14cb69712b2514ac9712aa484628ed2f2aa486126a6045412b25c470941252174669593325e4a28a92aa4244e9392aa574a89691544528f9112244088e506a6c050120340881903a0a4168350720f4208550d21c43887511a2444e8ad16a3246c8e1202424909312ca5d4bc98d322000830ac65be73c60dd183f060f598af250451122a2348697129a614c28a726045051c22547093927a2268a025b44689d13a28c8b3a364cc8991c2a348a624b414a9220c2521205,
0xc4a29692b2534ae96d15a3f4b897522a1b45697921a1e46086912c4c48c52c3ace99d1f23d45c84526a6645b52aa594a290d25aa828e590240481903a0941883908a1442a86d00032caf5e9fa494d2224648c9010324f4a09312ba474a695926a4d4829452c22a89712e23d4aa9692ea5b48691522a2044c107225898907a2449e88a22b692d29a2428b12ba2aca9b2a548890aa0c0d01a0540c8250520c41e8450a21843287d1020003b100f39f511ba124588c922a5648c95d2523d4aa9612b22c4969652c2534b496d2da594b89692625d4ba96d28a0e42c90111a5a4b694d2da2bc98d2a2644988a221544f52a2604d49952aa334de9593725345296d51442481550545281513a214168310aa1242885d0d21c44488d1420006ab35ffde45a6484909612c2334b29652aa5945893113e4629552aa5d4ba95913a1f4469010725d4349292826144e112944d526a3544b929a2ce8f92a22e49884d13f44ad20223419d3a5c80901a1840a82506a0e4208410aa1643e8710f22244a89d1723046a8e50003c589500f2013078cc51d1ba584aa9612c25649a94522a5348a94d2aa5648c8c50aa5f4be9591c23c4688ed2a2584bacb2228452914246889ea23a8a954044c11a20c0d260480d02a0540c81d05a1042284909a184328710fa2144a8a515a354688e51ea4c4000a714fe2bc80cc1b2309ecca29592aa5a4a895929a2a096d2e24,
0x6a26ec8002c31986ff808d12aa4946693513345a921242384909652ca4b4aa96d2ca354b88ae2a9a8b13026148ac9625a44fd12c45ad9384180028c41a3bf70959272494ac9592ba574ae8ad2aa1c442935102554a496d20a1f4b88a9a4b4b088d1164ae95904ba4aca0a4545691513348e889a5f4eaa8220005913d13bf550d25549695929a574ae95d2b23d4b08aca5149a95529a5b655d233ab087515a2654b931a2d4c69a13022808b6a0cc115a0c0012da8d24fd54aa9552623c4a6931252574ae94d26a3b48290d25a5a46a909172574b895116a0f47a91d1254189491a2414969253123c446925123453d12c4c88f511844ed2604811000287b4769f9e9551c2544ac8991a2554949592a2584a096129a5a4b295d2da5b4729612d2204bc8690522689612b225e8211125c4528a02a8c91d20a404daa97a2c59152441102a0641280011ebf6a7fd44a09592b2414a490d29a4f4b09612424b4ae9692ca5a4ac96d152534928551e22642893105a4d4c08d513044852321e4ca9651aa564ca9011424b29451aa135481272314180a0349481d0520d4000c9f67e53dea55455927a4f4ac91926a424b09552ca594aa9052ba544b696925a5c4b89391ea214809552523d54d913f4a498d14e44b916a2454a9169288922c7d00a0140a8190420b41a85909a1440009ec90a7fe9a524968d920a474aa9592825748e9612920c4a29692b2,
0x19345ef50f24446e8b52b2374aa93d22a2a40009912af0fe6227ca97a5047a9012725b41091d00020f63ba8f9892d2723c49e8a92824048295d15a4b690d2e220009352b50fe823b45a8b1212ab495d27a34452d25a34494961000285909baf1e8b929a4441c92924a47456929a5b4908c52e258450915e40009f2c1e3fde247478921172504a895d2c23448692119a2374c12ca4a47c800119c49f37d547895513a4ac9612b2584b29691124e44b912e54b92d22a090d00025645385f469551a22d4688e11434929392ca454b29112a24f4a68f92323b46c97d222260c8002a627400faa939292544ac95d1fa57455d0aa504888a825b44b11d25b46e8a122a2a69891236585100038cc9201f0529a5048095920250490919242574b29612d24c42c9712d25a4b48cd13b4c098521a234b289f227091d3126b400086ae9bc7dc25647a8e5252574ae931242524b292d23a4e49e9452ba3c49c97515e4b897d149555d04a2a28ac2244988001522b42e7d54a293915a2ae93926a5048a8b52c2454a09392c2574aa93911644895434568a12a5e8c914354b11720004e7e73ffef52aa554aa93d29a574929412c2524ac90924a2a29352da3e4b88a72464b698119a5843c86d1644ca8b326745a92a000afaf045fe92554aa91d1a24a4aa95915849096506a4a4aa88d2c2314a896d1222647a921147444911e55652f3a6499536a26ec8002c,
0xc0e65ce0607a6855b55217a09450ea20011b562126df0069230a5ff0019f5c359bc01343d32adf004978ffaffc01bf21b6bcf0060b67a077c00a663d425f00289e3756bc0033479bd6f0011426f123c01c9c186e8f003c88129bfc006c0cb506f001da0be8d7c003eba1298f00132883e3bc004e64ba28f001884c3557c000fd37256f00048e38f3bc00117ba291f00036e64863c00111b9bf8f000481c2f6bc00100f2d3af0004a222d7bc000e7f6978f00045ee9affc000e3ac042f0004b45f403c00135ad700f00044c7c6b3c00118480a0f000456244cbc001274e28ef0004c630fe7c001210f82ff00045190ba3c0011b1b3ccf0004fbebdb7c0016064736f000414b33cbc000fdc5ab4f0003eb7fed3c000fbf4ce6f00049bb8813c0012a21683f0004fe8ae7bc0014600c86f0004f76d013c00136c5d8af000600f06abc001348e431f0005534bf7bc00112b5d85f0005add8e7fc0017099ba2f00053a7b3cfc0018079fbef0005f12551bc001a4f1116f0005fa322f3c001b154315f0005f5b7adfc001ec61753f0006b08a903c001b451ac6f0007748c717c0018bf576af00051c343f3c001c3ecb5df00073b83dc7c001f75f30bf00077a2c1cbe0200042fcb841e2924200046f39d29f4115a544a88000fb3ab277af47e88925740008bee3b27cf231488aa0a0003c3e055df552aa4e4ac921131453924a00042c19345ef50f2,
0xb98b81121cc5ba878e63a9f5b731e1aa6b98bf67c5ccc3c9ace5f7037472f59df8b9552697dcd24fb24e52b4ad47320b427394642881cbb76f28e622082a73932e80399d1d501cfe2c302e000491534ff896451000094666d8f39486863b944212637124e538245511630fb43bbb0448d063499d00008814056f0e8bd27a7f4000256abc4bc1a0c5d363c8d52aa6b4aa9410f890378e05101551d52c6405332274429491e2010716594fa812e604918000555f5e4f8e54b536148451a23d4209250204c8e9c50264c09c33da05618000510781ef814980a206a80a0140280590d410915212704669890210c088331252408b30218c0b130274c0c331b9b3fe38e7ab3cdc00021c7cbe7c0aa0882950440a87d31a664848a13ba0411810c66949c8124604b99a538a0461815a601919633e3ff471be2a5a38fddf781c857bdaae3b3a9aa700008dadef4f02805965ce832a2884100a1f4de9053ca47408131b20449811e604998134604e1814460421811a605598cbf809dc6c7ea04e381cf0271e398bfb8c435fedc68ec4ece50417fa7329fb6fb80004e1506bf8140480500a0140480500a000116034580bec190421142688514a4146a97d3526b408330230c9e812060499812a604c18140605398158604e18172605a98cd07269c68e77e4e38942bc71ee1290b90810195c88e9390e4a205a7720b035fb917a51d1c9d9cbc0e65ce0607,
0xf4dc94d34272408c30310c66efd4ae00014222e31f29132024428452ca294fc8108604319192ea53408630200c09730294c0c531c152cb38ebbde81c62c5a32e00016cb1655e05463cc93a4c090821344c86d32231408330218c08c30238c09332fa644fa813a605c9818e6359c76b7147204cb8aef25ddc8a82894e593e2aa700098b155c63c006df93871bb861c1234b06e12e0bc873e2e6a938003078a1c9e6fbaa1e700024ad4943c8c5a244e5bec00172be5d18b9fffe9b9c231e0e6e11eaece7090834038487068dc249f08ae12853c6709367ff384a97999c25c28b4e1334981709bb785384e8bff9c27521cce13f200570a2e75a3851b8271c2a6abf8e1569e8c70af6e5038585618dc2c8f2d4e16b14ae70b74831385c79f15c2fbce4ce1822db570c12f62b861b7451c3189bd6e191cc6070cb7fe6b86747a2dc33bd3a4e1a6912070d3d1c4b86c6f845c36f2020e1b6cd7c70e2fced3872ff711c3a0a300e1d74e0270f174b8b87b84c09c3ea820ae1f56c3a7103aa9f38897bed1c4725f32e268ef7b713bae6eb89fadcc1c5136acee2c568727178489cb8be64565c617ead2e3249019719730cab8d42eda5c6e10012e391c97871e6796138f657fa1c7ffde04e41ac31c721443f7b91133d01c938281ee5065abc728c4e50b94f90c19caa35b38e4e9324072d7a4d9397428265cc15e608e60f8978730fb8afb98b81121cc,
0xcb80383e742edc1f7d624e0fe4fe170806b12b84100c7dc20dcf9ce1093c4d7086299d3843e4501c227fb58e117aa5d708fdf753848a18a1c24f4dfce12c85de7097470fb84cba879c26a7e30e13a3a4570a14441b8516248dc28a2a3ce14844ea70a7836db8549c76dc2ac75d2e15a2d8a70af1e00b859c6159c2cec5fce171797170b9f807385c5cb31c3021cfce1844ce270c55d8f3862b2f6dc32ec622e19e5edb70d5255b3869253b1c365aa74e1bf33ac70e3c7efb875843e5c3c2a6e2e1e51a5b70f47b0138825ff11c45c0976e235a2607122990f3897598f1c4cb6a12e27f6382714d227ab8ad9bd9dc5d0fd4ae2ef02627189d16db8ca95955c66bf9bee34dea7271cd9255b8fc6bcf5c8024426e420fda47218b5c2b8fe40c91c8f76908e49260827264a1e4390870c61c9c984c8e4d16617728a28903941a1b61c9f4a8fae52f910872a22f96b98ff1f61c9fc3e10e5e60c787339fa0d398d8ae81cbf39cd4e6666b0872d0302238fd46a6dcad84ea0e69d00c17347d0a3bb2647d4127070c80004969d0ef8f40002500ef6fc00093abb52f6c830140002277d9b3c5a1049822000133ce5a9e05460487d000090064cbf0eab0846c9cd3e2000155a9d27f39501756950f46c9150ea3d4c49550000af51325f04a85acc0529a3443688d0214c08b32fa654fa80006779d7ef81443910442696d1623545a810664f4dc94d3427,
0xae0f04aae707be8e7383e4b28dc1efc5f2e0f961e170805572b84059885c20eb476e1087d2e7085cba6b843e2c59c225a678e117b739708eead8b84846e35c250344ae12bc2537097de22b84d01535c2716a58e142488a70a3fe73385258b4dc294552ce156eb4870ad3e8a385b4702dc2e18eaee172b9ce70b96d1fb861f9d2dc32d9f9ce19a176f70d07bb6b869068c1c3501650e1b0979470e124b7b8724d715c3ba1f46e1df1c9f70f7264d387dffec1c3fa454ae20e67fe7124bb3338a2e9085c52ee8d4e2afd106715e30a4b873d7309c61b5054e32e860b71ab4ea038b529101c755de06e3fd8a4f72090ff6390c7ba9dc8b4813ce4e3ab257251abec390f4f9e9ca08e42ee44027a972881992b9212dfd1c9d68700e541d963724af7a2b93bcc9e1ca903c22e5b5790e70e4180539f808fe9cecba582e7a524937000200c1ee7c23200021590fe7c62200032d47ee1b95700025261e4bcc20c1d0000a92ba95f02932044a510141283501a3643680005f2e823f815405182a248310721d49e9cd0000a897b59f02805269a8051a21147081126046194d027cc086300008ad639ff0681503b2c050420142e9ad2ca55408730244ce89ed0298c0a8302f8c72cbd70e001016d32447836a2eb70004a953d9bcad63f68e7c3672971dae837393708239c947e80ee6c6cc377077ef93b83ce00e1c1e2f750e0f57c77707bcb80383e742,
0x6faeeb383772c55c1bd6bcae0e4cecd70744f5fb83a7c9adc1dc3e52e0ece5b1707995cd383d86d45c1fa704ce101da2570822e03384271a35c2186936e10f579c70892acb38466be4dc23ad2a6e121ac6370930a87384a97001c2610358e1366fea70a27f12b851dbbf5c2998264e14f9ada70aff4f2b85ac96e5c2db525ce172f85470bdd5d2385fb1a75c3097b08e18fbaf870cde8e6386aa88d1c35f40b2e1b787e870dd791fb8713a46dc392c02ae1e76cd371089388b886ee405c4630a42e23cc2d6713c58a8b8a15ee11c54340b6e2c0a7a6716d8cda38c9eb5bdc6983ae0e346885b71e9491538fa15311c8333244e44b698c7254c45fb8a03477dc6c0b2c4e4cb8c147269b09d390dfe421c5dff0cce50041e0723f5336395a8d769c95451e4e4f460e172ce45fe39c2ebc65ccba7758e61848bd7327adb43af49812238b9314381498e56c342e7816394702859068c82508209400021667da7c1ba02c85a20c84912a4e408830f580c2ae0510141cab4b40e87d1f2040981086046181326046980032603b16fe34c67d410f310cba9538d4b66f1c6784184e52d8159705b5cdab82de7929c17244a8e0bc3201705e6e71382f67e7dc17e7696e0c01ef870628e1e38316a025c18ddb00e0c8b5a5706510c3b833ead41c1a256cce0d309d0706cb9f0b836e4f15c1c159c2e0e3756e7072092ab83a6176dc1d4badae0f04aae70,
0xddea75c8ac9378e43f84647221f2efb8d482a15c882a5c8e448c22d72ea9c61b9250bea5c8c1b596e4e6d8fa70682509698dd6e050521042882fedce57088190721844089517a000730f2a597881186d062f698a5c633019b174208e91da04798550ba174308650ca1a4368710ea1e43e88110a2244689d13a2a4568ad1622c47a8b91722f45e8c1182394628c919a334688d51b2374708e502a3a4768f51f23e47e90500438b087c41b3843fb60dc229c832e12230867095fee3384b57cf5c268bbaee1397788709dab14b8505ecadc298f220e1545f6670afded33858cadadc2dc713ee172428e70bb3ee4b85fd968dc31beb74e1a71a6a70d7024bb86e21ab5c3784472e1d604ff70ed9cfc387a2b7b1c3f9c714e21a0a1b711b158d389b5f1fdc4f966dce2cb575c716ea894b8c4a268dc67f607ae3e6a89f71f51f09b90de5f05c88b6d00e4469e3c71e83fe8391ac6c79c8044052e41a897c72504de6390aa9d91c74d25a4e351d7d072a87a69b93957749ccdb4088e4a461c670e841094d1802e0d05214445e9d969710829092a5485a5c4ca70482104a22a861113202877fc67970e83107213436830d47e80028b85c9a7e530622923138798b04e98c102accae812c604a182346274528a51522a4568ad1622c45a8b516a2e45e8bd13146483234251c195c4aae0cf02ee7067bbe23834f3371c1a95d38e0da934d706faeeb3837,
0x3b4788f121a4348a91924a4a4888ed152544b0969302404c89a13b27a4f699500884b1246ceb38aadc6edc603b94ce342c42c71d8bace38f6a0ef5c7a7f4d2e4382c387207a60bb905dc6bdc82f6d50e41e4aa171cf7e8c38005c824ed97c2a9a85a4c4c8a66c0500a0140480d01a034088150320640e82104a0a4188350720f4208450921342a8590ba174328690da1c43a87d0fa2244689113a284528ad17a2c45a8b51722f4608c5192334688d91c2394788ed1da3c47c901212424889052324748c94128a524a69612c24c4be91532269401aa2c383f076e1cea40870efdaa8387b77d3dc4c78edee03504c5715165b838b438901c46a983ae31d250771c9690838fe7db55c86edc88e0d38c5f721e465c390fd50a5c8738250e424528e71aafda5b93d76809cb6a5f8ce4393e9870885fc14ed70a82d0820007261b56d79d99e8f00c588a0640c8150320640e81d0420941482d05a0c41a83907a124248510d21642e8610ca1b4388750ea1f4408851122344a8991422a4568b11622c45a8b9182304628c51923446a8d91ba384748f11e23e47c8fd20a4248891d07a49494929262514ac9250af9682b85818711c2eaed72e177f02f70c26847b865036d5c339f988e1acc53470dfdb7fb861b3169c3c973cee1ea8c0870961c19b88b36cedc5628fe4e2dd5d60717a5240b8c97a419c66803d4e3776e3371fa9c69390ddea75c8ac9,
0x2c44bd1ca3246c8d121a2728ed13e40c91123a4948894d2b25a45812526f4ea9fd0218c096302c4c0be300091b2f44ff3f030768c0b73038cd581217812024088150320741082505a0b418839082134288550b21a43a8790fa21444891132294568b11f22e44e8bd1923546a8d91baa748f92024248a8f525a4d4428d12ea00b7166249e9cd3626b4fc880a08b00a88b02d4c03622c0e430430c002022b252bd9e8c3763041f8b0360c57d11343f0240480d01a0440c8190420941482d0620d41c841092124268550ba1b4388710f22244c8991422a4568ad16a2d45e8c118a324648cd53a4788f11fa40484911232494988c1292534ae969262694ae9bd38a76430810a604018174606b98194607c18081c590cd57a9c75fb16ce0011b868c3bee9261c1183f866c4370140280901203408815032064108210520b41883907a104228490a21542c85d0d21b43e88110a2244e8ad18a2c45a8b51722e45e8c9192334708d51b23944f51f23f49090d22a4849493527a514ac95d1ca3e4ae9b938a754ee9ed023cc0a2302c4c63e895ae348516d71cc86d83909809c5c866bb4ae42f988c722d6e84b903396c1c002418ae703c26cc0dc314c8c7d430988c170240680d0220540c8210420941282d0620c41a83907a1042484d0a21642e8610d21b43a87d1022044889514a2b4548b112f4608c118a314668d11aa374708e51d23b4788f121a,
0x454c6885555449516a21478890a1f46289aa6343ca8124c090120440c82104a0b418835072134308610d21b44088512a284568b91722f44cd13747c8a024448a9190ea534629790004ef0a2f7f399306d0c5a509acc888211044188c9272064bc8ed2a23d4c09392f2354529322404509512520ca193b645d103649d660280901a0440a8190420a41a83507a114228510c21d43c88110a2644e8ad1622d46a8c5192a708e920a4348a841242534a68aea654ce8001eefe18579071846e6172182d460c618318615418ed30229e8a91fa61457d2025254cd3222968a111b444151e44310daa229095164408912baec0500a0240a8210420941682d06a0f4228510aa174328650da2044c8cd14a2a460a982314668d513a4768f51fa4749492d272504a68d91d264401be2ce495d0002d81ec5cf40b30b58c36e320a0f418310616299852fa286939242344c682d20a5a46a8f532a424ae897aa86a95a5b45680324581951b550123b2c0901a044088210520b41883507a104248510ba184348710e21e4728a51522c4588c917a304648cd1c2384708f11ea3e48492926a4e4a294d2b23d4ca99139a6c4fa8106600081671ed9ef346155985f060d41847c610f98ada5248e8812f232401062c7c911092254489d1e419722c08e5362236580a0240680d02a0741482d05a0c42084d09a1442c85d0ca1b43a8851122444c89d14a2c44bd1ca32,
0x80d03a0741483107a114288590e21d4428ed1622f45e8c919200071ff20e3e41e63e442929a2b46a8f522a394728dd0d2574aa89d15a49e9011ca4a47082d15543e8b12424c4a48f12b21547c9811e2aa093510241459515144c9b6745211da8c090320741082506a0e42084d0aa1943887518a25454898a324688b11394000f364af73c5f8cae90929a3e4828b50f24b45691d1d225495924a5b47e8f11b23447c8ac2544ba8a925a3d4c282d0d24f4908f51414469392b25b4b686d052694aa921032196471860280901a0741683106a0e42484d0b21943687d11a2445689722e46a89ba394748f521a0007df4b073e300609e98236655454518a364b28292223845e8dd222304b09512e2444a492507a54498925242494588b51aa3e49e9391a24545e8c5262644a2bb0a44d1460280901a0440a8290520f4228450921742e86d0f2204488a114a3045a8bd18aa748f51f24048892d00041e4bfa2f1d531694848ed1d22649c8ed2e25247c84d2d25d4ba91528a27891530a614ae9891da63492925322394a295d2326544d511946e9292da2689152da2ce8fd1e2125980a0240881903a0941482d0621042a8590c21944087d112254508cd16a2d46291d19a354788f910440c915262514ac80023b4012bf8f6981b662d489f23444e5232434b2965202134529352a2444bc9052da2c4989302464b89910ba344ae83132a454c6885555,
0x92d15a4b69552c2534ba8a024c442aaf24a46e8aaa27a8b42414d28a626d4648ab254458120240c81d052000700fb64fe852122c47c81d2b23c4529111114148f92a22e462898227e96d14444a9491484b49253020ca9d52748930a2044b110b24ec8120340c8250520f4208510b2000700ca7e1eb92723f47e9152024c4628a0a414268852a2594b293d27a334ae97115c452d55b4a29352f26146888ca1e45289aa280a93aa74bb024088190420b41884909a1743289100035e07239f8695115248e8ed2823841889511a5049c87d1323b456d07a5945488d2b21c4888a524e4a68b10723f4c48a2a3847e8e921a2848b6e488a30140681503a0a41a83909a1e43086d1322a4000a8c2c943ea2394128a526257455d2224b49a8f9192474588e122a2948e92109a274b89392ea53494915232444aa921132624be9412ca334cc97524229a898a2a4d69691ca30558120340c8210520d4208450b21843887d1522c45a8001d76dd76fbe48a9011e25544e8d925a494a892514145295526a3b4829092ca284aa82d2324a4bc8ed17241458129a4244ed126459933214459a24c05160881503a0941683908a124308650ea20456c80033f31aeff5a9412622b46a8a92122a4ae8712baa8e8c91f23747696d1e2424848751da384708252e2574a089ba5149696d1d22bc9351ba28440897a1c438aa421a54a52d223643dd0140480d03a07414,
0x53c453924a4f44e1000244bc9ecf68caba204b08d118a2645350223e540011744b3d7a64ac8aba344868f114a4b29691ab20a9093020005a036867f3d52d54411e22ac8811525c6575052000539ed299ec925237484896226548d1a24d47e9190b222890915444490522000b2eb794bdda244628d52ba0d45e875132584b089b24b4ac8f512842080d06000af990137da225495911f4828aca2949652b2a8894915e452cb0b2000afb00fabcbba66aa7a5347a8ae25c4579122ac08dd312324caaab2234400176d6b3b7d442a8519244788992d253476aa0221893d13345852d22ca97116000aa20790fd22314a6905252374449611fa2ae8ada1644991514469451821754352d2acec85a2148550002aafe939fa29111b239448919a2c4aa9652d20f4b28fd2e25c47e8c52a22ba8a11422c4c8b2246a8b20c0017d3e86e78749a8cd1321245491a25874ed13644e8a122a453d1474479567455523a22c8a622a44e51000689a5041f551caa568611ca38418ea024447e9191a2434708afa054a88ab2634995229c896a4c0016dd54d3fb0447128a5746ca9ca2e456528a2b691515c47682d262a5a8b0a28a93d32a544451342437581260480019ef9b567a945591b22f43289525143a8f122aa2496d12c4888f923247458516a6145898915d548d269a88b24c1102a0004982c97bec90c25647a8dd1f23b4aa90129a214ae92d15a4b695,
0xf4e567c01707cbb33f002547ee02fc00a729d2a4f000b15e0c0fc004c9948dbf006f91256f7c0195898d42f00164d5c14fc006397b72ff000ebe4484bc00526db24df00145d04ee3c0070883c50f0002edc83afc000fc9ce6ef00049325267c000fc26af8f0003bbfa527c000eee5024f0003a4ff297c000e71a48bf00038491763c0010819208f0003a33cc43c0010d2510ef00039eca22bc000bc92375f00033e6f2bfc001166f077f0003f49af13c000cdf2100f0003cb7eacbc00102206daf000326b714fc000f7a863cf00043858c47c000eed4284f000471adb33c00113a1d8ff0003c107fafc0012e6c602f000442aaf8fc00138bf673f0004772a7e7c000fc58aa1f00053940127c0014763669f0004ded0e03c001168c7f9f0004b570eabc0014c62510f000488b82f3c0016d6110af00057f2b253c0016356cc8f0005506ed2bc0015d15039f0005e62828fc00141e2d31f0005117e15bc0018f0bc19f000638d7b5bc001c3b2f57f0006ae2398bc001ab2a4b2f00067031a23c00210a92aef0006b26cfa3c001db4eaeff00074a8584fc002192fd11f00074bfca4fc001c1d1e12f0007ce0f6a3c00201e080ff00087b634b3c001eb8d3faf000836e973bd7a0004e30280bec508223c80011756450fb648486527a000467e0019ec15534389351620004e4d955be0913a5945112aa000568bec67e6155641a94153c453924a4,
0x705a4862382d95581c17a7774e0bee0d4705f5bc4b830a53f5c185390ae0c6df447065e59eb80198d833a0739c19e292ce0d478bb706bde6938362c485c1b8970ee0dee05f707213623838b87a5c1d1e064e0e8b00a70735eb5b83ccdf19c1e9d638e0f78e5a707ce3c6384015949c20ded1ae10c5e187083181d38448aa69c2358796e11fb8a67095ee21b84c648c5c2650a48e1349c8e70a30cfeb854c9aa9c2aa6b08e159966870b06b91b858dcba1c2d7c134e175427b70bfd5083862df009c31fb252e199cd2d70d1edf83869481a5c358520ee1c5975870f137263879ae0c1c3e01f24e1f52128710852753885228a1c42bc0aae235e55471091b2bb885d91c1c3d05368e2314ae870ef2ae8b86fa4b79c405fe6ce1dd53d87136a85238d0f94d9c591e15ae2fae12a718ff69d38d7a6a8dc7e259b2e475b1a172699fbeb967eefbdcb542f86e4ec20d2729175093954b8295cbf532f0e567de1372ea942839842e78dcd5c342ce052600025287c8bc0a10498321940002999125bc0a015184a272810460001232c6dbe050122048b0175711fa7f4c28128604d180004c8a13b78440c81100a024309b0145710fa4a4a8811260461811a604019a528a0001887fdf7e0902204404d35f4489ad31204018124670408131223240bd303e8c0017d5c14ea3c00fd0bbdf7c003eb1202ff0038dfdbb8bc00e05006dff005d0f4e567c0170,
0xa78989c0dc66ece07122f1703b9352381e8edd5c101193ce08a6e3e7046eb4bb823e41c5c1261f7ee09a3e35704fe6513828e5a11c152cde0e0a760497056c387b82be76cdc164baa8e0b75972705bfd22382e61405c179e00ee0c203737060ea6ab83179ea5c19a2dcae0cdcf7c7067e543b834b5525c1b52b74e0dc7e25707288ecb83a1fb6dc1d88f66e0efff40707c553bb840b8559c2070690e108fa8c7085d9ca384330525c228c0ece11cba5f7090ee33b84c13f19c2656a40e13a8dd870a02e72b850dcc91c2940286e15cfb4470b8cfd2385cc154dc2f4cc86e18064a7703cd658386642e51c3497824e1b6fd1470dd0724b86b4f879c3afb91ee1e63c4c70ea11c2387ce75f9c4c1c290e20c4f2f70ac083f388dfae15c2f2610ae27aac3070d3805ab8c4cabddc48771c8e2ab69b9717ea75638dba7b21c576f72ee17764667267dce838f867599c950ba34e50f6d99728f805bb985147b1caeefabce7e0ae6770002357e0e7cde5a996e110122048550d3a0a88ca67408530e0f92d8e0501a01440900b20289d16ba428b53d2046999d02a4c001107ac7d3f3ae30e00cbfd34601415bee1bb90db7073e782b870b869dc37ccf68e3706fc8703ede47382148c39c10ccbf0e088f21e70466a3ab82432a9dc1244276e09632d6704d2cde38285d969c14bb2aae0a754ec7053ebf0382b1ced5c158b73ae0b13ddf705a4862382,
0xc9fc9f2ae6206e16ec190220340681d0320640a81d03a0a41282506a0a41883d08a104087951ce047a74f702523d83813ea541c0a4d630e0581207703074b0b818fd799c0cb027ae068a24d7037879f381d01fbdc0eed772e07c9f79703f31d03821de361c112ae68e092f531704d7f983827c8d29c14f59cee0aa500770556d55382b76585c162254ae0b7147c705b7108b82f0efcdc175e976e0c10cb57062f5113833f9e35c1a518e8e0d1ef4f706a6b74b8381f64dc1d0bba8e0ea82f070757d8fb83c09da9c1e959e2e0f8a727707ea438384127325c21fb72ce1119497708bab3f3847ec5bdc244116ae1270e9a709a8b5b38520c219c29931f4e151efb670ab7066385aa3429c2d9730ae17ca84770c17138b864c6905c3437ca2e1a3748070c90d80b8726b9c5c385fb34e1d616e570fb15f3b881b2d95c18339ace13438e470fc09aa389c5b1b5c2de82c8e1c16f89710c438238b83d631c794448ee25902cb714ff04938d75c171c8f56a82e45fb19f7276a2c8b90bce8b5c8db1958e44b1f567316d4c2b8243354d5db8140002533655fc0a204830164393d20004cf434b5fcc89884e858a7e6ac0043f35c1cd0beae023ea8c7014c9a3b80aa28ddc058f9d6e02f754b70193e6db80ce0b51c06d3eb2e039cc27701f9e323810a5c91c08772d4e0472c9d7025596bb8142fa21c0a8f53ae06032797030c64b381a78989c0dc6,
0xf7ca638f40354dc001521820e7d0f0c16930834cd4e3060e8de0480504a0440881903a0c41282906a0f41e83908a124648ad102194868d534a2344894d1423e4b48c51344788dd1d24b4908e106fbcdfb838555f9c1d922c0e0ef3bc2707c13d1383fa5175c20ce49ee10fc350708d8baf383a2c261c269a6cce1382a92700c21fc38538e811c2f720fce186a18a70c892e0b868159c9c3523194e1b92eed70f09f53387a30999c402e980e1cf544270e654c838b253215c4c83af8e1b41e7d71a0ef2838da7bf2dc6a1d0a8e3cae72c72255691b908a3251c0a000486b69597e4d1890061b8120240681104a0b40c82d0620a41885d0da0e42483d0b21442485912a2043887914a1c4428b11a2004716254888a115a0aaf9987056e2d8b82bde789c171550ae0bd15dc70604136b830e0629c18cc6b0e0ca1f907066d5bd3834705a1c1acd684e0e0ed0d7070d3a2b83a14a55c1d50ee6e0efc46970794340383f4fd25c218502ce1131a33708cb67db84733fddc2586376e12c9942709b7d28b84fd0285c296846ee14b2dea70b0d18338596f511c306f3b0e181c65e70cba548b86a01975c3b9af28e1e90e7670fe33a0b8795d095c42cc968e14edcfb70d7e5b9385510c15c52d692ee23c061070cb06b8b87468d09c6e312b0e3ee102c71ed8695b8e0597fdc821f0d2e3f087a67245dc74390884671c552374ce001309c9fc9f2ae62,
0x745893123a384de89d232554ae97136a654c69e139a20823007ecb3ea6f401ca2c01fa2c0019ed996a3c99cc11930244d186a6780a0140482502a0941682d0620e42285d08a124409190ea1f4468a1152464b08f13026349090d2a24b4a09f9302444da99d35a2b08b533200cd1600d79677401edac3c66d5ee13b89ea700073a3ef0df9c837276c0925c1d0220540c81d03a094168390821b4248510aa1743c8812024b4488ad31a304668d91d23f4929cd2623b488985312664d49b12826b4b89810cf1e38b86aed485c387db96e1f40d9370f7cc58b871355c9c3b00212e190ef4470007acff100f34732600262cd70940881d042094188451621042289d0b21f4308ad0ea1e45e8b91522b4588c51823f46e8ed21a4249099d27a3d4489712fa6b4e09c51ea00a71615c7eba70bd75f53864ea6c5c34e952ce1cb57bb70ec0007b87dca861c3bbdb34e1a78d8570d4bb73387d22e15c5a5192ee3335b417000a2c7000ef0683035d82a024068110320741083104a0f42884108a1442885d13a1a43e8790f22248e8a91a22a45a91d182324728fd20a4348a90127a3e4808f92e200ba9600931611ab53e7092a88eb84bc5931c276bf20e161ea4570015c13b85e02a31c30967eee0dc1f7370ceaeb93870be22dc3ca08aee1f72358703d7e1fb8758ac0dc4643c96e1e4c0bf7134d474b879adcc9c6a6b864e3634cf4719f7ca638f403,
0x95513a304988ad2ab4aa9a202979559419dacc1126088150420c44885d0e22543c91915a00081602ba9f4152264590f2a868acaab286d54951a2a0840f0340682105a0c4208811a21e44689513a304748001df6e309fcb4629592b2464648e11a2404508ed2c2216891aa66871105557190d4980aaa4db014048150420841c8450921a43e895272294568bd2ba43498800239548fd7d4470ea62574aa8b30451905a6c195114370340882505a0b42084d0aa1744489914a2c4648c9192454f89650004209bd18f2d1313cd11a2a8eaa9a0c0546968883224890207813a0880902a0741082d0921642a8652c2264528b51a2324688e52222a898532a000a2243853e990b2a8c8a52ec059024180028b12e40a9510dc0901a0340881d0420d4268450921642e8f10fa2b45a8c91ba3949290922a514a4975382042998d0004ffe1f7af3ea8f2556559132619620c4187a05430a83a566d81acc0d0220640c82d0721342c8490d22f4348b115a284748dd3023d4829b53c23d4d0811060093167b4fa9f50004d4e109df16d31f23a653d0ea0c7d50d451553c480832474bd165084e0280901a0a416835082104888512225b43e87d18a5f4d8901382354be9b925a5045652fa04e992900788b3c204a981426784001819e022fffa0941ea124c598226c3d1604c3245d8120440c81905a1841483113a1547a8f10fa494428dd3d22745893123a3,
0x2573f80033069139e000d34e84cf80034dbf2abe000d451510f8003caa37e7e000e9f3a8af8002edf2b87e000d451062f80030019d79e000d448df4f80037f71f1de000f0edcd4f800408475cbe000eb622d878003faf0ad7e000ef0c5c9fce4609591ea0003b732b6dee51aa26e96100021755cc4facc8002084180cf528dd53f4968001304129a79264b91326400111daaf67d44a89552ba1640a8892ab488ca0004405c8bbf510faa6086903a4f4b68ada216a80020cce924fa8a9fa3b46689916a0d456d06b29e83921200051492363e7d520496a9baa588dd05a14498002888cf9ef0891952749688ea1a743914d4545913428800152d3f9f79874d1902557150b458514244a9022270a800263dedf5f688391aa554aa8a2a56443526a2588592225e4592a4c0014adcad2f90c9afe10bb5d4149252f3a10a8e2a088b000665f2381ed912844e908a2744b91234451d0743eeb000653758cdf551aba02e93a2b430aaf252442898a0c11660681100031f6d1fdf748cd18a218aa1a0c99d5d45298513041912ac1d042084000da2725ebd725144e10ba0d1912f4dac2a32e8aaac1507a0a418800198ec1487d54128b9142384acca124174a51554594a557584a1041a83d0820007fc1f183e6505a2c5513141288c221e881226caa420c4d1346d80a0440e83908a1442c8610da000696deef5f451aa3844a8d91c24b43a95513a30498,
0xba0c60e3f013627182aee6b8eaa7635c7c1e60ce427bc3b728297c7b96c0bc09c00080bf609f3d7e905380011d2546de0501a08418c81320e83d0000822ac5bf00022e45d0e2a000a2e41d26204319c90000cd90eee8063a51801150b5647e0032e773ae7801622d5161e006eed4a87f800addf4321e00318ee50978003d7629d9e001788f336f80251c78d65e00b7aa91fbf800db41bf6fe00400605f6f8006e0c272fe00296204ca78009db92e67e0034134fd278001d7eef5be000773d07078001ffc5b45e0007c3b900f8001e3b8b99e0006ec501478001ed3646fe000772a32f78001fead5b3e000830cfa3f80021beb607e0007c8b3f778001edff8b9e0008319cb9f8001ef19f99e000844f51e780024039069e000876e20778001fefb5d7e0008d120a4f80020fb4bb7e0007dec9d9780023544397e0008ec3c78f800228e6f0de0008252fa1f80022a840c1e0008d1ff867800247a7383e0009e0c084f800248f6411e00094103a2f800258b84d3e00099354017800286e991fe00094a7a25f80025b91bd7e000a37b7e1780025d2f3e7e000a024ba2f800291a14b3e000901abb0f8002def5bd1e000a84678378002be89d1fe000a32293d780027181551e000af69be578002c19f8f3e000b9e6382f80031812bd1e000c52e48af80032aaa741e000c9442f77800340fd6ebe000b84d4dbf80034c56547e000caa2573f800330,
0xb01f4a385be27ddc2e7deeee17f44d670bcf52438662261dc36421c4e1de1c09703bd2efb85ea9931c466481ae1cc96d3711d11d2b85fe1711c53846f6e18c323d70f42232386ad448dc5f240fae240e8ec71cd7412b8bb3e309c7eb620ce01d1563dd0f9c72319d6739570b3f1cb38198ee0004c1349278001162c001da42e999e21560018b6ce00355f5700219d03801b566dc0130abae00e1f6970087b05b8047aea5c029adf6e017d267700e77ff3808063edc05406a6e02b283070191adb380d7731dc070b14ae03d6f7770200577381158d2dc09b7f7ee050a1e370290be1b8154354dc0b641e6e05fd4897031849ab819fd291c0d3407ee07237347039fdcc381f44f95c1095c4ce08898b0704855cfb825bc9f5c1367bfee0a1db7a7054582a382a89c45c15b105ee0b297ae70589550b82d9fac9c175c1cae0c3aca57062fa9838314a3e9c18f6132e0d3f2b4706d5f55b836aa8a5c1bd593ce0e321cc7073b43cb83b28195c1e4eca2e0f4f593707f5cd4384008c71c211dc5ae10c9d6070894e413845bb581c24d5a74e1373850709d95f2384fe4671c2880ccce0dd1bf870ad5d8438593b7a5c2ea989ae0d8337970be5f3438630c321c3341746e1bd4cef70e2d5beb87671b89c3ce8016e247706c711bf7563890541c5c4452368e2668a7370bab990b8acbfba5c3a48b8ae20e56447138081a388a0b601c1ba0c60e3f01,
0x90821142684d09a1643086d0380723381c9b0d1c0ee7f80e0892dd4704b894038267e0d9c13fc788e0a918fc7054210c382b81d01c1608262e0b6f84c705f01d4b82f80ec5c184da86e0c710267063bf683833264c9c1b3f4f2e0e6e6d8707463b3b83b39841c1de4c40e0fc78d9707fcaafb84179e01c223a874e116c1e07090e232384bbb1a1c26a53fee148c99070a671773857d99edc2ce3228e1937b5670ce726d386929891c36cebd2e18c9bbb70ebd265b87ee1315c414c030e11e98cf71193da4b88682d81c4f7144ae1dad6ae716f06d838c438f0dc5c9c04ee3c3485a7181ea9fb901b5e29c841e178e48e79dd700086aada2bfcac3121cc18ec4d5812a088b0140680d008fd1538054fb35c02eef7ae01c056b700f2d4fb808c8bcdc0553c2ee02d328870174086b80c49b7dc06d2d7ce03acba4701ed4f6381084325c0871ec2e04b3ede702669d1b8153db6dc0b7887ae05f453f70333f4e381b07155c0dfe834e075df52703dfe0b38211cf31c1161c1ee08f95307048f163382773eb5c14a9fece0afeb507058c545382c1a025c1647f64e0bbf41a706262c6383111da5c18ee40ee0ca97817067357a38348faadc1ad3f84e0db985b7073530eb839df6edc1d50888e0ecf89a70792b11b83e56c85c209d7ace114c699708cf1f3b84823f09c244415ae1327757709b89913850860f1c2961cc0e1558c5f70b01f4a385b,
0xbe995342584017a2c24c87b2e13ca03d70a96555385a9e8c5c309f6eee18c9d9770d46a6cb8747d981c3c383f6e218ee7470f5761b385a13e55c30a9a6ee000cf1b6e05e3aa72628404627086d1e23243c8391ca474668d12922529950621b44fd18a274a9f23544699145455960281102a0740c86106a0d41c83d09a124288dd16a2144e8c10fa4144e8b11ba2f46c8d91fa3d490919262009896009f160f2e821707bf116b8411d551c2120430e12863c5700012d5b84eb3765c293a6b6e14e41ff70ae93d8385e1709dc32b9132e1a56cad70036cc6b876f5375c3fb6770e224f1de70d778b1b87d89371c675afb8e3422d6d7171dfa038e002d1dc001ff047b7fc630e4e118a1644951c21e44690932225a90d54540c8091722d31538404c80aec050120240881905a0941682d082144248511521a4be8650ea3843c8cd142254528b5192344172ce08e0be5c08706464e438329b695c1a04314e0d71b14706e440e38397d025c1e2278ce0ed32f77080a8353841ba3c9c18ae92ee11f6c2b70a046fab8538e7adc2a3c9bee15f0e1270b44f69b85c7b285c32d2ef2e1b0cd9a70e6451eb87be646dc402f792e0f6f1fb70ef202bb89ab7ae1c5ae3d26e1ff2d5e7129ec2438deb0e75c67efda0e339d96b70001c59a46ffc263115cc493305b8c22333604dd812016415c6028190120940681902a074148250620d4188390821142684,
0x112394d68a91623e4768824cc09332ca5d4000f0fa9897d72256889a2ac95d11147e929158751129a5c54d91067d9faa3c9b0f4188190920b41a84d132224328c927a3945c8c51a23f4d093d00508b2fa06099d10004172b8cff6aa982250851d3e48a93d07a27e82114f64f11065180ba2cc8b2035419861280d1420941482d2121142a8551ca3c4b694d0224c8c9a11d22ec9852ba4f402a72c08233da04698128600098002d83e402624546d52674f11c223a8e91324d86a1b84b0c1106a0841482d0aa134329890fa204cc800fc59711c22d45e921212674929312925f4d4880758b021cc093338a5f40aa30005c2f79d5ff2882a26883506a4754711ea4049086d1724c791234970141a8110220641a83d1ba1042885d0c21f43a8c9162274529253325d476925272364ac9652d2074d89850078cb00568b020ccca803445871a84d5c411ae52e0008ece9d45e39c656412631525a43292121a29c81518b27283d1922044c92ca3454ad137447d2650a94a226c8ea2268e9367e8301408819032164108490aa1e4948b90aa1d43889d262384a89391d2354768f120a4f4aa9592ea604be9bd37a7542c28dace16a36cd70c047113869db7cdc366af48e1e357e771220070388d95139c001b7ddfb23c126c79e684d30140680d02a0841082d1b20e46e905092214dc9392824444a9691fa4645c93d2723b4668a926a4d4be995342584,
0xa05b25d795e9b4e2c8c124237446d1e2584668d927a3c64a905a2b088ba2908300049f3f7a1f5101a0b4acc84228a8d51b211488835c549117b2d8a80025b40a5ff7494d10a43e8751fa0443e8e153a47c88d3a5eea922c000d8fe514f9771b1eaa88521a4b44dd24b27282d1f25144a1910498ab214895a2000baa1ea1fcfa2ae896a218a8824245457624819460a9d3f7bd0b1a8e4e8351ba364448c51f24245c8451064a2c93a4954251c38c0d0220005e7b6fbbe19242aae84d2aa404b29610b22d61135718120d4108250621b4000c8f9963be9a27c8fd15a214a689aaa8482112474d1164a8b3842ca3074168410722643686904a39b12f9d667baaaa78a8da3c54d91aaaae9b3b643526148b11541101a0c41a83d34a1643088d13a000692355cfed12221b45e8dd0922d4ae8311b20547ca99246456db630a813a04830240881904a324288010458650d2414749391a20001fc07b11efaa6638ba0f46081d27a5644b91fa3342889f22ae8c52725a46a8f966a08a9519459724c1106a2d4149f90d2214368c510a29464941202000452bda4fe7cc63baaa2541c92108a564308c590e47a8a221e48096924a454928a0a0c0d7624bb0240882504a0c42086120a2b44090121a4c4416466b40ab30003cb9c676faa9115084568b552f44512c245434a97228686127226a8872ad2101c0d01a09412825172104288b5112394d68a9,
0x4d47c8fc000f12a6d1f00032421443c000c9f6146f00036ce79fbc000e02d28df0003ad8abe3c000ea25346f0002fae99c3c000d744ac9f0003c0a5617c000e71e006f0003e2303c7c000e33bbd3f0004500543bc000d9cddd9f000411b9b57c000fe7d0bcf0004298e5b7c0010bfe2eff0003e18ce67c000fa4fa89f00039fd05a7c0010f5ad5ff0003e98d1bfc000f976900f0003f1a36c3c0012375e7af000448224efc0011bb9673f0004412d8ffc0013509cbdf00046aea0ebc0012d07901f00049c500b3c0014a9c5f1f00059f0a7fbc001309d227f00054473f1bc00151a5ed0f000498ebaffc00133f93b3f0005902ef47c001754b598f000540e37bfc0018a303cff0005e7dafbbc00194c1840f000548241b3c00187a2412f0004f760ee3c00160e5b28f0005869cf07c001893b0f0f00060731ccbc0016be3cdff000658dce8fc00192fba8cf00064825f2fc001be1df91f0005f4d4d6be9a0003670ce6bef11d25540007a8d48bfd9aa1c80005343a29f9d99bbeaa8612b21c48495d09a59400071adfee3eaa3546e896a288c80018d44396f748fd2724b4b0891a1048c97129a000363e7e5ded116a484629612c2554288692e23a547d0001eb02412f6c88d22147895520a51453d9414848000db162fd79f470aaa22b096915744e51324c0899a484748001132075e78b4a88d91da5243a9092d2a868b3e74000a05b25d79,
0x71177d8cb8a1bb97dc78185e6e2ad6cce718b1b41b800273d6541f99a98b240182d0610c99a886ec095602eb004bcc67004f836380327979c024492ce0167006700cb028b80779c11c0452732e0290d4270170ce8380c640d5c066a622e03c71a37021170bb8141a2a1c0a96a7ae056e625702daef1b81afdba1c0f1a69ce07b81e770407e6cb82260badc118dfd0e0957b38704f7952382a377b1c15cfe10e0b232f9705ad838b82e6bc35c17392cee0be36a17064b4873834f8cadc1aaa7dce0dc8c0d706f2a9d38284b859c1d786aee0e86ce47075494338398f8adc21e7dd4e11a3c54708ddb90384bcd295c26ccfbae1420ed270a7d948385ceec5dc2f4b9eee188a67a70cdad763866f6dd1c366cba6e1dc385370ffef73b885fa8c1c511598ee15d98687014aa8ab884a5009c4a3f9a4e223af2c7169968338db01e21c7019f68e265c391715e0538b8b4758c9c8f5ce00e000a600e7579316b0c6e142c7b582cd9442c78642ce6433758c001ae7b07df000a4f4c14fc01055203a6f0051973a78fc004b2d9633f001e20815b7c003982438bf00106264a07c0039d61773f001583baa6fc000b2dac40f000304f1117c000b3b9f90f0002a6df61fc000beee922f0003124177fc000a807dfcf0002e6ccedbc000c66604af0002d684863c000b5a8e07f00032cb52dfc000b580317f0002db6f15fc000d21dccef00034d47c8fc000,
0x91b5384274c3dc244c92ee1377b4870a3ad51b838d6c4dc2d92772e0df897070d3bee3386cf408dc39273a0e22486f5715a02503888d5819c6326b9ce000c3ffe901e1fc604d184d07c8d18ca23e88d320a8352b205458c2ec790618a9ea0b49822024068210320941484106a0d41e84d0c21940d406f8e06dcde9704101dbb82194f65c127bad4e0a2600170545229382c417a9c16d698ae0b8eabe7063537438327f5bdc002b252e0da258b707b2738b83f3fc79c201f4a2e10e560e7087e260384612e2dc26a14d8e149ca6770b034dbb85e46aedc3082156e0dad0b570e0b191b8760db11c3ad3dd4e27540d1716df0d138b7d2935c555588ce33f0fad70006b6cd0c6f4e7390579ab125a44911434b293111445910a26544496525a195461d33430932d428b30240a8002c58065d151c0368760e01ef48470165549b80dd2989c0730326e03e08877022898e3811df75dc09decfae056c872702f7d0eb81b62955c0e132d4e07a1752704059003821056bdc116177ae0a1834f70575844382bcbc4dc168e764e0b53b4670015b62b83109bbdc1927120e0cf842d706a3b123837476ddc1ced2fae0eb3e3c707ce3a8b83fc1f91c210f718e10da9c5709bcd47384f0da25c286a3c0e14f4b1c70ac1d6db8590cae9c2ebaaf8e19d636070d9908f3872b22a5c2f18e32e04fe21e713fac70b876a0bc5c5db7a7ae2f37e3d71177d8cb8a,
0x1c4ac9092b224889aa264965122374248aaa424708a7223889116a244409d514c499d5304c8884ba268b2a4028bd0b21141e83907a1342e8912623c45297d1f20075164644f52a23c4ca9253ea0a24ece9c208c5356723d0391cc183e26834654e114044d11122d191d24d411a24c550c24c25260481d042084128310fa284b68850f21d4528c917a3346a8e91514ac90d005d8b1d2009b164f42ba23bce18a916d70004455827df2d4311d3d0678ea53a6283e568411145441d1d547d501402815032084148310fa1242686913a1f4508b9192344708ed2024b4aa802c458433e7c1c2281796e12199df70a11374385367581c2e8e0cce1a3794c70e4a4863800174479b6f95f1db6a44852b22049c8a112a2849889ea23892913a3e46c8a3a224b68a222342e8ad21a28690116a3d45351124968f5d0a44089da29e84923b2a4869149490ca2a2c0502a064109350620d4208490a21d43687111a244528d91d23e4809152320e08e3d7079a6ae3841f20a1c2226088e12a29b67099a5ab383955de9c2c378d0e1702aee70cc9f23b87449631c3f71096e2108658700066e11d18f08c310c4d842a9aea62a0ee8ca1d541593b550d03aa1c883221cab09445d90340c81903a094108290ca1342a8550b21b43a87d11a274528015a58b105d1c85b82f4597dc18de0a0e0caa740707335353800e9159c1e5b34ee0fa9292707d91b5384274c,
0x990d2444d88000ba7e2f5f984aa9111bb284a8124843e95d15a46ec9c24c4768ad200038a162a5f1d21a56452aa52274a9aa5d44d154064f1372404428911000385f2c47e9d18a3f4a695912e4aa91925a6d7916229251ea2245e110001f073797ee924a564948a52aa574a29551f24f45692325d453906caaa1a2bc9b91734c28ac25b4128108600049431387e1dc6b398a2ac8915174d96ba84c8726ded5034c49f50001502f656fa68d51aa28090d1822b084d2c223e97115d4bc9652fa1245687d91c4b29a534a6b4daa822734a884d33a0740881504a524289550081a408f7306a39921146e8b4e41a52ad9d54b428897a0c0902a0740e82908a174448e50004658eecea6aa52399c110320741483507a154388811422b40009a11657be9251453912256498c8ea5944c552c51a5ba5c935e4e8833148c811861d49e9752a23244a8a93b25944000a5dd3167d54969592aa2f47295d2b25848c89e2594b68b108a544929712ca0d46eaa8a62458526a094caaaaa0a4501d744a088da23680d02a7c4649110a24443e8911e273478816e66749a8000b9ced75f88d999ea68e12aa0848c8a4256486955252194548fd23a2929652d22b08d115f47696512f4b08dd1344c499533a27089116a0844b994e40e88e2a0281903a3641c855152304c68811222d4fc9cd2b24749e97531200048c6d64fe4b263f9aa3a44e9512b21c4ac9092b2,
0x4f7ef8001942e3c5e00060c0ca17800152c02a9e0005fd32d1f80015c361ebe00073a287b780015b5e945e0006671924780019ce9fe3e0227879726132bc0005fa59ddf800156d12bbe0004bf15a1f8001b5d19f9e0006500d4a78001a9dc505e00059e4dfcf8001c6d0057e0006af9d3e78001e93ae77e00060ac078f800193a3119e0005ba9346f8001eeabb51e0007fade0d7bd517000205e3993e0007ab8e34f8001ba662a5e0007d39d64f8001c5057d9e000531ece2f800257b6aa3e000968a34c78002067ff11e0006d30d05f800229b9d49e000768bc4578001fce9f65e9517acf8000efb098bf000406ec227c0012bc3ec4f0004af8c567c0010766cf0f0006138185bc001759eadcf00056a1f847c006f648ef626eb8001153ec11f0002adfdcdfc4c8c5bb2ef8001746ef3ef6ac3e21b1f77bde5415660519c0e0003ff8eb43c000c6bd5bef205389c0004f04ba9f9099bde8695900019c84b5affac1e0e8a2225e800044bdb7c79c79c1eaa9592b222896128a00023810d63eed2b2264ae95d24a444b691d000131a5686f5689d2b2344b296120a22a94d0001423e741f40aa8226e96515b45e9750aba063cd9a39ca9b5e7295d1c21449a8a622d451d1aa3d45889da3a4c2969000177ea07efac8a110854c506222c9792ea2055911fa6548c8000950330e7c84aa89525854f915a4b88392925e458519a0145990d2444d88,
0xd70a82da538561ead1c2e2172ae198d1f770bdc7a93875e0a41c4202326e2430d417117e49c3883e9e75c45287d8e0004ed7581df0a664d5a8618e99552a24c691604e9aa2049812178005feab803411a5c02d0bd8e0188169700e472fb808b6cd1c04a099ce02bb41f701959acb80e820d5c08e1ff8e049cca370292561b8160cde9c0b677a6e061764b703ac837b82305cd9c120394ae0986785704e5726b82adec71c158b178e0b39e66705dfe80382fe4885c18c1a3ae0ce0012706880e53837c429dc1c6afcee0e9b1ea707a52b0384462925c1ce46a6e120a7937098a19ab84d1aa39c281325ae161a41170bad4e138636fd45c34f8206e1b62b6870e8396338376ed41c4218c00e227c4447120d36cb86d9d385c3e3fb68e27842a471ab0efeb89899ab1c00084c8cedd067d098acb058d1d0591fe05959267471890c63af1982a05997d8589c9058984858005ab8dd81e001cdfb0cc78005fb07a37e0027c97138780012ec70d5e0004b6bbfb7800140ef405e00052dce1bf8001492ad27e0004f0d27af80013464e03e0004eff31bf8001459fa21e0005bb215678001518a1a7e000539359a78001379f9e3e000419fa8c78001660fedde0005084cb97800153757e5e0005557970780014ff9fb9e00055785ed780014a5b14be1db37f172b4309c00057de6d8f800150b9bd9e0005e57eb678001542a987e0004dd4f7ef800194,
0x4488a917a26a801b458e5202414b88001035476dfdbf989e3ce8624c0d6608db0e5980a0540c81d0620d4228690f22144689d14a2b44fd1aa0073163b47e91500478b099bde3b8594236dc0327141385f98a688c9a77cc5714598232048ee0881103a0a41884108a15430889132284568b116a3d46c8e1076db9ab83db1cbdc20feaeee11cdf717090b8eeb8529267dc2e195b2e1944ed5700057a9bed1f52a92a2f81a0b9aa0740a81d0520c41e84909a1943487911a2b4628b91820061160c920f4706d444b383a95319c1e87152e10b32cc70890d7eb848d3915c2767992e14a774170b63d8bb8669ffa5c386f3e4e1db0f8170003c9a6682fa2333604a315499caec7d36acc80b0c1906108090320a41683106a1142487d0c22243c88500228b0525ce3b829b7881c164d676e0b47ab37066c3d1382c21645c1b519b2e0dfc6837073825eb83bb950dc20a2d44e11896ba709021d0380b46e61c28f5930e158d94970bd59f3b862ccdf9c366d33ee0d84615710e0212388d45c4dc588e708e000d0cb8497e1c0639446926029b2d7585b4c19460c8090720541282105a0f420810fa0b1c08e98e4e05961a4702e9ec6b81a56949c0ecabcce07f858d704716dbb8278003dc1471d54e0b1bdc3705a274638054d351c1887914e0dd38b67070c2f9b83a0f925c1dddd5ee0eaf36970803cbeb84599e91c2525cbae13b511d70a82da538,
0x96111c4180603910f39a72b9baa03d8fdebb629c0e4a8ed13854a513a484b8aa5227e88001942bd90fa895914d45310da20e882a59558130b20005d98170bdc25755651824145755394bc9315424448000f7af91efa95df2d75351c32b889510f4ac86d54b44288000cc0f9a9f3b8390a61b4e6084d92040885912d4a8836648086113744b11000180e7c0de37460c5ce6cb89255438cac32668890c329e8af2a3c99dd754ec8ae200048228f4ff2547c65d59518f22208bd167440c912a449cd1c20002ee41b29f292fd1d1da26c93909228296512145a96d1022c4748e154b458d2aa5645a116c451d17a3874052da0b49a80010d4ea2378449ace348e9162a689012722a49693634888aba4c715414fa9350420d408330c20006154a72bf0153b751115d4551d15418aa4cd15024068190721242c89d27a1fcbf405e5bcd071944f50a24c54ed13048e87503a31552511a4d4148a420d39d6f543d90540a81904a0a41a8510d24944c911100039da1c83e7a2683aaa1d64052432b296d03a5241a226041eeaaa2c61a8a0840e82105a0e42085d0f22a4e08b52623f4000ef406d7bd2aad05d4945b03224b33c4185a0541883d0821442a86510a2845a8d91ca40400de2ca28001bc79f3efab452d51047888424645011422364891ba5c48491151654652da27689523945a11074992ba12880a0640e82906a1643486d0f2204488a917a2,
0xc25d309acc28830ac4c27230b10c2833092cc2b6302d48b0eb3059a66d1057261139c1418000c02c772f000306e455bc000b45b45cf000313aad3fc000c5d8223f000302fb88bc000c6b846cf000330fb613c000cd83d67f00033b4542fc000c37aacef00034c9b3ebc000c1cabc8f00035a2af33c000d762d7cf00033cc431bc000cc91f83f00037c098afc000db63789f00034774e07c000dd24125f0003256bc7fdfa478000d1330a2f7a81e00039414137c000dae853bf00037c7a1e7c000f06dbbef0003c40ca7bc000e651623f00039ff4cc3c2a5f8000d7dcdbcf5093e0003517bc37c00085d656ef1db33bc000888b728780021a2c169e0007c849d1f8001b6261a7e0008266b08f8001dc1c885e0008327c36f8001fe87041e0008dedc777800236401f7f6559c000841a1a6f8001b467f71e000777ce2f7bf4ef000216e6975e0009d7e6d7f8001635983be10e6a129369c0008891e6bf8002c72575be000980fc5afc154f0002b0cd0c9e000a1ee1b07ff5e7000274a7ec9e0009248c3cf86a9bce0004ceefa97db2f780010059bd3f11a37bc12517787262351659933059f00013913b17e3a46ff800179099c7f221bac1b9c59c5e000597b7f97c001b2dbcadf5ec3e0004010a04fc7f0e0f544988210000eaf9567f82b7eac8892ba5446880009eb96917bf4609412ba33451521200035b08e41f2d1e23f49a96111c41806,
0x806706c9779b83ab3b61c1d63690e0e931b070729691b8545e31dc000ee7667b7c78cc8c909283aa2c3455455124440512a54ad10264a523c0902204412829072114348d90fa23400912c1428f7ee0b2c9e1705fd51ab83316d51c1b4efc0e0e2164c70780fa23839e2d0dc1d412f2e0e7b39970a89902385d539edc1be72aae0008e6944cfe7c27ac19293a0a894b24488e34cf113c2102a0641283906a10400462c0b71caee060a13c703863f1b81f19575c14f0c9ee00336b07059bfbe382e420a9c17ca3a8e0c60b4e706b67f5b839834d9c1d70b8ee0b1c8e27074369838464322dc1cff196e0e6d17f7071c1e3b864f836dc37efd66e1d64caf710845f9b80024fca16e7aa47a8e10e21b4ac86d1ba1c4208790ca2c4948cd0e22248591b234450c9121d42a83614be8a5222c88aaa5c801dc5f301404802e4d1dc01cc118e01d50aa70104061b80aa0911c06a77aae03cd2817024770eb81580035c0b52e7ee0738680703c797cb8228db19c12d42a2e0b50254705ce3d9b82fa8b09c18ac200e0cb4ea5706a322e38390fd71c1ec62dee0e5b2507073b6673839d68f1c1cd8d92e0e6973170ada4f03860982e9c36d8872e1dcfa3270fbc7e2388a25665c4716518e00161dc277433129e0b0e9cc5e882c66202c93230f14c4c431734c76c32a900b2e10c50642cabf334c0cd26310ee0b08ccc25c30a44c26e30a28c25d309acc2,
0x8923ba422d2519cb52b228e92d55b48a88000fb7654bf8cadea89491e242478aa3a5b458130a00019baddcfe1c462df905d193fcbd1f22264a52aa5245810f22c4be80004d5fccaf93f1baea889d16a4d45211722b2975146459119a6640003217fe5bcb98cdf494bf2046aeac22b099112c45a523207fc9eade4e8e0f2359a226c0006ebbbbaf9bd1bb475972f44e1132a52ab232529253226b4dc880013808e4df90a0e5a8a0a2e4909591225a55491b2314a097d3025e4308dd15a47495506ec8bea0001463163bf14c70baebac1104a0004ec199c7ed513a2aa89f224456914f430aaf2edc190440e83907a0005ec960cdf2929cd10678ca12ab682e0a8290721542e8710001f4d15d6f76a2e948e10b22b41aaa1245453d2c25a6541302544198268426894aae0885a25c8710120841a8450ba00351626400a12c000bdb34c33eb22d3d0baa7890d947457146d69b0140681503209420859122214628a91a2304000dba52a6fe220d35069ccb44598132628892200552f19428da1261082905a0e41e84d0d22044e8b1002c8b0123446c8f50000c9c2ec7fb4b3467eea722d3d26a28b534a6831c640d1184190bad9da606815072124268550ba1a45c8b9162005d1600619634400e32c00eb2c1d246f2e0e507517000423320b4f9cea7b0d0526a891e66bb02406819052114288590ca1b43e89d17a2e4188bf64e0ca7806706c9779,
0x7a60045bcc407298446611c983d260c39815260ba1835861091835a705460660c150304bb001169396071ce434c0f7183a470590406705460848eab8c09d047a6107183aa6d905c0f59e0417040c6119036413098445823b30cb3058a61669836860e898644215609e0c628c15918474167984de7911fc004e205f98e950ef98ee0022b46a14530dc0d6609c8e9a57827431693054461921859a73507c1d1067d82ed30695e0aa0e13a0adce8a5f82743b681e14a81bec1b11864cf068462133c16e9d64f7052c6008c5d3125580418b07c000715e18a7a150f0001d820429e000771a263780015feaf95e19a68b8000e0b9698f00035c747e7df203a1a8c0007057348f8001f48430be000825d3f9f80021274be7e0006faf0cdf8001bdd0825e1df61682e0003c1041d7e1a2d0dc60003b9eda7fe027787215e7ee5726bf8000eeb1b62f000438383efc000b05981bf829fe384f4c7b9329e33b5470001b9f457de1d26c380010e8814ff8093e0004841dabbc0014f85d1ef0004ef473e3fdad38001110db81f8896e0004731f9fff92e780012338330f0002c05764fc284ddf00026afee5be3931c000a3278df780026e8ebb3e13a61786a8380017ebdbbcf000533525d3e036c5d761e8892738c96b8ece56460ba12435af00027eb57f5ec52b2000120be645e71a68c4577d550603394573bc71cfe0002269950bc99ce18923ba422d2,
0xccd2721f551d5294bc9815285595168558114baee891a0340e835082002d961943e8a115a005f1600012a18181e58264c25068d2525a4a752525ba9692d0684ca732728a7a504a08a1aaa2ca922a68a9a27888c324c899b208c80a0844ea8523554c91154cee9aaaa08a2a014088190420f428861001ecb00218b142005b96005dd60cd2dca7073db2db81f366117a4b3b692aa624c553114d4968a6a4d3dd5041a52238e2ab0db014d281103a084168490c21c4119b248e09806eb70563184382ebaab1c18607f8e0da9a2b707430cc38396e045c00065e6a517c700c4362634498aa6a40553525229aa34555455406549553458ea04549910748482152654d107a285551d1654859524829364642105a0c41c8007c5812bc921c0d1638ae082c4c9704b2d0bb82bf00b9c16846aee0bf21a1706921283836064adc1db6382e0e7045c707546d93839be209c000ef2bd997e7a8d411636a31047e889a1b4ac95105a56543d1d25948683174bc880ba78e9daac052600022c0274bb8e017ac0470123d9cb80b6c5fdc0a6247ee05f83a770330ad5381cff699c0f6b6c4e08b0024705540cc382d68235c1820058e0d0dd1e706bd306b838f7741c1d03b32e0e9685d707376773838cdb01c1c6186ce05a8371706dc55db80030ef79cea0c5c582c42842c51ba61da18a30635521647441652918854058c78651c9955263751827a60045bcc4,
0x6848be0003338d9ebc620de7004e1215d580e4700022cb4473e3163c000949a93078f5c7000961d9daa4e2f00019519035f015fc03bf54d73a13160ab303d8d98f2db8c470856eb550b11833f40a87e0e89e98e310476874adf29715239055f73a540007dab706fc56182a7ba7322b578c03ef419630688bbe7294d2ba4b4b2800046f2ed1f8ac1eb074d749459ca139922b697129a5a400031d26757c8e4c1f0355730455d2ea4d43cab0a000124b7fede36662d41268292e94ea5a0d1dd6aa9327456d30a2c69911068bcf41c6f0c43f26cd519144189a53a52179ca2c89d634c48192da6049e8045d38d7781376187371c81c600041ae1f0bc53cd4140637a22579ea564d95a2c299926a674408aaa4d4401bfadc74b4353d559d203a022828a5241659faad29d3e4501100191656478caca4854b126aa8dd22a2de8972a02d3e3cba561c8e38dc72e441126b8833f65ad34a1e75d10220541280004603d187c844f4249a6ba7a939273a9eea4a5241aa255478aaca39556d2d20f54e1302290841166556937a714e489ea6540c8b9062008916000126edd47e21c60c051692925d48492934a47ea34c45312624c4193a4e61a9a2a8caa242492892a1c452887a56490aae225a899a4164e9143482ab732088f506a104288710fa00024192de9f290694929d4945a52a989311650aa7238553d13c5541951451106a8ca020ccd2721f551,
0x2fa5043220328c0fc30214dfaa1c2004aa200295501740699821a611360518c0a530ac9fba7e800454ccd8922c00432cc595a6c0ac18372605862ae800916495a6030cc1a5354cb37740be9bf558124c1021835594a035580048b018a35281e04f8c10833af303046310721f81bf348932849813a049304b6619c639a3d1364475560778c1b6c0042a0c5f011667515c0660a079b2205f0cca8c15d60022da63f86a0480611d1a441f02b6615d60ca3075980085542ee60390bcc0d21c1458009e65ed105d1ab2b79a02ac0b99bd42706407057e60d05c0c618c442101a6cfdb646e30011df331c0cd9a54a704be609c606eb4051811831885e8283e06c8cc28d0513c1241844431d01741d2bc10098e44d1f6828ae0ab8c124314732120f82a202905103599330c1179a4740dd334c7052e71550441f0144f051262149c0f61e75429d608c34241f0572619818443f08407048a60d161293e0a34c72ac11060288325f82e731688e80b3001422350656f05647055680a1e08b0c92ac29212124bf041669513cf986849b2471836a34cc822038424c191bc1641c354f917c043317011fd0d5688c802d8bf60ab4c322c1d11cbd0dc00084ceadb78001a16c401f091f222ceb3f427000182c8821f010dc0005816432f8a51b8e000386ef077c00091e3760f6688e7a9b4446f000220127adf09d435870001bc363e5f0907d0516848be00033,
0xaea5545e97913a2c4aa423645b915d47e80501a0841c808870fe728c35690ab4a4519252405da122d09263a8a0a2a2ca0a3f75092125646e8751ca0945692d22b09312baa8c880498b13149a9a535a2d8837941082907a16432821ca69c71af310cf1aa4247482e94a3a41a5b27cea62298896a39450d11754d136a08a5251452129a54488a91aaaa80d2524c44bd115548951944995384ce87d3422074b990341082d08a002716194428012258b50001673127df88bb4a49490d14a4525933753154c450114ba9c8a626d4114f654121a0d1dd3e4528290b2114a488510244091516c28590faa66800525c98a254181a0941c84900188b0da214548015e582fe37bdc1b39740e000f2a65f2dce5a5328686ea0891a2a28c139c090220641a8490b20733ebf703ed9f238251f6b5c1608dc6e0b7564f7065ab35b83927575c11c81ace0001c2ac7a3e26268cc52624c64d526328492514d49a8a6b2668b4e4a093524998a444728bd2320844c123228a8d91f2164465042534be93519a294a0875117550905a02558910081166c456d10340a81d04a00151603598557028b63f381a74379c0f84576e09b613470537be2b82c0e0f1c1889d1ae0c8fec670714f03b83abce41c1d4c70ae0c074dd70000d03db94518760657e1878c66fb98a320592206324983ee60ef188108591f36597fe620f416a2e031df0c0f530270c2a22fa50432203,
0xb4c4253814c33482d46b78191303be2ed9b2257d83b4c3dc60338c4e0cd80b4c159684c9d20cf193b7982d431483e7ee306be639667a91e34ab3f51824036e830555a023f82f630eb0e728004dc0f4953614abe0800c5a8c2d05c2927c1719837d853acb111c7d904a0614a78d090686a4e0038d90b7182ec60d0913d51a0a9b800a271ab41407244ef03987f152459a1abb80b7a2dc3234c80144b01c0d3bc05dd1602ec5db0b4270015161780438be600035d52bf3c4b286e9c243557024128ddd09ce585ad38000d3bb147f28ea12eca931cb5960002fef3c3fc200dda13a56b1e0004b174f17dc20383a1fa3a338000b4baef107238000dd6f065f60fb00011acce31e4247ec7d14151f4055804e4b2676800791b3730430666c89ccc42a471f8000d68fcbdf10e390c49c5e0ce80015735e3ff18f3415570a44712da280c80012356b3ef5a9ae128be006e2c4eaac25a4168afa6055950000f89be75f1ea397c012c5a94b2bac9ea284001dbcebccd1abe9694e0005409341be223d44aa9d25940a8aaa2688d91624c88a7a2de8a910002b304793ead0dd21e69688e8e94d1c222a8fd14e4401045aa0a3965391054d28b6aa0003947da9fc75ccd862cf1a2a4d258694e9d22cd9d4e451d964ee9fa2028b37759954b74050221a570911c2c8fda324945212694834b494834c45a620d3dd5159aba4344e9692ca254828aea5545e979,
0xf8b08a194006f2c130fbace0b4a3b0700018eaa181f25237609d3d0969a42ad31e6a09b5474bd13844e111d4b2883a23e9711ba2c99560a80044580dc2c3dc07f9c26e052e5d7703a1db2b82036671c150d600e0bf1c107068066838002651c9ceacc4a1313660b22dcc53432a2cc9b032a54c4ce2631841654998b480c6a53131cc4db46089197536a076981ce600434cc180bd348e800be740ab182540709976407c9882d4c0c330570c0a00116e316129b00110833602a0021b066c79560208e02cc014716792602e0e1a0c65a60664d2a2c0046dcf99f3204b0cd36cc51c3a0648c2bec0de183598140348fb024981f430424cb2ac0ed1b740f042260d9183658349e7980088e9c3116411d60820c3237a0a034e6f51036411860022e061781b4c0c31835981ff308db0b7980086f191e4e881b43208cde606e8226c09360524d8aa269b3a477046c6f906088b036d8008e49e82a0c19d3f65873a80bb041065d3616a305698fa2c004660cff02a067d1644a7424981ff30a88e07e8c232c111dc1309816425c604e3085181d73073cc4a0359832ac097604d30016a82c860b82ba08bb3f5d824d348e94a20cf34043f0574621164c9ae0810c1b2d01c600248e61b85a0f8caac0b99852181e84ab40427056062507c29d6028343408ece1b0c1061c04acc88a20aa7e0023ee70c29a680e97a2f8280318809a6269be0bb4c4253814c,
0x34cf7414415368081e7c9b0194618672c0829d417501d2f441d07c311446d9da0cf113b59800a7a9c9e0438cb26c41104e9fb4347a834049a03a50bb3e41f3e7419c9ab45f3b5d9b27384133f286e10bb4252704c664d461563069e9ce46aa023383fc3228bca2d0971d01500136d3912d9cde03608b041b2d980548b0656d33a58f4444000a0a6b5af8c4ef37540124580009572ff9fc555972ed1d16689b1643f4e740006c32d47fc944222647a0bad211bcf10eba2889505a00021d92605f11a688919768e9beba8b1a0001a68daeded109cfd86448be9eca82a48e9f2a8484d27a0d5910b40005a604b37e424d2913c7d92c449192b454d147400033436a77c6ccc7f385da4a4951a524d1dc61e88f2a0a830b44991694dc88001925d46ff4485d069084966948a532868b414072474fd769484151ea36e91eeaad11d46482934747ebb49492e95a4a552914aa8093154c753912a453d66788a513b26c8b1668692d2fa3946c8050000d6b9ef7f8aca42acb5068c898a2968a5a4b547994d51a0aa64ea9aaa88aaa1c4441145556d1525511252a168b00e3162d482d08a10790395df68c073a651d06928f9869689fa222e3504771c740024580044582909214400762c00041f5cc7bca24c9824cd18eb2828b2c4328a522c5529267084913a4c41a6a4c0553b754528a2a69499557425261e88824c4d3604815000f8b000f8b08a1940,
0x15017060d01c091ca8c424520c79a60568c7216758009f5d813a44e80083649d86002a9d6061cca3cc0d5604a80ce346e95a0944124182586099044997b8c0d960021115d05360425152d6475060036d76769b084192b4cfd100115233610c80bad010b2a04930010f135650ab0d459a3a06a32c741745f4cd700113e3362e9b217182a4cad91844004634c6550f49953a0eaa0b6c00452acb9103558e320394d522c0e4186658a24d015000b1726cdb3b45826c30c89e0020950669a306445d968284e0030501a0d05667ec93a27ee8009449a2e66a8148382ca02138110324b33b46280e020cc21cf19634ce5063a8b0b5581413097386128a0a24aab4041a020b824f306c3396475d094581b8c0d06069b0298625060ee33f49703f860d0dc1107c09c9d3519faccb9b636e9922b599b22f6181273808b3775014608ab3f519cbec14b9916d9eba1094e04fce0a07a12216834241ea913cc0b798d559d1bd010eba7ec902ad015609a8d326c0d1bc21560482e0654d120382aacbd135718832c1191f642aea020e54f033864556ee85da67489fb20aa3414870568641512407044274140f0011443d05418728cd11680d33141953acad6608acc2bec75d3b45f051e6a1666e8be76830e41f0396612660d6d066c930a647d49c004d98ed9f2339428cb90bc005068c9f214af052c6e17650c3054470345f073870115c004834cf7414415,
0x1ac79626c006faa37e38dc1e0189718faab82ef3e6b3204599bec1539c005260e6f00144231fc2949c5d9068261d67ed01d02507425d827c30de3d682e9faa38c22c12e18bb9930b507014868ae7e80cf9948991e1691e3e81e74c83f4300fe2c5a23cc25d1b57402e916558637a0a0fa2ba0c87e6a8111414423c9b8457035d8226c09364c89e488451322346888030a2c93cc2bb309c11267ca4e54c81a20005d579337c1af39daa00024d0a23fcda4cdf4741a1a7f8d06a262e8086a16e321d1910a56f0001472a19de6b87ad194680bb484da4a478f3a44a3190f8badc758c0746559ca0d192690b33a5599a0bacba4698929a5845a902a6c559d00014c07aecf127311d15d694c34b476ca732c790aaa44ab02645507a744248a220640005e57b387e3a6d1d0692834a7489943653126b2d41267e932d4d8cb288cb1a03414810c60029160003adf631bf1d4690921a6948c15694c89a22c93916729455525184ba6efb044019d2c128008c584d03851c1b827ecbc1c00ffad7af8d062e499cfc658a189694d4aa3058a82058f74648198a7062c318e4e6ac2995063cc0d23507a1820c607e980160820091400225c68c31d01fc6119034182881458a320021d508448c1a21acb1a446d00dd31004ba20ea2206a5abb077425102f6605a634830246609105427033460d0628301763c9b00110cb00176888e834d8a20d015017060d01,
0xd1d05cd12423a4074e6d9a3ad2550144003458009a5802ec595500818b2920189e3f673092887299e3970a987ea63c398874627198c5663de9821e6052181d860a01818a6088981ac607d181ba60cf982b862988150609a9831060559815405719365816b304bb023460044e4c0708640c1ba302c301c2605f62c8b03c860b619d4070010a9303440dd023e60d5037580a6c004c36d0501f5304e3026581e13029b039667de6037cd1a8c0c89837411d60388dd30c0e51815180b8c0b798b748511c09d02586f96654a842214fb03166fd9001144305ce96636e832207b8c16431a82e24fb037e65d0602e813ac107984698c21b81df30ec34175816c30291e02e4df3cc0bb98564a511b5d84320788c126c0915d013607e8e0b2094cd3a4b81bf304ab3d49f03007010608ab3d79817f304b8c3a138130c8d468289eaa028820931aa1e828825d31a9b334ef025a76d061a80e1286e309b0582611e60495e09acc438c31360689e3b221261d433fcf93607e0dba939a2ec12c1bd42f1e6583053064cc720c25d40499121f882278ab3245830c30ab0e0aa0e0ba06930846f032c639e67eab4049706346654608b31247704c66293bcb90dc1579be5582d4382ade29a19862174325c19f680f30012bb3d1a59f415419619661a020792a63829139486e848b427d9ca1b83523068b0447f4347706846adc624a7e0a74c3ecc981ac79626c00,
0x982a4f81fd3248341650129c79d19558622c10c18641e8be0ce82aa588be0aa8c722c95d0340f424ef056e61931c6111c16b9c050705ee62d2dd0119c15998449842278226b82f131cabe7edb0011213112c1c81bec1190451702aa749d0b74391414d8da03a03a388333499a30cf156099ce020391a4349a12064e70011bc3767ac3426d8f32c9507d011ba8c0048dcf181a6c0907c3511cc5563cc82ab30e03d0a55a1aa0a83035183a8f826530e0353cad01c1926002a406ec0583c1039ab7983bcc299406415a67886906828fd11ce1105b471d41d051e28d011dc14198a9188e06a302427024772a64005ad4e9f0011ca350bd180e82ab035da0a280d32343751546d13c482a800b2a1d6e03508b86c32f74b5d0092963949992acf5d008596304006e2d4018458dd0fa4c00420e8b06058a2c998a1b80408b8600922c180118b0664d3405d801fcb172a8689f2201072c40196580049bcc12c3d67e9b3145a22336196a2c0d93d46686e608c193d448ea4a21200c0734b41c3110a1541740458f223e8591394428c1148434939d009116201ac8b0b8d2c4029a5b3008516678041eb361084e01062d4c1002b4b14864029d5802fe5801b45880092b1000d172319ce9d3c6419aa4d199692aa4aa44929d48496831641a7a4d4dd5545592c222289f25b47a8d11d32cc8b6a200152c2c9e1100131600016127197e76674d1d05cd1242,
0xf4505d3e54e51424028ad51b552d10644091394528af220004319c282f3d9321f0c5a482c43e310a91840a6aa08cc661f5184466323189d862e01822662f29f904e0cbe829464e4ea0c06199850490c095302e4c00ae618416a609c98011343d604f4c12630022de7ec0045a4ca16b30454d4b4c05a9dd41f0154004340e98122c0926002154613812a14041a0c0d760378d03a06eb02aa60b719c406e883204c0d636c759030260791ad4570010b6309c793608e8cc887501043ac29d001185325c04a9b36981dd3189303416e315d1adb075988aad05d0013c83e22a9ea22ca912a00319f6369b024389015606930011a936612eb0175872205a8d8a178fa0c0629b34470010b03362aa3024172b418e80de304db1564fd03c004414c18138d0518226e8b1b4998acc10918b740df1875d8332c1db68093015e6f901ce576828812200321a68089ea8ce114045822ecf91114d8a6b85182aa7cfb1e4580089719b23744211134c3110a6d82573068ce0024787ec29a60286e00249c68cadd62ec80b8c056608a81a6308cb3f740994079913207dcd53220a83a9f8225310c303c4611f63ebb3e499a20c19265e8b027e7ed07d055405da032ca99385580090b18de0aa3394585b4ced905026355fc12818669a0bac151bc14e984918b074270b4af04086b103ccd91a42f28480e97a0381a7308db3c64fd2dc16218f41f3a4982a4f81fd3,
0x88219be78a3336180e6310a32840f416596aecfd1029c612262384223a12ac004408c9a0a22083e28a316559fb4c004b50dc704b661556708ae0474c322d01a678c98bac0e69a869a022ba024cd509c08699c45f2c5d91a1382f730893e090cc230d0515d010aa6c05e6099cc52978009b89d3085d82a7b8232370b33b6989203823e3149b254b70440701660022c860ba126c095417181b2ccd460220c694c18920f922379b20380089b98307c98ce82c9aa4c41366284e34a38262b883a849de0770c2becedc68090523c005070c6730547001426313c1dd0754703a266dd077183e0ca30a46f3240700127e386143305c2110b4d73f69800865d833ce5016680c89bacd91658fb40407051c6b17616bee002246687a2a304a74148091d034033eca0a25098e00286667f82acc15a668e305aa76d1bc210424c0d068099e54a9c23d48486d000b799cfe0540c840fd8620380428b05cf901d09266c830041162144006132066e2c770081162d191da57913a568a6243400f62c688ab2201062c0b0cfc22143321d0541c5515048296d08a31541d1001144313c31b682bb1355a224345150682c9ea6d1129a2028d51e2a448a924a4ba87910c457500678b10015eaa4a43852ad0d54645ecb4151a024041a123946295955b40e9712ba5e4b48ada201aa2cd68811c20012b5303c020c5880458b29cfdd464748341450594f4505d3e54e,
0x252c72c990bcfd10b7d83a1f99227e9300113b3d054d883226f30d61a128c3d9055da0a03a2327a955024f32282e1e8be8686e8ae832274555033330a88e2491e7c88e22951149447d2e25940990c320f84a2ba0320cc9f28d19f64c88625745291322bc86d1069672d1fc4d05cfd23cb10c2174b28a5a20898590015fc321c3d51c093610e80005a959b6ff648c53402c45342c29e30288c0de3127a192e062759871c623b1310fcc4224606e98b3204a18150665411431b20671883bcc8a405405a18010dd3165a8b18d03e4c0d2302bcc12930350c0a20488c10a30214cca8c55260380c430c07c18649809e30abb13508a3d1c59822cc0641865419d01ee6150dc200a474004fa08447001de8e51aa2cf9a604a3001268b024d942a0021be6a7a89e10c800fd47700111233624d30259800955d89b0c004932c0d1680e9f2acf95020a6a5462ccb02b26b921c0cd1834d83acc1956accad09c2741a1f8fa21a9b0015e81e80c903a54887ba002251db258eb3f49a0a017664513c06299a642917c06a98475a0a0c07b9864871641ae80dd380934140f0b5505160748c8a2c29f61ae817535e8b2f6580973108822a82891aec2513c0b018441a0a0b82a200221a63396213824a644fd2dc0b29916da02022e7adb680b33c477043a621d680eb1f458222c09719c5985a0c2126268ce7ec800eb49a0acd0115d015682e80088219be78,
0x2cad0604cb00112c31c6505116105f4d420c31c60022a666f800bd437174180ee38085e0404c72338b2202a8c23ccb905c0861884a7417400459cd1892038a2ec39060280c0a5308c84320ae84a6c05660ed302c866d03d05064ce80c1332e9ba407d80acc39902ac6114608a306759228c005fb0d01061aab0a45972a00236e69f800c0458222c1505c4d93c7415260023125ca11632ab0011403363480e64a306559ab2c4d436cc596aa04933159832ac0520a0c0d768288008819a3105185ba12fb416580c7310809d61eaa0a23809c32aeb0847f416d8008c019b0d6d9faec2107c08819164d1d064185b216f3116182a2c2c41a2ba0a2b9da0c0f71b77981a3b81ca312ab0541703527015054d81b03228a5a0d0550d5501562299e0424caa4b824131c81e0ae30449f0011923261413060eab0852f00112d3561a81123c11d4243f02aa625f61e86e44833e71a2a0010ce350174652dc9915c14e9884ef43476800451cc774050f031e62d361eab0e69932238009ad9b33b5d700121131bc2d3602ab254981a1b8009ba1cae064cd92a229b42428819107407264583a2b8009089bb0f5f7029c61106ec2d063ae82b22a830f53702566f9f61ee86a6c3d0322381ba809341798009c6193e10a2e0725b863b8cabf81eb3188b0e7d84a8b800a891cbe06d4c326c550bc196682c341659628cc9768088009fc989e80aee00252c72c99,
0xd9682cb3e49812730687e0024da6d38009189b6e7ca8008a198842cb812134c84e109ae06e8c9a2f83233a022c08d9ec45f414da0aac0501c0ba992443d69c0043b8c481968088e70b3405d963206a8d238c2125c7511c1139bd518242334c4e00210466da921d01f60c83e002222653a026ba0aa0748cba0d050610c87a8381bd38088824c312fc0d502c2625564480950464650bb0c21b622f33e4270012ed321c2d4676b33d48f03146298612a82a1f84267821f396a37c40707642553c004d2ce67037275915c35d67492e0300c6237852339facd014600238e66c358dc0043c0f53d11c1d1bd1113c00528cea700115b39624bb437986217a038d09b600244475bab20012093f626ab00371722e888203a02638da50400253e71ba032809b40749127a039c60d0488d1f225594223a12134aca8aa51440e19f85473959952288f340418ea3c4ae8ed2c2210979900012834d367b6b9890c058a2385862e66754a726493988f98c438861dc984c06464e4817c60055a282a0c0ee30022150823cc22a043cc08530e93020262910249809130370c0df310481885d80ac30acb22447e4238c04c1b56d8008a5980e83042cc0aa448b055182b204c80b730538c23200345d087d81ba046cc23cc05f9864580088618ce0318c1a1f80bc3002b1d2b418c38c00455ce982b2c41d2c740a21824e611862bb0119c007d30c1d0d22cad0604cb0,
0x9619b6e64eb025663b6607862a781af352ab7a5d86b4c3d11c0919c0047b8dd84b07816d3148b0d49a03a1a8ee7e86e07e0c224d57426596a078179384833f40f1d4585aecf910012ed3d0641f31c598622d05d67ec8523f800a6b988e04b0e0023dc63388283a038c147984a990e2684e648be589b1a551d032c3348be8089e4693e2cc9ea2002b0e69799a5f8004e4093a7381628c81621cc311b6989f70594a07ab2868e65642081b463f47cbe44474d09810330c09d31a84244c9f1027cc22ec061982447b45c903e4c0d5302fcc0a2c065981fa61190118605260ac3001a28b046581b20500c0f8313b0151350c86e0029950ae189e02d8c12ac09f1854d80a930ea8326c0069162dd39659ba0540230c626c0d1055419d60244c00866985e08d3018460779846194a01e065d060c9b0015282e040cd52cc05260e83e0021fe7228882a578549841f0c40f0011a833f518224c21166cd3001409ee002e5108545d50017e95e03acc0fe300221060c2150347f0341a0225c8818a332fb294670010a9b3c643150c44e90fcbd13e4587e8365015047184a4c15660ec9522c0043accf71a4d819c30022886a18a3e00265667ec82a2b942cc005328796228085951d6409b98755862cc258610932d5d9aa01a263d660c82e60ab067501a60518c2482543067cc5dd125983a1b80b8312b33f4bf021062927c2478213a0aac5d9682cb3e49,
0x1527d4d00686e7db9021caee0c4b926095984b662a79312171868464b42e23104599010490c09e302b4c0086a183012e605b19c90308c0af30aa80863108218d90404c0c930ca832a0358c0c23020ccb30c07798154606718a61813530390c0bac07f182306196610ad182ca60409882c0d6b6c004624c87011e651460500c2a2b80089f1e33341f015a642433214ab04498522c004324b80cb32ccb014263503c0d01c0919821060590441700115a3160c96e00228868d0127c0047a4c85900114e30fc79e6002f9767ebb4064a952961817630508c12ac19260886e002bd23d052606e8ee8c4415165a89f3a048b3f48283396405d3c4180089c1a6e0360c1a4d054670c302e860d23c79b60610c008ce1ace0490c008a71ab0a4183ba2692e0398c420c4506088a0aa4aeb026c60502a2c250650ea02417505c602ab037a61d39c0c19a971a0a0c094988618209300222a673a0a2c116678c992a03b0c43a3080e80a993a0558d232d05566e88e08b4da2a00250c6f7821438a90e7ce82a4f81ef32898e82c30011e239104581a6c358642a30849f053e63d4dd0103c12619041f0e4971d5476453cf98832c9dd68483e077cd7243819d3308b0d417084c7041c611862381a0f9eaa0a8b1a40705146cd861a83e129b024cf01a661ae62c3909c39f67e89e80c81d330ca87a3b9eb6c211d20c004a4cf5716fcf9866688009619b6e64eb,
0x67b4f48d9002fd8603ecc008401e32e4105d1817a60940e7306b301be60941a54370136695160474c0bc30abb001ba87e0328c0087c189e1288febd40f124980b430021907acf9a6028cc1603048cc0b0c0043dcc97026a60043bcc370665813132f206098c427022460ac18242f047d8134303d4c9a7f8ea8441a02239b2ac0ab1a04970286705260448c0a8d01504407125184ba054cc3201fa61d760acb4041f032670190246701ba6dd01c6df600228e66f9fa4c0d798147edb037260d4dc0c69837a609818b4f7029460d50346f0854f103c0045ccc270b4439160ee31f6582203373f111c1d03d01c60670c824c15668083e0028d0388e58c267992ac0a418c4ff406d809b30f130bcfd35c0e198400611a6228ae031cf7322cab4154f0011d03260eeb14540db63e84e08d8c736c29c60cfb0179800949193e0693e1ca240693812276d33f458008af9810262381a2c2531c10e98a44f0445012fc0e898e53743519e26c004954c2f4144f0443f00129738620bbe0023da6a15837bc0e618a09831c698322c71a60297e08ccc5abba034c168184da641f680a3074df414268b00128d390711cb095d7051e64d63d09d60022cc720c8de0680dc67c9b3b437001110317f4423e70f8ea8c1251ac40f0d4af405da1a1f8268380ace0029e473b81b7308ade86e3416d8589021d30241f444574042f3e400271a673a13ac1527d4d0068,
0x21d0603a038c0043ecc5f064580cf30284c0b0c8d1639207c1827581913028cdc2078634c081981726695cb2c04b9821a6090dc04a185099ae829b02446e910441707743510741f02fc60d90346f032a70501a630774c008859cb0a64a92fc0ad9854d822a0ad341458168314a84aac1125c67450cc9823cc151dc0cb9a456f01567051017e63d0662eb045d9923b815034c84e16e8420b9eb6c2646dcc7f0e64190fc004274c0c83761e83e06db1e5d92b206c8e0a2f8224c0f718a4af02c666913c213bc0fc99843705518da4381e332ebde448004788ccf404d9f2078008ab1f30b4188b220e308419fa2780a636ab301567890618e30940f3d747111c1189bc540651af40f0d4273d484fb4349820730ca9e0828cba9f81c130a8ae0a8fe7e8a0b0c45d001325387c0fa18e5d82aa54ab3f4cf001290325d01768290e1ec8008fd1e30345832375173e6581dc31aabe46c96aac611600214062c350620c531618f306442510952f01540949f0543d3fc116680d33f64add01ba61d904640de60edb1d5501a680f3001138315b4174240f3042f2745962ec0046bce582a6c450822b95bac89f600222e622f2301c9d75c0c39ef45f1a440d260e97e74cb0011563108d9d0e0620c340c37134288896bc000188aad89eb2c627df311c4c459913a981946354324356640ba3033cc0c730308c0d431c205f9829023cca6815a67b4f48d900,
0xa138008d39eb064f701d26f9d61088f2078320b80c334880e00213872d013618ab3f48287e03ccdba04558d213a021f80c236ca882479eba00217862385a5f813830695e16221d3f55842179c2278eb1874004240d421870c21162e9ce33211c6cc4109d01d274570011e3365cadd011a627064c35160897e5ce300108e33c20d051616830141a0a6b9bba0021c26cdf51fd051ea1782a8c0040ac8b1050183e1a9fe0022c06f7800cc59b3a2c0947d0146848301e27b5e60c99e84d30d9e6830c5984b4c0906828ee049b0011e53a604d30f4455162ebb0549f0010b63042cf43119c191fca15600221c6a1393066e8495405b71350bd317c09f67e9012646fb0011493360953d0a4d8f3a0691e0a89e002e9160ed3d61088332d0523c311624a3024862a860c15940698c2b78009bd9cde00279272b8009e598ae14b1e0024fa7ed01d035589a17892ecf93604b3164187b20022de722cb3035d83a23813a2a832443700134d32628c0e5eb323440b998851f4164050bd09860000b331bfdf1ea3128b817a3e330720c40b30214c4134605b19cd029ccf2814060910ed02b4c00874993025404f98120647412405980a730258c828c06518254004628c1926100512ac09260214c0ae337301d019060d862c2051996902ecc08b33fa0751836411360021a461384a8c0809818461500a03022cc224f88e86497019c6ed460021d0603a038,
0x4460f1813ccfd260a82e05b4c5221c930745702d66fd4fc0f9181ae614663b82a0447702e261126c3811f3809fe82bb0011cf33622a1e64cb0011173d04c9fb074df001138305c19868285e808b046460d09ac4372675091013063066c792aa05f4c8b8c4166809fe0518c274e170011e6319c3143c119184d26414fc053188f1a1e7e8ce079cc5a8b80095d9c2e0022fc622467067d8834d097606a0e1bcd090259352e80aec311640a2e0023c860a11d30359f00135e39bc04618c4b7404af03fc70165c71260784c364daf4243701c0620c78c4983c0539c07183a13a020cb91406479422139f20d010fced53b550d100013d665e17b1e18cb86252f307c0c49510582c864db19063986dd464869910e9b0011ebb0186605e18128600412ec27c8564200826425661b23d4de82659420c446038c04a98f5069326798f68645882c746f0915887e037cca28442f02104e9e20c0063a4b800f775a020380a4302e8095308c87a8c09298110701760498caa9d6501e60a80e0022f263b8430c20084b1a8228d5842a4e8de00211a72cc513c4583a17810a38085e12bb01a660d07c0509f240f16447022a61d0dc04e9d345a03a04b340658432c0779b06d80089b9e81bcc0d0fc6543bcc7d46002699068183e000e2c4f00118536608e81a2069b3f4671357c8b217585a2f9f3a00226c61046f2f6d8420c0501b56d86a0f84a138008d39e,
0x2612e32a40f0011e43360885e0695e00218c7ac19d027da020785c8ab9c9220f83321093e0022bc60c3901c2d29d050604f8e02ec11b67088e0033d160903c64cb32747f244d814e380bb2b498326c1125c0078a2e8a33f544d19c5d1652a3426990aa0023f868c215fc004214c0d5303d01061e905360e95e0758c626c1da63288e00226a69b9f22b82413053cc8aa6893074d73d41822a5893039062d0bc3141c6243d0e5c115aad0143cdd067aab016661d2607872a24e8234c4d9036d892ed09360024149ce107cfd267aa80085e1c8520c11c61c80dd608ca123f8008ac981d460f81ba0a96e16e302a27398dd1d103247856626884b2c194606a9e0504c43a18883b20ab30e640d55c04a9e3558622784a83a0ba0554e1a0f8120cc5903a66251bc41f688e8000693175dfc358c4970640b9e8280c58d02c0d415465340ce302c4c08033c30106020cc8a8190605598a514a05599a50334c0d3302d4c40810060566025cc1b0c0481812060661814e621761226540ad3035cc0a6c05e981ea6079982741dd6203011eacc67408c30881e2fa0d260554c1a038132c0af9811060841825a609d60021b067780b4305e8c1713068b027d823ac77602ac00437ce9a0233811430a9b3359a024c0cb98200611960c83e0560c2bec09f602e302027015604b8c1247811d37e86e0574e02578176308fb067981cb305ece0b4c004460f1813c,
0xae0528e0a0f80084d198e46931a7180085e9a82b0d870010ff313cc12bc004638daf0011e83d127d8227781c437a8b02b66e91406181d432eb5e0798c0aa3ecb32a45a03ec09e602ca038c10898856f164d80086c9a8294c4702543123cc10666e811e380bb00123e315c3116129ee0688c0a405da024f80092b9c3135a70011d6306809ee4edb3e4588e8d21d30d658229b817830bb3c60ebce00236274c1101c1d51c05b18d4590a206e8322c3155c00432cc07404184aaba3a02f6651c616afe0024d468c11061cab0748f3e4190a1ba12035e771a1c0e69b04274154f49640004b8e7767e90a650398fe260c780605218349409e39007620c20a230288be9ad028b0b4a05f98afaa0943022cc00ed407001096301c0599a802318610ab011462911157c880de302fcc0a1f800844419d0410c88d6c042f1795e87e00212860ba02ac0631818860491827184a906b3001ec8ce068b1b9002d986669b325400443ccdf035149b001508be80930017083040198e002891fb4c0441854170246605918b437030260d39c06318c498734c099680c301207753fc0bc98469832a0689e0022c468f8008b45719427020c629362e9ae0258df263800b85414a7cc611b3ccf9f600222274c1515d057676a80086098b22678138c494720646e89f2280a3144af017861d160a9b084570252600450cc439f60685e34e300113530bc892612e32a40f,
0x4414e47903c0d23ced060200dfb0d0113f4170010bf30dc3156068be00214460c0986809fe0214c4a0c1f044d70d40021466a0f631175870011333b61ea5e00215a72100367c0d118e540d4bc0047b8c3f024ef038c600436cc1714517001f2e33e46f4143f00112f3d68089da2c2d43c00468ce1703cc7119085bf033460d0fc0044c8c18322ca15bce9160614c2e0fd9128c0d47c0045f0d19528c0d50a41a8fe8280e0580c5a6c7929d0117c0045e4e18126d015115271f4d80084c19307d1c8729f94a2c19e602fcc0a0f842739facc05d185b9cfe0021366a12b30e69a0a139e28c2d52f599d2cc0ad984698320f98a3fa023e44000143e6737e18e60cea662699869060939eb62055988020d509b255060725254ed102234aa8c05198c580e848ab320071a0780b8300219660f888c074098611640a23002dd36589b001ec89e0250da20b800d245f0ae20531834d8c092d46bb037580ee303cce03a0268c320f843a003c527c08219b5049b01ca65590249f019060869812e60042e4f1a022c1501c0a2981b66dd500111c339c00449ccf702cc64527c0042220c438608930545701d0609460491e02a4c9b2cfd21c0501824170244290bc11101267a547c004c29b8008a61aae0554c0b0c09d0549700115f3860c886aa08a302417036180087b99b0b40733419fa27800892987e1080e80e30010b83560483e7e8ae0528e0a0f,
0x5f03106004534d970010c33668081e10a340407021a61d53c0801845d9fa0d01504698223380086018de0a8be00216e6b780fa380abe070cca6c05501d084773847eab02ee61de608e323417001c4e8318cff3e41f028e61515d0521c0047d0ddf03746004344ddf2640021da6038e221aa5e0514cc29781ab318ab04645d13d015600212e6282ea025fa022b815730ae8436c7994042f3b740f51bf7400450cd585a539d2ed0903c004634d5952a06bce0021d66cc217682d3094473d4270208611f606a84a6c7902bcd050dcd19602dcfa20f83a0d0523cf9f60021d076c1d0baaf953ec00431cd5f42559f20ba3a00b6c69d7751350e39ab2d8c3d4311c39813a7a7c96d136557510a4449a10037550251a40112a800b16d86c8f51627991c52f20050aec0043a0f85e8011881e28a0d960039113c04b983740499824270745800c074005cb0c05119850026d14059833ac334120b809f3588ee002d127c0040a0fa020c006020f848a45982202741db637a05f9a846f08d8083e002dd3dc005327f800f245a02ad018612db01d860609bf518008e698120c119610830c640d501540042a0c211662eb01441505c0043a8c192a6780e83489ae7e93029060042bce581a6780b630886e8082e002e906c890105cf1e604bb0018e8be44ea034c5956037cc1a7b8008791ade00212c74c09268096e0020d0674d981b2c0d29c004414e4790,
0x30c89e8087e21301560c82d03d0156003a11fc2150242700116f3034d9f20b544d161a86e002d90344f4814dc06898e598138c1dd4046f0010ab3360ca5e0031590429ade00299504718b405470011ca8c25b8e38c0044d0c27154470c499c20c79000875da029380b430a85e78c32e7980094418568d186a0780a4c051dc0a51a374955084a74043f023e63d50440705442d35c0b91c06d8225b9c3a003859680f30a51a0a538008b418264f41b066c255dc0042a8dd83a2088832280a8e76930010c1301c2911c8120a178124314cb0d4583a838123348b30b6411a6029ce7ce80086e189e06e82220e84e30a8320f81bd3288ce1c97e70c80091f1ade2081e0022c26cc29561c8ee8483e0036513c5990e47f3e7d8009321c8628c1971c0043e4c2710541517cad1678c3355182c888188230782e4aa973b309936a622123909398cd5284828a2a005aa1110234c8288b22809ad16044018082008d458eaec6a41acc7842bec0042a4c1f0950fa0042b0c37012a6450bc05f18128605198a64005e20380085f992e21a0042e0c971092eb01660200e020c004210c9f0012a8e18630f34040830125c134148549f01bc615f6032cc00b942701ac60431c045800b44271043701d4606118214611c60a85e00301d3155a038c1d102da6004244c980a6c1993a47f02e060d2bc06d98b4df019061147c005dba0eb37610cb0245f031060045,
0xe70014898e03f4c08a30adb056d8126c04518a4171b50e94e7eab0010d230608bb036983bac04b1c041811630c9b084cf0d938eb4047700110835680a3054b70270609d0010ec36606c83a0cc929c004468d67026c6334204f42176809be2fa0919d015600295e61680e8088e03b8c4220689f29f800855998d4dccd76002c941cfda60280c00d5441fa6acb57610c8524b8524c096987498e28c2905c491680fb00113b3322e380a3312830a4073c482c9c2cca9660730c9a878008b7180e06a30c4ff00119a30daf38008b29eb2a2369872a3800881181e809fe569b12d8084e8295e33b4916094371ca910166669b60cc87a8c1da6468ee29228e70c2509c45b67a91e0024107138114316a8420383a1b9ab6d09a611213c7a4093234183bcd0543c0043e4f4b112aa0a84e7c92e1adb039a67107c2549ca5260002bd0c99ef179390b898dd22d0c84a31080c48c82fce46117045eca020b40ba18a6a45793ba15d600281e6242004eaac2008e7584017484e0021501c200bc45844847583a00128cb001a68ae027cc00a94173f558401ce8b0244f0010df325c74436bf540489814a6098632a324124c04d199d00301d406182a1f80084c99be0314c2a1b800be40f04541dd62ea15f608cb080389060e99e0031931d01360021d90d7d852278228f42f0ed088ee02e4e028c7550442f0014e97e80cb0010d830528b80cc30c89e8087e,
0x55a026c00442ac216613d5fb6c04419491ca2e4126c007fa3f80ac33a209d631a00542438ca85499832c0579816665907c2196023cdb323faddc67881e02c0c08030234c08731697e02ecc0993030cc0a030468c122b83b4c0042b4c270751a020465808932485e3f21911d019018262d35c00441cd47013860935c07698b4182a6cd525c08d1c04a70018089fa0381b21282e82e80086f18b7e64192dc0d960410c7aa1098e0244e024f80089d1bb365585a044a7030a6252dc0669846d9facc06c9b55a70016e830621b3054986a0c3952b48f0010aa337cf54676d3024267b4223f414bb4142f02c261105d011fc395600231906c9bb3a49a020c11906412c85a5781153908ee7e89e80b30011433b604a3104ff010470d1614e85b280ab084d73f45815a32481e2a97e8083030662d45c00434cd5bd5680b1e00213a60c1686e394220734c42878d20012263e616b5e00219e7a0c43163eeb064439567097e0022d061782aa78008af194e08fb3e40702dc70527c0002a1ece0be38660d91c6194989ba6d3917e55493ba59458875002f92638a9116002551174584ed1324224c0041213910e800b1718e89e90208c46810a6645a26c7340087d18ee002e503d0136002755404271a900209a60021193c745146026cc223780a7308cb011c60917d01901a060d27c007e25f800cd4cf08218c5acc59f6002190667800e04e70014898e0,
0xd3265497e508be3e2bd1bcbd37c004264d582a272932655f001b8c842cc411a66c2d67c0044d4f1a03ec1139c05a19351f1e486a8163c86d385c9a9210d45d91b21889e62c910f2aae8a92a0813100482a2223e400ad65800b9442d88011ac30cd0029d065004260c2713126a119600219e6048b18512e800834370010abb001809b025980c230300c9cae59808a30244c548f5180b3302d4c0803002f901c05d9825581aec0054a6b8e8817e606018140f199809012dc0042e0c0f404d9bbcc08419095a8ce6e8b01a47010dc0691c0407034270210609a980114e345c15501e863d4dc005620b823a0c8b4043702006091107983a2780087f191e088b2f40f02a065d042a7800879982e6897e0020950419d3184df0ad0881e808ae0268e028c2d17c004248c7f254174159800ff5a70010b130622bb2e4e73a418008c2187e1680933c007624c19e61f540d3fc69960022d462c9192c5470010d3373c0779855183327e8a0a3780ad3de81e0cdb3e4af00170ca42aced57c004604f1833a10830544253bc004220d4ad9294d8236c1d33c004378d411a6acd163c0043d0e4700114b3021cc5f0b440d5194df001224307c05f6049ae0021de62c17e64d01667a930153f00123c389c004924e3704dd8fb0719f3d0ae1810c723e330c58c413072ec832b45eabc205d001529b19d002d5909aa0d065004224d200bf6582cab55a026c0044,
0xbf3a60c8b266188a4380087219301537029462d33c675faa0034de610a3054573a558008c09830240f044cf011a771461880e0cc33744700182830159a03a78ab0549f01a26005b22cbd860ca9e002ad107f9934057f0f10a2375c004510f18828ba02ac7a5e24c0946069310640931d09d00168c30d458628f993a002c910889bde002152bc6936003a5a6428de8094e3da1d10a4673c4cf3b440d5ed499d6b8ca3430c5cc43e6621e830328c328be22fa8b18742d536446bd452009649800c642f0411289e3210db09180c87a8011281e00210a6278008f7469860026907c00421cc97001268b12d06db0017cb3036180085417027476400a541c252400bf5425062a80a307504fb0552884e1c22517c006920f82203800b347ea864c0558008609a1e003dd09c050dc5844a2c0d0fc506024c192bc05b18a540d1094d80b8c043980140d30449f07d00211267699e0032d17c2150342f017060d107497001048314744103d019680fb0017ea3044373d5d9db6c0046aac2a30144597610930542740498008f49f001d083e0298e00211a6cb8f892498ba0383b2d01e600219a6af922a002d95506981a83800924d7001193371c00425cf580aac5d15cc9a6003d501c3531cbd360022b27acf9661083141c09b98b4e741540078320e4307c613fc004fa0c14c62c1545d01e600211e6156421360ce9ea639f28ce9d0010dd3265497e50,
0x544738698a8836182a2b800b2499eacc05d6003c56604a90a4780cb3002c510b61a03a0a9b404070190600603cc0d1fc004204c9833ec21363af3001129b054af3b44094720f84aa0484e002cd90b4170446f0128621260ce3025d80a3314a82a77800e64070844f015d87e83458da06643121c0a59824582a2f800e7498722b89b2c09867e88009051952ec2103c9915c08e186458226780b8312e822a18ab2265963ec0043e8c5740742d1dc659011e6f51660fb32446523c5b4cb8c110dced1680cb0010ae32bc111dc264da2b6c8b38c0d5094f700186cb728c090620c4d5602ea020c0525cc5500168e86a8c150dcd9c6002234607822cc0d27cf150011bf381c0043e4d595b60880e0496e26a3d1bd0527c0063b20b5305c95d1750f037f8a61781c30628c355350c898a5a20a9300301508028196af21f44015a8a40110e3080229d00148895bd00291c60626943223820a655800b26586ec0598e4834270016883e00215161007e20b8532c71409a300215a78ca5e62ea411bc2e4008f40700108a324698324cd94622b019013c621f600217a6678f885427013e60040bac6455a2b8f09790297e2c24d767e8be048301186352604fb054d81a8c004d22f993ec0439814860913c7b4628f809331c83e368de0022566228b405d80dd31a8b4049f0144701760288c2bcd011fc00432210aa022796a0c08818a5570010bf3a60c8b2,
0xb29ae6a8ce002fd661afb054a74145a12001fc830a44f3c49742400211c6208ae829059654c856c0437414470000547ca9c7c26411664647ea8021d0a493d2eaad295d10044aad2ee8511aa2868014ea8f280104b30802f586002c5f60200c5e9b50030113c005ca238f08cd25a0059bec5e422cc764e89241f0b908eb0469800826d808933091e002655680ab1f120bb016665c413cc2d0bc584008141f2b6592a2c15602438328c604125b8120c6845a33a030c05899f6980084b197e44b301406e10dc1114043f1a9028b214af0f97ea33e45809d300214e61046f3a41f001090316168ae4286e00281d044195a7b8008a09ace0310c6a0ba030c006d21a744d21d0103c0043e0d8f00158e8364d8700176e8120b9f247800880990e0894e6680042fced85a97800b064b563c5447203a027b800eb5da024b982ace9760030990442f084573d46a8b3b4980f831493e8093026a60d7618d34050701f86256fc05e9c04470010cf3517459fa2b87b4ce50bc004718df70019a8307c9cb37567000094d83bf791418b78c4868727a935a412254e44b11284eb0c1c4cc8255a40140eb080225900120e30802a511c24885427011e60505c047189422009f41f0ed1005d2ccc9b60025525c5242a2069300180e80e43002f10680c300120b30990268c9c88741105d01918904fb0641f0010893168457034580acc644825783a8544738698a8,
0xf3001a485e12f30a427d29c005ea6f8b48643f0e69800874573f40cf30010a9b3240f012860d1dc2240a4c259680a809130338c008b5074074007caaf800847187e128ee0030121d0108c84518421b9e36c0040a1b842a7ef340758008971b0e002291fd010fc004408c182a0b89a3b80089b986e0892e04fcc008729a31f52f0014288338d970014e811664f9122f80084f9b6e00212672ced460e83d17c8dd600213a76c11061a82e7089e00211e76d014bc004254c1a5bac559094ff001dca823cc0705527015266147d092120011a2381c13029e8dc250c58b74c428c6131182e862aeab1a384b4aab2200865180a5339a19460200c00a04994010cab1210030146003016610a2d0880289567e9300114bb026d8009545015044070610d239d11d26a30c12e2004821b800c079800b84270019691e2325860233846c05180085b194e00231b61d2c10bc0056a4b800864b70140604a19f10021da60250ce4824270010c23660abb044d8220b8e88169832ac050fc7140085119ee08830fd78fb00108e3407da02ec745ba67808b3108ce00251a6349ce21a0042ba8084e00214c6a78c4c0619abec2c4430d970010dd331c0909c05099fd2ad3034bf00112a3084f7414980087d9b6e002f901c590606ab0145f41456a80083419da024e73e7d8e0bd7d892094f7001fc833344f0849f01746f591174f56612ab0949f001b29ae6a8ce0,
0x295e80e87ec065a02ec00443cd7f001748ae00217e6cf800f959f3d4d8e8a44a7407580bc326b32f4970011293d604a2e0278c244db7001d0a2e82c3314580082ef238a5186de611d9c84f4c43116b54992122083310832803015629254412ec0519801f8db00180c800a5718968a113254011c83e16a4645c8013ce30564fd500114e800b24003011600211d6003dd19c3e44010a86e14cb14d0521a5fa1f8ba8864210600214c66780983148300154e800834b7091b0150942f0124635960530113c0070a83800ea740935c007527b8008f4ff129068ae048848929809ae808005c205750115d01d60021c86a38ccc040700136cb1448f1f134a84ba088ee00213e6078125f8728c4f7404d809830c882aac1d3dc004258c1ac2af80aa330e8ca5f8008944f405da0225efb0d1109be002e553059f0018ecbe24784237800db418236c393bc004510dc71e576a34040f034870010ea820cc5a028f942cc00424ce41510b658b24c11a67c88e0200c8220c8b1049f0379913a0022a666c256bc005ca19499ebed01b66c930008f6ca76ee3166c810e72a68b720419a8200ca0812e61d362fa200844186ea80301b60022d05c004f3a00225d001c485e00255f628a58448d122602138c68e12093074070751324340a4c22543208e800b34b701606264e68671800955d9aa0788aa1083095808b0b980881a43800877455061cf3001a485e1,
0xf377980ec0641501d0127c006f2abcaae4e88fb20021506c7a0a0c0069acb800f651a020f8f25b8008729eb19546905ced15c624226fa020f9baa0002f722e19072251312e54013881955d137a526026c5045155354c089e2005fa12d0e9312d002e1562320045a200249103d2e22c400ae64004126c200a5498094322301f639a050980104bb2d4d848d0c80e22a74582378ce81966006030c304569d102a4c0a5304fb0551812a12d30010a882a639fb22a22513c004388c2704457016a62740098645d23ce1560304c0a030890e0022d0dd011167501d62a24111d01d020c609f60a89e1523551c04999b45701146a146809de003b159c005ca2d0109c2525c4d54aa80a83a63840152e82dcd8f0016689e002fd3628b0117d05000ae598aacc2de68085e0030133d05e600259e662e8271e4fcb8879872062cc528aa08a3165408130e9b1ad1174b281326194632c5e4408bf26e44c89aa00512cc004324c005ca1781e87980ab1650ce30013ed3055d9561003013600209d0f40f0e9002d910e13489e13f562ec1901c366028c29c60258c008443f0016c81e5ec30010a8be00241e67c9b09748986002a51bc69360268cca894871e52022d0dc5da67093025808b011c62f43b4c005d2378ac8a40f011064576788be0224c520c3933c005022fa021b8088326a30e55822238b8aa6d82280111d35fc4240a937aeb1953295e80e87ec,
0x3ecf913c000122fdfbdf9d06091330a200914584136600553200321f60c221400b5540054217808c33ba684008e598faac21260025551210687e10048a2c2506002bd19c0053acc1103887d3b200482478c083542511c2346ba6483e109423ec68482874170c9302005b25789a8011c83e78bb2340021da60030101c0045acc5927c624332ce966002d9260a930b46f16106fb404370a90483e7e830010cc85a27a03ec004faac1d23c0d8600221c64a89e1fa7105c099680ab0fd28a8920cc5961889e003a11606a5e3d22946069de003bd49d010600365d1347f3d40f04d0ff367c004324ce1a6002990fd0113cf136002e186168b3a4985a4b91b202f4ddaa003d9360ca8e002cd55c3a4304f9823ac1521c004f2439fb2d05104d07478714a3d2148caaea26e9891ca2008e442098323229e9691004a30c5f400bf418c08a90abb04415f54012ca3001809300166fb16d33225965e9315108a0060218d0030103ccd461d234593cc3947289a2e103c0044b0ce50612eb0130625c801809ae0210c0085f1a2e002c50bc15761ca306740041acc51a60ccb0011887e06832f5d80096745911c95f606a8d2941669b2e7d8b0894df14d6093405997a6c1519c00602078520b9ca20025500aac45d612cb1a618c68841a026780ba31a98e0438c008945515044984b0c3d27c006024ba026c00423cd670010a735bc0042c4d2f377980ec06,
0xb6459fb6c004dadf80020aa5383419a20b755518aa009049808435004dbec00422acc506136456110043b231a1e4ea9854675dba0827d66500432280bb001da94e0020d960cc300148930247f0014a97e9264e68344200c644f186d84012483094370017290e0023d0dc95c600211560ac80aa3685e00249768095e00225d6808be0284c5acc4917c004388d27001628b3d7d84680160b317407001408b175d9f28c0d1bc00422ac9d90849832ccf1c60021e672c09060a94e002e9267ac8008459db12658aa43800975da030c7d2fc0067a0ba0223099e003452fcd507c08099458700154834a4470c4273641a02ac19602b3800af6da032d05900264d6671ac8710d42a06ad41222211618a2b281006004248e585c95005d225294d281146005026c3741ebe698c0801749b1e4170010abb00130a8a487d08a3001088304498a30d2008a4970014285e2322008440f0802188663800884bf00118eb134411a606930b929af111c15400a159a032068ee10048207a0220025503c6117c2b432338008140ec320518fbcc6b408730a93e0023d137527001989be80a300142933b4470010e91e8083e002d912041f001129b1c7439860ca902078dc85542929c004430d5f0017ad329558238d019600301b60e93404183a2b80088a9b3e0022903c2d9104673955800f0759323785b2d01500168a32355f00109436dc007f227a03ecf913c00,
0x180831b4d800bf50709d80fb3e54004b3ec15b6002354fc0067b8c1935c1c4922ced03cad0600251d2d4bf3d6180873048ad26068ae04a8559c006824c6186809be021cc6abb85195086e208ee002554dcfd2680e8003887438f99885c4c9a32accab82394589e1d0469a8210c8c8b418009f4d89c9042f045569400a041c80e0027d0dc25400874184990294c00b55d9a2178008c49f28020d361474f2211d4424f81aa6598148b3269400bd4e70e10cbb3b541146153010bc0058b2029be0024590649f38658008c41700108e351c004374d4f09d7e85e80b300116c31e4bf00122c8a227a03a0023d17d0126003018680e8ba53800894171d4d95a6c005db8c2121c734322781b0c5a4ba7ba03ac005c24c953bc004a217a0253800ce5181aa78d20c2f60243a0a0010f142709d39654cc896b298c8a204098013a931ad262f966104698f15004da0b8008740f17d70c31b5028cc5289d25140a83152005a34c49260aa200c044007525b8a49551680e0024913c3d260023931c200a447f0dd002f51dd01461ba0060327acb0013e91e04c30017080e002392fc1d26002250bd0110a9002d109cf905c1e43aa0e8ae0025149c3841b4c2127c004b32c11d084370016cc9122f800a57183a2cf123c2008846740798008746f3b44fd50010f4359c006024cb5f636bb00174c9830c2db64895e002dd1064873941a020b800b6459fb6c00,
0xc0537161000cdf90eed95154d1d0058a21d224a89124944ad1600a75196a0f114d3001c0e32e45818021086238097326aa50dca488baa004aa1b808130c8fe0c2d17615645b6c005b2078008743f0016287e00249a66e81e0abb01006214c0498c280106c30013a9de0029993244f1a509a004a2139daec004c321cb34043f0017488e7e80e002f146308ee7edb001449b0017efb1874004364d6f00180830015c9b064c70015ae9ca27800a77991a7b800bc41f144d70019aa4b7a0880245032888a23682452008964200a8540045b2c2a88d92620056a2c5590b6a0062a178f88010ca34065848108bb082a5c409032e3016655640092427014867c4009659830801d499e15a004325b8f48010698e002c125c004218cdf0017e87e212550dc0053a83800aa558f0864ff0010a8ae56e30017a8be1e20043287800c04a70950024519d01f680c800c34d852679e320fb0119c234ea17a023b8008f55700164f3046d9aa27800a34df1e6d809a32c2a955c2d603a01f9c4dce9156009e4981803a9c65006f20b8ac90d0214c2089a200603a24c31910e86e0284c00bb59800a6598c888039d76148b2c65800ad4454400a4598008540f06458009c6582c8016aa86c80126e8bb8c05d615a41f60ee81bec1340085099fe0020d07c004522f8fe9b50700120a3026da02a4a81e0022d566ccb0343f00138c30143f0017abb00180831b4d8,
0x32c00432278401cea4e0027d11c81367c930fd80a30010891e6adb00108a4e14b0106102005ca8d011dc41000964271c5580086a9afe00357250f5146082391f53a8dadc8bd1520576002b906222005cb4c5d45790022101c200bb43f4045800c05d87685d002b509c26400ab541507d016612740a030afb0e512a54bcc00572138008264a146003011600215c6ac1935c0d4d08a10892e0023509c91667e830015688e809b1f7d800bd4973b7580096618230c006027f800b44588800c04987a6d0110010ea3075985a53804d84343a14451068b49b26a54e916e88017ee30b146fb48026d465ca863a2da26e8e504eb149002d111c004278cb70012aab3c42f1f51ba45e604a200fe4c7105500432678da8012a99e1005721b8008451822078ab8d01000937441067ae309d80e8c48d4970012e8de8084e0021d15c00542ec0047a339434c005eaa00235b6268f515c004534d0101d019018866563c0049a13893ad01e6000d2ae6f1d54a4daaa0047a0c0942ec9a20051a2212004120f800864422a88030110bc22009e4571b41294d080102d301366005c2178488b500213c63b81a4c004abacc186002fd36002d956002655189002d509c00572238008a69838b95180b2c63400bd427026983c88035501d011bc005ba0b459e20390a2c004314d4f0017aa8ba1ba0203800867981e0890e1fb01e6003495fc0048a2f800c05371610,
0x583cc910fc005a222683134d809e304eb00146e94010e81e5286e0ea2001aa9c3af547d769480114ab480209862c200473ec2008651a4017adb00120a330658997a11c60021d1dc5d5ca1f80088698408130611960ea254009b59826801ccb33e4870010a9339c0840082759fa8c0047a178009c45a02ac00603ec00462174c715642008b437405187ca64170a467001368ae000d0636f69b65285d10043aa00279d065d84010e817400b440f133f40081426c49c42f0016293e2cb01f60024919c004520c15160c81e0021367cc090bc00602a14044080176c317d26d30016a830a7988213800ac649111c00442ad0109c0056bcc004ab2ca5202138509e45800a04b74061840180a8008a64153658e30010c85e80bb001dcc9628f8019982fbe365af20d50110024512b8aa8c880251c60026dd0802cd3655c441146ab29843709fa3d0dc200c0418b28c5348ea802d115c006024c050982100215c60030139c004278cd70802a12dc00582ac0050a278009f598008744511164a740440a4008844703d5a930012ca2e0026509c89367ea800b642707964bb174d700180c81243800a945f0344f0002df5e7b08d9466088025596873a08033fa2a492d002415280275f610431aa52a009f4170011c932802b1c60e9b0014893e10041a0f9e26c04f9813262a8801548b3e418ac80154831e4970010c9ae10e43b0c3913c005032c0043227,
0x591005b20f8009861800a446f0016080e468b0f92280e00213c68f84f12e86e62e30019a99e268b00240f20766e863200b15988a88026d05af231662e20901c200bc42f28024d0008b55200836da4013aa8008e559638c2848018088e182004d38c04a98d511b4ab0c200a744f00122a300126b32e54005da378008441a0e38ac945c054000314038d5445505640180c8daba0042a215774016281848a8e912b41b8d200bc65940172eb084070014683280265a67acb08d0021536808ce500463cca5960038533c1b60207800bf44dd11b510060200109f311c190bc004c283800aa69800925174064002f4539c02e5f61600bd43f1414083e22a2008b74a00c04002c509c0046237804ab42adaa24570c91e97e1c22d01ca5e6102d501c00452578008e49800c0718008501a0e15a5111c0054a1f8e20c484caa069ee002a536002710fd01a600219c6002a907c004f28f8000c545388447d36008555a50900281d61004fb8ca0084698f888442aa8b17546d668b0395c9b099a2cc8011cf30016e95e002692dc5d48a2134400c05196aa5354a38c4d11c004bacc0517c8950b9a0543c004e21b800c0618fa4c0062af75c022d5730047b2d200a26184011c87e15e44a2c200a7540040a2c2008b41a5c50026dc60029d1fc004c2ecc5e6209b0011285e002d115c0041ba60fb0010ce300160b330418fa0c200bc64f50dc00583cc910fc0,
0x3e87ed4254011688e032200b94584014882e10055acc0040bec61261005522c004c26c00552a10009c175c3c0ed802091610041aa26008d4182a008d41f48020966168a00fb45748025936002b19030048208023990c10024586548b001f685970e63c6008641850506008a540c012a824288026946100413cca008d4188007ba3f89c89fb200826d800ad4e7080231183a002bde6002a1162e8800664813af5d80251b65600ad4d9401068b030052a27800b041f0802fd06002112606cb293209d63cc840132cb2355800b67400603cc006020d97c9b0015695e00137dc2e190efb030059220027526003711dc0045a1b8009c642008641702740045a20021115c004b20f8120c004223b94010e9b091100482ec0043a13800cb51700007040700934070010881e0600b171800856d8401089300148db0540f28027556002210dcfdb60026517c2008342707698481002c101c2009b79842ec200a740009583ee0132e998023d05c0c013c8840134d308025d31ca00b665840122a8009c46700104fb4042f0802353650e8009b440051a4cc101c00539cc9c3a0ed852ac0106a30802b1b62600967594ed44a81802316600231860022916003310bc2901c00602778008975800865d80084b9a0ed0052a4c6d5000176237aea8f30c8176828210028de634a004732ca94997479506d002ddd600a004ea3b85951290e002ad10591005b20f8,
0x2fa1a7000099b3801c7d3dc0164fb8e004ebdb700148ad380160d39c020d06000545b2e001583170033113b8006b109c0062094e0003d7b70008e4cb80041315c01b56c6e006d9e87001697138003eb21c021994b000464f9c009bdece002946370085fd3b8045b24600229d73800f02e9c00042fce3d86009c54001a0901c01f7a2ee000a6cc700a8458580024720e007206470018823b806538c4c0126aa40116f308007daa0e010a84e0c88400203f770001628b804232c6c001f10d70089418008b411f4400211f17009c652008245005aa2381802a9500130e8000cf063b5540144e30b004fb2ca009574a0085400022106e25d6008365200815d94014489e002a5165006034c00167f31cc32008245b1802110dc004620f8008465800b87d84019297e00033d8ee0110ab4011ea30b004524da008f4184011ca301522a1d54010c85e1522009e54a000f0ecb804da1794011c9b4802f916368b080070d5cec95004426d0d15d004b24d200824970015497e0021d165000244a1c024da6168a9b005b30c00422ec004422c005f24f84b116e85a0c200300be38055a25004326c20082552008d437089a200b149a4a59004220b800834470011cdb001108ce052fd23c250c040012f7d4e0124bb10544f45842200bb4184e15004420b8a48802411692d4ba2b940118f3124184017687e00041d66e89462a8802d910013e87ed42540,
0x42edc382e1001dc191c97ee0e67964707657fbb83ffde11c21ac322e11443fa709133d1b8540282dc3065ac2e18c4e5370cf90c3386a35b45c3b93246e1e7a4dc71052827b88bde615c493897ee273b8b271508113b8ac3a885c60e9f62e31a1aaa7188f67db8d73c9b9c78f037ae3ed9dfc72002699b9094fb31c8674adae444b42a72354289b91cf6f35c8b20830e4172e8372301d51b8e5ac30dc4cdd422e1dee0a5712b4cbbb8b9fc4c1c6e3f76ee28b175270dccb3038141a93906915a7ae250da2946294d02a89e80e21521441125a2546a8fd3f204518211e2b4710829092364cc8e538a634dc811062787196714933e238029ea0a702830541e859112274629e53da041181146049189623311c4fb98d6e2c7b1ec71738fa638d98ca61c0d475c438c740501a0942a87d13a354749150200c08230218c49fd9c6e26f2c9971408ae6b8aaadd2dc5fa9cc4e3206e46713f3a6438c0fedb5c0026947b854128650fa224508ad19a424a096d0200ce6811a6252778f712ef861b8a1639c1c56e92f2e2e026a2717bc95538cb80d8dc7340816e3c7f2ab71933976b8eb9c0b5c5a7551cf3100498b000b2866c3611f00316bcf2bf030498538003bbd6787e1a488e47291a98db9c04ee99c000a11250ff0f0b87eb80097de1c6216ae6e02af4de710c3b1db81350af9c0213dcee00528c07000f2bdb80383bf1c1812f9ee002fa1a7000,
0x900386e9a58dc2e1249ae0d1052e1c41c4a0575bfa1c37dbf02e08577b770b153d439844c1001ec788e511122a4788fd03da92cee4112447484d0da6d4a48100609f5139dc92a4480908a234ac97127a04498118628d6c07700059d2c32bfc980c16530ab0d7f004bfe5700b8130b806b44cdc0453224e02eb32170196d43b80fec711c09a44fae05b37b7703a1fab381e604d1c113a2e2e0952b2e704d7f393829bd4f1c19b24b2e0f8d7a170804886b8441fb55c2316b8ce144819570a6ed22b85acc111c31543cee1a0e18f70e2309ab87aacc3dc3f05126e241436f71289521389bf221dc5085f34e2b3e3ef717887c3b8bfc18fdc603f420e32f15d371a6739c38df4d61dc788604ae3d88d5171be09d5b8efa0191c74fa14ee2179ff970882523b871cc37dc19c4d88e002c58003c5e8291e994e0a14ba77109b094418904507024c7cfb864529191fa434079d3ca3a4418865282644fc800370bb71090d1da744f09f10208c08b312a3f97b8009c71770e830941a85d2ba6b4a69f90210c08830238c5032d18e29c2e2c7183da53b80e9fe627128b0741c8650f2274e69e13fa043981166048989a444fdc55de71ce2ccac13710a6c7c38a648661c001b2e1fc38f0016c40e003aaa270097beeb80725f3dc068ef80e03bae72701fadcdb811b6addc0c56878e078489f703e645838217eae1c1289020e09930cd70542edc382e10,
0x2f270b882a338962a5d5c4dcc232e1449c6471480bec389a9b5a1c326d900e01263787096b73ab80019ab2a947c7419eee66379845460f19a91f0df700071c870068288b80845641c06d7c86e03e59ba7033d5d8b81c2a261c11a89aae0a1d821707aaa29384447c31c23f97c8e13edb4370a7a791385c8ffadc3831b24e2071017711da260b89d137a5c51aa76ae2b5496c712175f5b8419e9b5c3dd5dd8e0a0d02570ff1873387ad1811c181d96ee1f424d07048144121970009f2e5a0cf33332bdcc31732dd0def008938b7006ee42380630a4dc03cc2dce03c58ac70215ee2b815b40c5c0d8a7ace07b8cdd7049eb5db82b83aedc16e8862e0e94918707a1532b845b3251c25f6994e190c46270db3479b8720b2d1c3a38c1ae201b0a07115fe43b89dff0d9c54841e6e2c75339714b8d7838b8c51f1c5d460e8e0da4601709debc83882a7765c3e048c4e1a92db770e71326b86083b09c408f620e790401daf4ea108a0f132a15c220a4328e12ba00050c12707f937983886597992de65739bbe00e6804e024bb367022e909b812ee8e1c0afd10ce05e30a7703fd7323821b5061c13a8612e0b54ea370632911b8385de15c1fd8a56e1090ff970a07bab385348149c287ab2ce18fabef70ee4fa038898e43dc47427aee260199671372dfeb8a16870dc581d968e2daf7a67172cc9fb8ac83c2dc5fd7914e310180870650900386e9a5,
0x7026d8003394515cf13d333a0d39838060ad98dd21a2344a1292334a08611ea2a68dd2522c511085a700052309551ec4c60eb9840e6a18c3069cca6ca9a2d2521beca525c1105c000f90246d7cbe183ac610e988578c191304c8c1eab54547044170a4000bd3ad29be2c8c25c30954c0ef302d0c0a23d54424c912a784a20480e0882d0b21f400102aab6f7e924d429460e2182aa7a24b34e5c7054002e2c00362c3a8016458cd003e8b000547b1d08f8e83102411330648c0a938fc0505a12400752c6c8b11ea00849615faaf870e6f62f3800293a95dc7ce01826a61349824469f80a2380ba22865048d12cb8290a2e5c1990db6e113013c7096d76ab86273125c3b2dd0ee25c72db70004bdbcb55f15530648cc8730bdcc18f391c0902a0246cee702adc70b8203b959c142c432e0d8bad17076a0f138467f4ddc2d02c3ee185a60f70f5dc6d3899f6d5dc5424aa8e1d97e9070004824119ffb9839106999e867380b0c090fc0c78eedc08d04cae05165bb70343891b81d29849c11d250ee0c9690b707e7db73848edc95c2cb8c66e17e465f70d9d50c38843825dc4685294e271fda9711b7682386a25f99c4993e9ee11c0a7a70003c9044ecfbdc30714c47530594c21332d10cbf014c70061c1d700b36d0381628ff1c0dd5d66e07a524470497a433828003e1c1776e3ae0fa9c6c7098dea8b84ec9385c343846ae1bbf2f270b882a3,
0x436a8724446c8e116a4e44c514f49c93d2220b4448b512a514829492921b4a49251424a688c225e83520249418c223442113225e80e0008eb96443e423a44cd1424348f11f21b44a895a4f49e9092821f454128a384848f507a1744294d2724b4528ad0616959122467000447ababbe6d1aa3b4328550ca224468e51aa3e4148e551b49e9412620c4848a224949e8f12022a4369491e2504471272292a94a574608fe0007cde356fe62304368a324d4828a506225a8e921a3b498a8b22948492d25a504a28991524288dd1422b46c94928aaaa8a023f48a95991c41483907a248895a0544700043e7903de24461b453503a4b49a83111240c8a722f4449151523547890d2823c4a09412223849a9152921b414889242354a488732469551522444f9062a88125c000cb04ae9f8f0184910f48092120a4e47c93d2124a49e92d0ca26e9152825047c94554348494d1da53445929a544a293d2aa224559292574ac83594b0b34545f00054725803e29c60881a99a3a4808692520449e93127a1554b91924e454929222c94d29a544a4c8b20643095518a214901142ecd50da538002d935fb3f14a3110098e52825049a8a821548490d2332a492d27253741513227ca862564ac95d10a2c61d264069055444c70006542021be22a60ab183a86042989ba50546508a26c94115241e8ed28a404501d1a446595644352628c87a19477026d800339,
0x175608bdf608a024e48893926a4f4768e1232504148b928a0a44694929a164a48952a28c80014c9e98bf8a88526a4d4749012424e48e93d13d454109a23694924a434a68a1322e95150f54000d5138d4fbc49a8ad2023949a85514c4448a3a29e8dd28a516525292084511d2b45800192bd008f5e90925a4d49490d27329c8a82aa284518a1d4568e92124e551d2aaa1095d0664880015824e88f9692514d49a90521b29e82127a414929450d2514549292184a69512a25544b91da2d25060005b17b43fcfa474829352621f49c9392720c453d0ea5044c9412523b4a494955249c90510143c95507b26ac8e223aa95320005fe7b323e622d48e82114e48293909a3249e8c515a0144693d28a3349e94929a29894d2022448e101a0944592b223a88924c89900028eaebd1ef5162014509252623f49c9391c24249e91927a4f47a8d5142434931292514a680515228c82d2222ac8ab211449d07a228aae2ac000ff6d0f87b948c92d1524149a8a1a2b46a8a52623144f950b454a8f25249687519aa3a8e1121468c33554811600065f7b5f3e1a344988291f227e8f91ba4e41893921229e93d27a2247a94115149e93d072524a48612920e4a689b213490935157470c8420f800271429e0f988c91820540681115a49753d19a2c4668e512140c84d1322b4908a921f48690d29a43436a85a232930254d503c000f911c81fa4436a8724446,
0x574d733f80015da5dd3e0005d562e2f80017fe5edbe0006d8d075f800122dffc1e0005b1de957800124e3989e00043bcc53f80015e37307e00061968c578001306968be0005d8ce23f8001858eed5e0005f03ce67800144bdce5e0006cff270780011965299e0004ccb34378001849e183e0005639b217800141573ede00065df568f800179e39f3e0005ce5506f8001f535cade0007e4f6ea780023a15a77e0005c66814780018a32785e000624456bf80014e49453e000883e9c8f80020f20ab7e0007ae98e678001dd83a5be0008cc869c78002797ee43e0009ecaec3f8001e7b6ef3e0007983f25f800208abc4df3100013add96ef9a88001268a437f98931152424000479ea437e522f4269351ba0002bf3c5adf3111a25a8110da47400060b85a43d4a344531138553d13940006e822107e6a3b49a88da3147e84527a4544950fa20e8000bf473997bb4849311321c44088522a4b45412225041c8b510002dac4a0ff3504a4d43083901a2888d91222246a941132248881a00032e63813f0d07a28693910a4c44a120a2048a107233655100015917273f6c8a10aa27a93923a4e44a90d54f48e92528a5045492622168f910002502085be412624d49a81d2624e49293513a364a091523229e94925a1a49aa94a1244000945efaa7cc49a8c914147e8d521a3049e90d142234a089128a494448fd29a54455114e4ae8800175608bdf6,
0x707ca7b3b83a6f739c26f646ce0b7dceb706c675b382d8ba41c24f7400e1aa4e46707ffd56b87628099c2f6e9a4e0ec3f1472083e5019e71a88120b41fbf25db81424a8221e4a89490002decd7f1bda04cb3035055f70145278700d228bb80b3c0b5c081e55ae04f1b2f7032d91db81f85375c10d4aeee0b52aec705fa4b93832dfe79c1a553dee0f0a855707bf94f383f1e169c20ee130e10df6a0708aa6aab84ca59bdc291b1a8e1579fc27081eefdb85142f95c2ac20d8e1d90bca70cd8ec6387217eb5c5957048e2f48dbb711d3797b88a831f9c4d41dd2e1c279dd734c87220e83feb1bd718a80a344548d508954282e1590842a8711a2534de812460dd7fe0dc4a0f649d0c2264a89350210c08932826640008fa7a8423c007bdb526bc00175b32f9f0010f86ac63c0042600efff001c41ec9c7c00676f46c2f0012289d44fc00494a34f3f0005016449fc001862ad4cf00217fd2523c006b02cf99f000f1dfdaa3c004d645e81f00086ed1f63c00229202b8f00089dafce3c003dc1f421f000255d546bc000adfcddcf00029b87223c0009baed87f000231aaad7c00095f0a1ff0002c97e5f7c00099f38e2f0002194991fc000a8b4355f0002f2c6ec7ce7672f8e0004720b8af800127b8005e0004f72d1bf800141c853be000491bd21780016abd973e0005237eeff80013da3cd9e0005a43e46f800166982a1e000574d733f800,
0x82903a0a41a83908a1542ca8ea42440889112024d8157b68380f71b15c0fd76ece0cc45c5706fa32738006b691c00114e3425bcc34d59388c1ca3104c9820c6059188c28380a8c0901a0340882106a0d444104215440d11c4006a2c0cc30297e22701c8ac2b816c3ca5c12cc0c6e0acd478706b2dce383beb871c20f4cfae1157ca9707c0356b800315356e4fa591856e69b8420c1501205442503a0841483500118b00a03804309b3800ae98dc09f5448e06054cb70005322b83103b05c0c81e84e002ef2b70817bf4b8461d0b5c1d2e732e09756957076a32738001a272088f972185cc62c23e60c19933a637f981a274c0d71c042e859c03664bce0316e807031f2de382408615c162b49ee0ca030b706b835db83934691c149895ee00308197077c34cb830acc09c2ccf86ee14043d67055ee3bb83212ce5c386f916e000b061d139f41261a29848660419818e62911847c7a04c0e00e2beee04365b6702e6737381a071d5c100135ae08cb6397053d05ab8342df1dc1bc870ae0ea7ac9707f8893b841205a5c1ffe098e054b8317038ad51b833f6349c1d54596e1611d1970bfacc7b85cfb675c1adc394e0ee1d7f70960775b89476880029bfdbb43c868c3df30328c0a830600e2701211c5700ce76138009c29dc0884f34e08c08427051fae2b82c26115c18eac36e0cd805d7069cabf3839f71d5c1f769bee108a759707ca7b3b83,
0x10c21f4388a90fa2a40003f0c89a7e5a4c44493526a484568ed24a3c45e9352724e49c93d27a4e49e93d2822e49e8a128a4a454128a514a49492922949e8f12a2524a88aaa5554b50424a45011394b28be1083505a0f41e85111b44e89020044962c400035a3d503c8f0c909111ea4e49c8d12724c49493927a4f4769312324d4a09411125145294522a4e48c8c91da3c49694d29a3f4a88bd2625549c891aa50c94a51441106b4884a0344a5e66ea80a0640e83d0921442e88e23143a89823947a9010921351cf75ca6ce18744c1b830920c8c91525a4f4a08a5a5049694525a4c49893d28a1446a94d29a2469311525247a8d523a50449912a4b472959d5841ada2c398612c80a8c0d02a094268a223643489114a234768ed11a2009a2c4286d00aa0007374acefcc38c17e30764c0fc30440ca28ed26a404a0939242504a490d202524a693928b2389150320c545d96b28fe048150320941483d0823642e8b5102252881103200092f40966d69c0d789f0e000540ced67e5966078183ba60b59831a63c4a492521a5148294d18a384569511720a44590920c5150244210bc09f60880d02a0941883913213428a8f21c43e881102024004a2c5802e62db8101aaf1c1140110e0c677a570001db629e9f4c830b58c0f83063cc15830528c186322a5444089121a5141a8fd0321f454d1ca2b4411061c8b307196a0b81a0340682903a0a41a,
0x6a4c49a93514d49c90d25a29e9192823444693514f4869192824c4a88aaa5147c8f515746a92d90d41832254180009460dddf9893526a4549a9352723b49c93919a4e49e93d27a4e49891d2822a29490ca534949191a2334ac91912744e915aacd156000373f4ab3d7a2c43892d26a4d47693915a4e49c8fd27a3448e93908a484a291927252454d03a25c9512aa064ac896a344ae95d1ba16648df6000399d072fd824b49a93526a3a49a9352724e49c8f527229c93d14a48e9411514a09312922344c94d14844e95117240484887a02455d09a138420840002e5ab41fd8a1744c8b514d49a93523a4e49c8c920a4f49c88122a4c48c94125a514929351fa524a49492425447495113a484428ed1724d442a8b250449d09c0d04a0e4748000695d1befac49292d26a3a49a8e91821a49c9312724949e929148453d27a48496941282524a4949292374a49412a252476919142064428a4a238892323081e0280902a0142085100258b00010ecea66f9881526a4447a91d1e23449c93927a4d49693d21a4f49e9292824949a92d2624d4a4949292524a694d2523f4889512826c29a604bb034048150320a41e88ca2144680005303f027cc49693126a4c4909351b24d4709391ea4e49e9192722e43a8d12324c49094127a5149894526a4f49e94525a534a48a9a524909552aa5044792ba2128a2a3e4b689e0a82504a0c4228410c21f4388a,
0xb9e301ef126a4d45e93925a4f400032ef98ffe6a1349c8f92724f49e8e10000bb78118f9893526a4e49c93d27a4e4769450000ad0a1c2f9689516a2545e88d1ea3b488941242354668050000a2df7dff8a9351724d49a8f954f4828cd28a3b4a291129a524000369b5c77e6a4d41292926a2543094101a2a29452724c4028a50c200018b94285f2d0224b49c9391ea4549c829282464a289d25244a94d1544aa86117200011470f2dee11e24d49c92114e49e93d2824d4a294528a524a488113149a8b900a23deceb83c649a9351da4d49c90127a4247891127a2a493d2425245512a2554aa893aa5c84b3c6e479a8b926a2f43e9392122d4788d9212504a09412123c4a294d29a5446c92155544087116a4148e86f4f3ee79a9352624d49c9392722448693927a504608ed2823c4a294914649c8c52aa55443515842e96910d740004b27e72fcd49a9350a24e49293d2724249e93923a5047e9452925249494904253454d2aa35455d120518000c4ca1eaf0e93526a4549c9212724f49c93d28250454528a4f45e8a9a5345512b25244d911364059437400060bf7107cc49091d26aa9c9392721a49c84d1ca5049094528a524a28f11fa2c455114b44e91424c44b9102406c8d20c00061b40657cc49a92d1924049c9391aa4d48293d54f4a293528a3649a8a927a4444a8aa25445083d93841e8812ab29b000133c8d87ead26a4c49a9351,
0x2b257067040eb82e85b0dc20d0636e00209b4701e5774b80013b25c164f30ce0c1de2170044be5b806fa7e9c0684f8ce0a921b07090e325b8240e8051a224412f12f6b8c402a83a0e46c81907a5a40005b34039b9987726003f3a1745f800b88d1ee3e005063350ef80111806761e0012db34eb780079a86157e0006e0ad0e78002741f82be0050a8c826f801192be683e00118991f87800747f3b73e000b3c06a8f800295a4415e000ca55928f8004864f3c3e3e1079a7189c17f38f184895c8c6a2a6e2d383e571b80edab8b6c4c7dc5e876eee3a1d28871bb66e038ef67501c5e2a63ce430c8dc72065fffb8ec77141cd56834ee5e2f0b372aa1122b95034061c99c553ee53220b472398352b99afea75c915de9ae62e20c1724ca65c390e42535c8d1a2bce3f1a6ea71dfb7b1b8e54ca59c71177bae39a283f722197f1b92958dc5c9b4f50ce44b93507239860cb935fbae9c974c02ce640e425729b06c839293cfe5ca0203f0e2844f9a722e2248b9897fe75c7a39df8e3178ead720f6728b958859e5cbe04ae0e4112016735a1c9bb9a96ce35c000a20b3e9f395f00cb9546c0a5cf7e4942e64a321e73d2bfff39f657131ccfdb052e5f01f9772dbe673b80011309271e7d197ae700029a9b687c0008783c0ef00029d44057ce0bab8ae000535647a780013721171e0005f5a215fcd540004c7cbf0fc749a935100013b9e301ef126,
0x62ca3014000e2c0a82104aa368653122344a86900178b46038ee7ae061761e704d13e7382ea9a7dc00bebe8b8354fe26a3d83d1dc19d507acce4830464a41a931ca384a48d51334688e511f451121a28488d17a0e420949143448a9022c40493909ba5682919c050120340881904221a83d092002716176d8183c793810de2d5c0da24e2e0336bf170018b5d381177e8dc1200b4ee0ea18a99e70ccd9500c44b260a71829a60ea981746524ac89aa4d4928a501a5646085d2ba424128fd1f2014588cd1ba1342884d1394569305458a3264170140881907c00af7a1c042f202e057202e7001b7afb80863d35c1b32d64e0edec277001b0e8b812efdadc10dd970e000c6e210f5e62a61731a310b18114621043183260bb065bf005c26670159807b811d31adc0ee7b4ee08905b37057e28ab834dad69c0020db6e04971e57002380bb811e90c1c0a7d546e0016bc870013c30b8001f455c0015b5ceb13e184e46d260809831861cc1a8410e40d0608882aeb804a994b80064829c05096dae03f11d670396172b82804705c1843242e0d82235706ed44a383424109c00ce8f2e001741670683e323822b6219c1228006e08887d17001ceb5383e74b01c0e6a814e01d967a71487d000178bf5457e294c3f230ac4c15f305b8c316315162f003b839701dfbacb811aa0f1c0ba91bae069453d70415cca382f1fdddc1a645cae0dd2b257067040,
0x94114e46c875242204a288ca1f49e9551a22a48e9311234449151c227aea43ec0901a0645a8b90b20003161f44a9050eb98bd6e586613a5a3a47e93525a0d4989192724e4309351723b46c93d1724b4a08f527a5048883926a504a48f9202a968a516a5144a8d125223889ca0b4aa832849b0aa52882b0c0d02a0841288722f43e893a2a4609211fa000349a844df3521a4249a92d2623447e9212724049c9152323349e93928250450912a254288a1a524848d91d25247a8491420b45c8a4222450d14a3d443d1320c3910d549508a4c51661e830a40682d000e8b0821342886115a5744011458c11fa144402045852693d171b2307a4c9c93926a4e49e91513a4f49e9292824949493527a514a280284590520a254a494929a474a492d2a24d4a89511b241496959242574aa94913f44e89121042c82d10a28ce8622b28393642cb0340a81d05a1249e89ba4e43689ba13400922c49d900c6b9870785532cfa4e6ac1b4606d99dd1320f49c8c52024440888119a504461262684112e7479060a934840a91d12a212805910437014068190420a4208590ca1a44c8f11aa1e44288d1600400e6e0592a2a700013b514f1f0c83462b7303c4c09d30434c0e5310a174a087513d49e88e22a48d128a2a49491d254440294595129aa6895d28a5740a95d14a5648e8d92ba564528910d2284089712424b410c9621d442d0640879262ca3014000,
0x24b418945292240aaba2844e507258498f64a4c4ef526a29893527225c93d0f24849c8a8a4b4a289a24e4529510d2544588611925645651b22929151522cd10000927a5cbf9893526a3e49c93914f453d54f45693d27a424a294915144e12b24247489527236544555d4c0a9022c000860f191fa649a9111624d4528d11fa4f48293914443c88ea5042c9452922d4109310c22aa85d1584d8db0c0009488f9ffb848e89aa1d47a8a3a4b49e89927a4946a93d1ca434a293d18229290d11143aaa221c749995e460cb0ae4bf71cbc0cdf4c4148791824d48e8e11824e4708f527a4f49c9091f2444548b10da5044285d29a514a082922a5344688112f46095d545436835e6048150000a7a734ef2eb337d2d22a240897a4c49c9292224e49e93d27a3940a91511841489d14a3f43883912845510aa3240a8a222e61aa2a02889a20283054188350000b6081d7f069312622649a8a5a3347c93526a3349a93d24a4f49e8d92324f454128a4f450d0525340c86d0d2544a68e92b21742a89aa0446ca90329eeb05443109215400030dffa3fdda2a48e93523a4849c9292324249c8c907a1248090927a5049e93d1424a093127a4e4a486d1ba304a688113e49089da0d454d11a2b2c8522074b136889b034088750ca134348753ea0001a7c6527e25262f9d24c47e9350ca4349a85500a4e49c8a0a4f46891121a5049893913542e94114e46c87,
0xf1ce01a83ee54a54f9732a7b82b9a77e4b5cd16c556e6121cc67000208f8d5fcdd894bce6447f2c7369070938001221cdffe6d3963c71ee194c394247bf5ce4454cee46acec273d3a70ab8001302f7a3e6dd0708700022fba1cfc000a7302ddf330fb3eb80010b37e6fe000550b6f17800144a1b35e00040fb30d7800147df19be0005062138f800156d6dabe0004a86c2b78001bd46279e590000a4ed88ff8a91d10a1e30b7e1e6a4d47893900008c494d5f569351224d4508c917220002eb07527e6a2848411fa4846c93d282000153c9b95f1153148a93d25226c88c0cd2fcf3126a3f49c89923949e941192514a4949292000209767d1f2d2322449893d19a304808311514a294d500017fe66b9e6513948e8a2a354689111494a294928a024a689e223eb39bb3cc4509352323243e9211464a09392823549c8ed29243453d0b225280005237b6efbb42a8e926a2344693519a4f49e88624a4a28b5292296894a144ac8aba2b45692c21ff1cc11e624b45693526a0349c8f52624e49e9291e22a29452925148a9510c224490d55345ae8443631ae75a6afa4aa7689114d453d27229e9390722645a82d12944451564088dd1ca2b4892321f0c8583cd4828e926a4d47c939262444a093d2822829152022789512aa5341c8f92b25844f110b4ba96d10449c80005a47dbd7c54668f114c4468fd1e2424828a82484289292824b41894529,
0xc112e4aa8c92a2284768092c25847a90d2ca584a89392baab6a94a5a470c98225898e01e9ef0e002a06b7000f86a3800694a9c006ac4ce04987d970000ead6f71f1de32f28c131311649c8360c471232064aa92155344e95514c40c95d0fa2b09391f226e94511c4489102275509904442d93050f00df1127000d639b815505edc011bd44e005bf22706fbec7b827ddcc9c000c2f8e050b66a70018da2b8002b4475f67a029c8808c1e630123a4ac93d1c20c46e88514741e8f152c5cf001ef77700dfa8e38001599dc0b1986ee07caa8d7001a5023831bf9b1c1b9af32e0b79686703601e3b81a19f75c0b9c398e0ac053b7001758e38004db61c001222e4f66c614718a910590c3058e94636098001681aa47e0009c5cd92780158d63327e0052532abbf8006dd673f1e0015d2527378002a7f49e3e000e1b4b63f80029e10eede0013c062a3f8b6e8fddc5b86786e2b9c09571ba7b05b90d8348dc536f730e4bd5ef2729fa300b90762b05c649aaf4e47422987129546538a4a0a4dcba593ace3f193077195881538f19f399c5a088c2e49e39ec717e882fb924fd121c6151eeee3bc4a357360518c396b5f8b1c5c2330ce1d707de71a993a7b9121e629c528e3e2e55a3e7f71dbd953b971c396dc6daee92e2517b8671afa9fdb974c19fdc5834f88e5448eec73719ece391e1c915c3d2dbdce367e220717c1e5eb8eb9aaf1ce01a83ee,
0xa62a78a9922e64d553545551184b28f99344583aec1910f4228590e20042960b0929b5ce98c4f4b748512a0d44f51424d44c8d917a24e8b126a4942093d1ea2645491ba514a690529a344888892b2124ac8c514f4868911c22a896923a4844051922beeb034128391da024005e2c47d100451600041ee13dde53c60b8fa0944f5267ca97a0c5116a2c74791f20354a1d1947c8aca5842691d15c48685919a014488862a3c8842ac050220540c825116434800145800da58300a6eafdc984c1f394988d921a24e92d1da0e4828a022a45c8e101a1749693d2322668e915a454769052823c44094d29a334a48392a22e4aa955262574aa8852c24a4b29212d22909691525c4bc8f5212264e83a4a434b30240a8190420a41a85110a1a4d8256ff60e8e868c6247218831aa1f750d53643290d52c54d112b46693594544c50a21f4588b90fa2e40c87514546688523a454a88c12ba334888751ca2744a8a50ca3c4a695951741288510230547dd6028250620d4208007c5bb016432f700361b04e4e863259ab0c01c8354c2a935252a54e88a2d543d1114a28a522a5248695105a3247888d2aa344ac9312b2504489282084989651922b08a9a3641c9652b25440e8a0a5d41096101aa3e89f24b81621bf38000094dc0fb560ce0029aea700ba52eef52462c3a0607c1882c4cf8830a44d520a2748a921242089526229e899a2228c112e4aa8c9,
0xd24346ca8ea2c442d50f455119200020dad211ead06a4e48a8a422a094154041a82000231a6cbbe8526a27e86155175490600030afe957c578dcf31472aa6a4e41488c329eaa1a3964e906d2c44ce2f67223c35fd2154c45a8b52321745694146a88ad55c40c800063bbda7fb74748e114c45e939222256890a25491153f450101a05551115d44000760980ef8661b4e769311da24492d128451127a24086d52145a920cd1092614078833939939ade989191ca25e86118a3147487d27a2347688e23f44e913a50445d282a568ad32c08b044f3ec1d304d674d44c50622988bd09a48554113049e8ed262a9b4d49a8ed02228ea8001bd6ac2bf9a88150c450d94d444d0da2a47489aa0674ad367eeb33a38889fd9484f1d004c8b26a4b49a93526a4d49e8a52314a09451ea23893d28a4e4709512a2564ac8b9158656915e4189332472c861f7e22e6746779e24c4748f5262454248490724947493d20a298a8425154d504a2609591faa728a9b2b6c96a494592a1c54690de31d74e5d27a17533bc4114b46891914a3a43689ea25a8d1d09551d1daa9a88d95354fd2c25947293635595460a81d1005eea81cf20c184a8cd70154d510a31446521a194408d51074289151fb2a68d50da27c8ab21444e55484b49652c22a697552a453d166518122128952920001aa1d51de7806096191e2eaa6a3e442859d2847a93d192a1c8a62a78a9922,
0x704f69b838334e9cdc1b1fdbae0cc2155700287813819ccd65c000f62fee2e462aae16a47735381e1633f4162b5988726000ef952b3f800367ad42de000d52825a78004c4a4db3e4f46e5371d2aa60b8e964d0dcc644b1ce58b3738725045d7393943175cca57a1ce4fcb5657200519f38dbd96f9c760c5e6e51b91057353896839146b2a9ca0436d4e6ddaacd7195ced939371299dc6ee917ee544334571bb54f8b91d0e2f5cf20087ee6477e9872473e76b96885449c792f0d0e4a511a57238c226b9538bf21c6af89b0e2c8746372708f7db8c48f19c93d91c93b3522e6752314720ac0253920df165cab8401ae43a757f71786dcbb8cb1867dccbb2fb6e453f74372af23ed3861ea98dc781f242e32c915e72675a6e395158529ca641064e6d3fca1712b10953e65270e5f7d95c388831ee10c69b8bd3cfdce002afab736b355c280ebfa7258d42db98c6696dccf9f9cee5a2f88673c58e70bc75a70ab9c01dc000a0f3244f3fd307939a6cdf75cb88c628fed6fc000405762379e5cf0001284ba43e69372f573ae91df3994858a5f33038011f0c0e9907078f172402e1910541bce0002d9f5e93c003d946ea4e71b8000a98cceaf25b387c0006a24f67f80097ea1d634e4700bee841c4c4c264379cb91035400082c797cf9040490d272a000462242b3d6a25458dcbbfa0e5607139fa2828b514400ffad4741636dcfd0d24346ca8ea,
0x8d760281d04a0d445d0ac5d802f2c27a1b23a6928ee7881e08c8822780138b0000bbdee0cf227305cfda65c90511a25491911647c87917a13442926228e8d12721065451324e54c519a34452d1920d4ae8ed2c2464b092d1044928d52e24b55291354c68872206c30d4d8bccf3dce1e462b9da27e83126216453512b442913344e93d11249c93d28a1f4a29412921145a935292324909352a2544aa95910a524ac95d29a28695d1f25a42a8aba5d45592c26245088528b6c2d562e143913bde983e98896a1142e9250923144a91235d93227453d27a246879252544a88910a214446d54f4449052ca22c8c90ba3b456926a25e84d3022774057608880b2c1eb62d8720f3063b83109a9e84d0f4f11ea4247a939212264888a113a4f44cd25a254a092127a1243e8610ab27a895a3148c83929a2e45491523045c835555556154b49296192747e8f5252554269251422c4919c0800855c075171ae00039c57049fcf46e4d860451e8ef4c18ad4d41a4608698354639492899a4f49e8b91ba1b49e9250ba384709091ca4f46a884a278c86a2444f593449c89ab20686110b443955b45a52a8e85510d49701408cd7022c351b8187927dc007a7a4e0e2a1f9700015b64314f80f351fc18b076999502ccc4c919a29083512e48095124a544a88a621c4589412b2cce523a2544bd12a54391c24c1d39c01376adc02cc606e052e225704f69b8383,
0x74e43aa65a4b85218859ce2f4f40002cac9a3bc520d0d65ce5118441913449e843134687441379c6d93f6545500269c45ce8cdcf334969311623e499ba2297ce3539399b5e6e8a321b49c8a622a0aa92aa68a2a1d442195c41ce073044091915a4f49a8a82aa294d12f6460921e9711b30304c5a22b794a4049485d2724f453914541aab2b480005c69c367ca552151445c8a732a8951545456d2d201c1b9a5c364cd87e4d6f4c44f927a3b45c93d0ba4549893190b48895912c54952da2b480006784061f924cf374529312722049a8c5272288a8e22a494913844f529a256549061c1b51038d89aee6e9312624d4788a724d4469291321e45c91528a52454d138549515a45599304c0a8000aef17adf2d834fccd12374d513c458c88a4ca910e43489996248094516545b1100019f70909ead4fd3510148e93926a4d47a8a7aa988252822b49a8991a22328ab22e656552e49883424b0c8000947f76bf9892521a4d447d1f24e49a9390ba1b4a090128229ca9fa3c4a889022ac9551ea2b28ada24e865272250883a4c00a4f7b7ac03b3c0004ef6e82f95c988e908ae868fd121543110c42a8b915146491914144451544409355564ae94512d455111f451124a1f45eb30140a831000b47e6e7ea6a14730250cd72654d518a2a47c9391622808a7a3744c86903a1c4a088114c4588bd15545351123349caa2b24a84d112448d760281d04,
0x87d98b1429828c61869828a6a1d4354354610d221c88511a4c44790122249881d12c44e550b44f114a5054c520a4247691d29a47446925a2a8831012254788b1142878172568382696525c000d4be4e0d5241817a5ee82c4e502c75f31468c54c31660c33c32088cd8812a6068181626714e681966074981ac606e1851045cc0dc329a08f981a0605c993132e572e39966b385cca276b2e5c4e8e472f4852c39a37a365cf099f2ae5c239e1737282b038240f170b282dcd2e1f92e5e8efa37313ecf4b959af665cb650628e53e7a0873715969396f40e39cbd0c582e5f29b34725415f139cb5802dcc22b74ce48822ca732bf5c739e9fcea1cae4920ae4d1d47f7326e72c3958f45b5cc55a5cee9d15c6bf9459734c682839b9ed9f1c5e42fdae10c7ed051bc746f540708c81a638a7cd320f0139c510a67173c94e292f53bb8b0f822dca4f8b52e53145ca72f0d28738df460b1c204d771633e539d2a8f8ae44ea0e00051224a4f84b1b0e25b531e3884582a938d151944e37fd9c77eac84ac780219482e38e6db80009177515f1559573388e9bce04247a2b8b81eb4252f0ee92195c348d5216fc3de13d1717536bc0f8727078ea8280f50969c110e0f271fe305d0d49c515f6d47004a67e3a3e1e33b5670e3c20bdc3b4e545b616ace0002c193a829c6e000343e63cbdaac380176cbee5f66a5abee46800055e7f1678f5974e43aa65a4,
0x917a3b44751485181229ca88b61d92e6b06eb9ea21645514e4948a6a2a494593864dd50002365eb35e3d1e2a78a9d24a45392520d1d29aa8ac80014bc9292f768962a8c841d2e754d1ab23097113947ee8967d344e724683813ace514b49a931134492aa7a1b44b50126cd506c6896220002bd4c233e3a4ce505d3126a2349088119aa8a8c527229e90d2923955511aa454168aaa26452946000216b34b7ee30c852dd29167a9312624946c92918a2343e93d15055252922149490d21a4246ca95a5849cc8f25259824655d2ef2663ba0221ac3497525e69cfb5b658001c1f6014f969b3a5485069c894a2b64c107aaa688d22b4848358559ea4c1910002aaa5601e30a63f90a8c4d369689d21a48434895135442888a32447928aa168dd28a1e44750a32028811294598aa928abb4c0500017ba4cccf2c0321cc1661a8f516a1e4988c912644dd17a226421064a8a9ba4e88222a88316641d1157d8001745ff5ef36a34c5519092a7a93923a3844291d1a22544889d12a401352c18e20946a8b90da5546489ca56456909168c8e92924a6981a8c00174998207ca55922a1a8fd13a442d531442901aa0c86915164d906509b19446d21c0145de972b2390981c8a7cc15e390fe9bb1d44dd1224c4389351f23b42e90114444b52524641e8dd11b44e11d238454881553555112748293900508b764e84125c00917f5c00974df387d98b14298,
0x66eb07741d7620a80c330454c1b2c05418745700114f307c158600213260d99260a8ae04bcc2ba0e8ee023cdca278230c079181587ed960edb065d800868181e0684e0530c2bad05462ea1a86238220c4dd095580d93fe88e0681e03b4c2a43862cc018b16023c593000b163fa0a0c0004bcf1ddf8a48ca4dc60cd071f4d2da9e0a1f800098487cff3cb300010718d03e76fd76872235025b89b1a9e35d40eab894c700011ede263e685bf3772f176423800106d4953e1d4dc7f5ac8e73a73cc1b8952714ac1389e8ab78cf7dafee29f680fb173be6f5c234dd8aa280a4e0002ca93ee7eaae381fe2cc2e28c60b8526b837c93cee2e46c78000994d999fe8b6e1afefb7b8c39933f658ea778738bf86e1be78cc145c0004fad3c47c24b70cda8905c5ccc1a13ad053bc55ab3b87094307d093dc00042d55407e45ef044878c5cdf8c3f425371e6a04c1c5acc3510f4f70001080eabbe16a6ecfd65c00053b0d15fa5444d2606c8a26b8efc0be6fe5104118b055df077fcd65c480e44d070b80008879ccaf147309d0d4fc0005ed884d7fa441a66ff9822000341fe6f7d938d0d5bcb114e448511faae865c550c874441f4643f2d496aa7320016392bad59db046071211a539cad8e99f2af9620f492aa2a2b418451506ee2b86218f30bd113bc4519220889224f54ed94a40002e104343ccf8e8f00019cf5233e35874c6953c1917a3b44751,
0xe6baa58f086345d190fc4d941430c97a28880009ab07427cc4948b0a554d900008ac5d820e7f0001f75c5d9eb9d68c8ce9885d26a29c8b513544a11204a89b0002e093d95e9939c5d94264f55608c8000004eedce76380017f4c9a1f0295e90b3314648b110245842276891b628563e4ba639ab0e7589228c92e3c841d2d45a5a0544f1533658000dafdc39f4da3abcb9260006ac55c2fe1a4cc10b213a5a28ca8d26c8d26222889aa0d553618db00043b170efe353bc4106208a7ba46c9da4c991b20b80008d82b9cf2e63163b43562ae3474772a42a8893276e8ca2c3504a23e92d07c000d42e4ecf8799db3a44ea348552166949338418b224498ea0445410aaa0e8e592d4769190c250418a31144991197d837bc0e2e13672210321b2929251467525253296ab2f4428890424b44a8962174848b114a244188a824c47e85113345e86d2925249693525a05450895a31455d2c2474269612823b47480552a43488e00097a72e49e6ad593d49018a47058305098216604e981d2607e181966060181ac65d4082303c8c0b630258c420c0691810860510010df3a603f0c00c051a026c04618010db3d60404ce6dd49a02ec004298d501e60220db217809037083e16a8a687698008d2987907c08f1875580e337685e0a86840a228a8521780f0320a842ecfda6002c954545a020b813130528c0bac092600225863b810f366eb07741d7,
0x5405d18b6d9fbac19660318d93ec510dc05b986487414003010609d313e418824780a2312ab2e6983a40407023861d14071810d348b3304a716d1ea82d4f98126ce16682bb0148715f6309b03740901c004464ed88a6d05a670d302400220864d01d1951a0a3780084f9b3064cf02b6621063a8b056d822079422c0cb1cd54f02f86a13bc07b9d47da0a20aea0a0944f017e745927441d967e883a20a9b0440f03740a99856985e148fe0021b06a13f311c1121c0fe18855862678187382a4e0384c1a0ba03ec068187a9e33f4e7001097352b458f26cf9065aab3347f02e260526089fe82a818930a89de60a84e0ed30126c5855670011a231609e36644d3414b7000130b6269f0110754fd3dc7d778157c0b33f4374247700011b1cbf1f0503c5919c00047b1d07f8369a0a4c1d2dc2a247e970d831612a3013ac150604e972678079e63ce168621033260889f23f466ab404170644f1ceb0ebdce2538000992281bf82f34251700015cccd79efda684930a4ff00012d14511f0910955f05b821e1cdc4c2f0a5670001057dcdfe2447a6694e848fe1d1543d38c31c87a2b9834c5d1688bb0065170c00064548c8fc243f4342f424270001a47af6ff71d40487424cf00024083001e0008bbf6b0fc34400145bb1450f0001ff375e9e191682b8e00402d0ba5c1bbe6c81e000312929ebc40cc571e542123c49c69ca92a22a88000e6baa58f,
0x3d535139a299de86c30446f4f401ff21d3a4f9d0e000368dbbdbe522d391a229c88000e44760ff14b8e72ea82aa68000930f2317bc740006db2558784a988e28eb454873841eaa7b22688dba9c864b26db717b356849b2d751151c4df3445395006b1640486aa92aaaca82200044da4213c1a6fa1a2848211009d160647894526b482550001981da6be22668ba1a290921f69a88d1484148bd001a8b7690886a000202cd40fe29c61fa228f81a3341a822f45351b3230b30002ef554bde5d9134ff4079a3aa00762d42126ba8b0003589076be79767287e04c9522c02a45800e458b0f5980015ca305df0e233602a5e9e87523220c9415284531d2e44f515a6d8001d68cd96f42bb0a498ea4d1954840a88922f863a16ca2a0c9155551a030c00028c9750a3c67aa9e26cfd23c1d0122648211aaa5c884a134468bd5374169552b2564388e528a276911283ec0004f78bd2fb3799b7647f4a5d84aa1488f2a8ce862202c85a0744950e24ca50bc003131a1c6fcd4faa6204816ec010c8a00845184813e8840122c940114db48494cf08014aeb034980db330880813468b17458869375902ac005ebcc00434ced8b28c5100083498c20c006034ce9060470c322c056984718130c25413ad0151a512e8083370933140705498008c43740418d6810861d03c0043d4c8f0014c833f74591bc0989814570011ad331c0481a24b7415405d18b6d9,
0x45d82280113831fc2a8a06439d646cb021a66b4221b84c834373f5d800bf4970644004600caf1ed448b0011a8337c083988640df626a0749b374150fc705ca6c41560286e02c0c22054072e40290c1a1380084d1a0e0022a472149ae0ce80833000a2c7cca032288ee00214474d01260ca832278bc87498421ba0a0d01d045400743a268303420eb2159a02acb1d1d1bac8726c0d566ebb4041f01d6765a60e86e78b3384580d6336a7e0508cc3ecf12dc060991418a24c15d61481e749301de7a105c1d21ce550011ea390f54f4144093994487407d92a2c0ef98543f0448702ba6e1f618930448701ee64105d0150544255414574045812f30a9328418326780087a983e7aa34045f024a7e929d090fc00433cc6483407d8522d051faa1289e82c80bc3fca829cc19d3ac3533c00467cc412276c4906089b384c702207498610871868295e868304306fd0fc0839dc45863244a302498726381b03b28fe8495e07d0cb24b88220a92e8283001a4830a5429909718820c192bc004978e98130c5990550f00e1658035162c0074583e56c82aa00a62cc700c9c5ad43e86e000e2d1f02a60f29c5c0c19f3cca92bd158628018d0b8459c8478ed852b78000904c86cf08737682cb145370001b0748d1f0d11d1d26000268d58bbe022c1dd4251a12a38000c8f0e31f22caba2c711cb2c2555d310ef8c464e1f66cc4d63d214603d535139a29,
0x5217a13cd018613a5ec70f80083541a86a1089ca404593207853acad0dc3d732065da0a0f9ab2c3111ce19039665dc61c8de7e90153f45702cc62556086315542713642919d11c66493043063157d051037a619068c3d667e9b0b6585a878008669850c7ecd96650b2e017a8b5286e1e9b09400d62cbf3d64ddd094009e2c00030d23597c320cb5b6708ce9483009b1602a95445ced4d99ab1f80488b1000234b2ba9e05161f5263438c69e8aacfa53294a92a4d45392024e4400b45c8000dea60b7f86d3464270f4445d51440294589d157442ab8b1a726b37684cb0d4888b4454ad07d1d01cdd140488930047172000221fbc77ce10c5f015af0001e431b75e26e61ba022c3507d0d0bd090622897aac0006f80eb0f8631cbcac7a521c599fa2769295545980012a3223af10bb3d6435468c85e94e30843489722f5561559518000f1367f9f8eab484da520d2d520549515244450a8c24754e51caa8a95966009a2f4000c1cb8d2f81443554e4a08a62270919d6ba9300997edde0f4c9714477015d842a0482e00b00230e87a6ab85311ca0b50c118b5344012aa836882a4c921313224b4008e5980084745c4ae801808922126980088518008564005fa0c0990012ebb2344734fa6c04c187518008d747c452ec004b228a86e0021911c004298c370012e80e2b2691642d30454191600261b630c30e64004214d582aa028b045d8228011,
0x84e0268c2a0c3d1011860da611240a0c09a65687440acc81100126bb2259809b320a88ba028b0016a805d05418422c006f3cc51260c8300132805f61004732c8d4600251900148e9d2268a32a640d10011485e809306640040a2c050fca1d1455482e329316440068a5389aa0036d13c4d560029dd62b219a604c8eb204e31f50c8ce00214c6104bf0166611760e83067d800a35588a204d31e6449911910d301427001049b31458c220a932e4985b2030cc1a138332c852666880a018060909c05567ec31564006021b9f2a7ca306558ea865984aac4d66828a0a0013692e1ed3017e64505c190bc651602d0f22a20c31e798132cf5360022d862c890608bb0140f0e5180e0346e8223f812233883054180a5b800c3541ae7ec15060a81e4cb301f0695d1974252608b30565a0207811432e8b01e062d05c05a6809335618008849b30e659fb4d01533758132305a0c63a06fb21758808c42f0341842a56834142f02246890dc0c6984418eb3c50702d67597604a8332c1d367ac3037d8008c01933642f0a459332c11f60024c86e781a031ca326598624c1116568de4ce81f232c9302558724c1502a7380cc3668b406d87aa06c863acd936428342658008831ea02a04832444a5182414d9c26c5d764286e0024dc62b84a938110316a832ec21d08499fa4d010bcfd56066cc82478e32d0125c05898e64a11fba7a831c4585217a13cd01,
0x2e046cd026c31e616883b8d011bc0c518457f414580f4314c8428c31160a9ce33a2046ec11560caae0608c322c192622e84a8c1537c04c9a061a03a1693096194a4f82023109b05740d1086982293820c3848ee0a48c23a0ae822a32933e5670390e234622bb3d5d81a280ab24743d2bc0f6983441146a16a8b22f86a7b9e20014ebb0841a03a84e83aac2d968685e7e8a020c0f198474190226c3557c04199371eb094874348f0e498222300962dd85aa08ab404582ba1ea5e0334c52cdd8d21782aad01966092e1c8004af0f18634c2194052f2c54551820e40a50dea22e851530440047b8d180088b361a8b07550113cfd23c651eaa528a9a000134b9bd3f011bc25b68882e8eb34a74d514f4a0a95a2a88800099cf42af28c333c0d53c0004179479f8771883b0c981b4d0908a2d11f6188be4e934a46ca8000f660736f4291e2e93467597226a80554d452901a8c00063e263b7c3458da8fa5a0d2d0a21449688cb296cab249458000cbe5ec8f3a934543f417194a0442caa3a4d48488cb2aa9511574d9d20001af52c07ef11dd110223d4509391ea2568d504a2a68e512f442c8d3201822e51d50002a161e49e9527aaa286190f65692d201757d2601cecfeae5ee624ab30344d5a2672122302d8f56990461816c651523a0021d90010aa308020591c924c8008d54a008739bb03498008f6d800906d8008561800894984e0268c2a0,
0x400064433237924474446747752166808b2542289ab2a69551454d80548b0000f555973f1487e90c34c49885112f47a8932284c9922cd994064d5100251600c41cf274733d3c89891a8c2be310c0988e80c649d9383a3c810260d44c8ed0026193e458008859cb014262f08554951015180b0332a308021d86038418a669b600209460026d91b59800896187e3b215109fa0901c04a1994181a2c4192f440044ccc4700176835f602e80b930883d17c050180102c8daa3b2211603b0c2a13800f9447044581200110c30a6d809630482e00205667ad30751090e38a80082558e38c1196232b9d6003e910a46707498f88a4971c4580c4308bb0944f00130e3405d874b8698323785482418ca538008d619facc2d09c06c98542f02427012a631060288e003ad23d01063ac059982541d0bc0042f4d0f40418008964d12604eb1041f2c540791834cf01ba609960a8fe0384c2a6f800ef741d47c859012c65d160ce833cc151fc664324780c731088e8283e0021fc6ec091604a30d49f0010de3567e83de60a90e003bd17320b3303c990fce9b60234c3320ec82b4c11060a82e848300108a306aa8812a0adb0748f38498009069b5e0440d5b0c0d04a2c2990443f3940701be6ad1642c81209418324c2909c41f60358c320c5110244f3b4074251800852193027982a2d05907407407580dc3288b046980a8380c230485e0482e046cd026c,
0x6c151044373b59810c380a83aa780ce30813061a99e5a80e0021907ccd06448ee1ec808d328d341598228c3d1bc09e98b458224c2101acc2115c758620229661edb105d84a2d051415501d603e0c254cd8424c2196069b0348f0194651060683d00a4c29d41443550b441937c2a4220c58f2e38008e4446060c216bc0f898a4d842c78baca407077409368288faa7691e02e8c7a4c1d274d015bc0d9187599224c1d27c758606a8cb2cc192604a8422f84a1b80094f98b0e5ff035a611361490e829341598469101b30b4585abba02cc0049e0d58aacc2d7608a9e0934c52a328de109de03aa50dc3910846f4149a028ce916003dd0600252c4390606ca022c1910c4589221080e7c88e8081469c04af06547033e62502aa80c84a7b9c239640b5988f9831b75822a10e8326c0d35cfd460027f4737825732ae85b236bb214986b2d012dc5511d548910f596c32043f4041f3e4da124d0176429291f23148485501a203138b72eb434d800d8b1000d964c1d3bc004c58a9002f4b09a23e880428b100111592ed89a6c0909a8c153600222f98322f80024b26000a2c412118d19e9d26c3910028960c3d4616a83a9b85a210ca421b54023d1664264cb5161ce88b0c3147c09092a0e88522f468a87a2c0560967d11c002658b0020961059a1a2f803f8b267e8010a58013458f95064400425802915801fa58111002f16a01012f40006443323,
0x40c5becfd46248ee6aa8a220664fda6c850bc512612c308418232828be0e84d26a25a8059116014c580e2ac8caa7832000b1625c93110a000316008f96202438becdb00271617800c8b23d0d9600322d41d1000e96005516005b16a07d0c3f8d58b36c398612cb007b162088be60c83204554d05a201522c0026006338b2278328cfd766a8b13449517a002316a1c88ea2141800a931d4e0b58ca38d111dd05222a40939002a8b0c2a289510ba3249800051229727d4bcc447461ba18822cc28827a623c93910041aa551412a15b494c803010b3a38a5840a8c0d0a4801ac88b2208cb00158cb11d0ad300104db28020901c415120c1d10015ac800ac54611001449b304d8ea83618832c0048a139822302110832cb9c636204818354774330c05118640f03558008747f1ad12a813206930174f5561c2644a2038068649f014c61506048ae00228c7a2290e003e9067e83274d99201640dc60021da7cc09b64ee9e321a2090422f9f2ac05c18544f0b658ec844d8432c004594cff01e460d31c0043c8c1f04418122b41f025c621c60021f67cc11d02467026a609260cd316540d5001102347c09482079534d05d600301761e830f747d09c0431a2719da8ca909c08a980112c81a178220fa0ba0418c320c1db606b301aa6091074d701e0669962c8296612a30c42702386f103c0d260a84523c7e4424d010fc9126043cc0a6c151044373,
0x8ce0021d9001e2930245712502f8e4a0c15d0343f1944424226c9d5602c30baa054606db017862501c0901c200855d81e8541832a80c30240f0016e8b034980aa1082e020cd5a5b8009140889eb6c004234e415b656e301659d2a002a9060882e24d328449d90010c83080994e26ab013060d0fc25065ecb01d86250fc0505c124230c005ea0c0661c04583acca109c05a18364f91024c73e54004250c5703419e2a0e8b415d80cb32e9b404182a6b80ae30e86e7e931a6d80b335cdb0945f3f41810631893015983a6c0d13c5a462ad01260c8ee0304c120954150dc0956003011045da030d0546828b1a758182328a0e6281e0358c220c1103321289e0037df60886e7681e3d21d5620887a4cf129c0042a4c170b43f056da1238440989824070a40f2342f14906a91b2c8510540a905a68289b207933a002ddd0845a0a194983a83814032486e22cb404970340655260ca316619fa538008fe1db056583297800f349f024182a282f334482fb02b063d060e9ce8083e0024cc71f8132340d30b4a73c4981353028e5b61687e728ce0298c8b0c2511c6d9176996b8c0b1993698232ca1e63ceb0320613462f8422f9ba1f8008609830ea982e10e8222108b0d46f3a61800f36449660562f001221309d05660486e868de01d08b3cab047183aa1a8b1050703966f99610830941495e7686e0870c7b218c8828d012684a8e0740c5becfd46,
0xc60481e7e930222605198747e8b03698922f90a4c0521874cf01ba61d105758130cb10dc00423cf586ba1288e5a83e04d4c324ba020c08a1944983b0c35d0940494e56c80cb380ab06519faec091fc0042a6c714610db414198a20cab1569813533ae82220e8b16658426b80d337c8c1042a12c309641909c29e67ac813730aea022fa02ec0df1a44d83aac2145c0047acc1f05444547c04a9895182ba228b1b43f3c55902ec2e502ec351670cb0a50f028c6159075981a0398a5380092019b135ff02ce6556fd0136049cd5a4d0101c61d0742684e0eeb21618211378c2e088cc2221a8b0c718520cd50fc004fa0c4574244a5b676a32c7980a13748b04414aa0aec2159ce9009431093c61084e8491e7cc316d2edb09543555d09104946952628c0e0708c32cba0aa0ac0c9ba2e8217fc004ed4e7f010e45856586b236931b4588a679eb4cb116a324308dd1001277315c35909442941d012642a81a41641731934587aec354dcdd11345488b321c80055205499b09e182e26830a51a0bad0111c052723c44dd06a21652100a0012f7397c5151d44a85d13241800031b4116be6c4c429672d28506613f1c84e8c3293005da4c2dc88021d5480235d0a916204d985642c28802b1d08740529825d8a8955981a0c254222cd94624a0d1001b488e17a0d503440dd035002511620db034d8608b43d2004bb0c151fba7eb31fd1c8ce0021d900,
0x82143c005c2038320a74295034431b6808be00220e7cc11022a80a2e78d302ea6191676a6e0021d462e831d0f4d86a6fa03ac00483cc9863260bde0808c9aa14c3036445d09537014a7cd17c2913d0111c0ff98b5d862878008759e84f4e37033c64d7fc89903fe681093ec295dc0e4228c370854295054d745460c3494413b194617041462550c55863a0c8b11743926109ee80909900139e3a1c0db184b983e168b09541910d598423f9fb0d0594644282510528631d03649510d4d8827b9e20c2d139420c80090718de0488322fa0bcd0d366e88e221454104ba04203e80e6ce6220a306b8c44d06168182ae6abe8144a09c312f474aa3a20440180885550485140085658c2a8023dd0446c9b00114b30010680e28a1566174412208f30017ae84690e811c6068b010c62519c00452ec0066a3b84010e82e0a88626c2408017081e3290111b4184010af3260a9b044170010c8fe002114610c30b9ab16621add03c1c49b212ab055449462ca80e33568b0643713643c4f24c0d09c06618010cc8326b87322881d45bac09d60caa0327ea30150609660688326c955603c0dd2ac6506002215016982aac55533499eb20024d660499e05215f6109302541d366ae9b22c05e984618138c69f60304c13ccf53610a832ccedd62ea093606eb414d809f37c8ae028ccbba0c8b0b458420b9b2cc07c18b543905c1d23c5e4ca8d01c60481e7e93,
0x2bc2121d0d10012993a6068de7e98e00258a61782a20ab3054970d4073a74734798ed89a1e7585253a0a0ba0223882d103ec631561880d10c4509062979522cb9903707fda62e885a8d09d1154315dc7994c40000d1a0d20f146390a71831219833946c887a284ceb2418986ae112802696692c400fa2c1aac29060021de623800834583e85658228c704136c0b4221381a0c534124c0dd60d20919c0dd0e922f31979840106a9ca338415060d1fc0040a8c3501c004454c2f0379800824049b3f7420a83389304418521780084f19ce002f5260321d07cfd9600225f67c80e068b3f540691834d7012e62905c0905c04a98249812ec1546088b0564dd560264c0a1b8daae5d800862983e0688e06a809e308e303541103c2590017cab04799924ca57603e8c5a1b86bec5741b2c11360887e002d16608930647684e70a8008401db097419261c89e03b8c526c3101c290bc05260238c4b280821660893036da034c05098750f020663d06088311fc05898d4983a43800858985e329ce0480d7ba10c8221f82a27800c0498128cad15c0045b8c3f0a4f7025460512c42f025425060693e0370ccabf40c83074ef01e861d01c2576069ce0330c3a2c29d08750537c07b1844586220c83074af405580f630ee862a809b054f7018a6211085501d104983a4b800f94d833ac1d49c0bb1927985b20ea0e0021426ec14070d05562682143c005c2,
0xe42bac2dc85618c88015688e0a930891287e00279460021f465f800864770011887e02830f121a15260ab3025d80083558008e4581bec1db6002dd29d010008240cc8320b800834981a538091304fb1e5400732cc111035465460293056d863a0021726ec250bc19c627345560a930d6181a138d28a407001148b034ff3b412a3d0dc0911c0041a2d0110946734459d24c004220fa03a8085e0aab139c0042b4c0df606e3285580de3188a0263800a646f3f4d813ac0063b6d0105c157666c9f2cc635134c051604a3064072a698008b39f3047d8320f800c04070645a03cc15668288008899fb0751f0010b23c680cb054a7001d4e3035184a0b9fb2cd53603dcc923ba02ac004328e445d1a6415b608db2e5d8636c5442b210e34145f001080326068b1269832439f2ac06e9af5d862378fbac0042ecfd8230c319404a702026ad6610931b558227b80089e1c8324c45506477134d9c3cc3f40b2168842479d2179e2200221e61783a0c194bc004224f180b6c41901418322cf929c4569b4c096fc00432cd188b208830544352682a3034c7324d80090d9cae0e23ae6cc3d79c0079a0c51560ecb02408c8324b9624c912605b8c0a17832839822868300113039144370544194dc70441ce98830c1190844f424173e498c08ba989e1e98e7283164980f632e8309448d1bd05e68ab3047062d01c3101aa1ea8e2e8302e862d2bc2121d0d1,
0xf9f3a00215b60481e12b42273800a1598422380082487010662b4121b823cc605634c310fc004eb8c1153f45963ecd5162324911cdd0dc4e4322b8120b8468a4180b238e8336c150fc2e44217882837982227cc82a8c11160cc30170619260893e002e903c1115c1d000bf41922a7a9ce002b5265893304bf0010bc396809b0748f3441800ac58f0010d239467d80a2b9932c0759b2498221b84247800e14984213852439622c0043b0cf505cf94678886886642105a0c2d90e799ea478008c218ae0a9ee00219066c1969c0629834186bcc1d2bd05860220c5aec1d2618881a738749e518430c154fc0045c8dd822b3812a310a832878f8836985bec1df68088e7ea80087718b044583a938330c051189743d0610b3075da021f8aa001104306f2a84a240b9e021cc404d42539cf91dc004458d41505c415055371f1bcd32658700124638fc0b21a441f07641d4fc004950d181a0f832b381b830e88e0ab3414af4045816d318ab415473b598009391ab114870151702f0619161abb0c5431360edb294974844004280c183a8c5f0846f1e7435e61483030067dd61e84d49d050dc154985550990a541d61c2d0008ff1cee268d11074c16c875793508a988298c42fc6208d391f647910040ba500602a049b1252da0dd010864240b8caeca8021d01c200bc4984085759f3210e4332768b047183c81598928c15160034d19c5e42bac2dc85,
0x18009e45f3d5d83e85798a4ac719a30c11260cd301346004260d4f059809b0879852cc004224c09106442d2fc0042b20286e0287e2ca004420c0913cad967aa80084497404170011093961682e6c8ce025cc6a47800834411d11440d2bc2926002754618b305599fbcc5743a6c4d9044d82bec0909c0058b8c1dd67ec8c22b88c954670742f27498e6854e7407980c0306ab2e53700176a8620c19d0851882a16a833ecdd3628db00186aae21b843a0681e8080e00231c7038009343709497416580de320db0251f1a56ee8522fa0a1b9fa6c06b18409930d7985b204a0e002fd16168b055419c6828f11fc177e3cc5967c004264d40d9680ab0e4ff1c54e55011a625360e86e72ab4240f013e639660aaa03ecf11dc0589853193124270b4f7034661987d01500123b391c0d11834983b4cc150755f022461406a628ee44e8524b9facc004934cd84213842b781b43049be729b0010c883a4f9eb0c0fe98a75056bc0df992650507c351fce913c0e09cb4d91bcc1d260a85506268de848fd0bc00038ec2251e36672094316245a8a1241889aba08b310043b2c20084b180e002094600211d05d08bb0010e9b4061800834d8008140f00146a30590687e0020d07ce5000885d800a2698668011e90e80885ab746f0010485e809b05445041a0b818895088ae1320903c006425b808231620d4604ab3f64005cb0c0d09c0041a2f9f3a00215b,
0x104621061096e0244c327f9f20c0f40188b07c15013ec0451854c7001baa1e7cab0010a93660299e7e930010a897aacb915c005020f87aa4a8de8086f5e3a12e84a6780a0310e32d477017a62740a139fa2788ac05d840111237680bb045070011e830e4370371a020a4da036c07a18e42f074cf024462591f518622049de0480c22204f304640935c07f98e5bf024a715a60ae3014e701506a9a604b30d51f0811713b610b0e002190bd01d68093415180cf310cb4047f0c90fd385c386128c25560ae82a8c4dd414bf019a6d55067980a9f800854188e08c8234c0d33c004574cd8321781a97a1a01ca60d65cf5467c89daa0021a862d2d10354690620e30155832778caa2649d0fc213fcf5262f279360a85e82a0e14a156624e30346f3e499fa4cf5560414c1abf80873c088ca779ca5781c030aa30a541120a8b9f24c004626c21861289dac380092c98ae0ec863224885ab7814189c0ba801ca3a222039794535965426be7420086542c6812860040aac23400b9418009a4d800aa61800c1417080215f610040b20aab0459800f444f0bb2005fb224a0d26002217610068a1f97a0c0047aec05d0010f131dc40422ac09900126cb354170013e82e002210bc91d0790ec82a0c004634c004128c2113c3843e835d9d28c3941ba68e82bcc4d46237800bc618008179a0223800c071801e8b00a1380083499723785285518009e45f3d,
0x164cb00106c8530cf91600219267ec32751800874985e1282e002d99638cb127d8009841707641505c264a08011aeb40644dd606cb001d2e3084d83a1f800c055822478f08011480e06a87a0d0107c2d4824d701306111dc191015983c834da026c111fc005daad0109c090fc00612af800895571ad0a9b0b5598237808631080e808690bc324125f80484c188e0292e003016606a9b36cf1660220ca88a41812538ea864af417980a630483065587a4cf929c7041320e93e82fb3c44226024052701bc619d085183ba0c9ae0fa15e7ec2110340e87e8280e3228d47cf5160238c3ab39eba02ace1207842978d48a5582ba0ae8623f9f36c0529996184aa784200119037618b8e036cc22ac5d760aa812a128ce7efb02b264344aac0d062480e8286e80bb02566a57fd0d000fa41883038008a64fdf68280e8295e002113820c115682afe7ea815831a83064a70547f01846fd7dc2d9001087309c3906109be668b3f4980092a18ae14b1e04a8d5aa24a892cb9eaec1121a141d7b0cd83a2e8833d45ad121424884185c51004308f984016ae9f28ca00876405d2b6d800895420092640503c2688990684e3921501c005eaac0045a23800bf467001ce94e3da006ca4781a8015494e0020901cf5860026506068b0241800be4470010ae319502c30e45f09100209068084e50041a2768ee3022f42220a8585fb220209d0640701046210610,
0x2e5d60020d05c20081558e20c05d0b5a110f880176c8128c004130c158600205d610a34054005b207800824580081698508016e8de15a44a27876824170490ec3044181b0c004132c4d4d88340f0659800be6188c801429be12236543a1a93e0028d061089e3a24b40a0c1d37c004418d0f0f57292e00269b60e83e7ea300104a8d3ccddb6808754e2678e28347f14142eb0441852138ba855d80a4c190fc4342a5f800bf5d99a0f8008499aae202094bc004120c8d15c04b181540d47c00422a228fe1eb79b680a5e0e23dc6048303459baa6c8ae2d204418f5984a2c690925b80087a184e0a9ee0270c4a238724f9ea41440701835670011243f608a8124cf539c04e9885189aa38081306bb075270a90f135610883a6c09360a9ce00299507402c89221aa30d4984a1f9d20780b7348bb08441559c0551d674196fc052182441569c0045f0c4f0d547001190387c0044ccd98538c3d5dcb100084c9b3174e741477017a6d5a60cb30b69a0a73a2a02c260ad1e566f03bc609a606afe04f0c3a8d0157d095600249260f842eb83e6b30e39f21b37a546d003414626f880108ea03a08e800bf5d80088558455002850dc1844910020de61ba004da09440dd001089b3b6d80083599730c19013a0024d1169048b181088b1110021903c0041226688e02a19e60b8138c0047b204a8721b8908259823a08e8230c0043bccd700164cb00106,
0xb3a60abb025370182605399b5270019288136c3117d011fc05418599c4e00224272c59e606ace027cc32739f2ec00452cd4100737800f84270646f3f457001e080e10bb074d8234d051bcc590002c78f74bc30550c0d3390471bb0046a2c004722c005324ca9c80104a3324d9499504400835995a101ad1d60ea0e450510059aec0041a078108440f13d19a6113c005524f800975d8508c45800c041800b045f00178cb4045800844989ba0ed30b5580082598220b87e80162e3001048ae0823503c0550259874b65d9ab4c1de612a004344e425463498e0ca395606cb0145f00156db044274079800879989e0489e232952dc00712b385a8449f03512c3044b74074005821f9fa2b8008464fd460890e100447ccbf094070010485e76c8008951f30353700180f30341704d0a80e1499e002095046429e67ea9a23b800846191e0891e0d20d5095581acc6125c06d9955bf1c10a86e0a9de02d8c33cc1937c05a19744215fc04c19d718532c85367e8ce0022c86b388b2c067182498ca038423b9ea27c8b10de6931442f0e50f001098351741a03cc094bc786027f81153069be208ce0310c22e38ce87b1e8626f9aa6c2d13c0045fcd190b0c2d6dc04a999577426987b28089aa1490489e8293e002b96636fb0341863208a4e88e860ba641943cf91bc0020b319cda0c5bb26c010a8b03546344d99174328c0044aad20853002e5d60020,
0xa0323ba05660290e037cca68e7409860880e100422cc9f1246f001b4b0e1021509c0933c0766243812338096304b3094c710908b4e13a2103c1510e4873b7406b18255852a0ac8424b800b9404b7e392111dc0905c0040aa529b40659cacd01b61a3014dc5845aa3800d05d83a0c110608c81aac2d33cf990010c4303c09906518528c49968087e2e2051610883a0cb10bcf9960021006a0e86e06a83a3f9eb6c6f68a17a028fa0a2c0501b34174064290929780096559f2e78008539c8f3a708ee3294e0023566a1ac4e0318c226c1156108ce8288e002e92626b0e84ca1a2751802307ac3b871836c5d942224a8029176922400be558589215165005b26c40400924570016c88e10043233853a002094600265c610db0849842a1121519c0042b6cfdf66ca83281d1285e12a00432ec004224c3915c06444924e7080215b6003e556b4ff0016ca5e003012dc4d41a6b800854573771800ab4582227a020f8008343f0010e334fc0042aecfd19c604008c599fba7ccb3e44f08020533c2008829ace0021911d010bc444220c115025181253800ea45832b3800834970f40f0e10d03d620a5e002d99247d80b4c191fc0048a8fa036c004ba8ca1760afb3d47f02910ab0d64ed33d051d28c0043207a026b9faa28215061490e80bb3f4981aac374222ce5b61e8150132cb553c4571251286e06a0e7cc8096380a3e26eb00d0db3a60abb025,
0x507c0d1680a2e002a5661280e828ee708b00118a323c154dc05618240abce001cfa88eb60639750d13564a95066401089b48020d5613d64015a85e11253b6c0042b2da6880104fb0944085f22ca00b043f0011290e2ea05462aca00854187c8455800b059812cc0e42a8451823cc00422a028fe1005b26b80086f1a2e0023d43cf910010681e0022105c047180d0689e2d209567e80e0030d4fc234422784a80180b30013293e10ca03ec0052b8c0d3621ac95625a0d1fc004236d0105c00593acf9364a82e00220e72c0501c191bc0047273800c9477154b7414002195077d81accb9460022526c7800b959f00104a8126fa030c004238c053dc0062aeb800a84270340882e7087e0021905c252fc005fa0c7526129de002d511c113fc3e4334cd81acb8008719d31a64095bc048186440d49c005c27f8fa0cd9160218df2ec19e60ee8ba87800c05580b0cd98680e30341742498008bd98b1a42f0452f0011ae39dc0501c057f006f21f270e23062b23060cc33600bb443741802895613844013c8b08d20d21167400f3417064984013884e6c830802a903c005f28c254132c3c4320785411574a09b518008c49813ec176020c2b08010aab03458336c005faa08b3404d800b94d800824bf0290af3001548be0c84e0ba1d50342f0bd12ca0223a022c0043d8d1704d1489e0021196048ae1024935c005a207a0213826b955a0323ba0566,
0x49de25a1d3fc255821f800bc43738417001288b0349f0ada0d560e8ee00231106518d2178809048f0017ee33641800a647f0d4d812ec6db60021f86cb800835d833a0299e0021129cf1028887987a5f8449650f00108c9d25f8008854f19d06f30a4df0010ae353c2d05c4043293809e3108301443910a4df0010a9019056449d074e72644004338cf9360e88e8084e02f4c1a7b8269142f05540d265e84e828fdb62ca80a7360ace80bb00116a311c194bc1d4d20c21c6808ce7eca12a0288c0a1352f02af80187c08831cc08a8020d909420d09131540102ab131e40aec2208015e8b04156d31790623107c00462338009847f08021d50252020045a4b852b847708021927c005120cfd05088440042bace136808004320cef0016091e08bb09d1925919d0166003010608d30011ea0e10044aac2008141f07450107c185ca4b800c079800874d8fa7b84a8147f0010c8fe72930010dd31dc090fc004334c0937c0c4134d01860025553c60412938008a457286501661aa0d50251f0010cfb2b7181a2b81687799922c005da0b8120790a1f80089598132cf11367183a9e407074ef00112339606a6e0022d19ce10603a8c32538724785ac641f064184a3f9fa2c0044dcc5f0250f03d04b5e0032d13753f3f69896bc499e220033116329b33559f22088b034df0010fa306948be089ae1121d3dd0103c092982547020a62507c0d1680a,
0x8028d1bc006020c00423ac191034bf016a62040086659fa2f8008650f334d800844d9a28b800bc41499e0034d1fcd12bc0043aa02eb3d40f08d06eb0344f00130f31e5170010698e0cfb04502afe82a800aa44f084cf0017e9b337d82a73800bf642008a4d73261800fc5e70011ae86a479c24d01b6002454604c3334d73c4d84200122c3e74800492ac1951cdd000a0617064f60f17008265840152d308028976505440910041a2b841100214663b84f90daa18b54d88a8350c86e31226c881a0e4e207800c0518e6ae44f0e11004bb8c0552a4f82a04518009c4ff09ea075b25b8008844f0017e832b47703180e800905370b1a005e22a4570a914a1e2b20993b49f02d06e84b8cf9f620a21160c91e0022106c3800be7da030cfdd6002350608aae002090fd01360035d77c00442b79ca8c004334d5a021b8d23b8ccaa5d88a0c5537c004414c3f074e7001088387c006028c3d01cc91bc004524c0537cf105c0064326682e028be2a9b0e6180d13108354bc7142a439824cb1901886024ba6381a8d054678bb0f13ec873a06e30248f3b74002cabb1d044e596240740102ab131503458020903c2449c10c8b0011e8ce003019011e611d0012c8fe0fa5523c0053b0c09460023901c047183502f4c168547f0e1104198016495e0214c0803002191056d8288f580930017a93384a70017e92e66c8008154005d22b89e801049de25a1d3,
0x9014bf0014286e1889e0024d364099e1321d19c005b253947d1004daa10043aa78108c950ab1345f394172802595615a0d10b741566029be002b513c0046acf800856988267800be58f4140022539cfd26002dd4680eb0317296e1521b66f38729a537396182e8558f00580bb054d8826380086f1e8ba0f9928f800e561a028c09d6109de0a93d93ee14a7250e802a51606008c61800a5542c01308300144c840102bb697a0d250629dd0010e91e0aa004821380084798008b4501908023901c05961120043a2384013680e0681e0020d564e9b00102b304427001ccbb024b710502a1e0c2ad4bc004b3ac0502a1f800ba5d9ca1f80093740d35c0042a8b80081759e2ac00432139f30c006b2b3822b6740047aa78008409ade0029507c0936088ce0020917c0040a04098b0155f0014490e00255260a9ae62bb0010fa361c0041a0780a47800855870010cfb044e70012abce0022206d3800b5407404770010ca2e7eeb0310cb33f4b70dd0c90e7a8ae00224a6ff80088641133d052600223260c5977c0077accf109c0d1bc91765c8800b655872579db8c1898404dcaf4c18800c0a801068acc150048b8c3451802c196002b1061004222fa439088be0021d25c20688038917c69161004aaa002258603a200859997e1005421f8008599a0e0c2052bc95d0210490e0021596002096602bb0743f024100412a08a2009241708028d1bc006,
0x1802897650f74491004c22394017e85e10044a8d0136003ed29d200af42f009002150bc23a8c4970012eb30802cd86688a00bd4d840102e30f698124c34432816411e65a85e03a0067a0f82a2f800bd7180a438431808813ac0d11c004fb0c1529c092600211d67c80e0ea00412439820c004d2239eb4c2008569800f7418428c393fc004358de700140f30010a5311cfd2fc0043a8daf0010a94e56d30010484e0021d1608e82ba1487e5ecb1f40026125c451064bf01167d57fc004da27697e428b3c4470010d332620b8e054e7fe0fc5908d9b30c54011ecb280291a60da2009a41800944262c84d0021903ca009d43700142ab1a6d940128a304108db0015abb0aaa1143aec09660022d0fcb5c616a1109c255bbec0056a7384c8014ce305719b200120a3e0020909c09360a901d63e20a51a3f812a2121505c007ba578fb0c4855a03800c071800a649800c075800b942f08025d25c25400b5517001148813ac110bc5916100432ec0919cdd46002213bc0d5c2a09aad860021fe6db800c1437064ef0011894e002ad55c59461c20054a839aa3744004526788b6c0045b0c1941c754b22b81eb9658006430038c29ab005e22c3c740106c94011cbb332647a82d17a090dc2269b5d800b8498328a41f08a2304c3a5ef30015c8be002e129c0041ba1022d0bc005826f800ba418d328020525c004258cf700138d32a1a119014bf00142,
0x5fa838008a5d80087487001349de0020911ce146002296606830975806844df0010c8363c005424ce103ca106002413dc1b4123b8f28751822678008b4e700112a1e1c8800c044004fa2388aa1697e00211660a86e7cfb00164e892878009a4df0001353b71713960086756c4dd454132c05d0094ac81a0c27e824da401c896e1ea394008248f001148303902a3121c20086646119c006032002ed21c20083699a3ec004e207800bc4400432379424c004138c0d361074122384013293e22a0042f4d3700174fb055182a0f8328444704d808004128c005ea9f800bb597019809be0022d2bcb19600209c6448ce00213c6ac1555c124122cdd3602882a3396a8c0040a1b96321496e3d22927c554008941800ae6d8428f8aa4c006024f8008821b9e01cb1efee1ae60392a4c012c86e028b4010ec82227800ac64005b28c20e856184013a8a00a17180085659bacc200954970012496e0fa2008940f02d6696e002d923c0054a0cf91bc0045a6c200bf69940109a351c1d48ca14f70011291e002f903c392bc00632ab800a042f0010493044df00114890a1b83ba04f3001d684e068ae08bb00152b2e0020905d0103c004328380086f1b1e0f20535d011404d8c28c0044bac0d2bc00412a7800c0740541a0b81a0f9fbec004626b9f34c1b4b28b800bb467324272040028105c0949c0051a4c39b66a9be0023b698e0110aa1802897650f,
0x58008540f0e10484e002d9265ccb00104a3001028b0802590dc5840086640040a03840164db00180885c61c85e0021d1bc0047aab8008a44f3e74005b32c004e2cf800a0418120549702d6e8be0020db6002112fc004254e47565c004ba23800aa4d9920c004520cd507c00437cdd70023317d70be30600a275242a84a0d91b2a64254c82e002add60ea2208755004ba43800a771840130d33959800837da03250041bac3b468827d86c8fd5055424f8928f900281660030112a2b84010a93e0023935c200834d82a43846c80261861e8ce0025d52553709320a40a578d480180a84a52693035580a9383a8652f0010a88e4ed3001029ee002950bc0056a9b9a38c0000d489c02599232e402c8024d864c83681ba00844409d2802719612a004228ca990011e87e002ad10843f0b5142005aa43854536a3442acc004920c2208aca200be48f280221d610f304440742a07800b347f0017ea84f9003f951cb510fd8081e34a0543c004bbece1b600299080844b708d0882e0a8ce002cdd68080e042f576002f901c005f2f3852895570010c8de00219f60696e0022929c004fba003012666b30007d1ed73e8b0244b5100412cda00a7408e800b36585e8014685e0020986d1d45aec200840995e5054509002fd07c0046a6c1125c200c061800aa5d813ec004124782a801c483404df0014085e3282e052ed36128ee162111fc005fa838008a,
0xa159800a54770802f1d044170011a9be408166028b8001a73c3c8598020d661600a8458d802510fc200834170802f9f60600aa45f030041a3b84014a9b0098082e03a2008343700162830010ce328026d663aeb0015283e1005c32c0045aa78008529a6e002613fc005824b8008441aee002d9d00148e9123395aec004320b8caec0041a0c0042e0d9708024d5054870017285e7e85e0425a298e4596009c444966d0047aec004d24ca00b274200b949b40108c3484a200b840f00108db36558168347f0015c9300d52cb0011283e0025190010485e1004221f8008642700104e3001708800ee507080212069f84010484e528300122e8128794010a9353c0041aa7800af540042c4d57001083363c005e27f9024c004e277800834cf0bd80a3e1074aa33800895b7001a749d700b6403217440104aa4010cd3080211d280299460600835d84015ae840116d328022910c10028990013680e2c80e00221567acb001088800b47d8221b944924a005d217800847987bad011606008649f00110a3054983a03800856980081658121f86aac21abc44005ca1f94b20022545c00422bb816a56180c8010bc35fc0042ba1083064bf091b01a6809be00295d001095371c05e191557000382c8728a80279d1300482ac2b4009051800ab467497a005da6c11269005a23f800874670dd0485e0037133c005c23b800a847700116c332458008540f0e,
0x6500245e6002ed31c0057a4f800b04003c54fc0e5ca4c5915c200c05d8088011cf30c498148015cb0e0002508ae0138f3030055a6d2008771a4015afb68023d5027d800824c71b54ad0954ff0802bd1612a004328f81e8a79800824070015686e0020509c0051a1f800e765892638401b495e6eeb0016085e0023576002f947c006eaaf840128a8e00231665c8ae0020dd195400029e21c029d568600854d84dd1fba00a04a70b820051a07800927994010c833f69800aa4970359006020784011a94e002e1d0010484e108be1004120010691e002fd10016496e0028153c0052acc004ea03800964f70010c89122382e8431ace003a963c005ea8c005a22cfd13845f00118b4e0015d10ce010c9b23004434c00553ac00602251d4592a005823f84411421103c1f463cc07400a75d800ef4d701d4080e50240a8e540521c00412ec2009648f22418008348f05100219d60020991744700160a2e10055a33800934970803013610e81a33800844cf001e684e5a98e0023d25c006022c6d0bc004ba838008446f4065800449433df7980281d61007aa1381802c5065ea308029db6002590651a4195226683487001508be0ec84011e8fe002d1960020d15c004423f8168011885e089b236d800964df0d9002690fc0059a6c0043a7380081402eb0011289e002f9460283e00289f60022511840f28021956029ee0021566ab800a159800a547,
0x2e101e8802910636b30012e8a927c2008e75800834670802a907ca00967584a001588ee10057b6c2009740e89527c00064ec1c208e98025d2676008a6981802598650049b8c004122892218c93a2008948f1e49800f74e728027933c200e451700168b30015cfb001b6a6e002853dc49260023907c0043a9b94013e94e0022afe8e35861080110830141826a802297680930802a90bc457617220ea8029d19c0077a3780bcc3744012484e100421cd2f11994144017688e7486e10001defdc028557b005ca23652801868de00279d0802e514011897e3600814df0017eb30014a9ae0027103c0048227800836501361005baec00423cd4f0842890fc050fc005721f8008b4b70012290e0052b5eee010e9b080211561004db8cac013c88e00215c61a8308e3200b7418a221ba354122f8481002c5e6135434891a004fb200269d65004ab4c004208d3700d0120042a3b8009661800834bf0015487d000b04af0f94cab0010a98e002f51bc00584f89c0229062600b44d8008641004fa07800854994011ecb130041a25004ca378088016ae30011c8ee002dd15ca00ad44724698009646f02698188010a9fe5004d2ac4905c200c04570014283e02b348023105c200aa51800aa42f03d002cd1bc200d07c5380472cc0c0108cb401d485e0600aa4370802a90fd22688021166002d1f60020d565005ab2513447d0883080271506500245e600,
0x669004f25394015ef30804744b0e01149301e009179a401088200a9598008642f48023137c005422d00582738000cb8fb804aa0da0082758008645f680215c6d0058a6c1641802b91001bca1e100207d45c020d06d0045b200255b626008249800b145f0015ab308029d960600824c7080279a6002f139c004fa5bb401228ce0cd300108c800a8540052a0f8003f34338067a478008d658401188822884a49c6002b919c2c0114eb0017086e100058551c0245862600987da4014cbb0253600904071c4594012289e10e44010a93405d8009940f2802f1d0016e94e002b1761006022c20035c573804ca330048a13818023503c004334c15260027501d200a354a0091598008643f0014c99e002510fc0a422cc152600249c6100462638008e45800904a7001368b0018088009d40f001508ae00073b2ee0148ab0802b91fca009d558232ca00a646f001228de1224008643f144d8208018a9ee002598600285f612e47213940106c9526c091080155a10e0104bb00106bb00142bb480231d6002117600205d001ca8ce002459065d84614626a8022d668095e00279a6002ed26100493a002dd1074570802e5961000c77fdc02a1923004ba038401148800b64870802511620d30010290e5005036c006036c005baa9004fa5ba4013a9fe5007ea93800ac69800a971800102e4b804cb6cd15001d693e1005921b94011488e002e101e88029,
0x2d07ee580e25a711ed1a8b803f0ec9c006d2d2e53948ec70435492b8001a820f59e005d0b07177c8cab80008119c5584d50e0115ee670741994b800b939dc0178faee003456270019235b8070e0bdc0042fe2e0025ab070060b7bb800b4ca9c0129b76e00580c270037d1e38046b8f9c007c730e015017d70009150b800b1561c0031064e00df0a87009430cb802d9f85c006be4ce00e8eb470014d15b800ad6d9c037ff6ae01268a40019a147000e228b8000b531c028af0ae011ad30b00206561c00ad0a2e09abb5d7001c1ce3804ea4c0c001c8ab7009461b5802cc016e011080e0022550002bb53700163c438049accac00337907008e426008e4994003da2e70091490049b6d0c0073fc77009c459d8021519c200b740f6800255ace016681e0600b165a00a641004cb6c0042aeca00867184002227870084652c01248fe9004e24c0045aa10006470dc022da6500502ad2008569b400286757008b59ad802fd0610016f6fdc0239d0b00493ae600b25594011487e50000bbedc0249265600a4552009a6594018895e0600b244004d3210011535dc024d50b006b21f818021923da00875d800ad49800a7499d203a40136e8400e35e47028de0088652008f6182aa5004a3ac005d25f8008f46f28006c7bce219005aaac0064a478008a46f0011a97e012200814b768020d11c447280055e70e01349b0015688d8028d669004f2539,
0x514d5982247813a0285d0b220005db72703c518c0bb314349691521221a9212224a48a93125a4c494929262404748c917a4e4949391824f47c86517a1964fd02aa3489b21154091264af0007160840eab00031dc47efe16670c1ac60a31842864548892d2622249891d17a4b49a93526a4d48c8a2a2644690117a3b40a84114f404c852280a0e04a80a4c00045e8001757b5acf27f3108998352611a191d2524b49a9352123049a8ed92c45083908a4f482884a0642689520b548d21bac051fc1500a0169854fca00f16660fe9863e6067982a660d81810661054050522268399618aae0288132c0004e43c8f7ccf18586619098306604f9820a60781e962cb80a1b8000f15bf44f2d234686d30b2cc239303d8c19431fa05c1d4e00050e58353d044c12230790cbf1311f0f405a9c1b979b5c155e45ae00cd0991c0958b9524987fe62151829c60f79978c763811f997b81eb742dc14e93c2e0b09e6c70f89064380006de6aa6798e9ea9f0c274310f4c0e2302c0cc093adc03f4de1c0b17aece0828842704dd5dfb84a18681c2d4ad68e2d5bb3971c3f6ebb8240003ab63478f89b33bc8c6b230948ebf015c1b37018439738233dc51c20201a8e1605a3570cb8079b87381fd9c42c1300e231364b722ae5ebb9167036dd023045085daaa5c72487d11a1948c800c0b99c8295f28cb779cfa20784e746999b700048d44643c002d07ee580,
0xc2414248f11121d4788a121a0f4909312523243893503a4e49c9392624d454892a2609b3e658000fd36f11f269b3e45251ea264968c914c46e8a92324e44c92d2724f48489d13f4a080d28a2848393624cb00012e8207bed51a21346c9251ba0e41c8e119a0a4788cd19a3546c8b11d2444988b5242494768cd14d4969391ea4f49c91108a1564190224e42f0002ba973cfe111cb20c882a0cc91f24b4969150ca0547c8092624c446113a4d49893915a29c93d1b2a38c9922f8000c7cea69f6e8d924b2308e91ea3c46e8f52124a451d1c24449892d23a4548a92925246444d1e22e4768dd27a0c42c899a28a8a7a3381a000118185d7f1d1b23f44f92522728ed1e23e46a8f125a3f41e89d1fa4a48c92925a2888e524a4b4988f127229c9291fa1a43086d19216441154844c8f554c5982bac150420001b9f894fed11aa3441c8811da364108e1022394948e518a4645c92d22a4b49691d25a4348c91525a0e4969312622d45a83519224e89da4f46483109b2a291915c0d561aa8000f5ebe4ff6a8d11da3446a87101a4846292513940e8e91da3d47a8f112a2046892504a3d48893123228a92524a4a4968c126a4e49c8691923d47c88110e4388b1064051fc21072a02800065bd432795e9d31944212522347688ea354828f91a23e45e90d25a3747e8a5a274628252624d48493526a2989052724e4469350ba2b49a86514d5982247,
0xaf2f779c494a9da3e54000545896b79b46e8ed1da0e46a8391621148a87eee2a476aea52494708e114b453126a000145810f3ee11a222e86123a2b4708e1544452126a25c857fa85f7548151b23c441904a4a4668bd54649a9352623b45e85b93e9e73c9251c22e4308a223c4948752622649111ba4d49a8e100a09454100008986a83f8a89721e44f91e20d4228a4a2f47c8dd26229caa722929450d2f6794e891aa354928d50224a44092925a4a4828e121a1142a821109448115045c8a90ca41400032ff2653e2aa208e110648c92911b44b108a2988a126a3a4408a910f44d524322fb03673b446a8b9112384728ed232494129012024949891913f44ad112404928cd27a50544d11c7505100019d4ef97ed11374928c911540e8e912e446520a4244292921a29a86d18a2f41c8b50e25164252628f9a533a544e112b44c91f2404808a104a4b45889d2622988911fa4a49c8d920a5043e91917252440945546458000a08fb0bf688e510345c91d1722b44c12124146e8552621f44292126a4b453911a0b49c86d0f2a1288422674f90da0c0004214ac87b446882513944910ea3d4948fd25a4b4748a4a4744a9352622688fd2724e49a85911321e8b552744393600028fb420fd5a0941289623a46e92514b47e92d22a2249693122a4d44d50f24548e93d14e49e88120b550da63a70a14b84119ee368311aa3e46e8e11c2414248f11,
0x60a3983ca659d188846a086336049b00051713801da56380070489c2394b2ee057f054dc22cc5632618e9867e64841ed32efcecf0027da37038c6d83829b9ba5c3ce9f4ee250a3ca70006015aba341880192ebe497c003a85d77af0019711f58fc002c792ceaf000509990dbc000a752e86f2cf9f4b3800151846f5e0012ff59e878007b2b0a2be000bc55d49f8002e8e7aabe000972380778001bd56365e00062355ef7800392d7985e40de0da71a6aec7b891833d5c5970674e371f07d71e053bfb8b567fc1c5f97982e25828a971c5497ab8b6b781dc7e8bfdee36121c171af1ffeb937e7571c44b825ae1eaabec71b49e85b90d6e4d1c82d6172e2b4f2c871dd14a83885482ddc8e79efce2bfce3f720e2dae38e62f5fdc6fb743ae3a49bca71e5cc59390c7fe3dc8247a14e403d39971869119b946d1c15c69ef82ae39f2013728acd75b922fcea5ca27f6f8e4bca2f473334dfbb8d174b55ca284bf2e30681ff731b6c2eb9dfaa995c7efbe9ce4665f1b7200ef6eb927ae689c67adc8ce31f6ab571e56865b90048969cc26452ee333eab7739c900bb8cc30c49c5faed76e564fffb72bfc96cb88b795b5cba57f6ae7cbddeb71b0c3113800135a1f8be45d9e6773381402b9102d57dcf127254e0004fc42faf8001226b643e0004a53234fad468800041349a67c140c8d9121400021750467e223145c88ea278800046af2f779c494,
0x2a4968490ca258896a114988b92520348287d94a45ac8f2276549361080e42a81a20005bf9935fe320645a890a2143ca922054012a2c4f51494968a2222880d1b23349893125a3d42c81d03a2c46a92906ba4288aa438220844000a1b03007c748489a24944a8ed1ca29488ca292871117549d1c24c43e93113e45084d1e23b412895a26e8b515a4242a8a02514588222483204188bcc0510a4188410c21b400057aaffe3c2a414848711d22589212023b49488724546c81109a24a9310722d4968e12624c41a9251023a552d14e4508d552846a892a1f549995149492e0a82510003160e436a8e2000108826a5f4786cc19c63644482513aa968b911b228821260e8b034070148701404b30021e0b1c970c479666c33c60df184112a2154c11824a54c121a0f492871262272888a4d48a8fd16229881554749e8892122f44450aa2688899094bf0440abb0c2f7819c7e4cc8ab0929823660df1834860d498b92124547692d15a4a47c93125a0744689ca41448514b44088e2494828950aa3242c8f917250743926a6f82207410811961fc9587b86919b49d9856660889821e605198b106f0e42503246440d05a3644bde602b3e003b90a399018b3fd9831e60f018254609a1815e61231887a2c40ce86acc9d5602b4e000240e09cbe6c8cd93ecc2d330cd4c0a9303acd42d8608c5e034fc50e1b332305e9a160188660d47be60a3983ca65,
0x81d11a28082912c498c98220d60c6d3b84908c124a4944e8792523a44081d2123f49689d26a4d4489352724d40a8a0a222875152490c8f37d036f5161c5953a40689ea4049689c224eaa5a4c45a8a7a4949e93d1aa3b44d515441ae8170ae52eed18a4944e50324a48492925a4b453116a4c49093127247453921a4f40e8611c24044c89552544891394406b9cbd719c34dc7113a49445904a4a432839252224628fd0724a46e92914d496886a4f46c9191b22a0a94a3444f92600022a357ebff2938e234460a9ca194548b91374028b924a4744e920221452117a1e47aa9e22847694926b25aab005301bdc61cd2f0746888522748a4a2948f524a45494931262484948f554d44c9192724f4328c50ba3644ed25a4244cdb0c48d475d5a4947691d24a4a45a92920a3f40c89120a4240a8a624b46c9352524d4228a724f48a93d15a2b4408f915249a82d10215718f549d0ce56c677992494488962a5c83924aa568710424945052324b46e90500a25a84d10a0e4888490232848490e36c091601a00b538e79c8b8ccaf1e4488f911944ad05a22489d2280880188b138496898a4644f926a29449d0724e46693d1aacc0d862c831ded09d5cb98cb70344c8511222228a423943292113d4485065e81519a4c42c93505a4d48891d04a25487d2722a28997634f3087a7125d0f4c418662b84a0148c8855064708f114644eaa522a4968490ca,
0xe49ef8e1725996f9b917e85adc657ac32e2f89fb671f6d61fb90c018c1c81b9f1ee3d6788f733e5333b8d0c89cdc7bbf69ae5a354af7269bee339734310dca6e9be0e4c10baf72248e193911750bdc89cfc48e474747d7304887cb90fc48e9cbdc545ee53a89c972d506d538cd38ea9cac0eb8ee5345b0771a43bfb39168c285c7dd8be0e4f2f2d671fff007b80010ddcb15e3d61cf072da4cdbb94e5d8c1cd132f50e35ec61672d25ed5398a25581c00087529caf1fdd533b99099d2dcbfe3f62e5ac21e772eb536ab83b8d2a9cc13d7f0e6daff6f71bc04aeb8c6d1299ccb4c848e5eecc627141b4fcb976b1ba9ca3913a4e480deb5706a7e9939d9812b1cc7e8b3ce7a4ac8f737bfcd2b957f532dcbec927ae46f5e6373cd2206b9ed7ecc1c9f5ade4e0004070317f902da3c1c0009d0c0edf2e86f2877a7000241e1857c2aff91a4a45a800584b1736637bc715184529100010a5982beb513f4848a522969050b21632889de4a26e8e91324108a5a25880010d987540381c05463365471b8929b9e7292902aa308a5a25e84114d4432b21f879292524a3d46691d54b46c92d0624844f92724e44d90000aa8be3ff3e8151034529549428894a4c4988ad26a26c86d54b4000280e3e6bd7a3c5529252a1489ea4b4988ed25a2043e82d13b654153245680004ea1efc79c46a88da264568252523f41e8fd5384548a523f49a81d11a28082,
0xeb12435d8cccc73f42eaa4aa5a83d14a44aa95aa628e1512499e22a69873ec0500058b0003f864e31260621909a74780b22aada33b879185e749212423554cd252484048c52524848c9291ea2948b122a4c49687d26322c8b926a4d49a898224e9411ea404348f125223c86914a44852aaa52830443f0015334dc444c4256609f9f33e46a8cd1ca0246892910a324948e92522044892d1a2394368c522a4b4408a5262294988311ca2640e92d1124e45e8dd0823a45089b22a5419144482e8ca4b8175af00f9a277f88536dcee7986a12f31611d312a064309291fa22492924a0645c8a90ea4c44887922229a8b112e44f11484729010a23b46e89324c4988ed21222a89128a074a68e9119472cab3a0c9be0ec5d58baa819b0fb182966a1c831da094408c11b23643689d2104515142a1e93514249c86120a256a91a2a45a90d28a1942a88b2035475553440d1185370e8ec0f9c720d426a6a64830a30c1b6302b0c0c732a205e188aa3b49488913543483527a3e444150d542514341e8952f7804ea920e44063d598342620898b16518845cc41b860691895092184389410c21a48088ea2728c11216370975175700023f64bb3319f7061df9a8002bb39fabc000aebd9adf00127f17c0bc003e0b8217f000500696f7c001eeb6707f0002a59ba97c00125172ccf00048547e2fc000fc06053f24fdf20b8d8c0195c6adee88e49ef8e1725,
0xd40f1c470ddf00011ba17f9e30d3a697002a434b9e29bfe2caeef739b8c5219c4a4e074940121fe0b93e1bfe788390dafba6af2113e48692500008d88123f5083913944311f20001626ac67f2153944c920227088000c76af98f769050ea30652d042a3fd3e6db8d49290914a49283114a24c8a624d4808852620e739055c7d0cdb72eb91a4540889aa260a89a3049ca8000c504f3af08bae6c83918a4a4788f925aa3e879d0a54034662f72c3361ce110a4544489c23f452d15a29689022554b99294461d6fd27388ad1f22889292322968e126230545514e49c93909225e94904a20e5437439c29b4e92a97229481914a452593f4449160ee8000ee7b2adf0281593e46cea5aa6a93525a1d4509910406ca7320005e3f79bfc22a369b31499fb8c01a64d8720d349c79142484468a50124a4908051d24944a92d26224489912e48689ca4f48088eaa18939560004730f02bd72a7a8c5172294808d1232a86934e553d91e418a2cc026f203714e309d4d070374e513a314148e922a384868b90e23e444869108438892a1044650fa262899aa82c318a17ff5e222f48e8f11c2174949292523a45483d2522d490931541452126a4d47280908a3644c8411e24144f1e60003f411f73db2232aa524a490aa2229690925a40747d0fa4d453114e6435062526555961283000391b4ad7ed554964310ca0d2936108b009d163e4470eb12435d8cc,
0x8292d22a1a4748902218888a268a9da27e93503b29a86922aa5e831162a2ca2e145460abadf9ab08c98326604f989d2124a48a8f51fa3548a8ed0ca27292d10a384989291ba20ec8322c5954c446154154dd55c00084baf9af97a98317918b0dc982e265940a230823f49a93517a4c4929290324e42284907a2688a127a0c095295e700008b537e5530a2cc4001813703be000dbd7295780030a2f201e000b6ae54b78e05cd79c99e7910e37e449c711831fb38876e6e5c9167e64e3d6768a71a01ef238e68e1a9c7c6a00ce445daf37130b59f38c710c09c826ad24e34256c1720f09c9b887b9ed1c8b64efae38d59b671e7756838ca09275c5261754e45cbacf71f64aa7b960e8e41c6dcb274e387c5e7713d61db3b545711c556f1c6d5986ae2f6b46972127d27b948cba39c8ee2c3ce259a66a725fb733393bead59c9946e1ee4c8343d79095e35fc24cb8dcde1f5c920151ee5396a4b727648843922fe705c6bd8b34e51c5520721ceb41b99a3e875cee47012e3918ea17288b9c7b9456d1c5ca7f9d14e1559f9070f234fc5082ed2731ef766b8f20d14df32a385302c86e20a6a78cda5e34e40c92d2708535dc00045f35bff97187ce5c0008063931f11c4c9438951b1e2fdffa9b95d914f5cf459fc8e6aaecb47090367c000467a415f87fba2f5c3e8dc709ce87d5c664dcf047309edc478dbf07aae5b5c2a8dc7002d40f1c470dd,
0x24941525456c94b20003171ae73d2a4549292114949492514a49487554c49689eb8c61d01214731ca04c13f32682cb454772246085d1d32348fd14a74ad54d4469069489cb0c02cc1ab724830c3cd270b54a12532928b1747c89f24d3dd62248bef3c94928e123a0545a8e521a4048e9251c20144093108a27291525a4c48a89d27229a8a722a489da2a8e300028f6bc35e7106248de8e889162474388a2a4044a5d06451d06308a3a3d43f0001dc4ee83e400643a121145111e21640e92152a43caa1a264988b4c41a3b214e8c20b8c6122bee05528745d6684905092304768b50e24348a8d114a474908652122a45a83125a0949693503a3a4909391724c474aa6225480ea82504068b5144c51610d30a42dae1c4b4d415c607a0a22eea3a3b43488923a494249292524544cd2424a4968e925208552123a224948651622046088526a4743482507a2144888d52c54111022243a8f9462282e0616c77ba2f1cbeaac79164ea33841a8b918a2444485514544f10fa47552923a2645489c329a8b518a1e440905a15422a9ca22a8f5136430a9a21c4a8e86a2b88d91f10e24862c1cc620893110599b1944091fa2248a9250324a47a89d20a2468ad222184428c91ea1b44c893a3944b90320a449114d441d12224692d53246483414a298e32107b738bb9c8580c1fe324a4948691d1d24645490d2524a47a919122424012a2c8292d22a1a4,
0x72971a01b4a38c99c101c89f687ee29cb7fe76a84e1b1c68739391a4adc5bd5e5ae41cab217275af8db8f5b4a6dc57eb172e4602a1072889e1405bfa391d40d35c811bf90e275fc3d7bae9627789c5bbdce34d825772779ad439a4187a778847a77ce45a4b6571e5a927b8d37c271c966ae7ae0004b4c69778f35ebf5c4beebc6e6aba38b704ea22db9391b3e2bda05238e5c3f15df2a7895bc8e4e3b5d22872b7600f3800b666debba0b3367c2a64e0a772a5e0cdb8f5b87c9b7e1658515b9af61655c5bcdff14358a1dc795ede2ef552b41e8375c6e3409e782abe004a79a39b51bde1bb19a73a0443565c000421ad6378960eb21c0009d9109df22c921dbed637314908354a96f70d23861e5375c41500011ee645be29871f9c2165400045b697ffc3444524a4b5400061388b2fa874d9130484a92200768e99c36cc1773168289f2aba32240888229085525a21892590082cab1ca60dc7494788972262ca5a268aa32a000352c603fd722d492834b46c93150f646d1184b096de1a8c3553d25222a72889a2869311e229489fa24c94124a23e9f8fabc25474941e92123a270ca324b47e8d126aa9ea9b2a3eff85ab85b9ace928ad14a4746a86d25a4b4531d324868915601e41d339e61b2e5491d1c226691109aa54ab3448c832e4002a6603dc412d32618a1e8a8d153a4948e91ea114848b51ba3244d114e45191ca50424941525456,
0x2064408ed0fa27a91112045e91511a5481183a8a833d618000fe9e98ef4c81e4c89913249485111e44211ca25e91d173282aa5a23efb0002819771be8917d215314008e2c4c88da3544f15444328b1241a930a41aab8c000a2da0377b3442bb464171f42ea8924a47091553444e5042a8c875169a87d463281e18ae1bab9a99eb1a65a12ed2516a414548d509a3746a8892524845e86d000acb1e2a7a90d932458ca4e414a3554170ff45fadc384c448c7215d3167eaa3322ea8a30c05128458322043e92112a3e49089d1fa2644792522388b5d674a31c42f0baecae5cd2ced9ca8d2114855059484789251fa4349280924a4a4269250d24944f11624b44c90d0fa24e82d54c41a4221898e00025e7ec23cea0c1183226aca552445e921242164728d524a0b45a9252521646e90d14947289c22847e83d09a20281d25a1f4169311d244452a91a002916878000ad273b5f1ac30654c59722949092119a0a43289123a2b48ca9fa2d48e8a11b24b4509091723d41a8f102a4b45489919a39406839032a38ca1a0548ca4e000cd992eba860c98f8584ae64161826462291abb219648522a4d4dc9bd0254c128c20a43022cc5351523960213d6846dc63b893ee5da05d0719b77beb8b2e66a9e022c3115d2b76ceb11049a39c84d773ee477961f71a6b5deb8bb67635df20f85ba7ae6e2e7e4c974cfb10d0f91dc63396ace296572971a01b4a,
0x84bec070fc3e662d341427059decfdc234cd8274e461a62c95e0152b6538cb98a0227812278a40e264ed551c558850f7688fe10c7dc23c1618225f842d9672e11467cfb0a419caec450bc28beb6979a8115674a3e0002588d323e0bec4c809237dab3e03a86a738921c8220d055fc468446573fa04f9380016ace7c7e74d5bca716ace034e37eb91a1e340419b20c0d1074e710c05075c43a3295e3de2b0e3be4a705bbe395c538d9a0aec3d51c00166c2733e385c642ae9e7809fe2b7511bbc2441936128320699ea4b8000ab1132df1cb8e000220d818bc72a80e93a2ce996849ce00031154493c2aa3a52a0583e0638c59c0e8c8d514554e123a16dcbda9efa4c4963cf515a4844a916a4a45489b2004db3a5d0ace187b0b800278bee89e72f8000804ff86f0e8fe888be648b51423945290823b54a912aa0002938d88fc5a6391a3b48e8511415471503484ca7a26643b0403970a330fc89a68a93467599a28e8a524a446910b44e914d4428972a44aa6a534282896fb871188268c584aa32a7e908a0a334928d9140452d1122a547592d4581e26efce1ce6a10a304aced8722c212dc392322c44f1182a9692d161ea9f3244c9ab202ca759393c9a31952f4648c8bd0da2348284911b4968983a3a85113944484514e43a88d260003044962bc49cc8744547929d212524844e950e6539d6000374ebe2bcc223a2a0c21102064408ed0f,
0x20cc424861798a2c61768c8a3a28cab2147689f21342a929252064488d9101553106aa6888fa1a54e51622893b0c70db57d788c86a38451551448c8b4645a3a4d0993c4929252421841492512646eaa5a45480897a2728b1c64f903c7edb1da78491501ca591955a124841c92524a3e434aa5a3f496882a3a44c8b52624c453514944088fba8a86105c1ed8dbc78c8b44488c9eaa2ab348452113f46892515a434929291824a49492d25a4b45312624c49885d0ba0d49c8b510b544528a4d2909c3edb9b2779631bd19264c899a238a9bb2c2941c0b92d3b9dc08c1a330c5a7a414428244004232002c9d2802a926002bd1aa4c0040a2c0709812464c492814260d7610044b4ed800fe71840160f308280c08b3108b0765844ab6d8008b5180acc0055a0f97b20e87d408230c932c417001aafb084981b20cac90da8c1903c00458cc6f1f1048de0f395465e81e00214e6239fb2282005da4d0193e71800f042f0951809837283e12bb01c26785d3a088ee00217c6a0482e06f301b068521c004122cb9f666e31c502ab0448f029062c472ec1dd2f49811c302e4c7b4c21465c80e0214c620c110fc007ba1f80408b0bc4cf105f7808ae057ed7cb8d61a4e2bae412bae4070245f17b18401ca7ff6fee3aebe6c77e8de3d65dd0b9147f1a1bbc15c5a538045588ced5467eea0aec3d19c1aef64a7142353c3e8f2147126351c184bec070fc3,
0xde6829b4140f1041840186f6ed9a6729017682891665686e16576b33a241f4141a0b21e90e0c5f0293ac4191b208e34149f0316844dc800c5f394ff00013b036b9e1937c285f97b71c9ee142c52db8c718124146889d3aca511c1f36df3774f3207501161e8a0acc2117c23198a977edb4141a0a404df0855cf09cba0c7910a038c32d0db61828c023c342f0061c139deaa18ab07449107c1917c26db65d774a340419c3a1483e868de06547e5b89e1e3415df00010fd754de4d61cfd10de5239dc52cdda0a0cfd69cb5102239de8fa384c1bfe808952a07801deb92f183415ef4044ed90b1b7135c4c0ca7434b7494928cd2524944e550f29c635d632c112dd19968e9092524a553125a3e49488000876f523f8693e6a841252354929250da29a80d1106467c935f7888b10427434909292524b4948d911d47a8923a34d84593cb437394d8cba1c8ce4aca4ba9290921a2b498935950418fa79748e2d01d0d060693e9285d1d249651d252a929351224949b0fc853bde720f9220c2d20a13a326cdd2601262c5891914a410aa5a2044912524d44d527ba0c8300019c54b63e0d03ca103d1d160e87d1d22645290f21a494e86b29ec300015530887e1905cfd5680f348652511645011da32648946a08cd16ac8b0001170e2dbe2510f55a322ced5474da42a0aaa024a4928a5246400f62c4c894a10492aa7221ef30f317cedc20cc4248617,
0x114424891223e9310b2a1a8a3aa4093d12840f1089f459c658c07147515e690ca42214748f11e2455525152a3892d54c4529310aa23288132769011274170001708537fe5510d44c1f66c8b124a13452925214448525a464248e52224c4968bd16aa0c88da4b453d0921544150dc0002a1b2fcde7fe7a8fe31f2ce5802053610044a2ca0087498e4846d84010880dd07752008b5580085440501c0043a0c004b203842ae55800835582a2002455602a9a2a0020515c00472ccd1b610043b0c0041a23800cc44d113c0046a4b8c69a559b2ec34412ac05f185d109b0579809433687e002b5b60490c1acc004636c29901766d976262a10c24c491b208758124c3b453a0ee301480cb08358d6a138d38c204422c8591d6d84a0c4156348b0e10a9b075189aa8085e1623916088be808b1e4d8fe8e5985b214d300116831540703550146808300122ab1c41812a1e87e0294d2a0b743106088b0445f00119f301c0917c0451814370441080e0388c420f833ec5d5621aa127c0489877582a6c1919c0051aaae8a526c353dc048187a981e0cab0779882ec06e98241f0547f001108b30747da656b32d6505d61aa05102541125d05d60308c428c1517d090cab45d8eaec00479ccdf074071495880e048be0036503d05167abb22699faac0055a6c391006917a0ca9ea33800ce6413062ce9d35459e26c1531c0e659ff71ee8ea0ccde6829b4140,
0x800e4294604b1e00231903458720c611c3a82c86b2c6103c0051a23e9b07599ea37800d44587a0cad509649d530478833e598d21b9aa0c49d4340021406ac551682833e527007b65805f176c999001697a00212f1a124b8008d21888a0c028c5c8130c016c5a9e001f835b95d1c3e0002ab5200fc5a0c3559c5d36a95708ab1052f01aefa45e034cf5163288d2a0ea1e0c9c762bc141caa0a0cb916148b084374244f18e825c9d3a13a0a2f888b2d90e48071b86b388d0e1a860451a84a0786277a1a8d2923a21f54c11bc15e74a494a80008a649f5ff0c99226c831e61ea7e5c885a31640004d0d2037be418b20d1109c4d21a224aa42200876c9b95a9b1e8acb002b961664a92623554a151b6f71c5caa338324ba324d1d003d4b00248b53049692d54b494c8b563148e1d46eb8422445292521c54c526228eaa82232884200010aa32aff052bc9522bccf154a4521d234988d594c41803d5076e9587638a630474e1d1264da222fa33290889232494949051522f4949119000f16a968a82cc00044e5281f8841bb0a4184208618ea20e831642f4745a3a26a82590c652d068a925860002287d9f7e236c11d4565157684ab334928d512a44d993449a83d1009d17a66ea7a8c000547d9f67d743f1a40f4465a3a292925149549110a0349484554d43480914e40488ea0d4da60003d697dd3c922b89a2d19869289f224e88511442489122,
0x1524a4a482aa4a2c4988552623549a915518754da6188fd0bbf971a224354511222c1d54475913a8a8b952859932494668a1a35488a91a4c48093154d49c86507c0006fcc7c9de5227ec011ca315540ca43d10045220a8194610040aa10bb080209560021d03c0d50012ef323400235160c9b080205760685d50011485e00251060021153743f0015ad30017880e02f0c9e8742f0013ee303407017063e40bacad11e4580eb24580085c992e428005434c004520784e87459924b8411261d063822137c004e2278d2855d89aac7b4e28cc95197404d984497365580db30384c62ec59060e8fe07a15267682e2d2f1906418120ca90d2cc0531a5518008242f045d81a347180e033d205b60883036505d6002f90604e85a4c05567485e3ea41460a830365822274930017ea812ccedd4147cc304924eb2a0783a07a0aac2190010d7313c0d03c7d367ec800b144b5060694e7e895320022806ace516169b154a7016c61593b416832c542517c07a183541d07c1990148f016a6690bc5d03c6504acc0051b4c1120b2c8d0cbac212600261064eea020e4586220acb2b74a109c04e1d07465162a832f44050dca9f6002f992649822a64e8126cedd1d642553469800c8484c923a5aa98203843282fb104449a6003959044992aec196602933c41719458095334fb04441120a057196a0d0501c0921b26415a606ca0a8c3523c004800e4294604,
0x208f30444f001289b194982228498c20cd9b6768be0338eaa1790a4c7156068ce5cbb0011513f60aeb0a750196108be00220e60c0d90b443d464e930a6419360e96e08a1da6cc090d24cd946088863ac31060ee89a178009f742590a748150d550106128f9465c8832538009151f30c5580a2c15167e9de03a4c3a0c75d04542153e642d49c59101e870905c35c63c8fe82c9daa302e59184449d07541d20aecfd90247f405181a8c6343a8de5360ca97a0c6916288413dd051404d80084e9b30881a893a42a92a264584a2783b8ccdf60025fc7ac155600192d770444675b39571a8d563d15668e925122207371aeb8a91ab2a214a0e4edb3f4193a6ce12232015dc9a38531cb8accb55425874949492d1aa48553100731082e71876c1d7dc00052d7590f8959a026c2d23d11768ec8d224c8323418f6a0ec6e3951d44b907c19462283e8adb4342a9011f3258834954497f4ba7848910dd0db64ca84a28ad341559ba4a47888d24d449954c418000b985858f0683e38885a6d19232ed2510c47c8339658e2d302aef9866c831761a2a454da3a8c6d24a48452c8fa2408a42204e8322c55ae34578e98e8ae9eaa02ab38458ba494908e10424449292d14c4535518548966089b69d3bf49a2b2248a2aa8a8f1768eaa42a5289fa4642690d51448491125a4a446d0aa27cca82296c30912549ddeaa8289e6ed34845a424949291524a4a482a,
0x6e32e64c81d612e34464e5267a8d9f68e8211422849190d23044d1123aa2c307d32d21f0a43892a86ab4575a420cf124aa94915252284931262484389351444308891344d80014b160001a6add57fc2333610737692e80239040108e81a8ca008465840106b30010aa3080231462ca94012a81e00241662482d3602a30591080e10048b4c35900114889a2c3d0600219a62f83aa10043ccca70010ce3066415d00108d327c0059ba22bb0f44004aa6c0840a6c410600249161487e40e800ae41852179224c2008c6d800864df00110e800985d83a0f962ac191001049b144d883a16e33b440042a63822084980081659b2ac0526129300158e81a438a2a027cd6aa14a4110a4ef0010ce8fb4cd111ca5116514830e418da6f87e835984220483e56c30010c99e002f97608b30355972acc56682e8008e649d03c955066d800836459d676b317718a89a49f31798268f758220c410fa4f8008647f0c106a83b4c11167887e36aa024d01d0013893384172b55833248e812ec2656a6f97a084980098427105d8ba4d05d0954f1667ca3015a619563686e308b4171800855993b276c30959973a4abb17560b33f558220795b20cdb244400462eced05cbd0fc2910015e8b044df29420b33b5d800d16431162688e3a10b3414585a038232c0054a0b89a6c119404d9eb0c25f60020d01c1156668b3d4171f4980093440db610888b208f30444f0,
0x24866c0903c0905cd9c603c8c2ba08a8320b81ba2886e20c8d09340706641950575912ccf95634231b672c8e2202db03658636c3d160300c43ec1d365a84e0230c360caf07447315d80085742d662169b03458238c19c60881e1c28d31c1127c0055a0540709443503d0107c00462cc758606a9daece1d1b65812206bb0138629260acb06640d4646ab1344701c86e176028cd1074984aa04a30a442509a21ec81a4f809f302c832280ab02742d2680830a5181a139eba028b022a65d167eab05542d47c07b9836183222888320c11068094e00214064c2d541458120c190618a872a36839023ec0915c004884e983bcc214dc0c09b04cf0374629562282e068ae108a0bcc004a60c571754f026e6a9b68289e0688e10ea0a0c0d218245a0a8c5107c1543c04bf165d26208715165070b45701bc63f26cc6907c191064425561a9ce088812a02c0fea6d611b2038234c292dc0592445210e2294889500c545884d90217852a2ea80098b50e4ef4a4248a5a3244ca800095d8942f2a8ae5ca85a57a028c4126329e877ca2c374683125421b68684e8acb2f462e9622c5521502386d25cd54d0f2f4571d5421861700265b854180e829090fce920b28aea2bec2112a2709290121a459da25640005cf5d98f89467304983b6c7924224c887a4b440c3110cc3f9c4acc2f02441507d0d54455a2a4661a4a41494a8aa4c7182db73f6e32e64c81d,
0x5d0012e03963a8b0b6582aa786a226400d59602a45ab02d3160c00cc5ace7e93007f964cad12a4012a2c06c803622c23f4b05c002c5b8e3088622174006c580ed98b5991a0a4187287852ac65167c899a3855290ca2048c512a0c0a598013161f86a8c4105cf13688ea0b4cf923a2946a8b914c420889a26aa82b2002074f5c3002196a00222d180268b1612a80404b00028b367cab007dd64cf9d3b498040cbd007997200c12c00c62c401c358a110025160c44003a58953615b55deb9d91dce1c958a9ba4450da60ce90328aa34654e123a8c8923a29492923a4b496885001a8b0656b30023962000188858c1fa2a880cc585660082440053b25004faa06009b40cdb0014ea800847d80086558008474200b140021d07c200a75195200130bb0010ee80a2c2008340f08021919c5745225ceb09f200513cc0d00aa1005032c0043a3f8f8b440020d09c63472a60a3076187080102931544f0cd608b00132a812338320651edb0641f0641800854df0016a95e16930010a87e002250fc115035d9522c354523f8cb6c004821f9ca0ba0a0190ce339d012600229c6a38b49055846b0457046d8f3202e8c128c1d11c004238c5aea13822338008a558122ce50fc3552a7380c4308a8ba4c0d2640e8122380d7320db1a5d8a2a088be00221525749501c1951640484e002859194cf1d10295e0aeb0110605360a8823a1491e00224866c0903c,
0x1466ac31640021503ccdd0a618008964299660930944004e2218cb00142a3344370010ef30543700122db40422cb064d903214e812a00225c61ac85a8c0043a1f82a4c004820c1d7612d31c61972a0024d1064981a20025956108de0e931512a9fe0021d09cf10612c3001129353c004cb4c259604e31c6400552ac0d23cfd0600229860382a4b8008340482e1cf30451800ab55a022c09860032d43ce1960021905c2566368ae00235660a83074580a0c3d0122c9d17a1783ba15a09d642d31d74f176002095094bf0a798008c4271645700113f3e606a5e0da1510a91abe02a30d93884e1098e4e83001f2c30346f3f4372044005720b89a0f8e21b8008c0189e0883e3e83e0260ca21381a0c51042538008745842ed0591943739642c41a2c4d01c79967cc8423b8009a45993208fb0f407414d800966415d075d81a208c33d7d9e22cf1560021ae61b8120c11060699e02d0ea2ec1d360ce302658124c3507c4743fcdd8ebcc159125071c13a8b7b742d160aa8626d0151c004550c19226c21561ca8e5ca800919981e1cace1f319861ab313482888a215411160c830444f237d80088a9eb032c1d0fa8c1909c2194045f001295393c0d018354911184505f6448b0852701ea6756682831c4308b0645f424af01c87c116080302a13743d91d51853a128812a04a3034173e4270012e936622eb0759f001320313c1555c05d0012e0396,
0xe20c5d56288b2e40f02086351dcfdc60028d1254585a0c253bc505138c2114041c8a0a2cfd46288308457033661de61e8b15541152764052fc004630c2f304672c44702516e812202cb0d41f405d815f33aeb08742920a1382a678008e45873a08ab054270445f027e6fd0626bb054170b4673e40324c8a2c2d1385182aa1a9b0774219375981203a12cc95900125439630c2e07c4c6a83a1223819531283104985a9380e0332a8364def41459fa4c61117492807519041707542103c250680830073178cf92692895245440d19803d16ac1dd6002e2c425d0c5983b0c3d7666bb314d84a4844a951c45010008ea18800c4b90e4b70085162d056601022f180458b0bb24c8255018c66d761885e5e8333559e328e8cd23b28492119a1a5469072210a8009ba194e288ae0281e0ae873a22e810036c90e3c90e82bb4274f1032264948a51422a41481d12f41291dd00105a62c1f137402145bb3f598720c3510075166c99767ca9aa32400ce2d52912143aab1e400010a6c09cf33b31da4540c8350801a343400bf74055aa2c272e8023526168a4010cbb0010884e0023dc6028b00102c8ca0259840176b3001168ae0020d51d498aacc0042aac05d096400412078009d5d9b34c356022c004120b80a00118db0869800834585acc004228c05d60029903ba04c8238c611606830011ebb0d5d800a65999b2c810600215b600241466ac31640,
0x340ca814f31487e828a134c291234274074f912c452506046cd53222a3e78c912ed0156368a9242054948c90605a4c53a2480e1caa0b2d057688e34264610722542088fa1b41800894429360ac315445dd0641842ecc51cb204c9f3a80f33e74024258fd1ea4a494929108543990055b36376f5311629e854ce4291620884a024d802158650040a214cb28022150a43f080218a62b800947d84012c932c5d94010288e448004fa6c3901c200a15d8128c0d860021d0bc0045ba00211a640b3024002150bc3986002112660fb00110730126f800b0698830c0041ba56fb0010891e00215760c8800a45182aec15a61e9300162f334548d2636b300128b30d5d8db0c6542aa12a82a2b800bd457215188323e884a0c005c2a00265961cb30010a95e5aa8122c004230c4904a4c05166e81e00235a60e8b045198a0b800c94671542f00102a812238cb20021486338132c89121758008d74f96606eb0142a8ce0428cea73800c04088b3f7505460020d460ea852a088b2541086e448b03440041320689e7088e2a8004a217823ac99140499a36c8150010fb3a60ab33f4d86a578008c2189e0a97e0021521cb1f63e8300128c83aac2d03a3e7d9caa0294c126c310dc1d4622cb001828b5d7184a0f88a3b8008575842a0ac80a216db1a43700178a87a8c051628c81a6c5915c005eb4c25d05476c94b2c3913c005c3206a3095d9e20c5d56288,
0x11ac82bac004636c0042a17800884b710d088be04a30010ed335c1141a678008244f0010cb30774005fa0c051064d82a8c71160022525c0042a6b800924d8134c153600219260689020780ae30e84e00205d68082e002113bc040189404a8221f80ee306ab055d8138c0048a579fb6c0042a0c570341843ac5126002f501cc9b60028576029ce0220cb3203a8cda1783257800d06d86a6b80c331482e0684e06bb0a120f33a659ab24e87e2720d19c51164280de60274c0a6c595044bf015a615d05499fbec7de60025190174e1f636b337519924c06f98249704487016c6194dcad66002e1b626db0640f3445982a02d0c2a0782a1b8c20f5501d1065800a641f194088b0551872252cb1b6461b600205660488bb21a83114583b4c6909c0043a0b8520b4172e61942cc00603a0884e02db354597a4c057600234e6e78a881540d1045473a4580cc3188fe08fb1c41f0010ce3124586aa0a8b0145f3f5580c6380d341559e30c15d084470e912930fd0519cf50dc1f482cc791405da0a1ba12203e0cb225283046581b20c9b225982233896848999955ca14616eb001829303476aa0222a98e7685e0510d7a2c15862293e08f33849800a241f13742d061a9fe84c301ec6c5518497414574065a3a0011fb326808ee0e9fe3ce80094c1c8921381ac380095719b13798220c0d0fc0d29c019d162bc6ac1d39d0129c7924a0340ca814f31,
0x61d02a8c0db600322e4006034c5105c0529af558ca4c111fc05c98443f2161a0ba0021de66ce8009a659ea2c21b60021131c210bc7a4c2079eaac306cb8c2d7608bb02418c32549a032c0869c0698526c0041ba6285e0ecb3f744dd417983092459fbcc1dd03498422c0953f543107c7541aa24d306498424d0113c04518447704698124c07398f7981220485e0a83e0ca800842189e44db03458122fa13200225074c0901c15061099e34215261288120ccd0921794aec08518659852a380cc312930659a020f8520c1193f40e806c98147f02410815d0b41843266db0b418438c624136c591608c30b46f00126eb0440a9b3141822738008679c3107429360e898acc1d260488e08a83b282ab013c6f1161c93084181a038523383320c930166621762499e8282e8480a398c518228c1107c11460c81e10c852ac0a598c54614616c81a278423b8268fd9811660ac85a4382a3b8322c0041a17a126d0de67e8a12a0424eda6c4d7608c83a4c3d2682930a5d862a1a8ce82e820932288c28387257809e3329b027d16252831164115107d87a238421fa1aa071cd5a438934c3901cf9909659c236541069824581a21cd3074d84aa088fe80ab0c5421864289e3a00262c74c05360acb04557000047b48c0791484bb005a2a500412138eeca4a0940082498428669800a371932a002098613a433a0020503c00443ec1566028b0011ac82bac,
0xf93cc305518aa3b95b20021d03c19667c89ea1f80086c997e128ee0023d5056182b24485e11231f604a80a1b8a20f8008640eab065982a2793bec2d43a7f93aa0ae800836d8420f8db0ced46002add604ab08498cbec390658c8fe8641822278ea2068308418008af184e14a3134bf0010e8b084981a4c2551d477427404b984599ca07809c302c33c598826b93324e88ca8241f1355f40740046ba80885a47833a06c300117e3d628a80b2068b0941083903c1919c04b19551883a0c82e02ab2f43f014d8179354a852055d81b20eb3065425e6108be0284e02224a3064449561a80d061690105c79b602a30218631060a88720786a6fa120c91500120931608e30258f02ac6c513c154dc04a187a9ab034d8120787aa7812e318c3044d715499caed19903ae68d0fc1d10750f405580a930aab3e49f1074fd2124cfd3680a88b2cb110b40780c628c2933d0193444c892201f46f591b4d8536ca9d14698b213a2aa0a815146519fa2354c91008368f777288022d03c4e6401088ae26008149a4010288e0020dd0802e5a60ae8008a61952278108014aa30014e8be002d917c004f27b89a0802e92bd01000856181b0c0d53e419732c00452179fb0c7911f618fc8950f0015499e002051616a8fb4c85d680806199865800825999323c9b1a50499e0020d537540040a0388bccf96674ab00130db06618320cb56680bb010661d02a8c0db,
0x28c15b6002a506628de37a69061e89e0aeb0010a86e0aeb2940cf34141e8304480a8222003c511c554638e31041af30b506eb11659ea1796a6c004225f85a0b96a6c244468e98122c194bc061181598224b8268a49872ac19d0341f0010b8315c093fc555924b83a2c1150e43f4044097622a5d0606a30c43716418620f86a834d81ba0682e7e8b3f598220f85aa945822ec5110441483e0689e0550cd2ac1553c915600210474c217610a83a779f24c7442a438123380f43108b084970541c88e86c80087c9cb116981a0a50702498008c8190e1ea7e0021d26a20a8aaec0d4604a2e78ab0013ac872085d82a6c313bcfd1670a9aaa0021e47228ab0644f9a65094e7881e002432623689e0aabe00246e72c052bc0d2608c81aac19d6026cc3d0c42907c0d1dcfd964ed33d41812230d1333c214682cb00811623801987bf398398832ce98024d46d15478a82a8c010686e062e1b60024511c0047bec200877584b114e4214c580b8c25c61004274f59a21b81a8010893e1005bacd0110010e83e10046a07800a0498622381aec0040bec294008f618e30c37400c07465e6002512bc006020b81a1b8fa2003015096d8008a4d81a4c11767e8ce002f501c354604e8008541701498c2ec69762ae824c0641107c2d6626229c680e300106ab024981253800824983320680e2421d25c9d01c0041a2c4d36002e116048b394bf0f93cc30551,
0x12680bb0310826541d01460021519c0d409a312abe40a309b27114055913cc0546262364538cf50618a8008969b4e0024913d01f67e830641ae3055002493fcf12682c86ba82e842834373e64052bc004320d0105cb551450ab317c09160493e0028173c00444ce271d50cb2e36a09a61696e0ead5267e98e829340658008d44f0b642dc608cb1e69800cb44f085983a0382a23809230680e809b01d863919c2941d0150011afb3746737559726c0064ba18889acba026c9505c8429832c4d81a8ce141c0d9600224c7a38e3074e73f4070014a8b12467415183a179facc00416c8b0c3cd0161c81008d32e9055224586a085583b2c15141447075581b8c004308ddf26486db0011b63d144249de0af308419eacc3dd00115c3264c9fe1ee34359a2acc001d1b89cc22b80215d61255621787c8f558326c11860020903ca008445f0650ef30c49800825d8008343086e1006aa5b800b744006030c0d5600301505498b0c05182a4c064226c05d6002158617813cc1a40084718401289de002d92bc00413204f3001069be002654bc1f4228cf996002cd90145f0ad6ad3027d8832c005821780087441521c004f321da2107c7576002cdf658bb0542f0a45800a845863a06bb385583aa12ab065d800a8428e30575843a5081e002b196049b3a4983abe45832378008b7415d64683001049b02798f22d01c629a091650a82a079028c15b6002,
0x6930691c233634cae00030072e012ceb997a2909846f080209960a2084334c155d28c59861c20041a8c2668005c58451700180d30145800826580a07800814181a138368347f0bd000a2c2708022921c0d03c2240a078d29f55f0f5469fe0025d13cc507c4536002e52dc006026cfd1680fb00112b305418ea2c0951b0c09104598424c09b6002c155154f40418008881ade0021b46cb8008f518436c0041a0c0d460021901c29b6809313447001308b0443f0144250bcf95632a2531c0042b8c370e54c5960c8ee08a809f308821768087e0ee8008961bde0021d8674933a43f020261971c003c5b30010c9fe002f903d0131c6145a8c0d33d051ca1f89e805b160a4984a3ba0aa82a300106db0a4981ba14a82aa0cd31f46f1c1d6e8d2438236c2917c04c183544905c1917c3f4488c1812679ea33808f304a82a9fa0b6c0046a4c4f0144f055d843ac00462df81a282a30d912c9732048832a18bb03402ade103710656930155a0b206a81a7b9fa27ca9a24c004314d18120b8622784b8cc1d688a8008fd1c2e36ab0010f633604a8aae79ea0cf53600840b3ce1cc70c0154c95802394610544010acb0dd10041a1f847550041acc22488d62f313005123399a8c2b4eb20d21a4ce93d2e96e1221123c004438c11a604a87280102cb0010a8ae80c30010883e28211261af30240f00106859862230125c004429382b2003012680bb0310,
0x1a0a0c06c184458220b81a0f80084e98ee4e8be50d3001b084e0aa3154e70012aa3016982a4c7113d014604e31690ca9f3a0ac30010aa37c4d8128c2959c005a22787a4381b274933c419ca0010683e16c83a8c1d1bcd503c1440082659d15221ee80ba1286e0c80e7c84e0021126ac216dc9d1435400452ac5135d0505d01460021de66c9950b6d9dab78008449e83aa14e30345822ecf50dd09865a8b0016283179cd921aac179ac525c698c270d698020923c200b6446a80082499da038401808200b845703d07a305224784010482e7886e0025517c7d203ec200814170802ed27c005129f8009042f0143f02742008445800da44f0245f08024d36002f1d3869a03ac005faac2c4008c799da77800af59700104a5e08880863029ae1e21517c004422ba024c006622380a1b84bac004ab2c4db606fb117587c8842f034970016c91e80cb4041f0bd080350446f1b4af0b5a1d03c293bc554223385aa0c8ce0020575c00422cc1951c004210f583a6f81a0f800ac447065181aa0897e82830010282e0aa8120a4472341f0012882e6e8b037da0a3b800ea41f02541d01a6c0d41d09d001468b0843f044570649a03208a9ea20022346ec1d75c004664c184b0b8d285407136580a2c09261498e0028d663aa9020c3150771832179da1f9c22c004250c585b29689e0680e82db427d800cc41288c2a78a5e808b3b619ca276930691c233,
0x9c2009f4184015a94e1004624b94010695e0022d2dd200854873151800a0640058b2ccd00b6c0057a778008501a1e1004432c00452cc3d33c0042aec1046088e20042a8ba03211e5db6c00512a780092466abe0020903cf50fc00422a028ce44eb00108bb3e598009348f0565800ba4973941800bb4c705447001229b024cf00110db00108a335c0d1fc2555a1b80a0446f02498008a61a0237a034c1da6002e50dc2139c005e32c196615a1ae6ef800ed40e895aeb800b6458123fa03ac1d03c1e4225f81b8c00602014973f419dba003ad09c2547ce5100154cb024d74159800ba698230cfd05cad068089e0022b464c0d39c090dc0d060023902ba16a8c2d78b89843f0740f03477001729b074c7047509867ee800ea4981a154770441f3e699da8c554288c5983a0cfb02718238d0103ca5060014b128e010cdb0b006120f8d98221508532008869a4010692e50042a138288dd10040a478226c024528d658823b83a844470254334232c0503c00412a06830159800814570802bd867abb08910a350dc1113c005c24c0d762292e0024d07c005f22f9f20f8620012ae829cd4f00108a9e0021d15237852a80c3095d80083407407d82a8661800c759f00108d35fc00562ef8d48b58702540041adf8008859a4e1ceb0011aa85a4b9fb8cf9d608235103447034c70010e9fe6cfb4164007621b80a538124c0549854b70671a0a0c06c18,
0x1004220b82a844af00180d300106eb044470014e8b406d9a221005fa17824c061800b957700110a0e0025909cd521c200846582a838008140ccb0014eeb017d92a8c1044010299e0adb0010fd367c004728c00423ec3143c004ba6c1557d050009450f3f5180e730cdb0c4e700128c3027182263a0ba06a2561c0064b8ce953c005fa139028c0d31c0d603210a1e82e30f10cc9130c1d23d0109c006bb8cb15fc0044fce0f00106e893a0c9be80fb00112eb40547001bce82a264186a479f25780088c9ab124bf1649f2a440818db01c028112b00482530056a3f84013ee8008d4270010281e1005920b84010aab08020513d2008249840104bb0803691bc11f610041a6c0044a23a028c0dd60021129c95c600a004121f8008353740542008d53700102a6e1004bb6cd531c0042a222aae0021157c1043e8631a1e04cb00504e81293800844b7047d800a94af207411863ee800894873045f00144c812bb800c0498224c004622ba021f8008e5980aa784a8759e80acb8008940f3e640d1037184a238009b498723b8008c7d8936c1113ce54682e800c05411c6088de002ddf672a8420384a0b8a284437001dac0e0034d0606a5e38fb00110eb0c42f0347700110439bc0041ba0680e0691e7c905860024992b44619055e7010470110c55726618fa27c880084b989bacc155fd01360e8e4376e01109b430045203858021d19c2009f4184,
0x5eb8c20083599aa87800854970016697e0acb2144005927380082404b3034670011ac3044b7001088b14dc200854d70010484e04c32c477001708ce0288e70e300172bb03740059a4c4d4606fb3e4c70013c83e62e3044af001ecbce80bb0010923e6028b094981a284d70010e89026c0d01c0510b4b74149868835988a2c2dd61481e808ee00219060ea8327b9ba4c0899877425b6068be0a80e00229d104b74149a0bec00819591c020d060024d165004520c6c010cf319458009b4270b0045a03858020d27ca008142f0b0040bac0042a4c410bc200b4467080219f65682e500453a002b19124ef00104db001029be03209e6088300106ab4047ea842ec004528c0d29d0106002b925c004328382bac4510017a8be408800bd42f3c43f0013093035d81b2c200846501860021707ac0541c0040a038128c0d2bc004d22c0d11c15665c84e002f51608a9e002296bd05113d24bb1546f0565823cc0042acb800ac4459963cd302407084470993493e628be828b0136621561283e04cb3f6d800c045701466196fc006023a41833a0abb0746f3d759726c0056b216e8aaa60f30864390606a8220c0d363c87e0028950a5580aa42fb0244717798008ad189e08a9e04b4ed30e0106a32b0048a4c200846d8008d407011068ec8022117ca0081440041a23840104eb2d5d80099459401069ae00214c66f800864990a4b84151004220b82a,
0x46f03518768561800834cf1f45800a251800a95981c8012c9de00225d0347f406425060c80040a6c2e4008679afe0021941c85061005da6c0048a8b800a94a70017688e0ce882a08a0515c0051b0cf93dc07718249f00124a5e12c3001103327c0509c05960024d1f28c00442cc77014df0011e89e268b1e48f0169800d06d822af806bd6982227800bb445d03c094bc0048a0c4109ce113c05266ca8003545238041ba00205d0c45254ab0a59802490dc5542a1f84019ebb0144f281211666a86e105423ada00c04e70010aa84010c8800844870011c8ee7ca800c451700180d30017082e0021919c8d56002f5c6002992610045aa7800b25421565cc30010482e76930240700108db195181217840104d3005389b074bf4051800824479d0646f40658932003010dc0042a8c4145c0840a6b83a2002a506b202c8325b98b0c00422039da67a022c4673b2c0de60496e0023967c005c20386a139f2ecd1a60020d39ced266ea300114a3057419f6108de12882227ec81abb50f05599ea2c0554064315fa2808ce10b305618a6897419903440d3fc042990440d967e8de0cfb09144f340618225b80086a9bb03537035d800a729ab8052323600c7659580205b65004faa0886e100453a10040a2384017e9328028954803b513c05b6109400856432440104db0802b10fca00a66520085741507c200b645940174ab08025d4bc005eb8c2008,
0xdf0802a9565006aa43822038401e6aded0041a6c055604881a4f800bf4a70017ee800844570c5d80082447001328300178830840706718009640f024673e440042a4c2929c006026d0110012297e033cc227b800854582a2c1127c00592978008711bae002653bc20013705b8047aa16a5a4008740600a24af4802214690041b4c0040a8ca009c427684a005728c0044273800904c70741004322380086740043a4b8008b49800a855832339419100563a0a89e00205e61e88e002911054581a5f8008247f034388b00112cb2543708021d19d015001288be6a8fe0021a860381287800884181a4f8008751b8e002cdb60020d0dc0d2dc00412179fa37800926586a0c3956129fe002050dc2510d517414000b9466e0148eb480285461005e2ac4c010293130042a2f84c55004da678ca0d272a751708020d23c00422338008446f025668ce003e59606930647f0803010dc2105c004125f800934ff00104bb001348b34449910016cab014460d2fc200874cf0014c8d907c0040a4c1121c004228b800af75812078324c00422079eb21004123b8520b8d2ec0049b8c1113c1d160020537c0043b0def00180ab001048ae1097e0021147c1c4538c7903c5117cad1664e800a4417094411163eeb3a4573e440026dc4dc02219280251861004430da00b349600a44070010490e0826d29ca38801348300178c34802e123c2008d46f03518768,
0x5ca1b800b94b70802650610048a0780009e9338058acc005ab8c2008b49b42900281e61004220c2c01c29fe100592cc004ba63b401688b68027d0dc42472cf800bc48f08029dd60026950802dd90345f28026957c005b208020911c7910019d30f700ad558401449308021100098658008144f1b0049a3f840112e9401668fe10058a080299d0014480e10042a3b840172b3276186b8c004aa21004123b8009a51708021206c384011c8ae10047b8c091fc004fb6ce52dc0b47aac0507c11c61004fa138fa5f800ab40021139c00433ecd10dc0042a079fbcc004120cbd1bc6950003a25a7008241f287a200a271800b342f086d800b575a40d1a93e0026515ca0084499a2680231c61005324f8009044004c26c004b26f81080142ab001087357c2008242f0010e9b0892006022fa4016a87e002492dc200c040021de604a2e002996bc004ea5b800c042f0015ae800f9627000250ec70083458d972ac011ca3230d41803f931c32400e14f7481a099696464017e86e10042a2f8009a41700102a1e50353a7f800b44a70802b1d60690e2ce800894af3f5d8008575800a8458189d4470448700106932e406cb074a70010493e0024190148f00180933745f406400552739c34d01060025535c004528b8001e9fcb804da2c0047b8da648010483e002f50008b40728025190012cc85802ad09c004120f86a2c2208833a00a24df0802a9565,
0x800096c0b804c3cc3152802151bc200815598bcc00433a0023513cc9b60026d1fca008c44f0c640046a1b858020549c0914012689e003654bc1556003b949c09b6002b917c005e3cc003da3d9c0235162600995984012682e5004aa4cac0d2c85e07b4d4bca008569840108eb28021d01a6cb196003592dc0503c0049acc1d2dca00a075940150b7e0005a656e011283e50043b6c004a3ac200c54bf131c5e26fb4016ac94011cfb00106c30013ad30016881e50048a3784010e8300130930802c926002dd3dc004fa1f94a379401509de002092610006f4d5c022db690f53b4c8d250023d360023d764600826415e61004321384013a88d320021903ca008c4d940114a0e24f30014e81e10059a0b840108abe0022d1fc000604b5c42a008b75b42d028b0802051dc00452ac0044b20031d33c20095798008548768029dc65004fa07b40104fb001209de0d2005b243800a5458580225a62acb0015482e0023146003010bca0d60439b8043a438008241b4016cd32802cd39c00423ad2008651b4015acb0823200874a728029d17c006a2bb84016aab0012c8ee0021550f418320b80082698b207940109d365c00542ac200a84472d498125780085618ae0aa3064970003ad917008a7d800865420095457080215061044d802c1c610053a2f8401f4a5e136512a7840102eb0017cfb0012cbb0010e88e10057a3f9401088005ca1b800b94,
0x8225d700aacb7b80433ac038005b3b0e00376dc7001505db81750631c000b572e003f1017000bc44b800af801c021d3646002ef8238004749dc021d8696000a4e5b87740018d77700292e5b8052a5f8d800ed082e0116fb1b00175949c000592ce013890ed0007ea35c02090dc2c0102eb230049a539220001e593700b561944d668fe00147926e01028b08000f77ae150aa0e3600608453804932c2c010ca4e260118d643804920c4c010880e9004128c004fb226009f41840156abe1004d26c0006a195c026d23da00867d82a48024107ca009a4bf0010a930802f9a60020546043200b849800b1498b22002c110800e9810e015e86e56008b54f2f7400413cc2002143c3b264012eeb48030d41c200815584012a90e5004a2038009a487001028fe0020d9280241362c8300114e30012082e1489e0003236ae0152c840142e84012690e0600964970802751616aa0010049b8055a1384012289e9005236c0050a3f800b852f0012cbb0011081e0029135ca0e8017e832802811dc00412ed2001cae9b805225f840104eb480235d60029d160028509c0536003d95dca00854c70802a17610017b3a9c2a2c010283e5004d22c0050a0784013ab3130043b2c759244f7280209d6003a15dc20044a2d38b540106930822a008449858026d060021929c00432cc0054b6c4c012291e0023923d200aa4581a8c006034c200c06d800096c0b80,
0xd202648d2fc001064b7cc8590294c2e88320744710722245c9112323a48e8fd2422d49080d23248488921042444929092424946c8d91e23b4848d91ea4a47c8f91524a49689bb224a8aaa049ce0011bb638e01830c699b90378cbc82986234168091fa2540289623348c91511f48283d2423847a92115a1344b115a3154c110f44051294508655dc0164227749a30620b311799813467944dd07a3c447d1d3290811102a068590c21e418caf38008f760e6fa606b18352723c4310f999e110631c9332c0d85c006c6ac766831262c95a6124984e860719822e60d31824676c0511154297fc07e84b87702323e0c0af30560cf29814602cee003fee138e4195d142c19048612e9dce010ebadb497fe677c0cb96cca559c0068ed6e001d9c87000643d1cabc55a007ae0096b1d734ed723380090dadc012289ee010c6ce7013c6a9b86451d3dce461716e00e1f38703eb613b80084811c421224ae002421270014e8cb8004a5b9c009ac5ce02dd2cf7000d0433803fe615c00e92a4e0108bed70019228b80079981c00144aee002515170012395b8025e665c003c24ee003d7c77001211fb8017d6bdc0061bf8e001b8ef70030661b80f319b5c0090aaae0016de370001db5b8001006dc0071896e00658107006f698b800550edc00a2b18e00a00da7000368e3800a1d31c0032074e003879c70002538380070705c023103c2c008225d700aa,
0x54a49292d25a4646c83125a0e453593651831cfdbee450620ca3213644d2424744c92524a4949092920a4a4948f12523d4868e153a44ddd2d4d80beef8aee53bc89062485506488a424848c9110c22348692124a4a49490d2524b4908b92624c4988bd263cc19c2f6e7289192606c96220488e21b42c8e1242484928ed1fa4849292911949489924a4a49887d1b2276a99a2448822a208993a2a8304e10631c63258839868a84d11749091524242492925242484749291da4a48c83d25a4b4969152623c45310520f82589716e2d11142a8b508a4cdd00b250aa3a26541502248482921242434929211ba3f452923a4944092d25a0c45c8e11ea4144e527325883e04dd8f4385a989e0882909a0d43489830cb5116550d20a4848e92524a1e4928cd2424a46e92925a4b4968b925a2a4968a6aa6e88c20c0503c00ec13b70a3307c1590444a9102a0488aa1e430901110406ca1a22691d2423149092124a4545a9210c2494929251f24a44692114049893125a23ee9aa325481105437000c15f1c6bcd18284c0ce9d2aca906a1648e84152042088fa28e8ad19a39441524a494748f9146452510a4844c91fa3c4868e10b24c46e8151da386429062c8de0033b8f384e982486232884a274431082212c85a2846091d2421d45211224845485923a494849092423a46a9251ba1945e92507a494128f5222434468a52021f65290d202648d2fc,
0xe21dd62d71638e5438ede3c31c709592ee319ed0c72745e1238321819dc2f8aa50e33d878b716bb8a038acee1e5c28648aee1d10a3b715a9c88387e0cfb5c3ec9a90e08e6afc705b9661b8436b8e9c63dcb88e2fbc127709d4275b8aed5051c50defeee38fb24770c5cd263802edf4dc204dc70f89031dc300a406e1bb2ea370006e46387a9bbe11cb82ab87707c61c6a4848ae00149bd70cc37dc47514377129e0493834f2a39c3dce070e4252364ab803b2329c2b4e273440a429a7b84e9c7e42808695b8735a38dc38cab8b7128b952c5431242484400525a370d837bc5d10354d523a20c8c550007f94dce54e472244012a7997157369c2916048922230a95a2928c9145480887b5425cea169c59360e88d1384909251e24949492914b496893a0edf2951cbaa24a952a4ea8fa2341a4a2929252424a552d26226c895000bc27ee23a6c78721a45822a448a422849251724048a8d121a0b4488e91422d447100238476e29c6e78da4745c8a3a3a474aa520c45687525a2608b11174648a0a0def696dcaba488b48452122a4443e92919a3d49692d135482ca7aa1d49a96b814d85226c886228549524a48452524a4649492d54a453526a0ced2020049666dc3b4d2f18647d90b54e591f4168310e24741090123a1b49492910a384968e11c24c49886d50844a116001b195b8ab9a2e0c8b0244b112a2d752124a3249084d54a49292d25,
0x374708e91d20e45e859502442a9523b815b7300ea4476cd10532448d109224686d92641685108a0944c552a54c113e4429d18416a872a2889e26f80ab63c8e2ae6294208b121a3545887116a3948a8c51464328dd22a464888ed15a2889151a247441116223aa9ca29089d11349091150564890c2a048d12422380bec09aab0a70da310689c868cc175303ecc6c8f10f23045291523a4643891d1b220c81d1f248490895228e85d01a210a8b2202ab2255701317a45c1a20fd390b61814660d31812e60e3985123a4547a84523a2746690d16246440923a32441191744cd2608e85a226a8ab20aa7e0040f1b38ed1a92ba150308d0c13330590c1093065cc1363093a4488e222ca8d22ca12630a80adb80df254cee7660ce184b460b198791121061d6e000b77b0e001659df17e0009879741f80076a80707e000a156442f800207ef829e4fbba6b700029b9af4fc000ea6f4fff00030881b8bc001007a776f1dfbc8838e29183dc8a997c6e359e4307180d46fb8f165509c97884d6e3b065a0714859b5b8b9bb2a5c53f653ee466a9cd71d5d7da38ca39d7dc6396e5ee2867bb370a490beb8cf2aad5c30ceed0e22dc19c713cb783b8dd4a7b5c4ca71fae2c5be7c7139cb3738dd1ffd1c58a0720e2322921719a78b538c7de665c5d2c46ee29c97037216e05938ef135edc27b878ae32de0577160b00438dd5eb2dc66cdefee21dd62d716,
0x9210faa668a43a12500a9b8769b1e08c86a1444c554643c90522a434728a0a1744a831ba95751c6aa8a8b153e549523a31492aa13298a837ee35ee2910f442114645151324847c91d24226a9250ea4a448d06a4a45cca5a21a82ead35b70b334bc89d4445922384688a421649081124a1642e8411f242470c9624c00e9d3f724c92aa3090d23a4742c91d0224741a8892424544891511855211fa3d45e931123230890b20169ebab89a1a4e0683d0aa0c45ea9a227e8c1146550911d44fd24a2847c8f50c2a7089e21e44cd560ce7b8ab9c61a7e0889911d542904a1a546511374890aacc005458c104b0c05ec8b370b9347c2912943e8b11064588c9145450d11a4841888922146a8ed14a44f521aa589252424c41922cc13f738873c8bd90244291ca22888ba1845151474888ed24227491513a44b91aa1f42292125a4a44d924321086d10220a945860a39d59b963196e3488baa428a320840e8a320d2117a29087909a1f551953845823242a9534c058ba1b7483321c59062088d068c8b1d2f44b152954a10f221084513746f008b1fbdc558c271241e8b902a0e4479172454428e59324868b518a25a884a3b4568a42a188a4a28a8611d2a908c112944a91194708fd1722cdd06a0f80e25bcae1905c9d122294768c91c22444ed1c228483123a044289091364489152124146a886a4448e89915a394068a513148889ea374708e91d2,
0xa0c45e884a1b43e81d083268ace0002b60af3c1d55dcc03e4b8e787571770e3e9e7b88cf5429c40e4d06e219146170cc7ce438a8baa2dc1f9f352e23f059b70b29f533884e6109c0ecf178e1a92e3c7243b964b8bb964b9c5f2cb42e0e17d04708a7a96386319395c58e323ee1ebc4b77122336fb8a49175dc68c9a76e16476df71528c9838dd371c5c7875a46e42320d670e30fb939041f17dc65f326ee3472cfa727d66e9b8bcb021dc9b61c22e2733b5970f45d4e3848acb5dc2bcc9f08dfd1edc68e13eee492fc27de003717e036cbb94c710fea67dc8a79e8ae4a22dbd718fcf76b8fbe540dc5fb550ee59d2b69708c7e1fb8731a1e21f11d3b8b03f6adc5f91eb2e093fe747088347c2e954e1704a5e1dae14fb811c1a0dc288d471187d431c446ce38e3b1828571b06070b8eb5d2c9c5a77186e4c09f7f7256b51ab98f46e89c4d1737eec971c382e63c7132013cb955971807d9edc12e7e7af919785b706b82a65c28998f4e2177c038c942713f37dc41f595470990b8e39e15e065ca73f43ae0e41c8570213e17b8551bfe12edc88b8df1e22dcfa0dc11bb9e3228a88fae75c6e1115a24e869108c709e9dc24554b9513547049e45788899a28e8a3a00108395c774e428a6eb85220741990c45ae8ff7ade4e7512f643105a464508a42497400049530797855481143444102a25c85194343b0ac24b99486a9caa629210faa668a,
0x67341c2519a21451953744c10aa1b47a88422854e10c22409092220c810fa326511660b970503bc4c71e440513222a833d4488f11124648c8c910547a8392322d4908a124227692d14b55291336580a2d4d2e25672180350c4af2b43886d0aa1948a892204420a9daa4a8690824564190a224ca98a0cf910775808ec648e27c62c051174673e4468351fa0645691193b43c8d90d2a628a3a274728d923aa6287125326c88cb296891a0780111616e41463384a007d162045088622445c8ed06a2b544d1a23044a513054e114a0cb1242014048a4a3449489922b746112a4270429d109cb90c3f16446114a25a871545440144589c2054788591a2174148f912b25a92117b260a95a25a834b4168ee087d2fbb9339e33c41a2a4548a8c915224691110a4642c9190a24341e8b11ea22e833345ca8a21d490855124642935c0000af07d882226ad01942749112b44391184728a2a3443691522a414548591321648e87d1c22f44911da2245289513645a83d11845252122748fd12a7785d609a4ed047cc41d44412832344bd12a454608d1127541190b745105c0529c174549a708831c3a0a4304b4c6a88684d4d192b44e10821d48489dba8e8911ea1c48e89aa2468f1072434428bd1aa1140e881a4743e8c951a44088f29b81d7ca44e54c6219130534c1e43068889aa24088fa4840e87510b552119a3045a92913147e86123a0c45e884a1,
0x88233835fbd26f2506649be2aed6e338cf3ec69d1a3f89e17736e39160894e17c82e9ba64ef0e97d8cddba4783d89d8ee1106cc1535c10559d574e8b174d70d053905db25b87b521aae7141c1ed39857009db90b85b9e32e4c7112ca481d526b84d559dee64b62d277e9fe2b208aeb8f55f101874a1c228cb551c1b22d6177aca023744b149c18c60ff7098314c418222b74bdd2b50f10b4c799d22bf874fbebeee161c185c18b74aace2f68d03ba457714c5cbf5c912a102e950e2c787a389ace1ea3477782b6e353be4abb958f033ba3d1c5e4dd70630d7d5c204c19d2db80008475cd6f30b2e222fd93bbe41a02a12a9e6088ec05b7cf0513454f1c444c8db8af6aef9d3947e933d58701465abde520cad6684a3e58919131450d0aa2889190ca007ce651e128ba22114188ed2223548e8b11ea4743c89112f426838d73870183124192aa384222e896ba5885194949087c8269177a8340482e95aaf9f20a74d114a20002a1b6307e0a1475055fcc1925543a682b07173314151913a06a7e8291d52b74c9d0001e45bdf5e710bc68d0df27095311664c5566898e1ca8720cf122244651d2032c000618f5817825509d0a74910e23c4c73743c849460af307f111d9c664c416c70d012dc1550641e89c221a88b2a12e9a23a4308a4b258c3124815f5e323f749d2020d1512146c88924a415505242275531262ec07bc10b7167341c2519a,
0x8a33869952364508051621e44486d0823344a8a021e4068d523a1a445113d424890a1f44f1061692d13a0b8017e174e58261b9e3a7e8a224c3911554510d22944688621b4588019c589223c4308a2208418934a74a94610fb00083cd1c710c0f93d63cc9234c1513a3943ac9523944083123a224748ed0ca007b96304488b515a39498324b800ae370ead1005b16ad15068a8510f227687d1ea1f45e8a113a3647a8c10622e48c8d523a2845891d20a4848e8e11aa47652592948c94e0024a55396d9c3414888f913b48aca2a38458881a2388c110143291514144a112054d909a0e4748710ea0d4348a51365461052292e83a7f80153dd8e5a060879b3416515083228a94a288a972a5486912f447553748e921119462a8ba1c45aca4a3e46681911444004c5887b202c8ba63800021cd241bc404c070044ba0021156d004232c08f950f72c93058d3a45cd2a01e47a9b858d4a49c1b1ac4ae25260941201382474ad5c12ec1d7ebc070738137388751235c19c3cdee7909c1e20fd270c87e0836bb3b85f4fb91c2a8c4101c274c73570d878d1b877ab975c20cc770a17a951c5fbfca8e17e4689706face03a4659c20385294002e6911c179b549784e97a4784a7656aef10fc052253d77483e07b1476399547117c535c41771bc3becb91d7a5adc0c432bae6933c0efd4377748ee173e786b9b418da2f820231b6eb51035188233835fbd,
0xd1a367da0a478c068c00ea9a67493e149bd3e38251f18cbce95e022cd53dc67f8cb072eafe00d4a8bba64da0a1ba12378780195ee3d0fd092bc211620926bc69ccaa2889591447889e3ed0927cbd51946a824a1cdf762931349a0ba4a93416199237a2aa7e91124213f339d5d0a0d0514075862a7a95e02ea4231400e7419b856411167c9341452aa020c75540470b325400fe2c474643a8f513f446d12543c864a7b9d4191aec8137c7d13f42ec8e228ce8e6b73bae29907658ca0c611610a88a4b9aa024489145448d14841805f2d9aee5534482ca0a24ce94a284ab0a64211f24b8523955151f2184768ad1444981210be4e4d20a216c972280ca0a284b309547116a3f9aba8c8a3a46552112946a87126166b48a3898188122408342419ca2c611424bf4448c831128458caec0bc0c0670fc321223750990e4848a12a848a0a5f9b24c0d10948c88fa14541551064cd1607a0d653f764a954254f9212479eb4cadd3c44992322645ea9f2252ca524959859e8cd6e44464c3994145e90952c443541cdd50a44750fc7cb129971f035fc3516528311418da20a8b33618048407ce29262c11061483e6eeb2945190e24644691922223445d10d4608a42a9087951844ec9138c0101a3d70c93104899be8a88aa0011164646e9090622144f11321e4688a12290a99aa3e8150d225a8c113b458834c116cbe5702ab06798c9d678a338699523,
0x122a2c4268191f244432893a28e8851a214448a9222588dd13446aaa23a4ec302174245d124c89968a894a3b48a919082454808e907a1a4329191aa48448d19a24881d07224088ea0b448d11a4c42cf301373909ccaa888343550d945540554545151f21d4648511e24648c91522a1b42a82923a374501242114268fe040ad173ab099fe1683034f71dd4643dc0a1b59a226d1513244088a22c48c881328c91916a2368790524548e9051ea4744850bb21a81d52b452590848f0000cbc147a7804324d200815d9580269065004430c0c010eab0010488e100412ec25c60020d8606e80a2c004d20010a8863a00231109544501c15115d029ae00269900104f306518008145f1f7d8401000e2c9705a7cc8dcd2178220c04b8b577369b3e79814de772e311dcd946110aa7f3a8743562bac746fb09e0133dc0394b060fd8183b997185e18d46e2903f1373080e62c3355d8656adcee9d11c2fb82c571ea30c499722783e9acf0ea95294071442f0c97683dd722384de9cfce39964282e348528f38af43b65dfa8ce50dc3ab88c777e88e2aa867a3bf4cf0609fa19dc22c311084415c6808ce262281038d4df0dd8d165d3a6cc116148de10f6cf4b82599824cfd0120cbd15c4919fe1780c33c46710118da5caa214cb414af0e14c9ddc89be92cefd19c0868135782bb41750113c1e6846072acb41559fa254830b4670f796f25d1a367da0a4,
0x5c4e0def0b739249c42ac1510a659fa0784af0d2ae99e6828de0ad1757b867da0b8c01561237428b28460e982252a8da3381134d7ceb991164c923c2165518734c3404d91a2d052022f8f110fcae11361693055d9123b8300e7f8eb5163ad33844b5468290e0019078bb3649503a1245e8b9063888d20ced132549123c2d5430872a8b0f46a89db270c963a28c8ba1546c91e03325bb3a3758c227089820cf513e450119b248e92a4ba0a2064566bbba44bd11244491654832944ad5424828f92dd1550340c621d3a6c75d41482c9e28d0533c022c58862a8888b64bb9ae6d3658a9ba4cf566809052bc11160b13e9f3a3650111a54499355505d414da02039820ba321348cc98a0c5d584b57f4c8420cf911c458fb2368dd4fd192604774b3386e99b1a4192a266905162a84a95aac0d25c49068ca98ba94c8a4550daeed14144fd19a3a54a50e2324448e550d5bf00054c1dc2f8c1923264c902a7290914a5fa226c5121a3b648115aa768b1760074c78b8140c6306228bd0daa4890513a3245aa5e8a89c231543124232436e92a8c00c3ae17e68bca7d44e11daa6aa0e869319749d93b451514743cca42ec2403cde734896aab8720648c8b913a24887523227491d1f223a90524a3542a8872115d801f790ce20c726089d53c411e24643088123225688d21b4508a9120449517a0f4da4a4051825fbefce812fd0d768a8a122a2c42681,
0xc51cd4550330cf912e4f745647901226c88ca2d44b904a0ced910d157b5c8a8e170279800078fcf1d141543551243090120b2669ee84c9ba3d4728a511a0e6495506490c9628c00f81667c4892a49650912d4af3a45015414da022ccd133412a9d22364023c5a9da0a6189c2a36ceed2fcbd2322348c9190f23554051c2009116a82d30275b92dc930d40935c812222d01368890d10a547d066285e0065c2638cf9a89a5f95b4cb91523844c88d233476865022a6289c20d4648c51720c00cc5f304ba6749c210c110327d09520699323348c8e517a274768bd12a44891901ba50a89a1b820be4faf0d90a51a23a888a120d1522a4548c8f91624442c889202134488a324745291504a2168ce0020d463aa19d9e00012342b7ef00816d81802152690040a2b843a148452202e800834d8d2a9004124c29100108930011aab2a542788145823cc0049aac31110558009e69800a35582a21ae8130cc1913d02c31161a0227a8300106c8220ce1101424a98a8c6f432238ce836419160aa32a440d501740055aec6d661a9b07743f4228c459600289d62eb3012460517c2d76024cc1a07a026c4f51bec292626a15c61a83e208891416d80ec32abae01128b000a2fd9024b81483068fe16979b8b8f418da2ce109c102aaef78094e1409159b8740740559f28c03e77787548a517becf58682a300713ce1c426cd913a40f0424a2b5c4e0def0b7,
0x8b00126d335418222d0590c50494e06c3335505011f312a8e14d302ba62b44a2c61d3a61808c3068ae06f30d659d22c69260023917c3911b6d012600209164e8b03549576529b22498728a4590b282fb0010c887a0398ba82887a3874ed960b20dd2b4587213a120c04d984798ca0c05163880d267ee302a46154bc310320f80e13068b060187e0486e12a304698569a6419083a12ca03a0ca33f41f0038658f458003cbf63a93001a96138ce8007168c699254996a200f22cd9ca8cbdb6046b538384449916568340746d0baa6c8b14424fb013a88bdc23a2687d261cca0a4d0111574110dc04a2c8a7249306434c96a2cd1464a8b4141a021b83bd7e2ae15107482895a4154911da21a94e047ea3f392550594147c888a26c830f45c8a02284932143f0035c101e0a0c55941447591b419ba23088524b9120210542dc4acc0f1274e110c482a89a26442939cb5009acfc2e1151d74fd0fa257451133519a20840690915d116680881607db2e295324481468089f32828b1341e9091924cd91fc151b2017aeb61d12407505168288621d49a0aa3a8692bd15233a4c8025f108778c9baa5090520a2108812646e80b28499e8c8ed132a8488d2a0568450bbb4d9323341c8f5d4144b9142484931c487456401ba5845513549d060032351b8539865164c86d1274628ad053a7087d47cf9129400fb2c1c8b1522645dd0087e191c51cd455033,
0xcb6c1917c004222ca15682a9f2a52ea0a2b9fba0024556228b156249ce00c04b0cbb054270964b90721fa0a079da0283f5a1dba28290113447e8324498221fa228cc5504375f21e0ba828d59284501c61283e7ca3467511000095f5355f4cb2e2ed4a9039164b1520443513053f0a445591d74646af6974c9b4144ed51651892ec093620bb4371892cc2c8001275ca3384a737598da8cfdd0e48caa3b290921061072a113a84b73559a122d1554444b9202174768750420e444514849807fb638e0d10a44054dd0d22328a834645091324648c91503228a8d55424d819635e4e30870388222e90d20a12448515a276aa1aac002edb278a89a21543e8f11623544b922a2343486509228462ea0a4b44a114b402e82c62de4f0501c91062e8ed2321e4368fd10a2d41a8bd0224848287113d412861502448525a000716ac23d1915742b1e708e91624043a85122a2346891d0e24747a88a211445d14348a835d607d5b333a8447d765e8a1228a91505a4548c9190ea4647c8d923a0e490aa3a0d745501c13f232adf030c0102a37b0043a37800824da4011ecb0010285e00211d03004123b8968d922cb095a0047aac004822c0dd1b45800800516200235761280042a038008147f0010eb3157451b6002c9764a931d114830141700122e883a0ca30e64b151b13e8ee0026d25c690dc0040a1f85ba00301122498108b5589ba568b00126d335,
0xe64cd1dd0166362dd1fc11d0854dd261694e00295867ec9d20c7539d1500c9342ace4a8a11fa26080a59bc42728519bb4c190a3cc310bc3907a244a800c62c03e8b07cf520a0d051314348a0a4543692110e31e351dd24546887914048a82d23b2011b51ab9f4df2e41a0b0cf91823f470901222244288e514b2031edc4bb24888b1c482a9824647a91113848c88ea3c4180083632e14661271d1e00198a5397a9bae2083e00ed566398c1b1e428de01000fbb9b49b0e328fe144ef383c3747da68886d1ba46451921233451d1822468a42a6e8459015d80002af172f3c0bac01088de01a004526c2c01088be5004a2cc1d10913afb0910020517c4948a378c681386004132ca546002112dc491324c1a40aec004c3208c85dd0aa0599811863d76808802824980a1f97a2d01864a8802814d82a4cfd26689300150db1a44fd501226552600219d3f44a9360e9302112a8aaac005432c292626a80a0010adb135983a834f70166661860aa0d52c618e4b851800aa4d87a2828b36498e4b75bf00164b31c48282dc60280c4b2c00473a74bb394d800aa4572040700104c306598ba20e84e2dad515c004922164b10a2a2ea32c4170010e932c61852acbd09c0040b0c0d660aa314598530d01d01386818fc0ae1895183a2b8008449f28444512271a0a2780c0306cb044580b6ce11155184227697e0670c13ac0d0604b30d4d8cb6c1917c00,
0x16269b044ff001588fe80e31f550d1c24647a87441307822ccf920a404348a922a444002a5660893e888d11fa23ec9f234428899a0748e87d11a001026b2c3f000b968c01f45e3037180328b00188b0600ba2c4d9162e83513a47289e2200222c4004038cbd60ac801b8b9007f16a8891110083172468f11008916006396200fe2c4001c5c8008023169392a2cc90026cb15327c91100448b13228e91d08a200ff2c2ee813a3749b414148750fa3248a84511d43ec84a0454003258800842f96ab80054b3600f92d5800acb000b6b10038d6003f5620077ad43d9001096a000d2c4001a588004da8ae64871f80aec02b13bd735f3a5c09500004b1553d782640915c0102ab1b00462a212b1a610041a8c200b7418008341822ed2009159840170fb0842cc009e418008271922a08229965683536002494616e940118c3081668b0543f2844004a233a0a6ced20221b25d20b0c0539a040706419c20c3d472ec0d364e834144b1163a10ab1960cea0a16459426c04498e459024cc111c740590013888d160283105190a414d8087318e81a1395acc7d40b4c05d68281e0424c428cf9063ebb0138661e68082e0238c5a6c1d268280d01c0056a0c7101b236899225682e002411322fa1220200c1aa2496e848b0012888d22c1d2022c6910c447553248292e02d8ccbcc49263496e1624901d05a606eb424d83e89742918a0c1150e64cd1dd01,
0x1ad0214c223f8d0835f70108619b60218c2303800c14588c8f698f28941701246b5d62ee31f580cb047580bc306b6e78a30f90e8e1e65a9b019e7050dc6a4734c491416180d0384a8da8e4570b4570132605d1844c7394cf4045809430acce86a809631299e50a1e2ca4505cb5f650f33f41f416406919a48f0752f022862d07d110154302cbe82e88a29441d00ae36690e1894e82b31b4668d11434128001316007c58a32639b23f803f8b16568912123144e51000f1629400204045a5e00122e501936419fa280c33c42889552364010c58004304c10b345cf9f684b3084580b200235e6cb8ea0e6584a2d4469190fa204e823a00249870f8d226081500a0e542126002002458010c588864c0b43a3c0002d56f299e0d660081518180205c606db532a5a2214a200ab558008f64a009a458048010488fa8c244008b5d89a92798c20788c9d6d8e3ac7f5b28781a4c0042a8ced660244c4012c97e0cc33c6180083418222c0052b6cad4600231760eab0b2231c650cb0116701513580832341800c14d8eba02bcc24cd2f054070012e8b134186b6c6d05a6c0041a5397a8c5741a038149e6982a3787b0c45e63625de680fb09d348fe0264c42278928946486e002f539c004530c59561c8b1354510bc711600b05d227181a0b79a1a3e443d6034cc525c0046213459c2174a71f5268b07743556788ee03bcd12b38768264f916269b044ff,
0x5a253810832db05b622204e9c241a024342e20d19c352bcfd16808a036c06a1c06180a734a8f14bd059001175369c4d061ebb0010a4339c1115cf906728b00108b3425402045c9aaa868f1466489da0011af395c1d10d40280040a48b109b1cbe0027906549340650d1524442088d1921e4465182a00cd27d0e0106e30b2441a038009f54004330c200bc4584015a9b02798728f502ade0ca82ca974b107c20085542910c50ae9dbec0056b0c04118249f054d880c040f00180d30265800855870854111654899321dae116025cc4b4c62408130282e08bb406d88a9755050612ab00142a82ba2c830c540db617a4507cd95324d80a63048b0f4e741441d11c08798b50706104fb41459fb20420c332029cca38c2443b4e17016068156028ee7ac88a0cfd1bc06218568701806f9901ae6251688c80b43168ae0e21d2602a842a784aac292682b345402accda25a9306742933c319076d822286ab4144004922e2a8e0ca34165a0b254893a0b48e831000f15581a939b2260ab3f4d8b22348d105a3944910008681aa0a6c195dcf1466a885aa1080923b200217869fa124d099376da0a258a85221485100ba00230072091367cf58622c3006fcbdf70081740c0104891813252827d8121b8ae8744737490043ba0c25990769800c04d88aa0410043aa44ab0802f9f60268c1a9383a0c0053200128ab011e62008674200a54071ad0214c223,
0x6b85fd10050a2c0041ab38009641005f2ec0056a00108c86680104eb0011687e02b8c6bcc00412ac200ae55862200221761421537c5048a539ca2c324129f8ba0b85e8012a94e348ce002318dc05d99149a121a10ca30011282e60a31550cb5e1885d560200c3adb8330d091fa014860951945871f658ca8343a8b3541a9fe18d327659f220478c23ecf9060032d565cc8c25b9faec411628aa130cb9000cc74355025400545a2e66e31244e910254ed1b2a2289aa00006ce60dcf80422225c05d0040a63858020541c0040a738008353748022d46002990606009944005eb200235560022dd0a820d37c150614d3001268b48410c0c8255057639a09467e80e002614fc39d0875800c07d8008160f1891265026c6125c574facc04699249882278cea3637016a60943d05a6032950dce9523499c20d0d11957a96e64c92243643c563a06b0e7a8f1122598a3209a190652b1e6eb32843e8a22a00271037cc18cacc0547cbdd68480054220a4361cad05cc92320940031550b09cae00213072130387c3126001a9e6ee01488a00824d708027d0189b0040a079401728200c0441153151840116b31d44b114c10c80e60884013493001408b0015ca312d7eb3064d8009e419fa2b434ab00102c86a4cf10624e80088599b22348311558008774395676eb3274004922841f00106e3001809b037d8a08243f16d0e6323c192fc625a253810832,
0x39cc1d0010497e24a2d59c0044a5b9d36c2948a270ace0020d12265863ec7db6828b5262423d07c41364c80e6c830010895e04a0e828300128883327ca1e849b1d50e9b045074241803a9637b8040a53800835070012c832802e9b60021590011889e1fa7a4415c6004ba6cf5261004120b8008a43709150885392aa1d57c79000b344fdd0011494e7a88d09748f0014489c32cfd5018660d8fc00713438ac9d94284e2686e7e88e35a484b239567434388301ba8d0a700834986701400814df030041aa11a42aa794a540f30802fd26516440180c840118bce0020511c2d1bc00602ac0058a22ca29473a808b37758ea21e22935c5040bb324cb1b53e20905c4159c04619965099023a60587c2e470be557017261910554f415d8008e4980ad79632c7841a0c7163d0d109104c321646946109ae82a95207806be759020cb111d6981d81268b8040abba4016c8b00108a800834e72802412628e800ae649d0009341892a1004422069301da61557c005722029b0011698e00255523558008d4da034c0551955571d1c2bfe002b5d0010693e0020945c25d0345800845f70549808636c85e3aaa917c4511c04a1874070a514a89b250b8e0ba090dc0571835070343f1a65808f3508812979fa6d01a600211d104981aa08885aa381321690d1821054fd1d2a00228a72b809b3668b3a5ff072e7b0d7008149700108d3030041a6b85fd10050,
0x26929dc026dc60022dd02e00854176802e110a48f28024d17c15460025117a21005fa47800a245efb0010ec7e0021527c004325b800997d8c3ac004123f812ec99667a86e16a7d060a8340742515d054610a40a236b302799c257800af418e2478caac018a4e7dc02099603c014e85ed0040a7784fd100413038401068fe0025931c004122f84bec004426b8aa80168930790e88a27f84012293024981b250b33a4d89bcc1940a6784a5f8008f719ca6f8168655a0acd01000c1541840a3b85a8d052601600bb8e01048373004126d25e83e008541f0802255fda008e5580a33800894cf0862956610043227800825f70012c81e0282e002d9767695e0020596409ce1004822c153fc3243a2c1d0bd010bc0040a4f932cc0043ba069fe0026110544f54fc00433079db280a8009b518120c7d19c7114065872875181a2c1915ccd5652e9e2a002cd4fd05d03d2f237700b34af0802151dc05161004c24b8008b42f00154d30cd002b9508021d661004a22f80ea822ad49c0051aec284db6cad500108eb054870b10ae90a9b800c0740d55acd05141440042a4c51d084ff41640046a6ba0a8c1a5aa2ce111d4ff0012483e42e8018f7d9b8144297840124e300124cb680205e6029ae2ea390e20c0043a7f800964d7001128ae0ea32645800854271055f0013c9fe0021509c005123f8a32688be04f301586654bc004e20c7539cc1d00104,
0x81541506002c1128022d508022d04011493065581800095d0e0116933c41e8800824072802ed8606008774200964172801358a6e0150a800a6546c010a82e002d5a626009a79b40134eb080129264e014e88c0102a30b00572cc4c010281e1004138c003f4b19c02610602bb2802712652748a4b800844370d4002190009e40aa9d80205969004da2f8400ba3f370aab25400a979a18023d1030042a1b8008a41f0016682e00163f98e010ebb08c3a009b45a18022546d0043bac004e2038008c4370802311dc005c21b80017f85388740102b3130044aac200844474802090bc005db6c0042a3784010292e10040a938820f940106e3080205d600301b604b30012cbb3d44f00345c86700827184ccb0052b6c004ab6c6c017082e0027503cf105d200bb41f1744004622784012693e001657d8e0102f308e00af5d8070048203b4013eab1440700106a0e1004aa2f84294c96e002119001608be0021535c200825981aa4e8fe001a483eefd50042a2d8c011a84e9004a26c25108026513c11060022923c2008449800a5437001068be0020521c0043aa0029de6002190dc200834f72f47700104cde002113fca923c200e2cb8380533cccc010284ed0e64014e87e90045a838009d45f28024510010e8de100412bb8009c4073e59813ec2648a4c1909c6103c774008b4bf0f10898e5cab0c457001049de3287e20a30b510026929dc02,
0xde0217ff1ce6a7320e0ec25d970f859fa38434f895c0033a44e0995f9d708a3d4e38000f985c39bab08e00126117000da8238009eac9c016b40ee00318fc7007abe73800bbe61c01e83f8e0005b83700172203800e2f4dc0028118e00364aa7000467b3800b57b5c0027d94e008b6427005680c3800fe3ddc004e648e0019fd47001ea5b3801e4295c00710b6e003b6227000416f380052ff5c0064f64e00543de70007914b800dbd55c0017da0e00041077001ff2f38009cf2dc00604bce007645b7000076ab80161459c002a0a2e00699667000f472b8004708dc005bf98e002f4327000976a3800853e1c0055e18e0035c1c7000cf2b3801a7591c0014a8ee00115a0700337f438007e521c0331cc2e0052c307001c9453800a9e85c010187ce003d74c7000a9e9b800596adc0012c68e005919b7001d0c93801fcc1dc000a942e00238447009344200075473800cafb1c00083d2e01069fe500167761c00a7068e0111f7c7003b9dab804230c5514b150056ba90031d8bdc7200463ec19000904d8008144005122100122f49c0265a69005622564000c2d09c0209160024d51350a9b00120ca400b179f7008350768020909c2008c51b4010489e1005ca6d200b441840108c32801e57d0e0126e8008f4584010ea308021d5130002e801c02c10610744012a82e68881802193606006984a3b2440134cb2802615600209000815415060,
0x84908411ca144608942454968f925a0f46e8a2a29cd30064ec09c360c670e414896aa168912640c81a42440d0924245192321148c8a324741089117a4744e924a2569250b21a448518207800bcbe4e1ec60f9a24444a11d20a420e88222456e8ba2068551121848ec97a45441520a3348e88aa0647292508a064828891f21543c8b553043a87e001bc2f3bd441da6211b3d63a85153348a8bd934418d2a50c89a2488091fa474428550fa3d44491510a2448f124a134408902214a99a0648700097c15c92cc3a825272c7910774bd90b443d09a1a54c510d4208811521164bd12d44888910d45a88e22a44851e23b44b151b746925c0056f2072113d644468c993044c110c451513226442109216640913e4348851422528410ca2548c80950a4248b117a2a426882a2445ca8ca2928ad10644a819515422893a116d80a0b8015befae35c6a0bf303a4c119308221e84d13a21456892a2243e8f513a454488d19145505202476489114490889d4940a8c5023a3883074ff00114005c30cc413c6434888bd1424543487d1122448c901a4748891d2224748e8091484909111e24244888fa484329250322847a83512143686907a4a441525a22e88192941a88c2ac0527c0032d40736c315940ce3047cc185307d8c6089523146889022848ca9b20544ea93b138000f450ef7c62162302e8c1b1303e0ce6930167700562706a0bde0217ff1ce,
0x413ab4720a9c7b38fb76ad1c112b4cee4267095712d2bde3896c8cadc7081982e03637e4702bbe1c8bb01380076f15c3c5311ae21c66e6710ebe62b87318611c6200905ce9c2f533a4e00356ed7068875f1b70e0d0f22368006800b70a85991754e9112214d70603be64dd5044888c1503bf7509c5205543513d404883a0b43286d22a3a43e9211002a832dda3266893a0d41290513b4588f92423942dc91a838c440d07321a8872a228e552a45191b22341ee8a66b857415508647514840a91d2521a4928b1036dcc4ee41362685d23a4646e83517a288825252434788751d20067f6e9c72ab8d2a2a932544688105a26caa02484448ad242354728952424947e8c10b200322dc9dc225690514348c8d517a4947c9291b24a47c89f2484388912084000563738b5d98a2b48e89c22245e9212421148e899132494609251fa2f65111b2a00c10273fa5172a440550154dd935402c9ba294108cd09a4847e91d102074148dd2523c4968a121e64a1d00116ba5fda8b8b216598d2244348b9232474609191423d402921212494628751f2a2c8ed1274d8214188eedd41c09160c88150448caa3a2308c5242a8e8b91fa3545091fa4049492d21221e9351604e80084d58f65026ccff2a410a84328491914548eaa1a2788a914848eca3a2968a3a2848922446580457706ead11c428932e41a8832214ca3a39430889130451905a484908411ca1,
0x452924a0754a923c01df05f709231606a89a02746100ba8c8890ba2348a91d23a4348c8fd142464829091c220c921232454809191d23b4468810723d4128bd1274948f516a13519724f80008f26fc936108491656c82a1155192324048491d2323048c86121a404869211da3445211da484468a4a49492891232474888f50da3b45485914b6409260493e0184365b862988284c437a62c43e88914a2e42a8a91422388bd12344651622145e9211123b4868f10da494908c52421d4688bd23a484508b50d2394948cd91d40c882aa10a4e0003a2d6e0014c3252de3be00377334318538001476f611e14d0492710db110b895753d9c4958dcce1818b61712d55eeb89819cd1c4435652e2670aac716e1f62b8997b029c26fae8ce1a9adeb706bd261b88677fb9c3e063d4e254069a7113282ab8e41ad7dc60f7300e1c4b13f710b6f71b89b0573dc18d8d16e00b7f72717ea1dd38f10bde5c85c3536e1a641d971f1d483388a84975c507d278e0d7407070fa372eb91bfdc8dc99c4f7ce3215c3f717698aa389b55cc9c523c9dae0027bf270a332fc317b6e77188b04e38d013855c57e20a2e2c92f50719d2a9b3b54ef0fb3f55dc3a3837ce1941c30f593d71bff52a3895947a1c45ec24ee2b3e55b71d0bea5b91e5511dc55ab262e0d4fc2ba438d71eb6873388c502f1c869d92ae331eb1a720eb9a1b8bc118adc79bb89ce3413ab4720a9,
0xa542501688dbce14a621373668089b26b95205599432568ed23a0c75063e232313c2499fa9b9d32348a1aa8e8ad1475580951162e1527a7e909942484a99224290920a5b953a02933141892151543e86d13e7471000c8b160035116be54509213a848a1328490937c0593f44c910a434519102a3288f2282a9e224683136039206fbb041893d424599a5380accbd50343289a21e49091d54744dd54b618003a382e910f2a5c82aa6ccf92bcc1946443d90d48eea422488112221c47089f20c44e11632c03dd02f7bea84fcd07236499138545554548c8bd91d4068a4a3747c8b918a27ea9c34c007f16c708e35756980058b07cd510d40a849911445510843e897a21444915107442523a284908591344688a522a46088109a3c4268b911c79805ec3e4e12e6a130317c6d11a3b404821536446153644e8b5082a0ca90247484881a47450d242238898248444d1d22b8007ffcee01c2581f06061187e1484111441880512144fdd2045a8450624448a81923a2448ad1194829211ca16548d24a274308a52206886a33800c3e3cff503a0c0c5307c0d01a2641489ea27c8c10b20254f110a1a446913f443113841a84913242474894240464890aa6884d132a2ae8d2338004eb0ae25668ca12612c80a22c8351320f472887a254128a221443e90111a34446d08a28451d18222c8052223049086d20225a8991434108a90421d452924a0754,
0x344408a5260c97e002f3e92e1d460f83dfa23b8709f639c1b20a777b6b85402b29c0016a64e2d01c0d645d971c830244f089cc3ac05a6504704e8106b8b4d80f49b64e5d1197980025ae2e029973a70c81e033a9e63975d8000430ce01b1eb5711d3ed8b82e69ce9c24bdb52e0ef886e70954539b8b40f0703f4b1c018713ce2115c003e8297131df4cb8a6fe07dc189cf16e610bc0221c12705b952aba443f051f1605c5973e9ce1ae9fdf7115eb4ab84dc541dcf26c992023785a1a008e0207f57703df414b8a518b2a2e8ee0e2c586b8a658ca5f86211d8aec925c49ae40371b0977bb8ae35769c268fa94e894bc2753f7870aa5e25d9855b930530bdc42878775f6d4e291087a720a0e122f893b9452b0edca156c68e2d062e9de20cebcfb874ff19563499c7a8f85af8f86e5811f77736abe1fe20a6b855471163ba8dc52bf81744c70e5157c5f4306d726b0e5a38a743555c46b18b272cabe1c63e8dbad74f9d0654f085c4f85cb3258b0e32bef71b9d3a2681d5aab8b2fa904e1151bd44c0de024d0511a56f00010184371ec15bc4b8380677c8a03a80c8baa66aee3a861acbb275283405470d54a146269150000ae34c7df54830f56f01418fd49004f05141518eb268aee248f9100014725b1df0567cf1263a8b17911cbdee24d05141480a8a225ab1e84871d145c2dbdc200d5056682ca126f812cd01212474168b0a542501688,
0x13a630dea50cb6d01360e91e2288a22b41a3aec0f8f67a7321301c3947c2901c15016a972cca126c9919a2308a0a2c51065282e108a2a28a86911d44e914747687d13b4587a4c19f14327389b3e44811ca234449941480aa12234830249744451d22b26889fa27cc300c6b515c648c99dba588ed13f474ca0a5380a8d0551348ce98225cf300b06d1de7ba809019354509940450913b5449162c932b54050fc9994142caa12394608a3a245461b6042e3b6b8691ca0a4146e8f1142447016580a424368b444868f1d47550911d44ad1306461b6264e01b3d34cf3a44b9022a3c88324344e115a354485152474268a1a1b40a90d53664e992940703b2426dc12a1abb1941f1744f151e44b104a0843e89900338b02a3a4828a323344f522a28e915232474248ad202a6888120a23820f54c8e3d05acc15b62c892229444552f548516228c91905a454828e123a294309191ea3448a8cd14848e90d53546f0436bbf1cc3a1686d11341691512e42ec87a3848691906228a8c514345690d2321d4909150ca1849091d10a1945089915a1443e88da278113c2c0e199074d8ca24a8a322548890d0ea3345a9191c2404728bd21a1a47e89d2354748c92423048e8dd1d20f45482911e445517a2328d10e222e8fe102b962b98a9d30f5409104549514a202889a2c446d10245ca94aa048a90f224460ca0a0149091d062354028b5102344408a5260,
0xa0e4028f00815980083718580215b6060081440040a0fb4010482e1005922c2008144700102ab01402880a27840106eb0450288e0020d1017181bac0040bac055602d30011ca3001068be04e0e3fb82336171c1a2f82e4fee8e0925b9a72680e0abb056893c9c530c033f05f76a81e0a9e3bdb9561822240c30178c7b1e02ccc5560ee4211b839039d1de3cced56110412bb84d7c231c224fa0acc04c074774aab0a6980b00eace91260c8ee05a6d3dba149708288105c3ba248335418120782d9fb26e4105c11137440830013176c06d325776097e7af3165fd39dc0eb9b48ec9b6108892bc1e98ec177eaee1bce609b8540f0e1930d1cba4cc529c2c0f1a7718a9fb6c9913c03b2ab377af33c45f115f3bd1dfaac6111c497a86778295e11ac1d9ba3419fa43839f1178ea9468290e204ec62384a988e4ad34146f0ce94fc9db2ab8b4b2628ec50638e83ba30e98a63884f8b9ee699224470083162f891d99d6e490644934144e5d2e4d9c2578c64643aeb150c65a0aa8093e2837b503b149a0b0d0925c67dc9a875ae8934d0535c66d4c3a742cb24482a9422d0537c05361ea75e33934da022d011f30cc929d0d15a238c9bb53a041a0a28293155373d4d83ce9310ee9267eaa0212750120b2d091dcfd168a919900011fe12dfe11d3d4505d415581aa38ae98034e89261089ea240e30654f917cc50684ea3a0d259000113a630dea50,
0xd232d0507267823d4190e21c682c30765055680d302474761d2b27cd34147a81e01b7491bb559a022b84edb096e9dd682bb4040f1af46f7dc8bec2d1bc78873cb78299e35de4d93c174ed19c7321c1774af30c47c8ee0389eccbb744b52612ab044688b40459c20f85acc711da3f744abd9377648d95415505168497e0002404bb97c0a8d0139c5859b287488341518cb27e9ae888a226c359146e77ec96aec1917cbd22a27c89faa8a911361ad9915bc04cf344068992223248a88aa3748c8c55600022fbddebe024d0931c319457584a3c7bceb113bcc890bd1116588b4554911ea3546288514964c916027404a3a8454901a6149b2345f01460880448b22a1945190223e458893a276aa221f74e1260f2dead38f51ab2c419723050f15448aa2a178000c8e3d0df328bd068281513c1c65aa47119347d1521ba6c91522228c88d21d46889ca4c7d12f71815f60f2fbd39d09514549d13054711823d45682910a1748286910a3a43c8cd23a1043489ba1565291067581030e44f0df634911132a5287519a274268ad22a234428d11224040a9051924743c8111522d54f951f4170543f621c324c2d5244668211421041e89d11943687d0ca2543689da2448c86118a474668dd2123241c8a51e20041163c4368ae000286ecaf7cba2c590d221e87106223a81510c4508d953742691923a26a9111aa244228fd01b21c91e0000a0e4028f00,
0xa8c9b0ffd9d95d62a6c85e0cfb184582a1f45891591f48ca92a47430a31a478e89d5aa369ee5ea9aa24686510843c881a2628a3220cab0a478ab5cba07749d2dc11b63c8823a5089110344b91c22868a2a1e48e9111922388b01592685cab248a4e7e8d516a0744611a2268893a2243c81906a4640a880238b1f23f444a9f2292ab00013035f43e2d362491511848c8d110a541d0da395479e609dad61bb2442d13645889913a3843e8a3228c91d1024048e8b910a2c452c800c4b142a6ee3011df9a5dd20780a4d11110640922a4143688e24547c9151024643281910a4648e91d13a44caa021783202ceaf11162083d53942a89922a26a88aa1d47089d18246436825232214668bd1522b4908b514a2780002503d1f3c0205098020501f004124c004132c05160020911c200816d800824af0010287e1004326c200845d8008c740042a8c005132d200847d812ac200874181a4c0040b4c59463eb315d188840106db00104883a4b800aa6982acc004b26c05d0a558c34c0047b4cd93600241667ea304746d482038a08b759eb2c004636c0d1ca2c3d4134c5d0dc005ba4f80088642151e458228ce11601d66feb8544bd15d0110ed2e015c35b2706e099678e8b26ca501c4ecdb3d77a8ce0182183b8544f55664db0248d86dcb20381a0b898a2058ed501c25fe8077029de8282e1dd13c03a842708599723e41700a99789d232d050726,
0x2f111522289152121748c811110540904a0e55812bb9a2e38060951abe1a92e000ec2ab90a1a8e82a30a651512f43c8c593f40f00027c3dce54cf705517000a6959cdf0ca7166d942738000512b8867c020d0409e600814172802055230046221004725b800844bf0012c831e400275361004124c2008c740053ba90040a038134c59760483082a950652b348022915c790fc9d0008c406db0010295e3e88eba002618618b300102bb2a74200857985a2c2110940717d1690e1489e002651044074045800836d81233892038eaa1220921c394aa2b8008d5d87a3c407001628b034182a1f8a2937d83a20ed301766090fc45a622c300154db0f459fb0c0d36002c909cb536122053bd0107cbdd0010684e2080e34d32f758a2a0530c1aa781a03802872c0088b90055172d05467c830048c58548f002517a15ae81bb812f1139cf20d05067690511840f06c3aa71c72239434d01067efb0aa81091d5b0ce50bc480c77d710e25a53bb48711566e99c1a03a12acb903c2d3a6aa766eb31450516168de05e41f93c06509065687e8689514045a85824f5375e9b3f550527ca5d1092e109dea2cf1b67e94e7eaa22200024464493d8a67800d8b662ddeca739947e8b414809b0e4af4745895d661ee853684b30841832178aa4547080900274b00178b0224244514609dd4d7390419624144dd1923b5584247a22a88aa2b28c884aa8c9b0ffd9d,
0x470880428bd000470e1e222248a8792324648c8a3a39442a932200c6decbc348a8ad2221a4888f920aa8c8023c58a916007579e38719bce308a116a164428a323d4568a55424d82255f82e1446e395a4440eaa223b4548f10924148c81d8601400d4b858181966d79d24146887907223ea95a1a47a895b6000544239a819ce12a4e0000f42ea98f00814181802092fc2c01049ee5004632c0040a3f952d0022550790a81e06830011287e048be002297619245a6048b00106c82a20c8b0c904ace002095bc0042a1b800bc4d8b28c4983b6c04d18658f14574e800bb698748d458aa6c0dc60024d8604f30010ea85aecfd51e7980d9304a0e1a83e0438c2207808d302a30a41a0a8c3340a4c5913cddd00120a33f5d8708c5583a1f800846409160ef30015ce962ccb11c30cbd901a860911c1996149b1b4670010ae8ea2c9dc6768025f21f89682518baa5c95e0db0551144e91e02c4c43a10d30145701b460d47c0046aa76c9fa3b804522d6a83a12cc0116586501d90f4cf0193c49f2844329406d74e94e768a2a44541a995477828052dcb9222a8887150748c8a1a22007a2abc446c9152024645804fedc4f1121a1648a8a122a4548aa8e200171647432a84da7644f0986868b44641922a03451523a3a4583c3534ef111c245432899a0648a8a3b28686d10b21cdf659b8848a91110243551913ba2a8a2a29418a5f07d2f111522289,
0xa7105c0d961cbb0769a02cd01262c88ba14445522a01506dd161085e7ebb0249f25451511644489111a501ff2c470f51f1a400952d400ba5800ac58a523a200122c00518b00162d070069160ba0b248ea220013160085160013164244a88ea0035172009d8b40c30b549d1a22746488ea1948681d128443e57aa10aae74ca1a3b46c934054250121040c8000c58bd032a548a512a54055003de580cc56201bd2d8f3f447556002e2c002b2c0084ac44914204464800ae588004ab1166400135a849a84bef89372df9f22329155454589055146580015c76e054c5813c6c79d32868811aa26a85552145c89d14aec1d500059620e821800e010281e7600814872b0c400b044200815982aa100422cd2469141004430c4744010adb001049ae0ee30010aab25424a0048a8ca9d037400533a3ebb07740581c25871a92d2004eb228930413e83405980ad35e81901c192637205e60248c121f80cf30200c7a17a0a4c1a60a0c735623f9ba4c6060ba82d31492aabdc6029cc534c0525c005125f878c045718740043a0b8528645f0014a8ee3e22915cfd91812ae32240f012660569c0741a33a0227a024c66400824871575011f34c0db680a3084488b9145403c8caa2f842ac3927c79144420892a21404bcc0a1b863a7c90e010a2d586a0840288aa21c841a8d9f70c93e5e86922aa7c89106a0b541d66d8f78484e8891922a46470880428bd,
0x4125b8e2244930013ee94a4c004e3ecd156003015027d97a8c005b3a28e9ba0c5255aac45660298c2a93800c05180c333d2045982718ca0f17af3001188b336d8008264a9060aa30648283e0030514203a12021460d1bc0891ce5d7134d800bd55a0a8c990dc0589c149f00136ab3641e93e038cc3a339f2538d89f4c73b75059018c6c191842e85111e52e82e4c931b45912539f24d0912e41c88ca0050458041160d093600f62c003a2c44d1007516003b161e5401d51600ac590e01062c00362d49d1c32248808f376ab2b499122348551922241e8859003cc58345dd3dc01f45b31f418e31e448d11254b1102266885320079cb0a431dc45666287e80ca0aa22895a0c65125458008939811e6f7802a8b16a17441950c55832a67163994182a200814c70e506a1e1005b3a50040aac0040a5381b0c0044a4ca009146700104ab00106e8008f458008a64a008941f017d800854582b6c2008241893014061990e136e86a17812824d813cc05f199d248b0144f012a6092bc991fc005da0d0101b6c0431825ef01d2600422ac3d564489cba7ec9628c04d182407094c71f6580089499d2a62d309918f31641f2a6d8a08242f0b698e22ca5c6548604720780088404a9fa41427254404a185618223780a8380a8cc83758a2139ea6c06f98746f017c6090ea2b882b3698120391acc6d56268ae0029951c0d0fc4905a45431a7105c0d961,
0x19659700148932654a008a698008340f0144004228f91a1b800906d8b2bf8248257f0b522b30016aa30553741758008657740545111f6d800994df3d4471717ec8080328209461c82e089fe342a976068a1220320c224f82a1ba126c704aa4380de3a6c0e6083001f68b0764a977c0c4baa39b38d0106053cc0a379aa20230cb30c41d36546d51f55f0d4548804a62c3b20883d0600722c870349f3354004122028b09544110a4ce16bd0510748a8a322002510288c1ca9f24c352029b9d322ed30474019390b5e52200934d8009e440d100104fb016860c7500209061004120f93320481e16a1444018281e423a392116bc0048a4cfd5676c8a2845ef00118b2e828b0010cb1e7e9b00158e317d0c93097185c8e930896b6c294226b8fa3f8d88645f026182a2f80a83128fe26aa123c19265688e768a5160314d1a0782a0f7419e604db0d7580c0325a2587278b28456f3f54f51637ab916148ae3681e5488e3ca292bc8503d0110220619a61e93e0c84e828b35439a010c5a5e60ab2344c9361288b22e540839844070752f0545ca8ea2b416880e13a0e892d39224c110c203544d0db22aa10862e4068b0f5b741646910f4128b5d0010ca300b04b92b74957bc09160857ca3ce01088a228010289eb6008342f130040b210043a7f8f320020523c2008245f0010695e5004424ca0e8010a99e1882e1004fb208930017c8004125b8e224,
0x1aa6aa6e0024d36728ed913450149c8d501a663109c41161281e82e820b7dedb8041b0c2b8023d15c4c011695e00209260297e10047a778008641f034f700180894010aa2e0fae5d23442539c005726389a0c0050ba5c84e668b3d7180e23002116bca0081798c28f84010ea6e002111404987b0c3505c798632299162a9fe82a8bca574d925c4107d0d11f908c7e02f8cbb2c0571bf542923ce903d0506000130bdb1bf06a8021d0bd0c012c92e11154014ac8090323211060024137c006022505f980116a3e1005422c119001169ce1a83001068fe57348a738bbec004421f8aa07800825b70802f957c041188518ba208aee8480041bec4950755f0017ec8086302f30259f00160931853700174e8332c215fd01d13162cb025d70010c5a77599aa78b1e6a8b1100004fd8b24f8040aac0f80a0c01049aeb60813500572cc004724c2008a4d8009247f3b658b22100602ac04518010cd30a1a00432038d3a16a0955c2547aaf800ae40023119c11360c80e0024133d05e6105e9816a61501c2929ca109c8c7d95b0cfd008530487e0228c0ab38094306b9e029cc22cc1967c00572a0aeb0a48f407d810d46174141808b36093037989203842578822240370c424b9432048ce1a9151422002ad6fce104a4548a91904a00575c717029de00844e700102e800814bf13004134c200b3450059a0c2849442f00170e90aac04819659700148,
0x3b22a8b334a70014c94e64830035707275e830042a13bd8020533c2008c42748024923c00413290055a5394011483e28a5e002e925c004fa194cf001048d1c63088e3e8004d2278daa2527d160898e6c88008140f18450119c5d160022d33c004b2acd52dc0040a0c111610aae00211663ea33f4e70020cbd37008e51940104e8009b4981f0041a2380083467030046aec004128f800976184017886e6ae82320026d3bc00412ac1135c0040bccad37c004224b83320021110a63848d0299e002e509c0411814a70a4c71064ed510d649be002a566089be708300108897aaf8009c54c954054fd37c004fa0384a7b8009544491610a812a6c892a5b9ca2c012a6f39c02151bc1f802150bc6c0112a1e002053fc0040a238525385b250043263800834070241f0245800944e7001089de16b42a4c1101c0041a639cb4c0c493ec6906022195044f700d1285e5e9de04a30e53a832750f05130b32055700112884a879ba2c2652b2049b0c5171b1089b405070f13adb3748f0c71a122033cc220c6547c00915a49c02910fc0d503024122f87aec0059a2c0046aec692bc1843b6c004125b8128450f001669ae002f9260027991b4e70010c9ce12a4d53250f0010ee8008745800817192acce10fc1905c2009441f0f45f0166659202ab80f130e84e088de00289f62290e2ea2d21c0505c144f203943ec3505c004e222ecb084d81aa6aa6e002,
0xb20f8401629324441a4d8024d3616008c49f280205f650051207800814c70003ca0870095546c9118a005626ced5083ac1960021545da00834d9d8021109c0041203800897d94010e85e002150bc004221b800886980084447001068ce001cf05ee010284e90049bcc4516d0042acc20085519580205e650042a038008240f00104f328021119c200854580a03940102883ba0c85e00211b6168ce00242ac0e0104eb001209200886984013ccb7b00452cc1109ca009948728021109c811dc2008444f08021107c194616a0d8606a83acc0915c00432cc5119c0048a1382a37a02000294f27008371a4112eeb001068842acec0102930671818024905da008240f0011088e0021501c1d90802290dc200824470011cf315550113c00602014bf08020903c2906168340441113c004220f8ba0b8138c004628c05d62c8be10075d6a9c0209d430044b0c79908025d1611d4125780b0d6c010296e500412eb8009446f0802054604bb08022d0bc0044b8c4996002190dc26e88021110944f080221f612bb16502a8127f88c8146f044809ce0020946228ee002b10823789327ee8005a847380432206ca4690ee81f0042243840104b1e10e800814e703540041a53800884ef001308ce0021d37c00412c784012490e0da052fc004120791a0782200178a2e0021939c6d06002cd29c0043aec05464a8ad1dca950010e8308449503b22a8b334a,
0xb9c012d990e00339c37001a85fb800bc939c0090140e0078c3870042a29b800e9285c00f3fe0e004be017001aef03800c9f19c002effee0016b9370018e21b80081ff5c005b07ee00030e07004909bb80012219c0060face011e93080016d66e910001cfcae00f62457008b436007c76238045a6c8c0007a1f700a164a008269a401329304442150002e7b370083750c0037585700866584015300e700a5458580245060024d000be41001efe71c020523d2008d4994010a88008a440c016088008b4588aac200a654002a9cadc02094bc0c651600c0411051bec200a754a0006772b805ba0c004820c2009d4002bda60021510455800b449892210057a0c0d969000a9375c029d1330041a2ca6ca85281465883114180092740dd4065b4000e9187008355a4fd00301d0802999610056a4c1d56002d15480221260600cfff5bb9492ac200a25984014aa81802fd1019128be508a4011ccb13004e1e8dc0271500120e83aa802351080299b6111400b1640056a6cfd900136bb23004130c2001ff6f3804320382c83004eaace15636008941833230b303000122adc02cd26364e80162c85ba14e47bec200834c708021516d0043aada00b5427080241e61000e31d9c02195030047a0da008f4594012e830ac21540a03873cc004f28c335980205a6d004320f800877d840161dfd7008159b4010281e28a0057ba0020923c004b20f8401629,
0x9a28c8390f23d45289108a4740e87900a1b800f0e0ce3908a02442d11f40e8a91e20c4208ad0720144890916a4544090ba2888390f2220894a104648390c23364b113d45e8dd13a2f45250922044c8b515a23c8ae0000a653815409263888da0c43088506230450d09a18420896a464588b50f227085d12a3245091923a3b4268911fa214668a12322748e10ea454868a4a0f4a7000eb12dc12a02930c44488102a0348a8f51c24442a85d0fa11484a98a2748c89512a014748812321748e8390e21447e91d1724746088503a3b46c8751e21344e8590422f4a7001ce789c12cc0508223089911a3240c88624348a9111f2464629152124348e91d23a214309212424248e9191e24748c8e921a4948e8d12024140e84d49c012369bda3bf801a2647061a0523800ae11dc9ffc2bce000930e7001540238006f57dc002bc10e002edec70011d4bb8009507dc0004d32e0056a5b70001a2bb80074a05c00c17f4e000fc34700033d4380030345c00048dee0011c4b7002d4d4b803019a1c00af1d8e005b9d870011f40b80053779c00214b6e002c2d570019ea2b80069591c000ac74e000a6d57001a694b8002576dc00256aae007c0587000c113b801ddfbdc00054c6e001bbf87000e6f93800e8715c000e642e007c62a700033beb8007d569c005063ce0035b08700034933800b4921c002375ae002bd417000896238004b4b9c012d990e,
0x543d0688a83a3154701b6dd7068610604ab131b2e65db325a8cd3676a81ba17c384cb9e41c832042a82990d44ed18328e919d0a9ef6d9c7a778c223a8b0541089caa88833944e524aa8c88507a88eee54fd1154648c80523a4748e9251465435103e565d5c634c1923c0903b20a893aa04884b25e88991148a841145449d14747a88123449482123a424400330b5716ab324970d40880d03221e881a09450d083220e97a2488a1b2648811ea2947a8b915229483d23aa02755093a6448890a2546f31740554454856688834745292113142492912247410919d00c49fa9d1a1c542103a22087512148489e0882d54447c839d0d6435d07460833945019204928e117a1949689a28c00df98b74089ea0441c891a2488f193846290111c0551a460885466ec80aa2cc8723844bd50248e8ad2020cc100218b36001af20bad459022568ed0ab2488a13ec092022cad04a0f5182b2068b4645889d23a474521537449911a33451d960022cf9bf644b909a2654811aa244a8623a4528e1760c88120f4008e2f4055014441e68c83454909210f23e4828b110a1244651137980001df4ef5105a9899012264328391b2218895132294508ed5612899164a8301456c82a0941285d00aec2113b47e8842a448410f22344e8e117224e84e000cfa8b875989422488690ba334448dd76389b0f458ba1740a81510e47c83074d9824745a8d509a28c8390f,
0x3e43088ba2648c91923a4846a8612422142092113141f00a61735c2a2c4912e74451214088b90f22a44791424646c8cd01a3647c91d2324746c9210e234490895a2a44490bc096d98371088e1a88daa268992260aa2a4548a91d1124748e91d23a474428ed2224046c8f114a42454a9222f8002d9dce0990175822202887a2c458885a26287d12b45c8018e59052324648c9212324748a8e922a4846e91523a2f47a91d23c00132e91c020552b0040aa049b28020900aec05909004494384b02205c3d2436ce1a393ec710876fcb84ff9ae9c01a2092e17efb6a7018fd6bb8570375dc1f90dece1ae2d7c70e06102b84cb6cb1c46891c6e193ea8b7007c590383b5e601c037c194e1b93cb170ae2490b83037ff9c3dd812ce10bcdfa703e9392b829869e5c2686728e173205d70ab530ab8b938ce9c408b844e1a4d1427166b536b825730fdc0957774e303edc37250d347b8c2c0f0dc4e3f34ce40f05ca708c6fe23867bd995c3cbca78e0955c16dbbcd70107f0238f719799c456c1aae3ef5e0d723bc96138da1b4d9c35da41ee1abc64871cd53e7b87a4603dc1e154cee13a5c2171a5c3513898366e9c6724a02e3e87c4b716b3ee439af1e26dc346dc66e14e693c7228148cfae70c889083b2ee237651271eace388303cdd885dda2188c1062865cf03825370a4d81ba0f0a6743a650717449994475110c322035ae5b81543d0688a83,
0xa832c4170125b5f9d5321087e01226e9b8a48f05d9c451e020d0513c2ef084d725e761eb8b48f1408ed85c0f5a5dee6993e4d9b22382b0f8d8e19061ebb23400522c4f0cde3a55d0a8c7125c2360fbb729e7b86bb44597a3f82bea6fce11924748521c4d7350f764a8f18da0ee39ea3b374892e068f5162354b16ba25d9c2ecad29c54e75aa701022c3f44558618caceea95fd0906399d576bbe44f1c64dd08a0c2fac6b5732834255092123f8caa788891f240445a6422f75289822d0912445a12278124d05361fec8a2bb7448c942250aa1223e905068489fa43872cc1618e27750a9323641a121388aec5d11a074465146451d5464928a3ba029e2113b24328f52684e32d798aa4748e87914646291510a1e48c83009ac6a9d9ba5c89d068093164d80a08426869925442109aa6c839068a8a02a38891a42551d10955291619e82e5384450911855091c227eaa138c25362ce8a320a88c246751904a486d8026f4bce8912755091623744991ba27a8317410d31b44911094180b248ea1a4645151cba6886910b4481960437e31b8c64191640832a4829b036581a0549812205479d03545121201406a9ea4746690123a4644488115aa6892111a718013ec34e7d860284e029b3442488ea1344e553d45490101a26685112b48e90514647890121a3846c886a2a426fb03977295c1a1b8124c3d12a2168a913a3148689503a3e43088ba26,
0xf1b5e25d1c8c92e14f052dc72614cc74cab1a1e530de0a6b8f79a6c4f010616a306f8d5addfa6c01bc583e14831e451154642491d14244400214976a890a28488e26883b25685919ba8c8b12768579d220d4573964ddd41549d51248e83000135d8c73e6de65aa84a0c75e6d7d7848992a1691e4aa8caac41500571720da9edeb834f7094981221287522a0248484d2222729112124344e9151206181350314e11d0c45112320b48c9192321a48c88111a3541091121a0f42e8a1660cbe196b824cf35642508a21e8a921a3a48a9011154628a12204608ad1344428f90134c026947f728882a19742922a2240e9191ca4644e91d23a474148890c22b45887924a337587f2b0e8e310b2204489b334419112408841232324089191ca4144910ea3c43488fa20689c2206eb02d87d0dc0a20a8883a4280d11e4388882254328652324648c895a1948e8c51ea4645c8a505a4149090d02aa7286e000169eeb88f04a31865802051030042a2f8008146f014029300104930b0040008b56013744e381437254d81150ea8e021e8fd752e806aaa36e51260954a5c3854c0c69c0002206e08e262b70177dd038e4170007b3b9c01321aee0d03cb1b6000fa16b9640f000c5279d12a20f30184cb21c0985d32e81a6040b1fa38450ad45c0182edee007c5e3005c1a41c1e2c206ed501c0925e1a71a88e1cca0a038079ceb2e1aa768170a832c417012,
0x45544e6b53a78282e86c90a6cfd160595b0c3bd4199a13a1b2cf514147c915122544ad2765732833f48a8251f3a7a800712d37548de8889722341491554547891913048c86dd0ac7edfdcbaec0503c119114580384b92247e88720f4868e522248418c614076f0907c21d244548a3200139636498d9ce728e35935745d0422588ad112460c92322ea300943749d7a2c8515b23c85514a20a91919a1b48c84552048c8f9132494525460498494b974bf1f440d267283112b41e896a2246080522a24083108a008c963d41e8b90f228552119aec0beabf2714930d543dd1044411f2464588b913948c85118a21e8d515228e8b922aa488698619335c2b854f721402e8aaa4c8953a048fd20a25886907208486879142194568bd02a008f16003916254fb00008676899f815d80a095690040a4c27802051dc4c0102c800834470b0040a7b80085718008169800814cf00104a8e388b0010295e00255100104a9b24c2916002001458ae4e80040a2b80200ddae0079bc670485e01803b1bc064f57603853d33a86980977590e5d1dc034bff576c9b277981b29132e1f60bc77008b4bfbbd750501c007d56e74488e40e802b8b5603ca6e2bbf45eea030c05bfad178286e0175923bc16580909614e91d1c5d85b0d051da26adb01c27359e0b25cca0a407d874bfc60f050fa2d0505c435f496780bb354996b6c254ac11736bb4242f1b5e25d1c8,
0x11a82e8288008349873204a9ca28459eba0022d4608e9030c3d165c8c12600239168088ea4c0060acc2520a4159832895194a034d833ac06498b54f0941f021c61549cf9163a81e0248d320083160b80088699eb28282e008f8b0281ab1c6f750cb426180aa21b4d56bc1458f21f8b072088e99360a91e2bf303e3a174399074b745746ac536076e9ae33f4b5038f619f322a9be20d5773bac40f3c6586a8c65232a7cc8bc6f188e052676834648c8b0c61573dda2a1a9155284010a2c00f62c8ea8ab202d3e413c1407084e72c4181215443d11a1347688514548c8a3a1043c9053600023692c2bc42a14a9a2218a942a2cd3015c4225f0ab7852a30830646c9091e24348c88905a2643491d53147480966020864d3a64eeafe62a94a10449d102236889232354628191922f48cc9130c00034f3f4a1e05502402bb0040a2dcc0102db5302540134884010483014bf024984010292e50044b2c006022802150bc0046b6c0550464005120c09000b84d8008c480931851800845270013ca90321083981982a3416400473ac95760234dfa6c001c960012592e000f2c57001645801d162781d0e414f0120a2c1262cb3782d310b78251c0729ceaeed36588a036c030d4c877ea9ba03805e9140ee9766c82e028d9a0ba141f0f44005251775e92e00da3633a74107d308bc4424e649138943f3a518ab5ed08efd06268ce389345544e6b53a,
0x1640284507a464288932022c639060eaae6cc87aa0882110444111003b96254a9a2000316201038b10830005160012966c00dd59b05517000596001b1603441d11a200332c4291000a56003656000b96a011fae4336a3b072882d5194ff425985aa28933d48c8e9500071720055ac0d591663934190a26680d0f23141c86550154f0843690d134488889b24ec80118b06004be0fee0919c01069be1004123f81802053dc2c0108aae00205865344008457728020961c00412c38232002397610040adb80081597001168ae0021129d011606e80a2314a89260021579c3e60a4c0831864170017e93001129ce448ce002c9f602f4c5aac07a9a740f017464907c0499ba437009845b25d80a830499e828de33a112bce1c608d30d640b1982542906a3783aa0aa813e3000e2cbf0d497054068191026445df3d27809ae1b00bc53be45010320d1ccec1c6207a0a0fa2aa8cca3a10f13709e128d09510646d3640a9baa24f9d5a3c4542d10f540901aa42a9f239542d0e0bf70a89d10acf8f244459e20f48c8050aaa8e805260077946b97543d139452aee0c834543eaa223a48a8d92321644f103a6c16e920b79881f461544610d2a348cd4fc6d468a83264181aac0d807f49c0205a601c051600894bf4b0040b8c8c7110040acb80082498528c004421f80086458008c418eaec005620c0053200138c9eaa1aa1d43c19d622830011a82e828,
0x412ec014d80209b646008150f0802052fc004123ba401288b40102e30802615fc2008251f08542008245f080229d28498008153f3251800837980a801368341440046b8c35260020935c05160c815a60020d37c2d16128b14582cb0010aa6e42c30013e80d45c1d0dc0040a8b893a26c3294584496920a2e02c8c0a6380a8c3117c0429be4870b1829b020a64113c3529c044989549d1dcbd46024ccfa216aa2200af65801f167f81a20ca80058b5002b16018e61115c7d11c00245834054491094005a2e4d1101d46bd56229b335986a3b90a085431121640899864189b8c2931c25161286551b40c88e2a48e804a22c3ba0c865d1b42480986029ee08879516406882a24288522000e2d40115160900038b266ea89a2209b000b1677a0a212891a20c8190d22003a2c400d458850eaa02e8095256bb80413a1600854980081640f8020911c09060020501d0c05d004226c0c0100552c5840144931754a40815d92a6c5d50013688428ca00ae742009b558d2a2120973c0060a083a0951d05160020d967a8b0c49822bd6986a6c00502ecc90009c7d812a30478c12e38a28d7505a64a83013e606e1954ef013868d27c665f2cc555024660d21c1d022064411501b465111340a888a20298c0018b0dca92dc002c581910654006c5880018b1ea0052a5806f16278334c00ca5a83222a819145449d1021e62531c0510a441551640284507a,
0x221960686e33205961894e66a84150a9308022935c1542aac1939c0053221083e3483e3ba25362682e4084e028b0c108c31a4ef244400463a0c20e4bb4c952bc05a98456f1c13288cacca10a20c111dc6106408337442f5923c4983a8f81163089be054cc1bcc8590061cd17704930040acc20081658c0102fb730040a53940104b0e00301140104880a0c21061005fb20020941c004423b97257800926183320021953c0042a4c00412f3800935ef0513a8ae0ae301b26208432e8b054f7019861105c3d45a206f3094af31540056a0b9a20f9120c5549a8c005fa978e2014860d160c930b744531d0d0d49c53f19944c30003166c0d35c2910a9108be1683e3e880e73148882264435008535283104649ee849b017451d009cb6b4700827520082619401049b0fe16827525288020543da009054004b227488008175a02cc004820c4d45a9f85090020516368ce0285e12a49a2780fb310219160880e70bb2c618b28c00583a629010bd0991bd28c30253f0010caae322751656a3e8093014065913c1d21c4d4a2ac4141d09567ea80ea31e9b06498ea079b20381321ba69360e83064cf414580118b10f41ca809c308c9722cad260e835162c95e08a822a2aaa320132625d0b418d3270a3024071e42f035451535442d11a2302bd0033cb36000a2ce7001f962348315001896a00ef2c402265a8257f530b8040aeca06bb00412ec014d8,
0x41a178008343708020913c004122b800816585a0f8008b4128be00205a60e89e002111bc00412038520b4d80a1780090458422780088641923c0052aa30882a0948f09d2e96e00402866e010688e002152fc8506e600824070014efb0010299e0886e90041ae3a4013086e10040a4c0043a6382bec1dd600241c60020979ca008a5181b6ce511c0040a6f90257800815d952378e200176e8a227892a00299c68096e00aadad4e013294e349b4b0040ab381802002c5fb48020959c004b21784010888e10043320029515c28cb54770802250dc45d650054a878008664152bc004627b8415263053a22c9be0025d31d0990012aa3074a74064003a9311c020d56900482ad200815594013e8812ad0041a8780083419d802092fc2c01648a008f417034184010c89e21a2129c200864470902053bc0049a0b4c71b104b30c599238cd903c0042a6b8008f4a70011c99e26ae12fc690748343f016188a778509d4c712d009e2c80c912cc051fc1f452c24768343403b0ccace0102b30011e89ed0041a5f81ebe51800884ff00160c308021519cc96600211363ef3077d843a002094bc4502a8156f15906a5e0025d35c0040b2c5d39c0059a6b8cb200211e610eb013862911a0c5526088de12e30a64784128c5d13764d190449f2c4191223420901c41100e7b3827008464a0082418b7005223f8401068800934420082507480221960686e3,
0x1b40136e767048393a930014eab18d1034924c6176d004528d200406f0b8040a279401609b4802094dca0095498008449f08023112b724c0130c32801f5b1ee0130a308020d2dc0d3d028b02542b30991c20045217b40122e3080211d600211f600231960023913c0040a2c01233c51c7a0040bac0040aec0c0140802426c042bba00825991802c1c600aa909c004cdbd9c02052bc05961600874183c8010494e10049aa90040b250042aac0041beca008640f00118d328020d81c0444003418d7008f418009171840102eb0010edb0d441d400b0518008944cd661004420c8c011484e5004a26c200a87994000cccb700814a700114a301740051b4c004a36c7dd0802712613e400816d81b6c2008a546c0124f3480211d186d94016e9301598008540700106ab4801c18cce0118930018080c740104b1ed00432ec0c0120db0010486e002750dda00a346700100722e9813ac004221f8005f1a438164290484e0020515cac0138bb0802918610041b6c202824580a2ba40168a3407d8008e647901c00532a1c83e0021923c092bc004420380091445d0bc0058a2128ce002fd060488e00a059c8e0102ab58620539c27a8016083430044b2c200824d703004d2138268010289e002092604e301742009743f08024513ca00af4d700144832e457002f384170081558d8027994802291616008175918027903ca0083440d05c0041a178008,
0x822a06a9caa469191da4648a91d21a4748690d1ca4449091d1ba4147e8d12423047f00383b57d125e009b0ddc25e7716e003393b70a39521b8005b1cdc0071bf4e0011f3f700138dcb800eb57dc0069452e0024e407005665538017e97dc0010b28e000a1e270006b523800fe87dc00ad4dee000ff19700099923800d608dc003cbf8e00316cf700107b9380123f49c005b866e002ada57001daacb8003ab35c0095cb2e009435e70016b14b800eaf31c003aad6e00009857000437db80016519c003fdf0e002d9b37000501538003c4fdc002cf7ae001130070002b67b80046909c0006ae4e001c55170009c1e380040279c004ea82e003aebd7000011538010c57dc0029acce002bba87003bc44b8008e791c0047250e00262fa70013af2b800160b9c00767bae0026afa700146c43800ffd9dc00068d2e0039da1700078b5b801a7eedc00a26d8e007616b70003ef3b80018c5dc005b482e0000c8c7001eb0fb8003f235c02ded62e007d88e7008f642003f76eb805130c0042a0c2000ef74b80532ad005a30c21040027e487008551940112e3001028b080211b61005f2a000aec20e010c9b2b41a4014ea800bf440055b21002aafa1c022d966600a84d800b440021556649b001768800957d8a2a803e5e26e0128c8580205d13005d21959842d0e82e10040b2c20004b9fb8a402801349b4045200c06194aa06c8008441b40136e767,
0x55cb321a888a0d0105ce511546884508a2c09223256e800703f4e8da684cb0e442505a2028611223440ea9b22049090822e44a913e5469202227400a56c4750833a6509b61ac80b2268882a28ea120e48c90920226400e62d5215038395fdc1b0d09942484b308542d0921b642506b20289d2a608a3235749512149283001dda29c8a0cfd0f321e8a124144dd862681d0aaa188309436834164dd128438a99a4754dd16013c5f53835da12a02e803f8bd21744901a24887d10445286912220c8942248c8ba4564410ba264108bd152474d800710e0f09d41498120c5d06a28446d92444a505a1a44051120945a88f226447d13227440910948e8bd122452196001a6cd39a5d813a1ae9ba3244080551043089d0ca0b47488c22708090fa2e45c90114a2a4728519464328ad107718005d354e056608c8122007e2c2c8490ba1944952222d4548310ca034588951ba228aa321745a9090b227a8fd14741c859111758037f69ee052602cb0144590e20e4508bd2122c548109a3244a880a0a45e8d92324742a89da2754d12322846488101c002852f708c84a02540024589b21048a8b510228489c21146e88da444568b917a2745490914228c8dd2421245a84e00e1def381404880a4c0d00a232e8220d4068852054788811c23a4589092324748e9192222448c9052422949087120a1643a89022b80019a80e0d903418120255822a06a9caa,
0x52145ce3002e4959dd26c0936068051628e8a227a8d911a2848c84d1da4748e90d1d22f4648591236582169e46e11160291500a24c89f22688a2a2a44e85523a4748e91520a44462881bec02287c1708e82203640500a1c54055034999a20481d20227e8a32194869191024246491523a2e4708f521a4843f0001b369ac5f8041b2509413a16008361840106cb080205b6d0040aa0480040ba02a940102ab0145840102e800800296a001bdc9b80015d51c002ff3ce15360010463b80042f35c002058ce0051cb07000db2e38008263dc006d066e00166a57000082f380047fadc0074b76001cc9cb907180012af6e45c6000337338019de61c00dd916e02720d270021730b8000e4fdc2a1780019dfcec505c0095c8d71a8be0007b16b8151800d8b05c002b16a72ea80068b07c01f3cc07001fcfa38e8c90d5c00c345ce3dd0023161f81c80032e016038970c310a13845abf09c2a338036c78ee192682897243800a9566e0d1fc45102ac521dcd24793228691100048d32e39864289e1c8051434028fd0aa2000a78c3814c701750d1fa0b449900050cbae9592647e8ae26a98209460a9eaa0c36a88ba1424c89a1641e884a42456a8484649ce49132ac0206584e3889191a4669b020d205dc1b4ce9368082d05c551174608c111224085518a397515d03ad4de1cc24144750bc0511b4548a921a136445d455519d0e9dfa55cb321a888,
0xc5c2a21a8b10668894221888b24548c919001ecb0e2270880a2744218627b170738f44051036197a21442914648c9190e21643a91d0d2a1ccb0dab9bb9cba0644095214180a8d1551a48c91916a47478801f458e51466411b600012f439aaf0082542b802213610040a5b940102eb08021d065003d04d712b31455800531b2e00ec33d72aeb0009ec31cea8c75360015a4bbab6981415780e7152374dd260078587b9141a0a4ced160202db0b81300049c0e63a90e6151b7d8546f6f2e6503c0529d0b70291e52c9f2200f22dd800cd33af050f3ec000790976c8339419b3ec056716177cd3063c2f65db36cfd86628390084f90ae6d7682e80418bc6126eea8ba141a0bec8d04200179b15dfa6cfdf61e47976ba464c5525445fccf3d7309ee1a8ed1099972b5db2a4086e0283335511163655117bbf44f18404830432da1dd926cb113f65018684ab1b450a345747bcf55c74e82e04831d49813202e80042e3ae3d663887df64c8328472c88a3174d594444ad15a25c8a122071d1f139d4608d5052a26a9abac00245aa120c35068c881228e91d142244e87063d2ee9d19cad0daa6aaa2a2d1d14275050603b8289b9864596664c302402a80a04740d16aa06ea2a444708691aa23c92121a164888093634e118738c418c3a88886a2d1954745090d962590d3538164051124068b0c4188d1517444114648887507a46451152145ce3002,
0xc83a45458120783b9d5c0a0a5501144446d22a45488896a2c090e51ec46ec93fca50652ab02ebff19ce22508a913a4542e88923246400662c4e8b103a3f4129b063bcf65c1a0d404c812a4490516a2f43c84d2322640691513a0247e8d9560bf0f7b38c6405909544d1274788e515a2947c919142464548b9083a06ab0000af74344f8040a03ad802095130042a206009174200875d913204930011aa9ba8d0510802350dc0044205644d460029d136658008065964c951006b166c0040aac00745bb0725ce09c00b7866e6193144259600c6b343829bd569dfa4145e8b92024c00245c830e1e72eb9f6002858abb840703346695d034cf9c6508821f19f2e819364528b4265804c12dcea114acd09d1564021ca7b74ad3417505a674a80b45a72e110618e8da24684909c1121a260a952a02d96b43c25580268b21a1e412e81226088aed0e66f0510a741519c26037237289b1443f0d742910c651512a23280517a201122c24fac9239b41f017511d25419ca26c8020b2877828d50dc6902aa00392c10aa232648a2a40480919901dd9f0dc3a2d090bc11d07412a80028b15aa54aa3228891d1a24248ce88cccde0e25108487424308b11451522a31547d263116999b8159842078322c411154511d4364692222028154612a460fb8446f1f440950b40688522028251014828982a888b50a223289ca47545912648cab0f0420c5c2a21a8b,
0x510140009ac412af78270a96e028bd51e47282d1335515222a5a90d1600008d4b8949a221c45c8e10624448689fa1c44b90fa245400945e83ca9cc238451802091621c01028de50040a4f840116ab08024dd63890501802d5508021901c004b3a028a0aec004faec6da60264ca3a80d30015a88ea2c35660020d762ed3019060509d0105d0d0008240f0009162c8dd3c44eb329658628941ac808032282910c5402c9161906a084409116446bb6e5e7318c72938240a80592364433eae171693e88885a44647d91396fb59c126387a155515233a32971d739349705518fa2b4180012662e4d29c95102402a8722868750ca4242a91523226e91926078cad2b89747913b45c80d11b44ad1e224e83114245191fa0b4982013b3ae1135c111524c3d52945091519a0d48c84114642e898a28e9b0000554d954f8354054600826d81f00413cca00b1542c0108c8ca0010cab080245900168a9401229b0d4d8008247f1f41f0010494e0023d2624b3414d800936d800ae549d520598f08644dd08aec4a4120cb596002ad1e2267180083441504b8c05168684040acc89366888e06800241db71cbb304505d164451b60e80eb112174aea0a1380438b1521092a601e022b81b20da38a338f5da12a84a30c41992a6886d0a74cb16f090606c87aa0280dd2943281af6bc56450f9c7d75689d2000596a80c8834f30ce790bd11135448c83a4545812,
0x519102bf7dd8740930140aaccc0104fb05e00ac644c0146ab0010280e04fb02644d5600211940468c8008248f0016c9321542008b740060a6c004127792aec004129b8028244f2c5191acd01560c23511c2919c5b41a97a024c209933085e0220c220d0517c1501a03440699855409032200d18b00262c5812cc11d39641119c020c5c80028b073206888a008845946d8225b8aa214887aa408001e58076995440d01c111dc2d121445911f443114aa3f26910842688620c0004593014a708441504a44444d137446d1ca2000a2c404d1ad41a8b074af42742107aa60889a1941a89500038b060029d13b44017c5811161a95e10882321681d22a284208dd0e212400d62c5800031867a97c020d6626028be008475200814bf00106d3001248b00146e840182e840110b3076189a2c00413a26a34174cd100110a30849800bf4501760308c0ab38401068833a148a03cc4946bec004424d0596868004da6c6113740f0c42888008749f1540e8862a03205e60297e12a82a20c8c121a007fa59b51800a8b060aa80014bd0c5586bcc3910741680014581d933400de4b000e2c8f03443d00014b04a07400562c628002458022a58814d30684e088fe08884a095400b4583d9245406c9814d70940ea88221c8b504a3b5459232a08800a3d6003759321618021cb03c007e5a80134b10014d6200aa2c42d00432b11c400d52c6c86510140009ac,
0x14afb00122e8122f8009844f00102f30c7415661a84e728b080211c6668343400205b6588051dd050670a8009961863acc9a60497f582e010288170040a678580211568029d465004da6ca008140f1274e9860023131c006036c4d361622103c6117c20082517001228ae268e106002110dc3103cf900086458426fa12a3d21dd2d544513c19567ea30441e2492bd09660a88b2234a8dd0e748590a4028e931c29d444014f3a94e011a89401168ae04e84010c85e10044a0c004724fa0a001209b094d800894d84011c905560022da600229264a85e10440a1780bac6905c4b40a6c2119d0101c005a2138009f7d9f203a026c004122c1506268b02446e9ba0f8ab2c005132d01f678cb0014c58246f4245a1b2002150600822c4a88ea7791244400211168088113c7101c006c5a96a28882441a0c452c94a244aa025b9e24c155008716204486f0ee010888580a0047a2c00412aca00835d940102a340450040a5789a2c004921847f3e518008a540d0fc192614b31d10e9b1b64a00c15988682427114180a8cfd03c454b3a1e87e1085e0020d062481e808ae8486249b22cb30b4773e4d8ba83458a7e2d209262cc302758fbec0910254a10114306e81a8b81a20cc88a04413a7151740f024470a41482104b26c91517a1f1149b195999b20686e849b115411928486a800a644c952a4d82a5381223687552442a899a174519102bf7dd,
0x40132db3e54a009d640066ad19c026d361cc9449002a9d0010ecb4802319084500096b2dc0a257614aa008e642009e742008941940068ec77009644ec011c8b680097330e01049be96028442700124fb00102fb00014012700a1450040a2b004524c8c000fbb67009f448c0124b3080b20084410047320025d909458c3ada003860bb804524d0c011ae8008969940120db0010487e1000f947dc0221d2802e109c0046b2c8113e758008847f08029903c0013cfa5c02d904810604e30041a6cb5a6109b0016483264181b8c005b23f84011c8ce0098f968f2d76008a6d8008341768020907ca00a341f0011e84e0022d0fc006020642700110a3001528b044170018087e10048aad0113c791001308ee308800dc7fb397598020d6610049b2c2c010881e00205969004120380081477001368be002051bcb920227800bf4670015289e6088008e4d8b220282e1005b2a001e37bce011881e1600835180081407080219361005732c2788013ef30010895e16a800985589a0f7584b2c2510010a8be0028d464091e101a6a515c024d17b004120794010a83e0025507ca0090437092a5535c00433cc005534c49a651b44bac35160025120a001028fe72c80080091647840104e82324895e100412a0a880198b93844880e1af323440dcc9f95c02751280241160e8b08025d2610040a2f8008451f68021506648300102a2e04b30014afb0012,
0xb44a11fa11548951e54ed94540e800645a88352766e05516550907ba40aa2a46438ab01c305a1cdba44ca03a548d91444588912224541289d10a6c49d8865702c94ba02c9aa24690d2021743a8a22cc339f45870a8b3644f594246281123239460915122204a80aac00b1f7b77a90100a1d48a83922a27e9191f2414808fd02a386d807a5636ec922a4548a919232424888f123a3042a885102206db0f559409d924648c9192324648c9191c24741484e00659636328fc0082fe3800c699dc0008e7ee001c2f070010b45b800fd721c003f19ce000dfdc7001401ab800071fdc0059dc4e002acb470004ae3b8009f2a5c00824a4e002b73c70015a13380013295c000deb6e003a74a7000414b3800d7a1dc004c318e000a0e37000855fb800f44e5c0036f8ae0046584700096473800e9aa1c0053784e002de657000a7c9b80021661c005837ae0012799700130feb800ab1e9c00391aee001f12d7000384cb800dc8b9c0020496e00286ee70013fe43800ce459c004d396e0039bb67000cc49b8009e809c004af5ee005f1cc700168953800e1cb9c00cfe6ee002315f7001bedc3801ce055c0045eb6e0053b827008c44a00119ff3804baa50027adcdc025d90802b9261001f00e5c020d52374004cba10a4624cbd0610056b6ced0400679d8700a264200ab5d94015c82008e44200f28523804db2500412138820c052611e440132db3e54,
0xd2ab8f41a0a01745192a74619004f97238ea220cfd00023214e2d09a134208f1a612c8026cb000c8b0e2230c9e228a82914644a9100d7c625d12a1e8310ca002d16272ea2244478915145416e8c4f45e4e090bb238833154014c59b0f081e09ce323c8b900034b9345515232a5a9b0d6306a5c5ba56911113400132d51514646e8855375587c3fab4e4d932443d04a0088964148c8e91465445860834ca938155111a2a28887a2548a8008458e522225484919222076983ae2f9ce000c5db01448513046e8b51524548a91912a0d4308891021b478eb0000a2cd090780413a001934038013042dc0c5428ee00501787002823e38009de75c00349e8e6d46000ee17396598000001ce7166000973938451810e19e8e001e5e774488b30c0046d817000a14bb80181275c1bcc0078f5a700ea2bc3a854adb61e84d001583eae0d0620c32040885d1001a74f9cea264889a276bb116465507eb22b5cfb22ac8f3a01062c0aab1564590a2a2281ce7eab72ae9ca42400962c329b0b4996a274405000cc5a2e3926429050600662c60bb2d75119032d9255dda15432aa032248b076485067a8952220474038d99071e88913142088d223ca84a1c4581a02445151f4048592684e808d68dae751154405142598522308a1aa7eca232168f5d35411ec6c3bc25d812185988a28a88514328c898a2031972ab9f5181a15418d22588ad11b44a11fa115,
0x2f2d1cb8f550d10f550112148a89fa1142c9b0abfc605d922568259164328512324448c88003cb160000998353ef0085440c0106a840108830014cbb001588800874191aa0022d4654905d0010493406455d00180931241800b06439760021507c0042aa003e2c98010cb1194580418b00038b1000a3dc5c07b276ae59d2b40ce30244090156a8bae89d0a6197220aa972205d5b4eb9e44f1564c9b4344000c58a22209e77dab9d64811fbac39066e911130544506b45916ec10fc021c588ab21421f3eb87488898a1b47089f2130c59e1c0448b00128b5447432412e5718886a21e91114548486d06305b393bb6440dd424582c4c7f6ef913444c87114443e89d10a28c8c5360764e74b8d4028862a8a91522238451921a22400762c4e8314603d394f381444830544d11ba2445c84922a4542689912a24c8311f2cc00021fbaa1fe0102b30141940902871900102a3001028a00814d840100092c0f001349b000c7289c72cc03f426c71a9b004716a000c7dd386698151955ae06f0c92782834244f1d0019b54dd0a0cfd660017f763c15d8004208ee2951940ce9ebac006a39d724e30654e1100005a45e0bac6908a21480f59fc9784cb434511000c34c0e09464884914143c88d082ac00cc5a3294511013e1706e790e2cc9110942289623575051435400491b872ea88a09441520b2c65500119623c89c22d1552d40cced2ab8f41a0a,
0x458808b30888e0a80901a0e447d119446114441a915900100222c400dc5891a09488800c4589c219470915001d8b09b20000c6bde6af008141f0b005aa0c0049a6c0040aecc150c54510008d443591b5419052282a300118d3134980082519fb208ab00102a81ba4ac98aa24b300110eb3e44004ca37800814171041a8050920c418880084598da276451e608a84220480042a4c11d60e841112446d10035161c440040098b1124004a2c47d0001cb5005516004f96010661101c0d102440d115445550145c81122a0010693154180a210a822001116200522c41513a41e9150039cb00438b2220010687e001f2c4003a588aa200cf2c400965a8023cb0034ab1b20041960069160089160e4000d2c0fda37239d440a9dba468b912d4308c9032a000f2c40000e9671480902206400462c42910a4888c91123545110aa4140491d03ba0000d674284f00814983b2d004624cbd0009b4582ba0024101c200a84d8aa0c0060b22abb0017c88008351912a16ab3f44004924c35361e83111544004224c950ea24488438c7500a03444d500104c81a0f8da0d444d11e4416bbf57758b32164690ca0c42a8000c5826cf00070e83e0e8b1d468805c5dda706a80b2888a522a414025ced2bc3540d0aa444475002e8b1224288e553f40191b41b8454990ca22470880138b12d45091464010e2c42c263547348a1227c88f22a45190612f2d1cb8f55,
0x22911f45f2f44051031a61897008254a008244728022553664a008355822ec00483ac0040008b50541f0010c83347580083742907c005630c0040acc1d0bc09000824473a59800836d83a03a1220283d10013c89e6a8b0d446950158ac707008159ad802c590802b9040114c30010688008c5d8009f7425d0b740dd00132bb00106db1842c9b001028b025d8008349812165d800854981a07800817183aed055600348b0280024581110001163f80168b1049088301447425429114d0686e2688ba2a5400472279f320288422002f2c128011658021e58021c5801c65804269ba1c020986002059026980084498226c11d00162a30012eab0010cbb00132883a6c05d2f41800894983202518008747280e0020db62c8300102a96ba00022d9812ac0041aa10e823eca5160e8802ba2c121f822a16804418340740418220c4d1011e6359026da023649852a18819122742b46a2248a022548891434888800834408590aa294408a52124441c86d904ea960b7009f4d0041aa2c880081519020c0041acc31060020d1616930464a00a7542556002d10fb222ab0012685e002211084d822ccf9100104881227a830171812a288004320c3512859822a84930464005320c2d05c110daa208912200d18b50bb07442906a0011160043162033cd8bac0d108445510b464a80108b1004ec5834370c542912d44ec8c2280800ec58002458808b3088,
0x192855922424889151144b42b1de20c050686c88f7b3a0efd11b64310220081161241c8b1d39b5cdc0b20cc8ea03441951749804c30c2f0d1023b451522a2889192323c5182de0dace1511a2488dd2324548c91100328b162202a30e8c55adc12a0e90914a43486911232a1e82996005510389ebbc010571b8006b469c00913c0e002afe9700196c3b801e9125c0019af2e00043607001a8203800d30e5c007871ae00308797000109fb800db651c002bd9ee002371a7000e127b800cc229c00ba6e8e00145d270008179b8003b705c0017542e0023a517000dbb2b8013f585c0060da4e003bb9b7001f763b800f8fa9c009d83ee004b7f1700149b2b8002e589c02999080215261000d61a9c00dcd7ee00051da7009b418d80079604e002cb1670083458180269660007bca2e0100122dd812ad0027cefdc02215690040ba90021ff39c0211d03758008579b40044ff37008140708020db650042a1f8008242700122c801777c438041a6c1156d0043a8c1d96002053610830010486901c0041a03437001048303498a21380010ea33804320b94012cd308021df60021d1632c800a4466830010488e70800b45b79c0205e600209528022d560023915c004fa179620c00612001001a2c184a2397aa001134fce01028b21740042a0f8008443700120a9401048ae10040b8c15466a800412ec005ca4c004e20c4980bece9460022911f45f2,
0x8c642950036c8edcf3a6689f200243729c0008b11746c8a518a02bf1811c1ba0ae90a286a8037aa9aea992f4848695004f164548a849507eb71688322c05003e4b10bd4d12dcaa01740d12b48880522a06541cac323702a9424440c83122a07400fe2c4dd90b39c055cdaa0a84904a2848886112c436800ba58300004d2a9ee78040a0c00442001828005122002fd0401028b1949912200200145b306640d1000f9215c92001b168c009637d7000c4c3bc140005a11b85422d32b54013805075682500aa2c8dd16200191a89c4ba5e8150521b400462c30aa22219f219ab8764000c58006c5834540464249b8274a917aa4ea89a4548a91506966496e096600c52e51522b21b1b1bb38251a2244645917aa0ec81ac1156e49d1747091508a454869090fa0c0751b5674688323f41e88922a3d48a9191926c001f0f771688a220a9051f22888ed20a45474895460629dd16e0100032d40041220a8800e8b1000d2eaddc2000d5ff1c2320007b3339041c891a2e6400362f370031239b8641493000c1d05caba0893012cad1dca223ec80224b1822c003fb4077890111e4980376d72ef5003b4b46000001eba542889822a5180060644e0513b4468f1132a00022d583a6821ae390632933d4180140098e05d1a54fd0b2a7889a244401edd17ba742687121b22688520ebd3031c6322c8ed46233ddca38945054674883f87648e919285592242,
0x2001c5e94001bbca70001a1b3804126c2001003db800ba0c9c0219b600209b61000e9ed5c020d91b00413a46880000819b804a2001149300108c8006bb32b8047a001188b1a54200803316ac00afe671c028990014e836802491080221000800916cc20187a863804124da0097419620c00401a8b66d0040a0d4400402f8b660c88008d412c8000a2c1ba168751003b962848008f7829c02154606008361840108d33754201d22c3a2c0510340ca800800d160f54050f687404a8120f646100b9310830d418c8c20011a849105546d11f4468a51c2164010f2c095e5d6ee01128a504014ad3094100400c8b0122088801f8b10d400209d0e400c62d40216580040a20a884a1244810e23e400a38b0280910243680502aa3e8b910f44008c58001458042183441d506445100064b12c450d11214400578b00022f42d0b2210a80178b01a084888910da454028000c58186e0959c02b9000a2410040a200209100104899a00102bb000496200422d4004c5891a25680040018b0016cb1000996a2889a20c400ea2c0200c13a18a842260801625800a45801f6962d1035400965893a002197200818b0ca8006ab5001716001e5622288b20042d6a4c8022758390688b710ead00438b22b20dab655b8645111d21743480904a42454800645830000446669ff8045a0c0c012890504010eab0010481d9001228b13418232068d90008c642950036,
0xe8812a02c96a0f44003c5880049ac003cb10744111000a9620034ac4020e58022158014e58016e580226581d61bd174889ca00769642424849100425cd1c1b24888d20444a11522648a80194590d092200152c400011872ca1e0148e840100122c580083643107aa002000c58305640041a01540910011286510009f5c1c72384401667bd73680912a4401dfb4e7049b15544d13a3c409046ddb9064055384889092220aeeb245d4a3f4128910021cb10236b325c01d4b14347c8009c58013c590d202a01c9d56ba440c81d212264628a922a01401062c000e2c2080d503a60681c0a444471222194888811fa16400272c182f4647e38047a414002b1d001148b000716000cc271c005b1e2ea51602dd0d7b801915adc9a2844222c25b72aa8ba2848001ef7f706a9622f44f910d29c1adc1a28891104513a1ce1d52048688320d0905230442c3fd7f702801e45aa2221290d50bc4f00dcd2a8889ea2888b02a79c51c1a084049112222010e2c3e899222315400145c80018dfee090a23a4748651c2424888d51d20d498075d35af1122a4548a9151da3642a8000c59b002232bedc25e006af31c00588c4e00088817000c8973800de26dc002de4ee003280d7000b222b8005b551c00212dce01744e070095296b8000c589c0092152e000eb0d700914000611a2e01048b280047da0e011e8a0006e4a3804522d002b8de1c02001c5e9400,
0xb00404b14040020121580026580500378b00432b00162b00b1f742e01c458014e58d50ba454010b2c00a23aa38944c8022258022458bd00408b1d220f9c8822e010281900002c22e35105400dce0cb82ab2e85c000ed7ce2d12b43a8fd10042ccb5c0a414007a2c648018e58f50001abe8e8914244400762c86801a458cd002e7028f11001a8b0044cb22a45400da2c108801e3326e0214590d17a008a96008b164574008095acc667800966670024a6db80598bfdc0053d14e002a8027000da9bb80178511c0099d56e00023dd7000fd0038008f429c02dae0ae0007d6d700277f0b80326aadc020d50800a905ae0106e802176fc38041321004414e5c021110b004326ca0085598008344004024cb9034400412212881220025111044bd00b7715938048b290040a6c0055b200289900104930140ea80086442d10010ee8e885547114340021110374dd54246e8ed1fa05854dfa7008644004bb21004002cbd0010ae892a002495280200ac58002c580016580844a000516200662c40041a210a8a2200822c00098b08c83ba0ea902007916007d1600871618906880014b5064415500559610400462c888020c5800422210a882a00822c01062c00522c010e2c8491100028b10696a5cb700ab6400400b8b9002796a002001c5c8aaa100422ac2008005164ce504200100422c46910d43da000458191164400c458f900ae30e8812a02c9,
0xe5ff8045a71870de011c17d093780477e6272de0123caab20f804a78551f1e013042825f7804ee64be7fe013dfade9ef805157ae1abe014a8307aa7805349a52c9e01528e6f07f8058ff6a619e017782e1a47805ebf44079e01821ef048f80616f0513de0198f64c67f806743fbb7fe01a9ee7378f806dee5ea19e01c175c8ecf80743f97375e01e1c2f5c678079e9a9a67e02073d93f37808383018f1e0223b3891ef808ccf2cf6fe0272078f7ff80a1ba53951e0291eb659e780aa4bd20cfe02b58153cc780b3e4313abe0309f131e6f80cf41ae7dde03634e5bbb780e91a326b9e03bc3f19eb780fc07552a3e044a631696f811b1e4f8d7e04e07b5f0cf815c683fd43e05ea3ae91278013b1d72023925386198018bcefe7c7e00328d5c000a358e000a2f67002d1163801319d9c041ed08e002a58002960459da7b70e864008d8b129112220528e3df7388011160029558a4010e2c0db637db8076964440107ac07032eab801996007116008196454010d2c00262c00367304e963c00d6f7b800301b9c0026b4ae000268370006dbeb800098adc0066b9ee008297d70051bf3b89ccfa85c021100ba0020044580d01ba86816ae09fdc02000a5c80008b04010682950003162004e2c07221023286911000422cba00071621e8e5202444010e2c0ee4ce0ce0100012c4000258800800316000916200112c101400f8b00048b00404b1404,
0x205dc5ad82de0174d1aa127813f5eb3075e04c4e72ff4f8212baa5c0fe0850e4bffaf80be8de00cfe036533112b7804424c4cf3e01a1fc6f2278296c35d1d5e0c05074afaf80ddc8fd66be047a25e6ccf808904f34d1e02c4903a9a780a8d2d8287e03cba1308d78021825f023e008855c3ebf80222e825b7e0089848af478022ae3adebe008bf290f8f80231720bb5e008d9ea279f8023b9d5f3fe00911a61c4780249d6af83e0092eb0feaf8025140f465e0095bd1c34780260bc1191e0099b1ab01f80279bb661be009efad27ff8028914fb61e00a3f31cfef802945dbd41e00a76e5dd4f802a284d88be00ab16468b7802bbb92171e00b0419eaff802c3b5fcb1e00b249c3847802d453a71fe00b73e39cdf802e2de0391e00bafa7d5d7802eefc4501e00bfb1f8bc78030207c575e00c4adf082f80320a845a7e00c9f59d83f80336a43febe00d0899f4778034a06790de00d589e152780362ae1895e00dd02109ff803819003dbe00e2b57b5ef8038f8838a3e00e9f66fd17803b7259f2de00f745c8747803e845efdbe00fb7c9b39f803f982ada3e010916e67478044571d591e0113160e5ff8045a71
]

def packRead (ps : Array ℕ) : ℕ → ℕ → ℕ → ℕ → Array ℕ → ℕ × Array ℕ
  | 0, i, _, _, a => (i, a)
  | k+1, i, j, d, a =>
    let n := (packWords[i / 4096]?.getD 0) >>> (i % 4096)
    if n % 2 == 0 then
      let (s, u) := if n % 4 == 0 then (0, 2) else
        if n % 8 == 2 then (1 + ((n >>> 3) % 4), 5) else
        if n % 16 == 6 then (5 + ((n >>> 4) % 16), 8) else
          (21 + ((n >>> 4) % 128), 11)
      let p := ps[j+s]?.getD 1
      let (h, b) := packRead ps k (i+u) (j+s+1) (d*p) a
      packRead ps k h (j+s+1) d b
    else
      let (w, u) := if n % 4 == 1 then (((n >>> 2) % 128) <<< 18, 9) else
        if n % 16 == 3 then (((n >>> 4) % 4096) <<< 18, 16) else
        if n % 16 == 11 then (((n >>> 4) % 262144) <<< 14, 22) else
        if n % 16 == 7 then ((n >>> 4) % 134217728, 31) else
          ((n >>> 4) % 1099511627776, 44)
      (i+u, if w == 0 then a else a.push ((d <<< 48) + w))

def packedAtoms : Array ℕ :=
  (packRead reps.toArray 133 0 0 1 #[]).2.qsort (· < ·)

end JSeven.Tri
end

/- Graph -/
section
namespace JSeven.Tri

def repFactors (d : ℕ) : List ℕ := Id.run do
  let mut x := d
  let mut ls := []
  for p in reps do
    if p * p > x then
      if x > 1 then ls := x :: ls
      break
    if x % p = 0 then
      ls := p :: ls
      x := x / p
  return ls.reverse

/-- Add an atom to each of its divisors. Its mass contributes to the
moment at p exactly when all prime factors up through p were kept. -/
def addAtom (w d k shape inc : ℕ) (t : Std.HashMap ℕ ℕ) :
    List ℕ → Std.HashMap ℕ ℕ
  | [] => t.insert d (t.getD d (d + (k <<< 88) + shape) + inc)
  | p :: ps =>
    let off := 96 + 60*k
    let t' := addAtom 0 d k shape inc t ps
    addAtom w (d*p) (k+1) (shape + (p <<< off)) (inc + (w <<< (off+12))) t' ps

def moments : Array (ℕ × ℕ) := Id.run do
  let mut t : Std.HashMap ℕ ℕ := {}
  for x in packedAtoms do
    let w := x % 281474976710656
    t := addAtom w 1 0 0 (w <<< 40) t (repFactors (x >>> 48))
  return t.toArray.qsort (fun i j => i.1 < j.1)

/-- Row headers and child lists, in increasing divisor order. Children
are prepended in reverse index order, so their primes increase. -/
def graph : Array ℕ × Array ℕ := Id.run do
  let r := moments
  let mut ix : Std.HashMap ℕ ℕ := {}
  for i in [:r.size] do
    ix := ix.insert r[i]!.1 i
  let mut children := Array.replicate r.size 0
  for b in [:r.size] do
    let i := r.size-1-b
    let (d, z) := r[i]!
    for h in [:((z >>> 88) % 256)] do
      let p := (z >>> (96+60*h)) % 4096
      let j := ix.getD (d/p) 0
      let edge := p + (h <<< 12) + (i <<< 16)
      children := children.modify j (fun x => (x <<< 40) + edge)
  return (r.map Prod.snd, children)

end JSeven.Tri
end

/- Walk -/
section
namespace JSeven.Tri

def walk (test : ℕ → ℕ → ℕ → Bool) (k : ℕ → ℕ) (out : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, v, _ => Nat.beq v out
  | m+1, i, v, tape =>
    let c := tape % 256
    let e := (tape >>> 8) % (1 <<< (40*c))
    test i e c && decide (k i ≤ v + c) &&
      walk test k out m (i+1) (v + c - k i) (tape >>> (8 + 40*c))

def Span (test : ℕ → ℕ → ℕ → Bool) (k : ℕ → ℕ) (s u t v : ℕ) : Prop :=
  s ≤ t ∧ ∃ c : ℕ → ℕ, (∀ i, s ≤ i → i < t → ∃ e, test i e (c i) = true) ∧
    u + (∑ i ∈ Finset.Ico s t, c i) = v + ∑ i ∈ Finset.Ico s t, k i

variable {test : ℕ → ℕ → ℕ → Bool} {k : ℕ → ℕ} {s t z u v w : ℕ}

lemma Span.merge (a : Span test k s u t v) (b : Span test k t v z w) :
    Span test k s u z w := by
  obtain ⟨hst,c,hc,ec⟩ := a
  obtain ⟨htz,d,hd,ed⟩ := b
  let f := fun i => if i < t then c i else d i
  refine ⟨hst.trans htz,f,?_,?_⟩
  · intro i hi he
    dsimp [f]
    split
    · exact hc _ hi (by assumption)
    · exact hd _ (by omega) he
  have e₁ : ∑ i ∈ Finset.Ico s t, f i = ∑ i ∈ Finset.Ico s t, c i :=
    Finset.sum_congr rfl fun i h => if_pos (Finset.mem_Ico.mp h).2
  have e₂ : ∑ i ∈ Finset.Ico t z, f i = ∑ i ∈ Finset.Ico t z, d i :=
    Finset.sum_congr rfl fun i h => if_neg (Finset.mem_Ico.mp h).1.not_gt
  rw [← Finset.sum_Ico_consecutive f hst htz, e₁, e₂,
    ← Finset.sum_Ico_consecutive k hst htz]
  omega

lemma span_of_walk (m i v out tape : ℕ)
    (h : walk test k out m i v tape = true) : Span test k i v (i+m) out := by
  induction m generalizing i v tape with
  | zero =>
    have eq : v = out := Nat.eq_of_beq_eq_true h
    refine ⟨le_rfl,fun _ => 0,fun j h₁ h₂ => False.elim (by omega),?_⟩
    simp [eq]
  | succ m ih =>
    rw [walk] at h
    obtain ⟨ht,hn⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨he,hk⟩ := Bool.and_eq_true_iff.mp ht
    have ok := of_decide_eq_true hk
    rw [show i+m.succ = i+1+m by omega]
    refine Span.merge ?_ (ih _ _ _ hn)
    refine ⟨Nat.le_succ _, fun _ => tape % 256, ?_,?_⟩
    · intro x h₁ h₂
      have ex : x = i := by omega
      subst x
      exact ⟨_,he⟩
    have hi : Finset.Ico i (i+1) = {i} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hi,Finset.sum_singleton,Finset.sum_singleton]
    exact (Nat.sub_add_cancel ok).symm

lemma Span.finish {n : ℕ} (h : Span test k 0 0 n 0) :
    ∃ c : ℕ → ℕ, (∑ i ∈ Finset.range n, c i) = (∑ i ∈ Finset.range n, k i) ∧
      ∀ i < n, ∃ e, test i e (c i) = true := by
  obtain ⟨_,c,hc,e⟩ := h
  refine ⟨c,?_,fun i hi => hc i (Nat.zero_le _) hi⟩
  simpa [Nat.Ico_zero_eq_range] using e

end JSeven.Tri
end

/- Packed -/
section
namespace JSeven.Tri

/-- Each block stores the starting row and the number of incoming edges
still to be seen, followed by one record per row. The verifier checks
all transitions between these proposed states. -/
def packBlocks (g : Array ℕ × Array ℕ) (budget : ℕ) : List (List ℕ) := Id.run do
  let mut rows := #[]
  let mut pos := 0
  let mut bal := 0
  let mut cost := 0
  let mut bits := 40
  let mut word := 0
  for i in [:g.1.size] do
    let e := g.2[i]!
    let c := if e = 0 then 0 else Nat.log2 e / 40 + 1
    let k := (g.1[i]! >>> 88) % 256
    word := word + (((e <<< 8) + c) <<< bits)
    bits := bits + 8 + 40*c
    cost := cost + 2 + 2*k + 5*c
    bal := bal + c - k
    if cost ≥ budget || i+1 = g.1.size then
      rows := rows.push word
      pos := i+1
      word := pos + (bal <<< 20)
      bits := 40
      cost := 0
  rows := rows.push word
  let mut parts := #[]
  for i in [:(rows.size+31)/32] do
    parts := parts.push (rows.extract (32*i) (32*(i+1))).toList
  return parts.toList

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
def recordData := eval% (packX graph.1, packBlocks graph 2000)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 100000 in
def staged : List Access.t6 := eval% ((List.range 8).map (fun i => Access.d6 (recordData.1.drop (i*64))))

def XX (i : ℕ) := Access.g6 (staged[(i / 16384) % 8]!) i
def tests := row 6772207648768 16777216 denom 120905 factorW reps primeMask XX

def recordAt (j : ℕ) := (((recordData.2.drop (j/32)).headD []).drop (j%32)).headD 0
def point (j : ℕ) := recordAt j % 1048576
def excess (j : ℕ) := (recordAt j >>> 20) % 1048576

def traceOK (j : ℕ) : Bool :=
  decide (point j ≤ point (j+1)) &&
    walk tests (arity XX) (excess (j+1)) (point (j+1) - point j) (point j)
      (excess j) (recordAt j >>> 40)

end JSeven.Tri
end

/- Route -/
section
namespace JSeven.Tri

def Route (j : ℕ) := Span tests (arity XX) 0 0 (point j) (excess j)

lemma route_start : Route 0 := by
  have hm : point 0 = 0 := by decide +kernel
  have hb : excess 0 = 0 := by decide +kernel
  unfold Route
  rw [hm,hb]
  refine ⟨le_rfl, fun _ => 0, fun i _ h => False.elim (Nat.not_lt_zero i h), ?_⟩
  simp

lemma advance {j : ℕ} (h : Route j) (ok : traceOK j = true) : Route (j+1) := by
  obtain ⟨le,v⟩ := Bool.and_eq_true_iff.mp ok
  have span := span_of_walk _ _ _ _ _ v
  rw [Nat.add_sub_of_le (of_decide_eq_true le)] at span
  exact Span.merge h span

theorem finishRoute (h : Route 1535) :
    ¬ (∀ n : ℕ, 1 ≤ n → OMA.S_mo_67907.jlin (OMA.S_mo_67907.primorial' n) =
      4 * OMA.S_mo_67907.jlin (OMA.S_mo_67907.primorial' n / 2)) := by
  have hm : point 1535 = 120905 := by decide +kernel
  have hb : excess 1535 = 0 := by decide +kernel
  have root : label XX 0 = 1 := by decide +kernel
  unfold Route at h
  rw [hm,hb] at h
  obtain ⟨c,hs,hr⟩ := h.finish
  have hh : ∀ i < 120905, Local reps factorW 6772207648768 16777216 denom
      120905 (label XX) (slot XX) (arity XX) i (c i) := by
    intro i hi
    obtain ⟨e,he⟩ := hr i hi
    exact row_local rep_sub primeMask_ok he
  obtain ⟨a,M,C,b,g⟩ := assemble (by decide) root hs hh
  exact from_compressed ((g.mom rep_sub).compressed rep_sub rep_small (by decide) (by decide))

end JSeven.Tri
end

namespace JSeven.Tri

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps0 (start : Route 0) : Route 192 := by
  have h := start
  have h : Route 1 := advance h (by decide +kernel)
  have h : Route 2 := advance h (by decide +kernel)
  have h : Route 3 := advance h (by decide +kernel)
  have h : Route 4 := advance h (by decide +kernel)
  have h : Route 5 := advance h (by decide +kernel)
  have h : Route 6 := advance h (by decide +kernel)
  have h : Route 7 := advance h (by decide +kernel)
  have h : Route 8 := advance h (by decide +kernel)
  have h : Route 9 := advance h (by decide +kernel)
  have h : Route 10 := advance h (by decide +kernel)
  have h : Route 11 := advance h (by decide +kernel)
  have h : Route 12 := advance h (by decide +kernel)
  have h : Route 13 := advance h (by decide +kernel)
  have h : Route 14 := advance h (by decide +kernel)
  have h : Route 15 := advance h (by decide +kernel)
  have h : Route 16 := advance h (by decide +kernel)
  have h : Route 17 := advance h (by decide +kernel)
  have h : Route 18 := advance h (by decide +kernel)
  have h : Route 19 := advance h (by decide +kernel)
  have h : Route 20 := advance h (by decide +kernel)
  have h : Route 21 := advance h (by decide +kernel)
  have h : Route 22 := advance h (by decide +kernel)
  have h : Route 23 := advance h (by decide +kernel)
  have h : Route 24 := advance h (by decide +kernel)
  have h : Route 25 := advance h (by decide +kernel)
  have h : Route 26 := advance h (by decide +kernel)
  have h : Route 27 := advance h (by decide +kernel)
  have h : Route 28 := advance h (by decide +kernel)
  have h : Route 29 := advance h (by decide +kernel)
  have h : Route 30 := advance h (by decide +kernel)
  have h : Route 31 := advance h (by decide +kernel)
  have h : Route 32 := advance h (by decide +kernel)
  have h : Route 33 := advance h (by decide +kernel)
  have h : Route 34 := advance h (by decide +kernel)
  have h : Route 35 := advance h (by decide +kernel)
  have h : Route 36 := advance h (by decide +kernel)
  have h : Route 37 := advance h (by decide +kernel)
  have h : Route 38 := advance h (by decide +kernel)
  have h : Route 39 := advance h (by decide +kernel)
  have h : Route 40 := advance h (by decide +kernel)
  have h : Route 41 := advance h (by decide +kernel)
  have h : Route 42 := advance h (by decide +kernel)
  have h : Route 43 := advance h (by decide +kernel)
  have h : Route 44 := advance h (by decide +kernel)
  have h : Route 45 := advance h (by decide +kernel)
  have h : Route 46 := advance h (by decide +kernel)
  have h : Route 47 := advance h (by decide +kernel)
  have h : Route 48 := advance h (by decide +kernel)
  have h : Route 49 := advance h (by decide +kernel)
  have h : Route 50 := advance h (by decide +kernel)
  have h : Route 51 := advance h (by decide +kernel)
  have h : Route 52 := advance h (by decide +kernel)
  have h : Route 53 := advance h (by decide +kernel)
  have h : Route 54 := advance h (by decide +kernel)
  have h : Route 55 := advance h (by decide +kernel)
  have h : Route 56 := advance h (by decide +kernel)
  have h : Route 57 := advance h (by decide +kernel)
  have h : Route 58 := advance h (by decide +kernel)
  have h : Route 59 := advance h (by decide +kernel)
  have h : Route 60 := advance h (by decide +kernel)
  have h : Route 61 := advance h (by decide +kernel)
  have h : Route 62 := advance h (by decide +kernel)
  have h : Route 63 := advance h (by decide +kernel)
  have h : Route 64 := advance h (by decide +kernel)
  have h : Route 65 := advance h (by decide +kernel)
  have h : Route 66 := advance h (by decide +kernel)
  have h : Route 67 := advance h (by decide +kernel)
  have h : Route 68 := advance h (by decide +kernel)
  have h : Route 69 := advance h (by decide +kernel)
  have h : Route 70 := advance h (by decide +kernel)
  have h : Route 71 := advance h (by decide +kernel)
  have h : Route 72 := advance h (by decide +kernel)
  have h : Route 73 := advance h (by decide +kernel)
  have h : Route 74 := advance h (by decide +kernel)
  have h : Route 75 := advance h (by decide +kernel)
  have h : Route 76 := advance h (by decide +kernel)
  have h : Route 77 := advance h (by decide +kernel)
  have h : Route 78 := advance h (by decide +kernel)
  have h : Route 79 := advance h (by decide +kernel)
  have h : Route 80 := advance h (by decide +kernel)
  have h : Route 81 := advance h (by decide +kernel)
  have h : Route 82 := advance h (by decide +kernel)
  have h : Route 83 := advance h (by decide +kernel)
  have h : Route 84 := advance h (by decide +kernel)
  have h : Route 85 := advance h (by decide +kernel)
  have h : Route 86 := advance h (by decide +kernel)
  have h : Route 87 := advance h (by decide +kernel)
  have h : Route 88 := advance h (by decide +kernel)
  have h : Route 89 := advance h (by decide +kernel)
  have h : Route 90 := advance h (by decide +kernel)
  have h : Route 91 := advance h (by decide +kernel)
  have h : Route 92 := advance h (by decide +kernel)
  have h : Route 93 := advance h (by decide +kernel)
  have h : Route 94 := advance h (by decide +kernel)
  have h : Route 95 := advance h (by decide +kernel)
  have h : Route 96 := advance h (by decide +kernel)
  have h : Route 97 := advance h (by decide +kernel)
  have h : Route 98 := advance h (by decide +kernel)
  have h : Route 99 := advance h (by decide +kernel)
  have h : Route 100 := advance h (by decide +kernel)
  have h : Route 101 := advance h (by decide +kernel)
  have h : Route 102 := advance h (by decide +kernel)
  have h : Route 103 := advance h (by decide +kernel)
  have h : Route 104 := advance h (by decide +kernel)
  have h : Route 105 := advance h (by decide +kernel)
  have h : Route 106 := advance h (by decide +kernel)
  have h : Route 107 := advance h (by decide +kernel)
  have h : Route 108 := advance h (by decide +kernel)
  have h : Route 109 := advance h (by decide +kernel)
  have h : Route 110 := advance h (by decide +kernel)
  have h : Route 111 := advance h (by decide +kernel)
  have h : Route 112 := advance h (by decide +kernel)
  have h : Route 113 := advance h (by decide +kernel)
  have h : Route 114 := advance h (by decide +kernel)
  have h : Route 115 := advance h (by decide +kernel)
  have h : Route 116 := advance h (by decide +kernel)
  have h : Route 117 := advance h (by decide +kernel)
  have h : Route 118 := advance h (by decide +kernel)
  have h : Route 119 := advance h (by decide +kernel)
  have h : Route 120 := advance h (by decide +kernel)
  have h : Route 121 := advance h (by decide +kernel)
  have h : Route 122 := advance h (by decide +kernel)
  have h : Route 123 := advance h (by decide +kernel)
  have h : Route 124 := advance h (by decide +kernel)
  have h : Route 125 := advance h (by decide +kernel)
  have h : Route 126 := advance h (by decide +kernel)
  have h : Route 127 := advance h (by decide +kernel)
  have h : Route 128 := advance h (by decide +kernel)
  have h : Route 129 := advance h (by decide +kernel)
  have h : Route 130 := advance h (by decide +kernel)
  have h : Route 131 := advance h (by decide +kernel)
  have h : Route 132 := advance h (by decide +kernel)
  have h : Route 133 := advance h (by decide +kernel)
  have h : Route 134 := advance h (by decide +kernel)
  have h : Route 135 := advance h (by decide +kernel)
  have h : Route 136 := advance h (by decide +kernel)
  have h : Route 137 := advance h (by decide +kernel)
  have h : Route 138 := advance h (by decide +kernel)
  have h : Route 139 := advance h (by decide +kernel)
  have h : Route 140 := advance h (by decide +kernel)
  have h : Route 141 := advance h (by decide +kernel)
  have h : Route 142 := advance h (by decide +kernel)
  have h : Route 143 := advance h (by decide +kernel)
  have h : Route 144 := advance h (by decide +kernel)
  have h : Route 145 := advance h (by decide +kernel)
  have h : Route 146 := advance h (by decide +kernel)
  have h : Route 147 := advance h (by decide +kernel)
  have h : Route 148 := advance h (by decide +kernel)
  have h : Route 149 := advance h (by decide +kernel)
  have h : Route 150 := advance h (by decide +kernel)
  have h : Route 151 := advance h (by decide +kernel)
  have h : Route 152 := advance h (by decide +kernel)
  have h : Route 153 := advance h (by decide +kernel)
  have h : Route 154 := advance h (by decide +kernel)
  have h : Route 155 := advance h (by decide +kernel)
  have h : Route 156 := advance h (by decide +kernel)
  have h : Route 157 := advance h (by decide +kernel)
  have h : Route 158 := advance h (by decide +kernel)
  have h : Route 159 := advance h (by decide +kernel)
  have h : Route 160 := advance h (by decide +kernel)
  have h : Route 161 := advance h (by decide +kernel)
  have h : Route 162 := advance h (by decide +kernel)
  have h : Route 163 := advance h (by decide +kernel)
  have h : Route 164 := advance h (by decide +kernel)
  have h : Route 165 := advance h (by decide +kernel)
  have h : Route 166 := advance h (by decide +kernel)
  have h : Route 167 := advance h (by decide +kernel)
  have h : Route 168 := advance h (by decide +kernel)
  have h : Route 169 := advance h (by decide +kernel)
  have h : Route 170 := advance h (by decide +kernel)
  have h : Route 171 := advance h (by decide +kernel)
  have h : Route 172 := advance h (by decide +kernel)
  have h : Route 173 := advance h (by decide +kernel)
  have h : Route 174 := advance h (by decide +kernel)
  have h : Route 175 := advance h (by decide +kernel)
  have h : Route 176 := advance h (by decide +kernel)
  have h : Route 177 := advance h (by decide +kernel)
  have h : Route 178 := advance h (by decide +kernel)
  have h : Route 179 := advance h (by decide +kernel)
  have h : Route 180 := advance h (by decide +kernel)
  have h : Route 181 := advance h (by decide +kernel)
  have h : Route 182 := advance h (by decide +kernel)
  have h : Route 183 := advance h (by decide +kernel)
  have h : Route 184 := advance h (by decide +kernel)
  have h : Route 185 := advance h (by decide +kernel)
  have h : Route 186 := advance h (by decide +kernel)
  have h : Route 187 := advance h (by decide +kernel)
  have h : Route 188 := advance h (by decide +kernel)
  have h : Route 189 := advance h (by decide +kernel)
  have h : Route 190 := advance h (by decide +kernel)
  have h : Route 191 := advance h (by decide +kernel)
  have h : Route 192 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps192 (start : Route 192) : Route 384 := by
  have h := start
  have h : Route 193 := advance h (by decide +kernel)
  have h : Route 194 := advance h (by decide +kernel)
  have h : Route 195 := advance h (by decide +kernel)
  have h : Route 196 := advance h (by decide +kernel)
  have h : Route 197 := advance h (by decide +kernel)
  have h : Route 198 := advance h (by decide +kernel)
  have h : Route 199 := advance h (by decide +kernel)
  have h : Route 200 := advance h (by decide +kernel)
  have h : Route 201 := advance h (by decide +kernel)
  have h : Route 202 := advance h (by decide +kernel)
  have h : Route 203 := advance h (by decide +kernel)
  have h : Route 204 := advance h (by decide +kernel)
  have h : Route 205 := advance h (by decide +kernel)
  have h : Route 206 := advance h (by decide +kernel)
  have h : Route 207 := advance h (by decide +kernel)
  have h : Route 208 := advance h (by decide +kernel)
  have h : Route 209 := advance h (by decide +kernel)
  have h : Route 210 := advance h (by decide +kernel)
  have h : Route 211 := advance h (by decide +kernel)
  have h : Route 212 := advance h (by decide +kernel)
  have h : Route 213 := advance h (by decide +kernel)
  have h : Route 214 := advance h (by decide +kernel)
  have h : Route 215 := advance h (by decide +kernel)
  have h : Route 216 := advance h (by decide +kernel)
  have h : Route 217 := advance h (by decide +kernel)
  have h : Route 218 := advance h (by decide +kernel)
  have h : Route 219 := advance h (by decide +kernel)
  have h : Route 220 := advance h (by decide +kernel)
  have h : Route 221 := advance h (by decide +kernel)
  have h : Route 222 := advance h (by decide +kernel)
  have h : Route 223 := advance h (by decide +kernel)
  have h : Route 224 := advance h (by decide +kernel)
  have h : Route 225 := advance h (by decide +kernel)
  have h : Route 226 := advance h (by decide +kernel)
  have h : Route 227 := advance h (by decide +kernel)
  have h : Route 228 := advance h (by decide +kernel)
  have h : Route 229 := advance h (by decide +kernel)
  have h : Route 230 := advance h (by decide +kernel)
  have h : Route 231 := advance h (by decide +kernel)
  have h : Route 232 := advance h (by decide +kernel)
  have h : Route 233 := advance h (by decide +kernel)
  have h : Route 234 := advance h (by decide +kernel)
  have h : Route 235 := advance h (by decide +kernel)
  have h : Route 236 := advance h (by decide +kernel)
  have h : Route 237 := advance h (by decide +kernel)
  have h : Route 238 := advance h (by decide +kernel)
  have h : Route 239 := advance h (by decide +kernel)
  have h : Route 240 := advance h (by decide +kernel)
  have h : Route 241 := advance h (by decide +kernel)
  have h : Route 242 := advance h (by decide +kernel)
  have h : Route 243 := advance h (by decide +kernel)
  have h : Route 244 := advance h (by decide +kernel)
  have h : Route 245 := advance h (by decide +kernel)
  have h : Route 246 := advance h (by decide +kernel)
  have h : Route 247 := advance h (by decide +kernel)
  have h : Route 248 := advance h (by decide +kernel)
  have h : Route 249 := advance h (by decide +kernel)
  have h : Route 250 := advance h (by decide +kernel)
  have h : Route 251 := advance h (by decide +kernel)
  have h : Route 252 := advance h (by decide +kernel)
  have h : Route 253 := advance h (by decide +kernel)
  have h : Route 254 := advance h (by decide +kernel)
  have h : Route 255 := advance h (by decide +kernel)
  have h : Route 256 := advance h (by decide +kernel)
  have h : Route 257 := advance h (by decide +kernel)
  have h : Route 258 := advance h (by decide +kernel)
  have h : Route 259 := advance h (by decide +kernel)
  have h : Route 260 := advance h (by decide +kernel)
  have h : Route 261 := advance h (by decide +kernel)
  have h : Route 262 := advance h (by decide +kernel)
  have h : Route 263 := advance h (by decide +kernel)
  have h : Route 264 := advance h (by decide +kernel)
  have h : Route 265 := advance h (by decide +kernel)
  have h : Route 266 := advance h (by decide +kernel)
  have h : Route 267 := advance h (by decide +kernel)
  have h : Route 268 := advance h (by decide +kernel)
  have h : Route 269 := advance h (by decide +kernel)
  have h : Route 270 := advance h (by decide +kernel)
  have h : Route 271 := advance h (by decide +kernel)
  have h : Route 272 := advance h (by decide +kernel)
  have h : Route 273 := advance h (by decide +kernel)
  have h : Route 274 := advance h (by decide +kernel)
  have h : Route 275 := advance h (by decide +kernel)
  have h : Route 276 := advance h (by decide +kernel)
  have h : Route 277 := advance h (by decide +kernel)
  have h : Route 278 := advance h (by decide +kernel)
  have h : Route 279 := advance h (by decide +kernel)
  have h : Route 280 := advance h (by decide +kernel)
  have h : Route 281 := advance h (by decide +kernel)
  have h : Route 282 := advance h (by decide +kernel)
  have h : Route 283 := advance h (by decide +kernel)
  have h : Route 284 := advance h (by decide +kernel)
  have h : Route 285 := advance h (by decide +kernel)
  have h : Route 286 := advance h (by decide +kernel)
  have h : Route 287 := advance h (by decide +kernel)
  have h : Route 288 := advance h (by decide +kernel)
  have h : Route 289 := advance h (by decide +kernel)
  have h : Route 290 := advance h (by decide +kernel)
  have h : Route 291 := advance h (by decide +kernel)
  have h : Route 292 := advance h (by decide +kernel)
  have h : Route 293 := advance h (by decide +kernel)
  have h : Route 294 := advance h (by decide +kernel)
  have h : Route 295 := advance h (by decide +kernel)
  have h : Route 296 := advance h (by decide +kernel)
  have h : Route 297 := advance h (by decide +kernel)
  have h : Route 298 := advance h (by decide +kernel)
  have h : Route 299 := advance h (by decide +kernel)
  have h : Route 300 := advance h (by decide +kernel)
  have h : Route 301 := advance h (by decide +kernel)
  have h : Route 302 := advance h (by decide +kernel)
  have h : Route 303 := advance h (by decide +kernel)
  have h : Route 304 := advance h (by decide +kernel)
  have h : Route 305 := advance h (by decide +kernel)
  have h : Route 306 := advance h (by decide +kernel)
  have h : Route 307 := advance h (by decide +kernel)
  have h : Route 308 := advance h (by decide +kernel)
  have h : Route 309 := advance h (by decide +kernel)
  have h : Route 310 := advance h (by decide +kernel)
  have h : Route 311 := advance h (by decide +kernel)
  have h : Route 312 := advance h (by decide +kernel)
  have h : Route 313 := advance h (by decide +kernel)
  have h : Route 314 := advance h (by decide +kernel)
  have h : Route 315 := advance h (by decide +kernel)
  have h : Route 316 := advance h (by decide +kernel)
  have h : Route 317 := advance h (by decide +kernel)
  have h : Route 318 := advance h (by decide +kernel)
  have h : Route 319 := advance h (by decide +kernel)
  have h : Route 320 := advance h (by decide +kernel)
  have h : Route 321 := advance h (by decide +kernel)
  have h : Route 322 := advance h (by decide +kernel)
  have h : Route 323 := advance h (by decide +kernel)
  have h : Route 324 := advance h (by decide +kernel)
  have h : Route 325 := advance h (by decide +kernel)
  have h : Route 326 := advance h (by decide +kernel)
  have h : Route 327 := advance h (by decide +kernel)
  have h : Route 328 := advance h (by decide +kernel)
  have h : Route 329 := advance h (by decide +kernel)
  have h : Route 330 := advance h (by decide +kernel)
  have h : Route 331 := advance h (by decide +kernel)
  have h : Route 332 := advance h (by decide +kernel)
  have h : Route 333 := advance h (by decide +kernel)
  have h : Route 334 := advance h (by decide +kernel)
  have h : Route 335 := advance h (by decide +kernel)
  have h : Route 336 := advance h (by decide +kernel)
  have h : Route 337 := advance h (by decide +kernel)
  have h : Route 338 := advance h (by decide +kernel)
  have h : Route 339 := advance h (by decide +kernel)
  have h : Route 340 := advance h (by decide +kernel)
  have h : Route 341 := advance h (by decide +kernel)
  have h : Route 342 := advance h (by decide +kernel)
  have h : Route 343 := advance h (by decide +kernel)
  have h : Route 344 := advance h (by decide +kernel)
  have h : Route 345 := advance h (by decide +kernel)
  have h : Route 346 := advance h (by decide +kernel)
  have h : Route 347 := advance h (by decide +kernel)
  have h : Route 348 := advance h (by decide +kernel)
  have h : Route 349 := advance h (by decide +kernel)
  have h : Route 350 := advance h (by decide +kernel)
  have h : Route 351 := advance h (by decide +kernel)
  have h : Route 352 := advance h (by decide +kernel)
  have h : Route 353 := advance h (by decide +kernel)
  have h : Route 354 := advance h (by decide +kernel)
  have h : Route 355 := advance h (by decide +kernel)
  have h : Route 356 := advance h (by decide +kernel)
  have h : Route 357 := advance h (by decide +kernel)
  have h : Route 358 := advance h (by decide +kernel)
  have h : Route 359 := advance h (by decide +kernel)
  have h : Route 360 := advance h (by decide +kernel)
  have h : Route 361 := advance h (by decide +kernel)
  have h : Route 362 := advance h (by decide +kernel)
  have h : Route 363 := advance h (by decide +kernel)
  have h : Route 364 := advance h (by decide +kernel)
  have h : Route 365 := advance h (by decide +kernel)
  have h : Route 366 := advance h (by decide +kernel)
  have h : Route 367 := advance h (by decide +kernel)
  have h : Route 368 := advance h (by decide +kernel)
  have h : Route 369 := advance h (by decide +kernel)
  have h : Route 370 := advance h (by decide +kernel)
  have h : Route 371 := advance h (by decide +kernel)
  have h : Route 372 := advance h (by decide +kernel)
  have h : Route 373 := advance h (by decide +kernel)
  have h : Route 374 := advance h (by decide +kernel)
  have h : Route 375 := advance h (by decide +kernel)
  have h : Route 376 := advance h (by decide +kernel)
  have h : Route 377 := advance h (by decide +kernel)
  have h : Route 378 := advance h (by decide +kernel)
  have h : Route 379 := advance h (by decide +kernel)
  have h : Route 380 := advance h (by decide +kernel)
  have h : Route 381 := advance h (by decide +kernel)
  have h : Route 382 := advance h (by decide +kernel)
  have h : Route 383 := advance h (by decide +kernel)
  have h : Route 384 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps384 (start : Route 384) : Route 576 := by
  have h := start
  have h : Route 385 := advance h (by decide +kernel)
  have h : Route 386 := advance h (by decide +kernel)
  have h : Route 387 := advance h (by decide +kernel)
  have h : Route 388 := advance h (by decide +kernel)
  have h : Route 389 := advance h (by decide +kernel)
  have h : Route 390 := advance h (by decide +kernel)
  have h : Route 391 := advance h (by decide +kernel)
  have h : Route 392 := advance h (by decide +kernel)
  have h : Route 393 := advance h (by decide +kernel)
  have h : Route 394 := advance h (by decide +kernel)
  have h : Route 395 := advance h (by decide +kernel)
  have h : Route 396 := advance h (by decide +kernel)
  have h : Route 397 := advance h (by decide +kernel)
  have h : Route 398 := advance h (by decide +kernel)
  have h : Route 399 := advance h (by decide +kernel)
  have h : Route 400 := advance h (by decide +kernel)
  have h : Route 401 := advance h (by decide +kernel)
  have h : Route 402 := advance h (by decide +kernel)
  have h : Route 403 := advance h (by decide +kernel)
  have h : Route 404 := advance h (by decide +kernel)
  have h : Route 405 := advance h (by decide +kernel)
  have h : Route 406 := advance h (by decide +kernel)
  have h : Route 407 := advance h (by decide +kernel)
  have h : Route 408 := advance h (by decide +kernel)
  have h : Route 409 := advance h (by decide +kernel)
  have h : Route 410 := advance h (by decide +kernel)
  have h : Route 411 := advance h (by decide +kernel)
  have h : Route 412 := advance h (by decide +kernel)
  have h : Route 413 := advance h (by decide +kernel)
  have h : Route 414 := advance h (by decide +kernel)
  have h : Route 415 := advance h (by decide +kernel)
  have h : Route 416 := advance h (by decide +kernel)
  have h : Route 417 := advance h (by decide +kernel)
  have h : Route 418 := advance h (by decide +kernel)
  have h : Route 419 := advance h (by decide +kernel)
  have h : Route 420 := advance h (by decide +kernel)
  have h : Route 421 := advance h (by decide +kernel)
  have h : Route 422 := advance h (by decide +kernel)
  have h : Route 423 := advance h (by decide +kernel)
  have h : Route 424 := advance h (by decide +kernel)
  have h : Route 425 := advance h (by decide +kernel)
  have h : Route 426 := advance h (by decide +kernel)
  have h : Route 427 := advance h (by decide +kernel)
  have h : Route 428 := advance h (by decide +kernel)
  have h : Route 429 := advance h (by decide +kernel)
  have h : Route 430 := advance h (by decide +kernel)
  have h : Route 431 := advance h (by decide +kernel)
  have h : Route 432 := advance h (by decide +kernel)
  have h : Route 433 := advance h (by decide +kernel)
  have h : Route 434 := advance h (by decide +kernel)
  have h : Route 435 := advance h (by decide +kernel)
  have h : Route 436 := advance h (by decide +kernel)
  have h : Route 437 := advance h (by decide +kernel)
  have h : Route 438 := advance h (by decide +kernel)
  have h : Route 439 := advance h (by decide +kernel)
  have h : Route 440 := advance h (by decide +kernel)
  have h : Route 441 := advance h (by decide +kernel)
  have h : Route 442 := advance h (by decide +kernel)
  have h : Route 443 := advance h (by decide +kernel)
  have h : Route 444 := advance h (by decide +kernel)
  have h : Route 445 := advance h (by decide +kernel)
  have h : Route 446 := advance h (by decide +kernel)
  have h : Route 447 := advance h (by decide +kernel)
  have h : Route 448 := advance h (by decide +kernel)
  have h : Route 449 := advance h (by decide +kernel)
  have h : Route 450 := advance h (by decide +kernel)
  have h : Route 451 := advance h (by decide +kernel)
  have h : Route 452 := advance h (by decide +kernel)
  have h : Route 453 := advance h (by decide +kernel)
  have h : Route 454 := advance h (by decide +kernel)
  have h : Route 455 := advance h (by decide +kernel)
  have h : Route 456 := advance h (by decide +kernel)
  have h : Route 457 := advance h (by decide +kernel)
  have h : Route 458 := advance h (by decide +kernel)
  have h : Route 459 := advance h (by decide +kernel)
  have h : Route 460 := advance h (by decide +kernel)
  have h : Route 461 := advance h (by decide +kernel)
  have h : Route 462 := advance h (by decide +kernel)
  have h : Route 463 := advance h (by decide +kernel)
  have h : Route 464 := advance h (by decide +kernel)
  have h : Route 465 := advance h (by decide +kernel)
  have h : Route 466 := advance h (by decide +kernel)
  have h : Route 467 := advance h (by decide +kernel)
  have h : Route 468 := advance h (by decide +kernel)
  have h : Route 469 := advance h (by decide +kernel)
  have h : Route 470 := advance h (by decide +kernel)
  have h : Route 471 := advance h (by decide +kernel)
  have h : Route 472 := advance h (by decide +kernel)
  have h : Route 473 := advance h (by decide +kernel)
  have h : Route 474 := advance h (by decide +kernel)
  have h : Route 475 := advance h (by decide +kernel)
  have h : Route 476 := advance h (by decide +kernel)
  have h : Route 477 := advance h (by decide +kernel)
  have h : Route 478 := advance h (by decide +kernel)
  have h : Route 479 := advance h (by decide +kernel)
  have h : Route 480 := advance h (by decide +kernel)
  have h : Route 481 := advance h (by decide +kernel)
  have h : Route 482 := advance h (by decide +kernel)
  have h : Route 483 := advance h (by decide +kernel)
  have h : Route 484 := advance h (by decide +kernel)
  have h : Route 485 := advance h (by decide +kernel)
  have h : Route 486 := advance h (by decide +kernel)
  have h : Route 487 := advance h (by decide +kernel)
  have h : Route 488 := advance h (by decide +kernel)
  have h : Route 489 := advance h (by decide +kernel)
  have h : Route 490 := advance h (by decide +kernel)
  have h : Route 491 := advance h (by decide +kernel)
  have h : Route 492 := advance h (by decide +kernel)
  have h : Route 493 := advance h (by decide +kernel)
  have h : Route 494 := advance h (by decide +kernel)
  have h : Route 495 := advance h (by decide +kernel)
  have h : Route 496 := advance h (by decide +kernel)
  have h : Route 497 := advance h (by decide +kernel)
  have h : Route 498 := advance h (by decide +kernel)
  have h : Route 499 := advance h (by decide +kernel)
  have h : Route 500 := advance h (by decide +kernel)
  have h : Route 501 := advance h (by decide +kernel)
  have h : Route 502 := advance h (by decide +kernel)
  have h : Route 503 := advance h (by decide +kernel)
  have h : Route 504 := advance h (by decide +kernel)
  have h : Route 505 := advance h (by decide +kernel)
  have h : Route 506 := advance h (by decide +kernel)
  have h : Route 507 := advance h (by decide +kernel)
  have h : Route 508 := advance h (by decide +kernel)
  have h : Route 509 := advance h (by decide +kernel)
  have h : Route 510 := advance h (by decide +kernel)
  have h : Route 511 := advance h (by decide +kernel)
  have h : Route 512 := advance h (by decide +kernel)
  have h : Route 513 := advance h (by decide +kernel)
  have h : Route 514 := advance h (by decide +kernel)
  have h : Route 515 := advance h (by decide +kernel)
  have h : Route 516 := advance h (by decide +kernel)
  have h : Route 517 := advance h (by decide +kernel)
  have h : Route 518 := advance h (by decide +kernel)
  have h : Route 519 := advance h (by decide +kernel)
  have h : Route 520 := advance h (by decide +kernel)
  have h : Route 521 := advance h (by decide +kernel)
  have h : Route 522 := advance h (by decide +kernel)
  have h : Route 523 := advance h (by decide +kernel)
  have h : Route 524 := advance h (by decide +kernel)
  have h : Route 525 := advance h (by decide +kernel)
  have h : Route 526 := advance h (by decide +kernel)
  have h : Route 527 := advance h (by decide +kernel)
  have h : Route 528 := advance h (by decide +kernel)
  have h : Route 529 := advance h (by decide +kernel)
  have h : Route 530 := advance h (by decide +kernel)
  have h : Route 531 := advance h (by decide +kernel)
  have h : Route 532 := advance h (by decide +kernel)
  have h : Route 533 := advance h (by decide +kernel)
  have h : Route 534 := advance h (by decide +kernel)
  have h : Route 535 := advance h (by decide +kernel)
  have h : Route 536 := advance h (by decide +kernel)
  have h : Route 537 := advance h (by decide +kernel)
  have h : Route 538 := advance h (by decide +kernel)
  have h : Route 539 := advance h (by decide +kernel)
  have h : Route 540 := advance h (by decide +kernel)
  have h : Route 541 := advance h (by decide +kernel)
  have h : Route 542 := advance h (by decide +kernel)
  have h : Route 543 := advance h (by decide +kernel)
  have h : Route 544 := advance h (by decide +kernel)
  have h : Route 545 := advance h (by decide +kernel)
  have h : Route 546 := advance h (by decide +kernel)
  have h : Route 547 := advance h (by decide +kernel)
  have h : Route 548 := advance h (by decide +kernel)
  have h : Route 549 := advance h (by decide +kernel)
  have h : Route 550 := advance h (by decide +kernel)
  have h : Route 551 := advance h (by decide +kernel)
  have h : Route 552 := advance h (by decide +kernel)
  have h : Route 553 := advance h (by decide +kernel)
  have h : Route 554 := advance h (by decide +kernel)
  have h : Route 555 := advance h (by decide +kernel)
  have h : Route 556 := advance h (by decide +kernel)
  have h : Route 557 := advance h (by decide +kernel)
  have h : Route 558 := advance h (by decide +kernel)
  have h : Route 559 := advance h (by decide +kernel)
  have h : Route 560 := advance h (by decide +kernel)
  have h : Route 561 := advance h (by decide +kernel)
  have h : Route 562 := advance h (by decide +kernel)
  have h : Route 563 := advance h (by decide +kernel)
  have h : Route 564 := advance h (by decide +kernel)
  have h : Route 565 := advance h (by decide +kernel)
  have h : Route 566 := advance h (by decide +kernel)
  have h : Route 567 := advance h (by decide +kernel)
  have h : Route 568 := advance h (by decide +kernel)
  have h : Route 569 := advance h (by decide +kernel)
  have h : Route 570 := advance h (by decide +kernel)
  have h : Route 571 := advance h (by decide +kernel)
  have h : Route 572 := advance h (by decide +kernel)
  have h : Route 573 := advance h (by decide +kernel)
  have h : Route 574 := advance h (by decide +kernel)
  have h : Route 575 := advance h (by decide +kernel)
  have h : Route 576 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps576 (start : Route 576) : Route 768 := by
  have h := start
  have h : Route 577 := advance h (by decide +kernel)
  have h : Route 578 := advance h (by decide +kernel)
  have h : Route 579 := advance h (by decide +kernel)
  have h : Route 580 := advance h (by decide +kernel)
  have h : Route 581 := advance h (by decide +kernel)
  have h : Route 582 := advance h (by decide +kernel)
  have h : Route 583 := advance h (by decide +kernel)
  have h : Route 584 := advance h (by decide +kernel)
  have h : Route 585 := advance h (by decide +kernel)
  have h : Route 586 := advance h (by decide +kernel)
  have h : Route 587 := advance h (by decide +kernel)
  have h : Route 588 := advance h (by decide +kernel)
  have h : Route 589 := advance h (by decide +kernel)
  have h : Route 590 := advance h (by decide +kernel)
  have h : Route 591 := advance h (by decide +kernel)
  have h : Route 592 := advance h (by decide +kernel)
  have h : Route 593 := advance h (by decide +kernel)
  have h : Route 594 := advance h (by decide +kernel)
  have h : Route 595 := advance h (by decide +kernel)
  have h : Route 596 := advance h (by decide +kernel)
  have h : Route 597 := advance h (by decide +kernel)
  have h : Route 598 := advance h (by decide +kernel)
  have h : Route 599 := advance h (by decide +kernel)
  have h : Route 600 := advance h (by decide +kernel)
  have h : Route 601 := advance h (by decide +kernel)
  have h : Route 602 := advance h (by decide +kernel)
  have h : Route 603 := advance h (by decide +kernel)
  have h : Route 604 := advance h (by decide +kernel)
  have h : Route 605 := advance h (by decide +kernel)
  have h : Route 606 := advance h (by decide +kernel)
  have h : Route 607 := advance h (by decide +kernel)
  have h : Route 608 := advance h (by decide +kernel)
  have h : Route 609 := advance h (by decide +kernel)
  have h : Route 610 := advance h (by decide +kernel)
  have h : Route 611 := advance h (by decide +kernel)
  have h : Route 612 := advance h (by decide +kernel)
  have h : Route 613 := advance h (by decide +kernel)
  have h : Route 614 := advance h (by decide +kernel)
  have h : Route 615 := advance h (by decide +kernel)
  have h : Route 616 := advance h (by decide +kernel)
  have h : Route 617 := advance h (by decide +kernel)
  have h : Route 618 := advance h (by decide +kernel)
  have h : Route 619 := advance h (by decide +kernel)
  have h : Route 620 := advance h (by decide +kernel)
  have h : Route 621 := advance h (by decide +kernel)
  have h : Route 622 := advance h (by decide +kernel)
  have h : Route 623 := advance h (by decide +kernel)
  have h : Route 624 := advance h (by decide +kernel)
  have h : Route 625 := advance h (by decide +kernel)
  have h : Route 626 := advance h (by decide +kernel)
  have h : Route 627 := advance h (by decide +kernel)
  have h : Route 628 := advance h (by decide +kernel)
  have h : Route 629 := advance h (by decide +kernel)
  have h : Route 630 := advance h (by decide +kernel)
  have h : Route 631 := advance h (by decide +kernel)
  have h : Route 632 := advance h (by decide +kernel)
  have h : Route 633 := advance h (by decide +kernel)
  have h : Route 634 := advance h (by decide +kernel)
  have h : Route 635 := advance h (by decide +kernel)
  have h : Route 636 := advance h (by decide +kernel)
  have h : Route 637 := advance h (by decide +kernel)
  have h : Route 638 := advance h (by decide +kernel)
  have h : Route 639 := advance h (by decide +kernel)
  have h : Route 640 := advance h (by decide +kernel)
  have h : Route 641 := advance h (by decide +kernel)
  have h : Route 642 := advance h (by decide +kernel)
  have h : Route 643 := advance h (by decide +kernel)
  have h : Route 644 := advance h (by decide +kernel)
  have h : Route 645 := advance h (by decide +kernel)
  have h : Route 646 := advance h (by decide +kernel)
  have h : Route 647 := advance h (by decide +kernel)
  have h : Route 648 := advance h (by decide +kernel)
  have h : Route 649 := advance h (by decide +kernel)
  have h : Route 650 := advance h (by decide +kernel)
  have h : Route 651 := advance h (by decide +kernel)
  have h : Route 652 := advance h (by decide +kernel)
  have h : Route 653 := advance h (by decide +kernel)
  have h : Route 654 := advance h (by decide +kernel)
  have h : Route 655 := advance h (by decide +kernel)
  have h : Route 656 := advance h (by decide +kernel)
  have h : Route 657 := advance h (by decide +kernel)
  have h : Route 658 := advance h (by decide +kernel)
  have h : Route 659 := advance h (by decide +kernel)
  have h : Route 660 := advance h (by decide +kernel)
  have h : Route 661 := advance h (by decide +kernel)
  have h : Route 662 := advance h (by decide +kernel)
  have h : Route 663 := advance h (by decide +kernel)
  have h : Route 664 := advance h (by decide +kernel)
  have h : Route 665 := advance h (by decide +kernel)
  have h : Route 666 := advance h (by decide +kernel)
  have h : Route 667 := advance h (by decide +kernel)
  have h : Route 668 := advance h (by decide +kernel)
  have h : Route 669 := advance h (by decide +kernel)
  have h : Route 670 := advance h (by decide +kernel)
  have h : Route 671 := advance h (by decide +kernel)
  have h : Route 672 := advance h (by decide +kernel)
  have h : Route 673 := advance h (by decide +kernel)
  have h : Route 674 := advance h (by decide +kernel)
  have h : Route 675 := advance h (by decide +kernel)
  have h : Route 676 := advance h (by decide +kernel)
  have h : Route 677 := advance h (by decide +kernel)
  have h : Route 678 := advance h (by decide +kernel)
  have h : Route 679 := advance h (by decide +kernel)
  have h : Route 680 := advance h (by decide +kernel)
  have h : Route 681 := advance h (by decide +kernel)
  have h : Route 682 := advance h (by decide +kernel)
  have h : Route 683 := advance h (by decide +kernel)
  have h : Route 684 := advance h (by decide +kernel)
  have h : Route 685 := advance h (by decide +kernel)
  have h : Route 686 := advance h (by decide +kernel)
  have h : Route 687 := advance h (by decide +kernel)
  have h : Route 688 := advance h (by decide +kernel)
  have h : Route 689 := advance h (by decide +kernel)
  have h : Route 690 := advance h (by decide +kernel)
  have h : Route 691 := advance h (by decide +kernel)
  have h : Route 692 := advance h (by decide +kernel)
  have h : Route 693 := advance h (by decide +kernel)
  have h : Route 694 := advance h (by decide +kernel)
  have h : Route 695 := advance h (by decide +kernel)
  have h : Route 696 := advance h (by decide +kernel)
  have h : Route 697 := advance h (by decide +kernel)
  have h : Route 698 := advance h (by decide +kernel)
  have h : Route 699 := advance h (by decide +kernel)
  have h : Route 700 := advance h (by decide +kernel)
  have h : Route 701 := advance h (by decide +kernel)
  have h : Route 702 := advance h (by decide +kernel)
  have h : Route 703 := advance h (by decide +kernel)
  have h : Route 704 := advance h (by decide +kernel)
  have h : Route 705 := advance h (by decide +kernel)
  have h : Route 706 := advance h (by decide +kernel)
  have h : Route 707 := advance h (by decide +kernel)
  have h : Route 708 := advance h (by decide +kernel)
  have h : Route 709 := advance h (by decide +kernel)
  have h : Route 710 := advance h (by decide +kernel)
  have h : Route 711 := advance h (by decide +kernel)
  have h : Route 712 := advance h (by decide +kernel)
  have h : Route 713 := advance h (by decide +kernel)
  have h : Route 714 := advance h (by decide +kernel)
  have h : Route 715 := advance h (by decide +kernel)
  have h : Route 716 := advance h (by decide +kernel)
  have h : Route 717 := advance h (by decide +kernel)
  have h : Route 718 := advance h (by decide +kernel)
  have h : Route 719 := advance h (by decide +kernel)
  have h : Route 720 := advance h (by decide +kernel)
  have h : Route 721 := advance h (by decide +kernel)
  have h : Route 722 := advance h (by decide +kernel)
  have h : Route 723 := advance h (by decide +kernel)
  have h : Route 724 := advance h (by decide +kernel)
  have h : Route 725 := advance h (by decide +kernel)
  have h : Route 726 := advance h (by decide +kernel)
  have h : Route 727 := advance h (by decide +kernel)
  have h : Route 728 := advance h (by decide +kernel)
  have h : Route 729 := advance h (by decide +kernel)
  have h : Route 730 := advance h (by decide +kernel)
  have h : Route 731 := advance h (by decide +kernel)
  have h : Route 732 := advance h (by decide +kernel)
  have h : Route 733 := advance h (by decide +kernel)
  have h : Route 734 := advance h (by decide +kernel)
  have h : Route 735 := advance h (by decide +kernel)
  have h : Route 736 := advance h (by decide +kernel)
  have h : Route 737 := advance h (by decide +kernel)
  have h : Route 738 := advance h (by decide +kernel)
  have h : Route 739 := advance h (by decide +kernel)
  have h : Route 740 := advance h (by decide +kernel)
  have h : Route 741 := advance h (by decide +kernel)
  have h : Route 742 := advance h (by decide +kernel)
  have h : Route 743 := advance h (by decide +kernel)
  have h : Route 744 := advance h (by decide +kernel)
  have h : Route 745 := advance h (by decide +kernel)
  have h : Route 746 := advance h (by decide +kernel)
  have h : Route 747 := advance h (by decide +kernel)
  have h : Route 748 := advance h (by decide +kernel)
  have h : Route 749 := advance h (by decide +kernel)
  have h : Route 750 := advance h (by decide +kernel)
  have h : Route 751 := advance h (by decide +kernel)
  have h : Route 752 := advance h (by decide +kernel)
  have h : Route 753 := advance h (by decide +kernel)
  have h : Route 754 := advance h (by decide +kernel)
  have h : Route 755 := advance h (by decide +kernel)
  have h : Route 756 := advance h (by decide +kernel)
  have h : Route 757 := advance h (by decide +kernel)
  have h : Route 758 := advance h (by decide +kernel)
  have h : Route 759 := advance h (by decide +kernel)
  have h : Route 760 := advance h (by decide +kernel)
  have h : Route 761 := advance h (by decide +kernel)
  have h : Route 762 := advance h (by decide +kernel)
  have h : Route 763 := advance h (by decide +kernel)
  have h : Route 764 := advance h (by decide +kernel)
  have h : Route 765 := advance h (by decide +kernel)
  have h : Route 766 := advance h (by decide +kernel)
  have h : Route 767 := advance h (by decide +kernel)
  have h : Route 768 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps768 (start : Route 768) : Route 960 := by
  have h := start
  have h : Route 769 := advance h (by decide +kernel)
  have h : Route 770 := advance h (by decide +kernel)
  have h : Route 771 := advance h (by decide +kernel)
  have h : Route 772 := advance h (by decide +kernel)
  have h : Route 773 := advance h (by decide +kernel)
  have h : Route 774 := advance h (by decide +kernel)
  have h : Route 775 := advance h (by decide +kernel)
  have h : Route 776 := advance h (by decide +kernel)
  have h : Route 777 := advance h (by decide +kernel)
  have h : Route 778 := advance h (by decide +kernel)
  have h : Route 779 := advance h (by decide +kernel)
  have h : Route 780 := advance h (by decide +kernel)
  have h : Route 781 := advance h (by decide +kernel)
  have h : Route 782 := advance h (by decide +kernel)
  have h : Route 783 := advance h (by decide +kernel)
  have h : Route 784 := advance h (by decide +kernel)
  have h : Route 785 := advance h (by decide +kernel)
  have h : Route 786 := advance h (by decide +kernel)
  have h : Route 787 := advance h (by decide +kernel)
  have h : Route 788 := advance h (by decide +kernel)
  have h : Route 789 := advance h (by decide +kernel)
  have h : Route 790 := advance h (by decide +kernel)
  have h : Route 791 := advance h (by decide +kernel)
  have h : Route 792 := advance h (by decide +kernel)
  have h : Route 793 := advance h (by decide +kernel)
  have h : Route 794 := advance h (by decide +kernel)
  have h : Route 795 := advance h (by decide +kernel)
  have h : Route 796 := advance h (by decide +kernel)
  have h : Route 797 := advance h (by decide +kernel)
  have h : Route 798 := advance h (by decide +kernel)
  have h : Route 799 := advance h (by decide +kernel)
  have h : Route 800 := advance h (by decide +kernel)
  have h : Route 801 := advance h (by decide +kernel)
  have h : Route 802 := advance h (by decide +kernel)
  have h : Route 803 := advance h (by decide +kernel)
  have h : Route 804 := advance h (by decide +kernel)
  have h : Route 805 := advance h (by decide +kernel)
  have h : Route 806 := advance h (by decide +kernel)
  have h : Route 807 := advance h (by decide +kernel)
  have h : Route 808 := advance h (by decide +kernel)
  have h : Route 809 := advance h (by decide +kernel)
  have h : Route 810 := advance h (by decide +kernel)
  have h : Route 811 := advance h (by decide +kernel)
  have h : Route 812 := advance h (by decide +kernel)
  have h : Route 813 := advance h (by decide +kernel)
  have h : Route 814 := advance h (by decide +kernel)
  have h : Route 815 := advance h (by decide +kernel)
  have h : Route 816 := advance h (by decide +kernel)
  have h : Route 817 := advance h (by decide +kernel)
  have h : Route 818 := advance h (by decide +kernel)
  have h : Route 819 := advance h (by decide +kernel)
  have h : Route 820 := advance h (by decide +kernel)
  have h : Route 821 := advance h (by decide +kernel)
  have h : Route 822 := advance h (by decide +kernel)
  have h : Route 823 := advance h (by decide +kernel)
  have h : Route 824 := advance h (by decide +kernel)
  have h : Route 825 := advance h (by decide +kernel)
  have h : Route 826 := advance h (by decide +kernel)
  have h : Route 827 := advance h (by decide +kernel)
  have h : Route 828 := advance h (by decide +kernel)
  have h : Route 829 := advance h (by decide +kernel)
  have h : Route 830 := advance h (by decide +kernel)
  have h : Route 831 := advance h (by decide +kernel)
  have h : Route 832 := advance h (by decide +kernel)
  have h : Route 833 := advance h (by decide +kernel)
  have h : Route 834 := advance h (by decide +kernel)
  have h : Route 835 := advance h (by decide +kernel)
  have h : Route 836 := advance h (by decide +kernel)
  have h : Route 837 := advance h (by decide +kernel)
  have h : Route 838 := advance h (by decide +kernel)
  have h : Route 839 := advance h (by decide +kernel)
  have h : Route 840 := advance h (by decide +kernel)
  have h : Route 841 := advance h (by decide +kernel)
  have h : Route 842 := advance h (by decide +kernel)
  have h : Route 843 := advance h (by decide +kernel)
  have h : Route 844 := advance h (by decide +kernel)
  have h : Route 845 := advance h (by decide +kernel)
  have h : Route 846 := advance h (by decide +kernel)
  have h : Route 847 := advance h (by decide +kernel)
  have h : Route 848 := advance h (by decide +kernel)
  have h : Route 849 := advance h (by decide +kernel)
  have h : Route 850 := advance h (by decide +kernel)
  have h : Route 851 := advance h (by decide +kernel)
  have h : Route 852 := advance h (by decide +kernel)
  have h : Route 853 := advance h (by decide +kernel)
  have h : Route 854 := advance h (by decide +kernel)
  have h : Route 855 := advance h (by decide +kernel)
  have h : Route 856 := advance h (by decide +kernel)
  have h : Route 857 := advance h (by decide +kernel)
  have h : Route 858 := advance h (by decide +kernel)
  have h : Route 859 := advance h (by decide +kernel)
  have h : Route 860 := advance h (by decide +kernel)
  have h : Route 861 := advance h (by decide +kernel)
  have h : Route 862 := advance h (by decide +kernel)
  have h : Route 863 := advance h (by decide +kernel)
  have h : Route 864 := advance h (by decide +kernel)
  have h : Route 865 := advance h (by decide +kernel)
  have h : Route 866 := advance h (by decide +kernel)
  have h : Route 867 := advance h (by decide +kernel)
  have h : Route 868 := advance h (by decide +kernel)
  have h : Route 869 := advance h (by decide +kernel)
  have h : Route 870 := advance h (by decide +kernel)
  have h : Route 871 := advance h (by decide +kernel)
  have h : Route 872 := advance h (by decide +kernel)
  have h : Route 873 := advance h (by decide +kernel)
  have h : Route 874 := advance h (by decide +kernel)
  have h : Route 875 := advance h (by decide +kernel)
  have h : Route 876 := advance h (by decide +kernel)
  have h : Route 877 := advance h (by decide +kernel)
  have h : Route 878 := advance h (by decide +kernel)
  have h : Route 879 := advance h (by decide +kernel)
  have h : Route 880 := advance h (by decide +kernel)
  have h : Route 881 := advance h (by decide +kernel)
  have h : Route 882 := advance h (by decide +kernel)
  have h : Route 883 := advance h (by decide +kernel)
  have h : Route 884 := advance h (by decide +kernel)
  have h : Route 885 := advance h (by decide +kernel)
  have h : Route 886 := advance h (by decide +kernel)
  have h : Route 887 := advance h (by decide +kernel)
  have h : Route 888 := advance h (by decide +kernel)
  have h : Route 889 := advance h (by decide +kernel)
  have h : Route 890 := advance h (by decide +kernel)
  have h : Route 891 := advance h (by decide +kernel)
  have h : Route 892 := advance h (by decide +kernel)
  have h : Route 893 := advance h (by decide +kernel)
  have h : Route 894 := advance h (by decide +kernel)
  have h : Route 895 := advance h (by decide +kernel)
  have h : Route 896 := advance h (by decide +kernel)
  have h : Route 897 := advance h (by decide +kernel)
  have h : Route 898 := advance h (by decide +kernel)
  have h : Route 899 := advance h (by decide +kernel)
  have h : Route 900 := advance h (by decide +kernel)
  have h : Route 901 := advance h (by decide +kernel)
  have h : Route 902 := advance h (by decide +kernel)
  have h : Route 903 := advance h (by decide +kernel)
  have h : Route 904 := advance h (by decide +kernel)
  have h : Route 905 := advance h (by decide +kernel)
  have h : Route 906 := advance h (by decide +kernel)
  have h : Route 907 := advance h (by decide +kernel)
  have h : Route 908 := advance h (by decide +kernel)
  have h : Route 909 := advance h (by decide +kernel)
  have h : Route 910 := advance h (by decide +kernel)
  have h : Route 911 := advance h (by decide +kernel)
  have h : Route 912 := advance h (by decide +kernel)
  have h : Route 913 := advance h (by decide +kernel)
  have h : Route 914 := advance h (by decide +kernel)
  have h : Route 915 := advance h (by decide +kernel)
  have h : Route 916 := advance h (by decide +kernel)
  have h : Route 917 := advance h (by decide +kernel)
  have h : Route 918 := advance h (by decide +kernel)
  have h : Route 919 := advance h (by decide +kernel)
  have h : Route 920 := advance h (by decide +kernel)
  have h : Route 921 := advance h (by decide +kernel)
  have h : Route 922 := advance h (by decide +kernel)
  have h : Route 923 := advance h (by decide +kernel)
  have h : Route 924 := advance h (by decide +kernel)
  have h : Route 925 := advance h (by decide +kernel)
  have h : Route 926 := advance h (by decide +kernel)
  have h : Route 927 := advance h (by decide +kernel)
  have h : Route 928 := advance h (by decide +kernel)
  have h : Route 929 := advance h (by decide +kernel)
  have h : Route 930 := advance h (by decide +kernel)
  have h : Route 931 := advance h (by decide +kernel)
  have h : Route 932 := advance h (by decide +kernel)
  have h : Route 933 := advance h (by decide +kernel)
  have h : Route 934 := advance h (by decide +kernel)
  have h : Route 935 := advance h (by decide +kernel)
  have h : Route 936 := advance h (by decide +kernel)
  have h : Route 937 := advance h (by decide +kernel)
  have h : Route 938 := advance h (by decide +kernel)
  have h : Route 939 := advance h (by decide +kernel)
  have h : Route 940 := advance h (by decide +kernel)
  have h : Route 941 := advance h (by decide +kernel)
  have h : Route 942 := advance h (by decide +kernel)
  have h : Route 943 := advance h (by decide +kernel)
  have h : Route 944 := advance h (by decide +kernel)
  have h : Route 945 := advance h (by decide +kernel)
  have h : Route 946 := advance h (by decide +kernel)
  have h : Route 947 := advance h (by decide +kernel)
  have h : Route 948 := advance h (by decide +kernel)
  have h : Route 949 := advance h (by decide +kernel)
  have h : Route 950 := advance h (by decide +kernel)
  have h : Route 951 := advance h (by decide +kernel)
  have h : Route 952 := advance h (by decide +kernel)
  have h : Route 953 := advance h (by decide +kernel)
  have h : Route 954 := advance h (by decide +kernel)
  have h : Route 955 := advance h (by decide +kernel)
  have h : Route 956 := advance h (by decide +kernel)
  have h : Route 957 := advance h (by decide +kernel)
  have h : Route 958 := advance h (by decide +kernel)
  have h : Route 959 := advance h (by decide +kernel)
  have h : Route 960 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps960 (start : Route 960) : Route 1152 := by
  have h := start
  have h : Route 961 := advance h (by decide +kernel)
  have h : Route 962 := advance h (by decide +kernel)
  have h : Route 963 := advance h (by decide +kernel)
  have h : Route 964 := advance h (by decide +kernel)
  have h : Route 965 := advance h (by decide +kernel)
  have h : Route 966 := advance h (by decide +kernel)
  have h : Route 967 := advance h (by decide +kernel)
  have h : Route 968 := advance h (by decide +kernel)
  have h : Route 969 := advance h (by decide +kernel)
  have h : Route 970 := advance h (by decide +kernel)
  have h : Route 971 := advance h (by decide +kernel)
  have h : Route 972 := advance h (by decide +kernel)
  have h : Route 973 := advance h (by decide +kernel)
  have h : Route 974 := advance h (by decide +kernel)
  have h : Route 975 := advance h (by decide +kernel)
  have h : Route 976 := advance h (by decide +kernel)
  have h : Route 977 := advance h (by decide +kernel)
  have h : Route 978 := advance h (by decide +kernel)
  have h : Route 979 := advance h (by decide +kernel)
  have h : Route 980 := advance h (by decide +kernel)
  have h : Route 981 := advance h (by decide +kernel)
  have h : Route 982 := advance h (by decide +kernel)
  have h : Route 983 := advance h (by decide +kernel)
  have h : Route 984 := advance h (by decide +kernel)
  have h : Route 985 := advance h (by decide +kernel)
  have h : Route 986 := advance h (by decide +kernel)
  have h : Route 987 := advance h (by decide +kernel)
  have h : Route 988 := advance h (by decide +kernel)
  have h : Route 989 := advance h (by decide +kernel)
  have h : Route 990 := advance h (by decide +kernel)
  have h : Route 991 := advance h (by decide +kernel)
  have h : Route 992 := advance h (by decide +kernel)
  have h : Route 993 := advance h (by decide +kernel)
  have h : Route 994 := advance h (by decide +kernel)
  have h : Route 995 := advance h (by decide +kernel)
  have h : Route 996 := advance h (by decide +kernel)
  have h : Route 997 := advance h (by decide +kernel)
  have h : Route 998 := advance h (by decide +kernel)
  have h : Route 999 := advance h (by decide +kernel)
  have h : Route 1000 := advance h (by decide +kernel)
  have h : Route 1001 := advance h (by decide +kernel)
  have h : Route 1002 := advance h (by decide +kernel)
  have h : Route 1003 := advance h (by decide +kernel)
  have h : Route 1004 := advance h (by decide +kernel)
  have h : Route 1005 := advance h (by decide +kernel)
  have h : Route 1006 := advance h (by decide +kernel)
  have h : Route 1007 := advance h (by decide +kernel)
  have h : Route 1008 := advance h (by decide +kernel)
  have h : Route 1009 := advance h (by decide +kernel)
  have h : Route 1010 := advance h (by decide +kernel)
  have h : Route 1011 := advance h (by decide +kernel)
  have h : Route 1012 := advance h (by decide +kernel)
  have h : Route 1013 := advance h (by decide +kernel)
  have h : Route 1014 := advance h (by decide +kernel)
  have h : Route 1015 := advance h (by decide +kernel)
  have h : Route 1016 := advance h (by decide +kernel)
  have h : Route 1017 := advance h (by decide +kernel)
  have h : Route 1018 := advance h (by decide +kernel)
  have h : Route 1019 := advance h (by decide +kernel)
  have h : Route 1020 := advance h (by decide +kernel)
  have h : Route 1021 := advance h (by decide +kernel)
  have h : Route 1022 := advance h (by decide +kernel)
  have h : Route 1023 := advance h (by decide +kernel)
  have h : Route 1024 := advance h (by decide +kernel)
  have h : Route 1025 := advance h (by decide +kernel)
  have h : Route 1026 := advance h (by decide +kernel)
  have h : Route 1027 := advance h (by decide +kernel)
  have h : Route 1028 := advance h (by decide +kernel)
  have h : Route 1029 := advance h (by decide +kernel)
  have h : Route 1030 := advance h (by decide +kernel)
  have h : Route 1031 := advance h (by decide +kernel)
  have h : Route 1032 := advance h (by decide +kernel)
  have h : Route 1033 := advance h (by decide +kernel)
  have h : Route 1034 := advance h (by decide +kernel)
  have h : Route 1035 := advance h (by decide +kernel)
  have h : Route 1036 := advance h (by decide +kernel)
  have h : Route 1037 := advance h (by decide +kernel)
  have h : Route 1038 := advance h (by decide +kernel)
  have h : Route 1039 := advance h (by decide +kernel)
  have h : Route 1040 := advance h (by decide +kernel)
  have h : Route 1041 := advance h (by decide +kernel)
  have h : Route 1042 := advance h (by decide +kernel)
  have h : Route 1043 := advance h (by decide +kernel)
  have h : Route 1044 := advance h (by decide +kernel)
  have h : Route 1045 := advance h (by decide +kernel)
  have h : Route 1046 := advance h (by decide +kernel)
  have h : Route 1047 := advance h (by decide +kernel)
  have h : Route 1048 := advance h (by decide +kernel)
  have h : Route 1049 := advance h (by decide +kernel)
  have h : Route 1050 := advance h (by decide +kernel)
  have h : Route 1051 := advance h (by decide +kernel)
  have h : Route 1052 := advance h (by decide +kernel)
  have h : Route 1053 := advance h (by decide +kernel)
  have h : Route 1054 := advance h (by decide +kernel)
  have h : Route 1055 := advance h (by decide +kernel)
  have h : Route 1056 := advance h (by decide +kernel)
  have h : Route 1057 := advance h (by decide +kernel)
  have h : Route 1058 := advance h (by decide +kernel)
  have h : Route 1059 := advance h (by decide +kernel)
  have h : Route 1060 := advance h (by decide +kernel)
  have h : Route 1061 := advance h (by decide +kernel)
  have h : Route 1062 := advance h (by decide +kernel)
  have h : Route 1063 := advance h (by decide +kernel)
  have h : Route 1064 := advance h (by decide +kernel)
  have h : Route 1065 := advance h (by decide +kernel)
  have h : Route 1066 := advance h (by decide +kernel)
  have h : Route 1067 := advance h (by decide +kernel)
  have h : Route 1068 := advance h (by decide +kernel)
  have h : Route 1069 := advance h (by decide +kernel)
  have h : Route 1070 := advance h (by decide +kernel)
  have h : Route 1071 := advance h (by decide +kernel)
  have h : Route 1072 := advance h (by decide +kernel)
  have h : Route 1073 := advance h (by decide +kernel)
  have h : Route 1074 := advance h (by decide +kernel)
  have h : Route 1075 := advance h (by decide +kernel)
  have h : Route 1076 := advance h (by decide +kernel)
  have h : Route 1077 := advance h (by decide +kernel)
  have h : Route 1078 := advance h (by decide +kernel)
  have h : Route 1079 := advance h (by decide +kernel)
  have h : Route 1080 := advance h (by decide +kernel)
  have h : Route 1081 := advance h (by decide +kernel)
  have h : Route 1082 := advance h (by decide +kernel)
  have h : Route 1083 := advance h (by decide +kernel)
  have h : Route 1084 := advance h (by decide +kernel)
  have h : Route 1085 := advance h (by decide +kernel)
  have h : Route 1086 := advance h (by decide +kernel)
  have h : Route 1087 := advance h (by decide +kernel)
  have h : Route 1088 := advance h (by decide +kernel)
  have h : Route 1089 := advance h (by decide +kernel)
  have h : Route 1090 := advance h (by decide +kernel)
  have h : Route 1091 := advance h (by decide +kernel)
  have h : Route 1092 := advance h (by decide +kernel)
  have h : Route 1093 := advance h (by decide +kernel)
  have h : Route 1094 := advance h (by decide +kernel)
  have h : Route 1095 := advance h (by decide +kernel)
  have h : Route 1096 := advance h (by decide +kernel)
  have h : Route 1097 := advance h (by decide +kernel)
  have h : Route 1098 := advance h (by decide +kernel)
  have h : Route 1099 := advance h (by decide +kernel)
  have h : Route 1100 := advance h (by decide +kernel)
  have h : Route 1101 := advance h (by decide +kernel)
  have h : Route 1102 := advance h (by decide +kernel)
  have h : Route 1103 := advance h (by decide +kernel)
  have h : Route 1104 := advance h (by decide +kernel)
  have h : Route 1105 := advance h (by decide +kernel)
  have h : Route 1106 := advance h (by decide +kernel)
  have h : Route 1107 := advance h (by decide +kernel)
  have h : Route 1108 := advance h (by decide +kernel)
  have h : Route 1109 := advance h (by decide +kernel)
  have h : Route 1110 := advance h (by decide +kernel)
  have h : Route 1111 := advance h (by decide +kernel)
  have h : Route 1112 := advance h (by decide +kernel)
  have h : Route 1113 := advance h (by decide +kernel)
  have h : Route 1114 := advance h (by decide +kernel)
  have h : Route 1115 := advance h (by decide +kernel)
  have h : Route 1116 := advance h (by decide +kernel)
  have h : Route 1117 := advance h (by decide +kernel)
  have h : Route 1118 := advance h (by decide +kernel)
  have h : Route 1119 := advance h (by decide +kernel)
  have h : Route 1120 := advance h (by decide +kernel)
  have h : Route 1121 := advance h (by decide +kernel)
  have h : Route 1122 := advance h (by decide +kernel)
  have h : Route 1123 := advance h (by decide +kernel)
  have h : Route 1124 := advance h (by decide +kernel)
  have h : Route 1125 := advance h (by decide +kernel)
  have h : Route 1126 := advance h (by decide +kernel)
  have h : Route 1127 := advance h (by decide +kernel)
  have h : Route 1128 := advance h (by decide +kernel)
  have h : Route 1129 := advance h (by decide +kernel)
  have h : Route 1130 := advance h (by decide +kernel)
  have h : Route 1131 := advance h (by decide +kernel)
  have h : Route 1132 := advance h (by decide +kernel)
  have h : Route 1133 := advance h (by decide +kernel)
  have h : Route 1134 := advance h (by decide +kernel)
  have h : Route 1135 := advance h (by decide +kernel)
  have h : Route 1136 := advance h (by decide +kernel)
  have h : Route 1137 := advance h (by decide +kernel)
  have h : Route 1138 := advance h (by decide +kernel)
  have h : Route 1139 := advance h (by decide +kernel)
  have h : Route 1140 := advance h (by decide +kernel)
  have h : Route 1141 := advance h (by decide +kernel)
  have h : Route 1142 := advance h (by decide +kernel)
  have h : Route 1143 := advance h (by decide +kernel)
  have h : Route 1144 := advance h (by decide +kernel)
  have h : Route 1145 := advance h (by decide +kernel)
  have h : Route 1146 := advance h (by decide +kernel)
  have h : Route 1147 := advance h (by decide +kernel)
  have h : Route 1148 := advance h (by decide +kernel)
  have h : Route 1149 := advance h (by decide +kernel)
  have h : Route 1150 := advance h (by decide +kernel)
  have h : Route 1151 := advance h (by decide +kernel)
  have h : Route 1152 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps1152 (start : Route 1152) : Route 1344 := by
  have h := start
  have h : Route 1153 := advance h (by decide +kernel)
  have h : Route 1154 := advance h (by decide +kernel)
  have h : Route 1155 := advance h (by decide +kernel)
  have h : Route 1156 := advance h (by decide +kernel)
  have h : Route 1157 := advance h (by decide +kernel)
  have h : Route 1158 := advance h (by decide +kernel)
  have h : Route 1159 := advance h (by decide +kernel)
  have h : Route 1160 := advance h (by decide +kernel)
  have h : Route 1161 := advance h (by decide +kernel)
  have h : Route 1162 := advance h (by decide +kernel)
  have h : Route 1163 := advance h (by decide +kernel)
  have h : Route 1164 := advance h (by decide +kernel)
  have h : Route 1165 := advance h (by decide +kernel)
  have h : Route 1166 := advance h (by decide +kernel)
  have h : Route 1167 := advance h (by decide +kernel)
  have h : Route 1168 := advance h (by decide +kernel)
  have h : Route 1169 := advance h (by decide +kernel)
  have h : Route 1170 := advance h (by decide +kernel)
  have h : Route 1171 := advance h (by decide +kernel)
  have h : Route 1172 := advance h (by decide +kernel)
  have h : Route 1173 := advance h (by decide +kernel)
  have h : Route 1174 := advance h (by decide +kernel)
  have h : Route 1175 := advance h (by decide +kernel)
  have h : Route 1176 := advance h (by decide +kernel)
  have h : Route 1177 := advance h (by decide +kernel)
  have h : Route 1178 := advance h (by decide +kernel)
  have h : Route 1179 := advance h (by decide +kernel)
  have h : Route 1180 := advance h (by decide +kernel)
  have h : Route 1181 := advance h (by decide +kernel)
  have h : Route 1182 := advance h (by decide +kernel)
  have h : Route 1183 := advance h (by decide +kernel)
  have h : Route 1184 := advance h (by decide +kernel)
  have h : Route 1185 := advance h (by decide +kernel)
  have h : Route 1186 := advance h (by decide +kernel)
  have h : Route 1187 := advance h (by decide +kernel)
  have h : Route 1188 := advance h (by decide +kernel)
  have h : Route 1189 := advance h (by decide +kernel)
  have h : Route 1190 := advance h (by decide +kernel)
  have h : Route 1191 := advance h (by decide +kernel)
  have h : Route 1192 := advance h (by decide +kernel)
  have h : Route 1193 := advance h (by decide +kernel)
  have h : Route 1194 := advance h (by decide +kernel)
  have h : Route 1195 := advance h (by decide +kernel)
  have h : Route 1196 := advance h (by decide +kernel)
  have h : Route 1197 := advance h (by decide +kernel)
  have h : Route 1198 := advance h (by decide +kernel)
  have h : Route 1199 := advance h (by decide +kernel)
  have h : Route 1200 := advance h (by decide +kernel)
  have h : Route 1201 := advance h (by decide +kernel)
  have h : Route 1202 := advance h (by decide +kernel)
  have h : Route 1203 := advance h (by decide +kernel)
  have h : Route 1204 := advance h (by decide +kernel)
  have h : Route 1205 := advance h (by decide +kernel)
  have h : Route 1206 := advance h (by decide +kernel)
  have h : Route 1207 := advance h (by decide +kernel)
  have h : Route 1208 := advance h (by decide +kernel)
  have h : Route 1209 := advance h (by decide +kernel)
  have h : Route 1210 := advance h (by decide +kernel)
  have h : Route 1211 := advance h (by decide +kernel)
  have h : Route 1212 := advance h (by decide +kernel)
  have h : Route 1213 := advance h (by decide +kernel)
  have h : Route 1214 := advance h (by decide +kernel)
  have h : Route 1215 := advance h (by decide +kernel)
  have h : Route 1216 := advance h (by decide +kernel)
  have h : Route 1217 := advance h (by decide +kernel)
  have h : Route 1218 := advance h (by decide +kernel)
  have h : Route 1219 := advance h (by decide +kernel)
  have h : Route 1220 := advance h (by decide +kernel)
  have h : Route 1221 := advance h (by decide +kernel)
  have h : Route 1222 := advance h (by decide +kernel)
  have h : Route 1223 := advance h (by decide +kernel)
  have h : Route 1224 := advance h (by decide +kernel)
  have h : Route 1225 := advance h (by decide +kernel)
  have h : Route 1226 := advance h (by decide +kernel)
  have h : Route 1227 := advance h (by decide +kernel)
  have h : Route 1228 := advance h (by decide +kernel)
  have h : Route 1229 := advance h (by decide +kernel)
  have h : Route 1230 := advance h (by decide +kernel)
  have h : Route 1231 := advance h (by decide +kernel)
  have h : Route 1232 := advance h (by decide +kernel)
  have h : Route 1233 := advance h (by decide +kernel)
  have h : Route 1234 := advance h (by decide +kernel)
  have h : Route 1235 := advance h (by decide +kernel)
  have h : Route 1236 := advance h (by decide +kernel)
  have h : Route 1237 := advance h (by decide +kernel)
  have h : Route 1238 := advance h (by decide +kernel)
  have h : Route 1239 := advance h (by decide +kernel)
  have h : Route 1240 := advance h (by decide +kernel)
  have h : Route 1241 := advance h (by decide +kernel)
  have h : Route 1242 := advance h (by decide +kernel)
  have h : Route 1243 := advance h (by decide +kernel)
  have h : Route 1244 := advance h (by decide +kernel)
  have h : Route 1245 := advance h (by decide +kernel)
  have h : Route 1246 := advance h (by decide +kernel)
  have h : Route 1247 := advance h (by decide +kernel)
  have h : Route 1248 := advance h (by decide +kernel)
  have h : Route 1249 := advance h (by decide +kernel)
  have h : Route 1250 := advance h (by decide +kernel)
  have h : Route 1251 := advance h (by decide +kernel)
  have h : Route 1252 := advance h (by decide +kernel)
  have h : Route 1253 := advance h (by decide +kernel)
  have h : Route 1254 := advance h (by decide +kernel)
  have h : Route 1255 := advance h (by decide +kernel)
  have h : Route 1256 := advance h (by decide +kernel)
  have h : Route 1257 := advance h (by decide +kernel)
  have h : Route 1258 := advance h (by decide +kernel)
  have h : Route 1259 := advance h (by decide +kernel)
  have h : Route 1260 := advance h (by decide +kernel)
  have h : Route 1261 := advance h (by decide +kernel)
  have h : Route 1262 := advance h (by decide +kernel)
  have h : Route 1263 := advance h (by decide +kernel)
  have h : Route 1264 := advance h (by decide +kernel)
  have h : Route 1265 := advance h (by decide +kernel)
  have h : Route 1266 := advance h (by decide +kernel)
  have h : Route 1267 := advance h (by decide +kernel)
  have h : Route 1268 := advance h (by decide +kernel)
  have h : Route 1269 := advance h (by decide +kernel)
  have h : Route 1270 := advance h (by decide +kernel)
  have h : Route 1271 := advance h (by decide +kernel)
  have h : Route 1272 := advance h (by decide +kernel)
  have h : Route 1273 := advance h (by decide +kernel)
  have h : Route 1274 := advance h (by decide +kernel)
  have h : Route 1275 := advance h (by decide +kernel)
  have h : Route 1276 := advance h (by decide +kernel)
  have h : Route 1277 := advance h (by decide +kernel)
  have h : Route 1278 := advance h (by decide +kernel)
  have h : Route 1279 := advance h (by decide +kernel)
  have h : Route 1280 := advance h (by decide +kernel)
  have h : Route 1281 := advance h (by decide +kernel)
  have h : Route 1282 := advance h (by decide +kernel)
  have h : Route 1283 := advance h (by decide +kernel)
  have h : Route 1284 := advance h (by decide +kernel)
  have h : Route 1285 := advance h (by decide +kernel)
  have h : Route 1286 := advance h (by decide +kernel)
  have h : Route 1287 := advance h (by decide +kernel)
  have h : Route 1288 := advance h (by decide +kernel)
  have h : Route 1289 := advance h (by decide +kernel)
  have h : Route 1290 := advance h (by decide +kernel)
  have h : Route 1291 := advance h (by decide +kernel)
  have h : Route 1292 := advance h (by decide +kernel)
  have h : Route 1293 := advance h (by decide +kernel)
  have h : Route 1294 := advance h (by decide +kernel)
  have h : Route 1295 := advance h (by decide +kernel)
  have h : Route 1296 := advance h (by decide +kernel)
  have h : Route 1297 := advance h (by decide +kernel)
  have h : Route 1298 := advance h (by decide +kernel)
  have h : Route 1299 := advance h (by decide +kernel)
  have h : Route 1300 := advance h (by decide +kernel)
  have h : Route 1301 := advance h (by decide +kernel)
  have h : Route 1302 := advance h (by decide +kernel)
  have h : Route 1303 := advance h (by decide +kernel)
  have h : Route 1304 := advance h (by decide +kernel)
  have h : Route 1305 := advance h (by decide +kernel)
  have h : Route 1306 := advance h (by decide +kernel)
  have h : Route 1307 := advance h (by decide +kernel)
  have h : Route 1308 := advance h (by decide +kernel)
  have h : Route 1309 := advance h (by decide +kernel)
  have h : Route 1310 := advance h (by decide +kernel)
  have h : Route 1311 := advance h (by decide +kernel)
  have h : Route 1312 := advance h (by decide +kernel)
  have h : Route 1313 := advance h (by decide +kernel)
  have h : Route 1314 := advance h (by decide +kernel)
  have h : Route 1315 := advance h (by decide +kernel)
  have h : Route 1316 := advance h (by decide +kernel)
  have h : Route 1317 := advance h (by decide +kernel)
  have h : Route 1318 := advance h (by decide +kernel)
  have h : Route 1319 := advance h (by decide +kernel)
  have h : Route 1320 := advance h (by decide +kernel)
  have h : Route 1321 := advance h (by decide +kernel)
  have h : Route 1322 := advance h (by decide +kernel)
  have h : Route 1323 := advance h (by decide +kernel)
  have h : Route 1324 := advance h (by decide +kernel)
  have h : Route 1325 := advance h (by decide +kernel)
  have h : Route 1326 := advance h (by decide +kernel)
  have h : Route 1327 := advance h (by decide +kernel)
  have h : Route 1328 := advance h (by decide +kernel)
  have h : Route 1329 := advance h (by decide +kernel)
  have h : Route 1330 := advance h (by decide +kernel)
  have h : Route 1331 := advance h (by decide +kernel)
  have h : Route 1332 := advance h (by decide +kernel)
  have h : Route 1333 := advance h (by decide +kernel)
  have h : Route 1334 := advance h (by decide +kernel)
  have h : Route 1335 := advance h (by decide +kernel)
  have h : Route 1336 := advance h (by decide +kernel)
  have h : Route 1337 := advance h (by decide +kernel)
  have h : Route 1338 := advance h (by decide +kernel)
  have h : Route 1339 := advance h (by decide +kernel)
  have h : Route 1340 := advance h (by decide +kernel)
  have h : Route 1341 := advance h (by decide +kernel)
  have h : Route 1342 := advance h (by decide +kernel)
  have h : Route 1343 := advance h (by decide +kernel)
  have h : Route 1344 := advance h (by decide +kernel)
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000000 in
theorem steps1344 (start : Route 1344) : Route 1535 := by
  have h := start
  have h : Route 1345 := advance h (by decide +kernel)
  have h : Route 1346 := advance h (by decide +kernel)
  have h : Route 1347 := advance h (by decide +kernel)
  have h : Route 1348 := advance h (by decide +kernel)
  have h : Route 1349 := advance h (by decide +kernel)
  have h : Route 1350 := advance h (by decide +kernel)
  have h : Route 1351 := advance h (by decide +kernel)
  have h : Route 1352 := advance h (by decide +kernel)
  have h : Route 1353 := advance h (by decide +kernel)
  have h : Route 1354 := advance h (by decide +kernel)
  have h : Route 1355 := advance h (by decide +kernel)
  have h : Route 1356 := advance h (by decide +kernel)
  have h : Route 1357 := advance h (by decide +kernel)
  have h : Route 1358 := advance h (by decide +kernel)
  have h : Route 1359 := advance h (by decide +kernel)
  have h : Route 1360 := advance h (by decide +kernel)
  have h : Route 1361 := advance h (by decide +kernel)
  have h : Route 1362 := advance h (by decide +kernel)
  have h : Route 1363 := advance h (by decide +kernel)
  have h : Route 1364 := advance h (by decide +kernel)
  have h : Route 1365 := advance h (by decide +kernel)
  have h : Route 1366 := advance h (by decide +kernel)
  have h : Route 1367 := advance h (by decide +kernel)
  have h : Route 1368 := advance h (by decide +kernel)
  have h : Route 1369 := advance h (by decide +kernel)
  have h : Route 1370 := advance h (by decide +kernel)
  have h : Route 1371 := advance h (by decide +kernel)
  have h : Route 1372 := advance h (by decide +kernel)
  have h : Route 1373 := advance h (by decide +kernel)
  have h : Route 1374 := advance h (by decide +kernel)
  have h : Route 1375 := advance h (by decide +kernel)
  have h : Route 1376 := advance h (by decide +kernel)
  have h : Route 1377 := advance h (by decide +kernel)
  have h : Route 1378 := advance h (by decide +kernel)
  have h : Route 1379 := advance h (by decide +kernel)
  have h : Route 1380 := advance h (by decide +kernel)
  have h : Route 1381 := advance h (by decide +kernel)
  have h : Route 1382 := advance h (by decide +kernel)
  have h : Route 1383 := advance h (by decide +kernel)
  have h : Route 1384 := advance h (by decide +kernel)
  have h : Route 1385 := advance h (by decide +kernel)
  have h : Route 1386 := advance h (by decide +kernel)
  have h : Route 1387 := advance h (by decide +kernel)
  have h : Route 1388 := advance h (by decide +kernel)
  have h : Route 1389 := advance h (by decide +kernel)
  have h : Route 1390 := advance h (by decide +kernel)
  have h : Route 1391 := advance h (by decide +kernel)
  have h : Route 1392 := advance h (by decide +kernel)
  have h : Route 1393 := advance h (by decide +kernel)
  have h : Route 1394 := advance h (by decide +kernel)
  have h : Route 1395 := advance h (by decide +kernel)
  have h : Route 1396 := advance h (by decide +kernel)
  have h : Route 1397 := advance h (by decide +kernel)
  have h : Route 1398 := advance h (by decide +kernel)
  have h : Route 1399 := advance h (by decide +kernel)
  have h : Route 1400 := advance h (by decide +kernel)
  have h : Route 1401 := advance h (by decide +kernel)
  have h : Route 1402 := advance h (by decide +kernel)
  have h : Route 1403 := advance h (by decide +kernel)
  have h : Route 1404 := advance h (by decide +kernel)
  have h : Route 1405 := advance h (by decide +kernel)
  have h : Route 1406 := advance h (by decide +kernel)
  have h : Route 1407 := advance h (by decide +kernel)
  have h : Route 1408 := advance h (by decide +kernel)
  have h : Route 1409 := advance h (by decide +kernel)
  have h : Route 1410 := advance h (by decide +kernel)
  have h : Route 1411 := advance h (by decide +kernel)
  have h : Route 1412 := advance h (by decide +kernel)
  have h : Route 1413 := advance h (by decide +kernel)
  have h : Route 1414 := advance h (by decide +kernel)
  have h : Route 1415 := advance h (by decide +kernel)
  have h : Route 1416 := advance h (by decide +kernel)
  have h : Route 1417 := advance h (by decide +kernel)
  have h : Route 1418 := advance h (by decide +kernel)
  have h : Route 1419 := advance h (by decide +kernel)
  have h : Route 1420 := advance h (by decide +kernel)
  have h : Route 1421 := advance h (by decide +kernel)
  have h : Route 1422 := advance h (by decide +kernel)
  have h : Route 1423 := advance h (by decide +kernel)
  have h : Route 1424 := advance h (by decide +kernel)
  have h : Route 1425 := advance h (by decide +kernel)
  have h : Route 1426 := advance h (by decide +kernel)
  have h : Route 1427 := advance h (by decide +kernel)
  have h : Route 1428 := advance h (by decide +kernel)
  have h : Route 1429 := advance h (by decide +kernel)
  have h : Route 1430 := advance h (by decide +kernel)
  have h : Route 1431 := advance h (by decide +kernel)
  have h : Route 1432 := advance h (by decide +kernel)
  have h : Route 1433 := advance h (by decide +kernel)
  have h : Route 1434 := advance h (by decide +kernel)
  have h : Route 1435 := advance h (by decide +kernel)
  have h : Route 1436 := advance h (by decide +kernel)
  have h : Route 1437 := advance h (by decide +kernel)
  have h : Route 1438 := advance h (by decide +kernel)
  have h : Route 1439 := advance h (by decide +kernel)
  have h : Route 1440 := advance h (by decide +kernel)
  have h : Route 1441 := advance h (by decide +kernel)
  have h : Route 1442 := advance h (by decide +kernel)
  have h : Route 1443 := advance h (by decide +kernel)
  have h : Route 1444 := advance h (by decide +kernel)
  have h : Route 1445 := advance h (by decide +kernel)
  have h : Route 1446 := advance h (by decide +kernel)
  have h : Route 1447 := advance h (by decide +kernel)
  have h : Route 1448 := advance h (by decide +kernel)
  have h : Route 1449 := advance h (by decide +kernel)
  have h : Route 1450 := advance h (by decide +kernel)
  have h : Route 1451 := advance h (by decide +kernel)
  have h : Route 1452 := advance h (by decide +kernel)
  have h : Route 1453 := advance h (by decide +kernel)
  have h : Route 1454 := advance h (by decide +kernel)
  have h : Route 1455 := advance h (by decide +kernel)
  have h : Route 1456 := advance h (by decide +kernel)
  have h : Route 1457 := advance h (by decide +kernel)
  have h : Route 1458 := advance h (by decide +kernel)
  have h : Route 1459 := advance h (by decide +kernel)
  have h : Route 1460 := advance h (by decide +kernel)
  have h : Route 1461 := advance h (by decide +kernel)
  have h : Route 1462 := advance h (by decide +kernel)
  have h : Route 1463 := advance h (by decide +kernel)
  have h : Route 1464 := advance h (by decide +kernel)
  have h : Route 1465 := advance h (by decide +kernel)
  have h : Route 1466 := advance h (by decide +kernel)
  have h : Route 1467 := advance h (by decide +kernel)
  have h : Route 1468 := advance h (by decide +kernel)
  have h : Route 1469 := advance h (by decide +kernel)
  have h : Route 1470 := advance h (by decide +kernel)
  have h : Route 1471 := advance h (by decide +kernel)
  have h : Route 1472 := advance h (by decide +kernel)
  have h : Route 1473 := advance h (by decide +kernel)
  have h : Route 1474 := advance h (by decide +kernel)
  have h : Route 1475 := advance h (by decide +kernel)
  have h : Route 1476 := advance h (by decide +kernel)
  have h : Route 1477 := advance h (by decide +kernel)
  have h : Route 1478 := advance h (by decide +kernel)
  have h : Route 1479 := advance h (by decide +kernel)
  have h : Route 1480 := advance h (by decide +kernel)
  have h : Route 1481 := advance h (by decide +kernel)
  have h : Route 1482 := advance h (by decide +kernel)
  have h : Route 1483 := advance h (by decide +kernel)
  have h : Route 1484 := advance h (by decide +kernel)
  have h : Route 1485 := advance h (by decide +kernel)
  have h : Route 1486 := advance h (by decide +kernel)
  have h : Route 1487 := advance h (by decide +kernel)
  have h : Route 1488 := advance h (by decide +kernel)
  have h : Route 1489 := advance h (by decide +kernel)
  have h : Route 1490 := advance h (by decide +kernel)
  have h : Route 1491 := advance h (by decide +kernel)
  have h : Route 1492 := advance h (by decide +kernel)
  have h : Route 1493 := advance h (by decide +kernel)
  have h : Route 1494 := advance h (by decide +kernel)
  have h : Route 1495 := advance h (by decide +kernel)
  have h : Route 1496 := advance h (by decide +kernel)
  have h : Route 1497 := advance h (by decide +kernel)
  have h : Route 1498 := advance h (by decide +kernel)
  have h : Route 1499 := advance h (by decide +kernel)
  have h : Route 1500 := advance h (by decide +kernel)
  have h : Route 1501 := advance h (by decide +kernel)
  have h : Route 1502 := advance h (by decide +kernel)
  have h : Route 1503 := advance h (by decide +kernel)
  have h : Route 1504 := advance h (by decide +kernel)
  have h : Route 1505 := advance h (by decide +kernel)
  have h : Route 1506 := advance h (by decide +kernel)
  have h : Route 1507 := advance h (by decide +kernel)
  have h : Route 1508 := advance h (by decide +kernel)
  have h : Route 1509 := advance h (by decide +kernel)
  have h : Route 1510 := advance h (by decide +kernel)
  have h : Route 1511 := advance h (by decide +kernel)
  have h : Route 1512 := advance h (by decide +kernel)
  have h : Route 1513 := advance h (by decide +kernel)
  have h : Route 1514 := advance h (by decide +kernel)
  have h : Route 1515 := advance h (by decide +kernel)
  have h : Route 1516 := advance h (by decide +kernel)
  have h : Route 1517 := advance h (by decide +kernel)
  have h : Route 1518 := advance h (by decide +kernel)
  have h : Route 1519 := advance h (by decide +kernel)
  have h : Route 1520 := advance h (by decide +kernel)
  have h : Route 1521 := advance h (by decide +kernel)
  have h : Route 1522 := advance h (by decide +kernel)
  have h : Route 1523 := advance h (by decide +kernel)
  have h : Route 1524 := advance h (by decide +kernel)
  have h : Route 1525 := advance h (by decide +kernel)
  have h : Route 1526 := advance h (by decide +kernel)
  have h : Route 1527 := advance h (by decide +kernel)
  have h : Route 1528 := advance h (by decide +kernel)
  have h : Route 1529 := advance h (by decide +kernel)
  have h : Route 1530 := advance h (by decide +kernel)
  have h : Route 1531 := advance h (by decide +kernel)
  have h : Route 1532 := advance h (by decide +kernel)
  have h : Route 1533 := advance h (by decide +kernel)
  have h : Route 1534 := advance h (by decide +kernel)
  have h : Route 1535 := advance h (by decide +kernel)
  exact h

theorem doneRoute : Route 1535 := by
  have h := route_start
  have h := steps0 h
  have h := steps192 h
  have h := steps384 h
  have h := steps576 h
  have h := steps768 h
  have h := steps960 h
  have h := steps1152 h
  have h := steps1344 h
  exact h

end JSeven.Tri

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67907.main) :=
  JSeven.Tri.finishRoute JSeven.Tri.doneRoute
