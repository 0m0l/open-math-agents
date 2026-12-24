import OMAReductions.R_oeis_a154752_R1

-- Reduction oeis-a154752.R1.H2.R1 of step oeis-a154752.R1.H2
-- Credit: @YhuiYin

namespace OMA.R_oeis_a154752_R1_H2_R1

/-!
Sun's prime-plus-triangular conjecture as quoted in OEIS A154752.
The entry reports numerical checks far beyond the range certified here.
The finite proof uses the geometric sieve technique from my A219966
reduction (PR #299843), with a separate mask for triangular numbers
and a second mask to restore the small primes struck out by the sieve.

For the remaining nontriangular inputs, look at prime powers above
n/2 after discarding squares and cubes. Every composite survivor has
exponent at least five, and its base occurs only once in the window.
Thus an estimate on representations at the scale of the fifth root
suffices, together with an elementary prime-count bound.
-/

open scoped Classical

/-- More than two fifths of the fifth root of n in eligible residuals. -/
def H1 : Prop := ∀ n : ℕ, 4000000 < n → (¬ ∃ t : ℕ, n = t*(t+1)/2) →
  2^5*n < (5*((Finset.Ioc (n/2) n).filter fun r =>
    IsPrimePow r ∧ ¬ IsSquare r ∧ (¬ ∃ a : ℕ, r = a^3) ∧
      ∃ t : ℕ, n = r + t*(t+1)/2).card)^5

/-- An upper bound for the number of possible prime bases. -/
def H2 : Prop := ∀ m : ℕ, 20 ≤ m →
  5*((Finset.Icc 1 m).filter Nat.Prime).card ≤ 2*m

lemma base_bound (r : ℕ) (hr : IsPrimePow r) (hn : ¬ r.Prime) (hs : ¬ IsSquare r)
    (hc : ¬ ∃ a : ℕ, r = a^3) :
    r.minFac.Prime ∧ r.minFac^5 ≤ r ∧ ∃ k : ℕ, r = r.minFac^k := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hr
  rw [hp.pow_minFac hk.ne']
  have h5 : 5 ≤ k := by
    by_contra! hlt
    interval_cases k
    · exact hn (by simpa using hp)
    · exact hs ⟨p, pow_two p⟩
    · exact hc ⟨p,rfl⟩
    · exact hs ⟨p^2, by ring⟩
  exact ⟨hp, Nat.pow_le_pow_right hp.pos h5, k, rfl⟩

lemma exp_le (p i j n : ℕ) (hp : p.Prime) (hi : p^i ≤ n) (hj : n < 2*p^j) : i ≤ j := by
  by_contra! h
  have a := Nat.pow_le_pow_right hp.pos (show j+1 ≤ i by omega)
  rw [pow_succ, mul_comm] at a
  have b := Nat.mul_le_mul_right (p^j) hp.two_le
  omega

/-- A dyadic interval contains at most one power of any given prime. -/
lemma base_unique (p i j n : ℕ) (hp : p.Prime) (hi : n < 2*p^i) (hj : n < 2*p^j)
    (ei : p^i ≤ n) (ej : p^j ≤ n) : i = j :=
  le_antisymm (exp_le p i j n hp ei hj) (exp_le p j i n hp ej hi)

lemma tail (h1 : H1) (h2 : H2) (n : ℕ) (big : 4000000 < n) :
    (∃ t : ℕ, n = t*(t+1)/2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t*(t+1)/2 := by
  by_cases tr : ∃ t : ℕ, n = t*(t+1)/2
  · exact Or.inl tr
  right
  let S := (Finset.Ioc (n/2) n).filter fun r =>
    IsPrimePow r ∧ ¬ IsSquare r ∧ (¬ ∃ a : ℕ, r = a^3) ∧
      ∃ t : ℕ, n = r + t*(t+1)/2
  have many : 2^5*n < (5*S.card)^5 := h1 n big tr
  let m := Nat.findGreatest (fun u => u^5 ≤ n) n
  have e20 : 20^5 ≤ n := by omega
  have lower : 20 ≤ m := Nat.le_findGreatest (P := fun u => u^5 ≤ n) (by omega) e20
  have upper : m^5 ≤ n := Nat.findGreatest_spec (P := fun u => u^5 ≤ n)
    (show 20 ≤ n by omega) e20
  by_contra bad
  have data (r : ℕ) (hr : r ∈ S) :
      r.minFac ∈ (Finset.Icc 1 m).filter Nat.Prime ∧ r.minFac.Prime ∧
        ∃ k : ℕ, r = r.minFac^k ∧ n < 2*r.minFac^k ∧ r.minFac^k ≤ n := by
    obtain ⟨h,hw,hs,hc,t,ht⟩ := Finset.mem_filter.mp hr
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp h
    have hn : ¬ r.Prime := fun hp => bad ⟨r,t,hp,ht⟩
    obtain ⟨hp,hl,k,hk⟩ := base_bound r hw hn hs hc
    have le : r.minFac ≤ n := (Nat.le_of_dvd (by omega : 0 < r) (Nat.minFac_dvd r)).trans hi
    have lm : r.minFac ≤ m := Nat.le_findGreatest (P := fun u => u^5 ≤ n) le (hl.trans hi)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,lm⟩,hp⟩,
      hp,k,hk,by omega,by omega⟩
  have size : S.card ≤ ((Finset.Icc 1 m).filter Nat.Prime).card := by
    apply Finset.card_le_card_of_injOn Nat.minFac
    · exact fun x hx => (data x hx).1
    · intro x hx y hy he
      obtain ⟨_,hp,i,ei,li,ui⟩ := data x hx
      obtain ⟨_,_,j,ej,lj,uj⟩ := data y hy
      rw [← he] at ej lj uj
      have ij := base_unique _ i j n hp li lj ui uj
      rw [ij] at ei
      exact ei.trans ej.symm
  have bound : 5*S.card ≤ 2*m := (Nat.mul_le_mul_left 5 size).trans (h2 m lower)
  have le := Nat.pow_le_pow_left bound 5
  rw [mul_pow 2 m 5] at le
  exact many.not_ge (le.trans (Nat.mul_le_mul_left _ upper))

/-- A geometric series written as one quotient. Only the forward
    implication for bits is needed, even at the last multiple. -/
lemma hits (d k i : ℕ) (hd : 0 < d) (hi : i < k) :
    (((2:ℕ)^(d*k)-1)/(2^d-1)).testBit (d*i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have ha : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
    have hb : 0 < (2:ℕ)^(d*k) := Nat.two_pow_pos _
    have eq : (2:ℕ)^(d*(k+1))-1 =
        (2^(d*k)-1) + 2^(d*k)*(2^d-1) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left (2^(d*k)) ha.le
      rw [Nat.mul_one] at this
      omega
    rw [eq, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · have small : (2^(d*i)-1)/(2^d-1) < 2^(d*i) :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
      rfl
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left h hd)]
      exact ih h

/-- The fold clears exactly the bits hit by a divisor mask. -/
lemma survives (f : ℕ → ℕ) (ds : List ℕ) (b i : ℕ)
    (h : (ds.foldr (fun d w => w ^^^ (w &&& f d)) b).testBit i = true) :
    ∀ d ∈ ds, (f d).testBit i = false := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, Nat.testBit_xor, Nat.testBit_and] at h
    have rule (x y : Bool) (hxy : (x ^^ (x && y)) = true) :
        x = true ∧ y = false := by cases x <;> cases y <;> simp_all
    obtain ⟨hrest, hd⟩ := rule _ _ h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd
    · exact ih hrest e he

lemma sieve (C M i : ℕ) (hM : M ≤ C^2) (lo : 1 < i) (hi : i ≤ M)
    (h : (((List.range (C+1)).filter (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1))).foldr
      (fun d w => w ^^^ (w &&& ((2^(d*(M/d+1))-1)/(2^d-1))))
      (2^(M+1)-1 : ℕ)).testBit i = true) : i.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := hp.pos
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
  have hle : i.minFac ≤ C := by nlinarith
  have hm : i.minFac ∈ (List.range (C+1)).filter (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hp.two_le,
      (hp.coprime_factorial_of_lt (Nat.sqrt_lt_self hp.one_lt)).gcd_eq_one⟩⟩
  have off := survives (fun d => (2^(d*(M/d+1))-1)/(2^d-1)) _ _ i h i.minFac hm
  have on := hits i.minFac (M/i.minFac+1) (i/i.minFac) hd
    (Nat.lt_succ_of_le (Nat.div_le_div_right hi))
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd i), off] at on
  contradiction

lemma covered {w lo len k : ℕ}
    (h : ((w >>> lo) &&& (2^len-1)) = 2^len-1)
    (ha : lo ≤ k) (hb : k < lo+len) : w.testBit k = true := by
  have e := congrArg (fun v : ℕ => v.testBit (k-lo)) h
  have lt : k-lo < len := by omega
  have eq : lo + (k-lo) = k := by omega
  simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, lt, eq] using e

lemma prime_gcd (p : ℕ) (hp : 1 < p) (g : Nat.gcd p p.sqrt.factorial = 1) : p.Prime := by
  by_contra hn
  have hle := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < p) hn)
  have hlt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
    (show p.Coprime p.sqrt.factorial from g)
  omega

lemma unpack {w n : ℕ} {qs : List ℕ}
    (h : (qs.foldr (fun q v => (w <<< q) ||| v) (0 : ℕ)).testBit n = true) :
    ∃ q ∈ qs, ∃ p, p+q=n ∧ w.testBit p = true := by
  induction qs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, ht⟩ | ht
    · exact ⟨q, by simp, n-q, by omega, ht⟩
    · obtain ⟨r, hr, hpr⟩ := ih ht
      exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

lemma bit_one {p : ℕ} (h : (1:ℕ).testBit p = true) : p = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    have lt : 1 < 2^(p+1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.testBit_lt_two_pow lt] at h
    contradiction

lemma certify (C M : ℕ) (hM : M ≤ C^2) (ts : List ℕ)
    (cov :
      let primes := (List.range (C+1)).filter
        (fun d => decide (2 ≤ d ∧ Nat.gcd d d.sqrt.factorial = 1))
      let a := primes.foldr (fun d v =>
        v ^^^ (v &&& ((2^(d*(M/d+1))-1)/(2^d-1)))) (2^(M+1)-1 : ℕ)
      let b := primes.foldr (fun d v => ((1:ℕ) <<< d) ||| v) (0 : ℕ)
      let w := ((a >>> 2) <<< 2) ||| b
      let tris := ((List.range 2829).map fun i => i*(i+1)/2).foldr
        (fun q v => ((1:ℕ) <<< q) ||| v) (0 : ℕ)
      let u := (ts.map fun i => i*(i+1)/2).foldr
        (fun q v => (w <<< q) ||| v) (0 : ℕ)
      (((tris ||| u) >>> 301) &&& (2^(M-300)-1)) = 2^(M-300)-1)
    (n : ℕ) (lo : 300 < n) (hi : n ≤ M) :
    (∃ t : ℕ, n = t*(t+1)/2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t*(t+1)/2 := by
  dsimp only at cov
  have ht := covered cov (show 301 ≤ n by omega) (by omega)
  rw [Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · obtain ⟨q, hq, p, e, bit⟩ := unpack ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact Or.inl ⟨t, by have := bit_one bit; omega⟩
  · obtain ⟨q, hq, p, e, bit⟩ := unpack ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    refine Or.inr ⟨p,t,?_,e.symm⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with bit | bit
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_shiftRight] at bit
      obtain ⟨hp,h⟩ := bit
      rw [show 2+(p-2)=p by omega] at h
      exact sieve C M p hM (by omega) (by omega) h
    · obtain ⟨d,hd,j,ej,onBit⟩ := unpack bit
      have hj := bit_one onBit
      obtain ⟨le,hg⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
      have eq : p=d := by omega
      rw [eq]
      exact prime_gcd _ le hg

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
lemma finite_band (n : ℕ) (lo : 300 < n) (hi : n ≤ 4000000) :
    (∃ t : ℕ, n = t*(t+1)/2) ∨ ∃ p t : ℕ, p.Prime ∧ n = p + t*(t+1)/2 := by
  refine certify 2000 4000000 (by decide) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74,
    75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
    90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104,
    105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
    120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
    135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149,
    150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164,
    165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 180,
    181, 183, 184, 185, 186, 187, 188, 190, 191, 192, 193, 195, 196, 197, 198,
    199, 201, 202, 203, 204, 205, 207, 208, 210, 211, 212, 213, 214, 217, 220,
    221, 223, 225, 226, 229, 232, 235, 237, 238, 239, 241, 242, 244, 247, 250,
    253, 256, 259, 262, 265, 268, 271, 274, 277, 280, 283, 286, 287, 289, 292,
    295, 298, 301, 304, 307, 310, 313, 316, 319, 322, 325, 328, 331, 337, 340,
    343, 346, 352, 355, 358, 361, 364, 367, 370, 373, 376, 379, 382, 388, 394,
    397, 400, 409, 412, 415, 427, 433, 442,
    520] ?_ n lo hi
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a154752_R1.H2 := by
  intro h1 h2 n lo _ _
  rcases le_or_gt n 4000000 with hi | hi
  · exact finite_band n lo hi
  · exact tail h1 h2 n hi

end OMA.R_oeis_a154752_R1_H2_R1
