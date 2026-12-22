import OMAReductions.R_oeis_a395513_R1
import Mathlib

/-!
# The ninth record in OEIS A395513

The signature of 30 singles out squarefree products of three primes. Their
count at 7109105 is 1484160. We compare every density to this one, strictly
before that point.

* Through 2^25, classify m = p q r with p < q < r by its least factor p.
  For each p a bit sieve detects the possible quotients q r. Packed prefix
  sums then certify enough endpoints to cover the intervening intervals by
  monotonicity. The merged sibling proof of H1 suggested the use of bit
  sieves; here the quotient test has to recognize pairs of distinct primes.
* For the intermediate range, round the primes down on three successive
  logarithmic grids. A sampled sieve and an elementary explicit Chebyshev
  estimate bound the number of slots up to each grid point. Count distinct
  ordered triples of slots by inclusion-exclusion and packed convolution.
  The sample values, segment endpoints and choices of grid are certificates,
  checked here against the definitions using integer arithmetic.
* Once log n ≥ 256, logarithmic weighting and a bound for the sum of
  reciprocal primes give the result by strong induction.
-/

open Finset
namespace TripleCensus

/- A geometric word is a string of k copies of the w-bit digit 1.
The digit lemmas below apply to the sieve, the population count and the
cumulative rank query. The computations use only natural arithmetic. -/
def slice (i w z : ℕ) := z / 2^i % 2^w

lemma slice_test (i w z j : ℕ) :
    (slice i w z).testBit j = (decide (j < w) && z.testBit (i+j)) := by
  rw [slice, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma slice_mod {i w n z : ℕ} (h : i+w ≤ n) :
    slice i w (z % 2^n) = slice i w z := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have hij : i+j < n := by omega
    simp [slice_test, Nat.testBit_mod_two_pow, hj, hij]
  · simp [slice_test, hj]

lemma slice_first (w z : ℕ) : slice 0 w z = z % 2^w := by simp [slice]

lemma slice_low (i w u a z : ℕ) (ha : a < 2^i) :
    slice (i+u) w (a + 2^i*z) = slice u w z := by
  rw [slice, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, zero_add, slice]

lemma expand (i w x : ℕ) : x % 2^(i+w) = x % 2^i + 2^i * slice i w x := by
  rw [slice, pow_add, ← Nat.mod_mul_right_div_self]
  conv_lhs => rw [← Nat.mod_add_div (x % _) (2^i)]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

lemma slice_add (k w x y : ℕ)
    (h : ∀ j ≤ k, slice (w*j) w x + slice (w*j) w y < 2^w) :
    slice (w*k) w (x+y) = slice (w*k) w x + slice (w*k) w y := by
  suffices hh : ∀ n ≤ k+1, (x+y) % 2^(w*n) = x % 2^(w*n) + y % 2^(w*n) by
    have hu := hh (k+1) le_rfl
    rw [Nat.mul_succ, expand, expand, expand, hh k (by omega)] at hu
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(w*k) by positivity)
    rw [mul_add]
    omega
  intro n hn
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hl := Nat.mod_lt (x+y) (show 0 < 2^(w*n) by positivity)
    rw [ih (by omega)] at hl
    have ht := Nat.mul_le_mul_left (2^(w*n)) (h n (by omega))
    rw [Nat.mul_succ] at ht
    rw [Nat.mul_succ, Nat.add_mod, expand (w*n) w x, expand (w*n) w y]
    apply Nat.mod_eq_of_lt
    rw [pow_add]
    rw [mul_add] at ht
    omega

def grid (d k : ℕ) := ((1 <<< (d*k))-1)/((1<<<d)-1)

lemma grid_eq (d k : ℕ) (_hd : 0 < d) :
    grid d k * (2^d-1) = 2^(d*k)-1 := by
  have he : (2^d-1) ∣ 2^(d*k)-1 := by
    rw [pow_mul]
    exact Nat.sub_dvd_pow_sub_pow (2^d) 1 k |>.trans (by simp)
  simp only [grid, Nat.shiftLeft_eq, one_mul]
  exact Nat.div_mul_cancel he

lemma grid_succ (d k : ℕ) (hd : 0 < d) :
    grid d (k+1) = 1 + 2^d * grid d k := by
  have hd' := Nat.one_lt_two_pow hd.ne'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d-1 by omega)
  rw [grid_eq _ _ hd, add_mul, one_mul, mul_assoc, grid_eq _ _ hd, Nat.mul_succ,
    pow_add, Nat.mul_sub, mul_one]
  have hk := Nat.two_pow_pos (d*k)
  have he := Nat.mul_le_mul_left (2^d) hk
  change 2^d * 1 ≤ _ at he
  rw [mul_one] at he
  rw [mul_comm (2^(d*k))]
  omega

lemma slice_grid (d k i a : ℕ) (hd : 0 < d) (hi : i < k) (ha : a < 2^d) :
    slice (d*i) d (a * grid d k) = a := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [mul_zero, slice_first, grid_succ _ _ hd, mul_add, mul_one, mul_left_comm a (2^d),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [grid_succ _ _ hd, mul_add a, mul_one, mul_left_comm a (2^d), Nat.mul_succ,
        add_comm (d*i), slice_low _ _ _ _ _ ha]
      exact ih k (by omega)

lemma grid_bit (d k j : ℕ) (hd : 0 < d) (hj : j < d*k) :
    (grid d k).testBit j = true ↔ d ∣ j := by
  have h := slice_grid d k (j/d) 1 hd ((Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa [mul_comm] using hj)) (Nat.one_lt_two_pow hd.ne')
  rw [one_mul] at h
  have hr := congrArg (fun u : ℕ => u.testBit (j%d)) h
  change (slice _ _ _).testBit _ = (2^0 : ℕ).testBit (j%d) at hr
  rw [slice_test, Nat.testBit_two_pow, Nat.div_add_mod] at hr
  simp only [Nat.mod_lt j hd, decide_true, Bool.true_and] at hr
  rw [hr, decide_eq_true_eq, eq_comm, Nat.dvd_iff_mod_eq_zero]

def pop (x i n : ℕ) := ∑ j ∈ range n, if x.testBit (i+j) then 1 else 0

lemma pop_split (x i m n : ℕ) : pop x i (m+n) = pop x i m + pop x (i+m) n := by
  simp only [pop, Finset.sum_range_add, add_assoc]

lemma pop_bound (x i n : ℕ) : pop x i n ≤ n := by
  calc
    _ ≤ ∑ _j ∈ range n, 1 := Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

def stage (n w a : ℕ) : ℕ :=
  let m := ((1<<<n)-1)/((1<<<w)+1)
  (a &&& m) + ((a >>> w) &&& m)

lemma stage_mask (n w j : ℕ) (hw : 0 < w) (hn : 2*w ∣ n) (hj : (2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (((1<<<n)-1)/((1<<<w)+1)) = 2^w-1 := by
  obtain ⟨k, rfl⟩ := hn
  have hi : j < k := Nat.le_of_mul_le_mul_left hj (by positivity)
  have hw' := Nat.one_lt_two_pow hw.ne'
  have he : 2^(2*w)-1 = (2^w - 1) * (2^w + 1) := by
    rw [two_mul, pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
    omega
  have hh : ((1 <<< (2*w*k))-1)/((1<<<w)+1) = (2^w-1)*grid (2*w) k := by
    simp only [Nat.shiftLeft_eq, one_mul]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [mul_comm _ (grid _ _), mul_assoc (grid _ _), ← he, grid_eq _ _ (by positivity)]
  rw [hh]
  apply slice_grid _ _ _ _ (by positivity) hi
  rw [two_mul, pow_add]
  have hm := Nat.mul_le_mul_left (2^w) (Nat.one_le_of_lt hw')
  rw [mul_one] at hm
  omega

lemma stage_and (n w a j : ℕ) (hw : 0 < w) (hn : 2*w ∣ n) (hj : (2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (a &&& (((1<<<n)-1)/((1<<<w)+1))) =
      slice (2*w*j) w a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun z : ℕ => z.testBit i) (stage_mask n w j hw hn hj)
  change (slice _ _ _).testBit i = (2^w - 1 : ℕ).testBit i at hi
  rw [slice_test, Nat.testBit_two_pow_sub_one] at hi
  rw [slice_test, Nat.testBit_and, slice_test]
  rw [Bool.and_left_comm, hi, Bool.and_comm]

def PopRows (n w a x : ℕ) := ∀ j : ℕ, w*(j+1) ≤ n → slice (w*j) w a = pop x (w*j) w

lemma pop_start (n x : ℕ) : PopRows n 1 x x := by
  intro j _
  rw [pop, Finset.sum_range_one]
  simp [slice, ← Nat.shiftRight_eq_div_pow]
  have he : x.testBit j = decide ((x >>> j) % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_shiftRight, add_zero]
  simp only [he, decide_eq_true_eq]
  have hs : (x >>> j) % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> omega

lemma pop_stage (n w a x : ℕ) (hw : 0 < w) (hn : 2*w ∣ n) (ha : PopRows n w a x) :
    PopRows n (2*w) (stage n w a) x := by
  intro j hj
  let m : ℕ := ((1<<<n)-1)/((1<<<w)+1)
  have d (k : ℕ) (hk : k ≤ j) :
      slice (2*w*k) (2*w) (a &&& m) + slice (2*w*k) (2*w) ((a >>> w) &&& m) =
        pop x (2*w*k) (2*w) := by
    have h : 2*w*(k+1) ≤ n := le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)) hj
    have hs : slice (2*w*k) w (a >>> w) = slice (2*w*k+w) w a := by
      rw [slice, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, slice, pow_add, mul_comm (2^w)]
    rw [stage_and n w a k hw hn h, stage_and n w (a >>> w) k hw hn h, hs]
    have e : 2*w*k = w*(2*k) := by ring
    rw [e, ← Nat.mul_succ, ha (2*k) (by nlinarith), ha (2*k+1) (by nlinarith)]
    rw [Nat.mul_succ, ← pop_split, ← two_mul]
  rw [stage, slice_add]
  · exact d j le_rfl
  · intro k hk
    rw [d k hk]
    exact lt_of_le_of_lt (pop_bound _ _ _) (Nat.lt_two_pow_self)

def bulk (n a : ℕ) := stage n 16 (stage n 8 (stage n 4 (stage n 2 (stage n 1 a))))

lemma bulk_rows (n a : ℕ) (h : 32 ∣ n) : PopRows n 32 (bulk n a) a :=
  pop_stage n 16 _ _ (by decide) h
    (pop_stage n 8 _ _ (by decide) (dvd_trans (by decide) h)
      (pop_stage n 4 _ _ (by decide) (dvd_trans (by decide) h)
        (pop_stage n 2 _ _ (by decide) (dvd_trans (by decide) h)
          (pop_stage n 1 _ _ (by decide) (dvd_trans (by decide) h) (pop_start n a)))))

def kPref (n a : ℕ) :=
  let v := bulk n a
  ((v <<< n)-v)/((1<<<32)-1) % (1<<<n)

lemma shift_band (x n i w : ℕ) (h : i+w ≤ n) :
    slice i w (x * 2^n) = 0 := by
  rw [← slice_mod h, Nat.mul_mod_left]
  simp [slice]

lemma prefix_word (n a j : ℕ) (hn : 32 ∣ n) (hn' : n < 2^32) (hj : 32*(j+1) ≤ n) :
    slice (32*j) 32 (kPref n a) = pop a 0 (32*(j+1)) := by
  let v := bulk n a
  let r := ((v <<< n)-v)/((1<<<32)-1)
  have he : v + r * 2^32 = r + v * 2^n := by
    obtain ⟨k, rfl⟩ := hn
    have hh : r = v * grid 32 k := by
      simp only [r, Nat.shiftLeft_eq, one_mul]
      apply Nat.div_eq_of_eq_mul_left (by decide)
      rw [mul_assoc, grid_eq 32 k (by decide), Nat.mul_sub, mul_one]
    rw [hh]
    have hh' : v * grid 32 k * (2^32-1) = v * (2^(32*k)-1) := by
      rw [mul_assoc, grid_eq 32 k (by decide)]
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at hh'
    have h1 := Nat.mul_le_mul_left v (show 1 ≤ 2^(32*k) from Nat.one_le_two_pow)
    rw [mul_one] at h1
    omega
  change slice (32*j) 32 (r % (1<<<n)) = _
  rw [Nat.shiftLeft_eq, one_mul, slice_mod (by omega)]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 (r * 2^32) = pop a 0 (32*i) := by
      cases i with
      | zero => rw [mul_zero, shift_band _ _ _ _ (by decide)]; simp [pop]
      | succ i =>
        rw [mul_comm r (2^32), ← zero_add (2^32*r), Nat.mul_succ, add_comm _ 32,
          slice_low _ _ _ _ _ (by positivity)]
        rw [add_comm 32, ← Nat.mul_succ]
        exact ih i (by omega) (by omega)
    have step (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 v + slice (32*i) 32 (r * 2^32) = pop a 0 (32*(i+1)) := by
      rw [bulk_rows n a hn _ (by omega), prev i h, Nat.mul_succ, pop_split, zero_add, add_comm]
    have hcarry (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 v + slice (32*i) 32 (r * 2^32) < 2^32 := by
      rw [step i h]
      exact lt_of_le_of_lt (pop_bound _ _ _) (by omega)
    rw [← step j le_rfl, ← slice_add _ _ _ _ hcarry, he, ← slice_mod (n := n) (z := r + v * 2^n) (by omega),
      Nat.add_mul_mod_self_right, slice_mod (by omega)]

def snip (t i : ℕ) := ((t >>> (i/8192*8192)) % (1<<<8192)) >>> (i%8192)
def rr (a t i : ℕ) :=
  let k := i/32*32
  let br := (snip t k) % (1<<<32)
  let b := ((snip a k) % (1<<<32)) >>> (i%32)
  br - bulk 32 b

lemma snip_eq (a i : ℕ) (hi : 32 ∣ i) :
    snip a i % (1<<<32) = slice i 32 a := by
  have hd : 32 ∣ i % 8192 := (Nat.dvd_mod_iff (by decide : 32 ∣ 8192)).mpr hi
  have hm := Nat.mod_lt i (by decide : 0 < 8192)
  have hs : i%8192 + 32 ≤ 8192 := by omega
  simp only [snip, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
  change slice (i%8192) 32 ((a / 2^(i/8192*8192)) % 2^8192) = _
  rw [slice_mod hs, slice, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.div_add_mod' i 8192, slice]

lemma bulk_eq (x : ℕ) : bulk 32 x = pop x 0 32 := by
  have h := bulk_rows 32 x (by decide) 0 (by decide)
  rw [mul_zero, slice_first] at h
  have bound (y : ℕ) : stage 32 16 y < 2^32 := by
    dsimp only [stage]
    exact lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide)
  rwa [Nat.mod_eq_of_lt (show bulk 32 x < 2^32 from bound _)] at h

lemma rr_eq (a n i : ℕ) (hn : 32 ∣ n) (hn' : n < 2^32) (hi : i < n) :
    rr a (kPref n a) i = pop a 0 i := by
  have hk : 32 ∣ i/32*32 := dvd_mul_left _ _
  have hx : i/32*32 + i%32 = i := Nat.div_add_mod' i 32
  have hm : 32 * (i/32+1) ≤ n := by omega
  let b := slice (i/32*32) 32 a >>> (i%32)
  have eq : pop b 0 32 = pop a i (32-i%32) := by
    rw [pop, pop]
    refine Finset.sum_subset (s₁ := Finset.range (32-i%32)) (s₂ := Finset.range 32)
      (Finset.range_mono (Nat.sub_le _ _)) ?_ |>.symm.trans ?_
    · intro j hj hh
      simp only [Finset.mem_range] at hj hh
      simp only [b, Nat.testBit_shiftRight, slice_test, zero_add]
      simp [show ¬i%32+j < 32 by omega]
    · apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      simp only [b, Nat.testBit_shiftRight, slice_test, zero_add]
      rw [decide_eq_true (by omega : i%32+j < 32), Bool.true_and,
        ← add_assoc, hx]
  dsimp only [rr]
  rw [snip_eq _ _ hk, snip_eq _ _ hk, bulk_eq b, eq, mul_comm (i/32),
    prefix_word _ _ _ hn hn' hm]
  rw [show 32*(i/32+1) = i+(32-i%32) by omega, pop_split, zero_add,
    Nat.add_sub_cancel]

/- A proper factor smaller than the square root marks a multiple, starting
at the first multiple strictly beyond its square. The same convention
allows a segmented Eratosthenes computation later. -/
def fromQ (q n i : ℕ) := if i < n then grid q ((n-1-i)/q+1) <<< i else 0
def firstD (b q : ℕ) := (q-b%q)%q
def marks (b n q : ℕ) := fromQ q n (if b ≤ q*q+q then q*q+q-b else firstD b q)
def forbid (b n q : ℕ) := fromQ q n (firstD b q)

lemma fromQ_bit (q n i j : ℕ) (hq : 0 < q) (hj : j < n) :
    (fromQ q n i).testBit j = true ↔ i ≤ j ∧ q ∣ j-i := by
  by_cases h : i < n
  · have hh : j-i < q*((n-1-i)/q+1) := by
      have hh := Nat.mod_lt (n-1-i) hq
      have he := Nat.div_add_mod (n-1-i) q
      rw [Nat.mul_succ]
      omega
    rw [fromQ, if_pos h, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      grid_bit _ _ _ hq hh]
  · have hi : ¬ i ≤ j := by omega
    simp [fromQ, h, hi]

lemma firstD_dvd (b q : ℕ) (hq : 0 < q) : q ∣ b + firstD b q := by
  have hb := Nat.mod_lt b hq
  rw [firstD, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
  by_cases h : b%q = 0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega : q-b%q < q), Nat.add_sub_of_le hb.le, Nat.mod_self]

lemma at_first (b q i j : ℕ) (hq : q ∣ b + i) :
    i ≤ j ∧ q ∣ j-i ↔ i ≤ j ∧ q ∣ b+j := by
  refine and_congr_right (fun h => ?_)
  rw [Nat.dvd_add_iff_right hq, add_assoc, Nat.add_sub_of_le h]

lemma forbid_bit (b n q j : ℕ) (hq : 0 < q) (hj : j < n) :
    (forbid b n q).testBit j = true ↔ q ∣ b + j := by
  rw [forbid, fromQ_bit _ _ _ _ hq hj, at_first _ _ _ _ (firstD_dvd b q hq)]
  refine and_iff_right_of_imp ?_
  intro hd
  by_contra! h
  have hu := Nat.dvd_sub (firstD_dvd b q hq) hd
  have he := Nat.le_of_dvd (show 0 < b+firstD b q-(b+j) by omega) hu
  have hm : firstD b q < q := Nat.mod_lt _ hq
  omega

lemma marks_bit (b n q j : ℕ) (hq : 0 < q) (hj : j < n) :
    (marks b n q).testBit j = true ↔ q*q < b+j ∧ q ∣ b+j := by
  rw [marks]
  split
  · rename_i h
    have hh : q ∣ b+(q*q+q-b) := by
      rw [Nat.add_sub_of_le h]
      exact Nat.dvd_add (dvd_mul_right _ _) (dvd_refl _)
    rw [fromQ_bit _ _ _ _ hq hj, at_first _ _ _ _ hh]
    refine and_congr_left (fun hd => ?_)
    constructor
    · omega
    · intro he
      have hq' := Nat.le_of_dvd (show 0 < b+j-q*q by omega) (Nat.dvd_sub hd (dvd_mul_right q q))
      omega
  · rename_i h
    exact (forbid_bit b n q j hq hj).trans (and_iff_right (by omega : q*q < b+j)).symm

def step (b n p : ℕ) (wv : ℕ × ℕ) (q : ℕ) :=
  let (w,v) := wv
  if q ≤ p then (w, v ||| forbid b n q) else
  let z := marks b n q
  (w ||| z, v ||| (w &&& z) ||| (if q*q*q < b+n then forbid b n (q*q) else 0))

def live (b n p : ℕ) (rs : List ℕ) :=
  rs.takeWhile fun q => decide (q*q < b+n ∨ q ≤ p)

def sieve (b n p : ℕ) (rs : List ℕ) : ℕ :=
  let (w,v) := (live b n p rs).foldl (step b n p) (0,0)
  w ^^^ (w &&& v)

def hit (p m q : ℕ) := p < q ∧ q*q < m ∧ q ∣ m
def barred (p m u q : ℕ) := (q ≤ p ∧ q ∣ m) ∨ (p < q ∧ q*q*q < u ∧ q*q ∣ m)
def reject (p m u : ℕ) (rs : List ℕ) :=
  (∃ q ∈ rs, barred p m u q) ∨ (∃ q ∈ rs, ∃ r ∈ rs, q ≠ r ∧ hit p m q ∧ hit p m r)

lemma step_bit (b n p w v q j : ℕ) (hq : 0 < q) (hj : j < n) :
    ((step b n p (w,v) q).1.testBit j = true ↔ w.testBit j = true ∨ hit p (b+j) q) ∧
    ((step b n p (w,v) q).2.testBit j = true ↔ v.testBit j = true ∨
       (w.testBit j = true ∧ hit p (b+j) q) ∨ barred p (b+j) (b+n) q) := by
  by_cases h : q ≤ p
  · simp [step, h, Nat.testBit_or, forbid_bit b n q j hq hj, hit, barred, not_lt.mpr h]
  · have hp : p < q := by omega
    by_cases he : q*q*q < b+n
    · simp [step, h, he, Nat.testBit_or, Nat.testBit_and, marks_bit b n q j hq hj,
        forbid_bit b n (q*q) j (by positivity) hj, hit, barred, hp, or_assoc]
    · simp [step, h, he, Nat.testBit_or, Nat.testBit_and, marks_bit b n q j hq hj, hit, barred, hp]

lemma reject_append (p m u q : ℕ) (rs : List ℕ) (hq : q ∉ rs) :
    reject p m u (rs ++ [q]) ↔ reject p m u rs ∨
    ((∃ r ∈ rs, hit p m r) ∧ hit p m q) ∨ barred p m u q := by
  simp only [reject, List.mem_append, List.mem_singleton]
  grind

lemma accum_bit (b n p j : ℕ) (hj : j < n) (rs : List ℕ)
    (hu : rs.Nodup) (hs : ∀ q ∈ rs, 0 < q) :
    ((rs.foldl (step b n p) (0,0)).1.testBit j = true ↔ ∃ q ∈ rs, hit p (b+j) q) ∧
    ((rs.foldl (step b n p) (0,0)).2.testBit j = true ↔ reject p (b+j) (b+n) rs) := by
  induction rs using List.reverseRecOn with
  | nil => simp [reject]
  | append_singleton rs q ih =>
    have hu' := List.nodup_append.mp hu
    have hq : q ∉ rs := fun h => hu'.2.2 q h q (by simp) rfl
    have hs' := hs q (by simp)
    specialize ih hu'.1 (fun r hr => hs r (by simp [hr]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, reject_append _ _ _ _ _ hq]
    cases h : rs.foldl (step b n p) (0,0) with
    | mk w v =>
      rw [h] at ih
      dsimp only at ih
      rw [(step_bit b n p w v q j hs' hj).1, (step_bit b n p w v q j hs' hj).2, ih.1, ih.2]
      simp only [List.mem_append, List.mem_singleton]
      grind

lemma mem_live {b n p q : ℕ} {rs : List ℕ} (h : rs.Pairwise (· < ·))
    (hm : q ∈ rs) (hq : q*q < b+n) : q ∈ live b n p rs := by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
    have le : r ≤ q := by
      rcases List.mem_cons.mp hm with e | e
      · exact le_of_eq e.symm
      · exact (hl q e).le
    have he : decide (r*r < b+n ∨ r ≤ p) = true :=
      decide_eq_true <| Or.inl <| lt_of_le_of_lt (Nat.mul_le_mul le le) hq
    unfold live at *
    rw [List.takeWhile_cons, if_pos he, List.mem_cons]
    exact (List.mem_cons.mp hm).imp_right (ih hr)

def PairAt (p m : ℕ) := ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ m = q*r

lemma hit_sufficient (m p u : ℕ) (rs : List ℕ) (hu : m < u)
    (hP : ∀ q ∈ rs, q.Prime)
    (hR : ∀ q : ℕ, q.Prime → q*q < m → q ∈ rs)
    (hs : ∃ q ∈ rs, hit p m q) (hb : ¬reject p m u rs) : PairAt p m := by
  obtain ⟨q,hq,hh⟩ := hs
  have pq := hP q hq
  have he (r : ℕ) (hr : r.Prime) (hr2 : r*r < m) (hd : r ∣ m) : q = r := by
    have hmem := hR r hr hr2
    have hl : p < r := by
      by_contra! h
      exact hb (.inl ⟨r,hmem,.inl ⟨h,hd⟩⟩)
    by_contra h
    exact hb (.inr ⟨q,hq,r,hmem,h,hh,hl,hr2,hd⟩)
  obtain ⟨hp,hq2,hd⟩ := hh
  obtain ⟨r,rfl⟩ := hd
  have hqr := (Nat.mul_lt_mul_left pq.pos).mp hq2
  refine ⟨q,r,pq,?_,hp,hqr,rfl⟩
  by_contra hn
  have h1 := pq.one_lt
  have hr : r ≠ 1 := by omega
  have h2 := Nat.minFac_sq_le_self (show 0 < r by omega) hn
  rw [sq] at h2
  have hm : r < q*r := by nlinarith
  have eq := he r.minFac (Nat.minFac_prime hr) (lt_of_le_of_lt h2 hm)
    (dvd_mul_of_dvd_right (Nat.minFac_dvd r) q)
  rw [← eq] at h2
  have h3 : q*q*q < u := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q h2) hu
  have h4 : q ∣ r := by rw [eq]; exact Nat.minFac_dvd r
  exact hb (.inl ⟨q,hq,.inr ⟨hp,h3,mul_dvd_mul_left q h4⟩⟩)

lemma hit_necessary (m p u : ℕ) (rs : List ℕ)
    (hP : ∀ q ∈ rs, q.Prime)
    (hR : ∀ q : ℕ, q.Prime → q*q < m → q ∈ rs)
    (h : PairAt p m) :
    (∃ q ∈ rs, hit p m q) ∧ ¬reject p m u rs := by
  obtain ⟨q,r,pq,pr,hp,hqr,rfl⟩ := h
  have hq := (Nat.mul_lt_mul_left pq.pos).mpr hqr
  have hd {a : ℕ} (ha : a ∈ rs) (hd : a ∣ q*r) : a = q ∨ a = r := by
    have pp := hP a ha
    rcases pp.dvd_mul.mp hd with h1 | h1
    · exact .inl ((Nat.dvd_prime pq).mp h1 |>.resolve_left pp.ne_one)
    · exact .inr ((Nat.dvd_prime pr).mp h1 |>.resolve_left pp.ne_one)
  have he {a : ℕ} (ha : a ∈ rs) (hh : hit p (q*r) a) : a = q := by
    rcases hd ha hh.2.2 with e | rfl
    · exact e
    · have hlt := hh.2.1
      nlinarith
  refine ⟨⟨q,hR q pq hq,hp,hq,dvd_mul_right _ _⟩,?_⟩
  rintro (⟨a,ha,(⟨h1,h2⟩ | ⟨-, -, h2⟩)⟩ | ⟨a,ha,b,hb,hne,h1,h2⟩)
  · rcases hd ha h2 with rfl | rfl <;> omega
  · rcases hd ha (dvd_trans (dvd_mul_right a a) h2) with e | e
    · rw [e] at h2
      have h := Nat.dvd_of_mul_dvd_mul_left pq.pos h2
      exact hqr.ne ((Nat.dvd_prime pr).mp h |>.resolve_left pq.ne_one)
    · rw [e, mul_comm q r] at h2
      have h := Nat.dvd_of_mul_dvd_mul_left pr.pos h2
      exact hqr.ne' ((Nat.dvd_prime pq).mp h |>.resolve_left pr.ne_one)
  · exact hne ((he ha h1).trans (he hb h2).symm)

lemma sieve_bit (b n p j : ℕ) (rs : List ℕ) (hj : j < n)
    (hu : rs.Pairwise (· < ·)) (hP : ∀ q ∈ rs, q.Prime)
    (hR : ∀ q : ℕ, q.Prime → q*q < b+n → q ∈ rs) :
    (sieve b n p rs).testBit j = true ↔ PairAt p (b+j) := by
  let s := live b n p rs
  have hsub : s.Sublist rs := List.takeWhile_sublist _
  have hs : ∀ q ∈ s, q.Prime := fun q h => hP q (hsub.subset h)
  have ht : ∀ q : ℕ, q.Prime → q*q < b+j → q ∈ s := by
    intro q hp hq
    have hl : q*q < b+n := by omega
    exact mem_live hu (hR q hp hl) hl
  have ha := accum_bit b n p j hj s (hu.nodup.sublist hsub) (fun q h => (hs q h).pos)
  have e : (sieve b n p rs).testBit j = true ↔
      (∃ q ∈ s, hit p (b+j) q) ∧ ¬reject p (b+j) (b+n) s := by
    rw [← ha.1, ← ha.2]
    unfold sieve
    change (match s.foldl (step b n p) (0,0) with | (w,v) => w ^^^ (w &&& v)).testBit j = true ↔ _
    cases s.foldl (step b n p) (0,0) with
    | mk w v =>
      simp only [Nat.testBit_xor, Nat.testBit_and]
      cases w.testBit j <;> cases v.testBit j <;> decide
  exact e.trans ⟨fun h => hit_sufficient _ _ _ _ (by omega) hs ht h.1 h.2, hit_necessary _ _ _ _ hs ht⟩

open OMA.S_oeis_a395513

lemma sig_three {p q r : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hpq : p < q) (hqr : q < r) : sig (p*(q*r)) = 1 ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
  have hpr := hpq.trans hqr
  have hr : r ≠ 0 := pr.ne_zero
  have hq : q ≠ 0 := pq.ne_zero
  have he : (p*(q*r)).primeFactors = {p,q,r} := by
    rw [Nat.primeFactors_mul pp.ne_zero (mul_ne_zero hq hr), Nat.primeFactors_mul hq hr,
      pp.primeFactors, pq.primeFactors, pr.primeFactors]
    ext
    simp [or_comm, or_left_comm, or_assoc]
  have hf : (p*(q*r)).factorization = Finsupp.single p 1 +
      (Finsupp.single q 1 + Finsupp.single r 1) := by
    rw [Nat.factorization_mul pp.ne_zero (mul_ne_zero hq hr), Nat.factorization_mul hq hr,
      pp.factorization, pq.factorization, pr.factorization]
  simp [sig, he, hf, Finset.insert_val_of_notMem (show q ∉ ({r} : Finset ℕ) by simp [hqr.ne]),
    Finset.insert_val_of_notMem (show p ∉ ({q,r} : Finset ℕ) by simp [hpq.ne,hpr.ne]),
    Multiset.map_cons, Finsupp.single_apply, hpq.ne, hpq.ne', hqr.ne, hqr.ne', hpr.ne, hpr.ne']

lemma sig_30 : sig 30 = 1 ::ₘ 1 ::ₘ 1 ::ₘ 0 :=
  sig_three (p := 2) (q := 3) (r := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide)

lemma triple_factor {x : ℕ} (hx : 0 < x) (hs : sig x = sig 30) :
    ∃ p m : ℕ, p.Prime ∧ PairAt p m ∧ x = p*m := by
  have hc : x.primeFactors.card = 3 := by
    have h := congrArg Multiset.card (hs.trans sig_30)
    rw [sig, Multiset.card_map] at h
    exact h
  have he (p : ℕ) (hp : p ∈ x.primeFactors) : x.factorization p = 1 := by
    have hm : x.factorization p ∈ sig x := Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    simpa [hs,sig_30] using hm
  let s := x.primeFactors
  have hne : s.Nonempty := Finset.card_pos.mp (by change 0 < x.primeFactors.card; omega)
  let p := s.min' hne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hs2 : (s.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hc]
  obtain ⟨q,r,hqr,hset⟩ := Finset.card_eq_two.mp hs2
  have ht (a : ℕ) (ha : a ∈ s.erase p) : p < a ∧ a ∈ s := by
    obtain ⟨hne',hb⟩ := Finset.mem_erase.mp ha
    exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ hb) hne'.symm,hb⟩
  have ⟨hpq,hq⟩ := ht q (by simp [hset])
  have ⟨hpr,hr⟩ := ht r (by simp [hset])
  have hset' : x.primeFactors = {p,q,r} := by
    rw [← hset]
    exact (Finset.insert_erase hp).symm
  have hprod : x = p*(q*r) := by
    calc
      x = x.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hx.ne').symm
      _ = ∏ a ∈ x.primeFactors, a ^ x.factorization a := Nat.prod_factorization_eq_prod_primeFactors _
      _ = p*(q*r) := by
        simp [hset', Finset.prod_insert, hpq.ne,hpr.ne,hqr,he p hp,he q hq,he r hr]
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have pr := Nat.prime_of_mem_primeFactors hr
  rcases lt_or_gt_of_ne hqr with h | h
  · exact ⟨p,q*r,pp,⟨q,r,pq,pr,hpq,h,rfl⟩,hprod⟩
  · exact ⟨p,q*r,pp,⟨r,q,pr,pq,hpr,h,mul_comm _ _⟩,hprod⟩

lemma min_factor (p m : ℕ) (hp : p.Prime) (hm : PairAt p m) : (p*m).minFac = p := by
  obtain ⟨q,r,pq,pr,hpq,hqr,rfl⟩ := hm
  have hd := Nat.minFac_dvd (p*(q*r))
  have hl := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p (q*r))
  have hh := hp.one_lt
  have hu : p*(q*r) ≠ 1 := by
    have he := Nat.le_mul_of_pos_right p (Nat.mul_pos pq.pos pr.pos)
    omega
  have pp := Nat.minFac_prime hu
  rw [pp.dvd_mul, pp.dvd_mul, Nat.dvd_prime hp, Nat.dvd_prime pq, Nat.dvd_prime pr] at hd
  have he := pp.ne_one
  omega

lemma pair_cube (p m : ℕ) (hm : PairAt p m) : p*p*p ≤ p*m := by
  obtain ⟨q,r,-,-,h,k,rfl⟩ := hm
  rw [mul_assoc]
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul h.le (h.trans k).le)

def selected (x : ℕ) := (Icc 1 x).filter (fun m => sig m = sig 30)
lemma qmono : Monotone (Q 30) := by
  intro x y h
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hm
  obtain ⟨h0,h1⟩ := Finset.mem_Icc.mp hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0,h1.trans h⟩,hu⟩

noncomputable def localPair (lo x p : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (lo/p) (x/p)).filter (PairAt p)

lemma mem_localPair (lo x p m : ℕ) :
    m ∈ localPair lo x p ↔ (lo / p < m ∧ m ≤ x / p) ∧ PairAt p m := by
  simp [localPair]

lemma diff_count (lo x : ℕ) (ps : Finset ℕ) (hl : lo ≤ x)
    (hp : ∀ p ∈ ps, Nat.Prime p) (ht : ∀ p : ℕ, Nat.Prime p → p*p*p ≤ x → p ∈ ps) :
    (∑ p ∈ ps, (localPair lo x p).card) = Q 30 x - Q 30 lo := by
  have hsub : selected lo ⊆ selected x := by
    intro m hm
    simp only [selected, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1, hm.1.2.trans hl⟩,hm.2⟩
  change _ = (selected x).card - (selected lo).card
  rw [← Finset.card_sdiff_of_subset hsub, ← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_
  · rintro ⟨p,m⟩ h
    obtain ⟨hp',hm⟩ := Finset.mem_sigma.mp h
    have H := hp p hp'
    obtain ⟨⟨h1,h2⟩,⟨q,r,hq,hr,hlt,hlt',rfl⟩⟩ := (mem_localPair lo x p m).mp hm
    rw [Nat.div_lt_iff_lt_mul H.pos, mul_comm _ p] at h1
    rw [Nat.le_div_iff_mul_le H.pos, mul_comm _ p] at h2
    simp only [selected, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨by omega,h2⟩,(sig_three H hq hr hlt hlt').trans sig_30.symm⟩, fun h => h1.not_ge h.1.2⟩
  · rintro ⟨p,m⟩ h ⟨q,r⟩ h' e
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp h
    obtain ⟨h3,h4⟩ := Finset.mem_sigma.mp h'
    have hpp := hp p h1
    have hpq := hp q h3
    have ep := min_factor p m hpp ((mem_localPair _ _ _ _).mp h2).2
    have eq := min_factor q r hpq ((mem_localPair _ _ _ _).mp h4).2
    change p*m = q*r at e
    have hpqe : p = q := ep.symm.trans ((congrArg Nat.minFac e).trans eq)
    subst q
    exact congrArg (Sigma.mk p) (Nat.eq_of_mul_eq_mul_left hpp.pos e)
  · intro y hy
    simp only [selected, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨⟨hy0,hy1⟩,hsy⟩,hy2⟩ := hy
    have hy3 : lo < y := lt_of_not_ge (fun h => hy2 ⟨⟨hy0,h⟩,hsy⟩)
    obtain ⟨p,m,pp,hm,rfl⟩ := triple_factor hy0 hsy
    refine ⟨⟨p,m⟩, Finset.mem_sigma.mpr ⟨ht p pp ((pair_cube p m hm).trans hy1),?_⟩,rfl⟩
    rw [mem_localPair, Nat.div_lt_iff_lt_mul pp.pos, Nat.le_div_iff_mul_le pp.pos, mul_comm m p]
    exact ⟨⟨hy3,hy1⟩,hm⟩

def col (lo hi p : ℕ) (rs : List ℕ) (x : ℕ) : ℕ :=
  let b := lo/p+1
  let n := hi/p+1-b
  let a := sieve b n p rs
  let t := kPref ((n/32+1)*32) a
  rr a t (x/p+1-b)

lemma col_count (lo hi p x : ℕ) (rs : List ℕ)
    (hl : lo ≤ x) (hh : x ≤ hi) (hcap : hi ≤ 2^25)
    (hu : rs.Pairwise (· < ·)) (hP : ∀ q ∈ rs, q.Prime)
    (hR : ∀ q : ℕ, q.Prime → q*q ≤ hi/p → q ∈ rs) :
    col lo hi p rs x = (localPair lo x p).card := by
  let b := lo/p+1
  let n := hi/p+1-b
  let i := x/p+1-b
  let a := sieve b n p rs
  have he : b+n = hi/p+1 := by
    unfold b n
    have hh' := Nat.div_le_div_right (c := p) (hl.trans hh)
    omega
  have hi' : i ≤ n := Nat.sub_le_sub_right
    (Nat.succ_le_succ (Nat.div_le_div_right hh)) _
  have hn : n ≤ hi := by
    unfold n b
    rw [Nat.succ_sub_succ_eq_sub]
    exact le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  let k := (n/32+1)*32
  have hk : 32 ∣ k := dvd_mul_left _ _
  have hk' : k < 2^32 := by unfold k; omega
  have hk'' : i < k := by unfold k; omega
  have hbit (j : ℕ) (hj : j < i) :
      a.testBit j = true ↔ PairAt p (b+j) :=
    sieve_bit b n p j rs (hj.trans_le hi') hu hP (by rw [he]; exact fun q hp h => hR q hp (Nat.le_of_lt_succ h))
  change rr a (kPref k a) i = _
  rw [rr_eq a k i hk hk' hk'', pop]
  simp only [zero_add]
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun j _ => b+j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    have h3 := Finset.mem_range.mp h1
    rw [mem_localPair]
    refine ⟨?_,(hbit j h3).mp h2⟩
    unfold i b at *
    omega
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  · intro m hm
    obtain ⟨⟨hl',hu'⟩,hm'⟩ := (mem_localPair _ _ _ _).mp hm
    have hj : m-b < i := by unfold i b; omega
    have he' : b+(m-b) = m := Nat.add_sub_of_le hl'
    exact ⟨m-b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
      (hbit _ hj).mpr (he'.symm ▸ hm')⟩,he'⟩

/- Store one count per endpoint in a string of 26-bit digits. All partial
sums are nonnegative and no aggregate digit exceeds its endpoint. -/
def spool (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x + (spool f xs * 2^26)

lemma spool_sum (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (xs : List ℕ) :
    ∑ p ∈ s, spool (f p) xs = spool (fun x => ∑ p ∈ s, f p x) xs := by
  induction xs with
  | nil => simp [spool]
  | cons x xs ih =>
    simp only [spool, Finset.sum_add_distrib, ← Finset.sum_mul, ih]

def smallPs (hi : ℕ) (rs : List ℕ) := rs.takeWhile fun p => decide (p*p*p ≤ hi)

lemma mem_smallPs {hi p : ℕ} {rs : List ℕ} (h : rs.Pairwise (· < ·))
    (hm : p ∈ rs) (hp : p*p*p ≤ hi) : p ∈ smallPs hi rs := by
  induction rs with
  | nil => simp at hm
  | cons r rs ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
    have le : r ≤ p := by
      rcases List.mem_cons.mp hm with e | e
      · exact le_of_eq e.symm
      · exact (hl p e).le
    have he : decide (r*r*r ≤ hi) = true :=
      decide_eq_true <| le_trans (Nat.mul_le_mul (Nat.mul_le_mul le le) le) hp
    unfold smallPs at *
    rw [List.takeWhile_cons, if_pos he, List.mem_cons]
    exact (List.mem_cons.mp hm).imp_right (ih hr)

structure Table (rs : List ℕ) : Prop where
  sorted : rs.Pairwise (· < ·)
  primes : ∀ q ∈ rs, q.Prime
  full : ∀ q : ℕ, q.Prime → q*q ≤ 2^24 → q ∈ rs

def counts (lo hi : ℕ) (rs : List ℕ) (xs : List ℕ) :=
  ((smallPs hi rs).map fun p => spool (col lo hi p rs) xs).sum

lemma counts_spec (lo hi : ℕ) (rs : List ℕ) (xs : List ℕ) (hr : Table rs)
    (hcap : hi ≤ 2^25) (hx : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    counts lo hi rs xs = spool (fun x => Q 30 x - Q 30 lo) xs := by
  let ps := smallPs hi rs
  have hs : ps.Sublist rs := List.takeWhile_sublist _
  have hp : ∀ p ∈ ps.toFinset, Nat.Prime p :=
    fun p h => hr.primes p (hs.subset (List.mem_toFinset.mp h))
  have ht (p : ℕ) (pp : p.Prime) : hi/p ≤ 2^24 := by
    have h : hi/p ≤ hi/2 := Nat.div_le_div_left pp.two_le (by decide)
    omega
  have hmem (x : ℕ) (h : x ≤ hi) (p : ℕ) (pp : p.Prime) (hc : p*p*p ≤ x) :
      p ∈ ps.toFinset := by
    have hc' := hc.trans h
    have he : p*p ≤ hi/p := (Nat.le_div_iff_mul_le pp.pos).mpr hc'
    exact List.mem_toFinset.mpr <| mem_smallPs hr.sorted (hr.full p pp (he.trans (ht p pp))) hc'
  change (ps.map fun p => spool (col lo hi p rs) xs).sum = _
  rw [← List.sum_toFinset _ (hr.sorted.nodup.sublist hs),
    spool_sum _ (fun p => col lo hi p rs)]
  have he (x : ℕ) (hl : lo ≤ x) (hh : x ≤ hi) :
      (∑ p ∈ ps.toFinset, col lo hi p rs x) = Q 30 x - Q 30 lo := by
    rw [← diff_count lo x ps.toFinset hl hp (hmem x hh)]
    exact Finset.sum_congr rfl fun p h =>
      col_count lo hi p x rs hl hh hcap hr.sorted hr.primes
        (fun q hq h2 => hr.full q hq (h2.trans (ht p (hp p h))))
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx' := hx x (by simp)
    rw [spool, spool, he x hx'.1 hx'.2, ih (fun y hy => hx y (by simp [hy]))]

def X : ℕ := 7109105
def C : ℕ := 1484160
def Under (x : ℕ) := Q 30 x * X ≤ C*x ∧ (x < X → Q 30 x * X < C*x)
def Through (x c : ℕ) := Q 30 x = c ∧ ∀ j : ℕ, 1 ≤ j → j ≤ x → Under j

def okay (y c : ℕ) : Bool :=
  decide (c*X ≤ C*(y+1) ∧ (y+1 < X → c*X < C*(y+1)))

def walk (lo c : ℕ) : ℕ → List ℕ → ℕ → Bool
  | x, [], v => decide (lo ≤ x) && okay lo (c + v % (1<<<26))
  | x, y :: ys, v => decide (y ≤ x) && okay y (c + v % (1<<<26)) &&
      walk lo c y ys (v >>> 26)

def shape (lo : ℕ) : ℕ → List ℕ → Bool
  | x, [] => decide (lo ≤ x)
  | x, y :: ys => decide (y ≤ x) && shape lo y ys

lemma shape_spec (lo x : ℕ) (xs : List ℕ) (h : shape lo x xs = true) :
    ∀ z ∈ x::xs, lo ≤ z ∧ z ≤ x := by
  induction xs generalizing x with
  | nil => simp_all [shape]
  | cons y ys ih =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := ih y h.2
    have h0 := ht y (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨h0.1.trans h.1,le_rfl⟩
    · exact ⟨(ht z hm).1,(ht z hm).2.trans h.1⟩

lemma ok_covers {x y : ℕ} (h : okay y (Q 30 x) = true) (j : ℕ) (hl : y < j)
    (hu : j ≤ x) : Under j := by
  have hh := Nat.mul_le_mul_right X (qmono hu)
  have hh' := Nat.mul_le_mul_left C hl
  simp only [okay, decide_eq_true_eq] at h
  exact ⟨hh.trans (h.1.trans hh'), fun e =>
    lt_of_le_of_lt hh (lt_of_lt_of_le (h.2 (by omega)) hh')⟩

lemma q_lt {x : ℕ} (h : x ≤ 2^25) : Q 30 x < 2^26 := by
  have hc : Q 30 x ≤ (Icc 1 x).card := Finset.card_filter_le _ _
  rw [Nat.card_Icc] at hc
  omega

lemma spool_head (lo x : ℕ) (xs : List ℕ) (hh : x ≤ 2^25) :
    spool (fun z => Q 30 z - Q 30 lo) (x::xs) % (1<<<26) = Q 30 x - Q 30 lo ∧
    spool (fun z => Q 30 z - Q 30 lo) (x::xs) >>> 26 = spool (fun z => Q 30 z - Q 30 lo) xs := by
  have h : Q 30 x - Q 30 lo < 2^26 := lt_of_le_of_lt (Nat.sub_le _ _) (q_lt hh)
  simp only [spool, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
    Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (show 0 < 2^26 by decide),
    Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, zero_add, and_self]

lemma walk_spec (lo x : ℕ) (xs : List ℕ) (hh : x ≤ 2^25)
    (hs : shape lo x xs = true)
    (h : walk lo (Q 30 lo) x xs (spool (fun z => Q 30 z-Q 30 lo) (x::xs)) = true) :
    ∀ j : ℕ, lo < j → j ≤ x → Under j := by
  induction xs generalizing x with
  | nil =>
    have hm := (shape_spec _ _ _ hs x (by simp)).1
    rw [walk, (spool_head lo x [] hh).1, Nat.add_sub_of_le (qmono hm)] at h
    exact ok_covers (Bool.and_eq_true _ _ |>.mp h).2
  | cons y ys ih =>
    have hm := (shape_spec _ _ _ hs x (by simp)).1
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [walk, (spool_head lo x (y::ys) hh).1, (spool_head lo x (y::ys) hh).2,
      Nat.add_sub_of_le (qmono hm)] at h
    simp only [Bool.and_eq_true] at h
    intro j hl hu
    rcases le_or_gt j y with e | e
    · exact ih y (hs.1.trans hh) hs.2 h.2 j hl e
    · exact ok_covers h.1.2 j e hu

def verify (rs : List ℕ) (lo hi c d : ℕ) (xs : List ℕ) : Bool :=
  let v := counts lo hi rs (hi::xs)
  decide (hi ≤ 2^25) && shape lo hi xs && (c + v % (1<<<26) == d) && walk lo c hi xs v

lemma next_segment (rs : List ℕ) (hR : Table rs) (lo hi c d : ℕ) (xs : List ℕ)
    (h : Through lo c) (hv : verify rs lo hi c d xs = true) : Through hi d := by
  obtain ⟨rfl,ht⟩ := h
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨hh,hs⟩,hd⟩,hw⟩ := hv
  have he := counts_spec lo hi rs (hi::xs) hR hh (shape_spec _ _ _ hs)
  have hm := (shape_spec _ _ _ hs hi (by simp)).1
  rw [he, (spool_head lo hi xs hh).1, Nat.add_sub_of_le (qmono hm)] at hd
  rw [he] at hw
  refine ⟨hd,?_⟩
  intro j hj hu
  rcases le_or_gt j lo with h' | h'
  · exact ht j hj h'
  · exact walk_spec lo hi xs hh hs hw j h' hu

lemma start_segment : Through 0 0 := by
  refine ⟨by simp [Q], ?_⟩
  omega

private def rs : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093]
private def tiny : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
private theorem tiny_eq : tiny = (List.range 65).filter (fun q => decide q.Prime) := by
  decide +kernel

private def short (n : ℕ) :=
  decide (2 ≤ n) && tiny.all (fun q => decide (n ≤ q) || n % q != 0)

private theorem short_iff (n : ℕ) (hn : n < 4097) : short n = true ↔ n.Prime := by
  simp only [short, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨h,h'⟩
    by_contra he
    have hk := Nat.minFac_sq_le_self (by omega : 0 < n) he
    have pp := Nat.minFac_prime (by omega : n ≠ 1)
    have hl : n.minFac < 65 := by by_contra! e; nlinarith
    have hm : n.minFac ∈ tiny := by
      rw [tiny_eq]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hl,decide_eq_true pp⟩
    rcases h' n.minFac hm with h1 | h2
    · nlinarith [pp.two_le]
    · exact h2 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro pp
    refine ⟨pp.two_le,fun q h => ?_⟩
    rw [tiny_eq] at h
    have pq := of_decide_eq_true (List.mem_filter.mp h).2
    by_cases hq : n ≤ q
    · exact .inl hq
    · refine .inr (fun hd => ?_)
      exact hq (((Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero hd) |>.resolve_left pq.ne_one).symm.le)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rs_eq : (List.range 4097).filter short = rs := by
  decide +kernel

private theorem table_ok : Table rs := by
  rw [← rs_eq]
  refine ⟨List.pairwise_lt_range.filter _, ?_, ?_⟩
  · intro q h
    obtain ⟨h1,h2⟩ := List.mem_filter.mp h
    exact (short_iff q (List.mem_range.mp h1)).mp h2
  · intro q hp hq
    have h : q < 4097 := by by_contra! h; nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h,(short_iff q h).mpr hp⟩

private structure Passed (x : Bool) : Type where
  ok : x = true

private def win0 : List ℕ := [451130,443274,435615,427956,420124,412254,404504,396922,389416,381924,374481,367023,359838,352796,345846,338953,332137,325172,318203,310994,303737,296490,289339,282278,275342,268526,261844,255148,248628,242076,235628,229253,223002,216775,210519,204403,198118,192006,185837,179835,173842,167874,162050,156407,150889,145443,140102,134909,129645,124434,119294,114083,109020,104182,99430,94875,90497,86023,81544,77305,73123,69038,64980,61125,57522,53983,50428,47042,43713,40585,37548,34650,31872,29070,26536,24050,21799,19600,17473,15553,13742,12032,10423,9009,7668,6442,5359,4363,3506,2730,2093,1532,1077,723,450,258,124,43,9]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked0 : Passed (verify rs 0 459105 0 94182 win0) := ⟨by decide +kernel⟩

private theorem seg0 : Through 459105 94182 :=
  next_segment rs table_ok 0 459105 0 94182 win0 start_segment checked0.ok

private def win1 : List ℕ := [1751003,1742960,1734856,1726789,1718924,1711145,1703515,1695808,1687880,1679953,1672131,1664199,1656290,1648257,1640196,1632273,1624370,1616361,1608328,1600444,1592445,1584426,1576547,1568749,1560845,1553080,1545402,1537800,1530189,1522669,1515196,1507767,1500357,1493043,1485556,1477796,1470003,1462119,1454321,1446374,1438509,1430677,1422659,1414597,1406631,1398872,1391074,1383151,1375243,1367267,1359215,1351139,1343135,1335213,1327046,1319128,1311253,1303278,1295336,1287442,1279735,1271908,1264029,1256087,1247973,1239734,1231457,1223376,1215224,1207148,1198952,1190910,1182843,1174772,1166481,1158319,1149922,1141602,1133339,1125110,1116775,1108541,1100039,1091460,1082785,1074159,1065240,1056278,1047335,1038531,1029842,1021368,1012938,1004325,995727,986952,978297,969818,961335,952900,944628,936628,928720,920831,912899,904885,896800,888853,880662,872591,864381,856296,848201,840149,832106,824030,815964,807735,799458,791104,782736,774454,766067,757699,749244,740756,732407,724140,715801,707346,698858,690232,681653,673232,664687,656194,647807,639539,631334,623210,615359,607580,599744,592023,584157,576244,568279,560251,552256,544266,536392,528512,520819,513122,505190,497401,489565,481685,473878,465984]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked1 : Passed (verify rs 459105 1759105 94182 365555 win1) := ⟨by decide +kernel⟩

private theorem seg1 : Through 1759105 365555 :=
  next_segment rs table_ok 459105 1759105 94182 365555 win1 seg0 checked1.ok

private def win2 : List ℕ := [3053055,3046957,3040946,3034949,3029091,3023055,3017154,3011334,3005428,2999694,2994066,2988232,2982556,2976976,2971362,2965853,2960282,2954702,2949222,2943685,2938071,2932448,2926776,2921139,2915510,2909796,2904192,2898693,2893165,2887604,2882086,2876611,2871203,2865762,2860301,2854941,2849552,2844312,2838986,2833568,2827978,2822139,2816295,2810361,2804292,2797983,2791704,2785616,2779633,2773535,2767399,2761244,2755089,2748910,2742855,2736878,2730751,2724558,2718561,2712631,2706696,2700636,2694501,2688130,2681817,2675614,2669430,2663236,2657014,2650730,2644301,2637801,2631268,2624744,2618311,2611892,2605359,2598902,2592340,2585806,2579153,2572485,2565832,2559169,2552406,2545580,2538677,2531708,2524815,2518018,2511183,2504290,2497359,2490524,2483760,2476815,2469975,2463149,2456266,2449378,2442547,2435520,2428604,2421735,2414837,2407834,2400788,2393728,2386538,2379353,2372178,2365045,2358066,2351126,2344348,2337556,2330763,2324077,2317505,2311077,2304778,2298498,2292108,2285872,2279549,2273303,2266951,2260489,2254023,2247705,2241349,2234873,2228282,2221432,2214697,2208149,2201688,2195264,2188937,2182456,2176133,2169695,2163329,2156983,2150789,2144375,2138062,2131639,2125378,2119075,2112728,2106578,2100341,2093946,2087499,2080999,2074533,2067951,2061384,2054669,2048073,2041420,2034814,2028424,2021828,2015281,2008800,2002180,1995426,1988615,1981981,1975102,1968157,1961331,1954630,1947794,1940892,1933990,1927083,1920099,1913091,1905834,1898529,1891210,1883767,1876237,1868520,1860890,1853226,1845250,1837280,1829372,1821478,1813383,1805383,1797389,1789117,1780835,1772601,1764362]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked2 : Passed (verify rs 1759105 3059105 365555 637383 win2) := ⟨by decide +kernel⟩

private theorem seg2 : Through 3059105 637383 :=
  next_segment rs table_ok 1759105 3059105 365555 637383 win2 seg1 checked2.ok

private def win3 : List ℕ := [4354609,4350116,4345599,4341058,4336623,4332201,4327694,4323158,4318545,4313956,4309573,4305320,4301047,4296890,4292694,4288521,4284412,4280321,4276345,4272528,4268710,4264883,4260907,4256960,4253032,4248995,4244976,4240823,4236526,4232225,4228081,4223809,4219445,4215192,4211101,4206919,4202752,4198513,4194274,4190111,4186006,4181920,4177854,4173739,4169615,4165476,4161280,4157099,4153042,4148937,4144678,4140286,4135889,4131554,4127267,4123037,4118980,4114865,4110789,4106828,4102924,4099034,4095250,4091351,4087409,4083323,4079281,4075348,4071291,4067013,4062856,4058818,4054679,4050603,4046541,4042364,4038182,4033895,4029546,4025125,4020814,4016522,4012293,4008077,4003886,3999666,3995451,3991245,3987198,3983117,3979002,3974835,3970730,3966606,3962597,3958750,3954707,3950746,3946713,3942675,3938575,3934350,3930096,3925747,3921321,3916843,3912426,3907890,3903416,3899024,3894545,3889956,3885626,3881200,3876655,3872095,3867534,3862965,3858290,3853639,3849222,3844839,3840490,3836136,3831610,3827217,3822882,3818504,3814112,3809671,3805183,3800652,3796121,3791537,3787020,3782421,3777818,3773301,3768842,3764464,3759990,3755674,3751464,3747296,3743019,3738794,3734603,3730407,3726287,3722010,3717632,3713225,3708809,3704411,3700048,3695555,3690913,3686377,3681808,3677190,3672529,3667759,3662930,3658044,3653211,3648340,3643641,3639057,3634435,3629879,3625372,3620740,3616041,3611323,3606562,3601719,3596800,3591995,3587138,3582348,3577472,3572538,3567686,3562604,3557665,3552737,3547698,3542759,3537988,3533294,3528739,3524246,3519834,3515332,3510728,3506087,3501436,3496876,3492459,3488081,3483761,3479455,3475321,3471278,3467197,3463269,3459169,3455088,3450973,3446897,3442873,3438692,3434539,3430223,3425883,3421596,3417233,3412812,3408237,3403644,3399050,3394576,3390193,3385858,3381475,3377002,3372509,3367925,3363369,3358642,3354067,3349426,3344909,3340440,3335884,3331305,3326898,3322434,3318080,3313716,3309424,3305233,3301032,3296798,3292707,3288526,3284282,3280057,3275861,3271569,3267282,3262986,3258746,3254450,3250225,3246000,3241708,3237455,3233264,3229130,3224843,3220604,3216355,3211972,3207513,3203025,3198709,3194283,3189684,3184971,3180248,3175396,3170639,3165778,3160834,3155810,3150732,3145573,3140372,3135227,3129862,3124526,3119070,3113562,3107958,3102325,3096605,3090934,3085248,3079591,3073848,3068028,3062113]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked3 : Passed (verify rs 3059105 4359105 637383 909107 win3) := ⟨by decide +kernel⟩

private theorem seg3 : Through 4359105 909107 :=
  next_segment rs table_ok 3059105 4359105 637383 909107 win3 seg2 checked3.ok

private def win4 : List ℕ := [4906636,4904174,4901803,4899566,4897266,4894838,4892385,4889962,4887500,4885085,4882604,4879984,4877527,4874988,4872464,4869968,4867430,4864872,4862290,4859631,4857021,4854300,4851704,4849079,4846478,4843820,4841200,4838632,4836070,4833363,4830638,4827955,4825244,4822528,4819693,4816843,4813978,4811008,4808134,4805361,4802592,4799766,4796796,4793822,4791063,4788337,4785459,4782618,4779720,4776770,4773819,4770883,4767999,4765163,4762318,4759612,4756838,4754017,4751100,4748422,4745697,4742923,4740121,4737238,4734321,4731308,4728156,4725062,4722010,4719045,4716047,4713125,4710299,4707391,4704493,4701524,4698487,4695512,4692595,4689601,4686584,4683413,4680127,4676831,4673397,4669967,4666480,4662969,4659424,4655971,4652474,4649064,4645605,4642128,4638622,4635087,4631489,4627758,4624050,4620242,4616458,4612669,4608904,4605025,4601217,4597480,4593763,4590061,4586147,4582291,4578320,4574345,4570450,4566609,4562705,4558523,4554299,4550007,4545514,4541294,4537074,4532883,4528840,4524883,4521018,4517176,4513387,4509661,4505982,4502332,4498673,4494936,4491100,4487129,4483215,4479297,4475465,4471585,4467686,4463763,4459878,4456094,4452286,4448440,4444661,4440934,4437097,4433208,4429189,4425280,4421166,4416855,4412711,4408616,4404276,4399869,4395333,4390807,4386127,4381538,4376945,4372413,4367930,4363379]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked4 : Passed (verify rs 4359105 4909105 909107 1024353 win4) := ⟨by decide +kernel⟩

private theorem seg4 : Through 4909105 1024353 :=
  next_segment rs table_ok 4359105 4909105 909107 1024353 win4 seg3 checked4.ok

private def win5 : List ℕ := [5457455,5455817,5454112,5452397,5450629,5448824,5446917,5445126,5443344,5441490,5439675,5437754,5435886,5434008,5432116,5430267,5428471,5426627,5424768,5422924,5421104,5419308,5417473,5415567,5413799,5411965,5410111,5408281,5406542,5404756,5402931,5401135,5399348,5397691,5395990,5394453,5393006,5391598,5390180,5388748,5387263,5385816,5384446,5383048,5381658,5380207,5378732,5377271,5375915,5374560,5373247,5371892,5370565,5369243,5367930,5366560,5365104,5363639,5362178,5360654,5359227,5357761,5356339,5354859,5353340,5351826,5350351,5348928,5347563,5346213,5344881,5343545,5342323,5341030,5339708,5338328,5336925,5335449,5334003,5332575,5331019,5329457,5327891,5326396,5324912,5323403,5321870,5320299,5318833,5317386,5315902,5314479,5313052,5311653,5310240,5308784,5307433,5306120,5304794,5303381,5301972,5300554,5299093,5297551,5296071,5294596,5293096,5291612,5290141,5288790,5287353,5285907,5284479,5283014,5281553,5280168,5278698,5277189,5275670,5274104,5272514,5270857,5269175,5267484,5265760,5264083,5262369,5260716,5259121,5257473,5256055,5254547,5253095,5251582,5250020,5248339,5246634,5244962,5243300,5241662,5240033,5238404,5236781,5235138,5233413,5231703,5229926,5228230,5226487,5224854,5223134,5221448,5219805,5218042,5216356,5214665,5212922,5211135,5209166,5207246,5205310,5203323,5201320,5199251,5197220,5195117,5192971,5190787,5188593,5186371,5184206,5181950,5179679,5177423,5175205,5173035,5170885,5168724,5166473,5164265,5162009,5159758,5157559,5155303,5153052,5150772,5148444,5146269,5144123,5142073,5139985,5137954,5135765,5133595,5131315,5129126,5126798,5124484,5122276,5120006,5117797,5115589,5113443,5111293,5109032,5106800,5104625,5102603,5100601,5098575,5096645,5094849,5092995,5091117,5089201,5087194,5085216,5083281,5081389,5079439,5077427,5075368,5073375,5071330,5069351,5067335,5065333,5063144,5061017,5058904,5056864,5054876,5052869,5050776,5048529,5046355,5044300,5042312,5040315,5038351,5036439,5034543,5032646,5030648,5028732,5026831,5024929,5023032,5021121,5019181,5017212,5015215,5013246,5011244,5009266,5007359,5005463,5003494,5001693,4999930,4998134,4996448,4994661,4992812,4990997,4989119,4987174,4985302,4983467,4981680,4979803,4977920,4976009,4974141,4972268,4970429,4968594,4966807,4965026,4963244,4961414,4959469,4957529,4955604,4953654,4951671,4949702,4947686,4945703,4943724,4941636,4939600,4937555,4935414,4933277,4931117,4928876,4926739,4924665,4922548,4920301,4918098,4915847,4913634,4911320]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked5 : Passed (verify rs 4909105 5459105 1024353 1139347 win5) := ⟨by decide +kernel⟩

private theorem seg5 : Through 5459105 1139347 :=
  next_segment rs table_ok 4909105 5459105 1024353 1139347 win5 seg4 checked5.ok

private def win6 : List ℕ := [6006622,6004179,6001736,5999179,5996544,5993972,5991476,5988981,5986600,5984172,5981858,5979386,5976948,5974448,5971852,5969179,5966592,5963967,5961390,5958866,5956404,5954090,5951695,5949301,5946819,5944376,5941919,5939471,5937024,5934686,5932291,5929882,5927468,5925030,5922620,5920110,5917572,5915033,5912413,5909639,5906861,5904069,5901257,5898445,5895619,5892865,5890063,5887174,5884291,5881364,5878385,5875449,5872565,5869724,5866812,5863751,5860662,5857649,5854670,5851575,5848490,5845343,5842062,5838901,5835787,5832856,5829819,5826701,5823539,5820407,5817260,5814213,5811234,5808226,5805290,5802301,5799240,5796280,5793128,5790067,5786982,5783826,5780770,5777805,5774873,5772018,5769149,5766227,5763272,5760364,5757495,5754540,5751546,5748552,5745621,5742809,5740026,5737195,5734340,5731538,5728918,5726284,5723587,5720924,5718303,5715564,5712781,5710046,5707263,5704470,5701644,5698832,5695949,5693008,5690071,5687015,5683964,5680918,5677818,5674753,5671702,5668823,5665997,5663310,5660603,5657964,5655425,5652867,5650185,5647469,5644753,5642047,5639460,5636855,5634311,5631839,5629464,5627069,5624669,5622240,5619888,5617532,5615314,5613115,5610792,5608455,5606093,5603784,5601562,5599373,5597347,5595340,5593275,5591206,5588969,5586833,5584639,5582412,5580227,5577938,5575648,5573320,5571021,5568818,5566595,5564440,5562294,5560176,5558074,5556062,5554031,5552235,5550424,5548484,5546611,5544657,5542765,5540949,5539120,5537290,5535422,5533597,5531729,5529832,5527949,5526110,5524280,5522374,5520558,5518772,5517057,5515371,5513627,5511932,5510346,5508756,5507123,5505427,5503607,5501787,5499966,5498199,5496359,5494501,5492714,5490980,5489160,5487345,5485395,5483489,5481621,5479834,5478023,5476318,5474646,5472893,5471217,5469569,5468003,5466427,5464817,5463160,5461560,5459984]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked6 : Passed (verify rs 5459105 6009105 1139347 1253996 win6) := ⟨by decide +kernel⟩

private theorem seg6 : Through 6009105 1253996 :=
  next_segment rs table_ok 5459105 6009105 1139347 1253996 win6 seg5 checked6.ok

private def win7 : List ℕ := [6555689,6552235,6548844,6545553,6542210,6538900,6535566,6532338,6529018,6525727,6522451,6519098,6515879,6512679,6509494,6506218,6502927,6499703,6496461,6493117,6489640,6486105,6482584,6479082,6475447,6471874,6468410,6464966,6461618,6458414,6455080,6451818,6448647,6445241,6441874,6438578,6435221,6431882,6428677,6425550,6422522,6419514,6416559,6413579,6410624,6407659,6404728,6401820,6398932,6396096,6393351,6390607,6387857,6385136,6382564,6379968,6377334,6374843,6372366,6369813,6367208,6364669,6362360,6359989,6357551,6355065,6352622,6350194,6347770,6345418,6343104,6340805,6338535,6336331,6334047,6331752,6329645,6327609,6325544,6323504,6321497,6319394,6317277,6315040,6312760,6310485,6308281,6306016,6303798,6301570,6299405,6297264,6295066,6292833,6290549,6288350,6286041,6283685,6281352,6278943,6276485,6274028,6271705,6269233,6266809,6264391,6261914,6259404,6256966,6254523,6252119,6249657,6247118,6244680,6242208,6239703,6237294,6234908,6232518,6230195,6227843,6225549,6223216,6220840,6218459,6216122,6213703,6211413,6209095,6206781,6204564,6202437,6200243,6197934,6195506,6193058,6190601,6188311,6185926,6183617,6181366,6179158,6176911,6174636,6172337,6169951,6167542,6165075,6162570,6160017,6157564,6155198,6152832,6150480,6148262,6145968,6143669,6141398,6139118,6136848,6134620,6132379,6130075,6127747,6125423,6123110,6120830,6118655,6116390,6114076,6111743,6109382,6106881,6104362,6101885,6099323,6096708,6094174,6091563,6088885,6086280,6083722,6081298,6078898,6076484,6074075,6071651,6069103,6066564,6064078,6061549,6058938,6056448,6053981,6051409,6048822,6046307,6043749,6041249,6038667,6036153,6033643,6031219,6028704,6026185,6023598,6021122,6018736,6016360,6013927,6011494]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked7 : Passed (verify rs 6009105 6559105 1253996 1368624 win7) := ⟨by decide +kernel⟩

private theorem seg7 : Through 6559105 1368624 :=
  next_segment rs table_ok 6009105 6559105 1253996 1368624 win7 seg6 checked7.ok

private def win8 : List ℕ := [7109104,7109100,7109095,7109085,7109066,7109047,7109013,7108946,7108894,7108855,7108812,7108779,7108755,7108717,7108673,7108640,7108597,7108549,7108506,7108467,7108420,7108381,7108319,7108271,7108228,7108204,7108170,7108137,7108103,7108070,7108027,7107974,7107897,7107806,7107706,7107610,7107519,7107418,7107327,7107241,7107145,7107059,7106959,7106848,7106757,7106652,7106527,7106413,7106288,7106144,7105996,7105843,7105704,7105555,7105435,7105296,7105201,7105110,7105023,7104928,7104832,7104746,7104640,7104511,7104386,7104238,7104085,7103946,7103797,7103658,7103515,7103337,7103179,7103007,7102858,7102691,7102513,7102308,7102087,7101824,7101599,7101359,7101158,7100966,7100756,7100511,7100262,7100018,7099730,7099477,7099213,7098983,7098720,7098437,7098169,7097915,7097594,7097197,7096804,7096401,7096018,7095611,7095233,7094869,7094471,7094050,7093623,7093226,7092823,7092440,7092067,7091693,7091324,7090922,7090548,7090160,7089806,7089475,7089164,7088852,7088555,7088225,7087904,7087597,7087296,7087018,7086745,7086505,7086271,7086026,7085796,7085552,7085270,7085006,7084704,7084407,7084130,7083842,7083536,7083258,7083004,7082745,7082443,7082151,7081878,7081543,7081160,7080762,7080422,7080082,7079732,7079344,7078942,7078525,7078147,7077721,7077227,7076672,7076087,7075488,7074933,7074377,7073764,7073117,7072528,7071905,7071244,7070540,7069927,7069338,7068682,7068021,7067283,7066565,7065793,7064950,7064222,7063475,7062781,7062081,7061406,7060797,7060204,7059562,7058939,7058259,7057569,7056903,7056199,7055543,7054920,7054293,7053660,7053033,7052343,7051615,7050959,7050288,7049536,7048784,7048061,7047275,7046480,7045618,7044703,7043812,7042916,7042073,7041221,7040445,7039597,7038768,7037882,7036958,7036028,7035094,7034122,7033135,7032048,7030946,7029787,7028609,7027421,7026161,7024873,7023670,7022492,7021357,7020188,7018967,7017846,7016643,7015441,7014177,7012902,7011427,7010048,7008601,7007178,7005818,7004448,7003083,7001699,7000219,6998777,6997359,6996070,6994820,6993436,6992013,6990672,6989278,6987947,6986543,6985168,6983899,6982620,6981356,6980182,6979076,6977998,6976997,6975952,6974832,6973644,6972389,6971148,6969869,6968533,6967172,6965894,6964595,6963187,6961750,6960294,6958819,6957324,6955815,6954244,6952649,6951006,6949335,6947557,6945776,6943975,6942212,6940459,6938562,6936718,6934749,6932718,6930658,6928608,6926568,6924570,6922626,6920676,6918736,6916705,6914669,6912466,6910200,6907872,6905554,6903293,6900898,6898542,6896261,6893967,6891721,6889378,6887055,6884742,6882394,6880009,6877547,6874980,6872474,6870108,6867713,6865323,6863024,6860768,6858516,6856117,6853568,6851006,6848462,6845904,6843347,6840770,6838130,6835400,6832612,6829872,6827070,6824187,6821341,6818597,6815890,6813261,6810554,6807776,6805079,6802474,6799954,6797492,6794925,6792352,6789900,6787538,6785268,6782902,6780488,6778069,6775765,6773485,6771233,6768963,6766755,6764523,6762348,6760111,6757908,6755604,6753343,6751125,6748797,6746436,6743911,6741516,6739097,6736621,6734283,6731893,6729623,6727486,6725379,6723209,6721029,6718797,6716460,6714065,6711770,6709371,6706952,6704470,6701922,6699355,6696821,6694306,6691791,6689190,6686498,6683687,6680937,6678355,6675865,6673470,6671046,6668589,6666179,6663813,6661317,6658731,6656140,6653582,6650981,6648341,6645673,6642957,6640275,6637435,6634489,6631394,6628343,6625373,6622399,6619439,6616545,6613628,6610644,6607852,6605006,6602190,6599349,6596332,6593137,6589951,6586723,6583456,6580166,6576793,6573570,6570274,6566969,6563688,6560484]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked8 : Passed (verify rs 6559105 7109105 1368624 1484160 win8) := ⟨by decide +kernel⟩

private theorem seg8 : Through 7109105 1484160 :=
  next_segment rs table_ok 6559105 7109105 1368624 1484160 win8 seg7 checked8.ok

private def win9 : List ℕ := [7130415,7130204,7129979,7129721,7129457,7129170,7128916,7128691,7128470,7128260,7128039,7127781,7127536,7127302,7127072,7126818,7126530,7126233,7125913,7125620,7125371,7125141,7124897,7124653,7124399,7124140,7123848,7123479,7123163,7122828,7122488,7122181,7121889,7121592,7121285,7120974,7120687,7120399,7120098,7119829,7119571,7119269,7118972,7118694,7118435,7118210,7118014,7117817,7117655,7117511,7117353,7117200,7117056,7116922,7116812,7116716,7116620,7116534,7116476,7116409,7116337,7116246,7116170,7116093,7116007,7115949,7115906,7115863,7115830,7115787,7115734,7115662,7115585,7115533,7115494,7115466,7115442,7115427,7115408,7115389,7115375,7115355,7115341,7115327,7115298,7115260,7115231,7115193,7115145,7115087,7115039,7115006,7114987,7114953,7114920,7114881,7114838,7114785,7114723,7114666,7114599,7114503,7114426,7114350,7114278,7114196,7114086,7113962,7113818,7113650,7113483,7113334,7113229,7113138,7113032,7112932,7112831,7112721,7112640,7112587,7112529,7112472,7112414,7112366,7112323,7112285,7112232,7112156,7112079,7112002,7111916,7111835,7111749,7111677,7111595,7111523,7111466,7111413,7111361,7111298,7111188,7111102,7110992,7110867,7110738,7110599,7110436,7110312,7110201,7110091,7109991,7109919,7109871,7109823,7109780,7109746,7109708,7109651,7109598,7109536,7109483,7109430,7109363,7109320,7109287,7109258,7109219,7109186,7109157,7109143,7109133,7109119,7109109]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked9 : Passed (verify rs 7109105 7130698 1484160 1488609 win9) := ⟨by decide +kernel⟩

private theorem seg9 : Through 7130698 1488609 :=
  next_segment rs table_ok 7109105 7130698 1484160 1488609 win9 seg8 checked9.ok

private def win10 : List ℕ := [7473450,7471812,7470255,7468775,7467348,7465958,7464569,7463132,7461758,7460383,7459080,7457911,7456762,7455641,7454453,7453346,7452307,7451296,7450310,7449332,7448298,7447254,7446252,7445232,7444260,7443302,7442334,7441419,7440533,7439681,7438842,7437956,7437113,7436246,7435288,7434340,7433425,7432500,7431533,7430560,7429646,7428592,7427548,7426522,7425406,7424262,7423136,7422049,7420957,7419802,7418557,7417393,7416219,7415132,7413997,7412900,7411788,7410586,7409441,7408354,7407276,7406232,7405197,7404144,7403133,7402041,7401006,7399957,7398942,7397989,7397021,7396001,7394933,7393912,7392926,7391982,7391144,7390349,7389596,7388878,7388116,7387369,7386636,7385870,7385051,7384275,7383542,7382780,7382033,7381324,7380673,7380055,7379413,7378738,7378091,7377449,7376783,7376122,7375461,7374791,7374139,7373497,7372817,7372137,7371505,7370805,7370120,7369411,7368640,7367879,7367098,7366269,7365512,7364736,7363951,7363132,7362289,7361479,7360675,7359870,7359041,7358212,7357422,7356718,7355985,7355291,7354634,7354021,7353375,7352704,7352000,7351305,7350606,7349868,7349107,7348288,7347478,7346664,7345917,7345227,7344556,7343886,7343253,7342588,7341950,7341404,7340801,7340169,7339522,7338832,7338109,7337371,7336653,7335877,7335144,7334382,7333654,7332993,7332323,7331676,7331058,7330440,7329817,7329185,7328539,7327906,7327212,7326589,7325938,7325310,7324683,7324108,7323499,7322953,7322407,7321880,7321272,7320702,7320185,7319653,7319136,7318566,7317991,7317363,7316717,7315979,7315270,7314571,7313876,7313191,7312550,7311903,7311280,7310643,7310040,7309513,7309038,7308555,7308090,7307578,7307003,7306438,7305872,7305293,7304790,7304296,7303822,7303334,7302845,7302304,7301667,7301006,7300297,7299655,7299056,7298376,7297667,7296920,7296177,7295421,7294649,7293864,7293030,7292197,7291383,7290564,7289740,7288897,7288044,7287100,7286166,7285194,7284260,7283307,7282330,7281419,7280495,7279623,7278761,7277904,7276998,7276012,7275068,7274196,7273276,7272376,7271499,7270623,7269708,7268769,7267797,7266834,7265905,7264990,7264113,7263222,7262341,7261436,7260511,7259591,7258586,7257570,7256559,7255539,7254538,7253523,7252603,7251650,7250778,7249863,7248953,7248052,7247171,7246318,7245461,7244613,7243789,7242946,7242065,7241160,7240250,7239330,7238439,7237505,7236609,7235689,7234779,7233850,7232897,7232044,7231187,7230329,7229491,7228624,7227695,7226790,7225937,7225108,7224246,7223384,7222522,7221588,7220601,7219614,7218752,7217842,7216917,7215964,7214982,7214096,7213220,7212353,7211510,7210676,7209814,7209038,7208257,7207500,7206748,7205953,7205129,7204310,7203539,7202763,7201987,7201240,7200469,7199731,7199008,7198227,7197441,7196680,7195880,7195080,7194314,7193672,7193073,7192498,7191914,7191363,7190793,7190256,7189730,7189260,7188810,7188388,7187996,7187560,7187133,7186674,7186195,7185663,7185169,7184647,7184159,7183608,7183009,7182329,7181611,7180863,7180164,7179556,7178875,7178205,7177477,7176811,7176112,7175307,7174588,7173970,7173276,7172682,7172165,7171695,7171207,7170723,7170182,7169707,7169219,7168725,7168242,7167806,7167365,7166924,7166378,7165780,7165181,7164601,7164003,7163413,7162925,7162451,7161996,7161584,7161143,7160731,7160333,7159931,7159500,7159083,7158623,7158130,7157646,7157143,7156688,7156228,7155754,7155323,7154878,7154432,7153977,7153484,7153043,7152583,7152095,7151568,7151041,7150504,7149939,7149345,7148703,7148085,7147515,7146988,7146495,7146030,7145504,7144981,7144411,7143846,7143295,7142783,7142261,7141777,7141298,7140800,7140306,7139823,7139387,7138932,7138491,7138065,7137619,7137131,7136656,7136182,7135727,7135282,7134879,7134458,7134094,7133715,7133299,7132901,7132499,7132106,7131776,7131416,7131067]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked10 : Passed (verify rs 7130698 7475045 1488609 1560224 win10) := ⟨by decide +kernel⟩

private theorem seg10 : Through 7475045 1560224 :=
  next_segment rs table_ok 7130698 7475045 1488609 1560224 win10 seg9 checked10.ok

private def win11 : List ℕ := [8023656,8022196,8020797,8019393,8017966,8016548,8015164,8013775,8012457,8011207,8009914,8008511,8007069,8005550,8004065,8002662,8001258,7999898,7998514,7997082,7995606,7994165,7992632,7991132,7989662,7988230,7986745,7985260,7983751,7982281,7980753,7979220,7977625,7975996,7974387,7972792,7971168,7969716,7968222,7966680,7965080,7963489,7961914,7960285,7958594,7956889,7955145,7953483,7951879,7950212,7948597,7946945,7945417,7944013,7942634,7941226,7939789,7938376,7936824,7935358,7933935,7932517,7931052,7929596,7928120,7926563,7924978,7923330,7921673,7920178,7918598,7917122,7915618,7914119,7912615,7911015,7909458,7907859,7906249,7904582,7902896,7901205,7899529,7897847,7896219,7894600,7892966,7891362,7889776,7888191,7886553,7884943,7883415,7881863,7880249,7878678,7877112,7875545,7874013,7872417,7870865,7869299,7867723,7866119,7864480,7862885,7861343,7859724,7858158,7856519,7854824,7853119,7851389,7849689,7847974,7846240,7844616,7843031,7841369,7839716,7837958,7836320,7834605,7832900,7831161,7829528,7827856,7826232,7824589,7822923,7821275,7819570,7817874,7816126,7814435,7812806,7811192,7809458,7807662,7805813,7803882,7802000,7800093,7798216,7796329,7794413,7792458,7790466,7788521,7786447,7784521,7782687,7780857,7778998,7777193,7775478,7773801,7772158,7770515,7768839,7767143,7765452,7763809,7762305,7760729,7759125,7757601,7756078,7754478,7752989,7751403,7749799,7748223,7746680,7745109,7743552,7742115,7740688,7739318,7737910,7736492,7735055,7733666,7732334,7730984,7729662,7728349,7727051,7725772,7724555,7723406,7722251,7721006,7719670,7718333,7717002,7715742,7714544,7713342,7712130,7710899,7709620,7708289,7706842,7705486,7704126,7702771,7701477,7700184,7698871,7697554,7696261,7694915,7693478,7692027,7690542,7689086,7687701,7686221,7684612,7683036,7681532,7680066,7678663,7677355,7676062,7674768,7673417,7672076,7670764,7669399,7667986,7666606,7665160,7663670,7662132,7660566,7659028,7657553,7656130,7654674,7653247,7651829,7650287,7648763,7647288,7645770,7644280,7642934,7641593,7640242,7638910,7637684,7636444,7635184,7633982,7632717,7631419,7630178,7629005,7627855,7626686,7625494,7624291,7623118,7621882,7620574,7619262,7617983,7616714,7615396,7614146,7612896,7611593,7610266,7608810,7607373,7605984,7604499,7603086,7601711,7600399,7598962,7597496,7595973,7594464,7592917,7591394,7589827,7588371,7586824,7585306,7583773,7582202,7580679,7579117,7577517,7575951,7574279,7572631,7571041,7569513,7567942,7566515,7565092,7563660,7562290,7561006,7559674,7558329,7556978,7555622,7554281,7552988,7551685,7550377,7549055,7547599,7546109,7544730,7543345,7541942,7540500,7538977,7537492,7535964,7534407,7532922,7531423,7529967,7528516,7526992,7525493,7523956,7522495,7521038,7519515,7517992,7516416,7514840,7513264,7511698,7510002,7508288,7506573,7504872,7503234,7501629,7500111,7498636,7497160,7495632,7494143,7492514,7490895,7489386,7487849,7486278,7484721,7483068,7481507,7479969,7478432,7476851,7475232]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked11 : Passed (verify rs 7475045 8025045 1560224 1675090 win11) := ⟨by decide +kernel⟩

private theorem seg11 : Through 8025045 1675090 :=
  next_segment rs table_ok 7475045 8025045 1560224 1675090 win11 seg10 checked11.ok

private def win12 : List ℕ := [8573130,8571243,8569288,8567291,8565169,8563081,8560959,8558856,8556734,8554564,8552399,8550157,8547719,8545410,8543130,8540788,8538503,8536147,8533838,8531428,8529024,8526629,8524205,8521772,8519305,8516843,8514261,8511703,8509083,8506540,8504073,8501663,8499364,8497170,8495010,8492941,8490833,8488740,8486676,8484669,8482681,8480592,8478528,8476454,8474260,8472033,8469762,8467477,8465216,8462989,8460695,8458400,8456048,8453831,8451522,8449251,8447058,8444883,8442665,8440395,8438148,8435902,8433636,8431313,8428913,8426576,8424324,8422198,8420114,8417987,8415894,8413786,8411669,8409614,8407646,8405778,8403919,8402089,8400264,8398473,8396715,8394995,8393228,8391475,8389765,8387964,8386062,8384151,8382287,8380415,8378465,8376621,8374820,8373163,8371462,8369781,8368037,8366375,8364550,8362730,8360919,8359147,8357322,8355540,8353840,8352111,8350424,8348676,8346966,8345232,8343541,8341755,8339978,8338138,8336409,8334699,8332941,8331231,8329622,8328017,8326340,8324573,8322748,8321110,8319347,8317575,8315774,8313968,8312263,8310653,8309073,8307420,8305724,8304038,8302304,8300503,8298793,8297102,8295469,8293840,8292288,8290602,8288878,8287178,8285420,8283662,8281985,8280390,8278896,8277377,8275840,8274307,8272755,8271246,8269723,8268257,8266825,8265359,8263826,8262337,8260799,8259233,8257690,8256067,8254495,8253001,8251430,8249897,8248359,8246870,8245399,8243890,8242267,8240691,8239177,8237711,8236150,8234454,8232672,8230876,8229080,8227288,8225530,8223739,8221861,8219917,8218020,8216252,8214466,8212698,8210849,8209029,8207170,8205345,8203511,8201585,8199593,8197523,8195291,8193069,8190913,8188715,8186329,8184025,8181668,8179302,8176941,8174469,8172060,8169708,8167409,8165071,8162734,8160339,8157881,8155352,8153005,8150677,8148436,8146060,8143823,8141619,8139430,8137241,8135081,8133007,8130986,8128916,8126838,8124778,8122776,8120745,8118795,8116783,8114657,8112683,8110758,8108808,8106825,8104885,8102921,8100833,8098706,8096651,8094577,8092522,8090539,8088589,8086812,8085045,8083253,8081510,8079800,8078157,8076509,8074895,8073257,8071528,8069923,8068337,8066771,8065243,8063773,8062278,8060764,8059256,8057723,8056200,8054710,8053196,8051678,8050140,8048560,8047036,8045508,8044009,8042572,8041116,8039636,8038050,8036532,8034994,8033471,8031943,8030262,8028614,8027053,8025592]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked12 : Passed (verify rs 8025045 8575045 1675090 1789803 win12) := ⟨by decide +kernel⟩

private theorem seg12 : Through 8575045 1789803 :=
  next_segment rs table_ok 8025045 8575045 1675090 1789803 win12 seg11 checked12.ok

private def win13 : List ℕ := [9123408,9121765,9120213,9118724,9117215,9115625,9114020,9112454,9110854,9109182,9107577,9105987,9104378,9102792,9101197,9099640,9098031,9096402,9094721,9092987,9091201,9089462,9087795,9086099,9084341,9082478,9080572,9078713,9077037,9075422,9073784,9072122,9070412,9068616,9066728,9064808,9062920,9060918,9058950,9056957,9055003,9052981,9051003,9049068,9047075,9045020,9042932,9040843,9038678,9036561,9034501,9032547,9030612,9028725,9026799,9024898,9022953,9020951,9019011,9016999,9014896,9012927,9010973,9008990,9007084,9005206,9003223,9001269,8999238,8997322,8995425,8993576,8991827,8990189,8988503,8986884,8985236,8983479,8981735,8979905,8978104,8976394,8974684,8972960,8971278,8969612,8968002,8966407,8964788,8963112,8961411,8959744,8958058,8956377,8954748,8953134,8951678,8950159,8948627,8947055,8945494,8943999,8942510,8940958,8939415,8937950,8936436,8934985,8933576,8932183,8930822,8929486,8928121,8926727,8925204,8923652,8922071,8920490,8918780,8917142,8915547,8913885,8912156,8910484,8908860,8907236,8905708,8904262,8902830,8901335,8899980,8898590,8897201,8895779,8894313,8892852,8891362,8889849,8888460,8887042,8885590,8884158,8882798,8881442,8880135,8878880,8877601,8876403,8875129,8873888,8872638,8871355,8870090,8868744,8867432,8866110,8864783,8863494,8862187,8860893,8859614,8858163,8856769,8855485,8854250,8853119,8852056,8851059,8850058,8848995,8847984,8846954,8845963,8844952,8843970,8843012,8842150,8841259,8840296,8839281,8838270,8837346,8836402,8835525,8834644,8833753,8832819,8831938,8831090,8830271,8829457,8828609,8827727,8826913,8826089,8825294,8824499,8823747,8822976,8822257,8821486,8820768,8820063,8819374,8818698,8818052,8817376,8816754,8816140,8815551,8814924,8814253,8813559,8812869,8812232,8811552,8810852,8810244,8809569,8808946,8808347,8807772,8807260,8806786,8806311,8805804,8805320,8804822,8804343,8803897,8803452,8803049,8802590,8802149,8801737,8801248,8800793,8800329,8799850,8799347,8798858,8798341,8797795,8797244,8796751,8796219,8795658,8795093,8794456,8793795,8793110,8792430,8791707,8790988,8790236,8789489,8788694,8787841,8786989,8786122,8785197,8784206,8783286,8782366,8781461,8780479,8779416,8778352,8777351,8776360,8775354,8774333,8773375,8772374,8771354,8770343,8769256,8768193,8767081,8766028,8764964,8763915,8762928,8762018,8761089,8760136,8759111,8758182,8757257,8756280,8755274,8754302,8753392,8752491,8751495,8750431,8749378,8748276,8747193,8746082,8745110,8744156,8743218,8742317,8741426,8740502,8739568,8738643,8737791,8736938,8736100,8735314,8734524,8733714,8732958,8732244,8731583,8730907,8730175,8729466,8728738,8727962,8727224,8726453,8725734,8725040,8724374,8723655,8722975,8722238,8721485,8720705,8719924,8719148,8718444,8717735,8717031,8716308,8715555,8714808,8714047,8713261,8712490,8711738,8711034,8710310,8709592,8708797,8707896,8706972,8706067,8705152,8704251,8703351,8702441,8701506,8700606,8699686,8698714,8697770,8696913,8696017,8695126,8694211,8693268,8692338,8691285,8690216,8689225,8688209,8687170,8686140,8685058,8683942,8682806,8681671,8680498,8679338,8678189,8677063,8675856,8674625,8673399,8672268,8671162,8670060,8668891,8667694,8666506,8665237,8664010,8662856,8661726,8660614,8659489,8658330,8657127,8655925,8654632,8653425,8652285,8651135,8649957,8648687,8647384,8646082,8644827,8643519,8642173,8640678,8639217,8637747,8636267,8634792,8633268,8631764,8630308,8628794,8627209,8625480,8623727,8621983,8620220,8618448,8616729,8615057,8613280,8611507,8609778,8607972,8606123,8604246,8602373,8600500,8598637,8596793,8594977,8593186,8591294,8589435,8587605,8585608,8583587,8581618,8579750,8577934,8576105]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked13 : Passed (verify rs 8575045 9125045 1789803 1904684 win13) := ⟨by decide +kernel⟩

private theorem seg13 : Through 9125045 1904684 :=
  next_segment rs table_ok 8575045 9125045 1789803 1904684 win13 seg12 checked13.ok

private def win14 : List ℕ := [9672044,9669040,9666157,9663211,9660318,9657209,9654182,9651174,9648185,9645249,9642269,9639309,9636320,9633350,9630582,9627914,9625222,9622597,9619886,9617194,9614334,9611450,9608596,9605645,9602934,9600266,9597588,9594954,9592329,9589867,9587410,9585019,9582519,9579913,9577250,9574668,9572077,9569528,9566928,9564360,9561788,9559302,9556758,9554234,9551676,9549133,9546762,9544362,9541909,9539323,9536703,9534111,9531506,9528885,9526299,9523650,9520925,9518271,9515660,9513112,9510573,9508169,9505807,9503379,9500811,9498124,9495475,9492803,9490144,9487581,9485067,9482538,9479989,9477499,9474874,9472158,9469341,9466745,9464163,9461682,9459297,9456887,9454459,9452164,9449774,9447494,9445190,9442805,9440448,9438082,9435668,9433258,9430873,9428507,9426131,9423726,9421322,9418907,9416445,9414146,9411785,9409438,9407023,9404590,9402296,9400001,9397740,9395417,9392998,9390675,9388467,9386307,9384175,9381967,9379797,9377661,9375457,9373398,9371376,9369427,9367458,9365542,9363569,9361653,9359751,9357873,9356005,9354113,9352226,9350411,9348705,9346943,9345132,9343360,9341568,9339806,9338019,9336232,9334465,9332745,9330987,9329253,9327462,9325757,9324104,9322432,9320804,9319233,9317676,9316081,9314538,9313006,9311430,9309734,9307947,9306257,9304609,9302880,9301059,9299143,9297136,9295129,9293051,9291044,9289046,9287010,9284994,9282992,9280850,9278642,9276563,9274461,9272444,9270480,9268564,9266543,9264588,9262591,9260723,9258855,9257078,9255281,9253504,9251646,9249902,9248063,9246339,9244600,9242823,9240959,9239168,9237290,9235446,9233727,9232026,9230321,9228525,9226714,9224870,9223040,9221263,9219639,9217915,9216133,9214389,9212694,9211008,9209235,9207559,9205868,9204215,9202649,9201011,9199267,9197586,9195890,9194176,9192408,9190660,9188816,9186995,9185132,9183322,9181521,9179696,9177827,9175897,9173924,9171988,9170039,9168070,9166221,9164401,9162571,9160579,9158677,9156924,9155209,9153533,9151789,9150069,9148412,9146793,9145121,9143397,9141591,9139852,9138104,9136207,9134349,9132524,9130627,9128778,9126977,9125253]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked14 : Passed (verify rs 9125045 9675045 1904684 2019222 win14) := ⟨by decide +kernel⟩

private theorem seg14 : Through 9675045 2019222 :=
  next_segment rs table_ok 9125045 9675045 1904684 2019222 win14 seg13 checked14.ok

private def win15 : List ℕ := [10220353,10215654,10210888,10206041,10201174,10196384,10191465,10186555,10181741,10176990,10172243,10167424,10162783,10158261,10153816,10149433,10145112,10140820,10136620,10132280,10127931,10123663,10119299,10114830,10110318,10105892,10101586,10097399,10093347,10089256,10085070,10080869,10076625,10072185,10067754,10063295,10058940,10054385,10049801,10045275,10040834,10036327,10031820,10027207,10022675,10018101,10013651,10009235,10004708,10000172,9995641,9990942,9986372,9981788,9977472,9973228,9969076,9964999,9960942,9956909,9952914,9948862,9944977,9941016,9936959,9932868,9928883,9924893,9920989,9917238,9913440,9909589,9905853,9902131,9898356,9894400,9890381,9886400,9882626,9878818,9874991,9871341,9867566,9863926,9860333,9856702,9852995,9849249,9845523,9841796,9838060,9834261,9830549,9826799,9823182,9819575,9815748,9811907,9808223,9804520,9800880,9797105,9793566,9790093,9786524,9783023,9779435,9776087,9772753,9769549,9766478,9763499,9760476,9757430,9754417,9751452,9748530,9745508,9742389,9739271,9736172,9733097,9730189,9727162,9724240,9721333,9718258,9715211,9712265,9709257,9706158,9703116,9700051,9697043,9694106,9691276,9688339,9685360,9682275,9679348,9676331]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked15 : Passed (verify rs 9675045 10225045 2019222 2133692 win15) := ⟨by decide +kernel⟩

private theorem seg15 : Through 10225045 2133692 :=
  next_segment rs table_ok 9675045 10225045 2019222 2133692 win15 seg14 checked15.ok
private def win16 : List ℕ := [11520317,11515690,11511120,11506488,11501919,11497359,11492717,11488033,11483425,11478956,11474491,11469879,11465041,11460074,11455063,11449933,11444923,11439922,11435127,11430438,11425777,11421270,11416739,11412202,11407623,11402934,11398355,11393785,11389321,11384991,11380737,11376450,11372292,11368115,11364001,11359857,11355604,11351370,11347293,11343174,11339002,11334926,11330787,11326754,11322625,11318573,11314511,11310559,11306363,11302181,11298047,11293914,11289857,11285780,11281575,11277201,11272876,11268608,11264264,11259862,11255426,11251053,11246742,11242273,11237823,11233311,11228703,11224219,11219813,11215339,11210927,11206664,11202329,11198090,11193688,11189281,11185037,11180865,11176655,11172488,11168335,11164177,11160058,11156039,11151943,11147695,11143393,11139082,11134886,11130882,11126944,11123012,11119156,11115228,11111310,11107382,11103277,11099067,11095000,11090871,11086771,11082690,11078513,11074269,11070039,11065762,11061590,11057403,11053169,11048710,11044336,11039867,11035341,11030776,11026302,11021943,11017417,11012991,11008684,11004445,11000259,10996025,10991886,10987609,10983403,10979216,10974824,10970412,10966078,10961834,10957662,10953537,10949241,10945016,10940715,10936490,10932117,10927619,10923049,10918484,10914058,10909556,10905058,10900507,10895952,10891464,10886889,10882454,10877951,10873525,10869037,10864721,10860348,10855941,10851439,10846975,10842505,10838051,10833639,10829228,10824749,10820323,10816108,10811878,10807735,10803534,10799204,10794840,10790491,10786170,10781883,10777673,10773534,10769185,10764764,10760343,10756132,10751965,10747836,10743746,10739837,10735799,10731651,10727522,10723388,10719178,10715068,10710901,10706690,10702398,10698135,10693805,10689547,10685432,10681184,10676988,10672782,10668586,10664356,10660203,10656127,10652008,10647965,10643831,10639697,10635353,10631047,10626640,10622228,10617836,10613257,10608524,10604012,10599428,10594873,10590303,10585772,10581173,10576776,10572312,10567876,10563388,10558704,10554033,10549368,10544511,10539807,10535180,10530630,10526055,10521485,10516873,10512193,10507527,10502824,10498120,10493426,10488789,10484085,10479434,10474572,10470003,10465337,10460648,10455987,10451485,10446886,10442221,10437426,10432559,10427587,10422682,10417926,10413064,10408178,10403206,10398440,10393655,10388894,10384176,10379338,10374533,10369600,10364680,10359723,10354703,10349616,10344606,10339586,10334561,10329670,10324742,10319707,10314764,10309955,10305079,10300255,10295547,10290795,10285971,10281105,10276233,10271338,10266443,10261657,10256844,10251939,10247129,10242349,10237569,10232865,10228142]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked16 : Passed (verify rs 10225045 11525045 2133692 2405084 win16) := ⟨by decide +kernel⟩

private theorem seg16 : Through 11525045 2405084 :=
  next_segment rs table_ok 10225045 11525045 2133692 2405084 win16 seg15 checked16.ok

private def win17 : List ℕ := [12749375,12744297,12739215,12734143,12728845,12723533,12718206,12712866,12707577,12702150,12696546,12690841,12685040,12679225,12673272,12667351,12661431,12655424,12649341,12643291,12637390,12631484,12625740,12619858,12614029,12608439,12602816,12597250,12591727,12586257,12580921,12575412,12569975,12564510,12559193,12554164,12549163,12543999,12538922,12533782,12528786,12523743,12518780,12513655,12508539,12503548,12498633,12493738,12488905,12484043,12479196,12474324,12469400,12464716,12460064,12455365,12450705,12446130,12441599,12437092,12432580,12428024,12423421,12418909,12414373,12409861,12405248,12400645,12396061,12391707,12387319,12382869,12378405,12373850,12369170,12364370,12359470,12354541,12349440,12344305,12339204,12334002,12328757,12323603,12318401,12313247,12308088,12302603,12297056,12291577,12286107,12280713,12275219,12269864,12264374,12258981,12253717,12248548,12243203,12237982,12232722,12227635,12222601,12217615,12213007,12208293,12203431,12198584,12193837,12188985,12184152,12179314,12174462,12169729,12165001,12160120,12155239,12150358,12145477,12140505,12135586,12130528,12125489,12120636,12115645,12110616,12105749,12100921,12096260,12091614,12086977,12082331,12077804,12073278,12068641,12063842,12058994,12054075,12049232,12044485,12039671,12034814,12029948,12025081,12020277,12015511,12010860,12006304,12001797,11997400,11993132,11988716,11984280,11979864,11975342,11970830,11966279,11961796,11957226,11952594,11947886,11943120,11938401,11933616,11928836,11924118,11919304,11914423,11909412,11904565,11899761,11895038,11890185,11885367,11880515,11875739,11870973,11866054,11861067,11856277,11851377,11846491,11841644,11836839,11831982,11827106,11822503,11817914,11813642,11809383,11805182,11800857,11796479,11792096,11787670,11783570,11779489,11775398,11771140,11766915,11762748,11758648,11754715,11750711,11746898,11742956,11739071,11735081,11731196,11727177,11723298,11719427,11715591,11711639,11707586,11703592,11699558,11695482,11691521,11687646,11683660,11679685,11675613,11671666,11667614,11663749,11659859,11656123,11652334,11648545,11644704,11640713,11636877,11633078,11629237,11625371,11621386,11617439,11613425,11609406,11605368,11601330,11597172,11593091,11589183,11585140,11581035,11576829,11572691,11568643,11564505,11560333,11556065,11551720,11547304,11542777,11538404,11534021,11529610]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked17 : Passed (verify rs 11525045 12754432 2405084 2661673 win17) := ⟨by decide +kernel⟩

private theorem seg17 : Through 12754432 2661673 :=
  next_segment rs table_ok 11525045 12754432 2405084 2661673 win17 seg16 checked17.ok

private def win18 : List ℕ := [14044194,14034255,14024613,14015081,14005414,13995810,13986345,13976948,13967578,13958382,13949065,13939638,13930346,13920953,13911655,13902439,13893353,13884324,13875318,13866193,13857289,13848461,13839537,13830580,13821694,13813058,13804340,13795575,13786680,13777651,13768736,13759832,13751052,13742181,13733281,13724654,13716051,13707463,13699037,13690770,13682474,13674393,13666283,13658102,13649964,13641993,13633855,13625640,13617406,13609445,13601274,13592963,13584657,13576361,13567892,13559208,13550404,13541648,13532959,13524198,13515361,13506652,13498016,13489504,13481189,13472993,13464850,13456693,13448468,13440383,13432570,13424509,13416720,13408941,13401301,13393757,13386299,13378836,13371580,13364399,13357205,13350106,13342897,13335659,13328264,13320825,13313602,13306326,13299054,13291802,13284507,13277284,13270185,13263182,13256141,13249085,13242192,13235122,13228292,13221548,13214961,13208313,13201770,13195318,13188856,13182351,13175751,13168987,13162204,13155719,13149224,13142853,13136554,13130318,13124024,13117471,13111234,13105041,13098996,13093004,13086939,13080813,13074615,13068546,13062649,13056791,13051173,13045583,13039916,13034360,13028612,13022797,13017025,13011282,13005505,12999872,12994239,12988682,12983227,12977862,12972732,12967472,12962237,12957011,12951900,12946737,12941554,12936285,12931078,12925953,12920808,12915688,12910591,12905433,12900384,12895498,12890703,12885846,12881042,12876190,12871419,12866562,12861590,12856714,12851655,12846453,12841223,12835992,12830766,12825583,12820185,12814840,12809532,12804230,12799061,12793879,12788811,12783757,12778709,12773660,12768434,12763232,12758155]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked18 : Passed (verify rs 12754432 14054432 2661673 2931991 win18) := ⟨by decide +kernel⟩

private theorem seg18 : Through 14054432 2931991 :=
  next_segment rs table_ok 12754432 14054432 2661673 2931991 win18 seg17 checked18.ok

private def win19 : List ℕ := [15540959,15527451,15513743,15499928,15485941,15471682,15457388,15442961,15428668,15414417,15400435,15386430,15372553,15358959,15345681,15332504,15319374,15306255,15293140,15279986,15266804,15253661,15240349,15227167,15213889,15200789,15187909,15175119,15162258,15149450,15136814,15124053,15111053,15098015,15085226,15072523,15059954,15047533,15035022,15022549,15010013,14997320,14984646,14971957,14959206,14946795,14934542,14921897,14909232,14896534,14884156,14872014,14859957,14847930,14836041,14824066,14812292,14800557,14788783,14776889,14764776,14752566,14740442,14728410,14716406,14704465,14692567,14680850,14669167,14657557,14645879,14634411,14622820,14611381,14599938,14588576,14577224,14565972,14554572,14543287,14532174,14521052,14509924,14498917,14487867,14476960,14466139,14455323,14444364,14433630,14422890,14412084,14401302,14390759,14380293,14369597,14358633,14347894,14336939,14325903,14315077,14304118,14293005,14282012,14270919,14259820,14248631,14237072,14225399,14213879,14202225,14190739,14179664,14168624,14157640,14146805,14136100,14125480,14114573,14103480,14092515,14081666,14070989,14060370]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked19 : Passed (verify rs 14054432 15554432 2931991 3244469 win19) := ⟨by decide +kernel⟩

private theorem seg19 : Through 15554432 3244469 :=
  next_segment rs table_ok 14054432 15554432 2931991 3244469 win19 seg18 checked19.ok

private def win20 : List ℕ := [17037509,17020777,17004060,16987415,16970674,16953904,16937202,16920561,16903926,16887204,16870611,16853913,16836981,16820154,16803647,16786758,16769705,16752811,16735797,16718620,16701252,16684142,16667157,16650282,16633157,16616196,16599043,16582225,16565226,16548092,16530987,16513930,16496935,16479902,16462854,16445754,16428797,16411855,16394937,16377985,16361546,16345140,16328926,16312808,16296833,16281160,16265449,16249384,16233356,16217588,16201795,16185854,16169808,16153536,16137327,16121132,16104937,16088967,16072901,16057142,16041149,16025097,16008936,15992933,15977495,15961908,15946470,15931051,15915622,15900194,15884780,15869490,15854248,15839083,15823760,15808494,15793530,15778509,15763526,15748452,15733641,15719003,15704504,15690153,15675898,15661892,15647838,15633794,15620085,15606338,15592931,15579648,15566418]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked20 : Passed (verify rs 15554432 17054432 3244469 3556902 win20) := ⟨by decide +kernel⟩

private theorem seg20 : Through 17054432 3556902 :=
  next_segment rs table_ok 15554432 17054432 3244469 3556902 win20 seg19 checked20.ok

private def win21 : List ℕ := [18532444,18510377,18488395,18466702,18445142,18423879,18402923,18381943,18361073,18340308,18319831,18299531,18279159,18258941,18238981,18218350,18197619,18177042,18156521,18136308,18116127,18096282,18076227,18056272,18036638,18017042,17997393,17977826,17958197,17938673,17918938,17899567,17880120,17860543,17841048,17821898,17802925,17783860,17764777,17745842,17727056,17708227,17689541,17670774,17652112,17633728,17615334,17596831,17578475,17560048,17541918,17523664,17505457,17487494,17469441,17451076,17432702,17414342,17396207,17377928,17359635,17341644,17323294,17304790,17286564,17267941,17249509,17231005,17212262,17194046,17175882,17158202,17140297,17122900,17105445,17088110,17070924]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked21 : Passed (verify rs 17054432 18554432 3556902 3868998 win21) := ⟨by decide +kernel⟩

private theorem seg21 : Through 18554432 3868998 :=
  next_segment rs table_ok 17054432 18554432 3556902 3868998 win21 seg20 checked21.ok

private def win22 : List ℕ := [20028534,20002606,19976548,19950553,19924246,19897815,19871269,19844651,19818330,19792129,19765937,19739669,19713597,19687760,19661961,19636344,19610914,19585499,19560308,19535376,19510636,19485618,19461198,19436674,19412398,19388046,19363535,19339044,19314452,19290134,19265810,19241362,19216904,19192753,19168779,19144853,19121105,19097433,19073756,19049887,19026225,19002327,18978799,18955290,18931848,18908434,18885059,18862134,18839334,18816466,18793599,18770837,18747998,18725351,18702599,18680014,18657635,18635137,18612628,18590101,18568149]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked22 : Passed (verify rs 18554432 20054432 3868998 4181335 win22) := ⟨by decide +kernel⟩

private theorem seg22 : Through 20054432 4181335 :=
  next_segment rs table_ok 18554432 20054432 3868998 4181335 win22 seg21 checked22.ok

private def win23 : List ℕ := [21520246,21486007,21452256,21418454,21384785,21351082,21317361,21283869,21250536,21217274,21184501,21151967,21119472,21087327,21055583,21024185,20992835,20961585,20930435,20899320,20868309,20837625,20807342,20777486,20748018,20718756,20689897,20660735,20631526,20602671,20573663,20544612,20515690,20487122,20458488,20429824,20401822,20373825,20345794,20317993,20289861,20261897,20234216,20206702,20179265,20151914,20124870,20097926,20071471]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked23 : Passed (verify rs 20054432 21554432 4181335 4492758 win23) := ⟨by decide +kernel⟩

private theorem seg23 : Through 21554432 4492758 :=
  next_segment rs table_ok 20054432 21554432 4181335 4492758 win23 seg22 checked23.ok

private def win24 : List ℕ := [23013993,22973767,22933545,22893448,22853624,22813762,22774293,22734967,22695794,22656832,22617377,22578602,22539837,22500823,22461698,22422894,22384115,22345474,22307192,22269505,22232219,22194599,22157481,22120728,22084539,22049089,22014198,21979064,21943877,21909015,21873809,21838583,21803971,21769559,21735479,21701187,21666948,21632863,21598768,21564495]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked24 : Passed (verify rs 21554432 23054432 4492758 4804606 win24) := ⟨by decide +kernel⟩

private theorem seg24 : Through 23054432 4804606 :=
  next_segment rs table_ok 21554432 23054432 4492758 4804606 win24 seg23 checked24.ok

private def win25 : List ℕ := [24507036,24459615,24412511,24366010,24319441,24272705,24226353,24179933,24133446,24086749,24040693,23994594,23948519,23902813,23857519,23812115,23767132,23722719,23678632,23634938,23591445,23547909,23504971,23462240,23419820,23377438,23335755,23294126,23252376,23210425,23168628,23127142,23085924]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked25 : Passed (verify rs 23054432 24554432 4804606 5116307 win25) := ⟨by decide +kernel⟩

private theorem seg25 : Through 24554432 5116307 :=
  next_segment rs table_ok 23054432 24554432 4804606 5116307 win25 seg24 checked25.ok

private def win26 : List ℕ := [25998058,25942169,25886490,25830993,25775611,25720268,25665030,25610251,25555871,25501787,25447947,25394458,25341663,25289433,25237485,25185418,25133854,25082840,25032138,24981489,24930768,24880310,24830408,24780731,24731725,24682484,24634110,24585616]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked26 : Passed (verify rs 24554432 26054432 5116307 5427586 win26) := ⟨by decide +kernel⟩

private theorem seg26 : Through 26054432 5427586 :=
  next_segment rs table_ok 24554432 26054432 5116307 5427586 win26 seg25 checked26.ok

private def win27 : List ℕ := [27491681,27429292,27366763,27304412,27242621,27181606,27121348,27061315,27001412,26941379,26881293,26820982,26760839,26700912,26641598,26582676,26524310,26465891,26407401,26348901,26291287,26233318,26175997,26118876,26061818]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked27 : Passed (verify rs 26054432 27554432 5427586 5739408 win27) := ⟨by decide +kernel⟩

private theorem seg27 : Through 27554432 5739408 :=
  next_segment rs table_ok 26054432 27554432 5427586 5739408 win27 seg26 checked27.ok

private def win28 : List ℕ := [28983254,28912779,28842941,28773246,28703135,28634308,28565735,28497631,28430461,28363909,28297160,28230694,28164655,28098730,28033146,27968462,27903538,27838438,27773447,27708960,27644668,27581043]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked28 : Passed (verify rs 27554432 29054432 5739408 6050802 win28) := ⟨by decide +kernel⟩

private theorem seg28 : Through 29054432 6050802 :=
  next_segment rs table_ok 27554432 29054432 5739408 6050802 win28 seg27 checked28.ok

private def win29 : List ℕ := [30477250,30400524,30324383,30248452,30172914,30097342,30022384,29947732,29872840,29797748,29722282,29647438,29572676,29498417,29424704,29351709,29279404,29206635,29134292,29062930]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked29 : Passed (verify rs 29054432 30554432 6050802 6362702 win29) := ⟨by decide +kernel⟩

private theorem seg29 : Through 30554432 6362702 :=
  next_segment rs table_ok 29054432 30554432 6050802 6362702 win29 seg28 checked29.ok

private def win30 : List ℕ := [31966749,31879452,31792844,31706303,31620222,31535018,31449790,31365893,31282749,31200241,31118150,31037142,30957097,30878402,30800450,30722919,30645403,30568011]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked30 : Passed (verify rs 30554432 32054432 6362702 6673663 win30) := ⟨by decide +kernel⟩

private theorem seg30 : Through 32054432 6673663 :=
  next_segment rs table_ok 30554432 32054432 6362702 6673663 win30 seg29 checked30.ok

private def win31 : List ℕ := [33457239,33361607,33265544,33170209,33075985,32982216,32888912,32796073,32704814,32613991,32523115,32432834,32343213,32253913,32165203,32076665]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def checked31 : Passed (verify rs 32054432 33554432 6673663 6984831 win31) := ⟨by decide +kernel⟩

private theorem seg31 : Through 33554432 6984831 :=
  next_segment rs table_ok 32054432 33554432 6673663 6984831 win31 seg30 checked31.ok

lemma peak : Q 30 X = C := seg8.1
lemma finite_case (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ 2^25) : Under j := seg31.2 j hj hn

section PrimeEstimate

/- A quantitative prime-counting estimate. We give the elementary
Chebyshev argument, keeping the endpoint errors explicit. -/
open Real Chebyshev
open ArithmeticFunction hiding log id

noncomputable def F (n : ℕ) := ∑ i ∈ range n, Real.log ((i+1 : ℕ) : ℝ)

lemma Fsum (n m : ℕ) (hm : m ≤ n) :
    F m = ∑ d ∈ Ioc 0 n, (↑(m/d) : ℝ) * Λ d := by
  have hh (i : ℕ) (hi : i ∈ range m) :
      Real.log ((i+1 : ℕ) : ℝ) =
        ∑ d ∈ Ioc 0 n, if d ∣ i+1 then Λ d else 0 := by
    have h := Finset.mem_range.mp hi
    have hset : (Ioc 0 n).filter (fun d => d ∣ i+1) = (i+1).divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      refine ⟨fun hd => ⟨hd.2,by omega⟩,?_⟩
      rintro ⟨hd,-⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega : 0 < i+1) hd).trans (by omega)⟩,hd⟩
    rw [← Finset.sum_filter, hset, vonMangoldt_sum]
  rw [F, Finset.sum_congr rfl hh, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Nat.card_multiples, nsmul_eq_mul]

lemma Fscaled (n k : ℕ) :
    F (n/k) = ∑ d ∈ Ioc 0 n, (↑(n/d/k) : ℝ) * Λ d := by
  rw [Fsum n _ (Nat.div_le_self n k)]
  exact Finset.sum_congr rfl (fun d _ => by
    rw [Nat.div_div_eq_div_mul, mul_comm k, ← Nat.div_div_eq_div_mul])

lemma cheb_integer (t : ℕ) (ht : 1 ≤ t) :
    (if t < 6 then 1 else 0 : ℕ) + t/2 + t/3 + t/5 ≤ t + t/30 := by
  split <;> omega

lemma cheb_step (n : ℕ) :
    ψ (n : ℝ) - ψ ((n/6 : ℕ) : ℝ) + F (n/2) + F (n/3) + F (n/5) ≤ F n + F (n/30) := by
  have hs : ψ ((n/6 : ℕ) : ℝ) = ∑ d ∈ Ioc 0 n, if d ≤ n/6 then Λ d else 0 := by
    rw [psi, Nat.floor_natCast, ← Finset.sum_filter]
    have he : (Ioc 0 n).filter (fun d => d ≤ n/6) = Ioc 0 (n/6) := by
      ext
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [he]
  rw [hs, psi, Nat.floor_natCast, Fscaled n 2, Fscaled n 3, Fscaled n 5, Fscaled n 30,
    Fsum n n le_rfl, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have ⟨hd0,hd1⟩ := Finset.mem_Ioc.mp hd
  have h1 : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa)
  have h2 := cheb_integer (n/d) h1
  have he : d ≤ n/6 ↔ 6 ≤ n/d := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 6), Nat.le_div_iff_mul_le hd0, mul_comm]
  have hv : 0 ≤ Λ d := vonMangoldt_nonneg
  by_cases h : d ≤ n/6
  · rw [if_pos h, sub_self, zero_add, ← add_mul, ← add_mul, ← add_mul]
    rw [if_neg (not_lt.mpr (he.mp h)), zero_add] at h2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hv
  · rw [if_neg h, sub_zero]
    have h3 := lt_of_not_ge (mt he.mpr h)
    rw [if_pos h3] at h2
    have h4 : (1:ℝ) + ↑(n/d/2) + ↑(n/d/3) + ↑(n/d/5) ≤ ↑(n/d) + ↑(n/d/30) := by
      exact_mod_cast h2
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h4 hv

noncomputable def S (t : ℝ) := t * Real.log t - t

lemma S_diff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (y-x)*Real.log x ≤ S y - S x ∧ S y - S x ≤ (y-x)*Real.log y := by
  have e (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      b * (Real.log a - Real.log b) ≤ a-b := by
    have hl := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hl
    have h := mul_le_mul_of_nonneg_left hl hb.le
    rwa [mul_sub b (a/b) 1, mul_div_cancel₀ _ hb.ne', mul_one] at h
  unfold S
  constructor <;> linarith [e x y hx hy, e y x hy hx]

lemma F_nat (n : ℕ) (hn : 0 < n) :
    S n ≤ F n ∧ F n ≤ S n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [S,F]
  | succ n hn ih =>
    have hs : F (n+1) = F n + Real.log (↑(n+1 : ℕ)) := Finset.sum_range_succ _ _
    have hd := S_diff n (↑(n+1 : ℕ)) (by positivity) (by positivity)
    rw [hs]
    rw [Nat.cast_add_one, add_sub_cancel_left] at hd
    rw [Nat.cast_add_one]
    constructor <;> linarith

lemma F_approx (x : ℝ) (hx : 1 ≤ x) :
    S x - Real.log x ≤ F ⌊x⌋₊ ∧ F ⌊x⌋₊ ≤ S x + 1 + Real.log x := by
  have hx0 : 0 < x := by linarith
  have h := Nat.floor_le hx0.le
  have h' := Nat.lt_floor_add_one x
  have hp : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hf := F_nat _ hp
  have ha : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hp
  have hd := S_diff ⌊x⌋₊ x (by linarith) hx0
  have h1 := Real.log_le_log (by linarith) h
  have h2 := Real.log_nonneg hx
  have h3 := Real.log_nonneg ha
  constructor <;> nlinarith

lemma F_div (n k : ℕ) (hp : 0 < k) (hk : k ≤ n) :
    S ((n:ℝ)/k) - Real.log n ≤ F (n/k) ∧
      F (n/k) ≤ S ((n:ℝ)/k) + 1 + Real.log n := by
  have h1 : 1 ≤ (n:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hk)
  have h2 : (n:ℝ)/k ≤ n := div_le_self (by positivity) (by exact_mod_cast hp : 1 ≤ (k:ℝ))
  have h3 := Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) h2
  have hh := F_approx _ h1
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hh
  constructor <;> linarith

lemma logK :
    14*Real.log 2 + 9*Real.log 3 + 5*Real.log 5 ≤ (30:ℝ)*0.9215 := by
  have hn : ((2^14 * 3^9 * 5^5)^50 : ℕ) ≤ 2^1994 := by decide +kernel
  have hr : ((2^14 * 3^9 * 5^5)^50 : ℝ) ≤ 2^1994 := by exact_mod_cast hn
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hh
  push_cast at hh
  linarith [Real.log_two_lt_d9]

lemma logK_scale (x : ℝ) (hx : 0 < x) :
    S x + S (x/30) - S (x/2) - S (x/3) - S (x/5) ≤ 0.9215*x := by
  have hl : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  unfold S
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),hl]
  linarith [mul_le_mul_of_nonneg_right logK hx.le]

lemma psi_step (n : ℕ) (hn : 30 ≤ n) :
    ψ (n : ℝ) ≤ ψ ((n/6 : ℕ) : ℝ) + 0.9215*n + 2 + 5 * Real.log n := by
  have h2 := (F_div n 2 (by decide) (by omega)).1
  have h3 := (F_div n 3 (by decide) (by omega)).1
  have h5 := (F_div n 5 (by decide) (by omega)).1
  have h1 := (F_nat n (by omega)).2
  have h30 := (F_div n 30 (by decide) hn).2
  push_cast at h2 h3 h5 h30
  linarith [cheb_step n, logK_scale n (by positivity)]

open Real Chebyshev
open ArithmeticFunction hiding log id

lemma pi_le_n (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])

lemma psi_quad (n : ℕ) :
    ψ (n:ℝ) ≤ 1.106*n + 8*(1 + Real.log n)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl := Real.log_natCast_nonneg n
    by_cases hn : n < 30
    · have hx : (n:ℝ) ≤ 30 := by exact_mod_cast hn.le
      have hh : (n.primeCounting:ℝ) ≤ n := by exact_mod_cast pi_le_n n
      refine le_trans (psi_le_primeCounting_mul_log n) ?_
      nlinarith [sq_nonneg (Real.log n - 1), mul_le_mul_of_nonneg_right hh hl,
        mul_le_mul_of_nonneg_right hx hl, Nat.cast_nonneg (α := ℝ) n]
    · have h : 30 ≤ n := by omega
      have hv : 1 ≤ (n/6 : ℕ) := by omega
      have ht : 6 * (↑(n/6 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 6*(n/6) ≤ n)
      have hx : 0 < (↑(n/6 : ℕ) : ℝ) := by exact_mod_cast hv
      have h4 := Real.log_le_log (show 0 < 2^2 * (↑(n/6 : ℕ) : ℝ) by positivity)
        (show 2^2 * (↑(n/6 : ℕ) : ℝ) ≤ n by linarith)
      rw [Real.log_mul (by norm_num) hx.ne',Real.log_pow] at h4
      push_cast at h4
      have h5 : 1 + Real.log (n/6 : ℕ) ≤ Real.log n := by linarith [Real.log_two_gt_d9]
      have h6 : (1 + Real.log (n/6 : ℕ))^2 ≤ (Real.log n)^2 :=
        pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (n/6)]) h5 _
      linarith [psi_step n h, ih (n/6) (by omega), Nat.cast_nonneg (α := ℝ) n]

lemma log2048 : (7.6:ℝ) < Real.log 2048 ∧ Real.log 2048 < 8 := by
  rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

lemma log_sqrt_bound (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 14 + Real.sqrt x/1024 := by
  have hs := Real.sqrt_pos.2 hx
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x/2048 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h
  linarith [log2048.2]

lemma theta_linear (n : ℕ) : θ (n:ℝ) ≤ 1.107*n + 4000 := by
  by_cases e : n = 0
  · simp [e,theta_zero]
  have hs := log_sqrt_bound n (by positivity)
  have hh := Real.log_natCast_nonneg n
  have ht : (1 + Real.log n)^2 ≤ (15 + Real.sqrt n/1024)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hv : (15 + Real.sqrt n/1024)^2 ≤ 450 + 2 * (Real.sqrt n/1024)^2 :=
    by nlinarith [sq_nonneg (15 - Real.sqrt n/1024)]
  refine le_trans (theta_le_psi _) ?_
  linarith [psi_quad n, Real.sq_sqrt (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]

noncomputable def discrepancy (n : ℕ) : ℝ := n.primeCounting * Real.log n - θ n

lemma discrepancy_succ (n : ℕ) :
    discrepancy (n+1) = discrepancy n + n.primeCounting *
      (Real.log (↑(n+1 : ℕ)) - Real.log n) := by
  simp only [discrepancy, theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split
  · rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n),
      Finset.sum_insert (Nat.notMem_primesLE n), Nat.cast_add_one]
    ring
  · ring

lemma log_delta (x : ℝ) (hx : 0 < x) :
    x * (Real.log (x+1) - Real.log x) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x ((x+1)/x) 1, mul_div_cancel₀ _ hx.ne',mul_one] at he
  linarith

lemma discrepancy_le_n (n : ℕ) : discrepancy n ≤ n := by
  induction n with
  | zero => simp [discrepancy,theta_zero]
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp [discrepancy,theta_one]
    have hp : 0 < (n:ℝ) := by positivity
    have hh : (n.primeCounting:ℝ) ≤ n := by exact_mod_cast pi_le_n n
    have hl : 0 ≤ Real.log ((n:ℝ)+1) - Real.log n :=
      sub_nonneg.mpr (Real.log_le_log hp (by linarith))
    rw [discrepancy_succ, Nat.cast_add_one]
    exact add_le_add ih ((mul_le_mul_of_nonneg_right hh hl).trans (log_delta _ hp))

open Real Chebyshev

lemma log_large {x : ℝ} (hx : 2048 ≤ x) : 7.6 < Real.log x :=
  lt_of_lt_of_le log2048.1 (Real.log_le_log (by norm_num) hx)

noncomputable def potential (x : ℝ) :=
  1.107*1.2*x/(Real.log x - 1.2) + 1000*Real.log x - 4000

lemma pi_of_discrepancy (n : ℕ) (hn : 2048 ≤ n) (hd : discrepancy n ≤ potential n) :
    (n.primeCounting : ℝ) ≤ 1.107*n/(Real.log n - 1.2) + 1000 := by
  have hl := log_large (by exact_mod_cast hn : 2048 ≤ (n:ℝ))
  have h : 0 < Real.log n := by linarith
  have e : 1.107*n/(Real.log n - 1.2)*Real.log n =
      1.107*n + 1.107*1.2*n/(Real.log n - 1.2) := by
    have he : Real.log n - 1.2 ≠ 0 := by linarith
    field_simp
    ring
  unfold discrepancy potential at hd
  apply le_of_mul_le_mul_right _ h
  rw [add_mul,e]
  linarith [theta_linear n]

lemma potential_step (x : ℝ) (hx : 2048 ≤ x) :
    potential x + (1.107*x/(Real.log x - 1.2) + 1000) *
      (Real.log (x+1) - Real.log x) ≤ potential (x+1) := by
  have hl := log_large hx
  have hp : 0 < x := by linarith
  have h' := Real.log_le_log hp (show x ≤ x+1 by linarith)
  let d := Real.log (x+1) - Real.log x
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have he : x*d ≤ 1 := log_delta x hp
  have he' : d ≤ 0.001 := by nlinarith
  have hQ : 0 < Real.log x-1.2 := by linarith
  have hQ' : 0 < Real.log (x+1)-1.2 := by linarith
  have ht : 1.107*x/(Real.log x-1.2) * d ≤ 1.107/(Real.log x-1.2) := by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hQ]
    linarith
  have hu : 1.107*1.2*x/(Real.log x-1.2) + 1.107/(Real.log x-1.2) ≤
      1.107*1.2*(x+1)/(Real.log (x+1)-1.2) := by
    rw [← add_div, div_le_div_iff₀ hQ hQ']
    dsimp [d] at he he'
    linarith
  unfold potential
  rw [add_mul]
  dsimp [d] at ht
  linarith

lemma discrepancy_bound (n : ℕ) (hn : 2048 ≤ n) :
    discrepancy n ≤ potential n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine le_trans (discrepancy_le_n _) ?_
    unfold potential
    norm_num only [Nat.cast_ofNat]
    have hl := log2048.1
    have he : (0:ℝ) ≤ 1.107*1.2*2048/(Real.log 2048-1.2) :=
      div_nonneg (by norm_num) (by linarith)
    linarith
  | succ n hn ih =>
    have hx : 2048 ≤ (n:ℝ) := by exact_mod_cast hn
    have hv := Real.log_le_log (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ n+1 by linarith)
    rw [discrepancy_succ,Nat.cast_add_one]
    exact le_trans (add_le_add ih (mul_le_mul_of_nonneg_right (pi_of_discrepancy n hn ih)
      (sub_nonneg.mpr hv))) (potential_step _ hx)

lemma log_tangent (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 25*Real.log 2 + x/2^25 - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/2^25 by positivity)
  rw [Real.log_div hx.ne' (by positivity),Real.log_pow] at h
  push_cast at h
  linarith

lemma pi_bound (n : ℕ) (hn : 2^25 ≤ n) :
    (n.primeCounting : ℝ) ≤ 1.108*n/(Real.log n - 1.2) := by
  have hh : 2048 ≤ n := by omega
  have hx : (2:ℝ)^25 ≤ n := by exact_mod_cast hn
  have ht := log_large (show 2048 ≤ (n:ℝ) by linarith)
  have hv := log_tangent n (by linarith)
  refine le_trans (pi_of_discrepancy _ hh (discrepancy_bound _ hh)) ?_
  have he : 0 < Real.log n - 1.2 := by linarith
  rw [le_div_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
  linarith [Real.log_two_lt_d9]

end PrimeEstimate

section TripleBound

/- Order the three prime factors in all six ways. This supports both the
logarithmic tail estimate and the discrete convolution certificates. -/
open Real Chebyshev

def triples {α : Type} (s : Finset α) := s ×ˢ (s ×ˢ s)
def distinct3 {α : Type} (z : α × α × α) := z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2
def val3 (z : ℕ × ℕ × ℕ) := z.1 * (z.2.1 * z.2.2)
def triSet (n : ℕ) := (triples n.primesLE).filter (fun z => val3 z ≤ n ∧
    z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2)
def orders (p q r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(p,q,r),(p,r,q),(q,p,r),(q,r,p),(r,p,q),(r,q,p)}

lemma orders_size {p q r : ℕ} (h : p < q) (k : q < r) :
    (orders p q r).card = 6 := by
  have t := h.trans k
  simp [orders, h.ne, h.ne', k.ne, k.ne', t.ne, t.ne']

lemma orders_sum {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p < q) (k : q < r) :
    ∑ z ∈ orders p q r, Real.log z.2.2 = 2 * Real.log (↑(p*(q*r) : ℕ)) := by
  have t := h.trans k
  simp [orders, Finset.sum_insert, h.ne, h.ne', k.ne, k.ne', t.ne, t.ne',
    Real.log_mul, hp.ne_zero, hq.ne_zero, hr.ne_zero]
  ring

lemma orders_sub (n p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : p < q) (k : q < r) (hn : p*(q*r) ≤ n) :
    orders p q r ⊆ (triSet n).filter (fun z => val3 z = p*(q*r)) := by
  have t := h.trans k
  have hp' : p ∈ n.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.le_mul_of_pos_right _ (Nat.mul_pos hq.pos hr.pos)).trans hn,hp⟩
  have he := (Nat.le_mul_of_pos_left (q*r) hp.pos).trans hn
  have hq' : q ∈ n.primesLE := Nat.mem_primesLE.mpr ⟨(Nat.le_mul_of_pos_right _ hr.pos).trans he,hq⟩
  have hr' : r ∈ n.primesLE := Nat.mem_primesLE.mpr ⟨(Nat.le_mul_of_pos_left _ hq.pos).trans he,hr⟩
  intro z hz
  simp only [orders, Finset.mem_insert, Finset.mem_singleton] at hz
  have hv : val3 z = p*(q*r) := by
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [val3] <;> ac_rfl
  simp only [triSet, Finset.mem_filter, triples, Finset.mem_product, hv, hn, and_true, true_and]
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [hp',hq',hr',h.ne,h.ne',k.ne,k.ne',t.ne,t.ne']

noncomputable def V (n : ℕ) := ∑ m ∈ selected n, Real.log m

lemma tri_count (n : ℕ) : 6 * Q 30 n ≤ (triSet n).card := by
  change 6 * (selected n).card ≤ _
  calc
    _ = ∑ _m ∈ selected n, 6 := by simp [mul_comm]
    _ ≤ ∑ m ∈ selected n, ((triSet n).filter fun z => val3 z = m).card := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hm
      obtain ⟨p,_,hp,⟨q,r,hq,hr,hpq,hqr,rfl⟩,rfl⟩ :=
        triple_factor (Finset.mem_Icc.mp h).1 h'
      rw [← orders_size hpq hqr]
      exact Finset.card_le_card (orders_sub n p q r hp hq hr hpq hqr (Finset.mem_Icc.mp h).2)
    _ ≤ _ := by
      have h := Finset.sum_fiberwise_eq_sum_filter (triSet n) (selected n) val3 (fun _ => (1:ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      rw [h]
      exact Finset.card_filter_le _ _

lemma tri_sum (n : ℕ) :
    2* V n ≤ ∑ z ∈ triSet n, Real.log z.2.2 := by
  rw [V, Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ selected n, ∑ z ∈ triSet n with val3 z = m, Real.log z.2.2 := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hm
      obtain ⟨p,_,hp,⟨q,r,hq,hr,hpq,hqr,rfl⟩,rfl⟩ :=
        triple_factor (Finset.mem_Icc.mp h).1 h'
      rw [← orders_sum hp hq hr hpq hqr]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (orders_sub n p q r hp hq hr hpq hqr (Finset.mem_Icc.mp h).2)
        (fun _ _ _ => Real.log_natCast_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Real.log_natCast_nonneg _)

noncomputable def H (n : ℕ) := ∑ p ∈ n.primesLE, (p:ℝ)⁻¹

lemma V_bound (n : ℕ) : 2 * V n ≤ Real.log 4*n * (H n)^2 := by
  refine (tri_sum n).trans ?_
  have he : (∑ z ∈ triSet n, Real.log z.2.2) ≤
      ∑ z ∈ triples n.primesLE, if val3 z ≤ n then Real.log z.2.2 else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩)
      (fun _ _ _ => Real.log_natCast_nonneg _)
  refine he.trans ?_
  rw [triples, Finset.sum_product, H, pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have pp := (Nat.mem_primesLE.mp hp).2
  have pq := (Nat.mem_primesLE.mp hq).2
  have ht : (n.primesLE.filter (fun r => val3 (p,q,r) ≤ n)) = (n/(p*q)).primesLE := by
    apply Finset.ext
    intro r
    rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_div_iff_mul_le (Nat.mul_pos pp.pos pq.pos)]
    dsimp only [val3]
    rw [mul_comm r, mul_assoc]
    have hm := Nat.le_mul_of_pos_left r pq.pos
    have hu := Nat.le_mul_of_pos_left (q*r) pp.pos
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hm.trans (hu.trans h.1),h.2⟩,h.1⟩⟩
  rw [← Finset.sum_filter, ht, ← theta_eq_sum_primesLE_log]
  have h1 := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (n/(p*q)))
  have h2 : (↑(n/(p*q)) : ℝ) ≤ (n:ℝ)/(p*q) := by
    rw [le_div_iff₀ (by exact_mod_cast (Nat.mul_pos pp.pos pq.pos))]
    exact_mod_cast Nat.div_mul_le_self n (p*q)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num))).trans_eq
    (by rw [div_eq_mul_inv,mul_inv]; ring))

open Real Chebyshev

lemma theta_coarse (x : ℝ) (hx : 0 ≤ x) : θ x ≤ 1.39*x := by
  refine le_trans (theta_le_log4_mul_x hx) (mul_le_mul_of_nonneg_right ?_ hx)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma log_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y-x ≤ y*(Real.log y - Real.log x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x/y) 1, mul_div_cancel₀ _ hy.ne', mul_one] at hh
  linarith

lemma log_log_step (x : ℝ) (hx : 1 < x) :
    (1:ℝ) / ((x+1)*Real.log (x+1)) ≤ Real.log (Real.log (x+1)) - Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hx' : 1 < x+1 := by linarith
  have hl := Real.log_pos hx
  have hl' := Real.log_pos hx'
  rw [div_le_iff₀ (by positivity)]
  have he := log_lower x (x+1) hx0 (by positivity)
  have he' := log_lower _ _ hl hl'
  linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ x+1 by linarith)]

noncomputable def U (n : ℕ) := H n - θ n / ((n:ℝ)*Real.log n)

lemma U_succ (n : ℕ) (hn : 1 < n) :
    U (n+1) = H n - θ n / ((↑(n+1 : ℕ):ℝ)*Real.log (↑(n+1 : ℕ))) := by
  have h : 0 < (↑(n+1 : ℕ) : ℝ) := by positivity
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega) : 1 < (↑(n+1 : ℕ) : ℝ))
  simp only [U,H,theta_eq_sum_primesLE_log,Nat.primesLE_succ]
  split
  · rw [Finset.sum_insert (Nat.notMem_primesLE n), Finset.sum_insert (Nat.notMem_primesLE n),
      add_div, show Real.log (↑(n+1 : ℕ)) / ((↑(n+1 : ℕ):ℝ)*Real.log (↑(n+1 : ℕ))) =
        (↑(n+1 : ℕ) : ℝ)⁻¹ by field_simp]
    ring
  · rfl

lemma U_step (n : ℕ) (hn : 1 < n) :
    U (n+1) + 1.39 / Real.log (↑(n+1 : ℕ)) ≤
      U n + 1.39 / Real.log n +
      1.39*(Real.log (Real.log (↑(n+1 : ℕ))) - Real.log (Real.log n)) := by
  have hx : 1 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hx
  have hl' := Real.log_pos (show (1:ℝ) < n+1 by linarith)
  have hd : 0 ≤ (1:ℝ)/(n*Real.log n) - 1/((n+1)*Real.log ((n:ℝ)+1)) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (by linarith) (Real.log_le_log h0 (by linarith)) hl.le (by positivity)
  have hh := mul_le_mul_of_nonneg_right (theta_coarse _ h0.le) hd
  have he : 1.39 * (n:ℝ) *
      (1 / (n * Real.log n) - 1 / ((n+1)*Real.log ((n:ℝ)+1))) =
      1.39 / Real.log n - 1.39 / Real.log ((n:ℝ)+1) + 1.39*(1/((n+1)*Real.log ((n:ℝ)+1))) := by
    field_simp
    ring
  rw [he,mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one] at hh
  rw [U_succ n hn,Nat.cast_add_one,U]
  linarith [log_log_step n hx]

lemma log16 : 2.77 < Real.log 16 ∧ Real.log 16 < 2.78 := by
  rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

lemma H16 : H 16 ≤ 1.35 := by
  have he : Nat.primesLE 16 = {2,3,5,7,11,13} := by decide
  rw [H,he]
  norm_num [Finset.sum_insert]

lemma U_bound (n : ℕ) (hn : 16 ≤ n) :
    U n + 1.39 / Real.log n ≤ 0.6 + 1.39 * Real.log (Real.log n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    unfold U
    norm_num only [Nat.cast_ofNat]
    have hl := log16.1
    have hu := log16.2
    have hx := log_lower 2 (Real.log 16) (by norm_num) (by linarith)
    have hlog : 0.95 ≤ Real.log (Real.log 16) := by
      by_contra! h
      nlinarith [Real.log_two_gt_d9]
    have h' : (1.39:ℝ) / Real.log 16 ≤ 0.51 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hz : 0 ≤ θ 16 / (16*Real.log 16) :=
      div_nonneg (theta_nonneg _) (by linarith)
    linarith [H16]
  | succ n hn ih =>
    linarith [U_step n (by omega)]

lemma H_bound (n : ℕ) (hn : 16 ≤ n) :
    H n ≤ 0.6 + 1.39 * Real.log (Real.log n) := by
  have hx : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h0 : 0 < (n:ℝ) := by linarith
  have hl := Real.log_pos hx
  refine le_trans ?_ (U_bound n hn)
  have he := div_le_div_of_nonneg_right (theta_coarse _ h0.le)
    (show 0 ≤ (n:ℝ)*Real.log n by positivity)
  have he' : (1.39:ℝ)*n/(n*Real.log n) = 1.39/Real.log n := by field_simp
  rw [he'] at he
  unfold U
  linarith

open Real Chebyshev

lemma H_log (n : ℕ) (hn : 16 ≤ n) (hl : 256 ≤ Real.log n) :
    Real.log 4 * (H n)^2 ≤ 2 * ((C:ℝ)/X) * (Real.log n - 1) := by
  let t := Real.sqrt (Real.log n)
  have ht : 16 ≤ t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have he : t^2 = Real.log n := Real.sq_sqrt (by linarith)
  have h := Real.log_le_sub_one_of_pos (show 0 < t/16 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h
  have hh : Real.log (Real.log n) = 2*Real.log t := by
    conv_lhs => rw [← he,Real.log_pow]
    norm_num
  have hb : H n ≤ 0.53*t := by linarith [H_bound n hn,log16.2]
  have hp : 0 ≤ H n := Finset.sum_nonneg fun _ _ => by positivity
  have h2 := pow_le_pow_left₀ hp hb 2
  have h4 : Real.log 4 ≤ 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  refine le_trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)) ?_
  rw [mul_pow,he] at h2
  norm_num only [C,X,Nat.cast_ofNat]
  linarith

noncomputable def gap (n : ℕ) : ℝ := Q 30 n * Real.log n - V n

lemma selected_succ (n : ℕ) :
    selected (n+1) = if sig (n+1) = sig 30 then insert (n+1) (selected n) else selected n := by
  ext m
  have hm : 1 ≤ n+1 := by omega
  split <;> simp only [selected, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] <;> grind

lemma gap_step (n : ℕ) :
    gap (n+1) = gap n + (Q 30 n:ℝ) * (Real.log (↑(n+1 : ℕ)) - Real.log n) := by
  have h : n+1 ∉ selected n := by simp [selected]
  change ((selected (n+1)).card:ℝ) * Real.log (↑(n+1 : ℕ)) - V (n+1) =
    ((selected n).card:ℝ) * Real.log n - V n +
      ((selected n).card:ℝ) * (Real.log (↑(n+1 : ℕ)) - Real.log n)
  rw [V,V,selected_succ]
  split
  · rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, Nat.cast_add_one]
    ring
  · ring

lemma gap_bound (n : ℕ) (hh : ∀ j < n, Q 30 j * X ≤ C*j) :
    gap n ≤ ((C:ℝ)/X)*n := by
  induction n with
  | zero => simp [gap,V,selected]
  | succ n ih =>
    have hC : 0 ≤ (C:ℝ)/X := by positivity
    have hX : 0 < (X:ℝ) := by norm_num [X]
    have h1 : (Q 30 n:ℝ) ≤ ((C:ℝ)/X)*n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hX]
      exact_mod_cast hh n (by omega)
    rw [gap_step,Nat.cast_add_one,mul_add,mul_one]
    refine add_le_add (ih (fun j hj => hh j (by omega))) ?_
    by_cases e : n = 0
    · simpa [e] using hC
    have hp : 0 < (n:ℝ) := by positivity
    have hl := Real.log_le_log hp (show (n:ℝ) ≤ n+1 by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl)) ?_
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (log_delta n hp) hC

lemma far_case (n : ℕ) (hn : 16 ≤ n) (hl : 256 ≤ Real.log n)
    (hh : ∀ j < n, Q 30 j * X ≤ C*j) : Q 30 n * X ≤ C*n := by
  have h1 := mul_le_mul_of_nonneg_right (H_log n hn hl) (Nat.cast_nonneg (α := ℝ) n)
  have h2 := V_bound n
  have h3 := gap_bound n hh
  unfold gap at h3
  have h4 : (Q 30 n:ℝ) ≤ ((C:ℝ)/X)*n := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log n by linarith)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num [X] : 0 < (X:ℝ))] at h4
  exact_mod_cast h4

/- Cubic inclusion-exclusion in a packed polynomial. The sum over ordered
triples is A^3; the three diagonals are AD, and their common intersection
has weight E. -/
section Cubic
variable {α : Type} [DecidableEq α]

def good (s : Finset α) := (triples s).filter
  (fun z => z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2)

def wt (f : α → ℕ) (z : α × α × α) := f z.1 * f z.2.1 * f z.2.2

lemma cubic_id (a b c : α) (v : ℕ) :
    (if a ≠ b ∧ a ≠ c ∧ b ≠ c then v else 0) +
      (if a = b then v else 0) + (if a = c then v else 0) + (if b = c then v else 0) =
      v + 2 * (if a = b ∧ b = c then v else 0) := by
  by_cases h : a = b
  · subst b
    by_cases h : a = c <;> simp [h] <;> omega
  · by_cases k : a = c
    · subst c
      simp [h,Ne.symm h]
    · by_cases t : b = c <;> simp [h,k,t]

omit [DecidableEq α] in
lemma cube_split (s : Finset α) (F : α × α × α → ℕ) :
    ∑ z ∈ triples s, F z = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F (a,b,c) := by
  rw [triples, Finset.sum_product]
  simp_rw [Finset.sum_product]

omit [DecidableEq α] in
lemma cube_all (s : Finset α) (f : α → ℕ) :
    ∑ z ∈ triples s, wt f z = (∑ a ∈ s, f a)^3 := by
  rw [cube_split]
  simp only [wt, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma cube_12 (s : Finset α) (f : α → ℕ) :
    (∑ z ∈ triples s, if z.1 = z.2.1 then wt f z else 0) =
      (∑ a ∈ s, f a^2)*(∑ a ∈ s, f a) := by
  rw [cube_split, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [wt, ← Finset.mul_sum, sq]
  · intro b _ hb
    simp [Ne.symm hb]

lemma cube_13 (s : Finset α) (f : α → ℕ) :
    (∑ z ∈ triples s, if z.1 = z.2.2 then wt f z else 0) =
      (∑ a ∈ s, f a^2)*(∑ a ∈ s, f a) := by
  rw [cube_split, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [wt, Finset.sum_ite_eq, if_pos ha]
  ring

lemma cube_23 (s : Finset α) (f : α → ℕ) :
    (∑ z ∈ triples s, if z.2.1 = z.2.2 then wt f z else 0) =
      (∑ a ∈ s, f a^2)*(∑ a ∈ s, f a) := by
  rw [cube_split, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [wt, Finset.sum_ite_eq, if_pos hb]
  ring

lemma cube_123 (s : Finset α) (f : α → ℕ) :
    (∑ z ∈ triples s, if z.1 = z.2.1 ∧ z.2.1 = z.2.2 then wt f z else 0) =
      ∑ a ∈ s, f a^3 := by
  rw [cube_split]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [wt, ha]
    ring
  · intro b _ hb
    simp [Ne.symm hb]

lemma cube (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a)^3 + 2*(∑ a ∈ s, f a^3) -
      3*(∑ a ∈ s, f a^2)*(∑ a ∈ s, f a) = ∑ z ∈ good s, wt f z := by
  have h := Finset.sum_congr (s₁ := triples s) rfl
    (fun z _ => cubic_id z.1 z.2.1 z.2.2 (wt f z))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cube_all, cube_12, cube_13, cube_23,
    cube_123] at h
  rw [good, Finset.sum_filter, ← h, mul_assoc 3]
  omega

end Cubic

abbrev Index := (i : ℕ) × ℕ
def slots (a : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (range M).sigma fun i => range (a i)

def powerWord (w t M : ℕ) (a : ℕ → ℕ) :=
  ∑ i ∈ range M, a i * (1 <<< (w*(t*i)))
def cubicWord (w M : ℕ) (a : ℕ → ℕ) :=
  let A := powerWord w 1 M a
  let D := powerWord w 2 M a
  let E := powerWord w 3 M a
  A^3 + 2*E - 3*D*A

def depth (z : Index × Index × Index) := z.1.1 + z.2.1.1 + z.2.2.1

lemma slots_power (w t M : ℕ) (a : ℕ → ℕ) :
    powerWord w t M a = ∑ z ∈ slots a M, ((2:ℕ)^(w*z.1))^t := by
  rw [slots, Finset.sum_sigma, powerWord]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.shiftLeft_eq, one_mul,
    ← pow_mul, mul_assoc, mul_comm t i]

lemma cubicWord_eq (w M : ℕ) (a : ℕ → ℕ) :
    cubicWord w M a = ∑ z ∈ good (slots a M), (2:ℕ)^(w*depth z) := by
  simp only [cubicWord, slots_power, pow_one]
  rw [cube]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [wt, depth, mul_add, pow_add]

lemma band_digit (w M e i : ℕ) (hw : 0 < w) (hi : i < M) :
    slice (w*i) w (2^(w*e) * grid w M) = if e ≤ i then 1 else 0 := by
  by_cases h : e ≤ i
  · have hh := slice_grid w M (i-e) 1 hw (by omega) (Nat.one_lt_two_pow hw.ne')
    rw [one_mul] at hh
    rw [if_pos h, show w*i = w*e + w*(i-e) by rw [← mul_add, Nat.add_sub_of_le h],
      ← zero_add (2^(w*e)*_), slice_low _ _ _ _ _ (by positivity)]
    exact hh
  · rw [if_neg h,mul_comm (2^(w*e)),shift_band]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)

lemma cumulative {β : Type} (s : Finset β) (f : β → ℕ) (w M : ℕ)
    (hw : 0 < w) (ht : s.card < 2^w) :
    ∀ i < M, slice (w*i) w ((∑ z ∈ s, 2^(w*f z)) * grid w M) =
      (s.filter fun z => f z ≤ i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i _; simp [slice]
  | @insert b s hb ih =>
    rw [Finset.card_insert_of_notMem hb] at ht
    specialize ih (by omega)
    intro i hi
    rw [Finset.sum_insert hb, add_mul, slice_add]
    · rw [band_digit _ _ _ _ hw hi, ih _ hi, Finset.card_filter, Finset.card_filter,
        Finset.sum_insert hb]
    · intro j hj
      rw [band_digit _ _ _ _ hw (hj.trans_lt hi), ih _ (hj.trans_lt hi)]
      have h := Finset.card_filter_le s (fun z => f z ≤ j)
      split <;> omega

lemma packed_count (w M i : ℕ) (a : ℕ → ℕ) (hw : 0 < w) (hi : i < M)
    (ht : (∑ j ∈ range M, a j)^3 < 2^w) :
    slice (w*i) w (cubicWord w M a * grid w M) =
      ((good (slots a M)).filter fun z => depth z ≤ i).card := by
  rw [cubicWord_eq]
  refine cumulative _ _ _ _ hw ?_ i hi
  refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
  rw [triples, Finset.card_product, Finset.card_product, slots, Finset.card_sigma]
  simp only [Finset.card_range]
  rwa [← mul_assoc, ← sq, ← pow_succ]

/- The cumulative majorant need not be monotone. A prime of rank m is
put at the first crossing of m. Different ranks give different slots. -/
def inc (c : ℕ → ℕ) (i : ℕ) := c (i+1) - c i
def Major (R : ℝ) (M : ℕ) (c : ℕ → ℕ) :=
  c 0 = 0 ∧ ∀ j ≤ M, ∀ p : ℕ, (p:ℝ) < R^j → p.primeCounting ≤ c j

lemma crossing (c : ℕ → ℕ) (m M : ℕ) (h0 : c 0 < m) (h : m ≤ c M) :
    ∃ i < M, c i < m ∧ m ≤ c (i+1) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases he : c M < m
    · exact ⟨M,by omega,he,h⟩
    obtain ⟨i,hi,hc⟩ := ih (by omega)
    exact ⟨i,by omega,hc⟩

lemma pi_strict {p q : ℕ} (hq : q.Prime) (h : p < q) : p.primeCounting < q.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  refine ⟨Nat.primesLE_mono h.le,fun e => ?_⟩
  exact h.not_ge (Nat.mem_primesLE.mp (e (Nat.mem_primesLE.mpr ⟨le_rfl,hq⟩))).1

lemma place (n M : ℕ) (c : ℕ → ℕ) (R : ℝ) (hM : Major R M c) (hn : (n:ℝ) < R^M) :
    ∃ f : ℕ → Index, (∀ p ∈ n.primesLE, f p ∈ slots (inc c) M ∧ R^(f p).1 ≤ p) ∧
      Set.InjOn f ↑n.primesLE := by
  have ex (p : ℕ) (hp : p ∈ n.primesLE) :
      ∃ z ∈ slots (inc c) M, R^z.1 ≤ (p:ℝ) ∧ p.primeCounting = c z.1 + z.2 + 1 := by
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    have h3 := pi_strict h2 h2.pos
    have ht : (p:ℝ) < R^M := lt_of_le_of_lt (by exact_mod_cast h1) hn
    obtain ⟨i,hi,h4,h5⟩ := crossing c p.primeCounting M
      (by rw [hM.1]; omega) (hM.2 M le_rfl p ht)
    refine ⟨⟨i,p.primeCounting-c i-1⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr ?_⟩,?_,?_⟩
    · dsimp only [inc]
      omega
    · exact le_of_not_gt (fun e => h4.not_ge (hM.2 i hi.le p e))
    · dsimp only
      omega
  choose! f hf hg using ex
  refine ⟨f,fun p h => ⟨hf p h,(hg p h).1⟩,?_⟩
  intro p hp q hq e
  have he := (hg p hp).2
  rw [e, ← (hg q hq).2] at he
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim ((pi_strict (Nat.mem_primesLE.mp hq).2 h).ne he)
  · exact h
  · exact False.elim ((pi_strict (Nat.mem_primesLE.mp hp).2 h).ne he.symm)

lemma slots_cover (n M k : ℕ) (c : ℕ → ℕ) (R : ℝ) (hR : 1 < R)
    (hM : Major R M c) (hk : k < M) (hn : (n:ℝ) < R^(k+1)) :
    6 * Q 30 n ≤ ((good (slots (inc c) M)).filter fun z => depth z ≤ k).card := by
  obtain ⟨f,hm,hf⟩ := place n M c R hM (hn.trans_le (pow_le_pow_right₀ hR.le hk))
  refine (tri_count n).trans <| Finset.card_le_card_of_injOn
    (fun z => (f z.1,f z.2.1,f z.2.2)) ?_ ?_
  · rintro ⟨p,q,r⟩ h
    change (p,q,r) ∈ triSet n at h
    rw [triSet, Finset.mem_filter, triples, Finset.mem_product] at h
    dsimp only [val3] at h
    rw [Finset.mem_product] at h
    obtain ⟨⟨hp,hq,hr⟩,ht,hpq,hpr,hqr⟩ := h
    obtain ⟨mp,ap⟩ := hm p hp
    obtain ⟨mq,aq⟩ := hm q hq
    obtain ⟨mr,ar⟩ := hm r hr
    change (f p,f q,f r) ∈ _ 
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mp, Finset.mem_product.mpr ⟨mq,mr⟩⟩,fun e => hpq (hf hp hq e),
      fun e => hpr (hf hp hr e),fun e => hqr (hf hq hr e)⟩,?_⟩
    change (f p).1 + (f q).1 + (f r).1 ≤ k
    apply Nat.le_of_lt_succ
    apply (pow_lt_pow_iff_right₀ hR).mp
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add,pow_add,mul_assoc]
    have h0 := zero_lt_one.trans hR
    exact (mul_le_mul ap (mul_le_mul aq ar (by positivity) (by positivity))
      (by positivity) (by positivity)).trans (by exact_mod_cast ht)
  · rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ h' e
    change (a,b,c) ∈ triSet n at h
    change (p,q,r) ∈ triSet n at h'
    rw [triSet, Finset.mem_filter, triples, Finset.mem_product] at h h'
    dsimp only at h h'
    rw [Finset.mem_product] at h h'
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨hf h.1.1 h'.1.1 e.1, hf h.1.2.1 h'.1.2.1 e.2.1, hf h.1.2.2 h'.1.2.2 e.2.2⟩

end TripleBound

/- Fixed-point outward rounding of the endpoints. -/
def scale : ℕ := 10^10
def up (h : ℕ) : ℕ → ℕ
  | 0 => scale
  | j+1 => (up h j * 1001^h + (1000^h-1))/1000^h
def dn (h : ℕ) : ℕ → ℕ
  | 0 => scale
  | j+1 => (dn h j * 1001^h)/1000^h
noncomputable def ratio (h : ℕ) : ℝ := ((1001:ℝ)/1000)^h

lemma scale_pos : 0 < scale := by decide

lemma ratio_gt (h : ℕ) (hh : 0 < h) : 1 < ratio h :=
  one_lt_pow₀ (by norm_num) hh.ne'

lemma up_ceil (num den : ℕ) (hd : 0 < den) :
    num ≤ (num+(den-1))/den * den := by
  have hm := Nat.mod_lt (num+(den-1)) hd
  have he := Nat.div_add_mod' (num+(den-1)) den
  omega

lemma up_bound (h j : ℕ) : ratio h ^ j * scale ≤ (up h j : ℝ) := by
  induction j with
  | zero => simp [up]
  | succ j ih =>
    have h1 : (up h j : ℝ) * (1001:ℝ)^h ≤ ↑(up h (j+1)) * (1000:ℝ)^h := by
      exact_mod_cast up_ceil (up h j * 1001^h) (1000^h) (by positivity)
    rw [show ratio h = (1001:ℝ)^h/1000^h by rw [ratio,div_pow]] at ih
    rw [pow_succ, mul_right_comm, show ratio h = (1001:ℝ)^h/1000^h by rw [ratio,div_pow],
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans h1

lemma dn_bound (h j : ℕ) : (dn h j : ℝ) ≤ ratio h ^ j * scale := by
  induction j with
  | zero => simp [dn]
  | succ j ih =>
    have h1 : ↑(dn h (j+1)) * (1000:ℝ)^h ≤ (dn h j : ℝ) * (1001:ℝ)^h := by
      exact_mod_cast Nat.div_mul_le_self (dn h j * 1001^h) (1000^h)
    rw [show ratio h = (1001:ℝ)^h/1000^h by rw [ratio,div_pow]] at ih
    rw [pow_succ, mul_right_comm, show ratio h = (1001:ℝ)^h/1000^h by rw [ratio,div_pow],
      ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_right ih (by positivity))

lemma log_ratio (h j : ℕ) :
    (h:ℝ)*j/1001 ≤ Real.log (ratio h ^ j) := by
  have he := log_lower 1000 1001 (by norm_num) (by norm_num)
  rw [ratio, Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  have hh : 0 ≤ (h:ℝ) * j := by positivity
  linarith [mul_le_mul_of_nonneg_left he hh]

def upperN (h j : ℕ) := max (2^25) ((up h j + (scale-1))/scale)
def farCount (h j : ℕ) := (1108*1001*upperN h j)/(1000*h*j-1201200)+1
def cap (tab : ℕ → ℕ) (h j : ℕ) := if h*j ≤ 17337 then tab (h*j) else farCount h j

lemma upperN_bound (h j : ℕ) : ratio h ^ j ≤ (upperN h j:ℝ) := by
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ) by exact_mod_cast scale_pos)
  refine le_trans (up_bound h j) ?_
  exact_mod_cast (up_ceil (up h j) scale scale_pos).trans
    (Nat.mul_le_mul_right scale (show _ ≤ upperN h j from le_max_right _ _))

lemma farCount_bound (h j p : ℕ) (hj : 17337 < h*j)
    (hp : (p:ℝ) < ratio h ^ j) : p.primeCounting ≤ farCount h j := by
  let t := upperN h j
  have ht : 2^25 ≤ t := le_max_left _ _
  have ht' : ratio h ^ j ≤ (t:ℝ) := upperN_bound h j
  have he : p ≤ t := by exact_mod_cast (hp.trans_le ht').le
  have hg := (log_ratio h j).trans <| Real.log_le_log
    (show 0 < ratio h ^ j by unfold ratio; positivity) ht'
  have hd : 1201200 < 1000*h*j := by nlinarith
  have hd' : (0:ℝ) < 1000*(h:ℝ)*j-1201200 :=
    sub_pos.mpr (by exact_mod_cast hd)
  have hr := pi_bound t ht
  have hb : 0 < Real.log (t:ℝ) - 1.2 := by linarith
  have hc : (t.primeCounting:ℝ)*(1000*h*j-1201200) ≤ 1108*1001*t := by
    have hv := (le_div_iff₀ hb).mp hr
    have hu := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) t.primeCounting)
    linarith
  have hc' : t.primeCounting*(1000*h*j-1201200) ≤ 1108*1001*t := by
    exact_mod_cast (show (t.primeCounting:ℝ)*↑(1000*h*j-1201200 : ℕ) ≤ 1108*1001*t by
      rw [Nat.cast_sub hd.le]; push_cast; exact hc)
  have hπ : p.primeCounting ≤ t.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono he)
  exact hπ.trans <| Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hc')

def Sampled (tab : ℕ → ℕ) := tab 0 = 0 ∧
  ∀ i ≤ 17337, (up 1 i / scale).primeCounting ≤ tab i

lemma cap_major (tab : ℕ → ℕ) (ht : Sampled tab) (h M : ℕ) :
    Major (ratio h) M (cap tab h) := by
  refine ⟨by simp [cap,ht.1],?_⟩
  intro j _ p hp
  rw [cap]
  split
  · rename_i hj
    have e : ratio 1 ^ (h*j) = ratio h ^ j := by rw [ratio, ratio, pow_one, pow_mul]
    have hh := up_bound 1 (h*j)
    rw [e] at hh
    have hv : p ≤ up 1 (h*j)/scale := by
      apply (Nat.le_div_iff_mul_le scale_pos).mpr
      have he := mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg (α := ℝ) scale)
      exact_mod_cast he.trans hh
    refine le_trans ?_ (ht.2 _ hj)
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono hv)
  · exact farCount_bound h j p (by omega) hp

def fetchDigit (t w i : Nat) : Nat :=
  let w0 := 128*w
  (((t >>> (i/128*w0)) % (1 <<< w0)) >>> ((i%128)*w)) % (1 <<< w)

lemma fetch_digit (t w i : ℕ) : fetchDigit t w i = slice (w*i) w t := by
  have h : i%128*w + w ≤ 128*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
  simp only [fetchDigit, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul]
  change slice (i%128*w) w ((t/2^(i/128*(128*w))) % 2^(128*w)) = _
  rw [slice_mod h, slice, Nat.div_div_eq_div_mul, ← pow_add, ← mul_assoc,
    ← add_mul, Nat.div_add_mod' i 128, mul_comm i w, slice]

def wordPart (w t : Nat) (a : Nat → Nat) (z : Nat) : Nat :=
  (List.range 128).foldl (fun acc i => acc + (a (128*z+i) <<< (w*(t*i)))) 0
def fastWord (w t K : Nat) (a : Nat → Nat) : Nat :=
  (List.range K).foldl (fun acc z => acc + (wordPart w t a z <<< (w*(t*(128*z))))) 0
def fastCubic (w K : Nat) (a : Nat → Nat) : Nat :=
  let A := fastWord w 1 K a
  let D := fastWord w 2 K a
  let E := fastWord w 3 K a
  A^3 + 2*E - 3*D*A

lemma sum_fold (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

lemma fastWord_eq (w t K : ℕ) (a : ℕ → ℕ) :
    fastWord w t K a = powerWord w t (128*K) a := by
  rw [fastWord, sum_fold K (fun z => wordPart w t a z <<< (w*(t*(128*z)))), powerWord]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ 128, Finset.sum_range_add, ih]
    rw [add_right_inj, wordPart, sum_fold 128 (fun i => a (128*K+i) <<< (w*(t*i))), Nat.shiftLeft_eq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.shiftLeft_eq, one_mul, mul_assoc, ← pow_add]
    rw [show w*(t*i)+w*(t*(128*K)) = w*(t*(128*K+i)) by ring]

lemma fastCubic_eq (w K : ℕ) (a : ℕ → ℕ) :
    fastCubic w K a = cubicWord w (128*K) a := by
  simp only [fastCubic,cubicWord,fastWord_eq]

def score (tab : ℕ → ℕ) (h w K start : Nat) : Bool :=
  let M := 128*K
  let a := inc (fun j => Nat.casesOn ((j+2)-1) 0 (cap tab h))
  let W := fastCubic w K a * grid w M
  decide ((fastWord w 0 K a)^3 < (1 <<< w)) &&
    (List.range (K-start/128)).all (fun z =>
    let b := start/128+z
    let row := (W >>> (b*(128*w))) % (1 <<< (128*w))
    (List.range 128).all (fun i =>
      let j := b*128+i
      decide (scale * X * ((row >>> (i*w)) % (1 <<< w)) ≤ 6*C*dn h j)))

lemma interval_cover (R : ℝ) (hR : 1 < R) (n : ℕ) (a b : ℕ)
    (hl : R^a ≤ n) (hu : (n:ℝ) < R^b) :
    ∃ k, a ≤ k ∧ k < b ∧ R^k ≤ n ∧ (n:ℝ) < R^(k+1) := by
  induction b with
  | zero =>
    have hm : R^a < R^0 := lt_of_le_of_lt hl hu
    exact False.elim (Nat.not_lt_zero _ ((pow_lt_pow_iff_right₀ hR).mp hm))
  | succ b ih =>
    by_cases h : (n:ℝ) < R^b
    · obtain ⟨k,hk,hk',hx⟩ := ih h
      exact ⟨k,hk,by omega,hx⟩
    have he := (pow_lt_pow_iff_right₀ hR).mp (lt_of_le_of_lt hl hu)
    exact ⟨b,by omega,by omega,le_of_not_gt h,hu⟩

lemma score_sound (tab : ℕ → ℕ) (ht : Sampled tab) (h w K start n : ℕ)
    (hh : 0 < h) (hw : 0 < w) (hs : score tab h w K start = true)
    (hl : ratio h ^ start ≤ (n:ℝ)) (hu : (n:ℝ) < ratio h ^ (128*K)) :
    Q 30 n * X ≤ C*n := by
  let M := 128*K
  let a := inc (cap tab h)
  obtain ⟨k,ha,hb,hlo,hhi⟩ := interval_cover _ (ratio_gt h hh) n start M hl hu
  have hj := slots_cover n M k _ _ (ratio_gt h hh) (cap_major tab ht h M) hb hhi
  have ht0 : (fun j => Nat.casesOn ((j+2)-1) 0 (cap tab h)) = cap tab h := by
    funext j
    rw [show j+2-1 = j+1 by omega]
  have ht1 : fastWord w 0 K a = ∑ j ∈ range M, a j := by
    simp [fastWord_eq,powerWord,M]
  simp only [score, ht0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have hv : (∑ j ∈ range M, a j)^3 < 2^w := by
    rw [← ht1, ← one_mul (2^w), ← Nat.shiftLeft_eq]
    exact hs.1
  have he := hs.2 (k/128-start/128) (List.mem_range.mpr (by unfold M at hb; omega))
    (k%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.add_sub_of_le (Nat.div_le_div_right ha), Nat.div_add_mod' k 128] at he
  change scale * X * fetchDigit (fastCubic w K a * grid w M) w k ≤ 6*C*dn h k at he
  rw [fastCubic_eq, fetch_digit, packed_count w M k a hw hb hv] at he
  have hp : dn h k ≤ n*scale := by
    exact_mod_cast (dn_bound h k).trans (mul_le_mul_of_nonneg_right hlo
      (Nat.cast_nonneg (α := ℝ) scale))
  have h1 := Nat.mul_le_mul_left (scale*X) hj
  have h2 := Nat.mul_le_mul_left (6*C) hp
  have h3 : (6*scale) * (Q 30 n * X) ≤ (6*scale) * (C*n) := by
    calc
      _ = scale * X * (6*Q 30 n) := by ring
      _ ≤ _ := h1
      _ ≤ _ := he
      _ ≤ _ := h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos (by decide) scale_pos)

/- Upper bounds for π at the fine grid. Since we only need upper bounds, it
suffices to check that no struck entry can be a prime. -/
def strike (b n q : ℕ) : ℕ :=
  if q < 2 then 0 else
  if b ≤ q*q then fromQ q n (q*q-b) else forbid b n q

def block (b n : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => if b+n ≤ q*q then 0 else strike b n q ||| block b n qs

def free (b n : ℕ) (qs : List ℕ) : ℕ := ((1 <<< n)-1) ^^^ block b n qs

lemma survive (b n j : ℕ) (qs : List ℕ) (hj : j < n) (hp : (b+j).Prime) :
    (free b n qs).testBit j = true := by
  have hh : (block b n qs).testBit j = false := by
    induction qs with
    | nil => simp [block]
    | cons q qs ih =>
      rw [block]
      split
      · simp
      rw [Nat.testBit_or, ih, Bool.or_false, strike]
      split
      · simp
      rename_i h
      have hq : 0 < q := by omega
      have he : q*q ≤ b+j → q ∣ b+j → False := by
        intro hk hd
        have e := (Nat.dvd_prime hp).mp hd |>.resolve_left (by omega)
        nlinarith
      apply Bool.eq_false_iff.mpr
      rw [ne_eq]
      split
      · rename_i hu
        have hm : q ∣ b+(q*q-b) := by rw [Nat.add_sub_of_le hu]; exact dvd_mul_right _ _
        rw [fromQ_bit _ _ _ _ hq hj, at_first _ _ _ _ hm]
        exact fun hi => he (by omega) hi.2
      · rw [forbid_bit _ _ _ _ hq hj]
        exact he (by omega)
  simp [free,Nat.testBit_xor,hh,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hj]

def primeColumn (lo hi : ℕ) (qs : List ℕ) (x : ℕ) :=
  let n := hi-lo
  let a := free (lo+1) n qs
  rr a (kPref ((n/32+1)*32) a) (x-lo)

lemma primeColumn_bound (lo hi x : ℕ) (qs : List ℕ)
    (hl : lo ≤ x) (hu : x ≤ hi) (hc : hi ≤ 2^25) :
    x.primeCounting ≤ lo.primeCounting + primeColumn lo hi qs x := by
  let n := hi-lo
  let a := free (lo+1) n qs
  let k := (n/32+1)*32
  have hk : 32 ∣ k := dvd_mul_left _ _
  have hk' : k < 2^32 := by unfold k n; omega
  have hk'' : x-lo < k := by unfold k n; omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, add_comm]
  apply Nat.sub_le_iff_le_add.mp
  rw [← Finset.card_sdiff_of_subset (Nat.primesLE_mono hl)]
  change _ ≤ rr a (kPref k a) (x-lo)
  rw [rr_eq a k _ hk hk' hk'', pop]
  simp only [zero_add]
  rw [← Finset.card_filter]
  have step (p : ℕ) (hp : p ∈ x.primesLE \ lo.primesLE) : lo < p ∧ p ≤ x ∧ p.Prime := by
    obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact ⟨lt_of_not_ge fun t => hq (Nat.mem_primesLE.mpr ⟨t,h2⟩),h1,h2⟩
  refine Finset.card_le_card_of_injOn (fun p => p-(lo+1)) ?_ ?_
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := step p hp
    change p-(lo+1) ∈ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    apply survive _ _ _ _ (by unfold n; omega)
    rwa [Nat.add_sub_of_le h1]
  · intro p hp q hq e
    have h1 := (step p hp).1
    have h2 := (step q hq).1
    change p-(lo+1) = q-(lo+1) at e
    omega

def fine (i : ℕ) := up 1 i / scale

def pTest (tab : ℕ → ℕ) (qs : List ℕ) (a b : ℕ) : Bool :=
  let lo := fine a
  let hi := fine b
  decide (hi ≤ 2^25) &&
  (List.range (b-a)).all (fun j =>
    let i := a+j+1
    let x := fine i
    decide (lo ≤ x) && decide (x ≤ hi) &&
    decide (tab a + primeColumn lo hi qs x ≤ tab i))

def Checked (tab : ℕ → ℕ) (b : ℕ) := ∀ i ≤ b, (fine i).primeCounting ≤ tab i

lemma check_step (tab : ℕ → ℕ) (qs : List ℕ) (a b : ℕ)
    (ha : Checked tab a) (ht : pTest tab qs a b = true) : Checked tab b := by
  intro i hi
  by_cases h : i ≤ a
  · exact ha i h
  simp only [pTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hx := ht.2 (i-a-1) (List.mem_range.mpr (by omega))
  rw [show a + (i-a-1) + 1 = i by omega] at hx
  exact (primeColumn_bound _ _ _ _ hx.1.1 hx.1.2 ht.1).trans
    ((Nat.add_le_add_right (ha a le_rfl) _).trans hx.2)

private def sieveTab : List Nat := ([
  0,
  1510815243470288839296546642289342446400319484310913059352855162747068421509396757374103408177868682374763449143604132884015384893689286571225173436416110856475011489521861345937934709618199795189262553812907764761406659697344209784750156843587897141864424997594643567246136061401039415991348371879878444320993959224284408346733859008484529473218604653142512102584258261771674488433105617724943491589067536132367144055275527348960752728435417721781560813847255224942838737601926712682256860671214850397774166959387267614544097965339464466923907411533624384588472206558063037834712398041487862320384863920966277521898582739942809734630677219239242186237011349228928093744378623045896019662189677248923992861577063189590679991097195371427782426603537700854594134136813422871714061254560585793511262667150771864146489675330232228520062627377370750571471766861515293975010809337807183365037152008929878523896197101061794892805045898753603276234653624259198724866169673110013586573973723146868276621745517157153609185923332234689859550722524021623484215551944102356261722737290713023274791898368876414097661301770379577427358538388989735770568559944731949917029195831126778630576106878671444905291079920557153473623035925228868079481026905909783780503993087113154253761556765712499750809144311815918886704815340147927255773758250245588760433157390641518103225301661978364619785008746170247807548103487557921064055134358886426590988051885741252164997497218093834066349171985558931655273927513351924655629606216498961585681307733374922925316232943041155753073979734001561752606995425972180471928619795097081017163153283632868140441701496036447998210054341487206915481610221841142676686235996729358107545365652480423698001468798891869102287652411905176715950244603265051204995168530059357236457472936096832628160266305473864419153171746683869518967400211963385890805022175962519387232546538676167183291630080126046793508405327680523335930181298179821000301389749553397491608180471145091380732604097086554991967141289394186186163498486357086740794285021667989612957336564193780580470710470774432461681345331268916670446686233795052343390898488980034822609022243583626552480116156266652183486742672243099479983132537736320585720485624281946859021774657984956355004379801010113019770654033995697332760762662539419491608051002701612181875102595790245009687922955359325710364954427712922222715265710986339653801634431318439101478954775917683676559820692262048989887755492814289526329378889805707959647943434956510807665516696559236938398289028230688477881858158642922465996438564100366327143562590796207869438987948290556090698200117044592464187678068852176362543199002980000084700289588625544816441419332233098806874726268897441246104954284347767097264954246685140497826383776534796787330694069948838910220881505652379986882612388940000020827099120561724119896512430691811681053892321360603335267215517920195514687098471481808092725031596609931614728454588164881447390741278566047178261894778180872916979859999009915954949022005503985535991272940752809086958417136970323881485777335597842650755029387337122263739878998780758899951114690534601527130942610172688259273431879079829283938920021416548493022976109205862714963166973223149052290454649572248146037250942847060992291380511340642321465226030318390230819735860295692236127912967732172437562699770429555411478605053594837850985639728853811200,
  3021630486940577678593093284578684892800638968621826118705710325494136843018793514748206816355737364749526898287208265768030769787378573142450346872832221712950022979043722691875869419236399590378525107625815529522813319394688419569500313687175794283728849995189287134492272122802078831982696743759756888641987918448568816693467718016969058946437209306285024205168516523543348976866211235449886983178135072264734288110551054697921505456870835443563121627694510449885677475203853425364513721342429700795548333918774535229088195930678928933847814823067248769176944413116126075669424796082975724640769727841932555043797165479885619469261354438478484372474022698457856187488757246091792039324379354497847985723154126379181359982194390742855564853207075401709188268273626845743428122509121171587022525334301543728292979350660464457040125254754741501142943533723030587950021618675614366730074304017859757047792394202123589785610091797507206552469307248518397449732339346220027173147947446293736553243491034314307218371846664469379719101445048043246968431103888204712523445474581426046549583796737752828195322603540759154854717076777979471541137119889463899834058391662253557261152213757342889810582159841114306947246071850457736158962053811819567561007986174226308507523113531424999501618288623631837773409630680295854511547516500491177520866314781283036206450603323956729239570017492340495615096206975115842128110268717772853181976103771482504329994994436187668132698343971117863310547855026703849311259212432997923171362615466749845850632465886082311506147959468003123505213990851944360943857239590194162034326306567265736280883402992072895996420108682974413830963220443682285353372471993458716215090731304960847396002937597783738204575304823810353431900489206530102409990337060118714472914945872193665256320532610947728838306343493367739037934800423926771781610044351925038774465093077352334366583260160252093587016810655361046671860362596359642000602779499106794983216360942290182761465208194173109983934282578788372372326996972714173481588570043335979225914673128387561160941420941548864923362690662537833340893372467590104686781796977960069645218044487167253104960232312533304366973485445057213952898771867005044566166921238082088171292941672625381825464227887479580224146489892363144884928684084801953488112457410870044143106964586044931403136968934548923207628119847948011729425314528890223410750714965092628611699485885327992355053520637700256242660482456242264964243770501346758622795459434499604952409440346313034866322452467266588479620930896738934630137248251476454122189996681557927880502815776729124793247986951052515070162696924984059846662419953617790993396987694180218787882935533506569656155400796793955140759962542405107907007876402311426547213285756408468973637142217415278396300087953317404037743520626990568464138410338456944763991497419779127852997941115072879248346671668466589380128249892716017197724658308951168351016799008509983899257173276101875375604785792751210744909018246806587060724685156184070049324135478569316574247639034888920862801718189060631206913911835785632636885596638740071641379928829175959317327705535804918310480826547687479691801121683216042936837844718425929234854122694273154592812201519161250488027248628889064850010842641733196199455451388727177024741725607028442175093591036690046323753867810742864164431235870779750906236542657803321345,
  6043260973881155357186186569157369785601277937243652237411420650988273686037587029496413632711474729499053796574416531536061539574757146284900693745664443425900045958087445383751738838472799180757050215251631059045626638789376839139000627374351588567457699990378574268984544245604157663965393487519513777283975836897137633386935436033938117892874418612570048410337033047086697953732422470899773966356270144529468576221102109395843010913741670887126243255389020899771354950407706850729027442684859401591096667837549070458176391861357857867695629646134497538353888826232252151338849592165951449281539455683865110087594330959771238938522708876956968744948045396915712374975562127277150252439839570172990023203651541691403868927743902580145618993502234412741230787823212988584773234700000440041209629268922963625803920834808590898936874076678968321329157284891560826868543568798189886646837732613150133820003048740314242303110846433314900524628844696500938105579921982917147331465319904037836770309814646907315403439492521233586346617931851698615362504449359436644866677684889109127686619348267322907831658426327564859495835604833265314109201991802468529097598907911414589168216532790369503783246485907220444595522656375918434895240829638530011251005392761902802597981406806973100487296575014563345850463120321912220118324579014090439520311844785044183278712667852351132238700146254925089834975389732954027271787311605485563774002014168907080759774726673932666267101543279946686989450274424315903476735382767995819808187931560157655674788161340450861409506378123657396706012715648091000193535865943218883528988023213235823057697507364966856568382973673651716628159275592018279144322850629016904884628703191238434981646393930379818043462464390450423272942706228719171658035438493278634413673476402372380589614331622996823940371215938335450460818291051654955311211212356063974438749594024936160047787062067128020447034020221840408087404546813741889447101482641996395455452226657624550205574798533274043511622819184965835568954925198277779533820608564781834025077704203428305051801026037414883493671252513927115076019173440706969572396893286897091768674979890511094336822710794030980117052518797096916671594111277232275994836936228485808387278558142857318909549376344484748464331358685980691736577372934847685379559558674826864764363070686722719424800452179677703285358601762284946747492953111627541479102068801076440016391479478024926248612036930756786188981215702796742668792787052984160472570975887545090587563896044883408543417883222858680601835866442085162151405733942338590107143082038764886608358720817992371686781665973337395659568951038661278145115197629943347724973855168884765163463521837096945126075318441101593514172384060635518494247521840983060956756493052520816059194365569822686001478393775812875964188210197156625081263184713097779866773466147234870534244635347875206357534272148643769785723710981546281359639100579820355421171835347389469873289968254335615369891968674429839568518537139106594720774475060122787167964986609830295516652357934195477038893435229076961956518124780823020712357646786083653786781969333550696739272801030963764523677928858318007996191260255960241100484245312603576955943981674909916912541180880841055179503990598223586997643469926804783768434758588040464078321565625930500331926479285771921364595815039931027411604132089430830548059480296863563778,
  7554076217351444196482733211446712232001597421554565296764275813735342107546983786870517040889343411873817245718020664420076924468446432856125867182080554282375057447609306729689673548090998975946312769064538823807033298486721048923750784217939485709322124987973217836230680307005197079956741859399392221604969796121422041733669295042422647366093023265712560512921291308858372442165528088624717457945337680661835720276377636744803763642177088608907804069236276124714193688009633563411284303356074251988870834796936338072720489826697322334619537057668121922942361032790315189173561990207439311601924319604831387609492913699714048673153386096196210931185056746144640468721893115229480098310948386244619964307885315947953399955485976857138912133017688504272970670684067114358570306272802928967556313335753859320732448376651161142600313136886853752857358834307576469875054046689035916825185760044649392619480985505308974464025229493768016381173268121295993624330848365550067932869868615734341383108727585785768045929616661173449297753612620108117421077759720511780950824985932756513915850565043856876079437883062058160278412909227154949845479663052304401262192792036088293286356541297216666993311247093123858263783625482411485072015003528339177491257175379247936776944424399433226251900731159438231441701518664872058569456949147957381765700910259759032486315894667020761029335483670960060688791445131102153948189070506459838910297812520156729074290381955693070095922045713652234337340473537074127054865927403454422840693852239359116505265944980654471300476818304997155070372096751638721950240958308381154000673732465321155745117442671306181231253282276551825609593552755723643726886309967023589297474706564833678195918254331240125813060177256697368852054951204919481722103212817769018745136496564862209865127627591359420117406553265884138912159395863577793977183268577281842266850012259255809433134832498141634972569283762380786979049825719072461866508111331132747628447957877104971486993730135299918342495257061700887355843072506529156341876853159841634136717458427687395319595238117569640920948226451262124006863921245721690955094227522524455965540495135873054763587312727904160990651547321630447375945773190211324284660248410639018285995451125962122162609090626362730213549613385142684256444595059628045361520574635221035838029113951658851780137704413408025060304667288958625329791315171684204878763116992673527612637711776128971624121133168567392409524692730087132737284050842122011457656155762823315086506785907154502303126441398967098416218341404454511486380816351426240997032294918811170568161111993340595767232245224472022703500226194566964818766934526918857250306686193693740317018962089171362314244747644828419528882606660228218599519318726824420616028777405485392523545548397305597756900240159566093329980428647167811214805193075733630678465180103391059255945073656792422302630087464910443981539041660731004352782867030868559707132732837967423085036011505127749209028704112919171115316769139439759242514904367517979982469358550611679546472419128433211363537327989229588495133284939624732060771882271195155802081388101230817282479431235545472023678934405028513422287639259760041033323122905058029119652065805335867203412368107549283737345465235391062601552954627886940827258105130776962533138098913603095736372060473846481603480574583292163668848077530728535485335801228706185220,
  12086521947762310714372373138314739571202555874487304474822841301976547372075174058992827265422949458998107593148833063072123079149514292569801387491328886851800091916174890767503477676945598361514100430503262118091253277578753678278001254748703177134915399980757148537969088491208315327930786975039027554567951673794275266773870872067876235785748837225140096820674066094173395907464844941799547932712540289058937152442204218791686021827483341774252486510778041799542709900815413701458054885369718803182193335675098140916352783722715715735391259292268995076707777652464504302677699184331902898563078911367730220175188661919542477877045417753913937489896090793831424749955028984367168157297517417991391942892616505516725439928777562971422259412828301606836753073094507382973712490036484686348090101337206174913171917402641857828160501018489225260191476057378046825820292025767059357147387801960056239265392872872614014809458365984036559585129162463301184517467208564123134139691343474757933988294900465698188207313502440320646687642987392008829343896505547434893285049578694441992124360232407562352492475960555940058597317172091298208080510414095106353919870693722686804491299019396650655627986277860281906961208644262325454875038128111173875090337330345586532154283082300663386863655943993076892980689542402242977451178049345156575632989475091630606751537001775880130550387073803924437914154299595014010955203247262471051677590741227690878088367937719779182037838143672153092888515377167566089784373361128350281111219639268161525893730191418545980735980274294073736859796809856073004644218002087227011315082163239216840704189576183094528533196097666779747460003966909906336855360676010855920808147631713765549665682723019141340571686044163196012983799119266340492396223629314579112422205089591403443004343136404166150749229918090964699918534153077590868174563162731286003335748084938886478812951188596948504606473661610398829107832796947780255504615591759117554709988253345647753522847555268889620054161856941813574145710005205654093781145701546959800334715934245289993678652093960085045185657228262410966338239449384723288078043304981930601783609601538082458066389651685012035779959782922442422536228581621372075494397286512499678303289706069390689509706411689384769860223951920194691340436288909813814316541233988672704427763716141212226309251924265253211071470616547690982985678315270200482211471232139978901661018507392467726495559163332444790584212393421256299220577787737973515710861828446616534949106186800891269409199657097156437612185381937907983612272428244412759716436661372438580635537363694684190947811647267366111061580038667324132173319943163810976850967248688538374385222500625408846367494385550065257956182712362643389773215681370916221831608852083751443273253626932679263659594998971272153411119668182305543768648782620981336171907097423439372592437236631443231198320325317326669535459262086782910102816346146766086246113572484163644871748609770405094139611473839758251298468335947509933314771130553879106247309721997879826441029133484346394494984282508876300149184678944912825465720567995138218291665614766780107350746521671845812659553321083722004184959938699295114226329208168179049845152306493534757254540464686193655827187695984773152718213100892203381690326413517761505063306241025586869981675735277007279507372742832440314393833859344960085609762649687529095173,
  16618967678173177232262013065182766910403514327420043652881406790217752636603364331115137489956555506122397940579645461724169233830582152283476907800577219421225126384740474805317281805800197747081888091941985412375473256670786307632251725279466868560508674973541079239707496675411433575904832090678662887530933551467128491814072449093329824205404651184567633128426840879488419372764161794974378407479742897456038584608030800838568280012789594939597168952319807474371226113621193839504825467383363354375515836553259943759985077618734109136162981526869868230473194272138693416181836378456366485524233503130629052740884410139370907080937449411631664048607124841518209031188164853504856216284086449738163921477347695085497479902069149085705606692638914709400535475504947651588854673800166443728623889338658490505611386428632554513720688901151078256286189435476668233725118902715879017015408672098228663762858168111679743820855504886289636038581189866851185973527866404210149452313710944009701151304130168168895579577174840235656546554910158209786118703869406215656514246332380811215488078830497056179089734163524317699249021423132909066183124558078645462290157926272176781687266705439450889308142277612339357774950704918837469337483480586168671722870046500414663206615325518654929022189051701033758389582754675464703046000664605893363909693979482338471160008250500119169077640938401245058055642218389921970275538087246146040263818945755682685450109594175992866096964712153352068960813403961278143988067134846935081828452393352720417575453942917233877557260312219615687181143780335413205265269701199376922168887607759522098114102947263904972697287089989689539239455823334851155716820616403750825272764644243762655133270191724022612421312339134542799108161754583120158215079060955005352835124915165055112751833478057453212599471743484116860295086418717508297038842259499299125457758385294396064412438732838487194579190633157075305022623363789568984288155638652783734638302032329724630065964006935931650866684459594844482826582967816049131492798079204338405869786613928153107439678434742214565093411317451013764874704589229647371490477313736413873129577493004587402010959290731321675199041138034469332901776468149370091491104662861450190583475664917850714480988979802753947571261727224933208230843634723330867867489863903484563540117769213968868633051823811180512452421785950386532031783283465373714176222068449995606876986732645070639751631213180771933503551244967707253168221247678958668987439091402657947463994070366355239965258348291702635000036384956390915960767422503885492016903141663986097086611419171701223697672158826241703086454737652038670858186144493423662095945884539012296710891028567255094073130483487344964668910922216608761828794793351578517185393490571012519143355712954473366830614373992886020724700279611557234591797849918210017087631981598198510196935702750999329154564624456904337468755987722542479036738013611156444030317500664988574458915096802936514614129513728375007436208501944774131143369615136031210276446584452425896106760954945442846061473846024764493979515216247094543651369429492500555391182098882269182693098001970135229350737960057381625597328286399954860211972690431216074659656352199384727944742618620406908108255088472543053706149810055123210192134430911589703952806501383331662920796219102093192445194395515942905896884007676704107969308188196823105544,
  25683859138994910268041292918918821588805431233285522008998537766700163165659744875359757939023767600370978470756710070391427167249667897540532199227528735535949257163236252617416668176221037668646428774990109509094653680157178648035602448407818637279869569900965342634451968534949359187898652107946846337193215817148135220238665403731581629150267628347425679418037221566453733939155971545504794743676950490792908439937816872042834018153537482194424826314596675742385504036048890959505541346715375129471056680670620918695677746939931542877773860512157713921405355900842147001082103105281908573527320097532227908124774010792530646876758931196241245456822596311209460093935295375625639187797399689832539890560118727133357185581561179209585519671871214893156474075068267140692515231850165863774022788510132020105438162741425352324461069183829681046916967059691050663823735474233076268022404290874041820462002659718566403052600637802336257025022366153266786693871713936760807427476891929711823361834058120434764642991350162805652631764498733411695935513274225796295921748567517251099472014344730960508014277751352614346085379869175509311119002319175541929088070937627643311426246069456303470254018190978085923290980305768622694585455911958280168332463088564215077536363201800608005368014593082043317965039951231714494792701109730804420606707713747559602380555531784119327481769296498873383007052767829597310354781198092295761478743450504757576732913811416394688859477890370844954589722650007949163806131386143267908390439633583417447972794085920245149357787097613295124541775822592641876609701177958868737213026903013366204164627617193391123160944488217508769965543093715728901245804981015838681111962292265238601779571095829044299377976965908982122369128688032011238445736021819702171553187393667830404231801935179687212887219645567869314664015119551672580923845995881000057511561201641347188138084281719490279506032897088738729939715268679963536954422851836132146471345386561435808869507805860025117124118639836336530288491219512171568721363325755234415437805732650258588100143110015485957028961856967821757700537179589180578353716057785990747410227511645002510329466769103623651781297539935731839540452992857101554792626619429533901294079214166223994777860261811119587912350446422534194885923104318705772722042440016114234325232420645505087876191799658891550111887423288753768245228390448063520387286213325453316686198615081325334143222854988786630913063239993521618439456361145421738611613101624314988994754649981241259369120196133255799019591605457869693158956200987662497491898559402388475645728530087034796020441630771635197191178304739947396302239077073661482630142678608287090409615787809343767904695793004582649749809349551497708167449955913102703952073366547613939658895372712594067472589663809403102577622846932696628675499805691019314087293303033896212938784673310487325950151669497230986574855761584994997154528760844267283795977262939823626769825688119116321618078015831607695490567704581891829377379086395812293152134668673349594020974745512934583672551971029482281119509655258550303018515567117289902260869015363125293084775676474199233609604021432530256358993474165552372085654237280348125827972284221765404186595505119758917146423152357085569821195553686238181481310861076494542271358237547193678388135665529404510649342289443165917936207256005488166491523449577994715147,
  37770381086757220982413666057233561160007987107772826483821379068676710537734918934352585204446717059369086228590103322100384622342232164280629335910402771411875287238046533648448367740454994879731563845322618826084832700907817916675701451339132390785382879479729250817702220154014542706401220200668345843338857736734718744986532016179700152626574195869451275318755466661511067798698136427113509471832580911359462949818869703548573888476010754844556892337688839836864598389930876685343121341411975441192048835548340895872779427126772214007261386116273405302081174860662008697629940022064566199818813671635578849037356102525728237062848726229665657467580483843064802858055243105079064879802648682982617278533038458084205164286007491382971116172398737676788126682738283087415623324546247703080637511975075393371364209294814330160007966544082993037389670453481143922011806774164127283050226550435238603098167754051001732487193176134892752880393871861575524479045384689182146980488320791325091517729508376791264295659545589024354618191085294413960279681247572030768438216501726566489577963345348576239032208865129180140465045045382863196807767449922133127463883066632915440036864071445580402355431361757615310287115172776005176370383384380629944163807661096713449619837782142728945893816455005874528686251846905911865716995347697349114469437776158068840347331228290601284902688898467382331047184472272424601957447891550793085160483210031690598447311741318160227497502165286801627904013296005489711690105131821045561810039231230678920268384051512083022478296005876028033728556549449482976148556345039503322036641311979891617446365235353415482696776626684577932656996515924467810571976694208875747150590909930782114671272550563842136473644017916876981617041952670018339010710995908678117207266417814742763588745051847120210428733822837128044515351063962869197919753356621707951021935334306894946495324898801385037939053168248224626272440771020637044464415730281506540481007305588924811810248613015344073006092697976115395022492462080382532250765145085405069196713436664480615546944883420048416959893691659387743919887753103128209797223448884654910137017788362291890759816455421711898387774701839044734475719623350848504332752130537719279254330398914654906033969002400675527840928245394124758785554365037090754123482245979272334204258403007711649403362140687581080534697217753022689226026605508897017893971644552539355446842503067286796770360373405447983021299801361402804726745606837002250187385559354231694391668507811681665175391173093164772301883922615187178469011718483312033101965870301186645085489790107400220113128029485187030817654221988441151233227764149247989799225042644502985727934393709083971997406386889511232838437730037989623269958004027229738741777156012335125069186853004056728991934921598070204874337351945678399565710923491908380397989937631784418068932277535113085411956340774741975700344283180870341424308593003511221594663155895786705746487779715680453455129395397027664896967644768668876996048553030259382322984828785587556736091187691786701728666504201935432591453203145674537338659720465781073376325953256669420796674442564329891350716386283445295680455459551753547993960045452923946536539192399782891243298286593381057968295214867762056981587905626517370307861087716634928350295487471725600552084652480740576357910187359898732270810342515099964769670615619738796049,
  57410979251870975893268772406995012963212140403814696255408496184388600017357076780215929510759009930241011067456957049592584625960192889706556590583812205334418521278558770781045941662935654240554876679359006157334517067643132241099521376579240567287650855371644179707411613760515852136495515878883245279937421919228436768601163850102421187922186688416093890583476760690065322054372757099297956290445145618141281432139168163602354404401677856699701439209835862803701993249071819488673868256999893190748279718597141194430590319267506012320205895586581863544075828861600731793302695444947498403437206275903281287713638569288770566623868532249927809655225953617183249719987843954726655906669736053567379249020551448405709802032332430628443026483497239976233584222938771720057648874344775163174205270434566769754741473769609596109704763012324246316885600202899561297597124666324537537758203115801319049404846546333006321567249329908244163795239280373154159566674468226522277952276157342216420634918291618174537939881790553013481588524994075276364012431428637907417559045432499182007174511746590870459507457892021170390536080325149342460605689018831873870672485624224305878908151864073962757297455629455304621967315945073433681775195490179989808810085671146587768225247084270476068491608838177148164540012227495704293524282058479604687475722500058110915219082287534459563123883729863195636639087682183810663950189054671165234426965471085319355886682264511895598458596917811380288824438259304986330155773457840316482471842082121084275240999856494853876950982885270530275156320442424579911801049780568080478833366088841748333394355496413769374361819281506111915364753078350847972165777021000830622712602916888958740923941646850248747453754187983820784581504371883624627587322906701256102949141658510543210480128890866619760032746731093883095849228692650785344026787296660052008405371862682597091560686143929359790060851143541247080738132480996821690270109033039195502443756517732696860557148572717203250874921635974017308130949258278878521286897819502510336483041086961255923723889130213929863903317914138600535119466565289333721133135967409499533241665481497500611344750511621165097155867544334862439824646877848780513156361151657837806584573295584947508527736241377064055558829891401277157828823512551745948915684262902446294919984665305936930692013819448012483566889498700102135109055486256846511763922704926172498318441052040588631661840416295966939285517762791927552921816350634049185679122805149055379249426216295930980343001452861106348568877948665373530330665956794335233343288640731414356596935537157324284021294078315346378147191056722838681312229338222573276642231163431090856210875837802687685597227581955431725058511341116504463473154498411080386379181207302702996202834750319232518743176874163006884650138504934405277929210310167156996691171133917152718218833384550295294950876898725006085529667117542853696103920787205121286334652807328112359299424396826020805401575289554450458551333813324348868457707656439454669026861393018324791377903906451136435499425801056500990662352738285588407452978836170995953222282787796466034335657357315534990850436401795336666630710624125650389454077719832187542353207638174517132415533532618743959720374959283292630614374392696903670822615980086032564310823286246771142965225417569214781860162521887665539149880218463564579677808417054081941529,
  89138099364747041518496251895071203173729122439895238683652301812280114823956670325198026330314910820516217535750972958533123888657433392150640226040501516788320035353611921664136495640169084146723426305627992169988623046821845879258786831200659015099035134066761980320449821272527410247309527507824850429647576301448749887461443738873790420614086495927087146744189245972506849618573668198303479771053510482994239982073965049342439930313849759753234461257658388149977690784827389419642452914561908699782359344212336125529469286149818434236053298859152118339423274466227990471462544500106819307684275916358854556914972513946256973560617752429050457772736448468210055670380574232318355731353721709284101609682307258216270474684336128721581832412886189789121052669665929074958721064039279813277833411572105116641598045773621994601833131926042787880005384664559398410674910823708624984395545189778496440615234034199163390850037615427785113545046651144408292132241527122532914094515081668400098496158998790795796924178381139044287202422673018065147215210234426021967692832841333204355648642116762630452782384447984870074062651357745940457619702117002341889275530696804879260560329040156673467162237362443890273184760752681163511245706930509777018571123300603403402311452880418266596132483711434366051768331909492962484260363473519114310420168328954351510185079224579196956074048276952842621638935522916564629738584318435673941364169259842268177862499950888961601671258852808990595924735803674541519245611004439623030006903608262622192443815319028307911844503700154551224798311746624468701386733769555186094331531865583328164183156187452433935658630109496113876630930284416223910406187911002960330008235707859351944107827180930131928684383185799659630332869060956695854143238959931478554013149257512466802949475010408317307521279250910083562746370553915994931023384957984880388923809967624029335126797592485180726368595500887514957982986153473847107459393658371486718602736549359277636687270704117824653840048231925591962684441802169925920697484013634080530868991778291403990215902902019756718811711605730257419955498203347371703170374888177343702590924020989164457880415855091030083217999038531719254978304433054151385381847246937658755934718962035426250146629802227918654943225329088735496276595379611709397404975915950874224315250412198063932305291206022689572002821089192175406046860333357366017125485132661365585814592543024116152958971305048871428626739034542620555296627211103351909924401826479400679313574095400127475688239625537158672456422467612746782971260221178209487757481747868896752883110134636983958031571725420238429594330635922623415103152957164609302849576770637854387751612181978881918530381721645438229406028063170226615005305433513850675124570613968772581167554822168562064653957104850313167560475880244599684419954692740526888937001176454669584183155186963841541263898770236879546790078082587667921240637496234941164455122683145315301475937552306007133538480333324063281248013570833367783059375436303816475180309583294162038237851724799136321164616423151323843048166690278279324172361355811891182336852060369345358428297956542990423083076762133874154248887646905922362560853781881172377434556468709279688181843748137898038916589490658444032895836554079199281500114756544596516603118397481511678212692864138141399847247736983452243067879737987742714257432561939145293862,
  135973371912325995536668722441425886382569959220346397676292513156025398690087307714883381124090325119894131439630767174277046929698996702590301243982005365511104843053107945090375509539468074398822687180069289998461363936351187449142401145575704008276959248175308475621264457829422101160460894320647482926589072327181576257216569542434658167723005886269381254796246751627866185562103741242579003797334717185081270819793549661984575818533441034119806755221056719749190851293710400083993857936059468812483025138695194797069125454846547181656361660398319581614995712008338536249085247796066961258172330391539306565819336066749339312234130689961258032424216383604438176525490234163531596273585909713043928597964382924223900162947636949069124019398521764349201950517141528913844185325907493590648662481792924452415670072282461531535423685856253824915071684987363520233067930317611197365773922993902511841757013633838180154137306522369317790357586180805203445035384908566717478770646799513599713070092301214388653046132991544455658439985657620446005436327154665913152698380668943714414155224625397320776438960736948362400213981241749836030196718666358089746497065254334827317392626637572614040972303548774612231022858956878452892369056284435964103786057452351515944488641707981565563978994828705360516927966224237779785641218786349428832644534397317385011118811214997143989144043312646171500820755186037121178128401074137039954826902279135631746308528866351153483327280988503736975186268418958540377582881613555889634668843793329631979120642010082712804101072639606605523606344018229874039846721663299750260438952203497304126836427957537055957698578541444614949105097221660549567760934142081028999803189859281040093409993663944080085465256749875229322343070854284159819880147754461375490381099585530001161421428011123409861768535435980611012208277345260129030936463196995125062022803579701667748907298456597931832593926804453305855554223611483428419015925026022902964237693989091664976025914160420112899956252993607651559234524167970072936386885049276346182211627831416451629209138057615435353333685830250026395420768242289990244616755682917434524696213603520459310863806509953305656577845565614850521304789195281252200914484399246879494473975114781528409240546458371920107604125683002136907000981545981502963659804517275288143079444308787001418516071303294243214358229144462285065574705702855800376562004240673095316473567164274666128675515627042162849968309413977759754131286564149426873418848704131060780066965750430133968761346285060938322900864189805691293614609567796256265221148181019208706757530437199729165732932919546201500434530443533406579740503883737251223323441758653051945576961520955753440722628965517928925282186628082959422093713972273332480981852732228497984147483083698652601449653263966536575737529767878533572315019080436770497390079592543962847564651583167581728241100908536571220656800134645788978003298062406744798011958767291890403756010715264007584128454910503418548507652188271764264190774414335786343968558310055372141481018517988618877469589020083870208118842444267037298534571565755961478281932466878480069546498304344849665447895365713676592311778321735870614945177855714859519890336207011435480502546628258156183604190747776545276777764819643938305874037376501128200163193056525423395617207361854897541861055340500734371492938034359981766952869682729298427963,
  206981688355429485103723184118370275761792694630658535749861629706480757432567366398039218533904443635993647697424796248382768658576957570533962533403725868844135940858578084890985483275262727667936930050763421562832396385618597919040882519109950162604528646427994549757971821527158614974685029276703760798027556579862599291421649180973913835756420641347541687282407101275731431653056678468356787869769424264936539595408310806857110378568521879678403698135833346063124854888215881547109088657079625390738088435876499689418603431195313088195750096977355617824492108048462968425841328950671824366491057665226422739525817216064627639649183910857292809435816787247890544691795897368569325228948788132852009201530735092838320905742896742449933783083269926993303572272131482429111855454016347378577619337109412004044729859791105064084793478288383500515968180551162618772016986408991471302569733098768146513552259449012176772683698959588102452283040448475400695377436267447146544088474276962209202079170541852768413558388113562200872479368962092071358458847846549039638138691029620527917818733093527605337268810324904271380035786770369844544777264433748071441975438889946398281606261731059000525116463827643122360855851240138438864317406311918923967027215517340993281018240380745803487822359215654498651165185728720834073626970959346036199653869780312239951138071989837491530696436180890252984590246119279876867854094428989761477228325781297993884707362690821071938605819549375962636037049657180315897720618597242368053858886224643361453971362597404472734736155246535261891895033760416219982938847631307858578270733484247036532835390124312446008422922632085953988596352411138456375632155686016730154805612655935084009598512537164980256111487140675525144780875037973225283851039610546328032250498618138237433784348064349838570309793576139265273804412929417766653717121015648265287007933824992231415336626875628106913439495075062146360017458035167131565775326371918300062377926164056120504926415480244329530602949034007753573869537065885995203218071403449358720152472048910844167697031882391348109246240321720663727045882320274062637747419269557878031247602545894351391508240589236604558896113836835241639103235624181690404594004800566605091830277656307930660199488341197617361548189148421441901488387065811754782904572645896887299444627142005332768259163888733566571291315038467951734022767239982306518221286239687012202913222144911187921906139702761892036633920094257597996706290792758017898180077661482172745196647356468276824871155130263413130764476287237435031995175116626297665860812764464876505195446635606189905577082987183523374779599375151990739646365973339848745356640128264952467169149913952255727640349998762543464837240997497682358860278632886118466431698400829791855739380444772153471078626704962011097839335908311563008076265519419582597902061671994039539349124118583955296748717717536890938856158376147638659030152115142925675374980616543818119343666790148934177319733902912571657842154937971519338205439266590586325397096148540986028183104005826763548760080321232474385168304328200986947736788166089889218416498171002831040431470761905287795572601027062609113518344060562033753501710002457890827148810062724064185243508526981980254184614127625516415419807767129478639333311374333242271976371194815460877316621074846235080590805063259313548128649427136473323312173380784781000794,
  317271200768554146739203622055899054046114165712696010274666923158238360489228206527332698629606770447731145322357834668406192669651858397785283593286363465314242276976197944950221485205548435997460594908594202758885327585397438915621300693179538363534505416571095002836927837450125290509648771406694355774033568805508463922853205642258791875741394760082866271094136194325813152657767483942064434005964797204345948715635622976383713888694050991535795750311258431762456557684784906268165095816031691932234513568391682971056054821682227416101206948331164851037223960067789247875033016171776385672846773763714924225428080598419981505199768618444219006722990808301670213808082347836178131926121395066771652521530819289822925216984450008042905893980638675231032556190216046585705033849290113817570709115418270393042318182010090861395749612541827507378942181800955561646225943961212691120118051315269875090608852208308603665509295599584745784158263822737388576696656274092701193412168824512700174850367734100640093700422497205572453639073716310795167815911356081336934111408406855652327868192253619459017666589221722875543463734953564385278145623134500647852991145579892597416181317866926283937894857599543664092702968389157643340923749276362081130877408572880393242245362756869297114447689122356621130396698766729255931737468835835172736443134322264419379814946587822464164741496040197603613296967864840217628697569717782381190983405703050274687939061553068074972276101937063827538339071820837871917955912471396701162615095416742511013063160314073577336063151379156798830272073222422481722035416913419605714365753406501575148160174843631483056272260429266799034784547208019030770230910484716328662339322655616014581602088269309647425118276227044550909118831435365192184520001617684585156741279872083548884391149240351726202772365419199252579554495661198868074939120877454919902455018970036612289062487575533281202857717939193869426448201314099249655799092767461050944762050773972349887197352333797268182013121530770695803612304148840244513064102196368333224678892353546834551324463582356757083867356433231968643126302994016180333108977950775624559189362130307594852186134180101141700365636436207434215341950605259431381310281800672122246345968108411104024699409419025621971524721549905633790251472995346746917430039343727875296423219436785700991793430151373602766727714252564607103628801812523818810283149119587055516264629837092843613543598175948814571622720802441661659067247157462625401095063007257905709606913615924811405730245309851478417466398972249309972258732261164378900038334600905608433320910716513056988270297284386869335592195612159073720064910083012360394426413910682722779595128649690290142307753315898587155300454640782737448070991120813194623431882193151050049990959607613855677433609308063963007581690268523434625918899381406222507979584144888431138632954281005855174664022545492981697768674385420143639565368400417854556280246663973481561303562171139432071112625547210936415615596113985171276986866104267827672878654122842152744067036273496385095693844344716954921687334994393450776244853088913927458023292050926213840043767770628222837674528993421758341639095738785281141642709370460488414653042633367014356903076796999743039958041993346740513026906876336750573609405064157974073349056891702787799259085983521489500612223088964077277028173117730612455120859104816041820297,
  491014953767637449138210191794443074777201703635386431709922337018169704030683311862701338441500111403050998894250701421401365882417595106835023887397420112059298667263156912497920513963225658704887426854764568289626233445985057186238639270048252741521889170374452834417902753732569979082402698942506762360077849640131917671819962382902389009882257658474070185973474778410456491680723801559963626569786894890697020843760439002256540164256076700544133811684850170672511243334211741405626821483663910107413922426995869139314136628623343112303592255750367214618774006087443889144058459777800803775561572719280345070674336155171682053633728475856480666152747409928741648893682181508264566554404367173233732171798209373657330606724592317584930902937468214925582715183356498906595021143572795730850997264150350403951211695521422247354424888808838230839038987378225635428096140110842585015674394354121998535121981239510830237525752104419599854081011403792702494798519930999938209858662476312443218140815159268797959043293333924749348945383937150051133372761042385326262243035203497491654880159172615736861248899099151658508794531217694372652555197879800742732046187174005642274086252984074023515516790025902158383748392272113759547474122477850627032371136141835572709763018415145074829527490832805671559406431336905536920320114091034980640005866761082543350128426131570331648685168708889674834418595833775302778348023630391604054439745957294618500045938255492076118232221643380910698843945931186115833389979163365875141895319982218457185370323937079341466671384391013894719873174387503987800652416771084334485764696316750371422483255899084820471318047297795455552886894855241912141162639473595738217198109751345237400104061510735072488719641302247576735230806754766583091066540253813243984962416952619623658855135570496625643930852826616697325664623569916108583145641827410732255198647454406679362169271695538099403362679052388171116605177043675522867474529633243804729717149844252327544894303888502445056159309701577053149895586709121506261414116681962321591349659902092292262589137744069778572927383259262984990920585228953884786263995848785428475350749894730960545570981639008289285984263180606605741125545454966536954893346415234095260032344692191946335399676968119625933111977260293924694698684309119853850317219321672819345032064531473778287981955219347080668426576721406858628154489629656775880297837561243110751126111788153671213340179420116718473694587227634130812867894710852358122428589011084550116384708673239333853533164116433921579555927382419749022864629445974960588675533040114166187723136762191572468306312849164397056371768450245613570926626616253419221154004140644800105535326658420417463962348468439396480700850558645970577200612403592229318950247629730853649516478397137618047283009779502963056221306465652345034896417869038355764166226127238879625435714170283284349059861201209253284264403848063835427451375259038395804993136746152607884333406495665468638331924799658662538846647912273500273091225084167838241796802500235012076146160511513423080947853620134918088053045155643518028310111465903023581099981736876463234742451129544735148820985688278462260169064813565472498462289029963715997918802338986627115710047995570065722221511660301382499651015263323476114026042424333136855409661280125038252896039023715311250783578648216029986642686276765071050093178010610329190610,
  759940067105348862532975018752449389104921128533864850813757705552464823435335499349980895713348174252009090461415619321564332360538044184585451461579368198692541683875686762789460246460448494532536063605347118494400709487718147586724645751598930260169980450761276723402725637709637746048437561368280555913812022013368161227248432998001144239662358755159527975018891851681080384950701332584013664077097363837974483578114418491699175644192673339585445907152036055098110857210744671572860369219057532813546303305180513379455018798005380243079366856612119154962140016846526162944729302959675558633728780890246373825930081123739840801637413978631201801281545545004078305011609527172537873258384846898688018682765364785304933361995899851737819017096052023083020397292197584870059427652324098523756211099470671026284199705814940218514716155046976771481635779300199620010283307971654135357185293450860295405968648388062286245530711675226000903366683465486718160542947656147851889985615760010055541405913550085432665048532246781558213988853493618028070455749591788789531828480540473757597145407512482149918623788679168186828316246386914239588233566321791256638924060963980657431907972170266957630546705310874878005679841489415708179957429630594122908024173554924110470943161974265774998736581265666383055579768386395717819865535419978098105141085311951607752299414434268826098833096171729126597538751862604273167338531474841411537259402537288408212508135108725712669577361393342392983093126093187613271991531219188234640149412581277202820318641939722538146673009816250717591141349347599265682755389114346664962074877999995747772610232626079655730434410999350607804532390119979813170701709545767713050357073853221723746704273254419382849701368556326444580317718349889802864452268098835588637623074698706019511661076782712071546819828589563185345843507230512335106969892197113303287401930783619926141004159463434750447783857251035411121472906565438851307835623261208348873031943078680417521576814919584124034985682271637341155226541938091807182547081255059927939481746955907682318870156636141198603033752530723014359784575746166602942936368624907420517612918221555611751888673864793635151924453349334643230520798242905879836315594201948008455720610080679603951799766019664417166857837653994003804412824845471497704050096093657062515441369907060797695304793086925944728905866530474710622073046317630211480506407990698256782594667584811872379771557658061201818729027153467972884147458388980827629830425288484682329576904379133378193987906304103276657661503473601314227816460616936032837774043815877953451397389542396501488342588671825115737432061384322495169754304520552055034504236831974998408905883675566289977826863988512276427679573571578041137945783710270946799718859126574237123179302484603706437164587218523824248021781705380355879793423229036996864440099937069079143602164995137009228269719056979559319594610582408770427485036756916933749069891915961140555346115070502444342967661649076268288789726557581575197749875227683832796307759788319917646445494486079827680227111317123271965096604388370418536238367594413355326728983824680107338156545103273015818624375909618703152988511290101521576961966702518994084589518154557819985557851421418477063194559971302293914351548669000984431185382895125684515461059975132900214966408504640201760762412080726493035298608809466882985118206919448241111365,
  1182968335637236075289271839672670562342940287128004913353102556238855770670512079880761116871289765359719898538768842742137267219299344725925936439984463539163730652758774760550473656145556183524843037231579269903444985977729013090428146011375311933418576548922531256160288892842013620914455449654790001193466109525204109297816781811833134941479347439086694585876907189922534449691276965159121296672901824421507607188858997893386782924748153352999611192084934297689431803426554231644135060005267261819735185703389297854474709362017865032598673134695552407989689291464323109579320379175261558429299483769535781820360054829711335971146785983676463364815880126545869266388575005302521915088304176708582128958968808831124756639023693923000810987125291882003994495152436584807201393759097844874526998677692746311042501132573687681622165956155450309342183507844694485674898806309350140485949496738706277721648496393145947539990313127542250251710178063963276056797475272217840813746786865813460334537581073123310284191996996093311846537529536322199489017622861995976539659670239573549644514322345173503128273213766273212102919800583701744459674035423978303137769616209845315372493554454937921835190251483602387708314712571747518563474240881293305460944967070148737350168649849430139191325837328023607736901516874703629823151434575102989193091244666398800362665889417465441503572705551800241136586429356339461112961774006092597810215824525716283563146051307396799259619478325350214877202625699497575459477978538306164978838563254880384148404920183465944106952608843030717690916516071767611010639302077284975550079640248172195277280228925888939310191764455463954212573006622654542219338820725562342217501538370935288307806034761160043249364554475032844324252463056929894401150140240134113505769253889543761055994187079048283551284940597691264590268500815632738907517178871696054458404888674313951746230355007425446623966707837669221669156216431004560461409783656192759456389293407197545975011061458884783533930331287982400919276446108009741884243236208644577347684581830250206090437614846392429487350068959117823819411184481208701539933838858842527712767665371595945271416816233640787317644385924800284993243689377324279344145541602273396980341836528740747219947499087323057274572370244275853924789691970318369943332914078803339809692148512004136022684093094591307183931096258768572237189098591528561933619396031820706934327514171631992784877890167760645182201932582414897320837074469493453686739823018357973239121217254011268378498050413500025724802983671737264717343176936927219490646567625733410252543033511720812687706113045702797915124610538168902137065898050138253528054409176911086577160368800795767070619552896536357170598582307584620961852286712089097324169531955799178255739641847458262927160320128395067888755134285552724561234651516428715223559029508539111191077494354841138785112101000003571371416594757005019238945553688182817781330429587917848204322928523601279416448676082259411383913684807175152766984437733650127738433746468386987159082925390651459172745385757467556674039283527231018946640338030199655313108646501343859718910466519720083095353734062382820821841188851668520730145908628637467142766772278683033848527500093985839127577588550637465868071593225238329109631875885290303833853473959848200436143483517300460280525293823611722847879593607838578298335784005282704654839,
  1856791934224984983495435348004105225494454370430376962079266075520696332244636616101348562256503483491497717306015653358970500423989957890592095614012025258351156735663649298629448039677089914810674079761846137580594822027547505183816718748290517917070730348509965337170013468478156725962518721240898490313977013541003586529663229985216343668840653845743890467758138000487083711328941187774346223056194075101725912463822733977277005650677393392080783116100467977640903776891123202802757310940066809852933255077229981913621766718608656525609783576015415463216677948881750371432324003103787719365888784689174145756211703888167981471751409267939738127742213721040229856771399852093149726769472646834902058265957657592397319998169503113707235410133158214238018320080280616261936061038193349096025842889523723079429215611635606142601699500610597470874268007339408296229123904200947837590331875224282035614318473737474964514588070115642410882789861476952091402482458118481013875183064939139682896099031068599069125096406442164178244861559102848711620274619194879656284062316732710003037600385311513145455228540666768495227718749141902399965845005736882830595889341646703637584027192964447629546989764730755562503595531878351747763729035025386856087368861045056455684033969942198919616786588599625846576678766741201607438563965138110027174634687222330980599931693302910261077254626054401859455652080107043146692174863040636375657678975376959450790772320801462118020214968065185380425264080588993457482806507216104716027818676922141607555936937644715925579431636735180426367193605084543362268742843537662372332837820510290897005196173131441065866482432644231748779903553944940928415216382104730272905174933726482963730697674849216610285136392198945233001203789719435731193848891361009148891353619591727365369129719473137726076671924486693545199271607745930455644183200385006465207707343388969927691519936034924317914160668877593298613520233685708122600668060284180966219372602867677265379064162128353052184738251531583104741815208959853435524692371662770396862894834528836893706722500028361214259380453114146006632716336105881154247897039723372254175393601574101471895677766353486552940678684368073555853813617066689999982532378074388519445779808087322628240042570204847614547030474359182680597512938553690329731854490637697236367819507358737417643528593761642548256542505677936184261768950979647897072804827079734650759140477786911527067245741799411598360535940899984592141324388982489630543159442278770225145206843666391479077119003979998695637789201140562821372328171132175949787635785409136203925967670125724799983032282683488853589981428963582147637608713861328274020903214741964447596615185001547920686187724950512468660445879642113090820491895527397191922032317886493998036735862539394152041085014567553288826462469429769024980788054953027399422488426293230654956318841990302992939927584912135661687793429984309772674079140511713337899808212206754497392427953817376379579530110276348670105094137984924552370726129952713895624581538526527485717590831995675720218296579144879022818215459971237084580595454570548360759350945743080702069864665057069210825606883781488592226483999702560353099156371917255715572563216232193185253861485063357702303852574792853421682129221068386636489945449711764225875012848282324678346138263191515300141160873087469603099681219900428308756677086052938577609487,
  2914362604293980489730118937661746156027306313930853188819637558405965204808843053891842830164392964785882793078802132174659386935257624246585755537501071867968896319971472353089473753834738607881907959866257487781337963912193334919534331582358400338994448528818539984590621136496438067178152493721687880139132866182598899861214908540886836257445736095718786898133909165160817181906148782001306595708088866842351507517494003963976346657791973868862167695994424304691263512891923800569025406834828331337805116546974767784594569653859435325029673273786798955134313108682221063260326072807774418007676532460755671860135964133652464331442154823358221015784379860186874617914031091279621560214326322547835068591135402712032634373184663520684004495830487457303822502123784029294018384404826500490038550874692404529712283772795604010388573601106786209824411084348682283650697726819410760733138808245290480119331553590175082058279829757128596945045374438841113689585688294775765203523868791220793920888413858448323958677442380649894117691867197085566844392480587936415077008850209953821279134907948142300484814128555059423074036600094157978411293058341334243982987718055390232489673604413769080862625130365877023776941477116787463395680155765578719822027458810919720536222239567582387291762058870555863798486602914851371698629774741784569248014720471701388901116774890067706784753248134686897375946209225375024317143556672092686697893799072532040836369190039538700656290959993016294662953920887954742129409031783606191265647533715673026403038258004609149535383107305553863127574097459836756958136465680129359181235612234398634288990253367057868113799701215176415948308856123955851004871098199887929159433103269678235694482610184060747197999760079807549832576018011579109233835911570918385910652971748476053442568272878674129457016081283364175604681622518240136654945193501914228982397791439454580430367481122804206504684970859074313375308680074238699134245314432782529515341022186304409040071874501395047704668339181418898052170559479789068205691776363884121441091507790904437605531094912961249426962053185845459971557005555117391578256344720262573152858728485220424501628338141375944034232241625672253115226996090316408882208071896652814400054670894453373226870187016406611034269073415851398222824143015743920800427039514923924054308695860266320260796694790188136389674538440728693239530617795875360493689713809027944819231311009941354606075732953134993255353956925170131620768155926472177557440766986117645799673284877137197875125349894724360212613163082562227185453073340441074937364508377836575797205476654657703458092640787181684217659906115752178022798254174918053545534090066108292566947919641820027699548030054472043594165289899151364665689729543797369752885576200694061209040878668972176564729264876522247600287170528577142424132873035545302662562282853971411408284083844085108911094545884894058980340112961762292842439580450676519908568266832433118050165398343115527204714416497686913590111556648037391390419521713917083134716123508928710950981272806232789920449747985978427013077671589800410653649647036306671549056237280285075442048510201509828426377523083046106535338067261984914802169614798043241192405995659367453549435006208887237414104067602823632080351017608077029579323192366767223753177330456235042774504840286147910929413162213180136923291452196289574017226574391478916744399,
  4592878338348645609775947257467954877314867712739797787984042572550927315578749797771234097555429677836275191651807249829610693937308845156750604124459118498305278005900957716851191683338328661451571590252286695361505065881573169954371363053095277372201905228071852884719613947521069114977748045842660690911812851866097581257035077896222798202106630687693193981216300891959524296386839912438003681256188844237453510856966682142057900607646693147484332818799334941516125571210695674621207217168679425511817000145257802131172310221019285898084376875509816222111110050375033349999492561230966653932826435257716935800686523725282510177054119130232076803210380706894132520267042590348076656476200733865176782469397665458263963489590831920544213767738973824651572011392100662461829497485738373136424494089994217835003908804747662598890400950314626412495839293378856426906767569080793199733039089502129632559462207001782638740562732266346374920699653023274590778096938175285091825099312460559350530661627639022644657602059136264259012769627716392117194394193650097785385665319788227137190402146578914641640568116518201756728311528500273784107626780436167200687295231242047430891698469812524979338578548261653319738821845323606899526398495768286469850465375055403613944450987600373841031912269607997470319782357351173606381571904161883614371936336430461866009041737922828507638687499344306203006831533448853954313333772212944874508759065776167954501348840102825003885567415845251035465550285755188232625536221372438872797937107544921859356579530710240728101549192771823148235607359893428835770362219451814708712232516550443110401513449337305075543029452243680306976268541103392150162518251937470462103137836924440815930939676372109392211475929956867171700903529770780350681624011870202064128636732083669462056227652415884601418011696460728304106017513890138129152906443134317496893091506998889840040011849331488191978463696291787320164791735758612743703709885074566579621676552011682990957943540670787172005404839675310363492680619172745618106291773999059954910417182837724555691721589816423490627803518334758387241990887189581765719657540508224624606003739262196310305897741520830839334829174253653402452906790218253768149406480957558150817846870021431128743921175687053833145635121373039319208109820115425852208390674646597692677808515139472153980157650802373042035274806440141534978472644048945446578376836326550561909041772888077612370692119474760028415768905188253537058148166768933745780935873336161676068901371735286739326164014546953003803147862404629191389646844502741894978678328001936140580009036225002156841913834049604673962693225113392827020880143034032419363940385221791406146057632164663694128176803942408357208452912983702873052562736001450672331963289641609575850942916483649735002085061346332139874203037245562904257114590048382975584447941620924584327200336438361488338970990866788274978747828656983561674718172990706547937243595039632188796513696864359383992062939992344360610291617436821567416078830044741213109147383778390358183277809719133032896226570543010008452820179622116336429188515627226004456310978440750645526227652648583712178526352023350675797567466520621804615093718706315648844645670235444035064433853663197404072689700462464867331566577617639717183739164964151359534713335256997835558639744878077570201537653396642677375979524169776675870449967488300407064460,
  7247380721846356033566238823109400567106762609051930871775840230914175797914531124158628481094598717206929575606530066633614718284722404647775481759689787164369655100828754151693597627246268973392429904223764121125401019993871686355083614337390167489900145958697131350137974978582133015829565587668738912315729002623630115510451345194941303559189980930172002900084698438518544543605179820098188685867247149915847315749184694426298046655996828502488265284493828060084454470656277736077629443885436584508674645617601287517806253820175686782783956396206715788441377735592134753479318525471217865043656978041455291660266639574862141660777681402344130322165057473111995696365933721347971540150197024311988065398945494161089673304403763265070885422327703456546000499011416260335855143518801193415269266046840053552417466498084083584166461829674238285951195725282188663805852447068742162787515349793273071186476020321423819132273182686692714378310050518969798032588235720581350122615036496841290261623981049769725134893942718308571075787457610102251314567675785092505045666626283301405326931647107600273247992814025810505671038679195663098123352633876185820896272261090589841803190900387537156555064198156627906589048220417016145066360174068934891642646328753868454159199619259134303440463482445859405384182523002958993352241007753493903366600765807530151986425058415153350562302554748753115529774217272872892283201539619362215194727716053829149690155804680999559657431543870127877226186742760568619699111081513722747412945391272021649115647581670271814566428023225930296831207505197848689993449147976757971536379751521704965451892367830163343157660738091213647214850772477626560637215221268085392764912069481674276839235326420597540087408594151123696100213175002385677729354241289376366624190526298522458252935421748752871990646192934842607550116248744383557342262187155318604328146417100036155359957101088850023967870162413171794639275722574589493604749818943498447479775610881246352016117752892684505947546005211322181347296995862419121304057351736378624603203363692980328289140678106601749406875612982895289655773014078257190287963447044734048609189898963199283215022301486902291963681719901235878509213712200504836137937124532481328547357204702099717074689534877596160312230331930877874517975532481584073520131626162573996618213626132027606613868149357394412709564585928894547372824103766172877945803319195465872221582757347576482155729887573705553702458952844893190502040361623226196636690400172341737899754040512826904928562912160239679826831725248756646047198324180120281676202265768747087548245559068271296972449836068365415196326873140411134852383041921231014219716079529885943563957193988370976381124924951783194417743407936450372075190713569371790802851493231031532882649195309011666799575053786411779241429323669188566907539459102599820708470167902279214372277486207030123511692081157620145875452403076593068589196770362667591647562606712419786874464773544280259596385598796896720188405740369368011740773879457960153648963062479677085751666466242840999978988520693324753203785784433783400976376693802649871990891872512011779986828320124144929218578208270915247254093839245161852433299421064213509284945054836565455050478913662884142201893998451921318417988330236234680885967455444610297665372820175636933797660017309429889884611387747649340944097162232933852517239255442027758750690,
  11494282370160718346409591358032549239510270999123891376307347532411732287529616586905015440000485453831612502004766981718797900187274536918220281821951606879385841103425225473464795490607102993880772489975426516878255321563614900917914876620556893373880338068214615946917048621409444081429538980394508823515220274396174442515266087633585123206698610589252200486708261599021661881857650165974724471640247491548393730318079560096576705860258472903150086868665791718936401139353549723591125263960190306784854697048594045447882302680203457601092150890548821650540240652293110886913250231342971293788452589584551938357143221353187473062507790175536241904190192839341671644328805979891307533410555239434387640200881570425999132734998407911539464909552511756216663761084987013740315132034806215167177228329435263152512509689038117350561491823901007279248921208002274302613510269392467893768225585512457880353771046837691803634064816144259679963679939915039942848358719738961940637516296319224907960048725762355164230610171742900157794708794503935132381599714510455406568427107470683905948809465761564067777616893060349862725254266601148327919338593312766656997495573551071712801321881512246636645120554450961542031104178769049641640022257523494500530110760433309507564090248818501383269134198908572075906741700907681684438050671809028162087375000138958358950907558438630582807898073727371629723884679033964622414361116040820120761295297791068805914062348158805501878836270187507124848541854080757283212220243558133810858637457572244703741896632199954252149672919784202992376124835359425662392648386804561556347458088502584724926317490153750408256953545018149326807363363700968583592959363393624022433379204625219325183363374219719147436843574174282483169278021621775437733275073529877058785452237270402750753628011593530286966949186128799562171499255830978728068713316726869146566587762191279991934966473358132854342112755296992243497835766609697877570429084260322839279712407772874493801932020263888094297207331382058676694197972557110261566624175543969738222083080511553608174218639340215403460790816646467715037642916912520117871144509881920092647302044071421889688983595768305308236900941266866050964688638241828085948132143867199738778514320180153972739196141592364223110766230789994948011996648089956253229037252566928875963153706833201880644872541800634023155889378145831514803489900041482352767635072637663643929317088562852104049654855600707826898879953737120564293440795245463348194901146712288294404064058619808185708201069957007208502650826020371633442992799564476269147171776298060057890420133579123525732295794775993943164116896323120078367350719994816197649704349312550082140777730088444228555592458667290507424753387074995304982783728195479897254599629449945323046312828787754261518552228126368754598501826458660590647305288557297770091424213515333052724082662165695492927715091980336112001274017367909917753065575041662678989036731746659237955710497515293419106265411179581928757526153069684778702080219976237062976522968990733071500193041319417767606574240484995094806323946400717712521656559314620367598802124042570126356035238538576818211713654498694704072780792274702976364012284708759513885725381756885737638557993008883142174581635570202558788484651243373733089659916245736227002289234411812211750884174961618904506331610646988425154179413142185968368746663666596985180867,
  18270288735323931071329398822096166658601689485728660200480835197291727080764748841778478492633391653407530943465970829725228069310631655275586694885033358624279749109019369015708340429528371555747752653579514097218514445974563287963880540422805486432794892655426034526626200011404678139709595888290171277655960460748958670537085929351032740723981157483528796254847711595161218396687689945570341849923195248812606772469399412979413127226224804019311708260486276157001312986833468966198197852905456468622167523041342910521410961767780514574773594256463991074440623593922387621506083023239193332276232423648079660661216564716586618619995292463177018860888908258467186665618736755149246185671490584892885874541478066090614164828921446351762549128182244998428026831163029410273473937377953715341269777451654508125168840354236605470645342203182009548692670613854966706597273138987139418251798620760050294212983157484968662203149647485476187638980309754140127425947026704191124120113410855616313616478534207714407500857924499227830080835346597055170887397045506266061300236717198293370291059564758619382706629553720326472981677894557180343091218319973938479269897686020187589869935750870217419208576841910800770576560711591496084367171158187961399733894709774428536666295053360265559307985360078047779397855945463750828827412464879996766020379070409745783915674443034565985112175925305077841166697623524519969873647227954209509936150072683237788557352717554025929537438860389080016831025230344547822432457047547460402781749211804996106673569760740667938899823894213466258615564092589485605510506012901607002056693286373006426730596684521170228557024543792650785312554670086500403605541954604157024413600800291478880275351818245240524542076830033886521836604152009411434644797521853879562269904168370597343306043453966828052851294344246023347757693361477423131487708667252362996313307425859379730708041155007332690095235804451831594845782869125780832089727223169216498969130519035131299300517397587850583365761375013001614648316837450274726251858327125869825710878527170007348738468051982795753415329878720893677327837938535521754816095227370969290794314932095116173310287042478066715162260157291297386858615976024098856379755964514971232957244624491381640041201979199415487800794895156782583258772245987219404737504057311518319869556280138033293308756136678117808146429259861154171132188610185487210349788544130091429238207564743869593396703560578096634628551227794016334672393947660853570882648864088978405072953678326164921184404807076574255276770067095373039586045250996280651964033795044852445233849901602718019668061718672696907399034001651778732681575049280086892285163175122527627378375277474729066892907450391045880965609016278678244432685233799508361541356902213124491121857518707966893182992063510964434857817964113188464980596223817035790188223241333593222807934868092147877236687065373644939772987757232472495220870119434515330006784271559312365050681176663558268265906778692023226928298516031877134537665880306168216145590258944058940665380984950629977892927220607646294390554919957908879056972607130604461751004196897652299359359501051911272314970043716039940485715978861725374021908184378282337278933336903107427073653014741925739840883329201032795350530040778723890722036252804095633679418126838391573854751402285158588092008570458122659452771023418112073597179144658339630161344,
  29089236690212605041440507721584829162214792130090479385274603100724846567323332008523088685474851038230915707919070740456919304913175426202230662315219478795182407333990690792287002459740951901307443503221710183532953237054631087260244477802286769835286613702694160524930772708858276451792729845637620531752334495168408898235966985038944998249986877061917247787832256034383407808717618270421936489988746740161445006942019182940877021799238186392415978247421898585336681486469197518125694732208323269301649124105604869426429242276442443370170476658901056194666692937285128348176492577541559730375458087947978269140975961915928970486670132246776979246900037023436264806204775699059286317088017149661359105764677032589065469798360800374296426922917799940049740447177611733123624596821250054899876570780828788827634169606391732071991607732734783850793508895921206954784820516573536630513748205159776070140512333259685962903995798796787899043393329104689971938162355895519798225481088904730418291082004758745370191207695408322256568362211853474110604309710069998245019992089710653853634801024049230476571631218126327208109990313647014822441948681195612108103615603620586410540219925477816409900997511755694584596021646340425234512720111037349808974122013634606887745396892624012748275343037128034440711197594672768960732907426062673734842427054628420785525494429904033838979819267268264597802183890484796299368563074114225587464803397952020050495596507012283519531136602522864152647122906535725837417149528191011435723992999298368889765595803207493686863797197519886669069990654066624803394999435635324345665729507646159662277373887313683015074830247842419339726452127083889396776871331855022987078853634883374957687272717912830368933795929055360957458666122629803067892165959358010530523991796170759976655767313944978783563617122291176751277805212488493980111608811649484803150153651343931821537269796798338720873704690712537400007888632384602405746495947954169290874176159166740944476100004743654485252618439320561497021478239630867936329150384619576262418416898724986838086656098497433598668362013422817862416154851035204179350592117759463366665079499316861996853856446533890332415889483310399113022004001935127508696173267839655321564950014063884585835705238575376051826974608248916076730437071419260420110416065591009948573314499552363811928647414188217107814598307501082163778955948169026637394693666880369809615232426472631811750707868555115939749140986520000936197467070410784439208532634668770366806729542208704527126951585851964216217763243462883938327546625114832459671957756035479369498978294607451264328949591276807999541697553862752048053266407257213497843347539486773694857420151757792102763510599606234173215496424238249718728782474197789599607754710337676534369889019434374506139464762947853070202239053976870502864480113886095404264019372043651269061171927633199532728665631418413950026844910413381177110655381967925248975413498308666196018986358982723258714558091280250168064309373739048607407008606907760316395696374210002744871019122494192112637220801717902642582824928462840294055327291792327772515296383100309539603971638271566170985170843138091912476866345717627952171512058451559145494354961531159128817803415463797003372484694099273489117655913268010406506406035513038225675738348112148798503345179260626773013322976911496533736204154995629300598274450849465225981768,
  46425841606512723132857359847231947850607226450962941259709879521269616551938217633796651764486985798688442670750000423583189277811214183783377100686455758098765247689687328005139762480872021654336099105987685576502559892855258797794538948905115347047570831592902761908430473367190878595220528046075884939640963311640015121271856438643598179175443483421374025093564736823870129023827461436543469174835786196368761543407053347407660708246923161119582369548724667457811316674456144258775440846303578342651070736523628357516998418736965264262359819309556265274973094054706924335804310756489481520438405485817092237839570428402454228088679147996237261485882140576963324399386572278813665553553194780499844315325571116020548487543556021787361555411214737243708983762059193615897575825999001262410265488896701080865623101847504453033737920004102596311091047539834958820846841151193948092899984107439823670180826933655554425968797933387743010062802200337046473203731945335057837963517877739130263346811667507012350808099772057332857047968583687015253097251608143167985753935864716792192659242242941297371489661058025481120106052430913510153345236836116847428968907033584307468026074303880703481554495425664790725021868783211112898935993438788697930882371115877987913035879630920620489621774360851543064446538694988680379452267821909399237900358270052839435363345606040514962547240509544861767544035806214863154934526964607556573155596818266217423394945963315115030646743759367426637960802937201263010987832700278945657731428317302289780659576232021938716894339106777272274405519591206168607736147266299784111867545843957196039664283257566477665085336802225408462235672247299121630545788277761665931760863026488247613404654393370861309553811020914428649647035670800320132235675224375743044015774685486909787331639471445189721930537636315647928150026529913138202038120786089835638883408754978365150811961448309454737148687241981646071472324484210562086146191824570462876158933985075044615190346561054775892695036734509125136251573478245448606563086361564013777779375105722890695959927856588049118804938731546002705449921282831891515152160176036057407936180576026780331475968876792548752383573404371894005500055982498816246154030933210609454667339790859749880425852093172849641691269044008327503375505164808077230362634739122974800770092096993407249947101791874757157511810868481421359440665893419655525155279888187173524717952348047277958266015064691563165836204300634792925439372087668559224929745014770958973352178933750830382658700455710823436008362593702646002097676339531464433593944029002388269037206915967294672693674903588166262962301232410388840928052121990396786754665349649615509472830845462884617521264031469623737285011799072663434028470262482096179027928405591564567231496220305519313320686577798976027702682602984159337135558179951796307154141429849527776155026029597723520074408954966290657547891492627275627981393204331238740760987295727636531440365711866414569640909187652270509875182504711273968245755353022861111894592703905413652939653442937379182019003339049043727368377938800224852100657152197978063991954858609567648092248459802871380315874677842954707160016710410603558830812891526858862395181150135442966736697974829004608778878077248468390056093281929328074251593385531106468940706112691868856017723121004570861416311503498838761999703986073544010759695236504104193772354,
  74155344578682687747470230059969950675910335001144464729488449376296534253141821977504353535858203720899349956944363264443424841328996566167424316959163426116463162678318585846834777764972552689886390309999757915311886965408656411970796310194182104046519976944521896594763691436730316136887797585514566772061390572528540264555699393119787960709368533204707273107959583970560429569002251723136802435704760389842337681631064150946408778947020580469371064372275354783650373059747916763529410087201559175068123900503043472778616074924186939637116178026119930454406364328350594192784607204738473425311121430524398041607818018178086579513496144822985927607551077078304766350777102309752458260678892269305484862077427982062378690902819069788395646657666009718345936052497115942425690885019926940144952709847487655221897543908905182672382963730158520101705216013772841462367957248138340531788998595787680023169917405139581123996758884559635238315295860249012822917712552830714112794036512041937684295632450710952957572778599366195019774397044457351742391452280844385545309805586350835247769938164666221119164285957389598564053943417442996150944575188660663057058364045551745312592376999041916311008003217490698172108411787795130050272826014841247739216588410094622080456524982720515083529348277135613730278854946167693242128743760021673041975247622511897950775986247084758653824739149952652416452134223699413140849098220558818116731935229067002014478630404828506991584373956461911656679469265709049245725805483296313012689284062198427335323236932593357982803496159813978967922120240196179640118754716098550891621543810277842610137502026787670956384806993571601656113799541999337308346308258108536592161829684543045274280550480817042143126294990760777170348622218032168170533817211621096038032741945751311202694620381963334727150664263079656366858110916254907141518198560817204911470695974434070905473380032612386245627960464442583470475792064198349741438504294611990358641429362062690439869861781825667331982147018661315215522154866082955048355668662817056780070244569067117337896661532193860709275115680153242224326048082232894835830870342842253558645463790974849848219304260274537536500540812761425257928113598819728436847634423681212691023208258799829395274896188522798717559578229071940576685215102575908497895235859068732380172536954914306866455340872004576648509084670582684182916689460872106031148895411613760505601844389529584871861765551151034906228610328661230711334531860891125944594560885311936122852169005675184723247626623548094611110044682528261596708413218744272833568105476420291670141248932838578552047485923965843898673561001041763004599889133512747591622345212118004968304122634992392729051220353481881873152825749096059321886033016527560134484010521783935708590713737133750769201157630675863570769383408394563066689532705135333627249390536666638898759140670670851726328863121587681161054346411255679116209163307245240020283165777719733092358318289865437867638401629167480069599582392542519150673504752180038167164833683600858971468109859246997885918415631664031526347059569271735794217508538542501887795138945634784540303055622322739658682438611660275769738018415344459232107002408454898260291783054914336350376386732281022566440030511113992027768158044682875576969902126397170065247159304134005225859447965363836808515674514204528481996290420234490683827457077482562709911585,
  118663961641952027705805947485814422382987484502728551282641185200917807539415389104852691163001209179505646578287830073715454323712488020173311595093526499818671163015013238873367442835398727399279900643519648314888251791132632226422465279597825662447808273890488825586276461329459862834116853357558414348074253156887318513548579344260063087977933768966502032965511499053555110307799165894157415132923262686194833310931743645552293017457588330785534993330536809262626103830914371402153097138343604293794214209136596378689957359837455219703354402391239616105122599301683302433778623481910566404173818955215403650942250820128026750061038848250367443496902191754107876015524198801020300850116411241287996402247469641381627938059346581019716975529540532024942746895745288575228914137932569891014480207786420044217454248094805092860592418306882346158262605917915509919241350558370863888911824790227786087140127442175275434034596963541527046136446515269252506178518705726183780895362581558347145330162881819156972517052863551686027030223473290866787628273964584891701558249904170066253977342525292110672364101513398156972466937337720913863731664346935617109651520701927299310440114748164629659349404787036745079381538048230365588222061074519920839552448902322833777854503346260227214040015929241905233721712737847001073960325119802996929604553603388565977694928680380142417288742070911030197628046512343328680315190057762825456397529744041289283940125366046008274125590104108023407848590686881536873626433264606477480074666717270647483394871535153080669119553522332546271264866284037494947190173434048120541826017138174122485397970760241595067098902179680170433734476477651932858681346907766745591964349681849113158043743407649515228298797079725607594079655958815028989672550891482701141875884927867993228382702230556595798212539825710969683781234184960165571731075436456838973027804543558292454372378767659086937150577394864266313738578173662347032129404322213569302017364083069290499180894362488960770966476344822727745737857971287038894015865866758778091350946746701598951798361919859492754729286784719609219900140180581689409771161044361806751582281031281239346709866902789035499332701546892036165626226163604570510633843305977421747651511861732674984414054670541667120339243889214513917518825842327161723048402442813584563268051772781269259329537527792498983083178531095647002145583441962166734492149352170756189959030985097697313045267020317503050910676558257513399401085708677178339150732045763683356327123080738504187811944166672597777825239127420335087708499770621605775936698705890706484452554435389905152044818467253715854950949248855991664807199987464057071153392495768529211648119077677789539660830170848874940619603475960961554763506347129241681820018459852169948168614173192105222673859000159599150963094752986786114457965923931702466176482491993449099316364873440403358967829964555227673822635793900930010463511775883222909836584496007566217849275639382908033086298943712130338930704262416207057689571797780315687158036717712381856520668384337368483162946442010794547735743202994577789888423763577395019531369994631218625486602730068751395099292710824690004382463285517112264865862616235447646401185945772958098437364102509349278439645338606042628242835569891858713194475560662409726347703301260977549168833114235577243804496165639732508754718570873372069129581986140134169427944,
  190338547587974848759527166129902537950570184507053519471810734906176295881587001214776367863207395240230862813489817100720840770610093737032936630225727755570742750814687181412368334729129512511709352168281617326711013951643812969565687914133792209969060771005833648839467198258622336456064903373474784098707974005993963213244418023288399856073991393456390339160709829020772758413611742867432873039988556426090641887891368513135344112867133058355036016969993749835399100932149144929830038874739727423852366685727619907232862598986396908595204667766488784258116907588864809404903820252571399965454762385771701049993583990547000421655717586707194680029393689354911225865985684068959331523700699884619261929335685945724221427338215063406577170522248310210362613158851714523030968716166836101646532977589692618334030715983654605964398743301932748999034616161442431193634375139238635402943458858875073986003853745607947444921636980295242034873615377927531536595394962043343692012416146645936153060214537250783746386865259777386013056151418646484157791967619813256512335346153607997576544786693051139935041096561141602162029556301768883257325817182821309774528879874321468713802115304363150779609665102222880562729559407495672578071698915408947164392591324326383201439832593202889831521412345465770842304848317281679873529675039015954240909560177032264679992762628809089542399119512289828164438806131186393323584345185228105792868195029396319241251850515444655282405396696329491931024017360276438974473042779978228372117114460381164678769385458648126934659280488024772013855133917396947961160816990827167482257401875278902313666233529330000224560226037995932697052843565204916860235064261363166956192905480516452084204541163244465537062364486890106461618067037312312865486182724747870644090247052154719028749420355435156592560577469849392494669221435777605269499733464299314954142608297909882823785707057076558924488164963314689696652102356760171574566695569952561440273905238098862463957099349493836450682900445252003706212988024517723255526387274085063653214301564740175679654783834092058906097547038914020096793848676083108888380111944046042318616878445937610069911447782579592276597298297066170460329662986962815134976829506425219145995800936618583030128729327281733817841765352539461233662801288699851193581861986092689909487387909707663304323575244799529068940995515439797911736764512200417706846593821583092411385636564376223007458899224831290957723548299378008524806231686226630661167189402203646497354421657574720213024147080622159302812174336442195307927085362424423423410249874625886217800727050819825718073893090195383238435052434830797328484713757403121634101114740076066156639390562342733425263318438849461754064875377866783636290578305381944776890783872056191682940339407674843774633583062717996640598139171549417790776658746044852224936294425677385013936533342533647281037870717034510992203564782712466898764997325263425560915469256285911961010424168627721717458260362786657807740351829490903802053418518476333812796647662008153763556168501758438303147400371356993365323622692262018581069154705424428690836762225554368536347199017880468494173235104864457943206115028162039014513690250370702745342732462975767751806674185877964458932308007313742958566854853724345361253887718315148908567576053911828900923948037245281541940272687135005924109742227788968956507792809702497248686877,
  305666629175226131557190000414352654148575163355991939484479397661031062111033558042598654701066310667299916419455926004295057605632482780669154221477110834691973778957954690246392459148833059970260485058882444330365196685121584561066987780705666853274898865746051401949647465217602844026642380694482488923659500725939533568280598099248408741932085260211316598645873136758454722823788029226984051423033385751948648150829488910057624676164573914240566069866083073051530086580918694935663510033667228155148041807058285012554991998391618183827923850980649623290726810258667546635126535704601785409704611593144554755204961621715770479211834754596002708555528972219681479077601584616046718298683321205522414489633780306884989039867855548462138028470227165903945172440439142315921562364452168992785328161158052581055972664045605306692633046451158112150095966131937898629345678649655644455172003094980758686344438301075230478102310996182809302610700262631159288399788680726918466864867406311648052382977669774892784209371303879522015888436628477069520820271450195460039869130489282876928661313924602579797329896142942682466904810805822177927090671725026065271883900022537894014684264158200947899069682987594352902398299059858442491539208684619605300685149133463863514131043973740925707130550928375671428826473691793701944026325853898706615972396966116978527146153525226823000922203100788079662366044164621670153524110745297792698872799210673180960714967421771399747870520884411995238333976527137817892811388293557141409253236595232531875448512597450372285489853197948461420022419098570206618460736194524788069317649507045872287696882684962947281231315387488917146089874797716797065915362274631749530095270841452755245718337022331455051731456283888587370405580296082774603068426425893494902204745877959138983037822455410322614207282714532832432485780525295328775132068861450361695936147887306963308082369997594873457149888610702107429067708616311248528418262524590656146322034545824868220849195230133586808812763984087157026722672566664516139948822223796412074500883095628601875520566647443017828964701441590135767381451085187028776483219519886163232409282951044563458960807849355893579185623032277692238409069341806997278140238029757132389734352617343275501252441123842786832942550272799533640566515348867289843691521934278139713721833745977735469701396819171111484822059603517228729173468390468501772648706616199974032012036784554410218066413411748184754178711394653816317474275870054872305176423449989405433415547617273856316883627108205894200519468780872594367682148234851494369336346620008342256967184022112934397194097808081098620385875244219469120015395386027589118801057350013154569339234168635555929511017134729377930069377318821141402966664240485913844963481027419159174204195536262527767212121940196752938829272191020787616621148860798231847628529646280969128637655495057172922455702141303268041409304760808977821595752027009771119372879581087633084273813900899192676588602331525155124690847302546371642994946836402996902178720213022901256616406283763426223665873143868185849743132259367375241965945955999003161630957216275755024461329989307082137955899464614810616540585377924453037988216113145438264631220422614999956658514476651947692770907089313491772700598516365863587201177086024414690113412066580428986379324098050630218048492996825665150985929056703397423840561155427412037725341,
  491575466480872698996160948354665802085729802265549699211762814259400531896207112136677694003450511166212866690045910328816403937921727556164870001198510977558945964163511194090410918190260988968208722345961831733383003619524073099434941500027997036451037200742878825544338834449700995237002941384252363695843756655496564733851095292704811418572045479596777332328354349888407036132588337673824011611737603738404099921286684513107132355615653212198989232466589056746840587034310759315712024642803918995829095745308105165202542906210196631142013324049916696077535009510178108324288771277708250647055394532628907659485545251520849122359308316659911238417087350535322878406738521348612045316064895043193672489896009011472376561185926170206648568649702239434710678722759086157235470325111097328123461369247964138098759305851894549694273274900379300680723551672290384593408840688174235147232101381442698036426479763659232868470928173564589954405420449597382121931640594935639488736881489223786556097163507015983046458106667247550485564857841677942726590845973151381448668172398995026400776769411171879980197088535464409816623371398975014567133454924853237673337629008089191696561114060223870048940525911406830309290914694250518398670446289392303731278489545645103562225136139680569408492690689602992822785049764073928184235759981541111681328020233686163125411661892003714240762817698724006741549525495743154358842398172140923958813779953560455141547189679456023625675747213909174738713014316798664692950660549020507505789877933214301925819273857894296375528386351814123363546740003534515367225466416512023778213577969256878631462216665931755103100111699018807984199970247283317190498538301775356369920463879438201737435249557437447133736687607651941030497443370748062737964589759713186529624540044345084331241492638460543586416030143603037257028799180344123526634115051909493889683821835969203451523819763099584291229784309413202677104864364419316350665631592324953171459679957763545383909015304579436748875607770752825650010527951965177025252866714749214173221819533443991949636624200148588331547552716393285024320597211061056516853711802810867722307522960851440005431974538330677598813268917873758737174425852267127419155597163639935793012787792301411667152386249292130852455892342599583749504307099629493629790648141969848385659312181428913890127839819367521557752019375030430479896578234094252250031455791814612663544532206995511465096058368887107971240371682434132090722648063525125118996846115197016628986260958428008504095352963798808288090669950574219265589168921169668389266047699038416852247772487903673297546655698156286669291029251930739262552645391998664810199547305220129724637449017359546587807574301219147655613596094376657450199799564133642918752792821945169492832727416535786703166689346513014128882885626387793239621382257483848110968158997458146699896284338314636695090166966081702842984532340410534637009907432631591539669660666484449554619904897721640258617289349333784699361203421190632861724129355743485856051374876148863581742068950384265659276255105189640447614208633142167846167128089338124535877986457296064712557693751194293755302984007421301864198829431685340899415988981760484797089530004750614569530771805510037392273147133049497978546352140833703091480993802613890508641041309322527157116258775374612711322188662430164923114336300176423494259905451119205247293200,
  791612798058208122263784875824852107502089314590052325419418394606540499840441977647445715312952585749357626640982855981058014301166937644316100781972236241383823798179894370737561397647528539206554915715803844074497495616571506073416075380208595260224879167321213662596405691183854911351764472781766325027925656029977724488731712087957129081573093549486162950384207428131186880006074479618470633708521377473431521642378400287081437078644890360373416037364684049154125485876307021280404375822620397084710825631365730492803730794794187625452209182421597651625243031661222426826324404907402706600552093300675278042966885308164397682418042506965137705362068541419577398608056510176151177040226590322283193088436674300929155689525260032598641681259707193929922530343577700722755665384464578700781689546526791108039823573262805030639332093146140071094310273898509961854726814833354786712253142839470764469353163055006723988575020749815520233271339852418718504384939344019657152706855611457145000124480935495698945137419722471415892257718892664524794760348037335433141998727715180963157572728345884507685189238752761211720580880129426780016975548307532001239506670036834110636682729135522281446098490098875651804668553612747096638631266075003698313951790194276891872456093628784269356447813134419776929502538747015150915581556527814528320546302788349978977349174521849628183619199974688002905265788876471494465483130030208977197495011816576507796757877020664650803201378596652021611568823462176851964012046483493241236569987028602476981019555047285733003150246306518386138551624284930676286436360747561258945382397720891744346835190642588684124090692396826958571912981758962574212552875505670409220449431148679284822933943316180344207565403721613163676961052902643308023945891148623368358170865862456389645212699724765950161154441845090624823607225702670658729200521622384649039159657311616700087262687932280981426525535547478774245521310581789137930164196739653904023506124753405041170738249225731984747605151778622870664197818037275906504923327911230850522854935689318749795111856337878552788638532025868758981400797820728514073268943159101642938126847076906657481324370784415274936017925401422503675668563988406757814017711103260486655327500017213916773355257761611606472957797431749623037969676242079437652388998279705043778060656760120600728288475913996874650892919183960880724460163823826201761524552368845416686457248071505103868834945877859810189081819319703813373391704125604365840129261878554703308617419508706194376213486110994504994570017605563939280185274076930520035745546119116535293671855507585734301462998948252172077224523913452025440172815039343529284190564526719001913700658649720447673370099992777271669893395572565678184863331670123514554195104965333225882041300422807805828768717568874634834193920551124545760290649975641677976270900347416730357505819177625042480685843420911695296852822332325750325113515041376947695341361065304300006410486514577556419272497522185261130414076421597168941699272103067340784982887571809494827470780035067056133313189542589029160722642593452386885062826529887413006702874411488288961562236364402707972371894910126501348812055465754648517352837691344204200099285870395628955384419000525826796295578654065040622550164910355114315892491620303075377548542855352815693262657090606612535739119722852612004587182510526359583182444002848066916120635,
  1276330674145006911190131717738239506457224645108763501529796905551173132325386756046701483987912600490513962809575938000901962646725982383377058060310766499575886228022909130921912901475161440082173169675427524206900343604764545410543109218364541107548909852029336765754369240715639023373033393337827999426024801743953871970228247090457911641515137909881554228454102563496817711297124553042977007968254841786677637621907241379409936772067877126795954253864609663966196364448531396106168977654883284604109829462405961437555445209473985509430421391939906815387705023933502744076481163782864713961891861613569200814564177100821111921706154539126417568545858732774034649246059542830479110860462383142599668237716975323485663529282348998469651414392663840581581270267327256609630210795488000312524316393197083334174270252503893005031131921031132421376436210757770226861129094941635780443943903363596005259083705471162170256817770291324394063428740715482899735140145509892325143812739387963995109099122999504281517566801915924150824121099359358820089149726321620872138226550474191589591917327751913995544244568034777064263787796916803100453666956614249487211639056636661434733431332980990447985325538452263438238090998299266160370227042814418783543118206762676094370017441115878426232578307152226890243883654901587279205638247441266987441488511163743839461050869697299970235541151799894792576045319655085193098466916898751125883715418769235162478267146533011593469275930144610025879482251202408568728401745085203680580252889604532458398048492048991437267931951774819455250966977461383849972517001206527865754568158096563190578136235615302340484883981087697163848814763897922056782998398984884920688610572496882001176676302007924338470291756118465668345001081738783792269137604362354631896901385401730463882996076333208456279741890986198082493127895230612759753349737190951252605089606928764286483600358033541084585344820007123352422618430158145523187120109455824853992132137434831331071454827901858890324483092171761265355776252628036115461639161161100906008103695712063789345692543789472095559822080067400826591327267200026646295432804282125839110510466708950183893840987849037143814847885442947633016840016936286273457492824274102067721375539232932517347744889740693360762153028828086035663304112171604380776912831986553610855097423537483689404890501326072131035742523837663363269334577087245805045384030928523417359656322496751185770644098247357687772554752037277851919348941939835289270227813718621329795121462029292529693885265597974638210692342354491885219387858451397422010195576243343389432741918342597936059117885008542814147904678668439626227070047541376401488223980650173800969411039621208103833254574166632573269178701100931800987044932557986297760356498922108310026383487419314288634186602585523924935146437174848951093488686500355946936060060940270896022870475022819538268756561939537273007015870780005907627016922313257609589923248923653098484571143466909297664856787372304323313056497076597452527672889443609924732216439321859155583374909168319701406555713912857768552618242353132265612889966917727971946605525526951055399380000485590786284134034806422404041648720273080414862078234172428737397097986468389184284459025719162358702018875076550945868807065548468184930823474612517352759146509396878074734745384449080016140057366528192380984914346546729066031300812023714035934953631,
  2059828883520810538058800690160869398019306705716128970047621500921393985767243067804367071505447164223036647616050788801716266686128048476978061385181553227320393479870309287735673209437130167392246567883438075288962417819003561151337476213385189785022302959665922717944222473430963531677228529888118377571258893745690073534632359423785208521244706600376961254427949648232144639910735559187910127562075647608093198875941836495705614345115290597004255696483745274886725403672675673203421971477963620909892060305035003553425098500280378193664868730082357226178985293674720394172566991764258379412785992629213645582433857652661673138763877610146788653322471559055210133482225241480815241406912654451951502648885855938664968586100653628415919199865794494823174812014710738883412575577016325369163206834939612762788184909504945895749932237232604211105869846464329946189530848959742494152826686303102965940503470363028235549283733275300677558632483574827430061940470863148152979565011562677071858629800648982084336750431907598400003671242984535296087018117465564591425981470171956551850625839925709456066753925780962713164605789339965156466994701253923283594139933110189492869124330031838372252357605613547900603143795105184997325017447393743242410341329155974059985041917421433604598719976283800748418235374558354352890331700543001674570912456968789784225381916668750380819723140170320122586300567910228430715251265426951184314546846970252788121613329026016586831430229618415455583390497122332423042557953951454952536482959658469982935606915551481727014988009624550717144424960691491182898877176279735402550580556591986172318282128902748649486633970338160329516906350626477340466472240532759434738399463278046936801212656874627851855154089438542768453997929953866188986272013038303342995949072178913311419830296566339128884534069560064445839332728053462626839930699797418388449438098577988485062676917595219580576762272935207695889850668804160705177208845868412158215618068438692455883842773485237633693282631300865673233312565961283218119179518564988517547299469078838754489704757749696640552577257211676319835376948020545980724344204243999057804159964724877837868706060602382864060526277991468720924589708618270726125282018358359952122748843555032843406794593117090108026340587119057744472206846527784448711972116361246863141937818815522356254571751712888704934593544502395811886044748296168719684967175324735889536563116537131875254561265069820591262248594714347924909575041688470713326356977345664632566243575804390698697085442286905046841609944207429150872606777484900656123815012717719318950480629434416000914573386769811238005573804363777598600766315537822185116841543963636826103136849044188640750069023040700090323039911494946463321728821986174344779632251279353208603093672843365046781820612638475689009692846698860351621681927981679278793192589421802259402174227242245409204907402539393985768437514903681068027907454722035407554906805132579455170525776219656931794009759324693663890887510525016327038735820482213584412478738849930359552712882292510901476130824316929045559761849067698814983683006773642637647681247578539623679491881603229547695576084169778892466032679178629388031483802708513934542850456052006663659932690080116067758100204598458565681347851070159506879311230647171641904503104155365629229678886412438534686805997108615602759304679294662366568136567504037253317715727,
  80820724031811792250868872005963304677527789975203210637246307461915281451065003857167810074086319346046393558548305149393037296566361894876574671334443672973328935267774174496447216796463369910530478475130066344954174308714182539328959769823213824518164886873927508863322126608337567053546603348229176099295705792344342982906419039162819538885664866557641694517623574677818446608531714206631231410970995149713232125751944027686267600520243638913603768351858102578443909170583419458540419189982866456906081000249683776391917813200785760848946682120121944548392447062238090736889206971929170862190239982233218057251532999589579954815219003026732641665205963425565945026173584430478433074007629660016712442380443179246203437260557802510245412407821733892075980669206899832223422248285367419953343641595209620762163320518596677850873386922374082576605868654850587019210652295458049406702648854637989636816002749612247186834124361678278718438767838931074782739335823445280982962836353395587745918353118529498414354076839320261841426986964217340864143102009520152688753137260255597161035407389249908020975964143578547719385294585804611988743159005853422160449920337373130662180857299079996002129455060056246562024348261982640391356053685214086863593288318069900937575808168348430493636989465126260093304451865557184403390686009961562280695371034146444615898027811117957395339132646808068445634125796880079223884883942880130069137173090928131807280596157758489321013721844518557378187698228898115007245470472086327641590196374033599160959062337643069987947589616105591464410282421071322297474544624573830810238884558677114648699104094806737928438185933641916984318944160060444311877778769918702646313139971081225146315026763166139739377783920151192872947275873418154881849862859012355261657589085222477874156271783471936293584960660321523495497874196927747092955462004642408141457501533876092970101387258852456770492177712119708726710336137164926502795335793439499926178666094044085980528752177425753799718136196291573359126891428354530023880906176046757742159580964486132074585574924668494061594221883227467904293594367521644253822596834054486875554547709052924322852698754046849657343967797691964015549386818689005935760317907536725255021002995254667887751957307772437684916901186573188263253616903082975767221344371426025696954810788915797635061259546070519981254293269324865710580232443414281119782845159211693670118219727619529854301954355989590687493358486209210842619887427430047655091371642247125920190860465006522221184061282955594259730429688949693565964368232097634195067716331088922769466719776384955973424168137839164331419578923707168058704558125933547986275924040594808461116631180720957195896346146636399113579564134284630847787051739306792452595907058979634838474134049154777309881260337941975544850906737132314201026476349275091314267739682056324277604382445745811730699833599133859017488304687163460608082213917379] : List Nat)

private def tab (i : Nat) : Nat := (sieveTab[i/512]?.getD 0 >>> (i%512*22)) % (1 <<< 22)
private def small : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked2500 : Passed (pTest tab small 0 2500) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked5000 : Passed (pTest tab small 2500 5000) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked7500 : Passed (pTest tab small 5000 7500) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked10000 : Passed (pTest tab small 7500 10000) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked12500 : Passed (pTest tab small 10000 12500) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked14683 : Passed (pTest tab small 12500 14683) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked15318 : Passed (pTest tab small 14683 15318) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked15703 : Passed (pTest tab small 15318 15703) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked15980 : Passed (pTest tab small 15703 15980) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16197 : Passed (pTest tab small 15980 16197) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16375 : Passed (pTest tab small 16197 16375) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16526 : Passed (pTest tab small 16375 16526) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16657 : Passed (pTest tab small 16526 16657) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16773 : Passed (pTest tab small 16657 16773) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16877 : Passed (pTest tab small 16773 16877) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked16971 : Passed (pTest tab small 16877 16971) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked17057 : Passed (pTest tab small 16971 17057) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked17136 : Passed (pTest tab small 17057 17136) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked17209 : Passed (pTest tab small 17136 17209) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked17277 : Passed (pTest tab small 17209 17277) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checked17337 : Passed (pTest tab small 17277 17337) := ⟨by decide +kernel⟩

private theorem sample_ok : Sampled tab := by
  have h0 : Checked tab 0 := by
    intro i hi
    have : i = 0 := by omega
    subst i
    decide +kernel
  have h2500 := check_step tab small 0 2500 h0 checked2500.ok
  have h5000 := check_step tab small 2500 5000 h2500 checked5000.ok
  have h7500 := check_step tab small 5000 7500 h5000 checked7500.ok
  have h10000 := check_step tab small 7500 10000 h7500 checked10000.ok
  have h12500 := check_step tab small 10000 12500 h10000 checked12500.ok
  have h14683 := check_step tab small 12500 14683 h12500 checked14683.ok
  have h15318 := check_step tab small 14683 15318 h14683 checked15318.ok
  have h15703 := check_step tab small 15318 15703 h15318 checked15703.ok
  have h15980 := check_step tab small 15703 15980 h15703 checked15980.ok
  have h16197 := check_step tab small 15980 16197 h15980 checked16197.ok
  have h16375 := check_step tab small 16197 16375 h16197 checked16375.ok
  have h16526 := check_step tab small 16375 16526 h16375 checked16526.ok
  have h16657 := check_step tab small 16526 16657 h16526 checked16657.ok
  have h16773 := check_step tab small 16657 16773 h16657 checked16773.ok
  have h16877 := check_step tab small 16773 16877 h16773 checked16877.ok
  have h16971 := check_step tab small 16877 16971 h16877 checked16971.ok
  have h17057 := check_step tab small 16971 17057 h16971 checked17057.ok
  have h17136 := check_step tab small 17057 17136 h17057 checked17136.ok
  have h17209 := check_step tab small 17136 17209 h17136 checked17209.ok
  have h17277 := check_step tab small 17209 17277 h17209 checked17277.ok
  have h17337 := check_step tab small 17277 17337 h17277 checked17337.ok
  exact ⟨by decide +kernel, h17337⟩

lemma overlap (h j h' j' : ℕ) (he : h*j ≤ h'*j') :
    ratio h ^ j ≤ ratio h' ^ j' := by
  rw [ratio,ratio,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) he

lemma onset (he : up 1 17337 ≤ 2^25 * scale) : ratio 1 ^ 17337 ≤ (2:ℝ)^25 := by
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ) by exact_mod_cast scale_pos)
  exact (up_bound 1 17337).trans (by exact_mod_cast he)

lemma finish (tab : ℕ → ℕ) (ht : Sampled tab)
    (he : up 1 17337 ≤ 2^25 * scale)
    (h1 : score tab 1 112 227 17337 = true)
    (h8 : score tab 8 304 66 3600 = true)
    (h128 : score tab 128 1152 16 522 = true)
    (hf : ∀ j, 1 ≤ j → j ≤ 2^25 → Under j) (j : ℕ) (hj : 1 ≤ j) : Under j := by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2^25
    · exact hf n hj hn
    refine ⟨?_,by unfold X; omega⟩
    by_cases ha : (n:ℝ) < ratio 1 ^ (128*227)
    · exact score_sound tab ht 1 112 227 17337 n (by decide) (by decide) h1
        ((onset he).trans (by exact_mod_cast (le_of_not_ge hn))) ha
    by_cases hb : (n:ℝ) < ratio 8 ^ (128*66)
    · exact score_sound tab ht 8 304 66 3600 n (by decide) (by decide) h8
        ((overlap _ _ _ _ (by decide)).trans (le_of_not_gt ha)) hb
    by_cases hc : (n:ℝ) < ratio 128 ^ (128*16)
    · exact score_sound tab ht 128 1152 16 522 n (by decide) (by decide) h128
        ((overlap _ _ _ _ (by decide)).trans (le_of_not_gt hb)) hc
    apply far_case n (by omega)
    · refine le_trans ?_ (Real.log_le_log (by unfold ratio; positivity) (le_of_not_gt hc))
      exact le_trans (by norm_num) (log_ratio 128 (128*16))
    intro t ht'
    by_cases h : t = 0
    · simp [h, Q]
    exact (ih t ht' (by omega)).1

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checkOnset : Passed (decide (up 1 17337 ≤ 2^25 * scale)) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checkFine : Passed (score tab 1 112 227 17337) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checkMiddle : Passed (score tab 8 304 66 3600) := ⟨by decide +kernel⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
private def checkCoarse : Passed (score tab 128 1152 16 522) := ⟨by decide +kernel⟩

theorem bounds (j : ℕ) (hj : 1 ≤ j) : Under j :=
  finish tab sample_ok (of_decide_eq_true checkOnset.ok)
    checkFine.ok checkMiddle.ok checkCoarse.ok finite_case j hj

end TripleCensus

open OMA.S_oeis_a395513 TripleCensus

theorem OMA.solution : OMA.R_oeis_a395513_R1.H2 := by
  intro j hj
  change Q 30 j * X ≤ Q 30 X * j ∧ (j < X → Q 30 j * X < Q 30 X * j)
  rw [peak]
  exact bounds j hj
