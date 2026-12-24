import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 1, true), (5, 2, false), (7, 1, true), (31, 1, false), (59, 1, false)] 61 3 (10 ^ 21) ∧     closes [(3, 1, true), (5, 2, false), (7, 1, true), (31, 1, false)] 69 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (31, 1, false), (67, 1, false)] 579 3 (10 ^ 21)) →   closes [(3, 1, true), (5, 2, false), (7, 1, false), (31, 1, false)] 33 4 (10 ^ 21)

/-!
A finite subcase of Fang, arXiv 2207.12906, Theorem 1.1.
Treat all four new bases from 33, without assuming any of the three subcases. The first four factors are 3, 5^j, 7^k and 31^l, where j ≥ 2 and k,l ≥ 1.
Subset sums of proper divisors of 16275 cover every integer in [18,15451].
Use representatives modulo a prime to lift through its higher
powers. Extend the interval to new primes by rounding the quotient
and using small subset sums for the remainder. The bound on n and
the ordering give enough room through the third prime. When the
fourth prime is large, the preceding deficit is at least two.
Then either the excess itself or the excess minus this prime is in
the preceding interval.

For E = σ(n) − 2n, a representation of E by proper divisors leaves
a representation of n by the complementary proper divisors.
The missing positive sums below this interval are 2, 14, 17.
For a prefix product P of the prime powers put A = 2P, B = σ(P), M = n/P.
Coprimality gives E + A·M = B·σ(M). Since M = 2m+1 is odd,
gcd(2A,B) divides E + A. Test this necessary condition and use
a multiplier z from the Euclidean algorithm with 0 < zE mod B and
(zE mod B)+(zA mod B)·⌊2·10^21/A⌋ < B. Abundance and the size
bound restrict the primes checked at each step. With two primes left,
enumerate possible cofactor products and test their joint residues with
the corresponding divisor sums, using the same bases and exponents.
-/

namespace WithLast
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

lemma prime_divisor_sum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

lemma sub_seed {m : ℕ} {ds : List ℕ} (pm : 0 < m) (hd : ∀ x ∈ ds, x ∣ m) :
    ds.toFinset ⊆ m.divisors := by
  intro x hx
  exact Nat.mem_divisors.mpr ⟨hd _ (List.mem_toFinset.mp hx), pm.ne'⟩

/-- Downward rounding by at most k on every multiple of D. -/
def Near (D L k : ℕ) : Prop :=
  ∀ {m x : ℕ}, 0 < m → D ∣ m → x < L →
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+k

/-- Choose a quotient using the lower layers and round down.
The remainder can then be represented using divisors prime to q. -/
lemma cover_pow {D L k m q U : ℕ} (good : Near D L k) (hm : 0 < m) (hd : D ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : (k+1)*q+L ≤ U) (h : Covered m.divisors L U) (e : ℕ) :
    Covered (m*q^e).divisors L (U*q^e) := by
  rw [add_mul, one_mul, mul_comm k q] at hw
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hl hu
    have pos := hq.pos
    have pm := Nat.mul_pos hm (pow_pos pos e)
    have above := Nat.mul_pos pm pos
    have sub := Nat.divisors_subset_of_dvd above.ne'
      ((dvd_mul_right m (q^e)).trans (dvd_mul_right _ q))
    let b := (x-L) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+k := by
      by_cases low : b < L
      · exact good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : L ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add] at u
      have decomp : (x-L)%q + q*b = x-L := Nat.mod_add_div (x-L) q
      have rem := Nat.mod_lt (x-L) pos
      dsimp only [a]
      omega
    obtain ⟨s, hs, se⟩ := h a bounds.1 bounds.2.1
    have disj : Disjoint s (t.image (q*·)) := by
      rw [disjoint_left]
      intro d hd hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
    refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      rw [Nat.mem_divisors, mul_comm q]
      exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, above.ne'⟩
    · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
      exact bounds.2.2

lemma widen {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x lo hi
  obtain ⟨v,hv,ev⟩ := h x lo hi
  exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

lemma pow_lower {p a : ℕ} (pp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_of_dvd (pow_pos pp _) (pow_dvd ha)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/reductions/oeis-a047802.R1.lean#L111-L116 (via LTS Wiki)
lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean#L128-L158 (via LTS Wiki)
lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def := deficient_part hprim (show m ∣ n from ⟨p, hmp.symm⟩) hm_lt
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have step : sigma 1 (p^e) = p*sigma 1 (p^(e-1))+1 := by
      simpa only [Nat.sub_add_cancel he] using sigma_prime_pow_succ hp (e-1)
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e-1)), step]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_bound {n p e u : ℕ} (hn : n = u*p^e) (hp : p.Prime)
    (hu : 0 < u) (he : 0 < e) (co : p.Coprime u)
    (ab : 2*n < sigma 1 n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) :
    sigma 1 n - 2*n < 2*u := by
  have big : 1 < p^e := hp.one_lt.trans_le (pow_lower hp.pos he)
  have sm : u < n := by rw [hn]; simpa using Nat.mul_lt_mul_of_pos_left big hu
  have h := deficient_part hd (show u ∣ n from ⟨_,hn⟩) sm
  have le := excess_bound_of_prime_pow_dvd hp hu he co.symm hn ab.le hd
  omega

lemma upper {p k : ℕ} (hp : p.Prime) (pos : 1 < k) (lo : k ≤ p) (a : ℕ) :
    (k-1)*sigma 1 (p^a) ≤ k*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, Nat.sub_mul k 1 (p^(a+1)), one_mul]
    have step : k*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    have hl := Nat.le_mul_of_pos_left (p^(a+1)) (by omega : 0 < k)
    omega

def seed : List ℕ :=
  [1,3,5,7,15,21,25,31,35,75,93,105,155,175,217,465,525,651,775,1085,2325,3255,5425]

def gaps : List ℕ := [2,14,17]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 16275 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 16275) 18 15451 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 18) (b := 15451)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 16275 18 1 := by
  intro m x pm dv low
  have z : ∀ i : Fin 18, ∃ j : Fin 2,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma seed_low {x : ℕ} (low : x < 18) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 16275, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 18, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 16275 ∣ m
  cv : ∃ U, 94*m ≤ 100*U ∧ Covered m.divisors 18 U

lemma initial : Wide 16275 :=
  ⟨by decide, dvd_refl _, 15451, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 200*p+1800 ≤ 94*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 16275 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 31)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 15451
  · exact widen pos dv seed_cover x lo low
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 34 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 18 ≤ y := by unfold y; omega
  have yu : y ≤ U := by unfold y; omega
  have ey : (x%p+p*k.val)+p*y = x := by
    rw [add_assoc, ← mul_add, show k.val+y=x/p by unfold y; omega]
    exact hmod
  obtain ⟨t, jt, et⟩ := hs y yl yu
  have dj : Disjoint s (t.image (p*·)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hd'
    exact (ok.2.1 _ (List.mem_toFinset.mp (js hd))).2 (dvd_mul_right _ _)
  refine ⟨s ∪ t.image (p*·), union_subset (js.trans (sub_seed pos ?_)) ?_, ?_⟩
  · exact fun d h => (ok.2.1 d h).1.trans dv
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm p]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (jt hu)).1 p, pos.ne'⟩
  · rw [sum_union dj, sum_image (mul_right_injective₀ hp.ne').injOn, es, ← mul_sum, et, ey]

lemma base_wide {i j k l : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Wide (3^i*5^j*7^k*31^l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    induction k, hk using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base =>
        induction i, hi using Nat.le_induction with
        | base => exact initial
        | succ i _ ih =>
          rw [pow_succ 3, mul_right_comm _ 3 (5^2), mul_right_comm _ 3 (7^1), mul_right_comm _ 3 (31^1)]
          exact ih.lift (by decide) (by decide) (ds := [1,5]) (by decide +kernel)
      | succ j _ ih =>
        rw [pow_succ 5, ← mul_assoc, mul_right_comm _ 5 (7^1), mul_right_comm _ 5 (31^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,7]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 7, ← mul_assoc, mul_right_comm _ 7 (31^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,5]) (by decide +kernel)
  | succ l _ ih =>
    rw [pow_succ 31, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,5,7,15,21]) (by decide +kernel)

lemma base_formula (i j k l : ℕ) :
    sigma 1 (3^i*5^j*7^k*31^l) = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (7^k)*sigma 1 (31^l) := by
  have cp1 := ((by decide : Nat.Coprime 3 5).pow_left i).pow_right j
  have cp2 := (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 7).pow_left i) ((by decide : Nat.Coprime 5 7).pow_left j)).pow_right k
  have cp3 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 31).pow_left i) ((by decide : Nat.Coprime 5 31).pow_left j)) ((by decide : Nat.Coprime 7 31).pow_left k)).pow_right l
  rw [isMultiplicative_sigma.map_mul_of_coprime cp3,
    isMultiplicative_sigma.map_mul_of_coprime cp2,
    isMultiplicative_sigma.map_mul_of_coprime cp1]

lemma coprime {p i j k l : ℕ} (hp : p.Prime) (lo : 33 ≤ p) :
    p.Coprime (3^i*5^j*7^k*31^l) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right j)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 31)).mpr (by omega)).pow_right l)

structure Factors (m p q r s a b c : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)

lemma factors {i j k l p q r s a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) :
    Factors (3^i*5^j*7^k*31^l) p q r s a b c := by
  constructor
  · exact coprime hp (by omega)
  · exact coprime hq (by omega)
      |>.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right a)
  · exact coprime hr (by omega)
      |>.mul_right (((Nat.coprime_primes hr hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hr hq).mpr (by omega)).pow_right b)
  · exact coprime hs (by omega)
      |>.mul_right (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hs hr).mpr (by omega)).pow_right c)

lemma formula {m p q r s a b c d : ℕ}
    (g : Factors m p q r s a b c) :
    sigma 1 (m*p^a*q^b*r^c*s^d) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (g.cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (g.cp.symm.pow_right a)]

/-- Abundance is still possible with k powers of primes at least t. -/
def Ratio (A B t k : ℕ) : Prop := A*(t-1)^k < B*t^k

lemma start {A B : ℕ} (h : A < B) (t : ℕ) : Ratio A B t 0 := by
  simpa only [Ratio, pow_zero, mul_one] using h

lemma Ratio.remove {A B p e t k : ℕ} (h : Ratio (A*p^e) (B*sigma 1 (p^e)) t k)
    (hp : p.Prime) (pos : 1 < t) (lo : t ≤ p) : Ratio A B t (k+1) := by
  unfold Ratio at *
  apply (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp
  calc
    _ = A*p^e*(t-1)^k*(t-1) := by rw [pow_succ]; ring
    _ < B*sigma 1 (p^e)*t^k*(t-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = B*t^k*((t-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ B*t^k*(t*p^e) := Nat.mul_le_mul_left _ (upper hp pos lo e)
    _ = _ := by rw [pow_succ]; ring

lemma thin {t : ℕ} (ht : 1 < t) (k : ℕ) : t^k*t ≤ (t-1)^k*t+k*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right t ih
    have x := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (Nat.sub_le t 1) k)
    have y := congrArg (fun u : ℕ => (t-1)^k*t*u)
      (show t = (t-1)+1 by omega)
    simp only [pow_succ]
    nlinarith only [h,x,y]

lemma Ratio.bound {A B t k : ℕ} (h : Ratio A B t k) (lt : B < A) (pos : 1 < t) :
    t ≤ k*A/(A-B) := by
  have z : A*t < B*t + k*A := by
    apply (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < t) k)).mp
    calc
      _ = A*(t^k*t) := by ac_rfl
      _ ≤ A*((t-1)^k*t+k*t^k) := Nat.mul_le_mul_left _ (thin pos k)
      _ = A*(t-1)^k*t + k*A*t^k := by ring
      _ < B*t^k*t + k*A*t^k := Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right h (by omega)) _
      _ = _ := by ring
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt), Nat.mul_sub, mul_comm t A, mul_comm t B]
  omega

lemma front {m p q r s a b c d : ℕ}
    (room : 200*p+1800 ≤ 94*m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (w : Wide m) (g : Factors m p q r s a b c)
    (size : m*p^a*q^b*r^c*s^d < 10^21) :
    Wide (m*p^a*q^b*r^c) ∧ 500000000 ≤ m*p^a*q^b*r^c := by
  have lm := Nat.le_of_dvd w.pos w.dv
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)).trans_lt size
  have uq : q < 123024 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (16275:ℕ)) (show 33 ≤ p by omega)) (show 123024 ≤ q by omega)) (show 123024 ≤ r by omega)) (show 123024 ≤ s by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 7511481 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (16275:ℕ)) (show 33 ≤ p by omega)) (show 33 ≤ q by omega)) (show 7511481 ≤ r by omega)) (show 7511481 ≤ s by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 33 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 33 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 33 ≤ r) br)
  exact ⟨wr, le_trans (by decide) lr⟩

/-- A is twice a partial product, B is its sum of divisors. -/
/- A and B track twice the prefix product and its divisor sum.
The search checks all possible extensions up to the size and abundance bounds. -/
def limit : ℕ := 2*10^21

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p*geom p i+1

def powers (A B p k : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i =>
    let X := A*p^i
    let Y := B*geom p i
    decide (limit ≤ X*p^k) ||
      ((decide (X ≤ Y) || next X Y) &&
        powers A B p k next n (i+1))

/-- Check n consecutive indices starting at i. -/
def run (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f (i+n) && run f n i

def progress (k lo hi : ℕ) (f : ℕ → Bool) :=
  run (fun i => f (k*i+1)) (hi/k+1-lo/k) (lo/k)

def coeff (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x, _ => x
  | n+1, a, b, x, y =>
    if b = 0 then x else coeff B n b (a%b) y ((x+B-(a/b*y)%B)%B)

/-- If E+A*M is divisible by B and A*M is small, the residues of
z*E and z*A times M must add to a multiple of B. -/
def residue (A B E : ℕ) : Prop :=
  let z := coeff B 90 B A 0 1
  0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B

instance (A B E : ℕ) : Decidable (residue A B E) := by unfold residue; infer_instance

/-- Divisibility of the excess or the remaining product residue
excludes the branch, independently of any higher primes. -/
def blocked (A B : ℕ) : Bool :=
  gaps.all fun E => decide (¬ Nat.gcd (2*A) B ∣ E+A ∨ residue A B E)

/-- With k+2 prime bases left, there are two upper bounds on
the next prime, from abundancy and the product limit. -/
def top (k _L A B : ℕ) := min ((k+2)*A/(A-B)) (Nat.nthRoot (k+2) (limit/A))

/-- To rule out a product of two prime powers, compare both their product M
and their divisor sum N at the same pair of residues. -/
def incompatible (M N a b : ℕ) : Bool :=
  [3,4,8,5,7,11,13,17,19,23,29,31,9,16].any fun m =>
    decide (0 < m) && run (fun x => run (fun y =>
      (x^a*y^b%m != M%m) || (geom x a * geom y b % m != N%m)) m 0) m 0

/-- Test exponents until even the smallest remaining base is too large. -/
def eachExp (L M d : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i =>
    decide (M < L^(i+d)) || (f i && eachExp L M d f n (i+1))

def impossiblePair (L M N : ℕ) : Bool :=
  (Nat.gcd M (Nat.factorial 32) != 1) ||
    eachExp L M 1 (fun a => eachExp L M a (fun b => incompatible M N a b) 14 1) 14 1

/-- Put r = zE mod B and w = zA mod B. The identity E+A·M = B·N makes
r+w·M a multiple of B. Enumerate those multiples instead of the primes. -/
def pairGap (L A B E : ℕ) : Bool :=
  let z := coeff B 90 B A 0 1
  let r := z*E%B
  let w := z*A%B
  decide (0 < B ∧ 0 < w) &&
    run (fun j =>
      let M := (B*j-r)/w
      (r+w*M != B*j) || impossiblePair L M ((E+A*M)/B))
      ((r+w*(limit/A))/B+1) 0

def pairCheck (L A B : ℕ) : Bool :=
  blocked A B || gaps.all fun E => decide (¬ Nat.gcd (2*A) B ∣ E+A) || pairGap L A B E

/-- These eleven nodes of the search tree are checked in smaller intervals
below. Each interval is proved before the table is used as evidence. -/
def reserved (k L A B : ℕ) : Prop :=
  k = 0 ∧
    ((L = 68 ∧ A = 54521250 ∧ B = 54382592) ∨
     (L = 74 ∧ A = 59403750 ∧ B = 59181056) ∨
     (L = 98 ∧ A = 78933750 ∧ B = 78374912) ∨
     (L = 104 ∧ A = 83816250 ∧ B = 83173376) ∨
     (L = 128 ∧ A = 103346250 ∧ B = 102367232) ∨
     (L = 152 ∧ A = 122876250 ∧ B = 121561088) ∨
     (L = 158 ∧ A = 127758750 ∧ B = 126359552) ∨
     (L = 164 ∧ A = 132641250 ∧ B = 131158016) ∨
     (L = 182 ∧ A = 147288750 ∧ B = 145553408) ∨
     (L = 194 ∧ A = 157053750 ∧ B = 155150336) ∨
     (L = 212 ∧ A = 171701250 ∧ B = 169545728))

instance (k L A B : ℕ) : Decidable (reserved k L A B) := by
  unfold reserved
  infer_instance

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, L, A, B => pairCheck L A B
  | k+1, L, A, B =>
    (blocked A B || decide (reserved k L A B)) || progress 2 L (top (k+1) L A B) fun p =>
      (Nat.gcd p (Nat.factorial 32) != 1) ||
        powers A B p (k+2) (search k (p+1)) 14 1

def beginRow (i j k l : ℕ) : Bool :=
  let A := 2*(3^i*5^j*7^k*31^l)
  let B := geom 3 i*geom 5 j*geom 7 k*geom 31 l
  decide (limit ≤ A*33^4) || decide (A ≤ B) || search 2 33 A B

def row (i j : ℕ) : Prop :=
  ∀ k ∈ List.range' 1 13, ∀ l ∈ List.range' 1 8, beginRow i j k l = true

instance (i j : ℕ) : Decidable (row i j) := by unfold row; infer_instance

lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geom p e = sigma 1 (p^e) := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, ih, sigma_prime_pow_succ hp]

lemma powers_ok {A B p k n i e : ℕ} {f : ℕ → ℕ → Bool}
    (ok : powers A B p k f n i = true) (hp : p.Prime)
    (lo : i ≤ e) (hi : e < i+n) (size : A*p^e*p^k < limit)
    (v : B*sigma 1 (p^e) < A*p^e) : f (A*p^e) (B*sigma 1 (p^e)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [powers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      geom_eq hp] at ok
    rcases ok with big | ⟨tested,rest⟩
    · have bad := Nat.mul_le_mul_right (p^k)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos lo))
      exact False.elim ((not_lt_of_ge (big.trans bad)) size)
    rcases lo.eq_or_lt with rfl | h
    · exact tested.resolve_left v.not_ge
    exact ih rest h (by omega)

lemma run_ok {n i j : ℕ} {f : ℕ → Bool} (h : run f n i = true)
    (lo : i ≤ j) (hi : j < i+n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases (show j ≤ i+n by omega).eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 lt

lemma progress_ok {k l u t : ℕ} {f : ℕ → Bool} (h : progress k l u f = true)
    (ht : t%k = 1) (lo : l ≤ t) (hi : t ≤ u) : f t = true := by
  have eq : k*(t/k)+1 = t := by
    rw [add_comm, ← ht]
    exact Nat.mod_add_div _ _
  have test := run_ok h (Nat.div_le_div_right lo)
    (by have : t/k ≤ u/k := Nat.div_le_div_right hi; omega)
  simpa only [eq] using test

lemma residue_sound {A B E M : ℕ} (check : residue A B E) (pa : 0 < A)
    (size : A*M < 2*10^21) (dv : B ∣ E + A*M) : False := by
  let z := coeff B 90 B A 0 1
  obtain ⟨pos, cap⟩ : 0 < z*E%B ∧ z*E%B + z*A%B * (2*10^21/A) < B := check
  have upper : M ≤ 2*10^21/A := (Nat.le_div_iff_mul_le pa).mpr (by rw [mul_comm]; exact size.le)
  have lt : z*E%B + z*A%B*M < B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _).trans_lt cap
  have eq : z*E%B + z*A%B*M ≡ 0 [MOD B] := by
    apply ((Nat.mod_modEq (z*E) B).add ((Nat.mod_modEq (z*A) B).mul_right M)).trans
    rw [mul_assoc, ← mul_add]
    exact (dv.trans (dvd_mul_left _ z)).modEq_zero_nat
  exact lt.not_ge (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp eq))

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 33 ≤ t) (size : A*t^e*t^k < limit) :
    e < 15 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 15).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma peel {A p t k e : ℕ} (hp : 0 < p) (he : 0 < e) (lo : t ≤ p)
    (lt : A*p^e*t^k < limit) : A*t^(k+1) < limit := by
  rw [pow_succ', ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (lo.trans (pow_lower hp he)))).trans_lt lt

/-- Each remaining prime is odd. Write its entire cofactor as
2m+1 to retain parity in the divisibility test. -/
lemma odd_gcd {A B E M N : ℕ} (om : Odd M) (eq : E+A*M = B*N) :
    Nat.gcd (2*A) B ∣ E+A := by
  obtain ⟨m,rfl⟩ := om
  apply forced_gcd (M := m) (N := N)
  rw [← eq]
  ring

structure Prefix (A B E : ℕ) : Prop where
  pos : 0 < A
  lt : B < A
  rem : ∃ M N : ℕ, Odd M ∧ A*M < limit ∧ E+A*M = B*N

lemma Prefix.back {A B E x y : ℕ} (h : Prefix (A*x) (B*y) E) (lt : B < A)
    (ox : Odd x) :
    Prefix A B E := by
  obtain ⟨M,N,om,small,eq⟩ := h.rem
  refine ⟨by omega, lt, x*M, y*N, ox.mul om, ?_, ?_⟩
  · rwa [← mul_assoc]
  · rwa [← mul_assoc, ← mul_assoc]

lemma Prefix.open_branch {A B E : ℕ} (h : Prefix A B E) (bad : E ∈ gaps)
    (chk : blocked A B = true) : False := by
  obtain ⟨M,N,om,small,eq⟩ := h.rem
  have dv := odd_gcd om eq
  have hit : B ∣ E+A*M := ⟨N,eq⟩
  rw [blocked, List.all_eq_true] at chk
  have pass := of_decide_eq_true (chk E bad)
  exact residue_sound (pass.resolve_left (not_not.mpr dv)) h.pos small hit

lemma geom_residue {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) :
    geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [geom, geom]
    exact (h.mul ih).add (Nat.ModEq.refl 1)

lemma incompatible_false {p q a b : ℕ}
    (h : incompatible (p^a*q^b) (geom p a*geom q b) a b = true) : False := by
  rw [incompatible, List.any_eq_true] at h
  obtain ⟨m, _, ok⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  have u := run_ok ok.2 (Nat.zero_le (p%m)) (by simpa using Nat.mod_lt p ok.1)
  have v := run_ok u (Nat.zero_le (q%m)) (by simpa using Nat.mod_lt q ok.1)
  have ep := Nat.mod_modEq p m
  have eq := Nat.mod_modEq q m
  rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne] at v
  exact v.elim (fun ne => ne ((ep.pow a).mul (eq.pow b)))
    (fun ne => ne ((geom_residue ep a).mul (geom_residue eq b)))

lemma eachExp_ok {L M d n i j : ℕ} {f : ℕ → Bool} (pos : 0 < L)
    (h : eachExp L M d f n i = true) (lo : i ≤ j) (hi : j < i+n)
    (fits : L^(j+d) ≤ M) : f j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [eachExp, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    have small := (Nat.pow_le_pow_right pos (Nat.add_le_add_right lo d)).trans fits
    obtain ⟨yes,next⟩ := h.resolve_left small.not_gt
    rcases lo.eq_or_lt with rfl | lt
    · exact yes
    exact ih next lt (by omega)

lemma impossiblePair_false {p q a b L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (low : 33 ≤ L) (lp : L ≤ p) (lq : L ≤ q) (ha : 0 < a) (hb : 0 < b)
    (size : p^a*q^b < limit)
    (yes : impossiblePair L (p^a*q^b) (geom p a*geom q b) = true) : False := by
  have pos : 0 < L := by omega
  have fits : L^(a+b) ≤ p^a*q^b := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left lp _) (Nat.pow_le_pow_left lq _)
  have small : a+b < 15 := by
    by_contra! large
    have h := (Nat.pow_le_pow_left low 15).trans (Nat.pow_le_pow_right pos large)
    exact absurd ((h.trans fits).trans_lt size) (by decide)
  have cp : Nat.Coprime p (Nat.factorial 32) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  have cq : Nat.Coprime q (Nat.factorial 32) := by
    rw [hq.coprime_iff_not_dvd, hq.dvd_factorial]
    omega
  have co : Nat.Coprime (p^a*q^b) (Nat.factorial 32) :=
    (cp.pow_left a).mul_left (cq.pow_left b)
  rw [impossiblePair, Bool.or_eq_true, bne_iff_ne] at yes
  have start := yes.resolve_left (not_not.mpr co)
  have u := eachExp_ok pos start ha (by omega)
    ((Nat.pow_le_pow_right pos (by omega : a+1 ≤ a+b)).trans fits)
  exact incompatible_false (eachExp_ok pos u hb (by omega) (by rwa [add_comm b a]))

lemma pairGap_false {A B E L M N : ℕ} (pa : 0 < A)
    (size : A*M < limit) (eq : E+A*M = B*N)
    (yes : pairGap L A B E = true) : impossiblePair L M N = true := by
  let z := coeff B 90 B A 0 1
  let r := z*E%B
  let w := z*A%B
  change (decide (0 < B ∧ 0 < w) && run (fun j =>
    let u := (B*j-r)/w
    (r+w*u != B*j) || impossiblePair L u ((E+A*u)/B)) ((r+w*(limit/A))/B+1) 0) = true at yes
  rw [Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨pb,pw⟩,all⟩ := yes
  have cong : r+w*M ≡ 0 [MOD B] := by
    apply ((Nat.mod_modEq (z*E) B).add ((Nat.mod_modEq (z*A) B).mul_right M)).trans
    rw [mul_assoc, ← mul_add, eq]
    exact (dvd_mul_of_dvd_right (dvd_mul_right B N) z).modEq_zero_nat
  obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp cong
  have bound : M ≤ limit/A := (Nat.le_div_iff_mul_le pa).mpr (by rw [mul_comm]; exact size.le)
  have small : j ≤ (r+w*(limit/A))/B := by
    rw [Nat.le_div_iff_mul_le pb, mul_comm j, ← hj]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w bound) r
  have v := run_ok all (Nat.zero_le j) (by omega)
  have val : (B*j-r)/w = M := by rw [← hj, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pw]
  have valN : (E+A*M)/B = N := by rw [eq, Nat.mul_div_cancel_left _ pb]
  dsimp only at v
  rw [val, valN, Bool.or_eq_true, bne_iff_ne] at v
  exact v.resolve_left (not_not.mpr hj)

lemma pairCheck_false {A B E L p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (low : 33 ≤ L) (lp : L ≤ p) (lq : L ≤ q) (ha : 0 < a) (hb : 0 < b)
    (pre : Prefix A B E) (bad : E ∈ gaps)
    (size : A*p^a*q^b < limit)
    (eq : E+A*p^a*q^b = B*sigma 1 (p^a)*sigma 1 (q^b))
    (yes : pairCheck L A B = true) : False := by
  rw [pairCheck, Bool.or_eq_true, List.all_eq_true] at yes
  have check := yes.resolve_left (pre.open_branch bad) E bad
  rw [Bool.or_eq_true, decide_eq_true_eq] at check
  rw [mul_assoc] at size
  rw [mul_assoc, mul_assoc, ← geom_eq hp, ← geom_eq hq] at eq
  have om : Odd (p^a*q^b) :=
    (hp.odd_of_ne_two (by omega)).pow.mul (hq.odd_of_ne_two (by omega)).pow
  have ok := check.resolve_left (not_not.mpr (odd_gcd om eq))
  have fits := (Nat.le_mul_of_pos_left (p^a*q^b) pre.pos).trans_lt size
  exact impossiblePair_false hp hq low lp lq ha hb fits (pairGap_false pre.pos size eq ok)

lemma top_ok {k L A B p : ℕ} (_low : 33 ≤ L) (_lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_nthRoot_iff (by omega), Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm]
  exact size.le

/-- Join adjacent intervals of the prime search without re-evaluating them. -/
lemma join_run {f : ℕ → Bool} {i a b : ℕ}
    (left : run f a i = true) (right : run f b (i+a) = true) :
    run f (a+b) i = true := by
  induction b with
  | zero => exact left
  | succ b ih =>
    rw [run, Bool.and_eq_true] at right
    rw [Nat.add_succ, run, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨right.1, ih right.2⟩

lemma progress_of_run {k lo hi start count : ℕ} {f g : ℕ → Bool}
    (same : (fun i => f (k*i+1)) = g)
    (len : hi/k+1-lo/k = count) (base : lo/k = start)
    (checked : run g count start = true) : progress k lo hi f = true := by
  unfold progress
  rw [same, len, base]
  exact checked

def case67 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 54521250 54382592 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_34 : run case67 166 34 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_200 : run case67 100 200 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_300 : run case67 78 300 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_378 : run case67 129 378 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_507 : run case67 83 507 = true := by decide +kernel

def case73 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 59403750 59181056 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case73_37 : run case73 116 37 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case73_153 : run case73 39 153 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case73_192 : run case73 108 192 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case73_300 : run case73 88 300 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case73_388 : run case73 13 388 = true := by decide +kernel

def case97 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 78933750 78374912 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_49 : run case97 26 49 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_75 : run case97 1 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_76 : run case97 2 76 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_78 : run case97 1 78 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_79 : run case97 5 79 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_84 : run case97 21 84 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_105 : run case97 6 105 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_111 : run case97 9 111 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_120 : run case97 18 120 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_138 : run case97 15 138 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_153 : run case97 15 153 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_168 : run case97 39 168 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_207 : run case97 5 207 = true := by decide +kernel

def case103 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 83816250 83173376 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case103_52 : run case103 38 52 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case103_90 : run case103 21 90 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case103_111 : run case103 42 111 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case103_153 : run case103 43 153 = true := by decide +kernel

def case127 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 103346250 102367232 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case127_64 : run case127 35 64 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case127_99 : run case127 58 99 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case127_157 : run case127 2 157 = true := by decide +kernel

def case151 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 122876250 121561088 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case151_76 : run case151 44 76 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case151_120 : run case151 21 120 = true := by decide +kernel

def case157 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 127758750 126359552 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case157_79 : run case157 56 79 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case157_135 : run case157 2 135 = true := by decide +kernel

def case163 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 132641250 131158016 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case163_82 : run case163 53 82 = true := by decide +kernel

def case181 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 147288750 145553408 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case181_91 : run case181 37 91 = true := by decide +kernel

def case193 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 157053750 155150336 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case193_97 : run case193 27 97 = true := by decide +kernel

def case211 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 32) != 1) ||
    powers 171701250 169545728 q 2 (search 0 (q+1)) 14 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case211_106 : run case211 14 106 = true := by decide +kernel

lemma reserved_ok {k L A B : ℕ} (h : reserved k L A B) :
    (progress 2 L (top (k+1) L A B) fun p =>
      (Nat.gcd p (Nat.factorial 32) != 1) ||
        powers A B p (k+2) (search k (p+1)) 14 1) = true := by
  obtain ⟨rfl,u⟩ := h
  rcases u with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  ·
    have upto300 := join_run (b := 100) case67_34 case67_200
    have upto378 := join_run (b := 78) upto300 case67_300
    have upto507 := join_run (b := 129) upto378 case67_378
    have upto590 := join_run (b := 83) upto507 case67_507
    refine progress_of_run (g := case67) (count := 556) (start := 34)
      ?_ (by decide +kernel) (by decide) upto590
    rfl
  ·
    have upto192 := join_run (b := 39) case73_37 case73_153
    have upto300 := join_run (b := 108) upto192 case73_192
    have upto388 := join_run (b := 88) upto300 case73_300
    have upto401 := join_run (b := 13) upto388 case73_388
    refine progress_of_run (g := case73) (count := 364) (start := 37)
      ?_ (by decide +kernel) (by decide) upto401
    rfl
  ·
    have upto76 := join_run (b := 1) case97_49 case97_75
    have upto78 := join_run (b := 2) upto76 case97_76
    have upto79 := join_run (b := 1) upto78 case97_78
    have upto84 := join_run (b := 5) upto79 case97_79
    have upto105 := join_run (b := 21) upto84 case97_84
    have upto111 := join_run (b := 6) upto105 case97_105
    have upto120 := join_run (b := 9) upto111 case97_111
    have upto138 := join_run (b := 18) upto120 case97_120
    have upto153 := join_run (b := 15) upto138 case97_138
    have upto168 := join_run (b := 15) upto153 case97_153
    have upto207 := join_run (b := 39) upto168 case97_168
    have upto212 := join_run (b := 5) upto207 case97_207
    refine progress_of_run (g := case97) (count := 163) (start := 49)
      ?_ (by decide +kernel) (by decide) upto212
    rfl
  ·
    have upto111 := join_run (b := 21) case103_52 case103_90
    have upto153 := join_run (b := 42) upto111 case103_111
    have upto196 := join_run (b := 43) upto153 case103_153
    refine progress_of_run (g := case103) (count := 144) (start := 52)
      ?_ (by decide +kernel) (by decide) upto196
    rfl
  ·
    have upto157 := join_run (b := 58) case127_64 case127_99
    have upto159 := join_run (b := 2) upto157 case127_157
    refine progress_of_run (g := case127) (count := 95) (start := 64)
      ?_ (by decide +kernel) (by decide) upto159
    rfl
  ·
    have upto141 := join_run (b := 21) case151_76 case151_120
    refine progress_of_run (g := case151) (count := 65) (start := 76)
      ?_ (by decide +kernel) (by decide) upto141
    rfl
  ·
    have upto137 := join_run (b := 2) case157_79 case157_135
    refine progress_of_run (g := case157) (count := 58) (start := 79)
      ?_ (by decide +kernel) (by decide) upto137
    rfl
  ·

    refine progress_of_run (g := case163) (count := 53) (start := 82)
      ?_ (by decide +kernel) (by decide) case163_82
    rfl
  ·

    refine progress_of_run (g := case181) (count := 37) (start := 91)
      ?_ (by decide +kernel) (by decide) case181_91
    rfl
  ·

    refine progress_of_run (g := case193) (count := 27) (start := 97)
      ?_ (by decide +kernel) (by decide) case193_97
    rfl
  ·

    refine progress_of_run (g := case211) (count := 14) (start := 106)
      ?_ (by decide +kernel) (by decide) case211_106
    rfl

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 33 ≤ L) (lo : L ≤ p)
    (bad : E ∈ gaps) (before : Prefix A B E)
    (after : Prefix (A*p^e) (B*sigma 1 (p^e)) E)
    (ratio : Ratio A B p (k+1+2))
    (size : A*p^e*p^(k+1+1) < limit)
    (chk : search (k+1) L A B = true) :
    search k (p+1) (A*p^e) (B*sigma 1 (p^e)) = true := by
  rw [search, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq] at chk
  have up := top_ok low lo before.lt ratio (peel hp.pos he le_rfl size)
  have pd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have work := chk.imp_left (fun h => reserved_ok (h.resolve_left (before.open_branch bad)))
  have test := progress_ok (Or.elim work id id) pd lo up
  have co : Nat.Coprime p (Nat.factorial 32) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_2 : row 1 2 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_3 : row 1 3 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_4 : row 1 4 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_5 : row 1 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_6 : row 1 6 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_7 : row 1 7 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_8 : row 1 8 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_9 : row 1 9 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_10 : row 1 10 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_11 : row 1 11 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_12 : row 1 12 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_13 : row 1 13 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_14 : row 1 14 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_15 : row 1 15 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_16 : row 1 16 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked_17 : row 1 17 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked : ∀ i ∈ List.range' 1 1, ∀ j ∈ List.range' 2 16, row i j := by
  rw [show List.range' 1 1 = [1] by decide +kernel,
    show List.range' 2 16 = [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨checked_2, checked_3, checked_4, checked_5, checked_6, checked_7, checked_8, checked_9, checked_10, checked_11, checked_12, checked_13, checked_14, checked_15, checked_16, checked_17⟩

lemma initial_search {A B i j k l : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1)
    (a0 : A = 2*(3^i*5^j*7^k*31^l))
    (b0 : B = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (7^k)*sigma 1 (31^l))
    (lt : B < A) (size : A*33^4 < limit) : search 2 33 A B = true := by
  have small := size
  rw [a0] at small
  have ui : i < 2 := by omega
  have uj : j < 18 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (33^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) h)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)) (Nat.pow_le_pow_right (by decide : 0 < 31) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have uk : k < 14 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (33^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) h)) (Nat.pow_le_pow_right (by decide : 0 < 31) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have ul : l < 9 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (33^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)))
    exact absurd (low.trans_lt small) (by decide)
  have h := checked i (List.mem_range'_1.mpr ⟨hi,ui⟩)
    j (List.mem_range'_1.mpr ⟨hj,uj⟩)
    k (List.mem_range'_1.mpr ⟨hk,uk⟩)
    l (List.mem_range'_1.mpr ⟨hl,ul⟩)
  simp only [beginRow, geom_eq (by decide : Nat.Prime 3),
    geom_eq (by decide : Nat.Prime 5),
    geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 31),
    ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

set_option maxHeartbeats 2400000 in
lemma by_prefix {A B E p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : A*p^a*q^b*r^c*s^d < limit)
    (eq : E+A*p^a*q^b*r^c*s^d = B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    (bad : E ∈ gaps)
    (init : A*33^4 < limit → search 2 33 A B = true)
    (h0 : B < A)
    (h1 : B*sigma 1 (p^a) < A*p^a)
    (h2 : B*sigma 1 (p^a)*sigma 1 (q^b) < A*p^a*q^b)
    (h3 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c) < A*p^a*q^b*r^c) : False := by
  have posE : 0 < E := by
    have h : ∀ e ∈ gaps, 0 < e := by decide +kernel
    exact h E bad
  have ab : A*p^a*q^b*r^c*s^d < B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) := by omega
  have pre3 : Prefix (A*p^a*q^b*r^c) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)) E :=
    ⟨by omega, h3, s^d, sigma 1 (s^d), (hs.odd_of_ne_two (by omega)).pow, size, eq⟩
  have pre2 := pre3.back h2 (hr.odd_of_ne_two (by omega)).pow
  have pre1 := pre2.back h1 (hq.odd_of_ne_two (by omega)).pow
  have pre0 := pre1.back h0 (hp.odd_of_ne_two (by omega)).pow
  have ratio3 {v : ℕ} (pv : 1 < v) (le : v ≤ s) :
      Ratio (A*p^a*q^b*r^c) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)) v 1 :=
    (start ab v).remove hs pv le
  have sz3 {v : ℕ} (le : v ≤ s) : A*p^a*q^b*r^c*v^1 < limit :=
    peel (k := 0) hs.pos hd le (by simpa only [pow_zero,mul_one] using size)
  have ratio2 {v : ℕ} (pv : 1 < v) (le : v ≤ r) :
      Ratio (A*p^a*q^b) (B*sigma 1 (p^a)*sigma 1 (q^b)) v 2 :=
    (ratio3 pv (le.trans rs.le)).remove hr pv le
  have sz2 {v : ℕ} (le : v ≤ r) : A*p^a*q^b*v^2 < limit :=
    peel (k := 1) hr.pos hc le (sz3 (le.trans rs.le))
  have ratio1 {v : ℕ} (pv : 1 < v) (le : v ≤ q) :
      Ratio (A*p^a) (B*sigma 1 (p^a)) v 3 :=
    (ratio2 pv (le.trans qr.le)).remove hq pv le
  have sz1 {v : ℕ} (le : v ≤ q) : A*p^a*v^3 < limit :=
    peel (k := 2) hq.pos hb le (sz2 (le.trans qr.le))
  have ratio0 {v : ℕ} (pv : 1 < v) (le : v ≤ p) :
      Ratio (A) (B) v 4 :=
    (ratio1 pv (le.trans pq.le)).remove hp pv le
  have test0 := init (peel (k := 3) hp.pos ha lo (sz1 (lo.trans pq.le)))
  have test1 := advance (k := 1) hp ha le_rfl lo bad pre0 pre1
    (ratio0 hp.one_lt le_rfl) (sz1 pq.le) test0
  have test2 := advance (k := 0) hq hb (by omega) pq bad pre1 pre2
    (ratio1 hq.one_lt le_rfl) (sz2 qr.le) test1
  rw [search] at test2
  exact pairCheck_false hr hs (by omega) qr (by omega) hc hd pre2 bad size eq test2

lemma shorter {X p e : ℕ} (px : 0 < X) (hp : p.Prime) (he : 0 < e)
    (h : ∀ x ∈ (X*p^e).properDivisors, x.Deficient) :
    sigma 1 X < 2*X ∧ ∀ x ∈ X.properDivisors, x.Deficient := by
  have small := Nat.mul_lt_mul_of_pos_left (hp.one_lt.trans_le (pow_lower hp.pos he)) px
  rw [mul_one] at small
  refine ⟨deficient_part h (dvd_mul_right _ _) small, ?_⟩
  intro x hx
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
  exact h x (Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _), lt.trans small⟩)

set_option maxHeartbeats 3000000 in
lemma missing {i j k l p q r s a b c d E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d < 10^21)
    (defi : ∀ z ∈ (3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d).properDivisors, z.Deficient)
    (eq : E+2*(3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d) = sigma 1 (3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d))
    (bad : E ∈ gaps) : False := by
  let m := 3^i*5^j*7^k*31^l
  have g : Factors m p q r s a b c := factors hp hq hr hs lo pq qr rs
  have p0 : 0 < m := by unfold m; positivity
  have p1 := Nat.mul_pos p0 (pow_pos hp.pos a)
  have m1 : sigma 1 (m*p^a) = sigma 1 m*sigma 1 (p^a) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cp.symm.pow_right a)]
  have p2 := Nat.mul_pos p1 (pow_pos hq.pos b)
  have m2 : sigma 1 (m*p^a*q^b) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cq.symm.pow_right b), m1]
  have p3 := Nat.mul_pos p2 (pow_pos hr.pos c)
  have m3 : sigma 1 (m*p^a*q^b*r^c) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c), m2]
  change ∀ z ∈ (m*p^a*q^b*r^c*s^d).properDivisors, z.Deficient at defi
  obtain ⟨h3, d3⟩ := shorter p3 hs hd defi
  rw [m3] at h3
  obtain ⟨h2, d2⟩ := shorter p2 hr hc d3
  rw [m2] at h2
  obtain ⟨h1, d1⟩ := shorter p1 hq hb d2
  rw [m1] at h1
  obtain ⟨h0, _⟩ := shorter p0 hp ha d1
  have small := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  change 2*(m*p^a*q^b*r^c*s^d) < 2*10^21 at small
  change E+2*(m*p^a*q^b*r^c*s^d) = sigma 1 (m*p^a*q^b*r^c*s^d) at eq
  rw [formula g] at eq
  simp only [← mul_assoc] at h1 h2 h3 small eq
  have test := initial_search hi hj hk hl eqi (show 2*m = 2*(3^i*5^j*7^k*31^l) from rfl)
    (base_formula i j k l) h0
  exact by_prefix hp hq hr hs lo pq qr rs ha hb hc hd small eq bad test h0 h1 h2 h3

/-- For the least possible prefix, its exact divisor sum bounds the first
new prime. Every larger multiple of 16275 has room by size alone. -/
lemma first_room {m p : ℕ} (w : Wide m) (hp : p.Prime)
    (sz : m*p^4 < 10^21) (rat : Ratio (2*m) (sigma 1 m) p 4) :
    200*p+1800 ≤ 94*m := by
  by_cases big : 32550 ≤ m
  · have cap : p < 14000 := by
      by_contra! high
      exact absurd ((Nat.mul_le_mul big (Nat.pow_le_pow_left high 4)).trans_lt sz)
        (by decide)
    omega
  have small : m = 16275 := by
    have pm := w.pos
    obtain ⟨a,ha⟩ := w.dv
    omega
  have val : sigma 1 m = 31744 := by
    rw [small, show (16275 : ℕ) = 3^1*5^2*7^1*31^1 by decide]
    rw [base_formula, ← geom_eq (by decide : Nat.Prime 3),
      ← geom_eq (by decide : Nat.Prime 5), ← geom_eq (by decide : Nat.Prime 7),
      ← geom_eq (by decide : Nat.Prime 31)]
    decide +kernel
  have ub := rat.bound (by omega) hp.one_lt
  rw [val, small] at ub
  omega

lemma sigma_dvd_mul {u p : ℕ} (h : 2 ∣ sigma 1 u) (c : p.Coprime u) (a : ℕ) :
    2 ∣ sigma 1 (u*p^a) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.symm.pow_right a)]
  exact dvd_mul_of_dvd_left h _

/-- A large last prime has exponent one. The preceding deficit is even
and positive, so the excess is at most twice T minus twice the prime. -/
lemma large_last {T t e E : ℕ} (low : 500000000 ≤ T) (ht : t.Prime)
    (he : 0 < e) (co : t.Coprime T) (h : 2 ∣ sigma 1 T)
    (large : 94*T < 200*t+1800) (size : T*t^e < 10^21)
    (defi : ∀ x ∈ (T*t^e).properDivisors, x.Deficient)
    (eq : E+2*(T*t^e) = sigma 1 (T*t^e)) : E + 2*t ≤ 2*T := by
  have ht' : 230000000 ≤ t := by omega
  have e1 : e = 1 := by
    by_contra! other
    have pw := Nat.pow_le_pow_right ht.pos (show 2 ≤ e by omega)
    have hmin := Nat.mul_le_mul low ((Nat.pow_le_pow_left ht' 2).trans pw)
    exact absurd (hmin.trans_lt size) (by decide)
  have gt : T < T*t^e := by
    simpa using Nat.mul_lt_mul_of_pos_left (ht.one_lt.trans_le (pow_lower ht.pos he))
      (by omega : 0 < T)
  have deficit := deficient_part defi (dvd_mul_right _ _) gt
  have minD := Nat.le_of_dvd (Nat.sub_pos_of_lt deficit)
    (Nat.dvd_sub (dvd_mul_right 2 T) h)
  have dd : sigma 1 T + 2 ≤ 2*T := by omega
  rw [e1, pow_one, isMultiplicative_sigma.map_mul_of_coprime co.symm,
    prime_divisor_sum ht] at eq
  have bound : E + 2*(T*t) + 2*(t+1) ≤ 2*(T*t)+2*T := by
    calc
      _ = (sigma 1 T + 2)*(t+1) := by rw [eq, Nat.add_mul]
      _ ≤ 2*T*(t+1) := Nat.mul_le_mul_right _ dd
      _ = _ := by ring
  omega

/-- Either the preceding divisors already realize E, or the final prime
can be included exactly once to move E back into the interval. -/
lemma shifted {T t E : ℕ} (w : Wide T) (low : 500000000 ≤ T)
    (ht : t.Prime) (co : t.Coprime T) (large : 94*T < 200*t+1800)
    (le : 18 ≤ E) (bound : E+2*t ≤ 2*T) :
    ∃ u ⊆ (T*t).divisors, ∑ i ∈ u, i = E := by
  obtain ⟨U,width,cover⟩ := w.cv
  have pos := Nat.mul_pos w.pos ht.pos
  have sub := Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_right T t)
  by_cases good : E ≤ U
  · obtain ⟨u,us,ue⟩ := cover E le good
    exact ⟨u, us.trans sub, ue⟩
  obtain ⟨u,us,ue⟩ := cover (E-t) (by omega) (by omega)
  have fresh : t ∉ u := by
    intro mem
    exact ht.coprime_iff_not_dvd.mp co (Nat.mem_divisors.mp (us mem)).1
  refine ⟨insert t u, insert_subset (Nat.mem_divisors.mpr ⟨dvd_mul_left t T, pos.ne'⟩)
    (us.trans sub), ?_⟩
  rw [sum_insert fresh]
  omega

/- The excess is smaller than n. Any subset that sums to the excess thus
omits n, so its complement among the proper divisors sums to n. -/
lemma exclude {i j k l p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 33 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : 3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d < 10^21)
    (hw : (3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d).Weird)
    (defi : ∀ z ∈ (3^i*5^j*7^k*31^l*p^a*q^b*r^c*s^d).properDivisors, z.Deficient) : False := by
  let m := 3^i*5^j*7^k*31^l
  let T := m*p^a*q^b*r^c
  let n := T*s^d
  have g : Factors m p q r s a b c := factors hp hq hr hs lo pq qr rs
  have w : Wide m := base_wide hi hj hk hl
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have rat : Ratio (2*m) (sigma 1 m) p 4 := by
    have whole : 2*(m*p^a*q^b*r^c*s^d) < sigma 1 (m*p^a*q^b*r^c*s^d) := ab
    rw [formula g] at whole
    simp only [← mul_assoc] at whole
    have r1 := (start whole p).remove hs hp.one_lt (by omega)
    have r2 := r1.remove hr hp.one_lt (by omega)
    have r3 := r2.remove hq hp.one_lt pq.le
    exact r3.remove hp hp.one_lt le_rfl
  have sz : m*p^4 < 10^21 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl m) (pow_lower hp.pos ha)) (pq.le.trans (pow_lower hq.pos hb)))
      ((by omega : p ≤ r).trans (pow_lower hr.pos hc)))
      ((by omega : p ≤ s).trans (pow_lower hs.pos hd))
    rw [show m*p^4 = m*p*p*p*p by ring]
    exact h.trans_lt size
  have room := first_room w hp sz rat
  obtain ⟨wt, low⟩ := front room hp hq hr hs lo pq qr rs ha hb hc hd w g size
  have pt : 0 < T := wt.pos
  have pn : 0 < n := Nat.mul_pos pt (pow_pos hs.pos _)
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl hs pt hd g.cs ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ s).trans (pow_lower hs.pos hd))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 18
  · have avoid := missing hp hq hr hs lo pq qr rs hi hj hk hl eqi ha hb hc hd size defi eq
    exact omit_excess pn (wt.dv.trans (dvd_mul_right T (s^d))) below eq (seed_low small avoid)
  by_cases liftLast : 200*s+1800 ≤ 94*T
  · have wn : Wide n := wt.add hs g.cs liftLast d
    obtain ⟨U,width,cover⟩ := wn.cv
    exact omit_excess pn (dvd_refl _) below eq (cover E (by omega) (by omega))
  have base : 2 ∣ sigma 1 m := by
    unfold m
    rw [base_formula, eqi, pow_one, prime_divisor_sum (by decide : Nat.Prime 3)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 2 ∣ 3+1) _) _) _
  have ds : 2 ∣ sigma 1 T :=
    sigma_dvd_mul (sigma_dvd_mul (sigma_dvd_mul base g.cp a) g.cq b) g.cr c
  have boundT : E+2*s ≤ 2*T :=
    large_last low hs hd g.cs ds (by omega) size defi eq
  exact omit_excess pn (Nat.mul_dvd_mul_left T (pow_dvd hd)) below eq
    (shifted wt low hs g.cs (by omega) (by omega) boundT)

end WithLast

/-- This argument establishes the conclusion for the entire prefix. -/
lemma WithLast.fullCase : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨v0, i⟩, xs0, hi, hx0, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v1, j⟩, xs1, hj, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx0
  obtain ⟨⟨v2, k⟩, xs2, hk, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨v3, l⟩, xs3, hl, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain rfl := List.forall₂_nil_left_iff.mp hx3
  obtain ⟨⟨p, a⟩, ys0, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨q, b⟩, ys1, rfl⟩ := List.exists_cons_of_ne_nil (show ys0 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨r, c⟩, ys2, rfl⟩ := List.exists_cons_of_ne_nil (show ys1 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨s, d⟩, ys3, rfl⟩ := List.exists_cons_of_ne_nil (show ys2 ≠ [] by
    intro h; simp [h] at len)
  have hnil : ys3 = [] := by simpa using len
  subst ys3
  dsimp only at hi hj hk hl
  obtain ⟨_, rfl, hi0, tiei⟩ := hi
  have eqi : i = 1 := (tiei rfl).symm
  obtain ⟨_, rfl, hj0, _⟩ := hj
  obtain ⟨_, rfl, hk0, _⟩ := hk
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact WithLast.exclude hp hq hr hs lo (by omega) (by omega) (by omega)
    hi0 hj0 hk0 hl0 eqi ha hb hc hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro _
  exact WithLast.fullCase
