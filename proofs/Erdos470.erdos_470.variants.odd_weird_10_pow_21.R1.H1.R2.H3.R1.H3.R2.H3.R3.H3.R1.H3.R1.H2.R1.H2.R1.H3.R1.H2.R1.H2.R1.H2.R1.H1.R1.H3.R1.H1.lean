import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 1, true), (5, 2, false), (7, 1, true), (31, 1, false), (73, 1, false)] 75 3 (10 ^ 21) ∧     closes [(3, 1, true), (5, 2, false), (7, 1, true), (31, 1, false), (103, 1, false)] 105 3 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (31, 1, false)] 129 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (31, 1, false), (97, 1, false)] 153 3 (10 ^ 21)) →   closes [(3, 1, true), (5, 2, false), (7, 1, true), (31, 1, false)] 69 4 (10 ^ 21)

/-!
A finite subcase of Fang, arXiv 2207.12906, Theorem 1.1.
Take the first powers of 3 and 7, at least the square of 5, a positive power of 31 and four later primes starting at 69. The initial divisor sum ratio is at most 124/63, giving p ≤ 252. At the last extension the product before the last prime is at least 50000000000 or its positive deficit is divisible by 62 or 6. This controls the width needed to lift through that prime.
Subset sums of proper divisors of 16275 cover every integer in [18,15451].
Use representatives modulo a prime to lift through its higher
powers. Extend the interval to new primes by rounding the quotient
and using small subset sums for the remainder. The bound on n and
the ordering give enough room for these extensions.

For E = σ(n) − 2n, a representation of E by proper divisors leaves
a representation of n by the complementary proper divisors.
The missing positive sums below this interval are 2, 14, 17.
For a prefix product P of the prime powers put A = 2P, B = σ(P), M = n/P.
Coprimality gives E + A·M = B·σ(M). Since M = 2m+1 is odd,
gcd(2A,B) divides E + A. Test this necessary condition and use
a multiplier z from the Euclidean algorithm with 0 < zE mod B and
(zE mod B)+(zA mod B)·⌊2·10^21/A⌋ < B. Abundance and the size
bound restrict the primes checked at each step.
-/

namespace FourFromSixtyNineBounded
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

lemma coprime {p i j k l : ℕ} (hp : p.Prime) (lo : 69 ≤ p) :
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
    (lo : 69 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) :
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

/-- A small four-prime prefix has a common factor of its divisor sum and twice its value. -/
def margin (m : ℕ) : Prop :=
  ∃ z : ℕ, 6 ≤ z ∧ z ∣ 2*m ∧ z ∣ sigma 1 m

lemma margin.mul {m p : ℕ} (h : margin m) (co : p.Coprime m) (a : ℕ) :
    margin (m*p^a) := by
  obtain ⟨z,l,d,f⟩ := h
  unfold margin
  rw [← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right a)]
  exact ⟨z,l,dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left f _⟩

lemma alternative {j l : ℕ} (hj : 2 ≤ j) (hl : 1 ≤ l) :
    200000 ≤ 3^1*5^j*7^1*31^l ∨ margin (3^1*5^j*7^1*31^l) := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 5) hj
  have d := Nat.pow_le_pow_right (by decide : 0 < 31) hl
  by_cases h : 4 ≤ j
  · have b' := Nat.pow_le_pow_right (by decide : 0 < 5) h
    exact .inl (le_trans (by decide) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3^1)) b') (le_refl (7^1))) d))
  by_cases large : 2 ≤ l
  · have d' := Nat.pow_le_pow_right (by decide : 0 < 31) large
    exact .inl (le_trans (by decide) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3^1)) b) (le_refl (7^1))) d'))
  obtain rfl : l = 1 := by omega
  right
  unfold margin
  rw [base_formula, sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
  rcases show j = 2 ∨ j = 3 by omega with rfl | rfl
  · exact ⟨62, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide, by decide +kernel⟩

/-- The fixed exponents of 3 and 7 give an upper bound of 124/63. -/
lemma prefix_ratio (j l : ℕ) :
    315 * sigma 1 (3^1*5^j*7^1*31^l) ≤ 620 * (3^1*5^j*7^1*31^l) := by
  have h3 : sigma 1 (3^1) = 4 := by
    rw [pow_one, prime_divisor_sum (by decide : Nat.Prime 3)]
  have h7 : sigma 1 (7^1) = 8 := by
    rw [pow_one, prime_divisor_sum (by decide : Nat.Prime 7)]
  have h5 : 4 * sigma 1 (5^j) ≤ 5 * 5^j :=
    upper (by decide : Nat.Prime 5) (by decide : 1 < 5) le_rfl j
  have h31 : 30 * sigma 1 (31^l) ≤ 31 * 31^l :=
    upper (by decide : Nat.Prime 31) (by decide : 1 < 31) le_rfl l
  rw [base_formula, h3, h7]
  calc
    _ = 84 * ((4 * sigma 1 (5^j)) * (30 * sigma 1 (31^l))) := by ring
    _ ≤ 84 * ((5 * 5^j) * (31 * 31^l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h5 h31)
    _ = _ := by ring

lemma first_bound {m p : ℕ} (hm : 0 < m) (hp : 1 < p)
    (base : 315 * sigma 1 m ≤ 620 * m)
    (r : Ratio (2*m) (sigma 1 m) p 4) : p < 253 := by
  have lt : sigma 1 m < 2*m := by omega
  have h := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)).mp (r.bound lt hp)
  by_contra! high
  have h' := (Nat.mul_le_mul_right _ high).trans h
  omega

lemma finish_width {T t e : ℕ} (w : Wide T) (ht : t.Prime) (he : 0 < e)
    (co : t.Coprime T) (alt : 50000000000 ≤ T ∨ margin T)
    (size : T*t^e < 10^21) (ab : 2*(T*t^e) < sigma 1 (T*t^e))
    (defi : ∀ x ∈ (T*t^e).properDivisors, x.Deficient) :
    Wide (T*t^e) := by
  apply w.add ht co
  rcases alt with big|small
  · have h := (Nat.mul_le_mul big (pow_lower ht.pos he)).trans_lt size
    omega
  obtain ⟨z,hz,zt,zs⟩ := small
  have big := Nat.le_of_dvd w.pos w.dv
  have gt : T < T*t^e := by
    simpa using Nat.mul_lt_mul_of_pos_left (ht.one_lt.trans_le (pow_lower ht.pos he)) w.pos
  have deficit := deficient_part defi (dvd_mul_right _ _) gt
  have dz := Nat.le_of_dvd (Nat.sub_pos_of_lt deficit) (Nat.dvd_sub
    zt zs)
  rw [← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right e)] at ab
  have h := ((start ab t).remove ht ht.one_lt le_rfl).bound deficit ht.one_lt
  have m := Nat.mul_le_mul_left t (hz.trans dz)
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt deficit)] at h
  omega

lemma front {m p q r s a b c d : ℕ}
    (up : p < 253)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 69 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (w : Wide m) (g : Factors m p q r s a b c)
    (size : m*p^a*q^b*r^c*s^d < 10^21)
    (alt : 200000 ≤ m ∨ margin m)
    (ab : 2*(m*p^a*q^b*r^c*s^d) < sigma 1 (m*p^a*q^b*r^c*s^d))
    (defi : ∀ x ∈ (m*p^a*q^b*r^c*s^d).properDivisors, x.Deficient) : Wide (m*p^a*q^b*r^c*s^d) := by
  have lm := Nat.le_of_dvd w.pos w.dv
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)).trans_lt size
  have uq : q < 96208 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (16275:ℕ)) (show 69 ≤ p by omega)) (show 96208 ≤ q by omega)) (show 96208 ≤ r by omega)) (show 96208 ≤ s by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 3592448 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (16275:ℕ)) (show 69 ≤ p by omega)) (show 69 ≤ q by omega)) (show 3592448 ≤ r by omega)) (show 3592448 ≤ s by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 69 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 69 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  refine finish_width wr hs hd g.cs ?_ size ab defi
  rcases alt with big|sm
  · have h1 := Nat.mul_le_mul big (le_trans (by omega : 69 ≤ p) bp)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 69 ≤ q) bq)
    have h3 := Nat.mul_le_mul h2 (le_trans (by omega : 69 ≤ r) br)
    exact .inl (le_trans (by decide) h3)
  · exact .inr (((sm.mul g.cp a).mul g.cq b).mul g.cr c)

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

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B
  | k+1, L, A, B =>
    blocked A B || progress 2 L (top k L A B) fun p =>
      (Nat.gcd p (Nat.factorial 68) != 1) ||
        powers A B p (k+1) (search k (p+1)) 11 1

def beginRow (i j k l : ℕ) : Bool :=
  let A := 2*(3^i*5^j*7^k*31^l)
  let B := geom 3 i*geom 5 j*geom 7 k*geom 31 l
  decide (limit ≤ A*69^4) || decide (A ≤ B) || search 3 69 A B

def row (i j : ℕ) : Prop :=
  ∀ k ∈ List.range' 1 1, ∀ l ∈ List.range' 1 7,
    (decide (i = 1 ∧ j = 4 ∧ k = 1 ∧ l = 1) || beginRow i j k l) = true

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

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 69 ≤ t) (size : A*t^e*t^k < limit) :
    e < 12 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 12).trans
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

lemma top_ok {k L A B p : ℕ} (_low : 69 ≤ L) (_lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_nthRoot_iff (by omega), Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm]
  exact size.le

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 69 ≤ L) (lo : L ≤ p)
    (bad : E ∈ gaps) (before : Prefix A B E)
    (after : Prefix (A*p^e) (B*sigma 1 (p^e)) E)
    (ratio : Ratio A B p (k+2))
    (size : A*p^e*p^(k+1) < limit)
    (chk : search (k+1) L A B = true) :
    search k (p+1) (A*p^e) (B*sigma 1 (p^e)) = true := by
  rw [search, Bool.or_eq_true] at chk
  have up := top_ok low lo before.lt ratio (peel hp.pos he le_rfl size)
  have pd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have test := progress_ok (chk.resolve_left (before.open_branch bad)) pd lo up
  have co : Nat.Coprime p (Nat.factorial 68) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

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

/-- The prefix with exponents 1, 4, 1, 1 has twice its value equal
to 813750 and divisor sum 799744. Partition the odd candidates from 69
through 233 to limit the memory required by each kernel check. -/
def firstBase (i : ℕ) : Bool :=
  let p := 2*i+1
  (Nat.gcd p (Nat.factorial 68) != 1) ||
    powers 813750 799744 p 3 (search 2 (p+1)) 11 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_34 : run firstBase 2 34 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_36 : run firstBase 1 36 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_37 : run firstBase 2 37 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_39 : run firstBase 2 39 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_41 : run firstBase 1 41 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_42 : run firstBase 2 42 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_44 : run firstBase 1 44 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_45 : run firstBase 3 45 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_48 : run firstBase 1 48 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_49 : run firstBase 1 49 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_50 : run firstBase 1 50 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_51 : run firstBase 1 51 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_52 : run firstBase 1 52 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_53 : run firstBase 1 53 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_54 : run firstBase 9 54 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_63 : run firstBase 3 63 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_66 : run firstBase 10 66 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_76 : run firstBase 8 76 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_84 : run firstBase 13 84 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma block_97 : run firstBase 20 97 = true := by decide +kernel

lemma progress_of_run {k lo hi start count : ℕ} {f g : ℕ → Bool}
    (same : (fun i => f (k*i+1)) = g)
    (len : hi/k+1-lo/k = count) (base : lo/k = start)
    (checked : run g count start = true) : progress k lo hi f = true := by
  unfold progress
  rw [same, len, base]
  exact checked

lemma deep_row : beginRow 1 4 1 1 = true := by
  rw [beginRow, Bool.or_eq_true]
  right
  rw [search, Bool.or_eq_true]
  right
  have upto_37 := join_run (b := 1) block_34 block_36
  have upto_39 := join_run (b := 2) upto_37 block_37
  have upto_41 := join_run (b := 2) upto_39 block_39
  have upto_42 := join_run (b := 1) upto_41 block_41
  have upto_44 := join_run (b := 2) upto_42 block_42
  have upto_45 := join_run (b := 1) upto_44 block_44
  have upto_48 := join_run (b := 3) upto_45 block_45
  have upto_49 := join_run (b := 1) upto_48 block_48
  have upto_50 := join_run (b := 1) upto_49 block_49
  have upto_51 := join_run (b := 1) upto_50 block_50
  have upto_52 := join_run (b := 1) upto_51 block_51
  have upto_53 := join_run (b := 1) upto_52 block_52
  have upto_54 := join_run (b := 1) upto_53 block_53
  have upto_63 := join_run (b := 9) upto_54 block_54
  have upto_66 := join_run (b := 3) upto_63 block_63
  have upto_76 := join_run (b := 10) upto_66 block_66
  have upto_84 := join_run (b := 8) upto_76 block_76
  have upto_97 := join_run (b := 13) upto_84 block_84
  have upto_117 := join_run (b := 20) upto_97 block_97
  refine progress_of_run (g := firstBase) (count := 83) (start := 34)
    ?_ (by decide +kernel) (by decide) upto_117
  rfl

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked : ∀ i ∈ List.range' 1 1, ∀ j ∈ List.range' 2 14, row i j := by
  rw [show List.range' 1 1 = [1] by decide +kernel,
    show List.range' 2 14 = [2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

lemma initial_search {A B i j k l : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqk : k = 1)
    (a0 : A = 2*(3^i*5^j*7^k*31^l))
    (b0 : B = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (7^k)*sigma 1 (31^l))
    (lt : B < A) (size : A*69^4 < limit) : search 3 69 A B = true := by
  have small := size
  rw [a0] at small
  have ui : i < 2 := by omega
  have uj : j < 16 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (69^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) h)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)) (Nat.pow_le_pow_right (by decide : 0 < 31) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have uk : k < 2 := by omega
  have ul : l < 8 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (69^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)) (Nat.pow_le_pow_right (by decide : 0 < 31) h)))
    exact absurd (low.trans_lt small) (by decide)
  have test := checked i (List.mem_range'_1.mpr ⟨hi,ui⟩)
    j (List.mem_range'_1.mpr ⟨hj,uj⟩)
    k (List.mem_range'_1.mpr ⟨hk,uk⟩)
    l (List.mem_range'_1.mpr ⟨hl,ul⟩)
  have h : beginRow i j k l = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq] at test
    rcases test with ⟨rfl, rfl, rfl, rfl⟩ | pass
    · exact deep_row
    · exact pass
  simp only [beginRow, geom_eq (by decide : Nat.Prime 3),
    geom_eq (by decide : Nat.Prime 5),
    geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 31),
    ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

set_option maxHeartbeats 2400000 in
lemma by_prefix {A B E p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 69 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (size : A*p^a*q^b*r^c*s^d < limit)
    (eq : E+A*p^a*q^b*r^c*s^d = B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d))
    (bad : E ∈ gaps)
    (init : A*69^4 < limit → search 3 69 A B = true)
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
  have test1 := advance (k := 2) hp ha le_rfl lo bad pre0 pre1
    (ratio0 hp.one_lt le_rfl) (sz1 pq.le) test0
  have test2 := advance (k := 1) hq hb (by omega) pq bad pre1 pre2
    (ratio1 hq.one_lt le_rfl) (sz2 qr.le) test1
  have test3 := advance (k := 0) hr hc (by omega) qr bad pre2 pre3
    (ratio2 hr.one_lt le_rfl) (sz3 rs.le) test2
  exact pre3.open_branch bad test3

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
    (lo : 69 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqk : k = 1)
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
  have test := initial_search hi hj hk hl eqi eqk (show 2*m = 2*(3^i*5^j*7^k*31^l) from rfl)
    (base_formula i j k l) h0
  exact by_prefix hp hq hr hs lo pq qr rs ha hb hc hd small eq bad test h0 h1 h2 h3

/- The excess is smaller than n. Any subset that sums to the excess thus
omits n, so its complement among the proper divisors sums to n. -/
lemma exclude {i j k l p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 69 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqk : k = 1)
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
  have cap : p < 253 := by
    have rat : Ratio (2*m) (sigma 1 m) p 4 := by
      have whole : 2*(m*p^a*q^b*r^c*s^d) < sigma 1 (m*p^a*q^b*r^c*s^d) := ab
      rw [formula g] at whole
      simp only [← mul_assoc] at whole
      have r1 := (start whole p).remove hs hp.one_lt (by omega)
      have r2 := r1.remove hr hp.one_lt (by omega)
      have r3 := r2.remove hq hp.one_lt pq.le
      exact r3.remove hp hp.one_lt le_rfl
    apply first_bound w.pos hp.one_lt _ rat
    unfold m
    rw [eqi, eqk]
    exact prefix_ratio j l
  have alt : 200000 ≤ m ∨ margin m := by
    unfold m
    rw [eqi, eqk]
    exact alternative hj hl
  have wn : Wide n := front cap hp hq hr hs lo pq qr rs ha hb hc hd w g size alt ab defi
  have pt : 0 < T := Nat.pos_of_dvd_of_pos (dvd_mul_right _ (s^d)) wn.pos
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
  · have avoid := missing hp hq hr hs lo pq qr rs hi hj hk hl eqi eqk ha hb hc hd size defi eq
    exact omit_excess wn.pos wn.dv below eq (seed_low small avoid)
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end FourFromSixtyNineBounded

/-- This argument establishes the conclusion for the entire prefix. -/
lemma FourFromSixtyNineBounded.fullCase : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  obtain ⟨_, rfl, hk0, tiek⟩ := hk
  have eqk : k = 1 := (tiek rfl).symm
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact FourFromSixtyNineBounded.exclude hp hq hr hs lo (by omega) (by omega) (by omega)
    hi0 hj0 hk0 hl0 eqi eqk ha hb hc hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro _
  exact FourFromSixtyNineBounded.fullCase
