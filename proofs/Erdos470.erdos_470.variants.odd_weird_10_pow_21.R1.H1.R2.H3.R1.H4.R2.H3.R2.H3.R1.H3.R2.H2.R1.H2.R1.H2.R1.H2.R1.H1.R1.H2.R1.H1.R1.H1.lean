import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 1, true), (5, 2, true), (7, 1, false), (37, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 2, true), (7, 1, false), (37, 1, false)] 49 5 (10 ^ 21) ∧     closes [(3, 1, true), (5, 2, true), (7, 1, true), (37, 1, false), (47, 1, false)] 129 4 (10 ^ 21)) →   closes [(3, 1, true), (5, 2, true), (7, 1, false), (37, 1, false)] 39 5 (10 ^ 21)

/-!
A finite subcase of Fang, arXiv 2207.12906, Theorem 1.1.
Handle every admissible first prime, including 41 and 47. The two final prime powers are tested together by modular arithmetic.
Subset sums of proper divisors of 19425 cover every integer in [18,18253].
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
bound restrict the primes checked at each step. With two primes left,
enumerate possible cofactor products and test their joint residues with
the corresponding divisor sums, using the same bases and exponents.
-/

namespace PairedModuli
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
  [1,3,5,7,15,21,25,35,37,75,105,111,175,185,259,525,555,777,925,1295,2775,3885,6475]

def gaps : List ℕ := [2,14,17]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 19425 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 19425) 18 18253 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 18) (b := 18253)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 19425 18 1 := by
  intro m x pm dv low
  have z : ∀ i : Fin 18, ∃ j : Fin 2,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma seed_low {x : ℕ} (low : x < 18) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 19425, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 18, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 19425 ∣ m
  cv : ∃ U, 93*m ≤ 100*U ∧ Covered m.divisors 18 U

lemma initial : Wide 19425 :=
  ⟨by decide, dvd_refl _, 18253, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 200*p+1800 ≤ 93*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 19425 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 37)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 18253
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
    Wide (3^i*5^j*7^k*37^l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    induction k, hk using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base =>
        induction i, hi using Nat.le_induction with
        | base => exact initial
        | succ i _ ih =>
          rw [pow_succ 3, mul_right_comm _ 3 (5^2), mul_right_comm _ 3 (7^1), mul_right_comm _ 3 (37^1)]
          exact ih.lift (by decide) (by decide) (ds := [1,5]) (by decide +kernel)
      | succ j _ ih =>
        rw [pow_succ 5, ← mul_assoc, mul_right_comm _ 5 (7^1), mul_right_comm _ 5 (37^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,7]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 7, ← mul_assoc, mul_right_comm _ 7 (37^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,5]) (by decide +kernel)
  | succ l _ ih =>
    rw [pow_succ 37, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,5,7,15,21,25]) (by decide +kernel)

lemma base_formula (i j k l : ℕ) :
    sigma 1 (3^i*5^j*7^k*37^l) = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (7^k)*sigma 1 (37^l) := by
  have cp1 := ((by decide : Nat.Coprime 3 5).pow_left i).pow_right j
  have cp2 := (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 7).pow_left i) ((by decide : Nat.Coprime 5 7).pow_left j)).pow_right k
  have cp3 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 37).pow_left i) ((by decide : Nat.Coprime 5 37).pow_left j)) ((by decide : Nat.Coprime 7 37).pow_left k)).pow_right l
  rw [isMultiplicative_sigma.map_mul_of_coprime cp3,
    isMultiplicative_sigma.map_mul_of_coprime cp2,
    isMultiplicative_sigma.map_mul_of_coprime cp1]

lemma coprime {p i j k l : ℕ} (hp : p.Prime) (lo : 39 ≤ p) :
    p.Coprime (3^i*5^j*7^k*37^l) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right j)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 37)).mpr (by omega)).pow_right l)

structure Factors (m p q r s t a b c d : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)
  ct : t.Coprime (m*p^a*q^b*r^c*s^d)

lemma factors {i j k l p q r s t a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    Factors (3^i*5^j*7^k*37^l) p q r s t a b c d := by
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
  · exact coprime ht (by omega)
      |>.mul_right (((Nat.coprime_primes ht hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes ht hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes ht hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes ht hs).mpr (by omega)).pow_right d)

lemma formula {m p q r s t a b c d e : ℕ}
    (g : Factors m p q r s t a b c d) :
    sigma 1 (m*p^a*q^b*r^c*s^d*t^e) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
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

lemma front {m p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (w : Wide m) (g : Factors m p q r s t a b c d)
    (size : m*p^a*q^b*r^c*s^d*t^e < 10^21) : Wide (m*p^a*q^b*r^c*s^d*t^e) := by
  have first : ∀ i : Fin 53, 39 ≤ i.val → i.val.Prime → i.val = 41 ∨ i.val = 43 ∨ i.val = 47 := by
    decide +kernel
  have lowerp : 41 ≤ p := by
    by_contra! h
    have smallPrime := first ⟨p, by omega⟩ (by change 39 ≤ p; omega) hp
    change p = 41 ∨ p = 43 ∨ p = 47 at smallPrime
    omega
  have lowerq : 43 ≤ q := by
    by_contra! h
    have smallPrime := first ⟨q, by omega⟩ (by change 39 ≤ q; omega) hq
    change q = 41 ∨ q = 43 ∨ q = 47 at smallPrime
    omega
  have lowerr : 47 ≤ r := by
    by_contra! h
    have smallPrime := first ⟨r, by omega⟩ (by change 39 ≤ r; omega) hr
    change r = 41 ∨ r = 43 ∨ r = 47 at smallPrime
    omega
  have lowers : 53 ≤ s := by
    by_contra! h
    have smallPrime := first ⟨s, by omega⟩ (by change 39 ≤ s; omega) hs
    change s = 41 ∨ s = 43 ∨ s = 47 at smallPrime
    omega
  have lm := Nat.le_of_dvd w.pos w.dv
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)) (bt)).trans_lt size
  have up : p < 2200 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (19425:ℕ)) (show 2200 ≤ p by omega)) (show 2200 ≤ q by omega)) (show 2200 ≤ r by omega)) (show 2200 ≤ s by omega)) (show 2200 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have uq : q < 5953 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (19425:ℕ)) (show 41 ≤ p by omega)) (show 5953 ≤ q by omega)) (show 5953 ≤ r by omega)) (show 5953 ≤ s by omega)) (show 5953 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 30794 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (19425:ℕ)) (show 41 ≤ p by omega)) (show 43 ≤ q by omega)) (show 30794 ≤ r by omega)) (show 30794 ≤ s by omega)) (show 30794 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have us : s < 788215 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (19425:ℕ)) (show 41 ≤ p by omega)) (show 43 ≤ q by omega)) (show 47 ≤ r by omega)) (show 788215 ≤ s by omega)) (show 788215 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ut : t < 11722302725 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (19425:ℕ)) (show 41 ≤ p by omega)) (show 43 ≤ q by omega)) (show 47 ≤ r by omega)) (show 53 ≤ s by omega)) (show 11722302725 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 41 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 43 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 47 ≤ r) br)
  have ws := wr.add hs g.cs (by omega) d
  have ls := Nat.mul_le_mul lr (le_trans (by omega : 53 ≤ s) bs)
  have wt := ws.add ht g.ct (by omega) e
  exact wt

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
  [3,4,8,5,7,11,13,17,19].any fun m =>
    decide (0 < m) && run (fun x => run (fun y =>
      (x^a*y^b%m != M%m) || (geom x a * geom y b % m != N%m)) m 0) m 0

/-- Test exponents until even the smallest remaining base is too large. -/
def eachExp (L M d : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i =>
    decide (M < L^(i+d)) || (f i && eachExp L M d f n (i+1))

def impossiblePair (L M N : ℕ) : Bool :=
  (Nat.gcd M (Nat.factorial 38) != 1) ||
    eachExp L M 1 (fun a => eachExp L M a (fun b => incompatible M N a b) 13 1) 13 1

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

/-- These eight nodes of the search tree are checked in smaller intervals
below. Each interval is proved before the table is used as evidence. -/
def reserved (k L A B : ℕ) : Prop :=
  k = 1 ∧
    ((L = 42 ∧ A = 65306850 ∧ B = 64950208) ∨
     (L = 44 ∧ A = 1670550 ∧ B = 1658624) ∨
     (L = 54 ∧ A = 109129650 ∧ B = 107923648) ∨
     (L = 60 ∧ A = 135236850 ∧ B = 133481536) ∨
     (L = 62 ∧ A = 2369850 ∧ B = 2337152) ∨
     (L = 68 ∧ A = 2602950 ∧ B = 2563328) ∨
     (L = 72 ∧ A = 195842850 ∧ B = 192739648) ∨
     (L = 98 ∧ A = 3768450 ∧ B = 3694208))

instance (k L A B : ℕ) : Decidable (reserved k L A B) := by
  unfold reserved
  infer_instance

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, L, A, B => pairCheck L A B
  | k+1, L, A, B =>
    (blocked A B || decide (reserved k L A B)) || progress 2 L (top (k+1) L A B) fun p =>
      (Nat.gcd p (Nat.factorial 38) != 1) ||
        powers A B p (k+2) (search k (p+1)) 13 1

def beginRow (i j k l : ℕ) : Bool :=
  let A := 2*(3^i*5^j*7^k*37^l)
  let B := geom 3 i*geom 5 j*geom 7 k*geom 37 l
  decide (limit ≤ A*39^5) || decide (A ≤ B) || search 3 39 A B

def row (i j : ℕ) : Prop :=
  ∀ k ∈ List.range' 1 11, ∀ l ∈ List.range' 1 6, beginRow i j k l = true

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

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 39 ≤ t) (size : A*t^e*t^k < limit) :
    e < 14 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 14).trans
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
    (low : 39 ≤ L) (lp : L ≤ p) (lq : L ≤ q) (ha : 0 < a) (hb : 0 < b)
    (size : p^a*q^b < limit)
    (yes : impossiblePair L (p^a*q^b) (geom p a*geom q b) = true) : False := by
  have pos : 0 < L := by omega
  have fits : L^(a+b) ≤ p^a*q^b := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left lp _) (Nat.pow_le_pow_left lq _)
  have small : a+b < 14 := by
    by_contra! large
    have h := (Nat.pow_le_pow_left low 14).trans (Nat.pow_le_pow_right pos large)
    exact absurd ((h.trans fits).trans_lt size) (by decide)
  have cp : Nat.Coprime p (Nat.factorial 38) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  have cq : Nat.Coprime q (Nat.factorial 38) := by
    rw [hq.coprime_iff_not_dvd, hq.dvd_factorial]
    omega
  have co : Nat.Coprime (p^a*q^b) (Nat.factorial 38) :=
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
    (low : 39 ≤ L) (lp : L ≤ p) (lq : L ≤ q) (ha : 0 < a) (hb : 0 < b)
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

lemma top_ok {k L A B p : ℕ} (_low : 39 ≤ L) (_lo : L ≤ p) (lt : B < A)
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

def case41 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 65306850 64950208 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_21 : run case41 75 21 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_96 : run case41 1 96 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_97 : run case41 8 97 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_105 : run case41 1 105 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_106 : run case41 14 106 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_120 : run case41 15 120 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_135 : run case41 6 135 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_141 : run case41 15 141 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_156 : run case41 27 156 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_183 : run case41 33 183 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_216 : run case41 69 216 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case41_285 : run case41 82 285 = true := by decide +kernel

def case43 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 1670550 1658624 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_22 : run case43 52 22 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_74 : run case43 1 74 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_75 : run case43 1 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_76 : run case43 2 76 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_78 : run case43 1 78 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_79 : run case43 4 79 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_83 : run case43 3 83 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_86 : run case43 3 86 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_89 : run case43 1 89 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_90 : run case43 5 90 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_95 : run case43 3 95 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_98 : run case43 13 98 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_111 : run case43 9 111 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_120 : run case43 18 120 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_138 : run case43 18 138 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_156 : run case43 30 156 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case43_186 : run case43 95 186 = true := by decide +kernel

def case53 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 109129650 107923648 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case53_27 : run case53 21 27 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case53_48 : run case53 1 48 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case53_49 : run case53 26 49 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case53_75 : run case53 66 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case53_141 : run case53 40 141 = true := by decide +kernel

def case59 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 135236850 133481536 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case59_30 : run case59 51 30 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case59_81 : run case59 74 81 = true := by decide +kernel

def case61 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 2369850 2337152 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_31 : run case61 10 31 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_41 : run case61 3 41 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_44 : run case61 4 44 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_48 : run case61 2 48 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_50 : run case61 1 50 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_51 : run case61 2 51 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_53 : run case61 3 53 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_56 : run case61 7 56 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_63 : run case61 2 63 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_65 : run case61 9 65 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_74 : run case61 1 74 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_75 : run case61 3 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_78 : run case61 3 78 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_81 : run case61 2 81 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_83 : run case61 3 83 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_86 : run case61 3 86 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_89 : run case61 1 89 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_90 : run case61 5 90 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_95 : run case61 1 95 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_96 : run case61 9 96 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_105 : run case61 6 105 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_111 : run case61 2 111 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_113 : run case61 3 113 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_116 : run case61 4 116 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_120 : run case61 11 120 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_131 : run case61 4 131 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_135 : run case61 3 135 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case61_138 : run case61 7 138 = true := by decide +kernel

def case67 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 2602950 2563328 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_34 : run case67 1 34 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_35 : run case67 6 35 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_41 : run case67 3 41 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_44 : run case67 4 44 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_48 : run case67 2 48 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_50 : run case67 1 50 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_51 : run case67 2 51 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_53 : run case67 3 53 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_56 : run case67 7 56 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_63 : run case67 2 63 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_65 : run case67 9 65 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_74 : run case67 1 74 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_75 : run case67 3 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_78 : run case67 3 78 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_81 : run case67 2 81 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_83 : run case67 3 83 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_86 : run case67 3 86 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_89 : run case67 1 89 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_90 : run case67 5 90 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_95 : run case67 1 95 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_96 : run case67 2 96 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_98 : run case67 7 98 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_105 : run case67 6 105 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_111 : run case67 5 111 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_116 : run case67 3 116 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_119 : run case67 1 119 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_120 : run case67 5 120 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case67_125 : run case67 7 125 = true := by decide +kernel

def case71 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 195842850 192739648 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case71_36 : run case71 91 36 = true := by decide +kernel

def case97 (j : ℕ) : Bool :=
  let q := 2*j+1
  (Nat.gcd q (Nat.factorial 38) != 1) ||
    powers 3768450 3694208 q 3 (search 1 (q+1)) 13 1

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_49 : run case97 1 49 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_50 : run case97 1 50 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_51 : run case97 2 51 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_53 : run case97 3 53 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_56 : run case97 7 56 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_63 : run case97 2 63 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_65 : run case97 9 65 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_74 : run case97 1 74 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_75 : run case97 3 75 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_78 : run case97 3 78 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_81 : run case97 2 81 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_83 : run case97 3 83 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_86 : run case97 3 86 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_89 : run case97 1 89 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_90 : run case97 5 90 = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma case97_95 : run case97 7 95 = true := by decide +kernel

lemma reserved_ok {k L A B : ℕ} (h : reserved k L A B) :
    (progress 2 L (top (k+1) L A B) fun p =>
      (Nat.gcd p (Nat.factorial 38) != 1) ||
        powers A B p (k+2) (search k (p+1)) 13 1) = true := by
  obtain ⟨rfl,u⟩ := h
  rcases u with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  ·
    have upto97 := join_run (b := 1) case41_21 case41_96
    have upto105 := join_run (b := 8) upto97 case41_97
    have upto106 := join_run (b := 1) upto105 case41_105
    have upto120 := join_run (b := 14) upto106 case41_106
    have upto135 := join_run (b := 15) upto120 case41_120
    have upto141 := join_run (b := 6) upto135 case41_135
    have upto156 := join_run (b := 15) upto141 case41_141
    have upto183 := join_run (b := 27) upto156 case41_156
    have upto216 := join_run (b := 33) upto183 case41_183
    have upto285 := join_run (b := 69) upto216 case41_216
    have upto367 := join_run (b := 82) upto285 case41_285
    refine progress_of_run (g := case41) (count := 346) (start := 21)
      ?_ (by decide +kernel) (by decide) upto367
    rfl
  ·
    have upto75 := join_run (b := 1) case43_22 case43_74
    have upto76 := join_run (b := 1) upto75 case43_75
    have upto78 := join_run (b := 2) upto76 case43_76
    have upto79 := join_run (b := 1) upto78 case43_78
    have upto83 := join_run (b := 4) upto79 case43_79
    have upto86 := join_run (b := 3) upto83 case43_83
    have upto89 := join_run (b := 3) upto86 case43_86
    have upto90 := join_run (b := 1) upto89 case43_89
    have upto95 := join_run (b := 5) upto90 case43_90
    have upto98 := join_run (b := 3) upto95 case43_95
    have upto111 := join_run (b := 13) upto98 case43_98
    have upto120 := join_run (b := 9) upto111 case43_111
    have upto138 := join_run (b := 18) upto120 case43_120
    have upto156 := join_run (b := 18) upto138 case43_138
    have upto186 := join_run (b := 30) upto156 case43_156
    have upto281 := join_run (b := 95) upto186 case43_186
    refine progress_of_run (g := case43) (count := 259) (start := 22)
      ?_ (by decide +kernel) (by decide) upto281
    rfl
  ·
    have upto49 := join_run (b := 1) case53_27 case53_48
    have upto75 := join_run (b := 26) upto49 case53_49
    have upto141 := join_run (b := 66) upto75 case53_75
    have upto181 := join_run (b := 40) upto141 case53_141
    refine progress_of_run (g := case53) (count := 154) (start := 27)
      ?_ (by decide +kernel) (by decide) upto181
    rfl
  ·
    have upto155 := join_run (b := 74) case59_30 case59_81
    refine progress_of_run (g := case59) (count := 125) (start := 30)
      ?_ (by decide +kernel) (by decide) upto155
    rfl
  ·
    have upto44 := join_run (b := 3) case61_31 case61_41
    have upto48 := join_run (b := 4) upto44 case61_44
    have upto50 := join_run (b := 2) upto48 case61_48
    have upto51 := join_run (b := 1) upto50 case61_50
    have upto53 := join_run (b := 2) upto51 case61_51
    have upto56 := join_run (b := 3) upto53 case61_53
    have upto63 := join_run (b := 7) upto56 case61_56
    have upto65 := join_run (b := 2) upto63 case61_63
    have upto74 := join_run (b := 9) upto65 case61_65
    have upto75 := join_run (b := 1) upto74 case61_74
    have upto78 := join_run (b := 3) upto75 case61_75
    have upto81 := join_run (b := 3) upto78 case61_78
    have upto83 := join_run (b := 2) upto81 case61_81
    have upto86 := join_run (b := 3) upto83 case61_83
    have upto89 := join_run (b := 3) upto86 case61_86
    have upto90 := join_run (b := 1) upto89 case61_89
    have upto95 := join_run (b := 5) upto90 case61_90
    have upto96 := join_run (b := 1) upto95 case61_95
    have upto105 := join_run (b := 9) upto96 case61_96
    have upto111 := join_run (b := 6) upto105 case61_105
    have upto113 := join_run (b := 2) upto111 case61_111
    have upto116 := join_run (b := 3) upto113 case61_113
    have upto120 := join_run (b := 4) upto116 case61_116
    have upto131 := join_run (b := 11) upto120 case61_120
    have upto135 := join_run (b := 4) upto131 case61_131
    have upto138 := join_run (b := 3) upto135 case61_135
    have upto145 := join_run (b := 7) upto138 case61_138
    refine progress_of_run (g := case61) (count := 114) (start := 31)
      ?_ (by decide +kernel) (by decide) upto145
    rfl
  ·
    have upto41 := join_run (b := 6) case67_34 case67_35
    have upto44 := join_run (b := 3) upto41 case67_41
    have upto48 := join_run (b := 4) upto44 case67_44
    have upto50 := join_run (b := 2) upto48 case67_48
    have upto51 := join_run (b := 1) upto50 case67_50
    have upto53 := join_run (b := 2) upto51 case67_51
    have upto56 := join_run (b := 3) upto53 case67_53
    have upto63 := join_run (b := 7) upto56 case67_56
    have upto65 := join_run (b := 2) upto63 case67_63
    have upto74 := join_run (b := 9) upto65 case67_65
    have upto75 := join_run (b := 1) upto74 case67_74
    have upto78 := join_run (b := 3) upto75 case67_75
    have upto81 := join_run (b := 3) upto78 case67_78
    have upto83 := join_run (b := 2) upto81 case67_81
    have upto86 := join_run (b := 3) upto83 case67_83
    have upto89 := join_run (b := 3) upto86 case67_86
    have upto90 := join_run (b := 1) upto89 case67_89
    have upto95 := join_run (b := 5) upto90 case67_90
    have upto96 := join_run (b := 1) upto95 case67_95
    have upto98 := join_run (b := 2) upto96 case67_96
    have upto105 := join_run (b := 7) upto98 case67_98
    have upto111 := join_run (b := 6) upto105 case67_105
    have upto116 := join_run (b := 5) upto111 case67_111
    have upto119 := join_run (b := 3) upto116 case67_116
    have upto120 := join_run (b := 1) upto119 case67_119
    have upto125 := join_run (b := 5) upto120 case67_120
    have upto132 := join_run (b := 7) upto125 case67_125
    refine progress_of_run (g := case67) (count := 98) (start := 34)
      ?_ (by decide +kernel) (by decide) upto132
    rfl
  ·

    refine progress_of_run (g := case71) (count := 91) (start := 36)
      ?_ (by decide +kernel) (by decide) case71_36
    rfl
  ·
    have upto51 := join_run (b := 1) case97_49 case97_50
    have upto53 := join_run (b := 2) upto51 case97_51
    have upto56 := join_run (b := 3) upto53 case97_53
    have upto63 := join_run (b := 7) upto56 case97_56
    have upto65 := join_run (b := 2) upto63 case97_63
    have upto74 := join_run (b := 9) upto65 case97_65
    have upto75 := join_run (b := 1) upto74 case97_74
    have upto78 := join_run (b := 3) upto75 case97_75
    have upto81 := join_run (b := 3) upto78 case97_78
    have upto83 := join_run (b := 2) upto81 case97_81
    have upto86 := join_run (b := 3) upto83 case97_83
    have upto89 := join_run (b := 3) upto86 case97_86
    have upto90 := join_run (b := 1) upto89 case97_89
    have upto95 := join_run (b := 5) upto90 case97_90
    have upto102 := join_run (b := 7) upto95 case97_95
    refine progress_of_run (g := case97) (count := 53) (start := 49)
      ?_ (by decide +kernel) (by decide) upto102
    rfl

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 39 ≤ L) (lo : L ≤ p)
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
  have co : Nat.Coprime p (Nat.factorial 38) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked : ∀ i ∈ List.range' 1 1, ∀ j ∈ List.range' 2 1, row i j := by
  rw [show List.range' 1 1 = [1] by decide +kernel,
    show List.range' 2 1 = [2] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel

lemma initial_search {A B i j k l : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqj : j = 2)
    (a0 : A = 2*(3^i*5^j*7^k*37^l))
    (b0 : B = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (7^k)*sigma 1 (37^l))
    (lt : B < A) (size : A*39^5 < limit) : search 3 39 A B = true := by
  have small := size
  rw [a0] at small
  have ui : i < 2 := by omega
  have uj : j < 3 := by omega
  have uk : k < 12 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (39^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) h)) (Nat.pow_le_pow_right (by decide : 0 < 37) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have ul : l < 7 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (39^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)) (Nat.pow_le_pow_right (by decide : 0 < 37) h)))
    exact absurd (low.trans_lt small) (by decide)
  have h := checked i (List.mem_range'_1.mpr ⟨hi,ui⟩)
    j (List.mem_range'_1.mpr ⟨hj,uj⟩)
    k (List.mem_range'_1.mpr ⟨hk,uk⟩)
    l (List.mem_range'_1.mpr ⟨hl,ul⟩)
  simp only [beginRow, geom_eq (by decide : Nat.Prime 3),
    geom_eq (by decide : Nat.Prime 5),
    geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 37),
    ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

set_option maxHeartbeats 2400000 in
lemma by_prefix {A B E p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : A*p^a*q^b*r^c*s^d*t^e < limit)
    (eq : E+A*p^a*q^b*r^c*s^d*t^e = B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e))
    (bad : E ∈ gaps)
    (init : A*39^5 < limit → search 3 39 A B = true)
    (h0 : B < A)
    (h1 : B*sigma 1 (p^a) < A*p^a)
    (h2 : B*sigma 1 (p^a)*sigma 1 (q^b) < A*p^a*q^b)
    (h3 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c) < A*p^a*q^b*r^c)
    (h4 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) < A*p^a*q^b*r^c*s^d) : False := by
  have posE : 0 < E := by
    have h : ∀ e ∈ gaps, 0 < e := by decide +kernel
    exact h E bad
  have ab : A*p^a*q^b*r^c*s^d*t^e < B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by omega
  have pre4 : Prefix (A*p^a*q^b*r^c*s^d) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) E :=
    ⟨by omega, h4, t^e, sigma 1 (t^e), (ht.odd_of_ne_two (by omega)).pow, size, eq⟩
  have pre3 := pre4.back h3 (hs.odd_of_ne_two (by omega)).pow
  have pre2 := pre3.back h2 (hr.odd_of_ne_two (by omega)).pow
  have pre1 := pre2.back h1 (hq.odd_of_ne_two (by omega)).pow
  have pre0 := pre1.back h0 (hp.odd_of_ne_two (by omega)).pow
  have ratio4 {v : ℕ} (pv : 1 < v) (le : v ≤ t) :
      Ratio (A*p^a*q^b*r^c*s^d) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) v 1 :=
    (start ab v).remove ht pv le
  have sz4 {v : ℕ} (le : v ≤ t) : A*p^a*q^b*r^c*s^d*v^1 < limit :=
    peel (k := 0) ht.pos he le (by simpa only [pow_zero,mul_one] using size)
  have ratio3 {v : ℕ} (pv : 1 < v) (le : v ≤ s) :
      Ratio (A*p^a*q^b*r^c) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)) v 2 :=
    (ratio4 pv (le.trans st.le)).remove hs pv le
  have sz3 {v : ℕ} (le : v ≤ s) : A*p^a*q^b*r^c*v^2 < limit :=
    peel (k := 1) hs.pos hd le (sz4 (le.trans st.le))
  have ratio2 {v : ℕ} (pv : 1 < v) (le : v ≤ r) :
      Ratio (A*p^a*q^b) (B*sigma 1 (p^a)*sigma 1 (q^b)) v 3 :=
    (ratio3 pv (le.trans rs.le)).remove hr pv le
  have sz2 {v : ℕ} (le : v ≤ r) : A*p^a*q^b*v^3 < limit :=
    peel (k := 2) hr.pos hc le (sz3 (le.trans rs.le))
  have ratio1 {v : ℕ} (pv : 1 < v) (le : v ≤ q) :
      Ratio (A*p^a) (B*sigma 1 (p^a)) v 4 :=
    (ratio2 pv (le.trans qr.le)).remove hq pv le
  have sz1 {v : ℕ} (le : v ≤ q) : A*p^a*v^4 < limit :=
    peel (k := 3) hq.pos hb le (sz2 (le.trans qr.le))
  have ratio0 {v : ℕ} (pv : 1 < v) (le : v ≤ p) :
      Ratio (A) (B) v 5 :=
    (ratio1 pv (le.trans pq.le)).remove hp pv le
  have test0 := init (peel (k := 4) hp.pos ha lo (sz1 (lo.trans pq.le)))
  have test1 := advance (k := 2) hp ha le_rfl lo bad pre0 pre1
    (ratio0 hp.one_lt le_rfl) (sz1 pq.le) test0
  have test2 := advance (k := 1) hq hb (by omega) pq bad pre1 pre2
    (ratio1 hq.one_lt le_rfl) (sz2 qr.le) test1
  have test3 := advance (k := 0) hr hc (by omega) qr bad pre2 pre3
    (ratio2 hr.one_lt le_rfl) (sz3 rs.le) test2
  rw [search] at test3
  exact pairCheck_false hs ht (by omega) rs (by omega) hd he pre3 bad size eq test3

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
lemma missing {i j k l p q r s t a b c d e E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqj : j = 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e < 10^21)
    (defi : ∀ z ∈ (3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient)
    (eq : E+2*(3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e) = sigma 1 (3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e))
    (bad : E ∈ gaps) : False := by
  let m := 3^i*5^j*7^k*37^l
  have g : Factors m p q r s t a b c d := factors hp hq hr hs ht lo pq qr rs st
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
  have p4 := Nat.mul_pos p3 (pow_pos hs.pos d)
  have m4 : sigma 1 (m*p^a*q^b*r^c*s^d) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d), m3]
  change ∀ z ∈ (m*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient at defi
  obtain ⟨h4, d4⟩ := shorter p4 ht he defi
  rw [m4] at h4
  obtain ⟨h3, d3⟩ := shorter p3 hs hd d4
  rw [m3] at h3
  obtain ⟨h2, d2⟩ := shorter p2 hr hc d3
  rw [m2] at h2
  obtain ⟨h1, d1⟩ := shorter p1 hq hb d2
  rw [m1] at h1
  obtain ⟨h0, _⟩ := shorter p0 hp ha d1
  have small := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  change 2*(m*p^a*q^b*r^c*s^d*t^e) < 2*10^21 at small
  change E+2*(m*p^a*q^b*r^c*s^d*t^e) = sigma 1 (m*p^a*q^b*r^c*s^d*t^e) at eq
  rw [formula g] at eq
  simp only [← mul_assoc] at h1 h2 h3 h4 small eq
  have test := initial_search hi hj hk hl eqi eqj (show 2*m = 2*(3^i*5^j*7^k*37^l) from rfl)
    (base_formula i j k l) h0
  exact by_prefix hp hq hr hs ht lo pq qr rs st ha hb hc hd he small eq bad test h0 h1 h2 h3 h4

/- The excess is smaller than n. Any subset that sums to the excess thus
omits n, so its complement among the proper divisors sums to n. -/
lemma exclude {i j k l p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 39 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqj : j = 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e < 10^21)
    (hw : (3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e).Weird)
    (defi : ∀ z ∈ (3^i*5^j*7^k*37^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient) : False := by
  let m := 3^i*5^j*7^k*37^l
  let T := m*p^a*q^b*r^c*s^d
  let n := T*t^e
  have g : Factors m p q r s t a b c d := factors hp hq hr hs ht lo pq qr rs st
  have w : Wide m := base_wide hi hj hk hl
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have wn : Wide n := front hp hq hr hs ht lo pq qr rs st ha hb hc hd he w g size
  have pt : 0 < T := Nat.pos_of_dvd_of_pos (dvd_mul_right _ (t^e)) wn.pos
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl ht pt he g.ct ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ t).trans (pow_lower ht.pos he))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 18
  · have avoid := missing hp hq hr hs ht lo pq qr rs st hi hj hk hl eqi eqj ha hb hc hd he size defi eq
    exact omit_excess wn.pos wn.dv below eq (seed_low small avoid)
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end PairedModuli

/-- This argument establishes the conclusion for the entire prefix. -/
lemma PairedModuli.fullCase : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  obtain ⟨⟨t, e⟩, ys4, rfl⟩ := List.exists_cons_of_ne_nil (show ys3 ≠ [] by
    intro h; simp [h] at len)
  have hnil : ys4 = [] := by simpa using len
  subst ys4
  dsimp only at hi hj hk hl
  obtain ⟨_, rfl, hi0, tiei⟩ := hi
  have eqi : i = 1 := (tiei rfl).symm
  obtain ⟨_, rfl, hj0, tiej⟩ := hj
  have eqj : j = 2 := (tiej rfl).symm
  obtain ⟨_, rfl, hk0, _⟩ := hk
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd, st, _, ht, _, he, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact PairedModuli.exclude hp hq hr hs ht lo (by omega) (by omega) (by omega) (by omega)
    hi0 hj0 hk0 hl0 eqi eqj ha hb hc hd he

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro _
  exact PairedModuli.fullCase
