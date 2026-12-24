import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false), (31, 1, false)] 33 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false), (41, 1, false)] 43 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false), (37, 1, false), (41, 1, false)] 43 3 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false), (37, 1, false), (43, 1, false)] 45 3 (10 ^ 21)) →   closes [(3, 1, true), (5, 1, true), (13, 1, false), (17, 1, false)] 29 5 (10 ^ 21)

/-!
A finite subcase of Fang, arXiv 2207.12906, Theorem 1.1.
The prefix contains 3 and 5 exactly once and positive powers of 13 and 17. The five remaining primes start at 29. The initial abundancy is at most 221/120, which puts the first remaining prime below 64.
Subset sums of proper divisors of 3315 cover every integer in [28,2705].
Use representatives modulo a prime to lift through its higher
powers. Extend the interval to new primes by rounding the quotient
and using small subset sums for the remainder. The bound on n and
the ordering give enough room for these extensions.

For E = σ(n) − 2n, a representation of E by proper divisors leaves
a representation of n by the complementary proper divisors.
The missing positive sums below this interval are 2, 7, 10, 11, 12, 27.
The excess is divisible by six and not by four, so it avoids every gap.
For a large final prime, the preceding product already covers the excess.
Its divisor sum is divisible by 24, forcing a positive deficit of at least six.
-/

namespace FinalPrimeBound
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
  [1,3,5,13,15,17,39,51,65,85,195,221,255,663,1105]

def gaps : List ℕ := [2,7,10,11,12,27]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 3315 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 3315) 28 2705 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 28) (b := 2705)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 3315 28 3 := by
  intro m x pm dv low
  have z : ∀ i : Fin 28, ∃ j : Fin 4,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma seed_low {x : ℕ} (low : x < 28) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 3315, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 28, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 3315 ∣ m
  cv : ∃ U, 81*m ≤ 100*U ∧ Covered m.divisors 28 U

lemma initial : Wide 3315 :=
  ⟨by decide, dvd_refl _, 2705, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 400*p+2800 ≤ 81*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 3315 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 17)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 2705
  · exact widen pos dv seed_cover x lo low
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 44 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 28 ≤ y := by unfold y; omega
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

lemma base_wide {i j k l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Wide (3^i*5^j*13^k*17^l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    induction k, hk using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base =>
        induction i, hi using Nat.le_induction with
        | base => exact initial
        | succ i _ ih =>
          rw [pow_succ 3, mul_right_comm _ 3 (5^1), mul_right_comm _ 3 (13^1), mul_right_comm _ 3 (17^1)]
          exact ih.lift (by decide) (by decide) (ds := [1,5]) (by decide +kernel)
      | succ j _ ih =>
        rw [pow_succ 5, ← mul_assoc, mul_right_comm _ 5 (13^1), mul_right_comm _ 5 (17^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,13]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 13, ← mul_assoc, mul_right_comm _ 13 (17^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,5,15,17]) (by decide +kernel)
  | succ l _ ih =>
    rw [pow_succ 17, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,5,13,15,39]) (by decide +kernel)

lemma base_formula (i j k l : ℕ) :
    sigma 1 (3^i*5^j*13^k*17^l) = sigma 1 (3^i)*sigma 1 (5^j)*sigma 1 (13^k)*sigma 1 (17^l) := by
  have cp1 := ((by decide : Nat.Coprime 3 5).pow_left i).pow_right j
  have cp2 := (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 13).pow_left i) ((by decide : Nat.Coprime 5 13).pow_left j)).pow_right k
  have cp3 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 17).pow_left i) ((by decide : Nat.Coprime 5 17).pow_left j)) ((by decide : Nat.Coprime 13 17).pow_left k)).pow_right l
  rw [isMultiplicative_sigma.map_mul_of_coprime cp3,
    isMultiplicative_sigma.map_mul_of_coprime cp2,
    isMultiplicative_sigma.map_mul_of_coprime cp1]

lemma coprime {p i j k l : ℕ} (hp : p.Prime) (lo : 29 ≤ p) :
    p.Coprime (3^i*5^j*13^k*17^l) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr (by omega)).pow_right j)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 13)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 17)).mpr (by omega)).pow_right l)

structure Factors (m p q r s t a b c d : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)
  ct : t.Coprime (m*p^a*q^b*r^c*s^d)

lemma factors {i j k l p q r s t a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    Factors (3^i*5^j*13^k*17^l) p q r s t a b c d := by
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

/-- The two fixed exponents sharpen the geometric upper bound. -/
lemma prefix_data (k l : ℕ) :
    120 * sigma 1 (3^1*5^1*13^k*17^l) ≤ 221 * (3^1*5^1*13^k*17^l) ∧
    24 ∣ sigma 1 (3^1*5^1*13^k*17^l) := by
  have h3 : sigma 1 (3^1) = 4 := by
    rw [pow_one, prime_divisor_sum (by decide : Nat.Prime 3)]
  have h5 : sigma 1 (5^1) = 6 := by
    rw [pow_one, prime_divisor_sum (by decide : Nat.Prime 5)]
  have h13 : 12 * sigma 1 (13^k) ≤ 13 * 13^k :=
    upper (by decide : Nat.Prime 13) (by decide : 1 < 13) le_rfl k
  have h17 : 16 * sigma 1 (17^l) ≤ 17 * 17^l :=
    upper (by decide : Nat.Prime 17) (by decide : 1 < 17) le_rfl l
  rw [base_formula, h3, h5]
  constructor
  · calc
      _ = 15 * ((12 * sigma 1 (13^k)) * (16 * sigma 1 (17^l))) := by ring
      _ ≤ 15 * ((13 * 13^k) * (17 * 17^l)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h13 h17)
      _ = _ := by ring
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 24 ∣ 4*6) _) _

lemma first_bound {m p : ℕ} (hm : 0 < m) (hp : 1 < p)
    (base : 120 * sigma 1 m ≤ 221 * m)
    (r : Ratio (2*m) (sigma 1 m) p 5) : p < 64 := by
  have lt : sigma 1 m < 2*m := by omega
  have h := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)).mp (r.bound lt hp)
  by_contra! high
  have h' := (Nat.mul_le_mul_right _ high).trans h
  omega

lemma sigma_dvd_mul {u p : ℕ} (h : 24 ∣ sigma 1 u) (c : p.Coprime u) (a : ℕ) :
    24 ∣ sigma 1 (u*p^a) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.symm.pow_right a)]
  exact dvd_mul_of_dvd_left h _

lemma six_dvd {u : ℕ} (d : 3315 ∣ u) : 6 ∣ 2*u :=
  (by decide : 6 ∣ 2*3315).trans (Nat.mul_dvd_mul_left 2 d)

/-- Any excess in the small range is a multiple of six but not of four. -/
lemma avoid_gaps {n E : ℕ} (d : 3315 ∣ n) (o : Odd n) (h : 24 ∣ sigma 1 n)
    (eq : E+2*n = sigma 1 n) : E ∉ gaps := by
  have a : 6 ∣ E := by
    have b := Nat.dvd_sub ((by decide : 6 ∣ 24).trans h) (six_dvd d)
    rwa [← eq, Nat.add_sub_cancel] at b
  have b : ¬4 ∣ E := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := o
    obtain ⟨z, hz⟩ := h
    omega
  have check : ∀ x ∈ gaps, 6 ∣ x → 4 ∣ x := by decide +kernel
  exact fun member => b (check E member a)

/-- When the last prime is too large to lift the whole interval, its
exponent is one. The preceding deficit is at least six, so the interval
before adjoining the prime already reaches the excess. -/
lemma large_last {T t e E : ℕ} (low : 2000000000 ≤ T) (ht : t.Prime)
    (he : 0 < e) (co : t.Coprime T) (d : 3315 ∣ T) (h : 24 ∣ sigma 1 T)
    (large : 81*T < 400*t+2800) (size : T*t^e < 10^21)
    (defi : ∀ x ∈ (T*t^e).properDivisors, x.Deficient)
    (eq : E+2*(T*t^e) = sigma 1 (T*t^e)) : 100*E ≤ 81*T := by
  have ht' : 400000000 ≤ t := by omega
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
    (Nat.dvd_sub (six_dvd d) ((by decide : 6 ∣ 24).trans h))
  have dd : sigma 1 T + 6 ≤ 2*T := by omega
  rw [e1, pow_one, isMultiplicative_sigma.map_mul_of_coprime co.symm,
    prime_divisor_sum ht] at eq
  have bound : E + 2*(T*t) + 6*(t+1) ≤ 2*(T*t)+2*T := by
    calc
      _ = (sigma 1 T + 6)*(t+1) := by rw [eq, Nat.add_mul]
      _ ≤ 2*T*(t+1) := Nat.mul_le_mul_right _ dd
      _ = _ := by ring
  omega

lemma front {m p q r s t a b c d e : ℕ}
    (up : p < 64)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (w : Wide m) (g : Factors m p q r s t a b c d)
    (size : m*p^a*q^b*r^c*s^d*t^e < 10^21) :
    Wide (m*p^a*q^b*r^c*s^d) ∧ 2000000000 ≤ m*p^a*q^b*r^c*s^d := by
  have lm := Nat.le_of_dvd w.pos w.dv
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)) (bt)).trans_lt size
  have uq : q < 10100 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3315:ℕ)) (show 29 ≤ p by omega)) (show 10100 ≤ q by omega)) (show 10100 ≤ r by omega)) (show 10100 ≤ s by omega)) (show 10100 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 71052 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3315:ℕ)) (show 29 ≤ p by omega)) (show 29 ≤ q by omega)) (show 71052 ≤ r by omega)) (show 71052 ≤ s by omega)) (show 71052 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have us : s < 3516910 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3315:ℕ)) (show 29 ≤ p by omega)) (show 29 ≤ q by omega)) (show 29 ≤ r by omega)) (show 3516910 ≤ s by omega)) (show 3516910 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 29 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 29 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 29 ≤ r) br)
  have ws := wr.add hs g.cs (by omega) d
  have ls := Nat.mul_le_mul lr (le_trans (by omega : 29 ≤ s) bs)
  exact ⟨ws, le_trans (by decide) ls⟩

/- The excess is smaller than n. Any subset that sums to the excess thus
omits n, so its complement among the proper divisors sums to n. -/
lemma exclude {i j k l p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (eqi : i = 1) (eqj : j = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 3^i*5^j*13^k*17^l*p^a*q^b*r^c*s^d*t^e < 10^21)
    (hw : (3^i*5^j*13^k*17^l*p^a*q^b*r^c*s^d*t^e).Weird)
    (defi : ∀ z ∈ (3^i*5^j*13^k*17^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient) : False := by
  let m := 3^i*5^j*13^k*17^l
  let T := m*p^a*q^b*r^c*s^d
  let n := T*t^e
  have g : Factors m p q r s t a b c d := factors hp hq hr hs ht lo pq qr rs st
  have w : Wide m := base_wide hi hj hk hl
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have data : 120*sigma 1 m ≤ 221*m ∧ 24 ∣ sigma 1 m := by
    unfold m
    rw [eqi, eqj]
    exact prefix_data k l
  have cap : p < 64 := by
    have rat : Ratio (2*m) (sigma 1 m) p 5 := by
      have whole : 2*(m*p^a*q^b*r^c*s^d*t^e) < sigma 1 (m*p^a*q^b*r^c*s^d*t^e) := ab
      rw [formula g] at whole
      simp only [← mul_assoc] at whole
      have r1 := (start whole p).remove ht hp.one_lt (by omega)
      have r2 := r1.remove hs hp.one_lt (by omega)
      have r3 := r2.remove hr hp.one_lt (by omega)
      have r4 := r3.remove hq hp.one_lt pq.le
      exact r4.remove hp hp.one_lt le_rfl
    exact first_bound w.pos hp.one_lt data.1 rat
  obtain ⟨wt, low⟩ := front cap hp hq hr hs ht lo pq qr rs st ha hb hc hd he w g size
  have pt : 0 < T := wt.pos
  have pn : 0 < n := Nat.mul_pos pt (pow_pos ht.pos _)
  have ds : 24 ∣ sigma 1 T :=
    sigma_dvd_mul (sigma_dvd_mul (sigma_dvd_mul (sigma_dvd_mul data.2 g.cp a)
      g.cq b) g.cr c) g.cs d
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl ht pt he g.ct ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ t).trans (pow_lower ht.pos he))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 28
  · have dv : 3315 ∣ n := wt.dv.trans (dvd_mul_right T _)
    have oddm : Odd m := by
      unfold m
      exact ((((by decide : Odd (3:ℕ)).pow).mul (by decide : Odd (5:ℕ)).pow).mul
        (by decide : Odd (13:ℕ)).pow).mul (by decide : Odd (17:ℕ)).pow
    have oddp : Odd (m*p^a) := oddm.mul (hp.odd_of_ne_two (by omega)).pow
    have oddq : Odd (m*p^a*q^b) := oddp.mul (hq.odd_of_ne_two (by omega)).pow
    have oddr : Odd (m*p^a*q^b*r^c) := oddq.mul (hr.odd_of_ne_two (by omega)).pow
    have odds : Odd (m*p^a*q^b*r^c*s^d) := oddr.mul (hs.odd_of_ne_two (by omega)).pow
    have oddn : Odd n := odds.mul (ht.odd_of_ne_two (by omega)).pow
    have avoid := avoid_gaps dv oddn (sigma_dvd_mul ds g.ct e) eq
    exact omit_excess pn dv below eq (seed_low small avoid)
  by_cases room : 400*t+2800 ≤ 81*T
  · have wn : Wide n := wt.add ht g.ct room e
    obtain ⟨U,width,cover⟩ := wn.cv
    exact omit_excess pn (dvd_refl _) below eq (cover E (by omega) (by omega))
  have boundT : 100*E ≤ 81*T :=
    large_last low ht he g.ct wt.dv ds (by omega) size defi eq
  obtain ⟨U,width,cover⟩ := wt.cv
  exact omit_excess pn (dvd_mul_right T (t^e)) below eq (cover E (by omega) (by omega))

end FinalPrimeBound

/-- This argument establishes the conclusion for the entire prefix. -/
lemma FinalPrimeBound.fullCase : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have eqj : j = 1 := (tiej rfl).symm
  obtain ⟨_, rfl, hk0, _⟩ := hk
  obtain ⟨_, rfl, hl0, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd, st, _, ht, _, he, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact FinalPrimeBound.exclude hp hq hr hs ht lo (by omega) (by omega) (by omega) (by omega)
    hi0 hj0 hk0 hl0 eqi eqj ha hb hc hd he

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro _
  exact FinalPrimeBound.fullCase
