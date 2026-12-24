import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H4.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 3, false), (7, 3, false)] 55 6 (10 ^ 21)

/-
A finite case of Fang, arXiv 2207.12906, Theorem 1.1.
Write n = 3·5^j·7^k times six prime powers, and let T be the product
of the six distinct primes. We represent σ(n)−2n by distinct proper
divisors and take the complement. The divisors of 525 give an interval
starting at 18. Residues modulo 5 and 7 lift it through the repeated
factors. Size alone leaves room for all six subsequent primes.

Only the even excesses 2 and 14 could escape. Common divisors of n and
σ(n) then exclude j or k in {3,5}. Thus n is 4501875·T or at least
25 times that value. In the latter case the proper divisor 128625·T
is deficient, forcing T ≥ 144^6 by the multiplicative mean inequality,
contrary to the size cutoff.

In the former case test the first two or three primes. If twice the
prefix is A and its divisor sum is B, the remaining product M satisfies
E+A·M ≡ 0 mod B. A Euclidean calculation suggests a multiplier. The
certificate checks the resulting inequality directly, so no correctness
assumption about the choice of the multiplier is needed.
-/

namespace Nine128625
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

lemma back {b j x : ℕ} (h : (bitsStep b j).testBit x = true) :
    ∃ y, y ≤ x ∧ x ≤ y+j ∧ b.testBit y = true := by
  simp only [bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨lo,h⟩
  · exact ⟨x, le_rfl, by omega, h⟩
  · exact ⟨x-j, by omega, by omega, h⟩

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

def seed : List ℕ := [1,3,5,7,15,21,25,35,75,105,175]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 525 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 525) 18 449 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 18) (b := 449)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 525 18 1 := by
  intro m x pm dv low
  have z : ∀ i : Fin 18, (bitsStep (subsetBits seed) 1).testBit i.val = true := by
    decide +kernel
  obtain ⟨y, yx, xy, hy⟩ := back (z ⟨x,low⟩)
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  exact ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), he ▸ yx, he ▸ xy⟩

lemma seed_low {x : ℕ} (low : x < 18) (ev : 2 ∣ x) (a : x ≠ 2) (b : x ≠ 14) :
    ∃ t ⊆ Nat.divisors 525, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 18, 2 ∣ i.val → i.val ≠ 2 → i.val ≠ 14 →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ev a b)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 525 ∣ m
  cv : ∃ U, 4*m ≤ 5*U ∧ Covered m.divisors 18 U

lemma initial : Wide 525 :=
  ⟨by decide, dvd_refl _, 449, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 10*p+90 ≤ 4*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing small prime, keep one layer prime to it.
The representatives modulo 7 are the usual residues, except for 2. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 525 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, (subsetBits ds).testBit (if i.val = 2 then p+2 else i.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 7)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 449
  · exact widen pos dv seed_cover x lo low
  let i := if x%p = 2 then p+2 else x%p
  have hi' : (subsetBits ds).testBit i = true :=
    ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hi'
  have hmod := Nat.mod_add_div x p
  have rem := Nat.mod_lt x hp
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 19 ≤ x/p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    omega
  obtain ⟨y, yl, yu, ey⟩ : ∃ y, 18 ≤ y ∧ y ≤ U ∧ i+p*y = x := by
    dsimp only [i]
    split
    · refine ⟨x/p-1, by omega, by omega, ?_⟩
      rw [Nat.mul_sub, mul_one]
      have lower := Nat.mul_le_mul_left p (by omega : 1 ≤ x/p)
      rw [mul_one] at lower
      omega
    · exact ⟨x/p, by omega, top, hmod⟩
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

lemma base_wide {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Wide (3*5^a*7^b) := by
  induction b, hb using Nat.le_induction with
  | base =>
    induction a, ha using Nat.le_induction with
    | base => exact initial
    | succ a _ ih =>
      rw [pow_succ, ← mul_assoc, mul_right_comm _ 5 (7^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,7]) (by decide +kernel)
  | succ b _ ih =>
    rw [pow_succ 7, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,5]) (by decide +kernel)

lemma base_formula (a b : ℕ) :
    sigma 1 (3*5^a*7^b) = 4*sigma 1 (5^a)*sigma 1 (7^b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 3 7).mul_left ((by decide : Nat.Coprime 5 7).pow_left a)).pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right a),
    prime_divisor_sum Nat.prime_three]

lemma coprime {p a b : ℕ} (hp : p.Prime) (lo : 55 ≤ p) :
    p.Coprime (3*5^a*7^b) :=
  (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).mul_right
    (((Nat.coprime_primes hp Nat.prime_five).mpr (by omega)).pow_right a)).mul_right
      (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right b)

structure Factors (m p q r s t u a b c d e : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)
  ct : t.Coprime (m*p^a*q^b*r^c*s^d)
  cu : u.Coprime (m*p^a*q^b*r^c*s^d*t^e)

lemma factors {j k p q r s t u a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    Factors (3*5^j*7^k) p q r s t u a b c d e := by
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
  · exact coprime hu (by omega)
      |>.mul_right (((Nat.coprime_primes hu hp).mpr (by omega)).pow_right a)
      |>.mul_right (((Nat.coprime_primes hu hq).mpr (by omega)).pow_right b)
      |>.mul_right (((Nat.coprime_primes hu hr).mpr (by omega)).pow_right c)
      |>.mul_right (((Nat.coprime_primes hu hs).mpr (by omega)).pow_right d)
      |>.mul_right (((Nat.coprime_primes hu ht).mpr (by omega)).pow_right e)

lemma formula {m p q r s t u a b c d e f : ℕ}
    (g : Factors m p q r s t u a b c d e) :
    sigma 1 (m*p^a*q^b*r^c*s^d*t^e*u^f) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (g.cu.symm.pow_right f),
    isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right c),
    isMultiplicative_sigma.map_mul_of_coprime (g.cq.symm.pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime (g.cp.symm.pow_right a)]

lemma rad_formula {j k p q r s t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    sigma 1 (3*5^j*7^k*p*q*r*s*t*u) = sigma 1 (3*5^j*7^k)*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) := by
  have h := formula (f := 1) (factors (j := j) (k := k) (a := 1) (b := 1)
    (c := 1) (d := 1) (e := 1) hp hq hr hs ht hu lo pq qr rs st tu)
  simpa only [pow_one, prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr, prime_divisor_sum hs, prime_divisor_sum ht, prime_divisor_sum hu] using h

lemma core_three : sigma 1 128625 = 249600 := by
  rw [show (128625:ℕ) = 3*5^3*7^3 by decide, base_formula,
    sigma_one_apply_prime_pow Nat.prime_five,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  decide

lemma core_four : sigma 1 4501875 = 8750324 := by
  rw [show (4501875:ℕ) = 3*5^4*7^4 by decide, base_formula,
    sigma_one_apply_prime_pow Nat.prime_five,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H1.lean#L9297-L9375 (via LTS Wiki)
theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

lemma minimum {p q r s t u : ℕ}
    (small : 249600*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1) < 257250*p*q*r*s*t*u) :
    144^6 ≤ p*q*r*s*t*u := by
  by_contra! bad
  have h := fang_multiplicative_mean (qs := [p,q,r,s,t,u]) (z := 144)
    (by simpa only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
      mul_assoc] using bad.le)
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil] at h
  change 145^6*(p*(q*(r*(s*(t*u))))) ≤
    144^6*((p+1)*((q+1)*((r+1)*((s+1)*((t+1)*(u+1)))))) at h
  simp only [mul_assoc] at small
  omega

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

/-- Exponents on the six large primes are one in the exceptional case.
Test the forced residue of the product of the remaining primes. -/
def impossible (A B : ℕ) : Prop :=
  ¬ Nat.gcd A B ∣ 14 ∨ (residue A B 2 ∧ residue A B 14)

instance (A B : ℕ) : Decidable (impossible A B) := by unfold impossible; infer_instance

def pool (m : ℕ) := (List.range' 55 m).filter (fun t => decide (t.Coprime (Nat.factorial 23)))

def third (q A B : ℕ) : Prop :=
  impossible A B ∨ ∀ r ∈ pool 466, q < r → impossible (A*r) (B*(r+1))

instance (q A B : ℕ) : Decidable (third q A B) := by unfold third; infer_instance

def row (p : ℕ) : Prop :=
  ∀ q ∈ pool 278, p < q → third q (9003750*p*q) (8750324*(p+1)*(q+1))

instance (p : ℕ) : Decidable (row p) := by unfold row; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 150000000 in
lemma checked : ∀ p ∈ pool 192, row p := by decide +kernel

lemma pool_mem {p m : ℕ} (hp : p.Prime) (lo : 55 ≤ p) (hi : p < 55+m) :
    p ∈ pool m := by
  rw [pool, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

lemma impossible_sound {A B E M N : ℕ} (chk : impossible A B)
    (pos : 0 < A) (size : A*M < 2*10^21) (eq : E + A*M = B*N)
    (bad : E = 2 ∨ E = 14) : False := by
  rcases chk with not_dvd | checks
  · apply not_dvd
    have dv : E ∣ 14 := by rcases bad with rfl | rfl <;> decide
    exact (forced_gcd eq).trans dv
  have dv : B ∣ E+A*M := ⟨N, eq⟩
  rcases bad with rfl | rfl
  · exact residue_sound checks.1 pos size dv
  · exact residue_sound checks.2 pos size dv

lemma exclude {p q r s t u E : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (size : 9003750*p*q*r*s*t*u < 2*10^21)
    (eq : E+9003750*p*q*r*s*t*u = 8750324*(p+1)*(q+1)*(r+1)*(s+1)*(t+1)*(u+1))
    (bad : E = 2 ∨ E = 14) : False := by
  have upp : p < 247 := by
    by_contra! h
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (9003750:ℕ)) (show 247 ≤ p by omega)) (show 247 ≤ q by omega)) (show 247 ≤ r by omega)) (show 247 ≤ s by omega)) (show 247 ≤ t by omega)) (show 247 ≤ u by omega)
    exact absurd (z.trans_lt size) (by decide)
  have upq : q < 333 := by
    by_contra! h
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (9003750:ℕ)) (show 55 ≤ p by omega)) (show 333 ≤ q by omega)) (show 333 ≤ r by omega)) (show 333 ≤ s by omega)) (show 333 ≤ t by omega)) (show 333 ≤ u by omega)
    exact absurd (z.trans_lt size) (by decide)
  have upr : r < 521 := by
    by_contra! h
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (9003750:ℕ)) (show 55 ≤ p by omega)) (show 55 ≤ q by omega)) (show 521 ≤ r by omega)) (show 521 ≤ s by omega)) (show 521 ≤ t by omega)) (show 521 ≤ u by omega)
    exact absurd (z.trans_lt size) (by decide)

  have z := checked p (pool_mem hp lo upp) q (pool_mem hq (by omega) upq) pq
  rcases z with pair | step
  · apply impossible_sound (M := r*s*t*u) (N := (r+1)*(s+1)*(t+1)*(u+1)) pair
      (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos) _ _ bad
    · simpa only [← mul_assoc] using size
    · simpa only [← mul_assoc] using eq
  · have trip := step r (pool_mem hr (by omega) upr) qr
    apply impossible_sound (M := s*t*u) (N := (s+1)*(t+1)*(u+1)) trip
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos) hr.pos) _ _ bad
    · simpa only [← mul_assoc] using size
    · simpa only [← mul_assoc] using eq

/-- An exceptional excess forces a gap between the least possible
product and every proper multiple still in the search. -/
def Jump (x y : ℕ) : Prop := y = x ∨ 25*x ≤ y

lemma Jump.mul {x y u v : ℕ} (h : Jump x y) (k : Jump u v) : Jump (x*u) (y*v) := by
  have lo : u ≤ v := by unfold Jump at k; omega
  rcases h with rfl | h
  · rcases k with rfl | k
    · exact .inl rfl
    · exact .inr (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ k)
  · exact .inr (by rw [← mul_assoc]; exact Nat.mul_le_mul h lo)

lemma jump_pow {p i : ℕ} (lo : 25 ≤ p) (hi : 0 < i) : Jump p (p^i) := by
  rcases (show 1 ≤ i from hi).eq_or_lt with h | h
  · exact .inl (by rw [← h, pow_one])
  · right
    calc
      _ ≤ p*p := Nat.mul_le_mul_right p lo
      _ = p^2 := (sq p).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma skip {p i : ℕ} (lo : 5 ≤ p) (hi : 3 ≤ i) (a : i ≠ 3) (b : i ≠ 5) :
    Jump (p^4) (p^i) := by
  by_cases hz : i = 4
  · exact .inl (by rw [hz])
  right
  calc
    25*p^4 ≤ p^2*p^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo 2)
    _ = p^6 := (pow_add p 2 4).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma core_jump {j k : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k)
    (g : Nat.gcd (2*(3*5^j*7^k)) (sigma 1 (3*5^j*7^k)) ∣ 14) :
    Jump 4501875 (3*5^j*7^k) := by
  rw [base_formula] at g
  have d3 : 3 ∣ 2*(3*5^j*7^k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have d5 : 5 ∣ 2*(3*5^j*7^k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd (by omega)) _) _) _
  have no5 : ¬ 3 ∣ sigma 1 (5^j) := fun h =>
    absurd ((Nat.dvd_gcd d3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)).trans g) (by decide)
  have no7 : ¬ 3 ∣ sigma 1 (7^k) := fun h =>
    absurd ((Nat.dvd_gcd d3 (dvd_mul_of_dvd_right h _)).trans g) (by decide)
  have no7' : ¬ 5 ∣ sigma 1 (7^k) := fun h =>
    absurd ((Nat.dvd_gcd d5 (dvd_mul_of_dvd_right h _)).trans g) (by decide)
  have c5 := skip (p := 5) (by decide) hj
    (by intro h; apply no5; rw [h, sigma_one_apply_prime_pow Nat.prime_five]; decide)
    (by intro h; apply no5; rw [h, sigma_one_apply_prime_pow Nat.prime_five]; decide)
  have h7 : Nat.Prime 7 := by decide
  have c7 := skip (p := 7) (by decide) hk
    (by intro h; apply no7'; rw [h, sigma_one_apply_prime_pow h7]; decide)
    (by intro h; apply no7; rw [h, sigma_one_apply_prime_pow h7]; decide)
  exact ((show Jump 3 3 from .inl rfl).mul c5).mul c7

lemma cap {n p q r s t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (dv : 128625*p*q*r*s*t*u ∣ n) (size : n < 10^21)
    (defi : ∀ z ∈ n.properDivisors, z.Deficient) :
    n < 25*(4501875*p*q*r*s*t*u) := by
  by_contra! big
  have m := rad_formula (j := 3) (k := 3) hp hq hr hs ht hu lo pq qr rs st tu
  rw [show (3:ℕ)*5^3*7^3 = 128625 by decide, core_three] at m
  have pos : 0 < p*q*r*s*t*u := by
    have := hp.pos
    have := hq.pos
    have := hr.pos
    have := hs.pos
    have := ht.pos
    have := hu.pos
    positivity
  have lt : 128625*p*q*r*s*t*u < n := by
    simp only [mul_assoc] at pos big ⊢
    omega
  have h := deficient_part defi dv lt
  rw [m] at h
  simp only [← mul_assoc, show (2:ℕ)*128625 = 257250 by decide] at h
  have l := minimum h
  simp only [mul_assoc] at big l
  omega

set_option maxHeartbeats 2000000 in
lemma exceptional {j k p q r s t u a b c d e f E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hj : 3 ≤ j) (hk : 3 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f < 10^21)
    (defi : ∀ z ∈ (3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, z.Deficient)
    (eq : E+2*(3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f) = sigma 1 (3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f))
    (bad : E = 2 ∨ E = 14) : False := by
  have h0 : 128625 ∣ 3*5^j*7^k :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (pow_dvd_pow 5 hj)) (pow_dvd_pow 7 hk)
  have dv : 128625*p*q*r*s*t*u ∣ 3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (h0) (pow_dvd ha)) (pow_dvd hb)) (pow_dvd hc)) (pow_dvd hd)) (pow_dvd he)) (pow_dvd hf)
  have small := cap hp hq hr hs ht hu lo pq qr rs st tu dv size defi
  have ge : Nat.gcd (2*(3*5^j*7^k)) (sigma 1 (3*5^j*7^k)) ∣ E := by
    apply forced_gcd (M := p^a*q^b*r^c*s^d*t^e*u^f)
      (N := sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f))
    rw [formula (factors hp hq hr hs ht hu lo pq qr rs st tu)] at eq
    simpa only [← mul_assoc] using eq
  have init := core_jump hj hk (ge.trans (by rcases bad with rfl | rfl <;> decide))
  have jump : Jump (4501875*p*q*r*s*t*u) (3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f) :=
    init
      |>.mul (jump_pow (by omega : 25 ≤ p) ha)
      |>.mul (jump_pow (by omega : 25 ≤ q) hb)
      |>.mul (jump_pow (by omega : 25 ≤ r) hc)
      |>.mul (jump_pow (by omega : 25 ≤ s) hd)
      |>.mul (jump_pow (by omega : 25 ≤ t) he)
      |>.mul (jump_pow (by omega : 25 ≤ u) hf)
  have exactN := jump.resolve_right small.not_ge
  rw [exactN] at size eq
  have m := rad_formula (j := 4) (k := 4) hp hq hr hs ht hu lo pq qr rs st tu
  rw [show (3:ℕ)*5^4*7^4 = 4501875 by decide, core_four] at m
  rw [m] at eq
  have up := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc, show (2:ℕ)*4501875 = 9003750 by decide] at eq up
  exact exclude hp hq hr lo pq qr rs st tu up eq bad

lemma front {m p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (lm : 128625 ≤ m) (w : Wide m) (g : Factors m p q r s t u a b c d e)
    (size : m*p^a*q^b*r^c*s^d*t^e*u^f < 10^21) : Wide (m*p^a*q^b*r^c*s^d*t^e*u^f) := by
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have bu := pow_lower hu.pos hf
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)) (bt)) (bu)).trans_lt size
  have uq : q < 1000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (128625:ℕ)) (by omega : 55 ≤ p)) (by omega : 1000 ≤ q)) (by omega : 1000 ≤ r)) (by omega : 1000 ≤ s)) (by omega : 1000 ≤ t)) (by omega : 1000 ≤ u)
    exact absurd (bottom.trans_lt small) (by decide)
  have uu : u < 16000000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (128625:ℕ)) (by omega : 55 ≤ p)) (by omega : 55 ≤ q)) (by omega : 55 ≤ r)) (by omega : 55 ≤ s)) (by omega : 55 ≤ t)) (by omega : 16000000 ≤ u)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 55 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 55 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 55 ≤ r) br)
  have ws := wr.add hs g.cs (by omega) d
  have ls := Nat.mul_le_mul lr (le_trans (by omega : 55 ≤ s) bs)
  have wt := ws.add ht g.ct (by omega) e
  have lt := Nat.mul_le_mul ls (le_trans (by omega : 55 ≤ t) bt)
  have wu := wt.add hu g.cu (by omega) f
  exact wu

set_option maxHeartbeats 2000000 in
lemma six {j k p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 55 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hj : 3 ≤ j) (hk : 3 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f < 10^21)
    (hw : (3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f).Weird)
    (defi : ∀ z ∈ (3*5^j*7^k*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) : False := by
  let M := 3*5^j*7^k
  let T := M*p^a*q^b*r^c*s^d*t^e
  let n := T*u^f
  have g : Factors M p q r s t u a b c d e := factors hp hq hr hs ht hu lo pq qr rs st tu
  have w : Wide M := base_wide (by omega) (by omega)
  have lm : 128625 ≤ M := Nat.mul_le_mul (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide : 0 < 5) hj)) (Nat.pow_le_pow_right (by decide : 0 < 7) hk)
  have wn : Wide n := front hp hq hr hs ht hu lo pq qr rs st tu ha hb hc hd he hf lm w g size
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have pt : 0 < T := Nat.pos_of_dvd_of_pos (dvd_mul_right _ (u^f)) wn.pos
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl hu pt hf g.cu ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ u).trans (pow_lower hu.pos hf))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 18
  · have dv : 2 ∣ sigma 1 n := by
      unfold n T M
      rw [formula g, base_formula]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _) _) _) _) _) _) _)
    have even : 2 ∣ E := by omega
    have avoid := exceptional hp hq hr hs ht hu lo pq qr rs st tu hj hk ha hb hc hd he hf size defi eq
    exact omit_excess wn.pos wn.dv below eq
      (seed_low small even (fun h => avoid (.inl h)) (fun h => avoid (.inr h)))
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end Nine128625

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H4_R1.H2 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, k⟩, x₃, hk, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain rfl := List.forall₂_nil_left_iff.mp hxs3
  obtain ⟨⟨p, a⟩, ys', rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨q, b⟩, ys'', rfl⟩ := List.exists_cons_of_ne_nil (show ys' ≠ [] by
    intro h; simp [h] at len)
  have len' : ys''.length = 4 := by simpa using len
  obtain ⟨⟨r, c⟩, ⟨s, d⟩, ⟨t, e⟩, ⟨z, f⟩, rfl⟩ := List.length_eq_four.mp len'
  dsimp only at hi hj hk
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, hj3, _⟩ := hj
  obtain ⟨_, rfl, hk3, _⟩ := hk
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd,
    st, _, ht, _, he, tz, _, hz, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, pow_one, ← mul_assoc]
  exact Nine128625.six hp hq hr hs ht hz lo (by omega) (by omega) (by omega) (by omega) (by omega)
    hj3 hk3 ha hb hc hd he hf
