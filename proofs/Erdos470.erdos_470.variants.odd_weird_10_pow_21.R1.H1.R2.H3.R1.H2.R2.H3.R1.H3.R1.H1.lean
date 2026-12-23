import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,1,true),(5,4,false),(7,1,false)] 21 4 (10^21)

/-
This is a finite case of Fang, arXiv:2207.12906, Theorem 1.1.
For n = 3·5^a·7^b·p^c·q^d·r^e·s^f, represent the excess σ(n)−2n
as a sum of distinct proper divisors and take the complement.

The initial divisor sums cover [18,11849], and below 18 the only
missing even sums are 2 and 14. We propagate a long interval using
residue representatives for the powers of 5 and 7, then round down
by at most one for the disjoint layers of the other prime powers.

Write A = 2P and B = σ(P) for P = n/s^f. At exponent one, an
exceptional excess E implies (A−B) divides B−E. Otherwise deficiency
of P·s and abundance of n give B < (A−B)s < A, determining s, and
s² divides B(s+1)−E. The same certificate rules out A−B = 2 and
therefore bounds the last prime for the interval argument.
-/

namespace Seven13125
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

lemma upper_step {a b A B k p : ℕ} (prev : b*A ≤ a*B) (hp : p.Prime)
    (pos : 1 < k) (lo : k ≤ p) (e : ℕ) :
    b*(k-1)*(A*sigma 1 (p^e)) ≤ a*k*(B*p^e) := by
  calc
    _ = b*A*((k-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ a*B*(k*p^e) := Nat.mul_le_mul prev (upper hp pos lo e)
    _ = _ := by ac_rfl

def seed : List ℕ :=
  [1,3,5,7,15,21,25,35,75,105,125,175,375,525,625,875,1875,2625,4375]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 13125 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 13125) 18 11849 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 18) (b := 11849)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 13125 18 1 := by
  intro m x pm dv low
  have z : ∀ i : Fin 18, (bitsStep (subsetBits seed) 1).testBit i.val = true := by
    decide +kernel
  obtain ⟨y, yx, xy, hy⟩ := back (z ⟨x,low⟩)
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  exact ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), he ▸ yx, he ▸ xy⟩

lemma seed_low {x : ℕ} (low : x < 18) (ev : 2 ∣ x) (a : x ≠ 2) (b : x ≠ 14) :
    ∃ t ⊆ Nat.divisors 13125, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 18, 2 ∣ i.val → i.val ≠ 2 → i.val ≠ 14 →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ev a b)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 13125 ∣ m
  cv : ∃ U, 9*m ≤ 10*U ∧ Covered m.divisors 18 U

lemma initial : Wide 13125 :=
  ⟨by decide, dvd_refl _, 11849, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 20*p+180 ≤ 9*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing small prime, keep one layer prime to it.
The representatives modulo 5 and 7 are the usual residues, except for 2. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 13125 ∧ ¬p ∣ d) ∧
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
  by_cases low : x ≤ 11849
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

lemma base_wide {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) : Wide (3*5^a*7^b) := by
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

lemma ratio_cap {A B t k C : ℕ} (h : t ≤ k*A/(A-B)) (lt : B < A)
    (c : C*B + A ≤ C*A) : t ≤ C*k := by
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)] at h
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt lt)
  have u : A ≤ C*(A-B) := by rw [Nat.mul_sub]; omega
  exact h.trans ((Nat.mul_le_mul_left k u).trans (by rw [← mul_assoc, mul_comm k C]))

lemma early_bounds {a b p q c : ℕ} (hp : p.Prime) (lo : 21 ≤ p)
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 0 < c)
    (bound₁ : 4*sigma 1 (5^a)*sigma 1 (7^b) < 6*5^a*7^b)
    (bound₂ : 4*sigma 1 (5^a)*sigma 1 (7^b)*sigma 1 (p^c) < 6*5^a*7^b*p^c)
    (p₀ : p ≤ 4*(6*5^a*7^b)/(6*5^a*7^b-4*sigma 1 (5^a)*sigma 1 (7^b)))
    (q₀ : q ≤ 3*(6*5^a*7^b*p^c)/(6*5^a*7^b*p^c-4*sigma 1 (5^a)*sigma 1 (7^b)*sigma 1 (p^c)))
    (size : 6*5^a*7^b*p^c*q^3 < 2*10^21) :
    p ≤ 144 ∧ q ≤ 100000 := by
  have h₅ := upper Nat.prime_five (by decide : 1 < 5) le_rfl a
  have h₇ := upper (by decide : Nat.Prime 7) (by decide : 1 < 7) le_rfl b
  norm_num only [Nat.reduceSub] at h₅ h₇
  constructor
  · apply ratio_cap (C := 36) p₀ bound₁
    nlinarith only [Nat.mul_le_mul h₅ h₇]
  by_cases one : b = 1
  · have high : 23 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at hp
    have u : 21*(4*sigma 1 (5^a)*sigma 1 (7^b)) ≤ 20*(6*5^a*7^b) := by
      rw [one, pow_one, prime_divisor_sum (by decide : Nat.Prime 7)]
      linarith
    have v := upper_step u hp (by decide : 1 < 23) high c
    norm_num only [Nat.reduceSub, Nat.reduceMul] at v
    exact (ratio_cap (C := 231) q₀ bound₂ (by omega)).trans (by decide)
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6
    (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
    (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 2 ≤ b))) (lo.trans (pow_lower hp.pos hc))
  by_contra! h
  exact absurd ((Nat.mul_le_mul low (Nat.pow_le_pow_left h.le 3)).trans_lt size) (by decide)

lemma product_bound {p q : ℕ}
    (h : 24992*(p+1)*(q+1) < 2*(13125*p*q)) : 1400 ≤ p*q := by
  by_contra! low
  have sm : p+q ≤ 70 := by nlinarith only [h,low]
  have est := Nat.mul_le_mul_right (p+q) sm
  nlinarith only [h, est, four_mul_le_sq_add p q]

/-- A is twice a partial product, B is its sum of divisors. -/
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
      ((decide (X ≤ Y) || (14 % (Nat.gcd X Y) != 0) || next X Y) &&
        powers A B p k next n (i+1))

/-- Check n consecutive indices starting at i. -/
def run (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f (i+n) && run f n i

def progress (k lo hi : ℕ) (f : ℕ → Bool) :=
  run (fun i => f (k*i+1)) (hi/k+1-lo/k) (lo/k)

/-- For an exponent of at least two, the last prime must be
the first integer above B/(A−B). Test the equation modulo its square. -/
def finalSquare (A B : ℕ) : Bool :=
  let s := B/(A-B)+1
  decide (limit ≤ A*s*s) ||
    (((B*(s+1)-2) % (s*s) != 0) && ((B*(s+1)-14) % (s*s) != 0))

def last (A B : ℕ) : Bool :=
  decide (A ≤ B) ||
    (((B-2) % (A-B) != 0) && ((B-14) % (A-B) != 0) && finalSquare A B)

def repeated (A B r : ℕ) : Bool :=
  let X := A*r*r
  let Y := B*(r*r+r+1)
  last X Y && (decide (limit ≤ X*r*r) || powers A B r 1 last 14 3)

/-- At exponent one, any viable r is 1 mod 6. At higher exponents
use the extra factor of r to shorten the interval. -/
def third (q A B : ℕ) : Bool :=
  let lo := max (q+1) (B/(A-B)+1)
  let top := 2*A/(A-B)
  let hi := min top (Nat.sqrt (limit/A))
  let hi' := min top (Nat.sqrt (limit/(A*lo)))
  progress 6 lo hi (fun r => last (A*r) (B*(r+1))) &&
    progress 2 lo hi' (repeated A B)

def pool (m : ℕ) := (List.range' 21 m).filter (fun t => decide (t.Coprime (Nat.factorial 19)))

/-- A row may be checked in several disjoint intervals of this key.
The caps let us select the interval before recovering the computed bounds. -/
def key (p q : ℕ) := 5000*min p 160 + min q 4999

def second (L U p A B : ℕ) : Bool :=
  let hi := 3*A/(A-B)
  decide (hi < 4021) && (pool (hi-20)).all fun q =>
    decide (q ≤ p) || decide (key p q < L) || decide (U ≤ key p q) ||
      powers A B q 2 (third q) 16 1

def first (L U A B : ℕ) : Bool :=
  let hi := 4*A/(A-B)
  decide (hi < 161) && (pool 140).all fun p =>
    decide (hi < p) || decide (5000*p+4999 < L) || decide (U ≤ 5000*p) ||
      powers A B p 3 (second L U p) 16 1

def row (a b L U : ℕ) : Bool :=
  let A := 6*5^a*7^b
  let B := 4*geom 5 a*geom 7 b
  decide (limit ≤ A*21^4) || (14 % (Nat.gcd A B) != 0) || first L U A B

def chain (f : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | L, [] => f L 805000
  | L, U :: us => f L U && chain f U us

def bands (a b : ℕ) : List ℕ :=
  if a = 4 ∧ b = 1 then
    [115212,115307,115430,120000,150000,180000,210000,260000]
  else if a = 4 ∧ b = 4 then
    [185650,185910,186110,190000,210000,220000,250000,300000,355000]
  else if a = 4 ∧ b = 6 then [190000,220000,325000]
  else if a = 6 ∧ b = 1 then [115355,120000,155000,200000,250000]
  else if a = 6 ∧ b = 4 then [185950,190000,215000,270000,355000]
  else if a = 8 ∧ b = 1 then [120000,200000]
  else if a = 8 ∧ b = 4 then [190000,305000]
  else if a = 10 ∧ b = 1 ∨ a = 6 ∧ b = 6 then [200000]
  else []

def complete (a b : ℕ) := chain (row a b) 0 (bands a b)

structure Viable (A B : ℕ) : Prop where
  lt : B < A
  common : Nat.gcd A B ∣ 14

lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geom p e = sigma 1 (p^e) := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, ih, sigma_prime_pow_succ hp]

lemma powers_ok {A B p k n i e : ℕ} {f : ℕ → ℕ → Bool}
    (ok : powers A B p k f n i = true) (hp : p.Prime)
    (lo : i ≤ e) (hi : e < i+n) (size : A*p^e*p^k < limit)
    (v : Viable (A*p^e) (B*sigma 1 (p^e))) : f (A*p^e) (B*sigma 1 (p^e)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [powers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, geom_eq hp] at ok
    rcases ok with big | ⟨tested,rest⟩
    · have bad := Nat.mul_le_mul_right (p^k)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos lo))
      exact False.elim ((not_lt_of_ge (big.trans bad)) size)
    rcases lo.eq_or_lt with rfl | h
    · rcases tested with ((lt|nd)|pass)
      · exact False.elim (v.lt.not_ge lt)
      · exact False.elim (nd (Nat.dvd_iff_mod_eq_zero.mp v.common))
      · exact pass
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

lemma pool_mem {p m : ℕ} (hp : p.Prime) (lo : 21 ≤ p) (hi : p < 21+m) :
    p ∈ pool m := by
  rw [pool, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

lemma chain_ok {L j : ℕ} {xs : List ℕ} {f : ℕ → ℕ → Bool}
    (ok : chain f L xs = true) (lo : L ≤ j) (hi : j < 805000) :
    ∃ a b, a ≤ j ∧ j < b ∧ f a b = true := by
  induction xs generalizing L with
  | nil => exact ⟨L, 805000, lo, hi, ok⟩
  | cons u us ih =>
    rw [chain, Bool.and_eq_true] at ok
    by_cases sm : j < u
    · exact ⟨L,u,lo,sm,ok.1⟩
    · exact ih ok.2 (by omega)

lemma last_ok {A B : ℕ} (h : last A B = true) (lt : B < A) :
    ¬(A-B) ∣ (B-2) ∧ ¬(A-B) ∣ (B-14) ∧ finalSquare A B = true := by
  simp only [last, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  exact and_assoc.mp (h.resolve_left lt.not_ge)

lemma square_ok {A B s : ℕ} (h : finalSquare A B = true)
    (eq : s = B/(A-B)+1) (size : A*s*s < limit) :
    ¬(s*s) ∣ (B*(s+1)-2) ∧ ¬(s*s) ∣ (B*(s+1)-14) := by
  subst s
  simp only [finalSquare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  exact h.resolve_left size.not_ge

lemma sigma_lower {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p+1)*p^e ≤ p*sigma 1 (p^e) := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one, prime_divisor_sum hp, mul_comm]
  | succ e _ ih =>
    rw [sigma_prime_pow_succ hp, pow_succ]
    nlinarith only [Nat.mul_le_mul_right p ih, Nat.zero_le p]

lemma after_pair {A B r e : ℕ} (hr : r.Prime) (he : 0 < e)
    (v : Viable (A*r^e) (B*sigma 1 (r^e))) (lt : B < A) :
    B/(A-B) < r := by
  have z : B*(r+1) < A*r := by
    apply (Nat.mul_lt_mul_right (pow_pos hr.pos e)).mp
    calc
      _ = B*((r+1)*r^e) := by ac_rfl
      _ ≤ B*(r*sigma 1 (r^e)) := Nat.mul_le_mul_left B (sigma_lower hr he)
      _ = B*sigma 1 (r^e)*r := by ac_rfl
      _ < A*r^e*r := Nat.mul_lt_mul_of_pos_right v.lt hr.pos
      _ = _ := by ac_rfl
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt lt)).mpr
  rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
  nlinarith

lemma first_residue {A B r : ℕ} (hr : r.Prime) (lo : 21 ≤ r)
    (dv : 3 ∣ A) (v : Viable (A*r) (B*(r+1))) : r%6 = 1 := by
  have nd : ¬ 3 ∣ r := fun d => by rcases (Nat.dvd_prime hr).mp d with h | h <;> omega
  have nd' : ¬ 3 ∣ (r+1) := by
    intro h
    have bad := (Nat.dvd_gcd (dvd_mul_of_dvd_left dv r)
      (dvd_mul_of_dvd_right h B)).trans v.common
    exact absurd bad (by decide)
  have h₂ := Nat.mod_mod_of_dvd r (by decide : 2 ∣ 6)
  have h₃ := Nat.mod_mod_of_dvd r (by decide : 3 ∣ 6)
  rw [Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))] at h₂
  have u : r%3 = 1 := by omega
  rw [u] at h₃
  have small := Nat.mod_lt r (by decide : 0 < 6)
  exact (show ∀ i : Fin 6, i.val%2 = 1 → i.val%3 = 1 → i.val = 1 by decide) ⟨_,small⟩ h₂ h₃

lemma square_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = p*p+p+1 := by
  rw [show 2 = (1:ℕ)+1 by decide, sigma_prime_pow_succ hp, pow_one, prime_divisor_sum hp]
  ring

lemma repeat_ok {A B r e : ℕ} (hr : r.Prime) (chk : repeated A B r = true)
    (le : 2 ≤ e) (ue : e < 17) (size : A*r^e*r < limit)
    (v : Viable (A*r^e) (B*sigma 1 (r^e))) :
    last (A*r^e) (B*sigma 1 (r^e)) = true := by
  simp only [repeated, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at chk
  rcases le.eq_or_lt with rfl | h
  · rw [square_sigma hr, sq, ← mul_assoc A r r]
    exact chk.1
  rcases chk.2 with bad | test
  · have big := Nat.mul_le_mul_right r (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hr.pos
      (by omega : 3 ≤ e)))
    simp only [pow_succ, pow_zero, one_mul, ← mul_assoc] at big
    exact False.elim ((size.not_ge) (bad.trans big))
  exact powers_ok test hr h ue (by simpa only [pow_one] using size) v

lemma third_ok {q A B r e : ℕ} (hr : r.Prime) (chk : third q A B = true)
    (lo : 21 ≤ q) (qr : q < r) (he : 0 < e) (ue : e < 17)
    (size : A*r^e*r < limit) (gate : r ≤ 2*A/(A-B))
    (dv : 3 ∣ A) (lt : B < A) (v : Viable (A*r^e) (B*sigma 1 (r^e))) :
    last (A*r^e) (B*sigma 1 (r^e)) = true := by
  let L := max (q+1) (B/(A-B)+1)
  have le : L ≤ r := max_le qr (after_pair hr he v lt)
  simp only [third, Bool.and_eq_true] at chk
  by_cases one : e = 1
  · rw [one, pow_one, prime_divisor_sum hr] at v ⊢
    have hi : r ≤ Nat.sqrt (limit/A) := by
      rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < A)]
      rw [one, pow_one] at size
      rw [show r*r*A = A*r*r by ac_rfl]
      exact size.le
    exact progress_ok (f := fun t => last (A*t) (B*(t+1))) (t := r) chk.1
      (first_residue hr (by omega) dv v) le (le_min gate hi)
  have e2 : 2 ≤ e := by omega
  have hi : r ≤ Nat.sqrt (limit/(A*L)) := by
    have pL : 0 < L := lt_of_lt_of_le (by omega : 0 < q+1) (le_max_left _ _)
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) pL)]
    calc
      _ = A*r^2*L := by rw [sq]; ac_rfl
      _ ≤ A*r^e*r := Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hr.pos e2)) le
      _ ≤ limit := size.le
  have odd : r%2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  exact repeat_ok hr (progress_ok chk.2 odd le (le_min gate hi)) e2 ue size v

def heavy : List (ℕ × ℕ) := [(4, 1), (4, 4), (4, 6), (6, 1), (6, 4), (8, 1), (8, 4), (10, 1), (6, 6), (12, 1), (10, 4), (4, 9), (8, 6), (14, 1), (4, 10)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
lemma remaining : ∀ i : Fin 17, ∀ j : Fin 14,
    (4+i.val,1+j.val) ∈ heavy ∨ complete (4+i.val) (1+j.val) = true := by
  decide +kernel

-- Each block is reduced separately, keeping the memory usage bounded.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000000 in
lemma checked : ∀ x ∈ heavy, complete x.1 x.2 = true := by
  simp only [heavy, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, complete,
    show bands 4 1 = [115212,115307,115430,120000,150000,180000,210000,260000] by rfl,
    show bands 4 4 = [185650,185910,186110,190000,210000,220000,250000,300000,355000] by rfl,
    show bands 4 6 = [190000,220000,325000] by rfl,
    show bands 6 1 = [115355,120000,155000,200000,250000] by rfl,
    show bands 6 4 = [185950,190000,215000,270000,355000] by rfl,
    show bands 8 1 = [120000,200000] by rfl,
    show bands 8 4 = [190000,305000] by rfl,
    show bands 10 1 = [200000] by rfl,
    show bands 6 6 = [200000] by rfl,
    show bands 12 1 = [] by rfl,
    show bands 10 4 = [] by rfl,
    show bands 4 9 = [] by rfl,
    show bands 8 6 = [] by rfl,
    show bands 14 1 = [] by rfl,
    show bands 4 10 = [] by rfl,
    chain, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

lemma rows_checked {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b) (la : a < 21) (lb : b < 15) :
    complete a b = true := by
  have h := remaining ⟨a-4,by omega⟩ ⟨b-1,by omega⟩
  dsimp only at h
  rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] at h
  exact h.elim (checked (a,b)) id

lemma Viable.back {A B x y : ℕ} (h : Viable (A*x) (B*y)) (lt : B < A) :
    Viable A B :=
  ⟨lt, (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) x)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) y)).trans h.common⟩

lemma exp_bound {A t e k : ℕ} (pa : 2 ≤ A) (lo : 21 ≤ t) (size : A*t^e*t^k < limit) :
    e < 17 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 17).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma row_ok {a b p q A B : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (a0 : A = 6*5^a*7^b) (b0 : B = 4*sigma 1 (5^a)*sigma 1 (7^b))
    (size : A*21^4 < limit) (v : Viable A B) :
    ∃ L U, L ≤ key p q ∧ key p q < U ∧ first L U A B = true := by
  have la : a < 21 := by
    by_contra! h
    rw [a0] at size
    have bad := (Nat.mul_le_mul_right (21^4) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0 < 5) h))
      (Nat.pow_le_pow_right (by decide : 0 < 7) hb))).trans_lt size
    exact absurd bad (by decide)
  have lb : b < 15 := by
    by_contra! h
    rw [a0] at size
    have bad := (Nat.mul_le_mul_right (21^4) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
      (Nat.pow_le_pow_right (by decide : 0 < 7) h))).trans_lt size
    exact absurd bad (by decide)
  obtain ⟨L,U,l,u,test⟩ := chain_ok (j := key p q) (rows_checked ha hb la lb)
    (Nat.zero_le _) (by unfold key; omega)
  simp only [row, geom_eq Nat.prime_five, geom_eq (by decide : Nat.Prime 7), ← a0, ← b0,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at test
  refine ⟨L,U,l,u,?_⟩
  rcases test with ((big|nd)|ok)
  · exact False.elim (size.not_ge big)
  · exact False.elim (nd (Nat.dvd_iff_mod_eq_zero.mp v.common))
  · exact ok

lemma first_ok {L U p q A B c : ℕ} (hp : p.Prime) (lo : 21 ≤ p)
    (hc : 0 < c) (pa : 2 ≤ A) (size : A*p^c*p^3 < limit)
    (gate : p ≤ 4*A/(A-B)) (v : Viable (A*p^c) (B*sigma 1 (p^c)))
    (l : L ≤ key p q) (u : key p q < U) (chk : first L U A B = true) :
    second L U p (A*p^c) (B*sigma 1 (p^c)) = true := by
  simp only [first, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at chk
  have hi := gate.trans_lt chk.1
  have pass := chk.2 p (pool_mem hp lo hi)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at pass
  apply powers_ok (i := 1) (n := 16) _ hp hc (exp_bound pa lo size) size v
  unfold key at l u
  rcases pass with (((bad|bad)|bad)|test) <;> first | exact test | omega

lemma second_ok {L U p q A B d : ℕ} (hq : q.Prime) (lo : 21 ≤ q) (pq : p < q)
    (hd : 0 < d) (pa : 2 ≤ A) (size : A*q^d*q^2 < limit)
    (gate : q ≤ 3*A/(A-B)) (v : Viable (A*q^d) (B*sigma 1 (q^d)))
    (l : L ≤ key p q) (u : key p q < U) (chk : second L U p A B = true) :
    third q (A*q^d) (B*sigma 1 (q^d)) = true := by
  simp only [second, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at chk
  have pass := chk.2 q (pool_mem hq lo (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at pass
  apply powers_ok (i := 1) (n := 16) _ hq hd (exp_bound pa lo size) size v
  rcases pass with (((bad|bad)|bad)|test) <;> first | exact test | omega

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma linear_impossible {A B E t : ℕ} (eq : E+A*t = B*(t+1))
    (bad : B < A ∧ ¬ (A-B) ∣ (B-E)) : False := by
  rw [mul_add B, mul_one] at eq
  apply bad.2
  refine ⟨t, ?_⟩
  rw [Nat.sub_mul]
  omega

lemma square_congruence {A B E s f : ℕ} (hs : s.Prime) (hf : 2 ≤ f)
    (eq : E + A*s^f = B*sigma 1 (s^f)) :
    s*s ∣ B*(s+1)-E := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g+1+1 := ⟨f-2, by omega⟩
  rw [sigma_prime_pow_succ hs, sigma_prime_pow_succ hs, pow_succ, pow_succ] at eq
  have iden : E+s*s*(A*s^g) = B*(s+1)+s*s*(B*sigma 1 (s^g)) := by linarith only [eq]
  by_cases low : E ≤ B*(s+1)
  · apply (Nat.dvd_add_left (dvd_mul_right (s*s) (B*sigma 1 (s^g)))).mp
    rw [show B*(s+1)-E+s*s*(B*sigma 1 (s^g)) = s*s*(A*s^g) by omega]
    exact dvd_mul_right _ _
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact dvd_zero _

lemma last_bound {A B s f : ℕ} (hs : s.Prime) (lt : B < A) (ab : A*s^f < B*sigma 1 (s^f)) :
    (A-B)*s < A := by
  have h := (start ab s).remove hs hs.one_lt le_rfl
  simp only [Ratio, zero_add, pow_one, Nat.mul_sub, mul_one] at h
  rw [Nat.sub_mul]
  omega

lemma last_index {A B s : ℕ} (lt : B < A) (h : (A-B)*s < A)
    (defi : B*(s+1) < A*s) : s = B/(A-B)+1 := by
  have l : B/(A-B) < s := by
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt lt)).mpr
    rw [mul_comm, Nat.sub_mul, Nat.lt_sub_iff_add_lt]
    linarith
  have u : s-1 ≤ B/(A-B) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)).mpr
    rw [mul_comm, Nat.mul_sub, mul_one]
    omega
  omega

lemma avoid {A B E s f : ℕ} (hs : s.Prime) (hf : 0 < f)
    (size : A*s^f < limit) (lt : B < A) (top : (A-B)*s < A)
    (defi : 2 ≤ f → B*(s+1) < A*s)
    (eq : E + A*s^f = B*sigma 1 (s^f))
    (ht : Nat.gcd A B ∣ 14 → last A B = true)
    (bad : E = 2 ∨ E = 14) : False := by
  have h := forced_gcd eq
  have chk := last_ok (ht (h.trans (show E ∣ 14 by rcases bad with rfl | rfl <;> decide))) lt
  by_cases one : f = 1
  · rw [one, pow_one, prime_divisor_sum hs] at eq
    rcases bad with rfl | rfl
    · exact linear_impossible eq ⟨lt, chk.1⟩
    · exact linear_impossible eq ⟨lt, chk.2.1⟩
  have he : 2 ≤ f := by omega
  have bound : A*s*s < limit := by
    rw [mul_assoc, ← sq]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs.pos he)).trans_lt size
  have test := square_ok chk.2.2 (last_index lt top (defi he)) bound
  have hit := square_congruence hs he eq
  rcases bad with rfl | rfl
  · exact test.1 hit
  · exact test.2 hit

lemma room_last {P B s : ℕ} (large : 13125 ≤ P) (odd : Odd P) (div : 4 ∣ B)
    (lt : B < 2*P) (top : (2*P-B)*s < 2*P)
    (ht : Nat.gcd (2*P) B ∣ 14 → last (2*P) B = true) :
    20*s+180 ≤ 9*P := by
  obtain ⟨k, hk⟩ := odd
  have big : 6 ≤ 2*P-B := by
    by_contra! bad
    have eq : 2*P-B = 2 := by omega
    have dv := Nat.dvd_sub (Nat.gcd_dvd_left (2*P) B) (Nat.gcd_dvd_right (2*P) B)
    rw [eq] at dv
    have nd := (last_ok (ht (dv.trans (by decide))) lt).1
    rw [eq] at nd
    omega
  have h := (Nat.mul_le_mul_right s big).trans_lt top
  omega

lemma peel {A p t k e : ℕ} (hp : 0 < p) (he : 0 < e) (lo : t ≤ p)
    (lt : A*p^e*t^k < limit) : A*t^(k+1) < limit := by
  rw [pow_succ', ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (lo.trans (pow_lower hp he)))).trans_lt lt

set_option maxHeartbeats 3000000 in
lemma via_prefix {A B a b p q r s c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (a0 : A = 6*5^a*7^b) (b0 : B = 4*sigma 1 (5^a)*sigma 1 (7^b))
    (size : A*p^c*q^d*r^e*s^f < limit)
    (ab : A*p^c*q^d*r^e*s^f < B*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e)*sigma 1 (s^f))
    (h₀ : B < A) (h₁ : B*sigma 1 (p^c) < A*p^c)
    (h₂ : B*sigma 1 (p^c)*sigma 1 (q^d) < A*p^c*q^d)
    (h₃ : B*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e) < A*p^c*q^d*r^e) :
    p ≤ 144 ∧ q ≤ 100000 ∧
    (Nat.gcd (A*p^c*q^d*r^e) (B*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e)) ∣ 14 →
      last (A*p^c*q^d*r^e) (B*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e)) = true) := by
  have r₀ {t : ℕ} (pos : 1 < t) (small : t ≤ r) :
      Ratio (A*p^c*q^d) (B*sigma 1 (p^c)*sigma 1 (q^d)) t 2 :=
    ((start ab t).remove hs pos (small.trans rs.le)).remove hr pos small
  have q₀ {t : ℕ} (pos : 1 < t) (small : t ≤ q) :
      Ratio (A*p^c) (B*sigma 1 (p^c)) t 3 :=
    (r₀ pos (small.trans qr.le)).remove hq pos small
  have gp := ((q₀ hp.one_lt pq.le).remove hp hp.one_lt le_rfl).bound h₀ hp.one_lt
  have gq := (q₀ hq.one_lt le_rfl).bound h₁ hq.one_lt
  have gr := (r₀ hr.one_lt le_rfl).bound h₂ hr.one_lt
  have sr {t : ℕ} (small : t ≤ r) : A*p^c*q^d*r^e*t < limit :=
    (Nat.mul_le_mul_left _ ((small.trans rs.le).trans (pow_lower hs.pos hf))).trans_lt size
  have sq' {t : ℕ} (small : t ≤ q) : A*p^c*q^d*t^2 < limit :=
    peel (k := 1) hr.pos he (small.trans qr.le)
      (by simpa only [pow_one] using sr (small.trans qr.le))
  have sp {t : ℕ} (small : t ≤ p) : A*p^c*t^3 < limit :=
    peel (k := 2) hq.pos hd (small.trans pq.le) (sq' (small.trans pq.le))
  have base : A*21^4 < limit := peel (k := 3) hp.pos hc lo (sp lo)
  have s3 : A*p^c*q^3 < limit := peel (k := 2) hq.pos hd le_rfl (sq' le_rfl)
  have early : p ≤ 144 ∧ q ≤ 100000 := by
    rw [a0,b0] at h₀ h₁ gp gq
    rw [a0] at s3
    exact early_bounds hp lo ha hb hc h₀ h₁ gp gq s3
  refine ⟨early.1, early.2, ?_⟩
  intro dvd
  have v₃ : Viable (A*p^c*q^d*r^e) (B*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e)) := ⟨h₃,dvd⟩
  have v₂ := v₃.back h₂
  have v₁ := v₂.back h₁
  have v₀ := v₁.back h₀
  have pa : 2 ≤ A := by
    rw [a0]
    exact le_trans (by decide : 2 ≤ 6) ((Nat.le_mul_of_pos_right 6 (by positivity : 0 < 5^a)).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 7^b)))
  have pp := pa.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos c))
  have qp := pp.trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos d))
  obtain ⟨L,U,l,u,test⟩ := row_ok (p := p) (q := q) ha hb a0 b0 base v₀
  have b₁ := first_ok hp lo hc pa (sp le_rfl) gp v₁ l u test
  have b₂ := second_ok hq (by omega) pq hd pp (sq' le_rfl) gq v₂ l u b₁
  have dv : 3 ∣ A*p^c*q^d := by
    rw [a0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _) _) _) _
  have ue := exp_bound (k := 1) (e := e) (t := r) qp (by omega)
    (by simpa only [pow_one] using sr le_rfl)
  exact third_ok hr b₂ (by omega) qr he ue (sr le_rfl) gr dv h₂ v₃

lemma base_formula (a b : ℕ) :
    sigma 1 (3*5^a*7^b) = 4*sigma 1 (5^a)*sigma 1 (7^b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 3 7).mul_left ((by decide : Nat.Coprime 5 7).pow_left a)).pow_right b),
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right a),
    prime_divisor_sum Nat.prime_three]

lemma base_sigma : sigma 1 13125 = 24992 := by
  rw [show (13125:ℕ) = 3*5^4*7^1 by decide, base_formula,
    sigma_one_apply_prime_pow Nat.prime_five,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
  decide

lemma front {M p q r s c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (w : Wide M) (cp : p.Coprime M) (cq : q.Coprime (M*p^c))
    (cr : r.Coprime (M*p^c*q^d)) (up : p ≤ 144) (uq : q ≤ 100000)
    (size : M*p^c*q^d*r^e*s^f < 10^21)
    (defi : ∀ x ∈ (M*p^c*q^d*r^e*s^f).properDivisors, x.Deficient) :
    Wide (M*p^c*q^d*r^e) := by
  have low := Nat.le_of_dvd w.pos w.dv
  have one : 13125*p ∣ M*p^c := Nat.mul_dvd_mul w.dv (pow_dvd hc)
  have two : 13125*p*q ∣ M*p^c*q^d := Nat.mul_dvd_mul one (pow_dvd hd)
  have w₁ := w.add hp cp (by omega) c
  have l₁ := Nat.le_of_dvd w₁.pos one
  have w₂ := w₁.add hq cq (by omega) d
  have l₂ := Nat.le_of_dvd w₂.pos two
  have pr : r ≤ r^e := pow_lower hr.pos he
  have ps : r ≤ s^f := rs.le.trans (pow_lower hs.pos hf)
  have lower : 1400 ≤ p*q := by
    have dv := (two.trans (dvd_mul_right _ (r^e))).trans (dvd_mul_right _ (s^f))
    have small := Nat.mul_lt_mul_of_pos_left (hr.one_lt.trans_le pr) w₂.pos
    rw [mul_one] at small
    have h := deficient_part defi dv ((l₂.trans_lt small).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _)))
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.of_dvd_right one).symm,
      isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right w.dv).symm,
      base_sigma, prime_divisor_sum hp, prime_divisor_sum hq] at h
    exact product_bound h
  have low₂ : 13125*1400 ≤ M*p^c*q^d := by
    rw [mul_assoc 13125] at l₂
    exact (Nat.mul_le_mul_left _ lower).trans l₂
  have ur : r < 8000000 := by
    by_contra! bad
    have h := (Nat.mul_le_mul (Nat.mul_le_mul low₂ (bad.trans pr)) (bad.trans ps)).trans_lt size
    exact absurd h (by decide)
  exact w₂.add hr cr (by omega) e

lemma finish {P s f : ℕ} (hs : s.Prime) (lo : 21 ≤ s) (hf : 0 < f) (co : s.Coprime P)
    (w : Wide P) (odd : Odd P) (div : 4 ∣ sigma 1 P)
    (size : P*s^f < 10^21) (hw : (P*s^f).Weird)
    (hdef : ∀ x ∈ (P*s^f).properDivisors, x.Deficient)
    (ab : 2*(P*s^f) < sigma 1 (P*s^f)) (lt : sigma 1 P < 2*P)
    (ht : Nat.gcd (2*P) (sigma 1 P) ∣ 14 → last (2*P) (sigma 1 P) = true) : False := by
  have sig : sigma 1 (P*s^f) = sigma 1 P * sigma 1 (s^f) :=
    isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right f)
  have ab' := ab
  rw [sig, ← mul_assoc] at ab'
  have top := last_bound hs lt ab'
  have room := room_last (Nat.le_of_dvd w.pos w.dv) odd div lt top ht
  have ws := w.add hs co room f
  have de : 2 ≤ f → sigma 1 P*(s+1) < 2*P*s := by
    intro two
    have sl : s < s^f := by
      have gt := Nat.mul_lt_mul_of_pos_right hs.one_lt hs.pos
      rw [one_mul, ← sq] at gt
      exact gt.trans_le (Nat.pow_le_pow_right hs.pos two)
    have h := deficient_part hdef (Nat.mul_dvd_mul_left P (pow_dvd hf)) (Nat.mul_lt_mul_of_pos_left sl w.pos)
    rw [isMultiplicative_sigma.map_mul_of_coprime co.symm, prime_divisor_sum hs, ← mul_assoc] at h
    exact h
  let E := sigma 1 (P*s^f) - 2*(P*s^f)
  have bound : E < 2*P := excess_bound rfl hs w.pos hf co ab hdef
  have eq : E+2*(P*s^f) = sigma 1 (P*s^f) := Nat.sub_add_cancel ab.le
  have eq' := eq
  rw [sig, ← mul_assoc] at eq'
  have cut : 2*P*s^f < limit := by rw [mul_assoc, limit]; omega
  have no := avoid hs hf cut lt top de eq' ht
  have big : 3*P ≤ P*s^f := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((by omega : 3 ≤ s).trans (pow_lower hs.pos hf))
  apply hw.2
  by_cases small : E < 18
  · have even : 2 ∣ E := by
      have hv := dvd_mul_of_dvd_left div (sigma 1 (s^f))
      rw [mul_assoc 2 P] at eq'
      omega
    exact omit_excess ws.pos ws.dv (by omega) eq
      (seed_low small even (fun h => no (.inl h)) (fun h => no (.inr h)))
  obtain ⟨U,width,cover⟩ := ws.cv
  exact omit_excess ws.pos (dvd_refl _) (by omega) eq (cover E (by omega) (by omega))

lemma shorter {X p e : ℕ} (px : 0 < X) (hp : p.Prime) (he : 0 < e)
    (h : ∀ x ∈ (X*p^e).properDivisors, x.Deficient) :
    sigma 1 X < 2*X ∧ ∀ x ∈ X.properDivisors, x.Deficient := by
  have small := Nat.mul_lt_mul_of_pos_left (hp.one_lt.trans_le (pow_lower hp.pos he)) px
  rw [mul_one] at small
  refine ⟨deficient_part h (dvd_mul_right _ _) small, ?_⟩
  intro x hx
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
  exact h x (Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _), lt.trans small⟩)

lemma coprime {p a b : ℕ} (hp : p.Prime) (lo : 21 ≤ p) :
    p.Coprime (3*5^a*7^b) :=
  (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).mul_right
    (((Nat.coprime_primes hp Nat.prime_five).mpr (by omega)).pow_right a)).mul_right
      (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right b)

set_option maxHeartbeats 3000000 in
lemma four {p q r s a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ha : 4 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3*5^a*7^b*p^c*q^d*r^e*s^f < 10^21)
    (hw : (3*5^a*7^b*p^c*q^d*r^e*s^f).Weird)
    (defi : ∀ x ∈ (3*5^a*7^b*p^c*q^d*r^e*s^f).properDivisors, x.Deficient) : False := by
  let M := 3*5^a*7^b
  let P := M*p^c*q^d*r^e
  have w : Wide M := base_wide ha hb
  have cp : p.Coprime M := coprime hp lo
  have cq : q.Coprime (M*p^c) :=
    (coprime hq (by omega)).mul_right (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right c)
  have cr : r.Coprime (M*p^c*q^d) :=
    ((coprime hr (by omega)).mul_right (((Nat.coprime_primes hr hp).mpr
      (by omega)).pow_right c)).mul_right (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right d)
  have cs : s.Coprime P :=
    (((coprime hs (by omega)).mul_right (((Nat.coprime_primes hs hp).mpr
      (by omega)).pow_right c)).mul_right (((Nat.coprime_primes hs hq).mpr
        (by omega)).pow_right d)).mul_right (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right e)
  have sm₁ : sigma 1 (M*p^c) = sigma 1 M*sigma 1 (p^c) :=
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right c)
  have sm₂ : sigma 1 (M*p^c*q^d) = sigma 1 M*sigma 1 (p^c)*sigma 1 (q^d) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right d), sm₁]
  have sm₃ : sigma 1 P = sigma 1 M*sigma 1 (p^c)*sigma 1 (q^d)*sigma 1 (r^e) := by
    unfold P
    rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right e), sm₂]
  have ab : 2*(P*s^f) < sigma 1 (P*s^f) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hc' : (P*s^f).Abundant := hw.1
    unfold Nat.Abundant at hc'
    omega
  have p₁ := Nat.mul_pos w.pos (pow_pos hp.pos c)
  have p₂ := Nat.mul_pos p₁ (pow_pos hq.pos d)
  have p₃ : 0 < P := Nat.mul_pos p₂ (pow_pos hr.pos e)
  obtain ⟨h₃, d₃⟩ := shorter p₃ hs hf defi
  obtain ⟨h₂, d₂⟩ := shorter p₂ hr he d₃
  obtain ⟨z₁, d₁⟩ := shorter p₁ hq hd d₂
  have h₀ := (shorter w.pos hp hc d₁).1
  have z₂ := h₂
  have z₃ := h₃
  have ab' := ab
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right f), sm₃] at ab'
  rw [sm₁] at z₁
  rw [sm₂] at z₂
  rw [sm₃] at z₃
  have normP : 2*P = 2*M*p^c*q^d*r^e := by unfold P; ring
  rw [← mul_assoc, normP] at ab'
  rw [normP] at z₃
  rw [← mul_assoc, ← mul_assoc] at z₂
  rw [← mul_assoc] at z₁
  have cut : 2*M*p^c*q^d*r^e*s^f < limit := by
    rw [← normP, mul_assoc, limit]
    exact Nat.mul_lt_mul_of_pos_left size (by decide)
  obtain ⟨up,uq,test⟩ := via_prefix hp hq hr hs lo pq qr rs ha hb hc hd he hf
    (by unfold M; ring) (base_formula a b) cut ab' h₀ z₁ z₂ z₃
  have w' : Wide P := front hp hq hr hs lo pq qr rs hc hd he hf w cp cq cr up uq size defi
  have om : Odd M := ((by decide : Odd (3:ℕ)).mul
    ((by decide : Odd (5:ℕ)).pow (n := a))).mul ((by decide : Odd (7:ℕ)).pow (n := b))
  have odd : Odd P := ((om.mul ((hp.odd_of_ne_two (by omega)).pow (n := c))).mul
    ((hq.odd_of_ne_two (by omega)).pow (n := d))).mul ((hr.odd_of_ne_two (by omega)).pow (n := e))
  have div : 4 ∣ sigma 1 P := by
    rw [sm₃, show sigma 1 M = _ from base_formula a b]
    simp only [mul_assoc]
    exact dvd_mul_right _ _
  apply finish hs (by omega) hf cs w' odd div size hw defi ab h₃
  rw [normP, sm₃]
  exact test

end Seven13125

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hxs1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, a⟩, x₂, ha, hxs2, rfl⟩ := List.forall₂_cons_left_iff.mp hxs1
  obtain ⟨⟨w, b⟩, x₃, hb, hxs3, rfl⟩ := List.forall₂_cons_left_iff.mp hxs2
  obtain rfl := List.forall₂_nil_left_iff.mp hxs3
  obtain ⟨⟨p, c⟩, ⟨q, d⟩, ⟨r, e⟩, ⟨s, f⟩, rfl⟩ := List.length_eq_four.mp len
  dsimp only at hi ha hb
  obtain ⟨_, rfl, _, ei⟩ := hi
  obtain ⟨_, rfl, posa, _⟩ := ha
  obtain ⟨_, rfl, posb, _⟩ := hb
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, hc, pq, _, hq, _, hd, qr, _, hr, _, he, rs, _, hs, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← ei rfl, pow_one, ← mul_assoc]
  exact Seven13125.four hp hq hr hs lo (by omega) (by omega) (by omega) posa posb hc hd he hf
