import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, false), (11, 1, false), (13, 1, false)] 25 6 (10 ^ 21)

/-
A finite case of Fang, arXiv 2207.12906, Theorem 1.1. Suppose the
first prime powers are 3^i·11^j·13^k with i ≥ 2, followed by six
more from 25 onwards. The divisor sum of the initial product is
at most 429/240 of the product. Abundance then bounds the next
prime p by 56. On each of the seven possible values, divisors of
1287p represent the entire interval [92,910p]. Residue classes
lift this through higher powers and a rounded quotient gives each
new prime power. For the last prime we use the size limit or the
fact that both the previous product and its divisor sum have
a factor of 39.

Representing E = σ(n)−2n gives a representation of n by complement.
To exclude the remaining small gaps, write A = 2P, B = σ(P) and
M = n/P for successive prefixes P. Then B divides E+A·M. For a
multiplier z, check that the residue of zE modulo B is positive
and remains below B after adding (zA mod B)·⌊2·10^21/A⌋.
The Euclidean calculation only proposes z. Abundance and size
bound the next prime and powers in the finite search.
-/

namespace Nine1287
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

def core : List ℕ := [1,3,9,11,13,33,39,99,117,143,429,1287]
def seed (p : ℕ) : List ℕ := core ++ core.dropLast.map (p*·)
def choices : List ℕ := [29,31,37,41,43,47,53]
def gaps : List ℕ := [2,5,6,7,8,18,19,29,30,31,32,35,38,41,68,71,74,77,78,79,91]

lemma seed_checks : ∀ p ∈ choices, (seed p).Nodup ∧ (∀ x ∈ seed p, x ∣ 1287*p) ∧
    bitIntervalOk (seed p) 92 (910*p) = true ∧
    ∀ i : Fin 92, i.val ∉ gaps → (subsetBits (seed p)).testBit i.val = true := by
  decide +kernel

lemma seed_cover {p : ℕ} (hp : 29 ≤ p) (mem : p ∈ choices) :
    Covered (Nat.divisors (1287*p)) 92 (910*p) := by
  obtain ⟨nd,dv,hit,_⟩ := seed_checks p mem
  have c := cover_of_bitIntervalOk nd hit
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by omega) dv), he⟩

lemma seed_near : Near 1287 92 4 := by
  intro m x pm dv low
  have z : ∀ i : Fin 92, ∃ j : Fin 92, j.val ≤ i.val ∧ i.val ≤ j.val+4 ∧
      (subsetBits core).testBit j.val = true := by decide +kernel
  obtain ⟨y,yx,xy,hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := core) (by decide +kernel) hy
  have vd : ∀ i ∈ core, i ∣ 1287 := by decide +kernel
  exact ⟨t, ht.trans (sub_seed pm fun i hi => (vd i hi).trans dv), he ▸ yx, he ▸ xy⟩

lemma seed_low {p x : ℕ} (hp : 29 ≤ p) (mem : p ∈ choices) (low : x < 92) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors (1287*p), ∑ i ∈ t, i = x := by
  obtain ⟨nd,dv,_,hit⟩ := seed_checks p mem
  obtain ⟨t, ht, he⟩ := testBit_subsetBits nd (hit ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by omega) dv), he⟩

structure Wide (b m : ℕ) : Prop where
  pos : 0 < m
  lo : 29 ≤ b
  dv : 1287*b ∣ m
  cv : ∃ U, 70*m ≤ 100*U ∧ Covered m.divisors 92 U

lemma initial {p : ℕ} (lo : 29 ≤ p) (mem : p ∈ choices) : Wide p (1287*p) :=
  ⟨by omega, lo, dvd_refl _, 910*p, by omega, seed_cover lo mem⟩

lemma Wide.add {b m p : ℕ} (w : Wide b m) (hp : p.Prime) (co : p.Coprime m)
    (room : 500*p+9200 ≤ 70*m) (e : ℕ) : Wide b (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.lo, w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos ((dvd_mul_right _ _).trans w.dv) hp co (by omega) hs e⟩
/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 1287 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {b m p : ℕ} (w : Wide b m) (hp : 0 < p) (pl : p ≤ 56)
    {ds : List ℕ} (ok : smallTest p ds) : Wide b (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  have ml := Nat.le_of_dvd w.pos w.dv
  have bl := w.lo
  refine ⟨pos, w.lo, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ U
  · exact widen pos (dvd_mul_right m p) hs x lo low
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 108 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 92 ≤ y := by unfold y; omega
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
  · exact fun d h => (ok.2.1 d h).1.trans ((dvd_mul_right 1287 b).trans dv)
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm p]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (jt hu)).1 p, pos.ne'⟩
  · rw [sum_union dj, sum_image (mul_right_injective₀ hp.ne').injOn, es, ← mul_sum, et, ey]

lemma base_wide {i j k p a : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (lo : 29 ≤ p) (mem : p ∈ choices) (ha : 1 ≤ a) :
    Wide p (3^i*11^j*13^k*p^a) := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [pow_one]
    induction k, hk using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base =>
        induction i, hi using Nat.le_induction with
        | base => exact initial lo mem
        | succ i _ ih =>
          rw [pow_succ, mul_right_comm _ 3 (11^1), mul_right_comm _ 3 (13^1),
            mul_right_comm _ 3 p]
          exact ih.lift (by decide) (by decide) (ds := [1,11]) (by decide +kernel)
      | succ j _ ih =>
        rw [pow_succ 11, ← mul_assoc, mul_right_comm _ 11 (13^1), mul_right_comm _ 11 p]
        exact ih.lift (by decide) (by decide) (ds := [1,3,9,13,39,117]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 13, ← mul_assoc, mul_right_comm _ 13 p]
      exact ih.lift (by decide) (by decide) (ds := [1,3,9,11,33,99]) (by decide +kernel)
  | succ a _ ih =>
    rw [pow_succ p, ← mul_assoc]
    have h : ∀ q ∈ choices, q ≤ 56 ∧ smallTest q [1,3,9,11,13,33,39,99] := by
      decide +kernel
    exact ih.lift (by omega) (h p mem).1 (h p mem).2

lemma base_formula (i j k : ℕ) :
    sigma 1 (3^i*11^j*13^k) = sigma 1 (3^i)*sigma 1 (11^j)*sigma 1 (13^k) := by
  have a := ((by decide : Nat.Coprime 3 11).pow_left i).pow_right j
  have b : Nat.Coprime (3^i*11^j) 13 :=
    ((by decide : Nat.Coprime 3 13).pow_left i).mul_left ((by decide : Nat.Coprime 11 13).pow_left j)
  rw [isMultiplicative_sigma.map_mul_of_coprime (b.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime a]

lemma coprime {p i j k : ℕ} (hp : p.Prime) (lo : 29 ≤ p) :
    p.Coprime (3^i*11^j*13^k) :=
  ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right j)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 13)).mpr (by omega)).pow_right k)

structure Factors (m p q r s t u a b c d e : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)
  ct : t.Coprime (m*p^a*q^b*r^c*s^d)
  cu : u.Coprime (m*p^a*q^b*r^c*s^d*t^e)

lemma factors {i j k p q r s t u a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u) :
    Factors (3^i*11^j*13^k) p q r s t u a b c d e := by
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

lemma first_cap {i j k p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ab : 2*(3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f) <
      sigma 1 (3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f)) : p ∈ choices := by
  let m := 3^i*11^j*13^k
  have g : Factors m p q r s t u a b c d e := factors hp hq hr hs ht hu lo pq qr rs st tu
  change 2*(m*p^a*q^b*r^c*s^d*t^e*u^f) < sigma 1 (m*p^a*q^b*r^c*s^d*t^e*u^f) at ab
  rw [formula g] at ab
  simp only [← mul_assoc] at ab
  have r5 := (start ab p).remove hu hp.one_lt (by omega)
  have r4 := r5.remove ht hp.one_lt (by omega)
  have r3 := r4.remove hs hp.one_lt (by omega)
  have r2 := r3.remove hr hp.one_lt (by omega)
  have r1 := r2.remove hq hp.one_lt (by omega)
  have h : Ratio (2*m) (sigma 1 m) p 6 := r1.remove hp hp.one_lt le_rfl
  have bd : 240*sigma 1 m ≤ 429*m := by
    have h3 := upper Nat.prime_three (by decide : 1 < 3) le_rfl i
    have h11 := upper (by decide : Nat.Prime 11) (by decide : 1 < 11) le_rfl j
    have h13 := upper (by decide : Nat.Prime 13) (by decide : 1 < 13) le_rfl k
    unfold m
    rw [base_formula]
    convert Nat.mul_le_mul (Nat.mul_le_mul h3 h11) h13 using 1 <;> norm_num <;> ring
  have pm : 0 < m := by unfold m; positivity
  have lt : sigma 1 m < 2*m := by omega
  have top := h.bound lt hp.one_lt
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)] at top
  have ub : p < 57 := by
    by_contra! high
    have bot := Nat.mul_le_mul_right (2*m-sigma 1 m) high
    omega
  have pool : ∀ v : Fin 57, v.val.Prime → 29 ≤ v.val → v.val ∈ choices := by decide +kernel
  exact pool ⟨p,ub⟩ hp lo

/-- For a small initial product the common divisor forces a large deficit. -/
def margin (m : ℕ) : Prop :=
  ∃ z : ℕ, 39 ≤ z ∧ z ∣ m ∧ z ∣ sigma 1 m

lemma margin.mul {m p : ℕ} (h : margin m) (co : p.Coprime m) (a : ℕ) :
    margin (m*p^a) := by
  obtain ⟨z,l,d,f⟩ := h
  refine ⟨z,l,dvd_mul_of_dvd_left d _,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right a)]
  exact dvd_mul_of_dvd_left f _

lemma alternative {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    3861 ≤ 3^i*11^j*13^k ∨ margin (3^i*11^j*13^k) := by
  have c := Nat.pow_le_pow_right (by decide : 0 < 13) hk
  rcases hi.eq_or_lt with rfl|hi
  · rcases hj.eq_or_lt with rfl|hj
    · have dv : 39 ∣ 3^2*11^1*13^k := Nat.mul_dvd_mul (by decide : 3 ∣ 3^2*11^1) (pow_dvd hk)
      refine .inr ⟨39,le_rfl,dv,?_⟩
      rw [base_formula, sigma_prime_pow_succ Nat.prime_three 1, pow_one, pow_one,
        prime_divisor_sum Nat.prime_three, prime_divisor_sum (by decide : Nat.Prime 11)]
      exact dvd_mul_of_dvd_left (by decide : 39 ∣ (3*(3+1)+1)*(11+1)) _
    have b := Nat.pow_le_pow_right (by decide : 0 < 11) (show 2 ≤ j by omega)
    exact .inl (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (3^2) b) c))
  have a := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ i by omega)
  have b := Nat.pow_le_pow_right (by decide : 0 < 11) hj
  exact .inl (Nat.mul_le_mul (Nat.mul_le_mul a b) c)

lemma finish_width {b T t e : ℕ} (w : Wide b T) (ht : t.Prime) (he : 0 < e)
    (co : t.Coprime T) (alt : 90000000000 ≤ T ∨ margin T)
    (size : T*t^e < 10^21) (ab : 2*(T*t^e) < sigma 1 (T*t^e))
    (defi : ∀ x ∈ (T*t^e).properDivisors, x.Deficient) :
    Wide b (T*t^e) := by
  apply w.add ht co
  rcases alt with big|small
  · have h := (Nat.mul_le_mul big (pow_lower ht.pos he)).trans_lt size
    omega
  obtain ⟨z,hz,zt,zs⟩ := small
  have big := Nat.le_of_dvd w.pos w.dv
  have low := w.lo
  have gt : T < T*t^e := by
    simpa using Nat.mul_lt_mul_of_pos_left (ht.one_lt.trans_le (pow_lower ht.pos he)) w.pos
  have deficit := deficient_part defi (dvd_mul_right _ _) gt
  have dz := Nat.le_of_dvd (Nat.sub_pos_of_lt deficit) (Nat.dvd_sub
    (dvd_mul_of_dvd_right zt 2) zs)
  rw [← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right e)] at ab
  have h := ((start ab t).remove ht ht.one_lt le_rfl).bound deficit ht.one_lt
  have m := Nat.mul_le_mul_left t (hz.trans dz)
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt deficit)] at h
  omega

lemma front {m p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (w : Wide p (m*p^a)) (g : Factors m p q r s t u a b c d e)
    (size : m*p^a*q^b*r^c*s^d*t^e*u^f < 10^21) (alt : 3861 ≤ m ∨ margin m)
    (ab : 2*(m*p^a*q^b*r^c*s^d*t^e*u^f) < sigma 1 (m*p^a*q^b*r^c*s^d*t^e*u^f))
    (defi : ∀ x ∈ (m*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, x.Deficient) : Wide p (m*p^a*q^b*r^c*s^d*t^e*u^f) := by
  have lm : 37323 ≤ m*p^a := by
    have h := Nat.le_of_dvd w.pos w.dv
    omega
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have bu := pow_lower hu.pos hf
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bq)) (br)) (bs)) (bt)) (bu)).trans_lt size
  have uq : q < 2100 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (37323:ℕ)) (show 2100 ≤ q by omega)) (show 2100 ≤ r by omega)) (show 2100 ≤ s by omega)) (show 2100 ≤ t by omega)) (show 2100 ≤ u by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 6100 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (37323:ℕ)) (show 30 ≤ q by omega)) (show 6100 ≤ r by omega)) (show 6100 ≤ s by omega)) (show 6100 ≤ t by omega)) (show 6100 ≤ u by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have us : s < 38000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (37323:ℕ)) (show 30 ≤ q by omega)) (show 30 ≤ r by omega)) (show 38000 ≤ s by omega)) (show 38000 ≤ t by omega)) (show 38000 ≤ u by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ut : t < 1500000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (37323:ℕ)) (show 30 ≤ q by omega)) (show 30 ≤ r by omega)) (show 30 ≤ s by omega)) (show 1500000 ≤ t by omega)) (show 1500000 ≤ u by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wq := w.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lm (le_trans (by omega : 30 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 30 ≤ r) br)
  have ws := wr.add hs g.cs (by omega) d
  have ls := Nat.mul_le_mul lr (le_trans (by omega : 30 ≤ s) bs)
  have wt := ws.add ht g.ct (by omega) e

  refine finish_width wt hu hf g.cu ?_ size ab defi
  rcases alt with big|sm
  · have h1 := Nat.mul_le_mul big (lo.trans bp)
    have h2 := Nat.mul_le_mul h1 (le_trans (by omega : 30 ≤ q) bq)
    have h3 := Nat.mul_le_mul h2 (le_trans (by omega : 30 ≤ r) br)
    have h4 := Nat.mul_le_mul h3 (le_trans (by omega : 30 ≤ s) bs)
    have h5 := Nat.mul_le_mul h4 (le_trans (by omega : 30 ≤ t) bt)
    exact .inl (le_trans (by decide) h5)
  · exact .inr (((((sm.mul g.cp a).mul g.cq b).mul g.cr c).mul g.cs d).mul g.ct e)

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
  gaps.all fun E => decide (¬ Nat.gcd A B ∣ E ∨ residue A B E)

/-- With k+2 prime bases left, there are two upper bounds on
the next prime, from abundancy and the product limit. -/
def top (k L A B : ℕ) := min ((k+2)*A/(A-B)) (Nat.sqrt (limit/A/L^k))

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B
  | k+1, L, A, B =>
    blocked A B || progress 2 L (top k L A B) fun p =>
      (Nat.gcd p (Nat.factorial 28) != 1) ||
        powers A B p (k+1) (search k (p+1)) 16 1

def beginRow (i j k : ℕ) : Bool :=
  let A := 2*(3^i*11^j*13^k)
  let B := geom 3 i*geom 11 j*geom 13 k
  decide (limit ≤ A*29^6) || decide (A ≤ B) || search 5 29 A B

def row (i j : ℕ) : Prop :=
  ∀ k ∈ List.range' 1 9, beginRow i j k = true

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

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 29 ≤ t) (size : A*t^e*t^k < limit) :
    e < 17 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 17).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma peel {A p t k e : ℕ} (hp : 0 < p) (he : 0 < e) (lo : t ≤ p)
    (lt : A*p^e*t^k < limit) : A*t^(k+1) < limit := by
  rw [pow_succ', ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (lo.trans (pow_lower hp he)))).trans_lt lt

structure Prefix (A B E : ℕ) : Prop where
  pos : 0 < A
  lt : B < A
  rem : ∃ M N : ℕ, A*M < limit ∧ E+A*M = B*N

lemma Prefix.back {A B E x y : ℕ} (h : Prefix (A*x) (B*y) E) (lt : B < A) :
    Prefix A B E := by
  obtain ⟨M,N,small,eq⟩ := h.rem
  refine ⟨by omega, lt, x*M, y*N, ?_, ?_⟩
  · rwa [← mul_assoc]
  · rwa [← mul_assoc, ← mul_assoc]

lemma Prefix.open_branch {A B E : ℕ} (h : Prefix A B E) (bad : E ∈ gaps)
    (chk : blocked A B = true) : False := by
  obtain ⟨M,N,small,eq⟩ := h.rem
  have dv := forced_gcd eq
  have hit : B ∣ E+A*M := ⟨N,eq⟩
  rw [blocked, List.all_eq_true] at chk
  have pass := of_decide_eq_true (chk E bad)
  exact residue_sound (pass.resolve_left (not_not.mpr dv)) h.pos small hit

lemma top_ok {k L A B p : ℕ} (low : 29 ≤ L) (lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  have pp : 0 < p := by omega
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < L) k),
    Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm _ A, ← sq, mul_comm (p^2)]
  rw [pow_add] at size
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo k))).trans size.le

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 29 ≤ L) (lo : L ≤ p)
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
  have co : Nat.Coprime p (Nat.factorial 28) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked : ∀ i ∈ List.range' 2 20, ∀ j ∈ List.range' 1 9, row i j := by
  rw [show List.range' 2 20 = [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] by decide +kernel,
    show List.range' 1 9 = [1,2,3,4,5,6,7,8,9] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

lemma initial_search {A B i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (a0 : A = 2*(3^i*11^j*13^k))
    (b0 : B = sigma 1 (3^i)*sigma 1 (11^j)*sigma 1 (13^k))
    (lt : B < A) (size : A*29^6 < limit) : search 5 29 A B = true := by
  have small := size
  rw [a0] at small
  have ui : i < 22 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (29^6) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h) (Nat.pow_le_pow_right (by decide : 0 < 11) hj)) (Nat.pow_le_pow_right (by decide : 0 < 13) hk)))
    exact absurd (low.trans_lt small) (by decide)
  have uj : j < 10 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (29^6) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 11) h)) (Nat.pow_le_pow_right (by decide : 0 < 13) hk)))
    exact absurd (low.trans_lt small) (by decide)
  have uk : k < 10 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (29^6) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 11) hj)) (Nat.pow_le_pow_right (by decide : 0 < 13) h)))
    exact absurd (low.trans_lt small) (by decide)

  have h := checked i (List.mem_range'_1.mpr ⟨hi,ui⟩) j (List.mem_range'_1.mpr ⟨hj,uj⟩)
    k (List.mem_range'_1.mpr ⟨hk,uk⟩)
  simp only [beginRow, geom_eq Nat.prime_three, geom_eq (by decide : Nat.Prime 11),
    geom_eq (by decide : Nat.Prime 13), ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

set_option maxHeartbeats 2000000 in
lemma by_prefix {A B E p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : A*p^a*q^b*r^c*s^d*t^e*u^f < limit)
    (eq : E+A*p^a*q^b*r^c*s^d*t^e*u^f = B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f))
    (bad : E ∈ gaps)
    (init : A*29^6 < limit → search 5 29 A B = true)
    (h0 : B < A)
    (h1 : B*sigma 1 (p^a) < A*p^a)
    (h2 : B*sigma 1 (p^a)*sigma 1 (q^b) < A*p^a*q^b)
    (h3 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c) < A*p^a*q^b*r^c)
    (h4 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) < A*p^a*q^b*r^c*s^d)
    (h5 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) < A*p^a*q^b*r^c*s^d*t^e) : False := by
  have posE : 0 < E := by
    have h : ∀ e ∈ gaps, 0 < e := by decide +kernel
    exact h E bad
  have ab : A*p^a*q^b*r^c*s^d*t^e*u^f < B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)*sigma 1 (u^f) := by omega
  have pre5 : Prefix (A*p^a*q^b*r^c*s^d*t^e) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) E :=
    ⟨by omega, h5, u^f, sigma 1 (u^f), size, eq⟩
  have pre4 := pre5.back h4
  have pre3 := pre4.back h3
  have pre2 := pre3.back h2
  have pre1 := pre2.back h1
  have pre0 := pre1.back h0
  have ratio5 {v : ℕ} (pv : 1 < v) (le : v ≤ u) :
      Ratio (A*p^a*q^b*r^c*s^d*t^e) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e)) v 1 :=
    (start ab v).remove hu pv le
  have sz5 {v : ℕ} (le : v ≤ u) : A*p^a*q^b*r^c*s^d*t^e*v^1 < limit :=
    peel (k := 0) hu.pos hf le (by simpa only [pow_zero,mul_one] using size)
  have ratio4 {v : ℕ} (pv : 1 < v) (le : v ≤ t) :
      Ratio (A*p^a*q^b*r^c*s^d) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) v 2 :=
    (ratio5 pv (le.trans tu.le)).remove ht pv le
  have sz4 {v : ℕ} (le : v ≤ t) : A*p^a*q^b*r^c*s^d*v^2 < limit :=
    peel (k := 1) ht.pos he le (sz5 (le.trans tu.le))
  have ratio3 {v : ℕ} (pv : 1 < v) (le : v ≤ s) :
      Ratio (A*p^a*q^b*r^c) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)) v 3 :=
    (ratio4 pv (le.trans st.le)).remove hs pv le
  have sz3 {v : ℕ} (le : v ≤ s) : A*p^a*q^b*r^c*v^3 < limit :=
    peel (k := 2) hs.pos hd le (sz4 (le.trans st.le))
  have ratio2 {v : ℕ} (pv : 1 < v) (le : v ≤ r) :
      Ratio (A*p^a*q^b) (B*sigma 1 (p^a)*sigma 1 (q^b)) v 4 :=
    (ratio3 pv (le.trans rs.le)).remove hr pv le
  have sz2 {v : ℕ} (le : v ≤ r) : A*p^a*q^b*v^4 < limit :=
    peel (k := 3) hr.pos hc le (sz3 (le.trans rs.le))
  have ratio1 {v : ℕ} (pv : 1 < v) (le : v ≤ q) :
      Ratio (A*p^a) (B*sigma 1 (p^a)) v 5 :=
    (ratio2 pv (le.trans qr.le)).remove hq pv le
  have sz1 {v : ℕ} (le : v ≤ q) : A*p^a*v^5 < limit :=
    peel (k := 4) hq.pos hb le (sz2 (le.trans qr.le))
  have ratio0 {v : ℕ} (pv : 1 < v) (le : v ≤ p) :
      Ratio (A) (B) v 6 :=
    (ratio1 pv (le.trans pq.le)).remove hp pv le
  have test0 := init (peel (k := 5) hp.pos ha lo (sz1 (lo.trans pq.le)))
  have test1 := advance (k := 4) hp ha le_rfl lo bad pre0 pre1
    (ratio0 hp.one_lt le_rfl) (sz1 pq.le) test0
  have test2 := advance (k := 3) hq hb (by omega) pq bad pre1 pre2
    (ratio1 hq.one_lt le_rfl) (sz2 qr.le) test1
  have test3 := advance (k := 2) hr hc (by omega) qr bad pre2 pre3
    (ratio2 hr.one_lt le_rfl) (sz3 rs.le) test2
  have test4 := advance (k := 1) hs hd (by omega) rs bad pre3 pre4
    (ratio3 hs.one_lt le_rfl) (sz4 st.le) test3
  have test5 := advance (k := 0) ht he (by omega) st bad pre4 pre5
    (ratio4 ht.one_lt le_rfl) (sz5 tu.le) test4
  exact pre5.open_branch bad test5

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
lemma missing {i j k p q r s t u a b c d e f E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f < 10^21)
    (defi : ∀ z ∈ (3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, z.Deficient)
    (eq : E+2*(3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f) = sigma 1 (3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f))
    (bad : E ∈ gaps) : False := by
  let m := 3^i*11^j*13^k
  have g : Factors m p q r s t u a b c d e := factors hp hq hr hs ht hu lo pq qr rs st tu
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
  have p5 := Nat.mul_pos p4 (pow_pos ht.pos e)
  have m5 : sigma 1 (m*p^a*q^b*r^c*s^d*t^e) = sigma 1 m*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.ct.symm.pow_right e), m4]
  change ∀ z ∈ (m*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, z.Deficient at defi
  obtain ⟨h5, d5⟩ := shorter p5 hu hf defi
  rw [m5] at h5
  obtain ⟨h4, d4⟩ := shorter p4 ht he d5
  rw [m4] at h4
  obtain ⟨h3, d3⟩ := shorter p3 hs hd d4
  rw [m3] at h3
  obtain ⟨h2, d2⟩ := shorter p2 hr hc d3
  rw [m2] at h2
  obtain ⟨h1, d1⟩ := shorter p1 hq hb d2
  rw [m1] at h1
  obtain ⟨h0, _⟩ := shorter p0 hp ha d1
  have small := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  change 2*(m*p^a*q^b*r^c*s^d*t^e*u^f) < 2*10^21 at small
  change E+2*(m*p^a*q^b*r^c*s^d*t^e*u^f) = sigma 1 (m*p^a*q^b*r^c*s^d*t^e*u^f) at eq
  rw [formula g] at eq
  simp only [← mul_assoc] at h1 h2 h3 h4 h5 small eq
  have test := initial_search hi hj hk (show 2*m = 2*(3^i*11^j*13^k) from rfl)
    (base_formula i j k) h0
  exact by_prefix hp hq hr hs ht hu lo pq qr rs st tu ha hb hc hd he hf small eq bad test h0 h1 h2 h3 h4 h5

lemma six {i j k p q r s t u a b c d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (lo : 29 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (tu : t < u)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (size : 3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f < 10^21)
    (hw : (3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f).Weird)
    (defi : ∀ z ∈ (3^i*11^j*13^k*p^a*q^b*r^c*s^d*t^e*u^f).properDivisors, z.Deficient) : False := by
  let m := 3^i*11^j*13^k
  let T := m*p^a*q^b*r^c*s^d*t^e
  let n := T*u^f
  have g : Factors m p q r s t u a b c d e := factors hp hq hr hs ht hu lo pq qr rs st tu
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have mem := first_cap hp hq hr hs ht hu lo pq qr rs st tu (i := i) (j := j) (k := k)
    (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) ab
  have w : Wide p (m*p^a) := base_wide hi hj hk lo mem ha
  have wn : Wide p n := front hp hq hr hs ht hu lo pq qr rs st tu ha hb hc hd he hf w g size (alternative hi hj hk) ab defi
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
  by_cases small : E < 92
  · have avoid := missing hp hq hr hs ht hu lo pq qr rs st tu hi hj hk ha hb hc hd he hf size defi eq
    exact omit_excess wn.pos wn.dv below eq (seed_low lo mem small avoid)
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end Nine1287

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  obtain ⟨_, rfl, hi2, _⟩ := hi
  obtain ⟨_, rfl, hj1, _⟩ := hj
  obtain ⟨_, rfl, hk1, _⟩ := hk
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd,
    st, _, ht, _, he, tz, _, hz, _, hf, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  have lo29 : 29 ≤ p := by
    by_contra! h
    have hp' : p.Prime := hp
    have h25 : 25 ≤ p := lo
    interval_cases p <;> norm_num at hp'
  exact Nine1287.six hp hq hr hs ht hz lo29 (by omega) (by omega) (by omega) (by omega) (by omega)
    hi2 hj1 hk1 ha hb hc hd he hf
