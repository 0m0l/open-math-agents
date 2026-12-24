import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, false), (11, 1, false), (13, 1, false), (19, 1, false)] 21 5 (10 ^ 21)

/-
A finite case of Fang, arXiv 2207.12906, Theorem 1.1. Take n with
initial factors 3^i·11^j·13^k·19^l followed by five larger prime powers.
Represent the excess σ(n)−2n by distinct proper divisors and take the
complement. The divisors of 24453 cover the interval [39,19188].
Residues modulo 3, 11, 13 and 19 lift it through the higher exponents.
Size bounds give enough room for four more prime powers. For the
last one, Fang’s multiplicative mean suffices when 27 divides n.
Otherwise the penultimate
product shares a factor of at least 13 with its sum of divisors.
Its deficit is then at least 13, bounding the last prime.

For the seven gaps E ∈ {2,5,6,7,8,18,38}, write A = 2P and
B = σ(P) for each prefix P, and M = n/P. The relation B ∣ E+A·M
bounds the search. A multiplier z gives a contradiction if
0 < zE mod B and (zE mod B)+(zA mod B)·⌊2·10^21/A⌋ < B.
The Euclidean calculation only proposes z. The certificate verifies
those inequalities directly. At each step an abundancy bound and
a size bound limit the next prime. For the final prime t, put
D=A−B and u=⌊A/D⌋. Then B−E ≤ tD ≤ A, so if E < D only u and
u−1 are possible. Check B ≡ E modulo t for these two candidates.
-/

namespace Nine24453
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
  [1,3,9,11,13,19,33,39,57,99,117,143,171,209,247,429,627,741,1287,1881,2223,2717,8151]

def gaps : List ℕ := [2,5,6,7,8,18,38]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 24453 := by decide +kernel

lemma seed_cover : Covered (Nat.divisors 24453) 39 19188 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 39) (b := 19188)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 24453 39 4 := by
  intro m x pm dv low
  have z : ∀ i : Fin 39, ∃ j : Fin 39, j.val ≤ i.val ∧ i.val ≤ j.val+4 ∧
      (subsetBits seed).testBit j.val = true := by decide +kernel
  obtain ⟨y,yx,xy,hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  exact ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), he ▸ yx, he ▸ xy⟩

lemma seed_low {x : ℕ} (low : x < 39) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 24453, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 39, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 24453 ∣ m
  cv : ∃ U, 78*m ≤ 100*U ∧ Covered m.divisors 39 U

lemma initial : Wide 24453 :=
  ⟨by decide, dvd_refl _, 19188, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 500*p+3900 ≤ 78*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

/-- When raising an existing prime, use divisors prime to it
to represent a residue. There is room to adjust the quotient. -/
def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 24453 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 16, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p) (pl : p ≤ 19)
    {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 19188
  · exact widen pos dv seed_cover x lo low
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 55 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 39 ≤ y := by unfold y; omega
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

lemma base_wide {i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Wide (3^i*11^j*13^k*19^l) := by
  induction l, hl using Nat.le_induction with
  | base =>
    induction k, hk using Nat.le_induction with
    | base =>
      induction j, hj using Nat.le_induction with
      | base =>
        induction i, hi using Nat.le_induction with
        | base => exact initial
        | succ i _ ih =>
          rw [pow_succ, mul_right_comm _ 3 (11^1), mul_right_comm _ 3 (13^1),
            mul_right_comm _ 3 (19^1)]
          exact ih.lift (by decide) (by decide) (ds := [1,11]) (by decide +kernel)
      | succ j _ ih =>
        rw [pow_succ 11, ← mul_assoc, mul_right_comm _ 11 (13^1), mul_right_comm _ 11 (19^1)]
        exact ih.lift (by decide) (by decide) (ds := [1,3,9,13,19]) (by decide +kernel)
    | succ k _ ih =>
      rw [pow_succ 13, ← mul_assoc, mul_right_comm _ 13 (19^1)]
      exact ih.lift (by decide) (by decide) (ds := [1,3,9,11,19]) (by decide +kernel)
  | succ l _ ih =>
    rw [pow_succ 19, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,9,11,13]) (by decide +kernel)

lemma base_formula (i j k l : ℕ) :
    sigma 1 (3^i*11^j*13^k*19^l) =
      sigma 1 (3^i)*sigma 1 (11^j)*sigma 1 (13^k)*sigma 1 (19^l) := by
  have a := ((by decide : Nat.Coprime 3 11).pow_left i).pow_right j
  have b : Nat.Coprime (3^i*11^j) 13 :=
    ((by decide : Nat.Coprime 3 13).pow_left i).mul_left ((by decide : Nat.Coprime 11 13).pow_left j)
  have c : Nat.Coprime (3^i*11^j*13^k) 19 :=
    (((by decide : Nat.Coprime 3 19).pow_left i).mul_left
      ((by decide : Nat.Coprime 11 19).pow_left j)).mul_left ((by decide : Nat.Coprime 13 19).pow_left k)
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.pow_right l),
    isMultiplicative_sigma.map_mul_of_coprime (b.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime a]

lemma coprime {p i j k l : ℕ} (hp : p.Prime) (lo : 21 ≤ p) :
    p.Coprime (3^i*11^j*13^k*19^l) :=
  ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right i
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right j)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 13)).mpr (by omega)).pow_right k)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 19)).mpr (by omega)).pow_right l)

structure Factors (m p q r s t a b c d : ℕ) : Prop where
  cp : p.Coprime (m)
  cq : q.Coprime (m*p^a)
  cr : r.Coprime (m*p^a*q^b)
  cs : s.Coprime (m*p^a*q^b*r^c)
  ct : t.Coprime (m*p^a*q^b*r^c*s^d)

lemma factors {i j k l p q r s t a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) :
    Factors (3^i*11^j*13^k*19^l) p q r s t a b c d := by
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

/-- For the branch with the smallest exponent on 3, the
deficit of every deficient extension by coprime factors is at least 13. -/
def margin (m : ℕ) : Prop :=
  ∃ z : ℕ, 13 ≤ z ∧ z ∣ m ∧ z ∣ sigma 1 m

lemma margin.mul {m p : ℕ} (h : margin m) (co : p.Coprime m) (a : ℕ) :
    margin (m*p^a) := by
  obtain ⟨z,l,d,f⟩ := h
  refine ⟨z,l,dvd_mul_of_dvd_left d _,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right a)]
  exact dvd_mul_of_dvd_left f _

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

lemma minimum {p q r s : ℕ}
    (small : 134400*(p+1)*(q+1)*(r+1)*(s+1) < 146718*p*q*r*s) :
    35^4 ≤ p*q*r*s := by
  by_contra! bad
  have h := fang_multiplicative_mean (qs := [p,q,r,s]) (z := 35)
    (by simpa only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
      mul_assoc] using bad.le)
  simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil] at h
  change 36^4*(p*(q*(r*s))) ≤ 35^4*((p+1)*((q+1)*((r+1)*(s+1)))) at h
  simp only [mul_assoc] at small
  omega

lemma core : sigma 1 73359 = 134400 := by
  rw [show (73359:ℕ) = 3^3*11^1*13^1*19^1 by decide, base_formula,
    sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
  decide

set_option maxHeartbeats 900000 in
lemma alternative {i j k l p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (defi : ∀ z ∈ (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient) :
    90000000000 ≤ 3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d ∨
      margin (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d) := by
  rcases hi.eq_or_lt with rfl|hi
  · have g := factors (i := 2) (j := j) (k := k) (l := l) (a := a) (b := b) (c := c)
      (d := d) hp hq hr hs ht lo pq qr rs st
    have h : margin (3^2*11^j*13^k*19^l) := by
      refine ⟨13, le_rfl, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd hk) _) _, ?_⟩
      rw [base_formula, sigma_prime_pow_succ Nat.prime_three 1, pow_one,
        prime_divisor_sum Nat.prime_three]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 13 ∣ 3*(3+1)+1) _) _) _
    exact .inr ((((h.mul g.cp a).mul g.cq b).mul g.cr c).mul g.cs d)
  left
  let T := 3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d
  have dv : 73359 ∣ 3^i*11^j*13^k*19^l :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 hi)
      (pow_dvd hj)) (pow_dvd hk)) (pow_dvd hl)
  have dvd : 73359*p*q*r*s ∣ T := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul dv (pow_dvd ha)) (pow_dvd hb)) (pow_dvd hc)) (pow_dvd hd)
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have pt : 0 < T := by unfold T; positivity
  have sm := Nat.le_of_dvd pt dvd
  have step : T < T*t^e := by
    simpa using Nat.mul_lt_mul_of_pos_left (ht.one_lt.trans_le (pow_lower ht.pos he)) pt
  have hh := deficient_part defi (dvd.trans (dvd_mul_right T (t^e))) (sm.trans_lt step)
  have g : Factors 73359 p q r s t 1 1 1 1 :=
    factors (i := 3) (j := 1) (k := 1) (l := 1) hp hq hr hs ht lo pq qr rs st
  have eq : sigma 1 (73359*p^1*q^1*r^1*s^1) =
      134400*sigma 1 (p^1)*sigma 1 (q^1)*sigma 1 (r^1)*sigma 1 (s^1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.cs.symm.pow_right 1),
      isMultiplicative_sigma.map_mul_of_coprime (g.cr.symm.pow_right 1),
      isMultiplicative_sigma.map_mul_of_coprime (g.cq.symm.pow_right 1),
      isMultiplicative_sigma.map_mul_of_coprime (g.cp.symm.pow_right 1), core]
  simp only [pow_one, prime_divisor_sum hp, prime_divisor_sum hq, prime_divisor_sum hr,
    prime_divisor_sum hs] at eq
  rw [eq] at hh
  simp only [← mul_assoc, show (2:ℕ)*73359 = 146718 by decide] at hh
  have low := minimum hh
  simp only [mul_assoc] at sm low
  change 90000000000 ≤ T
  omega

lemma finish_width {T t e : ℕ} (w : Wide T) (ht : t.Prime) (he : 0 < e)
    (co : t.Coprime T) (alt : 90000000000 ≤ T ∨ margin T)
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
    (dvd_mul_of_dvd_right zt 2) zs)
  rw [← mul_assoc, isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_right e)] at ab
  have h := ((start ab t).remove ht ht.one_lt le_rfl).bound deficit ht.one_lt
  have m := Nat.mul_le_mul_left t (hz.trans dz)
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt deficit)] at h
  omega

lemma front {m p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (w : Wide m) (g : Factors m p q r s t a b c d)
    (size : m*p^a*q^b*r^c*s^d*t^e < 10^21)
    (alt : 90000000000 ≤ m*p^a*q^b*r^c*s^d ∨ margin (m*p^a*q^b*r^c*s^d))
    (ab : 2*(m*p^a*q^b*r^c*s^d*t^e) < sigma 1 (m*p^a*q^b*r^c*s^d*t^e))
    (defi : ∀ x ∈ (m*p^a*q^b*r^c*s^d*t^e).properDivisors, x.Deficient) : Wide (m*p^a*q^b*r^c*s^d*t^e) := by
  have lm := Nat.le_of_dvd w.pos w.dv
  have bp := pow_lower hp.pos ha
  have bq := pow_lower hq.pos hb
  have br := pow_lower hr.pos hc
  have bs := pow_lower hs.pos hd
  have bt := pow_lower ht.pos he
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lm) (bp)) (bq)) (br)) (bs)) (bt)).trans_lt size
  have up : p < 2500 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (24453:ℕ)) (show 2500 ≤ p by omega)) (show 2500 ≤ q by omega)) (show 2500 ≤ r by omega)) (show 2500 ≤ s by omega)) (show 2500 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have uq : q < 7500 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (24453:ℕ)) (show 21 ≤ p by omega)) (show 7500 ≤ q by omega)) (show 7500 ≤ r by omega)) (show 7500 ≤ s by omega)) (show 7500 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have ur : r < 52000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (24453:ℕ)) (show 21 ≤ p by omega)) (show 21 ≤ q by omega)) (show 52000 ≤ r by omega)) (show 52000 ≤ s by omega)) (show 52000 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have us : s < 2600000 := by
    by_contra! h
    have bottom := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (24453:ℕ)) (show 21 ≤ p by omega)) (show 21 ≤ q by omega)) (show 21 ≤ r by omega)) (show 2600000 ≤ s by omega)) (show 2600000 ≤ t by omega)
    exact absurd (bottom.trans_lt small) (by decide)
  have wp := w.add hp g.cp (by omega) a
  have lp := Nat.mul_le_mul lm (le_trans (by omega : 21 ≤ p) bp)
  have wq := wp.add hq g.cq (by omega) b
  have lq := Nat.mul_le_mul lp (le_trans (by omega : 21 ≤ q) bq)
  have wr := wq.add hr g.cr (by omega) c
  have lr := Nat.mul_le_mul lq (le_trans (by omega : 21 ≤ r) br)
  have ws := wr.add hs g.cs (by omega) d
  exact finish_width ws ht he g.ct alt size ab defi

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

/-- For the very last prime t, the lower and upper bounds leave
only u or u-1 when E < A-B. In addition B ≡ E modulo t. -/
def lastTest (A B : ℕ) : Bool :=
  let u := A/(A-B)
  gaps.all fun E => decide (E < A-B ∧ B%u ≠ E%u ∧ B%(u-1) ≠ E%(u-1))

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B || lastTest A B
  | k+1, L, A, B =>
    blocked A B || progress 2 L (top k L A B) fun p =>
      (Nat.gcd p (Nat.factorial 20) != 1) ||
        powers A B p (k+1) (search k (p+1)) 16 1

def beginRow (i j k l : ℕ) : Bool :=
  let A := 2*(3^i*11^j*13^k*19^l)
  let B := geom 3 i*geom 11 j*geom 13 k*geom 19 l
  decide (limit ≤ A*21^5) || decide (A ≤ B) || search 4 21 A B

def row (i j : ℕ) : Prop :=
  ∀ k ∈ List.range' 1 10, ∀ l ∈ List.range' 1 9, beginRow i j k l = true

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

lemma exp_bound {A t e k : ℕ} (pa : 1 ≤ A) (lo : 21 ≤ t) (size : A*t^e*t^k < limit) :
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

lemma top_ok {k L A B p : ℕ} (low : 21 ≤ L) (lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  have pp : 0 < p := by omega
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < L) k),
    Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm _ A, ← sq, mul_comm (p^2)]
  rw [pow_add] at size
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lo k))).trans size.le

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 21 ≤ L) (lo : L ≤ p)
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
  have co : Nat.Coprime p (Nat.factorial 20) := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

set_option maxRecDepth 35000 in
set_option maxHeartbeats 350000000 in
lemma checked : ∀ i ∈ List.range' 2 22, ∀ j ∈ List.range' 1 10, row i j := by
  rw [show List.range' 2 22 = [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] by decide +kernel,
    show List.range' 1 10 = [1,2,3,4,5,6,7,8,9,10] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

lemma initial_search {A B i j k l : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (a0 : A = 2*(3^i*11^j*13^k*19^l))
    (b0 : B = sigma 1 (3^i)*sigma 1 (11^j)*sigma 1 (13^k)*sigma 1 (19^l))
    (lt : B < A) (size : A*21^5 < limit) : search 4 21 A B = true := by
  have small := size
  rw [a0] at small
  have ui : i < 24 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (21^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h) (Nat.pow_le_pow_right (by decide : 0 < 11) hj)) (Nat.pow_le_pow_right (by decide : 0 < 13) hk)) (Nat.pow_le_pow_right (by decide : 0 < 19) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have uj : j < 11 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (21^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 11) h)) (Nat.pow_le_pow_right (by decide : 0 < 13) hk)) (Nat.pow_le_pow_right (by decide : 0 < 19) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have uk : k < 11 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (21^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 11) hj)) (Nat.pow_le_pow_right (by decide : 0 < 13) h)) (Nat.pow_le_pow_right (by decide : 0 < 19) hl)))
    exact absurd (low.trans_lt small) (by decide)
  have ul : l < 10 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (21^5) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hi) (Nat.pow_le_pow_right (by decide : 0 < 11) hj)) (Nat.pow_le_pow_right (by decide : 0 < 13) hk)) (Nat.pow_le_pow_right (by decide : 0 < 19) h)))
    exact absurd (low.trans_lt small) (by decide)

  have h := checked i (List.mem_range'_1.mpr ⟨hi,ui⟩) j (List.mem_range'_1.mpr ⟨hj,uj⟩)
    k (List.mem_range'_1.mpr ⟨hk,uk⟩) l (List.mem_range'_1.mpr ⟨hl,ul⟩)
  simp only [beginRow, geom_eq Nat.prime_three, geom_eq (by decide : Nat.Prime 11),
    geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

lemma two_values {A B E t e : ℕ} (lt : B < A) (ht : t.Prime) (he : 0 < e)
    (ratio : Ratio A B t 1) (eq : E+A*t^e = B*sigma 1 (t^e))
    (bad : E ∈ gaps) (test : lastTest A B = true) : False := by
  let u := A/(A-B)
  rw [lastTest, List.all_eq_true] at test
  obtain ⟨small,no1,no2⟩ : E < A-B ∧ B%u ≠ E%u ∧ B%(u-1) ≠ E%(u-1) :=
    of_decide_eq_true (test E bad)
  have top : t ≤ u := by simpa [u] using ratio.bound lt ht.one_lt
  have p := Nat.sub_pos_of_lt lt
  have cap : u*(A-B) ≤ A := Nat.div_mul_le_self _ _
  have left : E ≡ E+A*t^e [MOD t] := by
    have dv : t ∣ A*t^e := dvd_mul_of_dvd_right (pow_dvd he) _
    simpa only [add_zero] using (Nat.ModEq.refl E).add dv.modEq_zero_nat.symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have right : B*sigma 1 (t^(d+1)) ≡ B [MOD t] := by
    rw [sigma_prime_pow_succ ht, mul_add, mul_one]
    have dv : t ∣ B*(t*sigma 1 (t^d)) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    simpa only [zero_add] using dv.modEq_zero_nat.add (Nat.ModEq.refl B)
  rw [eq] at left
  have rem : B%t = E%t := (left.trans right).symm
  have lb : t^d ≤ sigma 1 (t^d) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have pair : t^d + t^(d+1) ≤ sigma 1 (t^(d+1)) := by
    rw [sigma_one_apply_prime_pow ht, sum_range_succ]
    rw [sigma_one_apply_prime_pow ht] at lb
    exact Nat.add_le_add_right lb _
  have l : B + B*t ≤ E + A*t := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos ht.pos d)
    calc
      _ = B*(t^d+t^(d+1)) := by rw [pow_succ']; ring
      _ ≤ B*sigma 1 (t^(d+1)) := Nat.mul_le_mul_left _ pair
      _ = E + A*t^(d+1) := eq.symm
      _ ≤ E*t^d + A*t^(d+1) := Nat.add_le_add_right
        (Nat.le_mul_of_pos_right _ (pow_pos ht.pos d)) _
      _ = _ := by rw [pow_succ']; ring
  have low : u ≤ t+1 := by
    by_contra! h
    have m := (Nat.mul_le_mul_right (A-B) (show t+2 ≤ u by omega)).trans cap
    rw [add_mul, Nat.mul_sub, mul_comm t A, mul_comm t B] at m
    omega
  rcases (show t = u ∨ t = u-1 by omega) with h|h
  · exact no1 (h ▸ rem)
  · exact no2 (h ▸ rem)

set_option maxHeartbeats 2000000 in
lemma by_prefix {A B E p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : A*p^a*q^b*r^c*s^d*t^e < limit)
    (eq : E+A*p^a*q^b*r^c*s^d*t^e = B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e))
    (bad : E ∈ gaps)
    (init : A*21^5 < limit → search 4 21 A B = true)
    (h0 : B < A)
    (h1 : B*sigma 1 (p^a) < A*p^a)
    (h2 : B*sigma 1 (p^a)*sigma 1 (q^b) < A*p^a*q^b)
    (h3 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c) < A*p^a*q^b*r^c)
    (h4 : B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d) < A*p^a*q^b*r^c*s^d) : False := by
  have pos : 0 < E := by
    have h : ∀ e ∈ gaps, 0 < e := by decide +kernel
    exact h E bad
  have ab : A*p^a*q^b*r^c*s^d*t^e < B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)*sigma 1 (t^e) := by omega
  have pre4 : Prefix (A*p^a*q^b*r^c*s^d) (B*sigma 1 (p^a)*sigma 1 (q^b)*sigma 1 (r^c)*sigma 1 (s^d)) E :=
    ⟨by omega, h4, t^e, sigma 1 (t^e), size, eq⟩
  have pre3 := pre4.back h3
  have pre2 := pre3.back h2
  have pre1 := pre2.back h1
  have pre0 := pre1.back h0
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
  have test1 := advance (k := 3) hp ha le_rfl lo bad pre0 pre1
    (ratio0 hp.one_lt le_rfl) (sz1 pq.le) test0
  have test2 := advance (k := 2) hq hb (by omega) pq bad pre1 pre2
    (ratio1 hq.one_lt le_rfl) (sz2 qr.le) test1
  have test3 := advance (k := 1) hr hc (by omega) qr bad pre2 pre3
    (ratio2 hr.one_lt le_rfl) (sz3 rs.le) test2
  have test4 := advance (k := 0) hs hd (by omega) rs bad pre3 pre4
    (ratio3 hs.one_lt le_rfl) (sz4 st.le) test3
  rw [search, Bool.or_eq_true] at test4
  exact two_values h4 ht he (ratio4 ht.one_lt le_rfl) eq bad
    (test4.resolve_left (pre4.open_branch bad))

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
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e < 10^21)
    (defi : ∀ z ∈ (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient)
    (eq : E+2*(3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e) = sigma 1 (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e))
    (bad : E ∈ gaps) : False := by
  let m := 3^i*11^j*13^k*19^l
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
  have test := initial_search hi hj hk hl (show 2*m = 2*(3^i*11^j*13^k*19^l) from rfl)
    (base_formula i j k l) h0
  exact by_prefix hp hq hr hs ht lo pq qr rs st ha hb hc hd he small eq bad test h0 h1 h2 h3 h4

lemma five {i j k l p q r s t a b c d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 21 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (size : 3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e < 10^21)
    (hw : (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e).Weird)
    (defi : ∀ z ∈ (3^i*11^j*13^k*19^l*p^a*q^b*r^c*s^d*t^e).properDivisors, z.Deficient) : False := by
  let m := 3^i*11^j*13^k*19^l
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
    (alternative hp hq hr hs ht lo pq qr rs st hi hj hk hl ha hb hc hd he defi) ab defi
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
  by_cases small : E < 39
  · have avoid := missing hp hq hr hs ht lo pq qr rs st hi hj hk hl ha hb hc hd he size defi eq
    exact omit_excess wn.pos wn.dv below eq (seed_low small avoid)
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end Nine24453

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨u, i⟩, x₁, hi, hx₁, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v, j⟩, x₂, hj, hx₂, rfl⟩ := List.forall₂_cons_left_iff.mp hx₁
  obtain ⟨⟨w, k⟩, x₃, hk, hx₃, rfl⟩ := List.forall₂_cons_left_iff.mp hx₂
  obtain ⟨⟨z, l⟩, x₄, hl, hx₄, rfl⟩ := List.forall₂_cons_left_iff.mp hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨⟨p, a⟩, ys', rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  have len' : ys'.length = 4 := by simpa using len
  obtain ⟨⟨q, b⟩, ⟨r, c⟩, ⟨s, d⟩, ⟨t, e⟩, rfl⟩ := List.length_eq_four.mp len'
  dsimp only at hi hj hk hl
  obtain ⟨_, rfl, hi2, _⟩ := hi
  obtain ⟨_, rfl, hj1, _⟩ := hj
  obtain ⟨_, rfl, hk1, _⟩ := hk
  obtain ⟨_, rfl, hl1, _⟩ := hl
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, ha, pq, _, hq, _, hb, qr, _, hr, _, hc, rs, _, hs, _, hd,
    st, _, ht, _, he, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact Nine24453.five hp hq hr hs ht lo (by omega) (by omega) (by omega) (by omega)
    hi2 hj1 hk1 hl1 ha hb hc hd he
