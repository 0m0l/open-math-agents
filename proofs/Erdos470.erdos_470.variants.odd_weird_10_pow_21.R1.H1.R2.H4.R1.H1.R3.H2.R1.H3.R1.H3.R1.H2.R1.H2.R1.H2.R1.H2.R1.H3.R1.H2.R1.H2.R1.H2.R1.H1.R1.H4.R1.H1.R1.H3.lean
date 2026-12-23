import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-!
# Four primes from 75 after 3ᵘ · 7ᵛ · 19ʸ · 23ᶻ · 31ᵇ · 73ᶜ

Credit: @sturdy4days. This falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). Here u ≥ 3 and v ≥ 2, and all
other exponents are positive.

The proper divisors of 17922681 represent all sums from 46 through
17098073. Coprime residue representatives and digit expansions
extend the interval through half the final number. The only gaps
below 46 are 2, 5, 6, 14, 15 and 18.

Suppose the excess D = σ(n) − 2n is a gap.
The exponent of 7 cannot be 2 since 19 divides σ(7²).
With A = 9158489991 and W = σ(A), let P be the product of the
four further primes and T the sum of the 4 products omitting
one of them. Write n = APB. The divisor-sum formula gives
  W(P+T+1)B ≤ σ(n) ≤ 2APB + 22.
Since W > 22 and W > 139(2A − W), this implies 139T < P.
The arithmetic and geometric mean inequality gives P > 556^4,
and n < 10²¹ gives B ≤ 1.
Thus every remaining prime occurs to the first power.

Let Q be the product of the 4 successor terms. Now
  18186240000 Q = 2 · 9158489991 P + D.
Since 16 divides Q, each possible D leaves a progression with
at most 3 indices. At the least prime x we need x ∣ P and
8(x+1) ∣ Q. Kernel reduction rules out every pair.

The product bound develops our argument for 3² · 5ᵘ · 11ᵛ · 271ʸ.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FourAfterSeventyThree

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t

private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩

private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t-d))
    (h : d ≤ t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  have hn : d ∉ s := fun hx => hd (List.mem_toFinset.mp (hs hx))
  refine ⟨insert d s, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert d hs
  · rw [Finset.sum_insert hn, he]; omega

private lemma ofMask {l : List ℕ} (hl : l.Nodup) (t : ℕ) (h : (mask l).testBit t = true) :
    Reach l t := by
  induction l generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hh | ⟨hh, hy⟩
    · exact skip (ih hn t hh)
    · exact addHead hx (ih hn _ hy) hh

private lemma ofOrdered {a b : ℕ} {l : List ℕ} (h : ordered a b l = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∣ a ∧ x < b := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨hn, hh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (hh x hx).2, hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.1.1⟩
    · exact ⟨(hh y h').1, lt_trans (hh y h').2 h.1.1⟩

private lemma pay {l : List ℕ} {a n t : ℕ} (h : ordered a a l = true)
    (ha : a ∣ n) (hn : 0 < n) (hr : Reach l t) : Paid n t := by
  obtain ⟨s, hs, he⟩ := hr
  refine ⟨s, ?_, he⟩
  intro x hx
  obtain ⟨hd, hlt⟩ := (ofOrdered h).2 x (List.mem_toFinset.mp (hs hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd ha, lt_of_lt_of_le hlt (Nat.le_of_dvd hn ha)⟩

private lemma ofCentral {l : List ℕ} {t : ℕ} (hn : l.Nodup) (h : central l l.sum = true)
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
      omega
    obtain ⟨u,hu,hs⟩ := base x hx hx'
    have hpay : Paid (a * q^j) y := by
      rcases hy with rfl | hh
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ih y hh hyl
    obtain ⟨v,hv,hs'⟩ := hpay
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hs, hs', ← hxy]⟩

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private def seed : List ℕ :=
  [5974227, 2560383, 1991409, 943299, 853461, 779247, 663803, 578151, 365769,
   314433, 284487, 259749, 192717, 134757, 121923, 111321, 104811, 94829,
   86583, 82593, 64239, 44919, 41013, 40641, 37107, 34937, 30429,
   28861, 27531, 25137, 21413, 19251, 15903, 14973, 13671, 13547,
   12369, 11799, 10143, 9177, 8379, 6417, 5859, 5301, 4991,
   4557, 4347, 4123, 3933, 3591, 3381, 3059, 2793, 2139,
   1953, 1767, 1519, 1449, 1323, 1311, 1197, 1127, 931,
   837, 713, 651, 621, 589, 513, 483, 441, 437,
   399, 279, 217, 207, 189, 171, 161, 147, 133,
   93, 69, 63, 57, 49, 31, 27, 23, 21,
   19, 9, 7, 3, 1]

private theorem seedFull : Full 17922681 := by
  have h : ordered 17922681 17922681 seed = true := by decide +kernel
  have hsum : seed.sum = 17098119 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 17922681 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [31, 27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 17922681 17922681 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

/-- For the initial variable exponents we use residue representatives in a fixed coprime factor. -/
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x

private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x

private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩

private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩

private lemma padStep {a b q : ℕ} (ha : 17922681 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 17922681 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 17922681 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 17922681)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y z b₀ : ℕ}
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hb₀ : 1 ≤ b₀) :
    Ready (3^u*7^v*19^y*23^z*31^b₀) := by
  have r0 : Ready 17922681 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 663803 3 :=
    ofPadTest (ds := [49, 31, 23, 19, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h7 : Pads 365769 7 :=
    ofPadTest (ds := [93, 69, 57, 31, 27, 23, 19, 9, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (v-2)
  have h19 : Pads 943299 19 :=
    ofPadTest (ds := [93, 69, 63, 49, 31, 27, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (y-1)
  have h23 : Pads 779247 23 :=
    ofPadTest (ds := [93, 63, 57, 49, 31, 27, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (z-1)
  have h31 : Pads 578151 31 :=
    ofPadTest (ds := [69, 63, 57, 49, 27, 23, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r5 := readyPow r4 (by decide) (by decide) (by decide) (by decide) (by decide)
    h31 (b₀-1)
  have hEq : 3^u*7^v*19^y*23^z*31^b₀ =
      17922681*3^(u-3)*7^(v-2)*19^(y-1)*23^(z-1)*31^(b₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 2+(v-2) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r5

private def value (p q r s u v y z b₀ c₀ i j k l : ℕ) :=
  3^u*7^v*19^y*23^z*31^b₀*73^c₀*p^i*q^j*r^k*s^l

private def total (p q r s u v y z b₀ c₀ i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 z*sigmaPE 31 b₀*sigmaPE 73 c₀*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y z b₀ c₀ i j k l : ℕ}
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z b₀ c₀ i j k l < total p q r s u v y z b₀ c₀ i j k l) :
    10 * (total p q r s u v y z b₀ c₀ i j k l - 2 * value p q r s u v y z b₀ c₀ i j k l) ≤
      5 * value p q r s u v y z b₀ c₀ i j k l := by
  have hr' : 307791811768320 * total p q r s u v y z b₀ c₀ i j k l ≤
      657098293359375 * value p q r s u v y z b₀ c₀ i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) v))
      (sigma_bound (p := 19) (a := 18) (by decide) y))
      (sigma_bound (p := 23) (a := 22) (by decide) z))
      (sigma_bound (p := 31) (a := 30) (by decide) b₀))
      (sigma_bound (p := 73) (a := 72) (by decide) c₀))
      (sigma_bound (p := p) (a := 74) (by omega) i))
      (sigma_bound (p := q) (a := 74) (by omega) j))
      (sigma_bound (p := r) (a := 74) (by omega) k))
      (sigma_bound (p := s) (a := 74) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 25000000 ≤ a)
    (hp : 33 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 800000000 ≤ a*p^i := le_trans (by decide : 800000000 ≤ 25000000*33)
    (Nat.mul_le_mul ha (by omega))
  have c : 26000000000 ≤ a*p^i*q^j := le_trans (by decide : 26000000000 ≤ 800000000*33)
    (Nat.mul_le_mul b (by omega))
  have d : 850000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 850000000000 ≤ 26000000000*33) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 25000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 26000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 850000000000*1200000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega

private lemma sigLow (p k d : ℕ) : sigmaPE p k * p^d ≤ sigmaPE p (k+d) := by
  induction k with
  | zero =>
    simp only [zero_add, sigmaPE, one_mul]
    cases d with
    | zero => simp [sigmaPE]
    | succ d => rw [sigmaPE]; omega
  | succ k ih =>
    have he : k+1+d = k+d+1 := by omega
    rw [sigmaPE, Nat.add_mul, ← pow_add, he, sigmaPE]
    exact Nat.add_le_add_right ih _

private lemma amgmFour (x y z t : ℕ) :
    256*(x*y*z*t) ≤ (x+y+z+t)^4 := by
  have pair (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
    rcases le_total a b with h|h
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
  calc
    _ = 16 * (4*(x*y) * (4*(z*t))) := by ring
    _ ≤ 16 * ((x+y)^2 * (z+t)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair x y) (pair z t))
    _ = (4*((x+y)*(z+t)))^2 := by ring
    _ ≤ ((x+y+(z+t))^2)^2 := Nat.pow_le_pow_left (pair (x+y) (z+t)) _
    _ = _ := by ring

/-- A small excess forces a large product of the four remaining primes.
Each summand of T omits one of those primes. -/
private lemma fourBound {A W B p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 278*A < 140*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 556^4 < p*q*r*s := by
  let P := p*q*r*s
  let T := p*q*r+p*q*s+p*r*s+q*r*s
  have cover : P+T+1 ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 139*T < P := by
    suffices W*(139*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(139*T) = 139*(W*T) by ring]
    rw [show 278*A*P = 139*(2*A*P) by ring,
      show 140*W*P = 140*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*556^4 < P^3*P := calc
    _ = 139^4*(256*P^3) := by ring
    _ ≤ 139^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (139*T)^4 := by rw [mul_pow]
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (3+d0) (3+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) < 10^21)
    (small : total p q r s (3+d0) (3+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) ≤
      2*value p q r s (3+d0) (3+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9)+22) :
    3^d0*7^d1*19^d2*23^d3*31^d4*73^d5*p^d6*q^d7*r^d8*s^d9 ≤ 1 := by
  let B := 3^d0*7^d1*19^d2*23^d3*31^d4*73^d5*p^d6*q^d7*r^d8*s^d9
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (3+d0) (3+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) =
      9158489991*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 18186240000*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (3+d0) (3+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 3 d0)
      (sigLow 7 3 d1))
      (sigLow 19 1 d2))
      (sigLow 23 1 d3))
      (sigLow 31 1 d4))
      (sigLow 73 1 d5))
      (sigLow p 1 d6))
      (sigLow q 1 d7))
      (sigLow r 1 d8))
      (sigLow s 1 d9))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 18186240000)
    (by decide : 278*9158489991 < 140*18186240000) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 9158489991 hlarge.le)
  change B ≤ 1
  omega

private lemma smallFactors {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ b) :
    x ≤ b ∧ y ≤ b :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma zeroPower {x e : ℕ} (hx : 2 < x) (h : x^e ≤ 2) : e = 0 := by
  by_contra! ne
  have := grows (by omega : 0 < x) (by omega : 1 ≤ e)
  omega

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ x+1 := by
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

/-- The least prime x must divide the product, and x+1 and the other
3 even factors must divide the product of the successor terms. -/
private def row (d r j : ℕ) : Bool :=
  let P := r+48496640000*j
  let Q := (2*(9158489991*P)+d)/18186240000
  (List.range 600).all fun x =>
    Nat.blt x 75 || P%x != 0 || Q%((x+1)*8) != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def check6 : PLift ((List.range 3).all (row 6 32513336667) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def check18 : PLift ((List.range 3).all (row 18 546730001) = true) :=
  ⟨by decide +kernel⟩

private lemma exclude {P Q x d r : ℕ}
    (tab : (List.range 3).all (row d r) = true)
    (bound : 9158489991*P < 10^21)
    (eq : 18186240000*Q = 2*(9158489991*P)+d)
    (rem : P%48496640000 = r)
    (lo : 75 ≤ x) (hi : x < 600) (hp : x ∣ P) (hq : (x+1)*8 ∣ Q) : False := by
  have idx : P/48496640000 < 3 := by omega
  have h := List.all_eq_true.mp tab (P/48496640000) (List.mem_range.mpr idx)
  have hP : r+48496640000*(P/48496640000) = P := by rw [← rem, Nat.mod_add_div]
  have hQ : (2*(9158489991*P)+d)/18186240000 = Q := by
    rw [← eq]
    exact Nat.mul_div_cancel_left Q (by decide)
  unfold row at h
  dsimp only at h
  rw [hP, hQ] at h
  have h₀ := List.all_eq_true.mp h x (List.mem_range.mpr hi)
  rw [Nat.mod_eq_zero_of_dvd hp, Nat.mod_eq_zero_of_dvd hq] at h₀
  simp only [bne_self_eq_false, Bool.or_false, Nat.blt_eq] at h₀
  omega

private lemma progression6 {P Q : ℕ}
    (eq : 18186240000*Q = 2*(9158489991*P)+6) (even : 16 ∣ Q) :
    P%48496640000 = 32513336667 := by
  obtain ⟨j,rfl⟩ := even
  have h : P+48496640000*(32513336667*j) = 1*32513336667+48496640000*(2046692090*P) := by linarith only [eq]
  have e := congrArg (fun z => z%48496640000) h
  simp only [Nat.add_mul_mod_self_left] at e
  exact e

private lemma progression18 {P Q : ℕ}
    (eq : 18186240000*Q = 2*(9158489991*P)+18) (even : 16 ∣ Q) :
    P%48496640000 = 546730001 := by
  obtain ⟨j,rfl⟩ := even
  have h : P+48496640000*(32513336667*j) = 3*32513336667+48496640000*(2046692090*P) := by linarith only [eq]
  have e := congrArg (fun z => z%48496640000) h
  simp only [Nat.add_mul_mod_self_left] at e
  exact e

set_option maxHeartbeats 850000 in
private lemma avoidGap {p q r s u v y z b₀ c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z b₀ c₀ i j k l < 10^21)
    (div : 17922681 ∣ value p q r s u v y z b₀ c₀ i j k l) :
    gap (total p q r s u v y z b₀ c₀ i j k l - 2*value p q r s u v y z b₀ c₀ i j k l) = false := by
  have dn : 19 ∣ value p q r s u v y z b₀ c₀ i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total p q r s u v y z b₀ c₀ i j k l - 2*value p q r s u v y z b₀ c₀ i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have nd : ¬ 19 ∣ total p q r s u v y z b₀ c₀ i j k l := by omega
  have no7 : ¬ 19 ∣ sigmaPE 7 v := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hlower : 3 ≤ v := by
    by_contra! he
    apply no7
    rw [show v = 2 by omega]
    decide
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le hlower
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hb₀
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d9,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hp hq hr hs bound (by omega)
  obtain ⟨rest1,hd9⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨rest2,hd8⟩ := smallFactors (by positivity) (by positivity) rest1
  obtain ⟨rest3,hd7⟩ := smallFactors (by positivity) (by positivity) rest2
  obtain ⟨rest4,hd6⟩ := smallFactors (by positivity) (by positivity) rest3
  obtain ⟨rest5,hd5⟩ := smallFactors (by positivity) (by positivity) rest4
  obtain ⟨rest6,hd4⟩ := smallFactors (by positivity) (by positivity) rest5
  obtain ⟨rest7,hd3⟩ := smallFactors (by positivity) (by positivity) rest6
  obtain ⟨rest8,hd2⟩ := smallFactors (by positivity) (by positivity) rest7
  obtain ⟨rest9,hd1⟩ := smallFactors (by positivity) (by positivity) rest8
  have hd0 := rest9
  have ed0 := zeroPower (by decide) (le_trans hd0 (by decide))
  have ed1 := zeroPower (by decide) (le_trans hd1 (by decide))
  have ed2 := zeroPower (by decide) (le_trans hd2 (by decide))
  have ed3 := zeroPower (by decide) (le_trans hd3 (by decide))
  have ed4 := zeroPower (by decide) (le_trans hd4 (by decide))
  have ed5 := zeroPower (by decide) (le_trans hd5 (by decide))
  have ed6 := zeroPower (by omega) (le_trans hd6 (by decide))
  have ed7 := zeroPower (by omega) (le_trans hd7 (by decide))
  have ed8 := zeroPower (by omega) (le_trans hd8 (by decide))
  have ed9 := zeroPower (by omega) (le_trans hd9 (by decide))
  subst d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
  simp only [Nat.add_zero] at bound absent
  let P := p*q*r*s
  let Q := (p+1)*(q+1)*(r+1)*(s+1)
  have val : value p q r s 3 3 1 1 1 1 1 1 1 1 = 9158489991*P := by
    unfold value P
    ring
  have sig : total p q r s 3 3 1 1 1 1 1 1 1 1 = 18186240000*Q := by
    unfold total Q
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val, sig] at absent
  have sufficient {N S : ℕ} (hn : 6 ∣ 2*N) (hw : 6 ∣ S)
      (gap : S-2*N = 2 ∨ S-2*N = 5 ∨ S-2*N = 6 ∨ S-2*N = 14 ∨ S-2*N = 15 ∨ S-2*N = 18) : S = 2*N+6 ∨ S = 2*N+18 := by omega
  have possible := sufficient (N := 9158489991*P) (S := 18186240000*Q)
    (by rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (by decide) _) absent
  have even : 16 ∣ Q :=
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice pp (by omega))
      (twice pq (by omega)))
      (twice pr (by omega)))
      (twice ps (by omega)))
  have fac : p ∣ P := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl p) _) _) _)
  have step : (p+1)*8 ∣ Q := by
    rw [show (p+1)*8 = (p+1)*2*2*2 by ring]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (p+1))
      (twice pq (by omega)))
      (twice pr (by omega)))
      (twice ps (by omega)))
  have above : p^4 ≤ P := by
    rw [show p^4 = p*p*p*p by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl p)
      (by omega))
      (by omega))
      (by omega))
  have small : p < 600 := by
    by_contra! h
    have he := Nat.mul_le_mul_left 9158489991 ((Nat.pow_le_pow_left h 4).trans above)
    exact (not_le_of_gt bound) ((by decide : 10^21 ≤ 9158489991*600^4).trans he)
  rcases possible with h|h
  · exact exclude check6.down bound h (progression6 h even) hp small fac step
  · exact exclude check18.down bound h (progression18 h even) hp small fac step

private lemma noFixed {p u v y z b₀ c₀ : ℕ} (pp : p.Prime) (hp : 75 ≤ p) :
    ¬ p ∣ 3^u*7^v*19^y*23^z*31^b₀*73^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 19) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := z) pp (by decide) (by omega)))
      (ndvd_pow (p := 31) (e := b₀) pp (by decide) (by omega)))
      (ndvd_pow (p := 73) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v y z b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^v*19^y*23^z*31^b₀*73^c₀).divisors, d = sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 z*sigmaPE 31 b₀*sigmaPE 73 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p31 : Nat.Prime 31 := by decide
  have p73 : Nat.Prime 73 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h19 : ¬ 19 ∣ 3^u*7^v :=
    (ndvd_mul2 p19 (ndvd_pow (p := 3) (e := u) p19 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p19 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^u*7^v*19^y :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := u) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p23 p7 (by decide)))
      (ndvd_pow (p := 19) (e := y) p23 p19 (by decide)))
  have h31 : ¬ 31 ∣ 3^u*7^v*19^y*23^z :=
    (ndvd_mul2 p31 (ndvd_mul2 p31 (ndvd_mul2 p31 (ndvd_pow (p := 3) (e := u) p31 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p31 p7 (by decide)))
      (ndvd_pow (p := 19) (e := y) p31 p19 (by decide)))
      (ndvd_pow (p := 23) (e := z) p31 p23 (by decide)))
  have h73 : ¬ 73 ∣ 3^u*7^v*19^y*23^z*31^b₀ :=
    (ndvd_mul2 p73 (ndvd_mul2 p73 (ndvd_mul2 p73 (ndvd_mul2 p73 (ndvd_pow (p := 3) (e := u) p73 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p73 p7 (by decide)))
      (ndvd_pow (p := 19) (e := y) p73 p19 (by decide)))
      (ndvd_pow (p := 23) (e := z) p73 p23 (by decide)))
      (ndvd_pow (p := 31) (e := b₀) p73 p31 (by decide)))
  rw [sig_mul_pow p73 h73,
    sig_mul_pow p31 h31,
    sig_mul_pow p23 h23,
    sig_mul_pow p19 h19,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y z b₀ c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z b₀ c₀ i j k l < 10^21)
    (hw : (value p q r s u v y z b₀ c₀ i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^u*7^v*19^y*23^z*31^b₀*73^c₀ :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^u*7^v*19^y*23^z*31^b₀*73^c₀*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^v*19^y*23^z*31^b₀*73^c₀*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^v*19^y*23^z*31^b₀*73^c₀*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value p q r s u v y z b₀ c₀ i j k l
  let w := total p q r s u v y z b₀ c₀ i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sigBase]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hy hz hb₀
  have hb := Nat.le_of_dvd hpos hbase
  have pm : Nat.Prime 73 := by norm_num
  have hnm : ¬ 73 ∣ 3^u*7^v*19^y*23^z*31^b₀ :=
    (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow (p := 3) (e := u) pm (by decide) (by decide))
      (ndvd_pow (p := 7) (e := v) pm (by decide) (by decide)))
      (ndvd_pow (p := 19) (e := y) pm (by decide) (by decide)))
      (ndvd_pow (p := 23) (e := z) pm (by decide) (by decide)))
      (ndvd_pow (p := 31) (e := b₀) pm (by decide) (by decide)))
  have fm := extend hpos pm hnm (by omega) hB c₀
  have hlower : 25000000 ≤ 3^u*7^v*19^y*23^z*31^b₀*73^c₀ :=
    le_trans (by decide : 25000000 ≤ 17922681*73) (Nat.mul_le_mul hb (grows pm.pos hc₀))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 17922681 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pp pq pr ps hp hq hr hs hu hv hy hz hb₀ hc₀ hi hj hk hl bound hd)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FourAfterSeventyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,v⟩, _ | ⟨⟨a2,y⟩, _ | ⟨⟨a3,z⟩, _ | ⟨⟨a4,b₀⟩, _ | ⟨⟨a5,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hz⟩, ⟨-, rfl, hb₀⟩, ⟨-, rfl, hc₀⟩⟩ := hx
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FourAfterSeventyThree.value p q r s u v y z b₀ c₀ i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourAfterSeventyThree.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourAfterSeventyThree.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hz hb₀ hc₀ hi hj hk hl hN hweird
