import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-
# Odd weird numbers with first prime powers 3, 5 and 13ᵘ

Credit to @sturdy4days. This proves the implication of @AndrewRegnier's
reduction #250468, in the lower bound of Wenjie Fang, Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Sort the ten prime powers, then invoke the eight hypotheses. The
remaining cases start with the primes 3,5,13,17 or 3,5,13,19,23,29
or 3,5,13,19,23,31 followed by 37, 41 or 59. The choices 37 and
41 already violate strict deficiency for a proper divisor.

For each other prefix the subset sums of its proper divisors contain
all integers from 31 through three quarters of the prefix. Extend
the interval through the ninth prime power. For the last prime r,
the usual two-digit expansion still works when the exponent is at
least two. In the linear case, deficiency through the ninth prime
gives an upper bound on the excess. Rounding the quotient down to a
nearby payable sum then keeps the remainder within the interval,
even for very large r.

The excess is 6 modulo 12. Below 31 only excess 30 with seventh
prime 59 needs a separate test. For each prefix we solve a linear
congruence on the remaining product, test the next prime power and
check simultaneous residues of the last two powers and their divisor
sum. The kernel verifies the bounded tables.

The interval and progression arguments adapt @sturdy4days' work on
the related 3,5,17 branch and on reduction #256853. The latter uses
the prefix and product ideas in @pankajarm's notes 2575326 and
2576592. The divisor-sum and disjoint-union arguments build on
@tic-top's 311 case. The sorted factorization adapts @iiiistaaaa's
proof at commit 4715794be3, blob 1c58fcc808831ef6254e748a6e1d9ad4d8f9143a.
-/

namespace OddWeirdAfterThirteen

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 61) - 1
  ((mask l >>> 31) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 61) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 31 ≤ t → 4 * t ≤ 3 * a → Paid a t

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
    (hl : 31 ≤ t) (hu : t + 31 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 31)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 31 < l.sum - 61 by omega, decide_true, Bool.and_true,
    show 31 + (t - 31) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 31 ≤ t) (hu : t + 31 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 31 ≤ xs.sum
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
    (cap : 124 * (q+1) ≤ 3*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 31 ≤ x ∧
        4*x ≤ 3*a ∧ (y = 0 ∨ 31 ≤ y) := by
      by_cases h : t < 31 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-31) q
        have hm := Nat.mod_lt (t-31) hq
        refine ⟨31 + (t-31)%q, (t-31)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 4*y ≤ 3 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (4*y) = 4 * (q*y) by ring,
          show q * (3 * (a * q^j)) = 3 * (q * (a * q^j)) by ring]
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

private lemma padStep {a b q : ℕ} (ha : 3315 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 59) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 1950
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
  have hy : 31 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 4*y ≤ 3*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(4*y) = 4*(q*y) by ring, show q*(3*a) = 3*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 3315 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 59) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 3315 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 59) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def seed17 : List ℕ :=
  [1105, 663, 255, 221, 195, 85, 65, 51, 39, 17,
    15, 13, 5, 3, 1]

private theorem seed17Full : Full 3315 := by
  have h : ordered 3315 3315 seed17 = true := by decide +kernel
  have sum : seed17.sum = 2733 := by decide +kernel
  have cover : spans seed17 seed17.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core17 {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Ready 3315 (15*13^u*17^v) := by
  have r0 : Ready 3315 3315 := ⟨dvd_refl _, by decide, seed17Full⟩
  have hp13 : Pads 255 13 :=
    ofPadTest (ds := [85, 51, 17, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (u-1)
  have hp17 : Pads 195 17 :=
    ofPadTest (ds := [65, 39, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp17 (v-1)
  have heq : 15*13^u*17^v = 3315*13^(u-1)*17^(v-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    simp only [pow_add, pow_one]
    ring
  rw [heq]
  exact r2

private def seed29 : List ℕ :=
  [823745, 494247, 190095, 164749, 130065, 107445, 85215, 63365, 43355, 38019,
    35815, 28405, 26013, 21489, 17043, 12673, 10005, 8671, 8265, 7163,
    6555, 5681, 5655, 4485, 3705, 3335, 2755, 2185, 2001, 1885,
    1653, 1495, 1311, 1235, 1131, 897, 741, 667, 551, 437,
    435, 377, 345, 299, 285, 247, 195, 145, 115, 95,
    87, 69, 65, 57, 39, 29, 23, 19, 15, 13,
    5, 3, 1]

private theorem seed29Full : Full 2471235 := by
  have h : ordered 2471235 2471235 seed29 = true := by decide +kernel
  have sum : seed29.sum = 2367165 := by decide +kernel
  have cover : spans seed29 seed29.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core29 {u v w z : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z) :
    Ready 2471235 (15*13^u*19^v*23^w*29^z) := by
  have r0 : Ready 2471235 2471235 := ⟨dvd_refl _, by decide, seed29Full⟩
  have hp13 : Pads 190095 13 :=
    ofPadTest (ds := [115, 95, 87, 69, 57, 29, 23, 19, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (u-1)
  have hp19 : Pads 130065 19 :=
    ofPadTest (ds := [115, 87, 69, 65, 39, 29, 23, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp19 (v-1)
  have hp23 : Pads 107445 23 :=
    ofPadTest (ds := [95, 87, 65, 57, 39, 29, 19, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (w-1)
  have hp29 : Pads 85215 29 :=
    ofPadTest (ds := [115, 95, 69, 65, 57, 39, 23, 19, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp29 (z-1)
  have heq : 15*13^u*19^v*23^w*29^z = 2471235*13^(u-1)*19^(v-1)*23^(w-1)*29^(z-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show w = 1+(w-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    simp only [pow_add, pow_one]
    ring
  rw [heq]
  exact r4

private def seed59 : List ℕ :=
  [51952745, 31171647, 11989095, 10390549, 8203065, 6776445, 5027685, 3996365, 2734355, 2641665,
    2397819, 2258815, 1675895, 1640613, 1355289, 1005537, 880555, 799273, 631005, 546871,
    528333, 521265, 451763, 386745, 356655, 335179, 264615, 218595, 210335, 203205,
    176111, 173755, 139035, 128915, 126201, 118885, 114855, 104253, 88205, 85215,
    77349, 72865, 71331, 67735, 52923, 46345, 43719, 42067, 40641, 38285,
    34751, 28405, 27807, 27435, 25783, 23777, 22971, 20355, 17641, 17043,
    16815, 14573, 13547, 11505, 10695, 9269, 9145, 8835, 7657, 6785,
    6555, 6045, 5681, 5605, 5487, 4485, 4071, 3835, 3705, 3565,
    3363, 2945, 2301, 2185, 2139, 2015, 1829, 1767, 1495, 1357,
    1311, 1235, 1209, 1121, 897, 885, 767, 741, 713, 589,
    465, 437, 403, 345, 299, 295, 285, 247, 195, 177,
    155, 115, 95, 93, 69, 65, 59, 57, 39, 31,
    23, 19, 15, 13, 5, 3, 1]

private theorem seed59Full : Full 155858235 := by
  have h : ordered 155858235 155858235 seed59 = true := by decide +kernel
  have sum : seed59.sum = 153799365 := by decide +kernel
  have cover : spans seed59 seed59.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core59 {u v w z i : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z) (hi : 1 ≤ i) :
    Ready 155858235 (15*13^u*19^v*23^w*31^z*59^i) := by
  have r0 : Ready 155858235 155858235 := ⟨dvd_refl _, by decide, seed59Full⟩
  have hp13 : Pads 11989095 13 :=
    ofPadTest (ds := [115, 95, 93, 69, 59, 57, 31, 23, 19, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (u-1)
  have hp19 : Pads 8203065 19 :=
    ofPadTest (ds := [115, 93, 69, 65, 59, 39, 31, 23, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp19 (v-1)
  have hp23 : Pads 6776445 23 :=
    ofPadTest (ds := [95, 93, 65, 59, 57, 39, 31, 19, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (w-1)
  have hp31 : Pads 5027685 31 :=
    ofPadTest (ds := [115, 95, 69, 65, 59, 57, 39, 23, 19, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp31 (z-1)
  have hp59 : Pads 2641665 59 :=
    ofPadTest (ds := [115, 95, 93, 69, 65, 57, 39, 31, 23, 19, 15, 13, 5, 3, 1]) (by decide) (by decide +kernel)
  have r5 := readyPow r4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp59 (i-1)
  have heq : 15*13^u*19^v*23^w*31^z*59^i = 155858235*13^(u-1)*19^(v-1)*23^(w-1)*31^(z-1)*59^(i-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show w = 1+(w-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    nth_rw 1 [show i = 1+(i-1) by omega]
    simp only [pow_add, pow_one]
    ring
  rw [heq]
  exact r5

/-- In this last step r can be too large for the usual extension inequality.
Use a nearby small payable quotient. Its error is at most one below 9, and
at most three otherwise. -/
private theorem nearby {a : ℕ} (hd : 195 ∣ a) (ha : 0 < a) (H : Full a)
    (k : ℕ) (bound : 4*k ≤ 3*a) :
    ∃ y ≤ k, k ≤ y+3 ∧ (k < 9 → k ≤ y+1) ∧ Paid a y := by
  by_cases h : 31 ≤ k
  · exact ⟨k, le_rfl, by omega, by omega, H k h bound⟩
  let l : List ℕ := [39,15,13,5,3,1]
  have hs : ordered 195 195 l = true := by decide +kernel
  have test : ∀ t : Fin 31, ∃ y : Fin 31, y.val ≤ t.val ∧ t.val ≤ y.val+3 ∧
      (t.val < 9 → t.val ≤ y.val+1) ∧ (mask l).testBit y.val = true := by decide +kernel
  obtain ⟨y,h1,h2,h3,h4⟩ := test ⟨k, by omega⟩
  exact ⟨y.val,h1,h2,h3, pay hs hd ha (ofMask (ofOrdered hs).1 _ h4)⟩

private theorem lastDigit {a r t : ℕ} (hd : 195 ∣ a) (ha : 3315 ≤ a) (H : Full a)
    (pr : r.Prime) (hr : 17 ≤ r) (hnd : ¬ r ∣ a)
    (ht : 31 ≤ t) (hb : t + 6*r ≤ 2*a) : Paid (a*r) t := by
  let k := (t-31)/r
  have h1 : r*k + (t-31)%r = t-31 := Nat.div_add_mod _ _
  have h2 := Nat.mod_lt (t-31) pr.pos
  have h3 := Nat.mul_le_mul_right k (show 4 ≤ r by omega)
  obtain ⟨y,hy,h4,h5,hy'⟩ := nearby hd (by omega) H k (by omega)
  have h6 := Nat.mul_le_mul_left r hy
  have hx : 4*(t-r*y) ≤ 3*a := by
    by_cases hk : k < 9
    · have h7 := Nat.mul_le_mul_left r (h5 hk)
      rw [Nat.mul_add, Nat.mul_one] at h7
      omega
    · have h7 := Nat.mul_le_mul_left r h4
      have h8 := Nat.mul_le_mul_left r (show 9 ≤ k by omega)
      rw [Nat.mul_add, Nat.mul_comm r 3] at h7
      rw [Nat.mul_comm r 9] at h8
      omega
  obtain ⟨u,hu,hu'⟩ := H (t-r*y) (by omega) hx
  obtain ⟨v,hv,hv'⟩ := hy'
  obtain ⟨s,hs,he⟩ := combine (by omega) pr hnd (dvd_refl a) (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  rw [Nat.mul_comm a r]
  exact ⟨s,hs,by rw [he,hu',hv']; omega⟩

private lemma estimateT {n w t m x : ℕ} (hx : 1 < x)
    (ht : x ≤ t)
    (hab : 2*(n*t^m) < w*sigmaPE t m) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := t) (by omega) m)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/-- Peel a prime power off a ratio bound for a shorter suffix. -/
private lemma tighten {n w p e b j : ℕ} (hb : 1 < b) (hp : b ≤ p)
    (h : 2*(n*p^e)*(b-1)^j < (w*sigmaPE p e)*b^j) :
    2*n*(b-1)^(j+1) < w*b^(j+1) := by
  have hw := sigma_bound (a := b-1) (p := p) (by omega) e
  rw [show b-1+1=b by omega] at hw
  apply Nat.lt_of_mul_lt_mul_right (a := p^e)
  calc
    _ = (b-1) * (2*(n*p^e)*(b-1)^j) := by ring
    _ < (b-1) * ((w*sigmaPE p e)*b^j) :=
      Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = w*b^j * ((b-1)*sigmaPE p e) := by ring
    _ ≤ w*b^j * (b*p^e) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma sigmaLower (p e : ℕ) : p^e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => rw [sigmaPE]; omega

private lemma defDown {n w p e : ℕ}
    (h : w*sigmaPE p e < 2*(n*p^e)) : w < 2*n := by
  by_contra! hh
  have hx := Nat.mul_le_mul hh (sigmaLower p e)
  rw [Nat.mul_assoc] at hx
  exact (not_le_of_gt h) hx

/-- The last two prime powers have total exponent at most six. -/
private def pairs : List (ℕ × ℕ) :=
  [(1,1), (1,2), (1,3), (1,4), (1,5), (2,2), (2,3), (2,4), (3,3)]

private def atBit (m t u : ℕ) := t % m * m + u % m

private def mark (m k l width pos : ℕ) :=
  (List.range (m-1)).foldr (fun x acc =>
    acc ||| (List.range (m-1)).foldr (fun y bits =>
      bits ||| (1 <<< (width * atBit m ((x+1)^k*(y+1)^l)
         (sigmaPE (x+1) k*sigmaPE (y+1) l) + pos))) 0) 0

private def possible (t u : ℕ) : Bool :=
  pairs.any fun z => [16,9,5,7,11,13].all fun m =>
    (mark m z.1 z.2 1 0).testBit (atBit m t u)

private def rejected (_ t u : ℕ) := !possible t u

/-- This only proposes a modular inverse. The certificate checks its residue directly. -/
private def inverse (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, u, _ => u
  | n+1, a, b, u, v =>
    if b = 0 then u else inverse m n b (a%b) v ((u+m-((a/b)*v)%m)%m)

private def witness (A S t : ℕ) : ℕ :=
  let g := S.gcd (2*A)
  let L := S/g
  let a := (2*A)/g
  ((L-(t/g)%L)*inverse L 128 L a 0 1)%L

private def barred (a A S t : ℕ) : Bool :=
  let g := S.gcd (2*A)
  let R := witness A S t
  let L := S/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % S == 0) &&
    (Nat.ble (10^21) (A*R) || Nat.blt 0 a && (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected a T ((2*A*T+t)/S)))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 61 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 && x%17 != 0 && x%19 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def first (u v w z i : ℕ) :=
  15*13^u*19^v*23^w*31^z*59^i

private def firstSum (u v w z i : ℕ) :=
  24*sigmaPE 13 u*sigmaPE 19 v*sigmaPE 23 w*sigmaPE 31 z*sigmaPE 59 i

private def cut (A S p : ℕ) :=
  Nat.ble (10^21) (A*p^3) || Nat.ble (S*p^3) (2*A*(p-1)^3)

private def testPrime (A S p : ℕ) :=
  cut A S p || [1,2,3,4,5].all fun j =>
    let B := A*p^j
    let V := S*sigmaPE p j
    Nat.ble (10^21) (B*p^2) || Nat.ble (2*B) V || barred 1 B V 30

private def test (u v w z i : ℕ) :=
  let A := first u v w z i
  let S := firstSum u v w z i
  Nat.ble (10^21) (A*61^3) || Nat.ble (2*A) S || barred 0 A S 30 ||
    ((u == 1 || cut A S 3400) &&
      (choices (if u = 1 then 183 else 3400)).all (testPrime A S))

private def row (u v w : ℕ) :=
  [1,2,3,4,5].all fun z => [1,2,3,4,5].all fun i => test u v w z i

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
private lemma one : ∀ a : Fin 1, ∀ b c : Fin 6, row (a.val+1) (b.val+1) (c.val+1) = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
private lemma two : ∀ a : Fin 1, ∀ b c : Fin 6, row (a.val+2) (b.val+1) (c.val+1) = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
private lemma three : ∀ a : Fin 1, ∀ b c : Fin 6, row (a.val+3) (b.val+1) (c.val+1) = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
private lemma rest : ∀ a : Fin 4, ∀ b c : Fin 6, row (a.val+4) (b.val+1) (c.val+1) = true :=
  by decide +kernel

private lemma joined {α : Type} (xs : List α) (f : α → ℕ) {x : α} {i : ℕ}
    (hx : x ∈ xs) (hb : (f x).testBit i = true) :
    (xs.foldr (fun y z => z ||| f y) 0).testBit i = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Or.inr hb
    · exact Or.inl (ih hm)

private lemma sigmaMod {p q m : ℕ} (h : p ≡ q [MOD m]) (e : ℕ) :
    sigmaPE p e ≡ sigmaPE q e [MOD m] := by
  induction e with
  | zero => rfl
  | succ e ih => exact ih.add (h.pow (e+1))

private lemma markOK {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 43 ≤ p) (hq' : 43 ≤ q) (hm : 1 < m) (hm' : m ≤ 37)
    (k l width pos : ℕ) :
    (mark m k l width pos).testBit
      (width * atBit m (p^k*q^l) (sigmaPE p k*sigmaPE q l) + pos) = true := by
  have residue {x : ℕ} (h : x.Prime) (h' : 43 ≤ x) :
      x%m - 1 ∈ List.range (m-1) ∧ x%m - 1 + 1 ≡ x [MOD m] := by
    have hn : x%m ≠ 0 := by
      intro he
      rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero he) with rfl | rfl <;> omega
    have hb := Nat.mod_lt x (by omega : 0 < m)
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    rw [show x%m-1+1=x%m by omega]
    exact Nat.mod_mod _ _
  obtain ⟨mp,ep⟩ := residue hp hp'
  obtain ⟨mq,eq⟩ := residue hq hq'
  have et : ((p%m-1+1)^k * (q%m-1+1)^l)%m = (p^k*q^l)%m := (ep.pow k).mul (eq.pow l)
  have eu : (sigmaPE (p%m-1+1) k * sigmaPE (q%m-1+1) l)%m =
      (sigmaPE p k*sigmaPE q l)%m := (sigmaMod ep k).mul (sigmaMod eq l)
  unfold mark
  refine joined _ _ mp ?_
  refine joined _ _ mq ?_
  unfold atBit
  rw [et,eu]
  simp [Nat.testBit_shiftLeft]

private lemma possibleSorted {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp' : 43 ≤ p) (hq' : 43 ≤ q)
    (hk : 1 ≤ k) (hkl : k ≤ l) (hs : k+l ≤ 6) :
    possible (p^k*q^l) (sigmaPE p k*sigmaPE q l) = true := by
  have mem : (k,l) ∈ pairs := by simp [pairs]; omega
  refine List.any_eq_true.mpr ⟨(k,l),mem,List.all_eq_true.mpr ?_⟩
  intro m hm
  simp at hm
  have minmax : 1 < m ∧ m ≤ 37 := by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simpa only [one_mul, Nat.add_zero] using markOK hp hq hp' hq' minmax.1
    minmax.2 k l 1 0

private lemma possibleOK {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp' : 43 ≤ p) (hq' : 43 ≤ q)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hs : k+l ≤ 6) :
    possible (p^k*q^l) (sigmaPE p k*sigmaPE q l) = true := by
  rcases le_total k l with h | h
  · exact possibleSorted hp hq hp' hq' hk h hs
  · rw [Nat.mul_comm (p^k),Nat.mul_comm (sigmaPE p k)]
    exact possibleSorted hq hp hq' hp' hl h (by omega)

private lemma barred_sound {a A S t T W : ℕ} (h : barred a A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W)
    (hok : 0 < a → rejected a T W ≠ true) : False := by
  have hm : S ∣ 2*A*T+t := by
    rw [hd]
    exact dvd_mul_right _ _
  have hg : S.gcd (2*A) ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right S (2*A)) T)).mp
      (dvd_trans (Nat.gcd_dvd_left S (2*A)) hm)
  simp only [barred, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false,
    Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨hr,hr'⟩,hn⟩ := h
  have hpos : 0 < S := by
    by_contra! hm
    rw [show S = 0 by omega, Nat.zero_div] at hr
    omega
  have hx : 2*A*T+t ≡ 2*A*witness A S t+t [MOD S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := S / S.gcd (2*A)
  have hy := Nat.ModEq.cancel_left_div_gcd hpos (Nat.ModEq.add_right_cancel' t hx)
  change T % L = witness A S t % L at hy
  rw [Nat.mod_eq_of_lt hr] at hy
  have hw : witness A S t ≤ T := by rw [← hy]; exact Nat.mod_le _ _
  rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hn
  obtain ⟨ha,hsmall⟩ := hn.resolve_left
    (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hT))
  have hcap : T ≤ 10^21 / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hT.le)
  have hj : T/L < 10^21 / A / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hcap)
  have hh := hsmall (T/L) (List.mem_range.mpr hj)
  have hval : witness A S t + L * (T/L) = T := by rw [← hy, Nat.mod_add_div]
  change (Nat.ble (10^21) (A * (witness A S t + L*(T/L))) ||
    rejected a (witness A S t + L*(T/L)) ((2*A*(witness A S t + L*(T/L))+t)/S)) = true at hh
  rw [hval, hd, Nat.mul_div_cancel_left _ hpos, Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok ha (hh.resolve_left (not_le_of_gt hT))

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 61 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 61) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩, rem 17 (by decide) (by decide)⟩, rem 19 (by decide) (by decide)⟩

private lemma checkedRows {u v w z i : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (h : first u v w z i * 61^3 < 10^21) :
    test u v w z i = true := by
  have low {a b c d f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ z) (hf : f ≤ i) : first a b c d f * 61^3 < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) h
    unfold first
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) (Nat.pow_le_pow_right (by decide) ha)) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) hf)
  have limits : u ≤ 7 ∧ v ≤ 6 ∧ w ≤ 6 ∧ z ≤ 5 ∧ i ≤ 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (not_le_of_gt (low h hv hw hz hi)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu h hw hz hi)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv h hz hi)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw h hi)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hz h)) (by decide)
  have ht : row u v w = true := by
    by_cases h1 : u = 1
    · have hrow := one ⟨u-1, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simpa only [Nat.sub_add_cancel (show 1 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] using hrow
    by_cases h2 : u = 2
    · have hrow := two ⟨u-2, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simpa only [Nat.sub_add_cancel (show 2 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] using hrow
    by_cases h3 : u = 3
    · have hrow := three ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simpa only [Nat.sub_add_cancel (show 3 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] using hrow
    have hrow := rest ⟨u-4, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
    simpa only [Nat.sub_add_cancel (show 4 ≤ u by omega), Nat.sub_add_cancel hv,
      Nat.sub_add_cancel hw] using hrow
  simp only [row,List.all_eq_true] at ht
  exact ht z (by simp; omega) i (by simp; omega)

/-- All three remaining primes are ≥ x. Abundance rules out either cutoff. -/
private lemma notCut {A S p q r j k l x : ℕ}
    (hx : 1 < x) (hp : x ≤ p) (hq : p ≤ q) (hr : q ≤ r)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : A*p^j*q^k*r^l < 10^21)
    (hab : 2*(A*p^j*q^k*r^l) < S*sigmaPE p j*sigmaPE q k*sigmaPE r l) :
    cut A S x ≠ true := by
  have xl : x ≤ p^j := hp.trans (grows (by omega) hj)
  have yl : x ≤ q^k := (hp.trans hq).trans (grows (by omega) hk)
  have zl : x ≤ r^l := ((hp.trans hq).trans hr).trans (grows (by omega) hl)
  have sz : A*x^3 < 10^21 := by
    rw [show A*x^3 = A*x*x*x by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left A xl) yl) zl) hsize
  have ratio : 2*A*(x-1)^3 < S*x^3 :=
    tighten hx hp (tighten hx (hp.trans hq) (estimateT hx ((hp.trans hq).trans hr) hab))
  intro h
  simp only [cut,Bool.or_eq_true,Nat.ble_eq] at h
  exact h.elim (not_le_of_gt sz) (not_le_of_gt ratio)

set_option maxHeartbeats 700000 in
private lemma checkTail {p q r u v w z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 61 ≤ p) (hq : p ≤ q) (hr : q ≤ r) (hx : u ≠ 1 ∨ p < 183)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : first u v w z i*p^j*q^k*r^l < 10^21)
    (hdef : firstSum u v w z i*sigmaPE p j*sigmaPE q k < 2*(first u v w z i*p^j*q^k))
    (he : 2*(first u v w z i*p^j*q^k*r^l)+30 =
      firstSum u v w z i*sigmaPE p j*sigmaPE q k*sigmaPE r l) : False := by
  let A := first u v w z i
  let S := firstSum u v w z i
  let B := A*p^j
  let V := S*sigmaPE p j
  have lo : 155858235 ≤ A :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 15 (grows (by decide : 0 < 13) hu))
      (grows (by decide : 0 < 19) hv)) (grows (by decide : 0 < 23) hw))
      (grows (by decide : 0 < 31) hz)) (grows (by decide : 0 < 59) hi)
  have hB : 0 < B := Nat.mul_pos (by omega : 0 < A) (pow_pos pp.pos _)
  have jl := hp.trans (grows pp.pos hj)
  have kl := hq.trans (grows pq.pos hk)
  have ll := (hq.trans hr).trans (grows pr.pos hl)
  have sz : B*p^2 < 10^21 := by
    rw [show B*p^2 = B*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left B kl) ll) hsize
  have small : A*61^3 < 10^21 := by
    rw [show A*61^3 = A*61*61^2 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left A jl) (Nat.pow_le_pow_left hp 2)) sz
  have hsum : k+l ≤ 6 := by
    by_contra! h
    have ht : 61^7 ≤ q^k*r^l := by
      refine le_trans (Nat.pow_le_pow_right (by decide) h) ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hp.trans hq) _) (Nat.pow_le_pow_left
        ((hp.trans hq).trans hr) _)
    rw [Nat.mul_assoc _ (q^k)] at hsize
    exact not_le_of_gt hsize (le_trans (by decide : 10^21 ≤ 155858235*61*61^7)
      (Nat.mul_le_mul (Nat.mul_le_mul lo jl) ht))
  have hj' : j ≤ 5 := by
    by_contra! h
    have ht : 61^6 ≤ p^j := (Nat.pow_le_pow_left hp 6).trans (Nat.pow_le_pow_right pp.pos h)
    exact not_le_of_gt sz (le_trans (by decide : 10^21 ≤ 155858235*61^6*61^2)
      (Nat.mul_le_mul (Nat.mul_le_mul lo ht) (Nat.pow_le_pow_left hp 2)))
  have db : V < 2*B := defDown hdef
  have da : S < 2*A := defDown db
  have ok := checkedRows hu hv hw hz hi small
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq,
    List.all_eq_true] at ok
  rcases ok with ((h|h)|h)|⟨bound,table⟩
  · exact not_le_of_gt small h
  · exact not_le_of_gt da h
  · apply barred_sound (T := p^j*q^k*r^l)
      (W := sigmaPE p j*sigmaPE q k*sigmaPE r l) h (by change 0 < A; omega)
    · simpa only [Nat.mul_assoc] using hsize
    · simpa only [Nat.mul_assoc] using he
    · intro hzero; omega
  have pos : 2*(A*p^j*q^k*r^l) < S*sigmaPE p j*sigmaPE q k*sigmaPE r l := by
    exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by decide : 0 < 30)) he
  have lim : p < (if u = 1 then 183 else 3400) := by
    split
    · omega
    · by_contra! h
      exact notCut (by decide : 1 < 3400) h hq hr hj hk hl hsize pos (bound.resolve_left ‹u ≠ 1›)
  have rowp := table p (choice pp hp lim)
  rw [testPrime,Bool.or_eq_true,List.all_eq_true] at rowp
  have good := rowp.resolve_left (notCut (by omega) (le_refl p) hq hr hj hk hl hsize pos)
  have current := good j (by simp; omega)
  change ((Nat.ble (10^21) (B*p^2) || Nat.ble (2*B) V) || barred 1 B V 30) = true at current
  simp only [Bool.or_eq_true,Nat.ble_eq] at current
  rcases current with (h|h)|h
  · exact not_le_of_gt sz h
  · exact not_le_of_gt db h
  · apply barred_sound (T := q^k*r^l) (W := sigmaPE q k*sigmaPE r l) h hB
    · simpa only [B,A,Nat.mul_assoc] using hsize
    · simpa only [B,A,V,S,Nat.mul_assoc] using he
    · intro _
      simp [rejected,possibleOK pq pr (by omega) (by omega) hk hl hsum]

private def value (b c d a p q r u v w z i j k l : ℕ) :=
  15*13^u*b^v*c^w*d^z*a^i*p^j*q^k*r^l

private def total (b c d a p q r u v w z i j k l : ℕ) :=
  24*sigmaPE 13 u*sigmaPE b v*sigmaPE c w*sigmaPE d z*sigmaPE a i*sigmaPE p j*sigmaPE q k*sigmaPE r l

private def Residual (b c d a p u : ℕ) : Prop :=
  b = 17 ∨ b = 19 ∧ c = 23 ∧ (d = 29 ∨ d = 31 ∧
    (a = 37 ∨ a = 41 ∨ a = 59 ∧ (u ≠ 1 ∨ p < 183)))

private lemma ratio {b c d a p q r u v w z i j k l B C D A P Q R : ℕ}
    (hB : B+1 ≤ b) (hC : C+1 ≤ c) (hD : D+1 ≤ d) (hA : A+1 ≤ a)
    (hP : P+1 ≤ p) (hQ : Q+1 ≤ q) (hR : R+1 ≤ r) :
    15*12*B*C*D*A*P*Q*R * total b c d a p q r u v w z i j k l ≤
      24*13*(B+1)*(C+1)*(D+1)*(A+1)*(P+1)*(Q+1)*(R+1) *
      value b c d a p q r u v w z i j k l := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl (15*24)) (sigma_bound (p := 13) (a := 12) (by decide) u))
      (sigma_bound hB v)) (sigma_bound hC w)) (sigma_bound hD z)) (sigma_bound hA i))
      (sigma_bound hP j)) (sigma_bound hQ k)) (sigma_bound hR l)
  unfold total value
  convert hm using 1 <;> ring

private lemma ratios {b c d a p q r u v w z i j k l : ℕ}
    (hb : 17 ≤ b) (hc : b+2 ≤ c) (hd : c+2 ≤ d) (ha : d+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hab : 2 * value b c d a p q r u v w z i j k l < total b c d a p q r u v w z i j k l) :
    c < 75 ∧ d < 190 ∧
    4 * (total b c d a p q r u v w z i j k l - 2 * value b c d a p q r u v w z i j k l) ≤
      3 * value b c d a p q r u v w z i j k l := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hm := ratio (u := u) (v := v) (w := w) (z := z) (i := i) (j := j) (k := k) (l := l)
      (by omega : 16+1 ≤ b) (by omega : 74+1 ≤ c) (by omega : 74+1 ≤ d)
      (by omega : 74+1 ≤ a) (by omega : 74+1 ≤ p) (by omega : 74+1 ≤ q)
      (by omega : 74+1 ≤ r)
    norm_num at hm
    omega
  · by_contra! h
    have hm := ratio (u := u) (v := v) (w := w) (z := z) (i := i) (j := j) (k := k) (l := l)
      (by omega : 16+1 ≤ b) (by omega : 18+1 ≤ c) (by omega : 189+1 ≤ d)
      (by omega : 189+1 ≤ a) (by omega : 189+1 ≤ p) (by omega : 189+1 ≤ q)
      (by omega : 189+1 ≤ r)
    norm_num at hm
    omega
  · have hm := ratio (u := u) (v := v) (w := w) (z := z) (i := i) (j := j) (k := k) (l := l)
      (by omega : 16+1 ≤ b) (by omega : 18+1 ≤ c) (by omega : 18+1 ≤ d)
      (by omega : 18+1 ≤ a) (by omega : 18+1 ≤ p) (by omega : 18+1 ≤ q)
      (by omega : 18+1 ≤ r)
    norm_num at hm
    omega

private lemma minPow {c p e : ℕ} (hc : c ≤ p) (hp : 0 < p) (he : 1 ≤ e) :
    c ≤ p^e := hc.trans (grows hp he)

private lemma sizes {b c d a p q r u v w z i j k l : ℕ}
    (hb : 17 ≤ b) (hc : b+2 ≤ c) (hd : c+2 ≤ d) (ha : d+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value b c d a p q r u v w z i j k l < 10^21) (cx : c < 75) (dx : d < 190) :
    124*(c+1) ≤ 3*(15*13^u*b^v) ∧
    124*(d+1) ≤ 3*(15*13^u*b^v*c^w) ∧
    124*(a+1) ≤ 3*(15*13^u*b^v*c^w*d^z) ∧
    124*(p+1) ≤ 3*(15*13^u*b^v*c^w*d^z*a^i) ∧
    124*(q+1) ≤ 3*(15*13^u*b^v*c^w*d^z*a^i*p^j) ∧
    20534684625 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k ∧
    (2 ≤ l → 124*(r+1) ≤ 3*(15*13^u*b^v*c^w*d^z*a^i*p^j*q^k)) := by
  have h1 : 195 ≤ 15*13^u := Nat.mul_le_mul_left 15 (grows (by decide : 0 < 13) hu)
  have h2 : 3315 ≤ 15*13^u*b^v :=
    Nat.mul_le_mul h1 (minPow (by omega : 17 ≤ b) (by omega) hv)
  have h3 : 62985 ≤ 15*13^u*b^v*c^w :=
    Nat.mul_le_mul h2 (minPow (by omega : 19 ≤ c) (by omega) hw)
  have h4 : 1322685 ≤ 15*13^u*b^v*c^w*d^z :=
    Nat.mul_le_mul h3 (minPow (by omega : 21 ≤ d) (by omega) hz)
  have h5 : 30421755 ≤ 15*13^u*b^v*c^w*d^z*a^i :=
    Nat.mul_le_mul h4 (minPow (by omega : 23 ≤ a) (by omega) hi)
  have h6 : 760543875 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j :=
    Nat.mul_le_mul h5 (minPow (by omega : 25 ≤ p) (by omega) hj)
  have h7 : 20534684625 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k :=
    Nat.mul_le_mul h6 (minPow (by omega : 27 ≤ q) (by omega) hk)
  refine ⟨by omega, by omega, ?_, ?_, ?_, h7, ?_⟩
  · have maxa : a < 6000 := by
      by_contra! h
      have m4 : 7936110000 ≤ 15*13^u*b^v*c^w*d^z*a^i :=
        Nat.mul_le_mul h4 (minPow (by omega : 6000 ≤ a) (by omega) hi)
      have m5 : 47616660000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j :=
        Nat.mul_le_mul m4 (minPow (by omega : 6000 ≤ p) (by omega) hj)
      have m6 : 285699960000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k :=
        Nat.mul_le_mul m5 (minPow (by omega : 6000 ≤ q) (by omega) hk)
      have m7 : 1714199760000000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k*r^l :=
        Nat.mul_le_mul m6 (minPow (by omega : 6000 ≤ r) (by omega) hl)
      exact not_le_of_gt bound (le_trans (by decide) m7)
    omega
  · have maxp : p < 40000 := by
      by_contra! h
      have m5 : 1216870200000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j :=
        Nat.mul_le_mul h5 (minPow (by omega : 40000 ≤ p) (by omega) hj)
      have m6 : 48674808000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k :=
        Nat.mul_le_mul m5 (minPow (by omega : 40000 ≤ q) (by omega) hk)
      have m7 : 1946992320000000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k*r^l :=
        Nat.mul_le_mul m6 (minPow (by omega : 40000 ≤ r) (by omega) hl)
      exact not_le_of_gt bound (le_trans (by decide) m7)
    omega
  · have maxq : q < 2000000 := by
      by_contra! h
      have m6 : 1521087750000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k :=
        Nat.mul_le_mul h6 (minPow (by omega : 2000000 ≤ q) (by omega) hk)
      have m7 : 3042175500000000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k*r^l :=
        Nat.mul_le_mul m6 (minPow (by omega : 2000000 ≤ r) (by omega) hl)
      exact not_le_of_gt bound (le_trans (by decide) m7)
    omega
  · intro h2l
    have maxr : r < 1000000 := by
      by_contra! h
      have m7 : 20534684625000000000000 ≤ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k*r^l :=
        Nat.mul_le_mul h7 ((Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) h2l))
      exact not_le_of_gt bound (le_trans (by decide) m7)
    omega

private theorem lowerRatio {p e : ℕ} (he : 1 ≤ e) :
    (p+1)*p^e ≤ p*sigmaPE p e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    have h := Nat.mul_le_mul_left p (sigmaLower p e)
    rw [← pow_succ'] at h
    omega

/-- In the 37 and 41 branches the first seven distinct primes alone force
abundance. Adding multiplicities only increases their divisor ratio. -/
private theorem early {u v w z i a : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z) (hi : 1 ≤ i)
    (hd : 24*sigmaPE 13 u*sigmaPE 19 v*sigmaPE 23 w*sigmaPE 31 z*sigmaPE a i <
      2*(15*13^u*19^v*23^w*31^z*a^i)) (ha : a = 37 ∨ a = 41) : False := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (lowerRatio (p := 13) hu) (lowerRatio (p := 19) hv)) (lowerRatio (p := 23) hw))
    (lowerRatio (p := 31) hz)) (lowerRatio (p := a) hi)
  rcases ha with rfl|rfl <;> ring_nf at h hd <;> omega

private theorem payBig {A W r l t : ℕ} (ha : 20534684625 ≤ A) (full : Full A)
    (hA : 195 ∣ A) (hW : 24 ∣ W) (hdef : W < 2*A)
    (hr : 17 ≤ r) (pr : r.Prime) (hnd : ¬ r ∣ A) (hl : 1 ≤ l)
    (hcap : 2 ≤ l → 124*(r+1) ≤ 3*A)
    (ht : 31 ≤ t) (he : 2*(A*r^l)+t = W*sigmaPE r l)
    (hex : 4*t ≤ 3*(A*r^l)) : Paid (A*r^l) t := by
  by_cases h : 2 ≤ l
  · exact extend (by omega) pr hnd (hcap h) full l t ht hex
  have hd : W+6 ≤ 2*A := by omega
  have hm := Nat.mul_le_mul_right r hd
  rw [Nat.add_mul, Nat.mul_assoc 2] at hm
  rw [show l = 1 by omega, pow_one, sigmaPE, sigmaPE, pow_one, Nat.mul_add, Nat.mul_one] at he
  rw [show l = 1 by omega, pow_one]
  exact lastDigit hA (by omega) full pr hr hnd ht (by omega)

private lemma tiny {n t : ℕ} (hd : 195 ∣ n) (hn : 0 < n) (ho : Odd n)
    (ht : t < 31) (he : 24 ∣ 2*n+t) (h30 : t = 30 → Paid n 30) : Paid n t := by
  have odd := Nat.odd_iff.mp ho
  have small : t = 6 ∨ t = 18 ∨ t = 30 := by
    have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 195) hd
    have h12 : 12 ∣ 2*n+t := dvd_trans (by decide : 12 ∣ 24) he
    clear hd he
    omega
  let l : List ℕ := [13,5,3,1]
  have hs : ordered 195 195 l = true := by decide +kernel
  rcases small with rfl|rfl|rfl
  · exact pay hs hd hn (ofMask (ofOrdered hs).1 6 (by decide +kernel))
  · exact pay hs hd hn (ofMask (ofOrdered hs).1 18 (by decide +kernel))
  · exact h30 rfl

private lemma pay30 {s n : ℕ} (hs : s = 3315 ∨ s = 2471235)
    (hd : s ∣ n) (hn : 0 < n) : Paid n 30 := by
  rcases hs with rfl|rfl
  · have h : ordered 3315 3315 [17,13] = true := by decide +kernel
    exact pay h hd hn (ofMask (ofOrdered h).1 30 (by decide +kernel))
  · have h : ordered 2471235 2471235 [29,1] = true := by decide +kernel
    exact pay h hd hn (ofMask (ofOrdered h).1 30 (by decide +kernel))

set_option maxHeartbeats 1200000 in
private theorem notWeird {b c d a p q r u v w z i j k l : ℕ}
    (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (casework : Residual b c d a p u)
    (hb : 17 ≤ b) (hc : b+2 ≤ c) (hd : c+2 ≤ d) (ha : d+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value b c d a p q r u v w z i j k l < 10^21)
    (odd : Odd (value b c d a p q r u v w z i j k l))
    (weird : (value b c d a p q r u v w z i j k l).Weird)
    (proper : ∀ e ∈ (value b c d a p q r u v w z i j k l).properDivisors, e.Deficient) : False := by
  have p13 : Nat.Prime 13 := by decide
  have hn13 : ¬ 13 ∣ 15 := by decide
  have past13 {t : ℕ} (pt : t.Prime) (ht : 17 ≤ t) : ¬ t ∣ 15*13^u :=
    ndvd_mul2 pt (fun h => not_le_of_gt (show 15 < t by omega) (Nat.le_of_dvd (by decide) h))
      (ndvd_pow pt p13 (by omega))
  have hnb := past13 pb hb
  have pastb {t : ℕ} (pt : t.Prime) (ht : b+2 ≤ t) : ¬ t ∣ 15*13^u*b^v :=
    ndvd_mul2 pt (past13 pt (by omega)) (ndvd_pow pt pb (by omega))
  have hnc := pastb pc hc
  have pastc {t : ℕ} (pt : t.Prime) (ht : c+2 ≤ t) : ¬ t ∣ 15*13^u*b^v*c^w :=
    ndvd_mul2 pt (pastb pt (by omega)) (ndvd_pow pt pc (by omega))
  have hnd := pastc pd hd
  have pastd {t : ℕ} (pt : t.Prime) (ht : d+2 ≤ t) : ¬ t ∣ 15*13^u*b^v*c^w*d^z :=
    ndvd_mul2 pt (pastc pt (by omega)) (ndvd_pow pt pd (by omega))
  have hna := pastd pa ha
  have pasta {t : ℕ} (pt : t.Prime) (ht : a+2 ≤ t) : ¬ t ∣ 15*13^u*b^v*c^w*d^z*a^i :=
    ndvd_mul2 pt (pastd pt (by omega)) (ndvd_pow pt pa (by omega))
  have hnp := pasta pp hp
  have pastp {t : ℕ} (pt : t.Prime) (ht : p+2 ≤ t) : ¬ t ∣ 15*13^u*b^v*c^w*d^z*a^i*p^j :=
    ndvd_mul2 pt (pasta pt (by omega)) (ndvd_pow pt pp (by omega))
  have hnq := pastp pq hq
  have pastq {t : ℕ} (pt : t.Prime) (ht : q+2 ≤ t) : ¬ t ∣ 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k :=
    ndvd_mul2 pt (pastp pt (by omega)) (ndvd_pow pt pq (by omega))
  have hnr := pastq pr hr
  let A := 15*13^u*b^v*c^w*d^z*a^i*p^j*q^k
  let W := 24*sigmaPE 13 u*sigmaPE b v*sigmaPE c w*sigmaPE d z*sigmaPE a i*sigmaPE p j*sigmaPE q k
  let n := value b c d a p q r u v w z i j k l
  let t := total b c d a p q r u v w z i j k l
  have sigA : ∑ f ∈ A.divisors, f = W := by
    unfold A W
    rw [sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow pd hnd, sig_mul_pow pc hnc, sig_mul_pow pb hnb, sig_mul_pow p13 hn13,
      show (∑ f ∈ (15:ℕ).divisors, f) = 24 by decide +kernel]
  have hsig : ∑ f ∈ n.divisors, f = t := by
    change ∑ f ∈ (A*r^l).divisors, f = W*sigmaPE r l
    rw [sig_mul_pow pr hnr, sigA]
  have hn : 0 < n := by
    have h : n%2 = 1 := Nat.odd_iff.mp odd
    omega
  have hab : 2*n < t := by
    have h : n < ∑ f ∈ n.properDivisors, f := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨cx,dx,hbig⟩ := ratios hb hc hd ha hp hq hr hab
  obtain ⟨capC,capD,capA,capP,capQ,hmin,capR⟩ :=
    sizes hb hc hd ha hp hq hr hu hv hw hz hi hj hk hl bound cx dx
  have hpos : 0 < A := lt_of_lt_of_le (by decide : 0 < 20534684625) hmin
  have hlt : A < n := by
    have hr2 : 2 ≤ r^l := pr.two_le.trans (grows pr.pos hl)
    have h := Nat.mul_le_mul_left A hr2
    change A < A*r^l
    omega
  have defA : W < 2*A := by
    rw [← sigA]
    exact lowDef hpos (dvd_mul_right A (r^l)) hlt proper
  have defB : 24*sigmaPE 13 u*sigmaPE b v*sigmaPE c w*sigmaPE d z*sigmaPE a i < 2*(15*13^u*b^v*c^w*d^z*a^i) :=
    defDown (defDown defA)
  let x := t-2*n
  have he : 2*n+x = t := Nat.add_sub_of_le hab.le
  have base : Full (15*13^u*b^v*c^w*d^z*a^i) ∧ (x = 30 → Paid n 30) := by
    rcases casework with rfl | ⟨rfl,rfl,rfl|⟨rfl,casesA⟩⟩
    · obtain ⟨div,pos,f⟩ := core17 hu hv
      have f1 := extend pos pc hnc capC f w
      have f2 := extend (Nat.mul_pos pos (pow_pos pc.pos _)) pd hnd capD f1 z
      refine ⟨extend (Nat.mul_pos (Nat.mul_pos pos (pow_pos pc.pos _)) (pow_pos pd.pos _))
        pa hna capA f2 i, fun _ => pay30 (Or.inl (rfl : 3315 = 3315)) ?_ hn⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _) _) _) _) _
    · obtain ⟨div,pos,f⟩ := core29 hu hv hw hz
      refine ⟨extend pos pa hna capA f i, fun _ => pay30 (Or.inr (rfl : 2471235 = 2471235)) ?_ hn⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left div _) _) _) _
    · rcases casesA with h|h|⟨rfl,hx⟩
      · exact (early hu hv hw hz hi defB (Or.inl h)).elim
      · exact (early hu hv hw hz hi defB (Or.inr h)).elim
      refine ⟨(core59 hu hv hw hz hi).2.2, ?_⟩
      intro h
      rw [h] at he
      exact (checkTail pp pq pr hp (by omega) (by omega) hx hu hv hw hz hi hj hk hl
        bound defA he).elim
  have posB : 0 < 15*13^u*b^v*c^w*d^z*a^i := by
    have := pb.pos
    have := pc.pos
    have := pd.pos
    have := pa.pos
    positivity
  have fullP := extend posB pp hnp capP base.1 j
  have fullQ := extend (Nat.mul_pos posB (pow_pos pp.pos j)) pq hnq capQ fullP k
  have dA : 195 ∣ A := by
    have d13 : 195 ∣ 15*13^u := Nat.mul_dvd_mul_left 15 (pow_dvd_pow (13 : ℕ) hu)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d13 _) _) _) _) _) _
  have dW : 24 ∣ W := by
    unfold W
    simp only [Nat.mul_assoc]
    exact dvd_mul_right _ _
  have paid : Paid n x := by
    by_cases hx : 31 ≤ x
    · exact payBig hmin fullQ dA dW defA (by omega) pr hnr hl capR hx he hbig
    · refine tiny (dvd_mul_of_dvd_left dA (r^l)) hn odd (lt_of_not_ge hx) ?_ base.2
      rw [he]
      exact dvd_mul_of_dvd_left dW _
  obtain ⟨s,hs,hs'⟩ := paid
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact hs'))

/-- An elementary decomposition for this implication, with the tail kept as a list. -/
private def Tail (xs : List (ℕ × ℕ)) (c : ℕ) : Prop :=
  xs.foldr (fun x rest lo =>
    lo ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) c

private def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

private def productOf (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun (p,e) => p ^ e).prod

private lemma tail_map (f : ℕ → ℕ) (L : List ℕ) : ∀ c : ℕ, L.Pairwise (· < ·) →
    (∀ p ∈ L, c ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < f p) →
    Tail (L.map (fun p => (p, f p))) c := by
  induction L with
  | nil => intro c _ _; trivial
  | cons p L ih =>
    intro c hpw h
    rw [List.pairwise_cons] at hpw
    obtain ⟨h1,h2,h3,h4⟩ := h p List.mem_cons_self
    have hpo : Odd p := h2.odd_of_ne_two (by omega)
    refine ⟨h1, h3, h2, hpo, h4, ?_⟩
    apply ih (p + 2) hpw.2
    intro q hq
    obtain ⟨-, q2, q3, q4⟩ := h q (List.mem_cons_of_mem _ hq)
    have hlt := hpw.1 q hq
    have hqo := q2.odd_of_ne_two (by omega)
    refine ⟨?_, q2, q3, q4⟩
    rw [Nat.odd_iff] at hpo hqo
    omega

private lemma smallPrime {d : ℕ} (h : d.Prime) (hd : d < 49) :
    d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨
    d = 23 ∨ d = 29 ∨ d = 31 ∨ d = 37 ∨ d = 41 ∨ d = 43 ∨ d = 47 := by
  have hall : ∀ x : Fin 49, x.val.Prime →
      x.val ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ) := by
    decide +kernel
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hall ⟨d,hd⟩ h

private lemma primeLower {p : ℕ} (pp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) : 17 ≤ p := by
  by_contra! h
  have := smallPrime pp (by omega)
  omega

set_option maxHeartbeats 500000 in
private lemma factor {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10)
    (h9 : ¬ 9 ∣ n) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n)
    (h13 : 13 ∣ n) (e5 : n.factorization 5 = 1) :
    ∃ (u : ℕ) (ys : List (ℕ × ℕ)), 1 ≤ u ∧ ys.length = 7 ∧ Tail ys 17 ∧
      Valid ([(3,1),(5,1),(13,u)] ++ ys) ∧ n = productOf ([(3,1),(5,1),(13,u)] ++ ys) := by
  have hodd := Nat.odd_iff.mp ho
  have hn : n ≠ 0 := fun h => h9 (h.symm ▸ dvd_zero _)
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p13 : Nat.Prime 13 := by decide
  have e3 : n.factorization 3 = 1 := by
    have low := p3.factorization_pos_of_dvd hn h3
    have high : ¬ 2 ≤ n.factorization 3 := fun h => h9 ((p3.pow_dvd_iff_le_factorization hn).mpr h)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge high)) low
  let u := n.factorization 13
  have hu : 1 ≤ u := p13.factorization_pos_of_dvd hn h13
  let S := n.primeFactors \ {3,5,13}
  have hsub : ({3,5,13} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨p3,h3,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨p5,h5,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨p13,h13,hn⟩
  have hcard : S.card = 7 := by
    unfold S
    rw [Finset.card_sdiff_of_subset hsub, hc]
    decide
  let L := S.sort
  have hsp : L.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have facts : ∀ p ∈ L, 17 ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < n.factorization p := by
    intro p hp
    have hp' : p ∈ S := (Finset.mem_sort _).mp hp
    simp only [S, Finset.mem_sdiff,Nat.mem_primeFactors,Finset.mem_insert,
      Finset.mem_singleton,not_or] at hp'
    obtain ⟨⟨pp, dvd, -⟩,h3',h5',h13'⟩ := hp'
    have low : 17 ≤ p := primeLower pp
      (fun h => Nat.zero_ne_one ((Nat.mod_eq_zero_of_dvd (h ▸ dvd : 2 ∣ n)).symm.trans hodd))
      h3' h5' (fun h => h7 (h ▸ dvd)) (fun h => h11 (h ▸ dvd)) h13'
    exact ⟨low,pp,lt_of_lt_of_le (by decide : 2 < 17) low,pp.factorization_pos_of_dvd hn dvd⟩
  let f := fun p : ℕ => (p,n.factorization p)
  refine ⟨u,L.map f,hu,by simp [L,hcard],tail_map _ L 17 hsp facts,?_,?_⟩
  · constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact p3
        · exact p5
        · exact p13
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact (facts p hp).2.1
    · rw [List.pairwise_append]
      refine ⟨?_, by rw [List.pairwise_map]; exact hsp, ?_⟩
      · simp [List.pairwise_cons]
      · intro x hx y hy
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
        have hp' := (facts p hp).1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact lt_of_lt_of_le (by decide : 3 < 17) hp'
        · exact lt_of_lt_of_le (by decide : 5 < 17) hp'
        · exact lt_of_lt_of_le (by decide : 13 < 17) hp'
  · have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
        ∏ p ∈ ({3,5,13} : Finset ℕ), p ^ n.factorization p = n := by
      unfold S
      rw [Finset.prod_sdiff hsub]
      exact hprod
    have hL : ((L.map f).map (fun (p,e) => p ^ e)).prod =
        ∏ p ∈ S, p ^ n.factorization p := by
      have hset : L.toFinset = S := Finset.sort_toFinset _ _
      rw [List.map_map, ← hset, List.prod_toFinset _ (S.sort_nodup _)]
      rfl
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton, e3, e5] at hsplit
    unfold productOf
    rw [List.map_append,List.prod_append,hL]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact hsplit.symm.trans (mul_comm _ _)

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def Hypotheses : Prop :=
  (Closes [(3, 1, true), (5, 1, true), (13, 1, false)] 21 7 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false)] 25 6 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false)] 33 5 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (43, 1, false)] 45 3 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (47, 1, false)] 49 3 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false)] 55 3 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false)] 61 4 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false)] 183 3 (10 ^ 21))

private lemma candidates {p : ℕ} (pp : p.Prime) (hp : 33 ≤ p) (hp' : p < 61) :
    p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 := by
  have test : ∀ x : Fin 61, x.val.Prime → 33 ≤ x.val →
      x.val = 37 ∨ x.val = 41 ∨ x.val = 43 ∨ x.val = 47 ∨ x.val = 53 ∨ x.val = 59 :=
    by decide +kernel
  exact test ⟨p,hp'⟩ pp hp

set_option maxHeartbeats 900000 in
private theorem finish (input : Hypotheses) (n : ℕ) (bound : n < 10^21)
    (odd : Odd n) (ab : n.Abundant) (deficient : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (_h25 : ¬ 25 ∣ n) (h11 : ¬ 11 ∣ n)
    (h13 : 13 ∣ n) (e5 : n.factorization 5 = 1) :
    n.Pseudoperfect := by
  by_contra hnot
  have weird : n.Weird := ⟨ab,hnot⟩
  obtain ⟨h21,h25,h33,h43,h47,h53,h61,h59⟩ := input
  obtain ⟨u,ys,hu,len,tail,valid,pr⟩ := factor odd h3 hc h9 h5 h7 h11 h13 e5
  rcases ys with _ | ⟨⟨b,v⟩, _ | ⟨⟨c,w⟩, _ | ⟨⟨d,z⟩, _ | ⟨⟨a,i⟩, _ |
    ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ | ⟨⟨r,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp only [Tail, List.foldr_cons, List.foldr_nil] at tail
  obtain ⟨hb, hb', pb, ob, hv, hc, hc', pc, oc, hw, hd, hd', pd, od, hz,
    ha, ha', pa, oa, hi, hp, hp', pp, op, hj, hq, hq', pq, oq, hk, hr, hr', pr', or', hl, -⟩ := tail
  change 1 ≤ v at hv
  change 1 ≤ w at hw
  change 1 ≤ z at hz
  change 1 ≤ i at hi
  let terms : List (ℕ × ℕ) :=
    [(3,1),(5,1),(13,u),(b,v),(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)]
  have pass {slots : List (ℕ × ℕ × Bool)} {low rem : ℕ}
      (h : Closes slots low rem (10^21)) (xs ys : List (ℕ × ℕ))
      (he : xs ++ ys = terms)
      (hx : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
      (hy : Tail ys low) (hl : ys.length = rem) : False := by
    have hv : Valid (xs ++ ys) := by rw [he]; exact valid
    have heq : productOf (xs ++ ys) = n := by rw [he]; exact pr.symm
    have hf := h xs ys ⟨hx,hy,hl⟩ hv
    change productOf (xs ++ ys) < 10^21 → (productOf (xs ++ ys)).Weird →
      (∀ e ∈ (productOf (xs ++ ys)).properDivisors, e.Deficient) → False at hf
    rw [heq] at hf
    exact hf bound weird deficient
  have hcase : Residual b c d a p u := by
    unfold Residual
    by_cases b21 : 21 ≤ b
    · exfalso
      refine pass h21 [(3,1),(5,1),(13,u)] [(b,v),(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu]
      · exact ⟨b21,hb',pb,ob,hv,hc,hc',pc,oc,hw,hd,hd',pd,od,hz,ha,ha',pa,oa,hi,
          hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    have eb : b = 17 ∨ b = 19 := by have := smallPrime pb (by omega); omega
    rcases eb with h|rfl
    · exact Or.inl h
    refine Or.inr ⟨rfl,?_⟩
    by_cases c25 : 25 ≤ c
    · exfalso
      refine pass h25 [(3,1),(5,1),(13,u),(19,v)] [(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv]
      · exact ⟨c25,hc',pc,oc,hw,hd,hd',pd,od,hz,ha,ha',pa,oa,hi,
          hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    have ec : c = 23 := by have := smallPrime pc (by omega); omega
    subst c
    refine ⟨rfl,?_⟩
    by_cases d33 : 33 ≤ d
    · exfalso
      refine pass h33 [(3,1),(5,1),(13,u),(19,v),(23,w)] [(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw]
      · exact ⟨d33,hd',pd,od,hz,ha,ha',pa,oa,hi,
          hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    have ed : d = 29 ∨ d = 31 := by have := smallPrime pd (by omega); omega
    rcases ed with h|rfl
    · exact Or.inl h
    refine Or.inr ⟨rfl,?_⟩
    by_cases a61 : 61 ≤ a
    · exfalso
      refine pass h61 [(3,1),(5,1),(13,u),(19,v),(23,w),(31,z)] [(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw,hz]
      · exact ⟨a61,ha',pa,oa,hi,hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    rcases candidates pa ha (lt_of_not_ge a61) with e|e|rfl|rfl|rfl|rfl
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exfalso
      refine pass h43 [(3,1),(5,1),(13,u),(19,v),(23,w),(31,z),(43,i)]
        [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw,hz,hi]
      · exact ⟨hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    · exfalso
      refine pass h47 [(3,1),(5,1),(13,u),(19,v),(23,w),(31,z),(47,i)]
        [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw,hz,hi]
      · exact ⟨hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    · exfalso
      refine pass h53 [(3,1),(5,1),(13,u),(19,v),(23,w),(31,z),(53,i)]
        [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw,hz,hi]
      · exact ⟨hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    · refine Or.inr (Or.inr ⟨rfl,?_⟩)
      by_cases eu : u = 1
      · subst u
        by_cases p183 : 183 ≤ p
        · exfalso
          refine pass h59 [(3,1),(5,1),(13,1),(19,v),(23,w),(31,z),(59,i)]
            [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
          · norm_num [hv,hw,hz,hi]
          · exact ⟨p183,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
        exact Or.inr (lt_of_not_ge p183)
      exact Or.inl eu
  have heq : n = value b c d a p q r u v w z i j k l := by
    rw [pr]
    simp only [productOf, value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq] at bound odd weird deficient
  exact notWeird pb pc pd pa pp pq pr' hcase hb hc hd ha hp hq hr hu hv hw hz hi hj hk hl
    bound odd weird deficient

end OddWeirdAfterThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact OddWeirdAfterThirteen.finish
