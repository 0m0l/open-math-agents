import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-
# Five further primes after 3⁸ · 7ᵘ · 19ᵛ · 23ʸ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906) on odd weird numbers below 10²¹.
The four given hypotheses cover first prime 43 or 47, first prime at
least 53 with exponent one on 7, and first prime at least 63 with exponent
at least two on 7. We apply them directly. This leaves 37 and 41, plus
53, 59 and 61 when the exponent on 7 is at least two.

The proper divisors of 20070099 represent every sum from 46 through
17719295. Coprime factors supply residue representatives for raising
the exponents of 7, 19 and 23. A digit argument extends this interval from
46 through half the final number n. When the excess σ(n) - 2n lies in
the interval, the complementary proper divisors sum to n.

Below 46, the only missing sums are 2, 5, 6, 14, 15 and 18.
Each of 27, 19, 23 and 21 divides the seed and none divides a missing
sum. We can discard any prefix whose divisor sum has one of these factors.

For a prefix a with two primes left, deficiency of its extension by the next
prime power pᵉ implies w < (2a-w)p, where w = σ(a). Since a·p² < 10²¹,
the search may require a·w² < 10²¹·(2a-w)² at this step.

Write n = a·sˡ for its largest prime s and put w = σ(a), h = 2a - w.
Primitivity gives h > 0, while abundance implies hs < 2a. If l = 1, a small
excess must equal w mod h. If l ≥ 2, such an excess forces s = 1 + ⌊w/h⌋,
and the first two base-s digits give the excess as w(1+s) mod s².

The proof tests size or abundance bounds at the ends of the four
candidate lists with limits 140, 180, 430 and 2000. The lemma growOK shows
that the lists cover every relevant prime and exponent. Kernel reduction
checks the finite calculations.

The interval and modular arguments adapt @sturdy4days' earlier work at
https://lefttosolve.com/r/96509, https://lefttosolve.com/r/96512,
https://lefttosolve.com/r/96458 and https://lefttosolve.com/r/96422.
The five-prime search follows our related conditional case for 7, 23, 29
with given 37 and 43 hypotheses. The divisor-sum, coprimality, complement
and disjoint-union lemmas adapt @tic-top's 311 case and the work it cites.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FiveLarger4778

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 37 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || w%27 == 0 || w%19 == 0 || w%23 == 0 || w%21 == 0 ||
    next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (skip : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) || skip x ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)

private def stageR (q a w : ℕ) : Bool :=
  Nat.ble (10^21*(2*a-w)^2) (a*w^2) || grow 0 2000 (fun _ => false) finish q a w

private def stageQ := grow 1 430 (fun _ => false) stageR

private def stageP := grow 2 180 (fun _ => false) stageQ

/-- These four alternatives are given in the hypotheses. -/
private def covered (u x : ℕ) : Bool :=
  x == 43 || x == 47 || (u == 1 && Nat.ble 53 x) || Nat.ble 63 x

private def stageX (u v y : ℕ) := enter (grow 3 140 (covered u) stageP) 35
  (6561*7^u*19^v*23^y) (9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y)

private def row (u : ℕ) : Bool :=
  [1,2,3,4,5].all fun v => [1,2,3,4,5].all (stageX u v)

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
  [6690033, 2867157, 2230011, 1056321, 955719, 872613, 743337, 352107, 318573, 290871, 247779,
   150903, 124659, 117369, 106191, 96957, 82593, 50301, 45927, 41553, 39123, 35397, 32319,
   27531, 16767, 15309, 13851, 13041, 11799, 10773, 9177, 6561, 5589, 5103, 4617, 4347, 3933,
   3591, 3059, 2187, 1863, 1701, 1539, 1449, 1311, 1197, 729, 621, 567, 513, 483, 437, 399,
   243, 207, 189, 171, 161, 133, 81, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]

private theorem seedFull : Full 20070099 := by
  have h : ordered 20070099 20070099 seed = true := by decide +kernel
  have hsum : seed.sum = 17719341 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 20070099 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 20070099 20070099 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

/-- For the four fixed primes we use residue representatives in a fixed coprime factor. -/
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

private lemma padStep {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 20070099 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 20070099)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) : Ready (6561*7^u*19^v*23^y) := by
  have r0 : Ready 20070099 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 1701 19 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)

  have he : 6561*7^u*19^v*23^y =
      20070099*7^(u-1)*19^(v-1)*23^(y-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift (row 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (row 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (row 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (row 4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (row 5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (row 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (row 7 = true) := ⟨by decide +kernel⟩

private lemma walkOK {l : List ℕ} {cut test : ℕ → Bool} {p : ℕ}
    (ord : l.Pairwise (· ≤ ·)) (hm : p ∈ l)
    (allowed : ∀ x ≤ p, cut x = false)
    (h : walk cut test l = true) : test p = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [walk, allowed _ (le_refl _)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · rw [walk, allowed _ (le _ hmem)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact ih tail hmem h.2

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private lemma stageOK {u v y : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 7) (hv : 1 ≤ v) (hv' : v ≤ 5)
    (hy : 1 ≤ y) (hy' : y ≤ 5) :
    stageX u v y = true := by
  have hr : row u = true := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert1.down
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega)

private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ¬ 27 ∣ w ∧ ¬ 19 ∣ w ∧ ¬ 23 ∣ w ∧ ¬ 21 ∣ w

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, fun d => h.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.2.2 (dvd_mul_of_dvd_left d _)⟩
  have hg : p^e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! hh
  have hx := Nat.mul_le_mul hh hg
  rw [Nat.mul_assoc] at hx
  exact (not_le_of_gt h.1) hx

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases need with ⟨h1,h2,h3,h4,h5⟩
  exact h.resolve_left (by have hh := not_le_of_gt h1; tauto)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 37 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 37) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {skip : ℕ → Bool}
    {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 37 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 4)
    (fresh : skip p = false)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim skip next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have allow : ∀ x ≤ p, cutAt n w m x = false := by
    intro x hx
    have b : n*x^(m+2) < 10^21 := calc
      _ = n*x*x^(m+1) := by ring
      _ ≤ n*p^e*p^(m+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hx.trans (grows pp.pos he))) (Nat.pow_le_pow_left hx _)
      _ < _ := bound
    simp only [cutAt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
    exact ⟨b,fun h1 => ab x h1 hx⟩
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp h
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have top := walkOK ord (choice pp hp' low) allow hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or, fresh, Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private def value (f p q r s u v y z i j k l : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k*s^l

private def total (f p q r s u v y z i j k l : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private lemma limits {f p q r s u v y z i j k l : ℕ}
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l) :
    10 * (total f p q r s u v y z i j k l - 2 * value f p q r s u v y z i j k l) ≤
      5 * value f p q r s u v y z i j k l := by
  have hr' :
      6561*6*18*22*36^5 * total f p q r s u v y z i j k l ≤
      9841*7*19*23*37^5 * value f p q r s u v y z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (6561*9841)
        (sigma_bound (p := 7) (a := 6) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) y))
        (sigma_bound (p := f) (a := 36) (by omega) z))
        (sigma_bound (p := p) (a := 36) (by omega) i))
        (sigma_bound (p := q) (a := 36) (by omega) j))
        (sigma_bound (p := r) (a := 36) (by omega) k))
        (sigma_bound (p := s) (a := 36) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hr'
  omega

private lemma estimateF {n w f p q r s z i j k l x : ℕ} (hx : 1 < x)
    (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := f) (by omega) z)
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma sizes {f p q r s u v y z i j k l : ℕ}
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y z i j k l < 10^21) :
    u ≤ 7 ∧ v ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 ∧ i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hZ : 37 ≤ f^z := le_trans hf (grows (by omega) hz)
  have hI : 37 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 37 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 37 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 37 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^8 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7^8*19*23*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hx) hV) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 19^6 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19^6*23*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hx) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 23^6 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23^6*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hx) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ f^z :=
      le_trans (Nat.pow_le_pow_left hf _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37^5*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hx) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37^5*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hx) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37*37^5*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hx) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37*37*37^5*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hJ) hx) hL)
    omega

/-- Deficiency persists through the next prime power. If two prime factors
remain, the next prime must exceed w/(2a-w), yet its square must fit. -/
private lemma pairRoom {a w p e : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (bound : a*p^e*p < 10^21) (hw : w*sigmaPE p e < 2*(a*p^e)) :
    a*w^2 < 10^21*(2*a-w)^2 := by
  obtain ⟨k,rfl⟩ : ∃ k, e = k+1 := ⟨e-1,by omega⟩
  have low : p^k ≤ sigmaPE p k := by
    cases k with
    | zero => simp [sigmaPE]
    | succ k => rw [sigmaPE]; omega
  have lt : w < (2*a-w)*p := by
    have low' : w*(p^k+p^(k+1)) < 2*(a*p^(k+1)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right low _))
        (by simpa only [sigmaPE] using hw)
    have h : w+w*p < 2*a*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := p^k)
      convert low' using 1 <;> ring
    rw [Nat.sub_mul]
    omega
  have hb : a*p^2 < 10^21 := by
    rw [sq, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grows hp
      (by omega : 1 ≤ k+1)))) bound
  have hpos : 0 < 2*a-w := by
    by_contra! hn
    rw [show 2*a-w = 0 by omega, Nat.zero_mul] at lt
    omega
  calc
    _ ≤ a*((2*a-w)*p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _)
    _ = a*p^2*(2*a-w)^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hb (by positivity)

private def prefixN (f p q r u v y z i j k : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k

private def prefixW (f p q r u v y z i j k : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k

private lemma checked {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hleft : covered u f = false)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l)
    (need : Needed (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k)) :
    finish r (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k) = true := by
  obtain ⟨hu',hv',hy',hz',hi',hj',hk'⟩ := sizes hf hp hq hr hs hu hv hy hz hi hj hk hl bound
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 6561*7^u*19^v*23^y*f^z
  let b := 9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have dF := neededDown (p := f) (e := z) dB
  have sF := enterOK (x := 35) (next := grow 3 140 (covered u) stageP) dF
    (stageOK hu hu' hv hv' hy hy')
  have bF : a*f^(3+1) < 10^21 := calc
    _ = a*f*f*f*f := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have sB := growOK (m := 3) (lim := 140) (skip := covered u)
    (next := stageP) pf hf hf hz hz'
    hleft bF dB (fun x h1 hx =>
      estimateF h1 hx (by omega) (by omega) (by omega) (by omega) hab) sF
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK (m := 2) (lim := 180) (skip := fun _ => false)
    (next := stageQ) pp hp (by omega) hi hi'
    rfl bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 430) (skip := fun _ => false)
    (next := stageR) pq hq (by omega) hj hj'
    rfl bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  have ok := pairRoom (a := a*p^i*q^j) (w := b*sigmaPE p i*sigmaPE q j)
    (by omega : 0 < r) hk (by simpa only [zero_add, pow_one] using bR) need.1
  unfold stageR at cQ
  rw [bleFalse.mpr ok, Bool.false_or] at cQ
  exact growOK (m := 0) (lim := 2000) (skip := fun _ => false)
    (next := finish) pr hr (by omega) hk hk'
    rfl bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 17000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 600000000 ≤ a*p^i := le_trans (by decide : 600000000 ≤ 17000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 22000000000 ≤ a*p^i*q^j := le_trans (by decide : 22000000000 ≤ 600000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 800000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 800000000000 ≤ 22000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 17000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 600000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 22000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000000*1300000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega

private lemma sigmaPE_pos (s e : ℕ) : 1 ≤ sigmaPE s e := by
  induction e with
  | zero => exact le_refl _
  | succ e ih => rw [sigmaPE]; omega

private lemma twoDigits (s e : ℕ) :
    sigmaPE s (e+2) = 1+s+s^2*sigmaPE s e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE, ih, sigmaPE]
    ring

/-- An excess below the coefficient w forces the last prime into a single
division interval, provided its exponent is at least two. -/
private lemma lastSquare {a w s e t h : ℕ} (hs : 37 ≤ s)
    (hw : 45 < w) (hh : h+w = 2*a) (ht : t ≤ 45)
    (he : w*sigmaPE s (e+2) = 2*(a*s^(e+2))+t)
    (upper : h*s < 2*a) :
    (w*(2+w/h)) % ((1+w/h)^2) = t := by
  have lo : w < h*s := by
    by_contra! hle
    have low : 1 + s^(e+1) + s^(e+2) ≤ sigmaPE s (e+2) := by
      rw [sigmaPE, sigmaPE]
      exact Nat.add_le_add_right (Nat.add_le_add_right (sigmaPE_pos s e) _) _
    have bad : w+2*(a*s^(e+2)) ≤ w*sigmaPE s (e+2) := calc
      _ = w + (h+w)*s^(e+2) := by rw [hh]; ring
      _ = w + h*s*s^(e+1) + w*s^(e+2) := by ring
      _ ≤ w + w*s^(e+1) + w*s^(e+2) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) _
      _ = w*(1+s^(e+1)+s^(e+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left w low
    omega
  have div : w / h = s-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]; omega
    · rw [show s-1+1=s by omega, Nat.mul_comm]; exact lo
  have eq : w*(1+s) + s^2*(w*sigmaPE s e) = t + s^2*(2*a*s^e) := by
    rw [twoDigits] at he
    calc
      _ = w*(1+s+s^2*sigmaPE s e) := by ring
      _ = _ := by rw [he]; ring
  have congr := congrArg (fun z => z % (s^2)) eq
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 37^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr

private lemma lastStage {a w r s l : ℕ}
    (hd : 20070099 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 45 := by omega
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega

  have exclude {d : ℕ} (h1 : d ∣ 20070099) (h2 : ¬ d ∣ t) : ¬ d ∣ w := by
    intro h3
    exact h2 (Nat.dvd_sub (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h1 hd) _) _))
  have info := test ⟨hw,exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega),exclude (by decide) (by omega)⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 45 < w := by
    have hx := estimateS (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+t := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : t < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      have h2 := Nat.mul_le_mul_right s ht
      omega
    have modEq : w%h = t := by
      nth_rw 1 [e1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
    change gap (w%h) = false at one
    rw [modEq, hg] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hg] at many
    contradiction

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 37 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))

private lemma noBase {p f u v y z : ℕ} (pf : f.Prime) (hf : 37 ≤ f)
    (pp : p.Prime) (hp : f+2 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y*f^z :=
  ndvd_mul2 pp (noFixed pp (by omega)) (ndvd_pow pp pf (by omega))

private lemma sig6561 : ∑ d ∈ (6561 : ℕ).divisors, d = 9841 := by
  exact (sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 8).trans (by decide)

private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (6561*7^u*19^v*23^y).divisors, d =
      9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h19 : ¬ 19 ∣ 6561*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 6561*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  rw [sig_mul_pow p23 h23, sig_mul_pow p19 h19,
    sig_mul_pow p7 (by decide), sig6561]

theorem notWeird {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hleft : covered u f = false)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hw : (value f p q r s u v y z i j k l).Weird)
    (proper : ∀ d ∈ (value f p q r s u v y z i j k l).properDivisors, d.Deficient) : False := by
  have hnf := noFixed (u := u) (v := v) (y := y) pf hf
  have hnp := noBase (u := u) (v := v) (y := y) (z := z) pf hf pp (by omega)
  have hnq : ¬ q ∣ 6561*7^u*19^v*23^y*f^z*p^i :=
    ndvd_mul2 pq (noBase pf hf pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pf hf pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase pf hf ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value f p q r s u v y z i j k l
  let w := total f p q r s u v y z i j k l
  let a := prefixN f p q r u v y z i j k
  let b := prefixW f p q r u v y z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hf1 := pf.pos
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
  obtain ⟨hfixed,hzero,h0⟩ := coreFull hu hv hy
  have before : 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k < 10^21 := by
    apply lt_of_le_of_lt _ bound
    change _ ≤ _*s^l
    exact Nat.le_mul_of_pos_right _ (pow_pos hs1 _)
  have baseLow := Nat.le_of_dvd hzero hfixed
  have cf := (caps (le_trans (by decide : 17000000 ≤ 20070099) baseLow)
    (by omega : 37 ≤ f) hp hq hr hz hi hj hk before).1
  have hB := extend hzero pf hnf cf h0 z
  have hbase : 20070099 ∣ 6561*7^u*19^v*23^y*f^z :=
    dvd_trans hfixed (dvd_mul_right _ _)
  have hpos : 0 < 6561*7^u*19^v*23^y*f^z := by positivity
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 17000000 ≤ 20070099) hb)
    (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pf pp pq pr hf hp hq hr hs hu hv hy hz hi hj hk hl hleft bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 20070099 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 37 ≤ r) hs hl cs hw' hab hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FiveLarger4778

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1
  intro closes known xs ys hm hpair
  obtain ⟨known43,known47,known53,known63⟩ := known
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hf, hf2, pf, oddf, hz, rest⟩ := hy
  by_cases e43 : f = 43
  · subst f
    exact known43 [(3,8),(7,u),(19,v),(23,y),(43,z)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,rest,rfl⟩ hpair
  by_cases e47 : f = 47
  · subst f
    exact known47 [(3,8),(7,u),(19,v),(23,y),(47,z)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,rest,rfl⟩ hpair
  by_cases e53 : u = 1 ∧ 53 ≤ f
  · exact known53 [(3,8),(7,u),(19,v),(23,y)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,⟨e53.2,hf2,pf,oddf,hz,rest⟩,rfl⟩ hpair
  by_cases e63 : 63 ≤ f
  · exact known63 [(3,8),(7,u),(19,v),(23,y)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,⟨e63,hf2,pf,oddf,hz,rest⟩,rfl⟩ hpair
  have hleft : FiveLarger4778.covered u f = false := by
    simp only [FiveLarger4778.covered, ← Bool.not_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
    omega
  have hlow : 37 ≤ f := by
    by_contra! h
    have test : ∀ m : Fin 37, 33 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact test ⟨f,h⟩ hf pf
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := rest
  suffices h : ∀ N : ℕ, N = FiveLarger4778.value f p q r s u v y z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FiveLarger4778.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact FiveLarger4778.notWeird pf pp pq pr ps hlow hp hq hr hs hu hv hy' hz hi hj hk hl hleft hN hw hprop
