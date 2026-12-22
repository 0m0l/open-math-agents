import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Seven primes from 33 after 3² · 7ᵘ · 23ᵛ

@sturdy4days proves this step of @AndrewRegnier's split
(https://github.com/lefttosolve2/open-math-agents/pull/245405).
This case falls under Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906) for a product below 10²¹.

The first new prime c is at least 37. A geometric bound gives
c < 100. If u = 1 then c = 37, since c ≥ 41 forces the first
four new primes to be at least 41, 43, 47, 53, contradicting
abundance. Use the seed 53613 in that case and 10143 for u ≥ 2.
Both seeds have a continuous interval of proper-divisor sums
from 47 through half the seed. For the small sums common to
both seeds it suffices to use the divisors of 1449.

Coprime residue representatives raise the fixed exponents,
then the digit argument extends the interval through half the
number. Below 47 the only possible gaps are
2, 5, 6, 14, 15, 18, 46.
A common divisor of twice a prefix and its divisor sum must
divide the final excess. Once that excess has been paid, the
remaining proper divisors have sum n.

Write n = a · sˡ for the largest prime s and put w = σ(a), h = 2a − w.
Primitivity gives h > 0 and abundance gives hs < 2a. A missing excess
must equal w mod h for l = 1. For l ≥ 2 it forces s = 1 + ⌊w/h⌋,
and the first two base-s digits give the excess as w(1+s) mod s².
The size test rules out the sole apparent residue 18 at s = 75
because a·s² already exceeds 10²¹.
The proof checks the cutoffs 63, 67, 71, 83, 101, 181 by kernel reduction.

Thanks to @billylubanski for desk notes 2517909 and 2518852 on
the small exceptional sums and final exponent split. The interval
arguments also use our cases https://lefttosolve.com/r/96592 and
https://lefttosolve.com/r/96593.

The digit and modular arguments adapt @sturdy4days' earlier cases
https://lefttosolve.com/r/96422, https://lefttosolve.com/r/96448,
https://lefttosolve.com/r/96511 and https://lefttosolve.com/r/96288
and our five-prime argument for 3⁸ · 7ᵘ · 23ᵛ · 37ʸ.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
See proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SevenFromThirtyThree

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18 || x == 46

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && (!gap ((w*(2+w/h))%((1+w/h)^2)) ||
      Nat.ble (10^21) (n*(1+w/h)^2)))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 37 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || Nat.ble 47 (Nat.gcd (2*n) w) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m (last+2) || (cutAt n w m lim &&
    walk (fun x => Nat.ble (last+2) x && cutAt n w m x) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim))

private def stageR := grow 0 181 finish

private def stageQ := grow 1 101 stageR

private def stageP := grow 2 83 stageQ

private def stageF := grow 3 71 stageP

private def stageD := grow 4 67 stageF

private def initial (u v : ℕ) := enter (grow 5 63 stageD) 35
  (3^2*7^u*23^v)
  (sigmaPE 3 2*sigmaPE 7 u*sigmaPE 23 v)

private def row (u : ℕ) : Bool :=
  [1, 2, 3, 4, 5, 6].all (initial u)

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 93) - 1
  ((mask l >>> 47) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 93) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 47 ≤ t → 10 * t ≤ 5 * a → Paid a t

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
    (hl : 47 ≤ t) (hu : t + 47 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 47)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 47 < l.sum - 93 by omega, decide_true, Bool.and_true,
    show 47 + (t - 47) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 47 ≤ t) (hu : t + 47 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 47 ≤ xs.sum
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
    (cap : 470 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 47 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 47 ≤ y) := by
      by_cases h : t < 47 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-47) q
        have hm := Nat.mod_lt (t-47) hq
        refine ⟨47 + (t-47)%q, (t-47)/q, by omega, by omega, by omega, Or.inr ?_⟩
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

private theorem seedTiny {n t : ℕ} (hd : 1449 ∣ n) (hn : 0 < n)
    (ht : t < 47) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [23, 21, 9, 7, 3, 1]
  have h : ordered 1449 1449 l = true := by decide +kernel
  have test : ∀ i : Fin 47, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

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

private lemma padStep {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2330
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
  have hy : 47 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 10143 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def seedSeven : List ℕ :=
  [3381, 1449, 1127, 483, 441, 207, 161, 147, 69, 63, 49, 23, 21, 9, 7, 3, 1]

private theorem seedSevenFull : Full 10143 := by
  have h : ordered 10143 10143 seedSeven = true := by decide +kernel
  have sum : seedSeven.sum = 7641 := by decide +kernel
  have cover : spans seedSeven seedSeven.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreSeven {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    Ready 10143 (3^2*7^u*23^v) := by
  have r0 : Ready 10143 10143 := ⟨dvd_refl _, by decide, seedSevenFull⟩
  have hp7 : Pads 207 7 :=
    ofPadTest (ds := [69, 23, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp7 (u-2)
  have hp23 : Pads 441 23 :=
    ofPadTest (ds := [63, 49, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have heq : 3^2*7^u*23^v = 10143*7^(u-2)*23^(v-1) := by
    nth_rw 1 [show u = 2+(u-2) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seedThirtySeven : List ℕ :=
  [17871, 7659, 5957, 2553, 2331, 1449, 851, 777, 483, 333, 259, 207, 161, 111, 69, 63, 37, 23, 21, 9, 7, 3, 1]

private theorem seedThirtySevenFull : Full 53613 := by
  have h : ordered 53613 53613 seedThirtySeven = true := by decide +kernel
  have sum : seedThirtySeven.sum = 41235 := by decide +kernel
  have cover : spans seedThirtySeven seedThirtySeven.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreThirtySeven {v g : ℕ} (hv : 1 ≤ v) (hg : 1 ≤ g) :
    Ready 53613 (3^2*7^1*23^v*37^g) := by
  have r0 : Ready 53613 53613 := ⟨dvd_refl _, by decide, seedThirtySevenFull⟩
  have hp23 : Pads 2331 23 :=
    ofPadTest (ds := [111, 63, 37, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have hp37 : Pads 1449 37 :=
    ofPadTest (ds := [69, 63, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp37 (g-1)
  have heq : 3^2*7^1*23^v*37^g = 53613*23^(v-1)*37^(g-1) := by
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show g = 1+(g-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert8 : PLift (row 8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert9 : PLift (row 9 = true) := ⟨by decide +kernel⟩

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

private lemma stageOK {u v : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 9)
    (hv : 1 ≤ v) (hv' : v ≤ 6) :
    initial u v = true := by
  have hr : row u = true := by
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert1.down
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
    · exact cert8.down
    · exact cert9.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega)

/-- A prefix can be discarded when its deficiency is nonpositive or when
its two components have a common divisor larger than every exceptional sum. -/
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ∀ d : ℕ, d ∣ 2*n → d ∣ w → d < 47

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, ?_⟩
  · have hg : p^e ≤ sigmaPE p e := by
      cases e with
      | zero => simp [sigmaPE]
      | succ e => rw [sigmaPE]; omega
    by_contra! hh
    have hx := Nat.mul_le_mul hh hg
    rw [Nat.mul_assoc] at hx
    exact (not_le_of_gt h.1) hx
  · intro d hd hw
    apply h.2 d
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_left hw _

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq] at h
  have hsmall := need.2 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hdef := need.1
  exact h.resolve_left (by omega)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 37 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 37) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,
    rem 3 (by decide) (by decide)⟩,rem 5 (by decide) (by decide)⟩,
    rem 7 (by decide) (by decide)⟩,rem 11 (by decide) (by decide)⟩,
    rem 13 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 37 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 5)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim next last n w = true) :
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
  have hstart := Bool.or_eq_true_iff.mp h
  rw [allow _ hp] at hstart
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp (hstart.resolve_left (by decide))
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have skipped : ∀ x ≤ p, (Nat.ble (last+2) x && cutAt n w m x) = false := by
    intro x hx
    rw [allow x hx, Bool.and_false]
  have top := walkOK ord (choice pp hp' low) skipped hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private def value (c d f p q r s u v g h z i j k l : ℕ) :=
  3^2*7^u*23^v*c^g*d^h*f^z*p^i*q^j*r^k*s^l

private def total (c d f p q r s u v g h z i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 23 v*
    sigmaPE c g*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private def prefixN (c d f p q r u v g h z i j k : ℕ) :=
  3^2*7^u*23^v*c^g*d^h*f^z*p^i*q^j*r^k

private def prefixW (c d f p q r u v g h z i j k : ℕ) :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 23 v*
    sigmaPE c g*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k

set_option maxHeartbeats 600000 in
private lemma limits {c d f p q r s u v g h z i j k l : ℕ}
    (hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value c d f p q r s u v g h z i j k l < total c d f p q r s u v g h z i j k l) :
    10 * (total c d f p q r s u v g h z i j k l - 2 * value c d f p q r s u v g h z i j k l) ≤
      5 * value c d f p q r s u v g h z i j k l := by
  have hr' : 20688139321344 * total c d f p q r s u v g h z i j k l ≤
      45852096655239 * value c d f p q r s u v g h z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 23) (a := 22) (by decide) v))
      (sigma_bound (p := c) (a := 36) (by omega) g))
      (sigma_bound (p := d) (a := 36) (by omega) h))
      (sigma_bound (p := f) (a := 36) (by omega) z))
      (sigma_bound (p := p) (a := 36) (by omega) i))
      (sigma_bound (p := q) (a := 36) (by omega) j))
      (sigma_bound (p := r) (a := 36) (by omega) k))
      (sigma_bound (p := s) (a := 36) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

private lemma estimateC {n w c d f p q r s g h z i j k l x : ℕ} (hx : 1 < x)
    (hc : x ≤ c) (hd : x ≤ d) (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*c^g*d^h*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE c g*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^7 < w*x^7 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := c) (by omega) g)
      (sigma_bound (a := x-1) (p := d) (by omega) h))
      (sigma_bound (a := x-1) (p := f) (by omega) z))
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^7)
  apply Nat.lt_of_mul_lt_mul_right (a := c^g*d^h*f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^7 * (w*sigmaPE c g*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateD {n w d f p q r s h z i j k l x : ℕ} (hx : 1 < x)
    (hd : x ≤ d) (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*d^h*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^6 < w*x^6 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := d) (by omega) h)
      (sigma_bound (a := x-1) (p := f) (by omega) z))
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^6)
  apply Nat.lt_of_mul_lt_mul_right (a := d^h*f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^6 * (w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateF {n w f p q r s z i j k l x : ℕ} (hx : 1 < x)
    (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := f) (by omega) z)
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/- Even infinite series for all prime powers give a ratio below two
once the first new prime reaches 100. -/
set_option maxHeartbeats 650000 in
private lemma firstBound {c d f p q r s u v g h z i j k l : ℕ}
    (_hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value c d f p q r s u v g h z i j k l < total c d f p q r s u v g h z i j k l) : c < 100 := by
  by_contra! bad
  have lim : 24606525184744536 * total c d f p q r s u v g h z i j k l ≤
      48300000000000000 * value c d f p q r s u v g h z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 23) (a := 22) (by decide) v))
      (sigma_bound (p := c) (a := 99) (by omega) g))
      (sigma_bound (p := d) (a := 99) (by omega) h))
      (sigma_bound (p := f) (a := 99) (by omega) z))
      (sigma_bound (p := p) (a := 99) (by omega) i))
      (sigma_bound (p := q) (a := 99) (by omega) j))
      (sigma_bound (p := r) (a := 99) (by omega) k))
      (sigma_bound (p := s) (a := 99) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/- With 7 to the first power, abundance forces the next prime to be 37. -/
set_option maxHeartbeats 650000 in
private lemma firstSeven {c d f p q r s v g h z i j k l : ℕ}
    (pc : c.Prime) (pf : f.Prime) (pp : p.Prime)
    (hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value c d f p q r s 1 v g h z i j k l < total c d f p q r s 1 v g h z i j k l) : c = 37 := by
  by_contra bad
  have c41 : 41 ≤ c := by
    by_contra! h
    have ht : ∀ i : Fin 41, 37 ≤ i.val → i.val.Prime → i.val = 37 := by decide +kernel
    exact bad (ht ⟨c,h⟩ hc pc)
  have f47 : 47 ≤ f := by
    by_contra! h
    have ht : ∀ i : Fin 47, 45 ≤ i.val → ¬ i.val.Prime := by decide +kernel
    exact ht ⟨f,h⟩ (show 45 ≤ f by omega) pf
  have p53 : 53 ≤ p := by
    by_contra! h
    have ht : ∀ i : Fin 53, 49 ≤ i.val → ¬ i.val.Prime := by decide +kernel
    exact ht ⟨p,h⟩ (show 49 ≤ p by omega) pp
  have lim : 976885059870720 * total c d f p q r s 1 v g h z i j k l ≤
      1943017767645240 * value c d f p q r s 1 v g h z i j k l := by
    have hx := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 9*sigmaPE 3 2 ≤ 13*3^2 by decide)
      (show 7*sigmaPE 7 1 ≤ 8*7^1 by decide))
      (sigma_bound (p := 23) (a := 22) (by decide) v))
      (sigma_bound (p := c) (a := 40) (by omega) g))
      (sigma_bound (p := d) (a := 42) (by omega) h))
      (sigma_bound (p := f) (a := 46) (by omega) z))
      (sigma_bound (p := p) (a := 52) (by omega) i))
      (sigma_bound (p := q) (a := 54) (by omega) j))
      (sigma_bound (p := r) (a := 56) (by omega) k))
      (sigma_bound (p := s) (a := 58) (by omega) l))
    unfold value total
    convert hx using 1 <;> ring
  omega

/- Lowering all varying primes to 37 gives a finite exponent box. -/
set_option maxHeartbeats 600000 in
private lemma sizes {c d f p q r s u v g h z i j k l : ℕ}
    (hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hg : 1 ≤ g) (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value c d f p q r s u v g h z i j k l < 10^21) :
    u ≤ 9 ∧ v ≤ 6 ∧ g ≤ 5 ∧ h ≤ 5 ∧ z ≤ 5 ∧ i ≤ 5 ∧ j ≤ 5 ∧ k ≤ 5 := by
  have low {a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
      (ha0 : a0 ≤ u) (ha1 : a1 ≤ v) (ha2 : a2 ≤ g) (ha3 : a3 ≤ h) (ha4 : a4 ≤ z) (ha5 : a5 ≤ i) (ha6 : a6 ≤ j) (ha7 : a7 ≤ k) (ha8 : a8 ≤ l) :
      3^2*7^a0*23^a1*37^a2*37^a3*37^a4*37^a5*37^a6*37^a7*37^a8 < 10^21 := by
    have sq {o t j : ℕ} (ho : 37 ≤ o) (hj : j ≤ t) : 37^j ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3^2 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 7) ha0))
      (Nat.pow_le_pow_right (by decide : 0 < 23) ha1))
      (sq (by omega : 37 ≤ c) ha2))
      (sq (by omega : 37 ≤ d) ha3))
      (sq (by omega : 37 ≤ f) ha4))
      (sq (by omega : 37 ≤ p) ha5))
      (sq (by omega : 37 ≤ q) ha6))
      (sq (by omega : 37 ≤ r) ha7))
      (sq (by omega : 37 ≤ s) ha8)) bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hg hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu h hg hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hg h hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hg hh h hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hg hh hz h hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hg hh hz hi h hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hg hh hz hi hj h hl)) (by decide)

set_option maxHeartbeats 900000 in
private lemma checked {c d f p q r s u v g h z i j k l : ℕ}
    (pc : c.Prime) (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hg : 1 ≤ g) (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value c d f p q r s u v g h z i j k l < 10^21)
    (hab : 2 * value c d f p q r s u v g h z i j k l < total c d f p q r s u v g h z i j k l)
    (need : Needed (prefixN c d f p q r u v g h z i j k) (prefixW c d f p q r u v g h z i j k)) :
    finish r (prefixN c d f p q r u v g h z i j k) (prefixW c d f p q r u v g h z i j k) = true := by
  obtain ⟨hu',hv',hg',hh',hz',hi',hj',hk'⟩ :=
    sizes hc hd hf hp hq hr hs hu hv hg hh hz hi hj hk hl bound
  have growd := grows (by omega : 0 < d) hh
  have growf := grows (by omega : 0 < f) hz
  have growp := grows (by omega : 0 < p) hi
  have growq := grows (by omega : 0 < q) hj
  have growr := grows (by omega : 0 < r) hk
  have grows := grows (by omega : 0 < s) hl
  let n := 3^2*7^u*23^v
  let w := sigmaPE 3 2*sigmaPE 7 u*sigmaPE 23 v
  have d6 : Needed (n*c^g*d^h*f^z*p^i*q^j*r^k) (w*sigmaPE c g*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k) := need
  have d5 := neededDown (p := r) (e := k) d6
  have d4 := neededDown (p := q) (e := j) d5
  have d3 := neededDown (p := p) (e := i) d4
  have d2 := neededDown (p := f) (e := z) d3
  have d1 := neededDown (p := d) (e := h) d2
  have d0 := neededDown (p := c) (e := g) d1
  have c0 := enterOK (x := 35) (next := grow 5 63 stageD) d0
    (stageOK hu hu' hv hv')
  have b0 : n*c^g*c^(5+1) < 10^21 := calc
    _ = n*c^g*c*c*c*c*c*c := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*c^g))
      (by omega : c ≤ d^h))
      (by omega : c ≤ f^z))
      (by omega : c ≤ p^i))
      (by omega : c ≤ q^j))
      (by omega : c ≤ r^k))
      (by omega : c ≤ s^l))
    _ < _ := bound
  have c1 := growOK (m := 5) (lim := 63) (next := stageD) pc hc (by omega)
    hg hg' b0 d1
    (fun x h1 hx => estimateC h1 hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hab) c0
  have b1 : n*c^g*d^h*d^(4+1) < 10^21 := calc
    _ = n*c^g*d^h*d*d*d*d*d := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*c^g*d^h))
      (by omega : d ≤ f^z))
      (by omega : d ≤ p^i))
      (by omega : d ≤ q^j))
      (by omega : d ≤ r^k))
      (by omega : d ≤ s^l))
    _ < _ := bound
  have c2 := growOK (m := 4) (lim := 67) (next := stageF) pd hd (by omega)
    hh hh' b1 d2
    (fun x h1 hx => estimateD h1 hx (by omega) (by omega) (by omega) (by omega) (by omega) hab) c1
  have b2 : n*c^g*d^h*f^z*f^(3+1) < 10^21 := calc
    _ = n*c^g*d^h*f^z*f*f*f*f := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*c^g*d^h*f^z))
      (by omega : f ≤ p^i))
      (by omega : f ≤ q^j))
      (by omega : f ≤ r^k))
      (by omega : f ≤ s^l))
    _ < _ := bound
  have c3 := growOK (m := 3) (lim := 71) (next := stageP) pf hf (by omega)
    hz hz' b2 d3
    (fun x h1 hx => estimateF h1 hx (by omega) (by omega) (by omega) (by omega) hab) c2
  have b3 : n*c^g*d^h*f^z*p^i*p^(2+1) < 10^21 := calc
    _ = n*c^g*d^h*f^z*p^i*p*p*p := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*c^g*d^h*f^z*p^i))
      (by omega : p ≤ q^j))
      (by omega : p ≤ r^k))
      (by omega : p ≤ s^l))
    _ < _ := bound
  have c4 := growOK (m := 2) (lim := 83) (next := stageQ) pp hp (by omega)
    hi hi' b3 d4
    (fun x h1 hx => estimateP h1 hx (by omega) (by omega) (by omega) hab) c3
  have b4 : n*c^g*d^h*f^z*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = n*c^g*d^h*f^z*p^i*q^j*q*q := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*c^g*d^h*f^z*p^i*q^j))
      (by omega : q ≤ r^k))
      (by omega : q ≤ s^l))
    _ < _ := bound
  have c5 := growOK (m := 1) (lim := 101) (next := stageR) pq hq (by omega)
    hj hj' b4 d5
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) c4
  have b5 : n*c^g*d^h*f^z*p^i*q^j*r^k*r^(0+1) < 10^21 := calc
    _ = n*c^g*d^h*f^z*p^i*q^j*r^k*r := by ring
    _ ≤ n*c^g*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (le_refl (n*c^g*d^h*f^z*p^i*q^j*r^k))
      (by omega : r ≤ s^l))
    _ < _ := bound
  have c6 := growOK (m := 0) (lim := 181) (next := finish) pr hr (by omega)
    hk hk' b5 d6
    (fun x h1 hx => estimateR h1 hx (by omega) hab) c5
  exact c6

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 25000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    470*(p+1) ≤ 5*a ∧ 470*(q+1) ≤ 5*(a*p^i) ∧
    470*(r+1) ≤ 5*(a*p^i*q^j) ∧ 470*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 900000000 ≤ a*p^i := le_trans (by decide : 900000000 ≤ 25000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 33000000000 ≤ a*p^i*q^j := le_trans (by decide : 33000000000 ≤ 900000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 1200000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1200000000000 ≤ 33000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 25000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 900000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 33000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1200000000000*1100000000 ≤ a*p^i*q^j*r^k*s^l :=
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
    (hw : 46 < w) (hh : h+w = 2*a) (ht : t ≤ 46)
    (he : w*sigmaPE s (e+2) = 2*(a*s^(e+2))+t)
    (upper : h*s < 2*a) :
    (1+w/h = s) ∧ (w*(2+w/h)) % ((1+w/h)^2) = t := by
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
  refine ⟨by omega, ?_⟩
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr

private lemma lastStage {a w r s l : ℕ}
    (hd : 1449 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 470*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (bound : a*s^l < 10^21) (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 ∨ t = 46 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 46 := by omega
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

  have need : Needed a w := by
    refine ⟨hw, ?_⟩
    intro d hd2 hdw
    have ht' : d ∣ t := by
      unfold t
      apply Nat.dvd_sub (dvd_mul_of_dvd_left hdw _)
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left hd2 _
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < t) ht') (by omega)
  have info := test need
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 46 < w := by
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
  · obtain ⟨baseEq,modEq⟩ := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false ∨ 10^21 ≤ a*(1+w/h)^2 at many
    rw [modEq, hg, baseEq] at many
    have lower := many.resolve_left (by decide)
    exact (not_le_of_gt bound) (lower.trans (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_right (by omega : 0 < s) (by omega))))

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma noFixed {p u v : ℕ} (pp : p.Prime) (hp : 37 ≤ p) :
    ¬ p ∣ 3^2*7^u*23^v :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := v) pp (by decide) (by omega)))

private lemma sigBase (u v : ℕ) :
    ∑ d ∈ (3^2*7^u*23^v).divisors, d = sigmaPE 3 2*sigmaPE 7 u*sigmaPE 23 v := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h7 : ¬ 7 ∣ 3^2 :=
    (ndvd_pow (p := 3) (e := 2) p7 p3 (by decide))
  have h23 : ¬ 23 ∣ 3^2*7^u :=
    (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := 2) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p23 p7 (by decide)))
  rw [sig_mul_pow p23 h23,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]

set_option maxHeartbeats 650000 in
theorem notWeird {c d f p q r s u v g h z i j k l : ℕ}
    (pc : c.Prime) (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hc : 37 ≤ c) (hd : c+2 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hg : 1 ≤ g) (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value c d f p q r s u v g h z i j k l < 10^21)
    (hw : (value c d f p q r s u v g h z i j k l).Weird)
    (proper : ∀ x ∈ (value c d f p q r s u v g h z i j k l).properDivisors, x.Deficient) : False := by
  have hnc : ¬ c ∣ 3^2*7^u*23^v :=
    (noFixed pc (by omega))
  have hnd : ¬ d ∣ 3^2*7^u*23^v*c^g :=
    (ndvd_mul2 pd (noFixed pd (by omega))
      (ndvd_pow pd pc (by omega)))
  have hnf : ¬ f ∣ 3^2*7^u*23^v*c^g*d^h :=
    (ndvd_mul2 pf (ndvd_mul2 pf (noFixed pf (by omega))
      (ndvd_pow pf pc (by omega)))
      (ndvd_pow pf pd (by omega)))
  have hnp : ¬ p ∣ 3^2*7^u*23^v*c^g*d^h*f^z :=
    (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pc (by omega)))
      (ndvd_pow pp pd (by omega)))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^2*7^u*23^v*c^g*d^h*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pc (by omega)))
      (ndvd_pow pq pd (by omega)))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*7^u*23^v*c^g*d^h*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pc (by omega)))
      (ndvd_pow pr pd (by omega)))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*7^u*23^v*c^g*d^h*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pc (by omega)))
      (ndvd_pow ps pd (by omega)))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value c d f p q r s u v g h z i j k l
  let w := total c d f p q r s u v g h z i j k l
  let a := prefixN c d f p q r u v g h z i j k
  let b := prefixW c d f p q r u v g h z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sig_mul_pow pd hnd, sig_mul_pow pc hnc, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hc1 := pc.pos
  have hd1 := pd.pos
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
  have hfixed : 1449 ∣ 3^2*7^u*23^v*c^g := by
    exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3^2))
      (pow_dvd_pow 7 hu)) (pow_dvd_pow 23 hv)) (dvd_mul_right _ _)
  have zeroC : 0 < 3^2*7^u*23^v*c^g := by positivity
  have startC : 53613 ≤ 3^2*7^u*23^v*c^g := by
    have small : 1449 ∣ 3^2*7^u*23^v :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3^2)) (pow_dvd_pow 7 hu))
        (pow_dvd_pow 23 hv)
    exact Nat.mul_le_mul (Nat.le_of_dvd (by positivity) small) (hc.trans (grows pc.pos hg))
  have fullC : Full (3^2*7^u*23^v*c^g) := by
    by_cases one : u = 1
    · subst u
      have only : c = 37 := firstSeven pc pf pp hc hd hf hp hq hr hs hab
      subst c
      exact (coreThirtySeven hv hg).2.2
    obtain ⟨base,pos,initial⟩ := coreSeven (by omega : 2 ≤ u) hv
    have small := Nat.le_of_dvd pos base
    have cb : c < 100 := firstBound hc hd hf hp hq hr hs hab
    exact extend pos pc hnc (by omega) initial g
  have capD : 470*(d+1) ≤ 5*(3^2*7^u*23^v*c^g) := by
    by_contra! bad
    have large : 530 ≤ d := by omega
    have grow {b e : ℕ} (hb : 530 ≤ b) (he : 1 ≤ e) : 530 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 53613*530*530*530*530*530*530 ≤
        value c d f p q r s u v g h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul startC (grow large hh)) (grow (by omega) hz)) (grow (by omega) hi))
        (grow (by omega) hj)) (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have fullD := extend zeroC pd hnd capD fullC h
  have startD : 1600000 ≤ 3^2*7^u*23^v*c^g*d^h :=
    le_trans (by decide : 1600000 ≤ 53613*37)
      (Nat.mul_le_mul startC (le_trans (by omega : 37 ≤ d) (grows pd.pos hh)))
  have capF : 470*(f+1) ≤ 5*(3^2*7^u*23^v*c^g*d^h) := by
    by_contra! bad
    have large : 1000 ≤ f := by omega
    have grow {b e : ℕ} (hb : 1000 ≤ b) (he : 1 ≤ e) : 1000 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 1600000*1000*1000*1000*1000*1000 ≤ value c d f p q r s u v g h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul startD (grow large hz)) (grow (by omega) hi)) (grow (by omega) hj))
        (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have hB := extend (by positivity) pf hnf capF fullD z
  have hbase : 1449 ∣ 3^2*7^u*23^v*c^g*d^h*f^z :=
    dvd_trans (dvd_trans hfixed (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpos : 0 < 3^2*7^u*23^v*c^g*d^h*f^z := by positivity
  have hb : 25000000 ≤ 3^2*7^u*23^v*c^g*d^h*f^z :=
    le_trans (by decide : 25000000 ≤ 1600000*37)
      (Nat.mul_le_mul startD (le_trans (by omega : 37 ≤ f) (grows pf.pos hz)))
  obtain ⟨cp,cq,cr,cs⟩ := caps hb
    (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 47
    · have hcheck := checked pc pd pf pp pq pr hc hd hf hp hq hr hs hu hv hg hh hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 1449 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 37 ≤ r) hs hl cs hw' hab bound hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hc hd hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end SevenFromThirtyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨x,xs⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨c,g⟩, _ | ⟨⟨d,h⟩, _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hc33, -, pc, -, hg, hd, -, pd, -, hh, hf, -, pf, -, hz, hp, -, pp, -, hi,
    hq, -, pq, -, hj, hr, -, pr, -, hk, hs, -, ps, -, hl, -⟩ := hyList
  have hc : 37 ≤ c := by
    by_contra! hbad
    have tab : ∀ t : Fin 37, 33 ≤ t.val → ¬ t.val.Prime := by decide +kernel
    exact tab ⟨c,hbad⟩ hc33 pc
  suffices h : ∀ N : ℕ, N = SevenFromThirtyThree.value c d f p q r s u v g h z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [SevenFromThirtyThree.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact SevenFromThirtyThree.notWeird pc pd pf pp pq pr ps hc hd hf hp hq hr hs
    hu hv hg hh hz hi hj hk hl hN hweird hproper
