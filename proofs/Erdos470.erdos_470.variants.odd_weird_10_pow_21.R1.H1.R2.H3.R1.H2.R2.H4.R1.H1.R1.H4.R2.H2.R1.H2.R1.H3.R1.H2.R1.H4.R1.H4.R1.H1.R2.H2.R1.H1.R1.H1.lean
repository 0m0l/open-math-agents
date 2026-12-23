import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Five primes from 13 after 3² · 5ᵘ

@sturdy4days proves the first step of @AndrewRegnier's reduction
(https://github.com/lefttosolve2/open-math-agents/pull/276547).
This is a seven-prime case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906) below 10²¹.

Use the four supplied cases for 17, 19, primes from 25, and 23
followed by primes from 33 when u ≥ 2. The last input is the case
in our https://lefttosolve.com/r/96422. This leaves 13 or 23 as
the third prime. With 23 and u = 1 the next prime is below 42
by an upper bound on the abundancy index.

As in our parallel proof for 3⁴ · 5ᵘ, the small gaps of the seed
subset sums are isolated. The larger sums fill an interval from
36 through four fifths of the product. For the digit decomposition
x + qy, if y is a gap then y−1 is paid, so add q to x. The required
width is just two digits plus 36. Size and deficiency bounds supply
this width, including the final prime. Paying the excess σ(n)−2n
leaves proper divisors summing to n.

When the third prime is 13, both the divisor sum and n are multiples
of 13 since σ(3²) = 13. For 23 with u = 1, both are multiples of 3.
These divisibilities rule out all small gaps. Otherwise only 2, 7,
11 and 22 need checking and the fourth prime is 29 or 31. For a
prefix with product a and divisor sum w, the remaining product t
would satisfy w ∣ 2at+D for a gap D. Bounded Euclidean descent
tests this congruence by recurring on the quotient. Exhaustion
retains the prefix. The kernel verifies cutoffs 130 and 574.

Thanks to @billylubanski for notes 2517909 and 2518852 on small
exceptions and final exponents. Our interval and modular tests draw
on https://lefttosolve.com/r/96592, https://lefttosolve.com/r/96593
and https://lefttosolve.com/r/96511. The divisor-sum, coprimality,
complement and disjoint-union arguments adapt @tic-top's 311 case
and its cited earlier work.
See proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SevenTwo

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 7 || x == 11 || x == 22

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

/-- A necessary condition for a·t+x ≡ y modulo b with 0 ≤ t ≤ m.
After reducing a, x, y, use the quotient in place of t. Exhausting the
budget always returns true, so no valid solution can be lost. -/
private def room : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, a, b, x, y, m =>
      if m = 0 ∨ a % b = 0 then x % b == y % b
      else room n b (a % b) (y % b) (x % b) ((a % b*m + x % b) / b)

private theorem roomOK {a b x y m t : ℕ} (n : ℕ)
    (hb : 0 < b) (ht : t ≤ m) (he : (a*t+x) % b = y % b) :
    room n a b x y m = true := by
  induction n generalizing a b x y m t with
  | zero => rfl
  | succ n ih =>
    have eq : (a % b*t + x % b) % b = y % b := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
      rw [Nat.add_mod, Nat.mul_mod] at he
      exact he
    rw [room]
    split
    · rename_i stop
      apply beq_iff_eq.mpr
      rcases stop with rfl | h0
      · simpa [show t = 0 by omega] using eq
      · simpa [h0] using eq
    · rename_i go
      let k := (a % b*t+x % b) / b
      have rel : b*k + y % b = a % b*t + x % b := by
        rw [←eq, Nat.add_comm]
        exact Nat.mod_add_div _ _
      apply ih (t := k) (by omega)
      · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)
      · rw [rel, Nat.mul_add_mod]

/-- A prefix with product a and divisor sum w can only give a gap D
if its remaining product t satisfies 2at+D ≡ 0 modulo w. -/
private def possible (a w : ℕ) : Bool :=
  [2,7,11,22].any fun d =>
    d % Nat.gcd (2*a) w == 0 && room 30 (2*a) w d 0 (10^21 / a)

private theorem possibleOK {a w t u : ℕ}
    (ha : 0 < a) (limit : a*t < 10^21) (ab : 2*(a*t) < w*u)
    (bad : gap (w*u-2*(a*t)) = true) :
    possible a w = true := by
  let x := w*u-2*(a*t)
  have hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22 := by
    simpa only [x, gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using bad
  have hw : 0 < w := by
    by_cases h : w = 0
    · rw [h,Nat.zero_mul] at ab
      omega
    omega
  have common : Nat.gcd (2*a) w ∣ x := by
    unfold x
    apply Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  apply List.any_eq_true.mpr
  refine ⟨x,by simpa using hx,Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd common),roomOK (t := t) _ hw ?_ ?_⟩⟩
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt limit
  · have he : 2*a*t+x = w*u := by unfold x; rw [Nat.mul_assoc]; omega
    rw [he,Nat.mul_mod_right,Nat.zero_mod]

private def eligible (x : ℕ) : Bool :=
  Nat.ble 31 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
    x%17 != 0 && x%19 != 0 && x%23 != 0 && x%29 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5,6,7,8]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || (154 % Nat.gcd (2*n) w != 0) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m (last+2) || (cutAt n w m lim &&
    walk (fun x => Nat.ble (last+2) x && cutAt n w m x) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim))

private def stageR (_ a w : ℕ) : Bool := !possible a w

private def stageQ (q a w : ℕ) : Bool :=
  !possible a w || grow 0 574 stageR q a w

private def stageP (f a w : ℕ) : Bool :=
  !possible a w || grow 1 130 stageQ f a w

private def initial (u v f y : ℕ) :=
  enter stageP f (3^2*5^u*23^v*f^y)
    (sigmaPE 3 2*sigmaPE 5 u*sigmaPE 23 v*sigmaPE f y)

private def row (u : ℕ) : Bool :=
  [1,2,3,4,5,6,7,8,9].all fun v =>
  [29,31].all fun f =>
  [1,2,3,4,5,6,7,8].all (initial u v f)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert : PLift ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].all row = true) :=
  ⟨by decide +kernel⟩

private def Remaining (f : ℕ) : Prop :=
  f = 29 ∨ f = 31

private lemma stageOK {u v f y : ℕ}
    (hu : 2 ≤ u) (hu' : u ≤ 18)
    (hv : 1 ≤ v) (hv' : v ≤ 9)
    (hf : Remaining f)
    (hy : 1 ≤ y) (hy' : y ≤ 8) :
    initial u v f y = true := by
  have c := cert.down
  simp only [row, List.all_eq_true] at c
  exact c u (by simp; omega) v (by simp; omega) f (by simpa [Remaining] using hf) y (by simp; omega)

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 71) - 1
  ((mask l >>> 36) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 71) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 36 ≤ t → 10 * t ≤ 8 * a → Paid a t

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
    (hl : 36 ≤ t) (hu : t + 36 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 36)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 36 < l.sum - 71 by omega, decide_true, Bool.and_true,
    show 36 + (t - 36) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 36 ≤ t) (hu : t + 36 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 36 ≤ xs.sum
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

private lemma padStep {a b q : ℕ} (ha : 2925 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 1813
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
  have hy : 36 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 8*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(8*a) = 8*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 2925 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 2925 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def Near (a : ℕ) : Prop :=
  ∀ t < 36, Paid a t ∨ (0 < t ∧ Paid a (t-1))

private lemma nearUp {a b : ℕ} (hd : a ∣ b) (hb : 0 < b) (h : Near a) : Near b := by
  intro t ht
  rcases h t ht with h | ⟨hp,h⟩
  · exact Or.inl (liftPaid hd hb h)
  · exact Or.inr ⟨hp,liftPaid hd hb h⟩

/-- If the quotient is a small hole, reduce it by one and add one
more copy of q to the remainder. Only two digit widths are needed. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 10*(36+2*q) ≤ 8*a) (base : Near a ∧ Full a) (j : ℕ) :
    Near (a*q^j) ∧ Full (a*q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    refine ⟨nearUp (dvd_mul_right _ _) (by positivity) base.1, ?_⟩
    intro t hl ht
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    let x := 36 + (t-36)%q
    let y := (t-36)/q
    have eq : t = x + q*y := by
      unfold x y
      have hdm := Nat.mod_add_div (t-36) q
      omega
    have rem : 36 ≤ x ∧ x < 36+q := by
      unfold x
      have h := Nat.mod_lt (t-36) hq
      omega
    have hyl : 10*y ≤ 8 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (8 * (a * q^j)) = 8 * (q * (a * q^j)) by ring]
      omega
    have hpay : Paid (a*q^j) y ∨ (0 < y ∧ Paid (a*q^j) (y-1)) := by
      by_cases hy : 36 ≤ y
      · exact Or.inl (ih.2 y hy hyl)
      · exact ih.1 y (by omega)
    obtain ⟨r,s,hr,hs,hxy⟩ : ∃ r s, Paid a r ∧ Paid (a*q^j) s ∧ t = r+q*s := by
      rcases hpay with h | ⟨hpos,h⟩
      · exact ⟨x,y,base.2 x rem.1 (by omega),h,eq⟩
      · refine ⟨x+q,y-1,base.2 (x+q) (by omega) (by omega),h,?_⟩
        have low : q ≤ q*y := by simpa using Nat.mul_le_mul_left q hpos
        rw [Nat.mul_sub, Nat.mul_one]
        omega
    obtain ⟨u,hu,hu'⟩ := hr
    obtain ⟨v,hv,hv'⟩ := hs
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s,hsub,by rw [heq,hu',hv',←hxy]⟩

private lemma nearTest {a : ℕ} (ds : List ℕ) (ha : 0 < a)
    (h : ordered a a ds = true)
    (test : ∀ t : Fin 36, (mask ds).testBit t.val = true ∨
      (0 < t.val ∧ (mask ds).testBit (t.val-1) = true)) : Near a := by
  intro t ht
  have give (u : ℕ) (hbit : (mask ds).testBit u = true) : Paid a u :=
    pay h (dvd_refl _) ha (ofMask (ofOrdered h).1 u hbit)
  rcases test ⟨t,ht⟩ with h | ⟨hp,h⟩
  · exact Or.inl (give _ h)
  · exact Or.inr ⟨hp,give _ h⟩

private lemma divTest {a n t d : ℕ} (ds : List ℕ) (hd : a ∣ n) (hn : 0 < n)
    (h : ordered a a ds = true) (test : ∀ x : Fin 36, d ∣ x.val → (mask ds).testBit x.val = true)
    (ht : t < 36) (div : d ∣ t) : Paid n t :=
  pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ div))

private theorem near585 : Near 585 :=
  nearTest [15, 13, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tiny585 {n t : ℕ} (hd : 585 ∣ n) (hn : 0 < n)
    (ht : t < 36) (div : 13 ∣ t) : Paid n t :=
  divTest (d := 13) [15, 13, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem near1035 : Near 1035 :=
  nearTest [23, 15, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tiny1035 {n t : ℕ} (hd : 1035 ∣ n) (hn : 0 < n)
    (ht : t < 36) (div : 3 ∣ t) : Paid n t :=
  divTest (d := 3) [23, 15, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem near5175 : Near 5175 :=
  nearTest [25, 23, 15, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tiny5175 {n t : ℕ} (hd : 5175 ∣ n) (hn : 0 < n)
    (ht : t < 36) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [25, 23, 15, 9, 5, 3, 1]
  have h : ordered 5175 5175 l = true := by decide +kernel
  have test : ∀ i : Fin 36, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

private def seed585 : List ℕ :=
  [195, 117, 65, 45, 39, 15, 13, 9, 5, 3, 1]

private theorem seed585Full : Full 585 := by
  have h : ordered 585 585 seed585 = true := by decide +kernel
  have sum : seed585.sum = 507 := by decide +kernel
  have cover : spans seed585 seed585.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private def seed2925 : List ℕ :=
  [975, 585, 325, 225, 195, 117, 75, 65, 45, 39, 25, 15, 13, 9, 5, 3, 1]

private theorem seed2925Full : Full 2925 := by
  have h : ordered 2925 2925 seed2925 = true := by decide +kernel
  have sum : seed2925.sum = 2717 := by decide +kernel
  have cover : spans seed2925 seed2925.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core2925 {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    Ready 2925 (3^2*5^u*13^v) := by
  have r0 : Ready 2925 2925 := ⟨dvd_refl _, by decide, seed2925Full⟩
  have hp5 : Pads 117 5 :=
    ofPadTest (ds := [39, 13, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp5 (u-2)
  have hp13 : Pads 225 13 :=
    ofPadTest (ds := [75, 45, 25, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (v-1)
  have heq : 3^2*5^u*13^v = 2925*5^(u-2)*13^(v-1) := by
    nth_rw 1 [show u = 2+(u-2) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seed7605 : List ℕ :=
  [2535, 1521, 845, 585, 507, 195, 169, 117, 65, 45, 39, 15, 13, 9, 5, 3, 1]

private theorem seed7605Full : Full 7605 := by
  have h : ordered 7605 7605 seed7605 = true := by decide +kernel
  have sum : seed7605.sum = 6669 := by decide +kernel
  have cover : spans seed7605 seed7605.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core7605 {v : ℕ} (hv : 2 ≤ v) :
    Ready 7605 (3^2*5^1*13^v) := by
  have r0 : Ready 7605 7605 := ⟨dvd_refl _, by decide, seed7605Full⟩
  have hp13 : Pads 45 13 :=
    ofPadTest (ds := [15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (v-2)
  have heq : 3^2*5^1*13^v = 7605*13^(v-2) := by
    nth_rw 1 [show v = 2+(v-2) by omega]
    rw [pow_add]
    ring
  rw [heq]
  exact r1

private def seed5175 : List ℕ :=
  [1725, 1035, 575, 345, 225, 207, 115, 75, 69, 45, 25, 23, 15, 9, 5, 3, 1]

private theorem seed5175Full : Full 5175 := by
  have h : ordered 5175 5175 seed5175 = true := by decide +kernel
  have sum : seed5175.sum = 4497 := by decide +kernel
  have cover : spans seed5175 seed5175.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem core5175 {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    Ready 5175 (3^2*5^u*23^v) := by
  have r0 : Ready 5175 5175 := ⟨dvd_refl _, by decide, seed5175Full⟩
  have hp5 : Pads 207 5 :=
    ofPadTest (ds := [69, 23, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp5 (u-2)
  have hp23 : Pads 225 23 :=
    ofPadTest (ds := [75, 45, 25, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have heq : 3^2*5^u*23^v = 5175*5^(u-2)*23^(v-1) := by
    nth_rw 1 [show u = 2+(u-2) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seedF29 : List ℕ :=
  [10005, 6003, 3335, 2001, 1305, 1035, 667, 435, 345, 261, 207, 145, 115, 87, 69, 45, 29, 23, 15, 9, 5, 3, 1]

private theorem seedF29Full : Full 30015 := by
  have h : ordered 30015 30015 seedF29 = true := by decide +kernel
  have sum : seedF29.sum = 26145 := by decide +kernel
  have cover : spans seedF29 seedF29.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreF29 {v y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) :
    Ready 30015 (3^2*5^1*23^v*29^y) := by
  have r0 : Ready 30015 30015 := ⟨dvd_refl _, by decide, seedF29Full⟩
  have hp23 : Pads 1305 23 :=
    ofPadTest (ds := [87, 45, 29, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have hp29 : Pads 1035 29 :=
    ofPadTest (ds := [115, 69, 45, 23, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp29 (y-1)
  have heq : 3^2*5^1*23^v*29^y = 30015*23^(v-1)*29^(y-1) := by
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seedF31 : List ℕ :=
  [10695, 6417, 3565, 2139, 1395, 1035, 713, 465, 345, 279, 207, 155, 115, 93, 69, 45, 31, 23, 15, 9, 5, 3, 1]

private theorem seedF31Full : Full 32085 := by
  have h : ordered 32085 32085 seedF31 = true := by decide +kernel
  have sum : seedF31.sum = 27819 := by decide +kernel
  have cover : spans seedF31 seedF31.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreF31 {v y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) :
    Ready 32085 (3^2*5^1*23^v*31^y) := by
  have r0 : Ready 32085 32085 := ⟨dvd_refl _, by decide, seedF31Full⟩
  have hp23 : Pads 1395 23 :=
    ofPadTest (ds := [93, 45, 31, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have hp31 : Pads 1035 31 :=
    ofPadTest (ds := [115, 69, 45, 23, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp31 (y-1)
  have heq : 3^2*5^1*23^v*31^y = 32085*23^(v-1)*31^(y-1) := by
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seedF37 : List ℕ :=
  [12765, 7659, 4255, 2553, 1665, 1035, 851, 555, 345, 333, 207, 185, 115, 111, 69, 45, 37, 23, 15, 9, 5, 3, 1]

private theorem seedF37Full : Full 38295 := by
  have h : ordered 38295 38295 seedF37 = true := by decide +kernel
  have sum : seedF37.sum = 32841 := by decide +kernel
  have cover : spans seedF37 seedF37.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreF37 {v y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) :
    Ready 38295 (3^2*5^1*23^v*37^y) := by
  have r0 : Ready 38295 38295 := ⟨dvd_refl _, by decide, seedF37Full⟩
  have hp23 : Pads 1665 23 :=
    ofPadTest (ds := [111, 45, 37, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have hp37 : Pads 1035 37 :=
    ofPadTest (ds := [115, 69, 45, 23, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp37 (y-1)
  have heq : 3^2*5^1*23^v*37^y = 38295*23^(v-1)*37^(y-1) := by
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def seedF41 : List ℕ :=
  [14145, 8487, 4715, 2829, 1845, 1035, 943, 615, 369, 345, 207, 205, 123, 115, 69, 45, 41, 23, 15, 9, 5, 3, 1]

private theorem seedF41Full : Full 42435 := by
  have h : ordered 42435 42435 seedF41 = true := by decide +kernel
  have sum : seedF41.sum = 36189 := by decide +kernel
  have cover : spans seedF41 seedF41.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreF41 {v y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) :
    Ready 42435 (3^2*5^1*23^v*41^y) := by
  have r0 : Ready 42435 42435 := ⟨dvd_refl _, by decide, seedF41Full⟩
  have hp23 : Pads 1845 23 :=
    ofPadTest (ds := [45, 41, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (v-1)
  have hp41 : Pads 1035 41 :=
    ofPadTest (ds := [115, 69, 45, 23, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp41 (y-1)
  have heq : 3^2*5^1*23^v*41^y = 42435*23^(v-1)*41^(y-1) := by
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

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

/-- A prefix can be discarded when its deficiency is nonpositive or when
the gcd of its two components fails to divide 154, a multiple of every gap. -/
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ∀ d : ℕ, d ∣ 2*n → d ∣ w → d ∣ 154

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
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne] at h
  have hsmall := need.2 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hmod := Nat.mod_eq_zero_of_dvd hsmall
  have hdef := need.1
  exact h.resolve_left (by omega)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 31 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 31) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,
    rem 3 (by decide) (by decide)⟩,rem 5 (by decide) (by decide)⟩,
    rem 7 (by decide) (by decide)⟩,rem 11 (by decide) (by decide)⟩,
    rem 13 (by decide) (by decide)⟩,rem 17 (by decide) (by decide)⟩,
    rem 19 (by decide) (by decide)⟩,rem 23 (by decide) (by decide)⟩,
    rem 29 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 31 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 8)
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

private def value (d f p q r u v y i j k : ℕ) := 3^2*5^u*d^v*f^y*p^i*q^j*r^k
private def total (d f p q r u v y i j k : ℕ) :=
  sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j*sigmaPE r k

private lemma estimateP {n w p q r i j k x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r)
    (hab : 2*(n*p^i*q^j*r^k) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r j k x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r)
    (hab : 2*(n*q^j*r^k) < w*sigmaPE q j*sigmaPE r k) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE q j*sigmaPE r k) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateR {n w r k x : ℕ} (hx : 1 < x)
    (hr : x ≤ r)
    (hab : 2*(n*r^k) < w*sigmaPE r k) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := r) (by omega) k)
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE r k) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

set_option maxHeartbeats 600000 in
private lemma sizes {f p q r u v y i j k : ℕ}
    (hf : 29 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value 23 f p q r u v y i j k < 10^21) :
    u ≤ 18 ∧ v ≤ 9 ∧ y ≤ 8 ∧ i ≤ 8 ∧ j ≤ 8 := by
  have low {a0 a1 a2 a3 a4 a5 : ℕ}
      (ha0 : a0 ≤ u) (ha1 : a1 ≤ v) (ha2 : a2 ≤ y) (ha3 : a3 ≤ i) (ha4 : a4 ≤ j) (ha5 : a5 ≤ k) :
      3^2*5^a0*23^a1*29^a2*31^a3*31^a4*31^a5 < 10^21 := by
    have sq {b o t j : ℕ} (ho : b ≤ o) (hj : j ≤ t) (hz : 0 < o := by omega) : b^j ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right hz hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3^2 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) ha0))
      (Nat.pow_le_pow_right (by decide : 0 < 23) ha1))
      (sq (by omega : 29 ≤ f) ha2))
      (sq (by omega : 31 ≤ p) ha3))
      (sq (by omega : 31 ≤ q) ha4))
      (sq (by omega : 31 ≤ r) ha5)) bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hy hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu h hy hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy h hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hi h hk)) (by decide)

set_option maxHeartbeats 750000 in
private lemma checked {f p q r u v y i j k : ℕ}
    (pp : p.Prime) (pq : q.Prime)
    (hf : 29 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (cases : Remaining f)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value 23 f p q r u v y i j k < 10^21)
    (hab : 2 * value 23 f p q r u v y i j k < total 23 f p q r u v y i j k)
    (bad : gap (total 23 f p q r u v y i j k - 2 * value 23 f p q r u v y i j k) = true)
    (need : Needed (3^2*5^u*23^v*f^y*p^i*q^j)
      (sigmaPE 3 2*sigmaPE 5 u*sigmaPE 23 v*sigmaPE f y*sigmaPE p i*sigmaPE q j)) :
    False := by
  obtain ⟨hu',hv',hy',hi',hj'⟩ := sizes hf hp hq hr hu hv hy hi hj hk bound
  have hf0 : 0 < f := by omega
  have hp0 := pp.pos
  have hq0 := pq.pos
  have growq := grows hq0 hj
  have growr := grows (by omega : 0 < r) hk
  let n := 3^2*5^u*23^v*f^y
  let w := sigmaPE 3 2*sigmaPE 5 u*sigmaPE 23 v*sigmaPE f y
  change Needed (n*p^i*q^j) (w*sigmaPE p i*sigmaPE q j) at need
  have d1 := neededDown (p := q) (e := j) need
  have d0 := neededDown (p := p) (e := i) d1
  have c0 := enterOK (x := f) (next := stageP) d0 (stageOK hu hu' hv hv' cases hy hy')
  have good0 := possibleOK (a := n) (w := w)
    (t := p^i*q^j*r^k) (u := sigmaPE p i*sigmaPE q j*sigmaPE r k)
    (by unfold n; positivity)
    (by simpa only [value, n, Nat.mul_assoc] using bound)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using bad)
  simp only [stageP, good0, Bool.not_true, Bool.false_or] at c0
  have b0 : n*p^i*p^(1+1) < 10^21 := calc
    _ = n*p^i*p*p := by ring
    _ ≤ n*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*p^i))
      (by omega : p ≤ q^j))
      (by omega : p ≤ r^k))
    _ < _ := bound
  have c1 := growOK (last := f) (m := 1) (lim := 130) (next := stageQ) pp hp (by omega)
    hi hi' b0 d1
    (fun x h1 hx => estimateP h1 hx (by omega) (by omega) hab) c0
  have good1 := possibleOK (a := n*p^i) (w := w*sigmaPE p i)
    (t := q^j*r^k) (u := sigmaPE q j*sigmaPE r k)
    (by unfold n; positivity)
    (by simpa only [value, n, Nat.mul_assoc] using bound)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using bad)
  simp only [stageQ, good1, Bool.not_true, Bool.false_or] at c1
  have b1 : n*p^i*q^j*q^(0+1) < 10^21 := calc
    _ = n*p^i*q^j*q := by ring
    _ ≤ n*p^i*q^j*r^k := (Nat.mul_le_mul (le_refl (n*p^i*q^j))
      (by omega : q ≤ r^k))
    _ < _ := bound
  have c2 := growOK (last := p) (m := 0) (lim := 574) (next := stageR) pq hq (by omega)
    hj hj' b1 need
    (fun x h1 hx => estimateQ h1 hx (by omega) hab) c1
  have good2 := possibleOK (a := n*p^i*q^j) (w := w*sigmaPE p i*sigmaPE q j)
    (t := r^k) (u := sigmaPE r k)
    (by unfold n; positivity)
    (by simpa only [value, n, Nat.mul_assoc] using bound)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using bad)
  simp only [stageR, good2, Bool.not_true, Bool.false_eq_true] at c2

/-- A prefix gap and a bound on the product give the digit width.
Beyond the stated prefix threshold the size bound alone suffices. -/
private lemma widthP {a w p : ℕ}
    (ha : 9945 ≤ a) (bound : a*p^3 < 10^21)
    (ab : 2*a*(p-1)^3 < w*p^3) (gapP : a < 400000 → w+18 ≤ 2*a) :
    10*(36+2*p) ≤ 8*a := by
  by_contra! bad
  have small : a < 400000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 150000 ≤ p) 3)
    omega
  have far := Nat.mul_le_mul_right (p^3) (gapP small)
  have close := Nat.mul_le_mul_right (p^2) (by omega : a ≤ 3*p)
  have eq : p^3 ≤ (p-1)^3+3*p^2 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Nat.succ_sub_one]
    nlinarith
  have h := Nat.mul_le_mul_left (2*a) eq
  nlinarith only [ab,far,close,h]

private lemma widthQ {a w q : ℕ}
    (ha : 188955 ≤ a) (bound : a*q^2 < 10^21)
    (ab : 2*a*(q-1)^2 < w*q^2) (gapQ : a < 20000000 → w+12 ≤ 2*a) :
    10*(36+2*q) ≤ 8*a := by
  by_contra! bad
  have small : a < 20000000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 7200000 ≤ q) 2)
    omega
  have far := Nat.mul_le_mul_right (q^2) (gapQ small)
  have close := Nat.mul_le_mul_right q (by omega : a ≤ 3*q)
  have eq : q^2 ≤ (q-1)^2+2*q := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [Nat.succ_sub_one]
    nlinarith
  have h := Nat.mul_le_mul_left (2*a) eq
  nlinarith only [ab,far,close,h]

private lemma widthR {a w r : ℕ}
    (ha : 188955 ≤ a) (bound : a*r < 10^21)
    (ab : 2*a*(r-1)^1 < w*r^1) (gapR : a < 51000000000 → w+6 ≤ 2*a) :
    10*(36+2*r) ≤ 8*a := by
  by_contra! bad
  have small : a < 51000000000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (by omega : 20000000000 ≤ r)
    omega
  have far := Nat.mul_le_mul_right r (gapR small)
  have close : a ≤ 3*r := by omega
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at ab
  have h : 2*a*r < w*r+2*a := by omega
  nlinarith only [h,far,close]

private def Shape (u d f : ℕ) : Prop :=
  (d = 13 ∧ 17 ≤ f) ∨ (d = 23 ∧ 29 ≤ f ∧ (2 ≤ u → Remaining f))

private lemma baseLow {x p j e : ℕ} (hx : x ≤ p) (hp : 0 < p) (he : j ≤ e) :
    x^j ≤ p^e :=
  (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hp he)

/-- Both the product and divisor sum have a factor 13 when the third
prime is 13. The first small prefix also has even divisor sum. -/
private lemma gapP {u d f v y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hr : Shape u d f)
    (defic : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y < 2*(3^2*5^u*d^v*f^y))
    (small : 3^2*5^u*d^v*f^y < 400000) :
    sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y + 18 ≤ 2*(3^2*5^u*d^v*f^y) := by
  have hd : 13 ≤ d := by unfold Shape at hr; omega
  have hf : 17 ≤ f := by unfold Shape at hr; omega
  have low {a b c x z : ℕ} (h1 : a ≤ u) (h2 : b ≤ v) (h3 : c ≤ y)
      (hx : x ≤ d) (hz : z ≤ f) : 3^2*5^a*x^b*z^c < 400000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
      (Nat.pow_le_pow_right (by decide : 0 < 5) h1))
      (baseLow hx (by omega) h2)) (baseLow hz (by omega) h3)) small
  rcases hr with ⟨rfl,-⟩ | ⟨rfl,hf',-⟩
  · have dn : 13 ∣ 3^2*5^u*13^v*f^y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : v ≠ 0)) _) _
    have dw : 13 ∣ sigmaPE 3 2*sigmaPE 5 u*sigmaPE 13 v*sigmaPE f y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    have even : 2 ∣ sigmaPE 3 2*sigmaPE 5 u*sigmaPE 13 v*sigmaPE f y := by
      by_cases h : u = 1
      · rw [h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide : 2 ∣ sigmaPE 5 1) _) _) _
      have e : v = 1 := by
        by_contra! g
        exact (not_le_of_gt (low (by omega : 2 ≤ u) (by omega : 2 ≤ v) hy hd hf)) (by decide)
      rw [e]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 2 ∣ sigmaPE 13 1) _) _
    omega
  · have h1 : u = 1 ∨ u = 2 := by
      by_contra! g
      exact (not_le_of_gt (low (by omega : 3 ≤ u) hv hy (le_refl 23) hf')) (by decide)
    have h2 : v = 1 := by
      by_contra! g
      exact (not_le_of_gt (low hu (by omega : 2 ≤ v) hy (le_refl 23) hf')) (by decide)
    have h3 : y = 1 := by
      by_contra! g
      exact (not_le_of_gt (low hu hv (by omega : 2 ≤ y) (le_refl 23) hf')) (by decide)
    subst v; subst y
    rcases h1 with rfl | rfl <;> norm_num [sigmaPE] <;> omega

private lemma gapQ {u d f p v y i : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i)
    (hr : Shape u d f) (hp : f+2 ≤ p)
    (defic : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i <
      2*(3^2*5^u*d^v*f^y*p^i))
    (small : 3^2*5^u*d^v*f^y*p^i < 20000000) :
    sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i + 12 ≤
      2*(3^2*5^u*d^v*f^y*p^i) := by
  rcases hr with ⟨rfl,-⟩ | ⟨rfl,hf,-⟩
  · have dn : 13 ∣ 3^2*5^u*13^v*f^y*p^i := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : v ≠ 0)) _) _) _
    have dw : 13 ∣ sigmaPE 3 2*sigmaPE 5 u*sigmaPE 13 v*sigmaPE f y*sigmaPE p i :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide) _) _) _) _
    omega
  · have hp' : 31 ≤ p := by omega
    have low {a b c e : ℕ} (h1 : a ≤ u) (h2 : b ≤ v) (h3 : c ≤ y) (h4 : e ≤ i) :
        3^2*5^a*23^b*29^c*31^e < 20000000 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        (Nat.pow_le_pow_right (by decide : 0 < 5) h1)) (Nat.pow_le_pow_right (by decide : 0 < 23) h2))
        (baseLow hf (by omega) h3)) (baseLow hp' (by omega) h4)) small
    have h1 : u = 1 ∨ u = 2 := by
      by_contra! g
      exact (not_le_of_gt (low (by omega : 3 ≤ u) hv hy hi)) (by decide)
    have h2 : v = 1 := by
      by_contra! g
      exact (not_le_of_gt (low hu (by omega : 2 ≤ v) hy hi)) (by decide)
    have h3 : y = 1 := by
      by_contra! g
      exact (not_le_of_gt (low hu hv (by omega : 2 ≤ y) hi)) (by decide)
    have h4 : i = 1 := by
      by_contra! g
      exact (not_le_of_gt (low hu hv hy (by omega : 2 ≤ i))) (by decide)
    subst v; subst y; subst i
    have h := Nat.mul_le_mul hp' hf
    have hf1 : 29*p ≤ f*p := Nat.mul_le_mul_right _ hf
    have hp1 : 31*f ≤ p*f := Nat.mul_le_mul_right _ hp'
    rcases h1 with rfl | rfl <;> norm_num [sigmaPE] <;>
      nlinarith only [h,hf1,hp1,hf,hp]

/-- In the last step a gap of six follows from divisibility, except
for the case f = 31 where a common divisor of 31 suffices. -/
private lemma gapR {u d f p q v y i j : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hr : Shape u d f) (hp : f+2 ≤ p) (hq : p+2 ≤ q)
    (defic : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j <
      2*(3^2*5^u*d^v*f^y*p^i*q^j))
    (small : 3^2*5^u*d^v*f^y*p^i*q^j < 51000000000) :
    sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j + 6 ≤
      2*(3^2*5^u*d^v*f^y*p^i*q^j) := by
  let a := 3^2*5^u*d^v*f^y*p^i*q^j
  let w := sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j
  by_cases hd13 : d = 13
  · have dn : 13 ∣ a := by
      unfold a
      rw [hd13]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : v ≠ 0)) _) _) _) _
    have dw : 13 ∣ w := by
      unfold w
      repeat apply dvd_mul_of_dvd_left
      decide
    change w < 2*a at defic
    change w+6 ≤ 2*a
    omega
  have six : 6 ∣ 2*a := by
    apply Nat.mul_dvd_mul_left 2 (show 3 ∣ a from ?_)
    unfold a
    repeat apply dvd_mul_of_dvd_left
    decide
  have give (h : 6 ∣ w) : w+6 ≤ 2*a := by
    change w < 2*a at defic
    omega
  by_cases u1 : u = 1
  · apply give
    unfold w
    rw [u1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 6 ∣ sigmaPE 5 1) _) _) _) _) _
  have u2 : 2 ≤ u := by omega
  obtain ⟨hd,hf,cases⟩ := hr.resolve_left (by rintro ⟨h,-⟩; omega)
  by_cases v1 : v = 1
  · apply give
    unfold w
    rw [v1,hd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (by decide : 6 ∣ sigmaPE 23 1) _) _) _) _
  have v2 : 2 ≤ v := by omega
  have low {b c x : ℕ} (hb : b ≤ u) (hc : c ≤ y) (hx : x ≤ f) :
      3^2*5^b*23^2*x^c*(x+2)*(x+4) < 51000000000 := by
    have h1 : x+2 ≤ p^i := le_trans (by omega : x+2 ≤ p) (grows (by omega) hi)
    have h2 : x+4 ≤ q^j := le_trans (by omega : x+4 ≤ q) (grows (by omega) hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (baseLow (by omega : 23 ≤ d) (by omega) v2))
      (baseLow hx (by omega) hc)) h1) h2) small
  have eu : u = 2 ∨ u = 3 := by
    by_contra! g
    exact (not_le_of_gt (low (by omega : 4 ≤ u) hy hf)) (by decide)
  have ey : y = 1 := by
    by_contra! g
    exact (not_le_of_gt (low u2 (by omega : 2 ≤ y) hf)) (by decide)
  have split := cases u2
  rcases eu with eu | eu
  case inr =>
    apply give
    unfold w
    rw [eu]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 6 ∣ sigmaPE 5 3) _) _) _) _) _
  unfold Remaining at split
  rcases split with eq | eq
  · apply give
    unfold w
    rw [ey,eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (by decide : 6 ∣ sigmaPE 29 1) _) _) _
  · have da : 31 ∣ 2*a := by
      unfold a
      rw [eq,ey,pow_one]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _
    have dw : 31 ∣ w := by
      unfold w
      rw [eu]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 31 ∣ sigmaPE 5 2) _) _) _) _) _
    change w < 2*a at defic
    change w+6 ≤ 2*a
    omega

set_option maxHeartbeats 800000 in
private lemma limits {d f p q r u v y i j k : ℕ}
    (shape : Shape u d f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hab : 2 * value d f p q r u v y i j k < total d f p q r u v y i j k) :
    10 * (total d f p q r u v y i j k - 2 * value d f p q r u v y i j k) ≤
      8 * value d f p q r u v y i j k ∧ f < 200 ∧ (u = 1 → d = 23 → f < 42) := by
  unfold Shape at shape
  refine ⟨?_, ?_, ?_⟩
  · have scale : 28311552 * total d f p q r u v y i j k ≤ 70575245 * value d f p q r u v y i j k := by
      have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (13*9 : ℕ))
         (sigma_bound (p := 5) (a := 4) (by decide) u))
         (sigma_bound (p := d) (a := 12) (by omega) v))
         (sigma_bound (p := f) (a := 16) (by omega) y))
         (sigma_bound (p := p) (a := 16) (by omega) i))
         (sigma_bound (p := q) (a := 16) (by omega) j))
         (sigma_bound (p := r) (a := 16) (by omega) k))
      unfold total value
      rw [show sigmaPE 3 2 = 13 by decide]
      convert h using 1 <;> ring
    omega
  · by_contra! large
    have scale : 677479334832 * total d f p q r u v y i j k ≤ 1352000000000 * value d f p q r u v y i j k := by
      have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (13*9 : ℕ))
         (sigma_bound (p := 5) (a := 4) (by decide) u))
         (sigma_bound (p := d) (a := 12) (by omega) v))
         (sigma_bound (p := f) (a := 199) (by omega) y))
         (sigma_bound (p := p) (a := 199) (by omega) i))
         (sigma_bound (p := q) (a := 199) (by omega) j))
         (sigma_bound (p := r) (a := 199) (by omega) k))
      unfold total value
      rw [show sigmaPE 3 2 = 13 by decide]
      convert h using 1 <;> ring
    omega
  · intro hu hd
    by_contra! large
    have scale : 2797503390 * total d f p q r u v y i j k ≤ 5582382624 * value d f p q r u v y i j k := by
      have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (13*9*6*5 : ℕ))
         (sigma_bound (p := d) (a := 22) (by omega) v))
         (sigma_bound (p := f) (a := 41) (by omega) y))
         (sigma_bound (p := p) (a := 41) (by omega) i))
         (sigma_bound (p := q) (a := 41) (by omega) j))
         (sigma_bound (p := r) (a := 41) (by omega) k))
      unfold total value
      rw [show sigmaPE 3 2 = 13 by decide, hu, show sigmaPE 5 1 = 6 by decide]
      convert h using 1 <;> ring
    omega

set_option maxHeartbeats 800000 in
private lemma sized {d f p q r u v y i j k : ℕ}
    (shape : Shape u d f)
    (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value d f p q r u v y i j k < 10^21)
    (hab : 2 * value d f p q r u v y i j k < total d f p q r u v y i j k)
    (def0 : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y <
      2*(3^2*5^u*d^v*f^y))
    (def1 : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i <
      2*(3^2*5^u*d^v*f^y*p^i))
    (def2 : sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j <
      2*(3^2*5^u*d^v*f^y*p^i*q^j)) :
    10*(36+2*p) ≤ 8*(3^2*5^u*d^v*f^y) ∧
    10*(36+2*q) ≤ 8*(3^2*5^u*d^v*f^y*p^i) ∧
    10*(36+2*r) ≤ 8*(3^2*5^u*d^v*f^y*p^i*q^j) := by
  let a := 3^2*5^u*d^v*f^y
  let w := sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y
  have hd : 13 ≤ d := by unfold Shape at shape; omega
  have hf : 17 ≤ f := by unfold Shape at shape; omega
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have low : 9945 ≤ a :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 9)
      (grows (by decide : 0 < 5) hu)) (hd.trans (grows (by omega) hv)))
      (hf.trans (grows (by omega) hy))
  have low1 : 188955 ≤ a*p^i := Nat.mul_le_mul low (by omega : 19 ≤ p^i)
  have low2 : 188955 ≤ a*p^i*q^j := le_trans low1 (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨?_, ?_, ?_⟩
  · have b0 : a*p^3 < 10^21 := calc
      _ = a*p*p*p := by ring
      _ ≤ a*p^i*q^j*r^k := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) pi)
        (by omega)) (by omega)
      _ < _ := bound
    have ab0 := estimateP (n := a) (w := w) (x := p) (i := i) (j := j) (k := k)
      (by omega) (le_refl p) (by omega : p ≤ q) (by omega : p ≤ r) hab
    exact widthP low b0 ab0 (gapP hu hv hy shape def0)
  · have b1 : a*p^i*q^2 < 10^21 := calc
      _ = a*p^i*q*q := by ring
      _ ≤ a*p^i*q^j*r^k := Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) qj) (by omega)
      _ < _ := bound
    have ab1 := estimateQ (n := a*p^i) (w := w*sigmaPE p i) (x := q) (j := j) (k := k)
      (by omega) (le_refl q) (by omega : q ≤ r) hab
    exact widthQ low1 b1 ab1 (gapQ hu hv hy hi shape hp def1)
  · have b2 : a*p^i*q^j*r < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ rk) bound
    have ab2 := estimateR (n := a*p^i*q^j) (w := w*sigmaPE p i*sigmaPE q j) (k := k)
      (by omega : 1 < r) (le_refl r) hab
    exact widthR low2 b2 ab2 (gapR hu hv hy hi hj shape hp hq def2)

private theorem neededLast {a w r k : ℕ}
    (hw : w < 2*a) (hg : gap (w*sigmaPE r k - 2*(a*r^k)) = true) :
    Needed a w := by
  let t := w*sigmaPE r k - 2*(a*r^k)
  have hv : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    simpa only [t, gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have need : Needed a w := by
    refine ⟨hw, ?_⟩
    intro d hd2 hdw
    have ht' : d ∣ t := by
      unfold t
      apply Nat.dvd_sub (dvd_mul_of_dvd_left hdw _)
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left hd2 _
    have divisor : t ∣ 154 := by
      rcases hv with e | e | e | e <;> rw [e] <;> decide
    exact dvd_trans ht' divisor
  exact need

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma lowBefore {a w p e : ℕ} (hw : w*sigmaPE p e < 2*(a*p^e)) :
    w < 2*a := by
  have hg : p^e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! bad
  have h := Nat.mul_le_mul bad hg
  rw [Nat.mul_assoc] at h
  omega

private lemma noFixed {d f u v : ℕ} (pd : d.Prime) (pf : f.Prime)
    (hd : 13 ≤ d) (hf : d+2 ≤ f) : ¬ f ∣ 3^2*5^u*d^v :=
  ndvd_mul2 pf (ndvd_mul2 pf (ndvd_pow (p := 3) pf (by decide) (by omega))
    (ndvd_pow (p := 5) pf (by decide) (by omega))) (ndvd_pow pf pd (by omega))

private lemma sigBase {d u v : ℕ} (pd : d.Prime) (hd : 13 ≤ d) :
    ∑ x ∈ (3^2*5^u*d^v).divisors, x = sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have h5 : ¬ 5 ∣ 3^2 := by decide
  have h : ¬ d ∣ 3^2*5^u :=
    ndvd_mul2 pd (ndvd_pow pd p3 (by omega)) (ndvd_pow pd p5 (by omega))
  rw [sig_mul_pow pd h, sig_mul_pow p5 h5, sum_divisors_prime_pow_eq_sigmaPE p3 2]

private lemma start13 {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Ready 585 (3^2*5^u*13^v) := by
  have hd : 585 ∣ 3^2*5^u*13^v :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (dvd_pow_self _ (by omega : u ≠ 0)))
      (dvd_pow_self _ (by omega : v ≠ 0))
  refine ⟨hd,by positivity,?_⟩
  by_cases h : u = 1
  · subst u
    by_cases h : v = 1
    · subst v; exact seed585Full
    · exact (core7605 (by omega : 2 ≤ v)).2.2
  · exact (core2925 (by omega : 2 ≤ u) hv).2.2

private lemma start23 {v f y : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hf : 29 ≤ f) (hf' : f < 42) (pf : f.Prime) :
    Ready 1035 (3^2*5^1*23^v*f^y) := by
  have hd : 1035 ∣ 3^2*5^1*23^v :=
    Nat.mul_dvd_mul (dvd_refl 45) (dvd_pow_self _ (by omega : v ≠ 0))
  refine ⟨dvd_mul_of_dvd_left hd _,by have := pf.pos; positivity,?_⟩
  have tab : ∀ z : Fin 42, 29 ≤ z.val → z.val.Prime →
      z.val = 29 ∨ z.val = 31 ∨ z.val = 37 ∨ z.val = 41 := by decide +kernel
  have cases : f = 29 ∨ f = 31 ∨ f = 37 ∨ f = 41 := tab ⟨f,hf'⟩ hf pf
  rcases cases with rfl | rfl | rfl | rfl
  · exact (coreF29 hv hy).2.2
  · exact (coreF31 hv hy).2.2
  · exact (coreF37 hv hy).2.2
  · exact (coreF41 hv hy).2.2

private lemma startFull {u d f v y : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (shape : Shape u d f) (pf : f.Prime)
    (small : f < 200) (small23 : u = 1 → d = 23 → f < 42)
    (hnf : ¬ f ∣ 3^2*5^u*d^v) :
    Near (3^2*5^u*d^v*f^y) ∧ Full (3^2*5^u*d^v*f^y) := by
  rcases shape with ⟨rfl,-⟩ | ⟨rfl,hf,-⟩
  · obtain ⟨hd,hp,hF⟩ := start13 hu hv
    have low := Nat.le_of_dvd hp hd
    exact extend hp pf hnf (by omega) ⟨nearUp hd hp near585,hF⟩ y
  · by_cases h : u = 1
    · subst u
      obtain ⟨hd,hp,hF⟩ := start23 hv hy hf (small23 rfl rfl) pf
      exact ⟨nearUp hd hp near1035,hF⟩
    · obtain ⟨hd,hp,hF⟩ := core5175 (by omega : 2 ≤ u) hv
      have low := Nat.le_of_dvd hp hd
      exact extend hp pf hnf (by omega) ⟨nearUp hd hp near5175,hF⟩ y

set_option maxHeartbeats 900000 in
theorem notWeird {d f p q r u v y i j k : ℕ}
    (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (shape : Shape u d f)
    (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value d f p q r u v y i j k < 10^21)
    (hw : (value d f p q r u v y i j k).Weird)
    (proper : ∀ x ∈ (value d f p q r u v y i j k).properDivisors, x.Deficient) : False := by
  have hd : d = 13 ∨ d = 23 := by unfold Shape at shape; omega
  have hnf : ¬ f ∣ 3^2*5^u*d^v := noFixed pd pf (by omega) hf
  have hnp : ¬ p ∣ 3^2*5^u*d^v*f^y :=
    ndvd_mul2 pp (noFixed pd pp (by omega) (by omega)) (ndvd_pow pp pf (by omega))
  have hnq : ¬ q ∣ 3^2*5^u*d^v*f^y*p^i :=
    ndvd_mul2 pq (ndvd_mul2 pq (noFixed pd pq (by omega) (by omega))
      (ndvd_pow pq pf (by omega))) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 3^2*5^u*d^v*f^y*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pd pr (by omega) (by omega))
      (ndvd_pow pr pf (by omega))) (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value d f p q r u v y i j k
  let w := total d f p q r u v y i j k
  let a := 3^2*5^u*d^v*f^y*p^i*q^j
  let b := sigmaPE 3 2*sigmaPE 5 u*sigmaPE d v*sigmaPE f y*sigmaPE p i*sigmaPE q j
  have hd1 := pd.pos
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hn : 0 < n := by unfold n value; positivity
  have ha : 0 < a := by unfold a; positivity
  have hpre : ∑ x ∈ a.divisors, x = b := by
    unfold a b
    rw [sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase pd (by omega)]
  have hsig : ∑ x ∈ n.divisors, x = w := by
    change ∑ x ∈ (a*r^k).divisors, x = b*sigmaPE r k
    rw [sig_mul_pow (A := a) pr hnr,hpre]
  have hab : 2*n < w := by
    have h : n < ∑ x ∈ n.properDivisors, x := hw.1
    rw [←hsig, ←Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have han : a ∣ n := dvd_mul_right _ _
  have hlt : a < n := calc
    _ = a*1 := (Nat.mul_one _).symm
    _ < a*r^k := Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by omega : 1 < r) (grows hr1 hk)) ha
  have def2 := lowDef ha han hlt proper
  rw [hpre] at def2
  unfold a b at def2
  have def1 := lowBefore (p := q) (e := j) def2
  have def0 := lowBefore (p := p) (e := i) def1
  obtain ⟨high,smallF,small23⟩ := limits shape hp hq hr hab
  have hbase : 3^2*5^u*d^v ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) han
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 36
    · rcases hd with hd13 | hd23
      · have seed : 585 ∣ n := by
          rw [hd13] at hbase
          exact dvd_trans (start13 hu hv).1 hbase
        have dn : 13 ∣ n := dvd_trans (by decide : 13 ∣ 585) seed
        have dw : 13 ∣ w := by
          unfold w total
          repeat apply dvd_mul_of_dvd_left
          decide
        exact tiny585 seed hn tiny (Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2))
      · subst d
        obtain ⟨-,hf',rem⟩ := shape.resolve_left (by rintro ⟨h,-⟩; omega)
        by_cases u1 : u = 1
        · have seed : 1035 ∣ n := by
            rw [u1] at hbase
            exact dvd_trans (Nat.mul_dvd_mul (dvd_refl 45)
              (dvd_pow_self _ (by omega : v ≠ 0))) hbase
          have dn : 3 ∣ n := dvd_trans (by decide : 3 ∣ 1035) seed
          have dw : 3 ∣ w := by
            unfold w total
            rw [u1]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (by decide : 3 ∣ sigmaPE 5 1) _) _) _) _) _) _
          exact tiny1035 seed hn tiny (Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2))
        · have u2 : 2 ≤ u := by omega
          have ok : gap (w-2*n) = false := by
            by_contra! hfalse
            have bad : gap (w-2*n) = true := by simpa using hfalse
            exact checked pp pq hf' hp hq hr (rem u2)
              u2 hv hy hi hj hk bound hab bad (neededLast (r := r) (k := k) def2 bad)
          exact tiny5175 (dvd_trans (core5175 u2 hv).1 hbase) hn tiny ok
    · obtain ⟨cp,cq,cr⟩ := sized shape hp hq hr hu hv hy hi hj hk bound hab def0 def1 def2
      have fF := startFull hu hv hy shape pf smallF small23 hnf
      have fP := extend (by positivity) pp hnp cp fF i
      have fQ := extend (by positivity) pq hnq cq fP j
      exact (extend ha pr hnr cr fQ k).2 (w-2*n) (by omega) high
  obtain ⟨T,hT,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hT (by rw [hsig]; exact he))

end SevenTwo

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H1
  intro closes inputs xs ys hm hall
  obtain ⟨case17,case19,case25,case33⟩ := inputs
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e⟩, _ | ⟨⟨a1,u⟩, _ | ⟨x,xs⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he⟩, ⟨-, rfl, hu⟩⟩ := hx
  subst e
  rcases ys with _ | ⟨⟨d,v⟩, _ | ⟨⟨f,y⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ |
    ⟨⟨r,k⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  have all := hyList
  obtain ⟨hd, -, pd, -, hv, afterD⟩ := hyList
  by_cases d25 : 25 ≤ d
  · exact case25 [(3,2),(5,u)] [(d,v),(f,y),(p,i),(q,j),(r,k)]
      ⟨by norm_num; omega,⟨d25,all.2⟩,rfl⟩ hall
  have dCases : d = 13 ∨ d = 17 ∨ d = 19 ∨ d = 23 := by
    have tab : ∀ z : Fin 25, 13 ≤ z.val → z.val.Prime →
        z.val = 13 ∨ z.val = 17 ∨ z.val = 19 ∨ z.val = 23 := by decide +kernel
    exact tab ⟨d,by omega⟩ hd pd
  by_cases is17 : d = 17
  · subst d
    exact case17 [(3,2),(5,u),(17,v)] [(f,y),(p,i),(q,j),(r,k)]
      ⟨by norm_num; omega,afterD,rfl⟩ hall
  by_cases is19 : d = 19
  · subst d
    exact case19 [(3,2),(5,u),(19,v)] [(f,y),(p,i),(q,j),(r,k)]
      ⟨by norm_num; omega,afterD,rfl⟩ hall
  have allF := afterD
  obtain ⟨hf, -, pf, -, hy, afterF⟩ := afterD
  by_cases is33 : d = 23 ∧ 2 ≤ u ∧ 33 ≤ f
  · obtain ⟨rfl,h2,h33⟩ := is33
    exact case33 [(3,2),(5,u),(23,v)] [(f,y),(p,i),(q,j),(r,k)]
      ⟨by norm_num; omega,⟨h33,allF.2⟩,rfl⟩ hall
  have shape : SevenTwo.Shape u d f := by
    rcases (show d = 13 ∨ d = 23 by omega) with h | h
    · refine Or.inl ⟨h, ?_⟩
      by_contra! g
      have tab : ∀ z : Fin 17, 15 ≤ z.val → ¬ z.val.Prime := by decide +kernel
      exact tab ⟨f,g⟩ (show 15 ≤ f by omega) pf
    · have h29 : 29 ≤ f := by
        by_contra! g
        have tab : ∀ z : Fin 29, 25 ≤ z.val → ¬ z.val.Prime := by decide +kernel
        exact tab ⟨f,g⟩ (show 25 ≤ f by omega) pf
      refine Or.inr ⟨h,h29,fun h2 => ?_⟩
      have tab : ∀ z : Fin 33, 29 ≤ z.val → z.val.Prime → SevenTwo.Remaining z.val := by
        unfold SevenTwo.Remaining
        decide +kernel
      exact tab ⟨f,by omega⟩ h29 pf
  obtain ⟨hp, -, pp, -, hi, hq, -, pq, -, hj, hr, -, pr, -, hk, -⟩ := afterF
  suffices h : ∀ N : ℕ, N = SevenTwo.value d f p q r u v y i j k →
      N < 10^21 → N.Weird → (∀ x ∈ N.properDivisors, x.Deficient) → False by
    exact h _ (by simp only [SevenTwo.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact SevenTwo.notWeird pd pf pp pq pr shape hf hp hq hr
    hu hv hy hi hj hk hN hweird hproper
