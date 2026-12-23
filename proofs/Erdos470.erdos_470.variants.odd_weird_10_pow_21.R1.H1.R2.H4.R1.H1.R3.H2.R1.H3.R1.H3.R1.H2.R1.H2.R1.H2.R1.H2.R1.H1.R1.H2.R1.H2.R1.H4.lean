import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Five primes from 75 after 3ᵘ · 7 · 13ᵛ · 23ᵇ · qᶜ with q = 67 or 43

Credit: @sturdy4days. This falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). Here u ≥ 3, 7 occurs once
and all other exponents are positive.
This proves both parts of @AndrewRegnier's conjunction in one file.
Parent source: cda22fd0331cbb36431e71b72655676f8656e8cd.
The subsequent split is at 2e112ce763effb3db4dd4a81c54cd3eaab28272e.

The proper divisors of the minimum fixed product represent all
sums from 46 through half that product. Coprime residue representatives
and digit expansions extend this through half the full number n.
Only D = σ(n) − 2n in 2, 5, 6, 15 or 18 could escape the argument.

Since 7 divides σ(13), we need v ≥ 2. Let A be the resulting minimum
fixed product, W = σ(A), P the product of the five further primes
and T the sum of the five products omitting one prime. Write n = APB.
The divisor-sum bound W(P+T+1)B ≤ 2APB + 22 and W > k(2A − W)
give kT < P. Arithmetic and geometric means give P > (5k)⁵,
so n < 10²¹ bounds B as follows.

   p    q          A           W    k    B ≤
  23   67   49221081    95569920   33   166
  23   43   31589649    61839360   46    49

A third power of 13 or second power of 23 forces 7 to divide D.
A second power of q then forces 27 to divide D. Larger powers exceed
the size bound.
When the five further powers all have exponent one, their successor
terms have product 0 or 2 modulo 3. Thus σ(n) is 0 or 9 modulo 27.
Neither residue is possible because 27 divides n.

For q = 67 the extra bound also permits one further prime x to
occur twice. Then u = 3 and 75 ≤ x ≤ 166. Let Y be the product
of the four other primes, a = 49221081 x² and
m = 16 · 95569920 (x²+x+1). Only D = 18 can remain, so
  m ∣ 2aY + 18,   aY < 10²¹.
For each x the kernel checks a pair (u',d) with
  m ∣ 2au' + d,   10²¹ d < a (18u' mod m).
Then 18u' ≡ dY mod m, contradicting the size bound.

The product bound develops our argument for 3² · 5ᵘ · 11ᵛ · 271ʸ.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FiveFromSeventyFive

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 15 || x == 18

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

private lemma padStep {a b q : ℕ} (ha : 1500000 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 67) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 3203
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

private lemma padPow {a b q : ℕ} (ha : 1500000 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 67) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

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

private lemma firstCap {a f p q r s z i j k l : ℕ}
    (ha : 1500000 ≤ a)
    (hf : 33 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*f^z*p^i*q^j*r^k*s^l < 10^21) :
    460*(f+1) ≤ 5*a ∧ 25000000 ≤ a*f^z := by
  have fz := grows (by omega : 0 < f) hz
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  refine ⟨?_, le_trans (by decide : 25000000 ≤ 1500000*33) (Nat.mul_le_mul ha (by omega))⟩
  by_contra! h
  have hx : 1500000*1000*1000*1000*1000*1000 ≤ a*f^z*p^i*q^j*r^k*s^l :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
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

private lemma pair (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
    ring_nf
    omega

private lemma amgmFour (x y z t : ℕ) :
    256*(x*y*z*t) ≤ (x+y+z+t)^4 := by
  calc
    _ = 16 * (4*(x*y) * (4*(z*t))) := by ring
    _ ≤ 16 * ((x+y)^2 * (z+t)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair x y) (pair z t))
    _ = (4*((x+y)*(z+t)))^2 := by ring
    _ ≤ ((x+y+(z+t))^2)^2 := Nat.pow_le_pow_left (pair (x+y) (z+t)) _
    _ = _ := by ring

/-- Pad the five entries with three copies of their mean, clearing denominators. -/
private lemma amgmFive (x y z t u : ℕ) :
    3125*(x*y*z*t*u) ≤ (x+y+z+t+u)^5 := by
  let T := x+y+z+t+u
  by_cases hT : T = 0
  · have hx : x = 0 := by unfold T at hT; omega
    simp [hx]
  let A := 5*x+5*y+5*z+5*t
  let B := 5*u+T+T+T
  have h1 := amgmFour (5*x) (5*y) (5*z) (5*t)
  have h2 := amgmFour (5*u) T T T
  have h3 : A+B = 8*T := by unfold A B T; ring
  have scaled (m : ℕ) : 8^8 * (m^3 * (3125*(x*y*z*t*u))) =
      4^4 * (256*(5*x*(5*y)*(5*z)*(5*t)) * (256*(5*u*m*m*m))) := by ring
  have packed (m : ℕ) : ((8*m)^2)^4 = 8^8 * (m^3 * m^5) := by ring
  have h4 : 8^8 * (T^3 * (3125*(x*y*z*t*u))) ≤ 8^8 * (T^3 * T^5) := calc
    _ = 4^4 * (256*(5*x*(5*y)*(5*z)*(5*t)) * (256*(5*u*T*T*T))) := scaled T
    _ ≤ 4^4 * (A^4 * B^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = (4*(A*B))^4 := by rw [mul_pow 4, mul_pow A]
    _ ≤ ((A+B)^2)^4 := Nat.pow_le_pow_left (pair A B) _
    _ = _ := by rw [h3]; exact packed T
  have h5 := Nat.le_of_mul_le_mul_left h4 (by decide)
  exact Nat.le_of_mul_le_mul_left h5 (pow_pos (Nat.pos_of_ne_zero hT) _)

private lemma modThree {p : ℕ} (hp : p.Prime) (h : 3 < p) (nd : ¬ 3 ∣ p+1) :
    (p+1)%3 = 2 := by
  have hn : ¬ 3 ∣ p := by
    intro hd
    exact (ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd)
  rw [Nat.dvd_iff_mod_eq_zero] at hn nd
  omega

private lemma splitThree {x y : ℕ} (h : ¬ 3 ∣ x*y) : ¬ 3 ∣ x ∧ ¬ 3 ∣ y :=
  ⟨fun e => h (dvd_mul_of_dvd_left e _), fun e => h (dvd_mul_of_dvd_right e _)⟩

private lemma sigThree (u : ℕ) : (sigmaPE 3 u)%3 = 1 := by
  cases u with
  | zero => decide
  | succ u =>
    induction u with
    | zero => decide
    | succ u ih =>
      rw [sigmaPE, pow_succ, Nat.add_mul_mod_self_right]
      exact ih

private lemma smallFactors {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ b) :
    x ≤ b ∧ y ≤ b :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma residue {f p q r s w : ℕ} (hw : w%3 = 2)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 3 < f) (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (h : ¬ 3 ∣ w*(f+1)*(p+1)*(q+1)*(r+1)*(s+1)) :
    (w*(f+1)*(p+1)*(q+1)*(r+1)*(s+1))%3 = 1 := by
  obtain ⟨h1,ds⟩ := splitThree h
  obtain ⟨h2,dr⟩ := splitThree h1
  obtain ⟨h3,dq⟩ := splitThree h2
  obtain ⟨h4,dp⟩ := splitThree h3
  have df := (splitThree h4).2
  rw [Nat.mul_mod, Nat.mul_mod _ (r+1), Nat.mul_mod _ (q+1), Nat.mul_mod _ (p+1), Nat.mul_mod w (f+1),
    hw, modThree pf hf df, modThree pp hp dp, modThree pq hq dq, modThree pr hr dr, modThree ps hs ds]

private lemma gapLimits {N S : ℕ} (d7 : 7 ∣ N) (d27 : 27 ∣ N)
    (h : S-2*N = 2 ∨ S-2*N = 5 ∨ S-2*N = 6 ∨ S-2*N = 15 ∨ S-2*N = 18) :
    (¬ 7 ∣ S) ∧ (¬ 27 ∣ S) ∧ S ≤ 2*N+22 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma lowerPower {x : ℕ} (hx : 1 ≤ x) (h : ¬ 7 ∣ sigmaPE 13 x) : 2 ≤ x := by
  by_contra! hh
  apply h
  rw [show x = 1 by omega]
  decide

private lemma neZero {d : ℕ} (hd : d ≤ 1) (hn : d ≠ 0) : d = 1 := by omega

private lemma neOne {d : ℕ} (hd : d ≤ 1) (hn : d ≠ 1) : d = 0 := by omega

private lemma atMostOne {p d b : ℕ} (hp : 0 < p) (h : b < p^2)
    (hpow : p^d ≤ b) : d ≤ 1 := by
  by_contra! h3
  exact (not_le_of_gt h) ((Nat.pow_le_pow_right hp h3).trans hpow)

private lemma vanish {p d b : ℕ} (hp : b < p) (he : p^d ≤ b) : d = 0 := by
  by_contra! h
  have := grows (by omega : 0 < p) (by omega : 1 ≤ d)
  omega

private lemma noResidue {f p q r s u m S N : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 3 < f) (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (d27 : 27 ∣ N) (n27 : ¬ 27 ∣ S)
    (absent : S-2*N = 2 ∨ S-2*N = 5 ∨ S-2*N = 6 ∨ S-2*N = 15 ∨ S-2*N = 18)
    (hm : m%3 = 2)
    (hsig : S = 9*(m*sigmaPE 3 u*(f+1)*(p+1)*(q+1)*(r+1)*(s+1))) : False := by
  let w := m*sigmaPE 3 u
  have hw : w%3 = 2 := by unfold w; rw [Nat.mul_mod, hm, sigThree]
  have h3 : ¬ 3 ∣ w*(f+1)*(p+1)*(q+1)*(r+1)*(s+1) := by
    intro hd
    apply n27
    rw [hsig]
    exact Nat.mul_dvd_mul (dvd_refl 9) hd
  have res := residue hw pf pp pq pr ps hf hp hq hr hs h3
  have last {a n : ℕ} (dn : 27 ∣ n) (r3 : a%3 = 1)
      (h : 9*a-2*n = 2 ∨ 9*a-2*n = 5 ∨ 9*a-2*n = 6 ∨
        9*a-2*n = 15 ∨ 9*a-2*n = 18) : False := by omega
  rw [hsig] at absent
  exact last d27 res absent

namespace SixtySeven

private def seed : List ℕ :=
  [1262079, 540891, 420693, 291249, 180297, 164619, 140231, 97083, 60099,
   56511, 54873, 41607, 32361, 23517, 20033, 18837, 18291, 13869,
   12663, 10787, 8073, 7839, 6279, 6097, 4623, 4347, 4221,
   2691, 2613, 2457, 2093, 1809, 1541, 1449, 1407, 897,
   871, 819, 621, 603, 483, 469, 351, 299, 273,
   207, 201, 189, 161, 117, 91, 69, 67, 63,
   39, 27, 23, 21, 13, 9, 7, 3, 1]

private theorem seedFull : Full 3786237 := by
  have h : ordered 3786237 3786237 seed = true := by decide +kernel
  have hsum : seed.sum = 3525123 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 3786237 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [39, 27, 23, 21, 13, 9, 7, 3, 1]
  have h : ordered 3786237 3786237 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

private def Ready (a : ℕ) : Prop := 3786237 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 3786237)
    (hp : q.Prime) (hq : q ≤ 67) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (le_trans (by decide : 1500000 ≤ 3786237) (Nat.le_of_dvd old.2.1 old.1)) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v b₀ c₀ : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) :
    Ready (3^u*7^1*13^v*23^b₀*67^c₀) := by
  have r0 : Ready 3786237 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 140231 3 :=
    ofPadTest (ds := [91, 67, 23, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h13 : Pads 291249 13 :=
    ofPadTest (ds := [69, 67, 63, 27, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h13 (v-1)
  have h23 : Pads 164619 23 :=
    ofPadTest (ds := [117, 91, 67, 63, 39, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (b₀-1)
  have h67 : Pads 56511 67 :=
    ofPadTest (ds := [117, 91, 69, 63, 39, 27, 23, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h67 (c₀-1)
  have hEq : 3^u*7^1*13^v*23^b₀*67^c₀ =
      3786237*3^(u-3)*13^(v-1)*23^(b₀-1)*67^(c₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    nth_rw 1 [show c₀ = 1+(c₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r4

private def value (f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  3^u*7^1*13^v*23^b₀*67^c₀*f^z*p^i*q^j*r^k*s^l

private def total (f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 23 b₀*sigmaPE 67 c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v b₀ c₀ z i j k l < total f p q r s u v b₀ c₀ z i j k l) :
    10 * (total f p q r s u v b₀ c₀ z i j k l - 2 * value f p q r s u v b₀ c₀ z i j k l) ≤
      5 * value f p q r s u v b₀ c₀ z i j k l := by
  have hr' : 463967656998912 * total f p q r s u v b₀ c₀ z i j k l ≤
      998324208984375 * value f p q r s u v b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) 1))
      (sigma_bound (p := 13) (a := 12) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) b₀))
      (sigma_bound (p := 67) (a := 66) (by decide) c₀))
      (sigma_bound (p := f) (a := 74) (by omega) z))
      (sigma_bound (p := p) (a := 74) (by omega) i))
      (sigma_bound (p := q) (a := 74) (by omega) j))
      (sigma_bound (p := r) (a := 74) (by omega) k))
      (sigma_bound (p := s) (a := 74) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- A small excess forces a large product of the five remaining primes.
Each summand of T omits one of those primes. -/
private lemma fiveBound {A W B f p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 66*A < 34*W) (hb : 0 < B)
    (hn : N = A*(f*p*q*r*s)*B)
    (hs : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 165^5 < f*p*q*r*s := by
  let P := f*p*q*r*s
  let T := f*p*q*r+f*p*q*s+f*p*r*s+f*q*r*s+p*q*r*s
  have cover : P+T+1 ≤ (f+1)*(p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 33*T < P := by
    suffices W*(33*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(33*T) = 33*(W*T) by ring]
    rw [show 66*A*P = 33*(2*A*P) by ring,
      show 34*W*P = 34*(W*P) by ring] at z
    omega
  have hm : 3125*P^4 ≤ T^5 := calc
    _ = 3125 * ((f*p*q*r)*(f*p*q*s)*(f*p*r*s)*(f*q*r*s)*(p*q*r*s)) := by unfold P; ring
    _ ≤ T^5 := amgmFive _ _ _ _ _
  have hh : P^4*165^5 < P^4*P := calc
    _ = 33^5*(3125*P^4) := by ring
    _ ≤ 33^5*T^5 := Nat.mul_le_mul_left _ hm
    _ = (33*T)^5 := by rw [mul_pow]
    _ < P^5 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {f p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) < 10^21)
    (small : total f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) ≤
      2*value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)+22) :
    3^d0*13^d1*23^d2*67^d3*f^d4*p^d5*q^d6*r^d7*s^d8 ≤ 166 := by
  let B := 3^d0*13^d1*23^d2*67^d3*f^d4*p^d5*q^d6*r^d7*s^d8
  have hf1 : 0 < f := by omega
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) =
      49221081*(f*p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 95569920*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 3 d0)
      (le_refl (sigmaPE 7 1)))
      (sigLow 13 2 d1))
      (sigLow 23 1 d2))
      (sigLow 67 1 d3))
      (sigLow f 1 d4))
      (sigLow p 1 d5))
      (sigLow q 1 d6))
      (sigLow r 1 d7))
      (sigLow s 1 d8))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fiveBound (by decide : 22 < 95569920)
    (by decide : 66*49221081 < 34*95569920) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 49221081 hlarge.le)
  change B ≤ 166
  omega

private lemma sufficient {N S : ℕ} (hn : 18 ∣ 2*N) (hw : 18 ∣ S)
    (h : S-2*N = 2 ∨ S-2*N = 5 ∨ S-2*N = 6 ∨ S-2*N = 15 ∨ S-2*N = 18) : S = 2*N+18 := by omega

/-- A modular certificate for excluding a given square. It permits d = 0
when the linear congruence itself is impossible. -/
private lemma impossible {a m u d P : ℕ} (bound : a*P < 10^21)
    (eq : m ∣ 2*a*P+18) (modular : m ∣ 2*a*u+d)
    (large : 10^21*d < a*((18*u)%m)) : False := by
  have h₁ : m ∣ 2*a*u*P+18*u := by
    rw [show 2*a*u*P+18*u = (2*a*P+18)*u by ring]
    exact dvd_mul_of_dvd_left eq _
  have h₂ : m ∣ 2*a*u*P+d*P := by
    rw [← Nat.add_mul]
    exact dvd_mul_of_dvd_left modular _
  have heq : (18*u)%m = (d*P)%m :=
    Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)
  apply (not_le_of_gt large)
  calc
    _ = a*((d*P)%m) := by rw [heq]
    _ ≤ a*(d*P) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
    _ = a*P*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right d bound.le

private def witnesses : List (ℕ × ℕ) :=
  [(96861175808,0), (10358717440,0), (126731263159,18), (130888314880,0), (25570263040,0),
   (430131008,0), (6201425920,0), (48188477440,0), (424031815799,18), (37914711040,0),
   (2435596288,0), (22703165440,0), (50036162560,0), (495105280,0), (243728448831,18),
   (34791698432,0), (237098352640,0), (45432878080,0), (106103848960,0), (4863447040,0),
   (22138241024,0), (11531440,0), (269209845760,0), (206069985280,0), (760000269271,18),
   (39289856,0), (110587417191,18), (1875169280,0), (303360163840,0), (216359680,0),
   (189118005248,0), (80299970560,0), (10788782080,0), (62508037120,0), (48507043840,0),
   (51866857472,0), (706441948271,18), (1400032960,0), (84186480640,0), (39778324480,0),
   (75555454976,0), (10295004160,0), (595294794759,18), (99413954560,0), (71363870720,0),
   (296532224,0), (59720581120,0), (5224837120,0), (185108316160,0), (27433876480,0),
   (267612766208,0), (26143682560,0), (460349685760,0), (12231415,0), (985031031631,18),
   (3444764672,0), (1313883095191,18), (93217838080,0), (38822625280,0), (384212316160,0),
   (44565315584,0), (484954880,0), (229452759040,0), (407403950080,0), (42390568960,0),
   (20962731008,0), (245307466551,18), (20536913920,0), (1191111073839,18), (989878720,0),
   (119899897856,0), (2697195520,0), (1672714613239,18), (39029693440,0), (271248670720,0),
   (96211300352,0), (92851486720,0), (2374647040,0), (117747138560,0), (168988856320,0),
   (410840219648,0), (18577730560,0), (702460149760,0), (76222320640,0), (166249185280,0),
   (142475504,0), (70416006031,18), (560825528320,0), (1614069760,0), (143678755840,0),
   (5114052608,0), (196258140160,0)]

private def checkSquare (x : ℕ) : Bool :=
  let a := 49221081*x*x
  let m := 16*95569920*(x*x+x+1)
  let pair := witnesses[x-75]?.getD (0,0)
  (2*a*pair.1+pair.2)%m == 0 && decide (10^21*pair.2 < a*((18*pair.1)%m))

set_option maxRecDepth 4000 in
private def squareTest : PLift ((List.range 167).all (fun x => Nat.blt x 75 || checkSquare x) = true) :=
  ⟨by decide +kernel⟩

private lemma excludeSquare {x P : ℕ} (lo : 75 ≤ x) (hi : x ≤ 166)
    (bound : 49221081*x*x*P < 10^21)
    (eq : 16*95569920*(x*x+x+1) ∣ 2*(49221081*x*x)*P+18) : False := by
  have h := List.all_eq_true.mp squareTest.down x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, checkSquare, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left (not_lt_of_ge lo)
  exact impossible bound eq (Nat.dvd_of_mod_eq_zero h₁) h₂

private lemma twice {p : ℕ} (pp : p.Prime) (hp : 3 < p) : 2 ∣ sigmaPE p 1 := by
  obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
  rw [sigmaPE,sigmaPE,pow_one]
  exact ⟨a+1, by omega⟩

private lemma smallRemainder {x t : ℕ} (h : 75 ≤ x) (ht : x*t ≤ 166) : t ≤ 2 := by
  have := (Nat.mul_le_mul_right t h).trans ht
  omega

private lemma finalSquare {f p q r s : ℕ} (hf : 75 ≤ f) (hi : f ≤ 166)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (bound : value f p q r s 3 2 1 1 2 1 1 1 1 < 10^21)
    (bad : gap (total f p q r s 3 2 1 1 2 1 1 1 1 -
      2*value f p q r s 3 2 1 1 2 1 1 1 1) = true) : False := by
  let P := p*q*r*s
  let Q := sigmaPE p 1*sigmaPE q 1*sigmaPE r 1*sigmaPE s 1
  have val : value f p q r s 3 2 1 1 2 1 1 1 1 = 49221081*f*f*P := by
    unfold value P
    ring
  have sig : total f p q r s 3 2 1 1 2 1 1 1 1 = 95569920*(f*f+f+1)*Q := by
    unfold total Q
    rw [show sigmaPE 3 3*sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 67 1 = 95569920 by decide,
      show sigmaPE f 2 = f*f+f+1 by norm_num [sigmaPE]; ring]
    ring
  rw [val] at bound
  rw [val,sig] at bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at bad
  have eq := sufficient (N := 49221081*f*f*P) (S := 95569920*(f*f+f+1)*Q)
    (by rw [show 2*(49221081*f*f*P) = (2*49221081)*(f*f*P) by ring]
        exact dvd_mul_of_dvd_left (by decide : 18 ∣ 2*49221081) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) bad
  have even : 16 ∣ Q :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice pp hp) (twice pq hq))
      (twice pr hr)) (twice ps hs)
  apply excludeSquare hf hi bound
  rw [Nat.mul_assoc 2, ← eq, Nat.mul_assoc 16, Nat.mul_comm 16]
  exact Nat.mul_dvd_mul (dvd_refl _) even

private lemma noSquareFirst {f p q r s d z i j k l : ℕ}
    (hf : 75 ≤ f) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (hz : z ≠ 0) (hx : 3^d*f^z*p^i*q^j*r^k*s^l ≤ 166)
    (bound : value f p q r s (3+d) 2 1 1 (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total f p q r s (3+d) 2 1 1 (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value f p q r s (3+d) 2 1 1 (1+z) (1+i) (1+j) (1+k) (1+l)) = true) : False := by
  have fpos : 0 < f := by omega
  have ppos := pp.pos
  have qpos := pq.pos
  have rpos := pr.pos
  have spos := ps.pos
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ z)
  rw [show 3^d*f^(1+w)*p^i*q^j*r^k*s^l = f*(3^d*f^w*p^i*q^j*r^k*s^l) by
    rw [pow_add];ring] at hx
  have hi := (smallFactors fpos (by positivity) hx).1
  have small := smallRemainder hf hx
  obtain ⟨a1,h1⟩ := smallFactors (by positivity) (by positivity) small
  obtain ⟨a2,h2⟩ := smallFactors (by positivity) (by positivity) a1
  obtain ⟨a3,h3⟩ := smallFactors (by positivity) (by positivity) a2
  obtain ⟨a4,h4⟩ := smallFactors (by positivity) (by positivity) a3
  obtain ⟨a5,h5⟩ := smallFactors (by positivity) (by positivity) a4
  have ed := vanish (by decide) a5
  have ew := vanish (by omega) h5
  have ei := vanish (by omega) h4
  have ej := vanish (by omega) h3
  have ek := vanish (by omega) h2
  have el := vanish (by omega) h1
  rw [ed,ew,ei,ej,ek,el] at bound bad
  simp only [Nat.add_zero, show (1:ℕ)+1 = 2 by decide] at bound bad
  exact finalSquare hf hi pp pq pr ps hp hq hr hs bound bad

set_option maxHeartbeats 850000 in
private lemma avoidGap {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v b₀ c₀ z i j k l < 10^21)
    (div : 3786237 ∣ value f p q r s u v b₀ c₀ z i j k l) :
    gap (total f p q r s u v b₀ c₀ z i j k l - 2*value f p q r s u v b₀ c₀ z i j k l) = false := by
  have leastf : 3 < f := by omega
  have leastp : 3 < p := by omega
  have leastq : 3 < q := by omega
  have leastr : 3 < r := by omega
  have leasts : 3 < s := by omega
  have dn : 7 ∣ value f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total f p q r s u v b₀ c₀ z i j k l - 2*value f p q r s u v b₀ c₀ z i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have d27 : 27 ∣ value f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  obtain ⟨nd,n27,tiny⟩ := gapLimits dn d27 absent
  have no13 : ¬ 7 ∣ sigmaPE 13 v := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have no23 : ¬ 7 ∣ sigmaPE 23 b₀ := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hlower := lowerPower hv no13
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le hlower
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hb₀
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hf hp hq hr hs bound tiny
  obtain ⟨low1,ld8⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨low2,ld7⟩ := smallFactors (by positivity) (by positivity) low1
  obtain ⟨low3,ld6⟩ := smallFactors (by positivity) (by positivity) low2
  obtain ⟨low4,ld5⟩ := smallFactors (by positivity) (by positivity) low3
  obtain ⟨low5,ld4⟩ := smallFactors (by positivity) (by positivity) low4
  obtain ⟨low6,ld3⟩ := smallFactors (by positivity) (by positivity) low5
  obtain ⟨low7,ld2⟩ := smallFactors (by positivity) (by positivity) low6
  obtain ⟨-,ld1⟩ := smallFactors (by positivity) (by positivity) low7
  have upper13 := atMostOne (by decide) (by decide) ld1
  have ed1 : d1 = 0 := by
    by_contra! h
    apply no13
    rw [neZero upper13 h]
    decide
  have upper23 := atMostOne (by decide) (by decide) ld2
  have ed2 : d2 = 0 := by
    by_contra! h
    apply no23
    rw [neZero upper23 h]
    decide
  have upper67 := atMostOne (by decide) (by decide) ld3
  have ed3 : d3 = 0 := by
    by_contra! h
    apply n27
    rw [ed1, ed2, neZero upper67 h]
    simp only [Nat.add_zero,show (1:ℕ)+1 = 2 by decide]
    have cert : 27 ∣ sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 67 2 := by decide
    unfold total
    rw [show sigmaPE 3 (3+d0)*sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 67 2 =
      sigmaPE 3 (3+d0)*(sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 67 2) by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right cert _) _) _) _) _) _
  rw [ed1,ed2,ed3] at hx bound d27 n27 absent
  simp only [Nat.add_zero] at bound d27 n27 absent
  simp only [pow_zero, Nat.mul_one] at hx
  have bad' : gap (total f p q r s (3+d0) 2 1 1 (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) -
      2*value f p q r s (3+d0) 2 1 1 (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)) = true := by
    simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using absent
  have ed4 : d4 = 0 := by
    by_contra! h
    apply noSquareFirst (f := f) (d := d0) (i := d5) (j := d6) (k := d7) (l := d8)
      (by omega) pp pq pr ps leastp leastq leastr leasts h
    · exact hx
    · exact bound
    · exact bad'
  have ed5 : d5 = 0 := by
    by_contra! h
    apply noSquareFirst (f := p) (d := d0) (i := d4) (j := d6) (k := d7) (l := d8)
      (by omega) pf pq pr ps leastf leastq leastr leasts h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad'
  have ed6 : d6 = 0 := by
    by_contra! h
    apply noSquareFirst (f := q) (d := d0) (i := d4) (j := d5) (k := d7) (l := d8)
      (by omega) pf pp pr ps leastf leastp leastr leasts h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad'
  have ed7 : d7 = 0 := by
    by_contra! h
    apply noSquareFirst (f := r) (d := d0) (i := d4) (j := d5) (k := d6) (l := d8)
      (by omega) pf pp pq ps leastf leastp leastq leasts h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad'
  have ed8 : d8 = 0 := by
    by_contra! h
    apply noSquareFirst (f := s) (d := d0) (i := d4) (j := d5) (k := d6) (l := d7)
      (by omega) pf pp pq pr leastf leastp leastq leastr h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad'
  rw [ed4,ed5,ed6,ed7,ed8] at d27 n27 absent
  simp only [Nat.add_zero] at d27 n27 absent
  have heq : total f p q r s (3+d0) 2 1 1 1 1 1 1 1 =
      9*(265472*sigmaPE 3 (3+d0)*(f+1)*(p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total
    norm_num [sigmaPE]
    ring
  exact noResidue pf pp pq pr ps leastf leastp leastq leastr leasts
    d27 n27 absent (by decide) heq

private lemma noFixed {p u v b₀ c₀ : ℕ} (pp : p.Prime) (hp : 75 ≤ p) :
    ¬ p ∣ 3^u*7^1*13^v*23^b₀*67^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := 1) pp (by decide) (by omega)))
      (ndvd_pow (p := 13) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := b₀) pp (by decide) (by omega)))
      (ndvd_pow (p := 67) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^1*13^v*23^b₀*67^c₀).divisors, d = sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 23 b₀*sigmaPE 67 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p67 : Nat.Prime 67 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^1 :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p13 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^u*7^1*13^v :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := u) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p23 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p23 p13 (by decide)))
  have h67 : ¬ 67 ∣ 3^u*7^1*13^v*23^b₀ :=
    (ndvd_mul2 p67 (ndvd_mul2 p67 (ndvd_mul2 p67 (ndvd_pow (p := 3) (e := u) p67 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p67 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p67 p13 (by decide)))
      (ndvd_pow (p := 23) (e := b₀) p67 p23 (by decide)))
  rw [sig_mul_pow p67 h67,
    sig_mul_pow p23 h23,
    sig_mul_pow p13 h13,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v b₀ c₀ z i j k l < 10^21)
    (hw : (value f p q r s u v b₀ c₀ z i j k l).Weird) : False := by
  have hnf : ¬ f ∣ 3^u*7^1*13^v*23^b₀*67^c₀ :=
    (noFixed pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^1*13^v*23^b₀*67^c₀*f^z :=
    (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^1*13^v*23^b₀*67^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^1*13^v*23^b₀*67^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^1*13^v*23^b₀*67^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value f p q r s u v b₀ c₀ z i j k l
  let w := total f p q r s u v b₀ c₀ z i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase]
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hb₀ hc₀
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cf,hlower⟩ := firstCap
    (le_trans (by decide : 1500000 ≤ 3786237) hb)
    (by omega : 33 ≤ f) hp hq hr hs hz hi hj hk hl bound
  have fm := extend hpos pf hnf cf hB z
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 3786237 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pf pp pq pr ps hf hp hq hr hs hu hv hb₀ hc₀ hz hi hj hk hl bound hd)
    · have cap := limits hf hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end SixtySeven

namespace FortyThree

private def seed : List ℕ :=
  [809991, 347139, 269997, 186921, 115713, 105651, 89999, 62307, 56511,
   38571, 35217, 26703, 20769, 18837, 15093, 12857, 11739, 8901,
   8127, 8073, 6923, 6279, 5031, 4347, 3913, 2967, 2709,
   2691, 2457, 2093, 1677, 1449, 1161, 989, 903, 897,
   819, 621, 559, 483, 387, 351, 301, 299, 273,
   207, 189, 161, 129, 117, 91, 69, 63, 43,
   39, 27, 23, 21, 13, 9, 7, 3, 1]

private theorem seedFull : Full 2429973 := by
  have h : ordered 2429973 2429973 seed = true := by decide +kernel
  have hsum : seed.sum = 2300907 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 2429973 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [43, 39, 27, 23, 21, 13, 9, 7, 3, 1]
  have h : ordered 2429973 2429973 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

private def Ready (a : ℕ) : Prop := 2429973 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 2429973)
    (hp : q.Prime) (hq : q ≤ 67) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (le_trans (by decide : 1500000 ≤ 2429973) (Nat.le_of_dvd old.2.1 old.1)) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v b₀ c₀ : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) :
    Ready (3^u*7^1*13^v*23^b₀*43^c₀) := by
  have r0 : Ready 2429973 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 89999 3 :=
    ofPadTest (ds := [91, 43, 23, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h13 : Pads 186921 13 :=
    ofPadTest (ds := [69, 63, 43, 27, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h13 (v-1)
  have h23 : Pads 105651 23 :=
    ofPadTest (ds := [117, 91, 63, 43, 39, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (b₀-1)
  have h43 : Pads 56511 43 :=
    ofPadTest (ds := [117, 91, 69, 63, 39, 27, 23, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h43 (c₀-1)
  have hEq : 3^u*7^1*13^v*23^b₀*43^c₀ =
      2429973*3^(u-3)*13^(v-1)*23^(b₀-1)*43^(c₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    nth_rw 1 [show c₀ = 1+(c₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r4

private def value (f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  3^u*7^1*13^v*23^b₀*43^c₀*f^z*p^i*q^j*r^k*s^l

private def total (f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 23 b₀*sigmaPE 43 c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v b₀ c₀ z i j k l < total f p q r s u v b₀ c₀ z i j k l) :
    10 * (total f p q r s u v b₀ c₀ z i j k l - 2 * value f p q r s u v b₀ c₀ z i j k l) ≤
      5 * value f p q r s u v b₀ c₀ z i j k l := by
  have hr' : 295252145362944 * total f p q r s u v b₀ c₀ z i j k l ≤
      640715537109375 * value f p q r s u v b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) 1))
      (sigma_bound (p := 13) (a := 12) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) b₀))
      (sigma_bound (p := 43) (a := 42) (by decide) c₀))
      (sigma_bound (p := f) (a := 74) (by omega) z))
      (sigma_bound (p := p) (a := 74) (by omega) i))
      (sigma_bound (p := q) (a := 74) (by omega) j))
      (sigma_bound (p := r) (a := 74) (by omega) k))
      (sigma_bound (p := s) (a := 74) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- A small excess forces a large product of the five remaining primes.
Each summand of T omits one of those primes. -/
private lemma fiveBound {A W B f p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 92*A < 47*W) (hb : 0 < B)
    (hn : N = A*(f*p*q*r*s)*B)
    (hs : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 230^5 < f*p*q*r*s := by
  let P := f*p*q*r*s
  let T := f*p*q*r+f*p*q*s+f*p*r*s+f*q*r*s+p*q*r*s
  have cover : P+T+1 ≤ (f+1)*(p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 46*T < P := by
    suffices W*(46*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(46*T) = 46*(W*T) by ring]
    rw [show 92*A*P = 46*(2*A*P) by ring,
      show 47*W*P = 47*(W*P) by ring] at z
    omega
  have hm : 3125*P^4 ≤ T^5 := calc
    _ = 3125 * ((f*p*q*r)*(f*p*q*s)*(f*p*r*s)*(f*q*r*s)*(p*q*r*s)) := by unfold P; ring
    _ ≤ T^5 := amgmFive _ _ _ _ _
  have hh : P^4*230^5 < P^4*P := calc
    _ = 46^5*(3125*P^4) := by ring
    _ ≤ 46^5*T^5 := Nat.mul_le_mul_left _ hm
    _ = (46*T)^5 := by rw [mul_pow]
    _ < P^5 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {f p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) < 10^21)
    (small : total f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) ≤
      2*value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)+22) :
    3^d0*13^d1*23^d2*43^d3*f^d4*p^d5*q^d6*r^d7*s^d8 ≤ 49 := by
  let B := 3^d0*13^d1*23^d2*43^d3*f^d4*p^d5*q^d6*r^d7*s^d8
  have hf1 : 0 < f := by omega
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) =
      31589649*(f*p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 61839360*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total f p q r s (3+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 3 d0)
      (le_refl (sigmaPE 7 1)))
      (sigLow 13 2 d1))
      (sigLow 23 1 d2))
      (sigLow 43 1 d3))
      (sigLow f 1 d4))
      (sigLow p 1 d5))
      (sigLow q 1 d6))
      (sigLow r 1 d7))
      (sigLow s 1 d8))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fiveBound (by decide : 22 < 61839360)
    (by decide : 92*31589649 < 47*61839360) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 31589649 hlarge.le)
  change B ≤ 49
  omega

set_option maxHeartbeats 850000 in
private lemma avoidGap {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v b₀ c₀ z i j k l < 10^21)
    (div : 2429973 ∣ value f p q r s u v b₀ c₀ z i j k l) :
    gap (total f p q r s u v b₀ c₀ z i j k l - 2*value f p q r s u v b₀ c₀ z i j k l) = false := by
  have leastf : 3 < f := by omega
  have leastp : 3 < p := by omega
  have leastq : 3 < q := by omega
  have leastr : 3 < r := by omega
  have leasts : 3 < s := by omega
  have dn : 7 ∣ value f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total f p q r s u v b₀ c₀ z i j k l - 2*value f p q r s u v b₀ c₀ z i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have d27 : 27 ∣ value f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  obtain ⟨nd,n27,tiny⟩ := gapLimits dn d27 absent
  have no13 : ¬ 7 ∣ sigmaPE 13 v := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have no23 : ¬ 7 ∣ sigmaPE 23 b₀ := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hlower := lowerPower hv no13
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le hlower
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hb₀
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hf hp hq hr hs bound tiny
  obtain ⟨low1,ld8⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨low2,ld7⟩ := smallFactors (by positivity) (by positivity) low1
  obtain ⟨low3,ld6⟩ := smallFactors (by positivity) (by positivity) low2
  obtain ⟨low4,ld5⟩ := smallFactors (by positivity) (by positivity) low3
  obtain ⟨low5,ld4⟩ := smallFactors (by positivity) (by positivity) low4
  obtain ⟨low6,ld3⟩ := smallFactors (by positivity) (by positivity) low5
  obtain ⟨low7,ld2⟩ := smallFactors (by positivity) (by positivity) low6
  obtain ⟨-,ld1⟩ := smallFactors (by positivity) (by positivity) low7
  have upper13 := atMostOne (by decide) (by decide) ld1
  have ed1 : d1 = 0 := by
    by_contra! h
    apply no13
    rw [neZero upper13 h]
    decide
  have upper23 := atMostOne (by decide) (by decide) ld2
  have ed2 : d2 = 0 := by
    by_contra! h
    apply no23
    rw [neZero upper23 h]
    decide
  have upper43 := atMostOne (by decide) (by decide) ld3
  have ed3 : d3 = 0 := by
    by_contra! h
    apply n27
    rw [ed1, ed2, neZero upper43 h]
    simp only [Nat.add_zero,show (1:ℕ)+1 = 2 by decide]
    have cert : 27 ∣ sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 43 2 := by decide
    unfold total
    rw [show sigmaPE 3 (3+d0)*sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 43 2 =
      sigmaPE 3 (3+d0)*(sigmaPE 7 1*sigmaPE 13 2*sigmaPE 23 1*sigmaPE 43 2) by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right cert _) _) _) _) _) _
  have ed4 := vanish (by omega) ld4
  have ed5 := vanish (by omega) ld5
  have ed6 := vanish (by omega) ld6
  have ed7 := vanish (by omega) ld7
  have ed8 := vanish (by omega) ld8
  rw [ed1,ed2,ed3,ed4,ed5,ed6,ed7,ed8] at d27 n27 absent
  simp only [Nat.add_zero] at d27 n27 absent
  have heq : total f p q r s (3+d0) 2 1 1 1 1 1 1 1 =
      9*(171776*sigmaPE 3 (3+d0)*(f+1)*(p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total
    norm_num [sigmaPE]
    ring
  exact noResidue pf pp pq pr ps leastf leastp leastq leastr leasts
    d27 n27 absent (by decide) heq

private lemma noFixed {p u v b₀ c₀ : ℕ} (pp : p.Prime) (hp : 75 ≤ p) :
    ¬ p ∣ 3^u*7^1*13^v*23^b₀*43^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := 1) pp (by decide) (by omega)))
      (ndvd_pow (p := 13) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := b₀) pp (by decide) (by omega)))
      (ndvd_pow (p := 43) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^1*13^v*23^b₀*43^c₀).divisors, d = sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 23 b₀*sigmaPE 43 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p43 : Nat.Prime 43 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^1 :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p13 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^u*7^1*13^v :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := u) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p23 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p23 p13 (by decide)))
  have h43 : ¬ 43 ∣ 3^u*7^1*13^v*23^b₀ :=
    (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_pow (p := 3) (e := u) p43 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p43 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p43 p13 (by decide)))
      (ndvd_pow (p := 23) (e := b₀) p43 p23 (by decide)))
  rw [sig_mul_pow p43 h43,
    sig_mul_pow p23 h23,
    sig_mul_pow p13 h13,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {f p q r s u v b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 75 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v b₀ c₀ z i j k l < 10^21)
    (hw : (value f p q r s u v b₀ c₀ z i j k l).Weird) : False := by
  have hnf : ¬ f ∣ 3^u*7^1*13^v*23^b₀*43^c₀ :=
    (noFixed pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^1*13^v*23^b₀*43^c₀*f^z :=
    (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^1*13^v*23^b₀*43^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^1*13^v*23^b₀*43^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^1*13^v*23^b₀*43^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value f p q r s u v b₀ c₀ z i j k l
  let w := total f p q r s u v b₀ c₀ z i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase]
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hb₀ hc₀
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cf,hlower⟩ := firstCap
    (le_trans (by decide : 1500000 ≤ 2429973) hb)
    (by omega : 33 ≤ f) hp hq hr hs hz hi hj hk hl bound
  have fm := extend hpos pf hnf cf hB z
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 2429973 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pf pp pq pr ps hf hp hq hr hs hu hv hb₀ hc₀ hz hi hj hk hl bound hd)
    · have cap := limits hf hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FortyThree

end FiveFromSeventyFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx,hyList,hlen⟩ := hm
    rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,e₀⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨⟨a4,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, -, he₀⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hb₀⟩, ⟨-, rfl, hc₀⟩⟩ := hx
    subst e₀
    rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hyList
    obtain ⟨hf, -, pf, -, hz,
      hp, -, pp, -, hi,
      hq, -, pq, -, hj,
      hr, -, pr, -, hk,
      hs, -, ps, -, hl, -⟩ := hyList
    suffices h : ∀ N : ℕ, N = FiveFromSeventyFive.SixtySeven.value f p q r s u v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [FiveFromSeventyFive.SixtySeven.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact FiveFromSeventyFive.SixtySeven.notWeird pf pp pq pr ps hf hp hq hr hs
      hu hv hb₀ hc₀ hz hi hj hk hl hN hweird
  · intro xs ys hm _
    obtain ⟨hx,hyList,hlen⟩ := hm
    rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,e₀⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨⟨a4,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, -, he₀⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hb₀⟩, ⟨-, rfl, hc₀⟩⟩ := hx
    subst e₀
    rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hyList
    obtain ⟨hf, -, pf, -, hz,
      hp, -, pp, -, hi,
      hq, -, pq, -, hj,
      hr, -, pr, -, hk,
      hs, -, ps, -, hl, -⟩ := hyList
    suffices h : ∀ N : ℕ, N = FiveFromSeventyFive.FortyThree.value f p q r s u v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [FiveFromSeventyFive.FortyThree.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact FiveFromSeventyFive.FortyThree.notWeird pf pp pq pr ps hf hp hq hr hs
      hu hv hb₀ hc₀ hz hi hj hk hl hN hweird
