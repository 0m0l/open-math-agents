import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
# The five-prime split from 91 after 3³ · 7ᵛ · 19ʸ · 23ᵇ · 31ᶜ

Credit: @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906). The exponent v is at least two
and the product is below 10²¹.

Use the given hypotheses for 101 and for all primes at least 129.
The six remaining first primes are 97, 103, 107, 109, 113 and 127.
Check each first prime separately, in three ranges of the second
prime. When the last exponent is at least two,
also test divisibility by the prefix gcd, strengthening the size
test used in https://lefttosolve.com/r/96600. This eliminates
a possible residue of 15 when the gcd is six.

The proper divisors of 17922681 represent every sum from 46
through 17098073. Coprime residue representatives let us increase
the initial exponents. Digit expansions then extend the interval
through half the final number. Paying the excess σ(n) − 2n leaves
a complementary set of proper divisors whose sum is n.

Below 46 the only gaps are 2, 5, 6, 14, 15 and 18. Every common
divisor of twice a prefix and its divisor sum divides the final
excess. This prunes all prefixes with gcd at least 19.

Write n = a · sˡ for the largest prime s and put w = σ(a), h = 2a − w.
Primitivity gives h > 0 and abundance gives hs < 2a. A missing excess
must equal w mod h for l = 1. For l ≥ 2 it forces s = 1 + ⌊w/h⌋,
and the first two base-s digits give the excess as w(1+s) mod s².
The proof checks the cutoffs 366, 903, 1620 by kernel reduction.

Thanks to @billylubanski for desk notes 2517909 and 2518852 on
the six exceptional sums and final exponent split. The interval
arguments also use our cases https://lefttosolve.com/r/96592 and
https://lefttosolve.com/r/96593.

The digit and modular arguments adapt @sturdy4days' earlier cases
https://lefttosolve.com/r/96422, https://lefttosolve.com/r/96448,
https://lefttosolve.com/r/96511 and https://lefttosolve.com/r/96288
and our five-prime argument for 3⁸ · 7ᵘ · 23ᵛ · 37ʸ.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SevenNineteenFrom91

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
    (!gap (w%h) && (!gap ((w*(2+w/h))%((1+w/h)^2)) ||
      Nat.blt 0 (((w*(2+w/h))%((1+w/h)^2)) % Nat.gcd (2*n) w)))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 91 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
    x%17 != 0 && x%19 != 0 && x%23 != 0 && x%29 != 0 && x%31 != 0 && x%37 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || Nat.ble 19 (Nat.gcd (2*n) w) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m (last+2) || (cutAt n w m lim &&
    walk (fun x => Nat.ble (last+2) x && cutAt n w m x) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim))

private def stageR := grow 0 1620 finish

private def stageQ := grow 1 903 stageR

/-- Split the second prime into three ranges to keep kernel memory bounded. -/
private def segment (p : ℕ) : ℕ := if p < 151 then 0 else if p < 180 then 1 else 2

private def inRange (b p n w : ℕ) : Bool :=
  if segment p = b then stageQ p n w else true

private def stageP (b : ℕ) := grow 2 366 (inRange b)

private def initial (b f u v y b₀ c₀ z : ℕ) := enter (stageP b) f
  (3^u*7^v*19^y*23^b₀*31^c₀*f^z)
  (sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 b₀*sigmaPE 31 c₀*sigmaPE f z)

private def row (f u b : ℕ) : Bool :=
  [2, 3, 4, 5, 6].all fun v =>
  [1, 2, 3, 4].all fun y =>
  [1, 2, 3].all fun b₀ =>
  [1, 2, 3].all fun c₀ =>
  [1, 2, 3].all (initial b f u v y b₀ c₀)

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

/-- For the five variable exponents we use residue representatives in a fixed coprime factor. -/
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

private theorem coreFull {u v y b₀ c₀ : ℕ}
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) :
    Ready (3^u*7^v*19^y*23^b₀*31^c₀) := by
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
    h23 (b₀-1)
  have h31 : Pads 578151 31 :=
    ofPadTest (ds := [69, 63, 57, 49, 27, 23, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r5 := readyPow r4 (by decide) (by decide) (by decide) (by decide) (by decide)
    h31 (c₀-1)
  have hEq : 3^u*7^v*19^y*23^b₀*31^c₀ =
      17922681*3^(u-3)*7^(v-2)*19^(y-1)*23^(b₀-1)*31^(c₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 2+(v-2) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    nth_rw 1 [show c₀ = 1+(c₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert97_0 : PLift (row 97 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert97_1 : PLift (row 97 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert97_2 : PLift (row 97 3 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert103_0 : PLift (row 103 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert103_1 : PLift (row 103 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert103_2 : PLift (row 103 3 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert107_0 : PLift (row 107 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert107_1 : PLift (row 107 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert107_2 : PLift (row 107 3 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert109_0 : PLift (row 109 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert109_1 : PLift (row 109 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert109_2 : PLift (row 109 3 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert113_0 : PLift (row 113 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert113_1 : PLift (row 113 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert113_2 : PLift (row 113 3 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert127_0 : PLift (row 127 3 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert127_1 : PLift (row 127 3 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert127_2 : PLift (row 127 3 2 = true) := ⟨by decide +kernel⟩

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

private lemma stageOK {p f u v y b₀ c₀ z : ℕ}
    (hfs : f = 97 ∨ f = 103 ∨ f = 107 ∨ f = 109 ∨ f = 113 ∨ f = 127)
    (hu : 3 ≤ u) (hu' : u ≤ 3)
    (hv : 2 ≤ v) (hv' : v ≤ 6)
    (hy : 1 ≤ y) (hy' : y ≤ 4)
    (hb₀ : 1 ≤ b₀) (hb₀' : b₀ ≤ 3)
    (hc₀ : 1 ≤ c₀) (hc₀' : c₀ ≤ 3)
    (hz : 1 ≤ z) (hz' : z ≤ 3) :
    initial (segment p) f u v y b₀ c₀ z = true := by
  have hr : row f u (segment p) = true := by
    have split : segment p = 0 ∨ segment p = 1 ∨ segment p = 2 := by
      unfold segment
      by_cases h : p < 151
      · simp [h]
      by_cases k : p < 180 <;> simp [h,k]
    rw [show u = 3 by omega]
    rcases hfs with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases split with h | h | h <;> rw [h]
      · exact cert97_0.down
      · exact cert97_1.down
      · exact cert97_2.down
    · rcases split with h | h | h <;> rw [h]
      · exact cert103_0.down
      · exact cert103_1.down
      · exact cert103_2.down
    · rcases split with h | h | h <;> rw [h]
      · exact cert107_0.down
      · exact cert107_1.down
      · exact cert107_2.down
    · rcases split with h | h | h <;> rw [h]
      · exact cert109_0.down
      · exact cert109_1.down
      · exact cert109_2.down
    · rcases split with h | h | h <;> rw [h]
      · exact cert113_0.down
      · exact cert113_1.down
      · exact cert113_2.down
    · rcases split with h | h | h <;> rw [h]
      · exact cert127_0.down
      · exact cert127_1.down
      · exact cert127_2.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega) b₀ (by simp; omega)
    c₀ (by simp; omega) z (by simp; omega)

/-- A prefix can be discarded when its deficiency is nonpositive or when
its two components have a common divisor larger than every exceptional sum. -/
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ∀ d : ℕ, d ∣ 2*n → d ∣ w → d < 19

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

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 91 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 91) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,
    rem 3 (by decide) (by decide)⟩,rem 5 (by decide) (by decide)⟩,
    rem 7 (by decide) (by decide)⟩,rem 11 (by decide) (by decide)⟩,
    rem 13 (by decide) (by decide)⟩,rem 17 (by decide) (by decide)⟩,
    rem 19 (by decide) (by decide)⟩,rem 23 (by decide) (by decide)⟩,
    rem 29 (by decide) (by decide)⟩,rem 31 (by decide) (by decide)⟩,
    rem 37 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 91 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 3)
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

private def value (f p q r s u v y b₀ c₀ z i j k l : ℕ) :=
  3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i*q^j*r^k*s^l

private def total (f p q r s u v y b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 b₀*sigmaPE 31 c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private def prefixN (f p q r u v y b₀ c₀ z i j k : ℕ) :=
  3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i*q^j*r^k

private def prefixW (f p q r u v y b₀ c₀ z i j k : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 b₀*sigmaPE 31 c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k

set_option maxHeartbeats 600000 in
private lemma limits {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (hf : 91 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v y b₀ c₀ z i j k l < total f p q r s u v y b₀ c₀ z i j k l) :
    10 * (total f p q r s u v y b₀ c₀ z i j k l - 2 * value f p q r s u v y b₀ c₀ z i j k l) ≤
      5 * value f p q r s u v y b₀ c₀ z i j k l := by
  have hr' : 841802544000000 * total f p q r s u v y b₀ c₀ z i j k l ≤
      1775290328630637 * value f p q r s u v y b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) v))
      (sigma_bound (p := 19) (a := 18) (by decide) y))
      (sigma_bound (p := 23) (a := 22) (by decide) b₀))
      (sigma_bound (p := 31) (a := 30) (by decide) c₀))
      (sigma_bound (p := f) (a := 90) (by omega) z))
      (sigma_bound (p := p) (a := 90) (by omega) i))
      (sigma_bound (p := q) (a := 90) (by omega) j))
      (sigma_bound (p := r) (a := 90) (by omega) k))
      (sigma_bound (p := s) (a := 90) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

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

/- Lowering all varying primes to 91 gives a finite exponent box. -/
set_option maxHeartbeats 600000 in
private lemma sizes {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (hf : 91 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (huFix : u ≤ 3)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y b₀ c₀ z i j k l < 10^21) :
    u ≤ 3 ∧ v ≤ 6 ∧ y ≤ 4 ∧ b₀ ≤ 3 ∧ c₀ ≤ 3 ∧ z ≤ 3 ∧ i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 := by
  have low {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ}
      (ha0 : a0 ≤ u) (ha1 : a1 ≤ v) (ha2 : a2 ≤ y) (ha3 : a3 ≤ b₀) (ha4 : a4 ≤ c₀) (ha5 : a5 ≤ z) (ha6 : a6 ≤ i) (ha7 : a7 ≤ j) (ha8 : a8 ≤ k) (ha9 : a9 ≤ l) :
      3^a0*7^a1*19^a2*23^a3*31^a4*91^a5*91^a6*91^a7*91^a8*91^a9 < 10^21 := by
    have sq {o t j : ℕ} (ho : 91 ≤ o) (hj : j ≤ t) : 91^j ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) ha0)
      (Nat.pow_le_pow_right (by decide : 0 < 7) ha1))
      (Nat.pow_le_pow_right (by decide : 0 < 19) ha2))
      (Nat.pow_le_pow_right (by decide : 0 < 23) ha3))
      (Nat.pow_le_pow_right (by decide : 0 < 31) ha4))
      (sq (by omega : 91 ≤ f) ha5))
      (sq (by omega : 91 ≤ p) ha6))
      (sq (by omega : 91 ≤ q) ha7))
      (sq (by omega : 91 ≤ r) ha8))
      (sq (by omega : 91 ≤ s) ha9)) bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huFix
  · by_contra! h
    exact (not_le_of_gt (low hu h hy hb₀ hc₀ hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hb₀ hc₀ hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy h hc₀ hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ h hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hc₀ h hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hc₀ hz h hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hc₀ hz hi h hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hc₀ hz hi hj h hl)) (by decide)

private lemma checked {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 91 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (huFix : u ≤ 3)
    (hfs : f = 97 ∨ f = 103 ∨ f = 107 ∨ f = 109 ∨ f = 113 ∨ f = 127)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y b₀ c₀ z i j k l < 10^21)
    (hab : 2 * value f p q r s u v y b₀ c₀ z i j k l < total f p q r s u v y b₀ c₀ z i j k l)
    (need : Needed (prefixN f p q r u v y b₀ c₀ z i j k) (prefixW f p q r u v y b₀ c₀ z i j k)) :
    finish r (prefixN f p q r u v y b₀ c₀ z i j k) (prefixW f p q r u v y b₀ c₀ z i j k) = true := by
  obtain ⟨hu',hv',hy',hb₀',hc₀',hz',hi',hj',hk'⟩ :=
    sizes hf hp hq hr hs hu hv hy hb₀ hc₀ huFix hz hi hj hk hl bound
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 3^u*7^v*19^y*23^b₀*31^c₀*f^z
  let b := sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 b₀*sigmaPE 31 c₀*sigmaPE f z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have sB := enterOK (x := f) (next := stageP (segment p)) dB
    (stageOK (p := p) hfs hu hu' hv hv' hy hy' hb₀ hb₀' hc₀ hc₀' hz hz')
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK (m := 2) (lim := 366) (next := inRange (segment p)) pp hp (by omega) hi hi'
    bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  simp only [inRange] at cP
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 903) (next := stageR) pq hq (by omega) hj hj'
    bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  exact growOK (m := 0) (lim := 1620) (next := finish) pr hr (by omega) hk hk'
    bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 17000000 ≤ a)
    (hp : 60 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 900000000 ≤ a*p^i := le_trans (by decide : 900000000 ≤ 17000000*60)
    (Nat.mul_le_mul ha (by omega))
  have c : 33000000000 ≤ a*p^i*q^j := le_trans (by decide : 33000000000 ≤ 900000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 1200000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1200000000000 ≤ 33000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 17000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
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
    (hd : 17922681 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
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
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false ∨
      Nat.blt 0 (((w*(2+w/h))%((1+w/h)^2)) % Nat.gcd (2*a) w) = true at many
    have hdvd : Nat.gcd (2*a) w ∣ t := by
      unfold t
      apply Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    rw [modEq, hg, Nat.mod_eq_zero_of_dvd hdvd] at many
    exact (by decide : ¬ (true = false ∨ Nat.blt 0 0 = true)) many

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma noFixed {p u v y b₀ c₀ : ℕ} (pp : p.Prime) (hp : 91 ≤ p) :
    ¬ p ∣ 3^u*7^v*19^y*23^b₀*31^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 19) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := b₀) pp (by decide) (by omega)))
      (ndvd_pow (p := 31) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v y b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^v*19^y*23^b₀*31^c₀).divisors, d = sigmaPE 3 u*sigmaPE 7 v*sigmaPE 19 y*sigmaPE 23 b₀*sigmaPE 31 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p31 : Nat.Prime 31 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h19 : ¬ 19 ∣ 3^u*7^v :=
    (ndvd_mul2 p19 (ndvd_pow (p := 3) (e := u) p19 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p19 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^u*7^v*19^y :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := u) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p23 p7 (by decide)))
      (ndvd_pow (p := 19) (e := y) p23 p19 (by decide)))
  have h31 : ¬ 31 ∣ 3^u*7^v*19^y*23^b₀ :=
    (ndvd_mul2 p31 (ndvd_mul2 p31 (ndvd_mul2 p31 (ndvd_pow (p := 3) (e := u) p31 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p31 p7 (by decide)))
      (ndvd_pow (p := 19) (e := y) p31 p19 (by decide)))
      (ndvd_pow (p := 23) (e := b₀) p31 p23 (by decide)))
  rw [sig_mul_pow p31 h31,
    sig_mul_pow p23 h23,
    sig_mul_pow p19 h19,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 91 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (huFix : u ≤ 3)
    (hfs : f = 97 ∨ f = 103 ∨ f = 107 ∨ f = 109 ∨ f = 113 ∨ f = 127)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y b₀ c₀ z i j k l < 10^21)
    (hw : (value f p q r s u v y b₀ c₀ z i j k l).Weird)
    (proper : ∀ d ∈ (value f p q r s u v y b₀ c₀ z i j k l).properDivisors, d.Deficient) : False := by
  have hnf : ¬ f ∣ 3^u*7^v*19^y*23^b₀*31^c₀ :=
    (noFixed pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^v*19^y*23^b₀*31^c₀*f^z :=
    (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value f p q r s u v y b₀ c₀ z i j k l
  let w := total f p q r s u v y b₀ c₀ z i j k l
  let a := prefixN f p q r u v y b₀ c₀ z i j k
  let b := prefixW f p q r u v y b₀ c₀ z i j k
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
  obtain ⟨hfixed,hzero,h0⟩ := coreFull hu hv hy hb₀ hc₀
  have before : 3^u*7^v*19^y*23^b₀*31^c₀*f^z*p^i*q^j*r^k < 10^21 := by
    apply lt_of_le_of_lt _ bound
    change _ ≤ _*s^l
    exact Nat.le_mul_of_pos_right _ (pow_pos hs1 _)
  have baseLow := Nat.le_of_dvd hzero hfixed
  have cf := (caps (le_trans (by decide : 17000000 ≤ 17922681) baseLow)
    (by omega : 60 ≤ f) hp hq hr hz hi hj hk before).1
  have hB := extend hzero pf hnf cf h0 z
  have hbase : 17922681 ∣ 3^u*7^v*19^y*23^b₀*31^c₀*f^z :=
    dvd_trans hfixed (dvd_mul_right _ _)
  have hpos : 0 < 3^u*7^v*19^y*23^b₀*31^c₀*f^z := by positivity
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 17000000 ≤ 17922681) hb)
    (by omega : 60 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pp pq pr hf hp hq hr hs hu hv hy hb₀ hc₀ huFix hfs hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 17922681 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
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

end SevenNineteenFrom91

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1
  intro closes known xs ys hm hpair
  obtain ⟨at101, from129⟩ := known
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,v⟩, _ | ⟨⟨a2,y⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨⟨a4,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hb₀⟩, ⟨-, rfl, hc₀⟩⟩ := hx
  subst u
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hf,hf2,pf,of',hz,rest⟩ := hyList
  by_cases h129 : 129 ≤ f
  · exact from129 [(3,3),(7,v),(19,y),(23,b₀),(31,c₀)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,⟨h129,hf2,pf,of',hz,rest⟩,rfl⟩ hpair
  by_cases h101 : f = 101
  · subst f
    exact at101 [(3,3),(7,v),(19,y),(23,b₀),(31,c₀),(101,z)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,rest,rfl⟩ hpair
  have hfs : f = 97 ∨ f = 103 ∨ f = 107 ∨ f = 109 ∨ f = 113 ∨ f = 127 := by
    have tab : ∀ t : Fin 129, 91 ≤ t.val → t.val ≠ 101 → t.val.Prime →
        t.val = 97 ∨ t.val = 103 ∨ t.val = 107 ∨ t.val = 109 ∨ t.val = 113 ∨ t.val = 127 :=
      by decide +kernel
    exact tab ⟨f,by omega⟩ hf h101 pf
  obtain ⟨hp, -, pp, -, hi, hq, -, pq, -, hj, hr, -, pr, -, hk, hs, -, ps, -, hl, -⟩ := rest
  suffices h : ∀ N : ℕ, N = SevenNineteenFrom91.value f p q r s 3 v y b₀ c₀ z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [SevenNineteenFrom91.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact SevenNineteenFrom91.notWeird pf pp pq pr ps hf hp hq hr hs
    (by decide) hv hy hb₀ hc₀ (by decide) hfs hz hi hj hk hl hN hweird hproper
