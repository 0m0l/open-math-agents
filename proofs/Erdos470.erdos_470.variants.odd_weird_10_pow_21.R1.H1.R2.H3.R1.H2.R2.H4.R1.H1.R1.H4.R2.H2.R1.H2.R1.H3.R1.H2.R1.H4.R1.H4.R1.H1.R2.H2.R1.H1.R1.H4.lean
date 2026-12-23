import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-
# The 9 · 5ᵘ · 23ᵛ case with four further primes

Credit: @sturdy4days. This closes one branch of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906). We assume u ≥ 2, v ≥ 1 and the
remaining primes p < q < r < s start above 32. The size bound is 10²¹.

Proper divisors of 5175 give every sum from 23 through 4474. To increase
the powers of 5 and 23, use small representatives of all residues in a
coprime factor. For the four larger primes extend the interval by a base
expansion. This pays the excess σ(n) - 2n, so the complementary divisors
sum to n. Below 23 the only missing sums are 2, 7, 11, 22.

For n = a · sˡ let w = σ(a) and h = 2a - w. Primitivity gives h > 0.
Abundance gives hs < 2a. If a is small we certify h ≥ 60 so the last
interval still extends. The four gaps need examination only when 3 ∤ w.
For l = 1 we rule them out using w mod h. For l ≥ 2 a small excess forces
s = 1 + ⌊w/h⌋, and w(1+s) mod s² rules them out. All finite checks use
kernel reduction. The lemmas walkOK and growOK justify pruning the search.

The subset-sum and digit arguments adapt @sturdy4days' 353 case, receipt 96288.
Source: https://github.com/sturdy4days/open-math-agents/commit/8fcef0a2526f0f9563ca316e08b26938b907c423
The divisor-sum, coprimality, complement and disjoint-union lemmas adapt
@tic-top's 311 case and its cited earlier work in this repository.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace Factors23

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

/-- Stop as soon as a monotone size or abundance bound excludes the rest. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def gap (t : ℕ) : Bool := t == 2 || t == 7 || t == 11 || t == 22

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  h == 0 || Nat.ble w (h*(r+1)) ||
    ((Nat.ble 180000000000 n || Nat.ble 60 h) &&
     (w%3 == 0 || (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))))

private def tooLarge (n w p m : ℕ) : Bool :=
  Nat.ble (10^21) (n * p^(m+1)) ||
    (w%3 == 0 && Nat.ble 180000000000 (n * p^m))

private def indices : List ℕ := [1,2,3,4,5,6,7,8]

/-- Choose the next prime and its exponent. There are m further primes
before the last one. We retain prefixes that might be small or might
produce an excess not divisible by three. -/
private def grow (m : ℕ) (ps : List ℕ) (next : ℕ → ℕ → ℕ → Bool)
    (last n w : ℕ) : Bool :=
  walk (fun x => (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2))) ||
      tooLarge (n*x) w x m)
    (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => tooLarge (n*x^e) w x m)
        (fun e =>
          let z := n*x^e
          let b := w*sigmaPE x e
          (b%3 == 0 && Nat.ble 180000000000 (z*x^m)) || next x z b) indices)
    ps

private def primesP : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67]

private def primesQ : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def primesR : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449]

private def stageR := grow 0 primesR finish

private def stageQ := grow 1 primesQ stageR

private def stageP (u v : ℕ) := grow 2 primesP stageQ 35
    (9 * 5^u * 23^v) (13 * sigmaPE 5 u * sigmaPE 23 v)

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 45) - 1
  ((mask l >>> 23) &&& ones) == ones

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 23 ≤ t → 10 * t ≤ 8 * a → Paid a t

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
    (hl : 23 ≤ t) (hu : t + 23 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 23)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 23 < l.sum - 45 by omega, decide_true, Bool.and_true,
    show 23 + (t - 23) = t by omega] at hb
  exact ofMask hn t hb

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
    (cap : 230 * (q+1) ≤ 8*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 23 ≤ x ∧
        10*x ≤ 8*a ∧ (y = 0 ∨ 23 ≤ y) := by
      by_cases h : t < 23 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-23) q
        have hm := Nat.mod_lt (t-23) hq
        refine ⟨23 + (t-23)%q, (t-23)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 8 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (8 * (a * q^j)) = 8 * (q * (a * q^j)) by ring]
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

private def seed : List ℕ := [1725,1035,575,345,225,207,115,75,69,45,25,23,15,9,5,3,1]

private theorem seedFull : Full 5175 := by
  have h : ordered 5175 5175 seed = true := by decide +kernel
  have hsum : seed.sum = 4497 := by decide +kernel
  have hcover : central seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide) (ofCentral (ofOrdered h).1 hcover hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 5175 ∣ n) (hn : 0 < n)
    (ht : t < 23) (hg : gap t = false) : Paid n t := by
  have h : ordered 5175 5175 seed = true := by decide +kernel
  have test : ∀ i : Fin 23, gap i.val = false → (mask seed).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hg))

/-- For 5 and 23 we use residue representatives in a fixed coprime factor. -/
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 45, x % q = r ∧ Paid b x

private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 46).any fun x => x % q == r && (mask ds).testBit x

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

private lemma padStep {a b q : ℕ} (ha : 5175 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 23) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 574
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
  have hy : 23 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 8*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(8*a) = 8*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 5175 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 23) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private theorem coreFull {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) : Full (9*5^u*23^v) := by
  have h5 : Pads 207 5 := ofPadTest (ds := [9,3,1]) (by decide) (by decide +kernel)
  have h23 : Pads 225 23 := ofPadTest (ds := [45,25,15,9,5,3,1]) (by decide) (by decide +kernel)
  have hx := padPow (a := 5175) (le_refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide) h5 seedFull (u-2)
  have hy : 5175 ≤ 5175*5^(u-2) := Nat.le_mul_of_pos_right _ (by positivity)
  have he : 9*5^u*23^v = 5175*5^(u-2)*23^(v-1) := by
    nth_rw 1 [show u = 2 + (u-2) by omega]
    nth_rw 1 [show v = 1 + (v-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [he]
  exact padPow hy (by decide) (dvd_trans (by decide : 225 ∣ 5175) (dvd_mul_right _ _))
    (by decide) (by decide) (by decide) h23 hx (v-1)

/-- Split the certificate for the starting exponents into small groups. -/
private def row (u : ℕ) : Bool := [1,2,3,4,5,6,7,8,9].all (stageP u)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert0 : PLift ([2].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift ([3].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift ([4].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift ([5, 6].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift ([7, 8].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift ([9, 10, 11, 12].all row = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift ([13, 14, 15, 16, 17].all row = true) := ⟨by decide +kernel⟩

private lemma stageOK {u v : ℕ} (hu : 2 ≤ u) (hu' : u ≤ 17) (hv : 1 ≤ v) (hv' : v ≤ 9) :
    stageP u v = true := by
  have h : ([2] ++ [3] ++ [4] ++ [5, 6] ++ [7, 8] ++
      [9, 10, 11, 12] ++ [13, 14, 15, 16, 17]).all row = true := by
    simp only [List.all_append, cert0.down, cert1.down, cert2.down, cert3.down,
      cert4.down, cert5.down, cert6.down, Bool.and_self]
  have huM : u ∈ ([2] ++ [3] ++ [4] ++ [5, 6] ++ [7, 8] ++
      [9, 10, 11, 12] ++ [13, 14, 15, 16, 17] : List ℕ) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil]
    omega
  have hvM : v ∈ ([1,2,3,4,5,6,7,8,9] : List ℕ) := by simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp h u huM) v hvM

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def primesPData : PLift (∀ p : Fin 70, 37 ≤ p.val → p.val.Prime →
    p.val ∈ primesP) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def primesQData : PLift (∀ p : Fin 100, 37 ≤ p.val → p.val.Prime →
    p.val ∈ primesQ) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def primesRData : PLift (∀ p : Fin 450, 37 ≤ p.val → p.val.Prime →
    p.val ∈ primesR) := ⟨by decide +kernel⟩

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

private def Needed (n w : ℕ) : Prop := n < 180000000000 ∨ ¬ 3 ∣ w

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private lemma growOK {m last n w p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hp : last + 2 ≤ p) (he : 1 ≤ e) (he' : e ≤ 8)
    (hpM : p ∈ ps) (hpO : ps.Pairwise (· ≤ ·))
    (bound : n*p^e * p^(m+1) < 10^21)
    (need : Needed (n*p^e * p^m) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m ps next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have hp' : 0 < p := by omega
  have allow {a x : ℕ} (ha : a ≤ n*p^e) (hx : x ≤ p) : tooLarge a w x m = false := by
    unfold tooLarge
    have b := lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_left hx (m+1))) bound
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, bleFalse,
      beq_iff_eq, b, true_and]
    intro hw
    have hw' : 3 ∣ w*sigmaPE p e := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hw) _
    exact lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.pow_le_pow_left hx m))
      (Or.resolve_right need (not_not.mpr hw'))
  have top := walkOK hpO hpM (test := fun x => Nat.ble (x+1) (last+2) ||
      walk (fun d => tooLarge (n*x^d) w x m)
        (fun d =>
          let z := n*x^d
          let b := w*sigmaPE x d
          (b%3 == 0 && Nat.ble 180000000000 (z*x^m)) || next x z b) indices)
    (cut := fun x => (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2))) ||
      tooLarge (n*x) w x m) (by
        intro x hx
        have ax := allow (Nat.mul_le_mul_left n (hx.trans (grows hp' he))) hx
        rw [ax, Bool.or_false]
        simp only [Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
        exact fun h1 => ab x h1 hx) h
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (fun d hd => allow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp' hd)) (le_refl p)) top
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at step
  rcases step with ⟨skip,low⟩ | ok
  · have hd := Nat.dvd_of_mod_eq_zero skip
    exact False.elim ((Or.resolve_left need (not_lt_of_ge low)) hd)
  · exact ok

private def value (p q r s u v i j k l : ℕ) :=
  9*5^u*23^v*p^i*q^j*r^k*s^l

private def total (p q r s u v i j k l : ℕ) :=
  13*sigmaPE 5 u*sigmaPE 23 v*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private lemma ratio {a b c d p q r s : ℕ} (hp : a+1 ≤ p) (hq : b+1 ≤ q)
    (hr : c+1 ≤ r) (hs : d+1 ≤ s) (u v i j k l : ℕ) :
    9*4*22*a*b*c*d * total p q r s u v i j k l ≤
      13*5*23*(a+1)*(b+1)*(c+1)*(d+1) * value p q r s u v i j k l := by
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9*13) (sigma_bound (p := 5) (a := 4) (by decide) u))
      (sigma_bound (p := 23) (a := 22) (by decide) v))
    (sigma_bound hp i)) (sigma_bound hq j)) (sigma_bound hr k)) (sigma_bound hs l)
  unfold total value
  convert hx using 1 <;> ring

private lemma limits {p q r s u v i j k l : ℕ}
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l) :
    10 * (total p q r s u v i j k l - 2 * value p q r s u v i j k l) ≤
      8 * value p q r s u v i j k l ∧ p < 70 ∧ q < 100 ∧ r < 450 := by
  refine ⟨?_,?_,?_,?_⟩
  · have h0 := ratio
      (by omega : 36+1 ≤ p) (by omega : 36+1 ≤ q)
      (by omega : 36+1 ≤ r) (by omega : 36+1 ≤ s) u v i j k l
    norm_num at h0
    omega
  · by_contra! h
    have h0 := ratio
      (by omega : 69+1 ≤ p) (by omega : 69+1 ≤ q)
      (by omega : 69+1 ≤ r) (by omega : 69+1 ≤ s) u v i j k l
    norm_num at h0
    omega
  · by_contra! h
    have h0 := ratio
      (by omega : 36+1 ≤ p) (by omega : 99+1 ≤ q)
      (by omega : 99+1 ≤ r) (by omega : 99+1 ≤ s) u v i j k l
    norm_num at h0
    omega
  · by_contra! h
    have h0 := ratio
      (by omega : 36+1 ≤ p) (by omega : 38+1 ≤ q)
      (by omega : 449+1 ≤ r) (by omega : 449+1 ≤ s) u v i j k l
    norm_num at h0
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

private lemma sizes {p q r s u v i j k l : ℕ}
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10^21) :
    u ≤ 17 ∧ v ≤ 9 ∧ i ≤ 8 ∧ j ≤ 8 ∧ k ≤ 8 := by
  have hU : 5^2 ≤ 5^u := Nat.pow_le_pow_right (by decide) hu
  have hV : 23 ≤ 23^v := grows (by decide) hv
  have hI : 37 ≤ p^i := hp.trans (grows (by omega) hi)
  have hJ : 37 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 37 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 37 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 5^18 ≤ 5^u := Nat.pow_le_pow_right (by decide) h
    have hh : 9*5^18*23*37*37*37*37 ≤ value p q r s u v i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hx) hV) hI)
        hJ) hK) hL
    omega
  · by_contra! h
    have hx : 23^10 ≤ 23^v := Nat.pow_le_pow_right (by decide) h
    have hh : 9*5^2*23^10*37*37*37*37 ≤ value p q r s u v i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hU) hx) hI)
        hJ) hK) hL
    omega
  · by_contra! h
    have hx : 37^9 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 9*5^2*23*37^9*37*37*37 ≤ value p q r s u v i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hU) hV) hx)
        hJ) hK) hL
    omega
  · by_contra! h
    have hx : 37^9 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 9*5^2*23*37*37^9*37*37 ≤ value p q r s u v i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hU) hV) hI)
        hx) hK) hL
    omega
  · by_contra! h
    have hx : 37^9 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 9*5^2*23*37*37*37^9*37 ≤ value p q r s u v i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hU) hV) hI)
        hJ) hx) hL
    omega

private def prefixN (p q r u v i j k : ℕ) := 9*5^u*23^v*p^i*q^j*r^k

private def prefixW (p q r u v i j k : ℕ) :=
  13*sigmaPE 5 u*sigmaPE 23 v*sigmaPE p i*sigmaPE q j*sigmaPE r k

private lemma neededDown {n w n' w' : ℕ} (hl : n ≤ n') (hd : w ∣ w')
    (h : Needed n' w') : Needed n w := by
  rcases h with h | h
  · exact .inl (hl.trans_lt h)
  · exact .inr (fun d => h (dvd_trans d hd))

private lemma checked {p q r s u v i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10^21)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l)
    (hp' : p < 70) (hq' : q < 100) (hr' : r < 450)
    (need : Needed (prefixN p q r u v i j k) (prefixW p q r u v i j k)) :
    finish r (prefixN p q r u v i j k) (prefixW p q r u v i j k) = true := by
  obtain ⟨hu',hv',hi',hj',hk'⟩ := sizes hp hq hr hs hu hv hi hj hk hl bound
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 9*5^u*23^v
  let b := 13*sigmaPE 5 u*sigmaPE 23 v
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have dP : Needed (a*p^i*p^2) (b*sigmaPE p i) := by
    apply neededDown _ _ need
    · rw [show a*p^i*p^2 = a*p^i*p*p by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    · exact dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)
  have mP := primesPData.down ⟨p,hp'⟩ hp pp
  have cP := growOK (m := 2) (last := 35) (next := stageQ)
    hp hi hi' mP (by decide +kernel) bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) (stageOK hu hu' hv hv')
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have dQ : Needed (a*p^i*q^j*q^1) (b*sigmaPE p i*sigmaPE q j) := by
    rw [pow_one]
    exact neededDown (Nat.mul_le_mul_left _ (by omega)) (dvd_mul_right _ _) need
  have mQ := primesQData.down ⟨q,hq'⟩ (by change 37 ≤ q; omega) pq
  have cQ := growOK (m := 1) (next := stageR) hq hj hj' mQ (by decide +kernel) bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  have dR : Needed (a*p^i*q^j*r^k*r^0) (b*sigmaPE p i*sigmaPE q j*sigmaPE r k) := by
    rw [pow_zero, mul_one]
    exact need
  have mR := primesRData.down ⟨r,hr'⟩ (by change 37 ≤ r; omega) pr
  exact growOK (m := 0) (next := finish) hr hk hk' mR (by decide +kernel) bR dR
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ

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
    (hw : 22 < w) (hh : h+w = 2*a) (ht : t ≤ 22)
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

private lemma gapFacts {t : ℕ} (h : gap t = true) : t ≤ 22 ∧ ¬ 3 ∣ t := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq] at h
  omega

private lemma finishFacts {r n w : ℕ} (hw : w < 2*n)
    (hs : (2*n-w)*(r+1) < w) (h : finish r n w = true) :
    (180000000000 ≤ n ∨ 60 ≤ 2*n-w) ∧
      (3 ∣ w ∨ (gap (w%(2*n-w)) = false ∧
        gap ((w*(2+w/(2*n-w)))%((1+w/(2*n-w))^2)) = false)) := by
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq,
    Bool.not_eq_true', ← Nat.dvd_iff_mod_eq_zero] at h
  exact h.resolve_left (by omega)

/-- Let h be the deficiency of the product a without the last prime.
Abundance gives hs < 2a. The size bound or h ≥ 60 controls the last base.
For a small excess, a single last prime gives t = w mod h. Higher powers
are detected by the first two digits of the divisor sum in base s. -/
private lemma lastStage {a w r s l : ℕ}
    (ha : 5175 ≤ a) (hd : 3 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (bound : a*s^l < 10^21) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    230*(s+1) ≤ 8*a ∧ gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have cap : 30*s < a := by
    by_cases large : 180000000000 ≤ a
    · have hx : 180000000000*s ≤ a*s^l := Nat.mul_le_mul large (grows (by omega) hl)
      omega
    · have hx : 60 ≤ h := (finishFacts hw hs' (test (.inl (by omega)))).1.resolve_left large
      have hb := Nat.mul_le_mul_right s hx
      omega
  refine ⟨by omega, ?_⟩
  let t := w*sigmaPE s l - 2*(a*s^l)
  by_contra! bad
  have hgap : gap t = true := by simpa [t] using bad
  obtain ⟨ht,h3⟩ := gapFacts hgap
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  have hnd : ¬ 3 ∣ w := by
    intro hw3
    have h1 := dvd_mul_of_dvd_left hw3 (sigmaPE s l)
    have h2 := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd (s^l)) 2
    omega
  obtain ⟨one,many⟩ := (finishFacts hw hs' (test (.inr hnd))).2.resolve_left hnd
  have hw' : 22 < w := by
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
    rw [modEq, hgap] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hgap] at many
    contradiction

private lemma noBase {p u v : ℕ} (pp : p.Prime) (hp : 37 ≤ p) :
    ¬ p ∣ 9*5^u*23^v :=
  ndvd_mul2 pp (ndvd_mul2 pp
    (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 9) h)) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))

private lemma baseDiv {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) : 5175 ∣ 9*5^u*23^v :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)) (pow_dvd_pow 23 hv)

private lemma sig9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

theorem notWeird {p q r s u v i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10^21)
    (hw : (value p q r s u v i j k l).Weird)
    (proper : ∀ d ∈ (value p q r s u v i j k l).properDivisors, d.Deficient) : False := by
  have hnp := noBase (u := u) (v := v) pp hp
  have hnq : ¬ q ∣ 9*5^u*23^v*p^i :=
    ndvd_mul2 pq (noBase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9*5^u*23^v*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 9*5^u*23^v*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v i j k l
  let w := total p q r s u v i j k l
  let a := prefixN p q r u v i j k
  let b := prefixW p q r u v i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    have h5 : Nat.Prime 5 := by decide
    have h23 : Nat.Prime 23 := by decide
    have hn23 : ¬ 23 ∣ 9*5^u :=
      ndvd_mul2 h23 (by decide) (ndvd_pow h23 h5 (by decide))
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp,
      sig_mul_pow h23 hn23, sig_mul_pow h5 (by decide), sig9]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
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
  obtain ⟨cap,hp',hq',hr'⟩ := limits hp hq hr hs hab
  have hcheck := checked pp pq pr hp hq hr hs hu hv hi hj hk hl bound hab hp' hq' hr'
  have ha : 0 < a := by unfold a prefixN; positivity
  have hda : 5175 ∣ a := dvd_trans (dvd_trans (dvd_trans (baseDiv hu hv)
    (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have han : a ∣ n := dvd_mul_right _ _
  have hlt : a < n := calc
    _ = a*1 := (Nat.mul_one _).symm
    _ < a*s^l := Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
  have hw' := lowDef ha han hlt proper
  rw [hpre] at hw'
  obtain ⟨cs,nogap⟩ := lastStage (Nat.le_of_dvd ha hda)
    (dvd_trans (by decide : 3 ∣ 5175) hda) (by omega : 37 ≤ r) hs hl bound hw' hab hcheck
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 23
    · exact seedTiny (dvd_trans hda han) hn tiny nogap
    · have hB := coreFull hu hv
      have b1 : 5175 ≤ 9*5^u*23^v := Nat.le_of_dvd (by positivity) (baseDiv hu hv)
      have b2 := Nat.mul_le_mul b1 (le_trans hp (grows hp1 hi))
      have b3 := Nat.mul_le_mul b2 (le_trans (by omega : 37 ≤ q) (grows hq1 hj))
      have fP := extend (by positivity) pp hnp (by omega) hB i
      have fQ := extend (by positivity) pq hnq (by omega) fP j
      have fR := extend (by positivity) pr hnr (by omega) fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end Factors23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1.H4
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨z,zs⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := hy
  have hp37 : 37 ≤ p := by
    by_contra! h
    have t : ∀ m : Fin 37, 33 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact t ⟨p,h⟩ hp pp
  suffices h : ∀ N : ℕ, N = Factors23.value p q r s u v i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [Factors23.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact Factors23.notWeird pp pq pr ps hp37 hq hr hs hu hv hi hj hk hl hN hw hprop
