import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Two further cases after 3ᵘ · 7 · 13ᵛ · 19ʸ

Credit: @sturdy4days. These cases fall under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). This proves both clauses in
@AndrewRegnier's parent statement from PR #248093. See also the split
into two clauses in @AndrewRegnier's PR #251239.

Let t be the fifth prime, and f, p, q, r, s the remaining primes. If
t ≥ 83, then u ≥ 4. In the other case t = 67, u ≥ 3 and f ≥ 81.
Here 7 occurs once. The proper divisors of 46683 represent all sums
from 46 through 42871. Residue representatives and digit expansions
extend this interval through half of n. Only 2, 5, 6, 15 and 18 remain
as possible gaps D = σ(n) − 2n. Since σ(13) is divisible by 7, v ≥ 2.

Set e = 4 and K = 36 if t ≥ 83, or e = 3 and K = 47 if t = 67.
Put A = 3ᵉ · 7 · 13² · 19 · t and W = σ(A). Write n = AXB, where
X = fpqrs. Let T be the sum of the five products omitting one of
those primes. The inequalities
  W(X+T+1)B ≤ 2AXB+22,   W > K(2A−W)
yield KT < X. The arithmetic and geometric mean inequality then
gives X > (5K)⁵, so B ≤ 35. All primes from t onwards occur once.

For the remaining possibilities let a = ABf, w = σ(a), P = pqrs and
Q = (p+1)(q+1)(r+1)(s+1). We have wQ = 2aP + D and 16 ∣ Q.
Put m = 16w and g = gcd(2a,m). We require g ∣ D. A multiplier h
with m ∣ 2ah+g yields gP ≡ Dh modulo m. In each remaining progression
test for a prime f < p < 800 with p ∣ P and 8(p+1) ∣ Q. This upper
bound follows from a ≥ 40660893 · 81 and aP < 10²¹.

This extends our modular test for fifth primes 73 and 79. The
subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas adapt
@tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace TwoMoreAfterNineteen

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

private def seed : List ℕ :=
  [15561, 6669, 5187, 3591, 2457, 2223, 1729, 1197, 819,
   741, 513, 399, 351, 273, 247, 189, 171, 133,
   117, 91, 63, 57, 39, 27, 21, 19, 13,
   9, 7, 3, 1]

private theorem seedFull : Full 46683 := by
  have h : ordered 46683 46683 seed = true := by decide +kernel
  have hsum : seed.sum = 42917 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 46683 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [39, 27, 21, 19, 13, 9, 7, 3, 1]
  have h : ordered 46683 46683 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 46683 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 46683 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 46683 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 46683)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v b₀ : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) :
    Ready (3^u*7^1*13^v*19^b₀) := by
  have r0 : Ready 46683 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 1729 3 :=
    ofPadTest (ds := [91, 19, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h13 : Pads 3591 13 :=
    ofPadTest (ds := [63, 57, 27, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h13 (v-1)
  have h19 : Pads 2457 19 :=
    ofPadTest (ds := [117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (b₀-1)
  have hEq : 3^u*7^1*13^v*19^b₀ =
      46683*3^(u-3)*13^(v-1)*19^(b₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    rw [pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r3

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

private lemma smallFactors {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ b) :
    x ≤ b ∧ y ≤ b :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma gapLimits {N S : ℕ} (d7 : 7 ∣ N) (d27 : 27 ∣ N)
    (h : S-2*N = 2 ∨ S-2*N = 5 ∨ S-2*N = 6 ∨ S-2*N = 15 ∨ S-2*N = 18) :
    (¬ 7 ∣ S) ∧ (¬ 27 ∣ S) ∧ S ≤ 2*N+22 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma lowerPower {x : ℕ} (hx : 1 ≤ x) (h : ¬ 7 ∣ sigmaPE 13 x) : 2 ≤ x := by
  by_contra! hh
  apply h
  rw [show x = 1 by omega]
  decide

private lemma atMostOne {p d b : ℕ} (hp : 0 < p) (h : b < p^2)
    (hpow : p^d ≤ b) : d ≤ 1 := by
  by_contra! h3
  exact (not_le_of_gt h) ((Nat.pow_le_pow_right hp h3).trans hpow)

private lemma vanish {p d b : ℕ} (hp : b < p) (he : p^d ≤ b) : d = 0 := by
  by_contra! h
  have := grows (by omega : 0 < p) (by omega : 1 ≤ d)
  omega

private def value (t f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  3^u*7^1*13^v*19^b₀*t^c₀*f^z*p^i*q^j*r^k*s^l

private def total (t f p q r s u v b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 19 b₀*sigmaPE t c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {t f p q r s u v b₀ c₀ z i j k l : ℕ}
    (ht : 67 ≤ t)
    (hf : 81 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value t f p q r s u v b₀ c₀ z i j k l < total t f p q r s u v b₀ c₀ z i j k l) :
    10 * (total t f p q r s u v b₀ c₀ z i j k l - 2 * value t f p q r s u v b₀ c₀ z i j k l) ≤
      5 * value t f p q r s u v b₀ c₀ z i j k l := by
  have est : 560568729600000 * total t f p q r s u v b₀ c₀ z i j k l ≤
      1211758696095129 * value t f p q r s u v b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) 1))
      (sigma_bound (p := 13) (a := 12) (by decide) v))
      (sigma_bound (p := 19) (a := 18) (by decide) b₀))
      (sigma_bound (p := t) (a := 66) (by omega) c₀))
      (sigma_bound (p := f) (a := 80) (by omega) z))
      (sigma_bound (p := p) (a := 80) (by omega) i))
      (sigma_bound (p := q) (a := 80) (by omega) j))
      (sigma_bound (p := r) (a := 80) (by omega) k))
      (sigma_bound (p := s) (a := 80) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- A small excess forces a large product of the five remaining primes.
Each summand of T omits one of those primes. -/
private lemma fiveBound {K A W B f p q r s N S : ℕ}
    (hk : 0 < K) (hw : 22 < W) (ratio : 2*K*A < (K+1)*W) (hb : 0 < B)
    (hn : N = A*(f*p*q*r*s)*B)
    (hs : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : (5*K)^5 < f*p*q*r*s := by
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
  have ht : K*T < P := by
    suffices W*(K*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    have left := Nat.mul_lt_mul_of_pos_left infl hk
    have right : K*(2*A*P) ≤ (K+1)*(W*P) := by
      convert Nat.mul_le_mul_right P ratio.le using 1 <;> ring
    rw [Nat.mul_add, Nat.mul_add] at left
    rw [Nat.add_mul, one_mul] at right
    rw [show W*(K*T) = K*(W*T) by ring]
    omega
  have hm : 3125*P^4 ≤ T^5 := calc
    _ = 3125 * ((f*p*q*r)*(f*p*q*s)*(f*p*r*s)*(f*q*r*s)*(p*q*r*s)) := by unfold P; ring
    _ ≤ T^5 := amgmFive _ _ _ _ _
  have hh : P^4*(5*K)^5 < P^4*P := calc
    _ = K^5*(3125*P^4) := by ring
    _ ≤ K^5*T^5 := Nat.mul_le_mul_left _ hm
    _ = (K*T)^5 := by rw [mul_pow]
    _ < P^5 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

private def block0 : List ℕ :=
  [67]

private def block1 : List ℕ :=
  [71, 73, 79, 83, 89, 97, 101, 103]

private def block2 : List ℕ :=
  [107, 109, 113, 127, 131, 137, 139, 149, 151]

private def block3 : List ℕ :=
  [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def block4 : List ℕ :=
  [223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293]

private def block5 : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
   761, 769, 773, 787, 797]

private def primes : List ℕ := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5

private def composite (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23].any fun d =>
    Nat.blt 1 d && Nat.blt d x && x%d == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def complete : PLift
    ((List.range 800).all (fun x =>
      Nat.blt x 67 || composite x || primes.any (fun d => x == d)) = true) :=
  ⟨by decide +kernel⟩

private lemma inPrimes {x : ℕ} (px : x.Prime) (low : 67 ≤ x) (hi : x < 800) :
    x ∈ primes := by
  have h := List.all_eq_true.mp complete.down x (List.mem_range.mpr hi)
  have good : ¬ composite x = true := by
    intro hc
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at hd
    have div : d ∣ x := Nat.dvd_of_mod_eq_zero hd.2
    have eq := (Nat.dvd_prime px).mp div
    omega
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.blt_eq] at h
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp (h.resolve_left (not_or.mpr ⟨not_lt_of_ge low,good⟩))
  rwa [beq_iff_eq.mp e]

private def base (t : ℕ) : ℕ := if t = 67 then 3 else 4

private def minimum (t : ℕ) : ℕ := 3^(base t)*7*13^2*19*t

private def extra (u v y : ℕ) := 3^u*13^v*19^y

private def fixedN (t u v y f : ℕ) :=
  3^(base t+u)*7*13^(2+v)*19^(1+y)*t*f

private def fixedS (t u v y f : ℕ) :=
  sigmaPE 3 (base t+u)*8*sigmaPE 13 (2+v)*sigmaPE 19 (1+y)*(t+1)*(f+1)

/-- A proposed multiplier. Its modular identity is checked at each use. -/
private def multiplier (a : ℕ) : ℕ :=
  if a ≤ 76770800379 then
    if a ≤ 43059885687 then
      if a ≤ 21103003467 then
        if a ≤ 12320250579 then
          if a ≤ 7847552349 then
            if a ≤ 5570542341 then
              if a ≤ 4432037337 then
                if a ≤ 4106750193 then 6326179687 else 10817962181
              else
                if a ≤ 5163933411 then
                  25084263327
                else
                  if a ≤ 5326576983 then 7601057377 else 9283426251
            else
              if a ≤ 6627725559 then
                if a ≤ 6058473057 then
                  9103058263
                else
                  if a ≤ 6383760201 then 24343851797 else 22389779883
              else
                if a ≤ 7034334489 then
                  6813919119
                else
                  if a ≤ 7766230563 then 9474185757 else 36502731553
          else
            if a ≤ 10449849501 then
              if a ≤ 9311344497 then
                if a ≤ 8091517707 then
                  14420520471
                else
                  if a ≤ 8579448423 then 8157087739 else 9146311501
              else
                if a ≤ 9717953427 then
                  690030733
                else
                  if a ≤ 9799275213 then 41166160369 else 12600957091
            else
              if a ≤ 11263067361 then
                if a ≤ 10693814859 then
                  10821186949
                else
                  if a ≤ 11019102003 then 36419369999 else 9732702877
              else
                if a ≤ 11425710933 then
                  976883227
                else
                  if a ≤ 11507032719 then 25194269363 else 7103139789
        else
          if a ≤ 16142374521 then
            if a ≤ 14353295229 then
              if a ≤ 13296112011 then
                if a ≤ 12726859509 then
                  64575123433
                else
                  if a ≤ 12889503081 then 15720316511 else 64151301527
              else
                if a ≤ 13458755583 then
                  22829101059
                else
                  if a ≤ 14109329871 then 16921983321 else 15888328579
            else
              if a ≤ 15491800233 then
                if a ≤ 14922547731 then
                  55512250287
                else
                  if a ≤ 15166513089 then 44347731773 else 73603819829
              else
                if a ≤ 15573122019 then
                  22611021789
                else
                  if a ≤ 15979730949 then 1209865419 else 57727214757
          else
            if a ≤ 18175419171 then
              if a ≤ 17118235953 then
                if a ≤ 16630305237 then
                  76794585481
                else
                  if a ≤ 16711627023 then 11398439577 else 40168209549
              else
                if a ≤ 17850132027 then
                  40788195111
                else
                  if a ≤ 18012775599 then 28411870009 else 2857371421
            else
              if a ≤ 19151280603 then
                if a ≤ 18582028101 then
                  65490455897
                else
                  if a ≤ 18825993459 then 79890754383 else 60685152519
              else
                if a ≤ 19883176677 then
                  23136726841
                else
                  if a ≤ 20043392733 then 17816179427 else 1963358853
      else
        if a ≤ 34277132799 then
          if a ≤ 29153860281 then
            if a ≤ 25203077991 then
              if a ≤ 23353310799 then
                if a ≤ 23298691689 then 439628639 else 25165439449
              else
                if a ≤ 23542657047 then
                  16631046411
                else
                  if a ≤ 24274553121 then 29230264157 else 45398038267
            else
              if a ≤ 27187572321 then
                if a ≤ 25738345269 then
                  60499894953
                else
                  if a ≤ 25996875723 then 41375290117 else 39684605271
              else
                if a ≤ 27934033491 then
                  140227001967
                else
                  if a ≤ 28869840909 then 6198475539 else 12264740911
          else
            if a ≤ 31349548503 then
              if a ≤ 29973146931 then
                if a ≤ 29397825639 then
                  134929489403
                else
                  if a ≤ 29568965517 then 3637234323 else 9533303341
              else
                if a ≤ 30289937769 then
                  42443738719
                else
                  if a ≤ 31156560981 then 31057052937 else 42707917537
            else
              if a ≤ 32347257579 then
                if a ≤ 31677263163 then
                  26955955317
                else
                  if a ≤ 32081444577 then 20271624663 else 119582185143
              else
                if a ≤ 33057306009 then
                  128635982853
                else
                  if a ≤ 33789202083 then 58349142239 else 32100856329
        else
          if a ≤ 38668509243 then
            if a ≤ 36592983063 then
              if a ≤ 34521098157 then
                if a ≤ 34331751909 then
                  9632432299
                else
                  if a ≤ 34451913951 then 25937496041 else 9403343761
              else
                if a ≤ 35489677041 then
                  36182423911
                else
                  if a ≤ 36301681143 then 16405946539 else 35908269857
            else
              if a ≤ 37903841703 then
                if a ≤ 37445041179 then
                  8835565909
                else
                  if a ≤ 37689006537 then 22063713941 else 4197691697
              else
                if a ≤ 38180578527 then
                  92101657251
                else
                  if a ≤ 38300740569 then 115048316613 else 8241708917
          else
            if a ≤ 40376266749 then
              if a ≤ 39160081233 then
                if a ≤ 38799595107 then
                  14544110173
                else
                  if a ≤ 38876061861 then 9147903851 else 64279016647
              else
                if a ≤ 39491437167 then
                  130160593491
                else
                  if a ≤ 40001215527 then 51068915633 else 56966254593
            else
              if a ≤ 42109513173 then
                if a ≤ 40656644847 then
                  66200193913
                else
                  if a ≤ 41872830363 then 61112654919 else 36941223067
              else
                if a ≤ 42327989613 then
                  1945290867
                else
                  if a ≤ 42590161341 then 21974195651 else 28894800513
    else
      if a ≤ 60111971829 then
        if a ≤ 52039267371 then
          if a ≤ 47429414487 then
            if a ≤ 44767643193 then
              if a ≤ 44217810819 then
                if a ≤ 44163191709 then 70771433379 else 50615428989
              else
                if a ≤ 44316125217 then
                  64563534103
                else
                  if a ≤ 44625633507 then 118398488991 else 61489309669
            else
              if a ≤ 46012958901 then
                if a ≤ 45444920157 then
                  79934841121
                else
                  if a ≤ 45499539267 then 127307308991 else 195566374697
              else
                if a ≤ 46031165271 then
                  6769629281
                else
                  if a ≤ 46591921467 then 146340979751 else 52055652193
          else
            if a ≤ 49636026531 then
              if a ≤ 48139462917 then
                if a ≤ 47462185953 then
                  79293855447
                else
                  if a ≤ 47826313353 then 45475918549 else 61940271563
              else
                if a ≤ 48787609689 then
                  95884161093
                else
                  if a ≤ 49450321557 then 34888508763 else 72621333661
            else
              if a ≤ 50935961349 then
                if a ≤ 49832655327 then
                  46651223273
                else
                  if a ≤ 50324227317 then 60047662523 else 56882307019
              else
                if a ≤ 51001504281 then
                  192007311
                else
                  if a ≤ 51340142763 then 3899835877 else 84649785701
        else
          if a ≤ 55724236659 then
            if a ≤ 53983707687 then
              if a ≤ 52629153759 then
                if a ≤ 52192200879 then
                  82679164729
                else
                  if a ≤ 52356058209 then 65882323799 else 19289484009
              else
                if a ≤ 52949585871 then
                  125376379507
                else
                  if a ≤ 53779796343 then 7776417579 else 38619817393
            else
              if a ≤ 54970492941 then
                if a ≤ 54595441719 then
                  3715387969
                else
                  if a ≤ 54617289363 then 75822210957 else 110466948017
              else
                if a ≤ 55167121737 then
                  57016218901
                else
                  if a ≤ 55261794861 then 31299175731 else 118782322383
          else
            if a ≤ 57239006643 then
              if a ≤ 56681891721 then
                if a ≤ 55764290673 then
                  5212801767
                else
                  if a ≤ 56161189539 then 78791014623 else 42454379391
              else
                if a ≤ 56882161791 then
                  112126024067
                else
                  if a ≤ 57118844601 then 26916818991 else 2519243437
            else
              if a ≤ 57555797481 then
                if a ≤ 57275419383 then
                  170375762859
                else
                  if a ≤ 57479330727 then 63984706353 else 28501001951
              else
                if a ≤ 59056002369 then
                  206115450813
                else
                  if a ≤ 59423771043 then 15442361757 else 87216676539
      else
        if a ≤ 67958917299 then
          if a ≤ 64048189023 then
            if a ≤ 62114672529 then
              if a ≤ 60789248793 then
                if a ≤ 60312241899 then 106598136503 else 61531297167
              else
                if a ≤ 60811096437 then
                  99437802043
                else
                  if a ≤ 60865715547 then 55294252693 else 2888062893
            else
              if a ≤ 62660863629 then
                if a ≤ 62121955077 then
                  15882151883
                else
                  if a ≤ 62617168341 then 236807686537 else 139573795633
              else
                if a ≤ 62679069999 then
                  29177262009
                else
                  if a ≤ 62908470261 then 41063225531 else 102917068579
          else
            if a ≤ 65686762323 then
              if a ≤ 65377254033 then
                if a ≤ 64634434137 then
                  37537061583
                else
                  if a ≤ 64973072619 then 7341015589 else 18937054727
              else
                if a ≤ 65435514417 then
                  152850487181
                else
                  if a ≤ 65457362061 then 16216681777 else 44281961839
            else
              if a ≤ 67114141731 then
                if a ≤ 66065454819 then
                  23445662429
                else
                  if a ≤ 66458712411 then 12496886421 else 18154314781
              else
                if a ≤ 67496475501 then
                  63748671091
                else
                  if a ≤ 67594789899 then 19611646789 else 35403074703
        else
          if a ≤ 73297024983 then
            if a ≤ 69925205259 then
              if a ≤ 68887442169 then
                if a ≤ 68315762151 then
                  69723741041
                else
                  if a ≤ 68861953251 then 45797099741 else 224032646693
              else
                if a ≤ 69091353513 then
                  48645053087
                else
                  if a ≤ 69200591733 then 17187642427 else 337575490583
            else
              if a ≤ 71520083271 then
                if a ≤ 70587917127 then
                  30678392273
                else
                  if a ≤ 70926555609 then 86724933199 else 226642647707
              else
                if a ≤ 72128176029 then
                  35333148579
                else
                  if a ≤ 72372141387 then 319271195351 else 7880676577
          else
            if a ≤ 75143150901 then
              if a ≤ 73515501423 then
                if a ≤ 73373491737 then
                  83885266063
                else
                  if a ≤ 73460882313 then 44929509247 else 9477786617
              else
                if a ≤ 74141800551 then
                  276959688187
                else
                  if a ≤ 74651578911 then 6710931241 else 23856708091
            else
              if a ≤ 76268304567 then
                if a ≤ 75175922367 then
                  38115193033
                else
                  if a ≤ 75907818441 then 84741515711 else 118524172993
              else
                if a ≤ 76446726993 then
                  2977224429
                else
                  if a ≤ 76534117569 then 137933368893 else 25794623029
  else
    if a ≤ 163578772539 then
      if a ≤ 100358973351 then
        if a ≤ 87246745677 then
          if a ≤ 82203581187 then
            if a ≤ 79177682493 then
              if a ≤ 78048887553 then
                if a ≤ 77462642439 then 88417182683 else 51993541367
              else
                if a ≤ 78070735197 then
                  41756034403
                else
                  if a ≤ 78944640957 then 117383798723 else 335190322369
            else
              if a ≤ 80422998201 then
                if a ≤ 79632841743 then
                  118307632537
                else
                  if a ≤ 80321042529 then 10610602839 else 320635379557
              else
                if a ≤ 80466693489 then
                  173856215373
                else
                  if a ≤ 80892722547 then 226662334671 else 156756945151
          else
            if a ≤ 83984164173 then
              if a ≤ 83390636511 then
                if a ≤ 82560426039 then
                  94430508609
                else
                  if a ≤ 82968248727 then 114432112011 else 80776230121
              else
                if a ≤ 83805741747 then
                  99044212653
                else
                  if a ≤ 83980522899 then 34631264909 else 380163374449
            else
              if a ≤ 84909047769 then
                if a ≤ 84208709403 then
                  56853619797
                else
                  if a ≤ 84683288781 then 121804280817 else 145508265039
              else
                if a ≤ 85356924471 then
                  45446880321
                else
                  if a ≤ 86591316357 then 55858943563 else 79999118163
        else
          if a ≤ 94237991757 then
            if a ≤ 91812903273 then
              if a ≤ 89136566883 then
                if a ≤ 87315929883 then
                  308805532359
                else
                  if a ≤ 87971359203 then 297950551199 else 57050484317
              else
                if a ≤ 90305415837 then
                  81072217763
                else
                  if a ≤ 90611282853 then 32667768427 else 38611804767
            else
              if a ≤ 92887079103 then
                if a ≤ 92413713483 then
                  149330913157
                else
                  if a ≤ 92581212087 then 234247204331 else 386129592899
              else
                if a ≤ 93112838091 then
                  52284848901
                else
                  if a ≤ 94074134427 then 134547461333 else 14066992723
          else
            if a ≤ 98410891761 then
              if a ≤ 96324441759 then
                if a ≤ 95224777011 then
                  112189010447
                else
                  if a ≤ 95286678669 then 47083061139 else 133129670569
              else
                if a ≤ 97333074657 then
                  168807128221
                else
                  if a ≤ 98185132773 then 202092914489 else 60355575911
            else
              if a ≤ 98738606421 then
                if a ≤ 98585672913 then
                  140240744007
                else
                  if a ≤ 98727682599 then 130145473969 else 11778822171
              else
                if a ≤ 99441372303 then
                  15776430259
                else
                  if a ≤ 99645283647 then 115640334153 else 411580911547
      else
        if a ≤ 121291443819 then
          if a ≤ 109651504599 then
            if a ≤ 104105844297 then
              if a ≤ 101032609041 then
                if a ≤ 100479135393 then 401337688029 else 84863988871
              else
                if a ≤ 101808200403 then
                  20572264397
                else
                  if a ≤ 102532813929 then 388459621493 else 438125470741
            else
              if a ≤ 107149949361 then
                if a ≤ 104866870563 then
                  95989123357
                else
                  if a ≤ 106410770739 then 535852435983 else 80738273831
              else
                if a ≤ 107947388367 then
                  53696550233
                else
                  if a ≤ 108715697181 then 170535978337 else 2503760609
          else
            if a ≤ 117156170313 then
              if a ≤ 112986911583 then
                if a ≤ 110882255211 then
                  39721591461
                else
                  if a ≤ 112764793869 then 606032659 else 138810689059
              else
                if a ≤ 115397434971 then
                  135147143061
                else
                  if a ≤ 115488466821 then 581426808857 else 127045356607
            else
              if a ≤ 118907623107 then
                if a ≤ 117920837853 then
                  146977234147
                else
                  if a ≤ 117990022059 then 401543297783 else 378148930111
              else
                if a ≤ 119665008099 then
                  4921555103
                else
                  if a ≤ 120531631311 then 99710805081 else 13204029349
        else
          if a ≤ 136669757679 then
            if a ≤ 126801905139 then
              if a ≤ 123295358277 then
                if a ≤ 121540264209 then
                  479850800173
                else
                  if a ≤ 123142424769 then 60089171639 else 194087542283
              else
                if a ≤ 124172905311 then
                  54985559587
                else
                  if a ≤ 125926785621 then 187125603611 else 209336576749
            else
              if a ≤ 132416749647 then
                if a ≤ 129609327393 then
                  81178942487
                else
                  if a ≤ 129762260901 then 28585404011 else 121862894553
              else
                if a ≤ 132635226087 then
                  47709625713
                else
                  if a ≤ 135508191273 then 167318080287 else 233225983443
          else
            if a ≤ 143817578541 then
              if a ≤ 139630113441 then
                if a ≤ 138643328187 then
                  12616008693
                else
                  if a ≤ 139426202097 then 23507145421 else 254124239837
              else
                if a ≤ 141712922169 then
                  96547010479
                else
                  if a ≤ 142721555067 then 179865463271 else 233516174131
            else
              if a ≤ 150404643207 then
                if a ≤ 144782516151 then
                  150107185601
                else
                  if a ≤ 149103494631 then 88708219761 else 145771751953
              else
                if a ≤ 153738836433 then
                  175420557127
                else
                  if a ≤ 163009520037 then 58041962603 else 29106449269
    else
      if a ≤ 419327293203 then
        if a ≤ 285095368467 then
          if a ≤ 226827701919 then
            if a ≤ 186186229047 then
              if a ≤ 176915545443 then
                if a ≤ 172361525427 then 410529246351 else 174464831837
              else
                if a ≤ 178948590093 then
                  138794459569
                else
                  if a ≤ 180390534597 then 50876568203 else 295937055553
            else
              if a ≤ 210179797191 then
                if a ≤ 189927031203 then
                  47744718237
                else
                  if a ≤ 209688225201 then 299680604711 else 223291303761
              else
                if a ≤ 211883913423 then
                  485619289459
                else
                  if a ≤ 218470978089 then 247364059573 else 625575483363
          else
            if a ≤ 262384742529 then
              if a ≤ 244688150889 then
                if a ≤ 231645107421 then
                  775883085217
                else
                  if a ≤ 233971881507 then 239445584413 else 151117556319
              else
                if a ≤ 251406301419 then
                  466600007863
                else
                  if a ≤ 259828568181 then 90729742651 else 99245225079
            else
              if a ≤ 269758322379 then
                if a ≤ 264580430751 then
                  3285440227
                else
                  if a ≤ 266120689653 then 346103337147 else 252657099269
              else
                if a ≤ 272609439921 then
                  231527474471
                else
                  if a ≤ 280409048829 then 648944910593 else 436831738893
        else
          if a ≤ 349884556749 then
            if a ≤ 329336847567 then
              if a ≤ 310067225559 then
                if a ≤ 291125318211 then
                  187009704127
                else
                  if a ≤ 308985767181 then 447855829011 else 486547636449
              else
                if a ≤ 319407093369 then
                  553999791599
                else
                  if a ≤ 326715130287 then 1392123830291 else 434821366873
            else
              if a ≤ 341134575327 then
                if a ≤ 337005370611 then
                  213643471341
                else
                  if a ≤ 339201058833 then 1357768189229 else 146926445033
              else
                if a ≤ 344706665121 then
                  929763515357
                else
                  if a ≤ 349196355963 then 478245620917 else 391595358419
          else
            if a ≤ 383311452069 then
              if a ≤ 360010939743 then
                if a ≤ 352440731097 then
                  22401165903
                else
                  if a ≤ 355422934503 then 963810981499 else 187947052137
              else
                if a ≤ 365909803623 then
                  168489516017
                else
                  if a ≤ 376855473267 then 829803466191 else 402491397739
            else
              if a ≤ 401630701563 then
                if a ≤ 397468725381 then
                  162227860811
                else
                  if a ≤ 397960297371 then 193432363221 else 1792403283559
              else
                if a ≤ 414116630109 then
                  351983705633
                else
                  if a ≤ 414280487439 then 213288717209 else 1528721206959
      else
        if a ≤ 629326847331 then
          if a ≤ 496504095633 then
            if a ≤ 452918045853 then
              if a ≤ 439088487201 then
                if a ≤ 427159673577 then
                  559867836383
                else
                  if a ≤ 433255166253 then 464980284467 else 885709473117
              else
                if a ≤ 445052894013 then
                  380481222467
                else
                  if a ≤ 446724238779 then 784270992629 else 433635334307
            else
              if a ≤ 473662383831 then
                if a ≤ 462061284867 then
                  206077851133
                else
                  if a ≤ 471204523881 then 219301385311 else 354688218081
              else
                if a ≤ 485853369183 then
                  353395446377
                else
                  if a ≤ 491358975471 then 585641090681 else 1931618588589
          else
            if a ≤ 547103239137 then
              if a ≤ 515478774447 then
                if a ≤ 510137025489 then
                  68093960519
                else
                  if a ≤ 511939456119 then 895487723563 else 1945836561171
              else
                if a ≤ 531504021321 then
                  2443069396757
                else
                  if a ≤ 541171603791 then 908298794201 else 270989362903
            else
              if a ≤ 604027275579 then
                if a ≤ 564111629991 then
                  747750334001
                else
                  if a ≤ 591974658639 then 916649617369 else 579696433269
              else
                if a ≤ 614597894001 then
                  862988842471
                else
                  if a ≤ 622805325597 then 559144141603 else 2457745472287
        else
          if a ≤ 885246507873 then
            if a ≤ 798362068959 then
              if a ≤ 701915644521 then
                if a ≤ 630539391573 then
                  875688643867
                else
                  if a ≤ 680483105757 then 3586878108321 else 284388959071
              else
                if a ≤ 734064452667 then
                  344315609973
                else
                  if a ≤ 779485704543 then 155517714537 else 543090019049
            else
              if a ≤ 841227146487 then
                if a ≤ 809274967137 then
                  376935539543
                else
                  if a ≤ 817828319763 then 29536614157 else 1925720930731
              else
                if a ≤ 855286105401 then
                  218708450991
                else
                  if a ≤ 873375954633 then 464246601109 else 59827713111
          else
            if a ≤ 1049653670247 then
              if a ≤ 980145390861 then
                if a ≤ 926957301543 then
                  567731612337
                else
                  if a ≤ 930201676677 then 112211345483 else 2707401689777
              else
                if a ≤ 1011016111833 then
                  1619857582927
                else
                  if a ≤ 1017603176499 then 1686251730703 else 1180005274353
            else
              if a ≤ 1097729410869 then
                if a ≤ 1057322193291 then
                  217436668101
                else
                  if a ≤ 1080032819229 then 56852358179 else 770859602939
              else
                if a ≤ 1149934356207 then
                  1901593089913
                else
                  if a ≤ 1193880892113 then 167558670407 else 3054770607333

private def row (f a w d u g j : ℕ) : Bool :=
  let m := 16*w
  let P := ((d*u)%m+m*j)/g
  let Q := (2*a*P+d)/w
  primes.all fun p => Nat.ble p f || P%p != 0 || Q%((p+1)*8) != 0

private def valid (f a w d : ℕ) : Bool :=
  let m := 16*w
  let g := Nat.gcd (2*a) m
  let u := multiplier a
  d%g != 0 || ((2*a*u+g)%m == 0 &&
    (decide (10^21*g < a*((d*u)%m)) ||
      (List.range (10^21*g/(a*m)+1)).all (row f a w d u g)))

private def ordinary (t u v y f : ℕ) : Bool :=
  let a := fixedN t u v y f
  let w := fixedS t u v y f
  Nat.blt 35 (extra u v y) || decide (10^21 ≤ a*f^4) || [2,5,6,15,18].all (valid f a w)

private def checkOne (t f : ℕ) : Bool :=
  Nat.blt f 81 || Nat.ble f t || decide (10^21 ≤ minimum t*f*f^4) ||
    (List.range 4).all (fun u => (List.range 2).all (fun v =>
      (List.range 2).all (fun y => ordinary t u v y f)))

private def checkAll (t : ℕ) : Bool :=
  decide (¬ (t = 67 ∨ 83 ≤ t)) || primes.all (checkOne t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done0 : PLift (block0.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done1 : PLift (block1.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done2 : PLift (block2.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done3 : PLift (block3.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done4 : PLift (block4.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done5 : PLift (block5.all checkAll = true) :=
  ⟨by decide +kernel⟩

private lemma lookup {t u v y f : ℕ} (ht : t = 67 ∨ 83 ≤ t)
    (hu : u < 4) (hv : v < 2) (hy : y < 2) (mt : t ∈ primes) (mf : f ∈ primes)
    (hf : 81 ≤ f) (gt : t < f) (size : minimum t*f*f^4 < 10^21) :
    ordinary t u v y f = true := by
  have h : primes.all checkAll = true := by
    simp only [primes,List.all_append,done0.down,done1.down,done2.down,done3.down,
      done4.down,done5.down,Bool.and_self]
  have h1 := List.all_eq_true.mp h _ mt
  rw [checkAll,Bool.or_eq_true,decide_eq_true_eq] at h1
  have h2 := List.all_eq_true.mp (h1.resolve_left (not_not.mpr ht)) _ mf
  simp only [checkOne,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h2
  exact (h2.resolve_left (by omega)) u hu v hv y hy

set_option maxHeartbeats 750000 in
private lemma extras {t f p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (ht : t = 67 ∨ 83 ≤ t)
    (hf : 81 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value t f p q r s (base t+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) < 10^21)
    (small : total t f p q r s (base t+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) ≤
      2*value t f p q r s (base t+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)+22) :
    3^d0*13^d1*19^d2*t^d3*f^d4*p^d5*q^d6*r^d7*s^d8 ≤ 35 := by
  let A := minimum t
  let W := sigmaPE 3 (base t)*8*183*20*(t+1)
  let K := if t = 67 then 47 else 36
  have num : 0 < K ∧ 22 < W ∧ 2*K*A < (K+1)*W ∧ 10^21 ≤ A*(5*K)^5*36 := by
    rcases ht with h|h
    · subst t
      decide
    · have ne : t ≠ 67 := by omega
      norm_num [K,A,W,minimum,base,ne,sigmaPE]
      omega
  have ht1 : 0 < t := by omega
  let B := 3^d0*13^d1*19^d2*t^d3*f^d4*p^d5*q^d6*r^d7*s^d8
  have hf1 : 0 < f := by omega
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value t f p q r s (base t+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) =
      A*(f*p*q*r*s)*B := by
    unfold value A minimum B
    simp only [pow_add, pow_one]
    ring
  have hw : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total t f p q r s (base t+d0) (2+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 (base t) d0)
      (le_refl (sigmaPE 7 1)))
      (sigLow 13 2 d1))
      (sigLow 19 1 d2))
      (sigLow t 1 d3))
      (sigLow f 1 d4))
      (sigLow p 1 d5))
      (sigLow q 1 d6))
      (sigLow r 1 d7))
      (sigLow s 1 d8))
    unfold B W total
    convert h using 1
    norm_num [sigmaPE]
    ring
  obtain ⟨hk,hW,hratio,upper⟩ := num
  have hlarge := fiveBound hk hW hratio hpos hn hw small
  rw [hn] at bound
  change B ≤ 35
  by_contra! h
  exact not_le_of_gt bound (upper.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left A hlarge.le) (by omega)))

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ x+1 := by
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

private lemma modular {a m d u l P : ℕ} (eq : m ∣ 2*a*P+d)
    (modular : m ∣ 2*a*u+l) : (d*u)%m = (l*P)%m := by
  have h₁ : m ∣ 2*a*u*P+d*u := by
    rw [show 2*a*u*P+d*u = (2*a*P+d)*u by ring]
    exact dvd_mul_of_dvd_left eq _
  have h₂ : m ∣ 2*a*u*P+l*P := by
    rw [← Nat.add_mul]
    exact dvd_mul_of_dvd_left modular _
  exact Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)

private lemma exclude {f P Q p a w d : ℕ}
    (tab : valid f a w d = true) (ha : 0 < a) (hw : 0 < w)
    (bound : a*P < 10^21) (eq : w*Q = 2*a*P+d) (even : 16 ∣ Q)
    (mem : p ∈ primes) (gt : f < p) (hp : p ∣ P) (hq : (p+1)*8 ∣ Q) : False := by
  let m := 16*w
  let l := Nat.gcd (2*a) m
  let u := multiplier a
  have e : m ∣ 2*a*P+d := by
    rw [← eq]
    unfold m
    rw [Nat.mul_comm 16]
    exact Nat.mul_dvd_mul (dvd_refl _) even
  have ld : Nat.gcd (2*a) (16*w) ∣ d := by
    have dl : l ∣ 2*a*P+d := dvd_trans (Nat.gcd_dvd_right _ _) e
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2*a) m) P)).mpr dl
  have hl : 0 < l := Nat.gcd_pos_of_pos_left _ (by positivity)
  simp only [valid,Nat.mod_eq_zero_of_dvd ld,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at tab
  obtain ⟨ok,big|all⟩ := tab
  · have h := modular e (Nat.dvd_of_mod_eq_zero ok)
    apply not_le_of_gt big
    calc
      _ = a*((l*P)%m) := by rw [h]
      _ ≤ a*(l*P) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
      _ = a*P*l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound.le
  have h := modular e (Nat.dvd_of_mod_eq_zero ok)
  let j := l*P/m
  have hj : j < 10^21*l/(a*m)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by unfold m; positivity : 0 < a*m)).2
    calc
      _ = a*(m*j) := by ring
      _ ≤ a*(l*P) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = a*P*l := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound.le
  have hP : ((d*u)%m+m*j)/l = P := by
    unfold j
    rw [h, Nat.mod_add_div, Nat.mul_div_cancel_left _ hl]
  have hQ : (2*a*P+d)/w = Q := by rw [← eq, Nat.mul_div_cancel_left _ hw]
  have test := List.all_eq_true.mp all j (List.mem_range.mpr hj)
  unfold row at test
  dsimp only at test
  rw [hP, hQ] at test
  have ht := List.all_eq_true.mp test p mem
  rw [Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_zero_of_dvd hq] at ht
  simp only [bne_self_eq_false,Bool.or_false,Nat.ble_eq] at ht
  exact (not_le_of_gt gt) ht

private lemma gaps {d : ℕ} (h : gap d = true) : d ∈ [2,5,6,15,18] ∧ 0 < d := by
  simp only [gap,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  constructor
  · simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
  · omega

private lemma minimumSize {t : ℕ} (ht : t = 67 ∨ 83 ≤ t) :
    40660893 ≤ minimum t := by
  rcases ht with h|h
  · subst t
    decide
  · have ne : t ≠ 67 := by omega
    norm_num [minimum,base,ne]
    omega

private lemma lower {t u v y f : ℕ} :
    minimum t*f ≤ fixedN t u v y f := by
  unfold fixedN minimum
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : base t ≤ base t+u)))
      (Nat.pow_le_pow_right (by decide : 0 < 13) (by omega : 2 ≤ 2+v)))
      (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 1 ≤ 1+y))))

set_option maxHeartbeats 500000 in
private lemma finish {t u v y f p q r s : ℕ}
    (ht : t = 67 ∨ 83 ≤ t)
    (pt : t.Prime) (gt : t < f)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 81 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : u < 4) (hv : v < 2) (hy : y < 2) (small : extra u v y ≤ 35)
    (bound : fixedN t u v y f*(p*q*r*s) < 10^21)
    (bad : gap (fixedS t u v y f*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*(fixedN t u v y f)*(p*q*r*s)) = true) : False := by
  let a := fixedN t u v y f
  let w := fixedS t u v y f
  let P := p*q*r*s
  let Q := (p+1)*(q+1)*(r+1)*(s+1)
  have smallA : minimum t*f ≤ a := lower
  have lb : 40660893*81 ≤ a := (Nat.mul_le_mul (minimumSize ht) hf).trans smallA
  have ha : 0 < a := by omega
  have hP : p^4 ≤ P := by
    rw [show p^4 = p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega))
      (by omega)) (by omega)
  have hb : a*P < 10^21 := bound
  have hi : p < 800 := by
    by_contra! h
    apply not_le_of_gt hb
    exact le_trans (by decide : 10^21 ≤ 40660893*81*800^4)
      (Nat.mul_le_mul lb ((Nat.pow_le_pow_left h 4).trans hP))
  have size : a*f^4 < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left (by omega : f ≤ p) 4).trans hP)) hb
  have checked := lookup ht hu hv hy (inPrimes pt (by omega) (by omega))
    (inPrimes pf (by omega) (by omega)) hf gt (lt_of_le_of_lt (Nat.mul_le_mul_right _ smallA) size)
  change (Nat.blt 35 (extra u v y) || decide (10^21 ≤ a*f^4) ||
    [2,5,6,15,18].all (valid f a w)) = true at checked
  simp only [Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq] at checked
  change gap (w*Q-2*a*P) = true at bad
  obtain ⟨mem,pos⟩ := gaps bad
  have test := List.all_eq_true.mp (checked.resolve_left
    (not_or.mpr ⟨not_lt_of_ge small,not_le_of_gt size⟩)) _ mem
  have eq : w*Q = 2*a*P+(w*Q-2*a*P) := by omega
  have hw : 0 < w := by
    by_contra! h
    rw [show w = 0 by omega,Nat.zero_mul] at pos
    omega
  have even : 16 ∣ Q :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice pp (by omega))
      (twice pq (by omega))) (twice pr (by omega))) (twice ps (by omega))
  have step : (p+1)*8 ∣ Q := by
    rw [show (p+1)*8 = (p+1)*2*2*2 by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (p+1))
      (twice pq (by omega))) (twice pr (by omega))) (twice ps (by omega))
  have div : p ∣ P :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl p) _) _) _
  exact exclude test ha hw hb eq even (inPrimes pp (by omega) hi) (by omega) div step

set_option maxHeartbeats 850000 in
private lemma avoidGap {t f p q r s u v b₀ c₀ z i j k l : ℕ}
    (ht : t = 67 ∨ 83 ≤ t)
    (pt : t.Prime) (gt : t < f)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 81 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : base t ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u v b₀ c₀ z i j k l < 10^21)
    (div : 46683 ∣ value t f p q r s u v b₀ c₀ z i j k l) :
    gap (total t f p q r s u v b₀ c₀ z i j k l - 2*value t f p q r s u v b₀ c₀ z i j k l) = false := by
  have ht1 : 0 < t := by omega
  have dn : 7 ∣ value t f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total t f p q r s u v b₀ c₀ z i j k l - 2*value t f p q r s u v b₀ c₀ z i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have gapProof := absent
  have d27 : 27 ∣ value t f p q r s u v b₀ c₀ z i j k l := dvd_trans (by decide) div
  obtain ⟨nd,-,tiny⟩ := gapLimits dn d27 absent
  have no13 : ¬ 7 ∣ sigmaPE 13 v := by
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
  have hx := extras ht hf hp hq hr hs bound tiny
  obtain ⟨low1,ld8⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨low2,ld7⟩ := smallFactors (by positivity) (by positivity) low1
  obtain ⟨low3,ld6⟩ := smallFactors (by positivity) (by positivity) low2
  obtain ⟨low4,ld5⟩ := smallFactors (by positivity) (by positivity) low3
  obtain ⟨low5,ld4⟩ := smallFactors (by positivity) (by positivity) low4
  obtain ⟨low6,ld3⟩ := smallFactors (by positivity) (by positivity) low5
  obtain ⟨low7,ld2⟩ := smallFactors (by positivity) (by positivity) low6
  obtain ⟨ld0,ld1⟩ := smallFactors (by positivity) (by positivity) low7
  have du : d0 < 4 := by
    by_contra! h
    exact (not_le_of_gt (by decide : 35 < 3^4)) ((Nat.pow_le_pow_right (by decide) h).trans ld0)
  have dv := atMostOne (by decide) (by decide) ld1
  have dy := atMostOne (by decide) (by decide) ld2
  have ed3 := vanish (by omega) ld3
  have ed4 := vanish (by omega) ld4
  have ed5 := vanish (by omega) ld5
  have ed6 := vanish (by omega) ld6
  have ed7 := vanish (by omega) ld7
  have ed8 := vanish (by omega) ld8
  rw [ed3,ed4,ed5,ed6,ed7,ed8] at bound hx gapProof
  simp only [Nat.add_zero] at bound gapProof
  simp only [pow_zero,Nat.mul_one] at hx
  have val : value t f p q r s (base t+d0) (2+d1) (1+d2) 1 1 1 1 1 1 =
      fixedN t d0 d1 d2 f*(p*q*r*s) := by
    unfold value fixedN
    ring
  have sig : total t f p q r s (base t+d0) (2+d1) (1+d2) 1 1 1 1 1 1 =
      fixedS t d0 d1 d2 f*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total fixedS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (fixedN t d0 d1 d2 f) (p*q*r*s)] at gapProof
  apply finish ht pt gt pf pp pq pr ps hf hp hq hr hs du (by omega) (by omega) hx bound
  simpa only [gap,Bool.or_eq_true,beq_iff_eq,or_assoc] using gapProof

private lemma noSmall {p u v b₀ : ℕ} (pp : p.Prime) (hp : 19 < p) :
    ¬ p ∣ 3^u*7^1*13^v*19^b₀ :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow pp (by decide) (by omega)) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))

private lemma noFixed {p t u v b₀ c₀ : ℕ} (ht : 67 ≤ t) (pt : t.Prime)
    (pp : p.Prime) (hp : t < p) :
    ¬ p ∣ 3^u*7^1*13^v*19^b₀*t^c₀ :=
  ndvd_mul2 pp (noSmall pp (by omega)) (ndvd_pow pp pt (by omega))

private lemma sigBase {t : ℕ} (ht : 67 ≤ t) (pt : t.Prime) (u v b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^1*13^v*19^b₀*t^c₀).divisors, d =
      sigmaPE 3 u*sigmaPE 7 1*sigmaPE 13 v*sigmaPE 19 b₀*sigmaPE t c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p19 : Nat.Prime 19 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^1 :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p13 p7 (by decide)))
  have h19 : ¬ 19 ∣ 3^u*7^1*13^v :=
    (ndvd_mul2 p19 (ndvd_mul2 p19 (ndvd_pow (p := 3) (e := u) p19 p3 (by decide))
      (ndvd_pow (p := 7) (e := 1) p19 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p19 p13 (by decide)))
  have ht0 : ¬ t ∣ 3^u*7^1*13^v*19^b₀ := noSmall pt (by omega)
  rw [sig_mul_pow pt ht0, sig_mul_pow p19 h19, sig_mul_pow p13 h13,
    sig_mul_pow p7 h7, sum_divisors_prime_pow_eq_sigmaPE p3 u]

private lemma fifthCap {t f p q r s u v b₀ c₀ z i j k l : ℕ}
    (cut : t+2 ≤ f)
    (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : base t ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u v b₀ c₀ z i j k l < 10^21) : t < 500 := by
  by_contra! h
  have hu4 : 4 ≤ u := by
    have ne : t ≠ 67 := by omega
    simpa only [base,if_neg ne] using hu
  apply not_le_of_gt bound
  apply le_trans (by decide : 10^21 ≤ 3^4*7^1*13^1*19^1*500*500*500*500*500*500)
  unfold value
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu4)
      (le_refl (7^1)))
      (Nat.pow_le_pow_right (by decide : 0 < 13) hv))
      (Nat.pow_le_pow_right (by decide : 0 < 19) hb₀))
      (le_trans (by omega : 500 ≤ t) (grows (by omega) hc₀)))
      (le_trans (by omega : 500 ≤ f) (grows (by omega) hz)))
      (le_trans (by omega : 500 ≤ p) (grows (by omega) hi)))
      (le_trans (by omega : 500 ≤ q) (grows (by omega) hj)))
      (le_trans (by omega : 500 ≤ r) (grows (by omega) hk)))
      (le_trans (by omega : 500 ≤ s) (grows (by omega) hl)))

set_option maxHeartbeats 650000 in
theorem notWeird {t f p q r s u v b₀ c₀ z i j k l : ℕ}
    (ht : t = 67 ∨ 83 ≤ t) (cut : t+2 ≤ f)
    (pt : t.Prime) (hf : 81 ≤ f)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : base t ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u v b₀ c₀ z i j k l < 10^21)
    (hw : (value t f p q r s u v b₀ c₀ z i j k l).Weird) : False := by
  have ht1 : 67 ≤ t := by omega
  have smallt := fifthCap cut hp hq hr hs hu hv hb₀ hc₀ hz hi hj hk hl bound
  have hu3 : 3 ≤ u := by
    unfold base at hu
    split at hu <;> omega
  have hnf : ¬ f ∣ 3^u*7^1*13^v*19^b₀*t^c₀ :=
    (noFixed ht1 pt pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^1*13^v*19^b₀*t^c₀*f^z :=
    (ndvd_mul2 pp (noFixed ht1 pt pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^1*13^v*19^b₀*t^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed ht1 pt pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^1*13^v*19^b₀*t^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed ht1 pt pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^1*13^v*19^b₀*t^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ht1 pt ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value t f p q r s u v b₀ c₀ z i j k l
  let w := total t f p q r s u v b₀ c₀ z i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase ht1 pt]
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu3 hv hb₀
  have hb := Nat.le_of_dvd hpos hbase
  have hnt : ¬ t ∣ 3^u*7^1*13^v*19^b₀ := noSmall pt (by omega)
  have B' := extend hpos pt hnt (by omega) hB c₀
  have large : 1500000 ≤ 3^u*7^1*13^v*19^b₀*t^c₀ :=
    le_trans (by decide : 1500000 ≤ 46683*67)
      (Nat.mul_le_mul hb (ht1.trans (grows pt.pos hc₀)))
  obtain ⟨cf,hlower⟩ := firstCap large
    (by omega : 33 ≤ f) hp hq hr hs hz hi hj hk hl bound
  have fm := extend (by positivity) pf hnf cf B' z
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 46683 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap ht pt (by omega) pf pp pq pr ps hf hp hq hr hs hu hv hb₀ hc₀ hz hi hj hk hl bound hd)
    · have cap := limits ht1 hf hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end TwoMoreAfterNineteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx,hyList,hlen⟩ := hm
    rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,e₀⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, -, he₀⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hb₀⟩⟩ := hx
    subst e₀
    rcases ys with _ | ⟨⟨t,c₀⟩, _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hyList
    obtain ⟨ht, -, pt, -, hc₀,
      hf, -, pf, -, hz,
      hp, -, pp, -, hi,
      hq, -, pq, -, hj,
      hr, -, pr, -, hk,
      hs, -, ps, -, hl, -⟩ := hyList
    suffices h : ∀ N : ℕ, N = TwoMoreAfterNineteen.value t f p q r s u v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TwoMoreAfterNineteen.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    have hu0 : TwoMoreAfterNineteen.base t ≤ u := by
      have ne : t ≠ 67 := by omega
      simpa only [TwoMoreAfterNineteen.base,if_neg ne] using hu
    exact TwoMoreAfterNineteen.notWeird (Or.inr ht) hf pt (by omega) pf pp pq pr ps hp hq hr hs
      hu0 hv hb₀ hc₀ hz hi hj hk hl hN hweird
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
    suffices h : ∀ N : ℕ, N = TwoMoreAfterNineteen.value 67 f p q r s u v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TwoMoreAfterNineteen.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact TwoMoreAfterNineteen.notWeird (Or.inl rfl) (by omega) (by decide) hf pf pp pq pr ps hp hq hr hs
      hu hv hb₀ hc₀ hz hi hj hk hl hN hweird
