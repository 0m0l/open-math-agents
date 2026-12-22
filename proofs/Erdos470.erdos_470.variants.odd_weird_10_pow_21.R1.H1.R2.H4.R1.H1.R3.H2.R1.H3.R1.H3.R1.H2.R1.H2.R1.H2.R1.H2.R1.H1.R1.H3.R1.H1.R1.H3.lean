import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
# Two exclusions after 3ᵘ · 7ᵛ · 13ʸ · 31ᵇ

Credit: @sturdy4days. Both cases fall under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). This proves the conjunction from
@AndrewRegnier's PR #248164. See also the split into its two clauses
in @AndrewRegnier's PR #251461.

Here u ≥ 3. The fifth prime t is at least 53 when v ≥ 2, and t = 59
in the second clause with v = 1. Denote the remaining five primes
in order by f, p, q, r, s. The proper divisors of 76167 cover sums
from 46 through 67147. Residue representatives and digit expansions
extend that interval through half of n. Only 2, 5, 6, 15 and 18 can
remain as gaps D = σ(n) − 2n. Since 7 divides n and σ(13), we need y ≥ 2.

Write e = 2 in the first clause or e = 1 in the second. Set
A = 3³ · 7ᵉ · 13² · 31 · t, W = σ(A), X = fpqrs and B = n/(AX).
Let T be the sum of the five products omitting one prime of X. Then
  W(X+T+1)B ≤ 2AXB+22.
For each choice of K with W > K(2A−W), it follows that KT < X.
The arithmetic and geometric mean inequality gives X > (5K)⁵.
Dividing t into ranges gives B ≤ 12 in the first clause. In the
second K = 25 gives B ≤ 560. If a prime x among the last five
occurs again, this forces B = 3ᵈx with d ≤ 2 and that prime occurs
exactly twice.

Take a = ABf in the ordinary cases. In the exceptional case put
a = A · 3ᵈ · x² and keep the remaining four primes in increasing order.
For w = σ(a), P = n/a and Q = σ(P), we have wQ = 2aP+D and 16 ∣ Q.
For m = 16w and g = gcd(2a,m), we need g ∣ D. A multiplier h with
m ∣ 2ah+g gives gP ≡ Dh modulo m. Test each possible progression
using aP < 10²¹. The least remaining prime p satisfies p ∣ P and
8(p+1) ∣ Q, with 53 ≤ p < 800 by a ≥ 58420089 · 53 and p⁴ ≤ P.

The modular argument develops our cases with fourth prime 19.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace TwoAfterThirtyOne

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
  [25389, 10881, 8463, 5859, 3627, 2821, 2457, 1953, 1209,
   837, 819, 651, 403, 351, 279, 273, 217, 189,
   117, 93, 91, 63, 39, 31, 27, 21, 13,
   9, 7, 3, 1]

private theorem seedFull : Full 76167 := by
  have h : ordered 76167 76167 seed = true := by decide +kernel
  have hsum : seed.sum = 67193 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 76167 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [39, 31, 27, 21, 13, 9, 7, 3, 1]
  have h : ordered 76167 76167 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 76167 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 76167 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 76167 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 76167)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u j₀ v b₀ : ℕ}
    (hu : 3 ≤ u) (hj₀ : 1 ≤ j₀) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) :
    Ready (3^u*7^j₀*13^v*31^b₀) := by
  have r0 : Ready 76167 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 2821 3 :=
    ofPadTest (ds := [91, 31, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h7 : Pads 10881 7 :=
    ofPadTest (ds := [117, 93, 39, 31, 27, 13, 9, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (j₀-1)
  have h13 : Pads 5859 13 :=
    ofPadTest (ds := [93, 63, 31, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h13 (v-1)
  have h31 : Pads 2457 31 :=
    ofPadTest (ds := [117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h31 (b₀-1)
  have hEq : 3^u*7^j₀*13^v*31^b₀ =
      76167*3^(u-3)*7^(j₀-1)*13^(v-1)*31^(b₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show j₀ = 1+(j₀-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r4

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

private def value (t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ) :=
  3^u*7^j₀*13^v*31^b₀*t^c₀*f^z*p^i*q^j*r^k*s^l

private def total (t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 j₀*sigmaPE 13 v*sigmaPE 31 b₀*sigmaPE t c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ}
    (ht : 53 ≤ t)
    (hf : 55 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value t f p q r s u j₀ v b₀ c₀ z i j k l < total t f p q r s u j₀ v b₀ c₀ z i j k l) :
    10 * (total t f p q r s u j₀ v b₀ c₀ z i j k l - 2 * value t f p q r s u j₀ v b₀ c₀ z i j k l) ≤
      5 * value t f p q r s u j₀ v b₀ c₀ z i j k l := by
  have est : 103146830991360 * total t f p q r s u j₀ v b₀ c₀ z i j k l ≤
      225742670278125 * value t f p q r s u j₀ v b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) j₀))
      (sigma_bound (p := 13) (a := 12) (by decide) v))
      (sigma_bound (p := 31) (a := 30) (by decide) b₀))
      (sigma_bound (p := t) (a := 52) (by omega) c₀))
      (sigma_bound (p := f) (a := 54) (by omega) z))
      (sigma_bound (p := p) (a := 54) (by omega) i))
      (sigma_bound (p := q) (a := 54) (by omega) j))
      (sigma_bound (p := r) (a := 54) (by omega) k))
      (sigma_bound (p := s) (a := 54) (by omega) l))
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

set_option maxHeartbeats 750000 in
private lemma extras {e t f p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (ht : (e = 1 ∧ t = 59) ∨ (e = 2 ∧ 53 ≤ t))
    (hf : 55 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value t f p q r s (3+d0) (e+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) < 10^21)
    (small : total t f p q r s (3+d0) (e+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) ≤
      2*value t f p q r s (3+d0) (e+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9)+22) :
    3^d0*7^d1*13^d2*31^d3*t^d4*f^d5*p^d6*q^d7*r^d8*s^d9 ≤ (if e = 1 then 560 else 12) := by
  let A := 27*7^e*169*31*t
  let W := 40*sigmaPE 7 e*183*32*(t+1)
  let cap := if e = 1 then 560 else 12
  have num : ∃ K : ℕ, 0 < K ∧ 22 < W ∧ 2*K*A < (K+1)*W ∧
      10^21 ≤ A*(5*K)^5*(cap+1) := by
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,h⟩
    · exact ⟨25,by decide⟩
    by_cases h91 : t ≤ 91
    · refine ⟨37,?_⟩
      norm_num [A,W,cap,sigmaPE]
      omega
    by_cases h129 : t ≤ 129
    · refine ⟨33,?_⟩
      norm_num [A,W,cap,sigmaPE]
      omega
    by_cases h172 : t ≤ 172
    · refine ⟨31,?_⟩
      norm_num [A,W,cap,sigmaPE]
      omega
    by_cases h210 : t ≤ 210
    · refine ⟨30,?_⟩
      norm_num [A,W,cap,sigmaPE]
      omega
    by_cases h408 : t ≤ 408
    · refine ⟨28,?_⟩
      norm_num [A,W,cap,sigmaPE]
      omega
    refine ⟨25,?_⟩
    norm_num [A,W,cap,sigmaPE]
    omega
  have ht1 : 0 < t := by omega
  let B := 3^d0*7^d1*13^d2*31^d3*t^d4*f^d5*p^d6*q^d7*r^d8*s^d9
  have hf1 : 0 < f := by omega
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value t f p q r s (3+d0) (e+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) =
      A*(f*p*q*r*s)*B := by
    unfold value A B
    simp only [pow_add, pow_one]
    ring
  have hw : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total t f p q r s (3+d0) (e+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 3 d0)
      (sigLow 7 e d1))
      (sigLow 13 2 d2))
      (sigLow 31 1 d3))
      (sigLow t 1 d4))
      (sigLow f 1 d5))
      (sigLow p 1 d6))
      (sigLow q 1 d7))
      (sigLow r 1 d8))
      (sigLow s 1 d9))
    unfold B W total
    convert h using 1
    norm_num [sigmaPE]
    ring
  obtain ⟨K,hk,hW,hratio,upper⟩ := num
  have hlarge := fiveBound hk hW hratio hpos hn hw small
  rw [hn] at bound
  change B ≤ cap
  by_contra! h
  exact not_le_of_gt bound (upper.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left A hlarge.le) (by omega)))

private def block0 : List ℕ :=
  [53, 59]

private def block1 : List ℕ :=
  [61, 67]

private def block2 : List ℕ :=
  [71, 73, 79]

private def block3 : List ℕ :=
  [83, 89, 97, 101]

private def block4 : List ℕ :=
  [103, 107, 109, 113, 127]

private def block5 : List ℕ :=
  [131, 137, 139, 149, 151, 157]

private def block6 : List ℕ :=
  [163, 167, 173, 179, 181, 191, 193]

private def block7 : List ℕ :=
  [197, 199, 211, 223, 227, 229, 233, 239]

private def block8 : List ℕ :=
  [241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private def block9 : List ℕ :=
  [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397]

private def block10 : List ℕ :=
  [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def block11 : List ℕ :=
  [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709]

private def block12 : List ℕ :=
  [719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]

private def primes : List ℕ :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12

private def composite (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23].any fun d =>
    Nat.blt 1 d && Nat.blt d x && x%d == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def complete : PLift
    ((List.range 800).all (fun x =>
      Nat.blt x 53 || composite x || primes.any (fun d => x == d)) = true) :=
  ⟨by decide +kernel⟩

private lemma inPrimes {x : ℕ} (px : x.Prime) (low : 53 ≤ x) (hi : x < 800) :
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

private def firstN (t u v f : ℕ) := 3^(3+u)*7^(2+v)*13^2*31*t*f
private def firstS (t u v f : ℕ) := sigmaPE 3 (3+u)*sigmaPE 7 (2+v)*183*32*(t+1)*(f+1)

private def otherN (u y b c f : ℕ) := 3^(3+u)*7*13^(2+y)*31^(1+b)*59^(1+c)*f
private def otherS (u y b c f : ℕ) :=
  sigmaPE 3 (3+u)*8*sigmaPE 13 (2+y)*sigmaPE 31 (1+b)*sigmaPE 59 (1+c)*(f+1)

private def squareN (u x : ℕ) := 58420089*3^u*x^2
private def squareS (u x : ℕ) := sigmaPE 3 (3+u)*8*183*32*60*(x^2+x+1)

/-- A multiplier checked by the modular identity in each compatible row. -/
private def multiplier (a : ℕ) : ℕ :=
  if a ≤ 345437986257 then
    if a ≤ 132919564869 then
      if a ≤ 49598655561 then
        if a ≤ 19337049459 then
          if a ≤ 11742437889 then
            if a ≤ 7419351303 then
              if a ≤ 4264666497 then
                if a ≤ 3914145963 then 2363446757 else 7174525303
              else
                if a ≤ 4615187031 then
                  410424161
                else
                  if a ≤ 6367789701 then 6596585291 else 10617834897
            else
              if a ≤ 9522474507 then
                if a ≤ 8821433439 then
                  3365227369
                else
                  if a ≤ 9171953973 then 10802959867 else 8652940613
              else
                if a ≤ 11275077177 then
                  16851646383
                else
                  if a ≤ 11625597711 then 14747491481 else 8886481399
          else
            if a ≤ 14079241449 then
              if a ≤ 12793999491 then
                if a ≤ 12326638779 then 12311587829 else 21682057341
              else
                if a ≤ 13378200381 then
                  4086911811
                else
                  if a ≤ 13845561093 then 13062691787 else 2007316959
            else
              if a ≤ 16532885187 then
                if a ≤ 15831844119 then
                  26589997089
                else
                  if a ≤ 16182364653 then 17278280947 else 13768892093
              else
                if a ≤ 18285487857 then
                  275375463
                else
                  if a ≤ 19103369103 then 19147427097 else 3069053549
        else
          if a ≤ 28567423521 then
            if a ≤ 23192775333 then
              if a ≤ 21790693197 then
                if a ≤ 21440172663 then 4654653057 else 17259870803
              else
                if a ≤ 22141213731 then
                  20379922461
                else
                  if a ≤ 22258053909 then 2260015579 else 6579186027
            else
              if a ≤ 25646419071 then
                if a ≤ 23893816401 then
                  13487195591
                else
                  if a ≤ 24594857469 then 10575003139 else 39677456521
              else
                if a ≤ 26464300317 then
                  44923164963
                else
                  if a ≤ 27515861919 then 4916894889 else 41675290391
          else
            if a ≤ 36979916337 then
              if a ≤ 33900484527 then
                if a ≤ 33825231531 then 6101936101 else 58851862073
              else
                if a ≤ 34876793133 then
                  43227083827
                else
                  if a ≤ 36686825721 then 22059842671 else 6575771303
            else
              if a ≤ 42237724347 then
                if a ≤ 39972213099 then
                  55337439909
                else
                  if a ≤ 40134601143 then 34118425537 else 63552863733
              else
                if a ≤ 47495532357 then
                  6824507403
                else
                  if a ≤ 48547093959 then 83786124369 else 12158601791
      else
        if a ≤ 100689498819 then
          if a ≤ 75695602437 then
            if a ≤ 58977555273 then
              if a ≤ 54856463571 then
                if a ≤ 50618531691 then 49306280101 else 58148331981
              else
                if a ≤ 55151534529 then
                  74189258679
                else
                  if a ≤ 58011148377 then 67937786063 else 14230632767
            else
              if a ≤ 69540699501 then
                if a ≤ 59684537367 then
                  85840080673
                else
                  if a ≤ 64259127387 then 10855139733 else 43605272691
              else
                if a ≤ 70122920049 then
                  110480511719
                else
                  if a ≤ 72909261243 then 42857255157 else 66520569803
          else
            if a ≤ 89253023769 then
              if a ≤ 79438448817 then
                if a ≤ 76402584531 then 57660061901 else 61117529383
              else
                if a ≤ 82474313103 then
                  53587565337
                else
                  if a ≤ 82682249013 then 96986893307 else 43900228239
            else
              if a ≤ 95948560071 then
                if a ≤ 89627308407 then
                  17258923393
                else
                  if a ≤ 92413649601 then 100248414391 else 71324048721
              else
                if a ≤ 97653634533 then
                  145596113067
                else
                  if a ≤ 97986331989 then 30733955099 else 131417612989
        else
          if a ≤ 115536122793 then
            if a ≤ 106761227391 then
              if a ≤ 105679960659 then
                if a ≤ 101701453581 then 58933336595 else 175981795149
              else
                if a ≤ 105681941001 then
                  62680719871
                else
                  if a ≤ 106345355571 then 124542117421 else 54333436041
            else
              if a ≤ 111918037959 then
                if a ≤ 108965348037 then
                  94395151243
                else
                  if a ≤ 110060477163 then 32640373797 else 36960926289
              else
                if a ≤ 114080571423 then
                  56391173417
                else
                  if a ≤ 115145995419 then 73839616469 else 39187184287
          else
            if a ≤ 124610049837 then
              if a ≤ 119916639297 then
                if a ≤ 115868820249 then
                  19627126159
                else
                  if a ≤ 118613574261 then 79880393531 else 183555655223
              else
                if a ≤ 121940548821 then
                  193737408411
                else
                  if a ≤ 123146577099 then 98244450309 else 193785006643
            else
              if a ≤ 128636085123 then
                if a ≤ 125392284927 then
                  40112084233
                else
                  if a ≤ 125849743929 then 18723865519 else 29873169277
              else
                if a ≤ 131422426317 then
                  47587739603
                else
                  if a ≤ 131963059683 then 156264550877 else 83739300619
    else
      if a ≤ 229609763019 then
        if a ≤ 179053612101 then
          if a ≤ 154960771329 then
            if a ≤ 143482709097 then
              if a ≤ 138201136983 then
                if a ≤ 137119870251 then 73168816741 else 44757401697
              else
                if a ≤ 140155734537 then
                  112477755903
                else
                  if a ≤ 143191598823 then 10432564337 else 3277141343
            else
              if a ≤ 150344594127 then
                if a ≤ 145811591289 then
                  42631387119
                else
                  if a ≤ 148389996573 then 110517343267 else 59268729433
              else
                if a ≤ 151675383951 then
                  117049007641
                else
                  if a ≤ 151855595073 then 246507620407 else 259488121079
          else
            if a ≤ 170597551761 then
              if a ≤ 164317887279 then
                if a ≤ 159410599803 then 256462025397 else 242595919289
              else
                if a ≤ 165454603587 then
                  201037203773
                else
                  if a ≤ 169890569667 then 286411107773 else 48953752071
            else
              if a ≤ 175172141781 then
                if a ≤ 171930321927 then
                  133685004433
                else
                  if a ≤ 173009608317 then 130746261123 else 168765056411
              else
                if a ≤ 176932665819 then
                  10769404693
                else
                  if a ≤ 177376262427 then 17478123093 else 244455630091
        else
          if a ≤ 210022200297 then
            if a ≤ 200322485181 then
              if a ≤ 185735286009 then
                if a ≤ 182075613993 then 267927481887 else 91893588079
              else
                if a ≤ 191793152187 then
                  111698171893
                else
                  if a ≤ 192777382161 then 62636365959 else 250595720131
            else
              if a ≤ 208275538653 then
                if a ≤ 201580002351 then
                  317607354041
                else
                  if a ≤ 201995874171 then 302124116661 else 223430930147
              else
                if a ≤ 208622098503 then
                  318359986897
                else
                  if a ≤ 208968658353 then 341557815847 else 53003110623
          else
            if a ≤ 218727783729 then
              if a ≤ 212143146579 then
                if a ≤ 210368760147 then 65449674317 else 139177222989
              else
                if a ≤ 216551387871 then
                  341707615721
                else
                  if a ≤ 218048526423 then 85800300897 else 215116381607
            else
              if a ≤ 226144164519 then
                if a ≤ 220834867617 then
                  150603346583
                else
                  if a ≤ 224827237089 then 202089141719 else 309544266289
              else
                if a ≤ 227086807311 then
                  374013829785
                else
                  if a ≤ 229207753593 then 183861465839 else 237669213189
      else
        if a ≤ 277240948803 then
          if a ≤ 251615323323 then
            if a ≤ 238384658421 then
              if a ≤ 237303391689 then
                if a ≤ 230934611817 then 953091069301 else 401239028373
              else
                if a ≤ 238178702853 then
                  85758247627
                else
                  if a ≤ 238315346451 then 296741208845 else 74993967291
            else
              if a ≤ 247642757271 then
                if a ≤ 239673861063 then
                  49764901457
                else
                  if a ≤ 247422939309 then 244712905651 else 57919922081
              else
                if a ≤ 248046747039 then
                  4668239529
                else
                  if a ≤ 249197325741 then 376780419251 else 303188475559
          else
            if a ≤ 262255700889 then
              if a ≤ 256807780047 then
                if a ≤ 252233190027 then 325216635333 else 906709460851
              else
                if a ≤ 257106811689 then
                  223262361119
                else
                  if a ≤ 258720790419 then 416064539789 else 59750941199
            else
              if a ≤ 268881925221 then
                if a ≤ 266206483179 then
                  413721480229
                else
                  if a ≤ 267759071307 then 279340850053 else 125785962283
              else
                if a ≤ 272278211751 then
                  202389670961
                else
                  if a ≤ 272296034829 then 47665244593 else 249970497597
        else
          if a ≤ 312021695349 then
            if a ≤ 292960903599 then
              if a ≤ 282259135431 then
                if a ≤ 279805491693 then 184887221329 else 381506378321
              else
                if a ≤ 287845680213 then
                  211766337307
                else
                  if a ≤ 291034030833 then 52981383527 else 44272555065
            else
              if a ≤ 302068496457 then
                if a ≤ 293958995967 then
                  507835457545
                else
                  if a ≤ 294495668649 then 202498457759 else 301424064063
              else
                if a ≤ 304427083779 then
                  163597985789
                else
                  if a ≤ 306338113809 then 455741323399 else 220680985659
          else
            if a ≤ 320283682173 then
              if a ≤ 317039881977 then
                if a ≤ 313891138197 then
                  207575034203
                else
                  if a ≤ 315861578487 then 155288296193 else 390209516143
              else
                if a ≤ 317045823003 then
                  263230573397
                else
                  if a ≤ 319036066713 then 476169574927 else 139133146499
            else
              if a ≤ 332819247033 then
                if a ≤ 326896044111 then
                  352696581081
                else
                  if a ≤ 328323870693 then 359970658987 else 530366506287
              else
                if a ≤ 334908507843 then
                  516399093437
                else
                  if a ≤ 342241714269 then 79981378659 else 365310184263
  else
    if a ≤ 714536108559 then
      if a ≤ 509671709001 then
        if a ≤ 425845812483 then
          if a ≤ 373830149511 then
            if a ≤ 355840722783 then
              if a ≤ 347606460747 then
                if a ≤ 346608368379 then 539755511349 else 605797422213
              else
                if a ≤ 348125310351 then
                  526712415001
                else
                  if a ≤ 354329721837 then 1436523737681 else 208830746217
            else
              if a ≤ 363548213847 then
                if a ≤ 357726008367 then
                  443729663673
                else
                  if a ≤ 361211410287 then 590974745593 else 297057856353
              else
                if a ≤ 367332647409 then
                  352115562599
                else
                  if a ≤ 369439731297 then 139798953303 else 352295857681
          else
            if a ≤ 398758694607 then
              if a ≤ 386060741703 then
                if a ≤ 375699592359 then 448507332283 else 758228223899
              else
                if a ≤ 387128146041 then
                  54954835951
                else
                  if a ≤ 389486733363 then 161667388717 else 337713219161
            else
              if a ≤ 412842886911 then
                if a ≤ 400228108371 then
                  516706854221
                else
                  if a ≤ 402455993121 then 655797096471 else 1028504327427
              else
                if a ≤ 414603410949 then
                  236939176651
                else
                  if a ≤ 417791761569 then 1808357288413 else 584136551677
        else
          if a ≤ 462745524969 then
            if a ≤ 437741726877 then
              if a ≤ 432250238511 then
                if a ≤ 430448127291 then 34310569077 else 423253354681
              else
                if a ≤ 433123569333 then
                  481789916027
                else
                  if a ≤ 437434773867 then 197828699813 else 1570073105121
            else
              if a ≤ 449813891709 then
                if a ≤ 445350200841 then
                  635195889151
                else
                  if a ≤ 449425744677 then 579972053483 else 1512628290433
              else
                if a ≤ 451033782381 then
                  781296509811
                else
                  if a ≤ 451528867881 then 498482430751 else 275345897439
          else
            if a ≤ 484358977557 then
              if a ≤ 466601250843 then
                if a ≤ 463981258377 then 35838317183 else 605958071637
              else
                if a ≤ 472209579387 then
                  297378199733
                else
                  if a ≤ 478231799409 then 555988676839 else 617791532763
            else
              if a ≤ 490860440343 then
                if a ≤ 485232308379 then
                  150333251029
                else
                  if a ≤ 486784896507 then 2438158164071 else 821826554379
              else
                if a ≤ 492953661837 then
                  696045841555
                else
                  if a ≤ 502116704271 then 408570919321 else 488417234751
      else
        if a ≤ 595943327889 then
          if a ≤ 534138834411 then
            if a ≤ 520464572901 then
              if a ≤ 511792655283 then
                if a ≤ 510364828701 then 750811424097 else 497073342637
              else
                if a ≤ 513571002399 then
                  59190541609
                else
                  if a ≤ 515790965781 then 271122760411 else 2179250283577
            else
              if a ≤ 527734408383 then
                if a ≤ 525114415917 then
                  263451356723
                else
                  if a ≤ 525516425343 then 643649817737 else 713505061577
              else
                if a ≤ 529869217059 then
                  982717861983
                else
                  if a ≤ 532128787281 then 682387117255 else 129456895781
          else
            if a ≤ 561825995913 then
              if a ≤ 541145284407 then
                if a ≤ 534818091717 then 2104843258841 else 777985854571
              else
                if a ≤ 552478781673 then
                  946439462367
                else
                  if a ≤ 556069141719 then 245657836363 else 763894985429
            else
              if a ≤ 571109839209 then
                if a ≤ 562376530989 then
                  739897216819
                else
                  if a ≤ 569654287839 then 869187956969 else 428435208799
              else
                if a ≤ 577320191721 then
                  2816048851957
                else
                  if a ≤ 578775743091 then 2281496661967 else 1012872512519
        else
          if a ≤ 630066600891 then
            if a ≤ 612738608391 then
              if a ≤ 597600874143 then
                if a ≤ 596293848423 then 653829787377 else 141004416937
              else
                if a ≤ 600967455543 then
                  419444975937
                else
                  if a ≤ 605987622513 then 695654152423 else 980033587601
            else
              if a ≤ 624771166383 then
                if a ≤ 620889696063 then
                  195688214857
                else
                  if a ≤ 622345247433 then 862557480127 else 379073219859
              else
                if a ≤ 624826615959 then
                  564552863649
                else
                  if a ≤ 627391158849 then 842112229053 else 863462807285
          else
            if a ≤ 671639920497 then
              if a ≤ 661490667747 then
                if a ≤ 654145579269 then
                  321238068683
                else
                  if a ≤ 658335982941 then 386730275171 else 2161076494751
              else
                if a ≤ 663100685793 then
                  582748752087
                else
                  if a ≤ 665229553443 then 2715171608159 else 622810823501
            else
              if a ≤ 692793933741 then
                if a ≤ 676491758397 then
                  155070446403
                else
                  if a ≤ 683575441731 then 1138098007487 else 943636931251
              else
                if a ≤ 692803835451 then
                  849130907431
                else
                  if a ≤ 696287257029 then 1193228362379 else 30611581849
    else
      if a ≤ 1178365870773 then
        if a ≤ 914911072803 then
          if a ≤ 798563999961 then
            if a ≤ 742928271813 then
              if a ≤ 724524953607 then
                if a ≤ 720728637993 then 1947343163829 else 1010240263313
              else
                if a ≤ 732093820731 then
                  1273578233461
                else
                  if a ≤ 739953798129 then 1162481906279 else 1145460935307
            else
              if a ≤ 771320435067 then
                if a ≤ 754845969969 then
                  1203154071437
                else
                  if a ≤ 769355935803 then 803141799797 else 1031902293173
              else
                if a ≤ 779966608239 then
                  3334372957523
                else
                  if a ≤ 787986993339 then 1203351316469 else 1974111003077
          else
            if a ≤ 830295019827 then
              if a ≤ 807200271423 then
                if a ≤ 798758073477 then 355598334283 else 673814060617
              else
                if a ≤ 816888104487 then
                  3189156225851
                else
                  if a ≤ 827869100877 then 700254297683 else 1721158109711
            else
              if a ≤ 862026039693 then
                if a ≤ 844171276221 then
                  1006606098371
                else
                  if a ≤ 860764561839 then 1321539878969 else 1376216417329
              else
                if a ≤ 883487005947 then
                  301710336053
                else
                  if a ≤ 893660022801 then 897307021191 else 1508568032797
        else
          if a ≤ 1043581813911 then
            if a ≤ 997172499141 then
              if a ≤ 930436954083 then
                if a ≤ 918113285817 then 959021208623 else 624947801759
              else
                if a ≤ 959742054999 then
                  998892551009
                else
                  if a ≤ 967407958881 then 1140880721437 else 136843117451
            else
              if a ≤ 1003699706373 then
                if a ≤ 997877500893 then
                  1001331849187
                else
                  if a ≤ 1002547147329 then 887342593079 else 721178085067
              else
                if a ≤ 1004378963679 then
                  1578020014243
                else
                  if a ≤ 1036012946787 then 1611682822493 else 895812709281
          else
            if a ≤ 1091615009121 then
              if a ≤ 1065997305009 then
                if a ≤ 1044375931053 then 1203343883187 else 846312904999
              else
                if a ≤ 1076156459469 then
                  2030639120113
                else
                  if a ≤ 1083463921449 then 228657494559 else 399543824471
            else
              if a ≤ 1134990439947 then
                if a ≤ 1115648439633 then
                  936999792327
                else
                  if a ≤ 1127098777077 then 911853493481 else 338282032453
              else
                if a ≤ 1150225210953 then
                  2005303600149
                else
                  if a ≤ 1168460200089 then 1863772452623 else 1482985113467
      else
        if a ≤ 2267225234001 then
          if a ≤ 1471076261109 then
            if a ≤ 1293362350371 then
              if a ≤ 1207367979363 then
                if a ≤ 1194182862327 then 749740375211 else 1316213941597
              else
                if a ≤ 1241633836989 then
                  3621798270273
                else
                  if a ≤ 1253870370207 then 2853304198371 else 2148733377821
            else
              if a ≤ 1354586603643 then
                if a ≤ 1313225180631 then
                  1032967997003
                else
                  if a ≤ 1352600320617 then 1280531241823 else 918779718581
              else
                if a ≤ 1388236574907 then
                  552149141493
                else
                  if a ≤ 1416628738161 then 153390125799 else 2176986387899
          else
            if a ≤ 1623435853221 then
              if a ≤ 1540713007197 then
                if a ≤ 1490822251191 then 361306476267 else 1649126524003
              else
                if a ≤ 1550060221437 then
                  6567006305281
                else
                  if a ≤ 1561393718703 then 1376405818387 else 4988854258041
            else
              if a ≤ 1787829983667 then
                if a ≤ 1629277862121 then
                  280434107871
                else
                  if a ≤ 1748454843681 then 1941906713111 else 861058332333
              else
                if a ≤ 1984472003241 then
                  3075927690037
                else
                  if a ≤ 2162185913979 then 10965289338343 else 704059317191
        else
          if a ≤ 4612908647529 then
            if a ≤ 3228469378407 then
              if a ≤ 2991517497423 then
                if a ≤ 2339899824717 then 232766256241 else 4469487594457
              else
                if a ≤ 3007641441987 then
                  5019811587773
                else
                  if a ≤ 3010328766081 then 1194476411511 else 3418565842171
            else
              if a ≤ 3680524027089 then
                if a ≤ 3337013903769 then
                  638364903439
                else
                  if a ≤ 3346945318899 then 5802464699629 else 5527647963719
              else
                if a ≤ 3761611110621 then
                  7602119352737
                else
                  if a ≤ 3858588458361 then 819676552431 else 1067944957279
          else
            if a ≤ 8569584435321 then
              if a ≤ 5245364531043 then
                if a ≤ 4887833586363 then
                  3878991323637
                else
                  if a ≤ 5015306220561 then 3848919473031 else 2552727413597
              else
                if a ≤ 5650449428169 then
                  6543936002239
                else
                  if a ≤ 7279668870201 then 11674925071791 else 694237759471
            else
              if a ≤ 12740778789921 then
                if a ≤ 11777548362489 then
                  9285705860719
                else
                  if a ≤ 12415495734369 then 3078017246039 else 15291937442071
              else
                if a ≤ 13403963640249 then
                  7401906515759
                else
                  if a ≤ 14083973476209 then 15704425562599 else 18066407154999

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

private def inspectRow (f a w : ℕ) :=
  decide (10^21 ≤ a*f^4) || [2,5,6,15,18].all (valid f a w)

private def checkFirst (t f : ℕ) : Bool :=
  Nat.ble f t || decide (10^21 ≤ 6931197*t*f*f^4) ||
    (List.range 3).all (fun u => (List.range 2).all (fun v =>
      Nat.blt 12 (3^u*7^v) || inspectRow f (firstN t u v f) (firstS t u v f)))

private def checkOther (f : ℕ) : Bool :=
  Nat.blt f 61 || decide (10^21 ≤ 58420089*f*f^4) ||
    (List.range 6).all (fun u => (List.range 3).all (fun y =>
      (List.range 2).all (fun b => (List.range 2).all (fun c =>
        Nat.blt 560 (3^u*13^y*31^b*59^c) || inspectRow f (otherN u y b c f) (otherS u y b c f)))))

private def checkSquare (x : ℕ) : Bool :=
  Nat.blt x 61 || (List.range 3).all (fun u =>
    Nat.blt 560 (3^u*x) || [2,5,6,15,18].all (valid 0 (squareN u x) (squareS u x)))

private def checkAll (t : ℕ) : Bool :=
  primes.all (checkFirst t) && checkOther t && checkSquare t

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done6 : PLift (block6.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done7 : PLift (block7.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done8 : PLift (block8.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done9 : PLift (block9.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done10 : PLift (block10.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done11 : PLift (block11.all checkAll = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done12 : PLift (block12.all checkAll = true) :=
  ⟨by decide +kernel⟩

private lemma lookup {t : ℕ} (ht : t ∈ primes) :
    (primes.all (checkFirst t) = true ∧ checkOther t = true) ∧ checkSquare t = true := by
  have h : primes.all checkAll = true := by
    simp only [primes,List.all_append,
      done0.down,done1.down,done2.down,done3.down,done4.down,
      done5.down,done6.down,done7.down,done8.down,done9.down,
      done10.down,done11.down,done12.down,Bool.and_self]
  have h1 := List.all_eq_true.mp h _ ht
  simpa only [checkAll,Bool.and_eq_true] using h1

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

set_option maxHeartbeats 500000 in
private lemma finish {f p q r s a w : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 53 ≤ p) (hf : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (lb : 58420089*53 ≤ a)
    (verify : f < 800 → a*f^4 < 10^21 → [2,5,6,15,18].all (valid f a w) = true)
    (bound : a*(p*q*r*s) < 10^21)
    (bad : gap (w*((p+1)*(q+1)*(r+1)*(s+1)) - 2*a*(p*q*r*s)) = true) : False := by
  let P := p*q*r*s
  let Q := (p+1)*(q+1)*(r+1)*(s+1)
  have ha : 0 < a := by omega
  have hP : p^4 ≤ P := by
    rw [show p^4 = p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega))
      (by omega)) (by omega)
  have hb : a*P < 10^21 := bound
  have hi : p < 800 := by
    by_contra! h
    apply not_le_of_gt hb
    exact le_trans (by decide : 10^21 ≤ 58420089*53*800^4)
      (Nat.mul_le_mul lb ((Nat.pow_le_pow_left h 4).trans hP))
  have size : a*f^4 < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left (by omega : f ≤ p) 4).trans hP)) hb
  have checked := verify (by omega) size
  change gap (w*Q-2*a*P) = true at bad
  obtain ⟨mem,pos⟩ := gaps bad
  have test := List.all_eq_true.mp checked _ mem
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

private lemma finishFirst {t u v f p q r s : ℕ}
    (pt : t.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (ht : 53 ≤ t) (hf : t < f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hu : u < 3) (hv : v < 2) (small : 3^u*7^v ≤ 12)
    (bound : firstN t u v f*(p*q*r*s) < 10^21)
    (bad : gap (firstS t u v f*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*firstN t u v f*(p*q*r*s)) = true) : False := by
  have lower : 6931197*t*f ≤ firstN t u v f := by
    unfold firstN
    change 3^3*7^2*13^2*31*t*f ≤ _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))))))
  have lb := (Nat.mul_le_mul (le_trans (by decide : 58420089 ≤ 6931197*53)
    (Nat.mul_le_mul_left _ ht)) (by omega : 53 ≤ f)).trans lower
  refine finish pp pq pr ps (by omega) hp hq hr hs lb ?_ bound bad
  intro cut size
  have mt := inPrimes pt ht (by omega)
  have mf := inPrimes pf (by omega) cut
  have h := List.all_eq_true.mp (lookup mt).1.1 _ mf
  have sz := lt_of_le_of_lt (Nat.mul_le_mul_right (f^4) lower) size
  simp only [checkFirst,inspectRow,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,
    decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have a := (h.resolve_left (not_or.mpr ⟨not_le_of_gt hf,not_le_of_gt sz⟩)) u hu v hv
  exact List.all_eq_true.mpr ((a.resolve_left (not_lt_of_ge small)).resolve_left (not_le_of_gt size))

private lemma finishOther {u y b c f p q r s : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 61 ≤ f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hu : u < 6) (hy : y < 3) (hb : b < 2) (hc : c < 2)
    (small : 3^u*13^y*31^b*59^c ≤ 560)
    (bound : otherN u y b c f*(p*q*r*s) < 10^21)
    (bad : gap (otherS u y b c f*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*otherN u y b c f*(p*q*r*s)) = true) : False := by
  have lower : 58420089*f ≤ otherN u y b c f := by
    unfold otherN
    change 3^3*7*13^2*31^1*59^1*f ≤ _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have lb := (Nat.mul_le_mul_left 58420089 (by omega : 53 ≤ f)).trans lower
  refine finish pp pq pr ps (by omega) hp hq hr hs lb ?_ bound bad
  intro cut size
  have h := (lookup (inPrimes pf (by omega) cut)).1.2
  have sz := lt_of_le_of_lt (Nat.mul_le_mul_right (f^4) lower) size
  simp only [checkOther,inspectRow,Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  have a := (h.resolve_left (not_or.mpr ⟨not_lt_of_ge hf,not_le_of_gt sz⟩)) u hu y hy b hb c hc
  exact List.all_eq_true.mpr ((a.resolve_left (not_lt_of_ge small)).resolve_left (not_le_of_gt size))

private lemma finishSquare {u f p q r s : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 61 ≤ f) (hp : 61 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hu : u < 3) (small : 3^u*f ≤ 560)
    (bound : squareN u f*(p*q*r*s) < 10^21)
    (bad : gap (squareS u f*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*squareN u f*(p*q*r*s)) = true) : False := by
  have lower : 58420089*53 ≤ squareN u f := by
    unfold squareN
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
      ((by omega : 53 ≤ f).trans (grows (by omega) (by decide)))
  refine finish (f := 0) pp pq pr ps (by omega) (by omega) hq hr hs lower ?_ bound bad
  intro _ _
  have cut := (smallFactors (by positivity) pf.pos small).2
  have h := (lookup (inPrimes pf (by omega) (by omega))).2
  simp only [checkSquare,Bool.or_eq_true,Nat.blt_eq,List.all_eq_true,List.mem_range] at h
  exact List.all_eq_true.mpr (((h.resolve_left (not_lt_of_ge hf)) u hu).resolve_left (not_lt_of_ge small))

private lemma exponentLt {p v k b : ℕ} (hp : 0 < p) (lim : b < p^k)
    (pow : p^v ≤ b) : v < k := by
  by_contra! h
  exact not_le_of_gt lim ((Nat.pow_le_pow_right hp h).trans pow)

private lemma noSquare {f p q r s u y b c z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 61 ≤ f) (hp : 61 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hz : z ≠ 0)
    (hx : 3^u*13^y*31^b*59^c*f^z*p^i*q^j*r^k*s^l ≤ 560)
    (bound : value 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have fp := pf.pos
  have p1 := pp.pos
  have q1 := pq.pos
  have r1 := pr.pos
  have s1 := ps.pos
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ z)
  rw [show 3^u*13^y*31^b*59^c*f^(1+d)*p^i*q^j*r^k*s^l =
      f*(3^u*13^y*31^b*59^c*f^d*p^i*q^j*r^k*s^l) by rw [pow_add]; ring] at hx
  have small : 3^u*13^y*31^b*59^c*f^d*p^i*q^j*r^k*s^l ≤ 9 := by
    have h := (Nat.mul_le_mul_right _ hf).trans hx
    omega
  obtain ⟨m1,hl⟩ := smallFactors (by positivity) (by positivity) small
  obtain ⟨m2,hk⟩ := smallFactors (by positivity) (by positivity) m1
  obtain ⟨m3,hj⟩ := smallFactors (by positivity) (by positivity) m2
  obtain ⟨m4,hi⟩ := smallFactors (by positivity) (by positivity) m3
  obtain ⟨m5,hd⟩ := smallFactors (by positivity) (by positivity) m4
  obtain ⟨m6,hc⟩ := smallFactors (by positivity) (by positivity) m5
  obtain ⟨m7,hb⟩ := smallFactors (by positivity) (by positivity) m6
  obtain ⟨hu,hy⟩ := smallFactors (by positivity) (by positivity) m7
  have ey := vanish (by decide) hy
  have eb := vanish (by decide) hb
  have ec := vanish (by decide) hc
  have ed := vanish (by omega) hd
  have ei := vanish (by omega) hi
  have ej := vanish (by omega) hj
  have ek := vanish (by omega) hk
  have el := vanish (by omega) hl
  rw [ey,eb,ec,ed,ei,ej,ek,el] at hx bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  simp only [Nat.add_zero,show (1:ℕ)+1 = 2 by decide] at bound bad
  have val : value 59 f p q r s (3+u) 1 2 1 1 2 1 1 1 1 =
      squareN u f*(p*q*r*s) := by
    unfold value squareN
    rw [pow_add]
    ring
  have sig : total 59 f p q r s (3+u) 1 2 1 1 2 1 1 1 1 =
      squareS u f*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total squareS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (squareN u f) (p*q*r*s)] at bad
  exact finishSquare pf pp pq pr ps hf hp hq hr hs
    (exponentLt (by decide) (by decide) hu) (by rw [mul_comm]; exact hx) bound bad

private lemma closeFirst {t f p q r s u v y b c z i j k l : ℕ}
    (pt : t.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (ht : 53 ≤ t) (hf : t < f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hx : 3^u*7^v*13^y*31^b*t^c*f^z*p^i*q^j*r^k*s^l ≤ 12)
    (bound : value t f p q r s (3+u) (2+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total t f p q r s (3+u) (2+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value t f p q r s (3+u) (2+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have ht1 := pt.pos
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  obtain ⟨part9,ld9⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨part8,ld8⟩ := smallFactors (by positivity) (by positivity) part9
  obtain ⟨part7,ld7⟩ := smallFactors (by positivity) (by positivity) part8
  obtain ⟨part6,ld6⟩ := smallFactors (by positivity) (by positivity) part7
  obtain ⟨part5,ld5⟩ := smallFactors (by positivity) (by positivity) part6
  obtain ⟨part4,ld4⟩ := smallFactors (by positivity) (by positivity) part5
  obtain ⟨part3,ld3⟩ := smallFactors (by positivity) (by positivity) part4
  obtain ⟨part2,ld2⟩ := smallFactors (by positivity) (by positivity) part3
  obtain ⟨ld0,ld1⟩ := smallFactors (by positivity) (by positivity) part2
  have e2 := vanish (by decide) ld2
  have e3 := vanish (by decide) ld3
  have e4 := vanish (by omega) ld4
  have e5 := vanish (by omega) ld5
  have e6 := vanish (by omega) ld6
  have e7 := vanish (by omega) ld7
  have e8 := vanish (by omega) ld8
  have e9 := vanish (by omega) ld9
  rw [e2,e3,e4,e5,e6,e7,e8,e9] at hx bound bad
  simp only [Nat.add_zero] at bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  have val : value t f p q r s (3+u) (2+v) 2 1 1 1 1 1 1 1 =
      firstN t u v f*(p*q*r*s) := by
    unfold value firstN
    ring
  have sig : total t f p q r s (3+u) (2+v) 2 1 1 1 1 1 1 1 =
      firstS t u v f*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total firstS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (firstN t u v f) (p*q*r*s)] at bad
  exact finishFirst pt pf pp pq pr ps ht hf hp hq hr hs
    (exponentLt (by decide) (by decide) ld0) (exponentLt (by decide) (by decide) ld1)
    hx bound bad

set_option maxHeartbeats 850000 in
private lemma closeOther {f p q r s u y b c z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 61 ≤ f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hx : 3^u*13^y*31^b*59^c*f^z*p^i*q^j*r^k*s^l ≤ 560)
    (bound : value 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  obtain ⟨part9,-⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨part8,-⟩ := smallFactors (by positivity) (by positivity) part9
  obtain ⟨part7,-⟩ := smallFactors (by positivity) (by positivity) part8
  obtain ⟨part6,-⟩ := smallFactors (by positivity) (by positivity) part7
  obtain ⟨part5,-⟩ := smallFactors (by positivity) (by positivity) part6
  obtain ⟨part4,ld4⟩ := smallFactors (by positivity) (by positivity) part5
  obtain ⟨part3,ld3⟩ := smallFactors (by positivity) (by positivity) part4
  obtain ⟨ld0,ld2⟩ := smallFactors (by positivity) (by positivity) part3
  have ez : z = 0 := by
    by_contra! h
    apply noSquare (u := u) (y := y) (b := b) (c := c) (z := z) (i := i) (j := j) (k := k) (l := l)
      pf pp pq pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · exact hx
    · exact bound
    · exact bad
  have ei : i = 0 := by
    by_contra! h
    apply noSquare (u := u) (y := y) (b := b) (c := c) (z := i) (i := z) (j := j) (k := k) (l := l)
      pp pf pq pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have ej : j = 0 := by
    by_contra! h
    apply noSquare (u := u) (y := y) (b := b) (c := c) (z := j) (i := z) (j := i) (k := k) (l := l)
      pq pf pp pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have ek : k = 0 := by
    by_contra! h
    apply noSquare (u := u) (y := y) (b := b) (c := c) (z := k) (i := z) (j := i) (k := j) (l := l)
      pr pf pp pq ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have el : l = 0 := by
    by_contra! h
    apply noSquare (u := u) (y := y) (b := b) (c := c) (z := l) (i := z) (j := i) (k := j) (l := k)
      ps pf pp pq pr (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  rw [ez,ei,ej,ek,el] at hx bound bad
  simp only [Nat.add_zero] at bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  have val : value 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) 1 1 1 1 1 =
      otherN u y b c f*(p*q*r*s) := by
    unfold value otherN
    ring
  have sig : total 59 f p q r s (3+u) 1 (2+y) (1+b) (1+c) 1 1 1 1 1 =
      otherS u y b c f*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total otherS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (otherN u y b c f) (p*q*r*s)] at bad
  exact finishOther pf pp pq pr ps hf hp hq hr hs
    (exponentLt (by decide) (by decide) ld0) (exponentLt (by decide) (by decide) ld2)
    (exponentLt (by decide) (by decide) ld3) (exponentLt (by decide) (by decide) ld4)
    hx bound bad

set_option maxHeartbeats 850000 in
private lemma avoidGap {t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ}
    (ht : 53 ≤ t) (cut : t+2 ≤ f) (pt : t.Prime) (shape : 2 ≤ j₀ ∨ j₀ = 1 ∧ t = 59)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 55 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u j₀ v b₀ c₀ z i j k l < 10^21)
    (div : 76167 ∣ value t f p q r s u j₀ v b₀ c₀ z i j k l) :
    gap (total t f p q r s u j₀ v b₀ c₀ z i j k l - 2*value t f p q r s u j₀ v b₀ c₀ z i j k l) = false := by
  have dn : 7 ∣ value t f p q r s u j₀ v b₀ c₀ z i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total t f p q r s u j₀ v b₀ c₀ z i j k l - 2*value t f p q r s u j₀ v b₀ c₀ z i j k l) = true := by
    simpa using bad
  have gapProof := absent
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have d27 : 27 ∣ value t f p q r s u j₀ v b₀ c₀ z i j k l := dvd_trans (by decide) div
  obtain ⟨nd,-,tiny⟩ := gapLimits dn d27 absent
  have no13 : ¬ 7 ∣ sigmaPE 13 v := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hlower := lowerPower hv no13
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hlower
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hb₀
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d9,rfl⟩ := Nat.exists_eq_add_of_le hl
  rcases shape with h|⟨rfl,rfl⟩
  · obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le h
    have hx := extras (e := 2) (Or.inr ⟨rfl,ht⟩) hf hp hq hr hs bound tiny
    exact closeFirst pt pf pp pq pr ps ht (by omega) (by omega) (by omega) (by omega)
      (by omega) hx bound gapProof
  · have hx := extras (e := 1) (d1 := 0) (Or.inl ⟨rfl,rfl⟩) hf hp hq hr hs bound tiny
    simp only [pow_zero,Nat.mul_one,if_true] at hx
    exact closeOther pf pp pq pr ps (by omega) (by omega) (by omega) (by omega)
      (by omega) hx bound gapProof

private lemma noSmall {p u j₀ v b₀ : ℕ} (pp : p.Prime) (hp : 31 < p) :
    ¬ p ∣ 3^u*7^j₀*13^v*31^b₀ :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow pp (by decide) (by omega)) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))

private lemma noFixed {p t u j₀ v b₀ c₀ : ℕ} (ht : 53 ≤ t) (pt : t.Prime)
    (pp : p.Prime) (hp : t < p) :
    ¬ p ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀ :=
  ndvd_mul2 pp (noSmall pp (by omega)) (ndvd_pow pp pt (by omega))

private lemma sigBase {t : ℕ} (ht : 53 ≤ t) (pt : t.Prime) (u j₀ v b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^j₀*13^v*31^b₀*t^c₀).divisors, d =
      sigmaPE 3 u*sigmaPE 7 j₀*sigmaPE 13 v*sigmaPE 31 b₀*sigmaPE t c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p31 : Nat.Prime 31 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^j₀ :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := j₀) p13 p7 (by decide)))
  have h31 : ¬ 31 ∣ 3^u*7^j₀*13^v :=
    (ndvd_mul2 p31 (ndvd_mul2 p31 (ndvd_pow (p := 3) (e := u) p31 p3 (by decide))
      (ndvd_pow (p := 7) (e := j₀) p31 p7 (by decide)))
      (ndvd_pow (p := 13) (e := v) p31 p13 (by decide)))
  have ht0 : ¬ t ∣ 3^u*7^j₀*13^v*31^b₀ := noSmall pt (by omega)
  rw [sig_mul_pow pt ht0, sig_mul_pow p31 h31, sig_mul_pow p13 h13,
    sig_mul_pow p7 h7, sum_divisors_prime_pow_eq_sigmaPE p3 u]

private lemma fifthCap {t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ}
    (cut : t+2 ≤ f)
    (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hj₀ : 1 ≤ j₀) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u j₀ v b₀ c₀ z i j k l < 10^21) : t < 500 := by
  by_contra! h
  apply not_le_of_gt bound
  apply le_trans (by decide : 10^21 ≤ 3^3*7^1*13^1*31^1*500*500*500*500*500*500)
  unfold value
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hj₀))
      (Nat.pow_le_pow_right (by decide : 0 < 13) hv))
      (Nat.pow_le_pow_right (by decide : 0 < 31) hb₀))
      (le_trans (by omega : 500 ≤ t) (grows (by omega) hc₀)))
      (le_trans (by omega : 500 ≤ f) (grows (by omega) hz)))
      (le_trans (by omega : 500 ≤ p) (grows (by omega) hi)))
      (le_trans (by omega : 500 ≤ q) (grows (by omega) hj)))
      (le_trans (by omega : 500 ≤ r) (grows (by omega) hk)))
      (le_trans (by omega : 500 ≤ s) (grows (by omega) hl)))

set_option maxHeartbeats 650000 in
theorem notWeird {t f p q r s u j₀ v b₀ c₀ z i j k l : ℕ}
    (ht1 : 53 ≤ t) (cut : t+2 ≤ f) (pt : t.Prime) (shape : 2 ≤ j₀ ∨ j₀ = 1 ∧ t = 59)
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value t f p q r s u j₀ v b₀ c₀ z i j k l < 10^21)
    (hw : (value t f p q r s u j₀ v b₀ c₀ z i j k l).Weird) : False := by
  have hf : 55 ≤ f := by omega
  have hj₀ : 1 ≤ j₀ := by omega
  have smallt := fifthCap cut hp hq hr hs hu hj₀ hv hb₀ hc₀ hz hi hj hk hl bound
  have hnf : ¬ f ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀ :=
    (noFixed ht1 pt pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀*f^z :=
    (ndvd_mul2 pp (noFixed ht1 pt pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed ht1 pt pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed ht1 pt pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^j₀*13^v*31^b₀*t^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ht1 pt ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value t f p q r s u j₀ v b₀ c₀ z i j k l
  let w := total t f p q r s u j₀ v b₀ c₀ z i j k l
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hj₀ hv hb₀
  have hb := Nat.le_of_dvd hpos hbase
  have hnt : ¬ t ∣ 3^u*7^j₀*13^v*31^b₀ := noSmall pt (by omega)
  have B' := extend hpos pt hnt (by omega) hB c₀
  have large : 1500000 ≤ 3^u*7^j₀*13^v*31^b₀*t^c₀ :=
    le_trans (by decide : 1500000 ≤ 76167*53)
      (Nat.mul_le_mul hb (ht1.trans (grows pt.pos hc₀)))
  obtain ⟨cf,hlower⟩ := firstCap large
    (by omega : 33 ≤ f) hp hq hr hs hz hi hj hk hl bound
  have fm := extend (by positivity) pf hnf cf B' z
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 76167 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap ht1 cut pt shape pf pp pq pr ps hf hp hq hr hs hu hv hb₀ hc₀ hz hi hj hk hl bound hd)
    · have cap := limits ht1 hf hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end TwoAfterThirtyOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx,hyList,hlen⟩ := hm
    rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,j₀⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hj₀⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hb₀⟩⟩ := hx
    rcases ys with _ | ⟨⟨t,c₀⟩, _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hyList
    obtain ⟨ht, -, pt, -, hc₀,
      hf, -, pf, -, hz,
      hp, -, pp, -, hi,
      hq, -, pq, -, hj,
      hr, -, pr, -, hk,
      hs, -, ps, -, hl, -⟩ := hyList
    suffices h : ∀ N : ℕ, N = TwoAfterThirtyOne.value t f p q r s u j₀ v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TwoAfterThirtyOne.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact TwoAfterThirtyOne.notWeird ht hf pt (Or.inl hj₀) pf pp pq pr ps hp hq hr hs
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
    suffices h : ∀ N : ℕ, N = TwoAfterThirtyOne.value 59 f p q r s u 1 v b₀ c₀ z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TwoAfterThirtyOne.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact TwoAfterThirtyOne.notWeird (by decide) hf (by decide) (Or.inr ⟨rfl,rfl⟩)
      pf pp pq pr ps hp hq hr hs
      hu hv hb₀ hc₀ hz hi hj hk hl hN hweird
