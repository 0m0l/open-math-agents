import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Five primes from 49 after 3ᵘ · 7ᵛ · 13ʸ · 29ᵇ · 43ᶜ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). The parent statement is from @AndrewRegnier's
PR #248097. See also the split in @AndrewRegnier's PR #251247.

Here u ≥ 3 and all other exponents are positive. The proper divisors
of 3063879 represent every sum from 46 through 2849675.
Residue representatives and digit expansions extend this through
half of n. Thus the only possible gaps D = σ(n) − 2n are 2, 5, 6, 15
and 18. The divisibility of n and σ(13) by 7 forces y ≥ 2.

Set A = 3³ · 7 · 13² · 29 · 43 and W = σ(A). Let X be the product
of the final five primes f, p, q, r and s, and T the sum of the five
products omitting one prime of X. With B = n/(AX), the inequalities
  W(X+T+1)B ≤ 2AXB+22,   W > 32(2A−W)
give 32T < X. Arithmetic and geometric means give X > 160⁵,
so B ≤ 239. Since 49² > 239, at most one of the final five
primes can occur twice, and none can occur more than twice.

In the ordinary case put a = ABf. If x is a repeated prime among
the last five, put a = ABx and keep the other four primes in order.
Then P = n/a is a product of four distinct primes. Put w = σ(a),
Q = σ(P), m = 16w and g = gcd(2a,m). We have wQ = 2aP+D and 16 ∣ Q,
so g ∣ D. A multiplier h satisfying m ∣ 2ah+g gives gP ≡ Dh modulo m.
Use aP < 10²¹ to test each progression for the least remaining prime
p satisfying p ∣ P and 8(p+1) ∣ Q. We have 49 ≤ p < 1000 by
a ≥ 39830427 · 49 and p⁴ ≤ P.

The modular argument develops our cases with fourth prime 19.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FortyThreeAfterTwentyNine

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
  [1021293, 437697, 340431, 235683, 145899, 113477, 105651, 78561, 71253,
   48633, 35217, 33669, 26187, 23751, 16211, 15093, 11739, 11223,
   10179, 8729, 8127, 7917, 5481, 5031, 3913, 3741, 3393,
   2709, 2639, 2457, 1827, 1677, 1247, 1161, 1131, 903,
   819, 783, 609, 559, 387, 377, 351, 301, 273,
   261, 203, 189, 129, 117, 91, 87, 63, 43,
   39, 29, 27, 21, 13, 9, 7, 3, 1]

private theorem seedFull : Full 3063879 := by
  have h : ordered 3063879 3063879 seed = true := by decide +kernel
  have hsum : seed.sum = 2849721 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 3063879 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [43, 39, 29, 27, 21, 13, 9, 7, 3, 1]
  have h : ordered 3063879 3063879 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 3063879 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 3063879 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 3063879 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 3063879)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y b₀ c₀ : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) :
    Ready (3^u*7^v*13^y*29^b₀*43^c₀) := by
  have r0 : Ready 3063879 := ⟨dvd_refl _, by decide, seedFull⟩
  have h3 : Pads 113477 3 :=
    ofPadTest (ds := [91, 43, 29, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h3 (u-3)
  have h7 : Pads 437697 7 :=
    ofPadTest (ds := [117, 87, 43, 39, 29, 27, 13, 9, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (v-1)
  have h13 : Pads 235683 13 :=
    ofPadTest (ds := [87, 63, 43, 29, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h13 (y-1)
  have h29 : Pads 105651 29 :=
    ofPadTest (ds := [117, 91, 63, 43, 39, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h29 (b₀-1)
  have h43 : Pads 71253 43 :=
    ofPadTest (ds := [117, 91, 87, 63, 39, 29, 27, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r5 := readyPow r4 (by decide) (by decide) (by decide) (by decide) (by decide)
    h43 (c₀-1)
  have hEq : 3^u*7^v*13^y*29^b₀*43^c₀ =
      3063879*3^(u-3)*7^(v-1)*13^(y-1)*29^(b₀-1)*43^(c₀-1) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    nth_rw 1 [show c₀ = 1+(c₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r5

private def value (f p q r s u v y b₀ c₀ z i j k l : ℕ) :=
  3^u*7^v*13^y*29^b₀*43^c₀*f^z*p^i*q^j*r^k*s^l

private def total (f p q r s u v y b₀ c₀ z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 29 b₀*sigmaPE 43 c₀*
    sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (hf : 49 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v y b₀ c₀ z i j k l < total f p q r s u v y b₀ c₀ z i j k l) :
    10 * (total f p q r s u v y b₀ c₀ z i j k l - 2 * value f p q r s u v y b₀ c₀ z i j k l) ≤
      5 * value f p q r s u v y b₀ c₀ z i j k l := by
  have hr' : 43149523156992 * total f p q r s u v y b₀ c₀ z i j k l ≤
      96163331492319 * value f p q r s u v y b₀ c₀ z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) v))
      (sigma_bound (p := 13) (a := 12) (by decide) y))
      (sigma_bound (p := 29) (a := 28) (by decide) b₀))
      (sigma_bound (p := 43) (a := 42) (by decide) c₀))
      (sigma_bound (p := f) (a := 48) (by omega) z))
      (sigma_bound (p := p) (a := 48) (by omega) i))
      (sigma_bound (p := q) (a := 48) (by omega) j))
      (sigma_bound (p := r) (a := 48) (by omega) k))
      (sigma_bound (p := s) (a := 48) (by omega) l))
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

/-- A small excess forces a large product of the five remaining primes.
Each summand of T omits one of those primes. -/
private lemma fiveBound {A W B f p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 64*A < 33*W) (hb : 0 < B)
    (hn : N = A*(f*p*q*r*s)*B)
    (hs : W*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 160^5 < f*p*q*r*s := by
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
  have ht : 32*T < P := by
    suffices W*(32*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(32*T) = 32*(W*T) by ring]
    rw [show 64*A*P = 32*(2*A*P) by ring,
      show 33*W*P = 33*(W*P) by ring] at z
    omega
  have hm : 3125*P^4 ≤ T^5 := calc
    _ = 3125 * ((f*p*q*r)*(f*p*q*s)*(f*p*r*s)*(f*q*r*s)*(p*q*r*s)) := by unfold P; ring
    _ ≤ T^5 := amgmFive _ _ _ _ _
  have hh : P^4*160^5 < P^4*P := calc
    _ = 32^5*(3125*P^4) := by ring
    _ ≤ 32^5*T^5 := Nat.mul_le_mul_left _ hm
    _ = (32*T)^5 := by rw [mul_pow]
    _ < P^5 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {f p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (hf : 49 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value f p q r s (3+d0) (1+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) < 10^21)
    (small : total f p q r s (3+d0) (1+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) ≤
      2*value f p q r s (3+d0) (1+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9)+22) :
    3^d0*7^d1*13^d2*29^d3*43^d4*f^d5*p^d6*q^d7*r^d8*s^d9 ≤ 239 := by
  let B := 3^d0*7^d1*13^d2*29^d3*43^d4*f^d5*p^d6*q^d7*r^d8*s^d9
  have hf1 : 0 < f := by omega
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value f p q r s (3+d0) (1+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) =
      39830427*(f*p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 77299200*((f+1)*(p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total f p q r s (3+d0) (1+d1) (2+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) (1+d9) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigLow 3 3 d0)
      (sigLow 7 1 d1))
      (sigLow 13 2 d2))
      (sigLow 29 1 d3))
      (sigLow 43 1 d4))
      (sigLow f 1 d5))
      (sigLow p 1 d6))
      (sigLow q 1 d7))
      (sigLow r 1 d8))
      (sigLow s 1 d9))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fiveBound (by decide : 22 < 77299200)
    (by decide : 64*39830427 < 33*77299200) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 39830427 hlarge.le)
  change B ≤ 239
  omega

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

private lemma vanish {p d b : ℕ} (hp : b < p) (he : p^d ≤ b) : d = 0 := by
  by_contra! h
  have := grows (by omega : 0 < p) (by omega : 1 ≤ d)
  omega

private def block0 : List ℕ :=
  [53, 59, 61]

private def block1 : List ℕ :=
  [67]

private def block2 : List ℕ :=
  [71]

private def block3 : List ℕ :=
  [73]

private def block4 : List ℕ :=
  [79, 83, 89, 97, 101, 103, 107]

private def block5 : List ℕ :=
  [109, 113, 127, 131, 137, 139, 149]

private def block6 : List ℕ :=
  [151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

private def block7 : List ℕ :=
  [199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373]

private def block8 : List ℕ :=
  [379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727]

private def block9 : List ℕ :=
  [733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
   887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997]

private def primes : List ℕ :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9

private def composite (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].any fun d =>
    Nat.blt 1 d && Nat.blt d x && x%d == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def complete : PLift
    ((List.range 1000).all (fun x =>
      Nat.blt x 49 || composite x || primes.any (fun d => x == d)) = true) :=
  ⟨by decide +kernel⟩

private lemma inPrimes {x : ℕ} (px : x.Prime) (low : 49 ≤ x) (hi : x < 1000) :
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

private def extra (u v y b c : ℕ) := 3^u*7^v*13^y*29^b*43^c

private def fixedN (u v y b c : ℕ) := 39830427*extra u v y b c
private def fixedS (u v y b c : ℕ) :=
  sigmaPE 3 (3+u)*sigmaPE 7 (1+v)*sigmaPE 13 (2+y)*sigmaPE 29 (1+b)*sigmaPE 43 (1+c)

private def box : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0,0), (0,0,0,0,1), (0,0,0,1,0), (0,0,1,0,0),
   (0,0,2,0,0), (0,1,0,0,0), (0,1,0,1,0), (0,1,1,0,0),
   (0,2,0,0,0), (1,0,0,0,0), (1,0,0,0,1), (1,0,0,1,0),
   (1,0,1,0,0), (1,1,0,0,0), (1,2,0,0,0), (2,0,0,0,0),
   (2,0,1,0,0), (2,1,0,0,0), (3,0,0,0,0), (3,1,0,0,0),
   (4,0,0,0,0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def completeBox : PLift (
  (List.range 6).all (fun u => (List.range 4).all (fun v =>
    (List.range 3).all (fun y => (List.range 2).all (fun b => (List.range 2).all (fun c =>
      Nat.blt 239 (extra u v y b c) || decide ((u,v,y,b,c) ∈ box)))))) = true) :=
  ⟨by decide +kernel⟩

/-- A proposed multiplier. Its modular identity is checked at each use. -/
private def multiplier (a : ℕ) : ℕ :=
  if a ≤ 168841180053 then
    if a ≤ 16768609767 then
      if a ≤ 9121167783 then
        if a ≤ 6253377039 then
          if a ≤ 3146603733 then
            if a ≤ 2668638609 then
              3080590599
            else
              if a ≤ 2907621171 then 4723045421 else 4738326427
          else
            if a ≤ 5058464229 then
              if a ≤ 4341516543 then 5936771337 else 3034027179
            else
              if a ≤ 6014394477 then 1900186483 else 3108994969
        else
          if a ≤ 7926254973 then
            if a ≤ 6492359601 then
              9476093991
            else
              if a ≤ 7687272411 then 4606767381 else 1729121667
          else
            if a ≤ 8404220097 then
              if a ≤ 8005915827 then 10371477933 else 7751544503
            else
              if a ≤ 8722863513 then 1108262927 else 6456348977
      else
        if a ≤ 13024549629 then
          if a ≤ 10794045717 then
            if a ≤ 9439811199 then
              6480784009
            else
              if a ≤ 9599132907 then 6166232613 else 7778703323
          else
            if a ≤ 11272010841 then
              if a ≤ 11033028279 then 5021044929 else 4547974351
            else
              if a ≤ 12466923651 then 10643286141 else 13316139779
        else
          if a ≤ 15095731833 then
            if a ≤ 14617766709 then
              if a ≤ 13183871337 then 7282037343 else 11219810299
            else
              if a ≤ 14856749271 then 8138020321 else 23863340527
          else
            if a ≤ 15812679519 then
              if a ≤ 15175392687 then 5628681273 else 1192810089
            else
              if a ≤ 16290644643 then 16436385437 else 18939247473
    else
      if a ≤ 37400770953 then
        if a ≤ 23778764919 then
          if a ≤ 18202505139 then
            if a ≤ 17485557453 then
              6449684947
            else
              if a ≤ 18043183431 then 285262801 else 1317661869
          else
            if a ≤ 19477078803 then
              if a ≤ 18760131117 then 26458034483 else 33020237837
            else
              if a ≤ 23061817233 then 29194960647 else 3324789889
        else
          if a ≤ 28797398721 then
            if a ≤ 25212660291 then
              34023436861
            else
              if a ≤ 27363503349 then 5049404859 else 33648452791
          else
            if a ≤ 33099084837 then
              if a ≤ 32382137151 then 8822644041 else 27938232043
            else
              if a ≤ 33816032523 then 53064823877 else 26740957567
      else
        if a ≤ 84958300791 then
          if a ≤ 44570247813 then
            if a ≤ 39551614011 then
              41777791861
            else
              if a ≤ 43853300127 then 2264953513 else 55821231947
          else
            if a ≤ 72053242443 then
              if a ≤ 45287195499 then 74969990309 else 20425653637
            else
              if a ≤ 78505771617 then 29034568023 else 118566057601
        else
          if a ≤ 138649716387 then
            if a ≤ 130763291841 then
              if a ≤ 117220946661 then 46660476331 else 48597652151
            else
              if a ≤ 136578534183 then 58378790577 else 177670683293
          else
            if a ≤ 154183582917 then
              if a ≤ 142473437379 then 15142564029 else 29039203723
            else
              if a ≤ 162388650879 then 90082019209 else 275371173467
  else
    if a ≤ 450999924921 then
      if a ≤ 294705329373 then
        if a ≤ 226913942619 then
          if a ≤ 207556355097 then
            if a ≤ 175293709227 then
              175920543973
            else
              if a ≤ 200785182507 then 90501082213 else 90109862543
          else
            if a ≤ 214008884271 then
              if a ≤ 212734310607 then 176117940313 else 191231643321
            else
              if a ≤ 216159727329 then 129651294679 else 213741804949
        else
          if a ≤ 247864747221 then
            if a ≤ 235517314851 then
              140605856541
            else
              if a ≤ 246271530141 then 64433087651 else 166088681371
          else
            if a ≤ 259176588489 then
              if a ≤ 254874902373 then 166727873067 else 39442549439
            else
              if a ≤ 274391811603 then 127667542797 else 477691044067
      else
        if a ≤ 392289875523 then
          if a ≤ 318125620449 then
            if a ≤ 306415474911 then
              306696930281
            else
              if a ≤ 315496812267 then 250124097573 else 438055321559
          else
            if a ≤ 376676348139 then
              if a ≤ 351662839983 then 391697125177 else 150802565669
            else
              if a ≤ 388386493677 then 29482602483 else 516525446717
        else
          if a ≤ 410611871943 then
            if a ≤ 406310185827 then
              if a ≤ 397149187617 then 155662662423 else 22892855133
            else
              if a ≤ 409735602549 then 249227174459 else 73040055579
          else
            if a ≤ 415949149161 then
              if a ≤ 411806784753 then 608685542247 else 221425912031
            else
              if a ≤ 427420312137 then 30470369343 else 118516979557
    else
      if a ≤ 760641664419 then
        if a ≤ 602355547521 then
          if a ≤ 491387977899 then
            if a ≤ 462550748751 then
              458587681241
            else
              if a ≤ 487165952637 then 207226880643 else 845918310903
          else
            if a ≤ 525881127681 then
              if a ≤ 506523540159 then 621122715849 else 576897534711
            else
              if a ≤ 531776030877 then 2606324942561 else 797207561591
        else
          if a ≤ 679865558463 then
            if a ≤ 622669065291 then
              525350426501
            else
              if a ≤ 638202931821 then 1129443046771 else 540901286857
          else
            if a ≤ 733716295767 then
              if a ≤ 683529957747 then 125834643053 else 450146143691
            else
              if a ≤ 743594241663 then 81014776457 else 878243506589
      else
        if a ≤ 1002969982287 then
          if a ≤ 884115988119 then
            if a ≤ 854880454701 then
              2016428878097
            else
              if a ≤ 881805823353 then 198873566447 else 1442969654689
          else
            if a ≤ 922193876331 then
              if a ≤ 919246424733 then 1631153227427 else 1523695761061
            else
              if a ≤ 954376861347 then 1380858845853 else 1458054987993
        else
          if a ≤ 1110830778603 then
            if a ≤ 1056820719591 then
              if a ≤ 1016432666613 then 3511007566569 else 1656874476667
            else
              if a ≤ 1097208772569 then 1344438089413 else 1886582428197
          else
            if a ≤ 1545779041443 then
              if a ≤ 1192084849683 then 2038942660877 else 916790753437
            else
              if a ≤ 2052422072883 then 3060957042477 else 1995686117173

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

private def entry (f u v y b c : ℕ) : Bool :=
  let n := fixedN u v y b c
  let w := fixedS u v y b c
  (decide (10^21 ≤ n*f*f^4) || [2,5,6,15,18].all (valid f (n*f) (w*(f+1)))) &&
    (Nat.blt 239 (extra u v y b c*f) ||
      [2,5,6,15,18].all (valid 0 (n*f^2) (w*(f^2+f+1))))

private def checkOne (f : ℕ) : Bool := box.all fun ⟨u,v,y,b,c⟩ => entry f u v y b c

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done0 : PLift (block0.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done1 : PLift (block1.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done2 : PLift (block2.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done3 : PLift (block3.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done4 : PLift (block4.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done5 : PLift (block5.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done6 : PLift (block6.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done7 : PLift (block7.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done8 : PLift (block8.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def done9 : PLift (block9.all checkOne = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 850000 in
private lemma lookup {f u v y b c : ℕ}
    (hu : u < 6) (hv : v < 4) (hy : y < 3) (hb : b < 2) (hc : c < 2)
    (small : extra u v y b c ≤ 239) (mf : f ∈ primes) :
    entry f u v y b c = true := by
  have test := completeBox.down
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq] at test
  have mem := (test u hu v hv y hy b hb c hc).resolve_left (not_lt_of_ge small)
  have h : primes.all checkOne = true := by
    simp only [primes,List.all_append,
      done0.down,done1.down,done2.down,done3.down,done4.down,
      done5.down,done6.down,done7.down,done8.down,done9.down,Bool.and_self]
  have row := List.all_eq_true.mp h _ mf
  unfold checkOne at row
  have result := List.all_eq_true.mp row (u,v,y,b,c) mem
  exact result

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
    (hp : 49 ≤ p) (hf : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (lb : 39830427*49 ≤ a)
    (verify : f < 1000 → a*f^4 < 10^21 → [2,5,6,15,18].all (valid f a w) = true)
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
  have hi : p < 1000 := by
    by_contra! h
    apply not_le_of_gt hb
    exact le_trans (by decide : 10^21 ≤ 39830427*49*1000^4)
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

private lemma exponentLt {p v k b : ℕ} (hp : 0 < p) (lim : b < p^k)
    (pow : p^v ≤ b) : v < k := by
  by_contra! h
  exact not_le_of_gt lim ((Nat.pow_le_pow_right hp h).trans pow)

private lemma checked {f u v y b c : ℕ} (mf : f ∈ primes)
    (small : extra u v y b c ≤ 239) : entry f u v y b c = true := by
  unfold extra at small
  obtain ⟨m1,hc⟩ := smallFactors (by positivity) (by positivity) small
  obtain ⟨m2,hb⟩ := smallFactors (by positivity) (by positivity) m1
  obtain ⟨m3,hy⟩ := smallFactors (by positivity) (by positivity) m2
  obtain ⟨hu,hv⟩ := smallFactors (by positivity) (by positivity) m3
  exact lookup (exponentLt (by decide) (by decide) hu)
    (exponentLt (by decide) (by decide) hv) (exponentLt (by decide) (by decide) hy)
    (exponentLt (by decide) (by decide) hb) (exponentLt (by decide) (by decide) hc) small mf

private lemma ordinary {u v y b c f p q r s : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (small : extra u v y b c ≤ 239)
    (bound : fixedN u v y b c*f*(p*q*r*s) < 10^21)
    (bad : gap (fixedS u v y b c*(f+1)*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*(fixedN u v y b c*f)*(p*q*r*s)) = true) : False := by
  have lower : 39830427 ≤ fixedN u v y b c := by
    unfold fixedN extra
    exact Nat.le_mul_of_pos_right _ (by positivity)
  refine finish pp pq pr ps (by omega) hp hq hr hs (Nat.mul_le_mul lower hf) ?_ bound bad
  intro cut size
  have ok := checked (inPrimes pf hf cut) small
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ok.1.resolve_left (not_le_of_gt size)

private lemma squareCase {u v y b c f p q r s : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : 49 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s)
    (small : extra u v y b c*f ≤ 239)
    (bound : fixedN u v y b c*f^2*(p*q*r*s) < 10^21)
    (bad : gap (fixedS u v y b c*(f^2+f+1)*((p+1)*(q+1)*(r+1)*(s+1)) -
      2*(fixedN u v y b c*f^2)*(p*q*r*s)) = true) : False := by
  have lower : 39830427 ≤ fixedN u v y b c := by
    unfold fixedN extra
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have lb := Nat.mul_le_mul lower (hf.trans (grows pf.pos (by decide : 1 ≤ 2)))
  refine finish (f := 0) pp pq pr ps hp (by omega) hq hr hs lb ?_ bound bad
  intro _ _
  obtain ⟨m1,m2⟩ := smallFactors (by unfold extra; positivity) pf.pos small
  have ok := checked (inPrimes pf hf (by omega)) m1
  simp only [entry,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq] at ok
  exact ok.2.resolve_left (not_lt_of_ge small)

private lemma noSquare {f p q r s u v y b c z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : 49 ≤ p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hz : z ≠ 0)
    (hx : extra u v y b c*f^z*p^i*q^j*r^k*s^l ≤ 239)
    (bound : value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have fp := pf.pos
  have p1 := pp.pos
  have q1 := pq.pos
  have r1 := pr.pos
  have s1 := ps.pos
  have pos : 0 < extra u v y b c := by unfold extra; positivity
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ z)
  rw [show extra u v y b c*f^(1+d)*p^i*q^j*r^k*s^l =
      f*(extra u v y b c*f^d*p^i*q^j*r^k*s^l) by rw [pow_add]; ring] at hx
  have small : extra u v y b c*f^d*p^i*q^j*r^k*s^l ≤ 4 := by
    have h := (Nat.mul_le_mul_right _ hf).trans hx
    omega
  obtain ⟨m1,hl⟩ := smallFactors (by positivity) (by positivity) small
  obtain ⟨m2,hk⟩ := smallFactors (by positivity) (by positivity) m1
  obtain ⟨m3,hj⟩ := smallFactors (by positivity) (by positivity) m2
  obtain ⟨m4,hi⟩ := smallFactors (by positivity) (by positivity) m3
  obtain ⟨-,hd⟩ := smallFactors pos (by positivity) m4
  have ed := vanish (by omega) hd
  have ei := vanish (by omega) hi
  have ej := vanish (by omega) hj
  have ek := vanish (by omega) hk
  have el := vanish (by omega) hl
  rw [ed,ei,ej,ek,el] at hx bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  simp only [Nat.add_zero,show (1:ℕ)+1 = 2 by decide] at bound bad
  have val : value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) 2 1 1 1 1 =
      fixedN u v y b c*f^2*(p*q*r*s) := by
    unfold value fixedN extra
    simp only [pow_add]
    ring
  have sig : total f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) 2 1 1 1 1 =
      fixedS u v y b c*(f^2+f+1)*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total fixedS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (fixedN u v y b c*f^2) (p*q*r*s)] at bad
  exact squareCase pf pp pq pr ps hf hp hq hr hs (by rw [mul_comm]; exact hx) bound bad

set_option maxHeartbeats 850000 in
private lemma closeCase {f p q r s u v y b c z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : f < p) (hq : p < q) (hr : q < r) (hs : r < s)
    (hx : extra u v y b c*f^z*p^i*q^j*r^k*s^l ≤ 239)
    (bound : value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l) -
      2*value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) (1+z) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have ez : z = 0 := by
    by_contra! h
    apply noSquare (u := u) (v := v) (y := y) (b := b) (c := c) (z := z) (i := i) (j := j) (k := k) (l := l)
      pf pp pq pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · exact hx
    · exact bound
    · exact bad
  have ei : i = 0 := by
    by_contra! h
    apply noSquare (u := u) (v := v) (y := y) (b := b) (c := c) (z := i) (i := z) (j := j) (k := k) (l := l)
      pp pf pq pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have ej : j = 0 := by
    by_contra! h
    apply noSquare (u := u) (v := v) (y := y) (b := b) (c := c) (z := j) (i := z) (j := i) (k := k) (l := l)
      pq pf pp pr ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have ek : k = 0 := by
    by_contra! h
    apply noSquare (u := u) (v := v) (y := y) (b := b) (c := c) (z := k) (i := z) (j := i) (k := j) (l := l)
      pr pf pp pq ps (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  have el : l = 0 := by
    by_contra! h
    apply noSquare (u := u) (v := v) (y := y) (b := b) (c := c) (z := l) (i := z) (j := i) (k := j) (l := k)
      ps pf pp pq pr (by omega) (by omega) (by omega) (by omega) (by omega) h
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx
    · simpa only [value,mul_assoc,mul_comm,mul_left_comm] using bound
    · simpa only [value,total,mul_assoc,mul_comm,mul_left_comm] using bad
  rw [ez,ei,ej,ek,el] at hx bound bad
  simp only [Nat.add_zero] at bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  have val : value f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) 1 1 1 1 1 =
      fixedN u v y b c*f*(p*q*r*s) := by
    unfold value fixedN extra
    simp only [pow_add]
    ring
  have sig : total f p q r s (3+u) (1+v) (2+y) (1+b) (1+c) 1 1 1 1 1 =
      fixedS u v y b c*(f+1)*((p+1)*(q+1)*(r+1)*(s+1)) := by
    unfold total fixedS
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig,← Nat.mul_assoc 2 (fixedN u v y b c*f) (p*q*r*s)] at bad
  exact ordinary pf pp pq pr ps hf hp hq hr hs hx bound bad

set_option maxHeartbeats 850000 in
private lemma avoidGap {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y b₀ c₀ z i j k l < 10^21)
    (div : 3063879 ∣ value f p q r s u v y b₀ c₀ z i j k l) :
    gap (total f p q r s u v y b₀ c₀ z i j k l - 2*value f p q r s u v y b₀ c₀ z i j k l) = false := by
  have dn : 7 ∣ value f p q r s u v y b₀ c₀ z i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total f p q r s u v y b₀ c₀ z i j k l - 2*value f p q r s u v y b₀ c₀ z i j k l) = true := by
    simpa using bad
  have gapProof := absent
  simp only [gap,Bool.or_eq_true,beq_iff_eq,or_assoc] at absent
  have d27 : 27 ∣ value f p q r s u v y b₀ c₀ z i j k l := dvd_trans (by decide) div
  obtain ⟨nd,-,tiny⟩ := gapLimits dn d27 absent
  have no13 : ¬ 7 ∣ sigmaPE 13 y := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hlower := lowerPower hy no13
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hlower
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hb₀
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d9,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hx := extras hf hp hq hr hs bound tiny
  exact closeCase pf pp pq pr ps hf (by omega) (by omega) (by omega) (by omega)
    hx bound gapProof

private lemma noFixed {p u v y b₀ c₀ : ℕ} (pp : p.Prime) (hp : 49 ≤ p) :
    ¬ p ∣ 3^u*7^v*13^y*29^b₀*43^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 13) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 29) (e := b₀) pp (by decide) (by omega)))
      (ndvd_pow (p := 43) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v y b₀ c₀ : ℕ) :
    ∑ d ∈ (3^u*7^v*13^y*29^b₀*43^c₀).divisors, d = sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 29 b₀*sigmaPE 43 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p29 : Nat.Prime 29 := by decide
  have p43 : Nat.Prime 43 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^v :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p13 p7 (by decide)))
  have h29 : ¬ 29 ∣ 3^u*7^v*13^y :=
    (ndvd_mul2 p29 (ndvd_mul2 p29 (ndvd_pow (p := 3) (e := u) p29 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p29 p7 (by decide)))
      (ndvd_pow (p := 13) (e := y) p29 p13 (by decide)))
  have h43 : ¬ 43 ∣ 3^u*7^v*13^y*29^b₀ :=
    (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_pow (p := 3) (e := u) p43 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p43 p7 (by decide)))
      (ndvd_pow (p := 13) (e := y) p43 p13 (by decide)))
      (ndvd_pow (p := 29) (e := b₀) p43 p29 (by decide)))
  rw [sig_mul_pow p43 h43,
    sig_mul_pow p29 h29,
    sig_mul_pow p13 h13,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {f p q r s u v y b₀ c₀ z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 49 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y b₀ c₀ z i j k l < 10^21)
    (hw : (value f p q r s u v y b₀ c₀ z i j k l).Weird) : False := by
  have hnf : ¬ f ∣ 3^u*7^v*13^y*29^b₀*43^c₀ :=
    (noFixed pf (by omega))
  have hnp : ¬ p ∣ 3^u*7^v*13^y*29^b₀*43^c₀*f^z :=
    (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^v*13^y*29^b₀*43^c₀*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^v*13^y*29^b₀*43^c₀*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^v*13^y*29^b₀*43^c₀*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value f p q r s u v y b₀ c₀ z i j k l
  let w := total f p q r s u v y b₀ c₀ z i j k l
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hy hb₀ hc₀
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cf,hlower⟩ := firstCap
    (le_trans (by decide : 1500000 ≤ 3063879) hb)
    (by omega : 33 ≤ f) hp hq hr hs hz hi hj hk hl bound
  have fm := extend hpos pf hnf cf hB z
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 3063879 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pf pp pq pr ps hf hp hq hr hs hu hv hy hb₀ hc₀ hz hi hj hk hl bound hd)
    · have cap := limits hf hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FortyThreeAfterTwentyNine

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,v⟩, _ | ⟨⟨a2,y⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨⟨a4,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hb₀⟩, ⟨-, rfl, hc₀⟩⟩ := hx
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hf, -, pf, -, hz,
    hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FortyThreeAfterTwentyNine.value f p q r s u v y b₀ c₀ z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FortyThreeAfterTwentyNine.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FortyThreeAfterTwentyNine.notWeird pf pp pq pr ps hf hp hq hr hs
    hu hv hy hb₀ hc₀ hz hi hj hk hl hN hweird
