import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Four primes from 63 after 3² · 7ᵘ · 19ᵛ · 23ʸ · 29ᶻ · 47ᶜ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). The exponent of 3 is exactly 2,
u ≥ 2, and all other exponents are positive. The estimates work from
49 and are applied here from 63. For the related branch with 7 exactly
once, see @para1lel's sibling contribution in PR #288876.

The proper divisors of 5588793 represent all sums from 46 through
half the number. Residue representatives and digit expansions preserve
this interval through half of n. Only 2, 5, 6, 14, 15 and 18 remain as
possible gaps D = σ(n) − 2n. Since 19 divides σ(7²), we need u ≥ 3.

Set A = 1838712897 and W = σ(A) = 3594240000. Let P be the product
of the four further primes and T the sum of the four products omitting
one prime. Write n = APB. We have W(P+T+1)B ≤ 2APB+22, and
W > 43(2A−W). Hence 43T < P, and arithmetic and geometric means
give P > 172⁴. Now n < 10²¹ gives B ≤ 621.

If a further prime x occurs twice, then B = 7ᵉx with e = 0 or 1.
Write a = A · 7ᵉx² and let Y be the product of the remaining three
primes. Only D = 18 is possible. The even successor terms give
m = 8σ(a) ∣ 2aY + 18. For all pairs (e,x), the kernel checks a
pair (u',l) with m ∣ 2au'+l and 10²¹ l < a (18u' mod m).
Then 18u' ≡ lY mod m contradicts aY < 10²¹.

Otherwise write a = AB, w = σ(a), m = 16w and let Q be the product
of the four successor terms. For the 16 possible fixed exponent
patterns the kernel checks w · 221⁴ ≤ 2a · 220⁴, so the least further
prime p is below 220. Since wQ = 2aP+D and m ∣ 2aP+D, a similar
certificate gives lP ≡ Du' mod m. The remaining progressions are
excluded by 3 ∤ P, 31 ∤ P, p ∣ P and 8(p+1) ∣ Q.

The product and square tests develop our arguments for 271 and
the related case with sixth prime 43. The subset-sum and digit
arguments adapt @sturdy4days' work at https://lefttosolve.com/r/96422
and https://lefttosolve.com/r/96592. The divisor-sum, coprimality,
complement and disjoint-union lemmas adapt @tic-top's 311 case and
its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FourFromFortyNine

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18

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
  [1862931, 798399, 620977, 294147, 266133, 242991, 192717, 114057, 98049,
   88711, 80997, 64239, 42021, 38019, 34713, 32683, 27531, 26999,
   21413, 14007, 12789, 12673, 11571, 10143, 9177, 8379, 6003,
   4959, 4669, 4263, 3933, 3857, 3381, 3059, 2793, 2001,
   1827, 1653, 1449, 1421, 1311, 1197, 1127, 931, 667,
   609, 551, 483, 441, 437, 399, 261, 207, 203,
   171, 161, 147, 133, 87, 69, 63, 57, 49,
   29, 23, 21, 19, 9, 7, 3, 1]

private theorem seedFull : Full 5588793 := by
  have h : ordered 5588793 5588793 seed = true := by decide +kernel
  have hsum : seed.sum = 5081607 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 5588793 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [29, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 5588793 5588793 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 5588793 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 5588793 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 5588793 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 5588793)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y z : ℕ}
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Ready (3^2*7^u*19^v*23^y*29^z) := by
  have r0 : Ready 5588793 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 114057 7 :=
    ofPadTest (ds := [87, 69, 57, 29, 23, 19, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-2)
  have h19 : Pads 294147 19 :=
    ofPadTest (ds := [87, 69, 63, 49, 29, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 242991 23 :=
    ofPadTest (ds := [87, 63, 57, 49, 29, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have h29 : Pads 192717 29 :=
    ofPadTest (ds := [69, 63, 57, 49, 23, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h29 (z-1)
  have hEq : 3^2*7^u*19^v*23^y*29^z =
      5588793*7^(u-2)*19^(v-1)*23^(y-1)*29^(z-1) := by
    nth_rw 1 [show u = 2+(u-2) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [hEq]
  exact r4

private def value (p q r s u v y z c₀ i j k l : ℕ) :=
  3^2*7^u*19^v*23^y*29^z*47^c₀*p^i*q^j*r^k*s^l

private def total (p q r s u v y z c₀ i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 47 c₀*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y z c₀ i j k l : ℕ}
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z c₀ i j k l < total p q r s u v y z c₀ i j k l) :
    10 * (total p q r s u v y z c₀ i j k l - 2 * value p q r s u v y z c₀ i j k l) ≤
      5 * value p q r s u v y z c₀ i j k l := by
  have hr' : 32490563567616 * total p q r s u v y z c₀ i j k l ≤
      72107577873051 * value p q r s u v y z c₀ i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 19) (a := 18) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) y))
      (sigma_bound (p := 29) (a := 28) (by decide) z))
      (sigma_bound (p := 47) (a := 46) (by decide) c₀))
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

private lemma amgmFour (x y z t : ℕ) :
    256*(x*y*z*t) ≤ (x+y+z+t)^4 := by
  have pair (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
    rcases le_total a b with h|h
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
      ring_nf
      omega
  calc
    _ = 16 * (4*(x*y) * (4*(z*t))) := by ring
    _ ≤ 16 * ((x+y)^2 * (z+t)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair x y) (pair z t))
    _ = (4*((x+y)*(z+t)))^2 := by ring
    _ ≤ ((x+y+(z+t))^2)^2 := Nat.pow_le_pow_left (pair (x+y) (z+t)) _
    _ = _ := by ring

/-- A small excess forces a large product of the four remaining primes.
Each summand of T omits one of those primes. -/
private lemma fourBound {A W B p q r s N S : ℕ}
    (hw : 22 < W) (ratio : 86*A < 44*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 172^4 < p*q*r*s := by
  let P := p*q*r*s
  let T := p*q*r+p*q*s+p*r*s+q*r*s
  have cover : P+T+1 ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    unfold P T
    ring_nf
    omega
  have infl : W*(P+T) < 2*A*P := by
    by_contra! he
    have h1 : 2*A*P+W ≤ W*((p+1)*(q+1)*(r+1)*(s+1)) := calc
      _ ≤ W*(P+T)+W := Nat.add_le_add_right he _
      _ = W*(P+T+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cover
    have h2 := (Nat.mul_le_mul_right B h1).trans hs
    rw [Nat.add_mul, show 2*A*P*B = 2*N by rw [hn]; unfold P; ring] at h2
    have h3 : W ≤ W*B := Nat.le_mul_of_pos_right _ hb
    omega
  have z := Nat.mul_le_mul_right P ratio.le
  have ht : 43*T < P := by
    suffices W*(43*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(43*T) = 43*(W*T) by ring]
    rw [show 86*A*P = 43*(2*A*P) by ring,
      show 44*W*P = 44*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*172^4 < P^3*P := calc
    _ = 43^4*(256*P^3) := by ring
    _ ≤ 43^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (43*T)^4 := by rw [mul_pow]
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) < 10^21)
    (small : total p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) ≤
      2*value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)+22) :
    7^d0*19^d1*23^d2*29^d3*47^d4*p^d5*q^d6*r^d7*s^d8 ≤ 621 := by
  let B := 7^d0*19^d1*23^d2*29^d3*47^d4*p^d5*q^d6*r^d7*s^d8
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) =
      1838712897*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 3594240000*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (sigmaPE 3 2))
      (sigLow 7 3 d0))
      (sigLow 19 1 d1))
      (sigLow 23 1 d2))
      (sigLow 29 1 d3))
      (sigLow 47 1 d4))
      (sigLow p 1 d5))
      (sigLow q 1 d6))
      (sigLow r 1 d7))
      (sigLow s 1 d8))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 3594240000)
    (by decide : 86*1838712897 < 44*3594240000) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 1838712897 hlarge.le)
  change B ≤ 621
  omega

private lemma smallFactors {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ b) :
    x ≤ b ∧ y ≤ b :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ x+1 := by
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

private def extra (u v y z c : ℕ) : ℕ := 7^u*19^v*23^y*29^z*47^c

private def fixedN (u v y z c : ℕ) : ℕ :=
  3^2*7^(3+u)*19^(1+v)*23^(1+y)*29^(1+z)*47^(1+c)

private def fixedS (u v y z c : ℕ) : ℕ :=
  sigmaPE 3 2*sigmaPE 7 (3+u)*sigmaPE 19 (1+v)*sigmaPE 23 (1+y)*
    sigmaPE 29 (1+z)*sigmaPE 47 (1+c)

/-- A modular multiplier and its negative remainder. Each row is checked below. -/
private def witness (b d : ℕ) : ℕ × ℕ :=
  match b with
  | 1 => if d%18 == 0 then (524302903,18) else (3194880000,0)
  | 7 => if d%18 == 0 then (19288680529,18) else (22372147200,0)
  | 19 => if d%18 == 0 then (9872869837,18) else (60862464000,0)
  | 23 => if d%126 == 0 then (8563493927,126) else (10516480000,0)
  | 29 => if d%18 == 0 then (87649598307,18) else (92758016000,0)
  | 47 => if d%18 == 0 then (105895369849,18) else (150225920000,0)
  | 49 => if d%342 == 0 then (2821798693,342) else (8242790400,0)
  | 133 => if d%18 == 0 then (393234258571,18) else (426189404160,0)
  | 161 => if d%126 == 0 then (60382312161,126) else (73641651200,0)
  | 203 => if d%18 == 0 then (110082927301,18) else (649538007040,0)
  | 329 => if d%18 == 0 then (999590555007,18) else (1051957004800,0)
  | 343 => if d%522 == 0 then (21855346109,522) else (37803417600,0)
  | 361 => if d%18 == 0 then (47526398623,18) else (1156546560000,0)
  | 437 => if d%126 == 0 then (46446472733,126) else (200338944000,0)
  | 529 => if d%18 == 0 then (340784164807,18) else (1693286400000,0)
  | 551 => if d%18 == 0 then (1739188035953,18) else (1767040204800,0)
  | _ => (0,0)

private def row (a w d u l j : ℕ) : Bool :=
  let m := 16*w
  let P := ((d*u)%m+m*j)/l
  let Q := (2*a*P+d)/w
  P%3 == 0 || P%31 == 0 || (List.range 86).all fun z =>
    let p := 49+2*z
    P%p != 0 || Q%((p+1)*8) != 0

private def valid (a w d u l : ℕ) : Bool :=
  let m := 16*w
  (2*a*u+l)%m == 0 &&
    (decide (10^21*l < a*((d*u)%m)) ||
      (Nat.blt 0 l && (List.range (10^21*l/(a*m)+1)).all (row a w d u l)))

private def ordinaryTest (u v y z c : ℕ) : Bool :=
  let b := extra u v y z c
  let a := fixedN u v y z c
  let w := fixedS u v y z c
  Nat.blt 621 b ||
    (decide (w*221^4 ≤ 2*a*220^4) &&
      [2,5,6,14,15,18].all (fun d => valid a w d (witness b d).1 (witness b d).2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def ordinaryTable : PLift
    ((List.range 4).all (fun u => (List.range 3).all (fun v =>
     (List.range 3).all (fun y => (List.range 2).all (fun z =>
     (List.range 2).all (ordinaryTest u v y z))))) = true) :=
  ⟨by decide +kernel⟩

private lemma ordinaryRow {u v y z c : ℕ}
    (hu : u < 4) (hv : v < 3) (hy : y < 3) (hz : z < 2) (hc : c < 2) :
    ordinaryTest u v y z c = true := by
  have h := ordinaryTable.down
  simp only [List.all_eq_true,List.mem_range] at h
  exact h u hu v hv y hy z hz c hc

private lemma modular {a m d u l P : ℕ} (eq : m ∣ 2*a*P+d)
    (modular : m ∣ 2*a*u+l) : (d*u)%m = (l*P)%m := by
  have h₁ : m ∣ 2*a*u*P+d*u := by
    rw [show 2*a*u*P+d*u = (2*a*P+d)*u by ring]
    exact dvd_mul_of_dvd_left eq _
  have h₂ : m ∣ 2*a*u*P+l*P := by
    rw [← Nat.add_mul]
    exact dvd_mul_of_dvd_left modular _
  exact Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)

private lemma exclude {P Q x a w d u l : ℕ}
    (tab : valid a w d u l = true) (ha : 0 < a) (hw : 0 < w)
    (bound : a*P < 10^21) (eq : w*Q = 2*a*P+d) (even : 16 ∣ Q)
    (lo : 49 ≤ x) (hi : x < 220) (hp : x ∣ P) (hq : (x+1)*8 ∣ Q)
    (n3 : ¬ 3 ∣ P) (n31 : ¬ 31 ∣ P) (odd : 2 ∣ x+1) : False := by
  let m := 16*w
  have e : m ∣ 2*a*P+d := by
    rw [← eq]
    unfold m
    rw [Nat.mul_comm 16]
    exact Nat.mul_dvd_mul (dvd_refl _) even
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Nat.blt_eq] at tab
  obtain ⟨ok,big|⟨hl,all⟩⟩ := tab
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
  rw [Nat.dvd_iff_mod_eq_zero] at n3 n31
  simp only [Bool.or_eq_true, beq_iff_eq] at test
  have idx : (x-49)/2 < 86 := by omega
  have he : 49+2*((x-49)/2) = x := by omega
  have ht := List.all_eq_true.mp (test.resolve_left (by tauto)) _ (List.mem_range.mpr idx)
  rw [he, Nat.mod_eq_zero_of_dvd hp, Nat.mod_eq_zero_of_dvd hq] at ht
  simp at ht

private lemma limitFirst {p q r s a w : ℕ}
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (h : 2*a*(p*q*r*s) < w*((p+1)*(q+1)*(r+1)*(s+1)))
    (cut : w*221^4 ≤ 2*a*220^4) : p < 220 := by
  by_contra! hp
  have f {x : ℕ} (hx : 220 ≤ x) : 220*(x+1) ≤ 221*x := by omega
  have hx : 220^4*((p+1)*(q+1)*(r+1)*(s+1)) ≤ 221^4*(p*q*r*s) := by
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (f hp) (f (by omega : 220 ≤ q)))
      (f (by omega : 220 ≤ r))) (f (by omega : 220 ≤ s))
    convert z using 1 <;> ring
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 220^4))
  calc
    _ = w*(220^4*((p+1)*(q+1)*(r+1)*(s+1))) := by ring
    _ ≤ w*(221^4*(p*q*r*s)) := Nat.mul_le_mul_left _ hx
    _ = w*221^4*(p*q*r*s) := by ring
    _ ≤ 2*a*220^4*(p*q*r*s) := Nat.mul_le_mul_right _ cut
    _ = _ := by ring

private lemma noThirtyOne {x : ℕ} (px : x.Prime) (hx : 31 < x) : ¬ 31 ∣ x := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31) px).mp h
  omega

private lemma noThree {x : ℕ} (px : x.Prime) (hx : 3 < x) : ¬ 3 ∣ x := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) px).mp h
  omega

private lemma gapList {d : ℕ} (h : gap d = true) : d ∈ [2,5,6,14,15,18] ∧ 0 < d := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  constructor
  · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  · omega

private lemma stepBound {x d k : ℕ} (hx : 0 < x) (hk : 621 < x^k)
    (h : x^d ≤ 621) : d < k := by
  by_contra! ge
  exact not_le_of_gt hk ((Nat.pow_le_pow_right hx ge).trans h)

set_option maxHeartbeats 600000 in
private lemma ordinary {p q r s u v y z c : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bx : extra u v y z c ≤ 621)
    (bound : value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) 1 1 1 1 < 10^21)
    (bad : gap (total p q r s (3+u) (1+v) (1+y) (1+z) (1+c) 1 1 1 1 -
      2*value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) 1 1 1 1) = true) : False := by
  have hp3 : 3 < p := by omega
  have hq3 : 3 < q := by omega
  have hr3 : 3 < r := by omega
  have hs3 : 3 < s := by omega
  let P := p*q*r*s
  let Q := (p+1)*(q+1)*(r+1)*(s+1)
  let a := fixedN u v y z c
  let w := fixedS u v y z c
  have ha : 0 < a := by unfold a fixedN; positivity
  have n31 : ¬ 31 ∣ P :=
    ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (ndvd_mul2 (by decide)
      (noThirtyOne pp (by omega)) (noThirtyOne pq (by omega))) (noThirtyOne pr (by omega))) (noThirtyOne ps (by omega))
  have n3 : ¬ 3 ∣ P :=
    ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (ndvd_mul2 (by decide)
      (noThree pp (by omega)) (noThree pq (by omega))) (noThree pr (by omega))) (noThree ps (by omega))
  have intoP : p ∣ P :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl p) _) _) _
  have even : 16 ∣ Q := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (twice pp hp3) (twice pq hq3)) (twice pr hr3)) (twice ps hs3)
  have step : (p+1)*8 ∣ Q := by
    rw [show (p+1)*8 = (p+1)*2*2*2 by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (dvd_refl (p+1)) (twice pq hq3)) (twice pr hr3)) (twice ps hs3)
  have tab : ordinaryTest u v y z c = true := by
    unfold extra at bx
    obtain ⟨lo1,hc⟩ := smallFactors (by positivity) (by positivity) bx
    obtain ⟨lo2,hz⟩ := smallFactors (by positivity) (by positivity) lo1
    obtain ⟨lo3,hy⟩ := smallFactors (by positivity) (by positivity) lo2
    obtain ⟨hu,hv⟩ := smallFactors (by positivity) (by positivity) lo3
    exact ordinaryRow (stepBound (by decide) (by decide) hu)
      (stepBound (by decide) (by decide) hv) (stepBound (by decide) (by decide) hy)
      (stepBound (by decide) (by decide) hz) (stepBound (by decide) (by decide) hc)
  have val : value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) 1 1 1 1 = a*P := by
    unfold value a fixedN P
    ring
  have sig : total p q r s (3+u) (1+v) (1+y) (1+z) (1+c) 1 1 1 1 = w*Q := by
    have s1 (x : ℕ) : sigmaPE x 1 = x+1 := by rw [sigmaPE,sigmaPE,pow_one,Nat.add_comm]
    unfold total w fixedS Q
    rw [s1 p, s1 q, s1 r, s1 s]
    ring
  rw [val] at bound
  rw [sig, val, ← Nat.mul_assoc 2 a P] at bad
  obtain ⟨mem,pos⟩ := gapList bad
  have ab : 2*a*P < w*Q := by omega
  have hw : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega, Nat.zero_mul] at ab
    omega
  simp only [ordinaryTest, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at tab
  obtain ⟨cut,all⟩ := tab.resolve_left (not_lt_of_ge bx)
  have hi := limitFirst hq hr hs ab cut
  have cert := List.all_eq_true.mp all _ mem
  exact exclude cert ha hw bound (Nat.add_sub_of_le ab.le).symm even hp hi intoP step n3 n31 (twice pp hp3)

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

private def witnesses : List (List (ℕ × ℕ)) :=
  [[(206069760000,0), (1630027776,0), (201809920000,0), (21173760000,0),
    (653352960000,0), (395499520000,0), (196868505600,0), (79697280000,0),
    (1760911360000,0), (195287040000,0), (3295316035663,18), (696217600,0),
    (3490552074943,18), (1560299520000,0), (2147491840000,0), (85410000,0),
    (3013017600,0), (588789760000,0), (148561920000,0), (24660480000,0),
    (2572410880000,0), (79408742400,0), (7937746644583,18), (6248320000,0),
    (2388720566407,18), (316692480000,0), (4857069568,0), (584363520000,0),
    (5008974336607,18), (63109120000,0), (206069760000,0), (1617657600,0)],
   [(505323520000,0), (2718443520000,0), (586260480000,0), (237652480000,0),
    (467155353600,0), (426915840000,0), (214589440000,0), (27930240000,0),
    (555151506343,18), (43615436800,0), (1028874240000,0), (854330880000,0),
    (665067520000,0), (3566684160000,0), (83258572800,0), (4842760000,0),
    (8614912312567,18), (3874990080000,0), (5272084480000,0), (230510592,0),
    (15351411292303,18), (10516480000,0), (8998336956967,18), (20968320000,0),
    (237081395200,0), (238417920000,0), (2637373440000,0), (391805440000,0),
    (2736414720000,0), (195063398400,0), (6620323840000,0), (78979680000,0)],
   [(8025875128087,18), (249333760000,0), (852457881600,0), (27655680000,0),
    (565534720000,0), (5608212480000,0), (18190650345223,18), (4832588800,0),
    (177315840000,0), (5993195520000,0), (1160273920000,0), (1547619840000,0),
    (2118844416,0), (2130319360000,0), (2632252830007,18), (32857500,0),
    (8930222080000,0), (2989670400,0), (12374459196223,18), (584296960000,0),
    (15441075147727,18), (7224821760000,0), (55867801600,0), (465079680000,0),
    (4314685440000,0), (2553640960000,0), (18713029220143,18), (4149350400,0),
    (10661847040000,0), (1158543360000,0), (2530467840000,0), (326560000,0)],
   [(1352776089600,0), (8571463680000,0), (11585167360000,0), (2201771520000,0),
    (5100625920000,0), (4824481792,0), (5238005760000,0), (580494720000,0),
    (12546826240000,0), (9533122560000,0), (1545107865600,0), (8957440000,0),
    (38704581035647,18), (1433303040000,0), (712990720000,0), (1607486400,0),
    (21421974612343,18), (3515299840000,0), (321085440000,0), (2701770240000,0),
    (11906252800,0), (11071457280000,0), (20349827529127,18), (236229760000,0),
    (3530465280000,0), (66341683200,0), (15661834240000,0), (424419840000,0),
    (11500257624607,18), (4053637120000,0), (78724399104,0), (194394720000,0)],
   [(342384640000,0), (669726720000,0), (7353016320000,0), (43371827200,0),
    (23472406165423,18), (53852160000,0), (17930199040000,0), (121380480000,0),
    (2198780313600,0), (661473280000,0), (13205553777487,18), (3547614720000,0),
    (19121889280000,0), (579726950400,0), (8368988160000,0), (4817410000,0),
    (8544706560000,0), (15108188160000,0), (62621286400,0), (3855121920000,0),
    (3279544320000,0), (749332480000,0), (33615288864103,18), (229352448,0),
    (1137909760000,0), (16376555520000,0), (4177512149167,18), (1391802880000,0),
    (385494220800,0), (17029908480000,0), (3275284480000,0), (20867040000,0)],
   [(63759886831063,18), (235947212800,0), (5073727648543,18), (644067840000,0),
    (24272035840000,0), (374999040000,0), (2967468441600,0), (20525440000,0),
    (56669984783527,18), (19066644480000,0), (3665059840000,0), (10219622400,0),
    (861265920000,0), (6590371840000,0), (36630708121207,18), (78625560000,0),
    (43323424768,0), (418129920000,0), (44956661671807,18), (248235520000,0),
    (4814399018383,18), (848735846400,0), (28537200640000,0), (1349262720000,0),
    (12442460160000,0), (563107840000,0), (26645299200,0), (5584350720000,0),
    (30035599360000,0), (22716794880000,0), (4822671360000,0), (687481600,0)],
   [(53915297699863,18), (3355023360000,0), (31572336640000,0), (5968535040000,0),
    (3851172249600,0), (8088770560000,0), (1075322880000,0), (1541354880000,0),
    (4735344640000,0), (40096382976,0), (52017768733903,18), (2121832960000,0),
    (99928510472767,18), (194488320000,0), (1390433075200,0), (229100625,0),
    (93370382011447,18), (468183040000,0), (72216529292863,18), (20846899200,0),
    (5201797120000,0), (27518699520000,0), (2263572480000,0), (582075520000,0),
    (4504205721600,0), (28363745280000,0), (38102671360000,0), (1028252160000,0),
    (58312503302623,18), (55660134400,0), (31595651855383,18), (463363680000,0)],
   [(161259520000,0), (30092175360000,0), (3959095296,0), (2544355840000,0),
    (924917760000,0), (30975559680000,0), (41597870080000,0), (78555110400,0),
    (37878540438823,18), (1517701120000,0), (64250009264527,18), (1154449920000,0),
    (1736119091200,0), (2521589760000,0), (84555019127287,18), (43281160000,0),
    (19126149120000,0), (1348095590400,0), (6463774720000,0), (449579520000,0),
    (123985605932047,18), (11545630720000,0), (5579602329600,0), (16498560000,0),
    (47128207360000,0), (5083453440000,0), (11022458880000,0), (4808347648,0),
    (34644703971103,18), (36544235520000,0), (7006904320000,0), (578579040000,0)],
   [(851946700800,0), (12505692160000,0), (119324943786847,18), (9502072320000,0),
    (51006791680000,0), (220015411200,0), (8158126080000,0), (1275520000,0),
    (119279414448487,18), (39501096960000,0), (111586508800,0), (10001272320000,0),
    (23004733440000,0), (13504092160000,0), (23295467520000,0), (1602447600,0),
    (55038730240000,0), (41536235520000,0), (141389429609407,18), (10216960000,0),
    (20830814208,0), (6081853440000,0), (57112207360000,0), (2693508480000,0),
    (82948616462983,18), (30612275200,0), (25078210560000,0), (11038010880000,0),
    (8460574720000,0), (2351831040000,0), (7192377753600,0), (235524640000,0)],
   [(152225272489687,18), (502855680000,0), (61374177280000,0), (66145996800,0),
    (185909572961263,18), (15615907840000,0), (173168336696647,18), (2962277760000,0),
    (363215257600,0), (47948359680000,0), (27557437440000,0), (4041955840000,0),
    (10269941760000,0), (78498840576,0), (5060730880000,0), (27691560000,0),
    (10506362880000,0), (2389903360000,0), (8075442585600,0), (12688965120000,0),
    (68054671360000,0), (51326945280000,0), (29493534720000,0), (43251020800,0),
    (608624640000,0), (52478699520000,0), (70358179840000,0), (1020372480000,0),
    (8536144281600,0), (2554439680000,0), (31717592976727,18), (6371040000,0)],
   [(72700026880000,0), (2192821862400,0), (158317404610783,18), (243043840000,0),
    (4547911680000,0), (56010639360000,0), (17161191424,0), (3538154880000,0),
    (17511260160000,0), (19071170560000,0), (172264344952783,18), (82599628800,0),
    (77498736640000,0), (8347023360000,0), (154173576060727,18), (4804832500,0),
    (9495886233600,0), (59657594880000,0), (601169920000,0), (15069150720000,0),
    (34621317120000,0), (62460313600,0), (12886548480000,0), (3845262720000,0),
    (82450800640000,0), (8878970880000,0), (9994926489600,0), (747435520000,0),
    (37022322015967,18), (63419566080000,0), (84984340480000,0), (1601443584,0)],
   [(36787445760000,0), (21566371840000,0), (2858065920000,0), (16335920640000,0),
    (3502248755200,0), (3473233920000,0), (94612641512647,18), (198340480000,0),
    (43597024628263,18), (2891366400,0), (90166435840000,0), (16988474880000,0),
    (111253509058687,18), (22871480320000,0), (1575906508800,0), (20816760000,0),
    (13259284480000,0), (69945108480000,0), (275581062785023,18), (235384115200,0),
    (209355276275983,18), (1454868480000,0), (95501885440000,0), (642545280000,0),
    (24355209216,0), (24214927360000,0), (40453671335407,18), (18331921920000,0),
    (56811520000,0), (2960551526400,0), (42490306560000,0), (389078560000,0)],
   [(38075566546327,18), (75395573760000,0), (4039627571200,0), (2717544960000,0),
    (182670234669487,18), (3656673280000,0), (166077561207943,18), (193730534400,0),
    (103792599040000,0), (6015191040000,0), (44886466560000,0), (346078720000,0),
    (1811688652800,0), (79617607680000,0), (106632847360000,0), (4128930000,0),
    (83391045618103,18), (6175277056,0), (306078287232703,18), (2920419840000,0),
    (109511434240000,0), (82496194560000,0), (1019810611200,0), (1733829760000,0),
    (47765053440000,0), (83954657280000,0), (2294456320000,0), (846886809600,0),
    (304390900744543,18), (28475299840000,0), (18062254080000,0), (192335520000,0)],
   [(4615344947200,0), (12415703040000,0), (18375352320000,0), (561902080000,0),
    (5978801475823,18), (3536268902400,0), (2415861760000,0), (5572494720000,0),
    (51164405760000,0), (29972101120000,0), (577892450304,0), (22668971520000,0),
    (121409167360000,0), (13062666240000,0), (216112498187383,18), (686046400,0),
    (28488867840000,0), (4893358080000,0), (124479447040000,0), (23436541440000,0),
    (2151623884800,0), (1658275840000,0), (54234685440000,0), (5956279680000,0),
    (127588065280000,0), (3843296870400,0), (317885819690863,18), (1153185280000,0),
    (378374465740447,18), (1073141760000,0), (5229400883200,0), (1538241120000,0)],
   [(23321451743767,18), (33080719360000,0), (56937553920000,0), (40016031744,0),
    (1006919680000,0), (100841195520000,0), (63454308725767,18), (2117614720000,0),
    (859358822400,0), (14636144640000,0), (10549534720000,0), (526855680000,0),
    (52640834636863,18), (1387701452800,0), (285179466290743,18), (6402264375,0),
    (20057989120000,0), (105714984960000,0), (2425744588800,0), (8878205440000,0),
    (200949600094927,18), (107365140480000,0), (143706234880000,0), (22348800,0),
    (189424596581383,18), (5191813120000,0), (431916638965807,18), (1445583360000,0),
    (235271815168,0), (110703790080000,0), (63499837440000,0), (580971040000,0)],
   [(63982264320000,0), (4495691366400,0), (150421872640000,0), (28310330880000,0),
    (34974474240000,0), (5433026560000,0), (18323339673600,0), (1026330240000,0),
    (153837199360000,0), (115807610880000,0), (24471183360000,0), (388898099200,0),
    (66915164160000,0), (117534443520000,0), (1182638080000,0), (462510360000,0),
    (19014072729600,0), (3058309120000,0), (473135537255167,18), (4291023360000,0),
    (160782868480000,0), (27663187968,0), (67189562472103,18), (2539738240000,0),
    (225930771639367,18), (122791618560000,0), (938932633600,0), (30919749120000,0),
    (10132561920000,0), (2185431040000,0), (38466478080000,0), (78414585600,0)],
   [(167881891840000,0), (950077440000,0), (191804608731487,18), (1515005440000,0),
    (20433877401600,0), (128163809280000,0), (171488911360000,0), (8066897280000,0),
    (10573455360000,0), (1733067980800,0), (74534952960000,0), (2517173760000,0),
    (175134269440000,0), (131809167360000,0), (846517960704,0), (6172270000,0),
    (28039864320000,0), (19093002240000,0), (178817966080000,0), (1345767321600,0),
    (28429639680000,0), (45168547840000,0), (77697884160000,0), (8527359360000,0),
    (80237363200,0), (137373050880000,0), (125211604576687,18), (11525962240000,0),
    (330666007029343,18), (795732787200,0), (186300375040000,0), (312942240000,0)],
   [(445197718034647,18), (47048734720000,0), (22659430809600,0), (1869703680000,0),
    (27157012480000,0), (11003996160000,0), (82017361920000,0), (252648448,0),
    (430911215419303,18), (144970475520000,0), (193936138240000,0), (5211947520000,0),
    (23426840985600,0), (999331840000,0), (41317017744247,18), (577625880000,0),
    (197811527680000,0), (5953834598400,0), (6564126720000,0), (12485224960000,0),
    (85892751360000,0), (150802728960000,0), (424684748800,0), (9486622080000,0),
    (525651272598727,18), (1039267840000,0), (32266690560000,0), (219659980800,0),
    (205677322240000,0), (1443003494400,0), (285356737536,0), (1413173964800,0)],
   [(148269254400,0), (4575104102400,0), (2769485388800,0), (1378571710464,0),
    (558080203200,0), (12330781798400,0), (1367497497600,0), (11424235500409,18),
    (4875263744,0), (34542973229449,18), (10925997388800,0), (15037811609600,0),
    (598083525,0), (21098655744,0), (4123000294400,0), (1040304844800,0),
    (172685011200,0), (18013307187200,0), (556059718656,0), (6769684203169,18),
    (43753860800,0), (23666437680001,18), (2217639091200,0), (850290741248,0),
    (4092005548800,0), (39393584903401,18), (441921612800,0), (1443003494400,0),
    (11327647344,0), (3538527948800,0), (19035900748800,0), (4105289011200,0)],
   [(1664161491200,0), (3271255363584,0), (2989478169600,0), (1502662553600,0),
    (195581505600,0)]]

private def squareA (z : ℕ) := 1838712897*7^z

private def squareW (z : ℕ) := 8985600*sigmaPE 7 (3+z)

private def checkSquare (z x : ℕ) : Bool :=
  let a := squareA z*x*x
  let m := 8*squareW z*(x*x+x+1)
  let j := 573*z+(x-49)
  let chunk := witnesses[j/32]?.getD []
  let pair := chunk[j%32]?.getD (0,0)
  (2*a*pair.1+pair.2)%m == 0 && decide (10^21*pair.2 < a*((18*pair.1)%m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def squareTest : PLift
    ((List.range 2).all (fun z => (List.range 622).all (fun x =>
      Nat.blt x 49 || Nat.blt 621 (7^z*x) || checkSquare z x)) = true) :=
  ⟨by decide +kernel⟩

private lemma excludeSquare {x z P : ℕ} (hz : z < 2) (lo : 49 ≤ x) (hi : 7^z*x ≤ 621)
    (bound : squareA z*x*x*P < 10^21)
    (eq : 8*squareW z*(x*x+x+1) ∣ 2*(squareA z*x*x)*P+18) : False := by
  have he : x ≤ 621 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 7^z)).trans hi
  have t := List.all_eq_true.mp squareTest.down z (List.mem_range.mpr hz)
  have h := List.all_eq_true.mp t x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, checkSquare, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left (by omega)
  exact impossible bound eq (Nat.dvd_of_mod_eq_zero h₁) h₂

private lemma cutoff {d : ℕ} (h : gap d = true) : d ≤ 18 ∧ ¬ 19 ∣ d := by
  simp only [gap,Bool.or_eq_true,beq_iff_eq] at h
  constructor <;> omega

private lemma exponentSeven {e : ℕ} (h : 2 ≤ e) (nd : ¬ 19 ∣ sigmaPE 7 e) : 3 ≤ e := by
  by_contra! h₀
  apply nd
  rw [show e = 2 by omega]
  decide

private lemma noNineteen {S N : ℕ} (hd : 19 ∣ N) (bad : gap (S-2*N) = true) :
    (¬ 19 ∣ S) ∧ S ≤ 2*N+22 := by
  obtain ⟨hi,no⟩ := cutoff bad
  constructor <;> omega

private lemma forceEighteen {S N : ℕ} (hn : 18 ∣ 2*N) (hs : 18 ∣ S)
    (bad : gap (S-2*N) = true) : S = 2*N+18 := by
  simp only [gap,Bool.or_eq_true,beq_iff_eq] at bad
  omega

private lemma finalSquare {p q r s u : ℕ}
    (hu : u < 2) (hp : 49 ≤ p) (hi : 7^u*p ≤ 621)
    (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (bound : value p q r s (3+u) 1 1 1 1 2 1 1 1 < 10^21)
    (bad : gap (total p q r s (3+u) 1 1 1 1 2 1 1 1 -
      2*value p q r s (3+u) 1 1 1 1 2 1 1 1) = true) : False := by
  let P := q*r*s
  let Q := (q+1)*(r+1)*(s+1)
  have val : value p q r s (3+u) 1 1 1 1 2 1 1 1 = squareA u*p*p*P := by
    unfold value P squareA
    rw [pow_add]
    ring
  have sig : total p q r s (3+u) 1 1 1 1 2 1 1 1 = squareW u*(p*p+p+1)*Q := by
    unfold total Q squareW
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig] at bad
  have eq := forceEighteen (N := squareA u*p*p*P) (S := squareW u*(p*p+p+1)*Q)
    (by rw [show 2*(squareA u*p*p*P) = (2*squareA u)*(p*p*P) by ring]
        exact dvd_mul_of_dvd_left (by interval_cases u <;> decide : 18 ∣ 2*squareA u) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by interval_cases u <;> decide : 18 ∣ squareW u) _) _) bad
  have even : 8 ∣ Q :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice pq hq) (twice pr hr)) (twice ps hs)
  apply excludeSquare hu hp hi bound
  rw [Nat.mul_assoc 2, ← eq, Nat.mul_assoc 8, Nat.mul_comm 8]
  exact Nat.mul_dvd_mul (dvd_refl _) even

private lemma smallRemainder {p t : ℕ} (h : 49 ≤ p) (ht : p*t ≤ 621) : t ≤ 12 := by
  have := (Nat.mul_le_mul_right t h).trans ht
  omega

private lemma vanish {p d : ℕ} (hp : 12 < p) (he : p^d ≤ 12) : d = 0 := by
  by_contra! h
  have := grows (by omega : 0 < p) (by omega : 1 ≤ d)
  omega

private lemma noSquareFirst {p q r s u v y z c i j k l : ℕ}
    (hp : 49 ≤ p) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : 12 < q) (hr : 12 < r) (hs : 12 < s)
    (hi : i ≠ 0)
    (hx : 7^u*19^v*23^y*29^z*47^c*p^i*q^j*r^k*s^l ≤ 621)
    (bound : value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l) -
      2*value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have ppos : 0 < p := by omega
  have qpos := pq.pos
  have rpos := pr.pos
  have spos := ps.pos
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ i)
  rw [show 7^u*19^v*23^y*29^z*47^c*p^(1+e)*q^j*r^k*s^l =
    p*(7^u*19^v*23^y*29^z*47^c*p^e*q^j*r^k*s^l) by rw [pow_add]; ring] at hx
  have upper : 7^u*p ≤ 621 := by
    rw [show p*(7^u*19^v*23^y*29^z*47^c*p^e*q^j*r^k*s^l) =
      (7^u*p)*(19^v*23^y*29^z*47^c*p^e*q^j*r^k*s^l) by ring] at hx
    exact (smallFactors (by positivity) (by positivity) hx).1
  have a0 := smallRemainder hp hx
  obtain ⟨a1,b1⟩ := smallFactors (by positivity) (by positivity) a0
  obtain ⟨a2,b2⟩ := smallFactors (by positivity) (by positivity) a1
  obtain ⟨a3,b3⟩ := smallFactors (by positivity) (by positivity) a2
  obtain ⟨a4,b4⟩ := smallFactors (by positivity) (by positivity) a3
  obtain ⟨a5,b5⟩ := smallFactors (by positivity) (by positivity) a4
  obtain ⟨a6,b6⟩ := smallFactors (by positivity) (by positivity) a5
  obtain ⟨a7,b7⟩ := smallFactors (by positivity) (by positivity) a6
  obtain ⟨a8,b8⟩ := smallFactors (by positivity) (by positivity) a7
  have el := vanish hs b1
  have ek := vanish hr b2
  have ej := vanish hq b3
  have ee := vanish (by omega) b4
  have ec := vanish (by decide) b5
  have ez := vanish (by decide) b6
  have ey := vanish (by decide) b7
  have ev := vanish (by decide) b8
  have hu : u < 2 := by
    by_contra! he'
    have := Nat.pow_le_pow_right (by decide : 0 < 7) he'
    omega
  rw [ev,ey,ez,ec,ee,ej,ek,el] at bound bad
  simp only [Nat.add_zero, show (1:ℕ)+1 = 2 by decide] at bound bad
  exact finalSquare hu hp upper pq pr ps (by omega) (by omega) (by omega) bound bad

set_option maxHeartbeats 750000 in
private lemma avoidGap {p q r s u v y z c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z c₀ i j k l < 10^21)
    (div : 5588793 ∣ value p q r s u v y z c₀ i j k l) :
    gap (total p q r s u v y z c₀ i j k l - 2*value p q r s u v y z c₀ i j k l) = false := by
  have dn : 19 ∣ value p q r s u v y z c₀ i j k l := dvd_trans (by decide) div
  by_contra! h
  have bad : gap (total p q r s u v y z c₀ i j k l - 2*value p q r s u v y z c₀ i j k l) = true := by
    simpa using h
  obtain ⟨nd,tiny⟩ := noNineteen dn bad
  have no7 : ¬ 19 ∣ sigmaPE 7 u := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have lower := exponentSeven hu no7
  have leastp : 12 < p := by omega
  have leastq : 12 < q := by omega
  have leastr : 12 < r := by omega
  have leasts : 12 < s := by omega
  obtain ⟨d0,rfl⟩ := Nat.exists_eq_add_of_le lower
  obtain ⟨d1,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨d2,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨d3,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨d4,rfl⟩ := Nat.exists_eq_add_of_le hc₀
  obtain ⟨d5,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨d6,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨d7,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d8,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hx := extras hp hq hr hs bound tiny
  have ed5 : d5 = 0 := by
    by_contra! h'
    apply noSquareFirst (p := p) (u := d0) (v := d1) (y := d2) (z := d3) (c := d4)
      (j := d6) (k := d7) (l := d8) (by omega) pq pr ps leastq leastr leasts h'
    · exact hx
    · exact bound
    · exact bad
  have ed6 : d6 = 0 := by
    by_contra! h'
    apply noSquareFirst (p := q) (u := d0) (v := d1) (y := d2) (z := d3) (c := d4)
      (j := d5) (k := d7) (l := d8) (by omega) pp pr ps leastp leastr leasts h'
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad
  have ed7 : d7 = 0 := by
    by_contra! h'
    apply noSquareFirst (p := r) (u := d0) (v := d1) (y := d2) (z := d3) (c := d4)
      (j := d5) (k := d6) (l := d8) (by omega) pp pq ps leastp leastq leasts h'
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad
  have ed8 : d8 = 0 := by
    by_contra! h'
    apply noSquareFirst (p := s) (u := d0) (v := d1) (y := d2) (z := d3) (c := d4)
      (j := d5) (k := d6) (l := d7) (by omega) pp pq pr leastp leastq leastr h'
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hx
    · simpa only [value, mul_assoc, mul_comm, mul_left_comm] using bound
    · simpa only [value, total, mul_assoc, mul_comm, mul_left_comm] using bad
  rw [ed5,ed6,ed7,ed8] at bound bad hx
  simp only [Nat.add_zero] at bound bad
  simp only [pow_zero,Nat.mul_one] at hx
  exact ordinary pp pq pr ps hp hq hr hs hx bound bad

private lemma noFixed {p u v y z c₀ : ℕ} (pp : p.Prime) (hp : 49 ≤ p) :
    ¬ p ∣ 3^2*7^u*19^v*23^y*29^z*47^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 19) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 29) (e := z) pp (by decide) (by omega)))
      (ndvd_pow (p := 47) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v y z c₀ : ℕ) :
    ∑ d ∈ (3^2*7^u*19^v*23^y*29^z*47^c₀).divisors, d = sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 47 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have p47 : Nat.Prime 47 := by decide
  have h7 : ¬ 7 ∣ 3^2 :=
    (ndvd_pow (p := 3) (e := 2) p7 p3 (by decide))
  have h19 : ¬ 19 ∣ 3^2*7^u :=
    (ndvd_mul2 p19 (ndvd_pow (p := 3) (e := 2) p19 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p19 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^2*7^u*19^v :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := 2) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p23 p7 (by decide)))
      (ndvd_pow (p := 19) (e := v) p23 p19 (by decide)))
  have h29 : ¬ 29 ∣ 3^2*7^u*19^v*23^y :=
    (ndvd_mul2 p29 (ndvd_mul2 p29 (ndvd_mul2 p29 (ndvd_pow (p := 3) (e := 2) p29 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p29 p7 (by decide)))
      (ndvd_pow (p := 19) (e := v) p29 p19 (by decide)))
      (ndvd_pow (p := 23) (e := y) p29 p23 (by decide)))
  have h47 : ¬ 47 ∣ 3^2*7^u*19^v*23^y*29^z :=
    (ndvd_mul2 p47 (ndvd_mul2 p47 (ndvd_mul2 p47 (ndvd_mul2 p47 (ndvd_pow (p := 3) (e := 2) p47 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p47 p7 (by decide)))
      (ndvd_pow (p := 19) (e := v) p47 p19 (by decide)))
      (ndvd_pow (p := 23) (e := y) p47 p23 (by decide)))
      (ndvd_pow (p := 29) (e := z) p47 p29 (by decide)))
  rw [sig_mul_pow p47 h47,
    sig_mul_pow p29 h29,
    sig_mul_pow p23 h23,
    sig_mul_pow p19 h19,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]

set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y z c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z c₀ i j k l < 10^21)
    (hw : (value p q r s u v y z c₀ i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^2*7^u*19^v*23^y*29^z*47^c₀ :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^2*7^u*19^v*23^y*29^z*47^c₀*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*7^u*19^v*23^y*29^z*47^c₀*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*7^u*19^v*23^y*29^z*47^c₀*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value p q r s u v y z c₀ i j k l
  let w := total p q r s u v y z c₀ i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq,
      sig_mul_pow pp hnp, sigBase]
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hy hz
  have hb := Nat.le_of_dvd hpos hbase
  have pm : Nat.Prime 47 := by norm_num
  have hnm : ¬ 47 ∣ 3^2*7^u*19^v*23^y*29^z :=
    (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow (p := 3) (e := 2) pm (by decide) (by decide))
      (ndvd_pow (p := 7) (e := u) pm (by decide) (by decide)))
      (ndvd_pow (p := 19) (e := v) pm (by decide) (by decide)))
      (ndvd_pow (p := 23) (e := y) pm (by decide) (by decide)))
      (ndvd_pow (p := 29) (e := z) pm (by decide) (by decide)))
  have fm := extend hpos pm hnm (by omega) hB c₀
  have hlower : 25000000 ≤ 3^2*7^u*19^v*23^y*29^z*47^c₀ :=
    le_trans (by decide : 25000000 ≤ 5588793*47) (Nat.mul_le_mul hb (grows pm.pos hc₀))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 5588793 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pp pq pr ps hp hq hr hs hu hv hy hz hc₀ hi hj hk hl bound hd)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FourFromFortyNine

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,y⟩, _ | ⟨⟨a4,z⟩, _ | ⟨⟨a5,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hz⟩, ⟨-, rfl, hc₀⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FourFromFortyNine.value p q r s u v y z c₀ i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourFromFortyNine.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourFromFortyNine.notWeird pp pq pr ps (by omega) hq hr hs
    hu hv hy hz hc₀ hi hj hk hl hN hweird
