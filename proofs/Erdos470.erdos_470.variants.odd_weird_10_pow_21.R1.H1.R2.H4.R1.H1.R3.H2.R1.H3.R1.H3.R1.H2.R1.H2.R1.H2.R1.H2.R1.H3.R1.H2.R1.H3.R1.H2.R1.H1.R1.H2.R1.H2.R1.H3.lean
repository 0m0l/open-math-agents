import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Four primes from 73 after 3² · 7ᵘ · 19ᵛ · 23ʸ · 29ᶻ · 43ᶜ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). Here u ≥ 2, the exponent of 3 is
exactly 2, and all other exponents are positive.

The proper divisors of 5588793 represent all sums from 46 through
half the number. Residue representatives and digit expansions preserve
this interval through half of n. Only 2, 5, 6, 14, 15 and 18 remain as
possible gaps D = σ(n) − 2n. Since 19 divides σ(7²), we need u ≥ 3.

Set A = 1682226693 and W = σ(A) = 3294720000. Let P be the product
of the four further primes and T the sum of the four products omitting
one prime. Write n = APB. We have W(P+T+1)B ≤ 2APB+22, and
W > 47(2A−W). Hence 47T < P, and arithmetic and geometric means
give P > 188⁴. Now n < 10²¹ gives B ≤ 475.

If a further prime x occurs twice, then 73 ≤ x ≤ 475. The bound
rules out any other extra factor. Write a = Ax² and let Y be the
product of the remaining three primes. Only D = 18 is possible.
Their three even successor terms give m = 8W(x²+x+1) ∣ 2aY+18.
For each x, kernel reduction checks a pair (u',l) with
  m ∣ 2au'+l,    10²¹ l < a (18u' mod m).
Then 18u' ≡ lY mod m contradicts aY < 10²¹.

Otherwise write a = AB, w = σ(a), m = 16w and let Q be the product
of the four successor terms. For the 14 possible fixed exponent
patterns the kernel checks w · 251⁴ ≤ 2a · 250⁴, so the least further
prime p is below 250. Since wQ = 2aP+D and m ∣ 2aP+D, a similar
certificate gives lP ≡ Du' mod m. Any remaining progression is
excluded by 3 ∤ P, p ∣ P and 8(p+1) ∣ Q.

The product and square tests develop our earlier arguments for 271
and the pair 43, 67 after 3ᵘ · 7 · 13ᵛ · 23ᵇ. The subset-sum and digit
arguments adapt @sturdy4days' work at https://lefttosolve.com/r/96422
and https://lefttosolve.com/r/96592. The divisor-sum, coprimality,
complement and disjoint-union lemmas adapt @tic-top's 311 case and
its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FourFromSeventyThree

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
  3^2*7^u*19^v*23^y*29^z*43^c₀*p^i*q^j*r^k*s^l

private def total (p q r s u v y z c₀ i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 43 c₀*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y z c₀ i j k l : ℕ}
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z c₀ i j k l < total p q r s u v y z c₀ i j k l) :
    10 * (total p q r s u v y z c₀ i j k l - 2 * value p q r s u v y z c₀ i j k l) ≤
      5 * value p q r s u v y z c₀ i j k l := by
  have hr' : 150180566925312 * total p q r s u v y z c₀ i j k l ≤
      324981490098279 * value p q r s u v y z c₀ i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 19) (a := 18) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) y))
      (sigma_bound (p := 29) (a := 28) (by decide) z))
      (sigma_bound (p := 43) (a := 42) (by decide) c₀))
      (sigma_bound (p := p) (a := 72) (by omega) i))
      (sigma_bound (p := q) (a := 72) (by omega) j))
      (sigma_bound (p := r) (a := 72) (by omega) k))
      (sigma_bound (p := s) (a := 72) (by omega) l))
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
    (hw : 22 < W) (ratio : 94*A < 48*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 188^4 < p*q*r*s := by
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
  have ht : 47*T < P := by
    suffices W*(47*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(47*T) = 47*(W*T) by ring]
    rw [show 94*A*P = 47*(2*A*P) by ring,
      show 48*W*P = 48*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*188^4 < P^3*P := calc
    _ = 47^4*(256*P^3) := by ring
    _ ≤ 47^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (47*T)^4 := by rw [mul_pow]
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

set_option maxHeartbeats 750000 in
private lemma extras {p q r s d0 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) < 10^21)
    (small : total p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) ≤
      2*value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8)+22) :
    7^d0*19^d1*23^d2*29^d3*43^d4*p^d5*q^d6*r^d7*s^d8 ≤ 475 := by
  let B := 7^d0*19^d1*23^d2*29^d3*43^d4*p^d5*q^d6*r^d7*s^d8
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) =
      1682226693*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 3294720000*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (3+d0) (1+d1) (1+d2) (1+d3) (1+d4) (1+d5) (1+d6) (1+d7) (1+d8) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (sigmaPE 3 2))
      (sigLow 7 3 d0))
      (sigLow 19 1 d1))
      (sigLow 23 1 d2))
      (sigLow 29 1 d3))
      (sigLow 43 1 d4))
      (sigLow p 1 d5))
      (sigLow q 1 d6))
      (sigLow r 1 d7))
      (sigLow s 1 d8))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 3294720000)
    (by decide : 94*1682226693 < 48*3294720000) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 1682226693 hlarge.le)
  change B ≤ 475
  omega

private lemma smallFactors {x y b : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ b) :
    x ≤ b ∧ y ≤ b :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ x+1 := by
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

private def extra (u v y z c : ℕ) : ℕ := 7^u*19^v*23^y*29^z*43^c

private def fixedN (u v y z c : ℕ) : ℕ :=
  3^2*7^(3+u)*19^(1+v)*23^(1+y)*29^(1+z)*43^(1+c)

private def fixedS (u v y z c : ℕ) : ℕ :=
  sigmaPE 3 2*sigmaPE 7 (3+u)*sigmaPE 19 (1+v)*sigmaPE 23 (1+y)*
    sigmaPE 29 (1+z)*sigmaPE 43 (1+c)

/-- A modular multiplier and its negative remainder. Each row is checked below. -/
private def witness (b d : ℕ) : ℕ × ℕ :=
  match b with
  | 1 => if d%18 == 0 then (1043638987,18) else (2928640000,0)
  | 7 => if d%18 == 0 then (11847962141,18) else (20507801600,0)
  | 19 => if d%18 == 0 then (27422298473,18) else (55790592000,0)
  | 23 => if d%42 == 0 then (9947592361,42) else (28920320000,0)
  | 29 => if d%6 == 0 then (47573782701,6) else (255084544000,0)
  | 43 => if d%18 == 0 then (94680330209,18) else (125998080000,0)
  | 49 => if d%14706 == 0 then (132864971,14706) else (175718400,0)
  | 133 => if d%18 == 0 then (373649694479,18) else (390673620480,0)
  | 161 => if d%42 == 0 then (25424950223,42) else (202514540800,0)
  | 203 => if d%6 == 0 then (554954719403,6) else (1786229519360,0)
  | 301 => if d%18 == 0 then (860952848087,18) else (882301555200,0)
  | 343 => if d%522 == 0 then (20738116761,522) else (34653132800,0)
  | 361 => if d%18 == 0 then (155050446867,18) else (1060167680000,0)
  | 437 => if d%126 == 0 then (72121032057,126) else (183644032000,0)
  | _ => (0,0)

private def row (a w d u l j : ℕ) : Bool :=
  let m := 16*w
  let P := ((d*u)%m+m*j)/l
  let Q := (2*a*P+d)/w
  P%3 == 0 || (List.range 250).all fun p =>
    Nat.blt p 73 || P%p != 0 || Q%((p+1)*8) != 0

private def valid (a w d u l : ℕ) : Bool :=
  let m := 16*w
  (2*a*u+l)%m == 0 &&
    (decide (10^21*l < a*((d*u)%m)) ||
      (Nat.blt 0 l && (List.range (10^21*l/(a*m)+1)).all (row a w d u l)))

private def ordinaryTest (u v y z c : ℕ) : Bool :=
  let b := extra u v y z c
  let a := fixedN u v y z c
  let w := fixedS u v y z c
  Nat.blt 475 b ||
    (decide (w*251^4 ≤ 2*a*250^4) &&
      [2,5,6,14,15,18].all (fun d => valid a w d (witness b d).1 (witness b d).2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def ordinaryTable : PLift
    ((List.range 4).all (fun u => (List.range 3).all (fun v =>
     (List.range 2).all (fun y => (List.range 2).all (fun z =>
     (List.range 2).all (ordinaryTest u v y z))))) = true) :=
  ⟨by decide +kernel⟩

private lemma ordinaryRow {u v y z c : ℕ}
    (hu : u < 4) (hv : v < 3) (hy : y < 2) (hz : z < 2) (hc : c < 2) :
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
    (lo : 73 ≤ x) (hi : x < 250) (hp : x ∣ P) (hq : (x+1)*8 ∣ Q)
    (n3 : ¬ 3 ∣ P) : False := by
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
  rw [Nat.dvd_iff_mod_eq_zero] at n3
  rw [Bool.or_eq_true, beq_iff_eq] at test
  have ht := List.all_eq_true.mp (test.resolve_left n3) x (List.mem_range.mpr hi)
  rw [Nat.mod_eq_zero_of_dvd hp, Nat.mod_eq_zero_of_dvd hq] at ht
  simp only [bne_self_eq_false, Bool.or_false, Nat.blt_eq] at ht
  exact (not_lt_of_ge lo) ht

private lemma limitFirst {p q r s a w : ℕ}
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (h : 2*a*(p*q*r*s) < w*((p+1)*(q+1)*(r+1)*(s+1)))
    (cut : w*251^4 ≤ 2*a*250^4) : p < 250 := by
  by_contra! hp
  have f {x : ℕ} (hx : 250 ≤ x) : 250*(x+1) ≤ 251*x := by omega
  have hx : 250^4*((p+1)*(q+1)*(r+1)*(s+1)) ≤ 251^4*(p*q*r*s) := by
    have z := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (f hp) (f (by omega : 250 ≤ q)))
      (f (by omega : 250 ≤ r))) (f (by omega : 250 ≤ s))
    convert z using 1 <;> ring
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 250^4))
  calc
    _ = w*(250^4*((p+1)*(q+1)*(r+1)*(s+1))) := by ring
    _ ≤ w*(251^4*(p*q*r*s)) := Nat.mul_le_mul_left _ hx
    _ = w*251^4*(p*q*r*s) := by ring
    _ ≤ 2*a*250^4*(p*q*r*s) := Nat.mul_le_mul_right _ cut
    _ = _ := by ring

private lemma noThree {x : ℕ} (px : x.Prime) (hx : 3 < x) : ¬ 3 ∣ x := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) px).mp h
  omega

private lemma gapList {d : ℕ} (h : gap d = true) : d ∈ [2,5,6,14,15,18] ∧ 0 < d := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  constructor
  · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  · omega

private lemma stepBound {x d k : ℕ} (hx : 0 < x) (hk : 475 < x^k)
    (h : x^d ≤ 475) : d < k := by
  by_contra! ge
  exact not_le_of_gt hk ((Nat.pow_le_pow_right hx ge).trans h)

set_option maxHeartbeats 600000 in
private lemma ordinary {p q r s u v y z c : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bx : extra u v y z c ≤ 475)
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
  have n3 : ¬ 3 ∣ P :=
    ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (ndvd_mul2 (by decide)
      (noThree pp hp3) (noThree pq hq3)) (noThree pr hr3)) (noThree ps hs3)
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
  exact exclude cert ha hw bound (Nat.add_sub_of_le ab.le).symm even hp hi intoP step n3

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
  [(3547621367003,18), (290301440000,0), (13356941312,0), (535666560000,0), (799651840000,0),
   (173550080000,0), (4392960000,0), (1482852800,0), (1389639680000,0), (2491906560000,0),
   (537405440000,0), (653544320000,0), (428225740800,0), (391339520000,0), (590120960000,0),
   (2327520000,0), (9386193722747,18), (119942451200,0), (943134720000,0), (18212480000,0),
   (1828935680000,0), (3269460480000,0), (76320358400,0), (13317590000,0), (4147988821643,18),
   (3552074240000,0), (1318021120000,0), (211301376,0), (9634707211587,18), (28920320000,0),
   (814387829243,18), (19220960000,0), (651973836800,0), (218549760000,0), (2417592320000,0),
   (1077464960000,0), (2508380160000,0), (16255283200,0), (6902560451947,18), (72398040000,0),
   (17706343303723,18), (685667840000,0), (781419724800,0), (25351040000,0), (1555220480000,0),
   (5140861440000,0), (3126713938267,18), (13289619200,0), (14776320000,0), (127761920000,0),
   (3190753280000,0), (1418651520000,0), (1942274048,0), (5858378240000,0), (11080683091403,18),
   (30119375,0), (14346545602507,18), (2740531200,0), (18718555017267,18), (146074240000,0),
   (18091341457283,18), (6622753280000,0), (3572940800,0), (426323040000,0), (3955128320000,0),
   (7022512640000,0), (4668895662947,18), (3803571200,0), (15267693606227,18), (1061998080000,0),
   (210872320000,0), (898040000,0), (1240044748800,0), (7857175040000,0), (28609482772243,18),
   (2018290560000,0), (4675573760000,0), (13267324928,0), (4801505280000,0), (532120160000,0),
   (23601495323643,18), (794426880000,0), (1416348876800,0), (24632960000,0), (3138100238963,18),
   (1313861120000,0), (1960724480000,0), (1473529200,0), (33831223316747,18), (9667074560000,0),
   (294328320000,0), (2476622720000,0), (69222400,0), (10148835840000,0), (22937708757883,18),
   (649631840000,0), (3236259840000,0), (60813209600,0), (41765242582307,18), (389051520000,0),
   (15365847654803,18), (11147502080000,0), (72164032512,0), (16199560000,0), (941557760000,0),
   (14277120000,0), (6740264960000,0), (119272524800,0), (26165812804067,18), (49364480000,0),
   (21307422974683,18), (111265440000,0), (2015548620800,0), (1819051520000,0), (4680099840000,0),
   (3251980160000,0), (42089411988147,18), (531416371200,0), (7671572480000,0), (13247877500,0),
   (7832647680000,0), (13849172480000,0), (172208537600,0), (3533861760000,0), (3006248960000,0),
   (187333120000,0), (12838293193787,18), (210239744,0), (3129251840000,0), (15011842560000,0),
   (22386883043043,18), (3827457920000,0), (353369702400,0), (15610749440000,0), (9007032320000,0),
   (444840000,0), (5842769920000,0), (648854835200,0), (57477594406547,18), (590395520000,0),
   (35335181119523,18), (343749120000,0), (2720179404800,0), (56444960000,0), (45245892815483,18),
   (17477757440000,0), (10078914560000,0), (851635200,0), (18360320000,0), (18123522560000,0),
   (23336534856203,18), (72073430000,0), (119139418112,0), (383285760000,0), (53304657823603,18),
   (682647680000,0), (39015590755907,18), (778007859200,0), (7134300160000,0), (1236824160000,0),
   (11405588480000,0), (1548546560000,0), (24424857600,0), (5118988160000,0), (36800041275923,18),
   (20823728640000,0), (4420782080000,0), (1890574400,0), (19027542486827,18), (279585280000,0),
   (65627197166163,18), (5471157120000,0), (3530241228800,0), (22244119040000,0), (985712640000,0),
   (1412908640000,0), (13022197760000,0), (36755017728,0), (2154014720000,0), (5835040640000,0),
   (8554690560000,0), (178280960000,0), (3823690956800,0), (840035625,0), (11119556777163,18),
   (1287503360000,0), (24939267243827,18), (19109657600,0), (14304942080000,0), (25225474560000,0),
   (2074941440000,0), (3384160000,0), (4128855244800,0), (26000099840000,0), (15747937258083,18),
   (942564480000,0), (68458815542867,18), (153065369600,0), (32709168388907,18), (424750040000,0),
   (443463680000,0), (27584494080000,0), (329924608,0), (6996978560000,0), (847841280000,0),
   (28394263040000,0), (4966207310107,18), (72008851200,0), (23984293052667,18), (4173678080000,0),
   (76447250684483,18), (1058245760000,0), (4774327500800,0), (210132480000,0), (45080823920523,18),
   (119023190000,0), (17532303360000,0), (1235754291200,0), (17775380480000,0), (412114560000,0),
   (52314147834563,18), (738383360000,0), (5114635468800,0), (15123680000,0), (11782051840000,0),
   (4659832320000,0), (10103920640000,0), (13222956032,0), (29424903856787,18), (33498882560000,0),
   (19268986880000,0), (530364120000,0), (780951142400,0), (34390653440000,0), (3220039680000,0),
   (791839360000,0), (80751415821027,18), (201680793600,0), (7478282240000,0), (3507680000,0),
   (10798681995323,18), (36209338880000,0), (306862899200,0), (9167832960000,0), (21087672320000,0),
   (37136253440000,0), (1941288960000,0), (1468910300,0), (129844925349707,18), (38074882560000,0),
   (112099740174003,18), (28096640000,0), (19094913024,0), (5575032320000,0), (133951055615803,18),
   (2469049440000,0), (80581298329307,18), (7653068800,0), (22988359680000,0), (10118176640000,0),
   (23266580480000,0), (2155845120000,0), (6593012940800,0), (647692760000,0), (3878983680000,0),
   (460951040000,0), (46991957433747,18), (60633830400,0), (15524853760000,0), (42943746560000,0),
   (40240993847963,18), (2715421280000,0), (998841958400,0), (43952663040000,0), (25260984320000,0),
   (11115378560000,0), (9414113280000,0), (1673424896,0), (13917009920000,0), (2307630000,0),
   (9630832640000,0), (6572234240000,0), (7402489036800,0), (11631551360000,0), (158316464535363,18),
   (47049699840000,0), (27035740160000,0), (118940307200,0), (557905920000,0), (48105474560000,0),
   (17589544960000,0), (935341440000,0), (7824798924800,0), (7024709120000,0), (3309715858283,18),
   (5840120000,0), (183301190964267,18), (2010086707200,0), (46574883975507,18), (668370560000,0),
   (4168919040000,0), (4667553280000,0), (47193276416,0), (3243308640000,0), (16051988480000,0),
   (52445719040000,0), (58097166533507,18), (1760844800,0), (88931589641267,18), (7651438080000,0),
   (33743352974283,18), (13213289375,0), (791323852800,0), (54686128640000,0), (1653217280000,0),
   (13813388160000,0), (31736207360000,0), (171765862400,0), (11812669440000,0), (3524824160000,0),
   (5273016320000,0), (8139056640000,0), (9162015948800,0), (186858880000,0), (163245488060243,18),
   (58134602240000,0), (4489080108587,18), (1467989952,0), (33721825280000,0), (59307522560000,0),
   (2619893760000,0), (14974593920000,0), (9631184076800,0), (3183797760000,0), (22105507840000,0),
   (545436320000,0), (166535653330427,18), (2650419200,0), (150376396775747,18), (15572768640000,0),
   (68669516971123,18), (62896570880000,0), (1444580966400,0), (19082030000,0), (36463032320000,0),
   (5828759040000,0), (155208921812467,18), (647306316800,0), (54476510266307,18), (1333629440000,0),
   (6107678720000,0), (588999840000,0), (22325608448,0), (66591050240000,0), (129649835828003,18),
   (16804261760000,0), (14202880000,0), (2713838899200,0), (38949447680000,0), (1069966040000,0),
   (39872155776683,18), (69112609280000,0), (11108975820800,0), (57932160000,0), (100112657124323,18),
   (10055851520000,0), (258667413629147,18), (16144211200,0), (8866901108027,18), (5513925120000,0),
   (41145927680000,0), (951716480000,0), (1660714598400,0), (72982807040000,0), (167779271360843,18),
   (3784852500,0), (78012593779787,18), (16982011904,0), (27136911360000,0), (2677051520000,0),
   (132769773975043,18), (75621511680000,0), (934826393600,0), (4768031840000,0), (43784632320000,0),
   (76958435840000,0), (6309754880000,0), (776312908800,0), (32699470190547,18), (7118824960000,0),
   (16557066240000,0), (176307560000,0), (12692198604800,0), (264675840000,0), (16844072960000,0),
   (1545230720000,0), (83647679365667,18), (3241579827200,0), (6643619840000,0), (5108120160000,0),
   (4263700480000,0), (82423278080000,0), (529734746112,0)]

private def checkSquare (x : ℕ) : Bool :=
  let a := 1682226693*x*x
  let m := 8*3294720000*(x*x+x+1)
  let pair := witnesses[x-73]?.getD (0,0)
  (2*a*pair.1+pair.2)%m == 0 && decide (10^21*pair.2 < a*((18*pair.1)%m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def squareTest : PLift ((List.range 476).all (fun x => Nat.blt x 73 || checkSquare x) = true) :=
  ⟨by decide +kernel⟩

private lemma excludeSquare {x P : ℕ} (lo : 73 ≤ x) (hi : x ≤ 475)
    (bound : 1682226693*x*x*P < 10^21)
    (eq : 8*3294720000*(x*x+x+1) ∣ 2*(1682226693*x*x)*P+18) : False := by
  have h := List.all_eq_true.mp squareTest.down x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, checkSquare, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left (not_lt_of_ge lo)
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

private lemma finalSquare {p q r s : ℕ}
    (hp : 73 ≤ p) (hi : p ≤ 475)
    (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (bound : value p q r s 3 1 1 1 1 2 1 1 1 < 10^21)
    (bad : gap (total p q r s 3 1 1 1 1 2 1 1 1 -
      2*value p q r s 3 1 1 1 1 2 1 1 1) = true) : False := by
  let P := q*r*s
  let Q := (q+1)*(r+1)*(s+1)
  have val : value p q r s 3 1 1 1 1 2 1 1 1 = 1682226693*p*p*P := by
    unfold value P
    ring
  have sig : total p q r s 3 1 1 1 1 2 1 1 1 = 3294720000*(p*p+p+1)*Q := by
    unfold total Q
    norm_num [sigmaPE]
    ring
  rw [val] at bound
  rw [val,sig] at bad
  have eq := forceEighteen (N := 1682226693*p*p*P) (S := 3294720000*(p*p+p+1)*Q)
    (by rw [show 2*(1682226693*p*p*P) = (2*1682226693)*(p*p*P) by ring]
        exact dvd_mul_of_dvd_left (by decide : 18 ∣ 2*1682226693) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) bad
  have even : 8 ∣ Q :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice pq hq) (twice pr hr)) (twice ps hs)
  apply excludeSquare hp hi bound
  rw [Nat.mul_assoc 2, ← eq, Nat.mul_assoc 8, Nat.mul_comm 8]
  exact Nat.mul_dvd_mul (dvd_refl _) even

private lemma smallRemainder {p t : ℕ} (h : 73 ≤ p) (ht : p*t ≤ 475) : t ≤ 6 := by
  have := (Nat.mul_le_mul_right t h).trans ht
  omega

private lemma vanish {p d : ℕ} (hp : 6 < p) (he : p^d ≤ 6) : d = 0 := by
  by_contra! h
  have := grows (by omega : 0 < p) (by omega : 1 ≤ d)
  omega

private lemma noSquareFirst {p q r s u v y z c i j k l : ℕ}
    (hp : 73 ≤ p) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : 6 < q) (hr : 6 < r) (hs : 6 < s)
    (hi : i ≠ 0)
    (hx : 7^u*19^v*23^y*29^z*43^c*p^i*q^j*r^k*s^l ≤ 475)
    (bound : value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l) < 10^21)
    (bad : gap (total p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l) -
      2*value p q r s (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) (1+j) (1+k) (1+l)) = true) :
    False := by
  have ppos : 0 < p := by omega
  have qpos := pq.pos
  have rpos := pr.pos
  have spos := ps.pos
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ i)
  rw [show 7^u*19^v*23^y*29^z*43^c*p^(1+e)*q^j*r^k*s^l =
    p*(7^u*19^v*23^y*29^z*43^c*p^e*q^j*r^k*s^l) by rw [pow_add]; ring] at hx
  have upper := (smallFactors ppos (by positivity) hx).1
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
  have eu := vanish (by decide) a8
  rw [eu,ev,ey,ez,ec,ee,ej,ek,el] at bound bad
  simp only [Nat.add_zero, show (1:ℕ)+1 = 2 by decide] at bound bad
  exact finalSquare hp upper pq pr ps (by omega) (by omega) (by omega) bound bad

set_option maxHeartbeats 750000 in
private lemma avoidGap {p q r s u v y z c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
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
  have leastp : 6 < p := by omega
  have leastq : 6 < q := by omega
  have leastr : 6 < r := by omega
  have leasts : 6 < s := by omega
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

private lemma noFixed {p u v y z c₀ : ℕ} (pp : p.Prime) (hp : 73 ≤ p) :
    ¬ p ∣ 3^2*7^u*19^v*23^y*29^z*43^c₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 19) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 29) (e := z) pp (by decide) (by omega)))
      (ndvd_pow (p := 43) (e := c₀) pp (by decide) (by omega)))

private lemma sigBase (u v y z c₀ : ℕ) :
    ∑ d ∈ (3^2*7^u*19^v*23^y*29^z*43^c₀).divisors, d = sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 43 c₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have p43 : Nat.Prime 43 := by decide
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
  have h43 : ¬ 43 ∣ 3^2*7^u*19^v*23^y*29^z :=
    (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_pow (p := 3) (e := 2) p43 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p43 p7 (by decide)))
      (ndvd_pow (p := 19) (e := v) p43 p19 (by decide)))
      (ndvd_pow (p := 23) (e := y) p43 p23 (by decide)))
      (ndvd_pow (p := 29) (e := z) p43 p29 (by decide)))
  rw [sig_mul_pow p43 h43,
    sig_mul_pow p29 h29,
    sig_mul_pow p23 h23,
    sig_mul_pow p19 h19,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]

set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y z c₀ i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z c₀ i j k l < 10^21)
    (hw : (value p q r s u v y z c₀ i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^2*7^u*19^v*23^y*29^z*43^c₀ :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^2*7^u*19^v*23^y*29^z*43^c₀*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*7^u*19^v*23^y*29^z*43^c₀*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*7^u*19^v*23^y*29^z*43^c₀*p^i*q^j*r^k :=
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
  have pm : Nat.Prime 43 := by norm_num
  have hnm : ¬ 43 ∣ 3^2*7^u*19^v*23^y*29^z :=
    (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow (p := 3) (e := 2) pm (by decide) (by decide))
      (ndvd_pow (p := 7) (e := u) pm (by decide) (by decide)))
      (ndvd_pow (p := 19) (e := v) pm (by decide) (by decide)))
      (ndvd_pow (p := 23) (e := y) pm (by decide) (by decide)))
      (ndvd_pow (p := 29) (e := z) pm (by decide) (by decide)))
  have fm := extend hpos pm hnm (by omega) hB c₀
  have hlower : 25000000 ≤ 3^2*7^u*19^v*23^y*29^z*43^c₀ :=
    le_trans (by decide : 25000000 ≤ 5588793*43) (Nat.mul_le_mul hb (grows pm.pos hc₀))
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

end FourFromSeventyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3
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
  suffices h : ∀ N : ℕ, N = FourFromSeventyThree.value p q r s u v y z c₀ i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourFromSeventyThree.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourFromSeventyThree.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hz hc₀ hi hj hk hl hN hweird
