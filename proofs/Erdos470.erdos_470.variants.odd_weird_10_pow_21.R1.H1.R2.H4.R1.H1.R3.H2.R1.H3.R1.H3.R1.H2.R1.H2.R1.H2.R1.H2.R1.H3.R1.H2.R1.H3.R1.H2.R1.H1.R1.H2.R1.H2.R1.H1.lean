import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# The split after 3² · 7ᵘ · 19ᵛ · 23ʸ · 29ᶻ · 43ᶜ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). Use the given exclusions starting
at 53 for u = 1 and at 73 for u ≥ 2. Also use the supplied case with
u = 1, next prime 47 and three remaining primes at least 61.

Write n = aP, where a consists of the first seven powers ending at p,
and write P = qʲrᵏsˡ for the remaining powers. We have 47 ≤ p < 73.
If u = 1, we also know p = 47 and q = 53 or 59. Write w = σ(a) and
Q = σ(P). The proper divisors of 798399 represent all sums from 46
through 699155. Coprime residue representatives and digit expansions
extend this interval through half of n. Only 2, 5, 6, 14, 15 and 18
remain as possible gaps D = wQ − 2aP. The exponent u cannot be 2
since 19 divides σ(7²) and n.

Use a · 49³ < 10²¹ to bound the exponents in a. For each a and gap D,
g = gcd(2a,w) must divide D. A checked multiplier h with w ∣ 2ah+g
yields gP ≡ Dh modulo w. Each progression is tested using 7 ∤ P.
A prime x of the tail must divide P, with either x² ∣ P or x+1 ∣ Q.
Where the size bound gives q < 2400, we may check q directly.
Otherwise u = 1. For any surviving q = 53 or 59, the comparison
of σ(P)/P with 2a/w forces r < 2000. Testing r eliminates these cases.

The progression test develops our argument for sixth prime 47.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace MiddleAfterFortyThree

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
  [266133, 114057, 88711, 42021, 38019, 34713, 27531, 14007, 12673,
   11571, 9177, 6003, 4959, 4669, 3933, 3857, 3059, 2001,
   1827, 1653, 1449, 1311, 1197, 667, 609, 551, 483,
   437, 399, 261, 207, 203, 171, 161, 133, 87,
   69, 63, 57, 29, 23, 21, 19, 9, 7,
   3, 1]

private theorem seedFull : Full 798399 := by
  have h : ordered 798399 798399 seed = true := by decide +kernel
  have hsum : seed.sum = 699201 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 798399 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [29, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 798399 798399 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 798399 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 798399 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 798399 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 798399)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y z : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Ready (3^2*7^u*19^v*23^y*29^z) := by
  have r0 : Ready 798399 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 114057 7 :=
    ofPadTest (ds := [87, 69, 57, 29, 23, 19, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 42021 19 :=
    ofPadTest (ds := [87, 69, 63, 29, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 34713 23 :=
    ofPadTest (ds := [87, 63, 57, 29, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have h29 : Pads 27531 29 :=
    ofPadTest (ds := [69, 63, 57, 23, 21, 19, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h29 (z-1)
  have hEq : 3^2*7^u*19^v*23^y*29^z =
      798399*7^(u-1)*19^(v-1)*23^(y-1)*29^(z-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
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
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z c₀ i j k l < total p q r s u v y z c₀ i j k l) :
    10 * (total p q r s u v y z c₀ i j k l - 2 * value p q r s u v y z c₀ i j k l) ≤
      5 * value p q r s u v y z c₀ i j k l := by
  have hr' : 25021600192512 * total p q r s u v y z c₀ i j k l ≤
      55841698173639 * value p q r s u v y z c₀ i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 19) (a := 18) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) y))
      (sigma_bound (p := 29) (a := 28) (by decide) z))
      (sigma_bound (p := 43) (a := 42) (by decide) c₀))
      (sigma_bound (p := p) (a := 46) (by omega) i))
      (sigma_bound (p := q) (a := 46) (by omega) j))
      (sigma_bound (p := r) (a := 46) (by omega) k))
      (sigma_bound (p := s) (a := 46) (by omega) l))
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

private def coreN (p u v y z c i : ℕ) : ℕ :=
  3^2*7^u*19^v*23^y*29^z*43^c*p^i

private def coreS (p u v y z c i : ℕ) : ℕ :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 43 c*sigmaPE p i

/-- A proposed multiplier at each relevant value of the fixed product.
The modular identity itself is checked below. -/
private def multiplier (a : ℕ) : ℕ :=
  if a ≤ 703841966124507 then
    if a ≤ 63182752362387 then
      if a ≤ 11067438075561 then
        if a ≤ 1694002279851 then
          if a ≤ 553452581997 then
            if a ≤ 79064654571 then
              if a ≤ 46793366991 then
                if a ≤ 1613564379 then
                  137175829
                else
                  if a ≤ 30657723201 then 1809720631 else 2365214041
              else
                if a ≤ 69383268297 then
                  3862215103
                else
                  if a ≤ 75837525813 then 2709184507 else 6253354021
            else
              if a ≤ 102615828273 then
                if a ≤ 89158014729 then
                  7804071679
                else
                  if a ≤ 99251374887 then 3976316593 else 1079340967
              else
                if a ≤ 112709188431 then
                  7883564761
                else
                  if a ≤ 119438095203 then 6243215197 else 10724153203
          else
            if a ≤ 836066666421 then
              if a ≤ 694759624209 then
                if a ≤ 582496740819 then
                  35330486989
                else
                  if a ≤ 624106103103 then 45205281097 else 43215057799
              else
                if a ≤ 718310797911 then
                  4312598881
                else
                  if a ≤ 788964319017 then 85039342623 else 75987970171
            else
              if a ≤ 1318282097643 then
                if a ≤ 853575556491 then
                  20144098501
                else
                  if a ≤ 889073972829 then 1547588195 else 77572727077
              else
                if a ≤ 1440912990447 then
                  if a ≤ 1357007642739 then 108018505069 else 152149476473
                else
                  if a ≤ 1502228436849 then 583453159 else 170652391141
        else
          if a ≤ 3399780146553 then
            if a ≤ 2269323808857 then
              if a ≤ 2012114780613 then
                if a ≤ 1885776122853 then
                  112518770347
                else
                  if a ≤ 1949700737187 then 77047284893 else 57953264267
              else
                if a ≤ 2141474580189 then
                  176732539619
                else
                  if a ≤ 2199288248577 then 423988543741 else 55783930063
            else
              if a ≤ 2878289871723 then
                if a ≤ 2292874982559 then
                  100728577449
                else
                  if a ≤ 2585582427141 then 20139675851 else 122395210917
              else
                if a ≤ 2983480536771 then
                  if a ≤ 2975859019917 then 889394088241 else 193741061821
                else
                  if a ≤ 3261013609959 then 302440705649 else 240606584047
          else
            if a ≤ 4412480615739 then
              if a ≤ 3716038764837 then
                if a ≤ 3463704760887 then
                  178054422593
                else
                  if a ≤ 3564363713211 then 191806996981 else 229548376043
              else
                if a ≤ 3833794633347 then
                  242787465853
                else
                  if a ≤ 4267809120141 then 126001160851 else 66358526069
            else
              if a ≤ 5855831118333 then
                if a ≤ 4846495102533 then
                  515748585227
                else
                  if a ≤ 5135838093729 then 414820182679 else 585860545027
              else
                if a ≤ 8480104759413 then
                  if a ≤ 6259565524653 then 202267892147 else 900196155707
                else
                  if a ≤ 10515599057943 then 66135426337 else 233515539871
      else
        if a ≤ 33925465717731 then
          if a ≤ 20831013139419 then
            if a ≤ 16050124877913 then
              if a ≤ 13647905160309 then
                if a ≤ 11858015958957 then
                  860266438963
                else
                  if a ≤ 13200432859971 then 1443217378621 else 1320646070459
              else
                if a ≤ 14990322061323 then
                  1613461202117
                else
                  if a ≤ 15885266661999 then 1100249298169 else 1403598443727
            else
              if a ≤ 18099076989987 then
                if a ≤ 16217935573329 then
                  977707707079
                else
                  if a ≤ 16892405483751 then 905577881201 else 1059337066013
              else
                if a ≤ 19632237799293 then
                  637435789187
                else
                  if a ≤ 20148029102061 then 2208023551731 else 3138659583623
          else
            if a ≤ 26012271353859 then
              if a ≤ 24753691138239 then
                if a ≤ 23798461025871 then
                  2308547714521
                else
                  if a ≤ 24245933326209 then 1130407929719 else 2021846036169
              else
                if a ≤ 25047359855217 then
                  2450481390823
                else
                  if a ≤ 25783145212041 then 1024237814911 else 1411584897149
            else
              if a ≤ 28542340300131 then
                if a ≤ 26836562433429 then
                  1847436300379
                else
                  if a ≤ 27377346818493 then 2323900533187 else 364207092061
              else
                if a ≤ 30887364310173 then
                  if a ≤ 29874663840987 then 2579248636693 else 2890634010467
                else
                  if a ≤ 32186043317169 then 1283127961639 else 536305069661
        else
          if a ≤ 43564624668621 then
            if a ≤ 39353221639431 then
              if a ≤ 36703748929113 then
                if a ≤ 35829746334207 then
                  3564971067913
                else
                  if a ≤ 35950866656103 then 1490913210097 else 3126698483407
              else
                if a ≤ 37044314006553 then
                  634731964047
                else
                  if a ≤ 38230180831647 then 2283421780649 else 3743550187921
            else
              if a ≤ 40990817828331 then
                if a ≤ 40118051155077 then
                  331298711883
                else
                  if a ≤ 40688017023591 then 1109952060401 else 4292467879461
              else
                if a ≤ 41825202268059 then
                  if a ≤ 41786476722963 then 1159688308621 else 4447879668949
                else
                  if a ≤ 43117152368283 then 4519095403477 else 4077927631571
          else
            if a ≤ 54687507562737 then
              if a ≤ 50583629717271 then
                if a ≤ 43816958672571 then
                  1887355772021
                else
                  if a ≤ 49126066115679 then 544792826729 else 198156836143
              else
                if a ≤ 52503977315223 then
                  2734251424417
                else
                  if a ≤ 54283773156417 then 141396807223 else 5739970435943
            else
              if a ≤ 58351328637777 then
                if a ≤ 56541321378423 then
                  5764205746817
                else
                  if a ≤ 56686130198649 then 4704167141359 else 3261820714183
              else
                if a ≤ 59623160679999 then
                  if a ≤ 59360733315891 then 5224150973101 else 5761175720009
                else
                  if a ≤ 61959258589221 then 5391965463851 else 6715510654093
    else
      if a ≤ 250444863373761 then
        if a ≤ 118931744968407 then
          if a ≤ 83837131699041 then
            if a ≤ 68444757458091 then
              if a ≤ 65810390456853 then
                if a ≤ 63779359208733 then
                  2205225947427
                else
                  if a ≤ 64595822784507 then 57425980213 else 6669091709147
              else
                if a ≤ 66493374494211 then
                  998635369981
                else
                  if a ≤ 67722910551009 then 3927195805399 else 2704613906923
            else
              if a ≤ 74981890387089 then
                if a ≤ 70604736531903 then
                  2608222589897
                else
                  if a ≤ 72842098033593 then 4092877955887 else 3816764147719
              else
                if a ≤ 81088373282679 then
                  4775078713729
                else
                  if a ≤ 83470406279967 then 2958423007273 else 93431972951
          else
            if a ≤ 97580923780851 then
              if a ≤ 92083406948127 then
                if a ≤ 86299911577593 then
                  1633521195887
                else
                  if a ≤ 86520935566359 then 6645766223649 else 4339263163433
              else
                if a ≤ 94569394688811 then
                  10002463236581
                else
                  if a ≤ 94788427470471 then 2108315023121 else 10281392092141
            else
              if a ≤ 103366547683119 then
                if a ≤ 98593624250037 then
                  1452495461243
                else
                  if a ≤ 100447438065723 then 348487724917 else 6794042216889
              else
                if a ≤ 111180044367063 then
                  if a ≤ 107765124180273 then 33010079054989 else 6956460069857
                else
                  if a ≤ 111260791248327 then 3513759383633 else 3485602758113
        else
          if a ≤ 174653821947339 then
            if a ≤ 148939304718141 then
              if a ≤ 128289663081153 then
                if a ≤ 123766464484089 then
                  1715094660719
                else
                  if a ≤ 127961937856431 then 9672296904761 else 12019337765047
              else
                if a ≤ 140223585228237 then
                  317097183443
                else
                  if a ≤ 146190546301779 then 14546265239629 else 13945347030851
            else
              if a ≤ 161121990428847 then
                if a ≤ 153267639668073 then
                  9245542364767
                else
                  if a ≤ 159789666887991 then 1145133832001 else 12563589399353
              else
                if a ≤ 167525094520917 then
                  if a ≤ 164853169233921 then 10216082759671 else 3699949360923
                else
                  if a ≤ 169819102431657 then 49421430381621 else 7699340382469
          else
            if a ≤ 208399289408919 then
              if a ≤ 189736666476777 then
                if a ≤ 181527400214937 then
                  19490016816143
                else
                  if a ≤ 183515792166063 then 5802397868857 else 6666885807583
              else
                if a ≤ 189834235624971 then
                  14952935863621
                else
                  if a ≤ 199796382100917 then 10087652569723 else 965220809889
            else
              if a ≤ 225302303220183 then
                if a ≤ 214068393364329 then
                  8780574762079
                else
                  if a ≤ 220841038030347 then 6080819862853 else 20501606897377
              else
                if a ≤ 245923038022977 then
                  if a ≤ 238302551103687 then 16293377773393 else 44704701667261
                else
                  if a ≤ 246380603683473 then 6446981660167 else 694782869431
      else
        if a ≤ 460672733197971 then
          if a ≤ 320955704191269 then
            if a ≤ 284816119165137 then
              if a ≤ 259310198045871 then
                if a ≤ 250808224339449 then
                  19832257416559
                else
                  if a ≤ 251800738088319 then 8823869828489 else 26894885982521
              else
                if a ≤ 269161317560079 then
                  24247068786329
                else
                  if a ≤ 270614761422831 then 1906119178361 else 30483619830343
            else
              if a ≤ 301820066577981 then
                if a ≤ 286770866582403 then
                  28178456982397
                else
                  if a ≤ 292776415876413 then 18125699216707 else 8716679468611
              else
                if a ≤ 304952372680347 then
                  23407671849941
                else
                  if a ≤ 308140775893251 then 1866282559741 else 8525208856555
          else
            if a ≤ 379986412094919 then
              if a ≤ 364644504654759 then
                if a ≤ 343882462809753 then
                  8559147215375
                else
                  if a ≤ 345494035981647 then 18644087464153 else 33838878035249
              else
                if a ≤ 367527841206561 then
                  27841312260631
                else
                  if a ≤ 373012518186567 then 40433072316113 else 41762178679889
            else
              if a ≤ 395789249648961 then
                if a ≤ 381833497003833 then
                  31049432420527
                else
                  if a ≤ 382812552939159 then 6679430098529 else 20987273384151
              else
                if a ≤ 442279266536709 then
                  if a ≤ 417362124759993 then 15067318186287 else 6028332452299
                else
                  if a ≤ 452170759491549 then 5714830002019 else 18610428833549
        else
          if a ≤ 569334896179497 then
            if a ≤ 494233155723321 then
              if a ≤ 475899837249123 then
                if a ≤ 465453621459477 then
                  44666516721883
                else
                  if a ≤ 470320131626541 then 30446974142771 else 51966923728477
              else
                if a ≤ 479113302206637 then
                  68280888436669
                else
                  if a ≤ 489879759028779 then 39976809590629 else 30472390995791
            else
              if a ≤ 520169589551367 then
                if a ≤ 505951546866759 then
                  12939921303249
                else
                  if a ≤ 509894686235151 then 30517481912761 else 14011013123473
              else
                if a ≤ 542304465702489 then
                  if a ≤ 524873232709623 then 19939562466817 else 27087270426319
                else
                  if a ≤ 567618612978753 then 52412117073847 else 102619675374261
          else
            if a ≤ 644583848636889 then
              if a ≤ 602087437918323 then
                if a ≤ 584292843959769 then
                  63458681833039
                else
                  if a ≤ 586859921893287 then 34161380815793 else 1962642609517
              else
                if a ≤ 604099381043151 then
                  34202878839641
                else
                  if a ≤ 611534823026211 then 53665691197981 else 5702238228719
            else
              if a ≤ 683066466465957 then
                if a ≤ 663518992293297 then
                  68961064958503
                else
                  if a ≤ 680765180349933 then 16200749584627 else 17986868840683
              else
                if a ≤ 697371229653147 then
                  if a ≤ 690155369750259 then 38794388851949 else 25122329079253
                else
                  if a ≤ 703132066460061 then 62765485172131 else 3616599912213
  else
    if a ≤ 2664248119336503 then
      if a ≤ 1341489994106157 then
        if a ≤ 1064408718944277 then
          if a ≤ 827727868703799 then
            if a ≤ 773072323448229 then
              if a ≤ 747711211149189 then
                if a ≤ 717857043008931 then
                  64266887119261
                else
                  if a ≤ 726373435801293 then 78620875284947 else 21650517699659
              else
                if a ≤ 754355869261911 then
                  18337809614027
                else
                  if a ≤ 762242971946463 then 62258071386857 else 85143803395179
            else
              if a ≤ 793943057736297 then
                if a ≤ 778260310569441 then
                  5403150318551
                else
                  if a ≤ 778825538738289 then 82482667730759 else 3818746980981
              else
                if a ≤ 794678843093121 then
                  82752846820471
                else
                  if a ≤ 819225894997377 then 10696432888183 else 75737777222209
          else
            if a ≤ 933395256197901 then
              if a ≤ 866365251388623 then
                if a ≤ 832522214778849 then
                  60747781379639
                else
                  if a ≤ 844186225369599 then 79919215040009 else 6481822859417
              else
                if a ≤ 895733564995017 then
                  23014290744543
                else
                  if a ≤ 922715176566771 then 10875055110607 else 85893151555091
            else
              if a ≤ 1023333824112453 then
                if a ≤ 961979652165357 then
                  3903606872563
                else
                  if a ≤ 997575568989237 then 87346765064443 else 93523932839947
              else
                if a ≤ 1039062643692003 then
                  if a ≤ 1031391689971923 then 106356735815117 else 6337706091997
                else
                  if a ≤ 1042575133026987 then 75469939255013 else 4648787992283
        else
          if a ≤ 1200472294885353 then
            if a ≤ 1127853933001929 then
              if a ≤ 1084785565207743 then
                if a ≤ 1074285106190037 then
                  301078009043081
                else
                  if a ≤ 1077036473774331 then 86125770871861 else 61558783694537
              else
                if a ≤ 1108675244117763 then
                  90929205886717
                else
                  if a ≤ 1118527668215937 then 90250372775543 else 89696070442079
            else
              if a ≤ 1153972184637447 then
                if a ≤ 1132840052919981 then
                  6084066124211
                else
                  if a ≤ 1141243427543499 then 70910942338309 else 51797349239953
              else
                if a ≤ 1177225913195199 then
                  if a ≤ 1163423483497233 then 133112909003309 else 120196682206409
                else
                  if a ≤ 1188733717021599 then 373281462871523 else 99758271642847
          else
            if a ≤ 1248526782597591 then
              if a ≤ 1212930865773711 then
                if a ≤ 1207591478250129 then
                  59836734966279
                else
                  if a ≤ 1211807824965927 then 102896029423793 else 71280648915481
              else
                if a ≤ 1222576753631373 then
                  3776661810067
                else
                  if a ≤ 1227320632905633 then 55453782706327 else 83815425915467
            else
              if a ≤ 1270691801504559 then
                if a ≤ 1250397418680207 then
                  113864298181913
                else
                  if a ≤ 1263374115390009 then 66515455021999 else 117311617153529
              else
                if a ≤ 1286735300469171 then
                  if a ≤ 1284610545162441 then 109708623695551 else 134073840885421
                else
                  if a ≤ 1328156665337439 then 88230329515369 else 75921112205363
      else
        if a ≤ 1849601417053257 then
          if a ≤ 1592905502281779 then
            if a ≤ 1522615342141467 then
              if a ≤ 1424655917354691 then
                if a ≤ 1371332695639977 then
                  156635115038261
                else
                  if a ≤ 1383999862638267 then 118238396419573 else 21094643994301
              else
                if a ≤ 1453203304334901 then
                  42558294244091
                else
                  if a ≤ 1458795025862433 then 54422702127127 else 98028763538773
            else
              if a ≤ 1574229421536093 then
                if a ≤ 1540679092370901 then
                  39536609448091
                else
                  if a ≤ 1545887266212429 then 89162477808979 else 285464552228129
              else
                if a ≤ 1578261203951859 then
                  155246808647149
                else
                  if a ≤ 1585937719319373 then 113896030314067 else 118994768739629
          else
            if a ≤ 1749584732014413 then
              if a ≤ 1692188530495533 then
                if a ≤ 1639698319974267 then
                  5140289147573
                else
                  if a ≤ 1643897775760821 then 136879751694971 else 13702994445107
              else
                if a ≤ 1721461266160839 then
                  534315405085083
                else
                  if a ≤ 1725076199668311 then 162003781782881 else 16264953690707
            else
              if a ≤ 1796818499087409 then
                if a ≤ 1753114043616327 then
                  168829279015633
                else
                  if a ≤ 1762605166618233 then 10273367054927 else 181271682944839
              else
                if a ≤ 1800980121938949 then
                  if a ≤ 1798483697526537 then 77827253759743 else 195124273146059
                else
                  if a ≤ 1832299818509223 then 20527650458417 else 489156583802901
        else
          if a ≤ 2257671024554589 then
            if a ≤ 1928307860332119 then
              if a ≤ 1884129222920553 then
                if a ≤ 1854037551836169 then
                  2982172912639
                else
                  if a ≤ 1873278860750703 then 71554660552697 else 173281331422847
              else
                if a ≤ 1885548404288619 then
                  32448213409189
                else
                  if a ≤ 1908501323248737 then 58918016217943 else 147448731854689
            else
              if a ≤ 2047537359425187 then
                if a ≤ 1963964405979261 then
                  121264298649731
                else
                  if a ≤ 1965784506598773 then 106802827601467 else 38354228852893
              else
                if a ≤ 2113955033718213 then
                  if a ≤ 2112420842974197 then 58523403126203 else 28945500282507
                else
                  if a ≤ 2174474821225581 then 201087435210611 else 201215182405219
          else
            if a ≤ 2431276819272189 then
              if a ≤ 2351562825197691 then
                if a ≤ 2259703154399733 then
                  109018671178427
                else
                  if a ≤ 2334202245725931 then 78575797172261 else 34854671941301
              else
                if a ≤ 2418458251871529 then
                  172971204814879
                else
                  if a ≤ 2420641782119043 then 14736946227837 else 104399161791619
            else
              if a ≤ 2502697435750197 then
                if a ≤ 2437503598541907 then
                  25904077419853
                else
                  if a ≤ 2478597856146279 then 161425739828767 else 185874972319401
              else
                if a ≤ 2552511532583313 then
                  if a ≤ 2509107131424411 then 40003892685781 else 86872558117607
                else
                  if a ≤ 2563795909239957 then 244217646691163 else 236780843538497
    else
      if a ≤ 4858227741106593 then
        if a ≤ 3604996663058763 then
          if a ≤ 3061317818148093 then
            if a ≤ 2829846789644679 then
              if a ≤ 2742512445975519 then
                if a ≤ 2672834479026831 then
                  244926639092761
                else
                  if a ≤ 2716858351582641 then 106541568973351 else 277995167763689
              else
                if a ≤ 2748864396643659 then
                  272494379565783
                else
                  if a ≤ 2777620379733801 then 54061446044191 else 306487438566929
            else
              if a ≤ 2912975703905967 then
                if a ≤ 2859215103251073 then
                  157123637339767
                else
                  if a ≤ 2912085153693387 then 225420236722693 else 76455580073273
              else
                if a ≤ 2997629882810451 then
                  197266987998541
                else
                  if a ≤ 3036003670871829 then 67412875439579 else 230400942896387
          else
            if a ≤ 3226562946201483 then
              if a ≤ 3132210215444499 then
                if a ≤ 3097734661598157 then
                  273913893617363
                else
                  if a ≤ 3125188601227917 then 14242886968723 else 142877395850509
              else
                if a ≤ 3182976795897423 then
                  189197691213017
                else
                  if a ≤ 3224221286644827 then 139336055754133 else 337610078164677
            else
              if a ≤ 3449020604083803 then
                if a ≤ 3311310162541437 then
                  185126723488643
                else
                  if a ≤ 3318422616999441 then 322112324828551 else 320888634760597
              else
                if a ≤ 3541660828067313 then
                  if a ≤ 3486800051155197 then 270046138835203 else 306406062741607
                else
                  if a ≤ 3589227470038581 then 396236207567611 else 71898575463557
        else
          if a ≤ 4239525842751591 then
            if a ≤ 3959586498769461 then
              if a ≤ 3720400229353437 then
                if a ≤ 3606850476874449 then
                  41272932159559
                else
                  if a ≤ 3710896197836499 then 67582486338509 else 220068188081123
              else
                if a ≤ 3796131259917423 then
                  191936393755897
                else
                  if a ≤ 3905839355928111 then 459095449023063 else 320602972884731
            else
              if a ≤ 4067299473922251 then
                if a ≤ 3995345145277521 then
                  87123741695431
                else
                  if a ≤ 4066483971618873 then 1291275936201189 else 346654371316741
              else
                if a ≤ 4195979722576593 then
                  if a ≤ 4075902381230253 then 396427578317747 else 312716723234887
                else
                  if a ≤ 4214612065428261 then 355634323466731 else 180808366332401
          else
            if a ≤ 4633900339751739 then
              if a ≤ 4444761550374117 then
                if a ≤ 4280743761183477 then
                  51443204199163
                else
                  if a ≤ 4319239836826089 then 164527767338719 else 261836777054123
              else
                if a ≤ 4485975417729477 then
                  76691075654283
                else
                  if a ≤ 4527748470970053 then 436608947697547 else 9682178366069
            else
              if a ≤ 4758452404101459 then
                if a ≤ 4672537722436563 then
                  129331818993357
                else
                  if a ≤ 4681231469985987 then 18344634005693 else 109658281549
              else
                if a ≤ 4780741907783709 then
                  if a ≤ 4765356262449531 then 420063725124661 else 447490091019299
                else
                  if a ≤ 4784214023678061 then 306391669158131 else 847370038138589
      else
        if a ≤ 6870955676183613 then
          if a ≤ 5562751901651847 then
            if a ≤ 5264294606233173 then
              if a ≤ 5064960836472831 then
                if a ≤ 4924753970518053 then
                  279722505805547
                else
                  if a ≤ 4926893762871549 then 357731678715779 else 537644475748361
              else
                if a ≤ 5114065033641501 then
                  253477710819491
                else
                  if a ≤ 5141680467033789 then 327472706830019 else 125477672003867
            else
              if a ≤ 5448646465065657 then
                if a ≤ 5321957972815827 then
                  160030610685133
                else
                  if a ≤ 5411506264137603 then 316748570765437 else 61295631650863
              else
                if a ≤ 5505192833124159 then
                  if a ≤ 5502363327826533 then 1544030812756409 else 32850490347849
                else
                  if a ≤ 5516455512489579 then 228767030251429 else 338612239118353
          else
            if a ≤ 6207983407565541 then
              if a ≤ 5794095080926593 then
                if a ≤ 5656229874528471 then
                  284227779511983
                else
                  if a ≤ 5734581264981639 then 326716983498769 else 263074427851127
              else
                if a ≤ 5854674741971769 then
                  230612276696239
                else
                  if a ≤ 6029614164814191 then 106301990539001 else 229997409793451
            else
              if a ≤ 6533766793385307 then
                if a ≤ 6286193490976497 then
                  50453432966503
                else
                  if a ≤ 6404390102880063 then 598243020822857 else 301919018260373
              else
                if a ≤ 6590508505727139 then
                  if a ≤ 6564386683651293 then 246225022607587 else 581450380096669
                else
                  if a ≤ 6733857565157499 then 269456993155509 else 603939196451907
        else
          if a ≤ 7302221404561251 then
            if a ≤ 7131768102666333 then
              if a ≤ 6983028982924659 then
                if a ≤ 6910773982006923 then
                  581764788850117
                else
                  if a ≤ 6928245588440421 then 45118053920171 else 664554065418349
              else
                if a ≤ 7087237845544773 then
                  489193996077067
                else
                  if a ≤ 7088686277058603 then 102435602698597 else 542234844413027
            else
              if a ≤ 7219741829803461 then
                if a ≤ 7145037506820717 then
                  997817959653841
                else
                  if a ≤ 7203579064399431 then 548500832631761 else 48749369838731
              else
                if a ≤ 7262901037839069 then
                  if a ≤ 7254836443072827 then 786168818518133 else 29777779072739
                else
                  if a ≤ 7273438505844021 then 535615201995771 else 776787950267741
          else
            if a ≤ 7929880370439867 then
              if a ≤ 7593498956454201 then
                if a ≤ 7510114343735577 then
                  357862262762383
                else
                  if a ≤ 7519995743330259 then 1999902312949743 else 93910505310191
              else
                if a ≤ 7805678209242291 then
                  754677051734701
                else
                  if a ≤ 7891179063140709 then 28345613792299 else 579796120547573
            else
              if a ≤ 8208729631524933 then
                if a ≤ 8158676658501411 then
                  837571625258781
                else
                  if a ≤ 8162872131873753 then 40268687751247 else 462332151439627
              else
                if a ≤ 8403306064197471 then
                  if a ≤ 8316355130889687 then 595625246663393 else 228526207983721
                else
                  if a ≤ 8453140347750903 then 182873669632897 else 23412727516383

private def rejected (P Q x : ℕ) : Bool :=
  P%x != 0 || (P%(x*x) != 0 && Q%(x+1) != 0)

private def testTwo (a w P Q : ℕ) : Bool :=
  P%7 == 0 || [53,59].all fun x =>
    rejected P Q x || (decide (w*53*2000^2 ≤ 2*a*52*1999^2) &&
      (List.range 2000).all fun y => Nat.blt y (x+1) || rejected P Q y)

private def testOne (P Q : ℕ) : Bool :=
  P%7 == 0 || (List.range 2400).all fun x => Nat.blt x 49 || rejected P Q x

private def row (a w d h g : ℕ) (two : Bool) (j : ℕ) : Bool :=
  let P := ((d*h)%w+w*j)/g
  let Q := (2*a*P+d)/w
  if two then testTwo a w P Q else testOne P Q

private def accepts (u a w d : ℕ) : Bool :=
  let h := multiplier a
  let g := Nat.gcd (2*a) w
  let len := 10^21*g/(a*w)+1
  d%g != 0 || ((2*a*h+g)%w == 0 &&
    (decide (10^21*g < a*((d*h)%w)) ||
     (decide (10^21 ≤ a*2400^3) && (List.range len).all (row a w d h g false)) ||
     (u == 1 && (List.range len).all (row a w d h g true))))

private def checkPrefix (p u v y z c i : ℕ) : Bool :=
  let a := coreN p u v y z c i
  let w := coreS p u v y z c i
  decide (10^21 ≤ a*49^3) || [2,5,6,14,15,18].all (accepts u a w)

private def largeTest (p : ℕ) : Bool :=
    (List.range 6).all (fun u =>
     (List.range 4).all (fun v => (List.range 4).all (fun y =>
     (List.range 4).all (fun z => (List.range 4).all (fun c =>
     (List.range 4).all (fun i => checkPrefix p (3+u) (1+v) (1+y) (1+z) (1+c) (1+i)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest47 : PLift (largeTest 47 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest53 : PLift (largeTest 53 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest59 : PLift (largeTest 59 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest61 : PLift (largeTest 61 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest67 : PLift (largeTest 67 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest71 : PLift (largeTest 71 = true) :=
  ⟨by decide +kernel⟩

private lemma largeRow {p u v y z c i : ℕ}
    (hp : p ∈ [47,53,59,61,67,71]) (hu : u < 6) (hv : v < 4) (hy : y < 4) (hz : z < 4) (hc : c < 4) (hi : i < 4) :
    checkPrefix p (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) = true := by
  have h : largeTest p = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact largeTest47.down
    · exact largeTest53.down
    · exact largeTest59.down
    · exact largeTest61.down
    · exact largeTest67.down
    · exact largeTest71.down
  unfold largeTest at h
  simp only [List.all_eq_true,List.mem_range] at h
  exact h u hu v hv y hy z hz c hc i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def smallTest : PLift
    ((List.range 6).all (fun v => (List.range 5).all (fun y =>
     (List.range 5).all (fun z => (List.range 5).all (fun c =>
     (List.range 5).all (fun i => checkPrefix 47 1 (1+v) (1+y) (1+z) (1+c) (1+i)))))) = true) :=
  ⟨by decide +kernel⟩

private lemma smallRow {v y z c i : ℕ}
    (hv : v < 6) (hy : y < 5) (hz : z < 5) (hc : c < 5) (hi : i < 5) :
    checkPrefix 47 1 (1+v) (1+y) (1+z) (1+c) (1+i) = true := by
  have h := smallTest.down
  simp only [List.all_eq_true,List.mem_range] at h
  exact h v hv y hy z hz c hc i hi

private lemma modular {a m d u l P : ℕ} (eq : m ∣ 2*a*P+d)
    (modular : m ∣ 2*a*u+l) : (d*u)%m = (l*P)%m := by
  have h₁ : m ∣ 2*a*u*P+d*u := by
    rw [show 2*a*u*P+d*u = (2*a*P+d)*u by ring]
    exact dvd_mul_of_dvd_left eq _
  have h₂ : m ∣ 2*a*u*P+l*P := by
    rw [← Nat.add_mul]
    exact dvd_mul_of_dvd_left modular _
  exact Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)

private lemma consequence {v a w P Q d : ℕ}
    (ha : 0 < a) (hw : 0 < w) (bound : a*P < 10^21)
    (eq : w*Q = 2*a*P+d) (tab : accepts v a w d = true) :
    (10^21 ≤ a*2400^3 ∧ testOne P Q = true) ∨ (v = 1 ∧ testTwo a w P Q = true) := by
  let g := Nat.gcd (2*a) w
  let u := multiplier a
  have hd : g ∣ d := by
    rw [show d = w*Q - 2*a*P by rw [eq, Nat.add_sub_cancel_left]]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have e : w ∣ 2*a*P+d := by rw [← eq]; exact dvd_mul_right _ _
  unfold g at hd
  simp only [accepts, Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc] at tab
  have cong : (d*u)%w = (g*P)%w := modular e (Nat.dvd_of_mod_eq_zero tab.1)
  let j := g*P/w
  have hj : j < 10^21*g/(a*w)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < a*w)).2
    calc
      _ = a*(w*j) := by ring
      _ ≤ a*(g*P) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = a*P*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound.le
  have hP : ((d*u)%w+w*j)/g = P := by
    unfold j
    rw [cong, Nat.mod_add_div, Nat.mul_div_cancel_left _ hg]
  have hQ : (2*a*P+d)/w = Q := by rw [← eq, Nat.mul_div_cancel_left _ hw]
  rcases tab.2 with big | ⟨size,one⟩ | ⟨small,two⟩
  · exfalso
    apply not_le_of_gt big
    calc
      _ = a*((g*P)%w) := by rw [cong]
      _ ≤ a*(g*P) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
      _ = a*P*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound.le
  · have h := List.all_eq_true.mp one j (List.mem_range.mpr hj)
    change testOne (((d*u)%w+w*j)/g) ((2*a*(((d*u)%w+w*j)/g)+d)/w) = true at h
    rw [hP,hQ] at h
    exact Or.inl ⟨size,h⟩
  · have h := List.all_eq_true.mp two j (List.mem_range.mpr hj)
    change testTwo a w (((d*u)%w+w*j)/g) ((2*a*(((d*u)%w+w*j)/g)+d)/w) = true at h
    rw [hP,hQ] at h
    exact Or.inr ⟨small,h⟩

private lemma passes {x e P Q : ℕ} (he : 1 ≤ e)
    (hp : x^e ∣ P) (hq : sigmaPE x e ∣ Q) : rejected P Q x = false := by
  have h : x ∣ P := dvd_trans (dvd_pow_self _ (by omega : e ≠ 0)) hp
  unfold rejected
  rw [Nat.mod_eq_zero_of_dvd h,bne_self_eq_false,Bool.false_or]
  by_cases eq : e = 1
  · rw [eq,sigmaPE,sigmaPE,pow_one,Nat.add_comm] at hq
    rw [Nat.mod_eq_zero_of_dvd hq,bne_self_eq_false,Bool.and_false]
  · have h2 : x*x ∣ P := by
      rw [← pow_two]
      exact dvd_trans (pow_dvd_pow x (by omega : 2 ≤ e)) hp
    rw [Nat.mod_eq_zero_of_dvd h2,bne_self_eq_false,Bool.false_and]

private lemma compareRatios {a w q r s j k l A B C : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hq : A+1 ≤ q) (hr : B+1 ≤ r) (hs : C+1 ≤ s)
    (ab : 2*a*(q^j*r^k*s^l) < w*(sigmaPE q j*sigmaPE r k*sigmaPE s l))
    (cap : w*((A+1)*(B+1)*(C+1)) ≤ 2*a*(A*B*C)) : False := by
  have rel : (A*B*C)*(sigmaPE q j*sigmaPE r k*sigmaPE s l) ≤
      ((A+1)*(B+1)*(C+1))*(q^j*r^k*s^l) := by
    have t := Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound hq j) (sigma_bound hr k))
      (sigma_bound hs l)
    convert t using 1 <;> ring
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_right ab (by positivity : 0 < A*B*C))
  calc
    _ = w*((A*B*C)*(sigmaPE q j*sigmaPE r k*sigmaPE s l)) := by ring
    _ ≤ w*(((A+1)*(B+1)*(C+1))*(q^j*r^k*s^l)) := Nat.mul_le_mul_left _ rel
    _ = w*((A+1)*(B+1)*(C+1))*(q^j*r^k*s^l) := by ring
    _ ≤ 2*a*(A*B*C)*(q^j*r^k*s^l) := Nat.mul_le_mul_right _ cap
    _ = _ := by ring

private lemma oneTrial {a q P Q : ℕ}
    (lo : 49 ≤ q) (lower : q^3 ≤ P) (ok : rejected P Q q = false)
    (n7 : ¬ 7 ∣ P) (bound : a*P < 10^21)
    (cut : 10^21 ≤ a*2400^3) (h : testOne P Q = true) : False := by
  have hi : q < 2400 := by
    by_contra! ge
    exact not_le_of_gt bound (cut.trans
      (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left ge 3).trans lower)))
  rw [Nat.dvd_iff_mod_eq_zero] at n7
  rw [testOne,Bool.or_eq_true,beq_iff_eq] at h
  have e := List.all_eq_true.mp (h.resolve_left n7) q (List.mem_range.mpr hi)
  rw [ok,Bool.or_false,Nat.blt_eq] at e
  exact (not_lt_of_ge lo) e

private lemma twoTrials {q r s j k l a w : ℕ} (mem : q ∈ [53,59])
    (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (n7 : ¬ 7 ∣ q^j*r^k*s^l)
    (ab : 2*a*(q^j*r^k*s^l) < w*(sigmaPE q j*sigmaPE r k*sigmaPE s l))
    (hq : rejected (q^j*r^k*s^l) (sigmaPE q j*sigmaPE r k*sigmaPE s l) q = false)
    (hr' : rejected (q^j*r^k*s^l) (sigmaPE q j*sigmaPE r k*sigmaPE s l) r = false)
    (h : testTwo a w (q^j*r^k*s^l) (sigmaPE q j*sigmaPE r k*sigmaPE s l) = true) : False := by
  rw [Nat.dvd_iff_mod_eq_zero] at n7
  rw [testTwo,Bool.or_eq_true,beq_iff_eq] at h
  have t := List.all_eq_true.mp (h.resolve_left n7) q mem
  rw [hq,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  have hi : r < 2000 := by
    by_contra! he
    have low : 53 ≤ q := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    apply compareRatios (by decide : 0 < 52) (by decide : 0 < 1999)
      (by decide : 0 < 1999) low he (by omega) ab
    convert t.1 using 1 <;> ring
  have e := List.all_eq_true.mp t.2 r (List.mem_range.mpr hi)
  rw [hr',Bool.or_false,Nat.blt_eq] at e
  omega

private lemma atLeast {p : ℕ} (hp : p ∈ [47,53,59,61,67,71]) : 47 ≤ p := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

set_option maxHeartbeats 600000 in
private lemma prefixCheck {p u v y z c i : ℕ}
    (hp : p ∈ [47,53,59,61,67,71]) (only : u = 1 → p = 47)
    (hu : 1 ≤ u) (ne : u ≠ 2) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hc : 1 ≤ c) (hi : 1 ≤ i)
    (bound : coreN p u v y z c i * 49^3 < 10^21) : checkPrefix p u v y z c i = true := by
  have low {a b d e f g : ℕ}
      (ha : a ≤ u) (hb : b ≤ v) (hd : d ≤ y) (he : e ≤ z)
      (hf : f ≤ c) (hg : g ≤ i) :
      3^2*7^a*19^b*23^d*29^e*43^f*47^g*49^3 < 10^21 := by
    apply lt_of_le_of_lt _ bound
    unfold coreN
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hd))
        (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by decide) hf))
        ((Nat.pow_le_pow_right (by decide : 0 < 47) hg).trans (Nat.pow_le_pow_left (atLeast hp) i)))
  by_cases one : u = 1
  · have ep := only one
    have maxv : v < 7 := by
      by_contra! h
      exact not_le_of_gt (low hu h hy hz hc hi) (by decide)
    have maxy : y < 6 := by
      by_contra! h
      exact not_le_of_gt (low hu hv h hz hc hi) (by decide)
    have maxz : z < 6 := by
      by_contra! h
      exact not_le_of_gt (low hu hv hy h hc hi) (by decide)
    have maxc : c < 6 := by
      by_contra! h
      exact not_le_of_gt (low hu hv hy hz h hi) (by decide)
    have maxi : i < 6 := by
      by_contra! h
      exact not_le_of_gt (low hu hv hy hz hc h) (by decide)
    subst p u
    obtain ⟨dv,rfl⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨dy,rfl⟩ := Nat.exists_eq_add_of_le hy
    obtain ⟨dz,rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨dc,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨di,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact smallRow (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hu3 : 3 ≤ u := by omega
    have maxu : u < 9 := by
      by_contra! h
      exact not_le_of_gt (low h hv hy hz hc hi) (by decide)
    have maxv : v < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu3 h hy hz hc hi) (by decide)
    have maxy : y < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu3 hv h hz hc hi) (by decide)
    have maxz : z < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu3 hv hy h hc hi) (by decide)
    have maxc : c < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu3 hv hy hz h hi) (by decide)
    have maxi : i < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu3 hv hy hz hc h) (by decide)
    obtain ⟨du,rfl⟩ := Nat.exists_eq_add_of_le hu3
    obtain ⟨dv,rfl⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨dy,rfl⟩ := Nat.exists_eq_add_of_le hy
    obtain ⟨dz,rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨dc,rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨di,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact largeRow hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma notSeven {p e : ℕ} (pp : p.Prime) (hp : 7 < p) : ¬ 7 ∣ p^e :=
  ndvd_pow (by decide) pp (by omega)

private lemma gapList {d : ℕ} (h : gap d = true) : d ∈ [2,5,6,14,15,18] ∧ 0 < d := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  constructor
  · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  · omega

private lemma badSeven {N S : ℕ} (d : 19 ∣ N) (bad : gap (S-2*N) = true) :
    ¬ 19 ∣ S := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq] at bad
  omega

set_option maxHeartbeats 700000 in
private lemma avoidGap {p q r s u v y z c i j k l : ℕ}
    (shape : p ∈ [47,53,59,61,67,71]) (only : u = 1 → p = 47 ∧ q ∈ [53,59])
    (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc : 1 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z c i j k l < 10^21)
    (div : 798399 ∣ value p q r s u v y z c i j k l) :
    gap (total p q r s u v y z c i j k l - 2*value p q r s u v y z c i j k l) = false := by
  have hp := atLeast shape
  have hq' : 49 ≤ q := by omega
  have dr : ¬ 7 ∣ r^k := notSeven pr (by omega)
  have ds : ¬ 7 ∣ s^l := notSeven ps (by omega)
  have dq : ¬ 7 ∣ q^j := notSeven pq (by omega)
  by_contra! h
  have bad : gap (total p q r s u v y z c i j k l -
      2*value p q r s u v y z c i j k l) = true := by simpa using h
  have ne : u ≠ 2 := by
    intro e
    apply badSeven (dvd_trans (by decide : 19 ∣ 798399) div) bad
    rw [e]
    have hd : 19 ∣ sigmaPE 7 2 := by decide
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  let a := coreN p u v y z c i
  let w := coreS p u v y z c i
  let P := q^j*r^k*s^l
  let Q := sigmaPE q j*sigmaPE r k*sigmaPE s l
  have n7 : ¬ 7 ∣ P := ndvd_mul2 (by decide) (ndvd_mul2 (by decide) dq dr) ds
  have ha : 0 < a := by
    have hpp : 0 < p := by omega
    unfold a coreN
    positivity
  have lower : q^3 ≤ P := by
    rw [show q^3 = q*q*q by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (grows pq.pos hj)
      (le_trans (by omega) (grows pr.pos hk))) (le_trans (by omega) (grows ps.pos hl))
  have val : value p q r s u v y z c i j k l = a*P := by unfold value a coreN P; ring
  have sig : total p q r s u v y z c i j k l = w*Q := by unfold total w coreS Q; ring
  rw [val] at bound
  have upper : a*49^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left hq' 3).trans lower)) bound
  have checked := prefixCheck shape (fun e => (only e).1) hu ne hv hy hz hc hi upper
  change (decide (10^21 ≤ a*49^3) ||
    [2,5,6,14,15,18].all (accepts u a w)) = true at checked
  rw [Bool.or_eq_true,decide_eq_true_eq] at checked
  rw [sig,val,← Nat.mul_assoc 2 a P] at bad
  obtain ⟨mem,pos⟩ := gapList bad
  have ab : 2*a*P < w*Q := by omega
  have hw : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega,Nat.zero_mul] at ab
    omega
  have entry := List.all_eq_true.mp (checked.resolve_left (not_le_of_gt upper)) _ mem
  have qok : rejected P Q q = false :=
    passes hj (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rcases consequence ha hw bound (Nat.add_sub_of_le ab.le).symm entry with ⟨size,one⟩|⟨small,two⟩
  · exact oneTrial hq' lower qok n7 bound size one
  · apply twoTrials (only small).2 hr hs n7 ab qok _ two
    exact passes hk (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

private lemma noFixed {p u v y z c₀ : ℕ} (pp : p.Prime) (hp : 47 ≤ p) :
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
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (shape : p ∈ [47,53,59,61,67,71]) (only : u = 1 → p = 47 ∧ q ∈ [53,59])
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
    le_trans (by decide : 25000000 ≤ 798399*43) (Nat.mul_le_mul hb (grows pm.pos hc₀))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 33 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 798399 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap shape only pq pr ps hq hr hs hu hv hy hz hc₀ hi hj hk hl bound hd)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end MiddleAfterFortyThree

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro closes
  rintro ⟨hOne,hMany,h47⟩ xs ys hm hsort
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,y⟩, _ | ⟨⟨a4,z⟩, _ | ⟨⟨a5,c₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hz⟩, ⟨-, rfl, hc₀⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, hp2, pp, oddp, hi,
    hq, hq2, pq, oddq, hj,
    hr, hr2, pr, oddr, hk,
    hs, hs2, ps, odds, hl, -⟩ := hyList
  by_cases large : u = 1 ∧ 53 ≤ p
  · obtain ⟨e,top⟩ := large
    subst u
    refine hOne [(3,2),(7,1),(19,v),(23,y),(29,z),(43,c₀)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨?_, ?_, rfl⟩ hsort
    · norm_num [hv,hy,hz,hc₀]
    · exact ⟨top,hp2,pp,oddp,hi,hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
  by_cases top : 73 ≤ p
  · have hu2 : 2 ≤ u := by omega
    refine hMany [(3,2),(7,u),(19,v),(23,y),(29,z),(43,c₀)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨?_, ?_, rfl⟩ hsort
    · norm_num [hu2,hv,hy,hz,hc₀]
    · exact ⟨top,hp2,pp,oddp,hi,hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
  have shape : p ∈ [47,53,59,61,67,71] := by
    have h : (List.range 73).all (fun x =>
        Nat.blt x 45 || decide (¬ Nat.Prime x) || decide (x ∈ [47,53,59,61,67,71])) = true :=
      by decide +kernel
    have m := List.all_eq_true.mp h _ (List.mem_range.mpr (by omega : p < 73))
    simp only [Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq] at m
    exact m.resolve_left (not_or.mpr ⟨not_lt_of_ge hp, not_not.mpr pp⟩)
  have low := MiddleAfterFortyThree.atLeast shape
  have whenOne : u = 1 → p = 47 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
    omega
  by_cases tail : u = 1 ∧ 61 ≤ q
  · obtain ⟨hu1,cut⟩ := tail
    have e := whenOne hu1
    subst u p
    refine h47 [(3,2),(7,1),(19,v),(23,y),(29,z),(43,c₀),(47,i)] [(q,j),(r,k),(s,l)]
      ⟨?_, ?_, rfl⟩ hsort
    · norm_num [hv,hy,hz,hc₀]
      exact hi
    · exact ⟨cut,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
  have only : u = 1 → p = 47 ∧ q ∈ [53,59] := by
    intro e
    refine ⟨whenOne e, ?_⟩
    have h : (List.range 61).all (fun x =>
        Nat.blt x 49 || decide (¬ Nat.Prime x) || decide (x ∈ [53,59])) = true :=
      by decide +kernel
    have m := List.all_eq_true.mp h _ (List.mem_range.mpr (by omega : q < 61))
    simp only [Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq] at m
    exact m.resolve_left (not_or.mpr ⟨by omega, not_not.mpr pq⟩)
  suffices h : ∀ N : ℕ, N = MiddleAfterFortyThree.value p q r s u v y z c₀ i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [MiddleAfterFortyThree.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact MiddleAfterFortyThree.notWeird pp pq pr ps low hq hr hs
    hu hv hy hz hc₀ hi hj hk hl shape only hN hweird
