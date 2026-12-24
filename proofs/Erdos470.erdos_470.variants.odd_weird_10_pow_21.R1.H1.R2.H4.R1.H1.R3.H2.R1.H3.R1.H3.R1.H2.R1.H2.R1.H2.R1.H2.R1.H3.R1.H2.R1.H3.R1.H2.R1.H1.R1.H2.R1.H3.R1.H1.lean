import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# The split after 3² · 7ᵘ · 19ᵛ · 23ʸ · 29ᶻ · 47ᶜ

Credit: @sturdy4days. This case falls under Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906). Use both hypotheses at cutoff 63,
and both hypotheses fixing the next prime at 53 or 59 when u = 1.
For the related sibling at cutoff 63 with u = 1, see @para1lel's
contribution in PR #288876.

For the remaining cases write n = aP, where a consists of the first
seven prime powers, ending at p = 53, 59 or 61. If u = 1, then p = 61.
Write P = qʲrᵏsˡ for the final three prime powers and let w = σ(a),
Q = σ(P). The proper divisors of 798399 represent all sums from 46
through 699155. Coprime residue representatives and digit expansions
extend this interval through half the number. Only 2, 5, 6, 14, 15
and 18 remain as possible gaps D = wQ − 2aP. Since 19 divides σ(7²)
and n, we may exclude u = 2.

Bound a using a · 55³ < 10²¹. For each remaining a and gap D, take
g = gcd(2a,w). We need g ∣ D. A checked multiplier h with w ∣ 2ah+g
then gives gP ≡ Dh modulo w. Test the remaining progression using
7 ∤ P. If 10²¹ ≤ a · 2300³, we have 55 ≤ q < 2300 and q ∣ P.
Otherwise, bounds on σ(P)/P give q < 150 and r < 420. For x equal
to q or r, we have x ∣ P and either x² ∣ P or x+1 ∣ Q.

The modular calculation develops our argument for sixth prime 43.
The subset-sum and digit arguments adapt @sturdy4days' work at
https://lefttosolve.com/r/96422 and https://lefttosolve.com/r/96592.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace MiddleAfterFortySeven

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

private def coreN (p u v y z c i : ℕ) : ℕ :=
  3^2*7^u*19^v*23^y*29^z*47^c*p^i

private def coreS (p u v y z c i : ℕ) : ℕ :=
  sigmaPE 3 2*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 29 z*sigmaPE 47 c*sigmaPE p i

/-- A proposed multiplier at each relevant value of the fixed product.
The modular identity itself is checked below. -/
private def multiplier (a : ℕ) : ℕ :=
  if a ≤ 418423022980011 then
    if a ≤ 40490296704837 then
      if a ≤ 4049258571477 then
        if a ≤ 826332585813 then
          if a ≤ 108484060923 then
            if a ≤ 43491188727 then
              if a ≤ 2289009933 then 183902227 else 549844993
            else
              if a ≤ 66381288057 then
                5389007343
              else
                if a ≤ 97451783541 then 3679483451 else 1619864117
          else
            if a ≤ 682162484787 then
              if a ≤ 112161486717 then
                11282331523
              else
                if a ≤ 139629605913 then 1774667407 else 16457109293
            else
              if a ≤ 759388426461 then
                52181013731
              else
                if a ≤ 785130407019 then 76188961189 else 20781345307
        else
          if a ≤ 2061197157537 then
            if a ≤ 1261244473083 then
              if a ≤ 1210886254557 then 67219233763 else 121886949941
            else
              if a ≤ 1851583887279 then
                108418115129
              else
                if a ≤ 1925057353653 then 6686977147 else 170118030743
          else
            if a ≤ 2826101722689 then
              if a ≤ 2131068247623 then
                129868740817
              else
                if a ≤ 2652962512347 then 52016488213 else 179950424119
            else
              if a ≤ 3146037766767 then
                222375438073
              else
                if a ≤ 3252683114793 then 85641389087 else 171612742043
      else
        if a ≤ 19782712058823 then
          if a ≤ 6841850689737 then
            if a ≤ 5056422941997 then
              if a ≤ 4580233826427 then 403072887733 else 310857214003
            else
              if a ≤ 5098750863381 then
                530131758811
              else
                if a ≤ 6400559594457 then 467048515663 else 468994314943
          else
            if a ≤ 14428380102759 then
              if a ≤ 8517405960693 then
                67407475387
              else
                if a ≤ 12961087210953 then 812555629247 else 1014350104049
            else
              if a ≤ 14917477733361 then
                792451511911
              else
                if a ≤ 15700319130447 then 138492028633 else 1668816073297
        else
          if a ≤ 32061636784989 then
            if a ≤ 23006838836583 then
              if a ≤ 22022264367369 then
                689935735039
              else
                if a ≤ 22768781803551 then 1559098630441 else 2462022606577
            else
              if a ≤ 23963644988577 then
                895700848023
              else
                if a ≤ 27850383854811 then 498820200981 else 2090520810019
          else
            if a ≤ 35691256043667 then
              if a ≤ 35115701382153 then
                1338598222847
              else
                if a ≤ 35180093858301 then 2281257394691 else 627612168973
            else
              if a ≤ 36576089719407 then
                1875043086073
              else
                if a ≤ 39162745993203 then 2607935913197 else 159567276043
    else
      if a ≤ 147863775038049 then
        if a ≤ 76935912858063 then
          if a ≤ 55826663255937 then
            if a ≤ 47892954828159 then
              if a ≤ 44803917161199 then 1521763846009 else 2805285907849
            else
              if a ≤ 50406287734593 then
                4031189836087
              else
                if a ≤ 53695932731091 then 3416863562701 else 3725958056823
          else
            if a ≤ 59774717568573 then
              if a ≤ 57388068228267 then
                328648409573
              else
                if a ≤ 59333426473293 then 2909850389587 else 845610739267
            else
              if a ≤ 61800979181067 then
                5977788034373
              else
                if a ≤ 73864061527977 then 5425413082783 else 4524607195481
        else
          if a ≤ 96876266404239 then
            if a ≤ 91235095236243 then
              if a ≤ 81956949957981 then
                2332905466211
              else
                if a ≤ 87024442702113 then 4174713968407 else 6301774513037
            else
              if a ≤ 94327810328997 then
                1106366929003
              else
                if a ≤ 96072035897943 then 2867576912737 else 3222673292569
          else
            if a ≤ 129995163105003 then
              if a ≤ 117428498572833 then
                3509518095127
              else
                if a ≤ 121610632294683 then 1256366433877 else 13369234728997
            else
              if a ≤ 132826780966383 then
                8996761555577
              else
                if a ≤ 146636265317913 then 3957499992207 else 2759255919959
      else
        if a ≤ 260470230276123 then
          if a ≤ 233981732281941 then
            if a ≤ 185616228239253 then
              if a ≤ 161830713253167 then 8398178233 else 3630273414747
            else
              if a ≤ 198413670002373 then
                21836507869067
              else
                if a ≤ 215270989842069 then 12757785019739 else 6104561441051
          else
            if a ≤ 246260657008107 then
              if a ≤ 237651878273859 then
                23253723269949
              else
                if a ≤ 239641290578907 then 1183496590613 else 11584255096613
            else
              if a ≤ 247004772860097 then
                5685395576503
              else
                if a ≤ 247764724157853 then 24005107325347 else 18019208703317
        else
          if a ≤ 308441799461817 then
            if a ≤ 274139221952421 then
              if a ≤ 269299729607517 then
                20872325396323
              else
                if a ≤ 273742059966669 then 27604305757139 else 9582596888171
            else
              if a ≤ 283432076933859 then
                29780738313949
              else
                if a ≤ 300826300939479 then 1877897576929 else 24935245496623
          else
            if a ≤ 401716477597869 then
              if a ≤ 375871529117637 then
                722413964683
              else
                if a ≤ 377633016072963 then 21791217109757 else 41948984789939
            else
              if a ≤ 415333985313051 then
                31364810681941
              else
                if a ≤ 417352892073957 then 5530850325163 else 12445906962661
  else
    if a ≤ 1734353069104971 then
      if a ≤ 1020222721890729 then
        if a ≤ 668421783307719 then
          if a ≤ 529157293241409 then
            if a ≤ 437129937895077 then
              if a ≤ 432606854267469 then 2453298875987 else 260464491883
            else
              if a ≤ 455309254782963 then
                38223054728429
              else
                if a ≤ 519561763602273 then 2979799098967 else 11352796539959
          else
            if a ≤ 638645666653701 then
              if a ≤ 573698649705867 then
                26020499352773
              else
                if a ≤ 609171098914791 then 24439301454961 else 39896935961291
            else
              if a ≤ 660294672302979 then
                64683198735229
              else
                if a ≤ 667198326260907 then 2386553070053 else 58566154155089
        else
          if a ≤ 807661131789519 then
            if a ≤ 694945704668733 then
              if a ≤ 678133864829673 then 63731797167967 else 31852124905027
            else
              if a ≤ 744092173870857 then
                7078273208063
              else
                if a ≤ 769315637391903 then 48904035673897 else 14087633111923
          else
            if a ≤ 929787466764681 then
              if a ≤ 851274426062781 then
                42517395700291
              else
                if a ≤ 909966141735021 then 1442210188531 else 33396452489471
            else
              if a ≤ 957719466957267 then
                17532373083853
              else
                if a ≤ 1018355340082437 then 20410744797643 else 38798048235679
      else
        if a ≤ 1388895690016611 then
          if a ≤ 1135719633802887 then
            if a ≤ 1060706601862803 then
              if a ≤ 1035046425266343 then 109978354585137 else 14165506323341
            else
              if a ≤ 1090373296337073 then
                105006624105767
              else
                if a ≤ 1127335102992567 then 64283030407873 else 83939554424593
          else
            if a ≤ 1299313597674771 then
              if a ≤ 1174218604440273 then
                13136127696967
              else
                if a ≤ 1185695850343347 then 52124787015853 else 110038202887181
            else
              if a ≤ 1319925569250141 then
                110935877930851
              else
                if a ≤ 1364668808885739 then 91975729676069 else 77647347365981
        else
          if a ≤ 1653464411340147 then
            if a ≤ 1506896928894483 then
              if a ≤ 1403417169031563 then
                85245391093957
              else
                if a ≤ 1461782344303197 then 71079104904803 else 47958757329677
            else
              if a ≤ 1557182049201639 then
                83697831181169
              else
                if a ≤ 1618973234422173 then 105989282229667 else 161253556652653
          else
            if a ≤ 1698873415143471 then
              if a ≤ 1664253978619743 then
                131525675986537
              else
                if a ≤ 1677489034052349 then 162183418278659 else 178894330331321
            else
              if a ≤ 1720669367725497 then
                79260505715503
              else
                if a ≤ 1733466809488617 then 155312652755423 else 178446340735621
    else
      if a ≤ 3526708336545807 then
        if a ≤ 2523708838361277 then
          if a ≤ 2105784106576353 then
            if a ≤ 1825368682060917 then
              if a ≤ 1792228396250943 then 174058316177737 else 27050276113723
            else
              if a ≤ 1840649061680541 then
                172160997036451
              else
                if a ≤ 1916194419766683 then 182298980401877 else 9197431506647
          else
            if a ≤ 2310602013598977 then
              if a ≤ 2142057784311333 then
                54110949102827
              else
                if a ≤ 2231141472883827 then 47452370782573 else 57342263233783
            else
              if a ≤ 2376751548781449 then
                18248522610559
              else
                if a ≤ 2469908098995057 then 59013745100263 else 234525684908483
        else
          if a ≤ 2786089041040347 then
            if a ≤ 2674847736316413 then
              if a ≤ 2643431112510741 then
                117850080396251
              else
                if a ≤ 2645817761851047 then 237043029333553 else 14284760072707
            else
              if a ≤ 2697239206728549 then
                54898068604459
              else
                if a ≤ 2735506499540913 then 204652369159207 else 94444050513173
          else
            if a ≤ 3074783551810173 then
              if a ≤ 2809411725722931 then
                202226018345261
              else
                if a ≤ 2921470244517699 then 188611235528509 else 17660808014467
            else
              if a ≤ 3385896025467753 then
                298441917105247
              else
                if a ≤ 3405426458612157 then 247286161795523 else 161880081993113
      else
        if a ≤ 4678952483154033 then
          if a ≤ 4252451694219477 then
            if a ≤ 3769859730045087 then
              if a ≤ 3619339014870873 then 316310575855567 else 360248309741993
            else
              if a ≤ 3851976648025107 then
                122234496364813
              else
                if a ≤ 4090148806999311 then 171242742537881 else 460677037200283
          else
            if a ≤ 4505707753206597 then
              if a ≤ 4288049476103421 then
                470783387815171
              else
                if a ≤ 4445652913356879 then 6591841645529 else 415240330222603
            else
              if a ≤ 4515385687203321 then
                99428131187951
              else
                if a ≤ 4553184520999233 then 8493304367927 else 94026114277607
        else
          if a ≤ 5208645217095999 then
            if a ≤ 4948934375246337 then
              if a ≤ 4693090684341843 then
                360808044890957
              else
                if a ≤ 4707529758999207 then 10695479652913 else 93264794327543
            else
              if a ≤ 5116694862542823 then
                244786615580017
              else
                if a ≤ 5201099139366711 then 459612333532481 else 393521670881609
          else
            if a ≤ 5667815206091367 then
              if a ≤ 5382870618938337 then
                91244971939543
              else
                if a ≤ 5385209461743321 then 117956758943311 else 54912790279153
            else
              if a ≤ 5715699717850101 then
                379725641816891
              else
                if a ≤ 5753996430068817 then 334705444871623 else 90494056201717

private def firsts : List ℕ := [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private lemma firstMem {x : ℕ} (lo : 63 ≤ x) (hi : x < 150) (px : x.Prime) : x ∈ firsts := by
  have h : (List.range 150).all (fun n =>
      Nat.blt n 63 || decide (¬ Nat.Prime n) || decide (n ∈ firsts)) = true :=
    by decide +kernel
  have t := List.all_eq_true.mp h _ (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq] at t
  rcases t with (lt|hn)|mem
  · exact ((not_lt_of_ge lo) lt).elim
  · exact (hn px).elim
  · exact mem

private def rejected (P Q x : ℕ) : Bool :=
  P%x != 0 || (P%(x*x) != 0 && Q%(x+1) != 0)

private def testTwo (P Q : ℕ) : Bool :=
  P%7 == 0 || firsts.all fun x =>
    rejected P Q x || (List.range 420).all fun y =>
      Nat.blt y (x+1) || rejected P Q y

private def testOne (P : ℕ) : Bool :=
  P%7 == 0 || (List.range 2300).all fun x => Nat.blt x 55 || P%x != 0

private def row (a w d h g : ℕ) (two : Bool) (j : ℕ) : Bool :=
  let P := ((d*h)%w+w*j)/g
  let Q := (2*a*P+d)/w
  if two then testTwo P Q else testOne P

private def accepts (p a w d : ℕ) : Bool :=
  let h := multiplier a
  let g := Nat.gcd (2*a) w
  let len := 10^21*g/(a*w)+1
  d%g != 0 || ((2*a*h+g)%w == 0 &&
    (decide (10^21*g < a*((d*h)%w)) ||
     (decide (10^21 ≤ a*2300^3) && (List.range len).all (row a w d h g false)) ||
     (Nat.blt 60 p && decide (w*150^3 ≤ 2*a*149^3) &&
       decide (w*63*420^2 ≤ 2*a*62*419^2) &&
       (List.range len).all (row a w d h g true))))

private def checkPrefix (p u v y z c i : ℕ) : Bool :=
  let a := coreN p u v y z c i
  let w := coreS p u v y z c i
  decide (10^21 ≤ a*55^3) || [2,5,6,14,15,18].all (accepts p a w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def largeTest : PLift
    ([53,59,61].all (fun p => (List.range 6).all (fun u => 
     (List.range 4).all (fun v => (List.range 4).all (fun y => 
     (List.range 4).all (fun z => (List.range 3).all (fun c => 
     (List.range 3).all (fun i => checkPrefix p (3+u) (1+v) (1+y) (1+z) (1+c) (1+i)))))))) = true) :=
  ⟨by decide +kernel⟩

private lemma largeRow {p u v y z c i : ℕ}
    (hp : p ∈ [53,59,61]) (hu : u < 6) (hv : v < 4) (hy : y < 4) (hz : z < 4) (hc : c < 3) (hi : i < 3) :
    checkPrefix p (3+u) (1+v) (1+y) (1+z) (1+c) (1+i) = true := by
  have h := largeTest.down
  simp only [List.all_eq_true,List.mem_range] at h
  exact h p hp u hu v hv y hy z hz c hc i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def smallTest : PLift
    ((List.range 6).all (fun v => (List.range 5).all (fun y => 
     (List.range 5).all (fun z => (List.range 4).all (fun c => 
     (List.range 4).all (fun i => checkPrefix 61 1 (1+v) (1+y) (1+z) (1+c) (1+i)))))) = true) :=
  ⟨by decide +kernel⟩

private lemma smallRow {v y z c i : ℕ}
    (hv : v < 6) (hy : y < 5) (hz : z < 5) (hc : c < 4) (hi : i < 4) :
    checkPrefix 61 1 (1+v) (1+y) (1+z) (1+c) (1+i) = true := by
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

private lemma consequence {p a w P Q d : ℕ}
    (ha : 0 < a) (hw : 0 < w) (bound : a*P < 10^21)
    (eq : w*Q = 2*a*P+d) (tab : accepts p a w d = true) :
    (10^21 ≤ a*2300^3 ∧ testOne P = true) ∨
      (60 < p ∧ w*150^3 ≤ 2*a*149^3 ∧ w*63*420^2 ≤ 2*a*62*419^2 ∧
        testTwo P Q = true) := by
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
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.blt_eq,
    or_assoc, and_assoc] at tab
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
  rcases tab.2 with big | ⟨size,one⟩ | ⟨lo,cut1,cut2,two⟩
  · exfalso
    apply not_le_of_gt big
    calc
      _ = a*((g*P)%w) := by rw [cong]
      _ ≤ a*(g*P) := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
      _ = a*P*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound.le
  · have h := List.all_eq_true.mp one j (List.mem_range.mpr hj)
    change testOne (((d*u)%w+w*j)/g) = true at h
    rw [hP] at h
    exact Or.inl ⟨size,h⟩
  · have h := List.all_eq_true.mp two j (List.mem_range.mpr hj)
    change testTwo (((d*u)%w+w*j)/g) ((2*a*(((d*u)%w+w*j)/g)+d)/w) = true at h
    rw [hP,hQ] at h
    exact Or.inr ⟨lo,cut1,cut2,h⟩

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

private lemma oneTrial {a q P : ℕ}
    (lo : 55 ≤ q) (lower : q^3 ≤ P) (div : q ∣ P)
    (n7 : ¬ 7 ∣ P) (bound : a*P < 10^21)
    (cut : 10^21 ≤ a*2300^3) (h : testOne P = true) : False := by
  have hi : q < 2300 := by
    by_contra! ge
    exact not_le_of_gt bound (cut.trans
      (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left ge 3).trans lower)))
  rw [Nat.dvd_iff_mod_eq_zero] at n7
  rw [testOne,Bool.or_eq_true,beq_iff_eq] at h
  have e := List.all_eq_true.mp (h.resolve_left n7) q (List.mem_range.mpr hi)
  rw [Nat.mod_eq_zero_of_dvd div,bne_self_eq_false,Bool.or_false,Nat.blt_eq] at e
  exact (not_lt_of_ge lo) e

private lemma twoTrials {P Q q r : ℕ} (n7 : ¬ 7 ∣ P) (pq : q.Prime)
    (lo : 63 ≤ q) (hi : q < 150) (hr : q+2 ≤ r) (hi' : r < 420)
    (hq : rejected P Q q = false) (hr' : rejected P Q r = false)
    (h : testTwo P Q = true) : False := by
  rw [Nat.dvd_iff_mod_eq_zero] at n7
  rw [testTwo,Bool.or_eq_true,beq_iff_eq] at h
  have t := List.all_eq_true.mp (h.resolve_left n7) q (firstMem lo hi pq)
  rw [hq,Bool.false_or] at t
  have e := List.all_eq_true.mp t r (List.mem_range.mpr hi')
  rw [hr',Bool.or_false,Nat.blt_eq] at e
  omega

private lemma atLeast {p : ℕ} (hp : p ∈ [53,59,61]) : 53 ≤ p := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

set_option maxHeartbeats 600000 in
private lemma prefixCheck {p u v y z c i : ℕ}
    (hp : p ∈ [53,59,61]) (only : u = 1 → p = 61)
    (hu : 1 ≤ u) (ne : u ≠ 2) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hc : 1 ≤ c) (hi : 1 ≤ i)
    (bound : coreN p u v y z c i * 55^3 < 10^21) : checkPrefix p u v y z c i = true := by
  have low {a b d e f g : ℕ}
      (ha : a ≤ u) (hb : b ≤ v) (hd : d ≤ y) (he : e ≤ z)
      (hf : f ≤ c) (hg : g ≤ i) :
      3^2*7^a*19^b*23^d*29^e*47^f*53^g*55^3 < 10^21 := by
    apply lt_of_le_of_lt _ bound
    unfold coreN
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hd))
        (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by decide) hf))
        ((Nat.pow_le_pow_right (by decide : 0 < 53) hg).trans (Nat.pow_le_pow_left (atLeast hp) i)))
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
    have maxc : c < 5 := by
      by_contra! h
      exact not_le_of_gt (low hu hv hy hz h hi) (by decide)
    have maxi : i < 5 := by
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
    have maxc : c < 4 := by
      by_contra! h
      exact not_le_of_gt (low hu3 hv hy hz h hi) (by decide)
    have maxi : i < 4 := by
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

private lemma applyTwo {p q r s j k l a w : ℕ}
    (pq : q.Prime) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (n7 : ¬ 7 ∣ q^j*r^k*s^l)
    (ab : 2*a*(q^j*r^k*s^l) < w*(sigmaPE q j*sigmaPE r k*sigmaPE s l))
    (lo : 60 < p) (cut : w*150^3 ≤ 2*a*149^3)
    (cut' : w*63*420^2 ≤ 2*a*62*419^2)
    (test : testTwo (q^j*r^k*s^l) (sigmaPE q j*sigmaPE r k*sigmaPE s l) = true) :
    False := by
  have low : 63 ≤ q := by omega
  have hi : q < 150 := by
    by_contra! h
    exact compareRatios (by decide : 0 < 149) (by decide : 0 < 149)
      (by decide : 0 < 149) h (by omega) (by omega) ab cut
  have hi' : r < 420 := by
    by_contra! h
    apply compareRatios (by decide : 0 < 62) (by decide : 0 < 419)
      (by decide : 0 < 419) low h (by omega) ab
    convert cut' using 1 <;> ring
  apply twoTrials n7 pq low hi hr hi' _ _ test
  · exact passes hj (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact passes hk (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

set_option maxHeartbeats 700000 in
private lemma avoidGap {p q r s u v y z c i j k l : ℕ}
    (shape : p ∈ [53,59,61]) (only : u = 1 → p = 61)
    (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc : 1 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z c i j k l < 10^21)
    (div : 798399 ∣ value p q r s u v y z c i j k l) :
    gap (total p q r s u v y z c i j k l - 2*value p q r s u v y z c i j k l) = false := by
  have hp := atLeast shape
  have hq' : 55 ≤ q := by omega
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
  have upper : a*55^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left a ((Nat.pow_le_pow_left hq' 3).trans lower)) bound
  have checked := prefixCheck shape only hu ne hv hy hz hc hi upper
  change (decide (10^21 ≤ a*55^3) ||
    [2,5,6,14,15,18].all (accepts p a w)) = true at checked
  rw [Bool.or_eq_true,decide_eq_true_eq] at checked
  rw [sig,val,← Nat.mul_assoc 2 a P] at bad
  obtain ⟨mem,pos⟩ := gapList bad
  have ab : 2*a*P < w*Q := by omega
  have hw : 0 < w := by
    by_contra! hn
    rw [show w = 0 by omega,Nat.zero_mul] at ab
    omega
  have entry := List.all_eq_true.mp (checked.resolve_left (not_le_of_gt upper)) _ mem
  rcases consequence ha hw bound (Nat.add_sub_of_le ab.le).symm entry with
      ⟨size,one⟩|⟨big,cut,cut',two⟩
  · have qdiv : q ∣ P :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j ≠ 0)) _) _
    exact oneTrial hq' lower qdiv n7 bound size one
  · exact applyTwo pq hq hr hs hj hk n7 ab big cut cut' two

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
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z) (hc₀ : 1 ≤ c₀)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (shape : p ∈ [53,59,61]) (only : u = 1 → p = 61)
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
    le_trans (by decide : 25000000 ≤ 798399*47) (Nat.mul_le_mul hb (grows pm.pos hc₀))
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

end MiddleAfterFortySeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1
  intro closes
  rintro ⟨h53,h59,hOne,hMany⟩ xs ys hm hsort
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
  by_cases top : 63 ≤ p
  · by_cases one : u = 1
    · subst u
      refine hOne [(3,2),(7,1),(19,v),(23,y),(29,z),(47,c₀)] [(p,i),(q,j),(r,k),(s,l)]
        ⟨?_, ?_, rfl⟩ hsort
      · norm_num [hv,hy,hz,hc₀]
      · exact ⟨top,hp2,pp,oddp,hi,hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
    · have hu2 : 2 ≤ u := by omega
      refine hMany [(3,2),(7,u),(19,v),(23,y),(29,z),(47,c₀)] [(p,i),(q,j),(r,k),(s,l)]
        ⟨?_, ?_, rfl⟩ hsort
      · norm_num [hu2,hv,hy,hz,hc₀]
      · exact ⟨top,hp2,pp,oddp,hi,hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
  have shape : p ∈ [53,59,61] := by
    have h : (List.range 63).all (fun x =>
        Nat.blt x 49 || decide (¬ Nat.Prime x) || decide (x ∈ [53,59,61])) = true :=
      by decide +kernel
    have m := List.all_eq_true.mp h _ (List.mem_range.mpr (by omega : p < 63))
    simp only [Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq] at m
    exact m.resolve_left (not_or.mpr ⟨not_lt_of_ge hp, not_not.mpr pp⟩)
  by_cases rem : u = 1 ∧ p ≠ 61
  · obtain ⟨hu1,hne⟩ := rem
    subst u
    have choice : p = 53 ∨ p = 59 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
      omega
    rcases choice with e|e
    · subst p
      refine h53 [(3,2),(7,1),(19,v),(23,y),(29,z),(47,c₀),(53,i)] [(q,j),(r,k),(s,l)]
        ⟨?_, ?_, rfl⟩ hsort
      · norm_num [hv,hy,hz,hc₀]
        exact hi
      · exact ⟨hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
    · subst p
      refine h59 [(3,2),(7,1),(19,v),(23,y),(29,z),(47,c₀),(59,i)] [(q,j),(r,k),(s,l)]
        ⟨?_, ?_, rfl⟩ hsort
      · norm_num [hv,hy,hz,hc₀]
        exact hi
      · exact ⟨hq,hq2,pq,oddq,hj,hr,hr2,pr,oddr,hk,hs,hs2,ps,odds,hl,trivial⟩
  have only : u = 1 → p = 61 := by omega
  suffices h : ∀ N : ℕ, N = MiddleAfterFortySeven.value p q r s u v y z c₀ i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [MiddleAfterFortySeven.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact MiddleAfterFortySeven.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hz hc₀ hi hj hk hl shape only hN hweird
