import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
# Four further primes after 3² · 5ᵘ · 11ᵛ · 277ʸ

Credit: @sturdy4days. This is a special case of Theorem 1.1 of Wenjie Fang
(https://arxiv.org/abs/2207.12906), with u ≥ 3, v ≥ 2 and y ≥ 1.

Proper divisors of 136125 give an interval from 46 through 133553.
Residue representatives and digit expansions extend it through half
the final number. The only gaps below 46 are 2, 7 and 22.

Suppose the excess σ(n) − 2n is one of the gaps. Then 3 cannot divide
σ(n), which rules out u = 3 and u = 5. Let A = 3² · 5⁴ · 11² · 277,
W = σ(A), P the product of the four further primes and T the sum
of their four triple products. Write n = APB. Then
  W(P+T+1)B ≤ σ(n) ≤ 2APB + 22.
Since W > 22 and 221W > 440A, this gives 220T < P.
The four-term arithmetic and geometric mean inequality gives
T⁴ ≥ 256P³, so P > 880⁴. The size bound now gives B ≤ 9.
The only possible extra factor is 5, already excluded by u ≠ 5.
Thus 11 divides σ(n) and the gap must be 22. All four further
primes must be 1 modulo 3. This makes σ(n) equal to 2 modulo 3,
contradicting 22 being 1 modulo 3.

The subset-sum, digit and residue arguments adapt @sturdy4days'
earlier work at https://lefttosolve.com/r/96422 and
https://lefttosolve.com/r/96448. The divisor-sum, coprimality,
complement and disjoint-union lemmas adapt @tic-top's 311 case
and its cited earlier work.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean

Related cases by @AndrewRegnier for 257 and 281 appear at
https://lefttosolve.com/r/95985 and https://lefttosolve.com/r/95986.
The product estimate here was derived independently.
-/

namespace FourAfterTwoSeventySeven

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (t : ℕ) : Bool := t == 2 || t == 7 || t == 22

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
  [45375, 27225, 15125, 12375, 9075, 5445, 4125, 3025, 2475,
   1815, 1375, 1125, 1089, 825, 605, 495, 375, 363,
   275, 225, 165, 125, 121, 99, 75, 55, 45,
   33, 25, 15, 11, 9, 5, 3, 1]

private theorem seedFull : Full 136125 := by
  have h : ordered 136125 136125 seed = true := by decide +kernel
  have hsum : seed.sum = 133599 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 136125 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [45, 33, 25, 15, 11, 9, 5, 3, 1]
  have h : ordered 136125 136125 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

/-- For powers of 5 and 11 we use residue representatives in a fixed coprime factor. -/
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

private lemma padStep {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 136125 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 136125 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 136125)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) :
    Ready (3^2*5^u*11^v) := by
  have r0 : Ready 136125 := ⟨dvd_refl _, by decide, seedFull⟩
  have h5 : Pads 1089 5 :=
    ofPadTest (ds := [121,99,33,11,9,3,1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h5 (u-3)
  have h11 : Pads 1125 11 :=
    ofPadTest (ds := [75,45,25,15,9,5,3,1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h11 (v-2)
  have hEq : 3^2*5^u*11^v = 136125*5^(u-3)*11^(v-2) := by
    nth_rw 1 [show u = 3+(u-3) by omega]
    nth_rw 1 [show v = 2+(v-2) by omega]
    rw [pow_add, pow_add]
    ring
  rw [hEq]
  exact r2

private def value (p q r s u v y i j k l : ℕ) :=
  3^2*5^u*11^v*277^y*p^i*q^j*r^k*s^l

private def total (p q r s u v y i j k l : ℕ) :=
  sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 277 y*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

set_option maxHeartbeats 600000 in
private lemma limits {p q r s u v y i j k l : ℕ}
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    10 * (total p q r s u v y i j k l - 2 * value p q r s u v y i j k l) ≤
      5 * value p q r s u v y i j k l := by
  have hr' : 187747476480 * total p q r s u v y i j k l ≤
      418229315625 * value p q r s u v y i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 2)
      (sigma_bound (p := 5) (a := 4) (by decide) u))
      (sigma_bound (p := 11) (a := 10) (by decide) v))
      (sigma_bound (p := 277) (a := 276) (by decide) y))
      (sigma_bound (p := p) (a := 54) (by omega) i))
      (sigma_bound (p := q) (a := 54) (by omega) j))
      (sigma_bound (p := r) (a := 54) (by omega) k))
      (sigma_bound (p := s) (a := 54) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 25000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 900000000 ≤ a*p^i := le_trans (by decide : 900000000 ≤ 25000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 33000000000 ≤ a*p^i*q^j := le_trans (by decide : 33000000000 ≤ 900000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 1200000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1200000000000 ≤ 33000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 25000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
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
    (hw : 22 < W) (ratio : 440*A < 221*W) (hb : 0 < B)
    (hn : N = A*(p*q*r*s)*B)
    (hs : W*((p+1)*(q+1)*(r+1)*(s+1))*B ≤ S)
    (small : S ≤ 2*N+22) : 880^4 < p*q*r*s := by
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
  have ht : 220*T < P := by
    suffices W*(220*T) < W*P from Nat.lt_of_mul_lt_mul_left this
    rw [Nat.mul_add] at infl
    rw [show W*(220*T) = 220*(W*T) by ring]
    rw [show 440*A*P = 220*(2*A*P) by ring,
      show 221*W*P = 221*(W*P) by ring] at z
    omega
  have hm : 256*P^3 ≤ T^4 := calc
    _ = 256 * ((p*q*r)*(p*q*s)*(p*r*s)*(q*r*s)) := by unfold P; ring
    _ ≤ T^4 := amgmFour _ _ _ _
  have hh : P^3*880^4 < P^3*P := calc
    _ = 220^4*(256*P^3) := by ring
    _ ≤ 220^4*T^4 := Nat.mul_le_mul_left _ hm
    _ = (220*T)^4 := by ring
    _ < P^4 := Nat.pow_lt_pow_left ht (by decide)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

private lemma modThree {p : ℕ} (hp : p.Prime) (h : 3 < p) (nd : ¬ 3 ∣ p+1) :
    (p+1)%3 = 2 := by
  have hn : ¬ 3 ∣ p := by
    intro hd
    exact (ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd)
  rw [Nat.dvd_iff_mod_eq_zero] at hn nd
  omega

private lemma splitThree {x y : ℕ} (h : ¬ 3 ∣ x*y) : ¬ 3 ∣ x ∧ ¬ 3 ∣ y :=
  ⟨fun e => h (dvd_mul_of_dvd_left e _), fun e => h (dvd_mul_of_dvd_right e _)⟩

private lemma residue {p q r s w : ℕ} (hw : w%3 = 2)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 3 < p) (hq : 3 < q) (hr : 3 < r) (hs : 3 < s)
    (h : ¬ 3 ∣ w*(p+1)*(q+1)*(r+1)*(s+1)) :
    (w*(p+1)*(q+1)*(r+1)*(s+1))%3 = 2 := by
  obtain ⟨h1,ds⟩ := splitThree h
  obtain ⟨h2,dr⟩ := splitThree h1
  obtain ⟨h3,dq⟩ := splitThree h2
  have dp := (splitThree h3).2
  rw [Nat.mul_mod, Nat.mul_mod _ (r+1), Nat.mul_mod _ (q+1), Nat.mul_mod w (p+1),
    hw, modThree pp hp dp, modThree pq hq dq, modThree pr hr dr, modThree ps hs ds]


private lemma smallFactors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x*y ≤ 9) :
    x ≤ 9 ∧ y ≤ 9 :=
  ⟨(Nat.le_mul_of_pos_right _ hy).trans h, (Nat.le_mul_of_pos_left _ hx).trans h⟩

private lemma zeroPower {x d : ℕ} (hx : 9 < x) (h : x^d ≤ 9) : d = 0 := by
  by_contra! he
  have := grows (by omega : 0 < x) (by omega : 1 ≤ d)
  omega

set_option maxHeartbeats 600000 in
private lemma extras {p q r s a b c d e f g : ℕ}
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (bound : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) < 10^21)
    (small : total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) ≤
      2*value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g)+22) :
    5^a*11^b*277^c*p^d*q^e*r^f*s^g ≤ 9 := by
  let B := 5^a*11^b*277^c*p^d*q^e*r^f*s^g
  have hp1 : 0 < p := by omega
  have hq1 : 0 < q := by omega
  have hr1 : 0 < r := by omega
  have hs1 : 0 < s := by omega
  have hpos : 0 < B := by unfold B; positivity
  have hn : value p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) =
      188533125*(p*q*r*s)*B := by
    unfold value B
    simp only [pow_add, pow_one]
    ring
  have hw : 375397022*((p+1)*(q+1)*(r+1)*(s+1))*B ≤
      total p q r s (4+a) (2+b) (1+c) (1+d) (1+e) (1+f) (1+g) := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (sigmaPE 3 2))
      (sigLow 5 4 a))
      (sigLow 11 2 b))
      (sigLow 277 1 c))
      (sigLow p 1 d))
      (sigLow q 1 e))
      (sigLow r 1 f))
      (sigLow s 1 g))
    unfold B total
    convert h using 1
    norm_num [sigmaPE]
    ring
  have hlarge := fourBound (by decide : 22 < 375397022)
    (by decide : 440*188533125 < 221*375397022) hpos hn hw small
  rw [hn] at bound
  have hx := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 188533125 hlarge.le)
  change B ≤ 9
  omega

set_option maxHeartbeats 550000 in
private lemma avoidGap {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (div : 136125 ∣ value p q r s u v y i j k l)
    (hab : 2 * value p q r s u v y i j k l < total p q r s u v y i j k l) :
    gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = false := by
  have dn : 3 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  have del : 11 ∣ value p q r s u v y i j k l := dvd_trans (by decide) div
  by_contra! bad
  have absent : gap (total p q r s u v y i j k l - 2*value p q r s u v y i j k l) = true := by
    simpa using bad
  simp only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] at absent
  have nd : ¬ 3 ∣ total p q r s u v y i j k l := by omega
  have noFive : ¬ 3 ∣ sigmaPE 5 u := by
    intro hd
    apply nd
    unfold total
    repeat' first | exact dvd_mul_of_dvd_right hd _ | apply dvd_mul_of_dvd_left
  have hu4 : 4 ≤ u := by
    by_contra! hx
    apply noFive
    rw [show u = 3 by omega]
    decide
  have hu5 : u ≠ 5 := by
    intro h
    apply noFive
    rw [h]
    decide
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu4
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hx := extras hp hq hr hs bound (by omega)
  obtain ⟨x1,ls⟩ := smallFactors (by positivity) (by positivity) hx
  obtain ⟨x2,lr⟩ := smallFactors (by positivity) (by positivity) x1
  obtain ⟨x3,lq⟩ := smallFactors (by positivity) (by positivity) x2
  obtain ⟨x4,lp⟩ := smallFactors (by positivity) (by positivity) x3
  obtain ⟨x5,lm⟩ := smallFactors (by positivity) (by positivity) x4
  obtain ⟨x6,lb⟩ := smallFactors (by positivity) (by positivity) x5
  have ha : a = 0 := by
    by_contra! ne
    have := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
    omega
  have hb := zeroPower (by decide) lb
  have hc := zeroPower (by decide) lm
  have hd := zeroPower (by omega) lp
  have he := zeroPower (by omega) lq
  have hf := zeroPower (by omega) lr
  have hg := zeroPower (by omega) ls
  subst a b c d e f g
  have hw : total p q r s 4 2 1 1 1 1 1 =
      375397022*(p+1)*(q+1)*(r+1)*(s+1) := by
    unfold total
    norm_num [sigmaPE]
    ring
  simp only [Nat.add_zero, hw] at absent nd
  simp only [Nat.add_zero] at dn del
  have hdw : 11 ∣ 375397022*(p+1)*(q+1)*(r+1)*(s+1) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    decide
  have res := residue (by decide : 375397022%3 = 2) pp pq pr ps
    (by omega) (by omega) (by omega) (by omega) nd
  have last {m n : ℕ} (d3 : 3 ∣ n) (d11 : 11 ∣ n) (dm : 11 ∣ m) (r3 : m%3 = 2)
      (h : m-2*n = 2 ∨ m-2*n = 7 ∨ m-2*n = 22) : False := by omega
  exact last dn del hdw res absent

private lemma fixedPrime : Nat.Prime 277 := by norm_num

private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 279 ≤ p) :
    ¬ p ∣ 3^2*5^u*11^v*277^y :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 2) pp (by decide) (by omega))
      (ndvd_pow (p := 5) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 11) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 277) (e := y) pp fixedPrime (by omega)))

private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (3^2*5^u*11^v*277^y).divisors, d = sigmaPE 3 2*sigmaPE 5 u*sigmaPE 11 v*sigmaPE 277 y := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p277 : Nat.Prime 277 := fixedPrime
  have h5 : ¬ 5 ∣ 3^2 :=
    (ndvd_pow (p := 3) (e := 2) p5 p3 (by decide))
  have h11 : ¬ 11 ∣ 3^2*5^u :=
    (ndvd_mul2 p11 (ndvd_pow (p := 3) (e := 2) p11 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p11 p5 (by decide)))
  have h277 : ¬ 277 ∣ 3^2*5^u*11^v :=
    (ndvd_mul2 p277 (ndvd_mul2 p277 (ndvd_pow (p := 3) (e := 2) p277 p3 (by decide))
      (ndvd_pow (p := 5) (e := u) p277 p5 (by decide)))
      (ndvd_pow (p := 11) (e := v) p277 p11 (by decide)))
  rw [sig_mul_pow p277 h277,
    sig_mul_pow p11 h11,
    sig_mul_pow p5 h5,
    sum_divisors_prime_pow_eq_sigmaPE p3 2]

set_option maxHeartbeats 650000 in
theorem notWeird {p q r s u v y i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 279 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y i j k l < 10^21)
    (hw : (value p q r s u v y i j k l).Weird) : False := by
  have hnp : ¬ p ∣ 3^2*5^u*11^v*277^y :=
    (noFixed pp (by omega))
  have hnq : ¬ q ∣ 3^2*5^u*11^v*277^y*p^i :=
    (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^2*5^u*11^v*277^y*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^2*5^u*11^v*277^y*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value p q r s u v y i j k l
  let w := total p q r s u v y i j k l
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
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv
  have hb := Nat.le_of_dvd hpos hbase
  have pm : Nat.Prime 277 := fixedPrime
  have hnm : ¬ 277 ∣ 3^2*5^u*11^v :=
    ndvd_mul2 pm (ndvd_mul2 pm (ndvd_pow pm (by decide) (by decide))
      (ndvd_pow pm (by decide) (by decide))) (ndvd_pow pm (by decide) (by decide))
  have fm := extend hpos pm hnm (by omega) hB y
  have hlower : 25000000 ≤ 3^2*5^u*11^v*277^y :=
    le_trans (by decide : 25000000 ≤ 136125*277) (Nat.mul_le_mul hb (grows pm.pos hy))
  obtain ⟨cp,cq,cr,cs⟩ := caps hlower (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hd : 136125 ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
      (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · exact seedTiny hd hn tiny
        (avoidGap pp pq pr ps hp hq hr hs hu hv hy hi hj hk hl bound hd hab)
    · have cap := limits hp hq hr hs hab
      have fP := extend (by positivity) pp hnp cp fm i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end FourAfterTwoSeventySeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3
  intro closes xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨⟨a3,y⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  suffices h : ∀ N : ℕ, N = FourAfterTwoSeventySeven.value p q r s u v y i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FourAfterTwoSeventySeven.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact FourAfterTwoSeventySeven.notWeird pp pq pr ps hp hq hr hs
    hu hv hy hi hj hk hl hN hweird
