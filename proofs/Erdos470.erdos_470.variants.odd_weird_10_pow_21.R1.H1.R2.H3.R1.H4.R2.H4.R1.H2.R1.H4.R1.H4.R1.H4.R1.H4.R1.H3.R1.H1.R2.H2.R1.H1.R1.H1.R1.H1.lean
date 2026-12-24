import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Six primes from 15 after 3⁸ · 7ᵘ · 13ᵛ

@sturdy4days proves the first step of @adammcarter's reduction
(https://github.com/lefttosolve2/open-math-agents/pull/273351).
This is a nine-prime case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906) below 10²¹.
All six premises concern different third primes. The following
argument works directly in the branch with third prime 13.

The divisor sum of 3⁸ is 9841 = 13 · 757. Hence both n and σ(n)
are multiples of 13. Below 46 the only possible excesses are
0, 13, 26 and 39, each a sum of distinct proper divisors of
597051 = 3⁸ · 7 · 13. Its proper divisors also represent every
sum from 46 through 505095. Coprime residue representatives
allow larger powers of 7 and 13, and a digit argument extends
the interval through half of n.

Successive lower bounds 17, 19, 23, 25, 27, 29 put σ(n)
below five halves of n. Represent the excess σ(n) − 2n.
The remaining proper divisors then sum to n.

Thanks to @billylubanski for desk notes 2517909 and 2518852 on
the exceptional sums and final exponent split. The interval
arguments also use our cases https://lefttosolve.com/r/96592 and
https://lefttosolve.com/r/96593.

The digit argument and divisor-sum bounds adapt @sturdy4days' earlier cases
https://lefttosolve.com/r/96422, https://lefttosolve.com/r/96448,
https://lefttosolve.com/r/96511 and https://lefttosolve.com/r/96288
and our five-prime argument for 3⁸ · 7ᵘ · 23ᵛ · 37ʸ.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
See proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace EightSevenThirteen

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

private theorem seedTiny {n t : ℕ} (hd : 597051 ∣ n) (hn : 0 < n)
    (ht : t < 46) (h13 : 13 ∣ t) : Paid n t := by
  let l : List ℕ := [39, 27, 21, 13, 9, 7, 3, 1]
  have h : ordered 597051 597051 l = true := by decide +kernel
  have test : ∀ i : Fin 46, 13 ∣ i.val → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ h13))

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

private lemma padStep {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 10143 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def seedMain : List ℕ :=
  [199017, 85293, 66339, 45927, 28431, 22113, 15309, 9477, 7371, 6561, 5103, 3159, 2457, 2187, 1701, 1053, 819, 729, 567, 351, 273, 243, 189, 117, 91, 81, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private theorem seedMainFull : Full 597051 := by
  have h : ordered 597051 597051 seedMain = true := by decide +kernel
  have sum : seedMain.sum = 505141 := by decide +kernel
  have cover : spans seedMain seedMain.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreMain {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Ready 597051 (3^8*7^u*13^v) := by
  have r0 : Ready 597051 597051 := ⟨dvd_refl _, by decide, seedMainFull⟩
  have hp7 : Pads 85293 7 :=
    ofPadTest (ds := [117, 81, 39, 27, 13, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp7 (u-1)
  have hp13 : Pads 45927 13 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (v-1)
  have heq : 3^8*7^u*13^v = 597051*7^(u-1)*13^(v-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def value (d f p q r s u v h z i j k l : ℕ) :=
  3^8*7^u*13^v*d^h*f^z*p^i*q^j*r^k*s^l

private def total (d f p q r s u v h z i j k l : ℕ) :=
  sigmaPE 3 8*sigmaPE 7 u*sigmaPE 13 v*
    sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

/- The third new prime p is at least 23. The remaining
lower bounds now give σ(n) < 5n/2 by geometric estimates. -/
set_option maxHeartbeats 600000 in
private theorem limits {d f p q r s u v h z i j k l : ℕ}
    (lowerP : 23 ≤ p) (hd : 17 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value d f p q r s u v h z i j k l < total d f p q r s u v h z i j k l) :
    10 * (total d f p q r s u v h z i j k l - 2 * value d f p q r s u v h z i j k l) ≤
      5 * value d f p q r s u v h z i j k l := by
  have scale : 15941173248 * total d f p q r s u v h z i j k l ≤
      39700390275 * value d f p q r s u v h z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) 8)
      (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 13) (a := 12) (by decide) v))
      (sigma_bound (p := d) (a := 16) (by omega) h))
      (sigma_bound (p := f) (a := 18) (by omega) z))
      (sigma_bound (p := p) (a := 22) (by omega) i))
      (sigma_bound (p := q) (a := 24) (by omega) j))
      (sigma_bound (p := r) (a := 26) (by omega) k))
      (sigma_bound (p := s) (a := 28) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 50000000 ≤ a)
    (hp : 23 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 1000000000 ≤ a*p^i := le_trans (by decide : 1000000000 ≤ 50000000*23)
    (Nat.mul_le_mul ha (by omega))
  have c : 23000000000 ≤ a*p^i*q^j := le_trans (by decide : 23000000000 ≤ 1000000000*23)
    (Nat.mul_le_mul b (by omega))
  have d : 500000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 500000000000 ≤ 23000000000*23) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 50000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1000000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 23000000000*300000*300000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 500000000000*3000000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega

private lemma noFixed {p u v : ℕ} (pp : p.Prime) (hp : 17 ≤ p) :
    ¬ p ∣ 3^8*7^u*13^v :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := u) pp (by decide) (by omega)))
      (ndvd_pow (p := 13) (e := v) pp (by decide) (by omega)))

private lemma sigBase (u v : ℕ) :
    ∑ d ∈ (3^8*7^u*13^v).divisors, d = sigmaPE 3 8*sigmaPE 7 u*sigmaPE 13 v := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have h7 : ¬ 7 ∣ 3^8 :=
    (ndvd_pow (p := 3) (e := 8) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^8*7^u :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := 8) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := u) p13 p7 (by decide)))
  rw [sig_mul_pow p13 h13,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 8]

set_option maxHeartbeats 650000 in
theorem notWeird {d f p q r s u v h z i j k l : ℕ}
    (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hd : 17 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value d f p q r s u v h z i j k l < 10^21)
    (hw : (value d f p q r s u v h z i j k l).Weird)
    (_proper : ∀ x ∈ (value d f p q r s u v h z i j k l).properDivisors, x.Deficient) : False := by
  have hnd : ¬ d ∣ 3^8*7^u*13^v :=
    (noFixed pd (by omega))
  have hnf : ¬ f ∣ 3^8*7^u*13^v*d^h :=
    (ndvd_mul2 pf (noFixed pf (by omega))
      (ndvd_pow pf pd (by omega)))
  have hnp : ¬ p ∣ 3^8*7^u*13^v*d^h*f^z :=
    (ndvd_mul2 pp (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pd (by omega)))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^8*7^u*13^v*d^h*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pd (by omega)))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^8*7^u*13^v*d^h*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pd (by omega)))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^8*7^u*13^v*d^h*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pd (by omega)))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value d f p q r s u v h z i j k l
  let w := total d f p q r s u v h z i j k l
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp,
      sig_mul_pow pf hnf, sig_mul_pow pd hnd, sigBase]
  have hd1 := pd.pos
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
  obtain ⟨hfixed,zeroC,fullC⟩ := coreMain hu hv
  have startC := Nat.le_of_dvd zeroC hfixed
  have capD : 460*(d+1) ≤ 5*(3^8*7^u*13^v) := by
    by_contra! bad
    have large : 550 ≤ d := by omega
    have grow {b e : ℕ} (hb : 550 ≤ b) (he : 1 ≤ e) : 550 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 597051*550*550*550*550*550*550 ≤
        value d f p q r s u v h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul startC (grow large hh)) (grow (by omega) hz)) (grow (by omega) hi))
        (grow (by omega) hj)) (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have fullD := extend zeroC pd hnd capD fullC h
  have startD : 10000000 ≤ 3^8*7^u*13^v*d^h :=
    le_trans (by decide : 10000000 ≤ 597051*17)
      (Nat.mul_le_mul startC (le_trans (by omega : 17 ≤ d) (grows pd.pos hh)))
  have capF : 460*(f+1) ≤ 5*(3^8*7^u*13^v*d^h) := by
    by_contra! bad
    have large : 1000 ≤ f := by omega
    have grow {b e : ℕ} (hb : 1000 ≤ b) (he : 1 ≤ e) : 1000 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 10000000*1000*1000*1000*1000*1000 ≤ value d f p q r s u v h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul startD (grow large hz)) (grow (by omega) hi)) (grow (by omega) hj))
        (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have hB := extend (by positivity) pf hnf capF fullD z
  have hbase : 597051 ∣ 3^8*7^u*13^v*d^h*f^z :=
    dvd_trans (dvd_trans hfixed (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpos : 0 < 3^8*7^u*13^v*d^h*f^z := by positivity
  have hb : 50000000 ≤ 3^8*7^u*13^v*d^h*f^z :=
    le_trans (by decide : 50000000 ≤ 10000000*19)
      (Nat.mul_le_mul startD (le_trans (by omega : 19 ≤ f) (grows pf.pos hz)))
  have lowerP : 23 ≤ p := by
    by_contra! bad
    have tab : ∀ z : Fin 23, 21 ≤ z.val → ¬ z.val.Prime := by decide +kernel
    exact tab ⟨p,bad⟩ (show 21 ≤ p by omega) pp
  obtain ⟨cp,cq,cr,cs⟩ := caps hb lowerP hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have seed : 597051 ∣ n :=
        dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
          (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have dividesN : 13 ∣ n := dvd_trans (by decide : 13 ∣ 597051) seed
      have dividesW : 13 ∣ w := by
        unfold w total
        repeat apply dvd_mul_of_dvd_left
        exact (by decide : 13 ∣ sigmaPE 3 8)
      exact seedTiny seed hn tiny (Nat.dvd_sub dividesW (dvd_mul_of_dvd_right dividesN 2))
    · have cap := limits lowerP hd hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end EightSevenThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1.H1
  intro closes _ xs ys hm _
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,e₀⟩, _ | ⟨⟨a1,u⟩, _ | ⟨⟨a2,v⟩, _ | ⟨x,xs⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he₀⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
  subst e₀
  rcases ys with _ | ⟨⟨d,h⟩, _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  obtain ⟨hd15, -, pd, -, hh,
    hf, -, pf, -, hz,
    hp, -, pp, -, hi,
    hq, -, pq, -, hj,
    hr, -, pr, -, hk,
    hs, -, ps, -, hl, -⟩ := hyList
  have hd : 17 ≤ d := by
    by_contra! bad
    have tab : ∀ m : Fin 17, 15 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact tab ⟨d,bad⟩ hd15 pd
  suffices h : ∀ N : ℕ, N = EightSevenThirteen.value d f p q r s u v h z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [EightSevenThirteen.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact EightSevenThirteen.notWeird pd pf pp pq pr ps hd hf hp hq hr hs
    hu hv hh hz hi hj hk hl hN hweird hproper
