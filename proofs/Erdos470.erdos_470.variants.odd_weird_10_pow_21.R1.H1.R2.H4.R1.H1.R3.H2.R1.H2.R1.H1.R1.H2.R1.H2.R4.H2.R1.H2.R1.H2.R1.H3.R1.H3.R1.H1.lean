import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Odd weird numbers divisible by 3, 5 and 17

Credit to @sturdy4days. This proves the implication in @AndrewRegnier's
PR #250470 for the bound of Wenjie Fang, Theorem 1.1
(https://arxiv.org/abs/2207.12906). Sort the prime powers and use the
nine supplied bounds. The residual cases have the form

    n = 15 · 17ᵘ · 19ᵛ · 23ʷ · 37ᶻ · aⁱ · pʲ · qᵏ · rˡ.

If z = 2, then either a = 41 and p < 55, or a = 47 and p < 73.
The proper divisors of 4123095 cover all sums from 46 to 3756539.
Small residues extend this through the fixed prime powers, then a
digit expansion extends the interval to n/2. Below 46 only 30 can
be an uncovered excess σ(n) − 2n, since this excess is 6 modulo 12.

Take B through aⁱ, T the remaining three prime powers and W = σ(T).
For 2BT + 30 = σ(B)W, the solutions for T are in one progression.
A bound on W/T forces p < 180 on each remaining row. Test p ∣ T,
and use the divisibility of W by σ(pʲ) for j = 1 or 2, and p³ ∣ T
for j ≥ 3. All rows are checked by the kernel.

The interval argument adapts @sturdy4days' work at receipts 96422,
96592 and 96828. The progression test adapts our related calculation
with initial primes 3, 7, 19, 23, 31, 47. The divisor sum, complement
and disjoint-union arguments build on @tic-top's 311 case. The sorted
factorization step draws on @iiiistaaaa's proof at commit 4715794be3,
Git blob 1c58fcc808831ef6254e748a6e1d9ad4d8f9143a.
-/

namespace OddWeirdAfterSeventeen

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 7 || x == 10 || x == 11 || x == 12 || x == 13 || x == 14 || x == 30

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
  [1374365, 824619, 274873, 242535, 217005, 179265, 111435, 80845, 72335, 59755, 48507, 43401, 37145,
  35853, 22287, 16169, 14467, 12765, 11951, 10545, 9435, 7429, 6555, 5865, 4845, 4255, 3515, 3145,
  2553, 2185, 2109, 1955, 1887, 1615, 1311, 1173, 969, 851, 703, 629, 555, 437, 391, 345, 323, 285,
  255, 185, 115, 111, 95, 85, 69, 57, 51, 37, 23, 19, 17, 15, 5, 3, 1]

private theorem seedFull : Full 4123095 := by
  have h : ordered 4123095 4123095 seed = true := by decide +kernel
  have hsum : seed.sum = 3756585 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 4123095 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [37, 23, 19, 17, 15, 5, 3, 1]
  have h : ordered 4123095 4123095 l = true := by decide +kernel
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

private lemma padStep {a b q : ℕ} (ha : 4123095 ≤ a) (hb : 0 < b) (hd : b ∣ a)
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

private lemma padPow {a b q : ℕ} (ha : 4123095 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 4123095 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 4123095)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩


private def initial (u v w z : ℕ) := 15*17^u*19^v*23^w*37^z

private def sumInitial (u v w z : ℕ) :=
  24*sigmaPE 17 u*sigmaPE 19 v*sigmaPE 23 w*sigmaPE 37 z

private def value (a p q r u v w z i j k l : ℕ) :=
  initial u v w z * a^i * p^j * q^k * r^l

private def total (a p q r u v w z i j k l : ℕ) :=
  sumInitial u v w z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private theorem coreFull {u v w z : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z) :
    Ready (initial u v w z) := by
  have r0 : Ready 4123095 := ⟨dvd_refl _, by decide, seedFull⟩
  have h17 : Pads 242535 17 :=
    ofPadTest (ds := [115, 111, 95, 69, 57, 37, 23, 19, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h17 (u-1)
  have h19 : Pads 217005 19 :=
    ofPadTest (ds := [115, 111, 85, 69, 51, 37, 23, 17, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 179265 23 :=
    ofPadTest (ds := [111, 95, 85, 57, 51, 37, 19, 17, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (w-1)
  have h37 : Pads 111435 37 :=
    ofPadTest (ds := [115, 95, 85, 69, 57, 51, 23, 19, 17, 15, 5, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h37 (z-1)

  have hEq : initial u v w z = 4123095*17^(u-1)*19^(v-1)*23^(w-1)*37^(z-1) := by
    unfold initial
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show w = 1+(w-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    simp only [pow_add, pow_one]
    ring
  rw [hEq]
  exact r4

private def seventh : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def eighth : List ℕ :=
  [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
  151, 157, 163, 167, 173, 179]

private lemma seventh_mem {a : ℕ} (pa : a.Prime) (ha : 41 ≤ a) (hi : a < 110) :
    a ∈ seventh := by
  have h : ∀ j : Fin 110, 41 ≤ j.val → j.val.Prime → j.val ∈ seventh := by decide +kernel
  exact h ⟨a,hi⟩ ha pa

private lemma eighth_mem {p : ℕ} (pp : p.Prime) (hp : 43 ≤ p) (hi : p < 180) :
    p ∈ eighth := by
  have h : ∀ j : Fin 180, 43 ≤ j.val → j.val.Prime → j.val ∈ eighth := by decide +kernel
  exact h ⟨p,hi⟩ hp pp

private def limit (z a : ℕ) : ℕ := if z = 2 then (if a = 41 then 55 else 73) else 180

private def possible (z a p T W : ℕ) : Bool :=
  Nat.ble (a+2) p && Nat.blt p (limit z a) && (T % p == 0) &&
    ((W % (p+1) == 0) ||
    ((T % (p^2) == 0) && (W % (p^2+p+1) == 0)) || (T % (p^3) == 0))

private def rejected (z a T W : ℕ) : Bool :=
  Nat.blt (180^3*T) (179^3*W) && (T.gcd eighth.prod == 1 ||
    !(eighth.any fun p => possible z a p T W))

/-- This only proposes a modular inverse. The certificate checks its residue directly. -/
private def inverse (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, u, _ => u
  | n+1, a, b, u, v =>
    if b = 0 then u else inverse m n b (a%b) v ((u+m-((a/b)*v)%m)%m)

private def witness (A S t : ℕ) : ℕ :=
  let g := S.gcd (2*A)
  let L := S/g
  let a := (2*A)/g
  ((L-(t/g)%L)*inverse L 128 L a 0 1)%L

private def barred (z a A S t : ℕ) : Bool :=
  let g := S.gcd (2*A)
  let R := witness A S t
  let L := S/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % S == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected z a T ((2*A*T+t)/S)))

private lemma barred_sound {z a A S t T W : ℕ} (h : barred z a A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W)
    (hok : rejected z a T W ≠ true) : False := by
  have hm : S ∣ 2*A*T+t := by
    rw [hd]
    exact dvd_mul_right _ _
  have hg : S.gcd (2*A) ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right S (2*A)) T)).mp
      (dvd_trans (Nat.gcd_dvd_left S (2*A)) hm)
  simp only [barred, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false,
    Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨hr,hr'⟩,hn⟩ := h
  have hpos : 0 < S := by
    by_contra! hm
    rw [show S = 0 by omega, Nat.zero_div] at hr
    omega
  have hx : 2*A*T+t ≡ 2*A*witness A S t+t [MOD S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := S / S.gcd (2*A)
  have hy := Nat.ModEq.cancel_left_div_gcd hpos (Nat.ModEq.add_right_cancel' t hx)
  change T % L = witness A S t % L at hy
  rw [Nat.mod_eq_of_lt hr] at hy
  have hw : witness A S t ≤ T := by rw [← hy]; exact Nat.mod_le _ _
  rw [Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hn
  have hsmall := hn.resolve_left
    (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hT))
  have hcap : T ≤ 10^21 / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hT.le)
  have hj : T/L < 10^21 / A / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hcap)
  have hh := hsmall (T/L) (List.mem_range.mpr hj)
  have hval : witness A S t + L * (T/L) = T := by rw [← hy, Nat.mod_add_div]
  change (Nat.ble (10^21) (A * (witness A S t + L*(T/L))) ||
    rejected z a (witness A S t + L*(T/L)) ((2*A*(witness A S t + L*(T/L))+t)/S)) = true at hh
  rw [hval, hd, Nat.mul_div_cancel_left _ hpos, Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok (hh.resolve_left (not_le_of_gt hT))


private def inspect (u v w z : ℕ) : Bool :=
  let A := initial u v w z
  let S := sumInitial u v w z
  Nat.ble (10^21) (3728745*A) || 30 % S.gcd (2*A) != 0 ||
    seventh.all fun a =>
      (z == 2 && a != 41 && a != 47) ||
      Nat.ble (10^21) (A*a*(a+2)^3) || (List.range 5).all fun e =>
        let B := A*a^(e+1)
        Nat.ble (10^21) (B*(a+2)^3) || barred z a B (S*sigmaPE a (e+1)) 30

private def row (u v w : ℕ) : Bool :=
  Nat.ble (10^21) (3728745*initial u v w 1) ||
    (List.range 6).all fun i => inspect u v w (i+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma certified : ∀ i : Fin 7, ∀ j : Fin 7, ∀ k : Fin 6,
    row (i.val+1) (j.val+1) (k.val+1) = true := by
  decide +kernel

private lemma bounds {u v w z : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (h : 3728745 * initial u v w z < 10^21) :
    inspect u v w z = true := by
  have low {a b c d : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ z) : 3728745 * initial a b c d < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) (Nat.pow_le_pow_right (by decide) ha)) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)
  have hi : u ≤ 7 ∧ v ≤ 7 ∧ w ≤ 6 ∧ z ≤ 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (not_le_of_gt (low h hv hw hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu h hw hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv h hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw h)) (by decide)
  have ht : row u v w = true := by
    have hrow := certified ⟨u-1, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
    simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw] using hrow
  simp only [row, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at ht
  have hmin := low (le_refl _) (le_refl _) (le_refl _) hz
  have hs := (ht.resolve_left (not_le_of_gt hmin)) (z-1) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using hs

set_option maxHeartbeats 600000 in
private lemma sizes {a p q r u v w z i j k l : ℕ}
    (hA : 4123095 ≤ initial u v w z)
    (ha : 41 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value a p q r u v w z i j k l < 10^21) :
    3728745 * initial u v w z < 10^21 ∧ i ≤ 5 ∧
    460 * (a+1) ≤ 5 * initial u v w z ∧
    460 * (p+1) ≤ 5 * (initial u v w z * a^i) ∧
    460 * (q+1) ≤ 5 * (initial u v w z * a^i * p^j) ∧
    460 * (r+1) ≤ 5 * (initial u v w z * a^i * p^j * q^k) := by
  unfold value at bound
  have ha' : a ≤ a^i := grows (by omega) hi
  have hp' : p ≤ p^j := grows (by omega) hj
  have hq' : q ≤ q^k := grows (by omega) hk
  have hr' : r ≤ r^l := grows (by omega) hl
  have hB : 4123095 * 41 ≤ initial u v w z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 4123095 * 41 * 43 ≤ initial u v w z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 4123095 * 41 * 43 * 45 ≤ initial u v w z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : initial u v w z * 41 * 43 * 45 * 47 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have hpow : 41^6 ≤ a^i :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) h)
    have h1 : 4123095 * 41^6 * 43 * 45 * 47 ≤ initial u v w z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hpow)
        (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 4123095 * 10000 * 10000 * 10000 * 10000 ≤ initial u v w z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 4123095 * 41 * 1000000 * 1000000 * 1000000 ≤
        initial u v w z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 4123095 * 41 * 43 * 1000000 * 1000000 ≤ initial u v w z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 4123095 * 41 * 43 * 45 * 3100000000 ≤ initial u v w z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul hD (by omega)
    omega

private lemma ratio {a p q r : ℕ} (ha : 41 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w z i j k l : ℕ)
    (hab : 2 * value a p q r u v w z i j k l < total a p q r u v w z i j k l) :
    a < 110 ∧
    10 * (total a p q r u v w z i j k l - 2 * value a p q r u v w z i j k l) ≤
      5 * value a p q r u v w z i j k l := by
  have general (b : ℕ) (hb : b+1 ≤ a) :
      15 * 16 * 18 * 22 * 36 * b^4 * total a p q r u v w z i j k l ≤
      24 * 17 * 19 * 23 * 37 * (b+1)^4 * value a p q r u v w z i j k l := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (sigma_bound (p := 17) (a := 16) (by decide) u)
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) w))
        (sigma_bound (p := 37) (a := 36) (by decide) z))
        (sigma_bound (p := a) hb i)) (sigma_bound (p := p) (a := b) (by omega) j))
        (sigma_bound (p := q) (a := b) (by omega) k)) (sigma_bound (p := r) (a := b) (by omega) l)
    unfold total value initial sumInitial
    convert Nat.mul_le_mul_left (15 * 24) hm using 1 <;> ring
  constructor
  · by_contra! bad
    have h := general 109 bad
    norm_num at h
    omega
  · have h := general 40 ha
    norm_num at h
    omega

private def Residual (z a p : ℕ) : Prop :=
  z = 2 → (a = 41 ∧ p < 55) ∨ (a = 47 ∧ p < 73)

private lemma tail_sound {a p q r j k l z : ℕ} (pp : p.Prime) (ha : 41 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hj : 1 ≤ j)
    (hs : Residual z a p) :
    rejected z a (p^j * q^k * r^l) (sigmaPE p j * sigmaPE q k * sigmaPE r l) ≠ true := by
  let T := p^j * q^k * r^l
  let W := sigmaPE p j * sigmaPE q k * sigmaPE r l
  intro h
  change rejected z a T W = true at h
  simp only [rejected, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨hb, hno⟩ := h
  have halt : p < 180 := by
    by_contra! he
    have hm := Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (p := p) (a := 179) he j)
      (sigma_bound (p := q) (a := 179) (by omega) k))
      (sigma_bound (p := r) (a := 179) (by omega) l)
    apply (not_le_of_gt hb)
    unfold T W
    calc
      179^3 * (sigmaPE p j * sigmaPE q k * sigmaPE r l)
          = 179*sigmaPE p j * (179*sigmaPE q k) * (179*sigmaPE r l) := by ring
      _ ≤ 180*p^j * (180*q^k) * (180*r^l) := hm
      _ = 180^3 * (p^j * q^k * r^l) := by ring
  have hlim : p < limit z a := by
    unfold limit
    unfold Residual at hs
    split_ifs <;> omega
  have hn : p^j ∣ T := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hw : sigmaPE p j ∣ W := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd : p ∣ T := dvd_trans (dvd_pow_self _ (by omega)) hn
  have hx : possible z a p T W = true := by
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨⟨⟨hp,hlim⟩,hd⟩,?_⟩
    rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h
    · left
      left
      rwa [h, show sigmaPE p 1 = p+1 by simp [sigmaPE, add_comm]] at hw
    · left
      right
      rw [h] at hn hw
      rw [show sigmaPE p 2 = p^2+p+1 by simp [sigmaPE]; ring] at hw
      exact ⟨hn,hw⟩
    · exact Or.inr (dvd_trans (pow_dvd_pow p h) hn)
  have hm := eighth_mem pp (by omega) halt
  rcases hno with h | h
  · have hd' := Nat.dvd_gcd hd (List.dvd_prod hm)
    rw [h] at hd'
    exact pp.not_dvd_one hd'
  · have hex : (eighth.any fun m => possible z a m T W) = true :=
      List.any_eq_true.mpr ⟨p,hm,hx⟩
    simp [hex] at h

private lemma exclude {a p q r u v w z i j k l : ℕ}
    (pa : a.Prime) (pp : p.Prime) (ha : 41 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h1 : i ≤ 5) (hrange : a < 110) (hcase : Residual z a p)
    (hc : 3728745 * initial u v w z < 10^21) (hs : inspect u v w z = true)
    (bound : value a p q r u v w z i j k l < 10^21)
    (ht : 2 * value a p q r u v w z i j k l + 30 = total a p q r u v w z i j k l) :
    False := by
  let A := initial u v w z
  let S := sumInitial u v w z
  let T := p^j * q^k * r^l
  let W := sigmaPE p j * sigmaPE q k * sigmaPE r l
  have htop : A*a^i*T < 10^21 := by simpa only [value, T, mul_assoc] using bound
  have hsig : 2*(A*a^i)*T+30 = (S*sigmaPE a i)*W := by
    simpa only [value, total, T, W, mul_assoc] using ht
  have hd : S.gcd (2*A) ∣ 30 := by
    have hx : S.gcd (2*A) ∣ 2*A*(a^i*T)+30 := by
      rw [show 2*A*(a^i*T) = 2*(A*a^i)*T by ring, hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp hx
  simp only [inspect, ← show A = initial u v w z from rfl,
    ← show S = sumInitial u v w z from rfl, Nat.mod_eq_zero_of_dvd hd, bne_self_eq_false,
    Bool.or_false, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hs
  have hn := hs.resolve_left (not_le_of_gt hc) a (seventh_mem pa ha hrange)
  have hpow : (a+2)^3 ≤ T := by
    have h2 : p ≤ p^j := grows (by omega) hj
    have h3 : q ≤ q^k := grows (by omega) hk
    have h4 : r ≤ r^l := grows (by omega) hl
    rw [show (a+2)^3 = (a+2)*(a+2)*(a+2) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hB := lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) htop
  have hA := lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (grows (show 0 < a by omega) hi))) hB
  have hnot : ¬ ((z == 2 && a != 41 && a != 47) = true ∨ 10^21 ≤ A*a*(a+2)^3) := by
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    unfold Residual at hcase
    omega
  have hb := hn.resolve_left hnot (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at hb
  exact barred_sound (hb.resolve_left (not_le_of_gt hB))
    (by unfold A initial; have ha0 := pa.pos; positivity)
    htop hsig (tail_sound pp ha hp hq hr hj hcase)

private lemma onlyGap {n t : ℕ}
    (h3 : 3 ∣ n) (ho : n % 2 = 1) (h24 : 24 ∣ t) (hab : 2*n < t)
    (hgap : gap (t-2*n) = true) : 2*n + 30 = t := by
  simp only [gap, Bool.or_eq_true, beq_iff_eq] at hgap
  omega

set_option maxHeartbeats 900000 in
theorem notWeird {a p q r u v w z i j k l : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hcase : Residual z a p)
    (ha : 41 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value a p q r u v w z i j k l < 10^21)
    (odd : Odd (value a p q r u v w z i j k l))
    (weird : (value a p q r u v w z i j k l).Weird) : False := by
  have pu : Nat.Prime 17 := by decide
  have pv : Nat.Prime 19 := by decide
  have pw : Nat.Prime 23 := by decide
  have pz : Nat.Prime 37 := by decide
  have hsmall {b : ℕ} (hb : 17 ≤ b) : ¬ b ∣ 15 :=
    fun h => (not_le_of_gt (show 15 < b by omega)) (Nat.le_of_dvd (by decide) h)
  have hnv : ¬ 19 ∣ 15*17^u :=
    ndvd_mul2 pv (hsmall (by decide)) (ndvd_pow pv pu (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 23 ≤ b) : ¬ b ∣ 15*17^u*19^v :=
    ndvd_mul2 pb (ndvd_mul2 pb (hsmall (by omega)) (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))
  have hnw := hbase pw (by decide)
  have hnz : ¬ 37 ∣ 15*17^u*19^v*23^w :=
    ndvd_mul2 pz (hbase pz (by decide)) (ndvd_pow pz pw (by decide))
  have hinit {b : ℕ} (pb : b.Prime) (hb : 41 ≤ b) : ¬ b ∣ initial u v w z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb pw (by omega)))
      (ndvd_pow pb pz (by omega))
  have hna := hinit pa ha
  have hnew {b : ℕ} (pb : b.Prime) (hb : a < b) :
      ¬ b ∣ initial u v w z * a^i :=
    ndvd_mul2 pb (hinit pb (by omega)) (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega)
  have hnq : ¬ q ∣ initial u v w z * a^i * p^j :=
    ndvd_mul2 pq (hnew pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ initial u v w z * a^i * p^j * q^k :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value a p q r u v w z i j k l
  let t := total a p q r u v w z i j k l
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna]
    unfold initial sumInitial
    rw [sig_mul_pow pz hnz, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (hsmall (by decide)), show (∑ d ∈ (15:ℕ).divisors, d) = 24 by decide +kernel]
  have hn : 0 < n := by
    have h := Nat.odd_iff.mp odd
    unfold n
    omega
  have hab : 2*n < t := by
    have h : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hw hz
  obtain ⟨cap,h1,ca,cp,cq,cr⟩ :=
    sizes (Nat.le_of_dvd hpos hbase) ha hp hq hr hi hj hk hl bound
  obtain ⟨hrange,hex⟩ := ratio ha hp hq hr u v w z i j k l hab
  have hd : 4123095 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hbase _) _) _) _
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 46
    · apply seedTiny hd hn hgap
      apply Bool.eq_false_iff.mpr
      intro bad
      have h24 : 24 ∣ t :=
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 24) _) _) _) _) _) _) _) _)
      have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 4123095) hd
      have ho : n % 2 = 1 := Nat.odd_iff.mp odd
      have h30 := onlyGap h3 ho h24 hab bad
      exact exclude pa pp ha hp hq hr hi hj hk hl h1 hrange hcase cap
        (bounds hu hv hw hz cap) bound h30
    · have ha0 := pa.pos
      have hp0 := pp.pos
      have hq0 := pq.pos
      have he := extend hpos pa hna ca hB i
      have hf := extend (by positivity) pp hnp cp he j
      have hg := extend (by positivity) pq hnq cq hf k
      exact extend (by positivity) pr hnr cr hg l (t-2*n) (by omega) hex
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

/-- An elementary decomposition for this implication, with the tail kept as a list. -/
private def Tail (xs : List (ℕ × ℕ)) (c : ℕ) : Prop :=
  xs.foldr (fun x rest lo =>
    lo ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) c

private def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

private def productOf (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map fun (p,e) => p ^ e).prod

private lemma tail_map (f : ℕ → ℕ) (L : List ℕ) : ∀ c : ℕ, L.Pairwise (· < ·) →
    (∀ p ∈ L, c ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < f p) →
    Tail (L.map (fun p => (p, f p))) c := by
  induction L with
  | nil => intro c _ _; trivial
  | cons p L ih =>
    intro c hpw h
    rw [List.pairwise_cons] at hpw
    obtain ⟨h1,h2,h3,h4⟩ := h p List.mem_cons_self
    have hpo : Odd p := h2.odd_of_ne_two (by omega)
    refine ⟨h1, h3, h2, hpo, h4, ?_⟩
    apply ih (p + 2) hpw.2
    intro q hq
    obtain ⟨-, q2, q3, q4⟩ := h q (List.mem_cons_of_mem _ hq)
    have hlt := hpw.1 q hq
    have hqo := q2.odd_of_ne_two (by omega)
    refine ⟨?_, q2, q3, q4⟩
    rw [Nat.odd_iff] at hpo hqo
    omega

private lemma smallPrime {d : ℕ} (h : d.Prime) (hd : d < 49) :
    d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨
    d = 23 ∨ d = 29 ∨ d = 31 ∨ d = 37 ∨ d = 41 ∨ d = 43 ∨ d = 47 := by
  have hall : ∀ x : Fin 49, x.val.Prime →
      x.val ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ) := by
    decide +kernel
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hall ⟨d,hd⟩ h

private lemma primeLower {p : ℕ} (pp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (h17 : p ≠ 17) : 19 ≤ p := by
  by_contra! h
  have := smallPrime pp (by omega)
  omega

set_option maxHeartbeats 500000 in
private lemma factor {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10)
    (h9 : ¬ 9 ∣ n) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n)
    (h17 : 17 ∣ n) (e5 : n.factorization 5 = 1) :
    ∃ (u : ℕ) (ys : List (ℕ × ℕ)), 1 ≤ u ∧ ys.length = 7 ∧ Tail ys 19 ∧
      Valid ([(3,1),(5,1),(17,u)] ++ ys) ∧ n = productOf ([(3,1),(5,1),(17,u)] ++ ys) := by
  have hodd := Nat.odd_iff.mp ho
  have hn : n ≠ 0 := fun h => h9 (h.symm ▸ dvd_zero _)
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p17 : Nat.Prime 17 := by decide
  have e3 : n.factorization 3 = 1 := by
    have low := p3.factorization_pos_of_dvd hn h3
    have high : ¬ 2 ≤ n.factorization 3 := fun h => h9 ((p3.pow_dvd_iff_le_factorization hn).mpr h)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge high)) low
  let u := n.factorization 17
  have hu : 1 ≤ u := p17.factorization_pos_of_dvd hn h17
  let S := n.primeFactors \ {3,5,17}
  have hsub : ({3,5,17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨p3,h3,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨p5,h5,hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨p17,h17,hn⟩
  have hcard : S.card = 7 := by
    unfold S
    rw [Finset.card_sdiff_of_subset hsub, hc]
    decide
  let L := S.sort
  have hsp : L.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have facts : ∀ p ∈ L, 19 ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < n.factorization p := by
    intro p hp
    have hp' : p ∈ S := (Finset.mem_sort _).mp hp
    simp only [S, Finset.mem_sdiff,Nat.mem_primeFactors,Finset.mem_insert,
      Finset.mem_singleton,not_or] at hp'
    obtain ⟨⟨pp, dvd, -⟩,h3',h5',h17'⟩ := hp'
    have low : 19 ≤ p := primeLower pp
      (fun h => Nat.zero_ne_one ((Nat.mod_eq_zero_of_dvd (h ▸ dvd : 2 ∣ n)).symm.trans hodd))
      h3' h5' (fun h => h7 (h ▸ dvd)) (fun h => h11 (h ▸ dvd)) (fun h => h13 (h ▸ dvd)) h17'
    exact ⟨low,pp,lt_of_lt_of_le (by decide : 2 < 19) low,pp.factorization_pos_of_dvd hn dvd⟩
  let f := fun p : ℕ => (p,n.factorization p)
  refine ⟨u,L.map f,hu,by simp [L,hcard],tail_map _ L 19 hsp facts,?_,?_⟩
  · constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact p3
        · exact p5
        · exact p17
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact (facts p hp).2.1
    · rw [List.pairwise_append]
      refine ⟨?_, by rw [List.pairwise_map]; exact hsp, ?_⟩
      · simp [List.pairwise_cons]
      · intro x hx y hy
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
        have hp' := (facts p hp).1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact lt_of_lt_of_le (by decide : 3 < 19) hp'
        · exact lt_of_lt_of_le (by decide : 5 < 19) hp'
        · exact lt_of_lt_of_le (by decide : 17 < 19) hp'
  · have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
        ∏ p ∈ ({3,5,17} : Finset ℕ), p ^ n.factorization p = n := by
      unfold S
      rw [Finset.prod_sdiff hsub]
      exact hprod
    have hL : ((L.map f).map (fun (p,e) => p ^ e)).prod =
        ∏ p ∈ S, p ^ n.factorization p := by
      have hset : L.toFinset = S := Finset.sort_toFinset _ _
      rw [List.map_map, ← hset, List.prod_toFinset _ (S.sort_nodup _)]
      rfl
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton, e3, e5] at hsplit
    unfold productOf
    rw [List.map_append,List.prod_append,hL]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact hsplit.symm.trans (mul_comm _ _)

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def Hypotheses : Prop :=
  Closes [(3, 1, true), (5, 1, true), (17, 1, false)] 21 7 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false)] 25 6 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (29, 1, false)] 31 4 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (31, 1, false)] 33 4 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false)] 39 5 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 2, true), (43, 1, false)] 45 3 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 2, true)] 49 4 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 2, true), (47, 1, false)] 73 3 (10 ^ 21) ∧
    Closes [(3, 1, true), (5, 1, true), (17, 1, false), (19, 1, false), (23, 1, false), (37, 2, true), (41, 1, false)] 55 3 (10 ^ 21)

set_option maxHeartbeats 900000 in
private theorem finish (input : Hypotheses) (n : ℕ) (bound : n < 10^21)
    (odd : Odd n) (ab : n.Abundant) (deficient : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10) (h9 : ¬ 9 ∣ n)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (_h25 : ¬ 25 ∣ n) (h11 : ¬ 11 ∣ n)
    (h13 : ¬ 13 ∣ n) (h17 : 17 ∣ n) (e5 : n.factorization 5 = 1) :
    n.Pseudoperfect := by
  by_contra hnot
  have weird : n.Weird := ⟨ab,hnot⟩
  obtain ⟨h21,h25,h29,h31,h39,h43,h49,h47,h41⟩ := input
  obtain ⟨u,ys,hu,len,tail,valid,pr⟩ := factor odd h3 hc h9 h5 h7 h11 h13 h17 e5
  rcases ys with _ | ⟨⟨b,v⟩, _ | ⟨⟨c,w⟩, _ | ⟨⟨d,z⟩, _ | ⟨⟨a,i⟩, _ |
    ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ | ⟨⟨r,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  simp only [Tail, List.foldr_cons, List.foldr_nil] at tail
  obtain ⟨hb, hb', pb, ob, hv, hc, hc', pc, oc, hw, hd, hd', pd, od, hz,
    ha, ha', pa, oa, hi, hp, hp', pp, op, hj, hq, hq', pq, oq, hk, hr, hr', pr', or', hl, -⟩ := tail
  change 1 ≤ v at hv
  change 1 ≤ w at hw
  change 1 ≤ z at hz
  change 1 ≤ i at hi
  let terms : List (ℕ × ℕ) :=
    [(3,1),(5,1),(17,u),(b,v),(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)]
  have pass {slots : List (ℕ × ℕ × Bool)} {low rem : ℕ}
      (h : Closes slots low rem (10^21)) (xs ys : List (ℕ × ℕ))
      (he : xs ++ ys = terms)
      (hx : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
      (hy : Tail ys low) (hl : ys.length = rem) : False := by
    have hv : Valid (xs ++ ys) := by rw [he]; exact valid
    have heq : productOf (xs ++ ys) = n := by rw [he]; exact pr.symm
    have hf := h xs ys ⟨hx,hy,hl⟩ hv
    change productOf (xs ++ ys) < 10^21 → (productOf (xs ++ ys)).Weird →
      (∀ e ∈ (productOf (xs ++ ys)).properDivisors, e.Deficient) → False at hf
    rw [heq] at hf
    exact hf bound weird deficient
  by_cases b21 : 21 ≤ b
  · refine pass h21 [(3,1),(5,1),(17,u)] [(b,v),(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
    · norm_num [hu]
    · exact ⟨b21,hb',pb,ob,hv,hc,hc',pc,oc,hw,hd,hd',pd,od,hz,ha,ha',pa,oa,hi,
        hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
  have eb : b = 19 := by have := smallPrime pb (by omega); omega
  subst b
  by_cases c25 : 25 ≤ c
  · refine pass h25 [(3,1),(5,1),(17,u),(19,v)] [(c,w),(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
    · norm_num [hu,hv]
    · exact ⟨c25,hc',pc,oc,hw,hd,hd',pd,od,hz,ha,ha',pa,oa,hi,
        hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
  have ec : c = 23 := by have := smallPrime pc (by omega); omega
  subst c
  by_cases d39 : 39 ≤ d
  · refine pass h39 [(3,1),(5,1),(17,u),(19,v),(23,w)] [(d,z),(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
    · norm_num [hu,hv,hw]
    · exact ⟨d39,hd',pd,od,hz,ha,ha',pa,oa,hi,
        hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
  have ed : d = 29 ∨ d = 31 ∨ d = 37 := by have := smallPrime pd (by omega); omega
  rcases ed with rfl|rfl|rfl
  · refine pass h29 [(3,1),(5,1),(17,u),(19,v),(23,w),(29,z)] [(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
    · norm_num [hu,hv,hw,hz]
    · exact ⟨ha,ha',pa,oa,hi,hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
  · refine pass h31 [(3,1),(5,1),(17,u),(19,v),(23,w),(31,z)] [(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
    · norm_num [hu,hv,hw,hz]
    · exact ⟨ha,ha',pa,oa,hi,hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
  have ha41 : 41 ≤ a := by
    by_contra! h
    have := smallPrime pa (by omega)
    omega
  have hcase : Residual z a p := by
    intro ez
    subst z
    by_cases a49 : 49 ≤ a
    · exfalso
      refine pass h49 [(3,1),(5,1),(17,u),(19,v),(23,w),(37,2)] [(a,i),(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw]
      · exact ⟨a49,ha',pa,oa,hi,hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    have ea : a = 41 ∨ a = 43 ∨ a = 47 := by have := smallPrime pa (by omega); omega
    rcases ea with rfl|rfl|rfl
    · by_cases h : 55 ≤ p
      · exfalso
        refine pass h41 [(3,1),(5,1),(17,u),(19,v),(23,w),(37,2),(41,i)]
          [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
        · norm_num [hu,hv,hw,hi]
        · exact ⟨h,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
      exact Or.inl ⟨rfl,by omega⟩
    · exfalso
      refine pass h43 [(3,1),(5,1),(17,u),(19,v),(23,w),(37,2),(43,i)]
        [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
      · norm_num [hu,hv,hw,hi]
      · exact ⟨hp,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
    · by_cases h : 73 ≤ p
      · exfalso
        refine pass h47 [(3,1),(5,1),(17,u),(19,v),(23,w),(37,2),(47,i)]
          [(p,j),(q,k),(r,l)] rfl ?_ ?_ rfl
        · norm_num [hu,hv,hw,hi]
        · exact ⟨h,hp',pp,op,hj,hq,hq',pq,oq,hk,hr,hr',pr',or',hl,trivial⟩
      exact Or.inr ⟨rfl,by omega⟩
  have heq : n = value a p q r u v w z i j k l := by
    rw [pr]
    simp only [productOf, value, initial, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq] at bound odd weird
  exact notWeird pa pp pq pr' hcase ha41 hp hq hr hu hv hw hz hi hj hk hl bound odd weird

end OddWeirdAfterSeventeen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  exact OddWeirdAfterSeventeen.finish
