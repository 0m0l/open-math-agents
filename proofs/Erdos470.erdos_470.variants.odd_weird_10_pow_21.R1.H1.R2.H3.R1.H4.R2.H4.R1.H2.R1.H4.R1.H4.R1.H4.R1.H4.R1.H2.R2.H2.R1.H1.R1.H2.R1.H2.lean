import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Odd weird numbers with 3⁵, 7ᵘ, 19ᵛ, 23ʸ and five larger primes

Credit: @sturdy4days. This verifies a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906) on odd weird numbers below 10²¹.

The proper divisors of 743337 cover every subset sum from 46 to 654377.
Residues from coprime divisors of the seed let us raise the exponents
of 7, 19 and 23. A digit argument adjoins each remaining prime power.
Taking complements gives the required sum when the excess σ(n) − 2n is
at least 46. Smaller positive excesses are multiples of 14. The seed
already represents 28 and 42. The only missing value is 14.

A kernel-checked search excludes the remaining excesses. Every proper
prefix a has w = σ(a) < 2a and gcd(2a,w) divides the final excess.
Size and ratio bounds give monotone cutoffs. With h = 2a − w and final
prime t, exponent one forces the excess to equal w mod h. Higher powers
force t = 1 + ⌊w/h⌋ and the excess to equal w(1+t) mod t².

The proof adapts @sturdy4days' earlier cases, including receipts 96448,
96456 and 96457. Its divisor-sum and disjoint-union lemmas build on
@tic-top's 311 case and the work cited there.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace FivePrimeGap23

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (w%h != 14 && (w*(2+w/h))%((1+w/h)^2) != 14)

private def eligible (x : ℕ) : Bool :=
  Nat.ble 29 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5,6]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || 14 % Nat.gcd (2*n) w != 0 || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)

private def stageS := grow 0 14900 finish

private def stageR := grow 1 1200 stageS

/-- Split by the first two free primes to keep each kernel check small. -/
private def part (p q : ℕ) : ℕ :=
  if p = 29 then 0 else if p = 31 then (if q < 47 then 1 else 2) else 3

private def afterQ (b p q n w : ℕ) : Bool :=
  part p q != b || stageR q n w

private def stageQ (b p n w : ℕ) := grow 2 175 (afterQ b p) p n w

private def stageP (u b v y : ℕ) := enter (grow 3 102 (stageQ b)) 27
  (243*7^u*19^v*23^y) (364*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y)

private def row (u b : ℕ) : Bool :=
  [1,2,3,4,5,6,7].all fun v => indices.all (stageP u b v)

private def rows (u : ℕ) : Bool := [0,1,2,3].all (row u)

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
  [247779, 106191, 82593, 39123, 35397, 32319, 27531, 13041, 11799, 10773, 9177, 5589, 4617, 4347, 3933, 3591, 3059, 1863, 1701, 1539, 1449, 1311, 1197, 621, 567, 513, 483, 437, 399, 243, 207, 189, 171, 161, 133, 81, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]

private theorem seedFull : Full 743337 := by
  have h : ordered 743337 743337 seed = true := by decide +kernel
  have hsum : seed.sum = 654423 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))

private theorem seedTiny {n t : ℕ} (hd : 743337 ∣ n) (hn : 0 < n)
    (ht : t < 46) (ht' : 0 < t) (hm : 14 ∣ t) (hne : t ≠ 14) : Paid n t := by
  let l : List ℕ := [27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 743337 743337 l = true := by decide +kernel
  apply pay h hd hn
  apply ofMask (ofOrdered h).1
  rcases (show t = 28 ∨ t = 42 by omega) with rfl | rfl <;> decide +kernel

/-- For the three varying exponents we use residue representatives in a fixed coprime factor. -/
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

private lemma padStep {a b q : ℕ} (ha : 743337 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 43) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2099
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

private lemma padPow {a b q : ℕ} (ha : 743337 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 43) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (a : ℕ) : Prop := 743337 ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 743337)
    (hp : q.Prime) (hq : q ≤ 43) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private theorem coreFull {u v y : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) : Ready (243*7^u*19^v*23^y) := by
  have r0 : Ready 743337 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 243 19 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have he : 243*7^u*19^v*23^y =
      743337*7^(u-1)*19^(v-1)*23^(y-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1a : PLift (row 1 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1b : PLift (row 1 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1c : PLift (row 1 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1d : PLift (row 1 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (rows 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (rows 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (rows 4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (rows 5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (rows 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (rows 7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert8 : PLift (rows 8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert9 : PLift (rows 9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert10 : PLift (rows 10 = true) := ⟨by decide +kernel⟩

private lemma walkOK {l : List ℕ} {cut test : ℕ → Bool} {p : ℕ}
    (ord : l.Pairwise (· ≤ ·)) (hm : p ∈ l)
    (allowed : ∀ x ≤ p, cut x = false)
    (h : walk cut test l = true) : test p = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [walk, allowed _ (le_refl _)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · rw [walk, allowed _ (le _ hmem)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact ih tail hmem h.2

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private lemma stageOK {u v y : ℕ} (p q : ℕ)
    (hu : 1 ≤ u) (hu' : u ≤ 10) (hv : 1 ≤ v) (hv' : v ≤ 7) (hy : 1 ≤ y) (hy' : y ≤ 6) :
    stageP u (part p q) v y = true := by
  have hr : rows u = true := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [rows, List.all_cons, List.all_nil, Bool.and_eq_true]
      exact ⟨cert1a.down, cert1b.down, cert1c.down, cert1d.down, True.intro⟩
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
    · exact cert8.down
    · exact cert9.down
    · exact cert10.down
  have hh : part p q ∈ [0,1,2,3] := by
    unfold part
    split_ifs <;> simp
  simp only [rows, row, List.all_eq_true] at hr
  exact hr (part p q) hh v (by simp; omega) y (by simp [indices]; omega)

private def Needed (n w : ℕ) : Prop := w < 2*n ∧ Nat.gcd (2*n) w ∣ 14

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  have g1 : Nat.gcd (2*n) w ∣ 2*(n*p^e) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have g2 : Nat.gcd (2*n) w ∣ w*sigmaPE p e :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  refine ⟨?_, dvd_trans (Nat.dvd_gcd g1 g2) h.2⟩
  have hg : p^e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! hh
  have hx := Nat.mul_le_mul hh hg
  rw [Nat.mul_assoc] at hx
  exact (not_le_of_gt h.1) hx

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne] at h
  exact h.resolve_left (not_or.mpr ⟨not_le_of_gt need.1, not_not.mpr (Nat.mod_eq_zero_of_dvd need.2)⟩)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 29 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 29) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 29 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 6)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have allow : ∀ x ≤ p, cutAt n w m x = false := by
    intro x hx
    have b : n*x^(m+2) < 10^21 := calc
      _ = n*x*x^(m+1) := by ring
      _ ≤ n*p^e*p^(m+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hx.trans (grows pp.pos he))) (Nat.pow_le_pow_left hx _)
      _ < _ := bound
    simp only [cutAt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
    exact ⟨b,fun h1 => ab x h1 hx⟩
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp h
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have top := walkOK ord (choice pp hp' low) allow hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private def value (p q r s t u v y i j k l m : ℕ) :=
  243*7^u*19^v*23^y*p^i*q^j*r^k*s^l*t^m

private def total (p q r s t u v y i j k l m : ℕ) :=
  364*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t m

private def prefixN (p q r s u v y i j k l : ℕ) :=
  243*7^u*19^v*23^y*p^i*q^j*r^k*s^l

private def prefixW (p q r s u v y i j k l : ℕ) :=
  364*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private lemma limits {p q r s t u v y i j k l m : ℕ}
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (hab : 2 * value p q r s t u v y i j k l m < total p q r s t u v y i j k l m) :
    10 * (total p q r s t u v y i j k l m - 2 * value p q r s t u v y i j k l m) ≤ 5 * value p q r s t u v y i j k l m := by
  have hrat : 243*6*18*22*28^5 * total p q r s t u v y i j k l m ≤
      364*7*19*23*29^5 * value p q r s t u v y i j k l m := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (243*364) (sigma_bound (p := 7) (a := 6) (by decide) u))
      (sigma_bound (p := 19) (a := 18) (by decide) v))
      (sigma_bound (p := 23) (a := 22) (by decide) y))
      (sigma_bound (p := p) (a := 28) (by omega) i))
      (sigma_bound (p := q) (a := 28) (by omega) j))
      (sigma_bound (p := r) (a := 28) (by omega) k))
      (sigma_bound (p := s) (a := 28) (by omega) l))
      (sigma_bound (p := t) (a := 28) (by omega) m))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hrat
  omega

private lemma estimateP {n w p q r s t i j k l m x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s) (ht : x ≤ t)
    (hab : 2*(n*p^i*q^j*r^k*s^l*t^m) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t m) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
      (sigma_bound (a := x-1) (p := t) (by omega) m))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l*t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r s t j k l m x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s) (ht : x ≤ t)
    (hab : 2*(n*q^j*r^k*s^l*t^m) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t m) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
      (sigma_bound (a := x-1) (p := t) (by omega) m))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l*t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateR {n w r s t k l m x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s) (ht : x ≤ t)
    (hab : 2*(n*r^k*s^l*t^m) < w*sigmaPE r k*sigmaPE s l*sigmaPE t m) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
      (sigma_bound (a := x-1) (p := t) (by omega) m))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l*t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE r k*sigmaPE s l*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateS {n w s t l m x : ℕ} (hx : 1 < x)
    (hs : x ≤ s) (ht : x ≤ t)
    (hab : 2*(n*s^l*t^m) < w*sigmaPE s l*sigmaPE t m) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (sigma_bound (a := x-1) (p := s) (by omega) l)
      (sigma_bound (a := x-1) (p := t) (by omega) m))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l*t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE s l*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateT {n w t m x : ℕ} (hx : 1 < x)
    (ht : x ≤ t)
    (hab : 2*(n*t^m) < w*sigmaPE t m) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := t) (by omega) m)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma sizes {p q r s t u v y i j k l m : ℕ}
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s t u v y i j k l m < 10^21) :
    u ≤ 10 ∧ v ≤ 7 ∧ y ≤ 6 ∧ i ≤ 6 ∧ j ≤ 6 ∧ k ≤ 6 ∧ l ≤ 6 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hI : 29 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 29 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 29 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 29 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  have hM : 29 ≤ t^m := le_trans (by omega) (grows (by omega) hm)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^11 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hb : 243*7^11*19*23*29*29*29*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hx)
      hV)
      hY)
      hI)
      hJ)
      hK)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 19^8 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hb : 243*7*19^8*23*29*29*29*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hx)
      hY)
      hI)
      hJ)
      hK)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 23^7 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hb : 243*7*19*23^7*29*29*29*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hV)
      hx)
      hI)
      hJ)
      hK)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 29^7 ≤ p^i := (Nat.pow_le_pow_left (by omega : 29 ≤ p) 7).trans (Nat.pow_le_pow_right (by omega) h)
    have hb : 243*7*19*23*29^7*29*29*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hV)
      hY)
      hx)
      hJ)
      hK)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 29^7 ≤ q^j := (Nat.pow_le_pow_left (by omega : 29 ≤ q) 7).trans (Nat.pow_le_pow_right (by omega) h)
    have hb : 243*7*19*23*29*29^7*29*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hV)
      hY)
      hI)
      hx)
      hK)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 29^7 ≤ r^k := (Nat.pow_le_pow_left (by omega : 29 ≤ r) 7).trans (Nat.pow_le_pow_right (by omega) h)
    have hb : 243*7*19*23*29*29*29^7*29*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hV)
      hY)
      hI)
      hJ)
      hx)
      hL)
      hM)
    omega
  · by_contra! h
    have hx : 29^7 ≤ s^l := (Nat.pow_le_pow_left (by omega : 29 ≤ s) 7).trans (Nat.pow_le_pow_right (by omega) h)
    have hb : 243*7*19*23*29*29*29*29^7*29 ≤ value p q r s t u v y i j k l m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 243)
      hU)
      hV)
      hY)
      hI)
      hJ)
      hK)
      hx)
      hM)
    omega

private lemma caps {a p q r s t i j k l m : ℕ}
    (ha : 743337 ≤ a)
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : a*p^i*q^j*r^k*s^l*t^m < 10^21) :
    460*(p+1) ≤ 5*a ∧
    460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧
    460*(s+1) ≤ 5*(a*p^i*q^j*r^k) ∧
    460*(t+1) ≤ 5*(a*p^i*q^j*r^k*s^l) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have tm := grows (by omega : 0 < t) hm
  have h0 := ha
  have h1 : 21556773 ≤ (a*p^i) := Nat.mul_le_mul h0 (by omega : 29 ≤ p^i)
  have h2 : 625146417 ≤ (a*p^i*q^j) := Nat.mul_le_mul h1 (by omega : 29 ≤ q^j)
  have h3 : 18129246093 ≤ (a*p^i*q^j*r^k) := Nat.mul_le_mul h2 (by omega : 29 ≤ r^k)
  have h4 : 525748136697 ≤ (a*p^i*q^j*r^k*s^l) := Nat.mul_le_mul h3 (by omega : 29 ≤ s^l)
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 743337*8079*8079*8079*8079*8079 ≤ a*p^i*q^j*r^k*s^l*t^m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0
      (by omega))
      (by omega))
      (by omega))
      (by omega))
      (by omega))
    omega
  · by_contra! h
    have hx : 21556773*234312*234312*234312*234312 ≤ a*p^i*q^j*r^k*s^l*t^m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1
      (by omega))
      (by omega))
      (by omega))
      (by omega))
    omega
  · by_contra! h
    have hx : 625146417*6795069*6795069*6795069 ≤ a*p^i*q^j*r^k*s^l*t^m :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2
      (by omega))
      (by omega))
      (by omega))
    omega
  · by_contra! h
    have hx : 18129246093*197057022*197057022 ≤ a*p^i*q^j*r^k*s^l*t^m :=
      (Nat.mul_le_mul (Nat.mul_le_mul h3
      (by omega))
      (by omega))
    omega
  · by_contra! h
    have hx : 525748136697*5714653659 ≤ a*p^i*q^j*r^k*s^l*t^m :=
      (Nat.mul_le_mul h4
      (by omega))
    omega

private lemma checked {p q r s t u v y i j k l m : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s t u v y i j k l m < 10^21)
    (hab : 2 * value p q r s t u v y i j k l m < total p q r s t u v y i j k l m)
    (need : Needed (prefixN p q r s u v y i j k l) (prefixW p q r s u v y i j k l)) :
    finish s (prefixN p q r s u v y i j k l) (prefixW p q r s u v y i j k l) = true := by
  obtain ⟨hu',hv',hy',hi',hj',hk',hl'⟩ := sizes hp hq hr hs ht hu hv hy hi hj hk hl hm bound
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have tm := grows (by omega : 0 < t) hm
  let a := 243*7^u*19^v*23^y
  let b := 364*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y
  have dR : Needed (a*p^i*q^j*r^k) (b*sigmaPE p i*sigmaPE q j*sigmaPE r k) :=
    neededDown (p := s) (e := l) need
  have dQ := neededDown dR
  have dP := neededDown dQ
  have dB := neededDown dP
  have sB := enterOK (x := 27) (next := grow 3 102 (stageQ (part p q))) dB
    (stageOK p q hu hu' hv hv' hy hy')
  have bP : a*p^i*p^(3+1) < 10^21 := calc
    _ = a*p^i*p*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l*t^m := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cP := growOK (m := 3) (lim := 102) (next := stageQ (part p q)) pp hp hp hi hi' bP dP
    (fun x h1 hx => estimateP h1 hx (by omega) (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(2+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l*t^m := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cQ := growOK (m := 2) (lim := 175) (next := afterQ (part p q) p) pq hq (by omega) hj hj' bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) (by omega) hab) cP
  simp [afterQ] at cQ
  have bR : a*p^i*q^j*r^k*r^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*r^k*r*r := by ring
    _ ≤ a*p^i*q^j*r^k*s^l*t^m := (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
    _ < _ := bound
  have cR := growOK (m := 1) (lim := 1200) (next := stageS) pr hr (by omega) hk hk' bR dR
    (fun x h1 hx => estimateR h1 hx (by omega) (by omega) hab) cQ
  have bS : a*p^i*q^j*r^k*s^l*s^(0+1) < 10^21 := calc
    _ = a*p^i*q^j*r^k*s^l*s := by ring
    _ ≤ a*p^i*q^j*r^k*s^l*t^m := (Nat.mul_le_mul_left _ (by omega))
    _ < _ := bound
  exact growOK (m := 0) (lim := 14900) (next := finish) ps hs (by omega) hl hl' bS need
    (fun x h1 hx => estimateS h1 hx (by omega) hab) cR
private lemma sigmaPE_pos (s e : ℕ) : 1 ≤ sigmaPE s e := by
  induction e with
  | zero => exact le_refl _
  | succ e ih => rw [sigmaPE]; omega

private lemma twoDigits (s e : ℕ) :
    sigmaPE s (e+2) = 1+s+s^2*sigmaPE s e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE, ih, sigmaPE]
    ring

/-- An excess below the coefficient w forces the last prime into a single
division interval, provided its exponent is at least two. -/
private lemma lastSquare {a w s e t h : ℕ} (hs : 29 ≤ s)
    (hw : 22 < w) (hh : h+w = 2*a) (ht : t ≤ 22)
    (he : w*sigmaPE s (e+2) = 2*(a*s^(e+2))+t)
    (upper : h*s < 2*a) :
    (w*(2+w/h)) % ((1+w/h)^2) = t := by
  have lo : w < h*s := by
    by_contra! hle
    have low : 1 + s^(e+1) + s^(e+2) ≤ sigmaPE s (e+2) := by
      rw [sigmaPE, sigmaPE]
      exact Nat.add_le_add_right (Nat.add_le_add_right (sigmaPE_pos s e) _) _
    have bad : w+2*(a*s^(e+2)) ≤ w*sigmaPE s (e+2) := calc
      _ = w + (h+w)*s^(e+2) := by rw [hh]; ring
      _ = w + h*s*s^(e+1) + w*s^(e+2) := by ring
      _ ≤ w + w*s^(e+1) + w*s^(e+2) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) _
      _ = w*(1+s^(e+1)+s^(e+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left w low
    omega
  have div : w / h = s-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]; omega
    · rw [show s-1+1=s by omega, Nat.mul_comm]; exact lo
  have eq : w*(1+s) + s^2*(w*sigmaPE s e) = t + s^2*(2*a*s^e) := by
    rw [twoDigits] at he
    calc
      _ = w*(1+s+s^2*sigmaPE s e) := by ring
      _ = _ := by rw [he]; ring
  have congr := congrArg (fun z => z % (s^2)) eq
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 29^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr

private lemma lastStage {a w r s l : ℕ}
    (hr : 29 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    w*sigmaPE s l - 2*(a*s^l) ≠ 14 := by
  intro bad
  have he : w*sigmaPE s l = 2*(a*s^l)+14 := by omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateT (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hnd : Nat.gcd (2*a) w ∣ 14 := by
    rw [← bad]
    apply Nat.dvd_sub
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have info := test ⟨hw,hnd⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 22 < w := by
    have hx := estimateT (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+14 := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : 14 < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      omega
    apply one
    change w%h = 14
    nth_rw 1 [e1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
  · exact many (lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh (by decide) he upper)

private lemma noBase {p u v y : ℕ} (pp : p.Prime) (hp : 29 ≤ p) :
    ¬ p ∣ 243*7^u*19^v*23^y := by
  have h0 : ¬ p ∣ 243 := by
    rw [show 243 = (3 : ℕ)^5 by decide]
    exact ndvd_pow pp (by decide) (by omega)
  exact ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp h0 (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))

private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (243*7^u*19^v*23^y).divisors, d =
      364*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h19 : ¬ 19 ∣ 243*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 243*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  rw [sig_mul_pow p23 h23, sig_mul_pow p19 h19, sig_mul_pow p7 (by decide),
    show 243 = (3 : ℕ)^5 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
  rfl

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma evenFactor (p q r s t u v y i j k l m : ℕ) : 14 ∣ total p q r s t u v y i j k l m := by
  unfold total
  iterate 8 apply dvd_mul_of_dvd_left
  decide

theorem notWeird {p q r s t u v y i j k l m : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s t u v y i j k l m < 10^21)
    (hw : (value p q r s t u v y i j k l m).Weird)
    (proper : ∀ d ∈ (value p q r s t u v y i j k l m).properDivisors, d.Deficient) : False := by
  have hnp := noBase (u := u) (v := v) (y := y) pp hp
  have hnq : ¬ q ∣ 243*7^u*19^v*23^y*p^i :=
    ndvd_mul2 pq (noBase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 243*7^u*19^v*23^y*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 243*7^u*19^v*23^y*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  have hnt : ¬ t ∣ 243*7^u*19^v*23^y*p^i*q^j*r^k*s^l :=
    ndvd_mul2 pt (ndvd_mul2 pt (ndvd_mul2 pt (ndvd_mul2 pt (noBase pt (by omega))
      (ndvd_pow pt pp (by omega))) (ndvd_pow pt pq (by omega))) (ndvd_pow pt pr (by omega)))
      (ndvd_pow pt ps (by omega))
  let n := value p q r s t u v y i j k l m
  let w := total p q r s t u v y i j k l m
  let a := prefixN p q r s u v y i j k l
  let b := prefixW p q r s u v y i j k l
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*t^m).divisors, d = b*sigmaPE t m
    rw [sig_mul_pow (A := a) pt hnt, hpre]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have ht1 := pt.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  have hcore := coreFull hu hv hy
  have hbase : 743337 ∣ 243*7^u*19^v*23^y := hcore.1
  have hb := Nat.le_of_dvd (by positivity) hbase
  obtain ⟨cp,cq,cr,cs,ct⟩ := caps hb hp hq hr hs ht hi hj hk hl hm bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pp pq pr ps hp hq hr hs ht hu hv hy hi hj hk hl hm bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 743337 ∣ a := dvd_trans (dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*t^m := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < t) (grows ht1 hm)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gap : w - 2*n ≠ 14 := lastStage
        (by omega : 29 ≤ s) ht hm ct hw' hab hcheck
      have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 743337) (dvd_trans hda han)
      have h14 : 14 ∣ w := evenFactor _ _ _ _ _ _ _ _ _ _ _ _ _
      exact seedTiny (dvd_trans hda han) hn tiny (by omega) (by omega) gap
    · have cap := limits hp hq hr hs ht hab
      have fP := extend (by positivity) pp hnp cp hcore.2.2 i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      have fS := extend (by positivity) ps hns cs fR l
      exact extend (by positivity) pt hnt ct fS m (w-2*n) (by omega) cap
  obtain ⟨T,ht',he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht' (by rw [hsig]; exact he))

end FivePrimeGap23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy', hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hlen
  simp only [List.length_cons, Nat.succ.injEq] at hlen
  rw [List.foldr_cons] at hy'
  obtain ⟨hp, -, pp, -, hi, hy''⟩ := hy'
  change 1 ≤ i at hi
  have hp29 : 29 ≤ p := by
    by_contra! h
    have test : ∀ n : Fin 29, 25 ≤ n.val → ¬ n.val.Prime := by decide +kernel
    exact test ⟨p,h⟩ hp pp
  rcases ys with _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,m⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy''
  obtain ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk,
    ⟨hs, -, ps, -, hl, ⟨ht, -, pt, -, hm, -⟩⟩⟩⟩ := hy''
  suffices h : ∀ N : ℕ, N = FivePrimeGap23.value p q r s t u v y i j k l m →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FivePrimeGap23.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact FivePrimeGap23.notWeird pp pq pr ps pt hp29 hq hr hs ht hu hv hy hi hj hk hl hm hN hw hprop
