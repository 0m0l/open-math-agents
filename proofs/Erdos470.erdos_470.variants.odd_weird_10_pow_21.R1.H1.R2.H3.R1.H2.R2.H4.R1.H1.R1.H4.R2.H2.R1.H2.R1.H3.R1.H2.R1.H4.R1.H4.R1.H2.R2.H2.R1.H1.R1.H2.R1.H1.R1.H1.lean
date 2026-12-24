import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Closing `3⁴ · 5ᵘ · 19ᵛ · pⁱ · qʲ · rᵏ · sˡ < 10²¹` from `u ≥ 2, v ≥ 4, p ≥ 41`

We reduce `closes [(3,4,true),(5,1,false),(19,1,false)] 21 4 (10^21)` to the single
supplied branch `closes [(3,4,true),(5,2,false),(19,4,false)] 41 4 (10^21)`:

1. If `u ≥ 2`, `v ≥ 4`, and `p ≥ 41`, invoke the premise directly.
2. If `u ≥ 2`, `v ≥ 4`, and `p < 41`, then `p ≤ 37` (since `p` is prime), so the proper
   divisor `3⁴ · 5ᵘ · 19ᵛ · pⁱ` already has abundancy at least
   `(121/81)·(31/25)·(137561/130321)·(38/37) > 2`, contradicting deficiency of proper divisors.
3. Otherwise `u = 1` or `v ∈ {1, 2, 3}`. Then `σ(n) - 2n` is divisible by `3` (when `u = 1`
   or `v = 2`) or by `5` (when `v = 1` or `v = 3`). The seeds `7695 = 3⁴·5·19` and
   `38475 = 3⁴·5²·19` cover all multiples of `3` and `5` below `35` and every integer in
   `[35, 0.8·a]` via proper divisor sums; padding and two-digit-width extension lift this
   to `n` (with deficiency lower bounds following from divisibility by `6`, `10`, or `30`).

The divisor-sum bitset, padding, complement, and two-digit-width extension helpers follow
the proof in
`proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H1.lean`.
-/

namespace ThreeFourFiveNineteen

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE, Nat.add_comm]
  | succ e ih =>
    calc
      sigmaPE p (e + 2) = sigmaPE p (e + 1) + p ^ (e + 2) := rfl
      _ = (1 + p * sigmaPE p e) + p * p ^ (e + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (sigmaPE p e + p ^ (e + 1)) := by ring
      _ = 1 + p * sigmaPE p (e + 1) := rfl

private lemma sigmaPE_ratio_mono {p e1 e2 : ℕ} (h : e1 ≤ e2) :
    sigmaPE p e1 * p ^ e2 ≤ sigmaPE p e2 * p ^ e1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show e1 + (k + 1) = (e1 + k) + 1 by omega, pow_succ, sigmaPE_succ_eq]
    calc
      sigmaPE p e1 * (p ^ (e1 + k) * p) = (sigmaPE p e1 * p ^ (e1 + k)) * p := by ring
      _ ≤ (sigmaPE p (e1 + k) * p ^ e1) * p := Nat.mul_le_mul_right p (ih (Nat.le_add_right e1 k))
      _ = p * sigmaPE p (e1 + k) * p ^ e1 := by ring
      _ ≤ (1 + p * sigmaPE p (e1 + k)) * p ^ e1 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

private lemma even_sigmaPE_of_odd {t e : ℕ} (ht : t % 2 = 1) (he : e % 2 = 1) :
    2 ∣ sigmaPE t e := by
  obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr he
  induction k with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    change 2 ∣ sigmaPE t (2 * k + 1) + t ^ (2 * k + 2) + t ^ (2 * k + 3)
    have h1 : t ^ (2 * k + 2) % 2 = 1 := by simp [Nat.pow_mod, ht]
    have h2 : t ^ (2 * k + 3) % 2 = 1 := by simp [Nat.pow_mod, ht]
    omega

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a ^ b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma sigma_bound {p a : ℕ} (h : a + 1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a + 1) * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p ^ (e + 1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma sigmaLower {p A e : ℕ} (hp : p ≤ A) (he : 1 ≤ e) :
    (A + 1) * p ^ e ≤ A * sigmaPE p e := by
  cases e with
  | zero => omega
  | succ e =>
    have low : p ^ e ≤ sigmaPE p e := by
      cases e with
      | zero => simp [sigmaPE]
      | succ e => rw [sigmaPE]; omega
    have t : p ^ (e + 1) ≤ A * sigmaPE p e := by
      rw [pow_succ']
      exact Nat.mul_le_mul hp low
    rw [sigmaPE, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

private lemma baseLow {x p j e : ℕ} (hx : x ≤ p) (hp : 0 < p) (he : j ≤ e) :
    x ^ j ≤ p ^ e :=
  (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hp he)

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 69) - 1
  ((mask l >>> 35) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 69) (s - d) && spans l (s - d)

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 35 ≤ t → 10 * t ≤ 8 * a → Paid a t

private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩

private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t - d))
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
    (hl : 35 ≤ t) (hu : t + 35 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 35)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 35 < l.sum - 69 by omega, decide_true, Bool.and_true,
    show 35 + (t - 35) = t by omega] at hb
  exact ofMask hn t hb

private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 35 ≤ t) (hu : t + 35 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 35 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t - x) (by omega) (by omega)) (by omega)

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

private lemma padStep {a b q : ℕ} (ha : 7695 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 19) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q * a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 786
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x, hx, he, hpay⟩ := rep (t % q) (Nat.mod_lt t hqp)
  let y := (t - x) / q
  have heq : t = x + q * y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t - x) % q = 0 := by
      have h3 : q ∣ t - x := by
        rw [show t - x = q * (t / q) - q * (x / q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t - x) q
    unfold y
    omega
  have hy : 35 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10 * y ≤ 8 * a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q * (10 * y) = 10 * (q * y) by ring, show q * (8 * a) = 8 * (q * a) by ring]
    omega
  obtain ⟨u, hu, hu'⟩ := hpay
  obtain ⟨v, hv, hv'⟩ := base y hy hy'
  obtain ⟨s, hsub, he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s, hsub, by rw [he', hu', hv', ← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 7695 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 19) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a * q ^ k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a * q ^ k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a * q ^ (k + 1) = q * (a * q ^ k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 7695 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 19) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a * q ^ k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def Near (a : ℕ) : Prop :=
  ∀ t < 35, Paid a t ∨ (0 < t ∧ Paid a (t - 1))

private lemma nearUp {a b : ℕ} (hd : a ∣ b) (hb : 0 < b) (h : Near a) : Near b := by
  intro t ht
  rcases h t ht with h | ⟨hp, h⟩
  · exact Or.inl (liftPaid hd hb h)
  · exact Or.inr ⟨hp, liftPaid hd hb h⟩

private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 10 * (35 + 2 * q) ≤ 8 * a) (base : Near a ∧ Full a) (j : ℕ) :
    Near (a * q ^ j) ∧ Full (a * q ^ j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have hq := hp.pos
    have hB : 0 < a * q ^ j := by positivity
    refine ⟨nearUp (dvd_mul_right _ _) (by positivity) base.1, ?_⟩
    intro t hl ht
    have he : a * q ^ (j + 1) = q * (a * q ^ j) := by ring
    rw [he] at ht ⊢
    let x := 35 + (t - 35) % q
    let y := (t - 35) / q
    have eq : t = x + q * y := by
      unfold x y
      have hdm := Nat.mod_add_div (t - 35) q
      omega
    have rem : 35 ≤ x ∧ x < 35 + q := by
      unfold x
      have h := Nat.mod_lt (t - 35) hq
      omega
    have hyl : 10 * y ≤ 8 * (a * q ^ j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10 * y) = 10 * (q * y) by ring,
          show q * (8 * (a * q ^ j)) = 8 * (q * (a * q ^ j)) by ring]
      omega
    have hpay : Paid (a * q ^ j) y ∨ (0 < y ∧ Paid (a * q ^ j) (y - 1)) := by
      by_cases hy : 35 ≤ y
      · exact Or.inl (ih.2 y hy hyl)
      · exact ih.1 y (by omega)
    obtain ⟨r, s, hr, hs, hxy⟩ : ∃ r s, Paid a r ∧ Paid (a * q ^ j) s ∧ t = r + q * s := by
      rcases hpay with h | ⟨hpos, h⟩
      · exact ⟨x, y, base.2 x rem.1 (by omega), h, eq⟩
      · refine ⟨x + q, y - 1, base.2 (x + q) (by omega) (by omega), h, ?_⟩
        have low : q ≤ q * y := by simpa using Nat.mul_le_mul_left q hpos
        rw [Nat.mul_sub, Nat.mul_one]
        omega
    obtain ⟨u, hu, hu'⟩ := hr
    obtain ⟨v, hv, hv'⟩ := hs
    obtain ⟨s, hsub, heq⟩ := combine ha hp hna (dvd_mul_right a (q ^ j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hu', hv', ← hxy]⟩

private lemma nearTest {a : ℕ} (ds : List ℕ) (ha : 0 < a)
    (h : ordered a a ds = true)
    (test : ∀ t : Fin 35, (mask ds).testBit t.val = true ∨
      (0 < t.val ∧ (mask ds).testBit (t.val - 1) = true)) : Near a := by
  intro t ht
  have give (u : ℕ) (hbit : (mask ds).testBit u = true) : Paid a u :=
    pay h (dvd_refl _) ha (ofMask (ofOrdered h).1 u hbit)
  rcases test ⟨t, ht⟩ with h | ⟨hp, h⟩
  · exact Or.inl (give _ h)
  · exact Or.inr ⟨hp, give _ h⟩

private lemma dvdTest {a n t d : ℕ} (ds : List ℕ) (hd : a ∣ n) (hn : 0 < n)
    (h : ordered a a ds = true) (test : ∀ x : Fin 35, d ∣ x.val → (mask ds).testBit x.val = true)
    (ht : t < 35) (div : d ∣ t) : Paid n t :=
  pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t, ht⟩ div))

private def seedSmall : List ℕ :=
  [2565, 1539, 855, 513, 405, 285, 171, 135, 95, 81, 57, 45, 27, 19, 15, 9, 5, 3, 1]

private theorem nearSmall : Near 7695 :=
  nearTest [27, 19, 15, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tinySmall3 {n t : ℕ} (hd : 7695 ∣ n) (hn : 0 < n)
    (ht : t < 35) (div : 3 ∣ t) : Paid n t :=
  dvdTest [27, 19, 15, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem seedSmallFull : Full 7695 := by
  have h : ordered 7695 7695 seedSmall = true := by decide +kernel
  have sum : seedSmall.sum = 6825 := by decide +kernel
  have cover : spans seedSmall seedSmall.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreSmall {v : ℕ} (hv : 1 ≤ v) :
    Ready 7695 (3 ^ 4 * 5 ^ 1 * 19 ^ v) := by
  have r0 : Ready 7695 7695 := ⟨dvd_refl _, by decide, seedSmallFull⟩
  have hp19 : Pads 405 19 :=
    ofPadTest (ds := [81, 45, 27, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp19 (v - 1)
  have heq : 3 ^ 4 * 5 ^ 1 * 19 ^ v = 7695 * 19 ^ (v - 1) := by
    nth_rw 1 [show v = 1 + (v - 1) by omega]
    rw [pow_add]
    ring
  rw [heq]
  exact r1

private def seedLarge : List ℕ :=
  [12825, 7695, 4275, 2565, 2025, 1539, 1425, 855, 675, 513, 475, 405, 285, 225, 171,
   135, 95, 81, 75, 57, 45, 27, 25, 19, 15, 9, 5, 3, 1]

private theorem nearLarge : Near 38475 :=
  nearTest [27, 25, 19, 15, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tinyLarge3 {n t : ℕ} (hd : 38475 ∣ n) (hn : 0 < n)
    (ht : t < 35) (div : 3 ∣ t) : Paid n t :=
  dvdTest [27, 25, 19, 15, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem tinyLarge5 {n t : ℕ} (hd : 38475 ∣ n) (hn : 0 < n)
    (ht : t < 35) (div : 5 ∣ t) : Paid n t :=
  dvdTest [27, 25, 19, 15, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem seedLargeFull : Full 38475 := by
  have h : ordered 38475 38475 seedLarge = true := by decide +kernel
  have sum : seedLarge.sum = 36545 := by decide +kernel
  have cover : spans seedLarge seedLarge.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreLarge {u v : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) :
    Ready 38475 (3 ^ 4 * 5 ^ u * 19 ^ v) := by
  have r0 : Ready 38475 38475 := ⟨dvd_refl _, by decide, seedLargeFull⟩
  have hp5 : Pads 1539 5 :=
    ofPadTest (ds := [81, 57, 27, 19, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp5 (u - 2)
  have hp19 : Pads 2025 19 :=
    ofPadTest (ds := [81, 75, 45, 27, 25, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp19 (v - 1)
  have heq : 3 ^ 4 * 5 ^ u * 19 ^ v = 38475 * 5 ^ (u - 2) * 19 ^ (v - 1) := by
    nth_rw 1 [show u = 2 + (u - 2) by omega]
    nth_rw 1 [show v = 1 + (v - 1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private def value (p q r s u v i j k l : ℕ) :=
  3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k * s ^ l

private def total (p q r s u v i j k l : ℕ) :=
  sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v *
    sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l

private lemma estimateP {n w p q r s i j k l : ℕ} (hp : 1 < p)
    (hq : p ≤ q) (hr : p ≤ r) (hs : p ≤ s)
    (hab : 2 * (n * p ^ i * q ^ j * r ^ k * s ^ l) <
      w * sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) :
    2 * n * (p - 1) ^ 4 < w * p ^ 4 := by
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := p - 1) (p := p) (by omega) i)
      (sigma_bound (a := p - 1) (p := q) (by omega) j))
      (sigma_bound (a := p - 1) (p := r) (by omega) k))
    (sigma_bound (a := p - 1) (p := s) (by omega) l)
  rw [show p - 1 + 1 = p by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (n := 4) (by omega : 0 < p - 1))
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ i * q ^ j * r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (p - 1) ^ 4 * (w * sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
      convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r s j k l : ℕ} (hq : 1 < q)
    (hr : q ≤ r) (hs : q ≤ s)
    (hab : 2 * (n * q ^ j * r ^ k * s ^ l) <
      w * sigmaPE q j * sigmaPE r k * sigmaPE s l) :
    2 * n * (q - 1) ^ 3 < w * q ^ 3 := by
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (sigma_bound (a := q - 1) (p := q) (by omega) j)
      (sigma_bound (a := q - 1) (p := r) (by omega) k))
    (sigma_bound (a := q - 1) (p := s) (by omega) l)
  rw [show q - 1 + 1 = q by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (n := 3) (by omega : 0 < q - 1))
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ j * r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (q - 1) ^ 3 * (w * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
      convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateR {n w r s k l : ℕ} (hr : 1 < r) (hs : r ≤ s)
    (hab : 2 * (n * r ^ k * s ^ l) < w * sigmaPE r k * sigmaPE s l) :
    2 * n * (r - 1) ^ 2 < w * r ^ 2 := by
  have bound := Nat.mul_le_mul (sigma_bound (a := r - 1) (p := r) (by omega) k)
    (sigma_bound (a := r - 1) (p := s) (by omega) l)
  rw [show r - 1 + 1 = r by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (n := 2) (by omega : 0 < r - 1))
  apply Nat.lt_of_mul_lt_mul_right (a := r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (r - 1) ^ 2 * (w * sigmaPE r k * sigmaPE s l) := by
      convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateS {n w s l : ℕ} (hs : 1 < s)
    (hab : 2 * (n * s ^ l) < w * sigmaPE s l) :
    2 * n * (s - 1) < w * s := by
  have bound := sigma_bound (a := s - 1) (p := s) (by omega) l
  rw [show s - 1 + 1 = s by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < s - 1)
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (s - 1) * (w * sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma widthP {a w p : ℕ}
    (ha : 7695 ≤ a) (bound : a * p ^ 4 < 10 ^ 21)
    (ab : 2 * a * (p - 1) ^ 4 < w * p ^ 4) (gapP : a < 35000 → w + 24 ≤ 2 * a) :
    10 * (35 + 2 * p) ≤ 8 * a := by
  by_contra! bad
  have small : a < 35000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 13900 ≤ p) 4)
    omega
  have far := Nat.mul_le_mul_right (p ^ 4) (gapP small)
  have close := Nat.mul_le_mul_right (p ^ 3) (by omega : a ≤ 3 * p)
  have eq : p ^ 4 ≤ (p - 1) ^ 4 + 4 * p ^ 3 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Nat.succ_sub_one]
    nlinarith
  have h := Nat.mul_le_mul_left (2 * a) eq
  nlinarith only [ab, far, close, h]

private lemma widthQ {a w q : ℕ}
    (ha : 176985 ≤ a) (bound : a * q ^ 3 < 10 ^ 21)
    (ab : 2 * a * (q - 1) ^ 3 < w * q ^ 3) (gapQ : a < 400000 → w + 18 ≤ 2 * a) :
    10 * (35 + 2 * q) ≤ 8 * a := by
  by_contra! bad
  have small : a < 400000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 150000 ≤ q) 3)
    omega
  have far := Nat.mul_le_mul_right (q ^ 3) (gapQ small)
  have close := Nat.mul_le_mul_right (q ^ 2) (by omega : a ≤ 3 * q)
  have eq : q ^ 3 ≤ (q - 1) ^ 3 + 3 * q ^ 2 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [Nat.succ_sub_one]
    nlinarith
  have h := Nat.mul_le_mul_left (2 * a) eq
  nlinarith only [ab, far, close, h]

private lemma widthR {a w r : ℕ}
    (ha : 4424625 ≤ a) (bound : a * r ^ 2 < 10 ^ 21)
    (ab : 2 * a * (r - 1) ^ 2 < w * r ^ 2) (gapR : a < 20000000 → w + 12 ≤ 2 * a) :
    10 * (35 + 2 * r) ≤ 8 * a := by
  by_contra! bad
  have small : a < 20000000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 7200000 ≤ r) 2)
    omega
  have far := Nat.mul_le_mul_right (r ^ 2) (gapR small)
  have close := Nat.mul_le_mul_right r (by omega : a ≤ 3 * r)
  have eq : r ^ 2 ≤ (r - 1) ^ 2 + 2 * r := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.succ_sub_one]
    nlinarith
  have h := Nat.mul_le_mul_left (2 * a) eq
  nlinarith only [ab, far, close, h]

private lemma widthS {a w s : ℕ}
    (ha : 4424625 ≤ a) (bound : a * s < 10 ^ 21)
    (ab : 2 * a * (s - 1) < w * s) (gapS : a < 51000000000 → w + 6 ≤ 2 * a) :
    10 * (35 + 2 * s) ≤ 8 * a := by
  by_contra! bad
  have small : a < 51000000000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (by omega : 20000000000 ≤ s)
    omega
  have far := Nat.mul_le_mul_right s (gapS small)
  have close : a ≤ 3 * s := by omega
  rw [Nat.mul_sub, Nat.mul_one] at ab
  have h : 2 * a * s < w * s + 2 * a := by omega
  nlinarith only [h, far, close]

private lemma gapP {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (small : 3 ^ 4 * 5 ^ u * 19 ^ v < 35000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v + 24 ≤ 2 * (3 ^ 4 * 5 ^ u * 19 ^ v) := by
  have h1 : u = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ u)))
      (Nat.pow_le_pow_right (by decide : 0 < 19) hv)
    omega
  have h2 : v = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ v))
    omega
  subst u; subst v
  decide

private lemma gapQ {u v p i : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hp : 23 ≤ p)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i <
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i))
    (small : 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i < 400000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i + 18 ≤
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i) := by
  have h1 : u = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ u)))
      (Nat.pow_le_pow_right (by decide : 0 < 19) hv))
      (baseLow hp (by omega) hi)
    omega
  have h2 : v = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ v)))
      (baseLow hp (by omega) hi)
    omega
  subst u; subst v
  have da : 30 ∣ 2 * (3 ^ 4 * 5 ^ 1 * 19 ^ 1 * p ^ i) := by
    refine ⟨3 ^ 3 * 19 * p ^ i, ?_⟩; ring
  have dw : 30 ∣ sigmaPE 3 4 * sigmaPE 5 1 * sigmaPE 19 1 * sigmaPE p i := by
    rw [show sigmaPE 5 1 = 6 by decide, show sigmaPE 19 1 = 20 by decide]
    refine ⟨4 * sigmaPE 3 4 * sigmaPE p i, ?_⟩; ring
  omega

private lemma gapR {u v p q i j : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : 23 ≤ p) (hq : 25 ≤ q)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j <
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j))
    (small : 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j < 20000000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j + 12 ≤
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j) := by
  have h1 : u = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ u)))
      (Nat.pow_le_pow_right (by decide : 0 < 19) hv))
      (baseLow hp (by omega) hi)) (baseLow hq (by omega) hj)
    omega
  have h2 : v = 1 := by
    by_contra! g
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ v)))
      (baseLow hp (by omega) hi)) (baseLow hq (by omega) hj)
    omega
  subst u; subst v
  have da : 30 ∣ 2 * (3 ^ 4 * 5 ^ 1 * 19 ^ 1 * p ^ i * q ^ j) := by
    refine ⟨3 ^ 3 * 19 * p ^ i * q ^ j, ?_⟩; ring
  have dw : 30 ∣ sigmaPE 3 4 * sigmaPE 5 1 * sigmaPE 19 1 * sigmaPE p i * sigmaPE q j := by
    rw [show sigmaPE 5 1 = 6 by decide, show sigmaPE 19 1 = 20 by decide]
    refine ⟨4 * sigmaPE 3 4 * sigmaPE p i * sigmaPE q j, ?_⟩; ring
  omega

private lemma gapS {u v p q r i j k : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hp : 23 ≤ p) (hq : 25 ≤ q) (hr : 27 ≤ r)
    (op : p % 2 = 1) (oq : q % 2 = 1) (or' : r % 2 = 1)
    (caseUV : u = 1 ∨ v ≤ 3)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j * sigmaPE r k <
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k))
    (small : 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k < 51000000000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j * sigmaPE r k + 6 ≤
      2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k) := by
  let a := 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k
  let w := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j * sigmaPE r k
  have six_a : 6 ∣ 2 * a := by
    refine ⟨3 ^ 3 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k, ?_⟩; unfold a; ring
  have ten_a : 10 ∣ 2 * a := by
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le hu
    refine ⟨3 ^ 4 * 5 ^ u' * 19 ^ v * p ^ i * q ^ j * r ^ k, ?_⟩; unfold a; rw [pow_add]; ring
  rcases caseUV with rfl | hv3
  · have dw : 6 ∣ w := by
      unfold w; rw [show sigmaPE 5 1 = 6 by decide]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl 6) _) _) _) _) _
    change w < 2 * a at defic; change w + 6 ≤ 2 * a; omega
  · have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv_cases with rfl | rfl | rfl
    · have dw : 10 ∣ w := by
        unfold w; rw [show sigmaPE 19 1 = 20 by decide]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide : 10 ∣ 20) _) _) _) _
      change w < 2 * a at defic; change w + 6 ≤ 2 * a; omega
    · have d3w : 3 ∣ w := by
        unfold w; rw [show sigmaPE 19 2 = 381 by decide]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide : 3 ∣ 381) _) _) _) _
      have d2w : 2 ∣ w := by
        by_cases hu2 : u = 1
        · subst u; unfold w; rw [show sigmaPE 5 1 = 6 by decide]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 2 ∣ 6) _) _) _) _) _
        by_cases hodd : u % 2 = 1 ∨ i % 2 = 1 ∨ j % 2 = 1 ∨ k % 2 = 1
        · unfold w
          rcases hodd with h | h | h | h
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (even_sigmaPE_of_odd (by decide) h) _) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (even_sigmaPE_of_odd op h) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_sigmaPE_of_odd oq h) _) _
          · exact dvd_mul_of_dvd_right (even_sigmaPE_of_odd or' h) _
        · have hu' : 2 ≤ u := by omega
          have hi' : 2 ≤ i := by omega
          have hj' : 2 ≤ j := by omega
          have hk' : 2 ≤ k := by omega
          have hbig := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (le_refl (3 ^ 4 : ℕ))
              (Nat.pow_le_pow_right (by decide : 0 < 5) hu'))
            (le_refl (19 ^ 2 : ℕ)))
            (baseLow hp (by omega) hi'))
            (baseLow hq (by omega) hj'))
            (baseLow hr (by omega) hk')
          omega
      have dw : 6 ∣ w := by omega
      change w < 2 * a at defic; change w + 6 ≤ 2 * a; omega
    · have dw : 10 ∣ w := by
        unfold w; rw [show sigmaPE 19 3 = 7240 by decide]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (by decide : 10 ∣ 7240) _) _) _) _
      change w < 2 * a at defic; change w + 6 ≤ 2 * a; omega

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2 * a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma lowBefore {a w p e : ℕ} (hw : w * sigmaPE p e < 2 * (a * p ^ e)) :
    w < 2 * a := by
  have hg : p ^ e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! bad
  have h := Nat.mul_le_mul bad hg
  rw [Nat.mul_assoc] at h
  omega

private lemma noFixed {p u v : ℕ} (pp : p.Prime) (hp : 23 ≤ p) :
    ¬ p ∣ 3 ^ 4 * 5 ^ u * 19 ^ v :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))

private lemma sigBase {u v : ℕ} :
    ∑ x ∈ (3 ^ 4 * 5 ^ u * 19 ^ v).divisors, x = sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p19 : Nat.Prime 19 := by decide
  have h5 : ¬ 5 ∣ 3 ^ 4 := by decide
  have h19 : ¬ 19 ∣ 3 ^ 4 * 5 ^ u :=
    ndvd_mul2 p19 (ndvd_pow p19 p3 (by decide)) (ndvd_pow p19 p5 (by decide))
  rw [sig_mul_pow p19 h19, sig_mul_pow p5 h5, sum_divisors_prime_pow_eq_sigmaPE p3 4]

private lemma upperExcess {p q r s u v i j k l : ℕ}
    (hp : 23 ≤ p) (hq : 25 ≤ q) (hr : 27 ≤ r) (hs : 29 ≤ s)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l) :
    10 * (total p q r s u v i j k l - 2 * value p q r s u v i j k l) ≤
      8 * value p q r s u v i j k l := by
  have scale : 2241727488 * total p q r s u v i j k l ≤ 5175336375 * value p q r s u v i j k l := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (121 * 81 : ℕ))
        (sigma_bound (p := 5) (a := 4) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := p) (a := 22) (by omega) i))
        (sigma_bound (p := q) (a := 24) (by omega) j))
        (sigma_bound (p := r) (a := 26) (by omega) k))
        (sigma_bound (p := s) (a := 28) (by omega) l)
    unfold total value
    rw [show sigmaPE 3 4 = 121 by decide]
    convert h using 1 <;> ring
  omega

private lemma abundantSmallP {p u v i : ℕ}
    (hu : 2 ≤ u) (hv : 4 ≤ v) (hi : 1 ≤ i) (hp_pos : 0 < p) (hp : p ≤ 37) :
    2 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i) <
      sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i := by
  have h5 : 31 * 5 ^ u ≤ 25 * sigmaPE 5 u := by
    have h := sigmaPE_ratio_mono (p := 5) hu
    rw [show sigmaPE 5 2 = 31 by decide, show (5 : ℕ) ^ 2 = 25 by decide] at h
    linarith
  have h19 : 137561 * 19 ^ v ≤ 130321 * sigmaPE 19 v := by
    have h := sigmaPE_ratio_mono (p := 19) hv
    rw [show sigmaPE 19 4 = 137561 by decide, show (19 : ℕ) ^ 4 = 130321 by decide] at h
    linarith
  have hpi : 38 * p ^ i ≤ 37 * sigmaPE p i := sigmaLower hp hi
  have scale : 19607669818 * (3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i) ≤
      9764300925 * (sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (121 * 81 : ℕ)) h5) h19) hpi
    rw [show sigmaPE 3 4 = 121 by decide]
    convert hmul using 1 <;> ring
  have hpos : 0 < 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i := by positivity
  omega

theorem notWeird {p q r s u v i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp23 : 23 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (op : p % 2 = 1) (oq : q % 2 = 1) (or' : r % 2 = 1)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (caseUV : u = 1 ∨ v ≤ 3)
    (bound : value p q r s u v i j k l < 10 ^ 21)
    (hw : (value p q r s u v i j k l).Weird)
    (proper : ∀ x ∈ (value p q r s u v i j k l).properDivisors, x.Deficient) : False := by
  have hnp : ¬ p ∣ 3 ^ 4 * 5 ^ u * 19 ^ v := noFixed pp hp23
  have hnq : ¬ q ∣ 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i :=
    ndvd_mul2 pq (noFixed pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v i j k l
  let w := total p q r s u v i j k l
  let a := 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i * q ^ j * r ^ k
  let b := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v * sigmaPE p i * sigmaPE q j * sigmaPE r k
  have hp_pos := pp.pos
  have hq_pos := pq.pos
  have hr_pos := pr.pos
  have hs_pos := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have ha : 0 < a := by unfold a; positivity
  have hpre : ∑ x ∈ a.divisors, x = b := by
    unfold a b
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sigBase]
  have hsig : ∑ x ∈ n.divisors, x = w := by
    change ∑ x ∈ (a * s ^ l).divisors, x = b * sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hab : 2 * n < w := by
    have h : n < ∑ x ∈ n.properDivisors, x := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have han : a ∣ n := dvd_mul_right _ _
  have hlt : a < n := calc
    _ = a * 1 := (Nat.mul_one _).symm
    _ < a * s ^ l := Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by omega : 1 < s) (grows ps.pos hl)) ha
  have def3 := lowDef ha han hlt proper
  rw [hpre] at def3
  unfold a b at def3
  have def2 := lowBefore (p := r) (e := k) def3
  have def1 := lowBefore (p := q) (e := j) def2
  have high := upperExcess hp23 (by omega) (by omega) (by omega) hab
  have hbase : 3 ^ 4 * 5 ^ u * 19 ^ v ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) han
  have hpay : Paid n (w - 2 * n) := by
    by_cases tiny : w - 2 * n < 35
    · by_cases u1 : u = 1
      · have dn : 3 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (by decide : 3 ∣ 3 ^ 4) _) _) hbase
        have dw : 3 ∣ w := by
          unfold w total; rw [u1, show sigmaPE 5 1 = 6 by decide]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (by decide : 3 ∣ 6) _) _) _) _) _) _
        have div := Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2)
        rw [u1] at hbase
        exact tinySmall3 (dvd_trans (coreSmall hv).1 hbase) hn tiny div
      · have u2 : 2 ≤ u := by omega
        have v3 : v ≤ 3 := caseUV.resolve_left u1
        have hbaseL : 38475 ∣ n := dvd_trans (coreLarge u2 hv).1 hbase
        have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 := by omega
        rcases hv_cases with rfl | rfl | rfl
        · have dn : 5 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_pow_self 5 (by omega : u ≠ 0)) _) _) hbase
          have dw : 5 ∣ w := by
            unfold w total; rw [show sigmaPE 19 1 = 20 by decide]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (by decide : 5 ∣ 20) _) _) _) _) _
          exact tinyLarge5 hbaseL hn tiny (Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2))
        · have dn : 3 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (by decide : 3 ∣ 3 ^ 4) _) _) hbase
          have dw : 3 ∣ w := by
            unfold w total; rw [show sigmaPE 19 2 = 381 by decide]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (by decide : 3 ∣ 381) _) _) _) _) _
          exact tinyLarge3 hbaseL hn tiny (Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2))
        · have dn : 5 ∣ n := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_pow_self 5 (by omega : u ≠ 0)) _) _) hbase
          have dw : 5 ∣ w := by
            unfold w total; rw [show sigmaPE 19 3 = 7240 by decide]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                (by decide : 5 ∣ 7240) _) _) _) _) _
          exact tinyLarge5 hbaseL hn tiny (Nat.dvd_sub dw (dvd_mul_of_dvd_right dn 2))
    · obtain ⟨lo, bf⟩ : 7695 ≤ 3 ^ 4 * 5 ^ u * 19 ^ v ∧
          Near (3 ^ 4 * 5 ^ u * 19 ^ v) ∧ Full (3 ^ 4 * 5 ^ u * 19 ^ v) := by
        by_cases u1 : u = 1
        · subst u
          obtain ⟨hd, hp', hf'⟩ := coreSmall hv
          exact ⟨Nat.le_of_dvd hp' hd, nearUp hd hp' nearSmall, hf'⟩
        · obtain ⟨hd, hp', hf'⟩ := coreLarge (by omega : 2 ≤ u) hv
          exact ⟨le_trans (by decide : 7695 ≤ 38475) (Nat.le_of_dvd hp' hd),
            nearUp hd hp' nearLarge, hf'⟩
      let a0 := 3 ^ 4 * 5 ^ u * 19 ^ v
      let w0 := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 19 v
      have pi := grows pp.pos hi
      have qj := grows pq.pos hj
      have rk := grows pr.pos hk
      have sl := grows ps.pos hl
      have lo1 : 176985 ≤ a0 * p ^ i := Nat.mul_le_mul lo (by omega : 23 ≤ p ^ i)
      have lo2 : 4424625 ≤ a0 * p ^ i * q ^ j := Nat.mul_le_mul lo1 (by omega : 25 ≤ q ^ j)
      have lo3 : 4424625 ≤ a0 * p ^ i * q ^ j * r ^ k :=
        le_trans lo2 (Nat.le_mul_of_pos_right _ (by omega))
      have cp : 10 * (35 + 2 * p) ≤ 8 * a0 := by
        have b0 : a0 * p ^ 4 < 10 ^ 21 := calc
          _ = a0 * p * p * p * p := by ring
          _ ≤ a0 * p ^ i * q ^ j * r ^ k * s ^ l :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) pi)
              (by omega)) (by omega)) (by omega)
          _ < _ := bound
        exact widthP lo b0
          (estimateP (by omega) (by omega) (by omega) (by omega) hab)
          (gapP hu hv)
      have cq : 10 * (35 + 2 * q) ≤ 8 * (a0 * p ^ i) := by
        have b1 : a0 * p ^ i * q ^ 3 < 10 ^ 21 := calc
          _ = a0 * p ^ i * q * q * q := by ring
          _ ≤ a0 * p ^ i * q ^ j * r ^ k * s ^ l :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) qj)
              (by omega)) (by omega)
          _ < _ := bound
        exact widthQ lo1 b1
          (estimateQ (by omega) (by omega) (by omega) hab)
          (gapQ hu hv hi hp23 def1)
      have cr : 10 * (35 + 2 * r) ≤ 8 * (a0 * p ^ i * q ^ j) := by
        have b2 : a0 * p ^ i * q ^ j * r ^ 2 < 10 ^ 21 := calc
          _ = a0 * p ^ i * q ^ j * r * r := by ring
          _ ≤ a0 * p ^ i * q ^ j * r ^ k * s ^ l :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) rk) (by omega)
          _ < _ := bound
        exact widthR lo2 b2
          (estimateR (by omega) (by omega) hab)
          (gapR hu hv hi hj hp23 (by omega) def2)
      have cs : 10 * (35 + 2 * s) ≤ 8 * a := by
        have b3 : a * s < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ sl) bound
        exact widthS lo3 b3
          (estimateS (by omega) hab)
          (gapS hu hv hi hj hk hp23 (by omega) (by omega) op oq or' caseUV def3)
      have fP := extend (by positivity) pp hnp cp bf i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact (extend ha ps hns cs fR l).2 (w - 2 * n) (by omega) high
  obtain ⟨T, hT, he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hT (by rw [hsig]; exact he))

end ThreeFourFiveNineteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1
  intro closes h41 xs ys data hall
  obtain ⟨hx, hy, hlen⟩ := data
  rcases xs with _ | ⟨⟨a0, e⟩, _ | ⟨⟨a1, u⟩, _ | ⟨⟨a2, v⟩, _ | ⟨x, xs⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
  subst e
  rcases ys with _ | ⟨⟨p, i⟩, _ | ⟨⟨q, j⟩, _ | ⟨⟨r, k⟩, _ | ⟨⟨s, l⟩, _ | ⟨x, xs⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp21, -, pp, op, hi, hq, -, pq, oq, hj, hr, -, pr, or', hk, hs, -, ps, os, hl, -⟩ := hy
  by_cases hbig : 2 ≤ u ∧ 4 ≤ v ∧ 41 ≤ p
  · obtain ⟨hu2, hv4, hp41⟩ := hbig
    exact h41 [(3, 4), (5, u), (19, v)] [(p, i), (q, j), (r, k), (s, l)]
      ⟨by norm_num; exact ⟨hu2, hv4⟩,
       ⟨hp41, by omega, pp, op, hi, hq, by omega, pq, oq, hj, hr, by omega, pr, or', hk,
        hs, by omega, ps, os, hl, trivial⟩, rfl⟩ hall
  by_cases huv : 2 ≤ u ∧ 4 ≤ v
  · obtain ⟨hu2, hv4⟩ := huv
    have hp_lt : p < 41 := by omega
    have hp37 : p ≤ 37 := by
      have tab : ∀ z : Fin 41, z.val.Prime → z.val ≤ 37 := by decide +kernel
      exact tab ⟨p, hp_lt⟩ pp
    have hp_pos := pp.pos
    have hnp : ¬ p ∣ 3 ^ 4 * 5 ^ u * 19 ^ v :=
      ThreeFourFiveNineteen.noFixed pp (by
        have tab : ∀ z : Fin 23, 21 ≤ z.val → ¬ z.val.Prime := by decide +kernel
        by_contra! h; exact tab ⟨p, h⟩ hp21 pp)
    suffices h : ∀ N : ℕ, N = ThreeFourFiveNineteen.value p q r s u v i j k l →
        N < 10 ^ 21 → N.Weird → (∀ x ∈ N.properDivisors, x.Deficient) → False by
      exact h _ (by simp only [ThreeFourFiveNineteen.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl _ _ hproper
    let d := 3 ^ 4 * 5 ^ u * 19 ^ v * p ^ i
    have hd_pos : 0 < d := by unfold d; positivity
    have hd_dvd : d ∣ ThreeFourFiveNineteen.value p q r s u v i j k l := by
      refine ⟨q ^ j * r ^ k * s ^ l, ?_⟩; unfold d ThreeFourFiveNineteen.value; ring
    have hd_lt : d < ThreeFourFiveNineteen.value p q r s u v i j k l := by
      have hgt : 1 < q ^ j * r ^ k * s ^ l := by
        have h1 := le_trans pq.two_le (ThreeFourFiveNineteen.grows pq.pos hj)
        have h2 := le_trans pr.two_le (ThreeFourFiveNineteen.grows pr.pos hk)
        have h3 := le_trans ps.two_le (ThreeFourFiveNineteen.grows ps.pos hl)
        exact lt_of_lt_of_le (by decide : 1 < 2 * 2 * 2)
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      calc d = d * 1 := (Nat.mul_one d).symm
        _ < d * (q ^ j * r ^ k * s ^ l) := Nat.mul_lt_mul_of_pos_left hgt hd_pos
        _ = ThreeFourFiveNineteen.value p q r s u v i j k l := by
          unfold d ThreeFourFiveNineteen.value; ring
    have hdef := ThreeFourFiveNineteen.lowDef hd_pos hd_dvd hd_lt hproper
    have hsig : ∑ x ∈ d.divisors, x =
        ThreeFourFiveNineteen.sigmaPE 3 4 * ThreeFourFiveNineteen.sigmaPE 5 u *
          ThreeFourFiveNineteen.sigmaPE 19 v * ThreeFourFiveNineteen.sigmaPE p i := by
      unfold d
      rw [ThreeFourFiveNineteen.sig_mul_pow pp hnp, ThreeFourFiveNineteen.sigBase]
    rw [hsig] at hdef
    have hab := ThreeFourFiveNineteen.abundantSmallP hu2 hv4 hi hp_pos hp37
    omega
  have caseUV : u = 1 ∨ v ≤ 3 := by omega
  have hp23 : 23 ≤ p := by
    have tab : ∀ z : Fin 23, 21 ≤ z.val → ¬ z.val.Prime := by decide +kernel
    by_contra! h; exact tab ⟨p, h⟩ hp21 pp
  suffices h : ∀ N : ℕ, N = ThreeFourFiveNineteen.value p q r s u v i j k l →
      N < 10 ^ 21 → N.Weird → (∀ x ∈ N.properDivisors, x.Deficient) → False by
    exact h _ (by simp only [ThreeFourFiveNineteen.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact ThreeFourFiveNineteen.notWeird pp pq pr ps hp23 hq hr hs
    (Nat.odd_iff.mp op) (Nat.odd_iff.mp oq) (Nat.odd_iff.mp or')
    hu hv hi hj hk hl caseUV hN hweird hproper
