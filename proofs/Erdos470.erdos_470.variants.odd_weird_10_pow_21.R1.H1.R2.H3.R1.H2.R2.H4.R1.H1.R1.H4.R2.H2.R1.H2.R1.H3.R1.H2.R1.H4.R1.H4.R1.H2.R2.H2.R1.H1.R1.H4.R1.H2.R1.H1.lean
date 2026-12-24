import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-
# Four primes from 25 after 3⁴ · 5ᵘ · 17ᵛ

This closes the seven-prime branch `3⁴ · 5ᵘ · 17ᵛ · pⁱ · qʲ · rᵏ · sˡ < 10²¹`
with `u, v ≥ 1` and `25 ≤ p < q < r < s`, using the supplied case
`u ≥ 2, v = 2, p ≥ 69`.

The seed `6885 = 3⁴ · 5 · 17` has proper-divisor sum `6183` and its only
isolated subset-sum holes below `35` are `2, 7, 11`. Raising exponents on `5`
and `17` via coprime residue pads preserves the covered interval `[35, 0.8a]`,
and the remaining primes `p, q, r, s` extend it by the two-digit-width lemma.

For any weird number with excess `σ(n) - 2n < 35`, either `u` or `v` is odd
(forcing `3 ∣ σ(n) - 2n`, which rules out `{2, 7, 11}`), or both `u` and `v`
are even. When `u, v` are even and `v = 2`, `p ≥ 69` is closed by the
supplied hypothesis, while `29 ≤ p ≤ 67` is eliminated by bounded Euclidean
descent (`room`) except for `(u, v, p, i) = (2, 2, 61, 1)`, where `a₀ · q` is
already abundant for every `q` satisfying `a₀ · q³ < 10²¹`. When `u, v` are
even and `v ≥ 4`, bounded Euclidean descent rules out every feasible prefix
in two steps.

The bitset, padding, extension, complement, and Euclidean-descent helpers are
adapted from
`proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H2.R1.H1.R1.H1.lean`.
-/

namespace Seed6885

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private def gap (x : ℕ) : Bool := x == 2 || x == 7 || x == 11

private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def room : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, a, b, x, y, m =>
      if m = 0 ∨ a % b = 0 then x % b == y % b
      else room n b (a % b) (y % b) (x % b) ((a % b * m + x % b) / b)

private theorem roomOK {a b x y m t : ℕ} (n : ℕ)
    (hb : 0 < b) (ht : t ≤ m) (he : (a * t + x) % b = y % b) :
    room n a b x y m = true := by
  induction n generalizing a b x y m t with
  | zero => rfl
  | succ n ih =>
    have eq : (a % b * t + x % b) % b = y % b := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
      rw [Nat.add_mod, Nat.mul_mod] at he
      exact he
    rw [room]
    split
    · rename_i stop
      apply beq_iff_eq.mpr
      rcases stop with rfl | h0
      · simpa [show t = 0 by omega] using eq
      · simpa [h0] using eq
    · rename_i go
      let k := (a % b * t + x % b) / b
      have rel : b * k + y % b = a % b * t + x % b := by
        rw [← eq, Nat.add_comm]
        exact Nat.mod_add_div _ _
      apply ih (t := k) (by omega)
      · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)
      · rw [rel, Nat.mul_add_mod]

private def possible (a w : ℕ) : Bool :=
  [2, 7, 11].any fun d =>
    d % Nat.gcd (2 * a) w == 0 && room 30 (2 * a) w d 0 (10 ^ 21 / a)

private theorem possibleOK {a w t u : ℕ}
    (ha : 0 < a) (limit : a * t < 10 ^ 21) (ab : 2 * (a * t) < w * u)
    (bad : gap (w * u - 2 * (a * t)) = true) :
    possible a w = true := by
  let x := w * u - 2 * (a * t)
  have hx : x = 2 ∨ x = 7 ∨ x = 11 := by
    simpa only [x, gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using bad
  have hw : 0 < w := by
    by_cases h : w = 0
    · rw [h, Nat.zero_mul] at ab; omega
    omega
  have common : Nat.gcd (2 * a) w ∣ x := by
    unfold x
    apply Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  apply List.any_eq_true.mpr
  refine ⟨x, by simpa using hx, Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd common), roomOK (t := t) _ hw ?_ ?_⟩⟩
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt limit
  · have he : 2 * a * t + x = w * u := by unfold x; rw [Nat.mul_assoc]; omega
    rw [he, Nat.mul_mod_right, Nat.zero_mod]

private def eligible (x : ℕ) : Bool :=
  Nat.ble 29 x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0 &&
    x % 13 != 0 && x % 17 != 0 && x % 19 != 0 && x % 23 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1, 2, 3, 4, 5, 6, 7]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10 ^ 21) (n * x ^ (m + 2)) ||
    (Nat.blt 1 x && Nat.ble (w * x ^ (m + 2)) (2 * n * (x - 1) ^ (m + 2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2 * n) w || (w % 3 == 0) || next x n w

private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m (last + 2) || (cutAt n w m lim &&
    walk (fun x => Nat.ble (last + 2) x && cutAt n w m x) (fun x => Nat.ble (x + 1) (last + 2) ||
      walk (fun e => Nat.ble (10 ^ 21) (n * x ^ e * x ^ (m + 1)))
        (fun e => enter next x (n * x ^ e) (w * sigmaPE x e)) indices)
    (choices lim))

private def stageR (_ a w : ℕ) : Bool := !possible a w

private def stageQ (p a w : ℕ) : Bool :=
  !possible a w || grow 1 1218 stageR p a w

private def stageP (_ a w : ℕ) : Bool :=
  !possible a w || grow 2 480 stageQ 27 a w

private def checkSmallP (u p i : ℕ) : Bool :=
  (u == 2 && p == 61 && i == 1) ||
    enter (fun _ a w => !possible a w) p
      (3 ^ 4 * 5 ^ u * 17 ^ 2 * p ^ i)
      (sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 2 * sigmaPE p i)

private def smallPs : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def certV2 : PLift (
    [2, 4, 6, 8, 10, 12, 14].all (fun u =>
      smallPs.all (fun p => indices.all (checkSmallP u p))) = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def certV4 : PLift (
    [2, 4, 6, 8, 10].all (fun u =>
      [4, 6, 8].all (fun v =>
        enter stageP 27 (3 ^ 4 * 5 ^ u * 17 ^ v)
          (sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v))) = true) :=
  ⟨by decide +kernel⟩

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

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a ^ b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma baseLow {x p j e : ℕ} (hx : x ≤ p) (hp : 0 < p) (he : j ≤ e) :
    x ^ j ≤ p ^ e :=
  (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hp he)

private lemma sigma_bound {p a : ℕ} (h : a + 1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a + 1) * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p ^ (e + 1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => rw [sigmaPE]; omega

private lemma sigma_lower {p a e : ℕ} (hp : p ≤ a) (he : 1 ≤ e) :
    (a + 1) * p ^ e ≤ a * sigmaPE p e := by
  cases e with
  | zero => omega
  | succ e =>
    have low := sigmaPE_ge_pow p e
    have t : p ^ (e + 1) ≤ a * sigmaPE p e := by
      rw [pow_succ']
      exact Nat.mul_le_mul hp low
    rw [sigmaPE, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

private lemma lowerFive {u : ℕ} (h : 2 ≤ u) :
    31 * 5 ^ u ≤ 25 * sigmaPE 5 u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  have low := sigmaPE_ge_pow 5 j
  rw [sigmaPE, sigmaPE, pow_succ, pow_succ]
  nlinarith

private lemma lowerSeventeen {v : ℕ} (h : 2 ≤ v) :
    307 * 17 ^ v ≤ 289 * sigmaPE 17 v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  have low := sigmaPE_ge_pow 17 j
  rw [sigmaPE, sigmaPE, pow_succ, pow_succ]
  nlinarith

private lemma three_dvd_sigmaPE_odd {p e : ℕ} (h : (1 + p) % 3 = 0) (ho : ¬ 2 ∣ e) :
    3 ∣ sigmaPE p e := by
  have h1 : ∀ k, 3 ∣ sigmaPE p (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, sigmaPE, pow_one]
      exact Nat.dvd_of_mod_eq_zero h
    | succ k ih =>
      have : sigmaPE p (2 * (k + 1) + 1) =
          sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) * (1 + p) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, sigmaPE, sigmaPE]
        ring
      rw [this]
      exact dvd_add ih (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _)
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  exact h1 k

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

private lemma padStep {a b q : ℕ} (ha : 6885 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q * a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 1766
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

private lemma padPow {a b q : ℕ} (ha : 6885 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a * q ^ k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a * q ^ k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a * q ^ (k + 1) = q * (a * q ^ k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 6885 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b)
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

private lemma threeTest {a n t : ℕ} (ds : List ℕ) (hd : a ∣ n) (hn : 0 < n)
    (h : ordered a a ds = true) (test : ∀ x : Fin 35, 3 ∣ x.val → (mask ds).testBit x.val = true)
    (ht : t < 35) (div : 3 ∣ t) : Paid n t :=
  pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t, ht⟩ div))

private def seedSeventeen : List ℕ :=
  [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1]

private theorem nearSeventeen : Near 6885 :=
  nearTest [27, 17, 15, 9, 5, 3, 1] (by decide) (by decide +kernel) (by decide +kernel)

private theorem tinySeventeen {n t : ℕ} (hd : 6885 ∣ n) (hn : 0 < n)
    (ht : t < 35) (div : 3 ∣ t) : Paid n t :=
  threeTest [27, 17, 15, 9, 5, 3, 1] hd hn (by decide +kernel) (by decide +kernel) ht div

private theorem seedSeventeenFull : Full 6885 := by
  have h : ordered 6885 6885 seedSeventeen = true := by decide +kernel
  have sum : seedSeventeen.sum = 6183 := by decide +kernel
  have cover : spans seedSeventeen seedSeventeen.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreBase {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Ready 6885 (3 ^ 4 * 5 ^ u * 17 ^ v) := by
  have r0 : Ready 6885 6885 := ⟨dvd_refl _, by decide, seedSeventeenFull⟩
  have hp5 : Pads 1377 5 :=
    ofPadTest (ds := [9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp5 (u - 1)
  have hp17 : Pads 405 17 :=
    ofPadTest (ds := [81, 45, 27, 15, 9, 5, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp17 (v - 1)
  have heq : 3 ^ 4 * 5 ^ u * 17 ^ v = 6885 * 5 ^ (u - 1) * 17 ^ (v - 1) := by
    nth_rw 1 [show u = 1 + (u - 1) by omega]
    nth_rw 1 [show v = 1 + (v - 1) by omega]
    rw [pow_add, pow_add]
    ring
  rw [heq]
  exact r2

private lemma walkOK {l : List ℕ} {cut test : ℕ → Bool} {p : ℕ}
    (ord : l.Pairwise (· ≤ ·)) (hm : p ∈ l)
    (allowed : ∀ x ≤ p, cut x = false)
    (h : walk cut test l = true) : test p = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [walk, allowed _ (le_refl _)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · rw [walk, allowed _ (le _ hmem)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact ih tail hmem h.2

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (hdef : w < 2 * n) (h3 : ¬ 3 ∣ w) (h : enter next x n w = true) :
    next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
  have hmod : w % 3 ≠ 0 := fun hm => h3 (Nat.dvd_of_mod_eq_zero hm)
  rcases h with (h1 | h2) | h3'
  · omega
  · contradiction
  · exact h3'

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 29 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 29) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, rem 2 (by decide) (by decide)⟩,
    rem 3 (by decide) (by decide)⟩, rem 5 (by decide) (by decide)⟩,
    rem 7 (by decide) (by decide)⟩, rem 11 (by decide) (by decide)⟩,
    rem 13 (by decide) (by decide)⟩, rem 17 (by decide) (by decide)⟩,
    rem 19 (by decide) (by decide)⟩, rem 23 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last + 2 ≤ p) (hp' : 29 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 7)
    (bound : n * p ^ e * p ^ (m + 1) < 10 ^ 21)
    (hdef : w * sigmaPE p e < 2 * (n * p ^ e))
    (h3 : ¬ 3 ∣ w * sigmaPE p e)
    (ab : ∀ x, 1 < x → x ≤ p → 2 * n * (x - 1) ^ (m + 2) < w * x ^ (m + 2))
    (h : grow m lim next last n w = true) :
    next p (n * p ^ e) (w * sigmaPE p e) = true := by
  have allow : ∀ x ≤ p, cutAt n w m x = false := by
    intro x hx
    have b : n * x ^ (m + 2) < 10 ^ 21 := calc
      _ = n * x * x ^ (m + 1) := by ring
      _ ≤ n * p ^ e * p ^ (m + 1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hx.trans (grows pp.pos he))) (Nat.pow_le_pow_left hx _)
      _ < _ := bound
    simp only [cutAt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
    exact ⟨b, fun h1 => ab x h1 hx⟩
  have hstart := Bool.or_eq_true_iff.mp h
  rw [allow _ hp] at hstart
  obtain ⟨hlim, hw⟩ := Bool.and_eq_true_iff.mp (hstart.resolve_left (by decide))
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have skipped : ∀ x ≤ p, (Nat.ble (last + 2) x && cutAt n w m x) = false := by
    intro x hx
    rw [allow x hx, Bool.and_false]
  have top := walkOK ord (choice pp hp' low) skipped hw
  rw [show Nat.ble (p + 1) (last + 2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10 ^ 21) (n * p ^ d * p ^ (m + 1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK hdef h3 step

private def value (p q r s u v i j k l : ℕ) :=
  3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k * s ^ l

private def total (p q r s u v i j k l : ℕ) :=
  sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v *
    sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l

private lemma estimate4 {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2 * (n * p ^ i * q ^ j * r ^ k * s ^ l) <
      w * sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) :
    2 * n * (x - 1) ^ 4 < w * x ^ 4 := by
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (sigma_bound (a := x - 1) (p := p) (by omega) i)
    (sigma_bound (a := x - 1) (p := q) (by omega) j))
    (sigma_bound (a := x - 1) (p := r) (by omega) k))
    (sigma_bound (a := x - 1) (p := s) (by omega) l)
  rw [show x - 1 + 1 = x by omega] at bound
  have hx' : 0 < x - 1 := by omega
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x - 1) ^ 4)
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ i * q ^ j * r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x - 1) ^ 4 * (w * sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
      convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimate3 {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2 * (n * q ^ j * r ^ k * s ^ l) <
      w * sigmaPE q j * sigmaPE r k * sigmaPE s l) :
    2 * n * (x - 1) ^ 3 < w * x ^ 3 := by
  have bound := Nat.mul_le_mul (Nat.mul_le_mul
    (sigma_bound (a := x - 1) (p := q) (by omega) j)
    (sigma_bound (a := x - 1) (p := r) (by omega) k))
    (sigma_bound (a := x - 1) (p := s) (by omega) l)
  rw [show x - 1 + 1 = x by omega] at bound
  have hx' : 0 < x - 1 := by omega
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x - 1) ^ 3)
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ j * r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x - 1) ^ 3 * (w * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
      convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimate2 {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2 * (n * r ^ k * s ^ l) < w * sigmaPE r k * sigmaPE s l) :
    2 * n * (x - 1) ^ 2 < w * x ^ 2 := by
  have bound := Nat.mul_le_mul
    (sigma_bound (a := x - 1) (p := r) (by omega) k)
    (sigma_bound (a := x - 1) (p := s) (by omega) l)
  rw [show x - 1 + 1 = x by omega] at bound
  have hx' : 0 < x - 1 := by omega
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x - 1) ^ 2)
  apply Nat.lt_of_mul_lt_mul_right (a := r ^ k * s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x - 1) ^ 2 * (w * sigmaPE r k * sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimate1 {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s) (hab : 2 * (n * s ^ l) < w * sigmaPE s l) :
    2 * n * (x - 1) ^ 1 < w * x ^ 1 := by
  have bound := sigma_bound (a := x - 1) (p := s) (by omega) l
  rw [show x - 1 + 1 = x by omega] at bound
  have hx' : 0 < x - 1 := by omega
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x - 1) ^ 1)
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x - 1) ^ 1 * (w * sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2 * a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma lowBefore {a w p e : ℕ} (hw : w * sigmaPE p e < 2 * (a * p ^ e)) :
    w < 2 * a := by
  have hg := sigmaPE_ge_pow p e
  by_contra! bad
  have h := Nat.mul_le_mul bad hg
  rw [Nat.mul_assoc] at h
  omega

private lemma noFixed {p u v : ℕ} (pp : p.Prime) (hp : 29 ≤ p) :
    ¬ p ∣ 3 ^ 4 * 5 ^ u * 17 ^ v :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) pp (by decide) (by omega))
    (ndvd_pow (p := 5) pp (by decide) (by omega))) (ndvd_pow (p := 17) pp (by decide) (by omega))

private lemma sigBase (u v : ℕ) :
    ∑ x ∈ (3 ^ 4 * 5 ^ u * 17 ^ v).divisors, x =
      sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v := by
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p17 : Nat.Prime 17 := by decide
  have h5 : ¬ 5 ∣ 3 ^ 4 := by decide
  have h17 : ¬ 17 ∣ 3 ^ 4 * 5 ^ u :=
    ndvd_mul2 p17 (ndvd_pow p17 p3 (by decide)) (ndvd_pow p17 p5 (by decide))
  rw [sig_mul_pow p17 h17, sig_mul_pow p5 h5, sum_divisors_prime_pow_eq_sigmaPE p3 4]

private lemma limits {p q r s u v i j k l : ℕ}
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l) :
    10 * (total p q r s u v i j k l - 2 * value p q r s u v i j k l) ≤
      8 * value p q r s u v i j k l ∧ p < 499 := by
  refine ⟨?_, ?_⟩
  · have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (121 * 81 : ℕ))
        (sigma_bound (p := 5) (a := 4) (by decide) u))
        (sigma_bound (p := 17) (a := 16) (by decide) v))
        (sigma_bound (p := p) (a := 28) (by omega) i))
        (sigma_bound (p := q) (a := 30) (by omega) j))
        (sigma_bound (p := r) (a := 32) (by omega) k))
        (sigma_bound (p := s) (a := 34) (by omega) l)
    have h1 : (4 * 16 * 28 * 30 * 32 * 34 * 81) * total p q r s u v i j k l ≤
        (5 * 17 * 29 * 31 * 33 * 35 * 121) * value p q r s u v i j k l := by
      unfold total value
      rw [show sigmaPE 3 4 = 121 by decide]
      convert h using 1 <;> ring
    omega
  · by_contra! large
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (121 * 81 : ℕ))
        (sigma_bound (p := 5) (a := 4) (by decide) u))
        (sigma_bound (p := 17) (a := 16) (by decide) v))
        (sigma_bound (p := p) (a := 498) (by omega) i))
        (sigma_bound (p := q) (a := 498) (by omega) j))
        (sigma_bound (p := r) (a := 498) (by omega) k))
        (sigma_bound (p := s) (a := 498) (by omega) l)
    have h1 : (4 * 16 * 498 ^ 4 * 81) * total p q r s u v i j k l ≤
        (5 * 17 * 499 ^ 4 * 121) * value p q r s u v i j k l := by
      unfold total value
      rw [show sigmaPE 3 4 = 121 by decide]
      convert h using 1 <;> ring
    omega

private lemma dvd54_gap {u v x : ℕ} (hu : u = 1) (hv : v = 1) :
    54 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * x := by
  subst hu; subst hv
  have : 54 ∣ sigmaPE 5 1 * sigmaPE 17 1 := by decide
  calc
    54 ∣ sigmaPE 5 1 * sigmaPE 17 1 := this
    _ ∣ sigmaPE 3 4 * sigmaPE 5 1 * sigmaPE 17 1 * x := by
      use sigmaPE 3 4 * x; ring

private lemma gapQ {u v p i : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hp : 29 ≤ p)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i))
    (small : 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i < 500000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i + 18 ≤
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i) := by
  have low {a b c x : ℕ} (h1 : a ≤ u) (h2 : b ≤ v) (h3 : c ≤ i) (h4 : x ≤ p) :
      3 ^ 4 * 5 ^ a * 17 ^ b * x ^ c < 500000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
      (Nat.pow_le_pow_right (by decide : 0 < 5) h1))
      (Nat.pow_le_pow_right (by decide : 0 < 17) h2))
      (baseLow h4 (by omega) h3)) small
  have eu : u = 1 := by
    by_contra! g
    exact (not_le_of_gt (low (by omega : 2 ≤ u) hv hi hp)) (by decide)
  have ev : v = 1 := by
    by_contra! g
    exact (not_le_of_gt (low hu (by omega : 2 ≤ v) hi hp)) (by decide)
  have dw : 54 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i := dvd54_gap eu ev
  have da : 54 ∣ 2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i) := by
    have : 27 ∣ 3 ^ 4 := by decide
    obtain ⟨k, hk⟩ := this
    exact ⟨k * 5 ^ u * 17 ^ v * p ^ i, by rw [hk]; ring⟩
  have := Nat.dvd_sub da dw
  omega

private lemma gapR {u v p q i j : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : 29 ≤ p) (hq : p + 2 ≤ q)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j))
    (small : 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j < 18500000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j + 12 ≤
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j) := by
  have low {a b c d x y : ℕ}
      (h1 : a ≤ u) (h2 : b ≤ v) (h3 : c ≤ i) (h4 : d ≤ j) (h5 : x ≤ p) (h6 : y ≤ q) :
      3 ^ 4 * 5 ^ a * 17 ^ b * x ^ c * y ^ d < 18500000 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
      (Nat.pow_le_pow_right (by decide : 0 < 5) h1))
      (Nat.pow_le_pow_right (by decide : 0 < 17) h2))
      (baseLow h5 (by omega) h3))
      (baseLow h6 (by omega) h4)) small
  have eu : u = 1 := by
    by_contra! g
    exact (not_le_of_gt (low (by omega : 2 ≤ u) hv hi hj hp (by omega : 31 ≤ q))) (by decide)
  have ev : v = 1 := by
    by_contra! g
    exact (not_le_of_gt (low hu (by omega : 2 ≤ v) hi hj hp (by omega : 31 ≤ q))) (by decide)
  have dw : 54 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j := by
    rw [Nat.mul_assoc]
    exact dvd54_gap eu ev
  have da : 54 ∣ 2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j) := by
    have : 27 ∣ 3 ^ 4 := by decide
    obtain ⟨k, hk⟩ := this
    exact ⟨k * 5 ^ u * 17 ^ v * p ^ i * q ^ j, by rw [hk]; ring⟩
  have := Nat.dvd_sub da dw
  omega

private lemma gapS {u v p q r i j k : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r)
    (defic : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j * sigmaPE r k <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k))
    (small : 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k < 51000000000) :
    sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j * sigmaPE r k + 6 ≤
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k) := by
  have six_a : 6 ∣ 2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k) := by
    have : 3 ∣ 3 ^ 4 := by decide
    obtain ⟨m, hm⟩ := this
    exact ⟨m * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k, by rw [hm]; ring⟩
  by_cases u1 : u = 1
  · have dw : 6 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v *
        sigmaPE p i * sigmaPE q j * sigmaPE r k := by
      rw [u1]
      have : 6 ∣ sigmaPE 5 1 := by decide
      obtain ⟨m, hm⟩ := this
      exact ⟨sigmaPE 3 4 * m * sigmaPE 17 v * sigmaPE p i * sigmaPE q j * sigmaPE r k,
        by rw [hm]; ring⟩
    have := Nat.dvd_sub six_a dw
    omega
  by_cases v1 : v = 1
  · have dw : 6 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v *
        sigmaPE p i * sigmaPE q j * sigmaPE r k := by
      rw [v1]
      have : 6 ∣ sigmaPE 17 1 := by decide
      obtain ⟨m, hm⟩ := this
      exact ⟨sigmaPE 3 4 * sigmaPE 5 u * m * sigmaPE p i * sigmaPE q j * sigmaPE r k,
        by rw [hm]; ring⟩
    have := Nat.dvd_sub six_a dw
    omega
  have u2 : 2 ≤ u := by omega
  have v2 : 2 ≤ v := by omega
  have hr_lt : r ≤ 96 := by
    by_contra! hr97
    have hlow : 3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 29 ^ 1 * 31 ^ 1 * 97 ^ 1 ≤
        3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_refl _)
        (Nat.pow_le_pow_right (by decide : 0 < 5) u2))
        (Nat.pow_le_pow_right (by decide : 0 < 17) v2))
        (baseLow hp (by omega) hi))
        (baseLow (by omega : 31 ≤ q) (by omega) hj))
        (baseLow (by omega : 97 ≤ r) (by omega) hk)
    omega
  have h1 := lowerFive u2
  have h2 := lowerSeventeen v2
  have h3 := sigma_lower (a := 96) (p := p) (by omega) hi
  have h4 := sigma_lower (a := 96) (p := q) (by omega) hj
  have h5 := sigma_lower (a := 96) (p := r) (by omega) hk
  have scale := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (le_refl (121 * 81 : ℕ)) h1) h2) h3) h4) h5
  rw [show sigmaPE 3 4 = 121 by decide] at defic
  have hfin : (121 * 31 * 307 * 97 ^ 3) * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k) ≤
      (81 * 25 * 289 * 96 ^ 3) * (121 * sigmaPE 5 u * sigmaPE 17 v *
        sigmaPE p i * sigmaPE q j * sigmaPE r k) := by
    convert scale using 1 <;> ring
  omega

private lemma widthQ {a w q : ℕ}
    (ha : 199665 ≤ a) (bound : a * q ^ 3 < 10 ^ 21)
    (ab : 2 * a * (q - 1) ^ 3 < w * q ^ 3) (gapQ : a < 500000 → w + 18 ≤ 2 * a) :
    10 * (35 + 2 * q) ≤ 8 * a := by
  by_contra! bad
  have small : a < 500000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 199980 ≤ q) 3)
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
    (ha : 6189615 ≤ a) (bound : a * r ^ 2 < 10 ^ 21)
    (ab : 2 * a * (r - 1) ^ 2 < w * r ^ 2) (gapR : a < 18500000 → w + 12 ≤ 2 * a) :
    10 * (35 + 2 * r) ≤ 8 * a := by
  by_contra! bad
  have small : a < 18500000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (Nat.pow_le_pow_left (by omega : 7399980 ≤ r) 2)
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
    (ha : 6189615 ≤ a) (bound : a * s < 10 ^ 21)
    (ab : 2 * a * (s - 1) ^ 1 < w * s ^ 1) (gapS : a < 51000000000 → w + 6 ≤ 2 * a) :
    10 * (35 + 2 * s) ≤ 8 * a := by
  by_contra! bad
  have small : a < 51000000000 := by
    by_contra! large
    have z := Nat.mul_le_mul large (by omega : 20000000000 ≤ s)
    omega
  have far := Nat.mul_le_mul_right s (gapS small)
  have close : a ≤ 3 * s := by omega
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at ab
  have h : 2 * a * s < w * s + 2 * a := by omega
  nlinarith only [h, far, close]

private lemma sized {p q r s u v i j k l : ℕ}
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10 ^ 21)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l)
    (hp499 : p < 499)
    (def1 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i))
    (def2 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j))
    (def3 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j * sigmaPE r k <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k)) :
    10 * (35 + 2 * p) ≤ 8 * (3 ^ 4 * 5 ^ u * 17 ^ v) ∧
    10 * (35 + 2 * q) ≤ 8 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i) ∧
    10 * (35 + 2 * r) ≤ 8 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j) ∧
    10 * (35 + 2 * s) ≤ 8 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k) := by
  let a := 3 ^ 4 * 5 ^ u * 17 ^ v
  let w := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have low0 : 6885 ≤ a :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_refl 81)
      (grows (by decide : 0 < 5) hu)) (grows (by decide : 0 < 17) hv)
  have low1 : 199665 ≤ a * p ^ i := Nat.mul_le_mul low0 (by omega : 29 ≤ p ^ i)
  have low2 : 6189615 ≤ a * p ^ i * q ^ j := Nat.mul_le_mul low1 (by omega : 31 ≤ q ^ j)
  have low3 : 6189615 ≤ a * p ^ i * q ^ j * r ^ k :=
    le_trans low2 (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have b1 : a * p ^ i * q ^ 3 < 10 ^ 21 := calc
      _ = a * p ^ i * q * q * q := by ring
      _ ≤ a * p ^ i * q ^ j * r ^ k * s ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) qj) (by omega)) (by omega)
      _ < _ := bound
    have ab1 := estimate3 (n := a * p ^ i) (w := w * sigmaPE p i)
      (x := q) (j := j) (k := k) (l := l) (by omega) (le_refl q) (by omega) (by omega) hab
    exact widthQ low1 b1 ab1 (gapQ hu hv hi hp def1)
  · have b2 : a * p ^ i * q ^ j * r ^ 2 < 10 ^ 21 := calc
      _ = a * p ^ i * q ^ j * r * r := by ring
      _ ≤ a * p ^ i * q ^ j * r ^ k * s ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) rk) (by omega)
      _ < _ := bound
    have ab2 := estimate2 (n := a * p ^ i * q ^ j) (w := w * sigmaPE p i * sigmaPE q j)
      (x := r) (k := k) (l := l) (by omega) (le_refl r) (by omega) hab
    exact widthR low2 b2 ab2 (gapR hu hv hi hj hp hq def2)
  · have b3 : a * p ^ i * q ^ j * r ^ k * s < 10 ^ 21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ sl) bound
    have ab3 := estimate1 (n := a * p ^ i * q ^ j * r ^ k)
      (w := w * sigmaPE p i * sigmaPE q j * sigmaPE r k)
      (x := s) (l := l) (by omega) (le_refl s) hab
    exact widthS low3 b3 ab3 (gapS hu hv hi hj hk hp hq hr def3)

private lemma not_dvd3_of_gap {a w : ℕ} (ha : 3 ∣ a) (hgap : gap (w - 2 * a) = true) :
    ¬ 3 ∣ w := by
  intro hw
  have hsub : 3 ∣ w - 2 * a := Nat.dvd_sub hw (dvd_mul_of_dvd_right ha 2)
  have hv : w - 2 * a = 2 ∨ w - 2 * a = 7 ∨ w - 2 * a = 11 := by
    simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hgap
  omega

private lemma not_dvd3_down {w x : ℕ} (h : ¬ 3 ∣ w * x) : ¬ 3 ∣ w :=
  fun hd => h (dvd_mul_of_dvd_left hd x)

private lemma sizesV2 {p q r s u i j k l : ℕ}
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 2 ≤ u) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u 2 i j k l < 10 ^ 21) :
    u ≤ 15 ∧ i ≤ 7 := by
  have low {a b : ℕ} (ha : a ≤ u) (hb : b ≤ i) :
      3 ^ 4 * 5 ^ a * 17 ^ 2 * 29 ^ b * 31 * 31 * 31 < 10 ^ 21 := by
    have qj := grows (by omega : 0 < q) hj
    have rk := grows (by omega : 0 < r) hk
    have sl := grows (by omega : 0 < s) hl
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        (Nat.pow_le_pow_right (by decide : 0 < 5) ha)) (le_refl _))
        (baseLow hp (by omega) hb))
        (by omega : 31 ≤ q ^ j))
        (by omega : 31 ≤ r ^ k))
        (by omega : 31 ≤ s ^ l)) bound
  refine ⟨?_, ?_⟩
  · by_contra! h; exact (not_le_of_gt (low (by omega : 16 ≤ u) hi)) (by decide)
  · by_contra! h; exact (not_le_of_gt (low hu (by omega : 8 ≤ i))) (by decide)

private lemma sizesV4 {p q r s u v i j k l : ℕ}
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 2 ≤ u) (hv : 4 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10 ^ 21) :
    u ≤ 11 ∧ v ≤ 9 ∧ i ≤ 5 ∧ j ≤ 5 := by
  have low {a b c d : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ i) (hd : d ≤ j) :
      3 ^ 4 * 5 ^ a * 17 ^ b * 29 ^ c * 31 ^ d * 31 * 31 < 10 ^ 21 := by
    have rk := grows (by omega : 0 < r) hk
    have sl := grows (by omega : 0 < s) hl
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _)
        (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
        (Nat.pow_le_pow_right (by decide : 0 < 17) hb))
        (baseLow hp (by omega) hc))
        (baseLow (by omega : 31 ≤ q) (by omega) hd))
        (by omega : 31 ≤ r ^ k))
        (by omega : 31 ≤ s ^ l)) bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h; exact (not_le_of_gt (low (by omega : 12 ≤ u) hv hi hj)) (by decide)
  · by_contra! h; exact (not_le_of_gt (low hu (by omega : 10 ≤ v) hi hj)) (by decide)
  · by_contra! h; exact (not_le_of_gt (low hu hv (by omega : 6 ≤ i) hj)) (by decide)
  · by_contra! h; exact (not_le_of_gt (low hu hv hi (by omega : 6 ≤ j))) (by decide)

private lemma checkedV2 {p q r s u i j k l : ℕ}
    (pp : p.Prime) (hp : 29 ≤ p) (hp67 : p ≤ 67)
    (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 2 ≤ u) (heven : 2 ∣ u)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u 2 i j k l < 10 ^ 21)
    (hab : 2 * value p q r s u 2 i j k l < total p q r s u 2 i j k l)
    (h3 : ¬ 3 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 2 * sigmaPE p i)
    (def1 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 2 * sigmaPE p i <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ 2 * p ^ i))
    (def2 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 2 * sigmaPE p i * sigmaPE q j <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ 2 * p ^ i * q ^ j))
    (bad : gap (total p q r s u 2 i j k l - 2 * value p q r s u 2 i j k l) = true) :
    False := by
  obtain ⟨hu', hi'⟩ := sizesV2 hp hq hr hs hu hi hj hk hl bound
  have hmemU : u ∈ [2, 4, 6, 8, 10, 12, 14] := by
    obtain ⟨m, rfl⟩ := heven; simp; omega
  have hmemP : p ∈ smallPs := by
    have tab : ∀ z : Fin 68, 29 ≤ z.val → z.val.Prime → z.val ∈ smallPs := by decide +kernel
    exact tab ⟨p, by omega⟩ hp pp
  have hmemI : i ∈ indices := by simp [indices]; omega
  have c := certV2.down
  simp only [List.all_eq_true] at c
  have hcheck := c u hmemU p hmemP i hmemI
  simp only [checkSmallP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨rfl, rfl⟩, rfl⟩ | hent
  · have bq : (3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 61 ^ 1) * q ^ 3 < 10 ^ 21 := by
      have qj := grows (by omega : 0 < q) hj
      have rk := grows (by omega : 0 < r) hk
      have sl := grows (by omega : 0 < s) hl
      calc
        _ = (3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 61 ^ 1) * q * q * q := by ring
        _ ≤ value 61 q r s 2 2 1 j k l := by
          unfold value
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) qj) (by omega)) (by omega)
        _ < _ := bound
    have hq_lt : q ≤ 30370 := by
      by_contra! g
      have h1 : 30371 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 := Nat.mul_le_mul_left (3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 61 ^ 1) h1
      norm_num at bq h2
      omega
    have hsig := sigma_lower (a := q) (p := q) (le_refl q) hj
    have hmul : q * 71397450 < (q + 1) * 71396534 := by omega
    rw [show sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 17 2 * sigmaPE 61 1 = 71396534 by decide] at def2
    rw [show 2 * (3 ^ 4 * 5 ^ 2 * 17 ^ 2 * 61 ^ 1 * q ^ j) = 71397450 * q ^ j by ring] at def2
    have hcontr : 71397450 * q ^ j < 71396534 * sigmaPE q j := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      calc
        q * (71397450 * q ^ j) = (q * 71397450) * q ^ j := by ring
        _ < ((q + 1) * 71396534) * q ^ j :=
          Nat.mul_lt_mul_of_pos_right hmul (pow_pos (by omega : 0 < q) j)
        _ = 71396534 * ((q + 1) * q ^ j) := by ring
        _ ≤ 71396534 * (q * sigmaPE q j) := Nat.mul_le_mul_left _ hsig
        _ = q * (71396534 * sigmaPE q j) := by ring
    exact (Nat.not_lt_of_ge (le_of_lt def2)) hcontr
  · have hnp := enterOK def1 h3 hent
    have good := possibleOK (a := 3 ^ 4 * 5 ^ u * 17 ^ 2 * p ^ i)
      (w := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 2 * sigmaPE p i)
      (t := q ^ j * r ^ k * s ^ l)
      (u := sigmaPE q j * sigmaPE r k * sigmaPE s l)
      (by positivity)
      (by simpa only [value, Nat.mul_assoc] using bound)
      (by simpa only [value, total, Nat.mul_assoc] using hab)
      (by simpa only [value, total, Nat.mul_assoc] using bad)
    simp only [good, Bool.not_true, Bool.false_eq_true] at hnp

private lemma checkedV4 {p q r s u v i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime)
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 2 ≤ u) (hevenU : 2 ∣ u) (hv : 4 ≤ v) (hevenV : 2 ∣ v)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v i j k l < 10 ^ 21)
    (hab : 2 * value p q r s u v i j k l < total p q r s u v i j k l)
    (h3 : ¬ 3 ∣ sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j)
    (def0 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v < 2 * (3 ^ 4 * 5 ^ u * 17 ^ v))
    (def1 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i))
    (def2 : sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j <
      2 * (3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j))
    (bad : gap (total p q r s u v i j k l - 2 * value p q r s u v i j k l) = true) :
    False := by
  obtain ⟨hu', hv', hi', hj'⟩ := sizesV4 hp hq hr hs hu hv hi hj hk hl bound
  have hmemU : u ∈ [2, 4, 6, 8, 10] := by obtain ⟨m, rfl⟩ := hevenU; simp; omega
  have hmemV : v ∈ [4, 6, 8] := by obtain ⟨m, rfl⟩ := hevenV; simp; omega
  have c := certV4.down
  simp only [List.all_eq_true] at c
  have hp0 := pp.pos
  have hq0 := pq.pos
  let a := 3 ^ 4 * 5 ^ u * 17 ^ v
  let w := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v
  have h3_1 := not_dvd3_down h3
  have h3_0 := not_dvd3_down h3_1
  have c0 : stageP 27 a w = true := enterOK def0 h3_0 (c u hmemU v hmemV)
  have good0 := possibleOK (a := a) (w := w)
    (t := p ^ i * q ^ j * r ^ k * s ^ l)
    (u := sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)
    (by unfold a; positivity)
    (by simpa only [value, a, Nat.mul_assoc] using bound)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using bad)
  simp only [stageP, good0, Bool.not_true, Bool.false_or] at c0
  have b0 : a * p ^ i * p ^ (2 + 1) < 10 ^ 21 := by
    have qj := grows (by omega : 0 < q) hj
    have rk := grows (by omega : 0 < r) hk
    have sl := grows (by omega : 0 < s) hl
    calc
      _ = a * p ^ i * p * p * p := by ring
      _ ≤ a * p ^ i * q ^ j * r ^ k * s ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)
      _ < _ := bound
  have c1 : stageQ p (a * p ^ i) (w * sigmaPE p i) = true :=
    growOK (last := 27) (m := 2) (lim := 480) (next := stageQ) pp
      (by omega) hp hi (by omega) b0 def1 h3_1
      (fun x h1 hx => estimate4 h1 hx (by omega) (by omega) (by omega) hab) c0
  have good1 := possibleOK (a := a * p ^ i) (w := w * sigmaPE p i)
    (t := q ^ j * r ^ k * s ^ l)
    (u := sigmaPE q j * sigmaPE r k * sigmaPE s l)
    (by unfold a; positivity)
    (by simpa only [value, a, Nat.mul_assoc] using bound)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using bad)
  simp only [stageQ, good1, Bool.not_true, Bool.false_or] at c1
  have b1 : a * p ^ i * q ^ j * q ^ (1 + 1) < 10 ^ 21 := by
    have rk := grows (by omega : 0 < r) hk
    have sl := grows (by omega : 0 < s) hl
    calc
      _ = a * p ^ i * q ^ j * q * q := by ring
      _ ≤ a * p ^ i * q ^ j * r ^ k * s ^ l :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)
      _ < _ := bound
  have c2 : stageR q (a * p ^ i * q ^ j) (w * sigmaPE p i * sigmaPE q j) = true :=
    growOK (last := p) (m := 1) (lim := 1218) (next := stageR) pq
      hq (by omega) hj (by omega) b1 def2 h3
      (fun x h1 hx => estimate3 h1 hx (by omega) (by omega) hab) c1
  have good2 := possibleOK (a := a * p ^ i * q ^ j) (w := w * sigmaPE p i * sigmaPE q j)
    (t := r ^ k * s ^ l) (u := sigmaPE r k * sigmaPE s l)
    (by unfold a; positivity)
    (by simpa only [value, a, Nat.mul_assoc] using bound)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, a, w, Nat.mul_assoc] using bad)
  simp only [stageR, good2, Bool.not_true, Bool.false_eq_true] at c2

set_option maxHeartbeats 900000 in
theorem notWeird {p q r s u v i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 29 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hskip : ¬ (2 ≤ u ∧ v = 2 ∧ 69 ≤ p))
    (bound : value p q r s u v i j k l < 10 ^ 21)
    (hw : (value p q r s u v i j k l).Weird)
    (proper : ∀ x ∈ (value p q r s u v i j k l).properDivisors, x.Deficient) : False := by
  have hnp : ¬ p ∣ 3 ^ 4 * 5 ^ u * 17 ^ v := noFixed pp hp
  have hnq : ¬ q ∣ 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i :=
    ndvd_mul2 pq (noFixed pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v i j k l
  let w := total p q r s u v i j k l
  let a := 3 ^ 4 * 5 ^ u * 17 ^ v * p ^ i * q ^ j * r ^ k
  let b := sigmaPE 3 4 * sigmaPE 5 u * sigmaPE 17 v * sigmaPE p i * sigmaPE q j * sigmaPE r k
  have hp0 := pp.pos
  have hq0 := pq.pos
  have hr0 := pr.pos
  have hs0 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have ha : 0 < a := by unfold a; positivity
  have hpre : ∑ x ∈ a.divisors, x = b := by
    unfold a b
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sigBase u v]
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
      (lt_of_lt_of_le (by omega : 1 < s) (grows hs0 hl)) ha
  have def3 := lowDef ha han hlt proper
  rw [hpre] at def3
  unfold a b at def3
  have def2 := lowBefore (p := r) (e := k) def3
  have def1 := lowBefore (p := q) (e := j) def2
  have def0 := lowBefore (p := p) (e := i) def1
  obtain ⟨high, hp499⟩ := limits hp hq hr hs hab
  have hbase : 3 ^ 4 * 5 ^ u * 17 ^ v ∣ n :=
    dvd_trans (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) han
  have hpay : Paid n (w - 2 * n) := by
    by_cases tiny : w - 2 * n < 35
    · by_cases ok : gap (w - 2 * n) = false
      · have hdiv6885 : 6885 ∣ n := dvd_trans (coreBase hu hv).1 hbase
        have h1 : ∀ t < 35, gap t = false → Paid 6885 t := by
          intro t ht hg
          have hord : ordered 6885 6885 [27, 17, 15, 9, 5, 3, 1] = true := by decide +kernel
          have htab : ∀ x : Fin 35, gap x.val = false →
              (mask [27, 17, 15, 9, 5, 3, 1]).testBit x.val = true := by decide +kernel
          exact pay hord (dvd_refl _) (by decide) (ofMask (ofOrdered hord).1 t (htab ⟨t, ht⟩ hg))
        exact liftPaid hdiv6885 hn (h1 (w - 2 * n) tiny ok)
      · have bad : gap (w - 2 * n) = true := by simpa using ok
        have h3n : 3 ∣ n :=
          dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 3 ^ 4) _) _) hbase
        have h3w := not_dvd3_of_gap h3n bad
        have hevenU : 2 ∣ u := by
          by_contra! ho
          have h3s := three_dvd_sigmaPE_odd (p := 5) (by decide) ho
          exact h3w (by
            unfold w total
            obtain ⟨m, hm⟩ := h3s
            exact ⟨sigmaPE 3 4 * m * sigmaPE 17 v * sigmaPE p i * sigmaPE q j *
              sigmaPE r k * sigmaPE s l, by rw [hm]; ring⟩)
        have hevenV : 2 ∣ v := by
          by_contra! ho
          have h3s := three_dvd_sigmaPE_odd (p := 17) (by decide) ho
          exact h3w (by
            unfold w total
            obtain ⟨m, hm⟩ := h3s
            exact ⟨sigmaPE 3 4 * sigmaPE 5 u * m * sigmaPE p i * sigmaPE q j *
              sigmaPE r k * sigmaPE s l, by rw [hm]; ring⟩)
        have hu2 : 2 ≤ u := by obtain ⟨m, rfl⟩ := hevenU; omega
        have hv2 : 2 ≤ v := by obtain ⟨m, rfl⟩ := hevenV; omega
        by_cases isV2 : v = 2
        · subst v
          have hp67 : p ≤ 67 := by
            have hlt69 : p < 69 := by by_contra! g; exact hskip ⟨hu2, rfl, g⟩
            by_contra! g
            have : p = 68 := by omega
            subst p
            exact (by decide : ¬ Nat.Prime 68) pp
          have h3_1 := not_dvd3_down (not_dvd3_down (not_dvd3_down h3w))
          exact (checkedV2 pp hp hp67 hq hr hs hu2 hevenU hi hj hk hl bound hab h3_1
            def1 def2 bad).elim
        · have hv4 : 4 ≤ v := by obtain ⟨m, rfl⟩ := hevenV; omega
          have h3_2 := not_dvd3_down (not_dvd3_down h3w)
          exact (checkedV4 pp pq hp hq hr hs hu2 hevenU hv4 hevenV hi hj hk hl bound hab h3_2
            def0 def1 def2 bad).elim
    · obtain ⟨hd6885, hpos, hfull⟩ := coreBase hu hv
      have bf : Near (3 ^ 4 * 5 ^ u * 17 ^ v) ∧ Full (3 ^ 4 * 5 ^ u * 17 ^ v) :=
        ⟨nearUp hd6885 hpos nearSeventeen, hfull⟩
      obtain ⟨cp, cq, cr, cs⟩ := sized hp hq hr hs hu hv hi hj hk hl bound hab hp499 def1 def2 def3
      have fP := extend (by positivity) pp hnp cp bf i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact (extend ha ps hns cs fR l).2 (w - 2 * n) (by omega) high
  obtain ⟨T, hT, he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hT (by rw [hsig]; exact he))

end Seed6885

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H4_R1_H2_R1.H1
  intro closes hcov xs ys hm hall
  obtain ⟨hx, hyList, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0, e⟩, _ | ⟨⟨a1, u⟩, _ | ⟨⟨a2, v⟩, _ | ⟨x, xs⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, he⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
  subst e
  rcases ys with _ | ⟨⟨p, i⟩, _ | ⟨⟨q, j⟩, _ | ⟨⟨r, k⟩, _ | ⟨⟨s, l⟩, _ | ⟨x, xs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  have allP := hyList
  obtain ⟨hp25, -, pp, -, hi, hq, -, pq, -, hj, hr, -, pr, -, hk, hs, -, ps, -, hl, -⟩ := hyList
  by_cases hbig : 2 ≤ u ∧ v = 2 ∧ 69 ≤ p
  · obtain ⟨hu2, rfl, hp69⟩ := hbig
    exact hcov [(3, 4), (5, u), (17, 2)] [(p, i), (q, j), (r, k), (s, l)]
      ⟨by norm_num; omega, ⟨hp69, allP.2⟩, rfl⟩ hall
  · have hp29 : 29 ≤ p := by
      by_contra! g
      have tab : ∀ z : Fin 29, 25 ≤ z.val → ¬ z.val.Prime := by decide +kernel
      exact tab ⟨p, g⟩ hp25 pp
    suffices h : ∀ N : ℕ, N = Seed6885.value p q r s u v i j k l →
        N < 10 ^ 21 → N.Weird → (∀ x ∈ N.properDivisors, x.Deficient) → False by
      exact h _ (by simp only [Seed6885.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird hproper
    exact Seed6885.notWeird pp pq pr ps hp29 hq hr hs hu hv hi hj hk hl hbig hN hweird hproper
