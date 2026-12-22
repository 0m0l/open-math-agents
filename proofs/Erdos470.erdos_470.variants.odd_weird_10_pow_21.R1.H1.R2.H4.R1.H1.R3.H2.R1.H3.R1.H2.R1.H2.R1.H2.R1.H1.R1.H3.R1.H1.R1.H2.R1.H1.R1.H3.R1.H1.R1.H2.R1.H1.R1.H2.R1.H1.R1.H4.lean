import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Odd weird numbers with initial primes 3, 5, 37, 41 and 43

Credit: @sturdy4days. These are cases of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

The merged R1 reduction by @AndrewRegnier (commit 349c87d69a)
splits this conjunction according to the sixth prime, treating
61, 67 and primes at least 75 separately.

A common argument suffices. We only need the sixth prime
to be at least 61 and the seventh at least 69. Two different prime
factors have exponent one, so the excess σ(n) − 2n is 2 modulo 4.
The divisors of 225 cover every such amount below 40 except 2 and 22.

Either gap forces σ(n) to be nonzero modulo 3. This and the size bound
reduce the leading factor to A = 9 · 5^u · 37 · 41² · 43 with u = 2, 4
or 6. Since 44 divides σ(n) and 11 does not divide n, 22 is impossible.

An excess of 2 forces all five remaining exponents to be one. Write T
for the product of those five primes. Their divisor sums contribute a
factor of 32, so 16σ(A) divides AT+1. For u = 4 or 6, even the smallest
positive residue for T exceeds its bound. For u = 2, there are 89
possible values of T. A kernel-checked divisor count shows none can
contain three distinct primes congruent to 1 modulo 6 between 61 and
799. But the first three primes in T would have exactly this property.

For larger excesses we build a subset-sum interval for 9 · 5^u · 37^v
and extend it a prime power at a time. The interval and complement
arguments adapt @sturdy4days' receipts 96450 and 96288, including
divisor-sum lemmas based on @tic-top's 311 case.
-/

namespace OddWeird374143

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 79) - 1
  ((mask l >>> 40) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 400 then central (d :: l) s
    else Nat.ble (d + 79) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u v : ℕ) := 9 * 5^u * 37^v

private def candidate (u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,9].map fun d => d * 5^i * 37^j
  (ds.filter (fun x => Nat.blt x (core u v))).foldr put []

private def checkCore (u v : ℕ) : Bool :=
  let a := core u v
  let l := candidate u v
  ordered a a l && Nat.ble (a + 80) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 40 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 40 ≤ t) (hu : t + 40 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 40)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 40 < l.sum - 79 by omega, decide_true, Bool.and_true,
    show 40 + (t - 40) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 40 ≤ t) (hu : t + 40 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 40 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma cores : ∀ i : Fin 7, ∀ j : Fin 3, checkCore (i.val+2) (j.val+1) = true := by
  decide +kernel

private lemma coreFull {u v : ℕ} (hu : 2 ≤ u) (hu' : u ≤ 8) (hv : 1 ≤ v) (hv' : v ≤ 3) :
    Full (core u v) := by
  have hpos : 0 < core u v := by unfold core; positivity
  have h : checkCore u v = true := by
    have ht := cores ⟨u-2, by omega⟩ ⟨v-1, by omega⟩
    simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] using ht
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small : List ℕ := [25,15,9,5,3,1]

private lemma tiny {n t : ℕ} (hd : 225 ∣ n) (hn : 0 < n)
    (h : t < 40) (hr : t % 4 = 2) (ht : t ≠ 2 ∧ t ≠ 22) : Paid n t := by
  have h1 : ordered 225 225 small = true := by decide +kernel
  have h2 : ∀ j : Fin 10, j.val ≠ 0 → j.val ≠ 5 →
      (mask small).testBit (4 * j.val + 2) = true := by decide +kernel
  have h3 : (mask small).testBit (4 * (t/4) + 2) = true :=
    h2 ⟨t/4, by omega⟩ (by simp; omega) (by simp; omega)
  rw [show 4 * (t/4) + 2 = t by omega] at h3
  exact pay h1 hd hn (ofMask (ofOrdered h1).1 t h3)

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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
    (cap : 80 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 40 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 40 ≤ y) := by
      by_cases h : t < 40 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-40) q
        have hm := Nat.mod_lt (t-40) hq
        refine ⟨40 + (t-40)%q, (t-40)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 2*y ≤ a * q^j := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (2*y) = 2 * (q*y) by ring]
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

private def value (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k

private def total (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE 41 w * sigmaPE 43 x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {g a p q r u v w x y z i j k : ℕ}
    (hg : 61 ≤ g) (hga : g+2 ≤ a)
    (ha : 69 ≤ a) (hp : 69 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ w ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (41+1) ≤ 9 * 5^u * 37^v ∧ 80 * (43+1) ≤ 9 * 5^u * 37^v * 41^w ∧
    80 * (g+1) ≤ 9 * 5^u * 37^v * 41^w * 43^x ∧
    80 * (a+1) ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j := by
  unfold value at bound
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 37 ≤ 9 * 5^u * 37^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 37 * 41 ≤ 9 * 5^u * 37^v * 41^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 37 * 41 * 43 ≤ 9 * 5^u * 37^v * 41^w * 43^x :=
    Nat.mul_le_mul he (grows (by decide) hx)
  have hA : 800000000 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y := calc
    _ ≤ 225 * 37 * 41 * 43 * 61 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hB : 800000000 * 69 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 800000000 * 69 * 69 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 800000000 * 69 * 69 * 69 ≤
      9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 37^v * 41^w * 43^x * g^y * 69 * 69 * 69 * 69 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 37^v * 41 * 43 * 61 * 69 * 69 * 69 * 69 < 10^21 := by
    have h₀ : 9 * 5^u * 37^v * 41 * 43 * 61 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hw))
        (grows (by decide) hx)) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 9 * 5^9 * 37 ≤ 9 * 5^u * 37^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (grows (by decide) hv)
    omega
  · by_contra! h
    have h1 : 9 * 5^2 * 37^4 ≤ 9 * 5^u * 37^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))
      (Nat.pow_le_pow_right (by decide) h)
    omega
  · by_contra! h
    have h1 : 225 * 37 * 41^4 * 43 * 61 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.pow_le_pow_right
        (by decide) h)) (grows (by decide) hx)) (by omega)
    omega
  · by_contra! h
    have h1 : 225 * 37 * 41^2 * 43^2 * 61^2 ≤ 9 * 5^u * 37^v * 41^w * 43^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide)
        (by omega))) ((Nat.pow_le_pow_left hg _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 69 ≤ m) (hh : 2 ≤ e) : 69^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 800000000 * 69 * 69^2 * 69^2 * 69^2 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 225 * 37 * 41 * 43 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 800000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 800000000 * 69 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 800000000 * 69 * 69 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 800000000 * 69 * 69 * 69 * 10000000 ≤
        9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul hD (by omega)
    omega

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma excess {g a p q r : ℕ} (hg : 61 ≤ g) (ha : 69 ≤ a) (hp : 69 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k) ≤
      value g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 37 ≤ m) := sigma_bound (b := 36) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 37) (by decide) v)) (hb (m := 41) (by decide) w))
      (hb (m := 43) (by decide) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 36^8 * total g a p q r u v w x y z i j k ≤
      13 * 5 * 37^8 * value g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {g a p q r u v w x y z i j k : ℕ}
    (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE 41 w * sigmaPE 43 x * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE a z) *
      ((sigmaPE 41 w * sigmaPE 43 x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/-- Indices of divisors congruent to 1 modulo 6, from 61 through 799. -/
private def possible (T : ℕ) : List ℕ :=
  (List.range 124).filter fun i => T % (61+6*i) == 0

set_option maxHeartbeats 4000000 in
private lemma few : ∀ k : Fin 89,
    (possible (15139156233 + 18575759488 * k.val)).length ≤ 2 := by
  decide +kernel

private lemma residue {A M R T : ℕ} (hr : R < M)
    (hbase : M ∣ A*R+1) (h : M ∣ A*T+1) : T % M = R := by
  have hc : M.gcd A = 1 := by
    have hg : M.gcd A ∣ A*R := dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) _
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg).mp
      (dvd_trans (Nat.gcd_dvd_left M A) hbase))
  have hx : A*T+1 ≡ A*R+1 [MOD M] :=
    (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hbase).symm
  have hy := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' 1 hx)
  change T % M = R % M at hy
  rwa [Nat.mod_eq_of_lt hr] at hy

set_option maxHeartbeats 700000 in
private lemma ruleOut {g a p T : ℕ}
    (hg : 61 ≤ g) (hga : g < a) (hap : a < p) (hp : p < 800)
    (rg : g % 6 = 1) (ra : a % 6 = 1) (rp : p % 6 = 1)
    (dg : g ∣ T) (da : a ∣ T) (dp : p ∣ T) (bound : 601755975*T < 10^21)
    (h : 18575759488 ∣ 601755975*T+1) : False := by
  have hx := residue (M := 18575759488) (A := 601755975) (R := 15139156233)
    (by decide) (by decide +kernel) h
  have he := Nat.mod_add_div T 18575759488
  rw [hx] at he
  have hsmall : T / 18575759488 < 89 := by
    by_contra! hh
    have h₀ : 15139156233 + 18575759488 * 89 ≤ T :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 18575759488 hh) _) he.le
    exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ h₀) bound)) (by decide)
  have hlen := few ⟨T / 18575759488, hsmall⟩
  change (possible (15139156233 + 18575759488 * (T / 18575759488))).length ≤ 2 at hlen
  rw [he] at hlen
  clear h hx he hsmall bound
  have ins {d : ℕ} (hl : 61 ≤ d) (hh : d < 800) (hr : d % 6 = 1) (hd : d ∣ T) :
      (d-61)/6 ∈ (possible T).toFinset := by
    simp only [List.mem_toFinset, possible, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨by omega, ?_⟩
    rw [show 61+6*((d-61)/6) = d by omega]
    exact Nat.mod_eq_zero_of_dvd hd
  have hsub : ({(g-61)/6,(a-61)/6,(p-61)/6} : Finset ℕ) ⊆ (possible T).toFinset := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ins hg (by omega) rg dg, ins (by omega) (by omega) ra da, ins (by omega) hp rp dp⟩
  have hcard : ({(g-61)/6,(a-61)/6,(p-61)/6} : Finset ℕ).card = 3 := by
    have h₁ : (g-61)/6 ≠ (a-61)/6 := by omega
    have h₂ : (g-61)/6 ≠ (p-61)/6 := by omega
    have h₃ : (a-61)/6 ≠ (p-61)/6 := by omega
    simp [h₁,h₂,h₃]
  have hn := (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)
  rw [hcard] at hn
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hn

private lemma modSix {b : ℕ} (ob : Odd b) (pb : b.Prime) (hb : 61 ≤ b)
    (h : ¬ 3 ∣ sigmaPE b 1) : b % 6 = 1 := by
  have hn : ¬ 3 ∣ b := fun d =>
    (show 3 ≠ b by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) pb).mp d)
  rw [Nat.odd_iff] at ob
  change ¬ 3 ∣ 1 + b^1 at h
  rw [pow_one] at h
  have hs : b % 3 = 1 := by omega
  have h₁ := (Nat.mod_mod_of_dvd b (by decide : 3 ∣ 6)).trans hs
  have h₂ := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 6)).trans ob
  have h₃ := Nat.mod_lt b (by decide : 0 < 6)
  generalize b % 6 = k at h₁ h₂ h₃ ⊢
  revert h₁ h₂
  interval_cases k <;> decide

private lemma modTail {b e : ℕ} (pb : b.Prime) (hb : 61 ≤ b)
    (he : 1 ≤ e) (he' : e ≤ 2) (h : ¬ 3 ∣ sigmaPE b e) :
    sigmaPE b e % 3 = 3-e := by
  have hn : ¬ 3 ∣ b := fun d =>
    (show 3 ≠ b by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) pb).mp d)
  rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
  · change ¬ 3 ∣ 1 + b^1 at h
    change (1+b^1) % 3 = 2
    rw [pow_one] at h ⊢
    omega
  · rw [Nat.dvd_iff_mod_eq_zero] at h
    change ¬ (1+b^1+b^2) % 3 = 0 at h
    change (1+b^1+b^2) % 3 = 1
    rw [pow_one, pow_two] at h ⊢
    rw [Nat.add_mod (1+b) (b*b), Nat.add_mod 1 b, Nat.mul_mod b b] at h ⊢
    rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h₁ | h₁ <;>
      rw [h₁] at h ⊢
    revert h
    decide

private lemma fiveOnes {y z i j k : ℕ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (limit : y+z+i+j+k ≤ 6)
    (h : (((((1*(3-y))%3*(3-z))%3*(3-i))%3*(3-j))%3*(3-k))%3 = 2) :
    y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have hh : y+z+i+j+k = 5 ∨ (y = 2 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1) ∨
      (y = 1 ∧ z = 2 ∧ i = 1 ∧ j = 1 ∧ k = 1) ∨
      (y = 1 ∧ z = 1 ∧ i = 2 ∧ j = 1 ∧ k = 1) ∨
      (y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 2 ∧ k = 1) ∨
      (y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 2) := by omega
  rcases hh with hh | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · omega
  all_goals norm_num at h

/-- An excess of two requires every tail prime to occur to the first power.
A single square would give the wrong residue modulo three. -/
private lemma tailPowers {g a p q r u y z i j k : ℕ}
    (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hg : 61 ≤ g) (ha : 69 ≤ a) (hp : 69 ≤ p) (hq : 69 ≤ q) (hr : 69 ≤ r)
    (hu : u = 2 ∨ u = 4 ∨ u = 6)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u 1 2 1 y z i j k < 10^21)
    (ny : ¬ 3 ∣ sigmaPE g y) (nz : ¬ 3 ∣ sigmaPE a z)
    (ni : ¬ 3 ∣ sigmaPE p i) (nj : ¬ 3 ∣ sigmaPE q j) (nk : ¬ 3 ∣ sigmaPE r k)
    (ht : total g a p q r u 1 2 1 y z i j k % 3 = 2) :
    y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have hsum : y+z+i+j+k ≤ 6 := by
    by_contra! h
    have hm : 601755975 * 61^7 ≤ value g a p q r u 1 2 1 y z i j k := calc
      _ ≤ 601755975 * 61^(y+z+i+j+k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      _ = 601755975 * 61^y * 61^z * 61^i * 61^j * 61^k := by ring
      _ ≤ _ := by
        have h0 : 601755975 ≤ 9 * 5^u * 37^1 * 41^2 * 43^1 := by
          rcases hu with rfl | rfl | rfl <;> decide
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul h0 (Nat.pow_le_pow_left hg _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)
    exact (not_le_of_gt (lt_of_le_of_lt hm bound)) (by decide)
  let b := 13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1
  have hb : b % 3 = 1 := by rcases hu with rfl | rfl | rfl <;> unfold b <;> decide
  change b * sigmaPE g y * sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k % 3 = 2 at ht
  rw [Nat.mul_mod, Nat.mul_mod (b * sigmaPE g y * sigmaPE a z * sigmaPE p i),
    Nat.mul_mod (b * sigmaPE g y * sigmaPE a z), Nat.mul_mod (b * sigmaPE g y),
    Nat.mul_mod b, hb, modTail pg hg hy (by omega) ny,
    modTail pa (by omega) hz (by omega) nz, modTail pp (by omega) hi (by omega) ni,
    modTail pq (by omega) hj (by omega) nj, modTail pr (by omega) hk (by omega) nk] at ht
  exact fiveOnes hy hz hi hj hk hsum ht

private lemma tooLarge {A M R T : ℕ} (hr : R < M) (h₀ : M ∣ A*R+1)
    (h₁ : 10^21 ≤ A*R) (bound : A*T < 10^21) (dv : M ∣ A*T+1) : False := by
  have hx := residue hr h₀ dv
  have hl := Nat.mod_le T M
  rw [hx] at hl
  exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left A hl) bound)) h₁

private lemma smallP {g a p q r : ℕ}
    (hg : 61 ≤ g) (ha : 69 ≤ a) (hq : p < q) (hr : q < r)
    (bound : 601755975*(g*a*p*q*r) < 10^21) : p < 800 := by
  by_contra! h
  have h0 : 61*69*800*800*800 ≤ g*a*p*q*r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hg ha) h)
      (le_trans h hq.le)) (le_trans h (hq.trans hr).le)
  exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left 601755975 h0) bound))
    (by decide +kernel)

private lemma leadingDiv {g a p q r u : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (eq : total g a p q r u 1 2 1 1 1 1 1 1 = 2*value g a p q r u 1 2 1 1 1 1 1 1 + 2) :
    16 * (13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) ∣
      (9 * 5^u * 37 * 41^2 * 43) * (g*a*p*q*r) + 1 := by
  let A := 9 * 5^u * 37 * 41^2 * 43
  let S := 13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1
  let T := g*a*p*q*r
  have val : value g a p q r u 1 2 1 1 1 1 1 1 = A*T := by
    unfold value A T
    ring
  rw [val] at eq
  have oddDiv {b : ℕ} (ob : Odd b) : 2 ∣ sigmaPE b 1 := by
    rw [Nat.odd_iff] at ob
    change 2 ∣ 1+b^1
    rw [pow_one]
    omega
  have dv : 16*S ∣ A*T+1 := by
    have hd : 32 ∣ sigmaPE g 1 * sigmaPE a 1 * sigmaPE p 1 * sigmaPE q 1 * sigmaPE r 1 :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (oddDiv og) (oddDiv oa)) (oddDiv op)) (oddDiv oq)) (oddDiv orr)
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [show 2*(16*S) = S*32 by ring, Nat.mul_add, mul_one, ← eq]
    convert Nat.mul_dvd_mul_left S hd using 1
    unfold total S
    ring
  exact dv

private lemma leadingResidue {u : ℕ} (hu : u = 2 ∨ u = 4 ∨ u = 6) :
    let A := 9 * 5^u * 37 * 41^2 * 43
    let M := 16 * (13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1)
    (A = 601755975 ∧ M = 18575759488) ∨
      ∃ R : ℕ, R < M ∧ M ∣ A*R+1 ∧ 10^21 ≤ A*R := by
  dsimp only
  rcases hu with rfl | rfl | rfl
  · left; decide +kernel
  · right; exact ⟨105564599537, by decide +kernel⟩
  · right; exact ⟨9356362471449, by decide +kernel⟩

private lemma noTwo {g a p q r u : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 61 ≤ g) (ha : 69 ≤ a) (hga : g < a) (hap : a < p) (hq : p < q) (hr : q < r)
    (rg : g % 6 = 1) (ra : a % 6 = 1) (rp : p % 6 = 1)
    (hu : u = 2 ∨ u = 4 ∨ u = 6)
    (bound : value g a p q r u 1 2 1 1 1 1 1 1 < 10^21)
    (eq : total g a p q r u 1 2 1 1 1 1 1 1 = 2*value g a p q r u 1 2 1 1 1 1 1 1 + 2) :
    False := by
  have dv := leadingDiv og oa op oq orr eq
  have val : value g a p q r u 1 2 1 1 1 1 1 1 =
      (9 * 5^u * 37 * 41^2 * 43) * (g*a*p*q*r) := by
    unfold value
    ring
  rw [val] at bound
  rcases leadingResidue hu with ⟨hA,hM⟩ | ⟨R,hr₀,h₀,h₁⟩
  · rw [hA] at bound
    rw [hM,hA] at dv
    have hp := smallP hg ha hq hr bound
    have dg : g ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right g a) _) _) _
    have da : a ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left a g) _) _) _
    have dp : p ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p (g*a)) _) _
    exact ruleOut hg hga hap hp rg ra rp dg da dp bound dv
  · exact tooLarge hr₀ h₀ h₁ bound dv

set_option maxHeartbeats 800000 in
private lemma exclude {g a p q r u v w x y z i j k : ℕ}
    (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 61 ≤ g) (ha : 69 ≤ a) (hga : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hw' : w ≤ 3) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (hd3 : 3 ∣ value g a p q r u v w x y z i j k) :
    total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k ≠ 2 ∧
    total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k ≠ 22 := by
  by_contra hbad
  have hfree : ¬ 3 ∣ total g a p q r u v w x y z i j k := by omega
  simp only [total, (show Nat.Prime 3 by decide).dvd_mul, not_or] at hfree
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, n5⟩, n37⟩, n41⟩, n43⟩, ng⟩, na⟩, np⟩, nq⟩, nr⟩ := hfree
  have w2 : w = 2 := by
    interval_cases w <;> first | rfl | exact (n41 (by decide)).elim
  subst w
  have low {b c d : ℕ} (hb : b ≤ u) (hc : c ≤ v) (hd : d ≤ x) :
      9 * 5^b * 37^c * 41^2 * 43^d * 61 * 69 * 69 * 69 * 69 < 10^21 := by
    have step {m l f : ℕ} (hm : l ≤ m) (hl : 0 < l) (hf : 1 ≤ f) : l ≤ m^f :=
      hm.trans (grows (by omega) hf)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
          (Nat.pow_le_pow_right (by decide) hc)) (le_refl _))
          (Nat.pow_le_pow_right (by decide) hd)) (step hg (by decide) hy))
          (step ha (by decide) hz)) (step (by omega) (by decide) hi))
          (step (by omega) (by decide) hj)) (step (by omega) (by decide) hk)) bound
  have u6 : u ≤ 6 := by
    by_contra! h
    exact (not_le_of_gt (low h hv hx)) (by decide)
  have v2 : v ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu h hx)) (by decide)
  have x2 : x ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv h)) (by decide)
  have hu' : u = 2 ∨ u = 4 ∨ u = 6 := by
    interval_cases u <;> first | decide | exact (n5 (by decide)).elim
  have v1 : v = 1 := by interval_cases v <;> first | rfl | exact (n37 (by decide)).elim
  have x1 : x = 1 := by interval_cases x <;> first | rfl | exact (n43 (by decide)).elim
  subst v x
  have hd : 11 ∣ total g a p q r u 1 2 1 y z i j k :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _) _) _) _
  have h11 : Nat.Prime 11 := by decide
  have hn : ¬ 11 ∣ value g a p q r u 1 2 1 y z i j k := by
    have hc : ¬ 11 ∣ 9 * 5^u * 37^1 * 41^2 * 43^1 := by
      rcases hu' with rfl | rfl | rfl <;> decide
    exact ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11
      (ndvd_mul2 h11 hc (ndvd_pow h11 pg (by omega))) (ndvd_pow h11 pa (by omega)))
      (ndvd_pow h11 pp (by omega))) (ndvd_pow h11 pq (by omega))) (ndvd_pow h11 pr (by omega))
  have eq : total g a p q r u 1 2 1 y z i j k =
      2*value g a p q r u 1 2 1 y z i j k+2 := by omega
  have ht : total g a p q r u 1 2 1 y z i j k % 3 = 2 := by omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tailPowers pg pa pp pq pr hg ha (by omega) (by omega)
    (by omega) hu' hy hz hi hj hk bound ng na np nq nr ht
  exact noTwo og oa op oq orr hg ha (by omega) (by omega) (by omega) (by omega)
    (modSix og pg hg ng) (modSix oa pa (by omega) na) (modSix op pp (by omega) np) hu' bound eq

set_option maxHeartbeats 600000 in
theorem notWeird {g a p q r u v w x y z i j k : ℕ}
    (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 61 ≤ g) (ha : 69 ≤ a) (hga : g+2 ≤ a)
    (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (weird : (value g a p q r u v w x y z i j k).Weird) : False := by
  have hp : 69 ≤ p := by omega
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 37 := by decide
  have pw : Nat.Prime 41 := by decide
  have px : Nat.Prime 43 := by decide
  have hnv : ¬ 37 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 41 ∣ 9 * 5^u * 37^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have hnx : ¬ 43 ∣ 9 * 5^u * 37^v * 41^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by decide)
      (ndvd_pow px pu (by decide))) (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 61 ≤ b) : ¬ b ∣ 9 * 5^u * 37^v * 41^w * 43^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py hg
  have hna : ¬ a ∣ 9 * 5^u * 37^v * 41^w * 43^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 69 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 37^v * 41^w * 43^x * g^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value g a p q r u v w x y z i j k
  let t := total g a p q r u v w x y z i j k
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
  have hgo := py.pos
  have hao := pa.pos
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨umax, vmax, wmax, h1, h2, cw, cx, cy, ca, cp, cq, cr⟩ :=
    sizes hg hga ha hp hap hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (37 : ℕ) by decide).pow).mul (show Odd (41 : ℕ) by decide).pow).mul
          (show Odd (43 : ℕ) by decide).pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex : t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
        exact exclude py pa pp pq pr og oa op oq orr hg ha hga hap hq hr hu hv hw wmax hx hy hz
          hi hj hk bound hd3
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hf := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hf j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird374143


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ | ⟨⟨f,x⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;>
      simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi, ⟨hq, -, pq, oq, hj,
      ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = OddWeird374143.value g a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird374143.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird374143.notWeird pg pa pp pq pr og oa op oq orr (by omega) (by omega)
      (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
  constructor <;> intro xs ys hm _
  all_goals
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ |
      ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩, ⟨pg, hg,
      hy'⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi, ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk,
      -⟩⟩⟩⟩ := hy
    have og : Odd g := by rw [Nat.odd_iff]; omega
    suffices h : ∀ N : ℕ, N = OddWeird374143.value g a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird374143.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird374143.notWeird pg pa pp pq pr og oa op oq orr (by omega) (by omega)
      (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
