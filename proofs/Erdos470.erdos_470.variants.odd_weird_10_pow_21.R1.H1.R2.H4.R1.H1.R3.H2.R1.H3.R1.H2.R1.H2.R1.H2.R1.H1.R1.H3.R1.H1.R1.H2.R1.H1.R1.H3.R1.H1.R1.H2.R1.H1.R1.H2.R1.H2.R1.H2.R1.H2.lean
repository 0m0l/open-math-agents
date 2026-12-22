import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd weird numbers with initial primes 3, 5, 37 and 43

Credit: @sturdy4days. This proves one case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

The merged R1 reduction by @AndrewRegnier (PR #279126, commit
9603af8b6c63) divides this case by the next primes. The argument below
handles the entire range of six remaining primes starting at 59.

The product bound forces two different primes to occur to the first
power. Hence the positive excess σ(n) − 2n is 2 modulo 4. Divisors of
225 cover all such amounts below 40 except for 2 and 22.

Either exceptional excess implies that σ(n) is coprime to 15. The
exponents of 37 and 43 must therefore be one. The factor σ(43) = 44
rules out an excess of 22, since 11 does not divide n.

An excess of two forces five of the six later prime exponents to be one,
with the sixth either two or three. Write n = AT, where T is the product
of those five single primes. Their divisor sums supply a factor of 32,
so 16σ(A) divides AT+1. For each possible A, we check the entire
progression for T below the bound. No value has three distinct divisors
between 61 and 799 that are 1 modulo 6. Yet the smallest three primes
in T would have exactly this property.

For larger excesses, a subset-sum interval starts with 9 · 5^u · 37^v
and extends one prime power at a time. These interval and complement
arguments adapt @sturdy4days' receipts 96450 and 96288, including
divisor-sum lemmas based on @tic-top's 311 case.
-/

namespace OddWeird3743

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

private def value (f g a p q r u v w x y z i j k : ℕ) : ℕ :=
  9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k

private def total (f g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE 43 w * sigmaPE f x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {f g a p q r u v w x y z i j k : ℕ}
    (hff : 59 ≤ f) (hfg : f+2 ≤ g) (hg : 61 ≤ g) (hga : g+2 ≤ a)
    (ha : 63 ≤ a) (hp : 63 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value f g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ w ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (43+1) ≤ 9 * 5^u * 37^v ∧ 80 * (f+1) ≤ 9 * 5^u * 37^v * 43^w ∧
    80 * (g+1) ≤ 9 * 5^u * 37^v * 43^w * f^x ∧
    80 * (a+1) ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j := by
  unfold value at bound
  have hf' : f ≤ f^x := grows (by omega) hx
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 37 ≤ 9 * 5^u * 37^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 37 * 43 ≤ 9 * 5^u * 37^v * 43^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 37 * 43 * 59 ≤ 9 * 5^u * 37^v * 43^w * f^x :=
    Nat.mul_le_mul he (by omega)
  have hA : 1200000000 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y := calc
    _ ≤ 225 * 37 * 43 * 59 * 61 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hB : 1200000000 * 63 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1200000000 * 63 * 63 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1200000000 * 63 * 63 * 63 ≤
      9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 37^v * 43^w * f^x * g^y * 63 * 63 * 63 * 63 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 37^v * 43 * 59 * 61 * 63 * 63 * 63 * 63 < 10^21 := by
    have h₀ : 9 * 5^u * 37^v * 43 * 59 * 61 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hw))
        (by omega)) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have h1 : 225 * 37 * 43^4 * 59 * 61 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd (Nat.pow_le_pow_right
        (by decide) h)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 225 * 37 * 43^2 * 59^2 * 61^2 ≤ 9 * 5^u * 37^v * 43^w * f^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd
        (Nat.pow_le_pow_right (by decide) (by omega))) ((Nat.pow_le_pow_left (show 59 ≤ f by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))) ((Nat.pow_le_pow_left hg _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 63 ≤ m) (hh : 2 ≤ e) : 63^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 1200000000 * 63 * 63^2 * 63^2 * 63^2 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 225 * 37 * 43 * 1000 * 1000 * 1000 * 1000 * 1000 * 1000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul he (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 225 * 37 * 43 * 59 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 63 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 63 * 63 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 63 * 63 * 63 * 10000000 ≤
        9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {f g a p q r : ℕ} (hff : 59 ≤ f) (hg : 61 ≤ g) (ha : 63 ≤ a) (hp : 63 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k) ≤
      value f g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 37 ≤ m) := sigma_bound (b := 36) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 37) (by decide) v)) (hb (m := 43) (by decide) w))
      (hb (m := f) (by omega) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 36^8 * total f g a p q r u v w x y z i j k ≤
      13 * 5 * 37^8 * value f g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {f g a p q r u v w x y z i j k : ℕ}
    (of' : Odd f) (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total f g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE 43 w * sigmaPE f x * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd of') _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total f g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE a z) *
      ((sigmaPE 43 w * sigmaPE f x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {f g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value f g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/-- Indices of divisors congruent to 1 modulo 6, from 61 through 799. -/
private def possible (T : ℕ) : List ℕ :=
  (List.range 124).filter fun i => T % (61+6*i) == 0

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

/-- For one prime power b^e and five single primes with product T, the
equation σ(n) = 2n+2 forces M ∣ A*T+1 for these A and M. -/
private def coef (u e b : ℕ) := 9 * 5^u * 37 * 43 * b^e
private def modulus (u e b : ℕ) := 16 * (13 * sigmaPE 5 u * 38 * 44 * sigmaPE b e)

/-- Starting at R, test an arithmetic progression until A*T reaches the bound.
Each step counts the possible divisors between 61 and 799 that are 1 mod 6. -/
private def testProgression (A M : ℕ) : ℕ → ℕ → Bool
  | 0, T => Nat.ble (10^21) (A*T)
  | k+1, T => Nat.ble (10^21) (A*T) ||
      (Nat.ble (possible T).length 2 && testProgression A M k (T+M))

private def valid (A M R : ℕ) : Bool :=
  if R == 0 then M.gcd A != 1
  else Nat.blt R M && ((A*R+1) % M == 0) && testProgression A M 21 R

private def check (u e : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, R :: l => valid (coef u e b) (modulus u e b) R && check u e (b+6) l

private lemma pass {u e b : ℕ} {l : List ℕ} (h : check u e b l = true)
    (i : ℕ) (hi : i < l.length) :
    ∃ R, valid (coef u e (b+6*i)) (modulus u e (b+6*i)) R = true := by
  induction l generalizing b i with
  | nil => simp at hi
  | cons R l ih =>
    rw [check, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨R, by simpa using h.1⟩
    | succ i =>
      rw [show b+6*(i+1) = (b+6)+6*i by omega]
      exact ih h.2 i (by simpa using hi)

private lemma testSound {k A M R T : ℕ} (h : testProgression A M k R = true)
    (bound : A*T < 10^21) (i : ℕ) (he : R+M*i = T) :
    (possible T).length ≤ 2 := by
  induction k generalizing R i with
  | zero =>
    simp only [testProgression, Nat.ble_eq] at h
    have hr : R ≤ T := he ▸ Nat.le_add_right _ _
    exact (not_le_of_gt bound (h.trans (Nat.mul_le_mul_left _ hr))).elim
  | succ k ih =>
    rw [testProgression, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with h | ⟨h,hnext⟩
    · have hr : R ≤ T := he ▸ Nat.le_add_right _ _
      exact (not_le_of_gt bound (h.trans (Nat.mul_le_mul_left _ hr))).elim
    cases i with
    | zero => simp only [Nat.mul_zero, Nat.add_zero] at he; exact he ▸ h
    | succ i =>
      apply ih hnext i
      rw [Nat.mul_succ] at he
      omega

private lemma validSound {A M R T : ℕ} (h : valid A M R = true)
    (bound : A*T < 10^21) (dv : M ∣ A*T+1) : (possible T).length ≤ 2 := by
  have hc : M.gcd A = 1 := by
    have hg : M.gcd A ∣ A*T := dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) _
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hg).mp
      (dvd_trans (Nat.gcd_dvd_left M A) dv))
  unfold valid at h
  split at h
  · simp [hc] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  have hm : T % M = R := residue h.1.1 (Nat.dvd_iff_mod_eq_zero.mpr h.1.2) dv
  exact testSound h.2 bound (T/M) (by rw [← hm]; exact Nat.mod_add_div _ _)

private lemma cap {u e b m : ℕ} (large : 10^21 ≤ coef u e m * 59^5)
    (bound : coef u e b * 59^5 < 10^21) : b < m := by
  by_contra! h
  exact not_le_of_gt bound (large.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))))

/- Each list starts at 59 (squares) or 61 (cubes), with b increasing by 6.
Zero records a common factor of A and M. Each nonzero entry is a
proposed residue for T modulo M. All entries and the bounds beyond the
last entries are checked independently by the kernel. -/
private def table22 : List ℕ :=
  [31489287809, 0, 29941082345, 0, 25957438769, 44155910441, 0, 56165955905, 53966243169,
   39518769337, 12095125321, 42487219985, 24704726161, 0, 0, 47847923297, 0, 275493853273,
   55789285545, 8517761585, 133129521649, 6273602537, 242299880857, 318922824577,
   409770392865, 0, 44324049801, 0, 339805421649, 480991353737, 401403929721, 277210004129,
   0, 583847985689, 421440745577, 0, 0, 515447565609, 417179614681, 619303715009, 0,
   792749632953, 337067352009, 279500684049, 0, 754944384969, 1049358089657, 0,
   382116386881, 1142300246873, 0, 466374194609, 1021403613937, 0, 1337346890521,
   1373821833473, 19068795553, 1210324211193, 0, 1504704680785, 1126882015825, 572665777289,
   1754278514553, 0, 1321767613697, 1619188404761, 0, 2036598562289, 654045670705, 0, 0,
   2342596152385, 0, 1702597651385, 1316416716233, 0, 2481656370065, 1982307094857, 0, 0, 0,
   1872007223513, 0, 2550993180209, 530862301809, 3461915756137, 2968605688601, 0,
   2096167135393, 762752450553, 688402870153, 0, 0, 2889077596553, 542442604793,
   2689103232545, 2125008967425, 2379657626393, 4459744411753, 1284697352049, 2404043250097,
   0, 0, 693328377025, 2711653324385, 0, 1358571835977, 2769710052497, 3675316927505, 0,
   355763736505, 4971077220961, 908885669569, 0, 1979753527849, 5109142362417,
   5612535583601, 2675564180073, 0, 5404944849153, 0, 4514150780921, 816000213385,
   5483965685713, 0, 2974403175049, 6606803611897, 2034464333089, 2274398038785,
   46634422937, 401750011369, 0, 5299034919729, 4258639625641, 1577778863065, 0,
   3250710146913, 1693206168505, 2079811092041, 0, 0, 7330008343881, 2923291943609,
   6950939210337, 0, 2570064132953, 0, 4521839787441, 7512351629425, 6826811554025,
   537183623321, 2799624848001, 1670220485409, 3120833976825, 7766058747657, 4443381013329,
   0, 0, 0, 895150565281, 5660499256193, 0, 4905350265577, 8512890662257, 10636908473393,
   10588870316201, 3702901114841, 9951854711489, 0, 2662659442617, 0, 0, 10695237104017,
   4667567461065, 3190294932025, 7860153992673, 11569336468801, 0, 8724718635433, 0,
   3198811832049, 5866305598697, 1531621865753, 0, 2921775021729, 8609249617785,
   5938922425737, 2249718103249, 1255512236753, 2567635506313, 0, 4916049589537,
   565805895297, 9714953441689, 9983115962857, 10985039764977, 0, 199664294185, 0, 0,
   2334225617249, 0, 0, 9604929165969, 0, 12644737987017, 16277671111353, 6161107961825,
   16838175917633, 0, 6805040751657, 1728050460849, 0, 18433059141737, 16162346660377, 0,
   5590329530273, 13541426342777, 11451519100937, 4877656111057, 0, 17308253421321, 0, 0,
   6739861880321, 12457165635865, 1324499460329, 20355152620785, 18566074145457,
   11527506994985, 14807133219289, 21611530664769, 4661788806625, 0, 0, 0, 18007835137297,
   15557718928841, 18029562333369, 17178808821089, 5372403902913, 21627310830041, 0,
   15136237778865, 22682231958769, 0, 16253325168793, 0, 0, 10942556534265, 13640864418569,
   4871272474577, 13588215377873, 0, 14628517229177, 7338635281569, 0, 0, 970303723625,
   27763951636081, 3775844077361, 0, 15937389209305, 9904695390913, 0, 8599215609913,
   3164459487561, 0, 1298679222289, 18825106025929, 8837812799289, 6049054835553, 0,
   8774309482073, 0, 17102727821873, 16184024611441, 29405193964265, 0, 26156241787905,
   9200107759265, 3612422375673, 22718030675465, 13517971226961, 14830770310865, 0,
   10889257389561, 0, 19520137399937, 0, 0, 0, 2744848712497, 8782039083305, 0, 0,
   13977598747105, 35355147271225, 36025403385801, 27555625447953, 0, 4466160138185,
   33471034428089, 221783363297, 14266963466177, 27870282456921, 31847067330345,
   18197307417777, 6205411436401, 0, 0, 0, 40071520398369, 0, 37514753582857,
   19574475353041, 20654006463313, 36173482964105, 36261981193849, 21052749063457]

set_option maxHeartbeats 4000000 in
private lemma checked22 : check 2 2 59 table22 = true := by
  decide +kernel

private lemma certify22 {b : ℕ} (hb : 59 ≤ b) (hb' : b % 6 = 5)
    (bound : coef 2 2 b * 59^5 < 10^21) :
    ∃ R, valid (coef 2 2 b) (modulus 2 2 b) R = true := by
  have h := cap (m := 1979) (by decide +kernel) bound
  have len : table22.length = 320 := by decide +kernel
  have h₀ := pass checked22 ((b-59)/6) (by rw [len]; omega)
  rwa [show 59+6*((b-59)/6) = b by omega] at h₀

private def table42 : List ℕ :=
  [312871958953, 0, 0, 0, 214150992729, 1240882511889, 0, 1520063102057, 132060720265,
   2167584460449, 454231381169, 388433564985, 2388100937913, 0, 0, 6042577543049,
   5584572984681, 1024799341889, 271539985425, 6283895087449, 6115115866905, 6251021493073,
   1280499483905, 3072635851305, 4017390727881, 0, 366140993265, 0, 548547533945,
   1578657333489, 6011861214305, 745555087817, 0, 8000263319041, 3837899640529, 0, 0,
   7171578847249, 3169561717441, 12951251907433, 0, 21664505676705, 19791191038257,
   9361917862841, 0, 16245159959345, 19987651548065, 0, 505802449001, 30821711130945, 0,
   5874441053145, 9066326557465, 0, 32630970794625, 10463730690857, 20524594678729]

set_option maxHeartbeats 4000000 in
private lemma checked42 : check 4 2 59 table42 = true := by
  decide +kernel

private lemma certify42 {b : ℕ} (hb : 59 ≤ b) (hb' : b % 6 = 5)
    (bound : coef 4 2 b * 59^5 < 10^21) :
    ∃ R, valid (coef 4 2 b) (modulus 4 2 b) R = true := by
  have h := cap (m := 401) (by decide +kernel) bound
  have len : table42.length = 57 := by decide +kernel
  have h₀ := pass checked42 ((b-59)/6) (by rw [len]; omega)
  rwa [show 59+6*((b-59)/6) = b by omega] at h₀

private def table62 : List ℕ :=
  [14906808705937, 0, 16571777075833, 0]

set_option maxHeartbeats 4000000 in
private lemma checked62 : check 6 2 59 table62 = true := by
  decide +kernel

private lemma certify62 {b : ℕ} (hb : 59 ≤ b) (hb' : b % 6 = 5)
    (bound : coef 6 2 b * 59^5 < 10^21) :
    ∃ R, valid (coef 6 2 b) (modulus 6 2 b) R = true := by
  have h := cap (m := 83) (by decide +kernel) bound
  have len : table62.length = 4 := by decide +kernel
  have h₀ := pass checked62 ((b-59)/6) (by rw [len]; omega)
  rwa [show 59+6*((b-59)/6) = b by omega] at h₀

private def table23 : List ℕ :=
  [2123857444837, 0, 0, 0, 0, 0, 0, 0, 0, 3409896816011, 0, 0, 0, 0, 27111102415465,
   13134240053087, 0]

set_option maxHeartbeats 4000000 in
private lemma checked23 : check 2 3 61 table23 = true := by
  decide +kernel

private lemma certify23 {b : ℕ} (hb : 59 ≤ b) (hb' : b % 6 = 1)
    (bound : coef 2 3 b * 59^5 < 10^21) :
    ∃ R, valid (coef 2 3 b) (modulus 2 3 b) R = true := by
  have h := cap (m := 163) (by decide +kernel) bound
  have len : table23.length = 17 := by decide +kernel
  have h₀ := pass checked23 ((b-61)/6) (by rw [len]; omega)
  rwa [show 61+6*((b-61)/6) = b by omega] at h₀

private lemma ruleOut {g a p T : ℕ}
    (hg : 61 ≤ g) (hga : g < a) (hap : a < p) (hp : p < 800)
    (rg : g % 6 = 1) (ra : a % 6 = 1) (rp : p % 6 = 1)
    (dg : g ∣ T) (da : a ∣ T) (dp : p ∣ T) (hlen : (possible T).length ≤ 2) : False := by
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

private lemma cert {b e u : ℕ} (hb : 59 ≤ b)
    (hu : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8)
    (he : e = 2 ∨ e = 3) (hres : b % 6 = if e = 2 then 5 else 1)
    (bound : coef u e b * 59^5 < 10^21) :
    ∃ R, valid (coef u e b) (modulus u e b) R = true := by
  rcases he with rfl | rfl
  · rcases hu with rfl | rfl | rfl | rfl
    · exact certify22 hb hres bound
    · exact certify42 hb hres bound
    · exact certify62 hb hres bound
    · exact (not_lt_of_ge hb (cap (m := 59) (by decide +kernel) bound)).elim
  · rcases hu with rfl | rfl | rfl | rfl
    · exact certify23 hb hres bound
    all_goals exact (not_lt_of_ge hb (cap (m := 59) (by decide +kernel) bound)).elim

private lemma leadingDiv {g a p q r b e u : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (eq : (13 * sigmaPE 5 u * 38 * 44 * sigmaPE b e) *
      (sigmaPE g 1 * sigmaPE a 1 * sigmaPE p 1 * sigmaPE q 1 * sigmaPE r 1) =
        2 * (coef u e b * (g*a*p*q*r)) + 2) :
    modulus u e b ∣ coef u e b * (g*a*p*q*r) + 1 := by
  let S := 13 * sigmaPE 5 u * 38 * 44 * sigmaPE b e
  have oddDiv {n : ℕ} (ob : Odd n) : 2 ∣ sigmaPE n 1 := by
    rw [Nat.odd_iff] at ob
    change 2 ∣ 1+n^1
    rw [pow_one]
    omega
  have hd : 32 ∣ sigmaPE g 1 * sigmaPE a 1 * sigmaPE p 1 * sigmaPE q 1 * sigmaPE r 1 :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (oddDiv og) (oddDiv oa)) (oddDiv op)) (oddDiv oq)) (oddDiv orr)
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rw [show 2*(modulus u e b) = S*32 by change 2*(16*S) = S*32; ring,
    Nat.mul_add, mul_one, ← eq]
  exact Nat.mul_dvd_mul_left S hd

private lemma smallThird {b e u g a p q r : ℕ}
    (hb : 59 ≤ b) (hu : 2 ≤ u) (he : 2 ≤ e)
    (hg : 59 ≤ g) (hga : g < a) (hq : p < q) (hr : q < r)
    (bound : coef u e b * (g*a*p*q*r) < 10^21) : p < 800 := by
  by_contra! h
  have h0 : coef 2 2 59 ≤ coef u e b :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))))
      ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) he))
  have h1 : 59*59*800*800*800 ≤ g*a*p*q*r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hg (hg.trans hga.le)) h)
      (le_trans h hq.le)) (le_trans h (hq.trans hr).le)
  exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul h0 h1) bound)) (by decide +kernel)

set_option maxHeartbeats 600000 in
private lemma impossible {g a p q r b u e : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 59 ≤ g) (hga : g < a) (hap : a < p) (hq : p < q) (hr : q < r)
    (rg : g % 6 = 1) (ra : a % 6 = 1) (rp : p % 6 = 1)
    (hb : 59 ≤ b) (hu : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8)
    (he : e = 2 ∨ e = 3) (hres : b % 6 = if e = 2 then 5 else 1)
    (bound : coef u e b * (g*a*p*q*r) < 10^21)
    (eq : (13 * sigmaPE 5 u * 38 * 44 * sigmaPE b e) *
      (sigmaPE g 1 * sigmaPE a 1 * sigmaPE p 1 * sigmaPE q 1 * sigmaPE r 1) =
        2 * (coef u e b * (g*a*p*q*r)) + 2) : False := by
  have h0 : 59^5 ≤ g*a*p*q*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hg (by omega)) (by omega)) (by omega)) (by omega)
  have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ h0) bound
  obtain ⟨R,hR⟩ := cert hb hu he hres h1
  have hlen := validSound hR bound (leadingDiv og oa op oq orr eq)
  have hp := smallThird hb (by omega) (by omega) hg hga hq hr bound
  have dg : g ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right g a) _) _) _
  have da : a ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left a g) _) _) _
  have dp : p ∣ g*a*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p (g*a)) _) _
  exact ruleOut (by omega) hga hap hp rg ra rp dg da dp hlen

private def rm (e : ℕ) := if e = 1 then (2 : ℕ) else 1

private lemma sigmaMod {p q : ℕ} (h : p ≡ q [MOD 3]) (e : ℕ) :
    sigmaPE p e ≡ sigmaPE q e [MOD 3] := by
  induction e with
  | zero => exact Nat.ModEq.rfl
  | succ e ih => exact ih.add (h.pow _)

/-- The remaining exponents are at most three. A nonzero divisor sum
modulo three specifies the prime's residue class modulo six. -/
private lemma modTail {b e : ℕ} (pb : b.Prime) (ob : Odd b) (hb : 59 ≤ b)
    (he : 1 ≤ e) (he' : e ≤ 3) (h : ¬ 3 ∣ sigmaPE b e) :
    sigmaPE b e % 3 = rm e ∧ b % 6 = if e = 2 then 5 else 1 := by
  have hn : ¬ 3 ∣ b := fun d =>
    (show 3 ≠ b by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) pb).mp d)
  rw [Nat.odd_iff] at ob
  have hq : b % 6 = 1 ∨ b % 6 = 5 := by
    have h₁ : (b % 6) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd b (by decide : 3 ∣ 6)]
      exact mt Nat.dvd_iff_mod_eq_zero.mpr hn
    have h₂ := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 6)).trans ob
    have h₃ := Nat.mod_lt b (by decide : 0 < 6)
    generalize b % 6 = k at h₁ h₂ h₃ ⊢
    revert h₁ h₂
    interval_cases k <;> decide
  have hm : sigmaPE b e % 3 = sigmaPE (b%6) e % 3 :=
    sigmaMod (Nat.mod_mod_of_dvd b (by decide : 3 ∣ 6)).symm e
  rw [Nat.dvd_iff_mod_eq_zero, hm] at h
  rw [hm]
  revert h
  rcases hq with hq | hq <;> rw [hq] <;> interval_cases e <;> decide

/- Of six positive exponents with sum at most eight, exactly five
must equal one to give the required residue for σ(n). -/
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
private lemma oneOut : ∀ x y z i j k : Fin 3,
    x.val+y.val+z.val+i.val+j.val+k.val ≤ 2 →
    ((((((1 * rm (x.val+1))%3 * rm (y.val+1))%3 * rm (z.val+1))%3 * rm (i.val+1))%3 * rm (j.val+1))%3 * rm (k.val+1))%3 = 2 →
    ((x.val+1 = 2 ∨ x.val+1 = 3) ∧ y.val+1 = 1 ∧ z.val+1 = 1 ∧ i.val+1 = 1 ∧ j.val+1 = 1 ∧ k.val+1 = 1) ∨
    (x.val+1 = 1 ∧ (y.val+1 = 2 ∨ y.val+1 = 3) ∧ z.val+1 = 1 ∧ i.val+1 = 1 ∧ j.val+1 = 1 ∧ k.val+1 = 1) ∨
    (x.val+1 = 1 ∧ y.val+1 = 1 ∧ (z.val+1 = 2 ∨ z.val+1 = 3) ∧ i.val+1 = 1 ∧ j.val+1 = 1 ∧ k.val+1 = 1) ∨
    (x.val+1 = 1 ∧ y.val+1 = 1 ∧ z.val+1 = 1 ∧ (i.val+1 = 2 ∨ i.val+1 = 3) ∧ j.val+1 = 1 ∧ k.val+1 = 1) ∨
    (x.val+1 = 1 ∧ y.val+1 = 1 ∧ z.val+1 = 1 ∧ i.val+1 = 1 ∧ (j.val+1 = 2 ∨ j.val+1 = 3) ∧ k.val+1 = 1) ∨
    (x.val+1 = 1 ∧ y.val+1 = 1 ∧ z.val+1 = 1 ∧ i.val+1 = 1 ∧ j.val+1 = 1 ∧ (k.val+1 = 2 ∨ k.val+1 = 3)) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma noTwo {f g a p q r u x y z i j k : ℕ}
    (of' : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hf : 59 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hs : x+y+z+i+j+k ≤ 8)
    (ht : ((((((1 * rm (x))%3 * rm (y))%3 * rm (z))%3 * rm (i))%3 * rm (j))%3 * rm (k))%3 = 2)
    (rf : f%6 = if x = 2 then 5 else 1) (rg : g%6 = if y = 2 then 5 else 1)
    (ra : a%6 = if z = 2 then 5 else 1) (rp : p%6 = if i = 2 then 5 else 1)
    (rq : q%6 = if j = 2 then 5 else 1) (rr : r%6 = if k = 2 then 5 else 1)
    (bound : value f g a p q r u 1 1 x y z i j k < 10^21)
    (eq : total f g a p q r u 1 1 x y z i j k =
      2 * value f g a p q r u 1 1 x y z i j k + 2) : False := by
  have hh := oneOut ⟨x-1,by omega⟩ ⟨y-1,by omega⟩ ⟨z-1,by omega⟩
    ⟨i-1,by omega⟩ ⟨j-1,by omega⟩ ⟨k-1,by omega⟩
  simp only [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, Nat.sub_add_cancel hz,
    Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk] at hh
  unfold total at eq
  rw [show sigmaPE 37 1 = 38 by decide, show sigmaPE 43 1 = 44 by decide] at eq
  unfold value at bound eq
  rcases hh (by omega) ht with
    ⟨h,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,h,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,h,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,h,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,h,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,h⟩
  · refine impossible og oa op oq orr (by omega) (by omega) (by omega) (by omega) (by omega)
      rg ra rp (by omega) hu h rf ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring
  · refine impossible of' oa op oq orr (by omega) (by omega) (by omega) (by omega) (by omega)
      rf ra rp (by omega) hu h rg ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring
  · refine impossible of' og op oq orr (by omega) (by omega) (by omega) (by omega) (by omega)
      rf rg rp (by omega) hu h ra ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring
  · refine impossible of' og oa oq orr (by omega) (by omega) (by omega) (by omega) (by omega)
      rf rg ra (by omega) hu h rp ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring
  · refine impossible of' og oa op orr (by omega) (by omega) (by omega) (by omega) (by omega)
      rf rg ra (by omega) hu h rq ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring
  · refine impossible of' og oa op oq (by omega) (by omega) (by omega) (by omega) (by omega)
      rf rg ra (by omega) hu h rr ?_ ?_
    · unfold coef
      convert bound using 1
      ring
    · unfold coef
      convert eq using 1 <;> ring

set_option maxHeartbeats 1000000 in
private lemma exclude {f g a p q r u v w x y z i j k : ℕ}
    (pf : f.Prime) (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (of' : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hf : 59 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hu' : u ≤ 8) (hv : 1 ≤ v) (hv' : v ≤ 3) (hw : 1 ≤ w) (hw' : w ≤ 3)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value f g a p q r u v w x y z i j k < 10^21)
    (hd : 225 ∣ value f g a p q r u v w x y z i j k) :
    total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k ≠ 2 ∧
    total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k ≠ 22 := by
  by_contra hbad
  have n3 : ¬ 3 ∣ total f g a p q r u v w x y z i j k := by omega
  have n5 : ¬ 5 ∣ total f g a p q r u v w x y z i j k := by omega
  simp only [total, (show Nat.Prime 3 by decide).dvd_mul, not_or] at n3
  simp only [total, (show Nat.Prime 5 by decide).dvd_mul, not_or] at n5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, nu⟩, nv⟩, nw⟩, nf⟩, ng⟩, na⟩, np⟩, nq⟩, nr⟩ := n3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, nv'⟩, nw'⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := n5
  have ue : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8 := by
    interval_cases u <;> first | decide | exact (nu (by decide)).elim
  have v1 : v = 1 := by
    interval_cases v <;> first | rfl | exact (nv (by decide)).elim | exact (nv' (by decide)).elim
  have w1 : w = 1 := by
    interval_cases w <;> first | rfl | exact (nw (by decide)).elim | exact (nw' (by decide)).elim
  subst v w
  have hd11 : 11 ∣ total f g a p q r u 1 1 x y z i j k :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (by decide) _) _) _) _) _) _) _
  have h11 : Nat.Prime 11 := by decide
  have hn : ¬ 11 ∣ value f g a p q r u 1 1 x y z i j k := by
    have hc : ¬ 11 ∣ 9 * 5^u * 37^1 * 43^1 := by
      rcases ue with rfl | rfl | rfl | rfl <;> decide
    exact ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11
      (ndvd_mul2 h11 (ndvd_mul2 h11 hc (ndvd_pow h11 pf (by omega)))
        (ndvd_pow h11 pg (by omega))) (ndvd_pow h11 pa (by omega)))
      (ndvd_pow h11 pp (by omega))) (ndvd_pow h11 pq (by omega))) (ndvd_pow h11 pr (by omega))
  have eq : total f g a p q r u 1 1 x y z i j k =
      2*value f g a p q r u 1 1 x y z i j k+2 := by omega
  have ht : total f g a p q r u 1 1 x y z i j k % 3 = 2 := by omega
  have hs : x+y+z+i+j+k ≤ 8 := by
    by_contra! h
    have hm : 225*37*43*59^9 ≤ value f g a p q r u 1 1 x y z i j k := calc
      _ ≤ 225*37*43*59^(x+y+z+i+j+k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      _ = 225*37*43*59^x*59^y*59^z*59^i*59^j*59^k := by ring
      _ ≤ _ := by
        have h0 : 225*37*43 ≤ 9 * 5^u * 37^1 * 43^1 := by
          rcases ue with rfl | rfl | rfl | rfl <;> decide
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h0 (Nat.pow_le_pow_left hf _))
            (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)
    exact (not_le_of_gt (lt_of_le_of_lt hm bound)) (by decide)
  let b := 13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 43 1
  have hb : b % 3 = 1 := by rcases ue with rfl | rfl | rfl | rfl <;> unfold b <;> decide
  obtain ⟨mf,rf⟩ := modTail pf of' hf hx (by omega) nf
  obtain ⟨mg,rg⟩ := modTail pg og (by omega) hy (by omega) ng
  obtain ⟨ma,ra⟩ := modTail pa oa (by omega) hz (by omega) na
  obtain ⟨mp,rp⟩ := modTail pp op (by omega) hi (by omega) np
  obtain ⟨mq,rq⟩ := modTail pq oq (by omega) hj (by omega) nq
  obtain ⟨mr,rr⟩ := modTail pr orr (by omega) hk (by omega) nr
  change b * sigmaPE f x * sigmaPE g y * sigmaPE a z *
    sigmaPE p i * sigmaPE q j * sigmaPE r k % 3 = 2 at ht
  rw [Nat.mul_mod, Nat.mul_mod (b * sigmaPE f x * sigmaPE g y * sigmaPE a z * sigmaPE p i),
    Nat.mul_mod (b * sigmaPE f x * sigmaPE g y * sigmaPE a z), Nat.mul_mod (b * sigmaPE f x * sigmaPE g y),
    Nat.mul_mod (b * sigmaPE f x), Nat.mul_mod b, hb, mf, mg, ma, mp, mq, mr] at ht
  exact noTwo of' og oa op oq orr hf hg ha hp hq hr ue hx hy hz hi hj hk hs ht
    rf rg ra rp rq rr bound eq


set_option maxHeartbeats 600000 in
theorem notWeird {f g a p q r u v w x y z i j k : ℕ}
    (px : f.Prime) (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (of' : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hff : 59 ≤ f) (hfg : f+2 ≤ g) (hga : g+2 ≤ a)
    (ha : 63 ≤ a) (hp : 63 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value f g a p q r u v w x y z i j k < 10^21)
    (weird : (value f g a p q r u v w x y z i j k).Weird) : False := by
  have hg : 61 ≤ g := by omega
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 37 := by decide
  have pw : Nat.Prime 43 := by decide
  have hnv : ¬ 37 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 43 ∣ 9 * 5^u * 37^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have base {b : ℕ} (pb : b.Prime) (hb : 59 ≤ b) : ¬ b ∣ 9 * 5^u * 37^v * 43^w := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))
  have hnx := base px (by omega)
  have hbase {b : ℕ} (pb : b.Prime) (hb : f < b) : ¬ b ∣ 9 * 5^u * 37^v * 43^w * f^x :=
    ndvd_mul2 pb (base pb (by omega)) (ndvd_pow pb px (by omega))
  have hny := hbase py (by omega)
  have hna : ¬ a ∣ 9 * 5^u * 37^v * 43^w * f^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 63 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 37^v * 43^w * f^x * g^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value f g a p q r u v w x y z i j k
  let t := total f g a p q r u v w x y z i j k
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
  have hfo := px.pos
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
    sizes (by omega) hfg hg hga ha hp hap hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hs4 : 4 ∣ t := totalDiv of' og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (37 : ℕ) by decide).pow).mul (show Odd (43 : ℕ) by decide).pow).mul
          of'.pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex : t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
        exact exclude px py pa pp pq pr of' og oa op oq orr hff hfg hga hap hq hr
          hu umax hv vmax hw wmax hx hy hz hi hj hk bound hd
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hf := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hf j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess (by omega) hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird3743


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ |
    ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hf, -, pf, of', hx', ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi,
    ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩⟩ := hy
  have h59 : 59 ≤ f := by
    by_contra! h
    have : ¬ f.Prime := by interval_cases f <;> decide
    exact this pf
  suffices h : ∀ N : ℕ, N = OddWeird3743.value f g a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird3743.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird3743.notWeird pf pg pa pp pq pr of' og oa op oq orr h59 hg ha
    (by omega) (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
