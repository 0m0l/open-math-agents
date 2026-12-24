import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
# Odd weird numbers with the prefix 3² · 5ᵘ · 41ʷ · 43ᵛ · 47ˣ

Credit: @sturdy4days. This is a special case of Wenjie Fang’s Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Both conjuncts of @AndrewRegnier’s reduction #262546 follow from a
single assertion for five further primes starting at 71. This also
covers all cases in the splits #270177, #279688 and #279690.

At least one exponent in each of two disjoint triples must be one by
the size bound. Thus σ(n) − 2n is 2 modulo 4. Below 40, the divisors of
225 pay all such excesses except 2 and 22. If 41 or 47 has exponent one,
or if u = 3, then 3 divides σ(n) and neither gap is possible. Otherwise
both 41 and 47 are squared. The size bound forces u = 2, v = 1 and
all five tail exponents to be one. Now σ(n) is 0 or 1 modulo 3, and
an excess of 22 would force 11 to divide n since σ(43) = 44.

For larger excesses, start with a subset-sum interval for the proper
divisors of 9 · 5ᵘ · 43ᵛ and extend it through the seven remaining prime
powers. Taking the complementary divisors gives a sum of n.

This argument adapts @sturdy4days’ cases at
https://lefttosolve.com/r/96564 and https://lefttosolve.com/r/96588,
building on receipts 96450 and 96288 and @tic-top’s 311 case.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace TailAfterFortySeven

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

private def core (u v : ℕ) := 9 * 5^u * 43^v

private def candidate (u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,9].map fun d => d * 5^i * 43^j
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
  9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k

private def total (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 43 v * sigmaPE 41 w * sigmaPE 47 x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {g a p q r u v w x y z i j k : ℕ}
    (hg : 71 ≤ g) (hga : g+2 ≤ a)
    (ha : 71 ≤ a) (hp : 71 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (41+1) ≤ 9 * 5^u * 43^v ∧ 80 * (47+1) ≤ 9 * 5^u * 43^v * 41^w ∧
    80 * (g+1) ≤ 9 * 5^u * 43^v * 41^w * 47^x ∧
    80 * (a+1) ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j := by
  unfold value at bound
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 43 ≤ 9 * 5^u * 43^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 43 * 41 ≤ 9 * 5^u * 43^v * 41^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 43 * 41 * 47 ≤ 9 * 5^u * 43^v * 41^w * 47^x :=
    Nat.mul_le_mul he (grows (by decide) hx)
  have hA : 1300000000 ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y := calc
    _ ≤ 225 * 43 * 41 * 47 * 71 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hB : 1300000000 * 71 ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1300000000 * 71 * 71 ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1300000000 * 71 * 71 * 71 ≤
      9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 43^v * 41^w * 47^x * g^y * 71 * 71 * 71 * 71 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 43^v * 41 * 47 * 71 * 71 * 71 * 71 * 71 < 10^21 := by
    have h₀ : 9 * 5^u * 43^v * 41 * 47 * 71 ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hw))
        (grows (by decide) hx)) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 9 * 5^9 * 43 ≤ 9 * 5^u * 43^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (grows (by decide) hv)
    omega
  · by_contra! h
    have h1 : 9 * 5^2 * 43^4 ≤ 9 * 5^u * 43^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))
      (Nat.pow_le_pow_right (by decide) h)
    omega
  · by_contra! h
    have h1 : 225 * 43 * 41^2 * 47^2 * 71^2 ≤ 9 * 5^u * 43^v * 41^w * 47^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide)
        (by omega))) ((Nat.pow_le_pow_left hg _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 71 ≤ m) (hh : 2 ≤ e) : 71^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 1300000000 * 71 * 71^2 * 71^2 * 71^2 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 225 * 43 * 41 * 47 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1300000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1300000000 * 71 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1300000000 * 71 * 71 * 1000000 * 1000000 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1300000000 * 71 * 71 * 71 * 10000000 ≤
        9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {g a p q r : ℕ} (hg : 71 ≤ g) (ha : 71 ≤ a) (hp : 71 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k) ≤
      value g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 43) (by decide) v)) (hb (m := 41) (by decide) w))
      (hb (m := 47) (by decide) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40^8 * total g a p q r u v w x y z i j k ≤
      13 * 5 * 41^8 * value g a p q r u v w x y z i j k := by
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
  have hd : 2 ∣ sigmaPE 41 w * sigmaPE 47 x * sigmaPE g y := by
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
      (13 * sigmaPE 5 u * sigmaPE 43 v * sigmaPE a z) *
      ((sigmaPE 41 w * sigmaPE 47 x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/-- If both 41 and 47 occur to exponent at least two, the lower bound on
the product has room only for a possible extra factor 5. -/
private lemma narrow {gg aa p q r u v w x y z i j k : ℕ}
    (hg : 71 ≤ gg) (ha : 71 ≤ aa)
    (hp : 71 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 2 ≤ w) (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value gg aa p q r u v w x y z i j k < 10^21) :
    u ≤ 3 ∧ v = 1 ∧ w = 2 ∧ x = 2 ∧ y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have low {a b c d e f g l m : ℕ} (a' : a ≤ u) (b' : b ≤ v) (c' : c ≤ w) (d' : d ≤ x)
      (e' : e ≤ y) (f' : f ≤ z) (g' : g ≤ i) (l' : l ≤ j) (m' : m ≤ k) :
      9 * 5^a * 43^b * 41^c * 47^d * 71^e * 71^f * 71^g * 71^l * 71^m < 10^21 := by
    have sq {o t s : ℕ} (ho : 71 ≤ o) (hs : s ≤ t) : 71^s ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hs)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a'))
        (Nat.pow_le_pow_right (by decide) b')) (Nat.pow_le_pow_right (by decide) c'))
        (Nat.pow_le_pow_right (by decide) d')) (sq hg e'))
        (sq ha f')) (sq hp g')) (sq (by omega) l')) (sq (by omega) m')) bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hw hx hy hz hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu (show 2 ≤ v by omega) hw hx hy hz hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv (show 3 ≤ w by omega) hx hy hz hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw (show 3 ≤ x by omega) hy hz hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw hx (show 2 ≤ y by omega) hz hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw hx hy (show 2 ≤ z by omega) hi hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw hx hy hz (show 2 ≤ i by omega) hj hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw hx hy hz hi (show 2 ≤ j by omega) hk)) (by decide)
  · by_contra h
    exact (not_le_of_gt (low hu hv hw hx hy hz hi hj (show 2 ≤ k by omega))) (by decide)

private lemma modThree {g a p q r : ℕ}
    (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hg : 71 ≤ g) (ha : 71 ≤ a) (hp : 71 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) :
    total g a p q r 2 1 2 2 1 1 1 1 1 % 3 ≠ 2 := by
  have res {b : ℕ} (pb : b.Prime) (hb : 71 ≤ b) :
      sigmaPE b 1 % 3 = 0 ∨ sigmaPE b 1 % 3 = 2 := by
    have hn : ¬ 3 ∣ b := fun h =>
      (show 3 ≠ b by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) pb).mp h)
    change (1 + b^1) % 3 = 0 ∨ (1 + b^1) % 3 = 2
    rw [pow_one]
    omega
  have step {b c d : ℕ} (hb : b % 3 = 0 ∨ b % 3 = d) (hc : c % 3 = 0 ∨ c % 3 = 2) :
      (b*c) % 3 = 0 ∨ (b*c) % 3 = (d*2) % 3 := by
    rw [Nat.mul_mod]
    rcases hb with h | h <;> rcases hc with k | k <;> simp [h,k]
  let b := 13 * sigmaPE 5 2 * sigmaPE 43 1 * sigmaPE 41 2 * sigmaPE 47 2
  have h0 : b % 3 = 0 ∨ b % 3 = 2 := by unfold b; decide
  have h1 := step h0 (res pg hg)
  have h2 := step h1 (res pa ha)
  have h3 := step h2 (res pp hp)
  have h4 := step h3 (res pq (by omega))
  have h5 := step h4 (res pr (by omega))
  let m := total g a p q r 2 1 2 2 1 1 1 1 1
  change m % 3 = 0 ∨ m % 3 = 1 at h5
  change m % 3 ≠ 2
  omega

private lemma exclude {g a p q r u v w x y z i j k : ℕ}
    (pg : g.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hg : 71 ≤ g) (ha : 71 ≤ a) (hp : 71 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (hd3 : 3 ∣ value g a p q r u v w x y z i j k)
    (hab : 2 * value g a p q r u v w x y z i j k < total g a p q r u v w x y z i j k) :
    total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k ≠ 2 ∧
    total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k ≠ 22 := by
  by_cases h : w = 1 ∨ x = 1 ∨ u = 3
  · have hd : 3 ∣ 13 * sigmaPE 5 u * sigmaPE 43 v * sigmaPE 41 w * sigmaPE 47 x := by
      rcases h with rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
      · exact dvd_mul_of_dvd_right (by decide) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    have hs : 3 ∣ total g a p q r u v w x y z i j k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _
    omega
  obtain ⟨hu', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    narrow hg ha hp hq hr hu hv (by omega) (by omega) hy hz hi hj hk bound
  have hu2 : u = 2 := by omega
  subst u
  have hs := modThree pg pa pp pq pr hg ha hp hq hr
  have hd : 11 ∣ total g a p q r 2 1 2 2 1 1 1 1 1 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have h11 : Nat.Prime 11 := by decide
  have hn : ¬ 11 ∣ value g a p q r 2 1 2 2 1 1 1 1 1 :=
    ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11
      (by decide) (ndvd_pow h11 pg (by omega))) (ndvd_pow h11 pa (by omega)))
      (ndvd_pow h11 pp (by omega))) (ndvd_pow h11 pq (by omega))) (ndvd_pow h11 pr (by omega))
  omega

set_option maxHeartbeats 600000 in
theorem notWeird {g a p q r u v w x y z i j k : ℕ}
    (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 71 ≤ g) (hga : g+2 ≤ a) (ha : 71 ≤ a) (hp : 71 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (weird : (value g a p q r u v w x y z i j k).Weird) : False := by
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 43 := by decide
  have pw : Nat.Prime 41 := by decide
  have px : Nat.Prime 47 := by decide
  have hnv : ¬ 43 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 41 ∣ 9 * 5^u * 43^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have hnx : ¬ 47 ∣ 9 * 5^u * 43^v * 41^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by decide)
      (ndvd_pow px pu (by decide))) (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 71 ≤ b) : ¬ b ∣ 9 * 5^u * 43^v * 41^w * 47^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py hg
  have hna : ¬ a ∣ 9 * 5^u * 43^v * 41^w * 47^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 71 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 43^v * 41^w * 47^x * g^y * a^z * p^i * q^j :=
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
  obtain ⟨umax, vmax, h1, h2, cw, cx, cy, ca, cp, cq, cr⟩ :=
    sizes hg hga ha hp hap hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (43 : ℕ) by decide).pow).mul (show Odd (41 : ℕ) by decide).pow).mul
          (show Odd (47 : ℕ) by decide).pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex : t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
        exact exclude py pa pp pq pr hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound hd3 hab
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

end TailAfterFortySeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨m,v⟩, _ |
      ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hv⟩,
      ⟨-, rfl, hx'⟩, ⟨-, rfl, hy'⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ |
      ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi,
      ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = TailAfterFortySeven.value 71 a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TailAfterFortySeven.value, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact TailAfterFortySeven.notWeird (by decide) pa pp pq pr (by decide) oa op oq orr
      (by decide) ha (by omega) (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
  · intro xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨m,v⟩, _ |
      ⟨⟨f,x⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hx'⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ |
      ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi,
      ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = TailAfterFortySeven.value g a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [TailAfterFortySeven.value, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact TailAfterFortySeven.notWeird pg pa pp pq pr og oa op oq orr
      (by omega) ha (by omega) (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
