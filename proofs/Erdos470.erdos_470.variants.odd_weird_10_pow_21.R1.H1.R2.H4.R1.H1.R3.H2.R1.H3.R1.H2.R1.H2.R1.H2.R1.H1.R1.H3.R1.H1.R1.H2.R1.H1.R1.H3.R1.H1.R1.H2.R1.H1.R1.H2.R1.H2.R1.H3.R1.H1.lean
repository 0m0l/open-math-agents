import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Odd weird numbers divisible by 3² · 5² · 37 · 43 · 53 · 67 and four larger primes

Credit: @sturdy4days. This verifies a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906). Thanks to @AndrewRegnier for the
reduction of this case in PR 279447. The same modular bound works
across its four branches.

Two primes have exponent one, so the excess σ(n) − 2n is 2 modulo 4.
Divisors of 225 represent every such amount below 40 except 2 and 22.
Either gap requires 3 ∤ σ(n). The size bound and the prime power
divisor sums then force the first six factors to have product
A = 9 · 5^u · 37 · 43 · 53² · 67 with u equal to 2 or 4.

Write n = A P and m = σ(A)/2. A gap 2d implies A P ≡ −d modulo m.
In all four combinations of u and d the least nonnegative solution
already gives A P ≥ 10²¹. The proof checks this with integer bounds
on the quotient after multiplication by the modular inverse.

For larger excesses the proper divisors of 9 · 5^u · 37^v cover an
interval of subset sums that extends on adjoining each prime power.
Taking complements gives a pseudoperfect sum. This part adapts
@sturdy4days' receipts 96389 and 96288, including the divisor sum
and complement arguments based on @tic-top's 311 case.
-/

namespace OddWeird37x43x53x67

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

private def value (a p q r u v w x y z i j k : ℕ) : ℕ :=
  9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k

private def total (a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE 43 w * sigmaPE 53 x * sigmaPE 67 y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {a p q r u v w x y z i j k : ℕ}
    (ha : 67 ≤ a) (hp : 73 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (43+1) ≤ 9 * 5^u * 37^v ∧ 80 * (53+1) ≤ 9 * 5^u * 37^v * 43^w ∧
    80 * (67+1) ≤ 9 * 5^u * 37^v * 43^w * 53^x ∧
    80 * (a+1) ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y ∧
    80 * (p+1) ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j := by
  unfold value at bound
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 37 ≤ 9 * 5^u * 37^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 37 * 43 ≤ 9 * 5^u * 37^v * 43^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 37 * 43 * 53 ≤ 9 * 5^u * 37^v * 43^w * 53^x :=
    Nat.mul_le_mul he (grows (by decide) hx)
  have hA : 1200000000 ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y := calc
    _ ≤ 225 * 37 * 43 * 53 * 67 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (grows (by decide) hy)
  have hB : 1200000000 * 67 ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1200000000 * 67 * 73 ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1200000000 * 67 * 73 * 73 ≤
      9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 37^v * 43^w * 53^x * 67^y * 67 * 73 * 73 * 73 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 37^v * 43 * 53 * 67 * 67 * 73 * 73 * 73 < 10^21 := by
    have h₀ : 9 * 5^u * 37^v * 43 * 53 * 67 ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hw))
        (grows (by decide) hx)) (grows (by decide) hy)
    omega
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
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
    have h1 : 225 * 37 * 43^2 * 53^2 * 67^2 ≤ 9 * 5^u * 37^v * 43^w * 53^x * 67^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide)
        (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 73 ≤ m) (hh : 2 ≤ e) : 73^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 1200000000 * 67 * 73^2 * 73^2 * 73^2 ≤
        9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 1200000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 67 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 67 * 73 * 1000000 * 1000000 ≤
        9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1200000000 * 67 * 73 * 73 * 10000000 ≤
        9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {a p q r : ℕ} (ha : 67 ≤ a) (hp : 73 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total a p q r u v w x y z i j k - 2 * value a p q r u v w x y z i j k) ≤
      value a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 37 ≤ m) := sigma_bound (b := 36) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 37) (by decide) v)) (hb (m := 43) (by decide) w))
      (hb (m := 53) (by decide) x)) (hb (m := 67) (by decide) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 36^8 * total a p q r u v w x y z i j k ≤
      13 * 5 * 37^8 * value a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {a p q r u v w x y z i j k : ℕ}
    (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (g : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total a p q r u v w x y z i j k := by
  have hd : 2 ∣ sigmaPE 43 w * sigmaPE 53 x * sigmaPE 67 y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    · exact dvd_mul_of_dvd_right (by decide) _
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases g with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE a z) *
      ((sigmaPE 43 w * sigmaPE 53 x * sigmaPE 67 y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/-- With m W = A P + d and k A = 1 + l m, the integer k W − l P
would lie strictly between f and f + 1. -/
private lemma quotientGap {A m k l d f b P W : ℕ}
    (hk : k*A = 1 + l*m) (hl : m*f < k*d) (hu : b+k*d < m*(f+1))
    (hp : P ≤ b) (hd : 0 < d) : 2*m*W - 2*(A*P) ≠ 2*d := by
  intro h
  rw [mul_assoc] at h
  have he : m*W = A*P + d := by omega
  have hw : m*(k*W) = m*(l*P) + P + k*d := by
    calc
      _ = k*(m*W) := by ring
      _ = k*(A*P+d) := by rw [he]
      _ = (k*A)*P+k*d := by ring
      _ = _ := by rw [hk]; ring
  clear h he hk
  by_cases hsmall : k*W ≤ l*P + f
  · have hle := Nat.mul_le_mul_left m hsmall
    rw [Nat.mul_add] at hle
    omega
  · have hge := Nat.mul_le_mul_left m (show l*P+(f+1) ≤ k*W by omega)
    rw [Nat.mul_add] at hge
    omega

/-- For either possible prefix A, write n = A P and σ(n) = 2 m W.
An excess 2d gives m W = A P + d. The inverse k of A modulo m
satisfies k A = 1 + l m. Thus k W − l P = (P + k d)/m. The size
bound confines this quotient strictly between consecutive integers. -/
private lemma inverseBound {u P W : ℕ} (hu : u = 2 ∨ u = 4)
    (bound : 9 * 5^u * 37 * 43 * 53^2 * 67 * P < 10^21) :
    let n := 9 * 5^u * 37 * 43 * 53^2 * 67 * P
    let t := 13 * sigmaPE 5 u * sigmaPE 37 1 * sigmaPE 43 1 *
      sigmaPE 53 2 * sigmaPE 67 1 * W
    t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
  rcases hu with rfl | rfl
  · change 67371968925 * P < 10^21 at bound
    have hp : P ≤ 14842968313 := by omega
    constructor
    · exact quotientGap (A := 67371968925) (m := 65590597072) (W := W)
        (k := 40156908117) (l := 41247527642) (d := 1) (f := 0)
        (by decide) (by decide) (by decide) hp (by decide)
    · exact quotientGap (A := 67371968925) (m := 65590597072) (W := W)
        (k := 40156908117) (l := 41247527642) (d := 11) (f := 6)
        (by decide) (by decide) (by decide) hp (by decide)
  · change 1684299223125 * P < 10^21 at bound
    have hp : P ≤ 593718732 := by omega
    constructor
    · exact quotientGap (A := 1684299223125) (m := 1652459881072) (W := W)
        (k := 302815224685) (l := 308649821717) (d := 1) (f := 0)
        (by decide) (by decide) (by decide) hp (by decide)
    · exact quotientGap (A := 1684299223125) (m := 1652459881072) (W := W)
        (k := 302815224685) (l := 308649821717) (d := 11) (f := 2)
        (by decide) (by decide) (by decide) hp (by decide)

/-- With at least two factors of 53, the size bound gives small
upper bounds on the exponents of the first six primes. -/
private lemma caps {a p q r u v w x y z i j k : ℕ}
    (ha : 71 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value a p q r u v w x y z i j k < 10^21) :
    u ≤ 5 ∧ v ≤ 2 ∧ w ≤ 2 ∧ x ≤ 3 ∧ y ≤ 2 := by
  have hl {b e : ℕ} (hb : 71 ≤ b) (he : 1 ≤ e) : 71 ≤ b^e :=
    hb.trans (grows (by omega) he)
  have low {U V W X Y : ℕ} (hu' : U ≤ u) (hv' : V ≤ v) (hw' : W ≤ w)
      (hx' : X ≤ x) (hy' : Y ≤ y) :
      9 * 5^U * 37^V * 43^W * 53^X * 67^Y * 71 * 71 * 71 * 71 < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hu'))
        (Nat.pow_le_pow_right (by decide) hv')) (Nat.pow_le_pow_right (by decide) hw'))
        (Nat.pow_le_pow_right (by decide) hx')) (Nat.pow_le_pow_right (by decide) hy'))
        (hl ha hz)) (hl (by omega) hi)) (hl (by omega) hj)) (hl (by omega) hk)) bound
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hw hx hy)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu h hw hx hy)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hx hy)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw h hy)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx h)) (by decide)

private lemma excluded {a p q r u v w x y z i j k : ℕ}
    (ha : 71 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value a p q r u v w x y z i j k < 10^21)
    (hd3 : 3 ∣ value a p q r u v w x y z i j k) :
    let n := value a p q r u v w x y z i j k
    let t := total a p q r u v w x y z i j k
    t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
  intro n t
  by_cases h3 : 3 ∣ (13 * sigmaPE 5 u * sigmaPE 37 v * sigmaPE 43 w *
      sigmaPE 53 x * sigmaPE 67 y)
  · have hs : 3 ∣ t :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        h3 _) _) _) _
    have hd := Nat.dvd_sub hs (dvd_mul_of_dvd_right hd3 2)
    exact ⟨fun e => (by decide : ¬ 3 ∣ 2) (e ▸ hd), fun e => (by decide : ¬ 3 ∣ 22) (e ▸ hd)⟩
  have hx2 : 2 ≤ x := by
    by_contra! h
    apply h3
    have h53 : 3 ∣ sigmaPE 53 x := by rw [show x = 1 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h53 _) _
  obtain ⟨hu5, hv2, hw2, hx3, hy2⟩ := caps ha hap hq hr hu hv hw hx2 hy hz hi hj hk bound
  have hv1 : v = 1 := by
    by_contra h
    apply h3
    have h37 : 3 ∣ sigmaPE 37 v := by rw [show v = 2 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h37 _) _) _) _
  have hw1 : w = 1 := by
    by_contra h
    apply h3
    have h43 : 3 ∣ sigmaPE 43 w := by rw [show w = 2 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h43 _) _) _
  have hxe : x = 2 := by
    by_contra h
    apply h3
    have h53 : 3 ∣ sigmaPE 53 x := by rw [show x = 3 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h53 _) _
  have hy1 : y = 1 := by
    by_contra h
    apply h3
    have h67 : 3 ∣ sigmaPE 67 y := by rw [show y = 2 by omega]; decide
    exact dvd_mul_of_dvd_right h67 _
  have hue : u = 2 ∨ u = 4 := by
    by_contra! h
    apply h3
    have h5 : 3 ∣ 13 * sigmaPE 5 u := by
      rcases (show u = 3 ∨ u = 5 by omega) with rfl | rfl <;> decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h5 _) _) _) _
  subst v w x y
  let P := a^z * p^i * q^j * r^k
  let W := sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k
  have hbound : 9 * 5^u * 37 * 43 * 53^2 * 67 * P < 10^21 := by
    simpa only [P, value, pow_one, mul_assoc] using bound
  simpa only [n, t, value, total, P, W, pow_one, mul_assoc] using
    inverseBound (W := W) hue hbound

set_option maxHeartbeats 600000 in
theorem notWeird {a p q r u v w x y z i j k : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (ha : 71 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value a p q r u v w x y z i j k < 10^21)
    (weird : (value a p q r u v w x y z i j k).Weird) : False := by
  have hp : 73 ≤ p := by omega
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 37 := by decide
  have pw : Nat.Prime 43 := by decide
  have px : Nat.Prime 53 := by decide
  have py : Nat.Prime 67 := by decide
  have hnv : ¬ 37 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 43 ∣ 9 * 5^u * 37^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have hnx : ¬ 53 ∣ 9 * 5^u * 37^v * 43^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by decide)
      (ndvd_pow px pu (by decide))) (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 67 ≤ b) : ¬ b ∣ 9 * 5^u * 37^v * 43^w * 53^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hna : ¬ a ∣ 9 * 5^u * 37^v * 43^w * 53^x * 67^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 73 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 37^v * 43^w * 53^x * 67^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value a p q r u v w x y z i j k
  let t := total a p q r u v w x y z i j k
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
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
    sizes (by omega) hp hap hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (37 : ℕ) by decide).pow).mul (show Odd (43 : ℕ) by decide).pow).mul
          (show Odd (53 : ℕ) by decide).pow).mul (show Odd (67 : ℕ) by decide).pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex := excluded ha hap hq hr hu hv hw hx hy hz hi hj hk bound hd3
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hf := extend (by positivity) pp hnp cp he i
      have hg := extend (by positivity) pq hnq cq hf j
      exact extend (by positivity) pr hnr cr hg k (t-2*n) (by omega)
        (excess (by omega) hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird37x43x53x67

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨g,w⟩, _ |
    ⟨⟨f,x⟩, _ | ⟨⟨m,y⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩,
    ⟨-, rfl, hx'⟩, ⟨-, rfl, hy'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi, ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩ := hy
  have ha71 : 71 ≤ a := by
    have hn : a ≠ 69 := by rintro rfl; exact (by decide : ¬ Nat.Prime 69) pa
    rw [Nat.odd_iff] at oa
    omega
  suffices h : ∀ N : ℕ, N = OddWeird37x43x53x67.value a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird37x43x53x67.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird37x43x53x67.notWeird pa pp pq pr oa op oq orr ha71
    hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
