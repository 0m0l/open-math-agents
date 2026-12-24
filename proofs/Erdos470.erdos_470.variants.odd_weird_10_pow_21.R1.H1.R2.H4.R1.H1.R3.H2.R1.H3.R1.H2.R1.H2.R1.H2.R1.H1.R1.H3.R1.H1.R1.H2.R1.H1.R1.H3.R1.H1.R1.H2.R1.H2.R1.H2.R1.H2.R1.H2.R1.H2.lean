import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd weird numbers divisible by 3² · 5² · 41 · 47

Credit: @sturdy4days. This is a special case of Wenjie Fang’s Theorem 1.1
(https://arxiv.org/abs/2207.12906).

The six remaining primes start at 63. This proves the second case
in @AndrewRegnier’s #270142 directly and covers the three parts of
#279758. The neighboring first case is the subject of #291546 by
@para1lel.

Two exponents are one by the size bound, so D = σ(n) − 2n is 2 modulo 4.
The divisors of 225 pay all such amounts below 40 except 2 and 22.
For larger excesses, extend a subset-sum interval for 9 · 5ᵘ · 41ᵛ
through the remaining prime powers. Complementing among the proper
divisors gives a sum of n.

For either exception, 3 does not divide σ(n). The exponents of 41 and
47 are at most three, and an odd exponent for either would make σ(n)
divisible by three. Thus both are squared, and the size bound then
leaves only 5² or 5³ and six linear factors. The factor 5³ would
again give 3 ∣ σ(n).

Write A = 225 · 41² · 47² and P = n/A. For d = D/2 we have
σ(A)σ(P) = 2AP+2d and 64 ∣ σ(P), so AP ≡ −d modulo 32σ(A).
There are at most 24 progression indices for each d. The least
prime f dividing P is below 110. Check f ∣ P and 32(f+1) ∣ σ(P)
to rule out all 48 indices.

The interval and complement arguments adapt @sturdy4days’ receipts
96564, 96588, 96450 and 96288 and @tic-top’s 311 case. The modular
argument builds on our cases with prefix 3³ · 7 · 13.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SixAfterFortyOneFortySeven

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

private def core (u v : ℕ) := 9 * 5^u * 41^v

private def candidate (u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,9].map fun d => d * 5^i * 41^j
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
  9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k

private def total (f g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 47 w * sigmaPE f x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma low {f g a p q r u v w x y z i j k : ℕ}
    (hf : 63 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (bound : value f g a p q r u v w x y z i j k < 10^21)
    {A B C D E F G H I : ℕ} (hu : A ≤ u) (hv : B ≤ v) (hw : C ≤ w)
    (hx : D ≤ x) (hy : E ≤ y) (hz : F ≤ z) (hi : G ≤ i) (hj : H ≤ j) (hk : I ≤ k) :
    9 * 5^A * 41^B * 47^C * 63^D * 65^E * 67^F * 69^G * 71^H * 73^I < 10^21 := by
  have sq {o t s m : ℕ} (ho : m ≤ o) (hm : 0 < m) (hs : s ≤ t) : m^s ≤ o^t :=
    (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hs)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))
      (Nat.pow_le_pow_right (by decide) hv)) (Nat.pow_le_pow_right (by decide) hw))
      (sq hf (by decide) hx)) (sq (m := 65) (by omega) (by decide) hy))
    (sq (m := 67) (by omega) (by decide) hz)) (sq (m := 69) (by omega) (by decide) hi))
    (sq (m := 71) (by omega) (by decide) hj)) (sq (m := 73) (by omega) (by decide) hk)) bound

set_option maxHeartbeats 650000 in
private lemma sizes {f g a p q r u v w x y z i j k : ℕ}
    (hf : 63 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value f g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ w ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (47+1) ≤ 9 * 5^u * 41^v ∧
    80 * (f+1) ≤ 9 * 5^u * 41^v * 47^w ∧
    80 * (g+1) ≤ 9 * 5^u * 41^v * 47^w * f^x ∧
    80 * (a+1) ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j := by
  have cut := @low f g a p q r u v w x y z i j k hf hg ha hp hq hr bound
  unfold value at bound
  have hf' : f ≤ f^x := grows (by omega) hx
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 41 ≤ 9 * 5^u * 41^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 41 * 47 ≤ 9 * 5^u * 41^v * 47^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hs : 225 * 41 * 47 * 53 ≤ 9 * 5^u * 41^v * 47^w * f^x :=
    Nat.mul_le_mul he (by omega)
  have hA : 1100000000 ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y := calc
    _ ≤ 225 * 41 * 47 * 53 * 53 := by decide
    _ ≤ _ := Nat.mul_le_mul hs (by omega)
  have hB : 1100000000 * 53 ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1100000000 * 53 * 53 ≤ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1100000000 * 53 * 53 * 53 ≤
      9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (cut h hv hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu h hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv h hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv (show 2 ≤ w by omega) (show 2 ≤ x by omega)
      (show 2 ≤ y by omega) hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv hw hx hy hz (show 2 ≤ i by omega)
      (show 2 ≤ j by omega) (show 2 ≤ k by omega))) (by decide)
  · by_contra! h
    have h1 : 225 * 41 * 47 * 1000 * 1000 * 1000 * 1000 * 1000 * 1000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul he (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 225 * 41 * 47 * 53 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hs (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 53 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 53 * 53 * 10000000 ≤
        9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {f g a p q r : ℕ} (hf : 53 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k) ≤
      value f g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 41) (by decide) v)) (hb (m := 47) (by decide) w))
      (hb (m := f) (by omega) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40^8 * total f g a p q r u v w x y z i j k ≤
      13 * 5 * 41^8 * value f g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {f g a p q r u v w x y z i j k : ℕ}
    (ofx : Odd f) (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total f g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE 47 w * sigmaPE f x * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd ofx) _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total f g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE a z) *
      ((sigmaPE 47 w * sigmaPE f x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {f g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value f g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/- Both exceptional excesses fix the small powers. For P equal to the
product of the remaining six primes we obtain one of two progressions. -/
private def test (d j f : ℕ) : Bool :=
  let P := (d*13681815663)%50150106656 + 50150106656*j
  let Q := (2*(835499025*P)+2*d)/1567190833
  Nat.blt f 53 || P%f != 0 || Q%((f+1)*32) != 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private def certified : PLift ([1,11].all (fun d =>
    (List.range 24).all fun j => (List.range 110).all (test d j)) = true) :=
  ⟨by decide +kernel⟩

private lemma congruent {a m P h d : ℕ} (e : m ∣ a*P+d)
    (ok : m ∣ a*h+1) : (d*h)%m = P%m := by
  have h₁ : m ∣ a*h*P+d*h := by
    rw [show a*h*P+d*h = (a*P+d)*h by ring]
    exact dvd_mul_of_dvd_left e _
  have h₂ : m ∣ a*h*P+P := by
    rw [show a*h*P+P = (a*h+1)*P by ring]
    exact dvd_mul_of_dvd_left ok _
  exact Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)

private lemma reject {P Q d f : ℕ}
    (hd : d = 1 ∨ d = 11) (hf : 53 ≤ f) (hi : f^6 ≤ P)
    (bound : 835499025*P < 10^21) (eq : 1567190833*Q = 2*(835499025*P)+2*d)
    (even : 64 ∣ Q) (hp : f ∣ P) (hq : (f+1)*32 ∣ Q) : False := by
  have upper : f < 110 := by
    by_contra! h
    apply not_le_of_gt bound
    exact le_trans (by decide : 10^21 ≤ 835499025*110^6)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h 6).trans hi))
  have e : 50150106656 ∣ 835499025*P+d := by
    obtain ⟨z,hz⟩ := even
    refine ⟨z, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = 1567190833*Q := by rw [eq]; ring
      _ = 2*(50150106656*z) := by rw [hz]; ring
  have h := congruent e (show 50150106656 ∣ 835499025*13681815663+1 by decide)
  let j := P/50150106656
  have hj : j < 24 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 50150106656)).mpr
    by_contra! h
    apply not_le_of_gt bound
    exact le_trans (by decide : 10^21 ≤ 835499025*(24*50150106656)) (Nat.mul_le_mul_left _ h)
  have hP : (d*13681815663)%50150106656 + 50150106656*j = P := by
    rw [h]
    exact Nat.mod_add_div _ _
  have hQ : (2*(835499025*P)+2*d)/1567190833 = Q := by
    rw [← eq, Nat.mul_div_cancel_left _ (by decide)]
  have mem : d ∈ [1,11] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact hd
  have row := List.all_eq_true.mp (List.all_eq_true.mp certified.down _ mem)
    j (List.mem_range.mpr hj)
  have ht := List.all_eq_true.mp row f (List.mem_range.mpr upper)
  unfold test at ht
  dsimp only at ht
  rw [hP,hQ,Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_zero_of_dvd hq] at ht
  simp only [bne_self_eq_false,Bool.or_false,Nat.blt_eq] at ht
  exact (not_lt_of_ge hf) ht

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ x+1 := by
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

set_option maxHeartbeats 600000 in
private lemma linear {f g a p q r d : ℕ}
    (pf : f.Prime) (pg : g.Prime) (pa : a.Prime) (pp : p.Prime)
    (pq : q.Prime) (pr : r.Prime) (hf : 53 ≤ f) (hg : f+2 ≤ g)
    (ha : g+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hd : d = 1 ∨ d = 11)
    (bound : value f g a p q r 2 2 2 1 1 1 1 1 1 < 10^21)
    (eq : total f g a p q r 2 2 2 1 1 1 1 1 1 =
      2*value f g a p q r 2 2 2 1 1 1 1 1 1 + 2*d) : False := by
  let P := f*g*a*p*q*r
  let Q := (f+1)*(g+1)*(a+1)*(p+1)*(q+1)*(r+1)
  have hf' : 3 < f := lt_of_lt_of_le (by decide : 3 < 53) hf
  have hfg : f ≤ g := (Nat.le_add_right _ _).trans hg
  have hfa : f ≤ a := hfg.trans ((Nat.le_add_right _ _).trans ha)
  have hfp : f ≤ p := hfa.trans ((Nat.le_add_right _ _).trans hp)
  have hfq : f ≤ q := hfp.trans ((Nat.le_add_right _ _).trans hq)
  have hfr : f ≤ r := hfq.trans ((Nat.le_add_right _ _).trans hr)
  have hN : value f g a p q r 2 2 2 1 1 1 1 1 1 = 835499025 * P := by
    have fixed : 9 * 5^2 * 41^2 * 47^2 = 835499025 := by decide
    unfold value P
    rw [fixed]
    simp only [pow_one,Nat.mul_assoc]
  have hS : total f g a p q r 2 2 2 1 1 1 1 1 1 = 1567190833 * Q := by
    have one (x : ℕ) : sigmaPE x 1 = x+1 := by
      change 1 + x^1 = x+1
      rw [pow_one,Nat.add_comm]
    have fixed : 13 * sigmaPE 5 2 * sigmaPE 41 2 * sigmaPE 47 2 = 1567190833 := by decide
    unfold total Q
    rw [fixed]
    simp only [one,Nat.mul_assoc]
  rw [hN] at bound
  rw [hS,hN] at eq
  have hi : f^6 ≤ P := by
    rw [show f^6 = f*f*f*f*f*f by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) hfg) hfa) hfp) hfq) hfr
  have even : 64 ∣ Q := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (twice pf hf') (twice pg (hf'.trans_le hfg))) (twice pa (hf'.trans_le hfa)))
      (twice pp (hf'.trans_le hfp))) (twice pq (hf'.trans_le hfq))) (twice pr (hf'.trans_le hfr))
  have step : (f+1)*32 ∣ Q := by
    rw [show (f+1)*32 = (f+1)*2*2*2*2*2 by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl (f+1)) (twice pg (hf'.trans_le hfg))) (twice pa (hf'.trans_le hfa)))
      (twice pp (hf'.trans_le hfp))) (twice pq (hf'.trans_le hfq))) (twice pr (hf'.trans_le hfr))
  have div : f ∣ P := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl f) _) _) _) _) _
  exact reject (P := P) (Q := Q) hd hf hi bound eq even div step

set_option maxHeartbeats 600000 in
private lemma exclude {f g a p q r u v w x y z i j k : ℕ}
    (pf : f.Prime) (pg : g.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 63 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (vm : v ≤ 3) (wm : w ≤ 3)
    (bound : value f g a p q r u v w x y z i j k < 10^21)
    (hd3 : 3 ∣ value f g a p q r u v w x y z i j k)
    (hab : 2 * value f g a p q r u v w x y z i j k < total f g a p q r u v w x y z i j k) :
    total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k ≠ 2 ∧
    total f g a p q r u v w x y z i j k - 2 * value f g a p q r u v w x y z i j k ≠ 22 := by
  by_contra! bad
  have h3 : ¬ 3 ∣ 13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 47 w := by
    intro h
    have h' : 3 ∣ total f g a p q r u v w x y z i j k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _
    omega
  have hw2 : w = 2 := by
    by_contra h
    apply h3
    apply dvd_mul_of_dvd_right
    rcases (show w = 1 ∨ w = 3 by omega) with rfl | rfl <;> decide
  have hv2 : v = 2 := by
    by_contra h
    apply h3
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rcases (show v = 1 ∨ v = 3 by omega) with rfl | rfl <;> decide
  subst w v
  have cut := @low f g a p q r u 2 2 x y z i j k hf hg ha hp hq hr bound
  have hu3 : u ≤ 3 := by
    by_contra! h
    exact (not_le_of_gt (cut h (le_refl _) (le_refl _) hx hy hz hi hj hk)) (by decide)
  have hu2 : u = 2 := by
    by_contra h
    apply h3
    rw [show u = 3 by omega]
    decide
  have tail : x+y+z+i+j+k ≤ 6 := by
    by_contra! h
    have large : x ≥ 2 ∨ y ≥ 2 ∨ z ≥ 2 ∨ i ≥ 2 ∨ j ≥ 2 ∨ k ≥ 2 := by omega
    rcases large with e|e|e|e|e|e
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) e hy hz hi hj hk)) (by decide)
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) hx e hz hi hj hk)) (by decide)
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) hx hy e hi hj hk)) (by decide)
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) hx hy hz e hj hk)) (by decide)
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) hx hy hz hi e hk)) (by decide)
    · exact (not_le_of_gt (cut hu (le_refl _) (le_refl _) hx hy hz hi hj e)) (by decide)
  subst u
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
      x = 1 ∧ y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by omega
  by_cases h : total f g a p q r 2 2 2 1 1 1 1 1 1 - 2*value f g a p q r 2 2 2 1 1 1 1 1 1 = 2
  · exact linear pf pg pa pp pq pr (by omega) hg ha hp hq hr (Or.inl rfl) bound (by omega)
  · exact linear pf pg pa pp pq pr (by omega) hg ha hp hq hr (Or.inr rfl) bound (by omega)

set_option maxHeartbeats 600000 in
theorem notWeird {f g a p q r u v w x y z i j k : ℕ}
    (px : f.Prime) (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ofx : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hf : 63 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value f g a p q r u v w x y z i j k < 10^21)
    (weird : (value f g a p q r u v w x y z i j k).Weird) : False := by
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 41 := by decide
  have pw : Nat.Prime 47 := by decide
  have hnv : ¬ 41 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 47 ∣ 9 * 5^u * 41^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have init {b : ℕ} (pb : b.Prime) (hb : 53 ≤ b) : ¬ b ∣ 9 * 5^u * 41^v * 47^w := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))
  have hnx := init px (by omega)
  have hbase {b : ℕ} (pb : b.Prime) (hb : f < b) :
      ¬ b ∣ 9 * 5^u * 41^v * 47^w * f^x :=
    ndvd_mul2 pb (init pb (by omega)) (ndvd_pow pb px (by omega))
  have hny := hbase py (by omega)
  have hna : ¬ a ∣ 9 * 5^u * 41^v * 47^w * f^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 53 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega) (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 41^v * 47^w * f^x * g^y * a^z * p^i * q^j :=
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
    sizes hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv ofx og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (41 : ℕ) by decide).pow).mul (show Odd (47 : ℕ) by decide).pow).mul
          ofx.pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex : t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
        exact exclude px py pa pp pq pr hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk vmax wmax bound hd3 hab
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hnext := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hnext j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess (by omega) hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end SixAfterFortyOneFortySeven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hf, -, pf, ofx, hx', ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi,
        ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩⟩ := hy
  suffices h : ∀ N : ℕ, N = SixAfterFortyOneFortySeven.value f g a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [SixAfterFortyOneFortySeven.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact SixAfterFortyOneFortySeven.notWeird pf pg pa pp pq pr ofx og oa op oq orr
    (by omega) hg ha hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
