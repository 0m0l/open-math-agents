import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
# Excluding odd weird numbers with first six primes 3, 11, 13, 19, 23 and 47 or 59

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

We prove both parts of @AndrewRegnier's split (#276990, commit
9e7334588425) with a single argument.

The seed 3³ · 11 · 13 covers an interval of subset sums starting at 108.
For each additional copy of a prime q in the seed, use a small sum of
divisors prime to q to represent the required residue modulo q. This
keeps the two parts of the representation disjoint even for repeated
prime factors. Then extend by the remaining prime powers in order.

Only six excesses below 108 remain after including the divisor 19.
For these, a finite search uses size, divisibility and divisor-sum bounds.
Two congruences handle all possible exponents of the last prime.

The interval, divisor-sum and last-prime arguments build on earlier
cases by @sturdy4days, including receipts 96562 and 96548, and on
@tic-top's 311 case.
-/

namespace OddWeird11x13x19x23

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 215) - 1
  ((mask l >>> 108) &&& ones) == ones

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 108 ≤ t → 5 * t ≤ 3 * a → Paid a t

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
    (hl : 108 ≤ t) (hu : t + 108 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 108)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 108 < l.sum - 215 by omega, decide_true, Bool.and_true,
    show 108 + (t - 108) = t by omega] at hb
  exact ofMask hn t hb

private def seed : List ℕ :=
  [1287,429,351,297,143,117,99,39,33,27,13,11,9,3,1]

private lemma seedFull : Full 3861 := by
  have ho : ordered 3861 3861 seed = true := by decide +kernel
  have hc : central seed seed.sum = true := by decide +kernel
  have hs : seed.sum = 2859 := by decide +kernel
  intro t hl ht
  exact pay ho (dvd_refl _) (by decide) (ofCentral (ofOrdered ho).1 hc hl (by omega))

private def small : List ℕ := [99,57,39,33,27,19,13,11,9,3,1]

private def gaps : List ℕ := [2,5,6,7,8,18]

private lemma tiny {n t : ℕ} (hd : 73359 ∣ n) (hn : 0 < n)
    (h : t < 108) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 73359 73359 small = true := by decide +kernel
  have h2 : ∀ j : Fin 108, j.val ∉ gaps →
      (mask small).testBit j.val = true := by decide +kernel
  exact pay h1 hd hn (ofMask (ofOrdered h1).1 t (h2 ⟨t,h⟩ ht))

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

private def Representatives (A q : ℕ) : Prop :=
  ∀ r : Fin q, ∃ x, x ≤ 45 ∧ x % q = r.val ∧ Paid A x

private lemma reps {A q : ℕ} (l : List ℕ) (ha : 0 < A)
    (ho : ordered A A l = true)
    (hs : ∀ i : Fin q, ∃ j : Fin 46, j.val % q = i.val ∧ (mask l).testBit j.val = true) :
    Representatives A q := by
  intro r
  obtain ⟨j,he,hm⟩ := hs r
  exact ⟨j.val, by omega, he, pay ho (dvd_refl _) ha (ofMask (ofOrdered ho).1 _ hm)⟩

private lemma repeatPrime {A B q : ℕ} (ha : 0 < A) (hq : q.Prime) (hs : q ≤ 13)
    (hqA : ¬ q ∣ A) (hd : A ∣ 3861) (hr : Representatives A q)
    (hb : 0 < B) (h0 : 3861 ∣ B) (base : Full B) (j : ℕ) : Full (B * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq' := hq.pos
    have hB : 0 < B * q^j := by positivity
    have hsub : 3861 ∣ B * q^j := dvd_mul_of_dvd_left h0 _
    have hL := Nat.le_of_dvd hB hsub
    rw [show B * q^(j+1) = q * (B * q^j) by ring] at ht ⊢
    by_cases h : 5*t ≤ 3 * (B*q^j)
    · obtain ⟨u,hu,he⟩ := ih t hl h
      refine ⟨u, ?_, he⟩
      intro z hz
      obtain ⟨hdz,hlt⟩ := Nat.mem_properDivisors.mp (hu hz)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdz _, lt_of_lt_of_le hlt
        (Nat.le_mul_of_pos_left _ hq')⟩
    obtain ⟨x,hx,hmod,u,hu,he⟩ := hr ⟨t%q, Nat.mod_lt _ hq'⟩
    have hdif : q ∣ t-x := (Nat.modEq_iff_dvd' (by omega : x ≤ t)).mp hmod
    obtain ⟨y,hy⟩ := hdif
    have hxy : t = x + q*y := by omega
    have hyl : 108 ≤ y := by
      by_contra! hlo
      have h1 := Nat.mul_le_mul hs (show y ≤ 107 by omega)
      omega
    have hyh : 5*y ≤ 3 * (B * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq'
      rw [show q * (5*y) = 5 * (q*y) by ring,
          show q * (3 * (B * q^j)) = 3 * (q * (B * q^j)) by ring]
      omega
    obtain ⟨v,hv,he'⟩ := ih y hyl hyh
    obtain ⟨s,hs,eq⟩ := combine ha hq hqA (dvd_trans hd hsub) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hs, by rw [eq,he,he',← hxy]⟩

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    Full (3^u * 11^v * 13^w) := by
  have r3 : Representatives 143 3 :=
    reps [13,11,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r11 : Representatives 351 11 :=
    reps [39,27,13,9,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r13 : Representatives 297 13 :=
    reps [33,27,11,9,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r3 (by decide) (dvd_refl _) seedFull (u-3)
  have h11 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r11 (by positivity) (dvd_mul_right _ _) h3 (v-1)
  have h13 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r13 (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h11 (w-1)
  rw [show 3^u * 11^v * 13^w = 3861 * 3^(u-3) * 11^(v-1) * 13^(w-1) by
    conv_lhs =>
      rw [← Nat.sub_add_cancel hu, ← Nat.sub_add_cancel hv, ← Nat.sub_add_cancel hw]
    simp only [pow_add]
    ring]
  exact h13

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 180 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 108 ≤ x ∧
        5*x ≤ 3*a ∧ (y = 0 ∨ 108 ≤ y) := by
      by_cases h : t < 108 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-108) q
        have hm := Nat.mod_lt (t-108) hq
        refine ⟨108 + (t-108)%q, (t-108)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 5*y ≤ 3*(a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (5*y) = 5 * (q*y) by ring,
          show q * (3 * (a * q^j)) = 3 * (q * (a * q^j)) by ring]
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

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!(gaps.contains (w%h)) && !(gaps.contains ((w*(2+w/h))%((1+w/h)^2))))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 49 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 && x%17 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5,6]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || !(gaps.any fun t => t % Nat.gcd (2*n) w == 0) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)


private def powers : List ℕ := [1,2,3,4,5,6,7,8,9,10]

private def addPrime (p scale : ℕ) (next : ℕ → ℕ → ℕ → Bool) (_last n w : ℕ) : Bool :=
  Nat.ble (10^21) (n*p^11*scale) &&
    walk (fun e => Nat.ble (10^21) (n*p^e*scale))
      (fun e => enter next p (n*p^e) (w*sigmaPE p e)) powers

private def pairFloor (s : ℕ) := (s+2)*(s+4)

private def stageZ (s : ℕ) := addPrime s (pairFloor s) (grow 0 1300 finish)
private def stageY (s : ℕ) := addPrime 23 (s*pairFloor s) (stageZ s)
private def stageX (s : ℕ) := addPrime 19 (23*(s*pairFloor s)) (stageY s)
private def stageW (s : ℕ) := addPrime 13 (19*(23*(s*pairFloor s))) (stageX s)
private def stageV (s : ℕ) := addPrime 11 (13*(19*(23*(s*pairFloor s)))) (stageW s)

private def start (s u : ℕ) : Bool :=
  enter (stageV s) 3 (3^u) (sigmaPE 3 u)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table47_3 : ∀ i : Fin 1, start 47 (i.val+3) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table47_4 : ∀ i : Fin 2, start 47 (i.val+4) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table47_6 : ∀ i : Fin 4, start 47 (i.val+6) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table47_10 : ∀ i : Fin 14, start 47 (i.val+10) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table59_3 : ∀ i : Fin 1, start 59 (i.val+3) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table59_4 : ∀ i : Fin 2, start 59 (i.val+4) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table59_6 : ∀ i : Fin 4, start 59 (i.val+6) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table59_10 : ∀ i : Fin 14, start 59 (i.val+10) = true := by
  decide +kernel

private lemma initialCheck {s u : ℕ} (hs : s = 47 ∨ s = 59) (hu : 3 ≤ u) (hu' : u ≤ 23) :
    start s u = true := by
  rcases hs with rfl | rfl
  · by_cases h3 : u < 4
    · have hh := table47_3 ⟨u-3, by omega⟩
      simpa only [Nat.sub_add_cancel (show 3 ≤ u by omega)] using hh
    by_cases h4 : u < 6
    · have hh := table47_4 ⟨u-4, by omega⟩
      simpa only [Nat.sub_add_cancel (show 4 ≤ u by omega)] using hh
    by_cases h6 : u < 10
    · have hh := table47_6 ⟨u-6, by omega⟩
      simpa only [Nat.sub_add_cancel (show 6 ≤ u by omega)] using hh
    have hh := table47_10 ⟨u-10, by omega⟩
    simpa only [Nat.sub_add_cancel (show 10 ≤ u by omega)] using hh
  · by_cases h3 : u < 4
    · have hh := table59_3 ⟨u-3, by omega⟩
      simpa only [Nat.sub_add_cancel (show 3 ≤ u by omega)] using hh
    by_cases h4 : u < 6
    · have hh := table59_4 ⟨u-4, by omega⟩
      simpa only [Nat.sub_add_cancel (show 4 ≤ u by omega)] using hh
    by_cases h6 : u < 10
    · have hh := table59_6 ⟨u-6, by omega⟩
      simpa only [Nat.sub_add_cancel (show 6 ≤ u by omega)] using hh
    have hh := table59_10 ⟨u-10, by omega⟩
    simpa only [Nat.sub_add_cancel (show 10 ≤ u by omega)] using hh

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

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

private def Needed (n w : ℕ) : Prop := w < 2*n ∧ ∃ d ∈ gaps, Nat.gcd (2*n) w ∣ d

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  have g1 : Nat.gcd (2*n) w ∣ 2*(n*p^e) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have g2 : Nat.gcd (2*n) w ∣ w*sigmaPE p e :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  obtain ⟨t,ht,hdiv⟩ := h.2
  refine ⟨?_, t, ht, dvd_trans (Nat.dvd_gcd g1 g2) hdiv⟩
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
  obtain ⟨lt,t,ht,hd⟩ := need
  have ok : (gaps.any fun u => u % Nat.gcd (2*n) w == 0) = true :=
    List.any_eq_true.mpr ⟨t,ht,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
  simp only [enter,ok,Bool.not_true,Bool.or_false,Bool.or_eq_true,Nat.ble_eq] at h
  exact h.resolve_left (not_le_of_gt lt)

private lemma addPrimeOK {p n w e scale last : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hp : 0 < p) (he : 1 ≤ e) (hs : n*p^e*scale < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (h : addPrime p scale next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have smaller : ∀ i ≤ e, Nat.ble (10^21) (n*p^i*scale) = false := by
    intro i hi
    exact bleFalse.mpr (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi))) hs)
  obtain ⟨top,walked⟩ := Bool.and_eq_true_iff.mp h
  have bound : e ≤ 10 := by
    by_contra! hu
    rw [smaller 11 hu] at top
    contradiction
  have hm : e ∈ powers := by simp [powers]; omega
  have step := walkOK (by decide +kernel : powers.Pairwise (· ≤ ·)) hm
    (cut := fun i => Nat.ble (10^21) (n*p^i*scale)) smaller walked
  exact enterOK need step

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 49 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 49) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩, rem 17 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 49 ≤ p)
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

private lemma estimateT {n w t m x : ℕ} (hx : 1 < x)
    (ht : x ≤ t)
    (hab : 2*(n*t^m) < w*sigmaPE t m) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (b := x-1) (p := t) (by omega) m)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/-- Peel a prime power off a ratio bound for a shorter suffix. -/
private lemma tighten {n w p e b j : ℕ} (hb : 1 < b) (hp : b ≤ p)
    (h : 2*(n*p^e)*(b-1)^j < (w*sigmaPE p e)*b^j) :
    2*n*(b-1)^(j+1) < w*b^(j+1) := by
  have hw := sigma_bound (b := b-1) (p := p) (by omega) e
  rw [show b-1+1=b by omega] at hw
  apply Nat.lt_of_mul_lt_mul_right (a := p^e)
  calc
    _ = (b-1) * (2*(n*p^e)*(b-1)^j) := by ring
    _ < (b-1) * ((w*sigmaPE p e)*b^j) :=
      Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = w*b^j * ((b-1)*sigmaPE p e) := by ring
    _ ≤ w*b^j * (b*p^e) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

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
    (cap : 80*(s+1) ≤ a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    ∀ d ∈ gaps, w*sigmaPE s l - 2*(a*s^l) ≠ d := by
  intro d hd bad
  have hsmall : d ≤ 22 := by
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  have he : w*sigmaPE s l = 2*(a*s^l)+d := by omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateT (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hnd : Nat.gcd (2*a) w ∣ d := by
    rw [← bad]
    apply Nat.dvd_sub
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have info := test ⟨hw,d,hd,hnd⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 22 < w := by
    have hx := estimateT (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+d := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : d < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s (hx.trans (show d ≤ 22 by omega))
      omega
    have one' : w%h ≠ d := by
      intro eq
      rw [eq, List.contains_iff_mem.mpr hd] at one
      contradiction
    apply one'
    nth_rw 1 [e1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
  · have many' : (w*(2+w/h))%((1+w/h)^2) ≠ d := by
      intro eq
      rw [eq, List.contains_iff_mem.mpr hd] at many
      contradiction
    exact many' (lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh (by omega) he upper)

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private def initial (s u v w x y z : ℕ) :=
  3^u * 11^v * 13^w * 19^x * 23^y * s^z

private def sumInitial (s u v w x y z : ℕ) :=
  sigmaPE 3 u * sigmaPE 11 v * sigmaPE 13 w * sigmaPE 19 x * sigmaPE 23 y * sigmaPE s z

private def value (s p q u v w x y z i j : ℕ) :=
  initial s u v w x y z * p^i * q^j

private def total (s p q u v w x y z i j : ℕ) :=
  sumInitial s u v w x y z * sigmaPE p i * sigmaPE q j

/-- For a small prefix use the divisor-sum ratio to bound the next two primes. -/
private def safePrefix (s u v w x y z : ℕ) : Bool :=
  let a := initial s u v w x y z
  let b := sumInitial s u v w x y z
  Nat.ble (10^10) a || Nat.ble (2*a) b ||
    (Nat.ble (b*500^2) (2*a*499^2) && (List.range 500).all fun p =>
      Nat.blt p 49 || [1,2].all fun i =>
        let n := a*p^i
        let t := b*sigmaPE p i
        Nat.ble (2*n) t || Nat.ble (t*20000000^1) (2*n*19999999^1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private lemma safeTable : ∀ a : Fin 5, ∀ b : Fin 3, ∀ c d e f : Fin 2,
    safePrefix 47 (a.val+3) (b.val+1) (c.val+1) (d.val+1) (e.val+1) (f.val+1) = true ∧
    safePrefix 59 (a.val+3) (b.val+1) (c.val+1) (d.val+1) (e.val+1) (f.val+1) = true := by
  decide +kernel

private lemma safe {s u v w x y z : ℕ} (hs : s = 47 ∨ s = 59)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : initial s u v w x y z < 10^10) :
    safePrefix s u v w x y z = true := by
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      initial 47 a b c d e f < 10^10 := by
    refine lt_of_le_of_lt ?_ h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) ((Nat.pow_le_pow_left (show 47 ≤ s by omega) _).trans
        (Nat.pow_le_pow_right (by omega) hf))
  have hu' : u ≤ 7 := by
    by_contra! h
    exact (not_le_of_gt (low h hv hw hx hy hz)) (by decide)
  have hv' : v ≤ 3 := by
    by_contra! h
    exact (not_le_of_gt (low hu h hw hx hy hz)) (by decide)
  have hw' : w ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv h hx hy hz)) (by decide)
  have hx' : x ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv hw h hy hz)) (by decide)
  have hy' : y ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv hw hx h hz)) (by decide)
  have hz' : z ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv hw hx hy h)) (by decide)
  have ht := safeTable ⟨u-3,by omega⟩ ⟨v-1,by omega⟩ ⟨w-1,by omega⟩
    ⟨x-1,by omega⟩ ⟨y-1,by omega⟩ ⟨z-1,by omega⟩
  simp only [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv,Nat.sub_add_cancel hw,
    Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at ht
  rcases hs with rfl | rfl
  · exact ht.1
  · exact ht.2

set_option maxHeartbeats 600000 in
private lemma caps {s p q u v w x y z i j : ℕ}
    (hs : s = 47 ∨ s = 59) (hp : s+2 ≤ p) (hq : p+2 ≤ q)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bound : value s p q u v w x y z i j < 10^21)
    (hab : 2 * value s p q u v w x y z i j < total s p q u v w x y z i j)
    (ha : sumInitial s u v w x y z < 2 * initial s u v w x y z)
    (hb : sumInitial s u v w x y z * sigmaPE p i < 2 * (initial s u v w x y z * p^i))
    (hlow : 79301079 ≤ initial s u v w x y z) :
    180*(p+1) ≤ initial s u v w x y z ∧
    180*(q+1) ≤ initial s u v w x y z * p^i := by
  let A := initial s u v w x y z
  let W := sumInitial s u v w x y z
  change A*p^i*q^j < 10^21 at bound
  change 2*(A*p^i*q^j) < W*sigmaPE p i*sigmaPE q j at hab
  change W < 2*A at ha
  change W*sigmaPE p i < 2*(A*p^i) at hb
  change 79301079 ≤ A at hlow
  change 180*(p+1) ≤ A ∧ 180*(q+1) ≤ A*p^i
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hB : 79301079 * 49 ≤ A*p^i := Nat.mul_le_mul hlow (by omega)
  have last (h : 450000000000 ≤ A*p^i) : 180*(q+1) ≤ A*p^i := by
    by_contra! bad
    have high : 450000000000 * 2400000000 ≤ A*p^i*q^j :=
      Nat.mul_le_mul h (by omega)
    omega
  by_cases big : 10^10 ≤ A
  · constructor
    · by_contra! bad
      have high : 10^10 * 1000000 * 1000000 ≤ A*p^i*q^j :=
        Nat.mul_le_mul (Nat.mul_le_mul big (by omega)) (by omega)
      omega
    · exact last ((by decide : 450000000000 ≤ 10^10 * 49).trans
        (Nat.mul_le_mul big (by omega)))
  have hsafe := safe hs hu hv hw hx hy hz (not_le.mp big)
  simp only [safePrefix,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at hsafe
  obtain ⟨hpstop,hqstop⟩ := hsafe.resolve_left (not_or.mpr ⟨big, not_le_of_gt ha⟩)
  have hp500 : p < 500 := by
    by_contra! he
    exact (not_le_of_gt (tighten (b := 500) (by decide) he
      (estimateT (by decide) (by omega) hab))) hpstop
  refine ⟨by omega,?_⟩
  by_cases large : 450000000000 ≤ A*p^i
  · exact last large
  have hi' : i ≤ 2 := by
    by_contra! h
    have hL : 79301079 * 49^3 ≤ A*p^i :=
      Nat.mul_le_mul hlow ((Nat.pow_le_pow_left (by omega : 49 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) h))
    omega
  have h3 := hqstop p (List.mem_range.mpr hp500)
  simp only [Nat.blt_eq] at h3
  have h4 := h3.resolve_left (by omega) i (by simp; omega)
  have h5 := h4.resolve_left (not_le_of_gt hb)
  have h6 : q < 20000000 := by
    by_contra! he
    exact (not_le_of_gt (estimateT (by decide) he hab)) h5
  omega

private lemma lowerSuffix {n a e scale : ℕ} (ha : 0 < a) (he : 1 ≤ e)
    (bound : n*a^e*scale < 10^21) : n*(a*scale) < 10^21 := by
  rw [← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grows ha he))) bound

set_option maxHeartbeats 500000 in
private lemma terminal {s p q u v w x y z i j : ℕ}
    (hs : s = 47 ∨ s = 59) (pp : p.Prime) (hp : s+2 ≤ p) (hq : p+2 ≤ q)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bound : value s p q u v w x y z i j < 10^21)
    (hab : 2 * value s p q u v w x y z i j < total s p q u v w x y z i j)
    (low : 79301079 ≤ initial s u v w x y z)
    (need : Needed (initial s u v w x y z * p^i) (sumInitial s u v w x y z * sigmaPE p i)) :
    finish p (initial s u v w x y z * p^i) (sumInitial s u v w x y z * sigmaPE p i) = true := by
  unfold value at bound hab
  unfold total at hab
  have hp' : p ≤ p^i := grows pp.pos hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have boundZ : initial s u v w x y z * pairFloor s < 10^21 := by
    unfold pairFloor
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) bound
  unfold initial at boundZ
  have boundY := lowerSuffix (show 0 < s by omega) hz boundZ
  have boundX := lowerSuffix (show 0 < 23 by decide) hy boundY
  have boundW := lowerSuffix (show 0 < 19 by decide) hx boundX
  have boundV := lowerSuffix (show 0 < 13 by decide) hw boundW
  have boundU := lowerSuffix (show 0 < 11 by decide) hv boundV
  have hu' : u ≤ 23 := by
    by_contra! h
    rcases hs with rfl | rfl
    · exact (not_le_of_gt boundU) ((by decide :
        10^21 ≤ 3^24 * (11*(13*(19*(23*(47*pairFloor 47)))))).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)))
    · exact (not_le_of_gt boundU) ((by decide :
        10^21 ≤ 3^24 * (11*(13*(19*(23*(59*pairFloor 59)))))).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)))
  have hi' : i ≤ 6 := by
    by_contra! h
    have high : 79301079 * 49^7 * 49 ≤ initial s u v w x y z * p^i * q^j :=
      Nat.mul_le_mul (Nat.mul_le_mul low ((Nat.pow_le_pow_left (by omega : 49 ≤ p) _).trans
        (Nat.pow_le_pow_right pp.pos h))) (by omega)
    omega
  unfold initial sumInitial at need
  have nz := neededDown need
  have ny := neededDown nz
  have nx := neededDown ny
  have nw := neededDown nx
  have nv := neededDown nw
  have nu := neededDown nv
  have c := initialCheck hs hu hu'
  unfold start at c
  have cv := enterOK nu c
  unfold stageV at cv
  have cw := addPrimeOK (by decide) hv boundV nv cv
  unfold stageW at cw
  have cx := addPrimeOK (by decide) hw boundW nw cw
  unfold stageX at cx
  have cy := addPrimeOK (by decide) hx boundX nx cx
  unfold stageY at cy
  have cz := addPrimeOK (by decide) hy boundY ny cy
  unfold stageZ at cz
  have cp := addPrimeOK (by omega) hz boundZ nz cz
  refine growOK pp hp (by omega) hi hi' ?_ need ?_ cp
  · rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) bound
  · intro a ha ha'
    exact tighten ha ha' (estimateT ha (by omega) hab)

private lemma excess {s p q : ℕ} (hs : 47 ≤ s)
    (hp : s+2 ≤ p) (hq : p+2 ≤ q) (u v w x y z i j : ℕ) :
    5 * (total s p q u v w x y z i j - 2 * value s p q u v w x y z i j) ≤
      3 * value s p q u v w x y z i j := by
  have hb {m : ℕ} (h : 19 ≤ m) := sigma_bound (b := 18) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) u)
        (sigma_bound (p := 11) (b := 10) (by decide) v))
      (sigma_bound (p := 13) (b := 12) (by decide) w))
      (hb (m := 19) (by decide) x)) (hb (m := 23) (by decide) y))
      (hb (m := s) (by omega) z)) (hb (m := p) (by omega) i)) (hb (m := q) (by omega) j)
  have he : 2 * 10 * 12 * 18^5 * total s p q u v w x y z i j ≤
      3 * 11 * 13 * 19^5 * value s p q u v w x y z i j := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma divStart {s p q u v w x y z i j : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) :
    73359 ∣ value s p q u v w x y z i j := by
  have h : 3^3 * 11^1 * 13^1 ∣ 3^u * 11^v * 13^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu) (pow_dvd_pow _ hv)) (pow_dvd_pow _ hw)
  have hd : 73359 ∣ initial s u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul h (pow_dvd_pow _ hx)) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

set_option maxHeartbeats 800000 in
theorem notWeird {s p q u v w x y z i j : ℕ}
    (pz : s.Prime) (hs : s = 47 ∨ s = 59) (pp : p.Prime) (pq : q.Prime)
    (hp : s+2 ≤ p) (hq : p+2 ≤ q)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bound : value s p q u v w x y z i j < 10^21)
    (weird : (value s p q u v w x y z i j).Weird)
    (proper : ∀ d ∈ (value s p q u v w x y z i j).properDivisors, d.Deficient) :
    False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 11 := by decide
  have pw : Nat.Prime 13 := by decide
  have px : Nat.Prime 19 := by decide
  have py : Nat.Prime 23 := by decide
  have hlo : 47 ≤ s := by omega
  have hhi : s ≤ 59 := by omega
  have hspos := pz.pos
  have hnv : ¬ 11 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 13 ∣ 3^u * 11^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 19 ∣ 3^u * 11^v * 13^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 23 ≤ b) :
      ¬ b ∣ 3^u * 11^v * 13^w * 19^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ s ∣ 3^u * 11^v * 13^w * 19^x * 23^y :=
    ndvd_mul2 pz (hbase pz (by omega)) (ndvd_pow pz py (by omega))
  have hinit {b : ℕ} (pb : b.Prime) (hb : s+2 ≤ b) : ¬ b ∣ initial s u v w x y z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pz (by omega))
  have hnp := hinit pp hp
  have hnq : ¬ q ∣ initial s u v w x y z * p^i :=
    ndvd_mul2 pq (hinit pq (by omega)) (ndvd_pow pq pp (by omega))
  let A := initial s u v w x y z
  let W := sumInitial s u v w x y z
  let n := value s p q u v w x y z i j
  let t := total s p q u v w x y z i j
  have sigA : ∑ d ∈ A.divisors, d = W := by
    unfold A W initial sumInitial
    rw [sig_mul_pow pz hnz, sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw,
      sig_mul_pow pv hnv, sum_divisors_prime_pow_eq_sigmaPE pu]
  have sigB : ∑ d ∈ (A*p^i).divisors, d = W*sigmaPE p i := by
    rw [sig_mul_pow pp hnp, sigA]
  have hsig : ∑ d ∈ n.divisors, d = t := by
    change ∑ d ∈ (A*p^i*q^j).divisors, d = W*sigmaPE p i*sigmaPE q j
    rw [sig_mul_pow pq hnq, sigB]
  have hpo := pp.pos
  have hqo := pq.pos
  have hA : 0 < A := by unfold A initial; positivity
  have hB : 0 < A*p^i := by positivity
  have hn : 0 < n := by unfold n value initial; positivity
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  have hlt : A*p^i < n := by
    have hq' := grows hqo hj
    have h1 := Nat.mul_le_mul_left (A*p^i) (show 2 ≤ q^j by omega)
    change A*p^i < A*p^i*q^j
    omega
  have ltA : A < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hlt
  have ha : W < 2*A := by
    rw [← sigA]
    exact lowDef hA (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ltA proper
  have hb : W*sigmaPE p i < 2*(A*p^i) := by
    rw [← sigB]
    exact lowDef hB (dvd_mul_right _ _) hlt proper
  have c0 : 3861 ≤ 3^u*11^v*13^w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (grows (by decide : 0 < 11) hv)) (grows (by decide : 0 < 13) hw)
  have c1 : 73359 ≤ 3^u*11^v*13^w*19^x :=
    Nat.mul_le_mul c0 (grows (by decide : 0 < 19) hx)
  have c2 : 1687257 ≤ 3^u*11^v*13^w*19^x*23^y :=
    Nat.mul_le_mul c1 (grows (by decide : 0 < 23) hy)
  have low : 79301079 ≤ A :=
    Nat.mul_le_mul c2 (hlo.trans (grows hspos hz))
  obtain ⟨cp,cq⟩ := caps hs hp hq hu hv hw hx hy hz hi hj bound hab ha hb low
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 108
    · apply tiny (divStart hu hv hw hx) hn hgap
      intro hg
      have terminalTest := terminal hs pp hp hq hu hv hw hx hy hz hi hj bound hab low
      have hqcap : 80*(q+1) ≤ A*p^i := by
        change 180*(q+1) ≤ A*p^i at cq
        omega
      exact lastStage (by omega : 29 ≤ p) hq hj hqcap hb hab terminalTest (t-2*n) hg rfl
    · have h0 := coreFull hu hv hw
      have h1 := extend (by positivity) px hnx (by omega) h0 x
      have h2 := extend (by positivity) py hny (by omega) h1 y
      have h3 := extend (by positivity) pz hnz (by omega) h2 z
      have h4 := extend hA pp hnp cp h3 i
      exact extend hB pq hnq cq h4 j (t-2*n) (by omega) (excess hlo hp hq u v w x y z i j)
  obtain ⟨D,hD,he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hD (by rw [hsig]; exact he))

end OddWeird11x13x19x23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  intro closes
  have cases : ∀ s : ℕ, s = 47 ∨ s = 59 →
      closes [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false),
        (23, 1, false), (s, 1, false)] (s+2) 2 (10 ^ 21) := by
    intro s hs xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨g,x⟩, _ |
      ⟨⟨f,y⟩, _ | ⟨⟨m,z⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩,
      ⟨-, rfl, hy'⟩, ⟨pz, hsm, hz⟩⟩ := hx
    subst m
    rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨t,ts⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, -⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = OddWeird11x13x19x23.value s p q u v w x y z i j →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird11x13x19x23.value, OddWeird11x13x19x23.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird hproper
    exact OddWeird11x13x19x23.notWeird pz hs pp pq hp hq hu hv hw hx' hy' hz hi hj hN hweird hproper
  exact ⟨cases 47 (by decide), cases 59 (by decide)⟩
