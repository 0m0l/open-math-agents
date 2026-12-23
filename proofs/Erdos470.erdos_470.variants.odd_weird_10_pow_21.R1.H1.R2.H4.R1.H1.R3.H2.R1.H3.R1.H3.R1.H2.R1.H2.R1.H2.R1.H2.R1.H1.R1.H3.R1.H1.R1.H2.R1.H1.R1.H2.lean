import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
# Odd weird numbers divisible by 3³ · 7 · 13 · 31 · 43

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

The sixth prime is 47 or 59. In the second case the exponent of 7
is one. We prove both conjuncts of @AndrewRegnier's split together
(commit 682dc5bbc3e1).

Write n = A T with the first six prime powers in A. If the excess
t = σ(n) − 2n is a gap below 30, then 13² divides n. Indeed, an
exponent of one would force 7 to divide σ(n), hence also t, and
none of the gaps is divisible by 7.

The bound now forces at least two of the final four exponents to be
one. Solve 2 A T + t ≡ 0 modulo 4 σ(A). Each candidate T is divisible
by 3 or is below 850⁴. In the latter case test every possible least
prime factor of T using the divisibilities it forces on T and σ(T).
Discard a group of possible factors when their product is coprime
to T. The kernel verifies the residues and all finite checks.

A subset-sum interval for 3^u 7^v 13^w covers larger excesses after
extending it by each subsequent prime power.
The interval and divisor-sum lemmas adapt @sturdy4days' cases from
receipts 96548 and 96288, building on @tic-top's 311 case.
-/

namespace OddWeird7x13x31x43

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 59) - 1
  ((mask l >>> 30) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 100 then central (d :: l) s
    else Nat.ble (d + 59) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u v w : ℕ) := 3^u * 7^v * 13^w

private def candidate (u v w : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j =>
      (List.range (w+1)).map fun k => 3^i * 7^j * 13^k
  (ds.filter (fun x => Nat.blt x (core u v w))).foldr put []

private def checkCore (u v w : ℕ) : Bool :=
  let a := core u v w
  let l := candidate u v w
  ordered a a l && Nat.ble (a + 60) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 30 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 30 ≤ t) (hu : t + 30 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 30)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 30 < l.sum - 59 by omega, decide_true, Bool.and_true,
    show 30 + (t - 30) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 30 ≤ t) (hu : t + 30 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 30 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma lowCores : ∀ i : Fin 3, ∀ j : Fin 8, ∀ k : Fin 6,
    456386534835 * core (i.val+3) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+3) (j.val+1) (k.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma midCores : ∀ i : Fin 4, ∀ j : Fin 8, ∀ k : Fin 6,
    456386534835 * core (i.val+6) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+6) (j.val+1) (k.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma highCores : ∀ i : Fin 6, ∀ j : Fin 8, ∀ k : Fin 6,
    456386534835 * core (i.val+10) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+10) (j.val+1) (k.val+1) = true := by
  decide +kernel

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 15)
    (hv : 1 ≤ v) (hv' : v ≤ 8) (hw : 1 ≤ w) (hw' : w ≤ 6)
    (hcap : 456386534835 * core u v w < 10^21) : Full (core u v w) := by
  have hpos : 0 < core u v w := by unfold core; positivity
  have h : checkCore u v w = true := by
    by_cases hlow : u ≤ 5
    · have ht := lowCores ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw] at ht
      exact ht hcap
    by_cases hmid : u ≤ 9
    · have ht := midCores ⟨u-6, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simp only [Nat.sub_add_cancel (show 6 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] at ht
      exact ht hcap
    · have ht := highCores ⟨u-10, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simp only [Nat.sub_add_cancel (show 10 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] at ht
      exact ht hcap
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small : List ℕ := [27,21,13,9,7,3,1]

private def gaps : List ℕ := [2,5,6,15,18]

private lemma tiny {n t : ℕ} (hd : 2457 ∣ n) (hn : 0 < n)
    (h : t < 30) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 2457 2457 small = true := by decide +kernel
  have h2 : ∀ j : Fin 30, j.val ∉ gaps →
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

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 60 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 30 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 30 ≤ y) := by
      by_cases h : t < 30 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-30) q
        have hm := Nat.mod_lt (t-30) hq
        refine ⟨30 + (t-30)%q, (t-30)/q, by omega, by omega, by omega, Or.inr ?_⟩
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

private def initial (s u v w x y z : ℕ) : ℕ :=
  3^u * 7^v * 13^w * 31^x * 43^y * s^z

private def sumInitial (s u v w x y z : ℕ) : ℕ :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 13 w * sigmaPE 31 x * sigmaPE 43 y * sigmaPE s z

private def value (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  initial s u v w x y z * a^i * p^j * q^k * r^l

private def total (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  sumInitial s u v w x y z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private def possible (s a T W : ℕ) : Bool :=
  Nat.ble (s+2) a && (T % a == 0) && ((W % (a+1) == 0) ||
    ((T % (a^2) == 0) && (W % (a^2+a+1) == 0)) || (T % (a^3) == 0))

private def group (n : ℕ) : List ℕ :=
  ((List.range 25).map fun m => 2*(25*n+m)+1).filter
    (fun p => Nat.ble 49 p && p % 3 != 0 && p % 5 != 0 && p % 7 != 0)

private def rejected (s T W : ℕ) : Bool :=
  (T % 3 == 0) || (T % 7 == 0) || (T % 13 == 0) ||
    (Nat.blt T (850^4) && !((List.range 17).any fun n =>
      T.gcd (group n).prod != 1 && (group n).any fun p => possible s p T W))

private def witness47 (A t : ℕ) : ℕ :=
  if A == 2001135591 && t == 18 then 175302001 else
  if A == 94053372777 && t == 6 then 27621849461 else
  if A == 94053372777 && t == 18 then 82865548383 else
  if A == 4044295029411 && t == 18 then 1715406636701 else
  if A == 3700099707759 && t == 18 then 1558232160249 else
  if A == 2915654556087 && t == 18 then 1110365021633 else
  if A == 59615830391481 && t == 18 then 4898681124911 else
  if A == 338191914879 && t == 6 then 252736046723 else
  if A == 338191914879 && t == 18 then 312103277449 else
  if A == 15895019999313 && t == 2 then 18203503626063 else
  if A == 15895019999313 && t == 6 then 54610510878189 else
  if A == 15895019999313 && t == 18 then 37974198239687 else
  if A == 14542252339797 && t == 18 then 3817069194523 else
  if A == 10483949361249 && t == 18 then 2822507173719 else
  if A == 57154433614551 && t == 6 then 49996353719627 else
  if A == 57154433614551 && t == 18 then 74597137508321 else
  if A == 658373609439 && t == 18 then 129255174889 else
  if A == 2367343404153 && t == 18 then 809337375727 else
  if A == 111265139995191 && t == 6 then 117926669149547 else
  if A == 111265139995191 && t == 18 then 54868838260801 else
  if A == 98055643959 && t == 18 then 29529418049 else
  if A == 4608615266073 && t == 6 then 405669011589 else
  if A == 4608615266073 && t == 18 then 1217007034767 else
  if A == 16571403829071 && t == 6 then 17266684811507 else
  if A == 16571403829071 && t == 18 then 7189568162521 else
  if A == 686389507713 && t == 18 then 299194198647 else
  if A == 32260306862511 && t == 6 then 28136180871187 else
  if A == 32260306862511 && t == 18 then 40970810292281 else
  if A == 115999826803497 && t == 6 then 120947341102261 else
  if A == 115999826803497 && t == 18 then 50457093187103 else
  if A == 33633085877937 && t == 18 then 2408244024103 else
  if A == 6003406773 && t == 18 then 73092219 else
  if A == 282160118331 && t == 6 then 183930043175 else
  if A == 282160118331 && t == 18 then 176498047349 else
  if A == 12132885088233 && t == 18 then 1624485694175 else
  if A == 11100299123277 && t == 18 then 438057606483 else
  if A == 8746963668261 && t == 18 then 38607206315 else
  if A == 1014575744637 && t == 6 then 816600831873 else
  if A == 1014575744637 && t == 18 then 1100335285891 else
  if A == 47685059997939 && t == 2 then 186987752734661 else
  if A == 47685059997939 && t == 6 then 180244821659471 else
  if A == 47685059997939 && t == 18 then 160016028433901 else
  if A == 43626757019391 && t == 18 then 13054509657865 else
  if A == 31451848083747 && t == 18 then 6478112333085 else
  if A == 1975120828317 && t == 18 then 340191290019 else
  if A == 7102030212459 && t == 18 then 446362300069 else
  if A == 294166931877 && t == 18 then 16072882283 else
  if A == 13825845798219 && t == 6 then 12541572827863 else
  if A == 13825845798219 && t == 18 then 95510265989 else
  if A == 49714211487213 && t == 6 then 41629827647569 else
  if A == 49714211487213 && t == 18 then 57416122456307 else
  if A == 2059168523139 && t == 18 then 861864407933 else
  if A == 96780920587533 && t == 6 then 85032777416625 else
  if A == 96780920587533 && t == 18 then 123699191978003 else
  if A == 100899257633811 && t == 18 then 25449051222285 else
  if A == 54030660957 && t == 18 then 15120744803 else
  if A == 2539441064979 && t == 6 then 590439521711 else
  if A == 2539441064979 && t == 18 then 1771318565133 else
  if A == 109195965794097 && t == 18 then 24565194654119 else
  if A == 99902692109493 && t == 18 then 28766322168187 else
  if A == 78722673014349 && t == 18 then 2192998109843 else
  if A == 9131181701733 && t == 6 then 12087236692409 else
  if A == 9131181701733 && t == 18 then 11882079329579 else
  if A == 17776087454853 && t == 18 then 6669897642827 else
  if A == 63918271912131 && t == 18 then 24335668455613 else
  if A == 2647502386893 && t == 18 then 1172488939987 else
  if A == 124432612183971 && t == 6 then 161142493117407 else
  if A == 124432612183971 && t == 18 then 144423970411421 else
  if A == 18532516708251 && t == 18 then 6103868493013 else
  if A == 162091982871 && t == 18 then 28200233761 else
  if A == 7618323194937 && t == 6 then 10005066572261 else
  if A == 7618323194937 && t == 18 then 9668786005423 else
  if A == 27393545105199 && t == 6 then 8341425903763 else
  if A == 27393545105199 && t == 18 then 25024277711289 else
  if A == 53328262364559 && t == 18 then 14279428121369 else
  if A == 7942507160679 && t == 18 then 1978681183729 else
  if A == 55597550124753 && t == 18 then 2170626364487 else
  if A == 1458827845839 && t == 18 then 79551539289 else
  if A == 68564908754433 && t == 6 then 78971168592381 else
  if A == 68564908754433 && t == 18 then 53770969675255 else
  if A == 71482564446111 && t == 18 then 2518750759081 else
  if A == 4376483537517 && t == 18 then 1541927800179 else
  if A == 39388351837653 && t == 18 then 2409063631003 else
  if A == 118165055512959 && t == 18 then 21035203423625 else
  0

private def witness59 (A t : ℕ) : ℕ :=
  if A == 2512063827 && t == 18 then 512313933 else
  if A == 148211765793 && t == 6 then 59588553309 else
  if A == 148211765793 && t == 18 then 178765659927 else
  if A == 8744494181787 && t == 18 then 2381563169493 else
  if A == 6373105929099 && t == 18 then 1794418637509 else
  if A == 4644806016123 && t == 18 then 1606703163317 else
  if A == 4594564739583 && t == 18 then 332068057097 else
  if A == 74836893470157 && t == 18 then 3124382001363 else
  if A == 424538786763 && t == 6 then 556703775319 else
  if A == 424538786763 && t == 18 then 554849169157 else
  if A == 25047788419017 && t == 2 then 6466152426887 else
  if A == 25047788419017 && t == 6 then 19398457280661 else
  if A == 25047788419017 && t == 18 then 58195371841983 else
  if A == 18255167830809 && t == 18 then 4341912601999 else
  if A == 13160702389653 && t == 18 then 2971881542747 else
  if A == 71747054962947 && t == 6 then 24174195933951 else
  if A == 71747054962947 && t == 18 then 72522587801853 else
  if A == 7536191481 && t == 18 then 1050264431 else
  if A == 444635297379 && t == 6 then 24728921631 else
  if A == 444635297379 && t == 18 then 74186764893 else
  if A == 26233482545361 && t == 18 then 2420751756871 else
  if A == 19119317787297 && t == 18 then 7250868969367 else
  if A == 13934418048369 && t == 18 then 5687931582439 else
  if A == 13783694218749 && t == 18 then 395912048835 else
  if A == 1273616360289 && t == 6 then 153039445533 else
  if A == 1273616360289 && t == 18 then 459118336599 else
  if A == 75143365257051 && t == 2 then 129679803115309 else
  if A == 75143365257051 && t == 6 then 90385447492999 else
  if A == 75143365257051 && t == 18 then 271156342478997 else
  if A == 54765503492427 && t == 18 then 18107588787333 else
  if A == 39482107168959 && t == 18 then 1375160278729 else
  if A == 67825723329 && t == 18 then 16118584759 else
  if A == 4001717676411 && t == 6 then 4275157581543 else
  if A == 4001717676411 && t == 18 then 2188242570421 else
  if A == 125409762435321 && t == 18 then 12931001308271 else
  if A == 124053247968741 && t == 18 then 29103149656171 else
  if A == 11462547242601 && t == 6 then 9887074470517 else
  if A == 11462547242601 && t == 18 then 14423954194271 else
  if A == 203477169987 && t == 18 then 18491967293 else
  if A == 12005153029233 && t == 6 then 3619650335309 else
  if A == 12005153029233 && t == 18 then 10858951005927 else
  if A == 34387641727803 && t == 6 then 45085493890599 else
  if A == 34387641727803 && t == 18 then 43804984814197 else
  if A == 1831294529883 && t == 18 then 668515005077 else
  if A == 108046377263097 && t == 6 then 49175348947237 else
  if A == 108046377263097 && t == 18 then 3860180573039 else
  if A == 5493883589649 && t == 18 then 1088030530439 else
  if A == 49444952306841 && t == 18 then 20040675484431 else
  0

private def witness (s A t : ℕ) : ℕ :=
  if s == 47 then witness47 A t else witness59 A t

private def barred (s A S t : ℕ) : Bool :=
  let g := (4*S).gcd (2*A)
  let R := witness s A t
  let L := (4*S)/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % (4*S) == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected s T ((2*A*T+t) / S)))

private lemma barred_sound {s A S t T W : ℕ} (h : barred s A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W) (he : 4 ∣ W)
    (hok : rejected s T W ≠ true) : False := by
  have hm : 4*S ∣ 2*A*T+t := by
    rw [hd, mul_comm 4]
    exact Nat.mul_dvd_mul (dvd_refl _) he
  have hg : (4*S).gcd (2*A) ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (4*S) (2*A)) T)).mp
      (dvd_trans (Nat.gcd_dvd_left (4*S) (2*A)) hm)
  simp only [barred, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false,
    Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨hr,hr'⟩,hn⟩ := h
  have hpos : 0 < 4*S := by
    by_contra! hm
    rw [show 4*S = 0 by omega, Nat.zero_div] at hr
    omega
  have hx : 2*A*T+t ≡ 2*A*witness s A t+t [MOD 4*S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := (4*S) / (4*S).gcd (2*A)
  have hy := Nat.ModEq.cancel_left_div_gcd hpos (Nat.ModEq.add_right_cancel' t hx)
  change T % L = witness s A t % L at hy
  rw [Nat.mod_eq_of_lt hr] at hy
  have hw : witness s A t ≤ T := by rw [← hy]; exact Nat.mod_le _ _
  rw [Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hn
  have hsmall := hn.resolve_left
    (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hT))
  have hcap : T ≤ 10^21 / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hT.le)
  have hj : T/L < 10^21 / A / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hcap)
  have hh := hsmall (T/L) (List.mem_range.mpr hj)
  have hval : witness s A t + L * (T/L) = T := by rw [← hy, Nat.mod_add_div]
  change (Nat.ble (10^21) (A * (witness s A t + L*(T/L))) ||
    rejected s (witness s A t + L*(T/L)) ((2*A*(witness s A t + L*(T/L))+t)/S)) = true at hh
  rw [hval, hd, Nat.mul_div_cancel_left _ (by omega : 0 < S), Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok (hh.resolve_left (not_le_of_gt hT))

private def inspect (s u v w x y z : ℕ) : Bool :=
  let A := initial s u v w x y z
  let S := sumInitial s u v w x y z
  (w == 1) || Nat.ble (10^21) (7284585 * A) || gaps.all (barred s A S)

private def row (s u v w x : ℕ) : Bool :=
  Nat.ble (10^21) (7284585 * initial 47 u v w x 1 1) ||
    (List.range 4).all fun m =>
      (List.range 4).all fun n => inspect s u v w x (m+1) (n+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma tableFirst : ∀ j : Fin 8, ∀ k : Fin 6, ∀ l : Fin 4,
    row 47 3 (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma tableOther : ∀ i : Fin 12, ∀ j : Fin 8, ∀ k : Fin 6, ∀ l : Fin 4,
    row 47 (i.val+4) (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma table47 (i : Fin 13) (j : Fin 8) (k : Fin 6) (l : Fin 4) :
    row 47 (i.val+3) (j.val+1) (k.val+1) (l.val+1) = true := by
  by_cases h : i.val = 0
  · rw [h]
    exact tableFirst j k l
  · have hl := tableOther ⟨i.val-1, by omega⟩ j k l
    change row 47 (i.val-1+4) _ _ _ = true at hl
    rwa [show i.val-1+4 = i.val+3 by omega] at hl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma table59 : ∀ i : Fin 13, ∀ k : Fin 6, ∀ l : Fin 4,
    row 59 (i.val+3) 1 (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma bounds {s u v w x y z : ℕ}
    (hcase : s = 47 ∨ s = 59 ∧ v = 1)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 7284585 * initial s u v w x y z < 10^21) :
    u ≤ 15 ∧ v ≤ 8 ∧ w ≤ 6 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 ∧
    456386534835 * core u v w < 10^21 ∧ inspect s u v w x y z = true := by
  have hlo : 47 ≤ s := by omega
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      7284585 * initial 47 a b c d e f < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) hf))
  have hi : u ≤ 15 ∧ v ≤ 8 ∧ w ≤ 6 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (not_le_of_gt (low h hv hw hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu h hw hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv h hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw h hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx h hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx hy h)) (by decide)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hi
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_⟩
  · have hmin := low (le_refl _) (le_refl _) (le_refl _) hx hy hz
    unfold initial at hmin
    unfold core
    simp only [pow_one] at hmin
    omega
  · have ht : row s u v w x = true := by
      rcases hcase with rfl | ⟨rfl, rfl⟩
      · have hrow := table47 ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩ ⟨x-1, by omega⟩
        simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
          Nat.sub_add_cancel hw, Nat.sub_add_cancel hx] using hrow
      · have hrow := table59 ⟨u-3, by omega⟩ ⟨w-1, by omega⟩ ⟨x-1, by omega⟩
        simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hw, Nat.sub_add_cancel hx] using hrow
    simp only [row, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at ht
    have hmin := low (le_refl _) (le_refl _) (le_refl _) (le_refl _) hy hz
    have hs := (ht.resolve_left (not_le_of_gt hmin)) (y-1) (List.mem_range.mpr (by omega))
      (z-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hy, Nat.sub_add_cancel hz] using hs

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- Earlier prime powers are large enough to apply the interval extension
at each subsequent prime, since otherwise the number exceeds the bound. -/
set_option maxHeartbeats 600000 in
private lemma sizes {s a p q r u v w x y z i j k l : ℕ}
    (hlo : 47 ≤ s) (hhi : s ≤ 67) (ha : 49 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21) :
    7284585 * initial s u v w x y z < 10^21 ∧ (w = 1 ∨ i+j+k+l ≤ 6) ∧
    60 * (31+1) ≤ 3^u * 7^v * 13^w ∧ 60 * (43+1) ≤ 3^u * 7^v * 13^w * 31^x ∧
    60 * (s+1) ≤ 3^u * 7^v * 13^w * 31^x * 43^y ∧
    60 * (a+1) ≤ initial s u v w x y z ∧
    60 * (p+1) ≤ initial s u v w x y z * a^i ∧
    60 * (q+1) ≤ initial s u v w x y z * a^i * p^j ∧
    60 * (r+1) ≤ initial s u v w x y z * a^i * p^j * q^k := by
  unfold value at bound
  have ha' : a ≤ a^i := grows (by omega) hi
  have hp' : p ≤ p^j := grows (by omega) hj
  have hq' : q ≤ q^k := grows (by omega) hk
  have hr' : r ≤ r^l := grows (by omega) hl
  have hd : 27 * 7 * 13 ≤ 3^u * 7^v * 13^w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hv)) (grows (by decide) hw)
  have he : 27 * 7 * 13 * 31 ≤ 3^u * 7^v * 13^w * 31^x :=
    Nat.mul_le_mul hd (grows (by decide) hx)
  have hf : 27 * 7 * 13 * 31 * 43 ≤ 3^u * 7^v * 13^w * 31^x * 43^y :=
    Nat.mul_le_mul he (grows (by decide) hy)
  have hA : 153933507 ≤ initial s u v w x y z :=
    Nat.mul_le_mul hf (hlo.trans (grows (by omega) hz))
  have hB : 153933507 * 49 ≤ initial s u v w x y z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 153933507 * 49 * 51 ≤ initial s u v w x y z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 153933507 * 49 * 51 * 53 ≤ initial s u v w x y z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc : initial s u v w x y z * 49 * 51 * 53 * 55 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have h13 : 27 * 7 * 13^2 ≤ 3^u * 7^v * 13^w :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
        (grows (by decide) hv)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hA' : 2001135591 ≤ initial s u v w x y z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h13 (grows (by decide : 0 < 31) hx))
        (grows (by decide : 0 < 43) hy)) (hlo.trans (grows (by omega) hz))
    have h1 : 2001135591 * 49^(i+j+k+l) ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l := by
      simp only [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hA' (Nat.pow_le_pow_left ha _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    have h2 := Nat.mul_le_mul_left 2001135591
      (Nat.pow_le_pow_right (by decide : 0 < 49) (show 7 ≤ i+j+k+l by omega))
    exact (not_le_of_gt bound) ((by decide : 10^21 ≤ 2001135591 * 49^7).trans (h2.trans h1))
  · by_contra! h
    have h1 : 153933507 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 153933507 * 49 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 153933507 * 49 * 51 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 153933507 * 49 * 51 * 53 * 100000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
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

private lemma excess {s a p q r : ℕ} (hlo : 47 ≤ s)
    (ha : 49 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k l : ℕ) :
    2 * (total s a p q r u v w x y z i j k l - 2 * value s a p q r u v w x y z i j k l) ≤
      value s a p q r u v w x y z i j k l := by
  have hb {m : ℕ} (h : 31 ≤ m) := sigma_bound (b := 30) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) u)
        (sigma_bound (p := 7) (b := 6) (by decide) v))
      (sigma_bound (p := 13) (b := 12) (by decide) w))
      (hb (m := 31) (by decide) x)) (hb (m := 43) (by decide) y))
      (hb (m := s) (by omega) z)) (hb (m := a) (by omega) i))
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k)) (hb (m := r) (by omega) l)
  have he : 2 * 6 * 12 * 30^7 * total s a p q r u v w x y z i j k l ≤
      3 * 7 * 13 * 31^7 * value s a p q r u v w x y z i j k l := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tail_sound {s a p q r i j k l : ℕ} (oa : Odd a) (hlo : 47 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    rejected s (a^i * p^j * q^k * r^l)
      (sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l) ≠ true := by
  let T := a^i * p^j * q^k * r^l
  let W := sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l
  intro h
  change rejected s T W = true at h
  simp only [rejected, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  have hn {m : ℕ} (hpr : m.Prime) (hm : m < 47) : T % m ≠ 0 := by
    have hd : ¬ m ∣ T :=
      ndvd_mul2 hpr (ndvd_mul2 hpr (ndvd_mul2 hpr (ndvd_pow hpr pa (by omega))
        (ndvd_pow hpr pp (by omega))) (ndvd_pow hpr pq (by omega))) (ndvd_pow hpr pr (by omega))
    exact fun he => hd (Nat.dvd_of_mod_eq_zero he)
  rcases h with ((h3 | h7) | h13) | ⟨hb,hno⟩
  · exact hn (m := 3) (by decide) (by decide) h3
  · exact hn (m := 7) (by decide) (by decide) h7
  · exact hn (m := 13) (by decide) (by decide) h13
  have h0 : a ≤ a^i := grows (by omega) hi
  have h1 : p ≤ p^j := grows (by omega) hj
  have h2 : q ≤ q^k := grows (by omega) hk
  have h3 : r ≤ r^l := grows (by omega) hl
  have hpow : a^4 ≤ T := by
    rw [show a^4 = a*a*a*a by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega)) (by omega)) (by omega)
  have halt : a < 850 := by
    by_contra! he
    exact (not_le_of_gt hb) ((Nat.pow_le_pow_left he 4).trans hpow)
  have hn : a^i ∣ T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hw : sigmaPE a i ∣ W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd : a ∣ T := dvd_trans (dvd_pow_self _ (by omega)) hn
  have hx : possible s a T W = true := by
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨⟨ha,hd⟩,?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · left
      left
      rwa [h, show sigmaPE a 1 = a+1 by simp [sigmaPE, add_comm]] at hw
    · left
      right
      rw [h] at hn hw
      rw [show sigmaPE a 2 = a^2+a+1 by simp [sigmaPE]; ring] at hw
      exact ⟨hn,hw⟩
    · exact Or.inr (dvd_trans (pow_dvd_pow a h) hn)
  let n := a / 2 / 25
  have hmem : a ∈ group n := by
    have odd := Nat.odd_iff.mp oa
    have avoid {d : ℕ} (pd : d.Prime) (h : d < 49) : a % d ≠ 0 :=
      fun he => (show d ≠ a by omega) ((Nat.prime_dvd_prime_iff_eq pd pa).mp (Nat.dvd_of_mod_eq_zero he))
    simp only [group, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true,
      Nat.ble_eq, bne_iff_ne]
    refine ⟨⟨a / 2 % 25, by omega, ?_⟩, ⟨⟨⟨by omega, avoid (by decide) (by decide)⟩,
      avoid (by decide) (by decide)⟩, avoid (by decide) (by decide)⟩⟩
    unfold n
    omega
  have hg : T.gcd (group n).prod ≠ 1 := by
    intro h
    have hd' := Nat.dvd_gcd hd (List.dvd_prod hmem)
    rw [h] at hd'
    exact pa.not_dvd_one hd'
  have hex : (List.range 17).any (fun n =>
      T.gcd (group n).prod != 1 && (group n).any fun m => possible s m T W) = true := by
    refine List.any_eq_true.mpr ⟨n, List.mem_range.mpr (by unfold n; omega), ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hg, List.any_eq_true.mpr ⟨a,hmem,hx⟩⟩
  simp only [hex, Bool.not_true, Bool.false_eq_true] at hno

private lemma divStart {s a p q r u v w x y z i j k l : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    2457 ∣ value s a p q r u v w x y z i j k l := by
  have h : 3^3 * 7^1 * 13^1 ∣ 3^u * 7^v * 13^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu)
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ hw)
  have hd : 2457 ∣ initial s u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma exclude {s a p q r u v w x y z i j k l t : ℕ} (hlo : 47 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r) (h1 : w = 1 ∨ i+j+k+l ≤ 6)
    (h7 : 7 ∣ value s a p q r u v w x y z i j k l)
    (hc : 7284585 * initial s u v w x y z < 10^21) (hs : inspect s u v w x y z = true)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (ht : 2 * value s a p q r u v w x y z i j k l + t = total s a p q r u v w x y z i j k l) :
    t ∉ gaps := by
  have hodd {m : ℕ} (hm : Odd m) : 2 ∣ sigmaPE m 1 := by
    rw [Nat.odd_iff] at hm
    change 2 ∣ 1 + m^1
    rw [pow_one]
    omega
  intro hg
  have hne : w ≠ 1 := by
    intro hw
    have h7t : 7 ∣ total s a p q r u v w x y z i j k l := by
      unfold total sumInitial
      rw [hw]
      have hs13 : 7 ∣ sigmaPE 13 1 := by decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs13 _) _) _) _) _) _) _) _
    have h7g : 7 ∣ t :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right h7 2)).mp (by rw [ht]; exact h7t)
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hg
    omega
  have hsum := h1.resolve_left hne
  have hd : 4 ∣ sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l := by
    rw [mul_assoc (sigmaPE a i * sigmaPE p j)]
    by_cases hx : i = 1 ∨ j = 1
    · by_cases hy : k = 1 ∨ l = 1
      · have h2 : 2 ∣ sigmaPE a i * sigmaPE p j := by
          rcases hx with rfl | rfl
          · exact dvd_mul_of_dvd_left (hodd oa) _
          · exact dvd_mul_of_dvd_right (hodd op) _
        have h3 : 2 ∣ sigmaPE q k * sigmaPE r l := by
          rcases hy with rfl | rfl
          · exact dvd_mul_of_dvd_left (hodd oq) _
          · exact dvd_mul_of_dvd_right (hodd orr) _
        exact Nat.mul_dvd_mul h2 h3
      · rw [show i = 1 by omega, show j = 1 by omega]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (hodd oa) (hodd op)) _
    · rw [show k = 1 by omega, show l = 1 by omega]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (hodd oq) (hodd orr)) _
  simp only [inspect, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, List.all_eq_true] at hs
  have hh := not_le_of_gt hc
  have hb := hs.resolve_left (fun h => h.elim hne hh) t hg
  refine barred_sound (T := a^i * p^j * q^k * r^l) hb (by unfold initial; have : 0 < s := (by omega); positivity) ?_ ?_ hd
    (tail_sound oa hlo pa pp pq pr ha hp hq hr hi hj hk hl)
  · simpa only [value, mul_assoc] using bound
  · simpa only [value, total, mul_assoc] using ht

set_option maxHeartbeats 900000 in
theorem notWeird {s a p q r u v w x y z i j k l : ℕ}
    (pz : s.Prime) (hcase : s = 47 ∨ s = 59 ∧ v = 1)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (weird : (value s a p q r u v w x y z i j k l).Weird) : False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 13 := by decide
  have px : Nat.Prime 31 := by decide
  have py : Nat.Prime 43 := by decide
  have hlo : 47 ≤ s := by omega
  have hhi : s ≤ 67 := by omega
  have hspos := pz.pos
  have hnv : ¬ 7 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 13 ∣ 3^u * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 31 ∣ 3^u * 7^v * 13^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 43 ≤ b) :
      ¬ b ∣ 3^u * 7^v * 13^w * 31^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ s ∣ 3^u * 7^v * 13^w * 31^x * 43^y :=
    ndvd_mul2 pz (hbase pz (by omega)) (ndvd_pow pz py (by omega))
  have hinit {b : ℕ} (pb : b.Prime) (hb : s+2 ≤ b) : ¬ b ∣ initial s u v w x y z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pz (by omega))
  have hna := hinit pa ha
  have hnew {b : ℕ} (pb : b.Prime) (hb : a < b) :
      ¬ b ∣ initial s u v w x y z * a^i :=
    ndvd_mul2 pb (hinit pb (by omega)) (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega)
  have hnq : ¬ q ∣ initial s u v w x y z * a^i * p^j :=
    ndvd_mul2 pq (hnew pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ initial s u v w x y z * a^i * p^j * q^k :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value s a p q r u v w x y z i j k l
  let t := total s a p q r u v w x y z i j k l
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna]
    unfold initial sumInitial
    rw [sig_mul_pow pz hnz, sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw,
      sig_mul_pow pv hnv, sum_divisors_prime_pow_eq_sigmaPE pu]
  have hao := pa.pos
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hn : 0 < n := by unfold n value initial; positivity
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨cap, h1, cx, cy, cz, ca, cp, cq, cr⟩ :=
    sizes hlo hhi (by omega) hp hq hr hu hv hw hx hy hz hi hj hk hl bound
  obtain ⟨umax, vmax, wmax, _, _, _, hcap, ht⟩ := bounds hcase hu hv hw hx hy hz cap
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 30
    · have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 2457) (divStart hu hv hw)
      exact tiny (divStart hu hv hw) hn hgap (exclude hlo pa pp pq pr ha hp hq hr
        hi hj hk hl oa op oq orr h1 h7 cap ht bound
        (Nat.add_sub_of_le hab.le))
    · have h0 := coreFull hu umax hv vmax hw wmax hcap
      have hb := extend (by positivity) px hnx cx h0 x
      have hc := extend (by positivity) py hny cy hb y
      have hd := extend (by positivity) pz hnz cz hc z
      have he := extend (by unfold initial; positivity) pa hna ca hd i
      have hf := extend (by unfold initial; positivity) pp hnp cp he j
      have hg := extend (by unfold initial; positivity) pq hnq cq hf k
      exact extend (by unfold initial; positivity) pr hnr cr hg l (t-2*n) (by omega)
        (excess hlo (by omega) hp hq hr u v w x y z i j k l)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird7x13x31x43

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2
  intro closes
  have allCases : ∀ (s : ℕ) (fixed : Bool),
      (s = 47 ∨ s = 59 ∧ fixed = true) →
      closes [(3, 3, false), (7, 1, fixed), (13, 1, false), (31, 1, false),
        (43, 1, false), (s, 1, false)] (s+2) 4 (10 ^ 21) := by
    intro s fixed hcase xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨g,x⟩, _ |
      ⟨⟨f,y⟩, _ | ⟨⟨m,z⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv, hv'⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩,
      ⟨-, rfl, hy'⟩, ⟨pz, hsm, hz⟩⟩ := hx
    subst m
    rcases ys with _ | ⟨⟨a,i⟩, _ | ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ | ⟨⟨r,l⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨ha, -, pa, oa, hi, ⟨hp, -, pp, op, hj, ⟨hq, -, pq, oq, hk, ⟨hr, -, pr, orr, hl, -⟩⟩⟩⟩ := hy
    have choice : s = 47 ∨ s = 59 ∧ v = 1 := by
      rcases hcase with h | ⟨h1,h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1,(hv' h2).symm⟩
    suffices h : ∀ N : ℕ, N = OddWeird7x13x31x43.value s a p q r u v w x y z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird7x13x31x43.value, OddWeird7x13x31x43.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird7x13x31x43.notWeird pz choice pa pp pq pr oa op oq orr ha hp hq hr
      hu hv hw hx' hy' hz hi hj hk hl hN hweird
  exact ⟨allCases 47 false (by decide), allCases 59 true (by decide)⟩
