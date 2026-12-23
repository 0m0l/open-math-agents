import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
# Odd weird numbers divisible by 3³ · 7 · 23 · 29 · 31

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Here the sixth prime is 41, 47 or 59. In the last case the exponent
of 7 is fixed at one. All three cases share a single argument.
Write n = A T where A contains the first six prime powers. At least
one of the last four primes has exponent one, so 2 σ(A) divides σ(n).
For each small excess t = σ(n) − 2n missed by the divisors of 3³ · 7 · 23,
the congruence 2 A T + t ≡ 0 modulo 2 σ(A) leaves finitely many T.
Each retained T forces the least prime divisor a of T below 180 by
the abundance ratio. Check a | T and split its exponent into one,
two, or at least three. The first two require a corresponding factor
of σ(T). The kernel verifies all residues and exclusions.

For larger excesses, first establish an interval of subset sums for
3^u 7^v 23^w and then extend it one prime power at a time.
@AndrewRegnier introduced this step in #252717 and split it into
three cases in #255538. The further split of the 47 case is 45632a830bb3.
The interval and divisor-sum lemmas adapt @sturdy4days' cases from
receipts 96548 and 96288, building on @tic-top's 311 case.
-/

namespace OddWeird7x23x29x31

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

private def core (u v w : ℕ) := 3^u * 7^v * 23^w

private def candidate (u v w : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j =>
      (List.range (w+1)).map fun k => 3^i * 7^j * 23^k
  (ds.filter (fun x => Nat.blt x (core u v w))).foldr put []

private def checkCore (u v w : ℕ) : Bool :=
  let a := core u v w
  let l := candidate u v w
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
set_option maxHeartbeats 5000000 in
private lemma lowCores : ∀ i : Fin 7, ∀ j : Fin 8, ∀ k : Fin 5,
    164254945995 * core (i.val+3) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+3) (j.val+1) (k.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma highCores : ∀ i : Fin 6, ∀ j : Fin 8, ∀ k : Fin 5,
    164254945995 * core (i.val+10) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+10) (j.val+1) (k.val+1) = true := by
  decide +kernel

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 15)
    (hv : 1 ≤ v) (hv' : v ≤ 8) (hw : 1 ≤ w) (hw' : w ≤ 5)
    (hcap : 164254945995 * core u v w < 10^21) : Full (core u v w) := by
  have hpos : 0 < core u v w := by unfold core; positivity
  have h : checkCore u v w = true := by
    by_cases hlow : u ≤ 9
    · have ht := lowCores ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw] at ht
      exact ht hcap
    · have ht := highCores ⟨u-10, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      simp only [Nat.sub_add_cancel (show 10 ≤ u by omega), Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw] at ht
      exact ht hcap
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small : List ℕ := [27,23,21,9,7,3,1]

private def gaps : List ℕ := [2,5,6,14,15,18]

private lemma tiny {n t : ℕ} (hd : 4347 ∣ n) (hn : 0 < n)
    (h : t < 40) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 4347 4347 small = true := by decide +kernel
  have h2 : ∀ j : Fin 40, j.val ∉ gaps →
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

private def initial (s u v w x y z : ℕ) : ℕ :=
  3^u * 7^v * 23^w * 29^x * 31^y * s^z

private def sumInitial (s u v w x y z : ℕ) : ℕ :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 23 w * sigmaPE 29 x * sigmaPE 31 y * sigmaPE s z

private def value (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  initial s u v w x y z * a^i * p^j * q^k * r^l

private def total (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  sumInitial s u v w x y z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private def possible (s a T W : ℕ) : Bool :=
  Nat.ble (s+2) a && (T % a == 0) && ((W % (a+1) == 0) ||
    ((T % (a^2) == 0) && (W % (a^2+a+1) == 0)) || (T % (a^3) == 0))

private def rejected (s T W : ℕ) : Bool :=
  (T % 3 == 0) || (Nat.blt (180^4*T) (179^4*W) &&
    !((List.range 90).any (fun m => possible s (2*m+1) T W)))

private def witness41 (A t : ℕ) : ℕ :=
  if A == 6569268993 && t == 18 then 617828087 else
  if A == 11042941177233 && t == 18 then 1935502577927 else
  if A == 6313067502273 && t == 18 then 897539907767 else
  if A == 195705092570463 && t == 18 then 29363594289257 else
  if A == 190508800797 && t == 6 then 13176062561 else
  if A == 190508800797 && t == 18 then 39528187683 else
  if A == 5905772824707 && t == 18 then 618949695613 else
  if A == 183078957565917 && t == 6 then 39337886492321 else
  if A == 183078957565917 && t == 18 then 118013659476963 else
  if A == 5524755223113 && t == 18 then 761698975807 else
  if A == 160217901470277 && t == 6 then 71845484949081 else
  if A == 160217901470277 && t == 18 then 8742826298123 else
  if A == 4381702418331 && t == 14 then 747885685243 else
  if A == 3475143297297 && t == 18 then 301607303303 else
  if A == 100779155621613 && t == 6 then 54655823391569 else
  if A == 100779155621613 && t == 18 then 33651019973107 else
  if A == 79928295837831 && t == 6 then 23304728375387 else
  if A == 79928295837831 && t == 18 then 18296126578961 else
  if A == 1333561605579 && t == 18 then 244940904709 else
  if A == 321894180657 && t == 18 then 38813949863 else
  if A == 9334931239053 && t == 6 then 349017196849 else
  if A == 9334931239053 && t == 18 then 1047051590547 else
  if A == 214703418498219 && t == 14 then 34255947898347 else
  if A == 170282021567553 && t == 18 then 34173803925047 else
  if A == 2253259264599 && t == 18 then 70145338209 else
  if A == 65344518673371 && t == 6 then 10934444506887 else
  if A == 65344518673371 && t == 18 then 32803333520661 else
  if A == 19707806979 && t == 18 then 2946569469 else
  if A == 33128823531699 && t == 18 then 7091097544109 else
  if A == 18939202506819 && t == 18 then 3603270197309 else
  if A == 571526402391 && t == 6 then 120160565451 else
  if A == 571526402391 && t == 18 then 360481696353 else
  if A == 17717318474121 && t == 18 then 3088748425599 else
  if A == 16574265669339 && t == 18 then 2204967149589 else
  if A == 13145107254993 && t == 14 then 1513912903081 else
  if A == 10425429891891 && t == 18 then 873557190701 else
  if A == 4000684816737 && t == 18 then 728875092567 else
  if A == 965682541971 && t == 18 then 45284436621 else
  if A == 28004793717159 && t == 6 then 526139223483 else
  if A == 28004793717159 && t == 18 then 1578417670449 else
  if A == 6759777793797 && t == 18 then 974707145163 else
  if A == 196033556020113 && t == 6 then 68211390958509 else
  if A == 196033556020113 && t == 18 then 74424911027719 else
  if A == 39435321764979 && t == 14 then 9296259708643 else
  if A == 177370262811 && t == 18 then 18559033941 else
  if A == 170452822561371 && t == 18 then 36783073788821 else
  if A == 5143737621519 && t == 6 then 803240978227 else
  if A == 5143737621519 && t == 18 then 2409722934681 else
  if A == 159455866267089 && t == 18 then 7687037207943 else
  if A == 149168391024051 && t == 18 then 6355700116141 else
  if A == 118305965294937 && t == 14 then 1024780249761 else
  if A == 93828869027019 && t == 18 then 16189206800389 else
  if A == 36006163350633 && t == 18 then 7662801292127 else
  if A == 8691142877739 && t == 18 then 611968692069 else
  if A == 60838000144173 && t == 18 then 7830097593907 else
  if A == 1596332365299 && t == 18 then 247001221869 else
  if A == 46293638593671 && t == 6 then 9221987015771 else
  if A == 46293638593671 && t == 18 then 27665961047313 else
  if A == 78220285899651 && t == 18 then 17233377129341 else
  if A == 4788997095897 && t == 18 then 978518695503 else
  if A == 138880915781013 && t == 6 then 45247554418377 else
  if A == 138880915781013 && t == 18 then 45000614298715 else
  if A == 129302921589219 && t == 18 then 23116827764189 else
  0

private def witness47 (A t : ℕ) : ℕ :=
  if A == 8632668177 && t == 18 then 1448187783 else
  if A == 8295994118097 && t == 18 then 399050034503 else
  if A == 5326539939 && t == 18 then 946552989 else
  if A == 250347377133 && t == 6 then 24588346449 else
  if A == 250347377133 && t == 18 then 73765039347 else
  if A == 11766326725251 && t == 18 then 1371023919741 else
  if A == 7760768691123 && t == 18 then 992821430957 else
  if A == 5118804881379 && t == 18 then 397662536669 else
  if A == 158682951322749 && t == 18 then 24820143254659 else
  if A == 7260073936857 && t == 18 then 110495888463 else
  if A == 4479620088699 && t == 18 then 489037987509 else
  if A == 210542144168853 && t == 6 then 65333666746569 else
  if A == 210542144168853 && t == 18 then 60558974808667 else
  if A == 5757989674059 && t == 14 then 1157797110347 else
  if A == 4566681465633 && t == 18 then 28918114327 else
  if A == 2817739627731 && t == 18 then 466754406861 else
  if A == 132433762503357 && t == 6 then 49455523462721 else
  if A == 132433762503357 && t == 18 then 63014211680963 else
  if A == 2234759015097 && t == 18 then 281606137903 else
  if A == 105033673709559 && t == 6 then 16220032000683 else
  if A == 105033673709559 && t == 18 then 48660096002049 else
  if A == 64808011437813 && t == 6 then 8138105966569 else
  if A == 64808011437813 && t == 18 then 24414317899707 else
  if A == 1752431639931 && t == 18 then 300988948661 else
  if A == 423000740673 && t == 18 then 92212141367 else
  if A == 261000457011 && t == 18 then 53583067181 else
  if A == 12267021479517 && t == 6 then 7342710865441 else
  if A == 12267021479517 && t == 18 then 5923913972323 else
  if A == 219501384346251 && t == 18 then 7652039436741 else
  if A == 223767391816017 && t == 18 then 9919934554823 else
  if A == 138069241758819 && t == 18 then 4467269072989 else
  if A == 109503191739753 && t == 18 then 11284721137247 else
  if A == 2961005184711 && t == 18 then 18885049681 else
  if A == 1827003199077 && t == 18 then 305622012203 else
  if A == 85869150356619 && t == 6 then 38853611914903 else
  if A == 85869150356619 && t == 18 then 3791044830149 else
  if A == 25898004531 && t == 18 then 2840120621 else
  if A == 24887982354291 && t == 18 then 103372096621 else
  if A == 15979619817 && t == 18 then 229894879 else
  if A == 751042131399 && t == 6 then 277941777435 else
  if A == 751042131399 && t == 18 then 346672718929 else
  if A == 35298980175753 && t == 18 then 7458383020927 else
  if A == 23282306073369 && t == 18 then 428110983631 else
  if A == 15356414644137 && t == 18 then 1734175921823 else
  if A == 21780221810571 && t == 18 then 231432308421 else
  if A == 13438860266097 && t == 18 then 907133670631 else
  if A == 17273969022177 && t == 14 then 2506321155609 else
  if A == 13700044396899 && t == 18 then 1863350185309 else
  if A == 8453218883193 && t == 18 then 518625406447 else
  if A == 6704277045291 && t == 18 then 1156387851621 else
  if A == 194424034313439 && t == 6 then 100476845517475 else
  if A == 194424034313439 && t == 18 then 48844172845033 else
  if A == 5257294919793 && t == 18 then 180011981287 else
  if A == 1269002222019 && t == 18 then 63864121789 else
  if A == 783001371033 && t == 18 then 92543117327 else
  if A == 36801064438551 && t == 6 then 13854725147147 else
  if A == 36801064438551 && t == 18 then 17206544772641 else
  if A == 8883015554133 && t == 18 then 1306405981467 else
  if A == 5481009597231 && t == 18 then 688123692473 else
  if A == 51821907066531 && t == 14 then 5129227675827 else
  if A == 233082040779 && t == 18 then 34746836229 else
  if A == 223991841188619 && t == 18 then 42857787650629 else
  if A == 143816578353 && t == 18 then 418774439 else
  if A == 6759379182591 && t == 6 then 1645330336771 else
  if A == 6759379182591 && t == 18 then 535513271305 else
  if A == 209540754660321 && t == 18 then 7580595735575 else
  if A == 138207731797233 && t == 18 then 21456121543527 else
  if A == 196021996295139 && t == 18 then 28294658238429 else
  if A == 120949742394873 && t == 18 then 8136766097775 else
  if A == 155465721199593 && t == 14 then 18884891721105 else
  if A == 123300399572091 && t == 18 then 1682385842101 else
  if A == 76078969948737 && t == 18 then 2536721763383 else
  if A == 60338493407619 && t == 18 then 3519761031549 else
  if A == 47315654278137 && t == 18 then 4634139554159 else
  if A == 11421019998171 && t == 18 then 469843206421 else
  if A == 7047012339297 && t == 18 then 876658294103 else
  if A == 79947139987197 && t == 18 then 6084667308803 else
  if A == 49329086375079 && t == 18 then 7320194868273 else
  if A == 699246122337 && t == 18 then 45556448343 else
  if A == 431449735059 && t == 18 then 9948157069 else
  if A == 20278137547773 && t == 6 then 8863588328449 else
  if A == 20278137547773 && t == 18 then 179846441987 else
  if A == 181015480222857 && t == 18 then 32485612814463 else
  if A == 141946962834411 && t == 18 then 22191998983461 else
  if A == 34263059994513 && t == 18 then 3617973676807 else
  if A == 21141037017891 && t == 18 then 4551001571101 else
  if A == 147987259125237 && t == 18 then 8155999418043 else
  if A == 2097738367011 && t == 18 then 49575662621 else
  if A == 1294349205177 && t == 18 then 57696033839 else
  if A == 60834412643319 && t == 6 then 7940127125163 else
  if A == 60834412643319 && t == 18 then 23820381375489 else
  if A == 102789179983539 && t == 18 then 14445902308269 else
  if A == 63423111053673 && t == 18 then 6466948803167 else
  if A == 6293215101033 && t == 18 then 319688831327 else
  if A == 3883047615531 && t == 18 then 393879259493 else
  if A == 182503237929957 && t == 6 then 88067510678073 else
  if A == 182503237929957 && t == 18 then 26472056706731 else
  if A == 190269333161019 && t == 18 then 29999227593589 else
  if A == 169916807727891 && t == 18 then 4009137205261 else
  if A == 104842285619337 && t == 18 then 5374123029631 else
  0

private def witness59 (A t : ℕ) : ℕ :=
  if A == 13603584393 && t == 18 then 2666466687 else
  if A == 47354077272033 && t == 18 then 7114061312727 else
  if A == 13073044601673 && t == 18 then 2267213979967 else
  if A == 6686507583 && t == 18 then 183215177 else
  if A == 394503947397 && t == 6 then 58266452761 else
  if A == 394503947397 && t == 18 then 174799358283 else
  if A == 23275732896423 && t == 18 then 2966642989617 else
  if A == 12229622369307 && t == 18 then 371637033813 else
  if A == 6425733787263 && t == 18 then 1256813765257 else
  if A == 199197747405153 && t == 18 then 13424430786647 else
  if A == 11440614474513 && t == 18 then 304068444807 else
  if A == 5623352877303 && t == 18 then 918472202497 else
  if A == 9073590790131 && t == 14 then 698891284323 else
  if A == 7196296143897 && t == 18 then 1380894901903 else
  if A == 3537162511407 && t == 18 then 507705149113 else
  if A == 208692588173013 && t == 6 then 16464469420169 else
  if A == 208692588173013 && t == 18 then 49393408260507 else
  if A == 2805335784909 && t == 18 then 547270054099 else
  if A == 165514811309631 && t == 6 then 76212131605187 else
  if A == 165514811309631 && t == 18 then 16472093810761 else
  if A == 81354737762361 && t == 6 then 25942556194277 else
  if A == 81354737762361 && t == 18 then 25640403354031 else
  if A == 40810753179 && t == 18 then 8503388629 else
  if A == 142062231816099 && t == 18 then 11964158696349 else
  if A == 39219133805019 && t == 18 then 4848555346709 else
  if A == 20059522749 && t == 18 then 2070828739 else
  if A == 1183511842191 && t == 6 then 324717917107 else
  if A == 1183511842191 && t == 18 then 209861591833 else
  if A == 69827198689269 && t == 18 then 7075876063419 else
  if A == 36688867107921 && t == 18 then 123879011271 else
  if A == 19277201361789 && t == 18 then 396057611139 else
  if A == 34321843423539 && t == 18 then 5474774357549 else
  if A == 16870058631909 && t == 18 then 1916419259819 else
  if A == 27220772370393 && t == 14 then 2166591342625 else
  if A == 21588888431691 && t == 18 then 63132186501 else
  if A == 10611487534221 && t == 18 then 591521863571 else
  if A == 8416007354727 && t == 18 then 1775203451633 else
  if A == 81662317111179 && t == 14 then 17792178234123 else
  if A == 367296778611 && t == 18 then 2693351021 else
  if A == 180535704741 && t == 18 then 38137994091 else
  if A == 10651606579719 && t == 6 then 4881509584091 else
  if A == 10651606579719 && t == 18 then 836738168465 else
  if A == 173494812256101 && t == 18 then 27900784572971 else
  if A == 151830527687181 && t == 18 then 256275854611 else
  if A == 194299995885219 && t == 18 then 14151253074589 else
  if A == 95503387807989 && t == 18 then 13860427237819 else
  if A == 75744066192543 && t == 18 then 3580862324137 else
  if A == 1101890335833 && t == 18 then 231558712527 else
  if A == 541607114223 && t == 18 then 42038468217 else
  if A == 31954819739157 && t == 6 then 8510010272841 else
  if A == 31954819739157 && t == 18 then 4812028478683 else
  if A == 3305671007499 && t == 18 then 98434503749 else
  if A == 1624821342669 && t == 18 then 312550929619 else
  if A == 95864459217471 && t == 6 then 3588329322179 else
  if A == 95864459217471 && t == 18 then 10764987966537 else
  if A == 9917013022497 && t == 18 then 1366569282583 else
  if A == 4874464028007 && t == 18 then 1017160361713 else
  if A == 131610528756189 && t == 18 then 8330115030499 else
  0

private def witness (s A t : ℕ) : ℕ :=
  if s == 41 then witness41 A t else
  if s == 47 then witness47 A t else witness59 A t

private def barred (s A S t : ℕ) : Bool :=
  let g := (2*S).gcd (2*A)
  let R := witness s A t
  let L := (2*S)/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % (2*S) == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected s T ((2*A*T+t) / S)))

private lemma barred_sound {s A S t T W : ℕ} (h : barred s A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W) (he : 2 ∣ W)
    (hok : rejected s T W ≠ true) : False := by
  have hm : 2*S ∣ 2*A*T+t := by
    rw [hd, mul_comm 2]
    exact Nat.mul_dvd_mul (dvd_refl _) he
  have hg : (2*S).gcd (2*A) ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2*S) (2*A)) T)).mp
      (dvd_trans (Nat.gcd_dvd_left (2*S) (2*A)) hm)
  simp only [barred, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false,
    Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨hr,hr'⟩,hn⟩ := h
  have hpos : 0 < 2*S := by
    by_contra! hm
    rw [show 2*S = 0 by omega, Nat.zero_div] at hr
    omega
  have hx : 2*A*T+t ≡ 2*A*witness s A t+t [MOD 2*S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := (2*S) / (2*S).gcd (2*A)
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
  Nat.ble (10^21) (4456305 * A) || gaps.all (barred s A S)

private def row (s u v w x : ℕ) : Bool :=
  Nat.ble (10^21) (4456305 * initial s u v w x 1 1) ||
    (List.range 5).all fun m =>
      (List.range 4).all fun n => inspect s u v w x (m+1) (n+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table41 : ∀ i : Fin 13, ∀ j : Fin 8, ∀ k : Fin 5, ∀ l : Fin 5,
    row 41 (i.val+3) (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table47 : ∀ i : Fin 13, ∀ j : Fin 8, ∀ k : Fin 5, ∀ l : Fin 5,
    row 47 (i.val+3) (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table59 : ∀ i : Fin 13, ∀ k : Fin 5, ∀ l : Fin 5,
    row 59 (i.val+3) 1 (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma bounds {s u v w x y z : ℕ}
    (hcase : s = 41 ∨ s = 47 ∨ s = 59 ∧ v = 1)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 4456305 * initial s u v w x y z < 10^21) :
    u ≤ 15 ∧ v ≤ 8 ∧ w ≤ 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 ∧
    164254945995 * core u v w < 10^21 ∧ inspect s u v w x y z = true := by
  have hlo : 41 ≤ s := by omega
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      4456305 * initial s a b c d e f < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by omega) hf)
  have hi : u ≤ 15 ∧ v ≤ 8 ∧ w ≤ 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (not_le_of_gt (low h hv hw hx hy hz))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
    · by_contra! h
      exact (not_le_of_gt (low hu h hw hx hy hz))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv h hx hy hz))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw h hy hz))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx h hz))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx hy h))
        (by rcases hcase with rfl | rfl | ⟨rfl, -⟩ <;> decide)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hi
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_⟩
  · have hmin := low (le_refl _) (le_refl _) (le_refl _) hx hy hz
    unfold initial at hmin
    unfold core
    simp only [pow_one] at hmin
    have hle := Nat.mul_le_mul_left (3^u*7^v*23^w*29*31) hlo
    omega
  · have ht : row s u v w x = true := by
      rcases hcase with rfl | rfl | ⟨rfl, rfl⟩
      · have hrow := table41 ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩ ⟨x-1, by omega⟩
        simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
          Nat.sub_add_cancel hw, Nat.sub_add_cancel hx] using hrow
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
    (hlo : 41 ≤ s) (hhi : s ≤ 59) (ha : 43 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21) :
    4456305 * initial s u v w x y z < 10^21 ∧ (i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1) ∧
    80 * (29+1) ≤ 3^u * 7^v * 23^w ∧ 80 * (31+1) ≤ 3^u * 7^v * 23^w * 29^x ∧
    80 * (s+1) ≤ 3^u * 7^v * 23^w * 29^x * 31^y ∧
    80 * (a+1) ≤ initial s u v w x y z ∧
    80 * (p+1) ≤ initial s u v w x y z * a^i ∧
    80 * (q+1) ≤ initial s u v w x y z * a^i * p^j ∧
    80 * (r+1) ≤ initial s u v w x y z * a^i * p^j * q^k := by
  unfold value at bound
  have ha' : a ≤ a^i := grows (by omega) hi
  have hp' : p ≤ p^j := grows (by omega) hj
  have hq' : q ≤ q^k := grows (by omega) hk
  have hr' : r ≤ r^l := grows (by omega) hl
  have hd : 27 * 7 * 23 ≤ 3^u * 7^v * 23^w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hv)) (grows (by decide) hw)
  have he : 27 * 7 * 23 * 29 ≤ 3^u * 7^v * 23^w * 29^x :=
    Nat.mul_le_mul hd (grows (by decide) hx)
  have hf : 27 * 7 * 23 * 29 * 31 ≤ 3^u * 7^v * 23^w * 29^x * 31^y :=
    Nat.mul_le_mul he (grows (by decide) hy)
  have hA : 160226073 ≤ initial s u v w x y z :=
    Nat.mul_le_mul hf (hlo.trans (grows (by omega) hz))
  have hB : 160226073 * 43 ≤ initial s u v w x y z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 160226073 * 43 * 45 ≤ initial s u v w x y z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 160226073 * 43 * 45 * 47 ≤ initial s u v w x y z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc : initial s u v w x y z * 43 * 45 * 47 * 49 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 43 ≤ m) (hh : 2 ≤ e) : 43^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 160226073 * 43^2 * 43^2 * 43^2 * 43^2 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA (sq ha (by omega))) (sq (by omega) (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 160226073 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 160226073 * 43 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 160226073 * 43 * 45 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 160226073 * 43 * 45 * 47 * 100000000 ≤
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

private lemma excess {s a p q r : ℕ} (hlo : 41 ≤ s)
    (ha : 43 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k l : ℕ) :
    2 * (total s a p q r u v w x y z i j k l - 2 * value s a p q r u v w x y z i j k l) ≤
      value s a p q r u v w x y z i j k l := by
  have hb {m : ℕ} (h : 29 ≤ m) := sigma_bound (b := 28) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) u)
        (sigma_bound (p := 7) (b := 6) (by decide) v))
      (sigma_bound (p := 23) (b := 22) (by decide) w))
      (hb (m := 29) (by decide) x)) (hb (m := 31) (by decide) y))
      (hb (m := s) (by omega) z)) (hb (m := a) (by omega) i))
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k)) (hb (m := r) (by omega) l)
  have he : 2 * 6 * 22 * 28^7 * total s a p q r u v w x y z i j k l ≤
      3 * 7 * 23 * 29^7 * value s a p q r u v w x y z i j k l := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tail_sound {s a p q r i j k l : ℕ} (oa : Odd a) (hlo : 41 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hi : 1 ≤ i) :
    rejected s (a^i * p^j * q^k * r^l)
      (sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l) ≠ true := by
  let T := a^i * p^j * q^k * r^l
  let W := sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l
  intro h
  change rejected s T W = true at h
  simp only [rejected, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  rcases h with h3 | ⟨hb,hno⟩
  · have hpr : Nat.Prime 3 := by decide
    have hn : ¬ 3 ∣ T :=
      ndvd_mul2 hpr (ndvd_mul2 hpr (ndvd_mul2 hpr (ndvd_pow hpr pa (by omega))
        (ndvd_pow hpr pp (by omega))) (ndvd_pow hpr pq (by omega))) (ndvd_pow hpr pr (by omega))
    exact hn (Nat.dvd_of_mod_eq_zero h3)
  have halt : a < 180 := by
    by_contra! hu
    have hb' {m : ℕ} (h : 180 ≤ m) := sigma_bound (b := 179) h
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hb' hu i)
      (hb' (m := p) (by omega) j)) (hb' (m := q) (by omega) k)) (hb' (m := r) (by omega) l)
    have he : 179^4 * W ≤ 180^4 * T := by
      rw [show 179^4 * W = 179 * sigmaPE a i * (179 * sigmaPE p j) *
            (179 * sigmaPE q k) * (179 * sigmaPE r l) by unfold W; ring,
          show 180^4 * T = 180 * a^i * (180 * p^j) * (180 * q^k) * (180 * r^l)
            by unfold T; ring]
      exact hm
    exact (not_le_of_gt hb) he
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
  have hex : (List.range 90).any (fun m => possible s (2*m+1) T W) = true := by
    refine List.any_eq_true.mpr ⟨a/2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.odd_iff] at oa
    rw [show 2*(a/2)+1 = a by omega]
    exact hx
  simp only [hex, Bool.not_true, Bool.false_eq_true] at hno

private lemma divStart {s a p q r u v w x y z i j k l : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    4347 ∣ value s a p q r u v w x y z i j k l := by
  have h : 3^3 * 7^1 * 23^1 ∣ 3^u * 7^v * 23^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu)
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ hw)
  have hd : 4347 ∣ initial s u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma exclude {s a p q r u v w x y z i j k l t : ℕ} (hlo : 41 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hi : 1 ≤ i)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r) (h1 : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1)
    (hc : 4456305 * initial s u v w x y z < 10^21) (hs : inspect s u v w x y z = true)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (ht : 2 * value s a p q r u v w x y z i j k l + t = total s a p q r u v w x y z i j k l) :
    t ∉ gaps := by
  have hodd {m : ℕ} (hm : Odd m) : 2 ∣ sigmaPE m 1 := by
    rw [Nat.odd_iff] at hm
    change 2 ∣ 1 + m^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l := by
    rcases h1 with rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd oa) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd op) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  intro hg
  simp only [inspect, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hs
  have hb := hs.resolve_left (not_le_of_gt hc) t hg
  refine barred_sound (T := a^i * p^j * q^k * r^l) hb (by unfold initial; have : 0 < s := (by omega); positivity) ?_ ?_ hd
    (tail_sound oa hlo pa pp pq pr ha hp hq hr hi)
  · simpa only [value, mul_assoc] using bound
  · simpa only [value, total, mul_assoc] using ht

set_option maxHeartbeats 900000 in
theorem notWeird {s a p q r u v w x y z i j k l : ℕ}
    (pz : s.Prime) (hcase : s = 41 ∨ s = 47 ∨ s = 59 ∧ v = 1)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (weird : (value s a p q r u v w x y z i j k l).Weird) : False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 23 := by decide
  have px : Nat.Prime 29 := by decide
  have py : Nat.Prime 31 := by decide
  have hlo : 41 ≤ s := by omega
  have hhi : s ≤ 59 := by omega
  have hspos := pz.pos
  have hnv : ¬ 7 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 23 ∣ 3^u * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 29 ∣ 3^u * 7^v * 23^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 31 ≤ b) :
      ¬ b ∣ 3^u * 7^v * 23^w * 29^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ s ∣ 3^u * 7^v * 23^w * 29^x * 31^y :=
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
    by_cases hgap : t - 2*n < 40
    · exact tiny (divStart hu hv hw) hn hgap (exclude hlo pa pp pq pr ha hp hq hr hi oa op oq orr h1 cap ht bound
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

end OddWeird7x23x29x31

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  intro closes
  have allCases : ∀ (s : ℕ) (fixed : Bool),
      (s = 41 ∨ s = 47 ∨ s = 59 ∧ fixed = true) →
      closes [(3, 3, false), (7, 1, fixed), (23, 1, false), (29, 1, false),
        (31, 1, false), (s, 1, false)] (s+2) 4 (10 ^ 21) := by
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
    have choice : s = 41 ∨ s = 47 ∨ s = 59 ∧ v = 1 := by
      rcases hcase with h | h | ⟨h1,h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1,(hv' h2).symm⟩)
    suffices h : ∀ N : ℕ, N = OddWeird7x23x29x31.value s a p q r u v w x y z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird7x23x29x31.value, OddWeird7x23x29x31.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird7x23x29x31.notWeird pz choice pa pp pq pr oa op oq orr ha hp hq hr
      hu hv hw hx' hy' hz hi hj hk hl hN hweird
  exact ⟨allCases 41 false (by decide), allCases 47 false (by decide),
    allCases 59 true (by decide)⟩
