import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
# Odd weird numbers divisible by 3³ · 7 · 23 · 29 · 43 · 47

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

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
The merged reduction by @AndrewRegnier (65ed74879f24) gives the case split.
The interval and divisor-sum lemmas adapt @sturdy4days' cases from
receipts 96548 and 96288, building on @tic-top's 311 case.
-/

namespace OddWeird7x23x29x43x47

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
private lemma cores : ∀ i : Fin 12, ∀ j : Fin 7, ∀ k : Fin 5,
    574552525305 * core (i.val+3) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+3) (j.val+1) (k.val+1) = true := by
  decide +kernel

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 14)
    (hv : 1 ≤ v) (hv' : v ≤ 7) (hw : 1 ≤ w) (hw' : w ≤ 5)
    (hcap : 574552525305 * core u v w < 10^21) : Full (core u v w) := by
  have hpos : 0 < core u v w := by unfold core; positivity
  have h : checkCore u v w = true := by
    have ht := cores ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
    simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw] at ht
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

private def initial (u v w x y z : ℕ) : ℕ :=
  3^u * 7^v * 23^w * 29^x * 43^y * 47^z

private def sumInitial (u v w x y z : ℕ) : ℕ :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 23 w * sigmaPE 29 x * sigmaPE 43 y * sigmaPE 47 z

private def value (a p q r u v w x y z i j k l : ℕ) : ℕ :=
  initial u v w x y z * a^i * p^j * q^k * r^l

private def total (a p q r u v w x y z i j k l : ℕ) : ℕ :=
  sumInitial u v w x y z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private def possible (a T W : ℕ) : Bool :=
  Nat.ble 53 a && (T % a == 0) && ((W % (a+1) == 0) ||
    ((T % (a^2) == 0) && (W % (a^2+a+1) == 0)) || (T % (a^3) == 0))

private def rejected (T W : ℕ) : Bool :=
  (T % 3 == 0) || (Nat.blt (180^4*T) (179^4*W) &&
    !((List.range 180).any (fun a => possible a T W)))

private def witness (A t : ℕ) : ℕ :=
  if A == 11974346181 && t == 18 then 845174411 else
  if A == 26451330713829 && t == 18 then 2373158155179 else
  if A == 22140566088669 && t == 18 then 3576024455139 else
  if A == 7388426367 && t == 18 then 197866633 else
  if A == 347256039249 && t == 6 then 157233957613 else
  if A == 347256039249 && t == 18 then 28835860679 else
  if A == 16321033844703 && t == 18 then 1399136459497 else
  if A == 14932009687707 && t == 18 then 1690326155733 else
  if A == 13661200352583 && t == 18 then 1433300813777 else
  if A == 10070425138221 && t == 18 then 52506289971 else
  if A == 6213666574647 && t == 18 then 715411973953 else
  if A == 7986888902727 && t == 14 then 2166097851839 else
  if A == 6334429129749 && t == 18 then 413961495259 else
  if A == 3908477548143 && t == 18 then 533496140537 else
  if A == 3099827020941 && t == 18 then 137528258451 else
  if A == 89894983607289 && t == 6 then 32810199373093 else
  if A == 89894983607289 && t == 18 then 41024606367599 else
  if A == 2430792274743 && t == 18 then 71340142657 else
  if A == 586742962869 && t == 18 then 97921154939 else
  if A == 362032891983 && t == 18 then 29669129177 else
  if A == 17015545923201 && t == 6 then 8851491017597 else
  if A == 17015545923201 && t == 18 then 4411172444791 else
  if A == 4107200740083 && t == 18 then 854804036077 else
  if A == 2534230243881 && t == 18 then 233113754911 else
  if A == 35923038543 && t == 18 then 5217994457 else
  if A == 79353992141487 && t == 18 then 12163374128953 else
  if A == 66421698266007 && t == 18 then 4013944279713 else
  if A == 22165279101 && t == 18 then 236011907 else
  if A == 1041768117747 && t == 6 then 591231633999 else
  if A == 1041768117747 && t == 18 then 434025215213 else
  if A == 48963101534109 && t == 18 then 9370529969059 else
  if A == 44796029063121 && t == 18 then 4215325253319 else
  if A == 40983601057749 && t == 18 then 574568252059 else
  if A == 30211275414663 && t == 18 then 1248349282577 else
  if A == 18640999723941 && t == 18 then 1371654935147 else
  if A == 23960666708181 && t == 14 then 1177584895413 else
  if A == 19003287389247 && t == 18 then 1171002222153 else
  if A == 11725432644429 && t == 18 then 288761120339 else
  if A == 9299481062823 && t == 18 then 62319788337 else
  if A == 7292376824229 && t == 18 then 624186417163 else
  if A == 1760228888607 && t == 18 then 97256790313 else
  if A == 1086098675949 && t == 18 then 12505961459 else
  if A == 51046637769603 && t == 6 then 30168304003199 else
  if A == 51046637769603 && t == 18 then 23521427670397 else
  if A == 12321602220249 && t == 18 then 1004446296719 else
  if A == 7602690731643 && t == 18 then 1634930319797 else
  if A == 71882000124543 && t == 14 then 13457767635335 else
  if A == 323307346887 && t == 18 then 10657111633 else
  if A == 199487511909 && t == 18 then 31678509099 else
  if A == 9375913059723 && t == 6 then 4819120934295 else
  if A == 9375913059723 && t == 18 then 2356049020613 else
  if A == 83695329565407 && t == 18 then 15901771352553 else
  if A == 65631391418061 && t == 18 then 120483542547 else
  if A == 15842059997463 && t == 18 then 2064407476257 else
  if A == 9774888083541 && t == 18 then 1357480033051 else
  if A == 68424216584787 && t == 18 then 2419789245261 else
  if A == 969922040661 && t == 18 then 63253691931 else
  if A == 598462535727 && t == 18 then 84730239673 else
  if A == 28127739179169 && t == 6 then 11150136206813 else
  if A == 28127739179169 && t == 18 then 15292902121879 else
  if A == 47526179992389 && t == 18 then 9748203281419 else
  if A == 29324664250623 && t == 18 then 4696053655817 else
  if A == 2909766121983 && t == 18 then 325332497417 else
  if A == 1795387607181 && t == 18 then 355942024083 else
  if A == 84383217537507 && t == 6 then 27031762334111 else
  if A == 84383217537507 && t == 18 then 26617231681501 else
  if A == 87973992751869 && t == 18 then 661436244739 else
  if A == 8729298365949 && t == 18 then 75754620419 else
  if A == 5386162821543 && t == 18 then 989427487025 else
  0

private def barred (A S t : ℕ) : Bool :=
  let g := (2*S).gcd (2*A)
  let R := witness A t
  let L := (2*S)/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % (2*S) == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected T ((2*A*T+t) / S)))

private lemma barred_sound {A S t T W : ℕ} (h : barred A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W) (he : 2 ∣ W)
    (hok : rejected T W ≠ true) : False := by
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
  have hx : 2*A*T+t ≡ 2*A*witness A t+t [MOD 2*S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := (2*S) / (2*S).gcd (2*A)
  have hy := Nat.ModEq.cancel_left_div_gcd hpos (Nat.ModEq.add_right_cancel' t hx)
  change T % L = witness A t % L at hy
  rw [Nat.mod_eq_of_lt hr] at hy
  have hw : witness A t ≤ T := by rw [← hy]; exact Nat.mod_le _ _
  rw [Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hn
  have hsmall := hn.resolve_left
    (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hT))
  have hcap : T ≤ 10^21 / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hT.le)
  have hj : T/L < 10^21 / A / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hcap)
  have hh := hsmall (T/L) (List.mem_range.mpr hj)
  have hval : witness A t + L * (T/L) = T := by rw [← hy, Nat.mod_add_div]
  change (Nat.ble (10^21) (A * (witness A t + L*(T/L))) ||
    rejected (witness A t + L*(T/L)) ((2*A*(witness A t + L*(T/L))+t)/S)) = true at hh
  rw [hval, hd, Nat.mul_div_cancel_left _ (by omega : 0 < S), Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok (hh.resolve_left (not_le_of_gt hT))

private def inspect (u v w x y z : ℕ) : Bool :=
  let A := initial u v w x y z
  let S := sumInitial u v w x y z
  Nat.ble (10^21) (9803145 * A) || gaps.all (barred A S)

private def row (u v w x : ℕ) : Bool :=
  Nat.ble (10^21) (9803145 * initial u v w x 1 1) ||
    (List.range 4).all fun m =>
      (List.range 4).all fun n => inspect u v w x (m+1) (n+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma table : ∀ i : Fin 12, ∀ j : Fin 7, ∀ k : Fin 5, ∀ l : Fin 4,
    row (i.val+3) (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma bounds {u v w x y z : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 9803145 * initial u v w x y z < 10^21) :
    u ≤ 14 ∧ v ≤ 7 ∧ w ≤ 5 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 ∧
    574552525305 * core u v w < 10^21 ∧ inspect u v w x y z = true := by
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      9803145 * initial a b c d e f < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by decide) hf)
  have hi : u ≤ 14 ∧ v ≤ 7 ∧ w ≤ 5 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 4 := by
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
    norm_num at hmin
    omega
  · have ht := table ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩
      ⟨x-1, by omega⟩
    simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw,
      Nat.sub_add_cancel hx, row, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at ht
    have hmin := low (le_refl _) (le_refl _) (le_refl _) (le_refl _) hy hz
    have hs := (ht.resolve_left (not_le_of_gt hmin)) (y-1) (List.mem_range.mpr (by omega))
      (z-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hy, Nat.sub_add_cancel hz] using hs

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- Earlier prime powers are large enough to apply the interval extension
at each subsequent prime, since otherwise the number exceeds the bound. -/
set_option maxHeartbeats 600000 in
private lemma sizes {a p q r u v w x y z i j k l : ℕ}
    (ha : 53 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value a p q r u v w x y z i j k l < 10^21) :
    9803145 * initial u v w x y z < 10^21 ∧ (i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1) ∧
    80 * (29+1) ≤ 3^u * 7^v * 23^w ∧ 80 * (43+1) ≤ 3^u * 7^v * 23^w * 29^x ∧
    80 * (47+1) ≤ 3^u * 7^v * 23^w * 29^x * 43^y ∧
    80 * (a+1) ≤ initial u v w x y z ∧
    80 * (p+1) ≤ initial u v w x y z * a^i ∧
    80 * (q+1) ≤ initial u v w x y z * a^i * p^j ∧
    80 * (r+1) ≤ initial u v w x y z * a^i * p^j * q^k := by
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
  have hf : 27 * 7 * 23 * 29 * 43 ≤ 3^u * 7^v * 23^w * 29^x * 43^y :=
    Nat.mul_le_mul he (grows (by decide) hy)
  have hA : 254773323 ≤ initial u v w x y z :=
    Nat.mul_le_mul hf (grows (by decide : 0 < 47) hz)
  have hB : 254773323 * 53 ≤ initial u v w x y z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 254773323 * 53 * 55 ≤ initial u v w x y z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 254773323 * 53 * 55 * 57 ≤ initial u v w x y z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc : initial u v w x y z * 53 * 55 * 57 * 59 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 53 ≤ m) (hh : 2 ≤ e) : 53^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 254773323 * 53^2 * 53^2 * 53^2 * 53^2 ≤
        initial u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA (sq ha (by omega))) (sq (by omega) (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 254773323 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        initial u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 254773323 * 53 * 1000000 * 1000000 * 1000000 ≤
        initial u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 254773323 * 53 * 55 * 1000000 * 1000000 ≤
        initial u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 254773323 * 53 * 55 * 57 * 100000000 ≤
        initial u v w x y z * a^i * p^j * q^k * r^l :=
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

private lemma excess {a p q r : ℕ} (ha : 53 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k l : ℕ) :
    2 * (total a p q r u v w x y z i j k l - 2 * value a p q r u v w x y z i j k l) ≤
      value a p q r u v w x y z i j k l := by
  have hb {m : ℕ} (h : 29 ≤ m) := sigma_bound (b := 28) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) u)
        (sigma_bound (p := 7) (b := 6) (by decide) v))
      (sigma_bound (p := 23) (b := 22) (by decide) w))
      (hb (m := 29) (by decide) x)) (hb (m := 43) (by decide) y))
      (hb (m := 47) (by decide) z)) (hb (m := a) (by omega) i))
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k)) (hb (m := r) (by omega) l)
  have he : 2 * 6 * 22 * 28^7 * total a p q r u v w x y z i j k l ≤
      3 * 7 * 23 * 29^7 * value a p q r u v w x y z i j k l := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tail_sound {a p q r i j k l : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : 53 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hi : 1 ≤ i) :
    rejected (a^i * p^j * q^k * r^l)
      (sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l) ≠ true := by
  let T := a^i * p^j * q^k * r^l
  let W := sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l
  intro h
  change rejected T W = true at h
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
  have hx : possible a T W = true := by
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
  have hex : (List.range 180).any (fun m => possible m T W) = true :=
    List.any_eq_true.mpr ⟨a,List.mem_range.mpr halt,hx⟩
  simp only [hex, Bool.not_true, Bool.false_eq_true] at hno

private lemma divStart {a p q r u v w x y z i j k l : ℕ}
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    4347 ∣ value a p q r u v w x y z i j k l := by
  have h : 3^3 * 7^1 * 23^1 ∣ 3^u * 7^v * 23^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu)
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ hw)
  have hd : 4347 ∣ initial u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma exclude {a p q r u v w x y z i j k l t : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : 53 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hi : 1 ≤ i)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r) (h1 : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1)
    (hc : 9803145 * initial u v w x y z < 10^21) (hs : inspect u v w x y z = true)
    (bound : value a p q r u v w x y z i j k l < 10^21)
    (ht : 2 * value a p q r u v w x y z i j k l + t = total a p q r u v w x y z i j k l) :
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
  refine barred_sound (T := a^i * p^j * q^k * r^l) hb (by unfold initial; positivity) ?_ ?_ hd
    (tail_sound pa pp pq pr ha hp hq hr hi)
  · simpa only [value, mul_assoc] using bound
  · simpa only [value, total, mul_assoc] using ht

set_option maxHeartbeats 900000 in
theorem notWeird {a p q r u v w x y z i j k l : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (ha : 53 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value a p q r u v w x y z i j k l < 10^21)
    (weird : (value a p q r u v w x y z i j k l).Weird) : False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 23 := by decide
  have px : Nat.Prime 29 := by decide
  have py : Nat.Prime 43 := by decide
  have pz : Nat.Prime 47 := by decide
  have hnv : ¬ 7 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 23 ∣ 3^u * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 29 ∣ 3^u * 7^v * 23^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 43 ≤ b) :
      ¬ b ∣ 3^u * 7^v * 23^w * 29^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ 47 ∣ 3^u * 7^v * 23^w * 29^x * 43^y :=
    ndvd_mul2 pz (hbase pz (by decide)) (ndvd_pow pz py (by decide))
  have hinit {b : ℕ} (pb : b.Prime) (hb : 53 ≤ b) : ¬ b ∣ initial u v w x y z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pz (by omega))
  have hna := hinit pa ha
  have hnew {b : ℕ} (pb : b.Prime) (hb : a < b) :
      ¬ b ∣ initial u v w x y z * a^i :=
    ndvd_mul2 pb (hinit pb (by omega)) (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega)
  have hnq : ¬ q ∣ initial u v w x y z * a^i * p^j :=
    ndvd_mul2 pq (hnew pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ initial u v w x y z * a^i * p^j * q^k :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value a p q r u v w x y z i j k l
  let t := total a p q r u v w x y z i j k l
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
    sizes ha hp hq hr hu hv hw hx hy hz hi hj hk hl bound
  obtain ⟨umax, vmax, wmax, _, _, _, hcap, ht⟩ := bounds hu hv hw hx hy hz cap
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · exact tiny (divStart hu hv hw) hn hgap (exclude pa pp pq pr ha hp hq hr hi oa op oq orr h1 cap ht bound
        (Nat.add_sub_of_le hab.le))
    · have h0 := coreFull hu umax hv vmax hw wmax hcap
      have hb := extend (by positivity) px hnx cx h0 x
      have hc := extend (by positivity) py hny cy hb y
      have hd := extend (by positivity) pz hnz cz hc z
      have he := extend (by unfold initial; positivity) pa hna ca hd i
      have hf := extend (by unfold initial; positivity) pp hnp cp he j
      have hg := extend (by unfold initial; positivity) pq hnq cq hf k
      exact extend (by unfold initial; positivity) pr hnr cr hg l (t-2*n) (by omega)
        (excess ha hp hq hr u v w x y z i j k l)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird7x23x29x43x47

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4
  intro closes
  have closeBoth : ∀ (e : ℕ) (fixed : Bool) (lo : ℕ), 1 ≤ e → 53 ≤ lo →
      closes [(3, 3, false), (7, e, fixed), (23, 1, false), (29, 1, false),
        (43, 1, false), (47, 1, false)] lo 4 (10 ^ 21) := by
    intro e fixed lo he hlo xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨g,x⟩, _ |
      ⟨⟨f,y⟩, _ | ⟨⟨m,z⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv, -⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩,
      ⟨-, rfl, hy'⟩, ⟨-, rfl, hz⟩⟩ := hx
    rcases ys with _ | ⟨⟨a,i⟩, _ | ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ | ⟨⟨r,l⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;>
      simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨ha, -, pa, oa, hi, ⟨hp, -, pp, op, hj, ⟨hq, -, pq, oq, hk, ⟨hr, -, pr, orr, hl, -⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = OddWeird7x23x29x43x47.value a p q r u v w x y z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird7x23x29x43x47.value, OddWeird7x23x29x43x47.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird7x23x29x43x47.notWeird pa pp pq pr oa op oq orr (by omega) hp hq hr
      hu (by omega) hw hx' hy' hz hi hj hk hl hN hweird
  exact ⟨closeBoth 1 true 53 (by decide) (by decide),
    closeBoth 2 false 63 (by decide) (by decide)⟩
