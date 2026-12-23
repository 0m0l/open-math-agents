import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
# Odd weird numbers divisible by 3³ · 7 · 19 · 23 · 31 · 41

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Write n = A T with the first six prime powers in A. At least one of
the final four exponents must be one, so 2 σ(A) divides σ(n). For
each small excess t missed by the divisors of 3³ · 7 · 19 · 23, solve
2 A T + t ≡ 0 modulo 2 σ(A). The kernel checks the residues.

Exclude products T divisible by a forbidden small prime. The remaining
candidates satisfy T < 850⁴. If the least prime factor of T is a, then
σ(T)/T ≤ (a/(a−1))⁴. Test this inequality alongside the divisibilities
forced by the exponent of a. A grouped gcd sieve skips possible prime
factors whose product is coprime to T.

For larger excesses establish an interval of subset sums in the proper
divisors of 3^u 7^v 19^w and extend it one prime power at a time.
The interval and divisor-sum lemmas adapt @sturdy4days' cases from
receipts 96548 and 96288, building on @tic-top's 311 case.
-/

namespace OddWeird7x19x23x31x41

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 99) - 1
  ((mask l >>> 50) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 200 then central (d :: l) s
    else Nat.ble (d + 99) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u v w : ℕ) := 3^u * 7^v * 19^w

private def candidate (u v w : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j =>
      (List.range (w+1)).map fun k => 3^i * 7^j * 19^k
  (ds.filter (fun x => Nat.blt x (core u v w))).foldr put []

private def checkCore (u v w : ℕ) : Bool :=
  let a := core u v w
  let l := candidate u v w
  ordered a a l && Nat.ble (a + 100) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 50 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 50 ≤ t) (hu : t + 50 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 50)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 50 < l.sum - 99 by omega, decide_true, Bool.and_true,
    show 50 + (t - 50) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 50 ≤ t) (hu : t + 50 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 50 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma lowCores : ∀ i : Fin 3, ∀ j : Fin 8, ∀ k : Fin 5,
    130271164065 * core (i.val+3) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+3) (j.val+1) (k.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma midCores : ∀ i : Fin 4, ∀ j : Fin 8, ∀ k : Fin 5,
    130271164065 * core (i.val+6) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+6) (j.val+1) (k.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma highCores : ∀ i : Fin 7, ∀ j : Fin 8, ∀ k : Fin 5,
    130271164065 * core (i.val+10) (j.val+1) (k.val+1) < 10^21 →
    checkCore (i.val+10) (j.val+1) (k.val+1) = true := by
  decide +kernel

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 16)
    (hv : 1 ≤ v) (hv' : v ≤ 8) (hw : 1 ≤ w) (hw' : w ≤ 5)
    (hcap : 130271164065 * core u v w < 10^21) : Full (core u v w) := by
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

private def small : List ℕ := [27,23,21,19,9,7,3,1]

private def gaps : List ℕ := [2,5,6,14,15,18]

private lemma tiny {n t : ℕ} (hd : 82593 ∣ n) (hn : 0 < n)
    (h : t < 50) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 82593 82593 small = true := by decide +kernel
  have h2 : ∀ j : Fin 50, j.val ∉ gaps →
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
    (cap : 100 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 50 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 50 ≤ y) := by
      by_cases h : t < 50 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-50) q
        have hm := Nat.mod_lt (t-50) hq
        refine ⟨50 + (t-50)%q, (t-50)/q, by omega, by omega, by omega, Or.inr ?_⟩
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
  3^u * 7^v * 19^w * 23^x * 31^y * s^z

private def sumInitial (s u v w x y z : ℕ) : ℕ :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 19 w * sigmaPE 23 x * sigmaPE 31 y * sigmaPE s z

private def value (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  initial s u v w x y z * a^i * p^j * q^k * r^l

private def total (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  sumInitial s u v w x y z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private def possible (s a T W : ℕ) : Bool :=
  Nat.ble (s+2) a && (T % a == 0) && Nat.ble ((a-1)^4*W) (a^4*T) && ((W % (a+1) == 0) ||
    ((T % (a^2) == 0) && (W % (a^2+a+1) == 0)) || (T % (a^3) == 0))

private def group (n : ℕ) : List ℕ :=
  ((List.range 25).map fun m => 2*(25*n+m)+1).filter
    (fun p => Nat.ble 43 p && p % 3 != 0 && p % 5 != 0 && p % 7 != 0)

private def rejected (s T W : ℕ) : Bool :=
  (T % 3 == 0) || (T % 7 == 0) || (T % 13 == 0) ||
    (Nat.blt T (850^4) && !((List.range 17).any fun n =>
      T.gcd (group n).prod != 1 && (group n).any fun p => possible s p T W))

private def witness (_s A t : ℕ) : ℕ :=
  if A == 4304003823 && t == 6 then 1973443539 else
  if A == 4304003823 && t == 18 then 274404217 else
  if A == 7235030426463 && t == 6 then 1775641040419 else
  if A == 7235030426463 && t == 18 then 581453169257 else
  if A == 133424118513 && t == 18 then 896719207 else
  if A == 224285943220353 && t == 18 then 37537628361847 else
  if A == 4136147673903 && t == 6 then 75493553299 else
  if A == 4136147673903 && t == 18 then 226480659897 else
  if A == 128220577890993 && t == 6 then 59986533084429 else
  if A == 128220577890993 && t == 18 then 11586605717287 else
  if A == 98992087929 && t == 14 then 7610482817 else
  if A == 166405699808649 && t == 14 then 34335485539057 else
  if A == 95131396499769 && t == 14 then 4061515746497 else
  if A == 2276818022367 && t == 6 then 1124647721891 else
  if A == 2276818022367 && t == 18 then 381602173673 else
  if A == 70581358693377 && t == 18 then 14477804936183 else
  if A == 52366814514441 && t == 2 then 38118610890439 else
  if A == 52366814514441 && t == 6 then 11119715576917 else
  if A == 52366814514441 && t == 14 then 60358042044273 else
  if A == 52366814514441 && t == 18 then 33359146730751 else
  if A == 81776072637 && t == 18 then 5177493443 else
  if A == 137465578102797 && t == 18 then 16652235709203 else
  if A == 78586805804157 && t == 18 then 1677067164803 else
  if A == 43259542424973 && t == 18 then 854789970067 else
  if A == 1553745380103 && t == 6 then 804127707099 else
  if A == 1553745380103 && t == 18 then 368557764497 else
  if A == 48166106783193 && t == 18 then 7478444497487 else
  if A == 35736143742369 && t == 14 then 5990899313497 else
  if A == 29521162221957 && t == 6 then 15167633046041 else
  if A == 29521162221957 && t == 18 then 6669935062603 else
  if A == 210896187327 && t == 6 then 100226662211 else
  if A == 210896187327 && t == 18 then 18383666633 else
  if A == 6537781807137 && t == 18 then 259838936343 else
  if A == 202671236021247 && t == 6 then 78701145781251 else
  if A == 202671236021247 && t == 18 then 100318907423753 else
  if A == 4850612308521 && t == 14 then 1214785642833 else
  if A == 111564083095983 && t == 6 then 29854759639059 else
  if A == 111564083095983 && t == 18 then 14755754117177 else
  if A == 4007027559213 && t == 18 then 16568147507 else
  if A == 76133523625047 && t == 6 then 11361727035851 else
  if A == 76133523625047 && t == 18 then 34085181107553 else
  if A == 1476273311289 && t == 6 then 946047180773 else
  if A == 1476273311289 && t == 18 then 861361561519 else
  if A == 45764472649959 && t == 18 then 5917275003249 else
  if A == 33954286159647 && t == 14 then 2908948038119 else
  if A == 28049192914491 && t == 18 then 1842643985781 else
  if A == 72337392253161 && t == 6 then 3824848716277 else
  if A == 72337392253161 && t == 18 then 11474546148831 else
  if A == 12912011469 && t == 6 then 375518193 else
  if A == 12912011469 && t == 18 then 1126554579 else
  if A == 21705091279389 && t == 6 then 4111437227873 else
  if A == 21705091279389 && t == 18 then 12334311683619 else
  if A == 400272355539 && t == 18 then 14412252109 else
  if A == 12408443021709 && t == 6 then 5003930614833 else
  if A == 12408443021709 && t == 18 then 6796827784339 else
  if A == 296976263787 && t == 14 then 9273711659 else
  if A == 6830454067101 && t == 6 then 2905904329697 else
  if A == 6830454067101 && t == 18 then 4191797238691 else
  if A == 211744076080131 && t == 18 then 7663204132861 else
  if A == 157100443543323 && t == 2 then 132288039264493 else
  if A == 157100443543323 && t == 6 then 84574863582919 else
  if A == 157100443543323 && t == 14 then 301437766430331 else
  if A == 157100443543323 && t == 18 then 253724590748757 else
  if A == 245328217911 && t == 18 then 36531791169 else
  if A == 129778627274919 && t == 18 then 3293479495729 else
  if A == 4661236140309 && t == 6 then 1392146515273 else
  if A == 4661236140309 && t == 18 then 1085153693659 else
  if A == 144498320349579 && t == 18 then 5223503893189 else
  if A == 107208431227107 && t == 14 then 5192572542579 else
  if A == 88563486665871 && t == 6 then 8615566055603 else
  if A == 88563486665871 && t == 18 then 25846698166809 else
  if A == 632688561981 && t == 6 then 303942860737 else
  if A == 632688561981 && t == 18 then 57882214211 else
  if A == 19613345421411 && t == 18 then 2459115058781 else
  if A == 14551836925563 && t == 14 then 3471372323611 else
  if A == 12021082677639 && t == 18 then 730024458769 else
  if A == 4428819933867 && t == 6 then 1361395133431 else
  if A == 4428819933867 && t == 18 then 1094305679333 else
  if A == 137293417949877 && t == 18 then 15774364601403 else
  if A == 101862858478941 && t == 14 then 3328400875213 else
  if A == 84147578743473 && t == 18 then 13480581361959 else
  if A == 217012176759483 && t == 6 then 41636559982759 else
  if A == 217012176759483 && t == 18 then 124909679948277 else
  if A == 890928791361 && t == 14 then 90670729913 else
  if A == 116208103221 && t == 6 then 68310384297 else
  if A == 116208103221 && t == 18 then 50656214011 else
  if A == 195345821514501 && t == 6 then 102695340102297 else
  if A == 195345821514501 && t == 18 then 48746087430091 else
  if A == 3602451199851 && t == 18 then 164229281701 else
  if A == 111675987195381 && t == 6 then 488100025577 else
  if A == 111675987195381 && t == 18 then 1464300076731 else
  if A == 2672786374083 && t == 14 then 684398248851 else
  if A == 61474086603909 && t == 6 then 20429747313433 else
  if A == 61474086603909 && t == 18 then 20406383137099 else
  if A == 2207953961199 && t == 18 then 206471430521 else
  if A == 41951125262781 && t == 6 then 13144328547137 else
  if A == 41951125262781 && t == 18 then 11509221704131 else
  if A == 5694197057829 && t == 6 then 1833802547193 else
  if A == 5694197057829 && t == 18 then 1644534169579 else
  if A == 176520108792699 && t == 18 then 14609636464309 else
  if A == 130966532330067 && t == 14 then 33996564626179 else
  if A == 108189744098751 && t == 18 then 10520412138441 else
  if A == 39859379404803 && t == 6 then 1614632417279 else
  if A == 39859379404803 && t == 18 then 4843897251837 else
  if A == 1045872928989 && t == 6 then 655695344033 else
  if A == 1045872928989 && t == 18 then 578046989539 else
  if A == 32422060798659 && t == 18 then 3652271995069 else
  if A == 24055077366747 && t == 14 then 771104839099 else
  if A == 19871585650791 && t == 18 then 4157331628529 else
  if A == 51247773520461 && t == 6 then 31309281598577 else
  if A == 51247773520461 && t == 18 then 24475892667731 else
  if A == 3137618786967 && t == 6 then 1429992722571 else
  if A == 3137618786967 && t == 18 then 122719891873 else
  if A == 97266182395977 && t == 18 then 6721142156863 else
  if A == 72165232100241 && t == 14 then 16259225330153 else
  if A == 59614756952373 && t == 18 then 8450640184827 else
  if A == 153743320561383 && t == 6 then 47059669780859 else
  if A == 153743320561383 && t == 18 then 36997552446577 else
  if A == 84715707248109 && t == 6 then 19657179625553 else
  if A == 84715707248109 && t == 18 then 2712634689779 else
  0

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
  Nat.ble (10^21) (4456305 * initial 41 u v w x 1 1) ||
    (List.range 5).all fun m =>
      (List.range 4).all fun n => inspect s u v w x (m+1) (n+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma tableFirst : ∀ j : Fin 8, ∀ k : Fin 5, ∀ l : Fin 5,
    row 41 3 (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma tableOther : ∀ i : Fin 13, ∀ j : Fin 8, ∀ k : Fin 5, ∀ l : Fin 5,
    row 41 (i.val+4) (j.val+1) (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma table41 (i : Fin 14) (j : Fin 8) (k : Fin 5) (l : Fin 5) :
    row 41 (i.val+3) (j.val+1) (k.val+1) (l.val+1) = true := by
  by_cases h : i.val = 0
  · rw [h]
    exact tableFirst j k l
  · have hl := tableOther ⟨i.val-1, by omega⟩ j k l
    change row 41 (i.val-1+4) _ _ _ = true at hl
    rwa [show i.val-1+4 = i.val+3 by omega] at hl

private lemma bounds {s u v w x y z : ℕ}
    (hcase : s = 41)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 4456305 * initial s u v w x y z < 10^21) :
    u ≤ 16 ∧ v ≤ 8 ∧ w ≤ 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 ∧
    130271164065 * core u v w < 10^21 ∧ inspect s u v w x y z = true := by
  have hlo : 41 ≤ s := by omega
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      4456305 * initial 41 a b c d e f < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) hf))
  have hi : u ≤ 16 ∧ v ≤ 8 ∧ w ≤ 5 ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 := by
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
      rcases hcase with rfl
      · have hrow := table41 ⟨u-3, by omega⟩ ⟨v-1, by omega⟩ ⟨w-1, by omega⟩ ⟨x-1, by omega⟩
        simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
          Nat.sub_add_cancel hw, Nat.sub_add_cancel hx] using hrow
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
    100 * (23+1) ≤ 3^u * 7^v * 19^w ∧ 100 * (31+1) ≤ 3^u * 7^v * 19^w * 23^x ∧
    100 * (s+1) ≤ 3^u * 7^v * 19^w * 23^x * 31^y ∧
    100 * (a+1) ≤ initial s u v w x y z ∧
    100 * (p+1) ≤ initial s u v w x y z * a^i ∧
    100 * (q+1) ≤ initial s u v w x y z * a^i * p^j ∧
    100 * (r+1) ≤ initial s u v w x y z * a^i * p^j * q^k := by
  unfold value at bound
  have ha' : a ≤ a^i := grows (by omega) hi
  have hp' : p ≤ p^j := grows (by omega) hj
  have hq' : q ≤ q^k := grows (by omega) hk
  have hr' : r ≤ r^l := grows (by omega) hl
  have hd : 27 * 7 * 19 ≤ 3^u * 7^v * 19^w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hv)) (grows (by decide) hw)
  have he : 27 * 7 * 19 * 23 ≤ 3^u * 7^v * 19^w * 23^x :=
    Nat.mul_le_mul hd (grows (by decide) hx)
  have hf : 27 * 7 * 19 * 23 * 31 ≤ 3^u * 7^v * 19^w * 23^x * 31^y :=
    Nat.mul_le_mul he (grows (by decide) hy)
  have hA : 104975703 ≤ initial s u v w x y z :=
    Nat.mul_le_mul hf (hlo.trans (grows (by omega) hz))
  have hB : 104975703 * 43 ≤ initial s u v w x y z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 104975703 * 43 * 45 ≤ initial s u v w x y z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 104975703 * 43 * 45 * 47 ≤ initial s u v w x y z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc : initial s u v w x y z * 43 * 45 * 47 * 49 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 43 ≤ m) (hh : 2 ≤ e) : 43^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 104975703 * 43^2 * 43^2 * 43^2 * 43^2 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA (sq ha (by omega))) (sq (by omega) (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 104975703 * 900000 * 900000 * 900000 * 900000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 104975703 * 43 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 104975703 * 43 * 45 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 104975703 * 43 * 45 * 47 * 1000000000 ≤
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
      (sigma_bound (p := 19) (b := 18) (by decide) w))
      (sigma_bound (p := 23) (b := 22) (by decide) x)) (hb (m := 31) (by decide) y))
      (hb (m := s) (by omega) z)) (hb (m := a) (by omega) i))
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k)) (hb (m := r) (by omega) l)
  have he : 2 * 6 * 18 * 22 * 28^6 * total s a p q r u v w x y z i j k l ≤
      3 * 7 * 19 * 23 * 29^6 * value s a p q r u v w x y z i j k l := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tail_sound {s a p q r i j k l : ℕ} (oa : Odd a) (hlo : 41 ≤ s)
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
  have hn {m : ℕ} (hpr : m.Prime) (hm : m < 41) : T % m ≠ 0 := by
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
  have ratio : (a-1)^4*W ≤ a^4*T := by
    have hb {m : ℕ} (h : a ≤ m) (e : ℕ) : (a-1) * sigmaPE m e ≤ a*m^e := by
      simpa only [show a-1+1 = a by omega] using
        sigma_bound (p := m) (b := a-1) (by omega) e
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hb (le_refl _) i)
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k))
      (hb (m := r) (by omega) l)
    unfold T W
    convert hm using 1 <;> ring
  have hx : possible s a T W = true := by
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨⟨⟨ha,hd⟩,ratio⟩,?_⟩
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
    have avoid {d : ℕ} (pd : d.Prime) (h : d < 43) : a % d ≠ 0 :=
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
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) :
    82593 ∣ value s a p q r u v w x y z i j k l := by
  have h : 3^3 * 7^1 * 19^1 ∣ 3^u * 7^v * 19^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu)
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ hw)
  have hd : 82593 ∣ initial s u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul h (pow_dvd_pow _ hx)) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma exclude {s a p q r u v w x y z i j k l t : ℕ} (hlo : 41 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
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
    (tail_sound oa hlo pa pp pq pr ha hp hq hr hi hj hk hl)
  · simpa only [value, mul_assoc] using bound
  · simpa only [value, total, mul_assoc] using ht

set_option maxHeartbeats 900000 in
theorem notWeird {s a p q r u v w x y z i j k l : ℕ}
    (pz : s.Prime) (hcase : s = 41)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (weird : (value s a p q r u v w x y z i j k l).Weird) : False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 19 := by decide
  have px : Nat.Prime 23 := by decide
  have py : Nat.Prime 31 := by decide
  have hlo : 41 ≤ s := by omega
  have hhi : s ≤ 59 := by omega
  have hspos := pz.pos
  have hnv : ¬ 7 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 19 ∣ 3^u * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 23 ∣ 3^u * 7^v * 19^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 31 ≤ b) :
      ¬ b ∣ 3^u * 7^v * 19^w * 23^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ s ∣ 3^u * 7^v * 19^w * 23^x * 31^y :=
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
    by_cases hgap : t - 2*n < 50
    · exact tiny (divStart hu hv hw hx) hn hgap (exclude hlo pa pp pq pr ha hp hq hr hi hj hk hl oa op oq orr h1 cap ht bound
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

end OddWeird7x19x23x31x41

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  intro closes
  have allCases : ∀ (s : ℕ) (fixed : Bool),
      (s = 41) →
      closes [(3, 3, false), (7, 1, fixed), (19, 1, false), (23, 1, false),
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
    have choice : s = 41 := hcase
    suffices h : ∀ N : ℕ, N = OddWeird7x19x23x31x41.value s a p q r u v w x y z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird7x19x23x31x41.value, OddWeird7x19x23x31x41.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird7x19x23x31x41.notWeird pz choice pa pp pq pr oa op oq orr ha hp hq hr
      hu hv hw hx' hy' hz hi hj hk hl hN hweird
  exact allCases 41 false (by decide)
