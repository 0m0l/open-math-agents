import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-
# The 349 case of the odd weird number bound

Credit: @sturdy4days. This is one subcase of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906), for 315 * 349^u * p^v * q^i * r^j * s^k
below 10^21, with 351 ≤ p < q < r < s prime and all exponents positive.

For an abundant number we remove a set of proper divisors summing to
σ(n) - 2n. Abundance and the size bound leave 38 possible p and six
possible (u,v). For each starting product A = 315 * 349^u * p^v, we
certify all sums from 1100 through 9A/10 using a small bitset and
overlapping translates. A base expansion then passes the interval to
each larger prime power. Below 1100 we only need the residue 6 modulo
12. Five gaps remain. Divisibility eliminates three, and usually adding q
resolves the others. In the last two cases the size bound forces all
exponents after 349 to be one. A divisibility test rules out the final
linear equation in s for each q and r from a list of 26 primes.

The bitset and interval lemmas adapt @sturdy4days' 353 case, receipt 96288.
Source: https://github.com/sturdy4days/open-math-agents/commit/8fcef0a2526f0f9563ca316e08b26938b907c423

The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work in this repository.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace Divisors349

private def ds : List ℕ := [315,105,63,45,35,21,15,9,7,5,3,1]

private def primeList : List ℕ :=
  [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593]

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 2199) - 1
  ((mask l >>> 1100) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 2500 then central (d :: l) s
    else Nat.ble (d + 2199) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def candidate (p u v : ℕ) : List ℕ :=
  let a := 315 * 349 ^ u * p ^ v
  let all := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => ds.map fun d => d * 349 ^ i * p ^ j
  (all.filter (fun x => Nat.blt x a)).foldr put []

private def checkCore (p u v : ℕ) : Bool :=
  let a := 315 * 349 ^ u * p ^ v
  let l := candidate p u v
  ordered a a l && Nat.ble (9*a + 11000) (10*l.sum) && spans l l.sum

private def checkP (p : ℕ) : Bool :=
  checkCore p 1 1 && checkCore p 1 2 && checkCore p 1 3 &&
  checkCore p 2 1 && checkCore p 2 2 && checkCore p 3 1



private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 1100 ≤ t → 10 * t ≤ 9 * a → Paid a t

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
    (hl : 1100 ≤ t) (hu : t + 1100 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 1100)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 1100 < l.sum - 2199 by omega, decide_true, Bool.and_true,
    show 1100 + (t - 1100) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 1100 ≤ t) (hu : t + 1100 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 1100 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

private lemma ofCheckCore {p u v : ℕ} (h : checkCore p u v = true) :
    Full (315 * 349 ^ u * p ^ v) := by
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hu
  exact pay h.1.1 (dvd_refl _) (by omega)
    (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def primeList_completeData : PLift (∀ p : Fin 598, 351 ≤ p.val → p.val.Prime → p.val ∈ primeList) := ⟨by decide +kernel⟩

private theorem primeList_complete :
    ∀ p : Fin 598, 351 ≤ p.val → p.val.Prime → p.val ∈ primeList := primeList_completeData.down

private lemma inside {p : ℕ} (hp : p.Prime) (hl : 351 ≤ p) (hu : p < 598) :
    p ∈ primeList := primeList_complete ⟨p, hu⟩ hl hp

/- The small certificates are separated to bound peak memory in kernel reduction. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band0 : PLift ([353, 359, 367, 373].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band1 : PLift ([379, 383, 389, 397].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band2 : PLift ([401, 409, 419, 421].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band3 : PLift ([431, 433, 439, 443].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band4 : PLift ([449, 457, 461, 463].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band5 : PLift ([467, 479, 487, 491].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band6 : PLift ([499, 503, 509, 521].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band7 : PLift ([523, 541, 547, 557].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band8 : PLift ([563, 569, 571, 577].all checkP = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def band9 : PLift ([587, 593].all checkP = true) := ⟨by decide +kernel⟩

private lemma tested (p : ℕ) (hp : p ∈ primeList) : checkP p = true := by
  have h : primeList.all checkP = true := by
    change ([353, 359, 367, 373] ++
            [379, 383, 389, 397] ++
            [401, 409, 419, 421] ++
            [431, 433, 439, 443] ++
            [449, 457, 461, 463] ++
            [467, 479, 487, 491] ++
            [499, 503, 509, 521] ++
            [523, 541, 547, 557] ++
            [563, 569, 571, 577] ++
            [587, 593]).all checkP = true
    simp only [List.all_append, band0.down, band1.down, band2.down, band3.down, band4.down, band5.down, band6.down, band7.down, band8.down, band9.down, Bool.true_and]
  exact List.all_eq_true.mp h p hp

private lemma coreFull {p u v : ℕ} (hp : p ∈ primeList)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : u + v ≤ 4) : Full (315 * 349 ^ u * p ^ v) := by
  apply ofCheckCore
  have h := tested p hp
  simp only [checkP, Bool.and_eq_true] at h
  have cases : (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 1) := by omega
  rcases cases with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    tauto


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
    (cap : 11000 * (q+1) ≤ 9*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 1100 ≤ x ∧
        10*x ≤ 9*a ∧ (y = 0 ∨ 1100 ≤ y) := by
      by_cases h : t < 1100 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-1100) q
        have hm := Nat.mod_lt (t-1100) hq
        refine ⟨1100 + (t-1100)%q, (t-1100)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 9 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (9 * (a * q^j)) = 9 * (q * (a * q^j)) by ring]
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


private def value (p q r s u v i j k : ℕ) : ℕ :=
  315 * 349^u * p^v * q^i * r^j * s^k

private def total (p q r s u v i j k : ℕ) : ℕ :=
  624 * sigmaPE 349 u * sigmaPE p v * sigmaPE q i * sigmaPE r j * sigmaPE s k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/-- The size cap keeps the starting box finite. The three new bases are small
relative to the interval already obtained when they are introduced. -/
private lemma sizes {p q r s u v i j k : ℕ}
    (hp : 351 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s u v i j k < 10^21) :
    u+v ≤ 4 ∧ i ≤ 3 ∧
    11000 * (q+1) ≤ 9 * (315 * 349^u * p^v) ∧
    11000 * (r+1) ≤ 9 * (315 * 349^u * p^v * q^i) ∧
    11000 * (s+1) ≤ 9 * (315 * 349^u * p^v * q^i * r^j) := by
  unfold value at bound
  have hp' : p ≤ p^v := grows (by omega) hv
  have hq' : q ≤ q^i := grows (by omega) hi
  have hr' : r ≤ r^j := grows (by omega) hj
  have hs' : s ≤ s^k := grows (by omega) hk
  have ha : 38000000 ≤ 315 * 349^u * p^v := calc
    _ ≤ 315 * 349 * 351 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hu)) (by omega)
  have hb : 13000000000 ≤ 315 * 349^u * p^v * q^i := calc
    _ ≤ 38000000 * 351 := by decide
    _ ≤ _ := Nat.mul_le_mul ha (by omega)
  have hc : 4500000000000 ≤ 315 * 349^u * p^v * q^i * r^j := calc
    _ ≤ 13000000000 * 351 := by decide
    _ ≤ _ := Nat.mul_le_mul hb (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 349^5 ≤ 349^u * p^v := calc
      _ ≤ 349^(u+v) := Nat.pow_le_pow_right (by decide) h
      _ = 349^u * 349^v := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have he : 315 * 349^5 * 349 * 349 * 349 ≤ 315 * 349^u * p^v * q^i * r^j * s^k := by
      rw [Nat.mul_assoc 315 (349^u) (p^v)]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hm : 349^4 ≤ q^i := (Nat.pow_le_pow_right (by decide) h).trans
      (Nat.pow_le_pow_left (by omega) _)
    have he : 38000000 * 349^4 * 349 * 349 ≤
        315 * 349^u * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hm) (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 38000000 * 30000 * 30000 * 30000 ≤
        315 * 349^u * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 13000000000 * 300000 * 300000 ≤
        315 * 349^u * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hb (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 4500000000000 * 230000000 ≤
        315 * 349^u * p^v * q^i * r^j * s^k := Nat.mul_le_mul hc (by omega)
    omega

private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma ratio {a b p q r s : ℕ} (hp : a+1 ≤ p) (hq : b+1 ≤ q)
    (hr : q+2 ≤ r) (hs : r+2 ≤ s) (u v i j k : ℕ) :
    315*348*a*b^3 * total p q r s u v i j k ≤
      624*349*(a+1)*(b+1)^3 * value p q r s u v i j k := by
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left (315*624) (sigma_bound (p := 349) (a := 348) (by decide) u))
    (sigma_bound hp v)) (sigma_bound hq i))
    (sigma_bound (p := r) (a := b) (by omega) j))
    (sigma_bound (p := s) (a := b) (by omega) k)
  unfold total value
  convert hx using 1 <;> ring

/-- Coarse abundance bounds suffice except for the two last small gaps. -/
private lemma limits {p q r s u v i j k : ℕ}
    (hp : 351 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v i j k < total p q r s u v i j k) :
    10 * (total p q r s u v i j k - 2 * value p q r s u v i j k) ≤
      9 * value p q r s u v i j k ∧ p < 598 := by
  constructor
  · have hh := ratio (a := 350) (b := 350) hp (by omega) hr hs u v i j k
    norm_num at hh
    omega
  · by_contra! h
    have hh := ratio (a := 597) (b := 597) (p := p) h (by omega) hr hs u v i j k
    norm_num at hh
    omega


/-- When the first exponent is two and q is large, the size bound forces
exactly one copy of every prime after 349. -/
private lemma oneEach {p q r s v i j k : ℕ}
    (hp : 351 ≤ p) (hq : 665 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s 2 v i j k < 10^21) :
    v = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  unfold value at bound
  have hp' : 351 ≤ p^v := hp.trans (grows (by omega) hv)
  have hq' : 665 ≤ q^i := hq.trans (grows (by omega) hi)
  have hr' : 665 ≤ r^j := le_trans (by omega : 665 ≤ r) (grows (by omega) hj)
  have hs' : 665 ≤ s^k := le_trans (by omega : 665 ≤ s) (grows (by omega) hk)
  have big {a b : ℕ} (ha : 351 ≤ a) (hb : 2 ≤ b) : 351^2 ≤ a^b :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hx : 315 * 349^2 * 351^2 * 665 * 665 * 665 ≤
        315 * 349^2 * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (big hp (by omega))) hq') hr') hs'
    omega
  · by_contra! h
    have hx : 315 * 349^2 * 351 * 665^2 * 665 * 665 ≤
        315 * 349^2 * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
        ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega)))) hr') hs'
    omega
  · by_contra! h
    have hx : 315 * 349^2 * 351 * 665 * 665^2 * 665 ≤
        315 * 349^2 * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp') hq')
        ((Nat.pow_le_pow_left (by omega : 665 ≤ r) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))) hs'
    omega
  · by_contra! h
    have hx : 315 * 349^2 * 351 * 665 * 665 * 665^2 ≤
        315 * 349^2 * p^v * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp') hq') hr')
        ((Nat.pow_le_pow_left (by omega : 665 ≤ s) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    omega

private lemma rSmall {p q r s u v i j k : ℕ}
    (hp : 351 ≤ p) (hq : 665 ≤ q) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v i j k < total p q r s u v i j k) : r < 855 := by
  by_contra! h
  have hx : 315*348*350*664*854^2 * total p q r s u v i j k ≤
      624*349*351*665*855^2 * value p q r s u v i j k := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (315*624) (sigma_bound (p := 349) (a := 348) (by decide) u))
      (sigma_bound (a := 350) hp v)) (sigma_bound (a := 664) hq i))
      (sigma_bound (a := 854) h j))
      (sigma_bound (p := s) (a := 854) (by omega) k)
    unfold total value
    convert a using 1 <;> ring
  norm_num at hx
  omega

private def midPrimes : List ℕ :=
  [673,677,683,691,701,709,719,727,733,739,743,751,757,
   761,769,773,787,797,809,811,821,823,827,829,839,853]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def midData : PLift (∀ i : Fin 190, (665+i.val).Prime → 665+i.val ∈ midPrimes) :=
  ⟨by decide +kernel⟩

private lemma inMid {a : ℕ} (lo : 665 ≤ a) (hi : a < 855) (h : a.Prime) :
    a ∈ midPrimes := by
  have e : 665 + (a - 665) = a := by omega
  have test : (665 + (a-665)).Prime → 665+(a-665) ∈ midPrimes :=
    midData.down ⟨a-665,by omega⟩
  rwa [e, show (a.Prime → a ∈ midPrimes) ↔ a ∈ midPrimes from imp_iff_right h] at test

/-- The equation for the last prime is (b-a)s = a-t. A nonzero remainder
certifies that no natural number s can give this excess. -/
private def aCoeff (p q r : ℕ) := 624 * sigmaPE 349 2 * (1+p) * (1+q) * (1+r)
private def bCoeff (p q r : ℕ) := 630 * 349^2 * p * q * r
private def impossible (p t q r : ℕ) : Bool :=
  let a := aCoeff p q r
  let b := bCoeff p q r
  (a - t) % (b - a) != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lastData : PLift
    ((midPrimes.all fun q => midPrimes.all fun r =>
      impossible 353 666 q r && impossible 367 1026 q r) = true) := ⟨by decide +kernel⟩

private lemma noLast {p q r s t : ℕ}
    (h : impossible p t q r = true)
    (he : total p q r s 2 1 1 1 1 = 2 * value p q r s 2 1 1 1 1 + t) :
    False := by
  let a := aCoeff p q r
  let b := bCoeff p q r
  have e : a * (1+s) = b * s + t := by
    unfold a b aCoeff bCoeff
    simp only [total, value, sigmaPE, pow_one] at he ⊢
    convert he using 1 <;> ring
  rw [Nat.mul_add, Nat.mul_one] at e
  have eq : a-t = (b-a)*s := by rw [Nat.sub_mul]; omega
  change ((a-t) % (b-a) != 0) = true at h
  simp [eq] at h

private lemma noLarge {p q r s v i j k : ℕ}
    (hp : 351 ≤ p) (hq : 665 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s 2 v i j k < 10^21)
    (pq : q.Prime) (pr : r.Prime)
    (hab : 2 * value p q r s 2 v i j k < total p q r s 2 v i j k) :
    let t := total p q r s 2 v i j k - 2 * value p q r s 2 v i j k
    ¬ ((p = 353 ∧ t = 666) ∨ (p = 367 ∧ t = 1026)) := by
  have hmax := rSmall hp hq hs hab
  have hqL := inMid hq (by omega) pq
  have hrL := inMid (by omega) hmax pr
  have test := List.all_eq_true.mp (List.all_eq_true.mp lastData.down q hqL) r hrL
  rw [Bool.and_eq_true] at test
  obtain ⟨rfl, rfl, rfl, rfl⟩ := oneEach hp hq hr hs hv hi hj hk bound
  dsimp only
  rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
  · exact noLast (s := s) test.1 (by omega)
  · exact noLast (s := s) test.2 (by omega)

/-- For an odd multiple of 3 here, the excess of the divisor sum is 6 mod 12. -/
private def tiny (p : ℕ) := [1047,p,349] ++ ds

private def leftOver (p t : ℕ) : Bool :=
  (p == 353 && (t == 666 || t == 1014)) || (p == 359 && t == 666) ||
  (p == 367 && t == 1026) || (p == 379 && t == 1038)

private def quick (p : ℕ) : Bool :=
  let b := 315 * 349 * p
  ordered b b (tiny p) && (List.range 92).all fun j =>
    (mask (tiny p)).testBit (12*j+6) || leftOver p (12*j+6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def smallOKData : PLift (primeList.all quick = true) := ⟨by decide +kernel⟩

private theorem smallOK : primeList.all quick = true := smallOKData.down

private lemma tinyCases {p t n : ℕ} (hp : p ∈ primeList)
    (hd : 315 * 349 * p ∣ n) (hn : 0 < n) (h : t < 1100) (hr : t % 12 = 6) :
    Paid n t ∨ (p = 353 ∧ (t = 666 ∨ t = 1014)) ∨ (p = 359 ∧ t = 666) ∨
      (p = 367 ∧ t = 1026) ∨ (p = 379 ∧ t = 1038) := by
  have chk := List.all_eq_true.mp smallOK p hp
  simp only [quick, Bool.and_eq_true, List.all_eq_true] at chk
  have k := chk.2 (t/12) (List.mem_range.mpr (by omega))
  rw [show 12*(t/12)+6 = t by omega, Bool.or_eq_true] at k
  rcases k with k | k
  · exact Or.inl (pay chk.1 hd hn (ofMask (ofOrdered chk.1).1 t k))
  · right; simpa only [leftOver, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using k

private def repair (p q t : ℕ) : Bool :=
  let b := 315 * 349 * p * q
  let l := [1047,q,p,349] ++ ds
  ordered b b l && (mask l).testBit t


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def repair353Data : PLift
    ((List.range 310).all (fun i =>
      let q := 355+i
      (q == 355 || q == 356 || q == 359 || q == 664) || repair 353 q 666) = true) :=
  ⟨by decide +kernel⟩

private lemma repair353 {q : ℕ} (hq : 355 ≤ q) (h : q < 665)
    (pq : q.Prime) (hne : q ≠ 359) : repair 353 q 666 = true := by
  have hh := List.all_eq_true.mp repair353Data.down (q-355) (List.mem_range.mpr (by omega))
  simp only [show 355+(q-355) = q by omega, Bool.or_eq_true, beq_iff_eq] at hh
  have ha : q ≠ 355 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 355) pq
  have hb : q ≠ 356 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 356) pq
  have hc : q ≠ 664 := by rintro rfl; exact (by decide +kernel : ¬ Nat.Prime 664) pq
  exact hh.resolve_left (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def repair367Data : PLift
    ((List.range 296).all (fun i => repair 367 (369+i) 1026) = true) :=
  ⟨by decide +kernel⟩

private lemma repair367 {q : ℕ} (hq : 369 ≤ q) (h : q < 665) : repair 367 q 1026 = true := by
  have hh := List.all_eq_true.mp repair367Data.down (q-369) (List.mem_range.mpr (by omega))
  rwa [show 369+(q-369) = q by omega] at hh

private lemma ofRepair {p q t n : ℕ} (hd : 315 * 349 * p * q ∣ n) (hn : 0 < n)
    (h : repair p q t = true) : Paid n t := by
  simp only [repair, Bool.and_eq_true] at h
  exact pay h.1 hd hn (ofMask (ofOrdered h.1).1 t h.2)


private lemma mulMore {a b : ℕ} (c : ℕ) (h : a ∣ b) : a ∣ b * c :=
  dvd_trans h (dvd_mul_right b c)

private lemma divStart {p q r s u v i j k : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) :
    315 * 349 * p * q ∣ value p q r s u v i j k := by
  unfold value
  apply mulMore
  apply mulMore
  have hh (a e : ℕ) (he : 1 ≤ e) : a ∣ a ^ e := by simpa using pow_dvd_pow a he
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
    (hh _ _ hu)) (hh _ _ hv)) (hh _ _ hi)



private lemma sigma359 {e : ℕ} (he : 1 ≤ e) (hm : e ≤ 3) :
    5 ∣ sigmaPE 359 e ∨ 7 ∣ sigmaPE 359 e := by
  rcases (show e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl <;> decide

/-- Every gap is coprime to 5 and 7. The first exponent must therefore be
two, forcing the excess to be a multiple of 9. -/
private lemma remainders {p q r s u v i j k : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hs : u+v ≤ 4) (hm : i ≤ 3) :
    let w := total p q r s u v i j k
    12 ∣ w ∧ (u ≠ 2 → 5 ∣ w) ∧ (u = 2 → 9 ∣ w) ∧
      (p = 359 → 5 ∣ w ∨ 7 ∣ w) ∧ (q = 359 → 5 ∣ w ∨ 7 ∣ w) := by
  let w := total p q r s u v i j k
  have h1 : 624 * sigmaPE 349 u ∣ w := mulMore _ (mulMore _ (mulMore _ (dvd_mul_right _ _)))
  have h2 : sigmaPE p v ∣ w := mulMore _ (mulMore _ (mulMore _ (dvd_mul_left _ _)))
  have h3 : sigmaPE q i ∣ w := mulMore _ (mulMore _ (dvd_mul_left _ _))
  refine ⟨dvd_trans (mulMore _ (by decide : 12 ∣ 624)) h1, ?_, ?_, ?_, ?_⟩
  · intro he
    rcases (show u = 1 ∨ u = 3 by omega) with h | h <;>
      exact dvd_trans (by rw [h]; decide) h1
  · intro he
    exact dvd_trans (by rw [he]; decide) h1
  · intro he
    rw [he] at h2
    rcases sigma359 hv (by omega) with h | h
    · exact Or.inl (dvd_trans h h2)
    · exact Or.inr (dvd_trans h h2)
  · intro he
    rw [he] at h3
    rcases sigma359 hi hm with h | h
    · exact Or.inl (dvd_trans h h3)
    · exact Or.inr (dvd_trans h h3)

private lemma gapDivisors {t n w : ℕ} (hn : 315 ∣ n) (ht : t = w-2*n)
    (hs : t = 666 ∨ t = 1014 ∨ t = 1026 ∨ t = 1038) :
    (¬ 5 ∣ w) ∧ (¬ 7 ∣ w) := by
  rcases hs with h | h | h | h <;> constructor <;> omega

private lemma narrow {p t n w : ℕ} (hn : 315 ∣ n) (ht : t = w-2*n)
    (hp : p ≠ 359) (h9 : 9 ∣ w)
    (hg : (p = 353 ∧ (t = 666 ∨ t = 1014)) ∨ (p = 359 ∧ t = 666) ∨
      (p = 367 ∧ t = 1026) ∨ (p = 379 ∧ t = 1038)) :
    (p = 353 ∧ t = 666) ∨ (p = 367 ∧ t = 1026) := by
  rcases hg with ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨h,h'⟩
  · omega
  · exact (hp h).elim
  · exact .inr ⟨h,h'⟩
  · omega

private lemma lowPay {p q r s u v i j k : ℕ}
    (hp : 351 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s u v i j k < 10^21)
    (hn : 0 < value p q r s u v i j k) (ho : Odd (value p q r s u v i j k))
    (hpL : p ∈ primeList) (pq : q.Prime) (pr : r.Prime) (hex : u+v ≤ 4) (him : i ≤ 3)
    (hab : 2 * value p q r s u v i j k < total p q r s u v i j k)
    (hm : total p q r s u v i j k - 2 * value p q r s u v i j k < 1100) :
    Paid (value p q r s u v i j k)
      (total p q r s u v i j k - 2 * value p q r s u v i j k) := by
  let n := value p q r s u v i j k
  let w := total p q r s u v i j k
  have hd : 315 * 349 * p * q ∣ n := divStart hu hv hi
  have h1 := dvd_trans (dvd_mul_right _ _) hd
  have h0 : 315 ∣ n := dvd_trans (mulMore p (dvd_mul_right _ _)) h1
  obtain ⟨h12, h5, h9, hp7, hq7⟩ := remainders
    (p := p) (q := q) (r := r) (s := s) (j := j) (k := k) hu hv hi hex him
  have hres : (w-2*n) % 12 = 6 := by obtain ⟨m,he⟩ := ho; omega
  rcases tinyCases hpL h1 hn hm hres with h | gaps
  · exact h
  obtain ⟨h5', h7'⟩ := gapDivisors (w := w) h0 rfl (by
    rcases gaps with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h)))
  have h2 : u = 2 := Classical.byContradiction fun h => h5' (h5 h)
  have hq' : q ≠ 359 := fun e => (hq7 e).elim h5' h7'
  have hp' : p ≠ 359 := fun e => (hp7 e).elim h5' h7'
  have remain := narrow (w := w) h0 rfl hp' (h9 h2) gaps
  by_cases hsmall : q < 665
  · change Paid n (w-2*n)
    rcases remain with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h']
      rw [h] at hd
      exact ofRepair hd hn (repair353 (by rw [h] at hq; exact hq) hsmall pq hq')
    · rw [h']
      rw [h] at hd
      exact ofRepair hd hn (repair367 (by rw [h] at hq; exact hq) hsmall)
  · subst u
    exact False.elim (noLarge hp (le_of_not_gt hsmall) hr hs hv hi hj hk bound pq pr hab remain)

private lemma bigPrime {p : ℕ} (hp : 315 < p) : ¬ p ∣ 315 :=
  fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 315) h)) hp

private lemma sig315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide

theorem notWeird {p q r s u v i j k : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 351 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s u v i j k < 10^21) (hw : (value p q r s u v i j k).Weird) : False := by
  have h349 : Nat.Prime 349 := by decide +kernel
  have hnp : ¬ p ∣ 315 * 349^u :=
    ndvd_mul2 pp (bigPrime (by omega)) (ndvd_pow pp h349 (by omega))
  have hnq : ¬ q ∣ 315 * 349^u * p^v :=
    ndvd_mul2 pq (ndvd_mul2 pq (bigPrime (by omega))
      (ndvd_pow pq h349 (by omega))) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 315 * 349^u * p^v * q^i :=
    ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (bigPrime (by omega))
      (ndvd_pow pr h349 (by omega))) (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 315 * 349^u * p^v * q^i * r^j :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (bigPrime (by omega))
      (ndvd_pow ps h349 (by omega))) (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v i j k
  let w := total p q r s u v i j k
  have hsig : ∑ d ∈ n.divisors, d = w := by
    unfold n w value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp,
      sig_mul_pow h349 (by decide), sig315]
  have hpo : 0 < p := pp.pos
  have hqo : 0 < q := pq.pos
  have hro : 0 < r := pr.pos
  have hso : 0 < s := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hex, h7, cq, cr, cs⟩ := sizes hp hq hr hs hu hv hi hj hk bound
  obtain ⟨hcap, hmax⟩ := limits hp hq hr hs hab
  have hpL := inside pp hp hmax
  have hpay : Paid n (w-2*n) := by
    by_cases tinyGap : w - 2*n < 1100
    · have oddp {a : ℕ} (h : a.Prime) (hh : 2 < a) : Odd a :=
        by
          rw [Nat.odd_iff]
          exact h.eq_two_or_odd.resolve_left (by omega)
      have hodd : Odd n := by
        unfold n value
        exact (((((show Odd (315 : ℕ) by decide).mul ((show Odd (349 : ℕ) by decide).pow)).mul
          (oddp pp (by omega)).pow).mul (oddp pq (by omega)).pow).mul
          (oddp pr (by omega)).pow).mul (oddp ps (by omega)).pow
      exact lowPay hp hq hr hs hu hv hi hj hk bound hn hodd hpL pq pr hex h7 hab tinyGap
    · have ha := coreFull hpL hu hv hex
      have hb := extend (by positivity) pq hnq cq ha i
      have hc := extend (by positivity) pr hnr cr hb j
      exact extend (by positivity) ps hns cs hc k (w-2*n) (by omega) hcap
  obtain ⟨t, ht, he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end Divisors349

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,d⟩, _ | ⟨⟨e,f⟩, _ | ⟨⟨g,u⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, -, hd⟩, ⟨-, rfl, -, hf⟩, ⟨-, rfl, hu⟩⟩ := hx
  subst b d f
  rcases ys with _ | ⟨⟨p,v⟩, _ | ⟨⟨q,i⟩, _ | ⟨⟨r,j⟩, _ | ⟨⟨s,k⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, -, hv, ⟨hq, -, pq, -, hi, ⟨hr, -, pr, -, hj, ⟨hs, -, ps, -, hk, -⟩⟩⟩⟩ := hy
  suffices h : ∀ N : ℕ, N = Divisors349.value p q r s u v i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [Divisors349.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw _
  exact Divisors349.notWeird pp pq pr ps hp hq hr hs hu hv hi hj hk hN hw

