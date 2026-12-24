import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exact valuation 8 at five in the no-seven case

Write n = 3 * 5^8 * X * k, where X is the squarefree product of eight
other primes. Deficiency forces X > 43^8 and k ≤ 73. Giving weight
three to a smallest prime factor of k and weight one to the other
seven primes in X rules out composite k by a Bernoulli estimate.
A finite Euclidean descent excludes excesses σ(n) − 2n below 600,
both for k = 1 and for a single squared prime. The complementary
divisor sum is constructed by expanding the interval [600,100000].

The subset-mask and complement arguments follow the support-10 reductions
under Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.
The weighted estimate and Euclidean descent adapt PRs #273155 and #273309.
-/

namespace OMA.E470AtFive8
open Finset ArithmeticFunction
lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega
private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- Every possible smallest prime gives the same long initial interval.
private def seed (q : ℕ) : List ℕ :=
  let L := [1,3,5,15,25,75,125,375,625,1875,3125,9375,15625,46875,78125]
  L ++ (L.map (q*·)).filter (· ≤ 100000)

set_option maxHeartbeats 800000 in
private lemma seed_rep (q : ℕ) (hp : q.Prime) (hq : 11 ≤ q) (hu : q ≤ 43)
    (x : ℕ) (h : 600 ≤ x) (hx : x ≤ 100000) : Rep (234375*q) x := by
  have cases : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨
      q = 37 ∨ q = 41 ∨ q = 43 := by
    have hc : ∀ i : Fin 44, i.val.Prime → 11 ≤ i.val → i.val = 11 ∨ i.val = 13 ∨
        i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨
        i.val = 37 ∨ i.val = 41 ∨ i.val = 43 := by decide +kernel
    exact hc ⟨q,by omega⟩ hp hq
  have checked : checkBitsRange (subsetMask (seed q)) 600 100000 = true ∧
      (seed q).Nodup ∧ (∀ d ∈ seed q, d ∣ 234375*q) := by
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit checked.2.1 (testBit_of_checkBitsRange checked.1 h hx)
  exact ⟨t,fun d hd => checked.2.2 d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (m X : ℕ) := ∀ x : ℕ, 600 ≤ x → x ≤ 100000*X → Rep (m*X) x

private lemma grow {m p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense m X)
    (hfree : ¬ p ∣ m*X) (hstep : p ≤ 160*X) : Dense m (p*X) := by
  intro x hmin hmax
  have hm : m * (p*X) = p*(m*X) := by ring
  rw [hm]
  by_cases hsmall : x ≤ 100000*X
  · obtain ⟨t,ht,hs⟩ := h x hmin hsmall
    exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_left _ _), hs⟩
  let q := (x-600)/p
  let r := (x-600)%p+600
  have heq : r + p*q = x := by
    unfold r q
    have := Nat.mod_add_div (x-600) p
    omega
  have hr : 600 ≤ r ∧ r < p+600 := by unfold r; have := Nat.mod_lt (x-600) hp; omega
  have hq : 600 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ 100000*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p * (100000*X) = 100000*(p*X) by ring]
    omega
  obtain ⟨a,ha,hsa⟩ := h r hr.1 (by omega)
  obtain ⟨b,hb,hsb⟩ := h q hq hq'
  have hd : Disjoint a (b.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro t ht htb
    obtain ⟨v,_,rfl⟩ := mem_image.mp htb
    exact hfree ((dvd_mul_right p v).trans (ha _ ht))
  refine ⟨a ∪ b.image (p*·), ?_, ?_⟩
  · intro t ht
    rcases mem_union.mp ht with h1 | h2
    · exact (ha t h1).trans (dvd_mul_left _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    exact Nat.mul_dvd_mul_left p (hb v hv)
  · rw [sum_union hd, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh),
        ← mul_sum, hsa, hsb, heq]

private lemma dense_all (m : ℕ) (hd : Dense m 1) (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hcop : ∀ p ∈ S, p.Coprime m)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 400000000000000) :
    Dense m (∏ r ∈ S, r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let p := S.max' hs
      have hp : p ∈ S := S.max'_mem hs
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hp
      let X := ∏ r ∈ T, r
      have he : p*X = ∏ r ∈ S, r := mul_prod_erase S (fun r => r) hp
      have hh : Dense m X := by
        refine ih T (erase_ssubset hp) (by omega) (fun r hr => hS r (hT hr))
          (fun r hr => hcop r (hT hr)) ?_
        intro r hr
        rw [show 7-T.card = 7-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (S.le_max' r (hT hr))
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : 11^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (hS r (hT hr)).2)
      have hstep : p ≤ 160*X := by
        by_contra! h
        have hn : 11^T.card * (160*11^T.card)^(7-T.card) ≤ 400000000000000 := by
          have hhi := hlim p hp
          rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have ht : ∀ i : Fin 7, 400000000000000 < 11^i.val * (160*11^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ m*X := by
        apply hpr.coprime_iff_not_dvd.mp
        apply Nat.Coprime.mul_right (hcop p hp)
        apply Nat.Coprime.prod_right
        exact fun r hr => (Nat.coprime_primes hpr (hS r (hT hr)).1).mpr
          (Ne.symm (mem_erase.mp hr).1)
      rw [← he]
      exact grow hpr.pos (lt_of_lt_of_le (by positivity) hl) hh hfree hstep
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
      exact hd


private lemma cover (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hmin : ∃ q ∈ S, q ≤ 43)
    (hn : 234375 * (∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 600 ≤ e) (hu : e ≤ 2190*(∏ p ∈ S, p)) :
    Rep (234375 * ∏ p ∈ S, p) e := by
  obtain ⟨q,hq,hq43⟩ := hmin
  have hh := hp q hq
  let T := S.erase q
  have ht : T ⊆ S := erase_subset _ _
  have hc' : T.card = 7 := by have hg : T.card + 1 = S.card := card_erase_add_one hq; omega
  let X := ∏ p ∈ T, p
  have hX : q * X = ∏ p ∈ S, p := mul_prod_erase S (fun p => p) hq
  have hbound := Nat.mul_le_mul_right X hh.2
  have hd : Dense (234375*q) 1 := by
    unfold Dense
    simp only [mul_one]
    exact seed_rep _ hh.1 hh.2 hq43
  have d := dense_all (234375*q) hd T hc'.le (fun r hr => hp r (ht hr)) (by
    intro p hm
    have h := hp p (ht hm)
    have h3 := (Nat.coprime_primes h.1 Nat.prime_three).mpr (by omega)
    have h5 := (Nat.coprime_primes h.1 Nat.prime_five).mpr (by omega)
    exact (h3.mul_right (h5.pow_right 7)).mul_right
      ((Nat.coprime_primes h.1 hh.1).mpr (mem_erase.mp hm).1)) (by
    intro p _
    rw [hc', Nat.sub_self, pow_zero, mul_one]
    change X ≤ _
    omega)
  rw [← hX, ← mul_assoc]
  have hh' := Nat.mul_le_mul_right X hq43
  exact d e he (by change e ≤ 100000*X; omega)
namespace Sieve

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 299 then false
    else if v == 0 then true
    else if b ≤ 299 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+299)/a) v

def test (a b : Nat) : Bool :=
  cut 42 a b ((10^21+299)/a) (10^21/b)

def sift (q : Nat) : Bool :=
  q % 3 != 0 && q % 5 != 0 && q % 7 != 0 && (q == 11 || q % 11 != 0) && (q == 13 || q % 13 != 0)

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 10^21 ≤ b*q^r then true
    else if a*(q+1)^r ≤ b*q^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+2)
    else false

def block (r a b : Nat) : Bool :=
  decide (10^21 ≤ b*(r*a/(b-a+300))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => block 2 a b || test (4*a) b
  | depth+1, a, b, q =>
    let r := depth+3
    if block r a b then true
    else if decide (depth ≤ 1) && test (2^r*a) b then true
    else scan r a b (fun x => check depth (a*(x+1)) (b*x) (x+2)) 160 q

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 299) (fuel a b u v x y : Nat)
    (hx : 0 < x) (hu : x ≤ u) (hv : y ≤ v) (h : a*x = b*y+e) :
    cut fuel a b u v = false := by
  induction fuel generalizing a b u v x y with
  | zero => rfl
  | succ fuel ih =>
    have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; omega
    rw [cut]
    simp only [beq_eq_false_iff_ne.mpr (show u ≠ 0 by omega),
      beq_eq_false_iff_ne.mpr ha, Bool.false_or, Bool.false_eq_true, if_false]
    split
    · rfl
    next ha7 =>
      have hy : 0 < y := by
        by_contra! h0
        rw [show y = 0 by omega, mul_zero] at h
        have := Nat.mul_le_mul_left a (show 1 ≤ x from hx)
        rw [mul_one] at this
        omega
      rw [if_neg (show ¬ (v == 0) = true by simp; omega)]
      split
      · rfl
      next hb7 =>
        split
        · have hd : a*x = a%b*x + b*(a/b*x) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have hq : a/b*x ≤ y := by
            have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add, mul_one]; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
          have heq : a%b*x = b*(y-a/b*x)+e := by
            have := Nat.mul_le_mul_left b hq
            rw [Nat.mul_sub]
            omega
          exact ih _ _ _ _ x (y-a/b*x) hx hu
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm]; exact le_trans (by omega : b*(y-a/b*x) ≤ a%b*x)
                (Nat.mul_le_mul_left _ hu))) heq
        · have hd : b*y = b%a*y + a*(b/a*y) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have heq : a*(x-b/a*y) = b%a*y+e := by rw [Nat.mul_sub]; omega
          have hp : 0 < x-b/a*y := by
            by_contra! h0
            rw [show x-b/a*y = 0 by omega, mul_zero] at heq
            omega
          exact ih _ _ _ _ (x-b/a*y) y hp
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm,heq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he7)) hv heq

private lemma sift_true {q : Nat} (hp : q.Prime) (hq : 11 ≤ q) : sift q = true := by
  have h (d : Nat) (h1 : 1 < d) (h2 : d < 11) : q % d ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  have h' (d : ℕ) (hd : 1 < d) : q = d ∨ q % d ≠ 0 := by
    by_cases he : q % d = 0
    · have hg := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    exact .inr he
  simp [sift,h' 11 (by decide), h' 13 (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),h 7 (by decide) (by decide)]

private lemma pointwise_bound (R p : ℕ) (hR : 0 < R) (hp : 0 < p) :
    (R+1)^(R+1) * p^R ≤ R^R * (p+1)^(R+1) := by
  let x : ℚ := R * ((p:ℚ) + 1) / (((R:ℚ)+1) * p)
  have hx : 0 < x := by unfold x; positivity
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ x - 1 by linarith) (R+1)
  have he : 1 + ((R+1 : ℕ) : ℚ) * (x-1) = (R:ℚ) / p := by
    unfold x
    push_cast
    field_simp
    ring
  rw [he, add_sub_cancel] at h
  unfold x at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hc : R * ((R+1) * p)^(R+1) ≤ (R * (p+1))^(R+1) * p := by
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hR hp)
  rw [mul_pow, mul_pow, pow_succ p, pow_succ R] at hc
  nlinarith only [hc]

-- Multiplication of the pointwise estimates compares Y / X to (1 + 1/R)^r.
private lemma lower_bound (T : Finset ℕ) (r : ℕ) (hc : T.card = r)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^r) :
    (R+1)^r * (∏ p ∈ T, p) ≤ R^r * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^r * X^R ≤ (R^R)^r * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^r * X)^(R+1) ≤ (R^r * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^r * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
      _ ≤ ((R^R)^r * Y^(R+1)) * R^r := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^r), ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))


private lemma bern (R r : ℕ) : (R+r) * R^r ≤ R*(R+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,← mul_assoc R]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    nlinarith only [Nat.zero_le (r*R^r)]

private structure Valid (S : Finset ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p
  hb : 0 < b
  he : 0 < e
  he7 : e ≤ 299
  hcap : b*(∏ p ∈ S, p) < 10^21
  heq : a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e

variable {S : Finset ℕ} {r a b e : ℕ}

private lemma cap (h : Valid S r a b e) (hr : 0 < r) :
    b * (r*a/(b-a+300))^r < 10^21 := by
  let R := r*a/(b-a+300)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  apply lt_of_le_of_lt _ h.hcap
  apply Nat.mul_le_mul_left
  change R^r ≤ X
  by_contra! hlt
  have hR : 0 < R := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow hr.ne'] at hlt
    omega
  have hlow : (R+1)^r * X ≤ R^r * Y :=
    lower_bound S r h.hc (fun p hp => (h.hp p hp).1.pos) R hR hlt.le
  have hc : (b+300)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+300) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+300) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+300)*R^r) = ((b+300)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+300)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+300)*X) = ((b+300)*R^r)*X := by ring
      _ ≤ a*(R+1)^r * X := Nat.mul_le_mul_right _ hhi
      _ = a*((R+1)^r * X) := by ring
      _ ≤ a*(R^r*Y) := Nat.mul_le_mul_left a hlow
      _ = _ := by ring
  have heq : a*Y = b*X+e := h.heq
  have he := h.he7
  rw [add_mul] at hh
  omega

private lemma test_false (h : Valid S r a b e) : test (2^r*a) b = false := by
  have hd : 2^r ∣ ∏ q ∈ S, (q+1) := by
    rw [← h.hc, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := (h.hp q hq).1.odd_of_ne_two (by have := (h.hp q hq).2; omega)
    obtain ⟨i,hi⟩ := hq'
    exact ⟨i+1, by omega⟩
  obtain ⟨x,hx⟩ := hd
  let y := ∏ q ∈ S, q
  have heq : 2^r*a*x = b*y + e := by
    rw [mul_comm (2^r) a, mul_assoc, ← hx]
    exact h.heq
  have ha : 0 < 2^r*a := by
    by_contra! h0
    rw [show 2^r*a = 0 by omega, zero_mul] at heq
    have := h.he
    omega
  have hx' : 0 < x := by
    by_contra! h0
    rw [show x = 0 by omega, mul_zero] at heq
    have := h.he
    omega
  have hcap : b*y < 10^21 := h.hcap
  exact cut_false h.he h.he7 _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he7; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S r a b e) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 10^21 ∧ b*q^r < a*(q+1)^r := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  have hl : q^r ≤ X := by
    rw [← h.hc, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hlo
  have hu : q^r * Y ≤ (q+1)^r * X := by
    rw [← h.hc, ← prod_const, ← prod_const]
    unfold X Y
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by
      rw [mul_add, add_mul, one_mul, mul_one]
      exact Nat.add_le_add_left (hlo i hi) _)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h.hcap, ?_⟩
  have ht : b*X < a*Y := h.heq ▸ Nat.lt_add_of_pos_right h.he
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*q^r*X = q^r*(b*X) := by ring
    _ < q^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hq)
    _ = a*(q^r*Y) := by ring
    _ ≤ a*((q+1)^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma scan_false (h : Valid S r a b e) (p : Nat) (hp : p ∈ S)
    (hmin : ∀ x ∈ S, p ≤ x) (next : Nat → Bool) (hn : next p = false)
    (fuel q : Nat) (hq : q ≤ p) (hq' : q%2 = 1) :
    scan r a b next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨h1,h2⟩ := cutoff h (fun x hx => hq.trans (hmin x hx)) (by omega)
    rw [scan, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    obtain ⟨hpr,hp18⟩ := h.hp p hp
    by_cases he : q = p
    · rw [he, sift_true hpr hp18, hn]; rfl
    have hp6 : p%2 = 1 := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      omega
    split
    · exact ih _ (by omega) (by omega)
    · rfl

private lemma check_false (j a b q : Nat) (S : Finset Nat) (h : Valid S (j+2) a b e)
    (hq : q%2 = 1) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have hc := cap h (by decide)
    have ht : test (4*a) b = false := test_false h
    simp only [check, block, decide_eq_false (not_le_of_gt hc), ht, Bool.false_or]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht : (decide (j ≤ 1) && test (2^(j+3)*a) b) = false := by
      rw [show test (2^(j+3)*a) b = false from test_false h,Bool.and_false]
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp18⟩ := h.hp p hp
    have hp6 : p%2 = 1 := by
      obtain ⟨t,ht'⟩ := hpr.odd_of_ne_two (by omega)
      omega
    have hx : Valid (S.erase p) (j+2) (a*(p+1)) (b*p) e := by
      refine ⟨?_,fun x hm => h.hp x (mem_of_mem_erase hm),Nat.mul_pos h.hb hpr.pos,
        h.he,h.he7,?_,?_⟩
      · have hcard := h.hc
        have := card_erase_add_one hp
        omega
      · rw [mul_assoc,mul_prod_erase S (fun x => x) hp]
        exact h.hcap
      · rw [mul_assoc, mul_assoc b, mul_prod_erase S (fun x => x) hp,
          mul_prod_erase S (fun x => x+1) hp]
        exact h.heq
    have hl : ∀ x ∈ S.erase p, p+2 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx18⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have hs' := scan_false h p hp hmin (fun x => check j (a*(x+1)) (b*x) (x+2))
      (ih _ _ _ _ hx (by omega) hl) 160 q (hlo p hp) hq
    have hb : block (j+3) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, hs', Bool.false_eq_true, if_false]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma ordinary (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hn : 1171875*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 976562*(∏ p ∈ S, (p+1)) = 1171875*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hh : Valid S (6+2) 976562 1171875 e :=
    ⟨hc,hp,by decide,he,by omega,hn,heq⟩
  have hbad := check_false 6 _ _ 11 S hh (by decide) (fun p hm => (hp p hm).2)
  have ok : check 6 976562 1171875 11 = true := by decide +kernel
  simp [ok] at hbad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma square (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (k : ℕ) (hk : k.Prime) (hl : 11 ≤ k) (hu : k ≤ 73)
    (hn : 1171875*k^2*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 976562*(k^2+k+1)*(∏ p ∈ S, (p+1)) = 1171875*k^2*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hh : Valid S (5+2) (976562*(k^2+k+1)) (1171875*k^2) e :=
    ⟨hc,hp,by positivity,he,by omega,hn,heq⟩
  have hbad := check_false 5 _ _ 11 S hh (by decide) (fun p hm => (hp p hm).2)
  have ok : ∀ i : Fin 74, 11 ≤ i.val → i.val.Prime →
      check 5 (976562*(i.val^2+i.val+1)) (1171875*i.val^2) 11 = true := by decide +kernel
  exact Bool.noConfusion ((ok ⟨k,by omega⟩ hl hk).symm.trans hbad)

end Sieve

namespace Sieve
set_option maxHeartbeats 700000 in
private lemma weighted (T : Finset ℕ) (hc : T.card = 7)
    (hp : ∀ p ∈ T, 0 < p) (p : ℕ) (hp0 : 0 < p)
    (hX : p^3 * (∏ r ∈ T, r) ≤ 17^3 * 53^7) :
    (18*54^7) * (p * ∏ r ∈ T, r) ≤ (17*53^7) * ((p+1) * ∏ r ∈ T, (r+1)) := by
  let Z := ∏ r ∈ T, r
  let W := ∏ r ∈ T, (r+1)
  have hb : (54^54)^7 * Z^53 ≤ (53^53)^7 * W^54 := by
    have h := prod_le_prod (s:=T) (f:=fun r => (53+1)^(53+1) * r^53)
      (g:=fun r => 53^53 * (r+1)^(53+1)) (fun _ _ => Nat.zero_le _)
      (fun r h => pointwise_bound 53 r (by decide) (hp r h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc, show 53+1=54 by decide] at h
    exact h
  have hd : 18^54 * p^51 ≤ 17^51 * (p+1)^54 := by
    have h := Nat.pow_le_pow_left (pointwise_bound 17 p (by decide) hp0) 3
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    simpa only [show 17+1=18 by decide, show 17*3=51 by decide, show 18*3=54 by decide] using h
  have hh (x y : ℕ) :
      (18*54^7 * (x*y))^54 = (18^54 * x^51) * ((54^54)^7 * y^53) * (x^3*y) := by
    ring
  have hu (x y : ℕ) :
      (17*53^7 * (x*y))^54 = (17^51 * x^54) * ((53^53)^7 * y^54) * (17^3*53^7) := by
    ring
  have hn : (18*54^7 * (p*Z))^54 ≤ (17*53^7 * ((p+1)*W))^54 := by
    rw [hh,hu]
    exact Nat.mul_le_mul (Nat.mul_le_mul hd hb) hX
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by decide)))

private lemma no_composite (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ r ∈ S, r.Prime) (k : ℕ) (hkm : k ∈ S)
    (hn : 234375 * (∏ r ∈ S, r) * k^2 < 10^21)
    (hr : 390624 * (∏ r ∈ S, (r+1)) < 2 * (234375 * ∏ r ∈ S, r)) : False := by
  let T := S.erase k
  let X := ∏ r ∈ S, r
  let Y := ∏ r ∈ S, (r+1)
  have hcard : T.card = 7 := by
    have h : T.card+1 = 8 := (card_erase_add_one hkm).trans hc
    omega
  have hx : k * (∏ r ∈ T, r) = X := mul_prod_erase S (fun r => r) hkm
  have hy : (k+1) * (∏ r ∈ T, (r+1)) = Y := mul_prod_erase S (fun r => r+1) hkm
  have hcap : k^3 * (∏ r ∈ T, r) ≤ 17^3 * 53^7 := by
    rw [show k^3 = k^2*k by ring, mul_assoc, hx, mul_comm]
    have hh : 234375 * (X*k^2) < 10^21 := by rw [← mul_assoc]; exact hn
    clear * - hh
    omega
  have hh := weighted T hcard (fun r hm => (hp r (mem_of_mem_erase hm)).pos) k
    (hp k hkm).pos hcap
  rw [hx, hy] at hh
  change 390624 * Y < 2 * (234375 * X) at hr
  clear * - hr hh
  omega


private lemma sig_pow (j : ℕ) :
    sigma 1 (3*5^j) = 4 * ∑ i ∈ range (j+1), 5^i := by
  have h3 : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right j),
    h3,sigma_one_apply_prime_pow Nat.prime_five]

private lemma sig6 : sigma 1 46875 = 78124 := by
  rw [show 46875 = 3 * 5^6 by decide,sig_pow]; decide
private lemma sig7 : sigma 1 234375 = 390624 := by
  rw [show 234375 = 3 * 5^7 by decide,sig_pow]; decide
private lemma sig8 : sigma 1 1171875 = 1953124 := by
  rw [show 1171875 = 3 * 5^8 by decide,sig_pow]; decide
private lemma case_of_prime {r : ℕ} (hp : r.Prime) (h : 11 ≤ r) :
    Nat.Coprime 3 r ∧ Nat.Coprime 5 r :=
  ⟨(Nat.coprime_primes Nat.prime_three hp).mpr (by omega),
    (Nat.coprime_primes Nat.prime_five hp).mpr (by omega)⟩

set_option maxHeartbeats 1400000 in
private lemma finish (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (n k : ℕ) (hk : n = 1171875 * (∏ p ∈ S, p) * k)
    (hmem : ∀ p : ℕ, p.Prime → p ∣ k → p ∈ S)
    (hn : n < 10^21) (hn0 : 0 < n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : n.Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  change n = 1171875*X*k at hk
  have hx : 0 < X := prod_pos (fun r hm => (hp r hm).1.pos)
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hbig : 1171875*X ∣ n := ⟨k,hk⟩
  have hle := Nat.le_of_dvd hn0 hbig
  have hcop (j : ℕ) : Nat.Coprime (3*5^j) X := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨a,b⟩ := case_of_prime (hp r hr).1 (hp r hr).2
    exact a.mul_left (b.pow_left _)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S (fun r h => (hp r h).1)]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1
  have hproper (d : ℕ) (hd : d ∣ 1171875) (hl : d*X < n) :
      sigma 1 (d*X) < 2 * (d*X) := by
    have hsmall := hdef _ (Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul hd (dvd_refl X)).trans hbig,hl⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsmall _
  have hprev : 390624*Y < 2*(234375*X) := by
    have hh := hproper 234375 (by decide) (by omega)
    rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 234375 X from hcop 7),
      sig7,hsX] at hh
    exact hh
  have hku : k ≤ 73 := by
    have hlo : 43^8 < X := by
      by_contra! ht
      have hh : 44^8*X ≤ 43^8*Y := lower_bound S 8 hc (fun r h => (hp r h).1.pos) 43 (by decide) ht
      clear * - hprev hh
      omega
    by_contra! ht
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 1171875 hlo.le) ht
    omega
  have cases : k = 1 ∨ k.Prime ∧ k ∈ S := by
    by_cases h1 : k = 1
    · exact .inl h1
    have hr : 390624 * Y < 2 * (234375*X) := by
      have hh := hproper 234375 (by decide) (by
        rw [hk]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right X (by decide : 234375 ≤ 1171875))
          (lt_mul_of_one_lt_right (by omega) (by omega)))
      rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 234375 X from hcop 7),
        sig7,hsX] at hh
      exact hh
    have hp' : k.Prime := by
      by_contra hnp
      have hm := Nat.minFac_sq_le_self hk0 hnp
      apply no_composite S hc (fun r h => (hp r h).1)
        k.minFac (hmem _ (Nat.minFac_prime h1) (Nat.minFac_dvd k)) _ hr
      rw [hk] at hn
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right X
        (by decide : 234375 ≤ 1171875)) hm) hn
    exact .inr ⟨hp',hmem _ hp' (dvd_refl _)⟩
  have hcop' (j : ℕ) : Nat.Coprime (3*5^j) (X*k) := by
    apply Nat.Coprime.mul_right (hcop j)
    rcases cases with h1 | ⟨hk',hm⟩
    · simp [h1]
    obtain ⟨h3,h5⟩ := case_of_prime hk' (hp _ hm).2
    exact h3.mul_left (h5.pow_left _)
  let V := sigma 1 (X*k)
  have hab : 2*n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have heq : sigma 1 n = 1953124*V := by
    rw [hk,mul_assoc,isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime 1171875 (X*k) from hcop' 8),sig8]
  have hnk : n = 1171875*(X*k) := by rw [hk,mul_assoc]
  have hlim : 390624*V < 2*(234375*(X*k)) := by
    have hsmall := hdef (234375*(X*k)) (Nat.mem_properDivisors.mpr (by
      rw [hnk]
      exact ⟨Nat.mul_dvd_mul (by decide : 234375 ∣ 1171875) (dvd_refl _),
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)⟩))
    have hh : sigma 1 (234375*(X*k)) < 2*(234375*(X*k)) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
      exact Nat.add_lt_add_right hsmall _
    rw [isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime 234375 (X*k) from hcop' 7),sig7] at hh
    exact hh
  let e := 976562*V-n
  have he : 0 < e := by unfold e; omega
  have heq' : 976562*V = n+e := by unfold e; omega
  have hu : sigma 1 n - 2*n ≤ 2190*X := by
    have hm := Nat.mul_le_mul_left X hku
    omega
  have facts : 300 ≤ e ∧ ∃ q ∈ S, q ≤ 43 := by
    rcases cases with h1|⟨hpr,hm⟩
    · rw [h1,mul_one] at hk
      have hv : V = Y := by unfold V; rw [h1,mul_one,hsX]
      refine ⟨ordinary S hc hp (by rw [← hk];exact hn) e he (by rw [hv,hk] at heq';exact heq'),?_⟩
      by_contra! h
      have hrat : 44^8 * Y ≤ 45^8 * X := by
        unfold X Y
        rw [← hc,← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by have := h i hi; omega)
      clear * - hrat hv hk heq' he
      omega
    let T := S.erase k
    let Z := ∏ p ∈ T, p
    let W := ∏ p ∈ T, (p+1)
    have ht : T.card = 7 := by have hh : T.card + 1 = 8 := (card_erase_add_one hm).trans hc; omega
    have ht' : T ⊆ S := erase_subset _ _
    have hx' : k*Z = X := mul_prod_erase S (fun r => r) hm
    have hk' : n = 1171875*k^2*Z := by rw [hk,← hx'];ring
    have hkc : k.Coprime Z := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpr (hp q (ht' hq)).1).mpr
        (Ne.symm (mem_erase.mp hq).1)
    have hks : sigma 1 (k^2) = k^2 + k + 1 := by
      rw [sigma_one_apply_prime_pow hpr]
      simp [sum_range_succ]
      ring
    have hz : sigma 1 Z = W := by
      unfold Z W
      rw [isMultiplicative_sigma.map_prod_of_prime T (fun r h => (hp r (ht' h)).1)]
      apply prod_congr rfl
      intro p hm'
      simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p (ht' hm')).1
    have hv : V = (k^2+k+1)*W := by
      unfold V
      rw [show X*k = k^2*Z by rw [← hx'];ring,
        isMultiplicative_sigma.map_mul_of_coprime (hkc.pow_left 2),hks,hz]
    refine ⟨square T ht (fun r h => hp r (ht' h)) k hpr (hp k hm).2 hku
      (by rw [← hk']; exact hn) e he ?_,?_⟩
    · change 976562*(k^2+k+1)*W = 1171875*k^2*Z+e
      rw [mul_assoc,← hv,← hk']
      exact heq'
    by_contra! h
    have hrat : 44^7 * W ≤ 45^7 * Z := by
      unfold Z W
      rw [← ht,← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by have := h i (ht' hi); omega)
    have hkrat : 1936*(k^2+k+1) ≤ 1981*k^2 := by
      have hl : 44 ≤ k := h k hm
      nlinarith [Nat.mul_le_mul_left k hl]
    have hh := Nat.mul_le_mul hkrat hrat
    rw [mul_mul_mul_comm, mul_mul_mul_comm 1981, ← hv] at hh
    rw [mul_assoc] at hk'
    clear * - hh hk' heq' he
    omega
  have hcap : 234375*X < 10^21 := by omega
  obtain ⟨t,ht,hst⟩ := cover S hc hp facts.2 hcap (sigma 1 n - 2*n) (by omega) hu
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d hd
  have hde : d ≤ sigma 1 n - 2*n := by
    rw [← hst]
    exact single_le_sum (f:=fun r => r) (fun _ _ => Nat.zero_le _) hd
  exact Nat.mem_properDivisors.mpr ⟨(ht d hd).trans ((Nat.mul_dvd_mul
    (by decide : 234375 ∣ 1171875) (dvd_refl X)).trans hbig), by omega⟩

end Sieve
theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4.H1 := by
  intro n hn ho ha hdef h3 hcard h9 _ h7 h5 h5'
  have hn0 := ho.pos
  let A : Finset ℕ := {3,5}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 5 ∣ 390625).trans h5,hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 2 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hsmall : ∀ i : Fin 11, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 7 := by
      unfold A
      decide
    rcases hsmall ⟨p,hlt⟩ hpr he with h|h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  let X := ∏ p ∈ S, p
  have hbase : 1171875 ∣ n :=
    (by decide : Nat.Coprime 3 390625).mul_dvd_of_dvd_of_dvd h3 h5
  have hcop : Nat.Coprime 1171875 X := by
    apply Nat.Coprime.prod_right
    intro p h
    obtain ⟨a,b⟩ := Sieve.case_of_prime (hp p h).1 (hp p h).2
    exact a.mul_left (b.pow_left 8)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hbase hdiv
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have hmem (p : ℕ) (h : p.Prime) (hd : p ∣ k) : p ∈ S := by
    have hne : p ≠ 5 := by
      rintro rfl
      apply h5'
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 390625 ∣ 1171875) X) hd
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨h,hd.trans hkn,hn0.ne'⟩,?_⟩
    have hne3 : p ≠ 3 := by
      rintro rfl
      apply h9
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 1171875) X) hd
    simp [A,hne,hne3]
  exact Sieve.finish S hc hp n k hk hmem hn hn0 ha hdef

end OMA.E470AtFive8

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4.H1 := OMA.E470AtFive8.solve
