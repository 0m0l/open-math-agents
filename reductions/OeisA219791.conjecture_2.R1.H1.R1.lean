import OMAReductions.R_OeisA219791_conjecture_2_R1

-- Reduction OeisA219791.conjecture_2.R1.H1.R1 of step OeisA219791.conjecture_2.R1.H1
-- Credit: @detochenko
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3cef3be04dee2e1023b0bbaedc1dadfafc974fd1/reductions/OeisA219791.conjecture_2.R1.lean#L37-L110 (via LTS Wiki)
-- Parent reduction and its factor lemmas: @desenyon, OeisA219791.conjecture_2.R1.

/-
# A comparison using only composite values

Write m = (x(n-x))^(2^k)+1 and p = minFac m. A split lost on moving
from the fourth-root to the cube-root threshold satisfies p³ ≤ m < p⁴.
The cofactor w = m/p then satisfies p² ≤ w < p³ and minFac w ≥ p.
Consequently w is prime or the product of two primes. This is an exact
description of the loss, with multiplicities allowed in the three factors.

It suffices for the balanced semiprimes alone to outnumber these losses.
The first estimate compares two bands of semiprimes. The second controls
the three-factor contribution. Neither estimate counts prime values of m.
-/

namespace OMA.R_OeisA219791_conjecture_2_R1_H1_R1

open Finset
open scoped Classical
open OMA.R_OeisA219791_conjecture_2_R1 (balanced_factors prime_factor_class paired_of_composite)

/-- Unbalanced semiprimes are fewer than two thirds as numerous as
balanced semiprimes, for each fixed exponent and sufficiently large sums. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
    let F := fun x : ℕ => (x * (n - x)) ^ (2 ^ k) + 1
    let good := fun p : ℕ => p.Prime ∧ 2 < p ∧ 2^(k+1) ∣ p-1
    let S := Icc 1 (n/2)
    let B := S.filter fun x => ∃ p q, good p ∧ good q ∧
      p < q ∧ q < p^2 ∧ p*q = F x
    let U := S.filter fun x => ∃ p q, good p ∧ good q ∧
      p^2 ≤ q ∧ q < p^3 ∧ p*q = F x
    3 * U.card < 2 * B.card

/-- Among the lost splits, three-prime products occur at most half as
often as the unbalanced semiprimes. Each split is counted once. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N,
    let F := fun x : ℕ => (x * (n - x)) ^ (2 ^ k) + 1
    let good := fun p : ℕ => p.Prime ∧ 2 < p ∧ 2^(k+1) ∣ p-1
    let S := Icc 1 (n/2)
    let U := S.filter fun x => ∃ p q, good p ∧ good q ∧
      p^2 ≤ q ∧ q < p^3 ∧ p*q = F x
    let T := S.filter fun x => ∃ p q r, good p ∧ good q ∧ good r ∧
      p ≤ q ∧ q ≤ r ∧ q*r < p^3 ∧ p*(q*r) = F x
    2 * T.card ≤ U.card

lemma least_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p*q).minFac = p := by
  have pm : (p*q).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])
  have ub := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases pm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq pm hp).mp h
  · have := (Nat.prime_dvd_prime_iff_eq pm hq).mp h
    omega

lemma least_triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) : (p*(q*r)).minFac = p := by
  have hqr2 : 2 ≤ q*r := by nlinarith [hq.two_le,hr.two_le]
  have pm : (p*(q*r)).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le])
  have ub := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p (q*r))
  rcases pm.dvd_mul.mp (Nat.minFac_dvd (p*(q*r))) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq pm hp).mp h
  · rcases pm.dvd_mul.mp h with hq' | hr'
    · have := (Nat.prime_dvd_prime_iff_eq pm hq).mp hq'
      omega
    · have := (Nat.prime_dvd_prime_iff_eq pm hr).mp hr'
      omega

lemma large_split {n x : ℕ} (k : ℕ) (hn : 16 ≤ n) (hx : x ∈ Icc 1 (n/2)) :
    16 ≤ (x * (n-x))^(2^k) + 1 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  have ht : n ≤ x*(n-x) + 1 := by
    have h := Nat.zero_le ((x-1)*((n-x)-1))
    zify [show 1 ≤ x by omega, show 1 ≤ n-x by omega, show x ≤ n by omega] at h ⊢
    nlinarith
  have := Nat.le_self_pow (show 2^k ≠ 0 by positivity) (x*(n-x))
  omega

lemma loss_of_product {p w : ℕ} (hp : 0 < p) (least : (p*w).minFac = p)
    (lo : p^2 ≤ w) (hi : w < p^3) :
    (p*w).minFac^3 ≤ p*w ∧ p*w < (p*w).minFac^4 := by
  rw [least]
  constructor
  · simpa only [← pow_succ'] using Nat.mul_le_mul_left p lo
  · simpa only [← pow_succ'] using Nat.mul_lt_mul_of_pos_left hi hp

/-- The fourth-root-only range, with all forced prime congruences. -/
lemma loss_iff {k t m : ℕ} (hm : 16 ≤ m) (hF : m = t^(2^k)+1) :
    let good := fun p : ℕ => p.Prime ∧ 2 < p ∧ 2^(k+1) ∣ p-1
    (m.minFac^3 ≤ m ∧ m < m.minFac^4) ↔
      (∃ p q, good p ∧ good q ∧ p^2 ≤ q ∧ q < p^3 ∧ p*q = m) ∨
      (∃ p q r, good p ∧ good q ∧ good r ∧ p ≤ q ∧ q ≤ r ∧ q*r < p^3 ∧ p*(q*r) = m) := by
  intro good
  constructor
  · rintro ⟨lo,hi⟩
    let p := m.minFac
    let w := m/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hprod : p*w = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hp2 : 2 < p := by
      by_contra! h
      have h4 : p^4 ≤ 2^4 := Nat.pow_le_pow_left h 4
      change m < p^4 at hi
      omega
    have hwl : p^2 ≤ w := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [hprod,← pow_succ']
      exact lo
    have hwu : w < p^3 := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [hprod,← pow_succ']
      exact hi
    have hw8 : 8 ≤ w := by
      have := Nat.pow_le_pow_left (show 3 ≤ p by omega) 2
      omega
    have hwm : w ∣ m := ⟨p, by rw [Nat.mul_comm]; exact hprod.symm⟩
    have all_good (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : good q := by
      have hmin : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hd
      have hq2 := hp2.trans_le hmin
      exact ⟨hq,hq2,prime_factor_class hq hq2 (hF ▸ hd)⟩
    have gp := all_good p hp (Nat.minFac_dvd m)
    by_cases hw : w.Prime
    · exact Or.inl ⟨p,w,gp,all_good w hw hwm,hwl,hwu,hprod⟩
    · have least : p ≤ w.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (n := w) (by omega)).two_le ((Nat.minFac_dvd w).trans hwm)
      obtain ⟨q,r,hq,hr,_,hqr,_,he⟩ :=
        balanced_factors hw8 (hwu.trans_le (Nat.pow_le_pow_left least 3)) hw
      have hqm : q ∣ m := (show q ∣ w from ⟨r,he.symm⟩).trans hwm
      have hrm : r ∣ m := (show r ∣ w from ⟨q, by rw [Nat.mul_comm]; exact he.symm⟩).trans hwm
      exact Or.inr ⟨p,q,r,gp,all_good q hq hqm,all_good r hr hrm,
        Nat.minFac_le_of_dvd hq.two_le hqm,hqr,by rw [he]; exact hwu,by rw [he,hprod]⟩
  · rintro (⟨p,q,hp,hq,lo,hi,rfl⟩ | ⟨p,q,r,hp,hq,hr,hpq,hqr,hi,rfl⟩)
    · have hpq : p ≤ q := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans lo
      exact loss_of_product hp.1.pos (least_product hp.1 hq.1 hpq) lo hi
    · have lo : p^2 ≤ q*r := by rw [sq]; exact Nat.mul_le_mul hpq (hpq.trans hqr)
      exact loss_of_product hp.1.pos (least_triple hp.1 hq.1 hr.1 hpq hqr) lo hi

/-- The nonprime part of the cube-root range is exactly the balanced band. -/
lemma balance_iff {k n x : ℕ} (hk : 0 < k) (hn : 16 ≤ n) (hx : x ∈ Icc 1 (n/2)) :
    let m := (x*(n-x))^(2^k)+1
    let good := fun p : ℕ => p.Prime ∧ 2 < p ∧ 2^(k+1) ∣ p-1
    (m < m.minFac^3 ∧ ¬m.Prime) ↔
      ∃ p q, good p ∧ good q ∧ p < q ∧ q < p^2 ∧ p*q = m := by
  intro m good
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨_,_,p,q,hp,hq,hpq,hsmall,hp1,hq1,he⟩ :=
      paired_of_composite hk (by omega) hx hs hc
    have hp2 : 2 < p := by
      have h := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hp1
      have hh := Nat.le_self_pow (show k+1 ≠ 0 by omega) 2
      omega
    exact ⟨p,q,⟨hp,hp2,hp1⟩,⟨hq,hp2.trans hpq,hq1⟩,hpq,hsmall,he⟩
  · rintro ⟨p,q,hp,hq,hpq,hsmall,he⟩
    rw [← he, least_product hp.1 hq.1 hpq.le]
    refine ⟨?_,Nat.not_prime_mul hp.1.ne_one hq.1.ne_one⟩
    simpa only [← pow_succ'] using Nat.mul_lt_mul_of_pos_left hsmall hp.1.pos

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_2_R1.H1 := by
  intro hpair htriple k hk
  obtain ⟨L,hL⟩ := hpair k hk
  obtain ⟨M,hM⟩ := htriple k hk
  refine ⟨max 16 (max L M),?_⟩
  intro n hn
  have hn16 : 16 ≤ n := by omega
  have left := hL n (by omega)
  have right := hM n (by omega)
  let F := fun x : ℕ => (x * (n - x)) ^ (2 ^ k) + 1
  let good := fun p : ℕ => p.Prime ∧ 2 < p ∧ 2^(k+1) ∣ p-1
  let S := Icc 1 (n/2)
  let B := S.filter fun x => ∃ p q, good p ∧ good q ∧
    p < q ∧ q < p^2 ∧ p*q = F x
  let U := S.filter fun x => ∃ p q, good p ∧ good q ∧
    p^2 ≤ q ∧ q < p^3 ∧ p*q = F x
  let T := S.filter fun x => ∃ p q r, good p ∧ good q ∧ good r ∧
    p ≤ q ∧ q ≤ r ∧ q*r < p^3 ∧ p*(q*r) = F x
  let C := S.filter fun x => F x < (F x).minFac^3
  let D := S.filter fun x => F x < (F x).minFac^4
  change 3 * U.card < 2 * B.card at left
  change 2 * T.card ≤ U.card at right
  change D.card < 2 * C.card
  have balanced : B ⊆ C := by
    intro x hx
    obtain ⟨hs,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,((balance_iff hk hn16 hs).mpr hb).1⟩
  have cover : D ⊆ C ∪ (U ∪ T) := by
    intro x hx
    obtain ⟨hs,h4⟩ := mem_filter.mp hx
    by_cases h3 : F x < (F x).minFac^3
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h3⟩)
    apply mem_union_right
    have band := (loss_iff (k := k) (t := x*(n-x)) (large_split k hn16 hs) rfl).mp
      ⟨le_of_not_gt h3,h4⟩
    rcases band with hu | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,ht⟩)
  have lower := card_le_card balanced
  have upper := (card_le_card cover).trans ((card_union_le C (U ∪ T)).trans
    (Nat.add_le_add_left (card_union_le U T) C.card))
  omega

end OMA.R_OeisA219791_conjecture_2_R1_H1_R1
