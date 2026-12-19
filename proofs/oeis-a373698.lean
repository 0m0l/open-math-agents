import OMAStatements.S_oeis_a373698
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-!
# A373698

The greedy rule is controlled by odd prime divisors. We first prove that primes enter in
order and that each odd prime is followed by twice itself. We adapt the crossing argument
from Theorem 4.2 of Hofman and Pilipczuk's
[A Few New Facts about the EKG Sequence](https://cs.uwaterloo.ca/journals/JIS/VOL11/Hofman/hofman1.pdf)
to bound the possible predecessor. The remaining prime counts and finite sequence prefix
are checked by kernel reduction of the algorithms proved correct below.
-/

namespace OMA.A373698

open OMA.S_oeis_a373698

/-- An eligible step is controlled by an odd prime factor of both values. -/
def Shares (x m : ℕ) : Prop := ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ x ∧ p ∣ m

def HasOddPrime (x : ℕ) : Prop := ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ x

theorem shares_iff_gcd {x m : ℕ} (hx : 0 < x) :
    Shares x m ↔ Nat.gcd m (oddPart x) ≠ 1 := by
  change Shares x m ↔ ¬Nat.Coprime m (ordCompl[2] x)
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, hp2, hpx, hpm⟩
    refine ⟨p, hp, hpm, ?_⟩
    rw [← Nat.ordProj_mul_ordCompl_eq_self x 2] at hpx
    rcases hp.dvd_mul.mp hpx with hbad | hgood
    · have hd := hp.dvd_of_dvd_pow hbad
      exact False.elim (hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one))
    · exact hgood
  · rintro ⟨p, hp, hpm, hpx⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hx.ne' hpx
    exact ⟨p, hp, hp2, hpx.trans (Nat.ordCompl_dvd x 2), hpm⟩

def Eligible (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ Shares (L.headD 0) m

private theorem le_sum_mem {x : ℕ} {L : List ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons h t ih =>
    obtain rfl | hx := List.mem_cons.mp hx
    · simp
    · have hle := ih hx
      simp only [List.sum_cons]
      omega

private theorem eligible_nonempty (L : List ℕ) (hL : HasOddPrime (L.headD 0)) :
    {m | Eligible L m}.Nonempty := by
  obtain ⟨p, hp, hp2, hd⟩ := hL
  refine ⟨p*(L.sum+1), ?_⟩
  refine ⟨Nat.mul_pos hp.pos (Nat.succ_pos _), ?_, ⟨p, hp, hp2, hd, dvd_mul_right _ _⟩⟩
  intro hm
  have hsum : p*(L.sum+1) ≤ L.sum := le_sum_mem hm
  have hp1 : 1 ≤ p := hp.pos
  have := Nat.mul_le_mul_right (L.sum+1) hp1
  omega

theorem next_isLeast (L : List ℕ) (hx : 0 < L.headD 0) (hL : HasOddPrime (L.headD 0)) :
    IsLeast {m | Eligible L m} (next L) := by
  have hs : {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (oddPart (L.headD 0)) ≠ 1} =
      {m : ℕ | Eligible L m} := by
    ext m
    simp only [Set.mem_ofPred_eq, Eligible, shares_iff_gcd hx]
  rw [next, hs]
  exact isLeast_csInf (eligible_nonempty L hL)

theorem terms_head_state (k : ℕ) :
    0 < (terms k).headD 0 ∧ HasOddPrime ((terms k).headD 0) := by
  induction k with
  | zero =>
      exact ⟨by decide, 3, by decide, by decide, dvd_refl _⟩
  | succ k ih =>
      have hnext := (next_isLeast (terms k) ih.1 ih.2).1
      rcases hnext with ⟨hpos, -, p, hp, hp2, -, hd⟩
      exact ⟨hpos, p, hp, hp2, hd⟩

theorem a_head (k : ℕ) : a (k+3) = (terms k).headD 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [a, if_neg (by omega : ¬k+1+3 ≤ 3)]
    exact congrArg (fun j => (terms j).headD 0) (by omega : k+1+3-3=k+1)

theorem a_next (k : ℕ) : a (k+4) = next (terms k) := by
  change a (k+1+3) = next (terms k)
  rw [a_head]
  rfl

def Used (n x : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a j = x

theorem mem_terms_iff_used (k x : ℕ) : x ∈ terms k ↔ Used (k+3) x := by
  induction k with
  | zero =>
    constructor
    · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact ⟨3, by decide, by decide, rfl⟩
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨i, hi, hl, hx⟩
      have hle : i ≤ 3 := by omega
      rw [a, if_pos hle] at hx
      simp [terms]
      omega
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← a_next k]
    constructor
    · rintro (h | ⟨i, hi, hl, hx⟩)
      · exact ⟨k+4, by omega, by omega, h.symm⟩
      · exact ⟨i, hi, by omega, hx⟩
    · rintro ⟨i, hi, hl, hx⟩
      by_cases h : i = k+4
      · left
        rwa [← h, eq_comm]
      · exact Or.inr ⟨i, hi, by omega, hx⟩

theorem step_isLeast (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {m | 0 < m ∧ ¬ Used n m ∧ Shares (a n) m} (a (n+1)) := by
  let k := n-3
  have e : k+3=n := by omega
  have en : k+4=n+1 := by omega
  have hcur : a n = (terms k).headD 0 := e ▸ a_head k
  have hsuc : a (n+1) = next (terms k) := en ▸ a_next k
  rw [hcur, hsuc]
  simpa only [Eligible, mem_terms_iff_used, e] using
    next_isLeast (terms k) (terms_head_state k).1 (terms_head_state k).2

theorem distinct_terms {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro he
  by_cases hj : j ≤ 3
  · rw [a, if_pos (by omega : i ≤ 3), a, if_pos hj] at he
    omega
  · have h := (step_isLeast (j-1) (by omega)).1
    have ej : j-1+1=j := by omega
    rw [ej] at h
    exact h.2.1 ⟨i, hi, by omega, he⟩

end OMA.A373698

namespace OMA.A373698

open OMA.S_oeis_a373698

/-- The index at which p first divides a term. -/
def Birth (p i : ℕ) : Prop :=
  4 ≤ i ∧ p ∣ a i ∧ ∀ j, 1 ≤ j → j < i → ¬ p ∣ a j

private theorem seed {i : ℕ} (hi : i ≤ 3) : a i = i := by simp [a, hi]

theorem first_birth {p j : ℕ} (hp : 3 < p) (hj : 1 ≤ j) (hd : p ∣ a j) :
    ∃ i ≤ j, Birth p i := by
  classical
  let pred := fun i : ℕ => 1 ≤ i ∧ p ∣ a i
  have hex : ∃ i, pred i := ⟨j, hj, hd⟩
  let i := Nat.find hex
  have hi : 1 ≤ i ∧ p ∣ a i := Nat.find_spec hex
  have hle : i ≤ j := Nat.find_min' hex ⟨hj, hd⟩
  have hi4 : 4 ≤ i := by
    by_contra h
    have his : i ≤ 3 := by omega
    have hdi : p ∣ i := by simpa only [seed his] using hi.2
    have hp_le := Nat.le_of_dvd (show 0 < i from hi.1) hdi
    omega
  exact ⟨i, hle, hi4, hi.2, fun j hj hjlt hdj => Nat.find_min hex hjlt ⟨hj, hdj⟩⟩

/-- Greediness at the first p-divisible term determines the next two terms. -/
theorem birth_neighbors {p i : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h : Birth p i) :
    ∃ q, q.Prime ∧ 2 < q ∧ q ∣ a (i-1) ∧
      a i = q*p ∧ a (i+1) = p ∧ a (i+2) = 2*p ∧
      ∀ m, 0 < m → q ∣ m → m < q*p → Used (i-1) m := by
  obtain ⟨hi, hdpi, hbefore⟩ := h
  have hmin := step_isLeast (i-1) (by omega)
  rw [show i-1+1=i by omega] at hmin
  obtain ⟨hpos, hunused, q, hq, hq2, hqold, hqnew⟩ := hmin.1
  have hqp : q ≠ p := by
    rintro rfl
    exact hbefore (i-1) (by omega) (by omega) hqold
  have hq3 : 2 < q := by obtain := hq.two_le; omega
  have hcop : q.Coprime p := hq.coprime_iff_not_dvd.mpr fun hd =>
    hqp (((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one)
  have hqpdv := hcop.mul_dvd_of_dvd_of_dvd hqnew hdpi
  have hqused : ¬ Used (i-1) (q*p) := by
    rintro ⟨j, hj, hji, hja⟩
    exact hbefore j hj (by omega) (hja.symm ▸ dvd_mul_left p q)
  have hqpmem : q*p ∈ {m | 0 < m ∧ ¬ Used (i-1) m ∧ Shares (a (i-1)) m} :=
    ⟨Nat.mul_pos hq.pos hp.pos, hqused, q, hq, hq2, hqold, dvd_mul_right q p⟩
  have heq : a i = q*p := le_antisymm (hmin.2 hqpmem) (Nat.le_of_dvd hpos hqpdv)
  have hsmall : ∀ m, 0 < m → q ∣ m → m < q*p → Used (i-1) m := by
    intro m hm hqm hlt
    by_contra hno
    exact hlt.not_ge (heq ▸ hmin.2 ⟨hm, hno, q, hq, hq2, hqold, hqm⟩)
  have hp_lt_qp : p < q*p := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) hp.pos
  have hp2 : p ≠ 2 := by omega
  have hp_unused : ¬Used i p := by
    rintro ⟨j, hj, hji, hjp⟩
    obtain hji | rfl := lt_or_eq_of_le hji
    · exact hbefore j hj hji (hjp.symm ▸ dvd_refl p)
    · exact hp_lt_qp.ne (hjp.symm.trans heq)
  have hafter := step_isLeast i (by omega)
  have hupper := hafter.2 (show p ∈ {m | 0 < m ∧ ¬Used i m ∧ Shares (a i) m} from
      ⟨hp.pos, hp_unused, p, hp, hp2, hdpi, dvd_refl p⟩)
  have hfirst : a (i+1)=p := by
    obtain ⟨ha, hused, r, hr, -, hrad, hrnew⟩ := hafter.1
    rw [heq] at hrad
    rcases hr.dvd_mul.mp hrad with hqr | hpr
    · have hrq : r=q := ((Nat.dvd_prime hq).mp hqr).resolve_left hr.ne_one
      subst r
      obtain ⟨j, hj, hjl, hja⟩ := hsmall _ ha hrnew (hupper.trans_lt hp_lt_qp)
      exact False.elim (hused ⟨j,hj,by omega,hja⟩)
    · have hrp : r=p := ((Nat.dvd_prime hp).mp hpr).resolve_left hr.ne_one
      rw [hrp] at hrnew
      exact le_antisymm hupper (Nat.le_of_dvd ha hrnew)
  have h2lt : 2*p < q*p := Nat.mul_lt_mul_of_pos_right hq3 hp.pos
  have h2unused : ¬Used (i+1) (2*p) := by
    rintro ⟨j, hj, hji, hja⟩
    by_cases hb : j < i
    · exact hbefore j hj hb (hja.symm ▸ dvd_mul_left p 2)
    · have hjcases : j=i ∨ j=i+1 := by omega
      rcases hjcases with rfl | rfl
      · exact h2lt.ne (hja.symm.trans heq)
      · rw [hfirst] at hja
        omega
  have htwo := step_isLeast (i+1) (by omega)
  change IsLeast {m | 0 < m ∧ ¬Used (i+1) m ∧ Shares (a (i+1)) m} (a (i+2)) at htwo
  have h2upper := htwo.2
    (show 2*p ∈ {m | 0 < m ∧ ¬Used (i+1) m ∧ Shares (a (i+1)) m} from
      ⟨by omega, h2unused, p, hp, hp2, hfirst.symm ▸ dvd_refl p, dvd_mul_left p 2⟩)
  have hsecond : a (i+2)=2*p := by
    obtain ⟨hpos, hnot, r, hr, -, hrp, hrn⟩ := htwo.1
    have her : r=p := ((Nat.dvd_prime hp).mp (hfirst ▸ hrp)).resolve_left hr.ne_one
    obtain ⟨c,hc⟩ := her ▸ hrn
    have hc2 : 2 ≤ c := by
      by_contra hc2
      have cases : c=0 ∨ c=1 := by omega
      rcases cases with rfl | rfl
      · simp [hc] at hpos
      · apply hnot
        exact ⟨i+1,by omega,le_rfl,by simpa [hfirst] using hc.symm⟩
    refine le_antisymm h2upper ?_
    rw [hc]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hc2
  exact ⟨q,hq,hq3,hqold,heq,hfirst,hsecond,hsmall⟩

theorem smaller_prime_before_birth {p i r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h : Birth p i)
    (hr : r.Prime) (hr3 : 3 < r) (hrp : r < p) : Used i r := by
  obtain ⟨q,hq,hq3,_,_,_,_,hsmall⟩ := birth_neighbors hp hp3 h
  have hmul : q*r < q*p := Nat.mul_lt_mul_of_pos_left hrp hq.pos
  obtain ⟨j,hj,hl,hja⟩ := hsmall (q*r) (Nat.mul_pos hq.pos hr.pos) (dvd_mul_right _ _) hmul
  obtain ⟨b,hbj,hbirth⟩ := first_birth hr3 hj (hja.symm ▸ dvd_mul_left r q)
  obtain ⟨_,_,_,_,_,hb,_,_⟩ := birth_neighbors hr hr3 hbirth
  exact ⟨b+1,by omega,by omega,hb⟩

theorem divisor_below_birth {p i r j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h : Birth p i)
    (hr : r.Prime) (hj : 1 ≤ j) (hji : j < i) (hd : r ∣ a j) : r < p := by
  by_contra hn
  obtain he | hlt := eq_or_lt_of_le (le_of_not_gt hn)
  · subst r
    exact h.2.2 j hj hji hd
  · have hr3 : 3 < r := hp3.trans hlt
    obtain ⟨b,hbj,hbirth⟩ := first_birth hr3 hj hd
    obtain ⟨k,hk,hkb,hka⟩ := smaller_prime_before_birth hr hr3 hbirth hp hp3 hlt
    exact h.2.2 k hk (by omega) (hka.symm ▸ dvd_refl p)

theorem prime_term_has_birth {j : ℕ} (hj : 1 ≤ j) (hp : (a j).Prime) (hp3 : 3 < a j) :
    ∃ i, Birth (a j) i ∧ i+1=j := by
  obtain ⟨i,hij,h⟩ := first_birth hp3 hj (dvd_refl _)
  obtain ⟨q,hq,hq2,_,heq,hprime,_,_⟩ := birth_neighbors hp hp3 h
  have he : i+1=j := by
    by_contra hn
    obtain hl | hg := lt_or_gt_of_ne hn
    · exact distinct_terms (by omega : 1 ≤ i+1) hl hprime
    · exact distinct_terms hj hg hprime.symm
  exact ⟨i,h,he⟩

theorem prime_order {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : (a i).Prime) (hq : (a j).Prime) (hpq : a i < a j) : i < j := by
  by_cases hq3 : 3 < a j
  · obtain ⟨b,hbirth,hbj⟩ := prime_term_has_birth hj hq hq3
    by_cases hp3 : 3 < a i
    · obtain ⟨i',hi',hi'b,hia⟩ := smaller_prime_before_birth hq hq3 hbirth hp hp3 hpq
      have he : i'=i := by
        by_contra hn
        obtain hlt | hgt := lt_or_gt_of_ne hn
        · exact distinct_terms hi' hlt hia
        · exact distinct_terms hi hgt hia.symm
      omega
    · have hs : a i = 2 ∨ a i = 3 := by obtain := hp.two_le; omega
      have hsmall : i ≤ 3 := by
        by_contra hh
        rcases hs with he | he
        · exact distinct_terms (by decide : 1 ≤ 2) (by omega : 2 < i) ((seed (by decide : 2 ≤ 3)).trans he.symm)
        · exact distinct_terms (by decide : 1 ≤ 3) (by omega : 3 < i) ((seed (by decide : 3 ≤ 3)).trans he.symm)
      have hb4 := hbirth.1
      omega
  · have hsmallq : a j = 3 := by obtain := hp.two_le; omega
    have hsmallp : a i = 2 := by obtain := hp.two_le; omega
    have hs2 : a 2 = a i := (seed (by decide : 2 ≤ 3)).trans hsmallp.symm
    have hs3 : a 3 = a j := (seed (by decide : 3 ≤ 3)).trans hsmallq.symm
    have hi2 : i=2 := by
      by_contra hn
      obtain hl | hg := lt_or_gt_of_ne hn
      · exact distinct_terms hi hl hs2.symm
      · exact distinct_terms (by decide : 1 ≤ 2) hg hs2
    have hj3 : j=3 := by
      by_contra hn
      obtain hl | hg := lt_or_gt_of_ne hn
      · exact distinct_terms hj hl hs3.symm
      · exact distinct_terms (by decide : 1 ≤ 3) hg hs3
    omega

end OMA.A373698

namespace OMA.A373698

open Finset

private def deficit (r : ℕ) : ℕ :=
  ((Finset.range 17).filter fun j => r < 2 ^ (j + 1)).card

private theorem dyadic_coverage (r : ℕ) : 17 ≤ Nat.log 2 r + deficit r := by
  have hs : Finset.Ico (Nat.log 2 r) 17 ⊆
      (Finset.range 17).filter (fun j => r < 2 ^ (j + 1)) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₂, ?_⟩
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) r).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have h := Finset.card_le_card hs
  change (Ico (Nat.log 2 r) 17).card ≤ deficit r at h
  rw [Nat.card_Ico] at h
  omega

private theorem prime_log_sum_bound (n : ℕ) :
    ∑ r ∈ Nat.primesLE n, Nat.log 2 r ≤ 2*n := by
  have h : (2:ℕ) ^ (∑ r ∈ Nat.primesLE n, Nat.log 2 r) ≤ 2 ^ (2*n) := by
    calc
      _ = ∏ r ∈ Nat.primesLE n, (2:ℕ) ^ Nat.log 2 r :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ r ∈ Nat.primesLE n, r := by
        apply Finset.prod_le_prod'
        intro r hr
        exact Nat.pow_log_le_self 2 (Nat.prime_of_mem_primesLE hr).ne_zero
      _ = primorial n := (primorial_eq_prod_primesLE n).symm
      _ ≤ 4^n := primorial_le_four_pow n
      _ = 2 ^ (2*n) := by rw [pow_mul]; rfl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

private theorem deficit_sum_bound (n : ℕ) :
    ∑ r ∈ Nat.primesLE n, deficit r ≤
      ∑ j ∈ Finset.range 17, Nat.primeCounting' (2^(j+1)) := by
  simp only [deficit, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Nat.primesBelow_card_eq_primeCounting']
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hr
  exact Nat.mem_primesBelow.mpr ⟨hlt, Nat.prime_of_mem_primesLE hp⟩

theorem prime_count_bound (n : ℕ)
    (h : ∑ j ∈ Finset.range 17, Nat.primeCounting' (2^(j+1)) ≤ 26501) :
    17 * Nat.primeCounting n ≤ 2*n + 26501 := by
  calc
    17 * Nat.primeCounting n = ∑ r ∈ Nat.primesLE n, (17 : ℕ) := by
      simp [Finset.sum_const, Nat.mul_comm]
    _ ≤ ∑ r ∈ Nat.primesLE n, (Nat.log 2 r + deficit r) :=
      Finset.sum_le_sum fun r _ => dyadic_coverage r
    _ = (∑ r ∈ Nat.primesLE n, Nat.log 2 r) + (∑ r ∈ Nat.primesLE n, deficit r) :=
      Finset.sum_add_distrib
    _ ≤ 2*n+26501 := Nat.add_le_add (prime_log_sum_bound n) ((deficit_sum_bound n).trans h)

theorem large_prime_count_bound (n : ℕ) (hn : 100000 ≤ n)
    (h : ∑ j ∈ Finset.range 17, Nat.primeCounting' (2^(j+1)) ≤ 26501) :
    15 * Nat.primeCounting n < 2*n := by
  have := prime_count_bound n h
  omega

/-- Endpoint data only require counts at the right endpoints and disjoint interval coverage. -/
theorem interval_prime_count_bound {a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (h : 15 * Nat.primeCounting b < 2*a) : 15 * Nat.primeCounting n < 2*n := by
  have hmono := Nat.monotone_primeCounting hb
  omega

end OMA.A373698

namespace OMA.A373698

private def divisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
   211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,
   307,311,313,317,331,337,347,349,353,359]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem divisors_complete : ∀ r : Fin 363, r.val.Prime → r.val ∈ divisors := by
  decide +kernel

private theorem divisors_sorted : divisors.Pairwise (· ≤ ·) := by decide +kernel
private theorem divisors_lower : ∀ p ∈ divisors, 2 ≤ p := by decide +kernel

private def trialCheck (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p*p then true else (n % p != 0) && trialCheck n ps

private theorem trialCheck_correct (n : ℕ) (rs : List ℕ) (hs : rs.Pairwise (· ≤ ·)) :
    trialCheck n rs = true ↔ ∀ p ∈ rs, p*p ≤ n → n % p ≠ 0 := by
  induction rs with
  | nil => simp [trialCheck]
  | cons q rs ih =>
    obtain ⟨hmono, htail⟩ := List.pairwise_cons.mp hs
    by_cases hq : n < q*q
    · simp only [trialCheck, if_pos hq, true_iff]
      intro p hp ht
      have hqp : q ≤ p := (List.mem_cons.mp hp).elim (fun e => e ▸ le_rfl) (hmono p)
      exact (hq.not_ge ((Nat.mul_le_mul hqp hqp).trans ht)).elim
    · have hqn : q*q ≤ n := Nat.le_of_not_gt hq
      simp [trialCheck, hq, ih htail, hqn]

/-- Trial division by the complete small-prime list, with an unrestricted fallback. -/
def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 131072 then decide (2 ≤ n) && trialCheck n divisors else decide n.Prime

theorem isPrimeFast_correct (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  by_cases hbig : n ≤ 131072
  · simp only [isPrimeFast, if_pos hbig, Bool.and_eq_true, decide_eq_true_eq,
      trialCheck_correct n divisors divisors_sorted]
    constructor
    · rintro ⟨hn, hall⟩
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hr : n.minFac < 363 := by nlinarith
      have hmem := divisors_complete ⟨n.minFac, hr⟩ (Nat.minFac_prime (by omega))
      exact hall _ hmem (by simpa [pow_two] using hsq)
        (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
    · intro hp
      refine ⟨hp.two_le, fun p hmem hsq hmod => ?_⟩
      have hp2 := divisors_lower _ hmem
      have hlt : p < n := by nlinarith
      exact (Nat.prime_def_lt'.mp hp).2 _ hp2 hlt (Nat.dvd_iff_mod_eq_zero.mpr hmod)
  · simp [isPrimeFast, hbig]

theorem isPrimeFast_eq_decide (n : ℕ) : isPrimeFast n = decide n.Prime := by
  by_cases hp : n.Prime
  · rw [decide_eq_true hp, isPrimeFast_correct]
    exact hp
  · rw [decide_eq_false hp]
    exact Bool.eq_false_of_not_eq_true (hp ∘ (isPrimeFast_correct n).mp)

end OMA.A373698

namespace OMA.A373698

private def countFrom : ℕ → ℕ → ℕ → ℕ
  | _, 0, c => c
  | a, k+1, c => countFrom (a+1) k (c + if isPrimeFast a then 1 else 0)

private theorem countFrom_correct (k a c : ℕ)
    (h : c = Nat.primeCounting' a) :
    countFrom a k c = Nat.primeCounting' (a+k) := by
  induction k generalizing a c with
  | zero => simpa [countFrom] using h
  | succ k ih =>
    rw [countFrom, ih (a+1)]
    · congr 1
      omega
    · simp [Nat.primeCounting', Nat.count_succ, h, isPrimeFast_eq_decide]

private def checkCounts (a c : ℕ) : List (ℕ×ℕ) → Bool
  | [] => true
  | (b,z) :: rows =>
      (decide (a ≤ b) && countFrom a (b-a) c == z) && checkCounts b z rows

private theorem checkCounts_correct (rows : List (ℕ×ℕ)) (a c : ℕ)
    (hc : c = Nat.primeCounting' a) (h : checkCounts a c rows = true) :
    ∀ x∈rows, Nat.primeCounting' x.1 = x.2 := by
  induction rows generalizing a c with
  | nil => simp
  | cons x rows ih =>
    obtain ⟨b,z⟩ := x
    simp only [checkCounts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hz := (countFrom_correct (b-a) a c hc).symm.trans h.1.2
    rw [show a+(b-a)=b by omega] at hz
    intro y hy
    obtain rfl | hy := List.mem_cons.mp hy
    · exact hz
    · exact ih b z hz.symm h.2 y hy

private def primeRows0 : List (ℕ × ℕ) := [(0, 0),
  (2, 0),
  (4, 2),
  (8, 4),
  (16, 6),
  (32, 11),
  (64, 18),
  (128, 31)]

private def primeRows1 : List (ℕ × ℕ) := [(256, 54),
  (512, 97),
  (1024, 172),
  (2048, 309),
  (3072, 439),
  (4096, 564),
  (5120, 685),
  (5669, 746)]

private def primeRows2 : List (ℕ × ℕ) := [(5743, 755),
  (5839, 765),
  (5927, 778),
  (6067, 790),
  (6144, 801),
  (6217, 808),
  (6361, 828),
  (6569, 848)]

private def primeRows3 : List (ℕ × ℕ) := [(6803, 875),
  (7069, 907),
  (7168, 916),
  (7451, 942),
  (7873, 993),
  (8192, 1028),
  (8387, 1049),
  (9007, 1118)]

private def primeRows4 : List (ℕ × ℕ) := [(9216, 1142),
  (9739, 1200),
  (10240, 1254),
  (10651, 1298),
  (11264, 1362),
  (11839, 1420),
  (12288, 1469),
  (13297, 1578)]

private def primeRows5 : List (ℕ × ℕ) := [(13312, 1580),
  (14336, 1681),
  (15187, 1772),
  (15360, 1794),
  (16384, 1900),
  (17408, 2002),
  (17609, 2024),
  (18432, 2110)]

private def primeRows6 : List (ℕ × ℕ) := [(19456, 2205),
  (20480, 2312),
  (20879, 2347),
  (21504, 2413),
  (22528, 2517),
  (23552, 2618),
  (24576, 2725),
  (25237, 2783)]

private def primeRows7 : List (ℕ × ℕ) := [(25600, 2818),
  (26624, 2918),
  (27648, 3016),
  (28672, 3124),
  (29696, 3221),
  (30720, 3314),
  (31231, 3364),
  (31744, 3414)]

private def primeRows8 : List (ℕ × ℕ) := [(32768, 3512),
  (33792, 3619),
  (34816, 3716),
  (35840, 3808),
  (36864, 3908),
  (37888, 4006),
  (38912, 4098),
  (39607, 4164)]

private def primeRows9 : List (ℕ × ℕ) := [(39936, 4197),
  (40960, 4288),
  (41984, 4391),
  (43008, 4495),
  (44032, 4583),
  (45056, 4678),
  (46080, 4767),
  (47104, 4858)]

private def primeRows10 : List (ℕ × ℕ) := [(48128, 4956),
  (49152, 5051),
  (50176, 5152),
  (51200, 5239),
  (51599, 5280),
  (52224, 5339),
  (53248, 5432),
  (54272, 5520)]

private def primeRows11 : List (ℕ × ℕ) := [(55296, 5616),
  (56320, 5711),
  (57344, 5814),
  (58368, 5908),
  (59392, 6003),
  (60416, 6094),
  (61440, 6179),
  (62464, 6270)]

private def primeRows12 : List (ℕ × ℕ) := [(63488, 6363),
  (64512, 6453),
  (65536, 6542),
  (66560, 6636),
  (67584, 6734),
  (68608, 6820),
  (69263, 6879),
  (69632, 6906)]

private def primeRows13 : List (ℕ × ℕ) := [(70656, 6999),
  (71680, 7095),
  (72704, 7190),
  (73728, 7281),
  (74752, 7371),
  (75776, 7465),
  (76800, 7550),
  (77824, 7649)]

private def primeRows14 : List (ℕ × ℕ) := [(78848, 7733),
  (79872, 7824),
  (80896, 7915),
  (81920, 8009),
  (82944, 8103),
  (83968, 8187),
  (84992, 8277),
  (86016, 8363)]

private def primeRows15 : List (ℕ × ℕ) := [(87040, 8453),
  (88064, 8548),
  (89088, 8630),
  (90112, 8727),
  (91136, 8812),
  (92160, 8899),
  (93184, 9000),
  (94208, 9087)]

private def primeRows16 : List (ℕ × ℕ) := [(95232, 9180),
  (95813, 9235),
  (96256, 9271),
  (97280, 9357),
  (98304, 9439),
  (99328, 9533),
  (100001, 9592),
  (100352, 9618)]

private def primeRows17 : List (ℕ × ℕ) := [(101376, 9708),
  (102400, 9805),
  (103424, 9886),
  (104448, 9971),
  (105472, 10062),
  (106496, 10151),
  (107520, 10236),
  (108544, 10324)]

private def primeRows18 : List (ℕ × ℕ) := [(109568, 10416),
  (110592, 10499),
  (111616, 10585),
  (112640, 10674),
  (113664, 10761),
  (114688, 10846),
  (115712, 10930),
  (116736, 11021)]

private def primeRows19 : List (ℕ × ℕ) := [(117760, 11110),
  (118784, 11196),
  (119808, 11282),
  (120832, 11371),
  (121856, 11462),
  (122880, 11554),
  (123904, 11641),
  (124928, 11729)]

private def primeRows20 : List (ℕ × ℕ) := [(125952, 11816),
  (126976, 11900),
  (128000, 11987),
  (129024, 12079),
  (130048, 12163),
  (131072, 12251)]

private def endpoints : List (ℕ × ℕ) :=
  primeRows0 ++ (primeRows1 ++ (primeRows2 ++ (primeRows3 ++ (primeRows4 ++ (primeRows5 ++ (primeRows6 ++ (primeRows7 ++ (primeRows8 ++ (primeRows9 ++ (primeRows10 ++ (primeRows11 ++ (primeRows12 ++ (primeRows13 ++ (primeRows14 ++ (primeRows15 ++ (primeRows16 ++ (primeRows17 ++ (primeRows18 ++ (primeRows19 ++ primeRows20)))))))))))))))))))

private def dyadic : List ℕ := [0, 2, 4, 6, 11, 18, 31, 54, 97, 172, 309, 564, 1028, 1900, 3512, 6542, 12251]

private def intervalData : List (ℕ×ℕ) := [(5668, 746),
  (5742, 755),
  (5838, 765),
  (5926, 778),
  (6066, 790),
  (6216, 808),
  (6360, 828),
  (6568, 848),
  (6802, 875),
  (7068, 907),
  (7450, 942),
  (7872, 993),
  (8386, 1049),
  (9006, 1118),
  (9738, 1200),
  (10650, 1298),
  (11838, 1420),
  (13296, 1578),
  (15186, 1772),
  (17608, 2024),
  (20878, 2347),
  (25236, 2783),
  (31230, 3364),
  (39606, 4164),
  (51598, 5280),
  (69262, 6879),
  (95812, 9235),
  (100000, 9592)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows0_correct :
    ∀ x ∈ primeRows0, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows0 0 0 rfl (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows1_correct :
    ∀ x ∈ primeRows1, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows1 128 31 (primeRows0_correct (128,31) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows2_correct :
    ∀ x ∈ primeRows2, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows2 5669 746 (primeRows1_correct (5669,746) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows3_correct :
    ∀ x ∈ primeRows3, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows3 6569 848 (primeRows2_correct (6569,848) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows4_correct :
    ∀ x ∈ primeRows4, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows4 9007 1118 (primeRows3_correct (9007,1118) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows5_correct :
    ∀ x ∈ primeRows5, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows5 13297 1578 (primeRows4_correct (13297,1578) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows6_correct :
    ∀ x ∈ primeRows6, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows6 18432 2110 (primeRows5_correct (18432,2110) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows7_correct :
    ∀ x ∈ primeRows7, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows7 25237 2783 (primeRows6_correct (25237,2783) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows8_correct :
    ∀ x ∈ primeRows8, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows8 31744 3414 (primeRows7_correct (31744,3414) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows9_correct :
    ∀ x ∈ primeRows9, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows9 39607 4164 (primeRows8_correct (39607,4164) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows10_correct :
    ∀ x ∈ primeRows10, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows10 47104 4858 (primeRows9_correct (47104,4858) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows11_correct :
    ∀ x ∈ primeRows11, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows11 54272 5520 (primeRows10_correct (54272,5520) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows12_correct :
    ∀ x ∈ primeRows12, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows12 62464 6270 (primeRows11_correct (62464,6270) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows13_correct :
    ∀ x ∈ primeRows13, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows13 69632 6906 (primeRows12_correct (69632,6906) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows14_correct :
    ∀ x ∈ primeRows14, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows14 77824 7649 (primeRows13_correct (77824,7649) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows15_correct :
    ∀ x ∈ primeRows15, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows15 86016 8363 (primeRows14_correct (86016,8363) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows16_correct :
    ∀ x ∈ primeRows16, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows16 94208 9087 (primeRows15_correct (94208,9087) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows17_correct :
    ∀ x ∈ primeRows17, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows17 100352 9618 (primeRows16_correct (100352,9618) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows18_correct :
    ∀ x ∈ primeRows18, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows18 108544 10324 (primeRows17_correct (108544,10324) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows19_correct :
    ∀ x ∈ primeRows19, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows19 116736 11021 (primeRows18_correct (116736,11021) (by decide)).symm (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem primeRows20_correct :
    ∀ x ∈ primeRows20, Nat.primeCounting' x.1 = x.2 :=
  checkCounts_correct primeRows20 124928 11729 (primeRows19_correct (124928,11729) (by decide)).symm (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem certified (b z : ℕ) (h : (b,z) ∈ endpoints) :
    Nat.primeCounting' b = z := by
  simp only [endpoints] at h
  rcases List.mem_append.mp h with hk | h
  · exact primeRows0_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows1_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows2_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows3_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows4_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows5_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows6_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows7_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows8_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows9_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows10_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows11_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows12_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows13_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows14_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows15_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows16_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows17_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows18_correct (b,z) hk
  rcases List.mem_append.mp h with hk | h
  · exact primeRows19_correct (b,z) hk
  exact primeRows20_correct (b,z) h

private theorem dyadic_cert (j : ℕ) (h : j < 17) :
    Nat.primeCounting' (2^(j+1)) = dyadic.getD j 0 := by
  apply certified
  interval_cases j <;> decide

private theorem sum_dyadic : (∑ j ∈ Finset.range 17, Nat.primeCounting' (2^(j+1))) ≤ 26501 := by
  calc
    _ = ∑ j ∈ Finset.range 17, dyadic.getD j 0 :=
      Finset.sum_congr rfl fun j hj => dyadic_cert j (Finset.mem_range.mp hj)
    _ ≤ _ := by decide +kernel

private def verifyIntervals (a : ℕ) : List (ℕ×ℕ) → Bool
  | [] => decide (100000 < a)
  | (b,z)::rs => (decide (a ≤ b) && decide (15*z < 2*a)) && verifyIntervals (b+1) rs

private theorem verifyIntervals_sound (rs : List (ℕ×ℕ)) (a : ℕ)
    (h : verifyIntervals a rs = true)
    (hcounts : ∀ x∈rs, Nat.primeCounting x.1 = x.2)
    {n : ℕ} (ha : a ≤ n) (hn : n ≤ 100000) :
    15*Nat.primeCounting n < 2*n := by
  induction rs generalizing a with
  | nil =>
    simp [verifyIntervals] at h
    omega
  | cons x rs ih =>
    obtain ⟨b,z⟩ := x
    simp only [verifyIntervals, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : n ≤ b
    · apply interval_prime_count_bound ha hb
      have hc : Nat.primeCounting b = z := hcounts (b,z) (by simp)
      rw [hc]
      exact h.1.2
    · exact ih (b+1) h.2 (fun x h => hcounts x (by simp [h])) (by omega)

theorem explicit_prime_bound (n : ℕ) (hn : 5600 ≤ n) :
    15*Nat.primeCounting n < 2*n := by
  by_cases hbig : 100000 ≤ n
  · exact large_prime_count_bound n hbig sum_dyadic
  · apply verifyIntervals_sound intervalData 5600 (by decide) ?_ hn (by omega)
    intro x hx
    obtain ⟨b,z⟩ := x
    change Nat.primeCounting' (b+1)=z
    apply certified
    have hsub : intervalData.all (fun x => decide ((x.1+1,x.2)∈endpoints)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hsub _ hx)

end OMA.A373698

namespace OMA.A373698

open OMA.S_oeis_a373698

private abbrev Pointer := ℕ × ℕ

private def Pointer.Valid (mask : ℕ) (r : Pointer) : Prop :=
  1 ≤ r.2 ∧ ∀ j, 1 ≤ j → j < r.2 → (mask.testBit (r.1*j) = true)

private def getPointer (p : ℕ) : List Pointer → ℕ
  | [] => 1
  | (q,k) :: rs => if p = q then k else getPointer p rs

private theorem getPointer_valid (p mask : ℕ) (rs : List Pointer)
    (h : ∀ r ∈ rs, Pointer.Valid mask r) :
    Pointer.Valid mask (p, getPointer p rs) := by
  induction rs with
  | nil =>
    refine ⟨show 1 ≤ (1 : ℕ) from le_rfl, fun j hj hlt => ?_⟩
    change j < 1 at hlt
    omega
  | cons r rs ih =>
    obtain ⟨q,k⟩ := r
    rw [getPointer]
    split_ifs with he
    · subst q
      exact h _ (by simp)
    · exact ih fun s hs => h s (by simp [hs])

/-- Return the first unused coefficient at or above the cached lower bound. -/
private def findFresh (mask p : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, j =>
    if mask.testBit (p*j) then findFresh mask p f (j+1) else some j

private theorem findFresh_spec {mask p : ℕ} (f j k : ℕ)
    (h : findFresh mask p f j = some k) :
    j ≤ k ∧ mask.testBit (p*k) = false ∧
      ∀ i, j ≤ i → i < k → mask.testBit (p*i) = true := by
  induction f generalizing j with
  | zero => simp [findFresh] at h
  | succ f ih =>
    by_cases hh : mask.testBit (p*j) = true
    · rw [findFresh, if_pos hh] at h
      obtain ⟨hle, hfree, hall⟩ := ih (j+1) h
      refine ⟨by omega, hfree, fun i hi hil => ?_⟩
      by_cases hi' : i = j
      · simpa [hi'] using hh
      · exact hall i (by omega) hil
    · rw [findFresh, if_neg hh, Option.some.injEq] at h
      subst k
      exact ⟨le_rfl, Bool.eq_false_of_not_eq_true hh, fun _ h₁ h₂ => False.elim (h₂.not_ge h₁)⟩

/-- One row per odd prime factor. The row records its first unused multiple. -/
private def choices (mask : ℕ) (rs : List Pointer) : List ℕ → Option (List Pointer)
  | [] => some []
  | p :: ps => do
      let j ← findFresh mask p 16384 (getPointer p rs)
      let cs ← choices mask rs ps
      pure ((p,j) :: cs)

private theorem choices_spec {mask : ℕ} {rs : List Pointer} (hs : ∀ r ∈ rs, Pointer.Valid mask r)
    (ps : List ℕ) (cs : List Pointer) (h : choices mask rs ps = some cs) :
    (∀ c ∈ cs, c.1 ∈ ps ∧ Pointer.Valid mask c ∧ mask.testBit (c.1*c.2) = false) ∧
      ∀ p ∈ ps, ∃ c ∈ cs, c.1 = p := by
  induction ps generalizing cs with
  | nil =>
    simp [choices] at h
    subst cs
    simp
  | cons p ps ih =>
    cases hfirst : findFresh mask p 16384 (getPointer p rs) with
    | none => simp [choices, hfirst] at h
    | some j =>
      cases htail : choices mask rs ps with
      | none => simp [choices, hfirst, htail] at h
      | some cs' =>
        simp [choices, hfirst, htail] at h
        subst cs
        obtain ⟨hvalid, hall⟩ := ih cs' htail
        obtain ⟨hj, hfree, hgone⟩ := findFresh_spec _ _ _ hfirst
        have hbase := getPointer_valid p mask rs hs
        constructor
        · intro c hc
          obtain rfl | hc := List.mem_cons.mp hc
          · refine ⟨by simp, ⟨hbase.1.trans hj, fun i hi hil => ?_⟩, hfree⟩
            by_cases hi' : i < getPointer p rs
            · exact hbase.2 i hi hi'
            · exact hgone i (by omega) hil
          · obtain ⟨ht, hv, hff⟩ := hvalid c hc
            exact ⟨by simp [ht], hv, hff⟩
        · intro q hq
          obtain he | hq := List.mem_cons.mp hq
          · subst q
            exact ⟨(p,j), by simp, rfl⟩
          · obtain ⟨c,hc,hr⟩ := hall q hq
            exact ⟨c,by simp [hc],hr⟩

private structure State where
  value : ℕ
  mask : ℕ
  pointers : List Pointer

private def initial : State :=
  ⟨3, 2^1 ||| 2^2 ||| 2^3, []⟩

private def controllers (v : ℕ) : List ℕ :=
  v.primeFactorsList.filter (fun p => p != 2)

private theorem mem_controllers {v p : ℕ} (hv : v ≠ 0) :
    p ∈ controllers v ↔ p.Prime ∧ p≠2 ∧ p ∣ v := by
  simp [controllers, Nat.mem_primeFactorsList hv, and_left_comm, and_assoc, and_comm]

private def pointerValue (c : Pointer) := c.1*c.2

private def advance (s : State) : Option State := do
  let cs ← choices s.mask s.pointers (controllers s.value)
  let m ← (cs.map pointerValue).min?
  if isPrimeFast m = true ∧ s.value ≠ 3*m then none
  else some ⟨m, s.mask ||| 2^m, cs ++ s.pointers⟩

private structure State.Valid (n : ℕ) (s : State) : Prop where
  value : s.value = a n
  used : ∀ m, s.mask.testBit m = true ↔ Used n m
  pointers : ∀ c ∈ s.pointers, Pointer.Valid s.mask c
  prime_neighbors : ∀ j, 4 ≤ j → j ≤ n → (a j).Prime → a (j-1) = 3*a j

private theorem initial_valid : State.Valid 3 initial := by
  refine ⟨by decide +kernel, fun m => ?_, by simp [initial], fun j h1 h2 _ => by omega⟩
  rw [← mem_terms_iff_used 0 m]
  change ((2^1 ||| 2^2 ||| 2^3 : ℕ).testBit m = true) ↔ m ∈ [3,2,1]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  aesop

private theorem used_succ_iff (n m : ℕ) :
    Used (n+1) m ↔ Used n m ∨ a (n+1) = m := by
  constructor
  · rintro ⟨j,hj,hjl,hja⟩
    by_cases h : j=n+1
    · exact Or.inr (h ▸ hja)
    · exact Or.inl ⟨j,hj,by omega,hja⟩
  · rintro (⟨j,hj,hjl,hja⟩ | he)
    · exact ⟨j,hj,by omega,hja⟩
    · exact ⟨n+1,by omega,le_rfl,he⟩

private theorem advance_valid {n : ℕ} (hn : 3 ≤ n) {s t : State}
    (hs : State.Valid n s) (h : advance s = some t) : State.Valid (n+1) t := by
  cases hc : choices s.mask s.pointers (controllers s.value) with
  | none => simp [advance, hc] at h
  | some cs =>
    cases hm : (cs.map pointerValue).min? with
    | none => simp [advance, hc, hm] at h
    | some m =>
      by_cases hbad : m.Prime ∧ s.value ≠ 3*m
      · simp [advance, hc, hm, isPrimeFast_correct, hbad] at h
      · simp [advance, hc, hm, isPrimeFast_correct, hbad] at h
        subst t
        obtain ⟨heach,hcover⟩ := choices_spec hs.pointers _ _ hc
        obtain ⟨hmem,hmin⟩ := List.min?_eq_some_iff.mp hm
        obtain ⟨r,hr,hre⟩ := List.mem_map.mp hmem
        have hprev : 0 < a n := by
          have he : n-3+3=n := Nat.sub_add_cancel hn
          rw [← he, a_head]
          exact (terms_head_state (n-3)).1
        have hmle : IsLeast {x | 0 < x ∧ ¬Used n x ∧ Shares (a n) x} m := by
          constructor
          · obtain ⟨hpL, hpR, hfree⟩ := heach r hr
            obtain ⟨hp,hn2,hd⟩ := (mem_controllers (hs.value.symm ▸ hprev.ne')).mp hpL
            change r.1*r.2=m at hre
            refine ⟨hre ▸ Nat.mul_pos hp.pos hpR.1, ?_,
              r.1,hp,hn2,hs.value ▸ hd,hre ▸ dvd_mul_right _ _⟩
            intro hu
            have hb := (hs.used _).mpr hu
            rw [← hre, hfree] at hb
            contradiction
          · rintro x ⟨hx,hxu,p,hp,hp2,hpa,hpx⟩
            have hpL : p∈controllers s.value :=
              (mem_controllers (hs.value.symm ▸ hprev.ne')).2 ⟨hp,hp2,hs.value.symm ▸ hpa⟩
            obtain ⟨r,hr,he⟩ := hcover p hpL
            obtain ⟨_,hv,_⟩ := heach r hr
            obtain ⟨j,hj⟩ := hpx
            have hj1 : 1 ≤ j := by
              by_contra ht
              have : j=0 := by omega
              simp [hj,this] at hx
            have hrj : r.2 ≤ j := by
              by_contra ht
              have hb := hv.2 j hj1 (by omega)
              rw [he, ← hj] at hb
              exact hxu ((hs.used _).mp hb)
            have hmem' : pointerValue r ∈ cs.map pointerValue := List.mem_map_of_mem hr
            exact (hmin _ hmem').trans (by
              simpa only [pointerValue,he,hj] using Nat.mul_le_mul_left p hrj)
        have hval : m = a (n+1) := hmle.unique (step_isLeast n hn)
        refine ⟨hval, fun z => ?_, ?_, ?_⟩
        · rw [used_succ_iff, ← hval]
          simp [Nat.testBit_two_pow, hs.used]
        · intro c hmem
          have hv : Pointer.Valid s.mask c := by
            rcases List.mem_append.mp hmem with h | h
            · exact (heach c h).2.1
            · exact hs.pointers c h
          exact ⟨hv.1, fun j hj hlt => by simp [hv.2 j hj hlt]⟩
        · intro j hj hjle hp
          by_cases hji : j=n+1
          · subst j
            have hpr : m.Prime := hval.symm ▸ hp
            have heq : s.value = 3*m := by grind
            rwa [show n+1-1=n by omega, ← hval, ← hs.value]
          · exact hs.prime_neighbors j hj (by omega) hp

private def replay : ℕ → State → Option State
  | 0, s => some s
  | k+1, s => (advance s).bind (replay k)

private theorem replay_valid (k n : ℕ) (hn : 3 ≤ n) {s t : State}
    (hs : State.Valid n s) (h : replay k s = some t) : State.Valid (n+k) t := by
  induction k generalizing n s with
  | zero =>
    simp [replay] at h
    subst t
    simpa using hs
  | succ k ih =>
    cases ha : advance s with
    | none => simp [replay,ha] at h
    | some u =>
      have h' : replay k u = some t := by simpa [replay,ha] using h
      have hu := advance_valid hn hs ha
      simpa only [show n+1+k=n+(k+1) by omega] using ih (n+1) (by omega) hu h'

/-- Only the set of used values and the last value are needed across checkpoints. -/
private def payload (s : State) : ℕ × ℕ := (s.value, s.mask)

private theorem replay_checkpoint {s : State} {v m : ℕ} (steps n : ℕ) (hn : 3 ≤ n)
    (hs : State.Valid n s) (h : (replay steps s).map payload = some (v,m)) :
    State.Valid (n+steps) ⟨v,m,[]⟩ := by
  cases hr : replay steps s with
  | none => simp [hr] at h
  | some t =>
    obtain ⟨hv,hm⟩ : t.value = v ∧ t.mask = m := by simpa [hr,payload] using h
    have ht := replay_valid steps n hn hs hr
    exact ⟨hv ▸ ht.value, fun x => hm ▸ ht.used x, by simp, ht.prime_neighbors⟩


private def checkpoint1 : State := ⟨965, 0x20080000000000020080000002000000080000800000020010100802000010100000902000100090000810000410104219b4b3dbf69affb5fadf37f77b3ff359bdb77d7f97fdfd9bdf77df7f7dd7fdf7ffdd77ffdff5df5f7cf7fd7dd77ff7ff5ffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint1_valid : State.Valid 515 checkpoint1 :=
  replay_checkpoint 512 3 (by decide) initial_valid (by decide +kernel)

private def checkpoint2 : State := ⟨1143, 0x8000000200000008000000000800000020000200800000000000200000008000000000000000020000200800008000100000100000120000001000009020101200000008120000100800000020001000901000100000200800001421084392fdb7dadf7c977bfedf5ff4bb7d7ed2ddbf9f7f3db77fbdf7ddbdbb7b77fbff359ffb35dffb3fd75bf5fbdbf7fbddbddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5f7dff7dffff5fedf77f77f7ff75dfdf77d7fd7fdfddfdf7ffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint2_valid : State.Valid 1027 checkpoint2 :=
  replay_checkpoint 512 515 (by decide) checkpoint1_valid (by decide +kernel)

private def checkpoint3 : State := ⟨1691, 0x8000000200000000000080000002000000000000000000000080200000000000000200000008000080000000008000080000000008000000000000008000080200002000000010200010008000081000003008000000000002009010000000002010000010201002000010001200000018000080000012001010081000040018400010201026009410004271cef9bfd779bebbdff792dd7ddaff76b77f7dda7bf6f3fb7fb7dd35bf7bf7977f3dd77bfdfb7fff9fdf3dfbfbffff793ff35db5b35fffb7fdff9b5b7d9ff9bdf3dfb7f7f97fbbfdf7dfdf7dd77fffdf5ff5ff7d7ed7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7f77df7f7fdfdff7f7ddffd7df75ff7ff5df7d7df7fdf5fffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint3_valid : State.Valid 1539 checkpoint3 :=
  replay_checkpoint 512 1027 (by decide) checkpoint2_valid (by decide +kernel)

private def checkpoint4 : State := ⟨2265, 0x8000080000002000000080000000008000000000002000000000200000000000080000000008000000200002000000000000002008000000200000008000080200000000000080000000000000080200002000000080000002008000010201000009000001000002010000080201000008010000200001000000090000012001000000000001010000090200010001010000200001008000080001010009000081000041018400010004010008400081200047050421094b50a7edadd35fafbb7befdfcff59f5bbfd7eb3fd75bfdb3edefb3fd3f9f6f759f7b7dfbffb5fbf97fffdf3dfbdfb5977dbff7fbf7f3fb7fdffd77dbfbb79f7dfdfb5bbdbf5dfffbfd779bfbbdff793dd7ddbff77b77f7ddb7bf7f3fb7fb7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7ed7ddffdf7f7df77ffdf7ddfdff7f77ffff75dfff75dfff7fd75ff5ffdff7ffddfddf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint4_valid : State.Valid 2051 checkpoint4 :=
  replay_checkpoint 512 1539 (by decide) checkpoint3_valid (by decide +kernel)

private def checkpoint5 : State := ⟨2807, 0x2000000000000800000000080000800000000000000000000000080000802000020000000000000000080000802000020000000000000000080000000000020080000802000000000000802000000000000002000000000000800000000000000002000020000000002000020000000800000000180000800010020000100810000000080000000000120010100012000000000000900010100090000002000020100000000010120090100002000010180000802000100000000810000000000000902010420000100810000030080000102010000094000010000020100000802050447094b10e4ffcf67bfdd3dfb5fb7d77f6dd77de7f75be7bbdffddbcbbf97fb3ffbf9b5f76f7fdbffe7bfeffd9f7b3ff3ddbfb7df7fb7ddb5db7fbdf7797dfbfff5bbddf7dfdd7fbf7b75bffdbdf37fbfbb7bffdfdff59f5bbfd7fb3fd75bfdb3fdefb3fd3f9f7f759f7b7dfbffb5fbf97fffdf3dfbdfb5977dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dfdf7dd77fffdf5ff5ff7d7ed7ddffdf7f7df77ffdf7ddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint5_valid : State.Valid 2563 checkpoint5 :=
  replay_checkpoint 512 2051 (by decide) checkpoint4_valid (by decide +kernel)

private def checkpoint6 : State := ⟨3332, 0x20000000800000020000200800008000000000000000000000200000008020000000000008020000000000008000000200800000000000200800000020000200000000000000200000008000000000800000020000000800008000000000000000020000000800000020000200000000020000000000008000000000800008000000000000000000000001800009020001200101000100000000800008020100200101000000000101800000000100200901008020000101000009020100000000000120000100000009000001000001000120000200000001020001200001008100000001800008000104200001008100000000840000000001200141000120004000440009000541000900000020004a0101219b4b779f7d6fffffa7ff597fbbfdbd9bcf3fb76defd37beffbdbffd3edbfbfdb77ff69ffdbddeff37f7fd3ffafbb5b3ddffb7ff7f9fdb3dbf7f3ffbd9b7b7ddfff3fff59f5ffdff7bfddbdfb5fb7d77f7dd77df7f75bf7bbdffddbdbbf97fb3ffbf9b5f77f7fdbfff7bffffd9f7b3ff3ddbfb7df7fb7ddb5db7fbdf7797dfbfff5bbddf7dfdd7fbf7b75bffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffdfdf7dff7f7fd7ffffdf7dffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint6_valid : State.Valid 3075 checkpoint6 :=
  replay_checkpoint 512 2563 (by decide) checkpoint5_valid (by decide +kernel)

private def checkpoint7 : State := ⟨3910, 0x8020000000800008020000000000000000000000800000000000200000000000000200000008020000000800000020000200000000000000200000000020000000800000020000000000008000000000800000000000200800000000000000000000000000200000008000000200000000020000000800000020000200800008000000000000000000000200000008020000000000008020000000000008000000301800001000101200800000020000201000000000100200000008100000101800001020001000900008000000100000001020001000801000020000300000001020000000101008000000000800008000100000100000100000001800009020001200101000100000000840008020100200101000000004101840000000100200901008020004501000009020100000440000120004100000009081125618d4b9dfdb3e977ffcfa5fbff3ddfff3fd7dbbfbb69e7b7fdeddb6ffdd7eb6ffb7df7f3ddf7bfcff5bb7bf5bf6d7dd7f9e7bf7b7fbffd25dfdbbfdfffbdf7fbb5bffd7fd7ff77bb5b779f7d7fffffb7ff597fbbfdbd9bdf3fb77dffd37bfffbdbffd3fdbfbfdb77ff79ffdbddfff37f7fd3ffbfbb5b3ddffb7ff7f9fdb3dbf7f3ffbd9b7b7ddfff3fff59f5ffdff7bfddbdfb5fb7d77f7dd77df7f75bf7bbdffddbdbbf97ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint7_valid : State.Valid 3587 checkpoint7 :=
  replay_checkpoint 512 3075 (by decide) checkpoint6_valid (by decide +kernel)

private def checkpoint8 : State := ⟨4443, 0x80000000000000080000002008000080000000008000000200002008000080000000000000000200000000000080000000000000000000002000000000200000008000000200000000000000000000000000000000000000000080000002008000000000000008000080200002000000080200000008000080200000000000000000000008000000000002000000000000002000000080200000008000000200002000000000000002000000000200000008000000200001000000080001000009010001000002018000010001010001000000000002010000080001002000000000200001008000010200012008010080000000000000000000002000000081200001010000080200010001010081000003018000010001012008000000200002010000000001002000000081000001018400010200050009000080000001000400010200010008010000200003000400010200044001410080000040008000080005040001420013350c479fef35bbdbf5f7efedff79fdff4fe7bfffafdfdb3f97f93dff5ff5bb5f6fdbffef9bebb5dfff3dd3fff7bf6d7ff3cfff9b5fffbf697df35badbffbf7fbff37ff5f75f77bbfdfddffb3fd77ffdfb5fbff3ddfff3fd7dbbfbb79f7b7fdfddb7ffdd7fb7ffb7df7f3ddf7bfdff5bb7bf5bf7d7dd7f9f7bf7b7fbffd35dfdbbfdfffbdf7fbb5bffd7fd7ff77bb5b779f7d7fffffb7ff597fbbfdbd9bdf3fb77dffd37bfffbdbffd3fdbfbfdb77ff79ffdbddfff37f7fd3ffbfbb5b3ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint8_valid : State.Valid 4099 checkpoint8 :=
  replay_checkpoint 512 3587 (by decide) checkpoint7_valid (by decide +kernel)

private def checkpoint9 : State := ⟨5005, 0x8000000200000000000000000000000020000000000008000000200800000020000200800000020000200000000000000000800008000000000800008000000000800000020000200000008000000000000008000000000800000000000000800000000000000800000020000200800008020000000000008000000000000008000000200800008000000000800000020000200800008000000000000000020000000000008000000000000000000000200000000020000000800000020000000000000000000000000000000000000100008100000200800000000001000800008120000301000009020101000801008120000000000001000100000801000100000201000001000100200100008020000100800001020000200001000000000201000001020101000901000020000100000008000100000901000100000201800001000101000100000000000201000008000100200000000020000100800001020005200801008000004000000000000000200000008120000101000008020005000141008100000301800005000101200c4000006040020104000002158e792dd3fda7b7c97ff3ede7fbdfbdb7fdeffbffb7fbddefd3cd37bffbb7b7ebfddf5fbff3eb6fb3dfb7df5f75fff9afff7db7b7fbe79fed3fbbff75df6bfdfb5bbff7cf779fffb5fbdbfdf7fffdff79fdff5ff7bfffbfdfdb3f97f93dff5ff5bb5f7fdbffff9bfbb5dfff3dd3fff7bf6d7ff3dfff9b5fffbf797df35bbdbffbf7fbff37ff5f75f77bbfdfddffb3fd77ffdfb5fbff3ddfff3fd7dbbfbb79f7b7fdfddb7ffdd7fb7ffb7df7f3ddf7bfdff5bb7bf5bf7d7dd7f9f7bf7b7fbffd35dfdbbfdfffbdf7fbb5bffd7fd7ff77bb5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint9_valid : State.Valid 4611 checkpoint9 :=
  replay_checkpoint 512 4099 (by decide) checkpoint8_valid (by decide +kernel)

private def checkpoint10 : State := ⟨5586, 0x800000000000000000008000000000800000000000000800000000000200000000000000200800008000000200000000000000000000008000000200000008000000200000000020000000000008020000000000000020000000000008020000200000000000000000000000000000200800008000000200000000000000000000000020000000000008000000200800000020000200800000020000200000000000000000800008000000000800008000000000800000020000200000008000000000000008000000000800000000000000800000000000000800000020000200800008020001000000008000000100000009000000200801008000000100800000020101200900008100000000000000020100000100008100000100000001000000200101000020000001800000020101000100000000000000000000000101000100008100000200800000000001000800008120000301000009020101000801008120000000000001000100000801000100000201000001000100200100008020004100800001020004200001000000004201040001020101000941000020000100040008000100000901000100004201800001000105400140040000000201451008000500e00048600527496797ff259fff35f7e9bfdf59f7bb49f7f3cf2dbbfbffb77bfdfb7bbdf7cbefd7cfbdffffbd976fbfdffdfdbb6f77fbdf6fffeff79f793ff3d9fffb7f6fb7fff5ff5b77df7ffdd7fda7b7c97ff3fdf7fbdfbdb7fdfffbffb7fbddffd3dd37bffbb7b7fbfddf5fbff3fb7fb3dfb7df5f75fff9bfff7db7b7fbf79ffd3fbbff75df7bfdfb5bbff7df779fffb5fbdbfdf7fffdff79fdff5ff7bfffbfdfdb3f97f93dff5ff5bb5f7fdbffff9bfbb5dfff3dd3fff7bf6d7ff3dfff9b5fffbf797df35bbdbffbf7fbff37ff5f75f77bbfdfddffb3fd77ffdfb5fbff3ddfff3fd7dbbfbb79f7b7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint10_valid : State.Valid 5123 checkpoint10 :=
  replay_checkpoint 512 4611 (by decide) checkpoint9_valid (by decide +kernel)

private def checkpoint11 : State := ⟨6100, 0x80000000000020000000800000000080000802000020000000800000000080000002000000000000000000000000000802000000000000000000020080000000000000000000002000000080000002000000000000002000000000000802000020080000800000020000000000000000080000000000000000000800000000080000000000000080000000000020000000000000020080000800000020000000000000000000000800000020000000800000020000000002000000000000802000000000000002000000000000802000020000000000000000000000000000020080000800000020000000000000000000000002000000000000800000120080000012000030080000102010120010000010000000180000900000000080000800000010180000002000020010100800000000000000900000100080100000000000180000000010100090100012000030080000802000100000000800000010000000900000020080100800000010080000002010120090000810000000000000002010000010000810000010000000100000020010100002000000180000002010100010000000000400000000000010100010000810000420084000000000100084000812000030104000902010500084100812000000040000100010400080140010000060100000100010420014000c02001410084010947b59e6fedf379f5fbff67bbff7ddfefffdfeb3ff37fafb7dfffd3ed6ddb5f77bf7dadf3dfb7f77bfffbede5dfffbdb7f9fddb7fadbf5d77d3fff7ffebbfb7f9bddf7dbffffb67d7ff35bfff35f7ebbfdf59f7bb49f7f3df3dbbfbffb77bfdfb7bbdf7dbffd7dfbdffffbd977fbfdffdfdbb7f77fbdf7ffffff79f793ff3d9fffb7f7fb7fff5ff5b77df7ffdd7fdb7b7d97ff3fdf7fbdfbdb7fdfffbffb7fbddffd3dd37bffbb7b7fbfddf5fbff3fb7fb3dfb7df5f75fff9bfff7db7b7fbf79ffd3fbbff75df7bfdfb5bbff7df779fffb5fbdbfdf7fffdff79fdff5ff7bfffbfdfdb3f97f93dff5ff5bb5f7fdbffff9bfbb5dfff3dd3fff7bf6d7ff3dfff9f5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdeff7fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint11_valid : State.Valid 5635 checkpoint11 :=
  replay_checkpoint 512 5123 (by decide) checkpoint10_valid (by decide +kernel)

private def checkpoint12 : State := ⟨6639, 0x800008000000000000000000000000000008000000000000000000000200000000020000000000008020000200000008020000000000000000000200800000000000000800000000000200800008020000000000000020000000800000000000200000000000000000800000000000200800000000000200000008000000000800008020000200000008000000000800000020000000000000000000000000008020000000000000000000200800000000000000000000020000000800000020000000000000020000000000008020000200800008000000200000000000000000800000000000000000008000000000800000000000000800000000000200000000000000200800008000000200000000000001000100008000000200000008000100200000000020000100000009020000000101000120000101000008020000200101000000000001000000000101200901008000000201000001000000000100000020000001000008000101200800000120000300800001020101200100000100000001800009000000000800008000000101800000020000200101008000000000000009000001000801000000000001800000000101000901000120000300800008020001000000008000004100000009000004200801008000000100840000020101200900008100004000000000020100000140408100000100000001000004200501000020000001840400020101000144000000004000400040000107400142b9efb76bf7b3efeddf4f7fd76bffdfdbbfbbff6fdfcdffbf5fbfbf7daffbfdfdfb69f797cff79bdb7df7fd6ff7fdb5f7dff7bbfdfd9f7f75ffefbdfb7be7f7f97f9fdffdbf4fb79f7fedf379fdfbff67bbff7dffffffdfeb3ff37fafb7dfffd3fd7ddb5f77bf7dbdf3dfb7f77bfffbfdf5dfffbdb7f9fddb7fbdbf5d77d3fff7fffbbfb7f9bddf7dbffffb77d7ff35bfff35f7fbbfdf59f7bb59f7f3df3dbbfbffb77bfdfb7bbdf7dbffd7dfbdffffbd977fbfdffdfdbb7f77fbdf7ffffff79f793ff3d9fffb7f7fb7fff5ff5b77df7ffdd7fdb7b7d97ff3fdf7fbdfbdb7fdfffbffb7fbddffd3dd37bffbb7b7fbfddf5fbff3fb7fb3dfb7df5f75fff9bfff7db7b7fbf79ffd3fbbff75df7bfdfb5bbff7df779fffb5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint12_valid : State.Valid 6147 checkpoint12 :=
  replay_checkpoint 512 5635 (by decide) checkpoint11_valid (by decide +kernel)

private def checkpoint13 : State := ⟨7245, 0x200000008020000200000008000000000000000020000000800008000000200800000020000000000000000000000000008020000000000000020000200000008000000200000000020000200800000000000000000008000000000800008020000000000000000000200000000020000000800008000000000000000000000000000008000000000000000000000200000000020000000000008020000200000008020000000000000000000200800000000000000800000000000200800008020000000000000020000000800000000000200000000000000000800000000000200800000000000200000008000000000800008020000200000008000000000800000020000000000000000000000000008020000000000000000000200800000000000000000000020100000901000120000100000000020001000001008120000301800009000000200000000000000101800000000001000100008100000100800001000101000800000000000300000001000101200800008000000300000001000001000100008000000200000008000100200000000020000100000009020000000101000120000101000008020000200101000000000001000000000101200901008000000201000001000000000100000020000001000008000101200800000120000300800001020101200140000100000001800009000004000800008000000101800000020000200141008000004000000009000001000841000000004001800400000105000901000120000300840008020005000000408000004100000009000004200803018004400108cc045e7bb5f7fb2fd7dbbdf7ebefb3fdaf9bef77bf6b6dffd9f7f3df77d7fd7fbbebbdb76f2fff7fe5b7cfffdfdd27fbff7fd7f93fff5fffbbcdffb3edf5fb5bf7dff93dfbf9efbf6bf7b3ffeddf4f7fd77bffdfdbbfbbff6fdfcdffbf5fbfbf7dbffbfdfdfb79f797dff79bdb7df7fd7ff7fdb5f7dff7bbfdfd9f7f75ffffbdfb7bf7f7f97f9fdffdbf5fb79f7ffdf379fdfbff77bbff7dffffffdffb3ff37fbfb7dfffd3fd7ddb5f77bf7dbdf3dfb7f77bfffbfdf5dfffbdb7f9fddb7fbdbf5d77d3fff7fffbbfb7f9bddf7dbffffb77d7ff35bfff35f7fbbfdf59f7bb59f7f3df3dbbfbffb77bfdfb7bbdf7dbffd7dfbdffffbd977fbfdffdfdbb7f77fbdf7ffffff79f793ff3d9fffb7f7fb7fff5ff5b77df7ffdd7fdb7b7d97ff3fdf7fbdfbdb7fdfffbffb7fbddffd3dd37fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint13_valid : State.Valid 6659 checkpoint13 :=
  replay_checkpoint 512 6147 (by decide) checkpoint12_valid (by decide +kernel)

private def checkpoint14 : State := ⟨7663, 0x200000008020000000800008000000000800000000000200000000000000000000008000000000000000000000000000000020000200000008000000000800000000000000800000020000200000000000000000800000020000000800000000000000800000020000200000008020000200000008000000000000000020000000800008000000200800000020000000000000000000000000008020000000000000020000200000008000000200000000020000200800000000000000000008000000000800008020000000000000000000200000000020000000800008000000000000000000000000000008000000000000000000000200000000020000000000008020000200000008020000000000000000000200800000000000000800000000000200800008020000000000000020000000800000000000200000000100000101800001000100200801000000000300000008000000000900008020000200000008000001000900000120000001000000000001000001008120000000000001000001200801000000000001000001020100000901000120000100000000020001000001008120000301800009000000200000000000000101800000000001000100008100000100800001000101000800000000000300000001000101200800008000000300000001000001000100008000000200000008000100200000000020000100000009020000000141000120004101000008020000200101000000000001040000000101200901008000004201040001000004000140000020000001000008000105200840400120000300800001020101200540000100000041800409000004000800008040000101c04800020486350b537defb37b77dfddafffcb37ffedfff37fb5b7cdffd3fd7d9bcf3dff7f6fd7d9efbf5b7ffbcfff9f6fbf9ffbefdfffa5bbfd7fdbed7fdfeb7fbffbedf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7ebffb3fdaf9bef77bf7b6dffd9f7f3df77d7fd7fbbfbbdb76f3fff7fe5b7dfffdfdd37fbff7fd7f93fff5fffbbddffb3fdf5fb5bf7dff93dfbf9ffbf7bf7b3fffddf5f7fd77bffdfdbbfbbff7fdfddffbf5fbfbf7dbffbfdfdfb79f797dff79bdb7df7fd7ff7fdb5f7dff7bbfdfd9f7f75ffffbdfb7bf7f7f97f9fdffdbf5fb79f7ffdf379fdfbff77bbff7dffffffdffb3ff37fbfb7dfffd3fd7ddb5f77bf7dbdf3dfb7f77bfffbfdf5dfffbdb7f9fddb7fbdbf5d77d3fff7fffbbfb7f9bddf7dbffffb77d7ff35bfff35f7fbbfdf59f7bb59f7f3df3dbbfbffb77bfdfb7bbdf7dbffd7dfbdffffbd977fbfdffdfdbb7f77fbdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffddfdff5ff7d77f7dd77df7f75ff7ffdffddfdfffd7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint14_valid : State.Valid 7171 checkpoint14 :=
  replay_checkpoint 512 6659 (by decide) checkpoint13_valid (by decide +kernel)

private def checkpoint15 : State := ⟨8294, 0x20000200000000020000000000008020000000000008000000200800008000000000800000020000200800008000000200000008000000000800008020000000000008000000000000000020000000000000020000200000000020000000000000000000200800000000000000800000000000000000000000000200000008020000000800008000000000800000000000200000000000000000000008000000000000000000000000000000020000200000008000000000800000000000000800000020000200000000000000000800000020000000800000000000000800000020000200000008020000200000008000000000000000020000000800008000000200800000020000000000000000000000000008020000000000000020000200000008000000200000000020000200800000000000000000008000000000800008020000000000000000000200000000020000000800009000100000001000000000101000008000100000101000100000201000001020101000100008120000300000009020101000000000100000200800001000000000801000100000201800008020000000101000020000001800000000000200000000100000101800001000100200801000000000300000008000000000900008020000200000008000001000900000120000001000000000001000001008120000000000001000001200801000000000001000001020100000901000120000100000000020001000001008120000301800009000000200000000000000101800000000001000100008100000100840001000105000800000000000300000001000101200800008000000300040001000005000140008000004200000008000100200000000020000100040409020004000141000120004101000008020000200101000000000401042400000101240d01008000d442110521bb4f7dd7e97fdffbe7bb7f67dbef2fffff7db7e9bdd7dfedff79efb3efbfdb5bbfdfefafff7ff5ffd9e7f7ff7dfbfb75df6badfbdbbdf3cbffffcdffbfefb59ffdeff37dffb37b77dfddbfffdb37ffedfff37fb5b7cdffd3fd7d9bcf3dff7f6fd7d9ffbf5b7ffbcfff9f7fbf9ffbffdfffa5bbfd7fdbfd7fdffb7fbffbfdf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7fbffb3fdbf9bff77bf7b7dffd9f7f3df77d7fd7fbbfbbdb77f3fff7ff5b7dfffdfdd37fbff7fd7f93fff5fffbbddffb3fdf5fb5bf7dff93dfbf9ffbf7bf7b3fffddf5f7fd77bffdfdbbfbbff7fdfddffbf5fbfbf7dbffbfdfdfb79f797dff79bdb7df7fd7ff7fdb5f7dff7bbfdfd9f7f75ffffbdfb7bf7f7f97f9fdffdbf5fb79f7ffdf379fdfbff77bbff7dffffffdffb3ff37fbfb7dfffd3fd7ddb5f77bf7dbdf3dfb7f77bfffbfdf5dfffbdb7f9fddb7fbdbf5d77d3fff7fffbbfb7f9bddf7dbffffb77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfff7ff7fdfdf7dff7f7fffddf7f7ddfff7fff5df5ffdff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint15_valid : State.Valid 7683 checkpoint15 :=
  replay_checkpoint 512 7171 (by decide) checkpoint14_valid (by decide +kernel)

private def checkpoint16 : State := ⟨11756, 0x800000000000200000000020000000800000020000000000008000000000800000000000000000000020000200000008000000000800000020000200000000000000000800000000000000000008020000200000008020000000000000020000000000008000000000000000020000200000000020000000000008020000000000008000000200800008000000000800000020000200800008000000200000008000000000800008020000000000008000000000000000020000000000000020000200000000020000000000000000000200800000000000000800000000000000000000000000200000008020000000800008000000000800000000000200000000000000000000008000000000000000000000000000000020000200000008000000000800000000000000800000020000200000000000000000800000020000000800000000000000800000020000200000008020000200000008000000000000000020000001800008000001200800000120000001000001000001000000008120000001000000020000200001008100000300000001020001200900000000000001000008000000000901008120000101000000000001200000000120000000800009000100000001000000000101000008000100000101000100000201000001020101000100008120000300000009020101000000000100000200800001000000000801000100000201800008020000000101000020000001800000000000200000000100000101800001000100200801000000000300000008000000000900008020000200000008000001000900000120000001000000000001000041008120000000040001000005200801000000000001000001020100000941000120000100040000020001000041008120004301800009000000200040000000000101800000000005000100408100000100840001000105000c000000000003000004010001012408000080000103002400054004950035f77bbff34befdfcf2ddf6bf79f7f2ddfd9adf7ebf7dffd77ffcff5bffdbdfb7fefb35ff79bdfadffebbfff79bff77bb5f37fefbfed7fdfcf7f9fffefdff9a7bfdd77fbdda7bbef7dd7f97fdffbe7bb7f67dbef3fffff7db7e9bdd7dfedff79ffb3ffbfdb5bbfdfffafff7ff5ffd9e7f7ff7dfbfb75df6bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37b77dfddbfffdb37fffdfff37fb5b7ddffd3fd7d9bdf3dff7f7fd7d9ffbf5b7ffbdfff9f7fbf9ffbffdfffb5bbfd7fdbfd7fdffb7fbffbfdf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7fbffb3fdbf9bff77bf7b7dffd9f7f3df77d7fd7fbbfbbdb77f3fff7ff5b7dfffdfdd37fbff7fd7f93fff5fffbbddffb3fdf5fb5bf7dff93dfbf9ffbf7bf7b3fffddf5f7fd77bffdfdbbfbbff7fdfddffbf5fbfbf7dbffbfdfdfb79f797dff79bdb7df7fd7ff7fdb5f7dff7bbfdfd9f7f75ffffbdfb7bf7f7f97f9fdffdbf5fb79f7ffdf379fdfbff77bbff7dffffffdffb3ff37fbfb7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffd7fdffffdf77ff7dffdfddfff77f7fd7ffffff5f7ddfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint16_valid : State.Valid 8195 checkpoint16 :=
  replay_checkpoint 512 7683 (by decide) checkpoint15_valid (by decide +kernel)

private def checkpoint17 : State := ⟨6238, 0x2000000000000000000000000200000008000080000000000000080000002000000000000002000000000200002000000000000000008000080000000008000000000002008000000000000000000000000000000000080200000008000000200002000000000000000008000000000000008000000000002000000000200000008000000200000000000080000000008000000000000000000000200002000000080000000008000000200002000000000000000008000000000000000000080200002000000080200000000000000200000000000080000000000000000200002000000000200000000000080200000000000080000002008000080000000008000000200002008000080000002000000080000000008000080200000000000080000000000000000200000000000000200002000000000200000000000000000002008000000000000008000000000000000000000000002000000080200000008000080000000008000000000002000000000000000000000080000000000000000001000000000000200002010000090001000008000001000001008000000201002000010001000000008000010201000008010000000001018000000200002000000080200003010000090000010001000000200000018000080000012008000001200000010000010000010000000081200000010000000200002000010081000003000000010200012009000000000000010000080000000009010081200001010000000000012000000001200000008000090001000000010000000001010000080001000001010001000002010000010201010001000081200003000000090201010000000001000002008000010000000008010001000002018000080200040001010000200040018400000000002000000001000041018400010001002008410000000043000000080000000009000080200042000000080000050009000001200004010400000000010000410081204000000400010000052008010000040000010000010201400009410001200001000400000200050044411083e14a4f3bfda5dffb37b7e9bdfb59b7f7dfff97ef6dffcb77bf79fdfbddf7ffc9f7bffde7bb7fffff7f7fdb5badbff967d7ffafff5b3ff7fdeddb7faffbf9f7bfef75ffdbb5f7ed3ff77fbff36fffdfdf2ddf6bf79f7f2ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fefb35ff79bdfadffebbfff79bff77bb5f37fefbfed7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffbfdb5bbfdfffbfff7ff5ffd9f7f7ff7dfbfb75df7bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37b77dfddbfffdb37fffdfff37fb5b7ddffd3fd7d9bdf3dff7f7fd7d9ffbf5b7ffbdfff9f7fbf9ffbffdfffb5bbfd7fdbfd7fdffb7fbffbfdf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7fbffb3fdbf9bff77bf7b7dffd9f7f3df77d7fd7fbbfbbdb77f3fff7ff5b7dfffdfdd37fbff7fd7f93fff5fffbbddffb3fdf5fb5bf7dff93dfbf9ffbf7bf7b3fffddf5f7fd77bffdfdbbfbbff7fdfddffbf5fbfbf7dbffbfdfdfb79f797dff79bdb7df7fd7ff7fdb5f7dff7bffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77df7d7ffffff7ff5d7ffffdfddfdf7ff77dffd77fffffdfffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint17_valid : State.Valid 8707 checkpoint17 :=
  replay_checkpoint 512 8195 (by decide) checkpoint16_valid (by decide +kernel)

private def checkpoint18 : State := ⟨16535, 0x8000000200800000000000000000000000000000000008000000000000008020000200800000000000000000000000000200000000020000200000000020000000800000000000000800008000000200000000000000200800008000000000000000000000000000000020000000000000000000200800000000000200000000000000000000000020000000800008000000000000008000000200000000000000200000000020000200000000000000000800008000000000800000000000200800000000000000000000000000000000008020000000800000020000200000000000000000800000000000000800000000000200000000020000000800000020000000000008000000000800000000000000000000020000200000008000000000800000020000200000000000000000800000000000000000008020000200000008020000000000000020000000000008000000000000000020000200000000020000000000008020000000000008000000200800008000000000800000020000200800008000000200000008000000000800008020000000000008100000101000000020000000000000020000300000000020101000101000000000200800000000100000801000100000001000001000000200001008120000100800008000101000900000000000200000000000001000000008000000101000000000100000000000020000201000009000100000800000100000100800000020100200001000100000000800001020100000801000000000101800000020000200000008020000301000009000001000100000020000001800008000001200800000120000001000001000001000000008120000001000000020000200001008100000300000001020001200900000000000001000008000000000901008120000101000000000001200000000120000000800009000100000041000000004101040008000104000101000100000201000001020101000100008120004300000009020105000040000100000200800001000004000841000100000201800008020004400101000020004001840000000400200000400100004101840001000100200c4100000000430000000800000040090000802008464100202a567c9f69eff37fa5bb5f6ef3cdef9f6b7ff76dbfd7ffbdf36dff97efefdfdff5fff9ffdf7fb5b76def9bff2fbbfbfff76f7dffdbf7fbcf6ff7df35bfebb5d7fd7dfb7de7fbdf6ffbfdb5dffb77b7ebbdfb59bfffdfff97ff6dffcb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5badbff977d7ffafff5b3ff7fdeddb7fbffbf9f7bfef75ffdbb5f7ed3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f37fffbffd7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffbfdb5bbfdfffbfff7ff5ffd9f7f7ff7dfbfb75df7bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37b77dfddbfffdb37fffdfff37fb5b7ddffd3fd7d9bdf3dff7f7fd7d9ffbf5b7ffbdfff9f7fbf9ffbffdfffb5bbfd7fdbfd7fdffb7fbffbfdf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7fbffb3fdbf9bff77bf7b7dffd9f7f3df77d7fd7fbbfbbdb77f3fff7ff5b7dfffdfdd37fbff7fd7f93fff5fffbbddffb3fdf5fb5bf7dff93dfbf9ffbf7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7ffffd75dfdfffdffffdf7fff5fffd7fd7ff77ff5f77dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint18_valid : State.Valid 9219 checkpoint18 :=
  replay_checkpoint 512 8707 (by decide) checkpoint17_valid (by decide +kernel)

private def checkpoint19 : State := ⟨11034, 0x200800008020000200000000020000000000000000000200000000000000000000000020000000800000000000000000008020000000000000000000200800000000000200800000000000000800008000000000000008020000000800008000000200000008000000200800000000000000000000000000000000008000000000000008020000200800000000000000000000000000200000000020000200000000020000000800000000000000800008000000200000000000000200800008000000000000000000000000000000020000000000000000000200800000000000200000000000000000000000020000000800008000000000000008000000200000000000000200000000020000200000000000000000800008000000000800000000000200800000000000000000000000000000000008020000000800000020000200000000000000000800000000000000800000000000200000000020000000800000020000000000008000000000800000000000000000000020000200000008000000000800000020000200000000000000000800000000000000000008020000200000008020000000000000020101000101008100000001000000020000200100000020000000000009020001000000008000000301800008000000000901000020000301800008000001200100008000000101800009020100000100008100000101000000020000000000000020000300000000020101000101000000000200800000000100000801000100000001000001000000200001008120000100800008000101000900000000000200000000000001000000008000000101000000000100000000000020000201000009000100000800000100000100800000020100200001000100000000800001020100000801000000000101800000020000200000008020000301000009000001000100000020000001800008000001200800000120000001000001000001000000008120004001040000020000200001008100000300000001020001200900000000004001000008000004000901008120004101000000000001200040000120000000c40009000100000041000000004501040008000104000101000100400201000441020101000100008120004300400009024105000040000100440600802021000007101841140b2249efdfcd6fbfeff7b7ff2fdff9eff3d96fdfcfb5fbcfffd76f6df77befb7eb7fbbdffddbdf37b7fd7dfffbf7f36d7ff3ed7dfffbb5fffbbfd3fbefbff9f7fffdbdbb5f7fbf69eff37fa7bb5f6ff3cdff9f7b7ff76dbfd7ffbdf36dff97ffefdfdff5fff9ffdf7fb5b77def9bff3fbbfbfff76f7dffdbf7fbcf7ff7df35bfebb5d7fd7dfb7df7fbdf6ffbfdb5dffb77b7ebbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f37fffbffd7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffbfdb5bbfdfffbfff7ff5ffd9f7f7ff7dfbfb75df7bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37b77dfddbfffdb37fffdfff37fb5b7ddffd3fd7d9bdf3dff7f7fd7d9ffbf5b7ffbdfff9f7fbf9ffbffdfffb5bbfd7fdbfd7fdffb7fbffbfdf37dbdbf7977ffdf3fdffbb7f7fbffd7dbbdf7fbffb3fdbf9bff77bf7b7dffd9f7f3df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ff7fff7df7f7ddf7ffdff5ff7ff5ff7d7dd7fdf7ff7f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint19_valid : State.Valid 9731 checkpoint19 :=
  replay_checkpoint 512 9219 (by decide) checkpoint18_valid (by decide +kernel)

private def checkpoint20 : State := ⟨11001, 0x80000000000000000000800000020000000800000000080000002000020000000800000000000000002000000000000802000000000000800000000000000802000000000000800000020080000002000020080000000000020000000800000000000000800000000080000000000000000000000000020080000802000020000000002000000000000000000020000000000000000000000002000000080000000000000000000802000000000000000000020080000000000020080000000000000080000800000000000000802000000080000800000020000000800000020080000000000000000000000000000000000800000000000000802000020080000000000000000000000000020000000002000020000000002000000080000000000000080000800000020000000000000020080000800000000000000000000000000000002000000000000000000020080000000000020000000000000000000000002000000080000800000000000000800000020000000000000020000000002000020000000000000000080000800000000080000000000020080000000000000000000000000000000000802000000080000002000020000000000000000080000000000000180000000000020010000012000010080000102000100010000810000000080000100000000010100002000030000000800010100080000012000030100000100010100080000010000010000000802010020000100802000000000000002010100010100810000000100000002000020010000002000000000000902000100000000800000030180000800000000090100002000030180000800000120010000800000010180000902010000010000810000010100000002000000000000002000030000000002010100010100000000020080000000010000080100010000000100000100000020000100812000010080000800010100090000000000020000000000000100000000800000010100000000010000000000002000020100000900010000080000010000010080000002010020004100010000400080000102010000080100000000410180000002000020004000802000030104000900000100014000002000000180000800000520080000012000000104000100000100040000812040400104000002000020000100810000030000000102040120090000000000400100000c000004000901008120004101000400010001601440000128008010c44e291335d6697dfb59bdfb4fefdffdf7bf4b3fbf797df7f9a7bffbfff3fdadfb6fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fadf3ddbdffefe7b3efafff5fbfdffd7ff7fdbfb349efffdd6fbfeff7b7ffafdff9eff3d96fdfcfb5fbdfffd76f7df77befb7eb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3ed7dfffbb5fffbbfd3fbefbff9f7fffdbdbb5f7fbf79eff37fb7bb5f6ff3cdff9f7b7ff76dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f37fffbffd7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffbfdb5bbfdfffbfff7ff5ffd9f7f7ff7dfbfb75df7bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37b77dfddbfffdb37fffdfff37fb5b7ddffd3fd7d9bdf3dff7f7fd7d9ffbf5b7ffbdfff9f7fbf9ffbffdfffb5bbfd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd77ffdff5ffff7ddfff7fd7dfffff7df7f7fdfddf7ffdd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint20_valid : State.Valid 10243 checkpoint20 :=
  replay_checkpoint 512 9731 (by decide) checkpoint19_valid (by decide +kernel)

private def checkpoint21 : State := ⟨11547, 0x8000000000000000020000000000008020000000000000000000000800000020000200000000000000000800000000000200800000020000000000000000000000000008000000200000008000000000800000000000200000000020000200000008000000000000000020000200800000000000000800000000000000000008000000200000008000000000800000020000200000008000000000000000020000000000008020000000000008000000000000008020000000000008000000200800000020000200800000000000200000008000000000000008000000000800000000000000000000000000200800008020000200000000020000000000000000000200000000000000000000000020000000800000000000000000008020000000000000000000200800000000000200800000000000000800008000000000000008020000000800008000000200000008000000200800000000000000000000000000000000008000000000000008020000200800000000000000000000000000200000000020000200000000020000000800000000000000800008000000200000000000000200800008000000000000000000000000000000020000000000000000000200800000000000200000000000000000000000020000000800008100000000000009000000200101000000000200000001020001200100000000000001800008000101000801000000000200800000000100000100000100000001000008020100000801000120000300000000000001000901000000000001800000000000200100000120000100800001020001000100008100000000800001000000000101000020000300000008000101000800000120000301000001000101000800000100000100000008020100200001008020000000000000020101000101008100000001000000020000200100000020000000000009020001000000008000000301800008000000000901000020000301800008000001200100008000000101800009020100000100008100000101000000020000000000000020000300000000020101000101000000000200800000000100000801000100000001000001000004200041008120000100800008000101000900000000000200040000000001000000008000004101000000000100000000000020004201000009000104000840000100000100840000020100600041000100004000c00001020100000801000000004101800000020000200040008020400301044409000001000140040020000001c000080000052008000001200004010400410800010a05003085bbddf6d7cfe79f4b3eb76fefd77daff3ef7fb7dfa7bfdbffd7efbfdfd9b7bb6bf7b3cffddf7b77ffffedfffdeffbdd7f97fdbfbf7bf59ffffdf77ff5fb4be7bbff7ffbfb3fdf6f7dfbf9bdfb4feffffdf7bf4b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fadf3ddbdffffe7b3efbfff5fbfdffd7ff7fdbfb349ffffdd6fbfeff7b7ffafdff9fff3d96fdfcfb5fbdfffd76f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f37fffbffd7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffbfdb5bbfdfffbfff7ff5ffd9f7f7ff7dfbfb75df7bbdfbdbbdf3dbffffddffbfffb59ffdfff37dffb37f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7d7df75ffdfffff7ffff77ff5f75f77fffdfddfff7fd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint21_valid : State.Valid 10755 checkpoint21 :=
  replay_checkpoint 512 10243 (by decide) checkpoint20_valid (by decide +kernel)

private def checkpoint22 : State := ⟨4019, 0x20000000800008020000000000000020000000000000000000000000008000000000000000000000000800008000000000000008020000000800008020000000800008000000000000000000000200000000020000200000000000000000800000000000200800008000000000000000020000000000008020000000000000000000000800000020000200000000000000000800000000000200800000020000000000000000000000000008000000200000008000000000800000000000200000000020000200000008000000000000000020000200800000000000000800000000000000000008000000200000008000000000800000020000200000008000000000000000020000000000008020000000000008000000000000008020000000000008000000200800000020000200800000000000200000008000000000000008000000000800000000000000000000000000200800008020000200000000020000000000000000000200000000000000000000000020000000800000000000000000008020000000000000000000200800000000000200800000000000000800008000000000000008020000000800008000000200000008000000200800000000000000000000000000000000008000000000000008020000200800000000000000000000000000200000000020000200000001020001000901000000000001800008000000200000000100000200800008000001000100000000000101000001020101000001000100000200800000000100200001000100000000000001020000000901008100000000000009000000200101000000000200000001020001200100000000000001800008000101000801000000000200800000000100000100000100000001000008020100000801000120000300000000000001000901000000000001800000000000200100000120000100800001020001000100008100000000800001000000000101000020000300000008000101000800000120000301000001000101000800000100000100000008020100200001008020000000000000020101000101008100000001000000020000200100000020000000000009020001000000008000000301800008000000000901000020000301800008000001200100008000000101800009020104000100008100004101040000020000000000000020000300040000020105000141000000004200800000000104000841000100000001040001000004200041408120000100800008000101000900000000400200040000000001000000008000004101000000000500000000000020004201000009000104000c40000100000100840000061104600041000100a04400c02989635f85b3bfdf5dfffbeb77ffef7dfb5fb7dfed6df77fedb7cfe7fbff67fbebf7d76dfdf3dfbdf75fefbbffe7bb6fb5bff93fdbd9efffdbffbfcfaddbefbddf7b6ffbfbf5fffff7f7efe79f5b3fb76ffff77daff3ef7fb7dfa7bfdbffd7ffbfdfd9b7bb7bf7b3cffddf7b77fffffdfffdeffbdd7f97fdbfbf7bf59ffffdf77ff5fb5be7bbff7ffbfb3fdf6f7dfbf9bdfb4ffffffdf7bf4b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f37fffbffd7fdfdf7f9fffffdff9b7bfdd77fbddb7bbff7dd7f97fdffbe7bb7f77dbff3fffff7db7f9bdd7dffdff79ffb3ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5f7fdfffffdffff5dfff7dd7fff7ff6d7ff7dfffdf5fffff7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint22_valid : State.Valid 11267 checkpoint22 :=
  replay_checkpoint 512 10755 (by decide) checkpoint21_valid (by decide +kernel)

private def checkpoint23 : State := ⟨12626, 0x80000000000020000000000000000000000000000020000000000000000000000802000020000000000000000080000002000020080000000000000000000800000000000000800000020080000000000000080000002000000000000000000020000000802000000000000000000000000000800000020080000002000000080000802000000000000002000000000000000000000000000800000000000000000000000080000800000000000000802000000080000802000000080000800000000000000000000020000000002000020000000000000000080000000000020080000800000000000000002000000000000802000000000000000000000080000002000020000000000000000080000000000020080000002000000000000000000000000000800000020000000800000000080000000000020000000002000020000000800000000000000002000020080000000000000080000000000000000000800000020000000800000000080000002000020000000800000000000000002000000000000802000000000000800000000000000802000000000000800000020080000002000020080000000000020000000800000000000000800000000080000000000000000000000000020080000802000020000000002000000000000000000020000000000000000000000002000000080000000000000000000802000000000000000000020080100000000030080000000000000080000810000000000000802010100090000800000020100000900010120080000000000010000000000010000010100800000000100000902000020080000010000010100000000000020000000012000030100000102000100090100000000000180000800000020000000010000020080000800000100010000000000010100000102010100000100010000020080000000010020000100010000000000000102000000090100810000000000000900000020010100000000020000000102000120010000000000000180000800010100080100000000020080000000010000010000010000000100000802010000080100012000030000000000000100090100000000000180000000000020010000012000010080000102000100010000810000000080000100000000010100002000030000000800010100080000012000030100000100010100080000010000010000000802010420000100802000000000000002010100010100810000400100000002000020014000002000000004000902000100004000800000030180000800000000090100002000030180000800000120050000800000010180040902010400010000810000410144000002000000000000002000070004000002010504014100000000420080040000010400084500010000000104000100000420004140812040010080000803410300092259adfb7d6e9aedf5dbcfff9f792ff3fdb7f7db77f7cfff9f6fbd9fe9fddbdba7ff5defffff27ffdb7fffe9ffdbddfdb3fd6f97ff3fff7f3dffebafff59fdb7fbfff7cd3ddbebff97ffbfdf5dfffbeb77ffef7dfb5fb7dfed7df77fedb7cff7fbff67fbebf7d77dfdf3dfbdf75fefbbfff7bb7fb5bff93fdbd9efffdbffbfdfaddbefbddf7b6ffbfbf5fffff7f7eff79f5b3fb76ffff77daff3ef7fb7dfa7bfdbffd7ffbfdfd9b7bb7bf7b3cffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff37fffdfdf3ddf7bf79f7f3ddfd9bdf7fbf7dffd77ffdff5bffdbdfb7fffb35ff79bdfbdfffbbfff79bff77bb5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdf7fffdff7dfdff5ff7ffffffdfdf7fd7fd7dff5ff5ff5fffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint23_valid : State.Valid 11779 checkpoint23 :=
  replay_checkpoint 512 11267 (by decide) checkpoint22_valid (by decide +kernel)

private def checkpoint24 : State := ⟨13195, 0x800000000000000000000020000000000008000000200000000020000000000008020000000000008000000000000000000000000000000000000200000000020000000800000000000200800000000000200800000020000000000008020000000000008020000000000008020000000800000000000200000000000000000000000000000200000000000000000000008020000200000000000000000800000020000200800000000000000000008000000000000008000000200800000000000000800000020000000000000000000200000008020000000000000000000000000008000000200800000020000000800008020000000000000020000000000000000000000000008000000000000000000000000800008000000000000008020000000800008020000000800008000000000000000000000200000000020000200000000000000000800000000000200800008000000000000000020000000000008020000000000000000000000800000020000200000000000000000800000000000200800000020000000000000000000000000008000000200000008000000000800000000000200000000020000200000008000000000000000020000200800000000000000800000000000000000008000000200000008000000000800000020000200000008000000000000000020000000000008020000000000008000000000000008020000000000008000000200800000020000200800000000000200001008000000000000009000000000900000100000001000000000101200800008120000200000000020000000000000100000201000001000000000101000020000101800001000000000101008020000101000000000101200801000000000300800000000000000800008100000000000008020101000900008000000201000009000101200800000000000100000000000100000101008000000001000009020000200800000100000101000000000000200000000120000301000001020001000901000000000001800008000000200000000100000200800008000001000100000000000101000001020101000001000100000200800000000100200001000100000000000001020000000901008100000000000009000000200101000000000200000001020001200100000000000001800008000101000801000000000200800000000100000100000100000001000008020100000801000120000300000000000001000901000000000001800000000004200100000120004100840001020005000100008100000000840001000000000141000020004300040008000105000800000120000301000001000101000840000100000100000008020104200001008020000000400000020101000101408100004001000000020000200140000020400000040009020001400040008000000301800008000400004901000020000301800008000001200500008000000101800409020114000100008140004303e5069e6b35b77baff3dffdb369efdffff7bfdf3ddfffefd75ffff36de7b7cfadbfff75f76b3ddfffefffe9ff9fedf5ffcff7b7fdafff79efb77bff9bdfb7dfdbffb7ef3df3ddaffb7d7f9bedf7dbcfff9f792ff3fdb7f7db77f7cfff9f7fbd9fe9fddbdba7ff5dffffff27ffdb7ffff9ffdbddfdb3fd6f97ff3fff7f3dffebbfff59fdb7fbfff7dd3ddbebff97ffbfdf5dfffbfb77ffef7dfb5fb7dfed7df77fedb7cff7fbff67fbebf7d77dfdf3dfbdf75fefbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffd9f7bffdf7bb7fffff7f7fdb5bbdbff977d7ffbfff5b3ff7fdfddb7fbffbf9f7bfff75ffdbb5f7fd3ff77fbff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7fff7dffd7fffff75df7ffdff5ffff7df77dffff5ffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint24_valid : State.Valid 12291 checkpoint24 :=
  replay_checkpoint 512 11779 (by decide) checkpoint23_valid (by decide +kernel)

private def checkpoint25 : State := ⟨13775, 0x800000020000000000000020080000000000000000000000000000080000802000020000000800000000000000002000000000000802000000000000000000000080000002000000080000800000020000000000000000000000802000000000000002000000000000002000000080000000000000000000002000000000000800000020000000002000000000000802000000000000800000000000000000000000000000000000020000000002000000080000000000020080000000000020080000002000000000000802000000000000802000000000000802000000080000000000020000000000000000000000000000020000000000000000000000802000020000000000000000080000002000020080000000000000000000800000000000000800000020080000000000000080000002000000000000000000020000000802000000000000000000000000000800000020080000002000000080000802000000000000002000000000000000000000000000800000000000000000000000080000800000000000000802000000080000802000000080000800000000000000000000020000000002000020000000000000000080000000000020080000800000000000000002000000000000802000000000000000000000080000002000020000000000000000080000000000020080000002000000000000000000000000000800000020000000800000000080000000000020000000002000020000000800000000000000002000020080000000000000080000010000010000000800010120000000800000000080000102010120010000810000000000000102000000010100802000000000000900000100000100812000010000000800000020090100002000020180000000000120000100800000000000000900000000090000010000000100000000010120080000812000020000000002000000000000010000020100000100000000010100002000010180000100000000010100802000010100000000010120080100000000030080000000000000080000810000000000000802010100090000800000020100000900010120080000000000010000000000010000010100800000000100000902000020080000010000010100000000000020000000012000030100000102000100090100000000000180000800000020000000010000020080000800000100010000000000010100000102010100000100010000020080000000010020000100010000000000000102000000090100810000000000000900000020010100000000020004000102000120010000000000000184000800010100080100000000020084000000010000014000010000400104000802010400084100012000030000000000000500090100000000000180000000000420010000012000410084000102000500010000810000000084000100000040014100002000430004000800010500080000012000070100000100010100084000010000010000000802010420000100802000040040400002010100010140812000408100000c0201006025da5fa5ffd97797edbfbbcbffdf7f7dfbfde7bbcff7bbdfefdffb3fdfff7ff7fdadb7df7fdbffed9f6bb5fff9bff7fbefbf4f77bbddafdf7fffbf6f6fdfdbedff5bfffbff77df6f37b77baff3dffdb369fffffff7bfdf3ddfffefd75ffff36de7b7cfadbfff75f76b3ddfffefffe9ff9ffdf5ffcff7b7fdafff79ffb77bff9bdfb7dfdbffb7ef3df3ddaffb7d7f9bfdf7dbcfff9f792ff3fdb7f7db77f7cfff9f7fbd9fe9fddbdba7ff5dffffff27ffdb7ffff9ffdbddfdb3fd6f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7fbdf7ff7df35bffbb5d7fd7dfb7df7fbdf7ffbfdb5dffb77b7fbbdfb59bfffdfff97ff7dffdb77bf79fdfbddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7f7fffddf5ffff7ff7ff7dff7df5f75fffdffff7df7f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint25_valid : State.Valid 12803 checkpoint25 :=
  replay_checkpoint 512 12291 (by decide) checkpoint24_valid (by decide +kernel)

private def checkpoint26 : State := ⟨14186, 0x800000000000000000000020000200000008020000000000000000000000800000000000000800000000000000800000020000000000008000000200000008020000000800008020000000000000000000200000000000000000000008000000200000008000000000800000000000000000008000000200000000000000200800000000000000000000000000000800008020000200000008000000000000000020000000000008020000000000000000000000800000020000000800008000000200000000000000000000008020000000000000020000000000000020000000800000000000000000000020000000000008000000200000000020000000000008020000000000008000000000000000000000000000000000000200000000020000000800000000000200800000000000200800000020000000000008020000000000008020000000000008020000000800000000000200000000000000000000000000000200000000000000000000008020000200000000000000000800000020000200800000000000000000008000000000000008000000200800000000000000800000020000000000000000000200000008020000000000000000000000000008000000200800000020000000800008020000000000000020000000000000000000000000008000000000000000000000000800008000000000000008020000000800008020000000800008000000000000000000000200000000020000200000000000000000800000000000200800008000000000000000020000000000008020000000000000000000000801000020000200000001000100000901000000000200800001020000000001000000000001000009000000200100008100000101800001000101200000000020000300000008000000000100000120000300800001000000000800000100000100000008000101200000008000000000800001020101200100008100000000000001020000000101008020000000000009000001000001008120000100000008000000200901000020000201800000000001200001008000000000000009000000000900000100000001000000000101200800008120000200000000020000000000000100000201000001000000000101000020000101800001000000000101008020000101000000000101200801000000000300800000000000000800008100000000000008020101000900008000000201000009000101200800000000000100000000000100000101008000000001000009020000200800000100000101000000000000200000000120000301000001020001000901000000000001800008000000200000000100000200840008000005000100000000000101040001020105000001000100000200840000000100200041000100004000000001020004000901008100000000000009000004200101000000000200040001020001200100000000000001840408000101000801000000000200840000000100000140400100004401040008020104000c410001204003000000000040050009010000000400018000000004042001004001200041008400010200050001000081000000008400010000004001410040a0087314c7af9b5f35df7dadf2fdefffcdfff3ddf79fefffbf7feff35be7ffdb6ffbcdafff5fb5bffbeff37fbffbf96f9bdf75bbff75dfef7fffdfb5fbfbe7f3fdedffeb75f7ebbfdb5fa5ffdd7797edbfbbcbffdf7f7dfbfde7bbcff7bbdfefdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbefbf4f77bbddafdf7fffbf7f6fdfdbfdff5bfffbff77df7f37b77bbff3dffdb369fffffff7bfdf3ddfffefd75ffff37de7b7cfbdbfff75f76b3ddfffefffe9ff9ffdf5ffcff7b7fdafff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7bb5f7ff3ddff9f7b7ff77dbfd7ffbdf37dff97ffffdfdff5fff9ffdf7fb5b77dff9bff3fbbfbfff77f7dffdbf7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dd7ff7fdf7ffdffdf7fdfffffff7ffddffd7dd77fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint26_valid : State.Valid 13315 checkpoint26 :=
  replay_checkpoint 512 12803 (by decide) checkpoint25_valid (by decide +kernel)

private def checkpoint27 : State := ⟨24665, 0x2008000000000000008000000000002000000080000000000000000200000000000000200000008000000000002000000000000000000000000000000000000080000000000000000200002000000000000002008000000200002008000080000000000000000000000000000080000000008000000000000000000000200002000000080200000000000000000000008000000000000008000000000000008000000200000000000080000002000000080200000008000080200000000000000000002000000000000000000000080000002000000080000000008000000000000000000080000002000000000000002008000000000000000000000000000008000080200002000000080000000000000000200000000000080200000000000000000000008000000200000008000080000002000000000000000000000080200000000000000200000000000000200000008000000000000000000000200000000000080000002000000000200000000000080200000000000080000000000000000000000000000000000002000000000200000008000000000002008000000000002008000000200000000000080200000000000080200000000000080200000008000000000002000000000000000000000000000002000000000000000000000080200002000000000000000008000000200002008000000000000000000080000000000000080000002008000000000000008000000200000000000000000002000000080200000000000000000000000000080000002008000000200000008000080200000000000000200000000000000000000000000080000000000000000000000009010080000000010000080201000009000080200000018000080000010000010000000003000000000200002000000000000001008000000000012009000080000001010000010201010001000080200000000000000001000008010000200002000000010001000009010000000002008000010200000000010000000000010000090000002001000081000001018000010001012000000000200003000000080000000001000001200003008000010000000008000001000001000000080001012000000080000000008000010201012001000081000000000000010200000001010080200000000000090000010000010081200001000000080000002009010000200002018000000000012000010080000000000000090000000009000001000000010000000001012008000081200002000000000200000000000001000002010000010000000001010000200001018000010000000001010080200001010000000001012008010000000003008000000000000008000081000000000000080201010009000080000002010000090001012008000000000001000000000001000001410080000000010000090200042008000001000041010400000000002000400001200043010400010200010009410000000040018000080000002000000001000002008400080000050001000000000001010400010201050000010001000002008400000001002004410001000040000004010200044009010081000000004000090000042001010000400002000400010200012001000000000000018404080001010408010000000002008404000001000001444001000044010400084a398511ad4f3defb76b77f7cf7d9f7f7ddfeb3fff7ffdbbcdefb7dd6dbbffff97efeffb5df5f7ddfff7efb7fbcbf7bffdbfd7f9f7b37b67dffd3ffbdfffbf7dfff75beff3edffdfffefbb5f3ffffdaff3fdefffddfff3ddf7bfefffbf7feff35be7ffdb7ffbcdafff5fb5bffbeff37fbffbf96f9bdf75bbff75dfef7fffdfb5fbfbf7f3fdedffeb75f7fbbfdb5fb5ffdd7797edbfbbdbffdf7f7dfbfde7bbcff7bbdfefdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbefbf4f77bbddafdf7fffbf7f6fdfdbfdff5bfffbff77df7f37b77bbff3dffdb379fffffff7bfdf3ddfffffd75ffff37df7b7dfbdbfff75f77b3ddffffffff9ff9ffdf5ffdff7b7fdbfff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77bffb7fb7fbbdffddbdf37b7fd7dfffbf7f37d7ff3fd7dfffbb5fffbbfd3fbffbff9f7fffdbdbb5f7fbf79fff37fb7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7ffffff7df7d7ff7ddffff7f7ff7fff5ff5f77df7ffdd7fdf7f7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint27_valid : State.Valid 13827 checkpoint27 :=
  replay_checkpoint 512 13315 (by decide) checkpoint26_valid (by decide +kernel)

private def checkpoint28 : State := ⟨25595, 0x80000002000000080000002008000000000000008000000200002000000000000000000000080000000008000000000000008000000000000000000080200000000000080200000008000080000002000000080000000000000000200002008000000000002000000080000000008000000200002008000000000000008000000000002000000080000000000000000200000000000000200000008000000000002000000000000000000000000000000000000080000000000000000200002000000000000002008000000200002008000080000000000000000000000000000080000000008000000000000000000000200002000000080200000000000000000000008000000000000008000000000000008000000200000000000080000002000000080200000008000080200000000000000000002000000000000000000000080000002000000080000000008000000000000000000080000002000000000000002008000000000000000000000000000008000080200002000000080000000000000000200000000000080200000000000000000000008000000200000008000080000002000000000000000000000080200000000000000200000000000000200000008000000000000000000000200000000000080000002000000000200000000000080200000000000080000000000000000000000000000000000002000000000200000008000000000002008000000000002008000000200000000000080200000000000080200000000000080200000008000000000002000000000000000000000000000002000000000000000000000080200002000000000000000008000000200002008000000000000000000080000000000000080001002009000001000001018000000200010000010001000002000000080201000000010000000000010000080000002009010000200001018000090201000001000001200000000000010001010000000081000001000000010000010009010080000000010000080201000009000080200000018000080000010000010000000003000000000200002000000000000001008000000000012009000080000001010000010201010001000080200000000000000001000008010000200002000000010001000009010000000002008000010200000000010000000000010000090000002001000081000001018000010001012000000000200003000000080000000001000001200003008000010000000008000001000001000000080001012000000080000000008000010201012001000081000000000000010200000001010080200000000000090000010000010081200001000000080000002009010000200002018000000000012000010080000000000000090000000009000001000000010000000001012008000081200002000000000200000000000001000002010000010000000001010000200001018000010000040001410080200041010000000001012008010000000003008000000000000008000081000040000400080201050009000080000042010000090001012008000000000001000000000001000001410080000000010000090200042008000001000041010400000000002000400001200043010400010200010009410000000044018000080000002004000001004002008400080000054001000000040001010400010201450000010001000002008400000001002044410001000040000004010200044009010081c0480112cd279f4fb5d76f2fd3f9f5f76f6f9fdf7fdbebf7df7bbdfbdfadbf5f7f9bef7dbb7f3d9ffdadfbffa7ffc9fffbefe7bbcfbdb76f6fdf7bbffbdf67f7fd2fff7f7fb779fdfffdffb76f77f7df7d9f7f7ddfeb3fff7ffdbbddefb7dd7dbbffff97efeffb5df5f7ddfff7efb7fbcbf7bffdbfd7f9f7b37b67dffd3ffbdfffbf7dfff75beff3edffdfffefbb5f3ffffdaff3fdffffddfff3ddf7bfffffbf7ffff35be7ffdb7ffbddafff5fb5bffbeff37fbffbf96f9bdf75bbff75dfef7fffdfb5fbfbf7f3fdedffeb75f7fbbfdb5fb5ffdd7797edbfbbdbffdf7f7dfbfdf7bbdff7bbdfffdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbffbf5f77bbddbfdf7fffbf7f7fdfdbfdff5bfffbff77df7f37b77bbff3dffdb379fffffff7bfdf3ddfffffd75ffff37df7b7dfbdbfff75f77b3ddffffffff9ff9ffdf5ffdff7b7fdbfff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf3ddbdfffff7b3ffbfff5fbfdffd7ff7fdbfb359ffffdd7fbffff7b7ffbfdff9fff3d97fdfdfb5fbdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdf7dfffd7dffdfffffdd77fffdffdfdff7f77ffdf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint28_valid : State.Valid 14339 checkpoint28 :=
  replay_checkpoint 512 13827 (by decide) checkpoint27_valid (by decide +kernel)

private def checkpoint29 : State := ⟨15892, 0x8000000200000000000000000002008000000200000000000000200000000000000000000000000000200002008000080000000000000000000002000000000000002000000000200000000000080000000008000080000000000000000200000008000000000000000000000000000000000080000002000000080000002008000000000000008000000200002000000000000000000000080000000008000000000000008000000000000000000080200000000000080200000008000080000002000000080000000000000000200002008000000000002000000080000000008000000200002008000000000000008000000000002000000080000000000000000200000000000000200000008000000000002000000000000000000000000000000000000080000000000000000200002000000000000002008000000200002008000080000000000000000000000000000080000000008000000000000000000000200002000000080200000000000000000000008000000000000008000000000000008000000200000000000080000002000000080200000008000080200000000000000000002000000000000000000000080000002000000080000000008000000000000000000080000002000000000000002008000000000000000000000000000008000080200002000000080000000000000000200000000000080200000000000000000000008000000200000008000080000002000000000000000000000080200000000000000200000000000000200000008000000000000000000000200000000000080000002000000000200000000000080200000000000080000000000000000000000000000000000002000000000200000008000000000002008000000000002008000000200000000000090200010000000080200001010000090200000008010000000002000000000000010001010001000002000000000001000000000081200002010000000001000008010001200002008000010000010000000080000000000000080001002009000001000001018000000200010000010001000002000000080201000000010000000000010000080000002009010000200001018000090201000001000001200000000000010001010000000081000001000000010000010009010080000000010000080201000009000080200000018000080000010000010000000003000000000200002000000000000001008000000000012009000080000001010000010201010001000080200000000000000001000008010000200002000000010001000009010000000002008000010200000000010000000000010000090000002001000081000001018000010001012000000000200003000000080000000001000001200003008000010000000008000001000001000000080001012000000080000000008000010201012001000081000000000000010200000001010080200000000000090000010000010081200001000000080000002009010000200002018000000000052000010080000040000000090000040009000001000040010000000001012008400081200002000000000200040000400001000002010000010000000001410000200001018000010000040001410080200041010000000001012008010000000003008000000000000008004081000040000400080201050009000080000042010004090001012008000000000001000000000005000001410080000004010000090600042008000001000041010400000000002000400001200043010400010200010009410000000c460180000c42349779add6ddbfbf49ffbbeff7dbdf3df76ffdf3dbbdbf5967ffefbfffff37f77dbfd35fadff7fe7dfefa5bfdff7f7fdeff7fbb7bfddffbfcf6dfb6b77bf7ffdfbdbf7f3d9ff97fdbfbf5ff7df6f3fd3f9f5f76fef9fdf7fdbebf7df7bbdfbdfadbf5f7f9bef7dbb7f3d9ffdadfbffa7ffc9fffbefe7bbcfbdb77f6fdf7bbffbdf67f7fd3fff7f7fb779fdfffdffb76f77f7df7d9f7f7ddffb3fff7ffdbbddefb7dd7dbbffff97effffb5df5f7ddfff7ffb7fbcbf7bffdbfd7f9f7b37b67dffd3ffbdfffbf7dfff75beff3edffdfffefbb5f3ffffdaff3fdffffddfff3ddf7bfffffbf7ffff35bf7ffdb7ffbddbfff5fb5bffbfff37fbffbf97f9bdf75bbff75dfff7fffdfb5fbfbf7f3fdfdfffb75f7fbbfdb5fb5ffdd7797fdbfbbdbffdf7f7dfbfdf7bbdff7bbdfffdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbffbf5f77bbddbfdf7fffbf7f7fdfdbfdff5bfffbff77df7f37b77bbff3dffdb379fffffff7bfdf3ddfffffd75ffff37df7b7dfbdbfff75f77b3ddffffffff9ff9ffdf5ffdff7b7fdbfff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbf9bdfb5ffffffdf7bf5b3fbf797df7f9b7bffbfff3fdbdfb7fbfdfff7ddf7ff5fbfb77ffff37df7bf7f77fbdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff75f7ffffdf5df7ff5df7f7df7dfffffff77ffdff7ffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint29_valid : State.Valid 14851 checkpoint29 :=
  replay_checkpoint 512 14339 (by decide) checkpoint28_valid (by decide +kernel)

private def checkpoint30 : State := ⟨15472, 0x802000000080000000000000000000000000020000000802000020000000800000000000000802000020000000800000000080000002000000080000002000000000000000000000000000000000000080000800000000000000002000000000000800000000000000002000000080000002000000000000000000020080000002000000000000002000000000000000000000000000002000020080000800000000000000000000020000000000000020000000002000000000000800000000080000800000000000000002000000080000000000000000000000000000000000800000020000000800000020080000000000000080000002000020000000000000000000000800000000080000000000000080000000000000000000802000000000000802000000080000800000020000000800000000000000002000020080000000000020000000800000000080000002000020080000000000000080000000000020000000800000000000000002000000000000002000000080000000000020000000000000000000000000000000000000800000000000000002000020000000000000020080000002000020080000800000000000000000000000000000800000000080000000000000000000002000020000000802000000000000000000000080000000000000080000000000000080000002000000000000800000020000000802000000080000802000000000000000000020000000000000000000000800000020000000800000000080000000000000000000800000020000000000000020080000000000000000000000000000080000802000020000000800000000000000002000000000000802000000000000000000000080000002000000080000800000020000000000000000000000802000000000000002000000000000002000000080000000010100000100002000000000000800010020010100012000010000000802010100010000810000000100000100000100000100000000020000000002000000080100010000020080000100000020090000002000000100000902000100000000802000010100000902000000080100000000020000000000000100010100010000020000000000010000000000812000020100000000010000080100012000020080000100000100000000800000000000000800010020090000010000010180000002000100000100010000020000000802010000000100000000000100000800000020090100002000010180000902010000010000012000000000000100010100000000810000010000000100000100090100800000000100000802010000090000802000000180000800000100000100000000030000000002000020000000000000010080000000000120090000800000010100000102010100010000802000000000000000010000080100002000020000000100010000090100000000020080000102000000000100000000000100000900000020010000810000010180000100010120000000002000030000000800000000010000012000030080000100000000080000010000010004000800010120000000800000000084000102010120010000810000400000000102000000010100802000400004000900000500000100812000410000000800000020090100002000020180000000000520000100800000400000000900000400090000010000400100000000010120084000812000020000000002000400004000010000020140000100000000014100002000050180000100000400014100802040410100000000010160080100000000030080000000000000080040810004400004000802010500090010800000460500040900030520084210843128439bdf2d9f7fbfffe9ffdf5bfdf369ffb7efeddbefffdf7ffddbffa5f3cfefbfdd37bbffbfffed2ff7fbf7b7cf67fbdd75dfffff9febbff7dfe7bfed6ff7efefdffb77df79afd7ddbfbf6bfffbeff7dbdf3df76ffdf3dbbdbf5967ffffbfffff37f77dbfd35fadff7fe7dfefb5bfdff7f7fdeff7fbb7bfddffbfdf6dfb6b77bf7ffdfbdbf7f3d9ff97fdbfbf5ff7df6f3fd3f9f5f76fff9fdf7fdbebf7df7bbdfbdfbdbf5f7f9bef7dbb7f3d9ffdbdfbffa7ffc9fffbffe7bbcfbdb77f6fdf7bbffbdf67f7fd3fff7f7fb779fdfffdffb76f77f7df7d9f7f7ddffb3fff7ffdbbddefb7dd7dbbffff97fffffb5df5f7ddfff7ffb7fbdbf7bffdbfd7f9f7b37b77dffd3ffbdfffbf7dfff75bfff3fdffdfffffbb5f3ffffdbff3fdffffddfff3ddf7bfffffbf7ffff35bf7ffdb7ffbddbfff5fb5bffbfff37fbffbf97f9bdf75bbff75dfff7fffdfb5fbfbf7f3fdfdfffb75f7fbbfdb5fb5ffdd7797fdbfbbdbffdf7f7dfbfdf7bbdff7bbdfffdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbffbf5f77bbddbfdf7fffbf7f7fdfdbfdff5bfffbff77df7f37b77bbff3dffdb379fffffff7bfdf3ddfffffd75ffff37df7b7dfbdbfff75f77b3ddffffffff9ff9ffdf5ffdff7b7fdbfff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdfffbdd7f97fdbfbf7bf59ffffdf77ff5fb5bf7bbff7ffbfb3fdf7f7dfbfdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7fff7fffffff7fdfddf7dffffff77d7ff75ffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint30_valid : State.Valid 15363 checkpoint30 :=
  replay_checkpoint 512 14851 (by decide) checkpoint29_valid (by decide +kernel)

private def checkpoint31 : State := ⟨5623, 0x800000000000200000000020000200000008000000200000000000000000000000000000000800008000000200800000000000000800008020000000000000000000000800008020000000800000000000000000000000000200000008020000200000008000000000000008020000200000008000000000800000020000000800000020000000000000000000000000000000000000800008000000000000000020000000000008000000000000000020000000800000020000000000000000000200800000020000000000000020000000000000000000000000000020000200800008000000000000000000000200000000000000200000000020000000000008000000000800008000000000000000020000000800000000000000000000000000000000008000000200000008000000200800000000000000800000020000200000000000000000000008000000000800000000000000800000000000000000008020000000000008020000000800008000000200000008000000000000000020000200800000000000200000008000000000800000020000200800000000000000800000000000200000008000000000000000020000000000000020000000800000000000200000000000000000000000000000000000008000000000000000020000200000000000000200800000020000200800008000000000000000000000000000008000000000800000000000000000000020000200000008020000000000000000000000800000000000000800000000000000800000020000000000008000000200000008020000000800008020000000000000000000200000000000000000000008000000200000008000000000800000000000000000008000000200000000000000200800000000000000000000000000000800008020000200000008000000000000000020000000000008020000000001000000000100800001020100000900008100000200000000000000000001008120000101000000020001000101000020000000800001000101000001000020000000000008000100200101000120000100000008020101000100008100000001000001000001000001000000000200000000020000000801000100000200800001000000200900000020000001000009020001000000008020000101000009020000000801000000000200000000000001000101000100000200000000000100000000008120000201000000000100000801000120000200800001000001000000008000000000000008000100200900000100000101800000020001000001000100000200000008020100000001000000000001000008000000200901000020000101800009020100000100000120000000000001000101000000008100000100000001000001000901008000000001000008020100000900008020000001800008000001000001000000000300000000020000200000000000000100800000000001200900008000000101000001020101000100008020000000000000000100000801000020000200000001000100000901000000000200800001020000000001000000004001040009000004200100008100004101800001000101200000000020000300040008000000000100000120000300800001000004000800000100000100040008000101200000008000000000840001020101200100008100004000000001020000000101008020004000040009000405000001008120004100000008000000200d01000020000201800000000005600001008000004000000009000404000900000100004401000000000101200840008160000200000000020004000040000100000201400001000000040141000020000501800001000004000155408820404101002080036347fbbdfb79a5b7ef7ff7ed6dbbff77bf7dafdbffefb76d7fffcfed9f4fff97eb7ff77fbfbbf9f7dfcf3fbfcbf7ffefedf3ddbfbbfd77bbdf6d9f7fffffe9ffdf5bfdfb69ffb7efedfbffffdf7ffddbffa5f3cfefbfdd37bbffbfffed2ff7fbf7b7df67fbdd75dfffff9febbff7dfe7bfed7ff7efefdffb77df79afd7ddbfbf7bfffbeff7dbdf3df76ffdf3dbbdbf5977ffffbfffff37f77dbfd35fbdff7fe7dfefb5bfdff7f7fdfff7fbb7bfddffbfdf6dfb6b77bf7ffdfbdbf7f3d9ff97fdbfbf5ff7df6f3fd3f9f5f76fff9fdf7fdbebf7df7bbdfbdfbdbf5f7f9bef7dbb7f3d9ffdbdfbffa7ffc9fffbfff7bbdfbdb77f7fdf7bbffbdf77f7fd3fff7f7fb779fdfffdffb77f77f7df7d9f7f7ddffb3fff7ffdbbddffb7dd7dbbffff97fffffb5df5f7ddfff7ffb7fbdbf7bffdbfd7f9f7b37b77dffd3ffbdfffbf7dfff75bfff3fdffdfffffbb5f3ffffdbff3fdffffddfff3ddf7bfffffbf7ffff35bf7ffdb7ffbddbfff5fb5bffbfff37fbffbf97f9bdf75bbff75dfff7fffdfb5fbfbf7f3fdfdfffb75f7fbbfdb5fb5ffdd7797fdbfbbdbffdf7f7dfbfdf7bbdff7bbdfffdffb3fdfff7ff7fdbdb7df7fdbfffd9f7bb5fff9bff7fbffbf5f77bbddbfdf7fffbf7f7fdfdbfdff5bfffbff77df7f37b77bbff3dffdb379fffffff7bfdf3ddfffffd75ffff37df7b7dfbdbfff75f77b3ddffffffff9ff9ffdf5ffdff7b7fdbfff79ffb77bff9bdfb7dfdbffb7ff3df3ddbffb7d7f9bfdf7dbdfff9f793ff3fdb7f7db77f7dfff9f7fbd9ff9fddbdbb7ff5dffffff37ffdb7ffff9ffdbddfdb3fd7f97ff3fff7f3dfffbbfff59fdb7fbfff7dd3ddbfbff97ffbfdf5dfffbfb77ffff7dfb5fb7dffd7df77ffdb7dff7fbff77fbfbf7d77dfdf3dfbdf75fffbbfff7bb7fb5bff93fdbd9ffffdbffbfdfbddbffbddf7b7ffbfbf5fffff7f7fff79f5b3fb77ffff77dbff3ff7fb7dfb7bfdbffd7ffbfdfd9b7bb7bf7b3dffddf7b77fffffdfffdffffdd7fd7fdffff7ff5dffffdf77ff5ff5ff7ffff7fffff7fdf7f7dfffdfdff5ffffffdf7ff5f7fff7d7df7fdf7fffffff7fdfdff7fffdfff7ddf7ff5ffff77ffff77df7ff7f77ffdf7ddfdfffff7f7ffffff5fffdffd7ff7fdfff75dffffdd7ffffff7f7ffffdffdfff7dd7fdfdff5ffdfffd77f7df77ffff7ff7fffdffddfdf77f7fd7dfffff7f77d7ff7fd7dfffff5ffffffd7fffffffdf7fffdfdff5f7fff7dfff77ff7ff5f7ff7ddffdf7f7ff77dffd7fffdf77dffd7ffffdfdff5fffdffdf7ff5f77dffdfff7ffffffff77f7dffdff7ffdf7ff7df75fffff5d7fd7dff7df7ffdf7ffffdf5dfff77f7fffdff5dffffdfffd7ff7dffdf77ff7dfdffddf7ffddf7fffdf7ff7fffff7f7fdf5ffdfffd77d7ffffff5f7ff7fdfddf7ffffffdf7ffff75ffdff5f7fd7ff77ffff77fffdfdf7ddf7ff7df7f7ddfddfdf7fff7dffd77ffdff5fffdfdff7ffff75ff7dfdffdffffffff7dfff77ff5f77ffffffd7fdfdf7fdfffffdffdf7ffdd77ffddf7ffff7dd7fd7fdfffe7ff7f77dfff7fffff7df7fdfdd7dffdff7dfff7ffffdf5fffdfffffff7ff5ffddf7f7ff7dffff75df7ffdffdffdf7dfffffddfffffff5dffdfff77dfff77f77dfddffffdf77fffdfff77ff5f7ddffd7fd7ddfdf7dff7f7fd7ddffff5f7fffdfffdf7fffdfffffdffff5fffd7fdffd7fdfff7ffffffdf77dfdff7d77ffdf7fdffff7f7ffffd7dffdf7fffff7fdffdfff77ff7f7dffddf7f7df77d7fd7ffffffdf77f7fff7ff5f7dfffdfdd77ffff7fd7fd7fff5fffffddfff7fdf5ff5ff7dffd7dfffdffff7ff7f7fffddf5f7fd77fffdfdfffffff7fdfddffff5fffff7dfffffdfdff7df7d7dff7dfdf7df7fd7ff7fdf5f7dff7fffdfddf7f75fffffdff7ff7f7fd7fdfdffdff5ff7df7ffdf77dfdffff77ffff7dffffffdfff7ff77ffff7dfffd7fd7ddf5f77ff7dfdf7dff7f77ffffffdf5dffffdf7fdfddf7ffdff5d77d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeee, []⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkpoint31_valid : State.Valid 15754 checkpoint31 :=
  replay_checkpoint 391 15363 (by decide) checkpoint30_valid (by decide +kernel)

/-- The independently stored checkpoints cover the complete finite prefix. -/
theorem fixed_prefix :
    a 15754 = 5623 ∧ ∀ j, 4 ≤ j → j ≤ 15754 → (a j).Prime → a (j-1) = 3*a j :=
  ⟨checkpoint31_valid.value.symm, checkpoint31_valid.prime_neighbors⟩

end OMA.A373698

namespace OMA.A373698

open OMA.S_oeis_a373698
open Finset

private def UpAt (h j : ℕ) : Prop := a (j+1) < h ∧ h ≤ a (j+2)
private def DownAt (h j : ℕ) : Prop := h ≤ a (j+1) ∧ a (j+2) < h

private noncomputable def ups (h n : ℕ) : Finset ℕ :=
  by
  classical
  exact (Finset.range n).filter (UpAt h)

private noncomputable def downs (h n : ℕ) : Finset ℕ :=
  by
  classical
  exact (Finset.range n).filter (DownAt h)

private noncomputable def level (h j : ℕ) : ℤ :=
  if h ≤ a (j+1) then 1 else 0

private theorem count_eq_sum_int (s : Finset ℕ) (p : ℕ→Prop) [DecidablePred p] :
    ((s.filter p).card : ℤ) = ∑ j ∈ s, if p j then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const]
  simp

private theorem crossing_balance (h n : ℕ) :
    ((ups h n).card : ℤ) - (downs h n).card = level h n - level h 0 := by
  classical
  have telescope : ∑ j ∈ Finset.range n, (level h (j+1) - level h j) =
      level h n - level h 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← telescope, ups, downs, count_eq_sum_int, count_eq_sum_int, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h₁ : h ≤ a (j+1) <;> by_cases h₂ : h ≤ a (j+2)
  all_goals simp [UpAt, DownAt, level, h₁,h₂,lt_iff_not_ge]

private theorem a_pos {j : ℕ} (hj : 1 ≤ j) : 0 < a j := by
  by_cases h : j ≤ 3
  · simpa [a,h] using (show 0 < j from hj)
  · have hj' : j-1+1=j := by omega
    simpa only [hj'] using (step_isLeast (j-1) (by omega)).1.1

private theorem upward_controllers {h n j : ℕ} (hh : 3 < h) (hj : j ∈ ups h n) :
    ∃ r, r.Prime ∧ r≠2 ∧ r ∣ a (j+1) ∧ r ∣ a (j+2) := by
  classical
  have hu := (Finset.mem_filter.mp hj).2
  unfold UpAt at hu
  have hj3 : 3 ≤ j+1 := by
    by_contra hn
    have hsmall : j+2 ≤ 3 := by omega
    have he : a (j+2)=j+2 := by simp [a,hsmall]
    rw [he] at hu
    omega
  exact (step_isLeast (j+1) hj3).1.2.2

private theorem upward_card_bound {p i : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hb : Birth p i) :
    (ups (3*p) (i-1)).card ≤ Nat.primeCounting p := by
  classical
  let S := ups (3*p) (i-1)
  have hhigh : 3 < 3*p := by omega
  let r (j : ℕ) : ℕ := if hj : j ∈ S then Classical.choose (upward_controllers hhigh hj) else 0
  have rspec {j : ℕ} (hj : j∈S) :
      (r j).Prime ∧ r j≠2 ∧ r j ∣ a (j+1) ∧ r j ∣ a (j+2) := by
    simp only [r, dif_pos hj]
    exact Classical.choose_spec (upward_controllers hhigh hj)
  have hmem {j : ℕ} (hj : j ∈ S) : j+1 < i ∧ UpAt (3*p) j := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hj₁
    exact ⟨by omega,hj₂⟩
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card_of_injOn r (fun j hj => ?_) (fun j hj k hk he => ?_)
  · obtain ⟨hprime,_,hd,_⟩ := rspec hj
    exact Nat.mem_primesLE.mpr
      ⟨(divisor_below_birth hp hp3 hb hprime (by omega) (hmem hj).1 hd).le,hprime⟩
  · have no_lt (j k : ℕ) (hj : j∈S) (hk : k∈S) (he : r j = r k) (hjk : j < k) : False := by
      have hstep : 3 ≤ j+1 := by
        by_contra hn
        have hj2 : j+2 ≤ 3 := by omega
        have hh := (hmem hj).2.2
        rw [show a (j+2)=j+2 by simp [a,hj2]] at hh
        omega
      have hd : r j ∣ a (k+1) := he.symm ▸ (rspec hk).2.2.1
      have hnostep : ¬Used (j+1) (a (k+1)) := by
        rintro ⟨v,hv,hvj,heq⟩
        exact distinct_terms hv (by omega) heq
      have hleast := (step_isLeast (j+1) hstep).2
        (show a (k+1) ∈ {x | 0 < x ∧ ¬Used (j+1) x ∧ Shares (a (j+1)) x} from
          ⟨a_pos (by omega),hnostep,r j,(rspec hj).1,(rspec hj).2.1,(rspec hj).2.2.1,hd⟩)
      exact (hmem hk).2.1.not_ge ((hmem hj).2.2.trans hleast)
    by_contra hd
    obtain hlt | hgt := lt_or_gt_of_ne hd
    · exact no_lt j k hj hk he hlt
    · exact no_lt k j hk hj he.symm hgt

private theorem downward_card_bound {p q i : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hb : Birth p i) (heq : a i = q*p)
    (hsmall : ∀ m, 0 < m → q ∣ m → m < q*p → Used (i-1) m) :
    ((p-1)/3 - p/q) ≤ (downs (3*p) (i-1)).card := by
  classical
  let T : Finset ℕ := Finset.Ioc (p/q) ((p-1)/3)
  have usedHigh {k : ℕ} (hk : k∈T) : Used (i-1) (3*q*k) := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hk
    have hkpos : 0 < k := (Nat.zero_le (p/q)).trans_lt hl
    have hprod : k * 3 ≤ p-1 := (Nat.le_div_iff_mul_le (by decide : 0 < (3:ℕ))).mp hr
    have hu : 3*q*k < q*p := by
      rw [show 3*q*k=q*(k*3) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
    exact hsmall _ (by positivity) ⟨3*k, by ring⟩ hu
  let place (k : ℕ) : ℕ := if hk : k∈T then Classical.choose (usedHigh hk) else 0
  have hplace {k : ℕ} (hk : k∈T) :
      1 ≤ place k ∧ place k ≤ i-1 ∧ a (place k)=3*q*k := by
    simp only [place, dif_pos hk]
    exact Classical.choose_spec (usedHigh hk)
  have hcard : T.card ≤ (downs (3*p) (i-1)).card := by
    refine Finset.card_le_card_of_injOn (fun k => place k-1)
      (fun k hk => ?_) (fun k hk k' hk' he => ?_)
    · obtain ⟨hv,hvl,hva⟩ := hplace hk
      have hj : place k-1+1=place k := by omega
      have hinput : 3*p < 3*q*k := by
        have hl : p / q < k := (Finset.mem_Ioc.mp hk).1
        have hh := (Nat.div_lt_iff_lt_mul hq.pos).mp hl
        rw [show 3*q*k = 3*(k*q) by ring]
        exact Nat.mul_lt_mul_of_pos_left hh (by decide)
      have hv3 : 3 ≤ place k := by
        by_contra hh
        have hsmall : place k ≤ 3 := by omega
        have hb' : a (place k)=place k := by simp [a,hsmall]
        omega
      have hunused : ¬ Used (place k) (3*p) := by
        rintro ⟨w,hw,hwl,hwa⟩
        exact hb.2.2 w hw (by omega) (hwa.symm ▸ dvd_mul_left p 3)
      have hle := (step_isLeast (place k) hv3).2
        (show 3*p ∈ {x | 0 < x ∧ ¬Used (place k) x ∧ Shares (a (place k)) x} from
          ⟨by omega,hunused,3,by decide,by decide,hva.symm ▸ ⟨q*k, by ring⟩,dvd_mul_right _ _⟩)
      have hlt : a (place k+1) < 3*p := by
        refine lt_of_le_of_ne hle fun e => ?_
        by_cases he : place k+1=i
        · rw [he,heq] at e
          have := Nat.mul_lt_mul_of_pos_right (show 3 < q by omega) hp.pos
          omega
        · exact hb.2.2 (place k+1) (by omega) (by omega) (e.symm ▸ dvd_mul_left p 3)
      apply Finset.mem_filter.mpr
      have hidx : place k-1 < i-1 := by omega
      refine ⟨Finset.mem_range.mpr hidx, ?_⟩
      unfold DownAt
      rw [hj,show place k-1+2=place k+1 by omega,hva]
      exact ⟨hinput.le,hlt⟩
    · obtain ⟨hk₁,_,hk₂⟩ := hplace hk
      obtain ⟨hk₁',_,hk₂'⟩ := hplace hk'
      change place k-1=place k'-1 at he
      have hv : place k=place k' := by omega
      have hh : 3*q*k=3*q*k' := by rw [← hk₂,← hk₂',hv]
      exact Nat.mul_left_cancel (by positivity : 0 < 3*q) hh
  simpa only [T,Nat.card_Ioc] using hcard

/-- Once the explicit prime-count bound applies, the predecessor is forced to be 3p. -/
theorem predecessor_from_prime_bound {p i : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hb : Birth p i) (hcount : 15*Nat.primeCounting p < 2*p) : a i = 3*p := by
  obtain ⟨q,hq,hq3,_,heq,_,_,hsmall⟩ := birth_neighbors hp hp3 hb
  by_cases hn : q=3
  · simpa [hn] using heq
  have hq5 : 5 ≤ q := by
    by_contra h
    have e : q=4 := by omega
    rw [e] at hq
    exact (by decide : ¬Nat.Prime 4) hq
  have hqgt : 3*p < q*p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  have hu : level (3*p) (i-1)=1 := by
    have hi_one : 1 ≤ i := by have := hb.1; omega
    have hi : i-1+1=i := Nat.sub_add_cancel hi_one
    simp [level, hi, heq, hqgt.le]
  have hl : level (3*p) 0=0 := by
    simp [level,a,show ¬3*p ≤ 1 by omega]
  have he : ((ups (3*p) (i-1)).card : ℤ) - (downs (3*p) (i-1)).card=1 := by
    rw [crossing_balance,hu,hl]
    decide
  have hup := upward_card_bound hp hp3 hb
  have hdown := downward_card_bound hp hp3 hq hq5 hb heq hsmall
  have h1 : 3*((p-1)/3)+3 ≥ p := by omega
  have h2 : 5*(p/q) ≤ p := by
    calc
      _ ≤ q*(p/q) := Nat.mul_le_mul_right _ hq5
      _ ≤ p := Nat.mul_div_le _ _
  omega

end OMA.A373698

namespace OMA.A373698

open OMA.S_oeis_a373698

theorem prime_neighbors {n : ℕ} (hn : 1 ≤ n) (hp : (a n).Prime) (hp3 : 3 < a n) :
    a (n-1) = 3*a n ∧ a (n+1) = 2*a n := by
  obtain ⟨i,hb,he⟩ := prime_term_has_birth hn hp hp3
  obtain ⟨_,_,_,_,_,_,hs,_⟩ := birth_neighbors hp hp3 hb
  refine ⟨?_, by rwa [show n+1=i+2 by omega]⟩
  by_cases hsmall : a n < 5600
  · have hp' : (a 15754).Prime := by rw [fixed_prefix.1]; norm_num
    have hsmall' : a n < a 15754 := by rw [fixed_prefix.1]; omega
    have hidx := prime_order hn (by decide) hp hp' hsmall'
    exact fixed_prefix.2 n (by have := hb.1; omega) hidx.le hp
  · rw [show n-1=i by omega]
    exact predecessor_from_prime_bound hp hp3 hb
      (explicit_prime_bound (a n) (le_of_not_gt hsmall))

end OMA.A373698

theorem OMA.solution : type_of% @OMA.S_oeis_a373698.main :=
  ⟨fun _ _ => OMA.A373698.prime_order, fun _ => OMA.A373698.prime_neighbors⟩
