import OMAReductions.R_Erdos396_erdos_396_R39
import Mathlib

-- Step Erdos396.erdos_396.R39.H1: smooth-rough factorization of n - i (primes up to k), pairwise
-- coprimality of the rough kernels, and the factorwise divisibility criterion.
-- Credit: @faddat

/-!
The `k`-smooth part `s(m) = ∏_{p ≤ k prime} p ^ v_p(m)` has valuation `v_q(m)` at primes `q ≤ k` and 0
elsewhere, so it divides `m` and `m / s(m)` has no prime factor `≤ k`. A common prime of two rough
kernels divides their difference `j - i ≤ k`, which is impossible. Since
`n.descFactorial (k + 1) = (∏ s_i) (∏ r_i)` with the two products coprime and the `r_i` pairwise
coprime, divisibility splits factorwise.
-/

namespace OMA.E396R39H1

open Finset

theorem fact_sm (k m q : ℕ) :
    (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p).factorization q =
      if q ∈ (Finset.range (k + 1)).filter Nat.Prime then m.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Finset.mem_filter.mp hp).2.factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' _ q _

theorem sm_ne (k m : ℕ) : ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero

theorem sm_dvd (k m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (sm_ne k m) hm]
  intro q
  rw [fact_sm]
  split_ifs <;> simp

theorem rough_not (k m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (hqk : q ≤ k) :
    ¬ q ∣ m / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) := by
  intro h
  have hd := sm_dvd k m hm
  have hne : m / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ m.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) (Nat.pos_of_ne_zero (sm_ne k m))).ne'
  have := (hq.dvd_iff_one_le_factorization hne).mp h
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, fact_sm,
    if_pos (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)] at this
  omega

theorem smooth_prime (k m p : ℕ) (hp : p.Prime)
    (h : p ∣ ∏ q ∈ (Finset.range (k + 1)).filter Nat.Prime, q ^ m.factorization q) : p ≤ k := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hqp := (Finset.mem_filter.mp hq).2
  have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  subst this
  have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  omega

theorem prod_dvd_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) (hd : ∀ i ∈ s, f i ∣ N) :
    ∏ i ∈ s, f i ∣ N := by
  revert hc hd
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih hc hd
  rw [Finset.prod_insert ha]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · exact Nat.Coprime.prod_right fun i hi => hc a (Finset.mem_insert_self a s) i
      (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
  · exact hd a (Finset.mem_insert_self a s)
  · exact ih (fun i hi j hj hij => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))

end OMA.E396R39H1

open OMA.E396R39H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := by
  intro k n hkn
  dsimp only
  have hm : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi; have := Finset.mem_range.mp hi; omega
  have part1 : ∀ i ∈ Finset.range (k + 1),
      (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p) ∣ (n - i) ∧
      ∀ q : ℕ, q.Prime → q ≤ k →
        ¬ q ∣ (n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p) :=
    fun i hi => ⟨sm_dvd k _ (hm i hi), fun q hq hqk => rough_not k _ q (hm i hi) hq hqk⟩
  have part2 : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime
        ((n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - j).factorization p)) := by
    intro i hi j hj hij
    apply Nat.coprime_of_dvd
    intro r hr h1 h2
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have d1 : r ∣ n - i := h1.trans (Nat.div_dvd_of_dvd (sm_dvd k _ (hm i hi)))
    have d2 : r ∣ n - j := h2.trans (Nat.div_dvd_of_dvd (sm_dvd k _ (hm j hj)))
    have hrk : r ≤ k := by
      rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
      · have := Nat.dvd_sub d1 d2
        rw [show n - i - (n - j) = j - i by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      · have := Nat.dvd_sub d2 d1
        rw [show n - j - (n - i) = i - j by omega] at this
        have := Nat.le_of_dvd (by omega) this
        omega
    exact rough_not k _ r (hm i hi) hr hrk h1
  refine ⟨part1, part2, ?_⟩
  have hdesc : n.descFactorial (k + 1) =
      (∏ i ∈ Finset.range (k + 1), ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime,
        p ^ (n - i).factorization p) *
      ∏ i ∈ Finset.range (k + 1),
        ((n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p)) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (Nat.mul_div_cancel' (sm_dvd k _ (hm i hi))).symm
  constructor
  · intro h
    rw [hdesc] at h
    refine ⟨(Dvd.intro _ rfl).trans h, fun i hi => ?_⟩
    exact ((Finset.dvd_prod_of_mem _ hi).trans (Dvd.intro_left _ rfl)).trans h
  · rintro ⟨h1, h2⟩
    rw [hdesc]
    have hR : (∏ i ∈ Finset.range (k + 1),
        ((n - i) / (∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n - i).factorization p)))
        ∣ n.centralBinom :=
      prod_dvd_nat _ _ _ part2 h2
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h1 hR
    apply Nat.coprime_of_dvd
    intro r hr hS hRr
    obtain ⟨i, hi, hri⟩ := (hr.prime.dvd_finsetProd_iff _).mp hS
    have hrk := smooth_prime k _ r hr hri
    obtain ⟨j, hj, hrj⟩ := (hr.prime.dvd_finsetProd_iff _).mp hRr
    exact rough_not k _ r (hm j hj) hr hrk hrj
