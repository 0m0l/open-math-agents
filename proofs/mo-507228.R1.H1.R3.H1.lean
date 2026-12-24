import OMAReductions.R_mo_507228_R1_H1_R3
import Mathlib

/-!
# All factorial digits can carry prime powers

At position j one can put any multiple of k!/j! from one to j times
this quotient. If j+1 is prime and at most k then j! contains none of
that prime. Its full prime power in k! already divides the quotient,
so we can use it as an additional baseline option and still use all
the other digits. The attainable sums form an interval from the
minimum through the sum of k!/i! over 0 ≤ i < k.

Credit to Zhi-Wei Sun, to Yizhi Jiao for the minimum formula in the
parent reduction and to @sunidhiashtekar for mixed radix digits on
the spare positions in PR 221809. Both other team members independently
audited the new prime allocation and the interval argument.
-/

namespace FactorialBand
open Finset OMA.S_mo_507228

private theorem next_digit {h P y z n : ℕ} (_hP : h ≤ P) (hwide : y + P ≤ z + 1)
    (lo : h + y ≤ n) (m : ℕ) (hm : 0 < m) (hi : n ≤ m * P + z) :
    ∃ a : ℕ, (a = h ∨ ∃ t, 0 < t ∧ t ≤ m ∧ a = t * P) ∧ a + y ≤ n ∧ n ≤ a + z := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.succ_mul] at hi
    by_cases hm' : m = 0
    · subst m
      rw [Nat.zero_mul] at hi
      by_cases endh : n ≤ h + z
      · exact ⟨h, Or.inl rfl, lo, endh⟩
      · exact ⟨P, Or.inr ⟨1, by omega, by omega, (Nat.one_mul P).symm⟩, by omega, by omega⟩
    by_cases cut : n ≤ m * P + z
    · obtain ⟨a, ha, hl, hu⟩ := ih (by omega) cut
      refine ⟨a, ?_, hl, hu⟩
      rcases ha with e|⟨t, ht, htm, he⟩
      · exact Or.inl e
      · exact Or.inr ⟨t, ht, by omega, he⟩
    · exact ⟨m * P + P, Or.inr ⟨m + 1, by omega, le_rfl, (Nat.succ_mul m P).symm⟩, by omega, hi⟩

private theorem digit_interval (k : ℕ) (b : ℕ → ℕ)
    (hb : ∀ i < k, b i ∣ k.factorial / (i + 1).factorial) (j : ℕ) (hj : j ≤ k) :
    (∑ i ∈ Ico j k, b i) + k.factorial / j.factorial ≤
      (∑ i ∈ Ico j k, k.factorial / i.factorial) + 1 ∧
    ∀ n : ℕ, (∑ i ∈ Ico j k, b i) ≤ n → n ≤ (∑ i ∈ Ico j k, k.factorial / i.factorial) →
      ∃ x : ℕ → ℕ, (∀ i ∈ Ico j k, b i ∣ x i ∧ x i ∣ k.factorial) ∧
        ∑ i ∈ Ico j k, x i = n := by
  induction hj using Nat.decreasingInduction with
  | self =>
    simp [Nat.div_self k.factorial_pos]
  | of_succ j hj ih =>
    have recP : k.factorial / j.factorial = (j + 1) * (k.factorial / (j + 1).factorial) := by
      apply Nat.mul_right_cancel j.factorial_pos
      rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_of_lt hj)),
        Nat.mul_comm (j + 1), Nat.mul_assoc, ← Nat.factorial_succ,
        Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)]
    have I : Ico j k = insert j (Ico (j+1) k) := by
      ext t
      simp only [mem_Ico, mem_insert]
      omega
    have hjout : j ∉ Ico (j+1) k := by simp
    have hpos : 0 < k.factorial / (j + 1).factorial :=
      Nat.div_pos (Nat.le_of_dvd k.factorial_pos (Nat.factorial_dvd_factorial hj)) (Nat.factorial_pos _)
    have hle := Nat.le_of_dvd hpos (hb j hj)
    rw [I, sum_insert hjout, sum_insert hjout, recP]
    constructor
    · have hwide := ih.1
      omega
    intro n lo hi
    obtain ⟨a, ha, hl, hu⟩ := next_digit hle ih.1 lo (j + 1) (by omega) hi
    obtain ⟨x, hx, he⟩ := ih.2 (n-a) (by omega) (by omega)
    refine ⟨fun i => if i = j then a else x i, ?_, ?_⟩
    · intro i hi'
      rcases mem_insert.mp hi' with rfl|hin
      · simp only [if_true]
        have e := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
        rcases ha with rfl|⟨t,ht,htj,rfl⟩
        · exact ⟨dvd_refl _, (hb _ hj).trans (dvd_of_mul_right_eq _ e)⟩
        · refine ⟨(hb _ hj).trans (dvd_mul_left _ _), ?_⟩
          rw [Nat.mul_comm t]
          exact (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial ht htj)).trans e.dvd
      · simp only [if_neg (show i ≠ j from fun h => hjout (h ▸ hin))]
        exact hx i hin
    · rw [sum_insert hjout, if_pos rfl]
      have q : ∑ i ∈ Ico (j+1) k, (if i = j then a else x i) = ∑ i ∈ Ico (j+1) k, x i := by
        apply sum_congr rfl
        intro i hi'
        exact if_neg (show i ≠ j from fun h => hjout (h ▸ hi'))
      rw [q, he]
      omega


/-- Prime p is assigned to digit j = p-1. Thus this digit's place value
already contains the entire p-part. The digit can be varied freely from
1 through j times that value without losing its LCM contribution. -/
theorem factorial_band (k n : ℕ)
    (lo : k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n)
    (hi : n ≤ ∑ i ∈ range k, k.factorial / i.factorial) : sumWithLcm k n := by
  let primes := k.factorial.primeFactors
  let b := fun i : ℕ => if i + 2 ∈ primes then (i + 2) ^ k.factorial.factorization (i + 2) else 1
  have hb (i : ℕ) (hi : i < k) : b i ∣ k.factorial / (i + 1).factorial := by
    dsimp only [b]
    split
    next h =>
      have pp := Nat.prime_of_mem_primeFactors h
      have cp := pp.coprime_iff_not_dvd.mpr
        (show ¬(i+2) ∣ (i+1).factorial from fun e => by have := pp.dvd_factorial.mp e; omega)
      apply (cp.pow_left _).dvd_of_dvd_mul_right
      rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]
      exact Nat.ordProj_dvd _ _
    next => exact one_dvd _
  have cost : ∑ i ∈ range k, b i = k + ∑ p ∈ primes, (p ^ k.factorial.factorization p - 1) := by
    have splitb (i : ℕ) : b i = 1 + (if i + 2 ∈ primes then
        (i+2) ^ k.factorial.factorization (i+2) - 1 else 0) := by
      dsimp only [b]
      split
      · have : 0 < (i+2) ^ k.factorial.factorization (i+2) := pow_pos (by omega) _
        omega
      · rfl
    simp_rw [splitb]
    rw [sum_add_distrib, ← sum_filter, sum_const, card_range, smul_eq_mul, mul_one]
    congr 1
    refine sum_bij' (fun i _ => i + 2) (fun p _ => p - 2) ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => (mem_filter.mp h).2
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have := pp.two_le
      have := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show p - 2 + 2 = p by omega]⟩
    · intro i _; omega
    · intro p hp; have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    · intro i _; rfl
  have band := digit_interval k b hb 0 (Nat.zero_le k)
  rw [Nat.Ico_zero_eq_range, cost] at band
  obtain ⟨x, hx, he⟩ := band.2 n lo hi
  let f := fun i : Fin k => x i
  have hdiv (i : Fin k) : f i ∣ k.factorial := (hx _ (mem_range.mpr i.isLt)).2
  have hpos (i : Fin k) := Nat.pos_of_dvd_of_pos (hdiv i) k.factorial_pos
  refine ⟨1, by decide, f, hpos, (Fin.sum_univ_eq_sum_range x k).trans he, ?_⟩
  rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
  refine Nat.dvd_antisymm (lcm_dvd fun i _ => hdiv i) ?_
  have hnz : univ.lcm f ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hpos i).ne')
  apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
  intro p
  by_cases hp : p ∈ primes
  · have pp := Nat.prime_of_mem_primeFactors hp
    have := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    have := pp.two_le
    let i : Fin k := ⟨p - 2, by omega⟩
    apply (pp.pow_dvd_iff_le_factorization hnz).mp
    have e : b i = p ^ k.factorial.factorization p := by
      dsimp only [b]
      rw [show i.val + 2 = p by dsimp [i]; omega, if_pos hp]
    rw [← e]
    exact (hx _ (mem_range.mpr i.isLt)).1.trans (dvd_lcm (f := f) (mem_univ i))
  · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

end FactorialBand

theorem OMA.solution : OMA.R_mo_507228_R1_H1_R3.H1 :=
  FactorialBand.factorial_band
