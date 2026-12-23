import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1
import Mathlib

/-!
# Separate the first odd factorial moment

The degree-one term is a sum of prime quotients at eighteen offsets.
The classical reciprocal-prime estimate on the band from the square
root of the prefix to the prefix controls this marginal independently
of all odd moments of degrees three to seventeen.

The thresholds add up to the exact parent bound. Both are above the
respective independent Dickman predictions.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R3

open Finset
open scoped Classical BigOperators

/-- An eventual upper bound on the harmonic sum of primes above the square-root cutoff. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ N ≥ L,
    ∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (1 / (p : ℚ)) ≤
      12476649250100 / 18000000000000

/-- A cofinal bound for the odd factorial moments of degrees three through seventeen. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ N ≥ L,
    let U := (range N).filter (fun n => 18 ≤ n)
    let w := fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card
    1000000000000 *
      (∑ n ∈ U, ∑ j ∈ range 19, if 3 ≤ j ∧ j % 2 ≠ 0 then (w n).choose j else 0)
      ≤ 6525973485699400 * N

section

private theorem prime_unique {N n i p q : ℕ} (hn : 18 ≤ n) (hnN : n < N)
    (hi : i < 18) (hp : p.Prime) (hq : q.Prime)
    (hpd : p ∣ n - i) (hqd : q ∣ n - i) (hpN : N < p ^ 2) (hqN : N < q ^ 2) :
    p = q := by
  by_contra hne
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  have hpq := Nat.le_of_dvd (by omega : 0 < n - i) (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  have hlarge : N < p * q := by
    rcases le_total p q with h | h
    · exact hpN.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_left p h)
    · exact hqN.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_right q h)
  omega

open scoped Classical in
private theorem card_multiples_at_offset {N p i : ℕ} (hp : 18 < p) (hi : i < 18) :
    ((range N).filter (fun n => 18 ≤ n ∧ p ∣ n - i)).card =
      (N - 1 - i) / p := by
  classical
  let U := (range N).filter (fun n => 18 ≤ n ∧ p ∣ n - i)
  let E := Icc 1 ((N - 1 - i) / p)
  have hp0 : 0 < p := by omega
  have hb : U.card = E.card := by
    refine card_bij (fun n _ => (n - i) / p) ?_ ?_ ?_
    · intro n hn
      have ⟨hN, h18, hd⟩ := mem_filter.mp hn
      have hlt := mem_range.mp hN
      have hquot := Nat.div_mul_cancel hd
      apply mem_Icc.mpr
      constructor
      · change 1 ≤ (n - i) / p
        apply Nat.one_le_iff_ne_zero.mpr
        intro heq
        simp [heq] at hquot
        omega
      · exact (Nat.le_div_iff_mul_le hp0).mpr (by omega)
    · intro n hn m hm hnm
      obtain ⟨_, hn18, hnd⟩ := mem_filter.mp hn
      obtain ⟨_, hm18, hmd⟩ := mem_filter.mp hm
      have hne := Nat.div_mul_cancel hnd
      have hme := Nat.div_mul_cancel hmd
      rw [hnm] at hne
      omega
    · intro k hk
      obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
      have hkpm := (Nat.le_div_iff_mul_le hp0).mp hkN
      have hkp : p ≤ k * p := by
        simpa using Nat.mul_le_mul_right p hk1
      have hNpos : 0 < N := by omega
      refine ⟨k * p + i, ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega), by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact dvd_mul_left p k
      · rw [Nat.add_sub_cancel, Nat.mul_div_left _ hp0]
  simpa [U, E, Nat.card_Icc] using hb

open scoped Classical in
private theorem mark_card_as_prime_sum {N n : ℕ} (hn : 18 ≤ n) (hnN : n < N) :
    ((range 18).filter (fun i => ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card =
    ∑ i ∈ range 18,
      (((N.primesLE.filter (fun p => N < p ^ 2))).filter (fun p => p ∣ n - i)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2
  · obtain ⟨p, hp, hd, hcut⟩ := h
    have hle := Nat.le_of_dvd (by omega : 0 < n - i) hd
    have heq : (((N.primesLE.filter (fun q => N < q ^ 2))).filter (fun q => q ∣ n - i)) = {p} := by
      ext q
      simp only [mem_filter, Nat.mem_primesLE, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hq⟩, hqcut⟩, hqd⟩
        exact prime_unique hn hnN hil hq hp hqd hd hqcut hcut
      · rintro rfl
        exact ⟨⟨⟨by omega, hp⟩, hcut⟩, hd⟩
    rw [if_pos ⟨p, hp, hd, hcut⟩, heq, card_singleton]
  · rw [if_neg h]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ⟨hpr, hcut, hd⟩ : p ∈ N.primesLE ∧ N < p ^ 2 ∧ p ∣ n - i := by
      simpa only [mem_filter, and_assoc] using hp
    exact h ⟨p, (Nat.mem_primesLE.mp hpr).2, hd, hcut⟩

open scoped Classical in
/-- The sum of the marked positions over all windows below N is an exact sum of prime
quotients. Each prime only counts positive multiples, since it exceeds the window length. -/
theorem sum_marks_eq_sum_quotients {N : ℕ} (hN : 324 ≤ N) :
    ∑ n ∈ (range N).filter (fun n => 18 ≤ n),
        ((range 18).filter (fun i =>
          ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card =
      ∑ i ∈ range 18, ∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (N - 1 - i) / p := by
  classical
  let U := (range N).filter (fun n => 18 ≤ n)
  let P := N.primesLE.filter (fun p => N < p ^ 2)
  calc
    _ = ∑ n ∈ U, ∑ i ∈ range 18, (P.filter (fun p => p ∣ n - i)).card := by
      apply Finset.sum_congr rfl
      intro n hn
      have ⟨hnN, hn18⟩ := mem_filter.mp hn
      exact mark_card_as_prime_sum hn18 (mem_range.mp hnN)
    _ = ∑ i ∈ range 18, ∑ p ∈ P, (U.filter (fun n => p ∣ n - i)).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro p hp
      have hcut := (mem_filter.mp hp).2
      have hlarge : 18 < p := by
        by_contra! hle
        have hp2 := Nat.pow_le_pow_left hle 2
        norm_num at hp2
        omega
      have heq : U.filter (fun n => p ∣ n - i) =
          (range N).filter (fun n => 18 ≤ n ∧ p ∣ n - i) := by
        ext n
        simp [U, and_assoc]
      rw [heq]
      exact card_multiples_at_offset hlarge (mem_range.mp hi)


private theorem first_moment_cap {N : ℕ} (hN : 324 ≤ N)
    (hP : ∑ p ∈ N.primesLE.filter (fun p => N < p ^ 2), (1 / (p : ℚ)) ≤
      12476649250100 / 18000000000000) :
    1000000000000 * (∑ n ∈ (range N).filter (fun n => 18 ≤ n),
      ((range 18).filter (fun i => ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card) ≤
      12476649250100 * N := by
  rw [sum_marks_eq_sum_quotients hN]
  let P := N.primesLE.filter (fun p => N < p ^ 2)
  let Q := ∑ i ∈ range 18, ∑ p ∈ P, (N - 1 - i) / p
  change 1000000000000 * Q ≤ 12476649250100 * N
  have hQ : (Q : ℚ) ≤ 18 * ((N : ℚ) *
      ∑ p ∈ P, (1 / (p : ℚ))) := by
    calc
      _ = ∑ i ∈ range 18, ∑ p ∈ P, (((N - 1 - i) / p : ℕ) : ℚ) := by
        simp only [Q, Nat.cast_sum]
      _ ≤ ∑ i ∈ range 18, ∑ p ∈ P, (N : ℚ) * (1 / (p : ℚ)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : 0 < p := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
        have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
        have hd : ((N - 1 - i) / p) * p ≤ N :=
          (Nat.div_mul_le_self _ _).trans (by omega)
        have hdQ : ((((N - 1 - i) / p : ℕ) : ℚ) * (p : ℚ)) ≤ (N : ℚ) := by
          exact_mod_cast hd
        rw [mul_one_div]
        exact (le_div_iff₀ hpQ).mpr hdQ
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hscale := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg N : (0 : ℚ) ≤ (N : ℚ))
  have hresult : (1000000000000 : ℚ) * (Q : ℚ) ≤ 12476649250100 * (N : ℚ) := by
    change ∑ p ∈ P, (1 / (p : ℚ)) ≤ 12476649250100 / 18000000000000 at hP
    change (N : ℚ) * (∑ p ∈ P, (1 / (p : ℚ))) ≤
      (N : ℚ) * (12476649250100 / 18000000000000) at hscale
    have hfirst := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℚ) ≤ 1000000000000)
    refine hfirst.trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℚ) ≤ 18000000000000)
    convert hscaled using 1 <;> ring
  exact_mod_cast hresult

private theorem split_odd_sum (U : Finset ℕ) (w : ℕ → ℕ) :
    (∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then 0 else (w n).choose j) =
      (∑ n ∈ U, w n) +
      (∑ n ∈ U, ∑ j ∈ range 19, if 3 ≤ j ∧ j % 2 ≠ 0 then (w n).choose j else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have hsingle : ∑ j ∈ range 19, (if j = 1 then w n else 0) = w n := by simp
  nth_rewrite 2 [← hsingle]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := mem_range.mp hj
  interval_cases j <;> norm_num [Nat.choose_one_right]

/-- Combine the marginal and higher-order bounds at the same prefix. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1.H2 := by
  intro hP hHigh L
  obtain ⟨L₀, hP⟩ := hP
  obtain ⟨N, hN, hHigh⟩ := hHigh (max L (max L₀ 324))
  have hN₀ : L₀ ≤ N := by omega
  have h324 : 324 ≤ N := by omega
  refine ⟨N, by omega, ?_⟩
  let U := (range N).filter (fun n => 18 ≤ n)
  let w := fun n : ℕ => ((range 18).filter (fun i =>
    ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card
  change 1000000000000 *
    (∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then 0 else (w n).choose j)
      ≤ 6538450134949500 * N
  change 1000000000000 *
    (∑ n ∈ U, ∑ j ∈ range 19, if 3 ≤ j ∧ j % 2 ≠ 0 then (w n).choose j else 0)
      ≤ 6525973485699400 * N at hHigh
  have hFirst : 1000000000000 * (∑ n ∈ U, w n) ≤ 12476649250100 * N :=
    first_moment_cap h324 (hP N hN₀)
  rw [split_odd_sum, Nat.mul_add]
  omega

end

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R3
