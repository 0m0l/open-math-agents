import OMAReductions.R_mse_2615963_R3_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reciprocal-sum bound for the odd Giuga-Carmichael core.

If `p ∣ n / p - 1` at every prime factor `p` of a squarefree `n`, then
`n` divides `∑ p, n / p - 1`, so `∑ p, 1 / p > 1`.
For odd `n` with `3 ∣ n` this needs at least 9 prime factors
(`1/3 + 1/5 + ... + 1/23 < 1`); for odd `n` with `¬ 3 ∣ n` it needs
at least 27 prime factors (`1/5 + 1/7 + ... + 1/107 < 1`).

`H1`: the case `3 ∣ n` with at least 9 prime factors.
`H2`: the case `¬ 3 ∣ n` with at least 27 prime factors.
-/

namespace OMA.R_mse_2615963_R3_H2_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 3 ∈ n.primeFactors →
    9 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      (p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 3 ∉ n.primeFactors →
    27 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      (p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) →
    False

/-- Generic bound: a set of primes, all at least `q j`, where `q` lists consecutive primes. -/
theorem sum_le (q : ℕ → ℕ) (L : ℕ) (hpos : ∀ j, j < L → 0 < q j)
    (hgap : ∀ j, j + 1 < L → ∀ p, p.Prime → q j < p → q (j + 1) ≤ p) :
    ∀ c j, j + c ≤ L → ∀ P : Finset ℕ, P.card = c → (∀ p ∈ P, p.Prime ∧ q j ≤ p) →
      ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ i ∈ range c, (1 : ℚ) / q (j + i) := by
  intro c
  induction c with
  | zero =>
    intro j _ P hP _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ c ih =>
    intro j hjc P hP hmem
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    have hmP : P.min' hne ∈ P := Finset.min'_mem P hne
    rw [← Finset.insert_erase hmP, Finset.sum_insert (Finset.notMem_erase _ P),
      Finset.sum_range_succ']
    have h1 : (1 : ℚ) / (P.min' hne : ℕ) ≤ 1 / (q (j + 0) : ℕ) := by
      have hle := (hmem _ hmP).2
      have hq0 : 0 < q j := hpos j (by omega)
      rw [add_zero]
      exact one_div_le_one_div_of_le (by exact_mod_cast hq0) (by exact_mod_cast hle)
    have hcard : (P.erase (P.min' hne)).card = c := by
      rw [Finset.card_erase_of_mem hmP, hP]; simp
    have h2 := ih (j + 1) (by omega) (P.erase (P.min' hne)) hcard (by
      intro p hp
      have hpP : p ∈ P := Finset.mem_of_mem_erase hp
      refine ⟨(hmem p hpP).1, ?_⟩
      have hpm : P.min' hne < p :=
        lt_of_le_of_ne (Finset.min'_le P p hpP) (Finset.ne_of_mem_erase hp).symm
      have hcpos : 0 < c := by
        have := Finset.card_pos.mpr ⟨p, hp⟩
        omega
      exact hgap j (by omega) p (hmem p hpP).1 (lt_of_le_of_lt (hmem _ hmP).2 hpm))
    have h3 : ∑ i ∈ range c, (1 : ℚ) / q (j + 1 + i) =
        ∑ i ∈ range c, (1 : ℚ) / q (j + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by omega]
    rw [h3] at h2
    linarith

theorem q3_gap : ∀ j, j + 1 < 8 → ∀ p, p.Prime → (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) j < p → (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) (j + 1) ≤ p := by
  intro j hj p hp hlt
  by_contra hc
  rw [not_le] at hc
  have hj' : j < 7 := by omega
  interval_cases j <;> simp only [List.getD_cons_succ, List.getD_cons_zero] at hlt hc <;>
    interval_cases p <;> norm_num at hp

theorem q5_gap : ∀ j, j + 1 < 26 → ∀ p, p.Prime → (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) j < p → (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) (j + 1) ≤ p := by
  intro j hj p hp hlt
  by_contra hc
  rw [not_le] at hc
  have hj' : j < 25 := by omega
  interval_cases j <;> simp only [List.getD_cons_succ, List.getD_cons_zero] at hlt hc <;>
    interval_cases p <;> norm_num at hp

theorem q3_pos : ∀ j, j < 8 → 0 < (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) j := by
  intro j hj
  interval_cases j <;> simp

theorem q5_pos : ∀ j, j < 26 → 0 < (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) j := by
  intro j hj
  interval_cases j <;> simp

theorem q3_total : ∑ i ∈ range 8, (1 : ℚ) / (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) (0 + i) < 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_succ, List.getD_cons_zero]
  norm_num

theorem q5_total : ∑ i ∈ range 26, (1 : ℚ) / (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) (0 + i) < 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_cons_succ, List.getD_cons_zero]
  norm_num

theorem bound_mono (q : ℕ → ℕ) {c L : ℕ} (hc : c ≤ L) :
    ∑ i ∈ range c, (1 : ℚ) / q (0 + i) ≤ ∑ i ∈ range L, (1 : ℚ) / q (0 + i) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hc)
    (fun _ _ _ => by positivity)

/-- Giuga: the reciprocal sum of the prime factors exceeds `1`. -/
theorem giuga_sum {n : ℕ} (hn : 1 < n) (hsq : Squarefree n)
    (hcard : 2 ≤ n.primeFactors.card)
    (hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    1 < ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
  set P := n.primeFactors with hPdef
  have hprod : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hdivpos : ∀ p ∈ P, 1 ≤ n / p := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact (Nat.one_le_div_iff (by omega)).mpr (Nat.le_of_dvd (by omega) hpd)
  set S := ∑ p ∈ P, n / p with hS
  have hSge : P.card ≤ S := by
    have := Finset.card_nsmul_le_sum P (fun p => n / p) 1 hdivpos
    simpa using this
  have hpS : ∀ p ∈ P, p ∣ S - 1 := by
    intro p hp
    have hsplit : S = n / p + ∑ r ∈ P.erase p, n / r := by
      rw [hS, ← Finset.add_sum_erase P _ hp]
    have hrest : p ∣ ∑ r ∈ P.erase p, n / r := by
      apply Finset.dvd_sum
      intro r hr
      have hrP : r ∈ P := Finset.mem_of_mem_erase hr
      have hrp : r ≠ p := Finset.ne_of_mem_erase hr
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hrr : Nat.Prime r := Nat.prime_of_mem_primeFactors hrP
      have hpn : p ∣ r * (n / r) := by
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hrP)]
        exact Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.Prime.dvd_mul hpr).mp hpn with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpr hrr).mp h) (Ne.symm hrp)
      · exact h
    have h1 := hdivpos p hp
    have hg' := hg p hp
    have heq : S - 1 = (n / p - 1) + ∑ r ∈ P.erase p, n / r := by omega
    rw [heq]
    exact dvd_add hg' hrest
  have hnS : n ∣ S - 1 := by
    rw [← hprod]
    exact Finset.prod_primes_dvd (S - 1)
      (fun a ha => (Nat.prime_of_mem_primeFactors ha).prime) hpS
  have hSlt : n < S := by
    have hpos : 0 < S - 1 := by omega
    have := Nat.le_of_dvd hpos hnS
    omega
  have hSq : (S : ℚ) = (n : ℚ) * ∑ p ∈ P, (1 : ℚ) / p := by
    rw [hS, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℚ) ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    rw [Nat.cast_div hpd hp0]
    field_simp
  have hnq : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℚ) < (n : ℚ) * ∑ p ∈ P, (1 : ℚ) / p := by
    rw [← hSq]; exact_mod_cast hSlt
  by_contra hle
  rw [not_lt] at hle
  have : (n : ℚ) * ∑ p ∈ P, (1 : ℚ) / p ≤ (n : ℚ) * 1 :=
    mul_le_mul_of_nonneg_left hle hnq.le
  linarith

theorem odd_factor {n p : ℕ} (hodd : Odd n) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h2 := hpp.two_le
  by_contra hlt
  have hp2 : p = 2 := by omega
  subst hp2
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R3.H1 := by
  intro h1 h2 n hn hnp hsq hodd hcard hplus hstrong
  have hg : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
    intro p hp
    exact dvd_trans (dvd_mul_right p (p - 1)) (hstrong p hp)
  have hsum := giuga_sum hn hsq (by omega) hg
  by_cases h3 : 3 ∈ n.primeFactors
  · by_cases hc : 9 ≤ n.primeFactors.card
    · exact h1 n hn hnp hsq hodd h3 hc hplus hstrong
    · have hb := sum_le (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) 8 q3_pos q3_gap n.primeFactors.card 0 (by omega)
        n.primeFactors rfl (by
          intro p hp
          refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
          simp only [List.getD_cons_zero]
          exact odd_factor hodd hp)
      have hm := bound_mono (fun j => [3, 5, 7, 11, 13, 17, 19, 23].getD j 0) (show n.primeFactors.card ≤ 8 by omega)
      exact lt_irrefl (1 : ℚ) ((lt_of_lt_of_le hsum (hb.trans hm)).trans q3_total)
  · by_cases hc : 27 ≤ n.primeFactors.card
    · exact h2 n hn hnp hsq hodd h3 hc hplus hstrong
    · have hb := sum_le (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) 26 q5_pos q5_gap n.primeFactors.card 0 (by omega)
        n.primeFactors rfl (by
          intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          refine ⟨hpp, ?_⟩
          simp only [List.getD_cons_zero]
          have h3le := odd_factor hodd hp
          have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
          have hp4 : p ≠ 4 := by
            rintro rfl
            norm_num at hpp
          omega)
      have hm := bound_mono (fun j => [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107].getD j 0) (show n.primeFactors.card ≤ 26 by omega)
      exact lt_irrefl (1 : ℚ) ((lt_of_lt_of_le hsum (hb.trans hm)).trans q5_total)

end OMA.R_mse_2615963_R3_H2_R3_H1_R1
