import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Unitary perfect numbers in four congruence classes

We use the prime divisibility argument of Carson1903's `elim_twenty` in the reduction.
Each congruence forces two distinct primes whose successors share a prime factor
greater than three, contradicting the unitary-divisor product formula.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs hk
  exfalso
  have h3sq : (3 : ℕ) ^ 2 ∣ n := ((hs 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : (2 : ℕ) ≠ 0)).trans h3sq
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hsq := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ _ by omega)
    exact hp3 ((hs p).mp ⟨hprime, hp2, hsq⟩)
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at hbalance
  set P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  set a := padicValNat 2 n
  obtain ⟨hnext, hseed, hunique, -, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) hbalance
  have seed (d : ℕ) {p : ℕ} (hp : p.Prime) (hpgt : 3 < p)
      (hm : a % (2 * d) = d) (hd : p ∣ 2 ^ d + 1) : p ∈ P := by
    have hdiv := one_add_pow_dvd_of_odd_mul (z := 2) hm
    simp only [add_comm 1] at hdiv
    exact hseed p hp (by omega) (by simpa using hpgt.ne') (hd.trans hdiv)
  obtain ⟨k, hkm, hka⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
  have ha8 : a % 16 = 8 := by
    rcases hkm with rfl | rfl | rfl | rfl <;> omega
  have h257 : 257 ∈ P := seed 8 (by norm_num) (by decide) ha8 (by decide)
  have h43 : 43 ∈ P := hnext 43 (by norm_num) (by decide) (by simp) 257 h257 (by decide)
  rcases hkm with rfl | rfl | rfl | rfl
  · have h22433 : 22433 ∈ P := seed 5608 (by norm_num) (by decide) hka (by decide +kernel)
    have h3739 : 3739 ∈ P := hnext 3739 (by norm_num) (by decide) (by simp) 22433 h22433
      (by decide)
    exact (by decide : (43 : ℕ) ≠ 3739)
      (hunique 11 (by norm_num) (by decide) (by simp) 43 h43 3739 h3739 (by decide) (by decide))
  · have h720961 : 720961 ∈ P := seed 6008 (by norm_num) (by decide) hka (by decide +kernel)
    exact (by decide : (43 : ℕ) ≠ 720961)
      (hunique 11 (by norm_num) (by decide) (by simp) 43 h43 720961 h720961
        (by decide) (by decide))
  · have h72673 : 72673 ∈ P := seed 6056 (by norm_num) (by decide) hka (by decide +kernel)
    have h29 : 29 ∈ P := hnext 29 (by norm_num) (by decide) (by simp) 72673 h72673
      (by decide)
    have h179 : 179 ∈ P := hnext 179 (by norm_num) (by decide) (by simp) 72673 h72673
      (by decide)
    exact (by decide : (29 : ℕ) ≠ 179)
      (hunique 5 (by norm_num) (by decide) (by simp) 29 h29 179 h179 (by decide) (by decide))
  · have h590593 : 590593 ∈ P := seed 6152 (by norm_num) (by decide) hka (by decide +kernel)
    have h37 : 37 ∈ P := hnext 37 (by norm_num) (by decide) (by simp) 590593 h590593
      (by decide)
    have h19 : 19 ∈ P := hnext 19 (by norm_num) (by decide) (by simp) 37 h37 (by decide)
    have h347 : 347 ∈ P := hnext 347 (by norm_num) (by decide) (by simp) 590593 h590593
      (by decide)
    have h29 : 29 ∈ P := hnext 29 (by norm_num) (by decide) (by simp) 347 h347 (by decide)
    exact (by decide : (19 : ℕ) ≠ 29)
      (hunique 5 (by norm_num) (by decide) (by simp) 19 h19 29 h29 (by decide) (by decide))
