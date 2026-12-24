import OMAReductions.R_oeis_a391938_R1_H1_R1
import Mathlib

open OMA.S_oeis_a391938

private theorem deriv_gt_of_thirty_dvd {n : ℕ} (hn : 0 < n) (h30 : 30 ∣ n) :
    n < arithDeriv n := by
  obtain ⟨m, rfl⟩ := h30
  have hm : 0 < m := by omega
  have witness (q : ℕ) (hq : q.Prime) (hd : q ∣ 30) :
      q ∈ (30 * m).primeFactors ∧ 1 ≤ (30 * m).factorization q := by
    have hd' := hd.trans (dvd_mul_right 30 m)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq, hd', hn.ne'⟩,
      (hq.dvd_iff_one_le_factorization hn.ne').mp hd'⟩
  have h2 := witness 2 Nat.prime_two (by decide)
  have h3 := witness 3 Nat.prime_three (by decide)
  have h5 := witness 5 Nat.prime_five (by decide)
  have hsub : ({2, 3, 5} : Finset ℕ) ⊆ (30 * m).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h2.1
    · exact h3.1
    · exact h5.1
  have hweights :
      (∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 * m) / p) ≤
      ∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 * m).factorization p * ((30 * m) / p) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpos : 1 ≤ (30 * m).factorization p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact h2.2
      · exact h3.2
      · exact h5.2
    simpa only [one_mul] using Nat.mul_le_mul_right ((30 * m) / p) hpos
  have hd2 : (30 * m) / 2 = 15 * m := by
    rw [show 30 * m = 2 * (15 * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hd3 : (30 * m) / 3 = 10 * m := by
    rw [show 30 * m = 3 * (10 * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hd5 : (30 * m) / 5 = 6 * m := by
    rw [show 30 * m = 5 * (6 * m) by ring, Nat.mul_div_cancel_left _ (by decide)]
  calc
    30 * m < 31 * m := by omega
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 * m) / p := by
      rw [Finset.sum_insert (by decide : 2 ∉ ({3, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)),
        Finset.sum_singleton, hd2, hd3, hd5]
      omega
    _ ≤ ∑ p ∈ ({2, 3, 5} : Finset ℕ), (30 * m).factorization p * ((30 * m) / p) := hweights
    _ ≤ arithDeriv (30 * m) := Finset.sum_le_sum_of_subset hsub

theorem OMA.solution : OMA.R_oeis_a391938_R1_H1_R1.H1 := by
  intro p hp h5 ht
  by_cases h2 : p = 2
  · subst p
    exact (not_le_of_gt (by decide +kernel : A373842 2 < 2) ht.2).elim
  by_cases h3 : p = 3
  · subst p
    exact (not_le_of_gt (by decide +kernel : A373842 3 < 3) ht.2).elim
  have hp7 : 7 ≤ p := by
    by_contra! h
    have hp2 := hp.two_le
    interval_cases p <;> first | contradiction | norm_num at hp
  have hlog : primorialLog p = primorial (p - 1) := by
    simp [primorialLog, hp.primeFactors, hp.factorization_self]
  have hle : p ≤ primorial (p - 1) := by
    have h := lt_primorial_self (show 2 < p - 1 by omega)
    omega
  have hdvd : 30 ∣ primorial (p - 1) := by
    have h := primorial_dvd_primorial (show 5 ≤ p - 1 by omega)
    rwa [show primorial 5 = 30 by decide] at h
  unfold A373842
  rw [hlog]
  exact hle.trans_lt (deriv_gt_of_thirty_dvd (primorial_pos _) hdvd)
