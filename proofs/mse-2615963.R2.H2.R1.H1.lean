import OMAReductions.R_mse_2615963_R2_H2_R1
import Mathlib

namespace Mse2615963A2

/-- For a prime divisor `p` of a composite `n` satisfying the congruence alternative,
`n / p ≥ p (p - 1) + 1` and `p` does not divide `n / p`. -/
theorem key_a2 (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hn : 1 < n) (hnp : n ≠ p)
    (h : (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1) :
    (p:ℤ)*((p:ℤ)-1) + 1 ≤ ((n/p:ℕ):ℤ) ∧ ¬ p ∣ n / p := by
  obtain ⟨m, rfl⟩ := hpn
  have hp2 := hp.two_le
  have hm : p * m / p = m := Nat.mul_div_cancel_left m (by omega)
  rw [hm] at h ⊢
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hn
  have hm1 : m ≠ 1 := by
    rintro rfl
    simp at hnp
  have hm2 : 2 ≤ m := by omega
  have hp2' : (2:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp2
  have hm2' : (2:ℤ) ≤ (m:ℤ) := by exact_mod_cast hm2
  rcases h with h | h
  · have hle := Int.le_of_dvd (by linarith) h
    refine ⟨by nlinarith, fun hd => ?_⟩
    have h1 : (p:ℤ) ∣ (m:ℤ) - 1 := (dvd_mul_right (p:ℤ) _).trans h
    have h2 : (p:ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h3 : (p:ℤ) ∣ (m:ℤ) - ((m:ℤ) - 1) := dvd_sub h2 h1
    have h4 : (m:ℤ) - ((m:ℤ) - 1) = 1 := by ring
    rw [h4] at h3
    have := Int.le_of_dvd one_pos h3
    linarith
  · have hle := Int.le_of_dvd (by linarith) h
    refine ⟨by nlinarith, fun hd => ?_⟩
    have h1 : (p:ℤ) ∣ (m:ℤ) + 1 := (dvd_mul_right (p:ℤ) _).trans h
    have h2 : (p:ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h3 : (p:ℤ) ∣ ((m:ℤ) + 1) - (m:ℤ) := dvd_sub h1 h2
    have h4 : ((m:ℤ) + 1) - (m:ℤ) = 1 := by ring
    rw [h4] at h3
    have := Int.le_of_dvd one_pos h3
    linarith

end Mse2615963A2

theorem OMA.solution : OMA.R_mse_2615963_R2_H2_R1.H1 := by
  intro n hn _hodd hnp hcard _hex hyp
  exfalso
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact ⟨q, (Nat.mem_primeFactors_of_ne_zero hn0).mpr hq⟩
  obtain ⟨r, hrmem, hrmax⟩ : ∃ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q ≤ r :=
    ⟨_, Finset.max'_mem _ hne, fun q hq => Finset.le_max' _ q hq⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrmem
  have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors hrmem
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq' : q.Prime := by first | exact hq | exact Nat.prime_iff.mpr hq
    have hqn : q ∣ n := (dvd_mul_right q q).trans hqq
    have hnq : n ≠ q := fun h => hnp (by rw [h]; exact hq')
    exact (Mse2615963A2.key_a2 n q hq' hqn hn hnq (hyp q hq' hqn)).2
      (Nat.dvd_div_of_mul_dvd hqq)
  have hnr : n ≠ r := fun h => hnp (by rw [h]; exact hrp)
  obtain ⟨hbound, hndvd⟩ := Mse2615963A2.key_a2 n r hrp hrn hn hnr (hyp r hrp hrn)
  have hmn : n / r ∣ n := Nat.div_dvd_of_dvd hrn
  have hsqm : Squarefree (n / r) := Squarefree.squarefree_of_dvd hmn hsq
  have hprod : ∏ p ∈ (n / r).primeFactors, p = n / r :=
    Nat.prod_primeFactors_of_squarefree hsqm
  have hsub : (n / r).primeFactors ⊆ n.primeFactors.erase r := by
    intro q hq
    have hq' := Nat.primeFactors_mono hmn hn0 hq
    refine Finset.mem_erase.mpr ⟨?_, hq'⟩
    rintro rfl
    exact hndvd (Nat.dvd_of_mem_primeFactors hq)
  have hcard2 : (n / r).primeFactors.card ≤ 2 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hrmem] at h1
    omega
  have hr2 := hrp.two_le
  have hle : ∀ q ∈ (n / r).primeFactors, q ≤ r - 1 := by
    intro q hq
    have h1 := Finset.mem_erase.mp (hsub hq)
    have h2 := hrmax q h1.2
    omega
  have hmle : n / r ≤ (r - 1) ^ 2 := by
    calc n / r = ∏ p ∈ (n / r).primeFactors, p := hprod.symm
      _ ≤ (r - 1) ^ (n / r).primeFactors.card := Finset.prod_le_pow_card _ _ _ hle
      _ ≤ (r - 1) ^ 2 := Nat.pow_le_pow_right (by omega) hcard2
  have hcast : (((n / r : ℕ)) : ℤ) ≤ (((r - 1 : ℕ)) : ℤ) ^ 2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr hmle
  have hc : (((r - 1 : ℕ)) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hc] at hcast
  have hr2' : (2:ℤ) ≤ (r:ℤ) := by exact_mod_cast hr2
  nlinarith
