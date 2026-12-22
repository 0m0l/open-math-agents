import OMAReductions.R_oeis_a103515_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a103515_R1_H2_R1.H1 := by
  intro k n hk hsieve
  set pk := Nat.nth Nat.Prime (k - 1)
  have hpk_gt2 : 2 < pk := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := by
      have hc : Nat.count Nat.Prime 2 = 0 := by decide
      rw [← hc]; exact Nat.nth_count Nat.prime_two
    rw [← h0]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have hpk_prime : pk.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k - 1)
  have hprim_ge6 : 6 ≤ primorial pk := by
    have h2 : 2 ∈ (Finset.range (pk + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have hpk_mem : pk ∈ (Finset.range (pk + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpk_prime⟩
    have hsub : ({2, pk} : Finset ℕ) ⊆ (Finset.range (pk + 1)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_ge : (∏ x ∈ ({2, pk} : Finset ℕ), x) ≤ primorial pk := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun x hx _ => (Finset.mem_filter.mp hx).2.pos)
    rw [Finset.prod_pair (by omega)] at hprod_ge
    omega
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hmul_ge6 : 6 ≤ primorial pk * 2 ^ n := le_trans hprim_ge6 (le_mul_of_one_le_right (by omega) hpow_pos)
  set P := primorial pk * 2 ^ n - 1
  have hP_ge2 : 2 ≤ P := by dsimp [P]; omega
  by_contra hnp
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by omega) hnp
  by_cases hq_le : q ≤ pk
  · have hq_mem : q ∈ (Finset.range (pk + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hq_prim : q ∣ primorial pk * 2 ^ n :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hq_mem) (2 ^ n)
    have hadd : P + 1 = primorial pk * 2 ^ n := Nat.sub_add_cancel (by omega)
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqd).mp (by rwa [hadd])
    exact hq.not_dvd_one hq1
  · exact hsieve q hq (by omega) hqsq hqd
