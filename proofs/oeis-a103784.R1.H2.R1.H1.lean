import OMAReductions.R_oeis_a103784_R1_H2_R1
import Mathlib

open OMA.S_oeis_a103784

theorem OMA.solution : OMA.R_oeis_a103784_R1_H2_R1.H1 := by
  intro k n hk hn1
  have hpk_gt3 : 3 < pr k := by
    have h1 : Nat.nth Nat.Prime 1 = 3 := by
      have hc : Nat.count Nat.Prime 3 = 1 := by decide
      rw [← hc]; exact Nat.nth_count Nat.prime_three
    unfold pr
    rw [← h1]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have h2_mem : 2 ∈ (Finset.range (pr k + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h3_mem : 3 ∈ (Finset.range (pr k + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
  have h2_dvd : 2 ∣ primorial (pr k) := Finset.dvd_prod_of_mem _ h2_mem
  have h3_dvd : 3 ∣ primorial (pr k) := Finset.dvd_prod_of_mem _ h3_mem
  have h6_dvd : 6 ∣ primorial (pr k) * n :=
    dvd_mul_of_dvd_left ((Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2_dvd h3_dvd)) n
  have hprim_pos : 0 < primorial (pr k) :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hmul_ge6 : 6 ≤ primorial (pr k) * n := by
    obtain ⟨c, hc⟩ := h6_dvd
    have hc_pos : 1 ≤ c := by
      rcases eq_or_ne c 0 with rfl | hne
      · have : 0 < primorial (pr k) * n := Nat.mul_pos hprim_pos (by omega)
        omega
      · omega
    omega
  refine ⟨by obtain ⟨c, hc⟩ := h6_dvd; omega, ?_⟩
  intro hsieve
  set P := primorial (pr k) * n - 1
  by_contra hnp
  set q := P.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [P]; omega)
  have hqd : q ∣ P := Nat.minFac_dvd P
  have hqsq : q ^ 2 ≤ P := Nat.minFac_sq_le_self (by dsimp [P]; omega) hnp
  by_cases hq_le : q ≤ pr k
  · have hq_mem : q ∈ (Finset.range (pr k + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hq_prim : q ∣ primorial (pr k) * n :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hq_mem) n
    have hadd : P + 1 = primorial (pr k) * n := Nat.sub_add_cancel (by omega)
    exact hq.not_dvd_one ((Nat.dvd_add_right hqd).mp (by rwa [hadd]))
  · exact hsieve q hq (by omega) hqsq hqd
