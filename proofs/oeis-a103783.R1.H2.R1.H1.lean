import OMAReductions.R_oeis_a103783_R1_H2_R1
import Mathlib

open OMA.S_oeis_a103783

theorem OMA.solution : OMA.R_oeis_a103783_R1_H2_R1.H1 := by
  intro k n hk hn1 hsieve
  have hpk_gt2 : 2 < pr k := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := by
      have hc : Nat.count Nat.Prime 2 = 0 := by decide
      rw [← hc]; exact Nat.nth_count Nat.prime_two
    unfold pr
    rw [← h0]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have hpk_prime : (pr k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k - 1)
  have hpk_odd : Odd (pr k) := hpk_prime.odd_of_ne_two (by omega)
  have hprim_ge6 : 6 ≤ primorial (pr k) := by
    have h2 : 2 ∈ (Finset.range (pr k + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have hpk_mem : pr k ∈ (Finset.range (pr k + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpk_prime⟩
    have hsub : ({2, pr k} : Finset ℕ) ⊆ (Finset.range (pr k + 1)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_ge : (∏ x ∈ ({2, pr k} : Finset ℕ), x) ≤ primorial (pr k) := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun x hx _ => (Finset.mem_filter.mp hx).2.pos)
    rw [Finset.prod_pair (by omega)] at hprod_ge
    omega
  have hmul_ge6 : 6 ≤ primorial (pr k) * n := le_trans hprim_ge6 (le_mul_of_one_le_right (by omega) hn1)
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
  · have hq_ne_succ : q ≠ pr k + 1 := by
      intro heq
      obtain ⟨m, hm⟩ := hpk_odd
      have h2q : 2 ∣ q := ⟨m + 1, by omega⟩
      have hq2 := (hq.eq_one_or_self_of_dvd 2 h2q).resolve_left (by decide)
      omega
    exact hsieve q hq (by omega) hqsq hqd
