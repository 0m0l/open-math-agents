import OMAReductions.R_oeis_a376478_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376478_R1.H1 := by
  intro k hk hev h
  obtain ⟨m, hm⟩ := hev
  have hk2 : k = 2 * m := by omega
  by_contra hne
  have hm1 : 2 ≤ m := by omega
  have hsub : ({1, m, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨2, by omega⟩, by omega⟩
    · exact ⟨dvd_rfl, by omega⟩
  have hsum := Finset.sum_le_sum_of_subset (f := fun x => x) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsum
  rw [ArithmeticFunction.sigma_one_apply] at h
  omega
