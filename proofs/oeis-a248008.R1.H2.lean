import OMAReductions.R_oeis_a248008_R1
import Mathlib

-- Step oeis-a248008.R1.H2: hypothesis H2 of reduction oeis-a248008.R1
-- Credit: @lennyRug
-- H2 := ∀ n p : ℕ, 1 ≤ n → p.Prime → ¬ p ∣ n → p + n ∣ (n - 1) * sigma 1 n → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a248008_R1.H2 := by
  intro n p hn hp hpn hdvd
  refine ⟨p, hp.pos, ?_⟩
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have hs : sigma 1 p = p + 1 := by
    rw [sigma_one_apply, hp.sum_divisors]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs]
  have e : (p + 1) * sigma 1 n + (n - 1) * sigma 1 n = (p + n) * sigma 1 n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : p + n ∣ (p + 1) * sigma 1 n + (n - 1) * sigma 1 n := by
    rw [e]
    exact dvd_mul_right _ _
  exact (Nat.dvd_add_iff_left hdvd).mpr h2
