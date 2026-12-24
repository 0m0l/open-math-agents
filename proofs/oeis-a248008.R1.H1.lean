import OMAReductions.R_oeis_a248008_R1
import Mathlib

-- Step oeis-a248008.R1.H1: hypothesis H1 of reduction oeis-a248008.R1
-- Credit: @lennyRug
-- H1 := ∀ n D : ℕ, n < D → Nat.Coprime D n → D ∣ sigma 1 n → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a248008_R1.H1 := by
  intro n D hnD hco hdvd
  refine ⟨D - n, by omega, ?_⟩
  have hc : Nat.Coprime (D - n) n := by
    have h : Nat.Coprime ((D - n) + n) n := by rwa [Nat.sub_add_cancel hnD.le]
    exact Nat.coprime_add_self_left.1 h
  rw [Nat.sub_add_cancel hnD.le, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Dvd.dvd.mul_left hdvd _
