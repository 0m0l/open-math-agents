import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1
import Mathlib

-- Step Erdos1053.erdos_1053.variants.guy.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1053.erdos_1053.variants.guy.R1.H3.R1

/-!
# Erdos1053.erdos_1053.variants.guy.R1.H3.R1.H1

Bridge: an odd square `n = m * m` with `σ(n) = k n` has `m < M`, so `n < M * M`; the set is finite.
-/

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R1.H1 := by
  intro h k hk hodd
  obtain ⟨M, hM⟩ := h k hk hodd
  apply (Set.finite_lt_nat (M * M)).subset
  rintro n ⟨⟨-, hσ⟩, hn, ⟨m, rfl⟩⟩
  show m * m < M * M
  by_contra hge
  push_neg at hge
  have hm : M ≤ m := Nat.mul_self_le_mul_self_iff.mp hge
  have hmodd : Odd m := (Nat.odd_mul.mp hn).1
  apply hM m hm hmodd
  simp only [Function.iterate_one] at hσ
  rw [sq]
  exact hσ
