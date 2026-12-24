import OMAStatements.S_mo_66987
import Mathlib

open OMA.S_mo_66987

theorem OMA.solution : type_of% @OMA.S_mo_66987.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Trace of diag(α, β) on Sym^k ⊗ det^m
    intro K _ k m α β
    have hgeom : (α - β) * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j =
        α ^ (k + 1) - β ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep : ∑ j ∈ Finset.range (n + 1), α ^ (n + 1 - j) * β ^ j =
            α * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : n + 1 - j = (n - j) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hstep, mul_add]
        have h1 : (α - β) * (α * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j) =
            α * (α ^ (n + 1) - β ^ (n + 1)) := by
          calc (α - β) * (α * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j)
              = α * ((α - β) * ∑ j ∈ Finset.range (n + 1), α ^ (n - j) * β ^ j) := by ring
            _ = α * (α ^ (n + 1) - β ^ (n + 1)) := by rw [ih]
        rw [h1, Nat.sub_self, pow_zero, one_mul]; ring
    refine ⟨hgeom, ?_⟩
    rw [← Finset.mul_sum]
    calc (α - β) * ((α * β) ^ m * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j)
        = (α * β) ^ m * ((α - β) * ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j) := by ring
      _ = (α * β) ^ m * (α ^ (k + 1) - β ^ (k + 1)) := by rw [hgeom]
  · -- 2. Determinant of diag(α, β) on Sym^k ⊗ det^m
    intro K _ k m α β
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hsum_id : ∑ j ∈ Finset.range (k + 1), j = k * (k + 1) / 2 :=
      by simpa [mul_comm] using Finset.sum_range_id (k + 1)
    have hsum_rev : ∑ j ∈ Finset.range (k + 1), (k - j) = k * (k + 1) / 2 := by
      rw [← hsum_id]
      exact Finset.sum_range_reflect (fun j ↦ j) (k + 1)
    rw [hsum_rev, hsum_id, ← mul_pow, pow_add]
    ring
  · -- 3. Explicit Sym^2 matrix representation of GL_2
    intro R _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [sym2]
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [sym2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [sym2]; ring
    · rw [Matrix.trace_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp [sym2]; ring
  · -- 4. Central character z * I acts by z^(k + 2m)
    intro K _ k m z j hj
    rw [← pow_add, show k - j + j = k by omega, ← sq, ← pow_mul, ← pow_add, add_comm]
