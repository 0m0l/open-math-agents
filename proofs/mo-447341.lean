import OMAStatements.S_mo_447341
import Mathlib

open OMA.S_mo_447341

private lemma symChar_succ_left {R : Type} [CommRing R] (m : ℕ) (α β : R) :
    α * symChar m α β + β ^ (m + 1) = symChar (m + 1) α β := by
  dsimp only [symChar]
  symm
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
  ring

private lemma symChar_succ_right {R : Type} [CommRing R] (m : ℕ) (α β : R) :
    α ^ (m + 1) + β * symChar m α β = symChar (m + 1) α β := by
  dsimp only [symChar]
  symm
  rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show m + 1 - (j + 1) = m - j by omega, pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_447341.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ m hm α β
    have hsplit : symChar m α β = α ^ m + β * symChar (m - 1) α β := by
      have := symChar_succ_right (m - 1) α β
      rw [show m - 1 + 1 = m by omega] at this
      exact this.symm
    have hleft : α * symChar m α β = symChar (m + 1) α β - β ^ (m + 1) := by
      linear_combination symChar_succ_left m α β
    have hright : β * symChar m α β = α * β * symChar (m - 1) α β + β ^ (m + 1) := by
      have h1 : β * symChar m α β = β * α ^ m + β ^ 2 * symChar (m - 1) α β := by
        rw [hsplit]; ring
      have h2 : α * symChar (m - 1) α β + β ^ m = symChar m α β := by
        have := symChar_succ_left (m - 1) α β
        rwa [show m - 1 + 1 = m by omega] at this
      linear_combination -β * h2
    linear_combination hleft + hright
  · intro R _ m α β
    have h1 := symChar_succ_left m α β
    have h2 := symChar_succ_right m α β
    linear_combination h1 - h2
  · intro R _ α β T a q
    dsimp only [a, q]; ring
  · intro m
    have hsum : ∑ j ∈ Finset.range (m + 1), (2 * (j : ℤ)) = (m + 1 : ℤ) * (m : ℤ) := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum]
    push_cast; ring
