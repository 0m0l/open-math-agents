import OMAStatements.S_mo_160154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160154.main := by
  intro n hn R _ _
  refine ⟨fun f => ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j => Matrix.single i j 1
  have hEE : ∀ i j k, E i j * E j k = E i k := by
    intro i j k; simp [E]
  -- f (E i i) = f (E 0 0) for every i, by commutativity
  have hdiag : ∀ i, f (E i i) = f (E i0 i0) := by
    intro i
    rw [← hEE i i0 i, ← hEE i0 i i0, map_mul, map_mul, mul_comm]
  have hzero : f (E i0 i0) * f (E i1 i1) = 0 := by
    rw [← map_mul]
    have : E i0 i0 * E i1 i1 = 0 := by
      exact Matrix.single_mul_single_of_ne (1 : ℂ) i0 i0 i1 h01 1
    rw [this, map_zero]
  have he : f (E i0 i0) = 0 := by
    have hid : f (E i0 i0) * f (E i0 i0) = f (E i0 i0) := by rw [← map_mul, hEE]
    have h := hzero
    rw [hdiag i1, hid] at h
    exact h
  have h1 : f 1 = 0 := by
    rw [← Matrix.sum_single_one, map_sum]
    exact Finset.sum_eq_zero fun i _ => (hdiag i).trans he
  exact one_ne_zero ((map_one f).symm.trans h1)
