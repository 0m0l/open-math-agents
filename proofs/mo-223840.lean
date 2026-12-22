import OMAStatements.S_mo_223840
import Mathlib

open OMA.S_mo_223840

theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  have hM : ∀ k row col, M k row col = N k col row := fun _ _ _ => rfl
  ext row col
  have hmul : (M i * M j) row col = ∑ k, N i k row * N j col k := by
    simp [Matrix.mul_apply, hM]
  let evalEntry : Matrix (Fin n) (Fin n) ℤ →+ ℤ :=
    { toFun := fun A => A row col
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  have hsum : (∑ k, N i j k • M k) row col = ∑ k, (N i j k • M k) row col :=
    map_sum evalEntry (fun k => N i j k • M k) Finset.univ
  have hsmul : ∀ k, (N i j k • M k) row col = N i j k * N k col row := by
    intro k
    simp [hM]
  calc
    (M i * M j) row col = ∑ k, N i k row * N j col k := hmul
    _ = ∑ k, N j col k * N i k row :=
      Finset.sum_congr rfl fun k _ => mul_comm (N i k row) (N j col k)
    _ = ∑ k, N i j k * N k col row := (ha i j col row).symm
    _ = ∑ k, (N i j k • M k) row col :=
      Finset.sum_congr rfl fun k _ => (hsmul k).symm
    _ = (∑ k, N i j k • M k) row col := hsum.symm
