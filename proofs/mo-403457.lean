import OMAStatements.S_mo_403457
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_403457

theorem so2_form (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    A 1 1 = A 0 0 ∧ A 1 0 = -A 0 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hA
  obtain ⟨h1, hd⟩ := hA
  rw [Matrix.det_fin_two] at hd
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 0) 1
  have e11 := congrFun (congrFun h1 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  have : (A 1 1 - A 0 0) ^ 2 + (A 1 0 + A 0 1) ^ 2 = 0 := by nlinarith
  have ha : (A 1 1 - A 0 0) ^ 2 = 0 := by nlinarith [sq_nonneg (A 1 1 - A 0 0), sq_nonneg (A 1 0 + A 0 1)]
  have hb : (A 1 0 + A 0 1) ^ 2 = 0 := by nlinarith [sq_nonneg (A 1 1 - A 0 0), sq_nonneg (A 1 0 + A 0 1)]
  constructor
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ha
    linarith
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb
    linarith

def Rx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
def Rz : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

theorem Rx_mem : Rx ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
  · simp [Rx, Matrix.det_fin_three]

theorem Rz_mem : Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
  · simp [Rz, Matrix.det_fin_three]

end OMA.X217w1_403457

theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  refine ⟨fun A B => ?_, ⟨⟨_, OMA.X217w1_403457.Rx_mem⟩, ⟨_, OMA.X217w1_403457.Rz_mem⟩, ?_⟩⟩
  · obtain ⟨a1, a2⟩ := OMA.X217w1_403457.so2_form A.1 A.2
    obtain ⟨b1, b2⟩ := OMA.X217w1_403457.so2_form B.1 B.2
    apply Subtype.ext
    show A.1 * B.1 = B.1 * A.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, b1, b2] <;> ring
  · intro h
    have h2 := congrArg (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ => (M : Matrix (Fin 3) (Fin 3) ℝ) 0 2) h
    simp [OMA.X217w1_403457.Rx, OMA.X217w1_403457.Rz, Matrix.mul_apply, Fin.sum_univ_three] at h2
