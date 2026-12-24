import OMAStatements.S_mo_280054
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_280054

def sieg_A : Matrix (Fin 1) (Fin 2) ℤ := !![1, 1]

theorem sieg_kernel : KernelVec sieg_A ![1, -1] := by
  intro i; fin_cases i; simp [sieg_A, Fin.sum_univ_two]

theorem sieg_shortest : shortest sieg_A = 1 := by
  unfold shortest
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨![1, -1], sieg_kernel, ⟨0, by simp⟩, ?_⟩
    intro j; fin_cases j <;> simp
  · apply le_csInf ⟨1, by refine ⟨![1, -1], sieg_kernel, ⟨0, by simp⟩, fun j => by fin_cases j <;> simp⟩⟩
    rintro b ⟨v, -, ⟨j, hj⟩, hb⟩
    have h1 := hb j
    have : (1 : ℤ) ≤ |v j| := Int.one_le_abs hj
    omega

theorem sieg_min1 : successiveMin sieg_A 1 = 1 := by
  unfold successiveMin
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨!![1, -1], ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, by simp⟩, ?_, ?_⟩
    · intro r; fin_cases r; exact sieg_kernel
    · intro r j; fin_cases r; fin_cases j <;> simp
  · apply le_csInf
    · refine ⟨1, !![1, -1], ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, by simp⟩, ?_, ?_⟩
      · intro r; fin_cases r; exact sieg_kernel
      · intro r j; fin_cases r; fin_cases j <;> simp
    rintro b ⟨V, ⟨f, -, hf⟩, -, hb⟩
    rw [Matrix.det_unique] at hf
    have h1 := hb 0 (f 0)
    have : (1 : ℤ) ≤ |V 0 (f 0)| := Int.one_le_abs (by simpa using hf)
    omega

theorem sieg_cov : covolume sieg_A 1 = Real.sqrt 2 := by
  unfold covolume
  simp only [Nat.cast_one, div_one]
  congr 1
  rw [Matrix.det_unique]
  erw [Matrix.mul_apply]; simp [sieg_A, Fin.sum_univ_two]; erw [Matrix.transpose_apply]; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280054.main) := by
  intro h
  have hp : minimaProduct sieg_A = 1 := by
    unfold minimaProduct
    simp [sieg_min1]
  have hBV : BVBound sieg_A 1 = Real.sqrt 2 := by
    unfold BVBound; rw [sieg_cov]; simp
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have := (h 1 2 (by norm_num) (by norm_num) sieg_A
    ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, by simp [sieg_A]⟩ 1 (by norm_num)
    ⟨fun f _ => by simp, fun e he => by
      have := he (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
      simp [sieg_A, Matrix.det_unique] at this
      exact_mod_cast this⟩ (9/10) (by norm_num) (by norm_num)
    ⟨1, ?_, ?_, ?_⟩).1
  · rw [hBV, sieg_shortest] at this
    push_cast at this
    nlinarith
  · rw [hp]; norm_num
  · rw [hp]; norm_num
  · rw [sieg_cov]; simp
