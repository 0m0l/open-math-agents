import OMAStatements.S_mo_86096
import Mathlib

open OMA.S_mo_86096 in
theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hadd hx hex
  obtain ⟨x, hx⟩ := hx
  obtain ⟨χ', h1, h2⟩ := hex
  have h0 : χ 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  set b : ℤ := (x.val : ℤ) with hb
  have hNz : ((N : ℤ) : ZMod N) = 0 := by simp
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
  let α : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, (N : ℤ)]
  let γ : Matrix (Fin 2) (Fin 2) ℤ := !![1, (N : ℤ) * b; 0, 1]
  let δ : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, 1]
  have hα : α ∈ Delta N := by
    refine ⟨?_, ?_, ?_⟩
    · simp [α, Matrix.det_fin_two_of]; omega
    · simp [α]
    · simp [α]
  have hγ : γ ∈ Gamma1 N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [γ, Matrix.det_fin_two_of]
  have hδ : δ ∈ Gamma1 N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [δ, Matrix.det_fin_two_of]
  have hmul : α * γ = δ * α := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α, γ, δ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have e1 := h1 δ hδ
  have e2 := h2 α hα γ hγ δ hδ hmul
  have hg : ((γ 0 1 : ℤ) : ZMod N) = 0 := by
    simp [γ]
  have hd : ((δ 0 1 : ℤ) : ZMod N) = x := by
    haveI : NeZero N := ⟨by omega⟩
    simp only [δ, b, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_natCast]
    first | exact ZMod.natCast_zmod_val x | simp
  rw [hg, h0] at e2
  rw [hd, e2] at e1
  exact hx e1.symm
