import OMAStatements.S_mo_143399
import Mathlib.Tactic

/-!
# Proof for MO 143399

Exhibits an explicit `K`-algebra isomorphism `QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K`
when `2 ≠ 0`, `a ≠ 0`, `b ≠ 0`, and `α ^ 2 = a * t ^ 2 + b`, sending `i ↦ !![0, a; 1, 0]`
and `j ↦ !![α, -a * t; t, -α]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hα
  have hb_eq : b = α ^ 2 - a * t ^ 2 := by linear_combination -hα
  refine ⟨{
    toFun := fun q =>
      !![q.re + α * q.imJ + a * t * q.imK, a * (q.imI - t * q.imJ - α * q.imK);
         q.imI + t * q.imJ + α * q.imK, q.re - α * q.imJ - a * t * q.imK]
    invFun := fun M =>
      let m₀₀ := M 0 0
      let m₀₁ := M 0 1
      let m₁₀ := M 1 0
      let m₁₁ := M 1 1
      let u := (a * m₁₀ - m₀₁) / (2 * a)
      let v := (m₀₀ - m₁₁) / 2
      ⟨(m₀₀ + m₁₁) / 2, (m₀₁ + a * m₁₀) / (2 * a), (α * v - a * t * u) / b, (α * u - t * v) / b⟩
    left_inv := fun ⟨x₀, x₁, x₂, x₃⟩ => by
      ext
      · dsimp; field_simp; ring
      · dsimp; field_simp; ring
      · dsimp; field_simp; rw [hb_eq]; ring
      · dsimp; field_simp; rw [hb_eq]; ring
    right_inv := fun M => by
      ext i j
      fin_cases i <;> fin_cases j <;> (dsimp; field_simp; rw [hb_eq]; ring)
    map_mul' := fun p q => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb_eq] <;> ring
    map_add' := fun p q => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' := fun r => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
  }⟩
