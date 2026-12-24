import OMAStatements.S_mo_204685

open OMA.S_mo_204685
open scoped TensorProduct

namespace OMA.P_mo_204685

abbrev A := Matrix (Fin 2) (Fin 2) ℚ
abbrev G := Multiplicative (ℤ × ℤ)

def entry (i j : Fin 2) : A →ₗ[ℤ] ℚ where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def eval : A ⊗[ℤ] A →ₗ[ℤ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℤ ℚ).compl₁₂ (entry 0 0) (entry 1 0))

theorem eval_tmul (x y : A) : eval (x ⊗ₜ[ℤ] y) = x 0 0 * y 1 0 := rfl

def u (g : G) : A :=
  Matrix.of fun i _ => if i = 0 then (g.toAdd.1 : ℚ) else (g.toAdd.2 : ℚ)

end OMA.P_mo_204685

open OMA.P_mo_204685

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  dsimp only
  simp only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul, mul_one]
  refine ⟨u, ?_, ?_⟩
  · intro s t
    ext i j
    simp only [u, Matrix.of_apply, Matrix.add_apply, show (s * t).toAdd = s.toAdd + t.toAdd from rfl]
    split <;> simp
  · intro m hm ⟨f, hf⟩
    let s : G := Multiplicative.ofAdd (1, 0)
    let t : G := Multiplicative.ofAdd (0, 1)
    have h : m • (u s ⊗ₜ[ℤ] u t) = m • (u t ⊗ₜ[ℤ] u s) := by
      rw [hf s t, hf t s, mul_comm t s]
      abel
    have hh := congrArg eval h
    simp only [map_nsmul, eval_tmul] at hh
    change m • ((1 : ℚ) * 1) = m • ((0 : ℚ) * 0) at hh
    rcases hm with rfl | rfl <;> norm_num at hh
