import OMAStatements.S_mo_461278

open OMA.S_mo_461278

theorem OMA.solution : type_of% @OMA.S_mo_461278.main := by
  intro m u v h a b c d
  have hn : ∃ i j, u i * v j - v i * u j ≠ 0 := by
    by_contra! H
    have hu : u = 0 := by
      funext i
      have he : v i • u + (-u i) • v = 0 := by
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -(H i j)
      have hz := h.eq_zero_of_pair he
      simpa using hz.2
    have hu' : u ≠ 0 := by
      simpa using h.ne_zero (0 : Fin 2)
    exact hu' hu
  have he (i j : Fin m) :
      wedge (a • u + b • v) (c • u + d • v) i j =
        (a * d - b * c) * (u i * v j - v i * u j) := by
    simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro H
    obtain ⟨i, j, hij⟩ := hn
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M i j) H
    change wedge (a • u + b • v) (c • u + d • v) i j = wedge u v i j at hh
    rw [he] at hh
    simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply] at hh
    exact mul_right_cancel₀ hij (hh.trans (one_mul _).symm)
  · intro H
    ext i j
    rw [he, H, one_mul]
    simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply]
