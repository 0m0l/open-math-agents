import OMAStatements.S_mo_36998

open OMA.S_mo_36998

namespace OMA.P_mo_36998

lemma key {d : ℕ} (L : ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (c : ℂ) : L c = c • L 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

end OMA.P_mo_36998

open scoped ComplexOrder Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_36998.main := by
  intro d T S
  constructor
  · intro h
    have h1 := h 1 1 Matrix.PosSemidef.one
    have h2 := h1.submatrix (fun a : Fin d => ((0 : Fin 1), a))
    convert h2 using 1
    ext a b
    show _ = (T - S) ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) a b
    simp
  · intro hP n M hM
    have hk := Matrix.PosSemidef.kronecker hM hP
    have heq : (fun (i j : Fin n × Fin d) => (T - S) (M i.1 j.1) i.2 j.2) =
        M ⊗ₖ ((T - S) 1) := by
      funext i j
      rw [OMA.P_mo_36998.key (T - S) (M i.1 j.1)]
      simp [Matrix.kroneckerMap_apply]
    rw [heq]
    exact hk
