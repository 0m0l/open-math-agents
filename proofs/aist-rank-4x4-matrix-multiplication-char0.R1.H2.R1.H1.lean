import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1

-- Proof of aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H1

namespace OMA.Proof.aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H1

open Matrix Submodule

private lemma rank_criterion
    (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I J ℚ) (T : Matrix I K ℚ) (P : Matrix K I ℚ)
    (hPT : P * T = 1) :
    A.rank = ((1 - T * P) * A).rank + Fintype.card K ↔ ∃ W : Matrix J K ℚ, A * W = T := by
  let Q : Matrix I I ℚ := 1 - T * P
  let fA : (J → ℚ) →ₗ[ℚ] (I → ℚ) := A.mulVecLin
  let fT : (K → ℚ) →ₗ[ℚ] (I → ℚ) := T.mulVecLin
  let fP : (I → ℚ) →ₗ[ℚ] (K → ℚ) := P.mulVecLin
  let fQ : (I → ℚ) →ₗ[ℚ] (I → ℚ) := Q.mulVecLin
  have hcompPT : fP.comp fT = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change P.mulVec (T.mulVec x) = x
    rw [Matrix.mulVec_mulVec, hPT, Matrix.one_mulVec]
  have hT_inj : Function.Injective fT := by
    intro x y hxy
    have hx : fP (fT x) = x := LinearMap.congr_fun hcompPT x
    have hy : fP (fT y) = y := LinearMap.congr_fun hcompPT y
    rw [← hx, ← hy, hxy]
  have hkerQ : LinearMap.ker fQ = LinearMap.range fT := by
    ext v
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv
      refine ⟨fP v, ?_⟩
      have hsub : v - fT (fP v) = 0 := by
        simpa [fQ, fT, fP, Q, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec] using hv
      exact (sub_eq_zero.mp hsub).symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      have hsub : fT w - fT (fP (fT w)) = 0 := by
        have hw : fP (fT w) = w := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcompPT w
        simp [hw]
      simpa [fQ, fT, fP, Q, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec] using hsub
  let V : Submodule ℚ (I → ℚ) := LinearMap.range fA
  let g : V →ₗ[ℚ] (I → ℚ) := fQ.comp V.subtype
  have hrange_g : LinearMap.range g = LinearMap.range (Q * A).mulVecLin := by
    ext y
    constructor
    · rintro ⟨⟨x, ⟨u, rfl⟩⟩, rfl⟩
      refine ⟨u, ?_⟩
      simp [g, fQ, fA, Matrix.mulVec_mulVec]
    · rintro ⟨u, rfl⟩
      refine ⟨⟨fA u, ⟨u, rfl⟩⟩, ?_⟩
      simp [g, fQ, fA, Matrix.mulVec_mulVec]
  have hker_g : Module.finrank ℚ (LinearMap.ker g) =
      Module.finrank ℚ (V ⊓ LinearMap.range fT : Submodule ℚ (I → ℚ)) := by
    rw [← hkerQ]
    let e : (LinearMap.ker g) ≃ₗ[ℚ] (V ⊓ LinearMap.ker fQ : Submodule ℚ (I → ℚ)) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrank_null :
      A.rank = (Q * A).rank + Module.finrank ℚ (V ⊓ LinearMap.range fT : Submodule ℚ (I → ℚ)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange_g, hker_g] at h1
    change Module.finrank ℚ (LinearMap.range (Q * A).mulVecLin) + _ = Module.finrank ℚ V at h1
    change Module.finrank ℚ (LinearMap.range fA) =
      Module.finrank ℚ (LinearMap.range (Q * A).mulVecLin) + _
    linarith
  have hdimT : Module.finrank ℚ (LinearMap.range fT) = Fintype.card K := by
    have h1 := LinearMap.finrank_range_of_inj hT_inj
    simpa [Module.finrank_pi] using h1
  have hsub_iff :
      Module.finrank ℚ (V ⊓ LinearMap.range fT : Submodule ℚ (I → ℚ)) = Fintype.card K ↔
      LinearMap.range fT ≤ V := by
    constructor
    · intro hEq
      have htop : (V ⊓ LinearMap.range fT : Submodule ℚ (I → ℚ)) = LinearMap.range fT :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (hEq.trans hdimT.symm)
      rw [← htop]
      exact inf_le_left
    · intro hle
      rw [inf_eq_right.mpr hle, hdimT]
  have hmat_iff : LinearMap.range fT ≤ V ↔ ∃ W : Matrix J K ℚ, A * W = T := by
    constructor
    · intro hle
      have hex : ∀ k : K, ∃ u : J → ℚ, A.mulVec u = T.mulVec (Pi.single k 1) := by
        intro k
        exact hle ⟨Pi.single k 1, rfl⟩
      choose u hu using hex
      refine ⟨Matrix.of fun j k => u k j, ?_⟩
      ext i k
      have hi := congrFun (hu k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    · rintro ⟨W, rfl⟩
      rintro _ ⟨w, rfl⟩
      refine ⟨W.mulVec w, ?_⟩
      simp [fA, fT, Matrix.mulVec_mulVec]
  rw [show ((1 - T * P) * A) = Q * A from rfl, hrank_null, ← hmat_iff, ← hsub_iff]
  omega

end OMA.Proof.aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1.H1 :=
  OMA.Proof.aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H1.rank_criterion
