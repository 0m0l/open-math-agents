import OMAReductions.R_mo_361770_R1

-- MO 361770, reduction R1.H1: finite coordinate algebras embed in the
-- corresponding full matrix algebras, which are nuclear.
-- Proof copied verbatim from the reduction file (finiteCoordinateCase).
-- Credit: @jeonbik

open OMA.S_mo_361770 (Mat IsCCP IsNuclear IsExact)

theorem OMA.solution : OMA.R_mo_361770_R1.H1 := by
  intro n
  have hid : IsCCP (ContinuousLinearMap.id ℂ (Mat n)) := by
    refine ⟨ContinuousLinearMap.norm_id_le, ?_⟩
    intro m Y
    refine ⟨Y, ?_⟩
    apply Matrix.ext
    intro i j
    rfl
  constructor
  · intro F ε hε
    refine ⟨n, ContinuousLinearMap.id ℂ (Mat n), ContinuousLinearMap.id ℂ (Mat n),
      hid, hid, ?_⟩
    intro a ha
    simpa only [ContinuousLinearMap.id_apply, id_eq, sub_self, norm_zero] using hε
  · let d : (Fin n → ℂ) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      ⟨Matrix.diagonalAlgHom ℂ, fun a => by
        change Matrix.diagonal (star a) = (Matrix.diagonal a).conjTranspose
        exact (Matrix.diagonal_conjTranspose a).symm⟩
    let e : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Mat n := Matrix.toEuclideanCLM
    refine ⟨e.toStarAlgHom.comp d, ?_⟩
    intro a b hab
    apply Matrix.diagonal_injective
    apply e.injective
    exact hab
