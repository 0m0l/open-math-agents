import OMAStatements.S_mo_313604
import Mathlib.Analysis.Normed.Module.FiniteDimension

theorem OMA.solution : type_of% @OMA.S_mo_313604.main := by
  have movePlane : ∀ (n : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      Module.finrank ℝ P = Module.finrank ℝ Q →
      ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        Submodule.map U.toLinearMap P = Q := by
    intro n P Q h
    let e : P ≃ₗᵢ[ℝ] Q :=
      ((stdOrthonormalBasis ℝ P).reindex (finCongr h)).repr.trans
        (stdOrthonormalBasis ℝ Q).repr.symm
    let L := Q.subtypeₗᵢ.comp e.toLinearIsometry
    let U := L.extend.toLinearIsometryEquiv rfl
    have hu (x : P) : U.toLinearMap x = (e x : Q).val :=
      L.extend_apply x
    refine ⟨U, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show U.toLinearMap x = _ from hu ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hu x).trans (congrArg Subtype.val hx)⟩
  refine ⟨movePlane, ?_⟩
  intro n K hK P Q
  obtain ⟨U, hU⟩ := movePlane n P.val Q.val (P.property.trans Q.property.symm)
  exact hK U P Q hU
