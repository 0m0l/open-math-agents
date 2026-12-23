import OMAStatements.S_mo_244741
import Mathlib

open OMA.S_mo_244741 in
theorem OMA.solution : type_of% @OMA.S_mo_244741.main := by
  have hc : ∀ g : SL2Z, g * (-1) = (-1) * g := by
    intro g
    ext i j
    simp
  haveI hfin : Finite (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
    Finite.of_injective
      (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) => (A : Matrix (Fin 2) (Fin 2) (ZMod 3)))
      Subtype.val_injective
  let φ : SL2Z →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))
  have h2 : φ.ker.FiniteIndex := by
    first
      | exact inferInstance
      | exact ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  have hn : (-1 : SL2Z) ∉ φ.ker := by
    intro h
    rw [MonoidHom.mem_ker] at h
    have h00 : ((φ (-1) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 := by
      rw [h]
    have h01 : ((φ (-1) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) = -1 := by
      simp [φ]
    have h02 : (((1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :
        Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) = 1 := by
      simp
    rw [h01, h02] at h00
    exact absurd h00 (by decide)
  have hm : (-1 : SL2Z) ∈ φ.ker ⊔ Subgroup.center SL2Z :=
    Subgroup.mem_sup_right (Subgroup.mem_center_iff.mpr hc)
  refine ⟨φ.ker ⊔ Subgroup.center SL2Z, φ.ker, Subgroup.finiteIndex_of_le le_sup_left, h2, ?_,
    hm, hn, ?_⟩
  · rw [Subgroup.map_sup]
    have hb : (Subgroup.center SL2Z).map (QuotientGroup.mk' (Subgroup.center SL2Z)) = ⊥ := by
      first
        | exact QuotientGroup.map_mk'_self _
        | exact (Subgroup.map_eq_bot_iff _).mpr (by rw [QuotientGroup.ker_mk'])
    rw [hb, sup_bot_eq]
  · intro g h
    have hmem : (-1 : SL2Z) ∈ (φ.ker ⊔ Subgroup.center SL2Z).map (MulAut.conj g).toMonoidHom := by
      refine Subgroup.mem_map.mpr ⟨-1, hm, ?_⟩
      show g * (-1) * g⁻¹ = -1
      rw [hc g, mul_assoc, mul_inv_cancel, mul_one]
    rw [h] at hmem
    exact hn hmem
