import OMAStatements.S_mo_513441

open OMA.S_mo_513441
open Matrix
open scoped MatrixGroups

private theorem fixed_iff (ℓ : ℕ) (g : GL (Indices ℓ) ℂ) :
    graph ℓ g = g ↔ g.val ∈ symplecticGroup (Fin ℓ) ℂ := by
  let j := GeneralLinearGroup.mk'' (Matrix.J (Fin ℓ) ℂ) (Matrix.isUnit_det_J _ _)
  change j * inverseTranspose ℓ g * j⁻¹ = g ↔ _
  rw [mul_inv_eq_iff_eq_mul, eq_comm]
  rw [← inv_inv (inverseTranspose ℓ g), eq_mul_inv_iff_mul_eq]
  rw [Units.ext_iff]
  change g.val * Matrix.J (Fin ℓ) ℂ * g.val.transpose = Matrix.J (Fin ℓ) ℂ ↔ _
  exact SymplecticGroup.mem_iff.symm

private theorem graph_scalar (ℓ : ℕ) (u : ℂˣ) :
    graph ℓ (GeneralLinearGroup.scalar (Indices ℓ) u) =
      GeneralLinearGroup.scalar (Indices ℓ) u⁻¹ := by
  have h : inverseTranspose ℓ (GeneralLinearGroup.scalar (Indices ℓ) u) =
      GeneralLinearGroup.scalar (Indices ℓ) u⁻¹ := by
    apply Units.ext
    change ((GeneralLinearGroup.scalar (Indices ℓ) u)⁻¹).val.transpose =
      (GeneralLinearGroup.scalar (Indices ℓ) u⁻¹).val
    rw [← map_inv, GeneralLinearGroup.coe_scalar]
    change (Matrix.diagonal fun _ : Indices ℓ ↦ (u⁻¹).val).transpose =
      Matrix.diagonal (fun _ : Indices ℓ ↦ (u⁻¹).val)
    ext i j
    simp [Matrix.diagonal, eq_comm]
  simp only [graph, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h]
  rw [← GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel, mul_one]

private theorem unit_square (u : ℂˣ) : ∃ v : ℂˣ, v * v = u := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (n := 2) (by decide)
  have hn : x ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by decide : 2 ≠ 0)] at hx
    exact u.ne_zero hx.symm
  refine ⟨Units.mk0 x hn, Units.ext ?_⟩
  simpa [pow_two] using hx

theorem OMA.solution : type_of% @OMA.S_mo_513441.main := by
  classical
  intro ℓ hℓ
  constructor
  · refine ⟨{
      toFun := fun g => ⟨g.val.val, (fixed_iff ℓ (SpecialLinearGroup.toGL g.val)).mp g.property⟩
      invFun := fun g => ⟨⟨g.val, SymplecticGroup.det_eq_one g.property⟩,
        (fixed_iff ℓ _).mpr g.property⟩
      left_inv := fun g => Subtype.ext (Subtype.ext rfl)
      right_inv := fun g => Subtype.ext rfl
      map_mul' := fun _ _ => rfl }⟩
  · have heq : twistedAdjoint ℓ = projectiveSymplectic ℓ := by
      ext p
      constructor
      · intro hp
        obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective p
        change adjointGraph ℓ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk g at hp
        change ProjGenLinGroup.mk (graph ℓ g) = ProjGenLinGroup.mk g at hp
        obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hp.symm
        obtain ⟨v, hv⟩ := unit_square u
        let k := g * GeneralLinearGroup.scalar (Indices ℓ) v
        have hk : graph ℓ k = k := by
          dsimp [k]
          rw [map_mul, graph_scalar, ← hu, ← hv, map_mul]
          simp [mul_assoc, map_inv]
        have hs := (fixed_iff ℓ k).mp hk
        refine ⟨⟨k.val, hs⟩, ?_⟩
        have hk' : SpecialLinearGroup.toGL
            (⟨k.val, SymplecticGroup.det_eq_one hs⟩ : SpecialLinearGroup (Indices ℓ) ℂ) = k := Units.ext rfl
        change ProjGenLinGroup.mk (SpecialLinearGroup.toGL ⟨k.val, SymplecticGroup.det_eq_one hs⟩) =
          ProjGenLinGroup.mk g
        rw [hk']
        simp [k]
      · rintro ⟨g, rfl⟩
        let k := SpecialLinearGroup.toGL
          (⟨g.val, SymplecticGroup.det_eq_one g.property⟩ : SpecialLinearGroup (Indices ℓ) ℂ)
        have hk : graph ℓ k = k := (fixed_iff ℓ k).mpr g.property
        change ProjGenLinGroup.mk (graph ℓ k) = ProjGenLinGroup.mk k
        rw [hk]
    exact ⟨MulEquiv.subgroupCongr heq⟩
