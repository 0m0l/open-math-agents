import OMAStatements.S_mo_513441

/- Crux: For every ℓ : ℕ, g : GL (Indices ℓ) ℂ, and u : ℂˣ, if graph ℓ g =
g * GeneralLinearGroup.scalar (Indices ℓ) u, then there exists c : ℂˣ such that
(GeneralLinearGroup.scalar (Indices ℓ) c * g).val ∈ symplecticGroup (Fin ℓ) ℂ. -/

namespace OMA.S_mo_513441

open Matrix
open scoped MatrixGroups

private lemma graph_eq_iff (ℓ : ℕ) (g h : GL (Indices ℓ) ℂ) :
    graph ℓ g = h ↔ h.val * J (Fin ℓ) ℂ * g.val.transpose = J (Fin ℓ) ℂ := by
  let j := GeneralLinearGroup.mk'' (J (Fin ℓ) ℂ) (isUnit_det_J _ _)
  let t := inverseTranspose ℓ g
  have hcancel : graph ℓ g * (j * t⁻¹) = j := by
    change (j * t * j⁻¹) * (j * t⁻¹) = j
    simp [mul_assoc]
  rw [← mul_left_inj (j * t⁻¹), hcancel, Units.ext_iff]
  change J (Fin ℓ) ℂ = h.val * (J (Fin ℓ) ℂ * g.val.transpose) ↔ _
  rw [← Matrix.mul_assoc]
  exact eq_comm

private lemma scalar_mul_val (ℓ : ℕ) (u : ℂˣ) (g : GL (Indices ℓ) ℂ) :
    (GeneralLinearGroup.scalar (Indices ℓ) u * g).val = (u : ℂ) • g.val := by
  have hu : (GeneralLinearGroup.scalar (Indices ℓ) u).val =
      (u : ℂ) • (1 : Matrix (Indices ℓ) (Indices ℓ) ℂ) := by
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp [Pi.smul_def, smul_eq_mul]
  rw [Units.val_mul, hu, Matrix.smul_mul, Matrix.one_mul]

private lemma symplectic_rescale (ℓ : ℕ) (g : GL (Indices ℓ) ℂ) (u : ℂˣ)
    (h : graph ℓ g = g * GeneralLinearGroup.scalar (Indices ℓ) u) :
    ∃ c : ℂˣ, (GeneralLinearGroup.scalar (Indices ℓ) c * g).val ∈
      symplecticGroup (Fin ℓ) ℂ := by
  rw [← GeneralLinearGroup.scalar_commute u g] at h
  have hu := (graph_eq_iff ℓ g _).mp h
  simp only [scalar_mul_val, Matrix.smul_mul] at hu
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (u : ℂ)
  have hc₀ : c ≠ 0 := fun he => u.ne_zero (hc.trans (by simp [he]))
  refine ⟨Units.mk0 c hc₀, SymplecticGroup.mem_iff.mpr ?_⟩
  rw [scalar_mul_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  change (c * c) • (g.val * J (Fin ℓ) ℂ * g.val.transpose) = J (Fin ℓ) ℂ
  rwa [← hc]

private def symplecticToSL (ℓ : ℕ) :
    symplecticGroup (Fin ℓ) ℂ →* SpecialLinearGroup (Indices ℓ) ℂ where
  toFun s := ⟨s.val, SymplecticGroup.det_eq_one s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma symplectic_graph_fixed (ℓ : ℕ) (s : symplecticGroup (Fin ℓ) ℂ) :
    graph ℓ (SpecialLinearGroup.toGL (symplecticToSL ℓ s)) =
      SpecialLinearGroup.toGL (symplecticToSL ℓ s) :=
  (graph_eq_iff ℓ _ _).mpr (SymplecticGroup.mem_iff.mp s.property)

private lemma simplyConnected_equiv (ℓ : ℕ) :
    Nonempty (twistedSimplyConnected ℓ ≃* symplecticGroup (Fin ℓ) ℂ) := by
  let f : symplecticGroup (Fin ℓ) ℂ →* twistedSimplyConnected ℓ :=
    (symplecticToSL ℓ).codRestrict _ (symplectic_graph_fixed ℓ)
  refine ⟨(MulEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro s t h
    exact Subtype.ext (congrArg (fun x : twistedSimplyConnected ℓ => x.val.val) h)
  · intro s
    let g : GL (Indices ℓ) ℂ := SpecialLinearGroup.toGL s.val
    have hs : graph ℓ g = g := s.property
    have ht : g.val ∈ symplecticGroup (Fin ℓ) ℂ :=
      (SymplecticGroup.mem_iff (A := g.val)).mpr ((graph_eq_iff ℓ g g).mp hs)
    exact ⟨⟨g.val, ht⟩, Subtype.ext (Subtype.ext rfl)⟩

private lemma adjointGraph_mk (ℓ : ℕ) (g : GL (Indices ℓ) ℂ) :
    adjointGraph ℓ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk (graph ℓ g) := rfl

private lemma adjoint_eq_projective (ℓ : ℕ) : twistedAdjoint ℓ = projectiveSymplectic ℓ := by
  apply Subgroup.ext
  intro p
  constructor
  · intro hp
    obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective p
    change adjointGraph ℓ (ProjGenLinGroup.mk g) = ProjGenLinGroup.mk g at hp
    rw [adjointGraph_mk] at hp
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hp.symm
    obtain ⟨c, hc⟩ := symplectic_rescale ℓ g u hu.symm
    let s : symplecticGroup (Fin ℓ) ℂ := ⟨_, hc⟩
    change ∃ x : symplecticGroup (Fin ℓ) ℂ,
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL (symplecticToSL ℓ x)) =
        ProjGenLinGroup.mk g
    refine ⟨s, ?_⟩
    have hs : SpecialLinearGroup.toGL (symplecticToSL ℓ s) =
        GeneralLinearGroup.scalar (Indices ℓ) c * g := Units.ext rfl
    rw [hs, map_mul, ProjGenLinGroup.mk_scalar, one_mul]
  · change (∃ s : symplecticGroup (Fin ℓ) ℂ,
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL (symplecticToSL ℓ s)) = p) → _
    rintro ⟨s, rfl⟩
    change adjointGraph ℓ (ProjGenLinGroup.mk _) = ProjGenLinGroup.mk _
    rw [adjointGraph_mk, symplectic_graph_fixed]

end OMA.S_mo_513441

open OMA.S_mo_513441

theorem OMA.solution : type_of% @OMA.S_mo_513441.main := by
  intro ℓ _
  exact ⟨simplyConnected_equiv ℓ, ⟨MulEquiv.subgroupCongr (adjoint_eq_projective ℓ)⟩⟩
