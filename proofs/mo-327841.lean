import OMAStatements.S_mo_327841

open scoped MonoidAlgebra

namespace OMA.Aux

lemma nontriv {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] : Nontrivial V := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).1 inferInstance
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule

lemma avg_eq {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
     (ρ : Representation ℂ G V) : ρ.averageMap = ρ.asAlgebraHom (GroupAlgebra.average ℂ G) := rfl

lemma conj_eq {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (x y : G) (hxy : (x : G ⧸ H) = y) :
    ρ x * Representation.averageMap (ρ.comp H.subtype) * ρ x⁻¹ =
      ρ y * Representation.averageMap (ρ.comp H.subtype) * ρ y⁻¹ := by
  rw [QuotientGroup.eq] at hxy
  obtain ⟨k, hy⟩ : ∃ k : H, y = x * (k : G) := ⟨⟨x⁻¹ * y, hxy⟩, by simp⟩
  have h1 : (ρ.comp H.subtype) k * Representation.averageMap (ρ.comp H.subtype) =
      Representation.averageMap (ρ.comp H.subtype) := by
    rw [avg_eq, ← Representation.asAlgebraHom_single_one, ← map_mul, GroupAlgebra.mul_average_left]
  have h2 : Representation.averageMap (ρ.comp H.subtype) * (ρ.comp H.subtype) k⁻¹ =
      Representation.averageMap (ρ.comp H.subtype) := by
    rw [avg_eq, ← Representation.asAlgebraHom_single_one, ← map_mul, GroupAlgebra.mul_average_right]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, InvMemClass.coe_inv] at h1 h2
  subst hy
  rw [mul_inv_rev, map_mul, map_mul, mul_assoc (ρ x), mul_assoc (ρ x), h1,
    mul_assoc (ρ x), ← mul_assoc _ (ρ (k:G)⁻¹), h2]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (G ⧸ H)
  set P := Representation.averageMap (ρ.comp H.subtype) with hPdef
  have hP : P = (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ h := by
    ext v
    simp [P, Representation.averageMap, GroupAlgebra.average]
  set F : G ⧸ H → Module.End ℂ V := fun q => ρ (r q) * P * ρ (r q)⁻¹ with hF
  have hT : ρ.asAlgebraHom (OMA.S_mo_327841.cosetAverage H r) = ∑ q, F q := by
    simp only [OMA.S_mo_327841.cosetAverage, hF, hP, map_smul, map_sum,
      Representation.asAlgebraHom_single_one, map_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, mul_smul_comm, smul_mul_assoc, Nat.card_eq_fintype_card]
  rw [hT]
  have hconj : ∀ g : G, ρ g * (∑ q, F q) * ρ g⁻¹ = ∑ q, F q := by
    intro g
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp (MulAction.toPerm g) F]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [MulAction.toPerm_apply, hF]
    have := @OMA.Aux.conj_eq _ _ _ _ _ ρ H (Fintype.ofFinite H) (g * r q) (r (g • q)) (by
      rw [hr]; conv_rhs => rw [← hr q]
      rw [MulAction.Quotient.smul_coe, smul_eq_mul])
    rw [← this, map_mul, mul_inv_rev, map_mul]
    simp only [mul_assoc]
    rfl
  have hcomm : ∀ g : G, (∑ q, F q) * ρ g = ρ g * (∑ q, F q) := by
    intro g
    conv_lhs => rw [← hconj g]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  let Tint : Representation.IntertwiningMap ρ ρ := ⟨∑ q, F q, fun g => hcomm g⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 Tint
  have hTc : ∑ q, F q = c • (1 : Module.End ℂ V) := by
    have := congrArg Representation.IntertwiningMap.toLinearMap hc
    rw [Representation.IntertwiningMap.algebraMap_apply] at this
    rw [show Tint.toLinearMap = ∑ q, F q from rfl] at this
    rw [← this]
    ext v
    simp
  have htr := congrArg (LinearMap.trace ℂ V) hTc
  have htrF : ∀ q, LinearMap.trace ℂ V (F q) =
      (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) := by
    intro q
    simp only [hF]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact LinearMap.IsProj.trace (Representation.isProj_averageMap _)
  simp only [map_sum, htrF, map_smul, LinearMap.trace_one, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, nsmul_eq_mul] at htr
  have := OMA.Aux.nontriv ρ
  have hn : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  rw [hTc]
  congr 1
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  rw [eq_div_iff hn]
  linear_combination -htr
