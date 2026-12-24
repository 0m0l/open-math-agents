import OMAStatements.S_mo_141951

namespace OMA.P_mo_141951
open OMA.S_mo_141951 PowerSeries

noncomputable def g : Matrix₂ := ⟨1, X, X, 1 + X ^ 2⟩
noncomputable def h : Matrix₂ := ⟨1, 1, X ^ 2, 1 + X ^ 2⟩

noncomputable def φ : LinearForms →ₗ[R] R where
  toFun v := -(X ^ 2) * v.1 + v.2.1 + X ^ 2 * v.2.2
  map_add' := by intro v w; simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' := by intro r v; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

lemma det_g : det g = 1 := by
  show (1 : R) * (1 + X ^ 2) - X * X = 1
  ring

lemma det_h : det h = 1 := by
  show (1 : R) * (1 + X ^ 2) - 1 * X ^ 2 = 1
  ring

lemma disc_g : discriminant g ≠ 0 := by
  show ((1 : R) + (1 + X ^ 2)) ^ 2 - 4 ≠ 0
  have e : ((1 : R) + (1 + X ^ 2)) ^ 2 - 4 = X ^ 2 * (4 + X ^ 2) := by ring
  rw [e]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
  intro hc
  have := congrArg (constantCoeff (R := ℂ)) hc
  simp at this
  rw [map_ofNat] at this
  norm_num at this

lemma defect_h : defect h = 0 := by
  unfold defect
  rw [Module.length_eq_zero_iff]
  have hle : relations h ≤ LinearMap.ker φ := by
    unfold relations
    rw [Submodule.span_le]
    rintro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hv with rfl | rfl | rfl <;>
      · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, relation₁, relation₂, relation₃, h]
        ring
  refine ⟨fun x y => ?_⟩
  suffices H : ∀ z : Submodule.torsion R (Cotangent h), z = 0 by rw [H x, H y]
  rintro ⟨z, hz⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).1 hz
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  apply Subtype.ext
  show Submodule.Quotient.mk v = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
  have h1 : φ ((a : R) • v) = 0 := hle ha
  rw [map_smul, smul_eq_mul] at h1
  have h2 : φ v = 0 := (mul_eq_zero.1 h1).resolve_left (nonZeroDivisors.coe_ne_zero a)
  rw [Submodule.Quotient.mk_eq_zero]
  have hv : v = v.1 • relation₂ h - v.2.2 • relation₁ h := by
    obtain ⟨x, y, z⟩ := v
    have h2' : -(X ^ 2) * x + y + X ^ 2 * z = 0 := h2
    simp only [relation₁, relation₂, h, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    refine Prod.ext (by ring) (Prod.ext ?_ (by ring))
    show y = x * (1 + X ^ 2 - 1) - z * X ^ 2
    linear_combination h2'
  rw [hv]
  unfold relations
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;> simp

lemma defect_g : defect g ≠ 0 := by
  unfold defect
  rw [Ne, Module.length_eq_zero_iff]
  intro hs
  let S : Submodule R LinearForms :=
    Submodule.prod (RingHom.ker (constantCoeff (R := ℂ))) (Submodule.prod
      (RingHom.ker (constantCoeff (R := ℂ))) (RingHom.ker (constantCoeff (R := ℂ))))
  have hle : relations g ≤ S := by
    unfold relations
    rw [Submodule.span_le]
    rintro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;>
      simp [S, RingHom.mem_ker, relation₁, relation₂, relation₃, g]
  let v : LinearForms := (0, 1, -1)
  have hmem : (Submodule.Quotient.mk v : Cotangent g) ∈ Submodule.torsion R (Cotangent g) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    unfold relations
    have e : (X : R) • v = relation₁ g := by
      simp [v, relation₁, g, Prod.smul_mk]
    rw [show (⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩ : nonZeroDivisors R) • v = (X : R) • v from rfl, e]
    exact Submodule.subset_span (by simp)
  have hne : (Submodule.Quotient.mk v : Cotangent g) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro hv
    have := hle hv
    simp [S, Submodule.mem_prod, RingHom.mem_ker, v] at this
  apply hne
  have := Subsingleton.elim (⟨_, hmem⟩ : Submodule.torsion R (Cotangent g)) 0
  exact congrArg Subtype.val this

end OMA.P_mo_141951

/-- g = [[1,X],[X,1+X^2]] is scalar mod X so its cotangent module has the nonzero torsion class of (0,1,-1), while h = [[1,1],[X^2,1+X^2]] has the same trace but a torsion-free cotangent module (kernel of an explicit surjection onto R). -/
theorem OMA.solution : type_of% @OMA.S_mo_141951.main :=
  ⟨OMA.P_mo_141951.g, OMA.P_mo_141951.h, OMA.P_mo_141951.det_g, OMA.P_mo_141951.det_h,
    OMA.P_mo_141951.disc_g, OMA.P_mo_141951.disc_g, rfl,
    by rw [OMA.P_mo_141951.defect_h]; exact OMA.P_mo_141951.defect_g⟩
