import OMAReductions.R_mo_511383_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_511383 (IsLeftIntegral IsLeftCoideal)
open scoped TensorProduct

namespace OMA.GroupAlgebraCoideals

variable {G : Type} [Group G]

private abbrev GA (G : Type) := MonoidAlgebra ℂ G

omit [Group G] in
private noncomputable def coeffAt (g : G) : GA G →ₗ[ℂ] ℂ :=
  (Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

omit [Group G] in
private theorem coeffAt_apply (g : G) (a : GA G) : coeffAt g a = a.coeff g := rfl

omit [Group G] in
private theorem comul_basis (g : G) :
    Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single g (1 : ℂ) := by
  rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  rfl

private theorem slice_comul (g : G) (a : GA G) :
    TensorProduct.lid ℂ (GA G) ((coeffAt g).rTensor (GA G) (Coalgebra.comul a)) =
      a.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  classical
  let d : GA G →ₗ[ℂ] GA G := (TensorProduct.lid ℂ (GA G)).toLinearMap.comp
    (((coeffAt g).rTensor (GA G)).comp Coalgebra.comul)
  let p : GA G →ₗ[ℂ] GA G := (MonoidAlgebra.lsingle g).comp (coeffAt g)
  have h : d = p := by
    apply MonoidAlgebra.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change TensorProduct.lid ℂ (GA G) ((coeffAt g).rTensor (GA G)
      (Coalgebra.comul (MonoidAlgebra.single i (1 : ℂ)))) =
        MonoidAlgebra.single g (coeffAt g (MonoidAlgebra.single i (1 : ℂ)))
    by_cases hi : i = g
    · subst i
      simp [coeffAt_apply]
    · simp [coeffAt_apply, Finsupp.single_eq_of_ne (Ne.symm hi)]
  have ha := LinearMap.congr_fun h a
  change TensorProduct.lid ℂ (GA G) ((coeffAt g).rTensor (GA G) (Coalgebra.comul a)) =
    MonoidAlgebra.single g (a.coeff g) at ha
  rw [ha]
  apply MonoidAlgebra.coeff_injective
  simp

private theorem single_mem_of_coeff_ne_zero (L : Subalgebra ℂ (GA G))
    (hL : IsLeftCoideal L) {a : GA G} (ha : a ∈ L) {g : G} (hg : a.coeff g ≠ 0) :
    MonoidAlgebra.single g (1 : ℂ) ∈ L := by
  obtain ⟨t, ht⟩ := hL a ha
  let j := L.val.toLinearMap
  let s := coeffAt g
  have hs : ((TensorProduct.lid ℂ (GA G)).toLinearMap.comp (s.rTensor (GA G))).comp
        (j.lTensor (GA G)) =
      j.comp ((TensorProduct.lid ℂ L).toLinearMap.comp (s.rTensor L)) := by
    apply TensorProduct.ext'
    intro a l
    simp [j]
  have h := LinearMap.congr_fun hs t
  change TensorProduct.lid ℂ (GA G) (s.rTensor (GA G) ((j.lTensor (GA G)) t)) =
    j (TensorProduct.lid ℂ L (s.rTensor L t)) at h
  rw [show (j.lTensor (GA G)) t = Coalgebra.comul (R := ℂ) a from ht, slice_comul] at h
  have hm : a.coeff g • MonoidAlgebra.single g (1 : ℂ) ∈ L := by
    rw [h]
    exact (TensorProduct.lid ℂ L (s.rTensor L t)).property
  have hn := L.toSubmodule.smul_mem (a.coeff g)⁻¹ hm
  simpa [smul_smul, hg] using hn

private theorem single_inv_mem [Finite G] (L : Subalgebra ℂ (GA G)) {g : G}
    (hg : MonoidAlgebra.single g (1 : ℂ) ∈ L) :
    MonoidAlgebra.single g⁻¹ (1 : ℂ) ∈ L := by
  have hpow : g ^ (orderOf g - 1) = g⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  simpa [hpow] using L.pow_mem hg (orderOf g - 1)

private theorem integral_eq_coeff {φ : Module.Dual ℂ (GA G)} (hφ : IsLeftIntegral φ) :
    φ = φ 1 • coeffAt (1 : G) := by
  classical
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  change φ (MonoidAlgebra.single g 1) =
    φ 1 * (MonoidAlgebra.single g (1 : ℂ)).coeff 1
  by_cases hg : g = 1
  · subst g
    simp [MonoidAlgebra.one_def]
  · have h := hφ (MonoidAlgebra.single g (1 : ℂ))
    rw [comul_basis, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    have hc := congrArg (fun a : GA G => a.coeff 1) h
    have hz : (MonoidAlgebra.single g (1 : ℂ)).coeff 1 = 0 := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hg)]
    change (φ (MonoidAlgebra.single g 1) • MonoidAlgebra.single g (1 : ℂ)).coeff 1 =
      (φ (MonoidAlgebra.single g 1) • (1 : GA G)).coeff 1 at hc
    simpa only [MonoidAlgebra.coeff_smul_apply, hz, smul_zero, MonoidAlgebra.coeff_one_one,
      smul_eq_mul, mul_one, mul_zero] using hc.symm

end OMA.GroupAlgebraCoideals

open OMA.GroupAlgebraCoideals

theorem OMA.solution : OMA.R_mo_511383_R1.H1 := by
  intro G _ _ φ hφ hI L K hL hK x hx hz
  classical
  have hφ' := integral_eq_coeff hI
  have h1 : φ 1 ≠ 0 := by
    intro h
    apply hφ
    rw [hφ', h, zero_smul]
  have h_eval (a : MonoidAlgebra ℂ G) : φ a = φ 1 * a.coeff 1 :=
    LinearMap.congr_fun hφ' a
  apply MonoidAlgebra.coeff_injective
  ext g
  change x.coeff g = 0
  by_contra hg
  have hy : MonoidAlgebra.single g⁻¹ (1 : ℂ) ∈ L.toSubmodule ⊔ K.toSubmodule := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    by_cases ha' : a.coeff g = 0
    · have hb' : b.coeff g ≠ 0 := by
        simpa [MonoidAlgebra.coeff_add, ha'] using hg
      exact Submodule.mem_sup_right (single_inv_mem K (single_mem_of_coeff_ne_zero K hK hb hb'))
    · exact Submodule.mem_sup_left (single_inv_mem L (single_mem_of_coeff_ne_zero L hL ha ha'))
  have ht := hz _ hy
  rw [h_eval] at ht
  have hp : φ 1 * x.coeff g = 0 := by simpa using ht
  exact (mul_ne_zero h1 hg) hp
