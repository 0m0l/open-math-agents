import OMAStatements.S_mo_74897

open CategoryTheory MonoidalCategory

namespace OMAH
open OMA.S_mo_74897

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] {K : Type*} [CommRing K] [Linear K C] [MonoidalLinear K C]

noncomputable def frob (a b : K) (ha : b * a = 1) : FrobeniusObject C where
  X := 𝟙_ C
  mul := (λ_ _).hom
  unit := 𝟙 _
  comul := b • (λ_ _).inv
  counit := a • 𝟙 _
  mul_assoc := by
    simp
    monoidal_coherence
  unit_mul := by simp
  mul_unit := by simp [unitors_equal]
  mul_comm := by
    simp [braiding_tensorUnit_left]
    monoidal_coherence
  comul_assoc := by
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul]
    congr 1
    monoidal_coherence
  counit_comul := by
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul, mul_comm a b, ha]
  comul_counit := by
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul, mul_comm a b, ha, unitors_inv_equal]
  comul_comm := by
    simp [braiding_tensorUnit_left, unitors_inv_equal]
  frobenius_left := by
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul]
    congr 1
    monoidal_coherence
  frobenius_right := by
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul]
    congr 1
    monoidal_coherence

end OMAH


theorem endo_idem (f : 𝟙_ (FGModuleCat (ZMod 2)) ⟶ 𝟙_ (FGModuleCat (ZMod 2))) : f = f ≫ f := by
  ext
  show f.hom.hom (1 : ZMod 2) = f.hom.hom (f.hom.hom (1 : ZMod 2))
  obtain ⟨c, hc⟩ : ∃ c : ZMod 2, f.hom.hom (1 : ZMod 2) = c := ⟨_, rfl⟩
  have : f.hom.hom c = c • f.hom.hom (1 : ZMod 2) := by
    rw [← map_smul]; congr 1; show c = c * 1; rw [mul_one]
  rw [hc, this, hc]
  change c = c * c
  clear this hc
  revert c; decide



theorem OMA.solution : type_of% @OMA.S_mo_74897.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := Quotient.exact h (ModuleCat.{0} ℚ) (OMAH.frob (2:ℚ) (1/2) (by norm_num))
    simp [OMA.S_mo_74897.Diagram.eval, OMA.S_mo_74897.Diagram.sphere,
      OMA.S_mo_74897.Diagram.twoSpheres, OMAH.frob] at h2
    have h3 := congrArg (fun f => f.hom (1:ℚ)) h2
    simp at h3
    norm_num at h3
  · intro A
    exact endo_idem _
  · exact ⟨OMAH.frob (1 : ZMod 2) 1 (mul_one 1)⟩
