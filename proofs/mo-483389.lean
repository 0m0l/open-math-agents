import OMAStatements.S_mo_483389

open OMA.S_mo_483389
open Set Function

namespace OMA.P_mo_483389

variable {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

theorem mono (V : Set (E →L[ℝ] ℝ)) :
    cylindricalSigma E V ≤ @borel E (weakTopology E V) ∧
    @borel E (weakTopology E V) ≤ borel E := by
  constructor
  · refine iSup_le fun u => iSup_le fun hu => ?_
    rw [← borel_comap]
    apply borel_anti
    exact iInf_le_of_le u (iInf_le _ hu)
  · apply borel_anti
    refine le_iInf fun u => le_iInf fun _ => ?_
    exact continuous_iff_le_induced.mp u.continuous

theorem equal_of_cover (V : Set (E →L[ℝ] ℝ))
    (hE : IsSigmaPolish E ∨ SigmaCompactSpace E)
    (hsep : HasCountableSeparatingSubset E V) :
    cylindricalSigma E V = borel E ∧ @borel E (weakTopology E V) = borel E := by
  obtain ⟨S, hSV, hcount, hsep⟩ := hsep
  letI : Countable S := hcount.to_subtype
  let f : E → (S → ℝ) := fun x u => u.val x
  have hf : Continuous f := continuous_pi fun u => u.val.continuous
  have hinj : Injective f := by
    intro x y hxy
    exact hsep x y fun u hu => congrFun hxy ⟨u, hu⟩
  have hm : @Measurable E (S → ℝ) (cylindricalSigma E V) _ f := by
    letI : MeasurableSpace E := cylindricalSigma E V
    apply measurable_pi_iff.mpr
    intro u
    apply measurable_iff_comap_le.mpr
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact le_iSup_of_le u.val (le_iSup_of_le (hSV u.property) le_rfl)
  have himage : ∀ F : Set E, IsClosed F → MeasurableSet (f '' F) := by
    intro F hF
    rcases hE with hE | hE
    · obtain ⟨A, hA, hpol⟩ := hE
      have hEq : F = ⋃ n, A n ∩ F := by
        rw [← iUnion_inter, hA, univ_inter]
      rw [hEq, image_iUnion]
      apply MeasurableSet.iUnion
      intro n
      letI : PolishSpace (A n) := hpol n
      have hc : IsClosed ((Subtype.val : A n → E) ⁻¹' F) :=
        hF.preimage continuous_subtype_val
      have h' := hc.measurableSet_image_of_continuousOn_injOn
        (hf.comp (continuous_subtype_val : Continuous (Subtype.val : A n → E))).continuousOn
        (hinj.comp (Subtype.val_injective : Injective (Subtype.val : A n → E))).injOn
      simpa only [image_comp, Subtype.image_preimage_coe] using h'
    · letI : SigmaCompactSpace E := hE
      have hEq : F = ⋃ n, compactCovering E n ∩ F := by
        rw [← iUnion_inter, iUnion_compactCovering, univ_inter]
      rw [hEq, image_iUnion]
      apply MeasurableSet.iUnion
      intro n
      exact (((isCompact_compactCovering E n).inter_right hF).image hf).isClosed.measurableSet
  have hle : borel E ≤ cylindricalSigma E V := by
    rw [borel_eq_generateFrom_isClosed]
    apply MeasurableSpace.generateFrom_le
    intro F hF
    have h' := hm (himage F hF)
    rwa [preimage_image_eq F hinj] at h'
  exact ⟨le_antisymm ((mono V).1.trans (mono V).2) hle,
    le_antisymm (mono V).2 (hle.trans (mono V).1)⟩

end OMA.P_mo_483389

open OMA.P_mo_483389

theorem OMA.solution : type_of% @OMA.S_mo_483389.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ V
    exact mono V
  · intro E _ _ _ V hE hsep
    exact equal_of_cover V (Or.inl hE) hsep
  · intro E _ _ _ V hE hsep
    letI : PolishSpace E := hE
    apply equal_of_cover V (Or.inl ?_) hsep
    refine ⟨fun _ => univ, ?_, fun _ => isClosed_univ.polishSpace⟩
    exact iUnion_const _
  · intro E _ _ _ V hE hsep
    exact equal_of_cover V (Or.inr hE) hsep
