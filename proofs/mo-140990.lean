import OMAStatements.S_mo_140990
import Mathlib

open OMA.S_mo_140990 in
theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ H
    constructor
    · rintro ⟨N, hN, hle, hc⟩
      have hle' : N ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hle
      let φ : G ⧸ N →* G ⧸ H.normalCore := QuotientGroup.map N H.normalCore (MonoidHom.id G) hle'
      have hcont : Continuous φ := by
        apply continuous_quot_lift
        exact QuotientGroup.continuous_mk
      have hsurj : Function.Surjective φ := by
        intro y
        induction y using QuotientGroup.induction_on with
        | H g => exact ⟨QuotientGroup.mk g, rfl⟩
      exact hsurj.compactSpace hcont
    · intro h
      exact ⟨H.normalCore, Subgroup.normalCore_normal H, Subgroup.normalCore_le H, h⟩
  · intro G _ _ _
    refine ⟨⊤, inferInstance, ?_⟩
    haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    infer_instance
  · refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro hc
      have hf : Finite ExampleGroup := finite_of_compact_of_discrete
      have : Finite (Multiplicative ℤ) :=
        Finite.of_surjective (fun p : ExampleGroup => p.2) (fun z => ⟨(1, z), rfl⟩)
      have : Finite ℤ := this
      exact not_finite ℤ
    · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), ?_⟩
      intro h
      have := congrArg Prod.fst h
      revert this
      decide
    · refine ⟨(MonoidHom.fst _ _).ker, inferInstance, ?_, ?_⟩
      · intro h
        have : (⟨Equiv.swap 0 1, 1⟩ : ExampleGroup) ∈ (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker := h ▸ Subgroup.mem_top _
        simp only [MonoidHom.ker_fst, Subgroup.mem_prod, Subgroup.mem_bot] at this
        exact absurd this.1 (by decide)
      · have : Finite (ExampleGroup ⧸ (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker) :=
          Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange _).symm.toEquiv
        exact Finite.compactSpace
