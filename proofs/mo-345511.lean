import OMAStatements.S_mo_345511
import Mathlib
open OMA.S_mo_345511
 theorem OMA.solution : type_of% @OMA.S_mo_345511.main := by
  intro G X _ _ _ _ _ _ _ _ _ x
  let ρ := MulAction.toPermHom G X
  have hopen : IsOpen (ρ.ker : Set G) := by
    have he : (ρ.ker : Set G) = ⋂ y : X, {g : G | g • y = y} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe, MonoidHom.mem_ker]
      exact Equiv.ext_iff
    rw [he]
    apply isOpen_iInter_of_finite
    intro y
    exact (isOpen_discrete ({y} : Set X)).preimage (continuous_id.smul continuous_const)
  let S : Stage G := ⟨ρ.ker, inferInstance, hopen, Finite.of_injective _ (QuotientGroup.kerLift_injective ρ)⟩
  constructor
  · refine ⟨S, ⟨⟨fun q => QuotientGroup.kerLift ρ q x, ?_, ?_⟩⟩⟩
    · simp [S, ρ]
    · intro g a
      simp [S, ρ, mul_smul]
  · intro A B f h
    let N := A.N ⊓ B.N
    haveI := A.normal
    haveI := B.normal
    haveI : Finite (G ⧸ A.N) := A.finite
    haveI : Finite (G ⧸ B.N) := B.finite
    haveI : A.N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    haveI : B.N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨⟨N, inferInstance, A.opened.inter B.opened, inferInstance⟩, inf_le_left, inf_le_right, ?_⟩
    intro a
    simpa [mul_one, f.property.1, h.property.1] using (f.property.2 a 1).trans ((congrArg (a • ·) (f.property.1.trans h.property.1.symm)).trans (h.property.2 a 1).symm)
