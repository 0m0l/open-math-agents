import OMAStatements.S_mo_210093
import Mathlib
open OMA.S_mo_210093

theorem OMA.solution : type_of% @OMA.S_mo_210093.main := by
  constructor
  · intro q hq
    let S := (rel q).range
    let f := S.mkQ.comp (LinearMap.inl ℚ ℚ V)
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨⟨a,b⟩,rfl⟩ := S.mkQ_surjective y
      refine ⟨a, ?_⟩
      change S.mkQ (a,0) = S.mkQ (a,b)
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (Submodule.Quotient.mk_eq_zero S).2
      refine ⟨q⁻¹ • (-b), ?_⟩
      apply Prod.ext <;> simp [rel, smul_smul,hq]
    letI : Module.Finite ℚ (Fiber q) := Module.Finite.of_surjective f hs
    exact Module.Finite.equiv (LinearMap.ringLmapEquivSelf ℚ ℚ (Fiber q)).symm
  · intro h
    letI := h
    letI : Module.Finite ℚ (Fiber 0) := Module.Finite.equiv (LinearMap.ringLmapEquivSelf ℚ ℚ (Fiber 0))
    let g := (rel 0).range.liftQ (LinearMap.snd ℚ ℚ V) (by
      rintro _ ⟨b,rfl⟩
      simp [rel, LinearMap.mem_ker])
    have hs : Function.Surjective g := fun b => ⟨(rel 0).range.mkQ (0,b),rfl⟩
    exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℚ)) (Module.Finite.of_surjective g hs)
