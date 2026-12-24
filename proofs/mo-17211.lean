import OMAStatements.S_mo_17211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _ _
    infer_instance
  · intro p hp R _ _ _ P hP
    haveI := hP
    refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    haveI : CharP (R ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2
      (by rw [← map_natCast (Ideal.Quotient.mk P), CharP.cast_eq_zero, map_zero])
    infer_instance
  · intro p _
    exact Infinite.of_injective (WittVector.mk p)
      (fun a b h => by simpa using congrArg WittVector.coeff h)
