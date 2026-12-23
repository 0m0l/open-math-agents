import OMAStatements.S_mo_262824

theorem OMA.solution : type_of% @OMA.S_mo_262824.main := by
  intro R L _ _ _ z
  rw [Subring.mem_center_iff]
  constructor
  · intro hz x
    exact (hz (UniversalEnvelopingAlgebra.ι R x)).symm
  · intro hz y
    have hsurj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) :=
      Quotient.mk''_surjective
    obtain ⟨t, rfl⟩ := hsurj y
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r z
    | ι x =>
      exact (hz x).symm
    | mul a b ha hb =>
      rw [map_mul]
      exact Commute.mul_left ha hb
    | add a b ha hb =>
      rw [map_add]
      exact Commute.add_left ha hb
