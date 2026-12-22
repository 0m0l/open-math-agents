import OMAStatements.S_mo_466157
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  constructor
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    let f : Matrix.GeneralLinearGroup (Fin n) R →*
        Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) :=
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)
    refine ⟨f.ker, inferInstance, ?_⟩
    intro X
    rw [MonoidHom.mem_ker, ← map_one f]
    constructor
    · intro h i j
      apply Ideal.Quotient.eq.mp
      exact congrArg (fun Y : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) =>
        Y.val i j) h
    · intro h
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact Ideal.Quotient.eq.mpr (h i j)
