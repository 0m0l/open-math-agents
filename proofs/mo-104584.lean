import OMAStatements.S_mo_104584
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Algebraic.Integral

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hflat hcover
  have hfield : ∀ i, IsField (A i) := by
    intro i
    letI := hflat i
    have hinj := Ideal.map_injective_of_faithfullyFlat (A := A i) (B := F)
    apply Ring.isField_iff_isSimpleOrder_ideal.mpr
    refine { eq_bot_or_eq_top := ?_ }
    intro I
    rcases eq_bot_or_eq_top (I.map (algebraMap (A i) F)) with h | h
    · left
      apply hinj
      simpa only [Ideal.map_bot] using h
    · right
      apply hinj
      simpa only [Ideal.map_top] using h
  refine ⟨hfield, ⟨fun x => ?_⟩⟩
  obtain ⟨i, hx⟩ := hcover x
  letI := (hfield i).toField
  letI : Algebra.FiniteType k (A i) := (A i).fg_iff_finiteType.mp (hfg i)
  letI := finite_of_finite_type_of_isJacobsonRing k (A i)
  exact (IsAlgebraic.of_finite (R := k) (⟨x, hx⟩ : A i)).algHom (A i).val
