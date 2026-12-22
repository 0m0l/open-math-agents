import OMAStatements.S_mo_476999
import Mathlib
open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_476999.main := by
  intro A B _ _ _ f
  refine ⟨fun h b => ?_, fun h => isTopologicalBasis_basic_opens.isOpenMap_iff.2 ?_⟩
  · obtain ⟨s, hs⟩ := (isClosed_iff_zeroLocus _).1 (h _ (isOpen_basicOpen (a := b))).isClosed_compl
    refine ⟨Ideal.span s, Ideal.fg_of_isNoetherianRing _, fun p => ?_⟩
    rw [Ideal.span_le, ← mem_zeroLocus, ← hs]
    simpa using forall_congr' fun q => not_imp_not
  rintro _ ⟨b, rfl⟩
  obtain ⟨I, -, hI⟩ := h b
  convert (isClosed_zeroLocus (I : Set A)).isOpen_compl
  ext p
  simpa [zeroLocus, mem_basicOpen, SetLike.le_def, and_comm] using not_congr (hI p).symm
