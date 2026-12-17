import OMAStatements.S_mo_430184
import Mathlib

/-- The real line is contractible, so `X × ℝ` is homotopy equivalent to `X × Unit`, which is
homeomorphic to `X`. Composing these equivalences for `M` and `N` with the given homeomorphism
`M × ℝ ≃ₜ N × ℝ` gives a homotopy equivalence between `M` and `N`. -/
theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  rintro M N _ _ ⟨e⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit ℝ
  have hM : Nonempty (ContinuousMap.HomotopyEquiv (M × ℝ) M) :=
    ⟨((ContinuousMap.HomotopyEquiv.refl M).prodCongr h).trans
      (Homeomorph.prodUnique M Unit).toHomotopyEquiv⟩
  have hN : Nonempty (ContinuousMap.HomotopyEquiv (N × ℝ) N) :=
    ⟨((ContinuousMap.HomotopyEquiv.refl N).prodCongr h).trans
      (Homeomorph.prodUnique N Unit).toHomotopyEquiv⟩
  obtain ⟨hM⟩ := hM
  obtain ⟨hN⟩ := hN
  exact ⟨(hM.symm.trans e.toHomotopyEquiv).trans hN⟩
