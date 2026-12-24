import OMAStatements.S_mo_324934
import Mathlib.Topology.UniformSpace.Real

open OMA.S_mo_324934

namespace OMA.P_mo_324934

lemma sigmaCompact_of_countable {P : Type} [TopologicalSpace P] {A : Set P}
    (hA : A.Countable) : OMA.S_mo_324934.IsSigmaCompact A := by
  by_cases h : A.Nonempty
  · obtain ⟨f, hf⟩ := hA.exists_eq_range h
    exact ⟨fun n => {f n}, fun _ => isCompact_singleton, hf.trans (Set.range_eq_iUnion f)⟩
  · refine ⟨fun _ => ∅, fun _ => isCompact_empty, ?_⟩
    simp [Set.not_nonempty_iff_eq_empty.mp h]

end OMA.P_mo_324934

theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hX P _ _ f _ hf A hA
    exact ⟨A, OMA.P_mo_324934.sigmaCompact_of_countable ((hX.preimage hf).mono hA),
      Set.inter_eq_left.mpr hA⟩
  · intro h P hP A hA
    letI : PolishSpace P := hP
    exact h P Subtype.val continuous_subtype_val Subtype.val_injective A hA
  · intro h A hA
    let P : Set ℝ := Set.univ
    let f : P → ℝ := Subtype.val
    have hP : PolishSpace P := isClosed_univ.polishSpace
    obtain ⟨C, ⟨K, hK, hCK⟩, hC⟩ :=
      h P hP (f ⁻¹' A) (Set.preimage_mono hA)
    refine ⟨f '' C, ⟨fun n => f '' K n, fun n => (hK n).image continuous_subtype_val, ?_⟩, ?_⟩
    · rw [hCK, Set.image_iUnion]
    · ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hx⟩
        have hmem : p ∈ C ∩ f ⁻¹' X := ⟨hp, hx⟩
        rw [hC] at hmem
        exact hmem
      · intro hx
        let p : P := ⟨x, Set.mem_univ x⟩
        have hmem : p ∈ C ∩ f ⁻¹' X := by
          rw [hC]
          exact hx
        exact ⟨⟨p, hmem.1, rfl⟩, hA hx⟩
