import OMAStatements.S_mo_214810
import Mathlib

namespace OMA.H214810
open OMA.S_mo_214810 Set MeasureTheory

lemma piece_sub (P : Partition) (c : Bool) : P.piece c ⊆ unitSphere := by
  rw [← P.cover]
  cases c
  · exact subset_union_left
  · exact subset_union_right

theorem X : type_of% @OMA.S_mo_214810.main := by
  intro X b k s hpar
  obtain ⟨_, f, _, _, hne⟩ := hpar
  apply hne
  have h0 : ∀ j : Bool, volume (⋃ i, f j i '' (X (s i)).piece (b (s i))) = 0 := by
    intro j
    apply measure_iUnion_null
    intro i
    apply measure_mono_null (t := Metric.sphere (f j i 0) 1)
    · calc f j i '' (X (s i)).piece (b (s i)) ⊆ f j i '' unitSphere := image_mono (piece_sub _ _)
        _ = Metric.sphere (f j i 0) 1 := by rw [unitSphere, IsometryEquiv.image_sphere]
    · exact Measure.addHaar_sphere volume _ _
  simp only
  rw [h0 false, h0 true]
end OMA.H214810

theorem OMA.solution : type_of% @OMA.S_mo_214810.main := OMA.H214810.X
