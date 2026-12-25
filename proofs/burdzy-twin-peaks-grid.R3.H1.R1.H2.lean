import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_burdzy_twin_peaks_grid
open Filter Topology
open scoped Classical

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H2 := by
  intro n
  let flip (f : Labeling n) : Labeling n := (Equiv.prodComm _ _).trans f
  have adj (p q : Fin n × Fin n) :
      (grid n).Adj p.swap q.swap ↔ (grid n).Adj p q :=
    (SimpleGraph.boxProdComm (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)).map_adj_iff
      (v := p) (w := q)
  have peak (f : Labeling n) (p : Fin n × Fin n) : p ∈ peaks f ↔ p.swap ∈ peaks (flip f) := by
    constructor
    · intro h q hq
      exact h q.swap ((adj p q.swap).mp hq)
    · intro h q hq
      exact h q.swap ((adj p q).mpr hq)
  have two (f : Labeling n) (hf : HasTwoPeaks f) : HasTwoPeaks (flip f) := by
    have heq : peaks (flip f) = Prod.swap '' peaks f := by
      ext p
      constructor
      · intro h
        exact ⟨p.swap, (peak f p.swap).mpr h, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact (peak f q).mp hq
    unfold HasTwoPeaks
    rw [heq, Set.ncard_image_of_injective _ Prod.swap_injective]
    exact hf
  let T (f : {f : Labeling n // HasTwoPeaks f}) : {f : Labeling n // HasTwoPeaks f} :=
    ⟨flip f.val, two f.val f.property⟩
  have hT : Function.Involutive T := by
    intro f
    exact Subtype.ext (Equiv.ext fun _ => rfl)
  exact ⟨⟨T, T, hT, hT⟩, fun f => peak f.val⟩
