import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open OMA.S_burdzy_twin_peaks_grid

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H2 := by
  intro n
  let flip (f : Labeling n) := (Equiv.prodComm _ _).trans f
  have adj (p q : Fin n × Fin n) : (grid n).Adj p.swap q.swap ↔ (grid n).Adj p q := by
    simp only [grid,SimpleGraph.boxProd_adj,Prod.fst_swap,Prod.snd_swap]
    exact or_comm
  have mem (f : Labeling n) (p : Fin n × Fin n) :
      p ∈ peaks f ↔ p.swap ∈ peaks (flip f) := by
    constructor
    · intro h q hq
      exact h q.swap ((adj p q.swap).mp (by simpa using hq))
    · intro h q hq
      exact h q.swap ((adj p q).mpr hq)
  have valid (f : Labeling n) (hf : HasTwoPeaks f) : HasTwoPeaks (flip f) := by
    have hb : Set.BijOn Prod.swap (peaks f) (peaks (flip f)) := by
      refine ⟨fun p hp => (mem f p).mp hp, (Equiv.prodComm _ _).injective.injOn,?_⟩
      intro p hp
      exact ⟨p.swap,(mem _ _).mpr (by simpa using hp),rfl⟩
    exact hb.ncard_eq.symm.trans hf
  let F (f : {f : Labeling n // HasTwoPeaks f}) : {f : Labeling n // HasTwoPeaks f} :=
    ⟨flip f.val,valid _ f.property⟩
  have inv : Function.Involutive F := fun f => Subtype.ext (Equiv.ext fun _ => rfl)
  exact ⟨⟨F,F,inv,inv⟩,fun f p => mem f.val p⟩
