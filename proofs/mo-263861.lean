import OMAStatements.S_mo_263861
import Mathlib

open OMA.S_mo_263861 MeasureTheory

private lemma cont : ∀ (k : ℕ) (q : Plane),
    Continuous (fun z : Plane × (Fin k → Plane) => pathLength k z.1 q z.2)
  | 0, q => by
    simp only [pathLength]
    exact continuous_fst.dist continuous_const
  | k + 1, q => by
    simp only [pathLength]
    have h := cont k q
    exact (continuous_fst.dist ((continuous_apply 0).comp continuous_snd)).add
      (h.comp (((continuous_apply 0).comp continuous_snd).prodMk
        (continuous_pi fun j : Fin k => (continuous_apply j.succ).comp continuous_snd)))

theorem OMA.solution : type_of% @OMA.S_mo_263861.main := by
  refine ⟨fun p q L => ?_, fun k p q L => ?_⟩
  · unfold hopVolume
    by_cases h : dist p q ≤ L
    · simp only [pathLength, h, Set.ofPred_true, if_true]
      rw [volume_pi, Measure.pi_univ]
      simp
    · simp [pathLength, h]
  · unfold hopVolume
    set T : Set (Plane × (Fin k → Plane)) :=
      {z | dist p z.1 + pathLength k z.1 q z.2 ≤ L} with hTdef
    have hT : MeasurableSet T := by
      apply IsClosed.measurableSet
      exact isClosed_le ((continuous_const.dist continuous_fst).add (cont k q)) continuous_const
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure Plane)) 0
    have hS : {xs : Fin (k + 1) → Plane | pathLength (k + 1) p q xs ≤ L} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0) ⁻¹' T := by
      ext xs
      simp [T, pathLength, MeasurableEquiv.piFinSuccAbove_apply]
      exact Iff.rfl
    rw [hS, volume_pi, e.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
    refine lintegral_congr fun x => ?_
    have : Prod.mk x ⁻¹' T = {ys | pathLength k x q ys ≤ L - dist p x} := by
      ext ys
      simp only [T, Set.mem_preimage, Set.mem_setOf_eq]
      constructor <;> intro h <;> linarith
    rw [this]
    rfl
