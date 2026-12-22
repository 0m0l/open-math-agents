import OMAStatements.S_arxiv_2302_00352
import Mathlib

open OMA.S_arxiv_2302_00352

private lemma transfer {V : Type} (G H : SimpleGraph V) (k : ℕ) (h : IsFlip G H k) : IsFlip Gᶜ H k := by
  obtain ⟨p,t,s,h⟩ := h
  refine ⟨p, fun i j => ¬ t i j, ⟨fun i j a b => a (s.symm j i b)⟩, ?_⟩
  intro v w hv
  specialize h v w hv
  rw [SimpleGraph.compl_adj]
  tauto

private lemma shift {V : Type} (G : SimpleGraph V) (r : ℕ∞) (k : ℕ)
    (h : ∀ v, Wins (fun H => IsFlip G H k) r G v) : ∀ v, Wins (fun H => IsFlip Gᶜ H k) r Gᶜ v := by
  intro v
  have he : (fun H => IsFlip G H k) = (fun H => IsFlip Gᶜ H k) := by
    funext H
    apply propext
    constructor
    · exact transfer G H k
    · intro ht
      simpa using transfer Gᶜ H k ht
  have hex : Nonempty (V → Fin k) := by
    cases h v with
    | move _ _ H hh _ => exact ⟨hh.choose⟩
  obtain ⟨p⟩ := hex
  apply Wins.move Gᶜ v G
  · apply transfer
    exact ⟨p, fun _ _ => False, ⟨by simp⟩, by simp⟩
  · intro w _ _
    rw [← he]
    exact h w

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  congr 1
  ext k
  constructor
  · intro h
    simpa using shift Gᶜ r k h
  · exact shift G r k
