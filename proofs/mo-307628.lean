import OMAStatements.S_mo_307628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307628.main := by
  intro K _ n L
  classical
  have key : ∀ (a : Fin n → K) (j : Fin n), ∑ i, (Pi.single j 1 : Fin n → K) i * a i.rev = a j.rev := by
    intro a j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h; simp [h]
    · simp
  refine ⟨fun i => L (Pi.single i.rev 1), ?_, ?_⟩
  · intro b
    conv_lhs => rw [pi_eq_sum_univ' b]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  · intro a ha
    funext i
    have := ha (Pi.single i.rev 1)
    rw [key, Fin.rev_rev] at this
    exact this.symm
