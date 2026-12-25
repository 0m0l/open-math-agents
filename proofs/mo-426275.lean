import OMAStatements.S_mo_426275
import Mathlib

/-- Player II answers a nonempty A with the singleton of a chosen element; the same choice strategy gives the required selector. -/
theorem OMA.solution : type_of% @OMA.S_mo_426275.main := by
  intro X
  constructor
  · rintro ⟨A, hA⟩
    rcases Set.eq_empty_or_nonempty A with h | ⟨x, hx⟩
    · exact hA (fun _ => ∅) (Or.inl h)
    · exact hA (fun _ => {x}) (Or.inr ⟨x, hx, rfl⟩)
  · intro _
    classical
    refine ⟨fun A => if h : A.Nonempty then {h.some} else ∅, ?_⟩
    intro A hA
    refine ⟨hA.some, ⟨hA.some_mem, by simp [hA]⟩, ?_⟩
    rintro y ⟨_, hy⟩
    simp only [hA, dif_pos] at hy
    exact (Set.singleton_eq_singleton_iff.1 hy).symm
