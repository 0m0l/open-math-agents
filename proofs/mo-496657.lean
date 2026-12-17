import OMAStatements.S_mo_496657
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  intro M _ ⟨m, hm⟩ k
  have hk : m - (m - k) = k := by ring
  constructor
  intro a b
  have key : ∀ j (e : m - (m - k) = j) (a b : M j), a = b := by
    intro j e
    subst e
    intro a b
    exact DirectSum.of_injective (β := fun n : ℤ => M (m - n)) (m - k) (Subsingleton.elim _ _)
  exact key k hk a b
