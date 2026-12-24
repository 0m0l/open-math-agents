import OMAStatements.S_mo_198168
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_198168.main := by
  intro R _ C A _ _ _ _ dC dA res cupC cupA dSquared resSurj resD resCup leibniz p q α β closedCup
  obtain ⟨x, rfl⟩ := resSurj p α
  obtain ⟨y, rfl⟩ := resSurj q β
  refine ⟨x, y, rfl, rfl, ?_⟩
  intro u
  have hu : u = dC (p + q) (cupC p q x y) := (leibniz p q x y).symm
  refine ⟨hu, ?_, ?_, fun x' y' hx' hy' => ?_⟩
  · rw [hu, resD, resCup, closedCup]
  · rw [hu, dSquared]
  · refine ⟨cupC p q x y - cupC p q x' y', ?_, ?_⟩
    · rw [map_sub, resCup, resCup, hx', hy', sub_self]
    · rw [← leibniz p q x' y', hu, map_sub]
