import OMAStatements.S_mo_380336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v) ?_⟩,
    by decide, ?_⟩
  · intro v w h
    cases v <;> cases w <;> simp_all
  · rintro ⟨c, hc, hadj⟩
    have adj : ∀ i j : Fin 3, c (Sum.inl i) ≠ c (Sum.inr j) := fun i j =>
      hadj _ _ (by simp)
    have a0 := hc (Sum.inl 0)
    have a1 := hc (Sum.inl 1)
    have a2 := hc (Sum.inl 2)
    have b0 := hc (Sum.inr 0)
    have b1 := hc (Sum.inr 1)
    have b2 := hc (Sum.inr 2)
    simp [OMA.S_mo_380336.L] at a0 a1 a2 b0 b1 b2
    have := adj 0 0
    have := adj 0 1
    have := adj 0 2
    have := adj 1 0
    have := adj 1 1
    have := adj 1 2
    have := adj 2 0
    have := adj 2 1
    have := adj 2 2
    omega
