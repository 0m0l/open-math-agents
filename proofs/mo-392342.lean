import OMAStatements.S_mo_392342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty _) (fun _ _ => 1)
    (fun _ => (LipschitzWith.const (1:ℝ)).weaken zero_le_one) id (fun x hx => hx) monotoneOn_id (convexOn_id (convex_Ici 0))
  have e1 : ∀ ε : Fin 1 → Bool, |∑ i, (if ε i then (1 : ℝ) else -1) * 1| = 1 := by
    intro ε; simp; split_ifs <;> simp
  simp only [e1] at this
  simp at this
  norm_num at this
