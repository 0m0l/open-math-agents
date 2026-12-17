import OMAReductions.R_mo_515627_R1

open OMA.S_mo_515627

private theorem shift_walk {V : Type*} (w : V → V → ℝ) (p : V → ℝ) (l : List V) (x y : V) :
    walkCost (shifted w p) x l y =
    walkCost w x l y + p x + p y + 2 * (l.map p).sum := by
  induction l generalizing x with
  | nil => simp [walkCost, shifted]
  | cons z zs ih =>
    simp only [walkCost, shifted, List.map_cons, List.sum_cons]
    rw [ih]
    ring

private theorem shift_route {V : Type*} (w : V → V → ℝ) (p : V → ℝ) (U : List V)
    (r : Route V) (hr : r.vertices.Perm U) :
    r.cost (shifted w p) = r.cost w + 2 * (U.map p).sum - p r.start - p r.finish := by
  have hc := (hr.map p).sum_eq
  simp [Route.vertices] at hc
  change walkCost (shifted w p) _ _ _ = _
  rw [shift_walk, ← hc]
  simp [Route.cost]
  ring

theorem OMA.solution : OMA.R_mo_515627_R1.H2 := by
  intro V U w a r
  let p := fun v => -w a v
  have h (q : Route V) (hq : q.vertices.Perm U) :
      q.cost (shifted w p) = completion w a q + 2 * (U.map p).sum := by
    rw [shift_route _ _ U _ hq]
    simp [completion,p]
    ring
  constructor <;> rintro ⟨hr,hh⟩ <;> refine ⟨hr,fun q hq => ?_⟩
  · have hc := hh q hq
    change r.cost (shifted w p) ≤ q.cost (shifted w p) at hc
    rw [h r hr, h q hq] at hc
    linarith
  · change r.cost (shifted w p) ≤ q.cost (shifted w p)
    rw [h r hr, h q hq]
    exact add_le_add_left (hh q hq) _
