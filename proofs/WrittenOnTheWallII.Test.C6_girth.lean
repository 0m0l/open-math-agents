import FormalConjectures.WrittenOnTheWallII.Test

-- Credit: @science-prince (shorter proof)

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_girth := by
  have h := cycleGraph.isCycle_cycle (n := 3)
  obtain ⟨a, p, hp, e⟩ := exists_girth_eq_length.2 (· _ h)
  exact eq_of_le_of_not_lt (by simpa using h.girth_le_length) fun l =>
    hp.1.2 ((by decide +kernel : ∀ a (p : {p : (cycleGraph 6).Walk a a // p.length < 6}),
      p.1.edges.Nodup → p.1 = nil) a ⟨p, e ▸ l⟩ hp.1.1.1)
