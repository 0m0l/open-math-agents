import Mathlib

universe u
namespace OMA.S_mo_86859

/-- Graph Coloring - searching for some interesting problems (the 2COL problem).
Source: https://mathoverflow.net/questions/86859 -/
theorem main : ∀ {V : Type u} (G : SimpleGraph V),
    G.Colorable 2 ↔ ∀ (v : V) (p : G.Walk v v), Even p.length := by
  sorry

end OMA.S_mo_86859
