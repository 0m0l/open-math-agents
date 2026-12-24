import Mathlib

namespace OMA.S_mo_232945

abbrev V := Bool × Fin 5 × Fin 5

def adj : V → V → Bool
  | (false, x, y), (false, u, z) => x == u && (y == z+1 || z == y+1)
  | (true, x, y), (true, u, z) => x == u && (y == z+2 || z == y+2)
  | (false, x, y), (true, m, c) => y == m*x+c
  | (true, m, c), (false, x, y) => y == m*x+c

def route (t : V) : V → List V → Prop
  | v, [] => v = t
  | v, w :: ws => adj v w = true ∧ route t w ws

def count (t : V) : ℕ → V → Finset V → ℕ
  | 0, v, _ => if v = t then 1 else 0
  | k+1, v, S => ∑ w ∈ S.filter (fun w => adj v w = true), count t k w (S.erase w)

theorem main : ∀ s t : V,
    {l : List V | l.length = 49 ∧ (s :: l).Nodup ∧ route t s l}.ncard =
      count t 49 s (Finset.univ.erase s) := by
  sorry

end OMA.S_mo_232945
