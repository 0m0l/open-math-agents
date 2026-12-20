import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H3_R1
import Mathlib

/-!
Two-stage split of the Q₇ rooted-pair bound.

* **H1 (Stage 1):** every induced path in `Hypercube 7` has length ≤ 50.
* **H2 (Stage 2):** no rooted induced pair with both arms ≤ 50 and total length ≥ 98
  (the four candidates `(50,50)`, `(50,49)`, `(50,48)`, `(49,49)` and swaps).

  Stage 2 must clear only the non-start vertices of `leftWalk` in `free₀` (not neighbors)
  and allow all 7 axes on the right-hand walk (no S₇ canonicity).
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1
open SimpleGraph SnakeInBox

/-- Stage 1: Q₇ snake ceiling. -/
def H1 : Prop :=
  ∀ {a b : Finset (Fin 7)} (p : (Hypercube 7).Walk a b),
    p.IsPath → p.toSubgraph.IsInduced → p.length ≤ 50

/-- Stage 2: under the Stage 1 caps, no pair reaches total length 98. -/
def H2 : Prop :=
  ∀ u v : ℕ, u ≤ 50 → v ≤ 50 → u + v ≥ 98 →
    ¬ ∃ s a b : Finset (Fin 7),
      ∃ leftWalk : (Hypercube 7).Walk s a,
      ∃ rightWalk : (Hypercube 7).Walk s b,
        leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧
        rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧
        leftWalk.length = u ∧ rightWalk.length = v ∧
        (∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s)

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1.H1 := by
  intro hCap hPair u v hExists
  obtain ⟨s, a, b, leftWalk, rightWalk, hp, hip, hq, hiq, rfl, rfl, hdisj⟩ := hExists
  have hu : leftWalk.length ≤ 50 := hCap leftWalk hp hip
  have hv : rightWalk.length ≤ 50 := hCap rightWalk hq hiq
  by_contra! hLarge
  exact hPair leftWalk.length rightWalk.length hu hv (by omega)
    ⟨s, a, b, leftWalk, rightWalk, hp, hip, hq, hiq, rfl, rfl, hdisj⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1
