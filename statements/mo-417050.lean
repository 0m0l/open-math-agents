import Mathlib

/-!
# Reduced Voronoi diagram
Source: https://mathoverflow.net/questions/417050
Credit: @Aryan-Poonacha
Ask: Isn't the reduced cell just equivalent to:

$$
a_{j|i} := \bigcap_{m \neq j,k,l} H_{j < m} \text{ ?}
$$
Omitted: Questions 2–4 on the circumcenter, triangulation membership and union versus intersection.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are my own.
The reduced cell is the ordinary cell on the sites left after deleting k and l.
The halfspaces use the strict distance comparison indicated by the subscript j < m.
-/
namespace OMA.S_mo_417050

open Set

theorem main : ∀ {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d))
    (j k l : Fin n) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l),
    let H := fun m : Fin n =>
      {x : EuclideanSpace ℝ (Fin d) | dist x (v j) < dist x (v m)}
    {x : EuclideanSpace ℝ (Fin d) |
      ∀ m ∈ (Set.univ \ ({k, l} : Set (Fin n))), m ≠ j → x ∈ H m} =
      ⋂ m ∈ {m : Fin n | m ≠ j ∧ m ≠ k ∧ m ≠ l}, H m := by
  sorry

end OMA.S_mo_417050
