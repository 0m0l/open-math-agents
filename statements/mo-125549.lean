import Mathlib

/-! https://mathoverflow.net/questions/125549 asks whether every spinor-positive
isometry of a standard even unimodular lattice is a product of reflections in
integral vectors of square −2. The answer is negative on the orthogonal sum
of two hyperbolic planes. Each index of the two coordinate pairs describes
one plane with hyperbolic Gram matrix. Two integral vectors of square +2
give a product of reflections of spinor sign +1 preserving the lattice,
and no list of integral vectors of square −2 gives that product. The
MathOverflow page lists no answer.
Credit: @mjkang-estrella -/
namespace OMA.S_mo_125549

abbrev V (R : Type) := (Fin 2 → R) × (Fin 2 → R)

noncomputable def form (x y : V ℝ) : ℝ :=
  ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)

def embed (x : V ℤ) : V ℝ :=
  (fun i ↦ x.1 i, fun i ↦ x.2 i)

def lattice : Set (V ℝ) := Set.range embed

noncomputable def reflect (w x : V ℝ) : V ℝ :=
  x - (2 * form x w / form w w) • w

noncomputable def action (ws : List (V ℝ)) (x : V ℝ) : V ℝ :=
  ws.foldr reflect x

theorem main :
    ∃ S T : V ℝ, S ∈ lattice ∧ T ∈ lattice ∧ form S S = 2 ∧ form T T = 2 ∧
      action [S, T] '' lattice = lattice ∧
      ¬ ∃ roots : List (V ℝ), (∀ w ∈ roots, w ∈ lattice ∧ form w w = -2) ∧
        action roots = action [S, T] := by sorry

end OMA.S_mo_125549
