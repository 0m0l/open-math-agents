import Mathlib

/-!
# Upper bound for the number of facets of a 0/1 polytope
Source: https://mathoverflow.net/questions/506150

Represent each face by its incident vertex indices: a supporting linear inequality
is tight exactly at those vertices. Facets are maximal proper faces, including
when the convex hull is not full dimensional. A bound in terms of the number
of vertices alone is the middle binomial coefficient.
-/
namespace OMA.S_mo_506150

 def properFace {n d : ℕ} (v : Fin n → Fin d → ℝ) (s : Finset (Fin n)) : Prop :=
  s ≠ Finset.univ ∧ ∃ (a : Fin d → ℝ) (b : ℝ),
    (∀ i, (∑ j, a j * v i j) ≤ b) ∧
    ∀ i, i ∈ s ↔ (∑ j, a j * v i j) = b

noncomputable def facets {n d : ℕ} (v : Fin n → Fin d → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun s => properFace v s ∧
    ∀ t, properFace v t → s ⊆ t → s = t)

theorem main : ∀ {n d : ℕ} (v : Fin n → Fin d → ℝ), Function.Injective v →
    (∀ i j, v i j = 0 ∨ v i j = 1) → (facets v).card ≤ n.choose (n / 2) := by
  sorry

end OMA.S_mo_506150
