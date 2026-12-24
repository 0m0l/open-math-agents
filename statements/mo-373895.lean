import Mathlib

/-! # What does go wrong in Cellular homology if one considers projective limits of celullar complexes instead of CW-complexes?
https://mathoverflow.net/questions/373895
-/
namespace OMA.S_mo_373895

noncomputable section
abbrev X := Set.Icc (0 : ℝ) 1
def vertex (n : ℕ) : X := ⟨1 / ((n : ℝ) + 1), by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    norm_num⟩
def p : X := ⟨0, by simp⟩
def K (n : ℕ) : Set X := {x | x ≤ vertex n}
def q (n : ℕ) (x : X) : X := max (vertex n) x
abbrev Stage (n : ℕ) := ↥(Set.range (q n))
abbrev Limit := {z : (n : ℕ) → Stage n // ∀ n, q n (z (n+1)).val = (z n).val}
def V := insert p (Set.range vertex)

noncomputable def boundary (n : ℕ) : V →₀ ℤ :=
  Finsupp.single ⟨vertex n, Or.inr ⟨n, rfl⟩⟩ 1 -
    Finsupp.single ⟨vertex (n+1), Or.inr ⟨n+1, rfl⟩⟩ 1
noncomputable def cycle : V →₀ ℤ :=
  Finsupp.single ⟨p, Or.inl rfl⟩ 1 -
    Finsupp.single ⟨vertex 0, Or.inr ⟨0, rfl⟩⟩ 1

/-- The quotients collapse the interval K n to a point. The finite interval
subdivisions supply edges from vertex (n+1) to vertex n. Adding the limiting
vertex does not make its difference with vertex 0 a finite cellular boundary,
although they are joined by a path in the limit. -/
theorem main :
    (∀ n, IsCompact (K n) ∧ IsConnected (K n) ∧ K (n+1) ⊆ K n) ∧
    (⋂ n, K n) = {p} ∧
    (∀ n x y, q n x = q n y ↔ x = y ∨ (x ∈ K n ∧ y ∈ K n)) ∧
    (∃ h : X ≃ₜ Limit, ∀ x n, ((h x).val n).val = q n x) ∧
    Joined p (vertex 0) ∧
    cycle.sum (fun _ a => a) = 0 ∧
    cycle ∉ Submodule.span ℤ (Set.range boundary) := by sorry

end
end OMA.S_mo_373895
