import Mathlib

/-!
# A global reductive decomposition with nonzero canonical curvature

Source: https://mathoverflow.net/questions/215549

Let U be the group of unit quaternions, G = U × U, and H the diagonal copy
of U. The tangent algebra of U consists of the pure imaginary quaternions
with the commutator bracket. Use the complement (2x, x) to the diagonal
tangent algebra. Conjugation by H acts on both coordinates by the same
quaternion conjugation.

The canonical curvature at the identity coset is the negative of the
diagonal projection of the bracket of two elements of the complement.
The exponential image is the graph q ↦ (q², q) and H is the diagonal.
Each is a smooth embedded graph parametrized by its second coordinate.
In these coordinates multiplication is (q, h) ↦ (q²h, qh), whose inverse
sends (a, b) to (ab⁻¹, (ab⁻¹)⁻¹b).
-/

namespace OMA.S_mo_215549

open scoped Quaternion Manifold ContDiff
open NormedSpace

noncomputable section

abbrev U := ↥(Metric.sphere (0 : ℍ) 1)

instance : Fact (Module.finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

def diagonal : Subgroup (U × U) where
  carrier := {p | p.1 = p.2}
  one_mem' := rfl
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (h₁ : a = b) (h₂ : c = d)
    change a * c = b * d
    rw [h₁, h₂]
  inv_mem' := by
    rintro ⟨a, b⟩ (h : a = b)
    change a⁻¹ = b⁻¹
    rw [h]

def slice (q : U) : U × U := (q * q, q)

def factor (p : U × U) : U × U := slice p.1 * (p.2, p.2)

def pure (x : ℍ) : Prop := x.re = 0

noncomputable def horizontal (x : ℍ) : ℍ × ℍ := (x + x, x)

noncomputable def isotropy (x : ℍ) : ℍ × ℍ := (x, x)

noncomputable def adjoint (q : U) (x : ℍ) : ℍ := (q : ℍ) * x * (↑q⁻¹ : ℍ)

noncomputable def bracket (x y : ℍ) : ℍ := x * y - y * x

noncomputable def productBracket (x y : ℍ × ℍ) : ℍ × ℍ :=
  (bracket x.1 y.1, bracket x.2 y.2)

noncomputable def curvature (x y : ℍ) : ℍ :=
  let b := productBracket (horizontal x) (horizontal y)
  0 - (b.2 + b.2 - b.1)

noncomputable def exponentialImage : Set (ℍ × ℍ) :=
  {p | ∃ x, pure x ∧ p = (exp (horizontal x).1, exp (horizontal x).2)}

theorem main :
    LieGroup (𝓡 3) ω U ∧
    CompactSpace ((U × U) ⧸ diagonal) ∧
    IsClosed (diagonal : Set (U × U)) ∧
    (∀ x : ℍ, x ∈ (mvfderiv (𝓡 3) ((↑) : U → ℍ) (1 : U)).range ↔ pure x) ∧
    (∀ a b : ℍ, pure a → pure b →
      ∃! p : ℍ × ℍ, pure p.1 ∧ pure p.2 ∧ horizontal p.1 + isotropy p.2 = (a, b)) ∧
    (∀ (q : U) (x : ℍ), pure x → pure (adjoint q x) ∧
      horizontal (adjoint q x) =
        (adjoint q (horizontal x).1, adjoint q (horizontal x).2)) ∧
    exponentialImage = Set.range (fun q : U => (((slice q).1 : ℍ), (q : ℍ))) ∧
    ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ω slice ∧
    ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ω (fun q : U => (q, q)) ∧
    (∃ F : (U × U) ≃ₘ^ω⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯ (U × U),
      ∀ p, F p = factor p) ∧
    (∃ x y : ℍ, pure x ∧ pure y ∧ curvature x y ≠ 0) ∧
    (∃ p q : ℍ × ℍ, p ∈ exponentialImage ∧ q ∈ exponentialImage ∧
      p * q ∉ exponentialImage) := by
  sorry

end

end OMA.S_mo_215549
