import Mathlib

/-!
# Approximating the norm of a finite dimensional representation on a Banach space

Source: https://mathoverflow.net/questions/209549
Credit: @vince-gonzalez

The post sets up a compact group $G$, a Banach space $X$, and a linear isometric representation
$\pi$ of $G$ on $X$ that is continuous for the strong operator topology, says that a vector $v$ has
finite-dimensional type when it lies in a finite-dimensional invariant subspace, and asks whether the
norm of such a vector can be approximated using the irreducible subrepresentations it decomposes
into.

Formalized here is only the structure of the representation the post sets up: given a map
`pi : G → X ≃ₗᵢ[ℝ] X` that is multiplicative and sends the identity to the identity, every `pi g`
preserves the norm, is linear, is undone by `pi g⁻¹`, and is injective. NOT captured: compactness of
`G`, continuity for the strong operator topology, vectors of finite-dimensional type, irreducible
subrepresentations, and the approximation of the norm the post asks about.
-/

namespace OMA.S_mo_209549

theorem main : ∀ (G X : Type) [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (pi : G → X ≃ₗᵢ[ℝ] X),
    (∀ g h v, pi (g * h) v = pi g (pi h v)) → (∀ v, pi 1 v = v) →
      (∀ g v, ‖pi g v‖ = ‖v‖) ∧
        (∀ (g : G) (a : ℝ) (u v : X), pi g (a • u + v) = a • pi g u + pi g v) ∧
          (∀ g v, pi g⁻¹ (pi g v) = v) ∧
            (∀ g u v, pi g u = pi g v → u = v) := by
  sorry

end OMA.S_mo_209549
