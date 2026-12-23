import Mathlib

/-!
# Maximal symmetry of affine connections: affine vector fields
Source: https://mathoverflow.net/questions/315929

For a pseudo-Riemannian manifold of dimension `n` with Levi-Civita connection, "maximally symmetric"
means `n(n+1)/2` Killing vectors. The asker asks whether this statement holds for an affine manifold,
allowing torsion and non-metricity. The symmetries of a connection `∇` are the affine vector fields
`X`, those with `L_X ∇ = 0`.

Local coordinates: a connection on an open set `U ⊆ ℝⁿ` is given by Christoffel symbols
`Γ x k i j` (`∇_{∂_i} ∂_j = Σ_k Γ^k_{ij} ∂_k`), arbitrary (no symmetry in `i j`, so any torsion, and
no compatibility with a metric, so any non-metricity). A vector field `X` is affine iff
`(L_X Γ)^k_{ij} = ∂_i ∂_j X^k + X^l ∂_l Γ^k_{ij} - Γ^l_{ij} ∂_l X^k + Γ^k_{lj} ∂_i X^l + Γ^k_{il} ∂_j X^l = 0`
(the coordinate form of `[X, ∇_Y Z] = ∇_{[X,Y]} Z + ∇_Y [X,Z]`).

Claim (`main`): for every `n`:
1. on every open connected `U` and for every `C¹` connection `Γ` on it, any family of `N` affine vector
   fields that is linearly independent over `ℝ` as functions on `U` has `N ≤ n(n+1)`;
2. this is sharp, and so strictly above the Riemannian value `n(n+1)/2` for `n ≥ 1`: the flat
   connection on `ℝⁿ` has `n(n+1)` linearly independent affine vector fields.
So for affine manifolds the maximal number of symmetries is `n(n+1)`, not `n(n+1)/2`.
-/

namespace OMA.S_mo_315929

/-- Partial derivative `∂_i f (x)`. -/
noncomputable def pd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- `X` is a `C²` vector field on `U` with `L_X ∇ = 0` on `U`, where `∇` has Christoffel symbols `Γ`. -/
def IsAffineVF {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (U : Set (Fin n → ℝ))
    (X : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ 2 X U ∧ ∀ x ∈ U, ∀ i j k : Fin n,
    pd (fun y => pd (fun z => X z k) j y) i x
      + ∑ l, X x l * pd (fun y => Γ y k i j) l x
      - ∑ l, Γ x l i j * pd (fun y => X y k) l x
      + ∑ l, Γ x k l j * pd (fun y => X y l) i x
      + ∑ l, Γ x k i l * pd (fun y => X y l) j x = 0

theorem main : ∀ n : ℕ,
    (∀ (U : Set (Fin n → ℝ)) (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ),
      IsOpen U → IsPreconnected U → (∀ k i j, ContDiffOn ℝ 1 (fun x => Γ x k i j) U) →
      ∀ (N : ℕ) (X : Fin N → (Fin n → ℝ) → Fin n → ℝ),
        (∀ m, IsAffineVF Γ U (X m)) →
        (∀ c : Fin N → ℝ, (∀ x ∈ U, ∑ m, c m • X m x = 0) → c = 0) →
        N ≤ n * (n + 1)) ∧
    (∃ (X : Fin (n * (n + 1)) → (Fin n → ℝ) → Fin n → ℝ),
        (∀ m, IsAffineVF (fun _ _ _ _ => 0) Set.univ (X m)) ∧
        (∀ c : Fin (n * (n + 1)) → ℝ, (∀ x, ∑ m, c m • X m x = 0) → c = 0)) := by
  sorry

end OMA.S_mo_315929
