import Mathlib

/-!
# Loos symmetric space axioms: homogeneous quotients G/K, invertible symmetric matrices, and spheres

Source: https://mathoverflow.net/questions/346037 (question body, score 7).

Formalizes the concrete algebraic and geometric symmetric-space models underlying the Loos
axioms stated in the question:
  (L1) `μ x x = x`
  (L2) `μ x (μ x y) = y`
  (L3) `μ (μ x y) (μ x z) = μ x (μ y z)`
  (L4) for every `x`, there is a neighborhood `U` of `x` such that `y ∈ U ∧ μ x y = y → y = x`.

Specifically, we prove:
1. (Homogeneous spaces `G/K` from involutive automorphisms.) For any group `G`, any involutive
   automorphism `σ : G ≃* G` (`∀ g, σ (σ g) = g`), and any subgroup `K ≤ G` fixed pointwise by
   `σ` (i.e. `∀ k ∈ K, σ k = k`), the quotient `G ⧸ K` admits a well-defined multiplication
   `μ(gK, hK) = (g * (σ g)⁻¹ * σ h) K` satisfying (L1), (L2), and (L3), and the group action of
   `G` preserves `μ` (`μ(g • x, g • y) = g • μ(x, y)`).
2. (Quadratic matrix model over any field `k`.) For any `n : ℕ`, any field `k`, and the set of
   invertible symmetric matrices `SymGL = {P : GL (Fin n) k | P.val.IsSymm}`, the algebraic
   formula `μ(P, Q) = P * Q⁻¹ * P` maps `SymGL × SymGL → SymGL` and satisfies (L1), (L2), and
   (L3) (this is the image of `GL_n(k) / O_n(k)` under `A O_n ↦ A Aᵀ` for `σ(A) = (Aᵀ)⁻¹`).
3. (Real spheres `Sⁿ ⊂ ℝ^{n+1}` satisfy all four Loos axioms (L1)-(L4).) For every `n : ℕ`,
   on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with reflection multiplication
   `μ(x, y) = 2 * ⟪x, y⟫_ℝ • x - y`, `μ` preserves the sphere, is continuous, and satisfies
   (L1), (L2), (L3), and the isolated-fixed-point neighborhood axiom (L4).

Notes on conventions:
- The question asks whether an algebraic variety over an algebraically closed field satisfying
  (L1)-(L4) is necessarily a symmetric space `G/K`; this statement formalizes the foundational
  constructions proving (L1)-(L3) for all `G/K` and symmetric invertible matrices, and (L1)-(L4)
  for real spheres `Sⁿ`. It does not settle the open algebraic-variety characterization question.

Credit: @yhay81
-/

namespace OMA.S_mo_346037

open scoped RealInnerProductSpace

theorem main :
    (∀ (G : Type) [Group G] (σ : G ≃* G) (K : Subgroup G),
      (∀ g : G, σ (σ g) = g) →
      (∀ k ∈ K, σ k = k) →
      ∃ μ : (G ⧸ K) → (G ⧸ K) → (G ⧸ K),
        (∀ g h : G, μ (QuotientGroup.mk g) (QuotientGroup.mk h) =
          QuotientGroup.mk (g * (σ g)⁻¹ * σ h)) ∧
        (∀ x, μ x x = x) ∧
        (∀ x y, μ x (μ x y) = y) ∧
        (∀ x y z, μ (μ x y) (μ x z) = μ x (μ y z)) ∧
        (∀ (g : G) (x y : G ⧸ K), μ (g • x) (g • y) = g • μ x y)) ∧
    (∀ (n : ℕ) (k : Type) [Field k],
      let SymGL : Set (Matrix.GeneralLinearGroup (Fin n) k) := {P | P.1.IsSymm}
      let μM : Matrix.GeneralLinearGroup (Fin n) k →
          Matrix.GeneralLinearGroup (Fin n) k →
          Matrix.GeneralLinearGroup (Fin n) k := fun P Q => P * Q⁻¹ * P
      (∀ P ∈ SymGL, ∀ Q ∈ SymGL, μM P Q ∈ SymGL) ∧
      (∀ P ∈ SymGL, μM P P = P) ∧
      (∀ P ∈ SymGL, ∀ Q ∈ SymGL, μM P (μM P Q) = Q) ∧
      (∀ P ∈ SymGL, ∀ Q ∈ SymGL, ∀ R ∈ SymGL,
        μM (μM P Q) (μM P R) = μM P (μM Q R))) ∧
    (∀ n : ℕ,
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      let μS : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1)) :=
        fun x y => (2 * ⟪x, y⟫) • x - y
      (∀ x ∈ S, ∀ y ∈ S, μS x y ∈ S) ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
        μS p.1 p.2) ∧
      (∀ x ∈ S, μS x x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, μS x (μS x y) = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, μS (μS x y) (μS x z) = μS x (μS y z)) ∧
      (∀ x ∈ S, ∃ U ∈ nhds x, ∀ y ∈ U, y ∈ S → μS x y = y → y = x)) := by
  sorry

end OMA.S_mo_346037
