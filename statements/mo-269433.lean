import Mathlib

/-!
# MathOverflow 269433: Elliptic operator applied to the distance function

Source: https://mathoverflow.net/questions/269433
Credit: @YevhenDiachenko0

For a matrix field `A` on `ℝ^n` with smooth coefficients that is symmetric and uniformly elliptic
(`⟨v, A(x) w⟩ ≤ Λ |v| |w|` and `⟨v, A(x) v⟩ ≥ λ |v|^2` for all `x, v, w`), put `Δ_A u = div(A ∇u)`, and let
`ρ(x) = |x|` be the distance to the origin.  The question: is there an estimate
`Δ_A ρ ≤ K₁ / ρ + K₂` on `ℝ^n \ {0}` with constants `K₁, K₂` depending only on `n`, `λ`, `Λ`?
We state it as: for every `n ≥ 1` and `λ, Λ > 0` there are `K₁, K₂` that work for every such `A`.
Conventions: `ℝ^n` is `EuclideanSpace ℝ (Fin n)`; smoothness is `C^∞` of every entry; `div(A ∇ρ)` is the
coordinate expression `∑_i ∂_i (∑_j a_ij ∂_j ρ)`, with partial derivatives taken as Fréchet derivatives in
the directions of the standard basis vectors.
-/

namespace OMA.S_mo_269433

/-- `div(A ∇ρ)(x) = ∑_i ∂_i (∑_j a_ij ∂_j ρ)(x)` for the distance to the origin `ρ(z) = |z|`
(Euclidean norm); `∂_i` is the partial derivative in the direction of the `i`-th standard basis vector. -/
noncomputable def divAGradDist (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
      ∑ j, A y i j *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y (EuclideanSpace.single j 1))
    x (EuclideanSpace.single i 1)

theorem main : ∀ (n : ℕ) (lam Lam : ℝ), 1 ≤ n → 0 < lam → 0 < Lam →
    ∃ K₁ K₂ : ℝ, ∀ A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => A x i j)) →
      (∀ x, (A x).IsSymm) →
      (∀ x (v w : EuclideanSpace ℝ (Fin n)),
        ∑ i, ∑ j, v i * A x i j * w j ≤ Lam * ‖v‖ * ‖w‖) →
      (∀ x (v : EuclideanSpace ℝ (Fin n)),
        lam * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, v i * A x i j * v j) →
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → divAGradDist n A x ≤ K₁ / ‖x‖ + K₂ := by
  sorry

end OMA.S_mo_269433
