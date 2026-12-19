import Mathlib
/-! # Is the canonical map from U(C(β𝔻))/U₀(C(β𝔻)) to K₁(C(β𝔻)) onto?
Source: MathOverflow question 223384
The open unit disk is the complex metric ball of radius one about zero.
The target is topological K₁, expressed by stable connected components of invertible matrices.
Every invertible matrix over C(β𝔻) must, after adjoining an identity block,
lie in the same connected component as a diagonal matrix with a scalar unit first
and ones elsewhere. This is surjectivity of the canonical map on components. -/
namespace OMA.S_mo_223384

theorem main :
    let A := ContinuousMap (StoneCech ↥(Metric.ball (0 : ℂ) 1)) ℂ
    ∀ (n : ℕ) (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) A)ˣ),
      ∃ (u : Aˣ) (k : ℕ),
        Matrix.fromBlocks (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
            0 0 (1 : Matrix (Fin k) (Fin k) A) ∈
          connectedComponentIn
            {M : Matrix (Fin (n + 1) ⊕ Fin k) (Fin (n + 1) ⊕ Fin k) A |
              IsUnit M}
            (Matrix.diagonal
              (fun i => if i = Sum.inl (0 : Fin (n + 1)) then (u : A) else 1)) := by
  sorry

end OMA.S_mo_223384