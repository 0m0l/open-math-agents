import Mathlib

/-!
# The discrete integral operator and the filter of a nullspace consistent SBP operator

Source: https://arxiv.org/abs/2003.03889, Lemmas 3.6, 3.10 and 3.12 (Hendrik Ranocha and
Jan Nordström, "A New Class of A Stable Summation by Parts Time Integration Schemes with Strong
Initial Conditions")

Let D be a nullspace consistent first derivative SBP operator on s grid points, with quadrature
matrix M and boundary interpolation vectors t_L, t_R, and put V_0 = ker t_L^T and V_1 = im D.

* Lemma 3.6: D maps V_0 bijectively onto V_1.
* Lemma 3.10: for a basis vector o of ker D^*, where D^* = M^{-1} D^T M is the adjoint of D with
  respect to the scalar product induced by M, the filter F = I - o o^* / ||o||_M^2 is the
  orthogonal projection onto V_1 = im D for that scalar product, and it is symmetric and positive
  semidefinite for that scalar product.
* Lemma 3.12: if J : V_1 → V_0 is the inverse of D : V_0 → V_1, then D J F = F, and the solution
  u = u_0 1 + J F f of the scheme (27) satisfies D u = F f.

Modelling notes.

* Grid functions are vectors `Fin s → ℝ`, operators are real `s × s` matrices.
* Definition 2.1 of the paper asks D, t_L, t_R to be accurate of some order p. Only the
  consequences for constants enter the three lemmas, so `IsSBP` records exactly those: D 1 = 0
  (Remark 2.5) and t_L^T 1 = t_R^T 1 = 1 (used in equation (19)). The statement therefore covers
  every order p.
* By Lemma 3.2 of the paper ker D^* is one dimensional, and o is a fixed but arbitrary basis vector
  of it (Definition 3.3); here o ranges over all nonzero vectors of ker D^*.
* Orthogonal projection onto V_1 is spelled out as: F is idempotent, F is self-adjoint for the
  scalar product of M (that is, M F = F^T M), and the vectors fixed by F are exactly those of
  im D.
* The inverse J is only defined on V_1. It is modelled by an arbitrary map J on all grid functions
  with J (D v) = v for every v in V_0, which pins it down on V_1 by Lemma 3.6; since F maps into
  V_1, the vector J (F f) does not depend on the values of J elsewhere.
-/

namespace OMA.S_arxiv_2003_03889

open Matrix

/-- A first derivative SBP operator (Definition 2.1): `M` is symmetric positive definite, the SBP
property (2) `M D + (M D)^T = t_R t_R^T - t_L t_L^T` holds, and the operators are exact for
constants, that is `D 1 = 0` and `t_L^T 1 = t_R^T 1 = 1`. -/
def IsSBP {s : ℕ} (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ) : Prop :=
  M.PosDef ∧
  M * D + (M * D)ᵀ = vecMulVec tR tR - vecMulVec tL tL ∧
  D *ᵥ 1 = 0 ∧ tL ⬝ᵥ 1 = 1 ∧ tR ⬝ᵥ 1 = 1

/-- Nullspace consistency (Definition 2.4): the kernel of `D` is spanned by the constant grid
function `1`. -/
def NullspaceConsistent {s : ℕ} (D : Matrix (Fin s) (Fin s) ℝ) : Prop :=
  LinearMap.ker D.mulVecLin = Submodule.span ℝ {1}

/-- The adjoint `D^* = M^{-1} D^T M` of `D` for the scalar product induced by `M` (Section 3). -/
noncomputable def adjoint {s : ℕ} (M D : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  M⁻¹ * Dᵀ * M

/-- The projection/filter operator `F = I - o o^* / ||o||_M^2` of equation (25), where
`o^* = o^T M` and `||o||_M^2 = o^T M o`. -/
noncomputable def filter {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) (o : Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  1 - (1 / (o ⬝ᵥ M *ᵥ o)) • (vecMulVec o o * M)

theorem main : ∀ (s : ℕ) (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ),
    IsSBP D M tL tR → NullspaceConsistent D →
    Set.BijOn (fun v => D *ᵥ v) {v | tL ⬝ᵥ v = 0} (Set.range fun v => D *ᵥ v) ∧
    ∀ o : Fin s → ℝ, o ≠ 0 → adjoint M D *ᵥ o = 0 →
      (filter M o * filter M o = filter M o ∧
        M * filter M o = (filter M o)ᵀ * M ∧
        (∀ u, filter M o *ᵥ u = u ↔ u ∈ Set.range fun v => D *ᵥ v) ∧
        ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ (filter M o *ᵥ u)) ∧
      ∀ J : (Fin s → ℝ) → (Fin s → ℝ), (∀ v, tL ⬝ᵥ v = 0 → J (D *ᵥ v) = v) →
        (∀ f, D *ᵥ J (filter M o *ᵥ f) = filter M o *ᵥ f) ∧
        ∀ (u₀ : ℝ) (f u : Fin s → ℝ),
          u = u₀ • 1 + J (filter M o *ᵥ f) → D *ᵥ u = filter M o *ᵥ f := by
  sorry

end OMA.S_arxiv_2003_03889
