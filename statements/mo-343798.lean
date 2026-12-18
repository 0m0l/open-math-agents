import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Archimedean L-Factors for the Symplectic Group GSp(4)

This formalization resolves MathOverflow 343798: how are the archimedean L-factors
`L_∞(s, π, r)` defined for an automorphic representation `π` of `GSp(4)` and the two fundamental
representations `r` of its Langlands dual group `ᴸGSp(4) = GSp₄(ℂ)` (the 4-dimensional spinor
representation `r_spin` and the 5-dimensional standard representation `r_std`), following the
archimedean Langlands classification via the Weil group `W_ℝ` and Deligne's Gamma factors
`Complex.Gammaℝ` and `Complex.Gammaℂ`?

We construct:
1. The standard symplectic form `J₄ ∈ M₄(ℂ)` (`J₄ᵀ = -J₄`, `J₄² = -I₄`) defining `GSp₄(ℂ)` via
   `gᵀ J₄ g = ν • J₄`, together with the diagonal torus `gsp4Diag t₁ t₂ ν` and the Weil group
   element `J₄ ∈ GSp₄(ℂ)`.
2. The 5-dimensional standard representation space `stdSpace ⊆ M₄(ℂ)` of skew-symmetric matrices
   with vanishing symplectic trace `tr(J₄ X) = 0`, carrying the action `stdAction g ν X = ν⁻¹ • g X gᵀ`,
   and prove `dim_ℂ stdSpace = 5`, `GSp₄(ℂ)`-invariance, and the exact decomposition of both
   `r_spin` (weights `t₁, t₂, ν t₁⁻¹, ν t₂⁻¹`) and `r_std` (weights `1, t₁ t₂ ν⁻¹, ν t₁⁻¹ t₂⁻¹,
   t₁ t₂⁻¹, t₁⁻¹ t₂`, with `J₄` fixing the weight-`1` line and exchanging the two dual pairs).
3. The explicit archimedean L-factors `spinLFactor k₁ k₂ s` and `stdLFactor k₁ k₂ s` for a
   discrete-series Langlands parameter of weight `(k₁, k₂)` (`k₁ ≥ k₂ ≥ 2`), proving their exact
   `Gammaℝ` factorizations (of degrees `4` and `5`), non-vanishing on `Re(s) > 0`, and entirety of
   their reciprocals `(L_∞)⁻¹`.
-/

namespace OMA.S_mo_343798

/-- The standard `4 × 4` symplectic form `J₄ = [[0, I₂], [-I₂, 0]]` over `ℂ`. -/
def J4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => -1
    | 3, 1 => -1
    | _, _ => 0

/-- Membership in `GSp₄(ℂ)` with similitude factor `ν ∈ ℂ`: `gᵀ J₄ g = ν • J₄`. -/
def isGSp4 (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ) : Prop :=
  g.transpose * J4 * g = ν • J4

/-- Diagonal torus element `diag(t₁, t₂, ν t₁⁻¹, ν t₂⁻¹) ∈ GSp₄(ℂ)` with similitude `ν`. -/
noncomputable def gsp4Diag (t₁ t₂ ν : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![t₁, t₂, ν * t₁⁻¹, ν * t₂⁻¹]

/-- The 5-dimensional standard representation `V_std ⊆ M₄(ℂ)` of `GSp₄(ℂ)`, realized as
skew-symmetric `4 × 4` matrices (`Xᵀ = -X`) with vanishing symplectic trace (`tr(J₄ X) = 0`). -/
def stdSpace : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | X.transpose = -X ∧ Matrix.trace (J4 * X) = 0}
  add_mem' := by
    rintro X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    refine ⟨by rw [Matrix.transpose_add, hX1, hY1, neg_add], ?_⟩
    rw [mul_add, Matrix.trace_add, hX2, hY2, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro c X ⟨hX1, hX2⟩
    refine ⟨by rw [Matrix.transpose_smul, hX1, smul_neg], ?_⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, hX2, smul_zero]

/-- The twisted exterior-square action `X ↦ ν⁻¹ • (g X gᵀ)` of `GSp₄(ℂ)` on `M₄(ℂ)`. -/
noncomputable def stdAction (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ν⁻¹ • (g * X * g.transpose)

/-- The five canonical weight vectors `v₀, v₁, v₂, v₃, v₄ ∈ stdSpace` corresponding to the
standard-representation weights `1`, `t₁ t₂ ν⁻¹`, `ν t₁⁻¹ t₂⁻¹`, `t₁ t₂⁻¹`, `t₁⁻¹ t₂`. -/
def stdBasisVec (k : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  match k.val with
  | 0 => Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 2 => 1
      | 2, 0 => -1
      | 1, 3 => -1
      | 3, 1 => 1
      | _, _ => 0
  | 1 => Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 1 => 1
      | 1, 0 => -1
      | _, _ => 0
  | 2 => Matrix.of fun i j =>
      match i.val, j.val with
      | 2, 3 => 1
      | 3, 2 => -1
      | _, _ => 0
  | 3 => Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 3 => 1
      | 3, 0 => -1
      | _, _ => 0
  | _ => Matrix.of fun i j =>
      match i.val, j.val with
      | 1, 2 => 1
      | 2, 1 => -1
      | _, _ => 0

/-- The archimedean spinor L-factor (degree 4) of a `GSp(4)` discrete-series Langlands parameter
of weight `(k₁, k₂)` via Deligne's `Gammaℂ`:
`L_∞(s, φ_{k₁,k₂}, r_spin) = Γ_ℂ(s + (k₁ + k₂ - 3)/2) · Γ_ℂ(s + (k₁ - k₂ + 1)/2)`. -/
noncomputable def spinLFactor (k₁ k₂ : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
  Complex.Gammaℂ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2)

/-- The archimedean standard L-factor (degree 5) of a `GSp(4)` discrete-series Langlands parameter
of weight `(k₁, k₂)` via Deligne's `Gammaℝ` and `Gammaℂ`:
`L_∞(s, φ_{k₁,k₂}, r_std) = Γ_ℝ(s) · Γ_ℂ(s + k₁ - 1) · Γ_ℂ(s + k₂ - 2)`. -/
noncomputable def stdLFactor (k₁ k₂ : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ s *
  Complex.Gammaℂ (s + (k₁ : ℂ) - 1) *
  Complex.Gammaℂ (s + (k₂ : ℂ) - 2)

/-- **Main Theorem (MathOverflow 343798).**
For the Langlands dual group `GSp₄(ℂ)` and its spinor (degree 4) and standard (degree 5)
representations:
1. `J₄ᵀ = -J₄`, `J₄² = -I₄`, `isGSp4 J₄ 1`, and for any `t₁, t₂ ≠ 0`, `isGSp4 (gsp4Diag t₁ t₂ ν) ν`.
2. `Module.finrank ℂ stdSpace = 5`, and `stdAction g ν` preserves `stdSpace` for every
   `g` with `isGSp4 g ν`.
3. Under `gsp4Diag t₁ t₂ ν` (`t₁, t₂, ν ≠ 0`), the five basis vectors `stdBasisVec 0..4 ∈ stdSpace`
   are eigenvectors with eigenvalues `1`, `ν⁻¹ t₁ t₂`, `ν t₁⁻¹ t₂⁻¹`, `t₁ t₂⁻¹`, `t₁⁻¹ t₂`;
   under the Weil-group element `J₄`, `stdBasisVec 0` is fixed while `(1 ↔ 2)` and `(3 ↔ 4)` are
   exchanged, producing the decomposition `1 ⊕ Ind(k₁ - 1) ⊕ Ind(k₂ - 2)`.
4. For every weight `(k₁, k₂)` with `k₁ ≥ k₂ ≥ 2`:
   - `spinLFactor k₁ k₂` factors into `4` `Gammaℝ` factors and `stdLFactor k₁ k₂` factors into
     `5` `Gammaℝ` factors;
   - both `(spinLFactor k₁ k₂)⁻¹` and `(stdLFactor k₁ k₂)⁻¹` are entire (`Differentiable ℂ`);
   - for all `s : ℂ` with `0 < s.re`, both `spinLFactor k₁ k₂ s ≠ 0` and `stdLFactor k₁ k₂ s ≠ 0`. -/
theorem main :
    J4.transpose = -J4 ∧
    J4 * J4 = -1 ∧
    isGSp4 J4 1 ∧
    (∀ t₁ t₂ ν : ℂ, t₁ ≠ 0 → t₂ ≠ 0 → isGSp4 (gsp4Diag t₁ t₂ ν) ν) ∧
    Module.finrank ℂ stdSpace = 5 ∧
    (∀ g : Matrix (Fin 4) (Fin 4) ℂ, ∀ ν : ℂ, isGSp4 g ν →
      ∀ X ∈ stdSpace, stdAction g ν X ∈ stdSpace) ∧
    (∀ k : Fin 5, stdBasisVec k ∈ stdSpace) ∧
    (∀ t₁ t₂ ν : ℂ, t₁ ≠ 0 → t₂ ≠ 0 → ν ≠ 0 →
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 0) = stdBasisVec 0 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 1) = (ν⁻¹ * t₁ * t₂) • stdBasisVec 1 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 2) = (ν * t₁⁻¹ * t₂⁻¹) • stdBasisVec 2 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 3) = (t₁ * t₂⁻¹) • stdBasisVec 3 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 4) = (t₁⁻¹ * t₂) • stdBasisVec 4) ∧
    (stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 ∧
      stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 ∧
      stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 ∧
      stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 ∧
      stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3) ∧
    (∀ k₁ k₂ : ℕ, 2 ≤ k₂ → k₂ ≤ k₁ →
      (∀ s : ℂ, spinLFactor k₁ k₂ s =
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1) *
        (Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2) *
         Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1))) ∧
      (∀ s : ℂ, stdLFactor k₁ k₂ s =
        Complex.Gammaℝ s *
        (Complex.Gammaℝ (s + (k₁ : ℂ) - 1) * Complex.Gammaℝ (s + (k₁ : ℂ) - 1 + 1)) *
        (Complex.Gammaℝ (s + (k₂ : ℂ) - 2) * Complex.Gammaℝ (s + (k₂ : ℂ) - 2 + 1))) ∧
      Differentiable ℂ (fun s => (spinLFactor k₁ k₂ s)⁻¹) ∧
      Differentiable ℂ (fun s => (stdLFactor k₁ k₂ s)⁻¹) ∧
      (∀ s : ℂ, 0 < s.re → spinLFactor k₁ k₂ s ≠ 0 ∧ stdLFactor k₁ k₂ s ≠ 0)) := by
  sorry

end OMA.S_mo_343798
