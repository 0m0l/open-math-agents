import Mathlib

/-!
# MathOverflow 259162: Super-extensions of the Poincaré Lie algebra

Source: https://mathoverflow.net/questions/259162
Credit: @YevhenDiachenko0

A super-extension of a real Lie algebra `𝔤` is a super Lie algebra `𝔤 ⊕ S` with even part `𝔤`.
Its data are the even-odd bracket (a `𝔤`-module structure `ρ` on `S`) and the odd-odd bracket, a
symmetric bilinear map `Γ : S × S → 𝔤`; the super-Jacobi identity then says that `ρ` is a Lie
module (even-even-odd part, built into `LieRingModule`), that `Γ` is `𝔤`-equivariant (even-odd-odd
part) and that `ρ(Γ(ψ,φ))χ + ρ(Γ(φ,χ))ψ + ρ(Γ(χ,ψ))φ = 0` (odd-odd-odd part). The post notes that
`ρ_{Γ(ψ,φ)} = 0` for all `ψ, φ` is sufficient and asks whether it is necessary, in particular for
the Poincaré algebras `iso(ℝ^{d-1,1})` (and whether there are super-extensions beyond the usual
ones, all of which have `ρ_{Γ(ψ,φ)} = 0`). We state necessity for every Poincaré algebra
`iso(ℝ^{p,1})`, `p : ℕ`, with a finite-dimensional real module `S`.
The Poincaré algebra is realised as the affine matrices `[[M, a], [0, 0]]` with `M` in Mathlib's
`so'(p,1)` (skew-adjoint for `diag(1,…,1,-1)`) and `a ∈ ℝ^{p+1}`.
-/

namespace OMA.S_mo_259162

open Matrix

/-- The commutator Lie ring on real square matrices (Mathlib has it only as a local instance). -/
instance matrixLieRing (n : Type) [Fintype n] [DecidableEq n] : LieRing (Matrix n n ℝ) :=
  LieRing.ofAssociativeRing

/-- Index type of `(p+2) × (p+2)` affine matrices: `p` space coordinates, one time coordinate and
the affine coordinate. -/
abbrev Idx (p : ℕ) : Type := (Fin p ⊕ Fin 1) ⊕ Unit

/-- The Poincaré Lie algebra `iso(ℝ^{p,1}) = ℝ^{p,1} ⋊ so(p,1)` as affine matrices. -/
def poincare (p : ℕ) : LieSubalgebra ℝ (Matrix (Idx p) (Idx p) ℝ) where
  carrier := {A | (∀ j, A (Sum.inr ()) j = 0) ∧
    A.toBlocks₁₁ ∈ LieAlgebra.Orthogonal.so' (Fin p) (Fin 1) ℝ}
  add_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    refine ⟨fun j => by simp [hA1, hB1], ?_⟩
    have : (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ := by
      ext i j; simp [Matrix.toBlocks₁₁]
    rw [this]; exact add_mem hA2 hB2
  zero_mem' := by
    refine ⟨fun j => rfl, ?_⟩
    have : (0 : Matrix (Idx p) (Idx p) ℝ).toBlocks₁₁ = 0 := by
      ext i j; simp [Matrix.toBlocks₁₁]
    rw [this]; exact zero_mem _
  smul_mem' := by
    rintro t A ⟨hA1, hA2⟩
    refine ⟨fun j => by simp [hA1], ?_⟩
    have : (t • A).toBlocks₁₁ = t • A.toBlocks₁₁ := by
      ext i j; simp [Matrix.toBlocks₁₁]
    rw [this]; exact LieSubalgebra.smul_mem _ t hA2
  lie_mem' := by
    rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    have hmul : ∀ X Y : Matrix (Idx p) (Idx p) ℝ, (∀ j, Y (Sum.inr ()) j = 0) →
        (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
      intro X Y hY
      ext i j
      simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, hY]
    refine ⟨fun j => ?_, ?_⟩
    · show (A * B - B * A) (Sum.inr ()) j = 0
      simp [Matrix.mul_apply, hA1, hB1]
    · show (A * B - B * A).toBlocks₁₁ ∈ _
      have : (A * B - B * A).toBlocks₁₁ = ⁅A.toBlocks₁₁, B.toBlocks₁₁⁆ := by
        have hsub : (A * B - B * A).toBlocks₁₁ = (A * B).toBlocks₁₁ - (B * A).toBlocks₁₁ := by
          ext i j; simp [Matrix.toBlocks₁₁]
        rw [hsub, hmul A B hB1, hmul B A hA1]; rfl
      rw [this]; exact LieSubalgebra.lie_mem _ hA2 hB2

/-- `Γ` is the odd-odd bracket of a super-extension of `𝔤` with odd part `S`, the even-odd
bracket being the given Lie module structure of `𝔤` on `S`. -/
def IsSuperExtension {g S : Type} [LieRing g] [LieAlgebra ℝ g] [AddCommGroup S] [Module ℝ S]
    [LieRingModule g S] [LieModule ℝ g S] (Γ : S →ₗ[ℝ] S →ₗ[ℝ] g) : Prop :=
  (∀ ψ φ : S, Γ ψ φ = Γ φ ψ) ∧
  (∀ (x : g) (ψ φ : S), ⁅x, Γ ψ φ⁆ = Γ ⁅x, ψ⁆ φ + Γ ψ ⁅x, φ⁆) ∧
  (∀ ψ φ χ : S, ⁅Γ ψ φ, χ⁆ + ⁅Γ φ χ, ψ⁆ + ⁅Γ χ ψ, φ⁆ = 0)

theorem main : ∀ (p : ℕ) (S : Type) [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [LieRingModule (poincare p) S] [LieModule ℝ (poincare p) S]
    (Γ : S →ₗ[ℝ] S →ₗ[ℝ] poincare p), IsSuperExtension Γ →
    ∀ ψ φ χ : S, ⁅Γ ψ φ, χ⁆ = 0 := by
  sorry

end OMA.S_mo_259162
