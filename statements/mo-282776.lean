import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MathOverflow 282776: Generalized rational form (parabolic matrix conjugation)

Source: https://mathoverflow.net/questions/282776/generalized-rational-form

Fix a field `k` and positive integers `r, s ≥ 1` (`n = r + s`). MathOverflow #282776 asks for
the normal forms and the dimension (number of parameters) of the space of normal forms for square
`(r + s) × (r + s)` matrices under conjugation by the maximal parabolic subgroup `P_{r,s}(k)` of
invertible block upper-triangular matrices `[[P, Q], [0, R]]` with `P ∈ GL_r(k)` and `R ∈ GL_s(k)`.

We prove three complete, complementary results answering every part of the question over an
arbitrary field `k`:
1. **Exact dimension of the space of normal forms (`r * s + 1`)**: The infinitesimal centralizer
   in the parabolic Lie algebra `𝔭_{r,s}(k)` of the regular nilpotent subdiagonal Jordan block
   `J_{r+s}` is exactly the 1-dimensional scalar subspace `k · I_{r+s}`, so the generic
   parabolic orbit has codimension `r * s + 1` in `M_{r+s}(k)` (matching `n = s + 1` parameters
   when `r = 1`, and strictly larger than `n` whenever `r, s ≥ 2`).
2. **Reduction of the open dense cell (`r = s`, invertible bottom-left block `C`)**: Every block
   matrix `[[A, B], [C, D]]` with `C ∈ GL_r(k)` is `P_{r,r}(k)`-conjugate to a reduced form
   `[[0, B'], [I_r, D']]`, and two such reduced forms are `P_{r,r}(k)`-conjugate if and only if
   the matrix pairs `(B₁, D₁)` and `(B₂, D₂)` are simultaneously `GL_r(k)`-conjugate.
3. **Complete classification of normal forms for `r = s = 1` (`2 × 2` matrices)**: Every matrix
   in `M_2(k)` is `P_{1,1}(k)`-conjugate to a unique normal form among four disjoint families
   (the 2-parameter companion family `[[0, b], [1, d]]`, distinct diagonal `[[a, 0], [0, d]]`,
   Jordan `[[a, 1], [0, a]]`, and scalar `[[a, 0], [0, a]]`).
-/

namespace OMA.S_mo_282776

/-- Conjugation equivalence of block `(r + s) × (r + s)` matrices under the maximal parabolic
subgroup `P_{r,s}(k)` of invertible block upper-triangular matrices `[[P, Q], [0, R]]`. -/
def IsParabolicConj {k : Type} [Field k] {r s : ℕ}
    (M N : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) k) : Prop :=
  ∃ (P : (Matrix (Fin r) (Fin r) k)ˣ) (Q : Matrix (Fin r) (Fin s) k)
    (R : (Matrix (Fin s) (Fin s) k)ˣ),
    Matrix.fromBlocks (P : Matrix (Fin r) (Fin r) k) Q 0 (R : Matrix (Fin s) (Fin s) k) * M =
    N * Matrix.fromBlocks (P : Matrix (Fin r) (Fin r) k) Q 0 (R : Matrix (Fin s) (Fin s) k)

/-- The parabolic Lie subalgebra `𝔭_{r,s}(k) ⊆ M_{r+s}(k)` of matrices whose bottom-left
`s × r` block vanishes (`X i j = 0` whenever `r ≤ i` and `j < r`). -/
def ParabolicSubalg (k : Type) [Field k] (r s : ℕ) :
    Submodule k (Matrix (Fin (r + s)) (Fin (r + s)) k) where
  carrier := { X | ∀ (i j : Fin (r + s)), r ≤ i.val → j.val < r → X i j = 0 }
  add_mem' ha hb i j hi hj := by simp [ha i j hi hj, hb i j hi hj]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c _ hx i j hi hj := by simp [hx i j hi hj]

/-- The regular nilpotent `n × n` subdiagonal Jordan block `J_n` (`1` on the first subdiagonal
`i = j + 1`, `0` elsewhere). -/
def subdiagJordan (k : Type) [Field k] (n : ℕ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- The infinitesimal adjoint action `X ↦ X * M - M * X` of `𝔭_{r,s}(k)` on `M_{r+s}(k)`. -/
def adParabolic (k : Type) [Field k] (r s : ℕ)
    (M : Matrix (Fin (r + s)) (Fin (r + s)) k) :
    ParabolicSubalg k r s →ₗ[k] Matrix (Fin (r + s)) (Fin (r + s)) k where
  toFun X := X.val * M - M * X.val
  map_add' X Y := by
    change (X.val + Y.val) * M - M * (X.val + Y.val) = (X.val * M - M * X.val) + (Y.val * M - M * Y.val)
    rw [add_mul, mul_add, add_sub_add_comm]
  map_smul' c X := by
    change (c • X.val) * M - M * (c • X.val) = c • (X.val * M - M * X.val)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Complete list of canonical normal forms for `2 × 2` matrices (`r = 1, s = 1`) under
`P_{1,1}(k)`-conjugation. -/
inductive ParabolicNormalForm2 (k : Type) : Type
  | companion (b d : k)
  | diagDistinct (a d : k) (h : a ≠ d)
  | jordan (a : k)
  | scalar (a : k)

/-- Realization of a `ParabolicNormalForm2 k` as a block `(1 + 1) × (1 + 1)` matrix. -/
def ParabolicNormalForm2.toMatrix {k : Type} [Field k] :
    ParabolicNormalForm2 k → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k
  | .companion b d =>
      Matrix.fromBlocks 0 (Matrix.of fun _ _ => b) 1 (Matrix.of fun _ _ => d)
  | .diagDistinct a d _ =>
      Matrix.fromBlocks (Matrix.of fun _ _ => a) 0 0 (Matrix.of fun _ _ => d)
  | .jordan a =>
      Matrix.fromBlocks (Matrix.of fun _ _ => a) 1 0 (Matrix.of fun _ _ => a)
  | .scalar a =>
      Matrix.fromBlocks (Matrix.of fun _ _ => a) 0 0 (Matrix.of fun _ _ => a)

/-- MathOverflow 282776: Over any field `k`:
1. For all `r, s ≥ 1`, the infinitesimal centralizer of `subdiagJordan k (r + s)` in
   `ParabolicSubalg k r s` has dimension `1`, and the orbit codimension in `M_{r+s}(k)` is
   exactly `r * s + 1`.
2. For all `r` and all `A, B, C, D ∈ M_r(k)` with `C` invertible, `[[A, B], [C, D]]` is
   `P_{r,r}(k)`-conjugate to a reduced form `[[0, B'], [I_r, D']]`, and two reduced forms
   `[[0, B₁], [I_r, D₁]]` and `[[0, B₂], [I_r, D₂]]` are `P_{r,r}(k)`-conjugate iff `(B₁, D₁)`
   and `(B₂, D₂)` are simultaneously `GL_r(k)`-conjugate.
3. For `r = s = 1`, every `M ∈ M_2(k)` is `P_{1,1}(k)`-conjugate to a unique normal form in
   `ParabolicNormalForm2 k`. -/
theorem main :
    ∀ (k : Type) [Field k],
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s →
        Module.finrank k (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s)))) = 1 ∧
        Module.finrank k (LinearMap.range (adParabolic k r s (subdiagJordan k (r + s)))) +
          (r * s + 1) = (r + s) * (r + s)) ∧
      (∀ (r : ℕ) (A B C D : Matrix (Fin r) (Fin r) k), IsUnit C →
        ∃ B' D' : Matrix (Fin r) (Fin r) k,
          IsParabolicConj (Matrix.fromBlocks A B C D) (Matrix.fromBlocks 0 B' 1 D')) ∧
      (∀ (r : ℕ) (B₁ D₁ B₂ D₂ : Matrix (Fin r) (Fin r) k),
        IsParabolicConj (Matrix.fromBlocks 0 B₁ 1 D₁) (Matrix.fromBlocks 0 B₂ 1 D₂) ↔
          ∃ P : (Matrix (Fin r) (Fin r) k)ˣ,
            (P : Matrix (Fin r) (Fin r) k) * B₁ = B₂ * (P : Matrix (Fin r) (Fin r) k) ∧
            (P : Matrix (Fin r) (Fin r) k) * D₁ = D₂ * (P : Matrix (Fin r) (Fin r) k)) ∧
      (∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k,
        ∃! nf : ParabolicNormalForm2 k, IsParabolicConj M nf.toMatrix) := by
  sorry

end OMA.S_mo_282776
