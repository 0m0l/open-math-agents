import Mathlib

/-!
# Decomposing Schur functor applied to a tensor product

Source: https://mathoverflow.net/questions/338767 (Drew, 20 August 2019)
Credit: @sobrien032

> I want to compute
> $$
> S^{2,2,\dots,2,1}(\mathbb C^{2m-1} \otimes W)^{SL(2m-1)}
> $$
> Here $m$ numbers should appear in the superscipt of the Schur functor, and the last superscript means to take $SL(2m-1)$ invariants (of the action on $\mathbb C^{2m-1}$).

> For a fixed $m$, I can compute this decomposition with a computer, and so I can guess the
> answer. It should be $S^{m,m-1}(W)$.
>
> How can I prove this?

`main` states that the indicated invariant space and `S^{m,m-1}(W)` are isomorphic as
representations of `GL(W)`.

The degree is `2 * m - 1` for each positive integer `m`. The vector space `W` is over
`ℂ` and has no dimension hypothesis. At `m = 1` both shapes are the one-box shape, with
the zero part of `(1, 0)` omitted. There is no shape of the given form at `m = 0`.

`Power I X` is the algebraic tensor product of copies of `X` indexed by `I`, and `slot`
acts by permuting these factors. `WithStandard I W` is the algebraic tensor product of the
coordinate space `I → ℂ` and `W`. On a diagram the Young symmetrizer uses the sums over the
row and column permutation subgroups, with signs in the column sum. The Schur module is
the image of the resulting operator.

Label the boxes of `(2, …, 2, 1)` in row-major order starting at zero. The box `i` has
row `i.val / 2` and column `i.val % 2`. The same box labels in the transposed diagram
`(m, m - 1)` exchange rows and columns. `vertical` is the image of column alternation after
row symmetrization. `horizontal` is the image of row symmetrization after column
alternation in the transposed diagram. These are the two standard Young symmetrizer image
conventions over `ℂ`.

`actMatrix` applies a matrix to the first factor of every tensor slot. `fixed` uses
Mathlib's representation invariants for this action of the determinant-one matrices. `invariantSchur` intersects
that fixed subspace with the original Schur module. `actW` and `actRight` give the action
induced by an automorphism of `W` on the two ambient tensor powers. The equation involving
`x` and its image `y` under the action requires the isomorphism to intertwine these actions.

The discussion of computer calculations and Cauchy identities motivates the question and
adds no separate claim to prove.
-/

namespace OMA.S_mo_338767

open scoped TensorProduct BigOperators
open Equiv

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

abbrev Power (I X : Type*) [AddCommGroup X] [Module ℂ X] :=
  ⨂[ℂ] _ : I, X

abbrev WithStandard (I W : Type*) [AddCommGroup W] [Module ℂ W] :=
  (I → ℂ) ⊗[ℂ] W

noncomputable def epsilon (s : Perm I) : ℂ :=
  ((s.sign : ℤˣ) : ℤ)

noncomputable def slot (s : Perm I) : Power I W →ₗ[ℂ] Power I W :=
  (PiTensorProduct.reindex ℂ (fun _ : I => W) s).toLinearMap

def preserves (label : I → ℕ) : Subgroup (Perm I) where
  carrier := {s | ∀ i, label (s i) = label i}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa using (ha (a⁻¹ i)).symm

open Classical in
noncomputable def symmetrize (label : I → ℕ) (signed : Bool) :
    Power I W →ₗ[ℂ] Power I W :=
  ∑ s : preserves label, (if signed then epsilon s.val else 1) • slot s.val

noncomputable def actMatrix (A : Matrix I I ℂ) :
    Power I (WithStandard I W) →ₗ[ℂ] Power I (WithStandard I W) :=
  PiTensorProduct.map fun _ : I => TensorProduct.map A.toLin' LinearMap.id

noncomputable def actW (g : W →ₗ[ℂ] W) : Power I W →ₗ[ℂ] Power I W :=
  PiTensorProduct.map fun _ : I => g

noncomputable def actRight (g : W →ₗ[ℂ] W) :
    Power I (WithStandard I W) →ₗ[ℂ] Power I (WithStandard I W) :=
  actW (TensorProduct.map LinearMap.id g)

noncomputable def standardAction :
    Representation ℂ (Matrix.SpecialLinearGroup I ℂ) (Power I (WithStandard I W)) where
  toFun A := actMatrix A.val
  map_one' := by
    change actMatrix (W := W) (1 : Matrix I I ℂ) = LinearMap.id
    simp [actMatrix, Matrix.toLin'_one, TensorProduct.map_id, PiTensorProduct.map_id]
  map_mul' A B := by
    change actMatrix (W := W) (A.val * B.val) = actMatrix A.val * actMatrix B.val
    simp only [actMatrix, ← PiTensorProduct.map_mul, ← TensorProduct.map_mul]
    change PiTensorProduct.map (fun _ : I => TensorProduct.map (A.val * B.val).toLin'
      (LinearMap.id : W →ₗ[ℂ] W)) =
      PiTensorProduct.map (fun _ : I => TensorProduct.map (A.val.toLin'.comp B.val.toLin')
        (LinearMap.id : W →ₗ[ℂ] W))
    rw [Matrix.toLin'_mul]

noncomputable def fixed : Submodule ℂ (Power I (WithStandard I W)) :=
  Representation.invariants (k := ℂ) (G := Matrix.SpecialLinearGroup I ℂ)
    (V := Power I (WithStandard I W)) (standardAction (I := I) (W := W))

noncomputable def vertical (m : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (Power (Fin (2 * m - 1)) W) :=
  LinearMap.range
    (symmetrize (fun i : Fin (2 * m - 1) => i.val % 2) true ∘ₗ
     symmetrize (fun i : Fin (2 * m - 1) => i.val / 2) false)

noncomputable def horizontal (m : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (Power (Fin (2 * m - 1)) W) :=
  LinearMap.range
    (symmetrize (fun i : Fin (2 * m - 1) => i.val % 2) false ∘ₗ
     symmetrize (fun i : Fin (2 * m - 1) => i.val / 2) true)

noncomputable def invariantSchur (m : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (Power (Fin (2 * m - 1)) (WithStandard (Fin (2 * m - 1)) W)) :=
  vertical m _ ⊓ fixed

/-- Drew's conjectured Schur functor isomorphism, equivariant for the action on `W`. -/
theorem main : ∀ (m : ℕ), 0 < m →
    ∀ (W : Type*) [AddCommGroup W] [Module ℂ W],
      ∃ e : horizontal m W ≃ₗ[ℂ] invariantSchur m W,
        ∀ (g : W ≃ₗ[ℂ] W) (x : horizontal m W), ∃ y : horizontal m W,
          (y : Power (Fin (2 * m - 1)) W) = actW g.toLinearMap x ∧
          (e y : Power (Fin (2 * m - 1)) (WithStandard (Fin (2 * m - 1)) W)) =
            actRight g.toLinearMap (e x) := by
  sorry

end OMA.S_mo_338767
