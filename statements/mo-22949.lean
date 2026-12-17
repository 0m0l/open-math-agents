import Mathlib

/-!
# The adjoint action of `GL₂(k)` on `sl₂(k)` preserves the determinant form, with kernel the center

Source: https://mathoverflow.net/questions/22949 (Computation of low weight Siegel modular
forms), comment 10 on the question: the commenter recalls the low-dimensional coincidence
`SO(2,1) = PGL(2)`. That remark is beside the question's main point (computing Siegel modular
forms of weight `(2,2)`); this file states the elementary half of the coincidence: `PGL₂(k)`
embeds into the orthogonal group of `sl₂(k)` with its determinant quadratic form.

Conventions: `k` is any field; `sl₂(k)` is the submodule of trace-zero `2 × 2` matrices
(`Matrix.traceLinearMap`); `GL₂(k)` is Mathlib's `GL (Fin 2) k`; the adjoint action is
`Ad g X = g * X * g⁻¹`; the quadratic form is `Q X = X.det` (over `ℝ`, `det !![a, b; c, -a] =
-a ^ 2 - b * c`, of signature `(2, 1)` up to sign). The statement says:

1. `Ad g` maps `sl₂(k)` to itself and preserves `Q`;
2. `Ad (g * h) = Ad g ∘ Ad h`, and each `Ad g` is `k`-linear, so `Ad` is a group
   homomorphism from `GL₂(k)` to the linear automorphisms of `sl₂(k)` preserving `Q`;
3. the kernel of this action (the `g` with `Ad g X = X` for all `X ∈ sl₂(k)`) is exactly
   `Subgroup.center (GL (Fin 2) k)`, so the action induces an injection
   `PGL₂(k) → O(sl₂(k), Q)`.

Credit: @yhay81

Not stated here: that the image is the full special orthogonal group (the surjectivity half of
`SO(2,1) = PGL(2)`), and the question's own topic, Siegel modular forms.
-/

namespace OMA.S_mo_22949

/-- `sl₂(k)`: the `2 × 2` matrices of trace zero. -/
def sl2 (k : Type) [Field k] : Submodule k (Matrix (Fin 2) (Fin 2) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)

/-- The adjoint action `Ad g X = g * X * g⁻¹` of `GL₂(k)` on `2 × 2` matrices. -/
def Ad {k : Type} [Field k] (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    Matrix (Fin 2) (Fin 2) k :=
  (g : Matrix (Fin 2) (Fin 2) k) * X * ((g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)

/-- `Ad` acts on `sl₂(k)` by linear maps preserving the determinant, it is a homomorphism, and
its kernel is the center of `GL₂(k)`. -/
theorem main :
    ∀ (k : Type) [Field k],
      (∀ (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k),
          X ∈ sl2 k → Ad g X ∈ sl2 k ∧ (Ad g X).det = X.det) ∧
      (∀ (g h : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k), Ad (g * h) X = Ad g (Ad h X)) ∧
      (∀ (g : GL (Fin 2) k) (c : k) (X Y : Matrix (Fin 2) (Fin 2) k),
          Ad g (c • X + Y) = c • Ad g X + Ad g Y) ∧
      (∀ g : GL (Fin 2) k,
          (∀ X ∈ sl2 k, Ad g X = X) ↔ g ∈ Subgroup.center (GL (Fin 2) k)) := by
  sorry

end OMA.S_mo_22949
