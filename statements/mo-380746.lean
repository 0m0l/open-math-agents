import Mathlib

/-!
# When does a subgroup of GL(n, ℚ) have a bounded fundamental domain on ℝⁿ?

Source: https://mathoverflow.net/questions/380746
Credit: @bufoproover

Let `n` be a natural number, with rows, columns, and vector coordinates indexed
by `Fin n` (the indices less than `n`, starting at zero). Let `G` be a finitely
generated subgroup of `GL(n, ℚ)` all of whose matrices have integer entries.
It acts on `ℝⁿ` by left multiplication on column vectors after casting the
matrix entries to `ℝ`.

Let `L` be a sublattice of `ℤⁿ`, meaning an additive subgroup not required to
have full rank, and let `a ∈ ℤⁿ`. View integer vectors as real vectors by
coordinatewise inclusion. Let `V = a + (L ⊗[ℤ] ℝ)`, where the tensor product
is realized as the real linear span of the image of `L`. Assume that for every
`x ∈ V` and `g ∈ G` we have `g • x ∈ V`.

Assume that the orbit `G • a` is exactly the translated lattice `a + L`.
This is the intended affine-orbit question illustrated by the shear example
in the post, where the orbit of `(0, 1)` is `ℤ × {1}`. The displayed
untranslated condition `G • v = L` would instead force `v = 0` and `L = {0}`,
since `L` contains zero and the action is by invertible linear maps.

Must there be a metrically bounded subset `P ⊆ V` such that the union of
`g • P` over all `g ∈ G` is exactly `V`? The images may overlap, and `P` need
not contain a unique representative of each orbit.
-/

namespace OMA.S_mo_380746

open scoped Pointwise

noncomputable def intToReal {n : ℕ} (x : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (x i : ℝ)

noncomputable def realAction {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)) :
    MulAction G (Fin n → ℝ) := by
  let f : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ :=
    (algebraMap ℚ ℝ).mapMatrix
  exact
    { smul := fun g x => (f g.val.val).mulVec x
      one_smul := fun x => by
        change (f 1).mulVec x = x
        simp only [map_one, Matrix.one_mulVec]
      mul_smul := fun g h x => by
        change (f (g.val.val * h.val.val)).mulVec x =
          (f g.val.val).mulVec ((f h.val.val).mulVec x)
        simp only [map_mul, Matrix.mulVec_mulVec] }

theorem main :
    ∀ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ))
      (hfg : G.FG)
      (hInt : ∀ (g : G) (i j : Fin n), ∃ z : ℤ, g.val.val i j = (z : ℚ))
      (L : AddSubgroup (Fin n → ℤ)) (a : Fin n → ℤ) (V : Set (Fin n → ℝ)),
      let lattice : Set (Fin n → ℝ) := intToReal '' (L : Set (Fin n → ℤ))
      letI : MulAction G (Fin n → ℝ) := realAction G
      (V = intToReal a +ᵥ (Submodule.span ℝ lattice : Set (Fin n → ℝ))) →
      (∀ x ∈ V, ∀ g : G, g • x ∈ V) →
      (MulAction.orbit G (intToReal a) = intToReal a +ᵥ lattice) →
      ∃ P : Set (Fin n → ℝ), P ⊆ V ∧ Bornology.IsBounded P ∧
        (⋃ g : G, g • P) = V := by
  sorry

end OMA.S_mo_380746
