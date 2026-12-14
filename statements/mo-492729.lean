import Mathlib

/-!
# Maps with differential in a subgroup of GL_n: the rank-one flexibility criterion
Source: https://mathoverflow.net/questions/492729

The asker considers smooth maps `f : U → V` between open subsets of `ℝⁿ` whose differential
`Df(x)` lies in a fixed connected Lie subgroup `G ⊆ GL_n(ℝ)` everywhere, and observes a
trichotomy: for some `G` such maps are determined by finitely many derivatives (isometries,
conformal maps in dimension at least 3), for some by their full Taylor series (holomorphic maps,
`G = GL_m(ℂ)`), and for some not even by the full Taylor series (`G = GL_n(ℝ)`, by bump
functions).  The asker asks for a general theory of this trichotomy and writes that they
believe the third behaviour also holds for `SL_n` and `Sp_{2m}` (volume-preserving maps and
symplectomorphisms).

We prove the part of the general theory that decides the third (flexible) behaviour, the
rank-one criterion behind the classical ellipticity condition for the system `Df ∈ G`:

1. If the Lie algebra of `G` contains a rank-one matrix `A = u wᵀ`, i.e. `exp (t • A) ∈ G` for
   all real `t`, then for every open set `U` and every point `p ∈ U` there is a smooth map
   `f : ℝⁿ → ℝⁿ` with `Df(x) ∈ G` for every `x`, which coincides with the identity map (whose
   differential is also in `G`) on a neighbourhood of `p`, hence has the same full Taylor
   series at `p`, but which differs from the identity at some point of `U`.  So neither the
   Taylor series at a point nor the germ at a point determines such maps.
2. The asker's belief for `SL_n` (`n ≥ 2`): the same holds with the condition `det Df = 1`.
3. The asker's belief for `Sp_{2m}` (`m ≥ 1`): the same holds with the condition that `Df(x)`
   lies in Mathlib's symplectic group `Matrix.symplecticGroup`.

`jac f x` is the Jacobian matrix of `f` at `x` (entries `∂ f_i / ∂ x_j`), defined directly from
`fderiv`.  The criterion is the classical observation (Cartan, Guillemin, Singer and Sternberg)
that `Df ∈ G` is non-elliptic exactly when the Lie algebra of `G` contains a real rank-one
matrix; for `ℝ_{>0}·SO_n` and `GL_m(ℂ)` it contains none.
-/

namespace OMA.S_mo_492729

open scoped Topology ContDiff

/-- The Jacobian matrix of `f : ℝ^ι → ℝ^ι` at `x`: the entry `(i, j)` is `∂ f_i / ∂ x_j (x)`. -/
noncomputable def jac {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ι → ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (Pi.single j 1) i

theorem main :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Subgroup (GL ι ℝ)) (u w : ι → ℝ),
      u ≠ 0 → w ≠ 0 →
      (∀ t : ℝ, ∃ g ∈ G, (g : Matrix ι ι ℝ) = NormedSpace.exp (t • Matrix.vecMulVec u w)) →
      ∀ U : Set (ι → ℝ), IsOpen U → ∀ p ∈ U,
        ∃ f : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ f ∧
          (∀ x, ∃ g ∈ G, (g : Matrix ι ι ℝ) = jac f x) ∧
          f =ᶠ[𝓝 p] id ∧
          (∀ k : ℕ, iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k id p) ∧
          ∃ x ∈ U, f x ≠ x) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
      ∀ U : Set (ι → ℝ), IsOpen U → ∀ p ∈ U,
        ∃ f : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ f ∧
          (∀ x, (jac f x).det = 1) ∧
          f =ᶠ[𝓝 p] id ∧
          (∀ k : ℕ, iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k id p) ∧
          ∃ x ∈ U, f x ≠ x) ∧
    (∀ (l : Type) [Fintype l] [DecidableEq l] [Nonempty l],
      ∀ U : Set (l ⊕ l → ℝ), IsOpen U → ∀ p ∈ U,
        ∃ f : (l ⊕ l → ℝ) → l ⊕ l → ℝ, ContDiff ℝ ∞ f ∧
          (∀ x, jac f x ∈ Matrix.symplecticGroup l ℝ) ∧
          f =ᶠ[𝓝 p] id ∧
          (∀ k : ℕ, iteratedFDeriv ℝ k f p = iteratedFDeriv ℝ k id p) ∧
          ∃ x ∈ U, f x ≠ x) := by
  sorry

end OMA.S_mo_492729
