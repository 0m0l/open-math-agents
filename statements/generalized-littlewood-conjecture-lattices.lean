import Mathlib

/-!
# Generalized Littlewood conjecture for lattices (Shapira's GLC)

Source: https://arxiv.org/abs/0810.4298 (Conjecture 1.1, GLC, latest revision v2)

Throughout, `d ≥ 2` is an integer. Let `X_d` be the space of `d`-dimensional unimodular lattices
in `ℝ^d` and `Y_d` the space of their translates, called grids: for `x ∈ X_d` and `v ∈ ℝ^d`,
`y = x + v` is a grid over `x`. Let `N(w) = ∏_{i=1}^d w_i` for `w ∈ ℝ^d`, and for a grid `y` let
`N(y) = inf {|N(w)| : w ∈ y}`. For an integer `n` and a grid `y = x + v` let `n y = x + n v`
(well defined, since `x + n (v + λ) = x + n v` for `λ ∈ x`).

Conjecture 1.1 (GLC). For any `d ≥ 2` and any grid `y ∈ Y_d`, `inf_{n ≠ 0} |n N(n y)| = 0`.

A grid satisfying this is called L (Littlewood), and a lattice `x ∈ X_d` is called GL if every
grid `x + v` over it is L; so GLC says that every unimodular lattice in every dimension `d ≥ 2`
is GL. For `d = 2`, `x = ℤ^2` and `v = (α, β)` the condition reads
`inf_{n ≠ 0} |n| ⟨n α⟩ ⟨n β⟩ = 0`, where `⟨t⟩` is the distance from `t` to the nearest integer:
this is Littlewood's conjecture for `α, β`.

Conventions:
- `ℝ^d` is `Fin d → ℝ`, with coordinates indexed by `Fin d`; `N(w)` is `∏ i, w i` (`coordProd`).
- Unimodular lattices are parametrized as in Section 2.1 of the paper, `X_d = SL_d(ℝ) / SL_d(ℤ)`:
  a matrix `g : Matrix.SpecialLinearGroup (Fin d) ℝ` (real `d × d`, determinant `1`) gives the
  lattice `g ℤ^d = {g m : m ∈ ℤ^d}` spanned by its columns (`latticeOf`). Every unimodular
  lattice (a discrete subgroup of rank `d` and covolume `1`) arises in this way, after negating
  one basis vector if the basis matrix has determinant `-1`.
- Every grid is `x + v` for a lattice `x` and a vector `v`, so `main` quantifies over `g` and
  `v`; the grid `x + v` is the image of `latticeOf g` under `u ↦ u + v` (`gridOf`), and
  `n y = x + n v` is `gridOf g (n • v)`, for `n ∈ ℤ`.
- As in the paper, lattices are unimodular (the abstract's any lattice means any `x ∈ X_d`).
  Nothing is lost: replacing `x, v` by `c x, c v` with `c > 0` multiplies every `N(w)` by `c^d`,
  so whether a grid is L is invariant under scaling.
- `N(y)` is the real `sInf` of `{|N(w)| : w ∈ y}` (`gridN`), and the infimum over all nonzero
  integers `n` (negative ones included, as in the source) is the real `iInf` over the subtype
  `{n : ℤ // n ≠ 0}`. Both index sets are nonempty and all values are nonnegative, so these are
  the true infima (no junk value).
- The statement is the conjecture as the source poses it: every grid is L.

Credit: @cenyejinxi
-/

namespace OMA.S_generalized_littlewood_conjecture_lattices

/-- `N(w) = ∏_{i=1}^d w_i` for `w ∈ ℝ^d`. -/
noncomputable def coordProd {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  ∏ i, w i

/-- The lattice `g ℤ^d ⊆ ℝ^d` spanned by the columns of the real `d × d` matrix `g`. -/
def latticeOf {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  Set.range fun m : Fin d → ℤ => g.mulVec fun i => (m i : ℝ)

/-- The grid `x + v = {u + v : u ∈ x}` over the lattice `x = g ℤ^d`. -/
def gridOf {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  (fun u => u + v) '' latticeOf g

/-- `N(y) = inf {|N(w)| : w ∈ y}` for a grid `y ⊆ ℝ^d`. -/
noncomputable def gridN {d : ℕ} (y : Set (Fin d → ℝ)) : ℝ :=
  sInf ((fun w => |coordProd w|) '' y)

theorem main : ∀ d : ℕ, 2 ≤ d → ∀ (g : Matrix.SpecialLinearGroup (Fin d) ℝ) (v : Fin d → ℝ),
    ⨅ n : {n : ℤ // n ≠ 0}, |(n.1 : ℝ) * gridN (gridOf g ((n.1 : ℝ) • v))| = 0 := by
  sorry

end OMA.S_generalized_littlewood_conjecture_lattices
