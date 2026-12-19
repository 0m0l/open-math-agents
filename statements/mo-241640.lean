import Mathlib

/-!
# Invariant polynomials on the dual of a Lie algebra: a counterexample

Source: https://mathoverflow.net/questions/241640

The asker has a real Lie group `G`, a `G`-invariant embedded submanifold `U` of the dual `g*` of its
Lie algebra, `k = dim U`, `l = max dim` of a coadjoint orbit in `U`, and asks whether there are
`G`-invariant polynomials `f_1, ..., f_{k-l}` on `U` whose map `F = (f_1, ..., f_{k-l}) : U -> R^{k-l}`
is a submersion at a point `z` of a maximal-dimensional orbit.  We answer NO in general, by an explicit
Lie group.

`G` is the group of invertible matrices `[[r,0,a],[0,r,b],[0,0,1]]` with `r > 0` (the dilations-and-
translations of the plane, a connected 3-dimensional Lie group).  Its Lie algebra is
`g = { [[u,0,v],[0,u,w],[0,0,0]] }` with basis `E0, E1, E2` (`basisE`), and `g*` is identified with
`R^3` by `xi |-> (xi E0, xi E1, xi E2)`.  The coadjoint action is `(g . xi)(X) = xi (g^{-1} X g)`; in the
coordinates this reads `(g . p)_i = sum_j p_j * coord(g^{-1} E_i g)_j` (`coAct`), where `coord` reads off
the coordinates `(u, v, w)` of an element of `g`.

Take `U = {p : p_1 != 0}`, an open `G`-invariant subset of `g* = R^3`, so `k = 3`.
* (second conjunct) the function `h(p) = p_2 / p_1` is `G`-invariant on `U` and has nowhere vanishing
  differential on `U`; hence every orbit in `U` lies in a level surface of a submersion, so `l <= 2`,
  and `k - l >= 1`;
* (first conjunct) every polynomial on `g*` that is `G`-invariant on `U` is constant on `U`, hence has
  zero differential at `z`.  So no map `F` as in the question, with at least one component, can be a
  submersion at any point of `U`.
-/

namespace OMA.S_mo_241640

open MvPolynomial

/-- Real `3 x 3` matrices. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Basis `E0, E1, E2` of the Lie algebra `{[[u,0,v],[0,u,w],[0,0,0]]}`. -/
def basisE : Fin 3 → Mat :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The coordinates `(u, v, w)` of the matrix `[[u,0,v],[0,u,w],[0,0,0]]` in the basis `basisE`. -/
def coord (X : Mat) : Fin 3 → ℝ := ![X 0 0, X 0 2, X 1 2]

/-- The group `G`: invertible matrices `[[r,0,a],[0,r,b],[0,0,1]]` with `r > 0`. -/
def IsG (g : Matˣ) : Prop :=
  ∃ r a b : ℝ, 0 < r ∧ (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1]

/-- The coadjoint action on `g* = R^3`: `(g . xi)(E_i) = xi (g^{-1} E_i g)`. -/
def coAct (g : Matˣ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j, p j * coord (((g⁻¹ : Matˣ) : Mat) * basisE i * (g : Mat)) j

theorem main :
    (∀ f : MvPolynomial (Fin 3) ℝ,
      (∀ g : Matˣ, IsG g → ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → eval (coAct g p) f = eval p f) →
        ∃ c : ℝ, ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → eval p f = c) ∧
    (∃ h : (Fin 3 → ℝ) → ℝ,
      (∀ g : Matˣ, IsG g → ∀ p : Fin 3 → ℝ, p 1 ≠ 0 → h (coAct g p) = h p) ∧
      ∀ p : Fin 3 → ℝ, p 1 ≠ 0 →
        ∃ φ : (Fin 3 → ℝ) →L[ℝ] ℝ, φ ≠ 0 ∧ HasFDerivAt h φ p) := by
  sorry

end OMA.S_mo_241640
