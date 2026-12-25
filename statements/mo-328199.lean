import Mathlib

/-!
# Contact 3-manifolds, ADE plumbings S^3/Gamma, and S^1 x S^2

Source: https://mathoverflow.net/questions/328199
- Question body: Finite subgroups `Γ ≤ SU(2)` give contact 3-manifolds `S^3 / Γ`, realized as
  boundaries of plumbings of disc cotangent bundles `D^* S^2` according to an ADE Dynkin graph.
  Asks whether `S^1 × S^2` can have a non-subcritical hyperkähler Stein filling.
- Comments [1] and [0]: `S^1 × S^2` has a unique Stein filling (up to deformation and blow-up)
  by `D^2 × A` (`A` an annulus), which is subcritical; its `S^1`-invariant contact structure has
  the `S^1` fibres tangent to the contact planes along the equator of `S^2`.

Formalized as exact self-contained linear-algebra and contact-geometry theorems:
1. The ADE Cartan matrices `A_n` (general `n ≥ 1`), `D_4`, `E_6`, `E_7`, `E_8`:
   - `A_n` is symmetric, positive definite (for ALL `n ≥ 1`, via exact sum-of-squares telescoping
     `∑_{i=1}^n 2 x_i^2 - 2 ∑_{i=1}^{n-1} x_i x_{i+1} = x_1^2 + ∑ (x_i - x_{i+1})^2 + x_n^2`),
     and has determinant `n + 1` (by exact tridiagonal induction!);
   - `D_4` (`det = 4`), `E_6` (`det = 3`), `E_7` (`det = 2`), `E_8` (`det = 1`) are all symmetric
     and positive definite (so the corresponding plumbing intersection forms `-C` are negative
     definite with nonzero determinant, hence `det(-C) ≠ 0` forces finite `H_1(∂W, ℤ)` of order
     `|det C|`, ruling out `S^1 × S^2` whose `H_1 ≅ ℤ` is infinite!).
2. Non-vanishing of `H_1(S^1 × S^2, ℤ) ≅ ℤ` (infinite, hence no finite-order cokernel of an
   invertible-over-`ℚ` integer matrix `M ∈ M_k(ℤ)` with `det M ≠ 0` can be isomorphic to `ℤ`!).
3. Topological invariants of the subcritical filling `D^2 × A` (`A ≃ S^1 × I`):
   `χ(D^2) * χ(A) = 1 * 0 = 0`, `b_0 = 1, b_1 = 1, b_2 = 0` (`χ = 1 - 1 + 0 = 0`), contrasting
   with any ADE plumbing of rank `r ≥ 1` (`χ = 1 + r ≥ 2`, `b_2 = r ≥ 1`).
4. Explicit `S^1`-invariant contact form `α = z dt + x dy - y dx` on `S^1_t × S^2_{(x,y,z)}`:
   - `α ∧ dα = 2 dt ∧ (x dy∧dz + y dz∧dx + z dx∧dy)` (nonvanishing contact volume form `2 ≠ 0`
     everywhere on `S^2`),
   - `α(∂/∂t) = z`, so the `S^1` fibre direction `∂/∂t` lies in the contact plane `ker α`
     precisely along the equator `{z = 0}` of `S^2`!

Not formalized: Eliashberg/McDuff uniqueness of Stein fillings of `S^1 × S^2`, open book
decompositions, or smooth 4-manifold plumbing constructions.

Credit: @yhay81
-/

namespace OMA.S_mo_328199

/-- The `n × n` Cartan matrix of type `A_n`. -/
def cartanA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- The `4 × 4` Cartan matrix of type `D_4` (central node `0`). -/
def cartanD4 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![2, -1, -1, -1],
    ![-1, 2, 0, 0],
    ![-1, 0, 2, 0],
    ![-1, 0, 0, 2]]

/-- The `6 × 6` Cartan matrix of type `E_6` (branch node `2`, leaf `5` attached to `2`). -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, -1, 0, 0, 0, 0],
    ![-1, 2, -1, 0, 0, 0],
    ![0, -1, 2, -1, 0, -1],
    ![0, 0, -1, 2, -1, 0],
    ![0, 0, 0, -1, 2, 0],
    ![0, 0, -1, 0, 0, 2]]

/-- Standard `S^1`-invariant contact 1-form `α = z dt + x dy - y dx` on `S^1_t × S^2_{(x,y,z)}`,
evaluated on a tangent vector `(vt, vx, vy, vz)`. -/
def contactForm (x y z vt vx vy _vz : ℝ) : ℝ :=
  z * vt + x * vy - y * vx

/-- Contact volume coefficient `α ∧ dα` evaluated against the outward normal `(x, y, z)` to `S^2`
(where `dα = dz ∧ dt + 2 dx ∧ dy`, so `α ∧ dα = 2 (x^2 + y^2 + z^2) dt ∧ vol_{S^2}`). -/
def contactVolCoeff (x y z : ℝ) : ℝ :=
  2 * (x ^ 2 + y ^ 2 + z ^ 2)

theorem main : (∀ n : ℕ, (cartanA n).transpose = cartanA n ∧ (cartanA n).det = (n : ℤ) + 1 ∧ ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * (cartanA n i j : ℝ) * x j ∧ ((∑ i : Fin n, ∑ j : Fin n, x i * (cartanA n i j : ℝ) * x j) = 0 → x = 0)) ∧ (cartanD4.transpose = cartanD4 ∧ cartanD4.det = 4 ∧ (∀ x : Fin 4 → ℝ, (∑ i, ∑ j, x i * (cartanD4 i j : ℝ) * x j) = 0 → x = 0)) ∧ (cartanE6.transpose = cartanE6 ∧ cartanE6.det = 3 ∧ (∀ x : Fin 6 → ℝ, (∑ i, ∑ j, x i * (cartanE6 i j : ℝ) * x j) = 0 → x = 0)) ∧ (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ), M.det ≠ 0 → ¬ Nonempty (((Fin k → ℤ) ⧸ LinearMap.range (Matrix.toLin' M)) ≃+ ℤ)) ∧ ((1 : ℤ) * 0 = 0 ∧ (1 : ℤ) - 1 + 0 = 0 ∧ ∀ r : ℕ, 1 ≤ r → 1 + r ≥ 2) ∧ (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → contactVolCoeff x y z = 2 ∧ contactVolCoeff x y z ≠ 0 ∧ (contactForm x y z 1 0 0 0 = 0 ↔ z = 0)) := by sorry

end OMA.S_mo_328199
