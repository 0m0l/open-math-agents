import Mathlib

/-!
# Hyperkähler dimension obstruction and Klein-model geometry of hyperbolic tetrahedra

Source: https://mathoverflow.net/questions/321936
Where the claims appear:
- Question body: Klein ball model `H^3 = {x ∈ ℝ^3 : x_1^2 + x_2^2 + x_3^2 < 1}`, its complexified
  projective boundary quadric `Q ⊂ ℙ^3_ℂ`, hyperbolic planes as intersections with Euclidean
  planes, and the moduli space of configurations `(Q; H_1, H_2, H_3, H_4)` modulo `PGL_4(ℂ)`.
- Question comments [0] and [1]: a manifold of real dimension `6` cannot carry a hyperkähler
  structure (while the complex configuration space has complex dimension `6`, i.e., real dimension
  `12`).

This formalization establishes:
1. Linear-algebraic hyperkähler dimension obstruction: any finite-dimensional real vector space
   equipped with three `ℝ`-linear endomorphisms `I, J, K` satisfying the quaternion relations
   `I² = J² = K² = -1` and `I J = K` has real dimension divisible by `4`; hence no real
   `6`-dimensional tangent space admits such a structure (`¬ 4 ∣ 6`).
2. Exact parameter-count dimensions: `dim_ℂ ℙ(Sym²((ℂ^4)*)) = 9`, `dim_ℂ ((ℙ^3_ℂ)*)^4 = 12`,
   `dim_ℂ sl_4(ℂ) = 15`, giving `dim_ℂ = 9 + 12 - 15 = 6` (`dim_ℝ = 12`, divisible by `4`), while
   the real tetrahedron moduli space has real dimension `6` (not divisible by `4`).
3. Klein ball model and projective boundary quadric: homogenization equivalence for
   `minkQuad x = x_0² + x_1² + x_2² - x_3²`, smoothness/nondegeneracy of the quadric matrix
   `diag(1, 1, 1, -1)` (`det = -1 ≠ 0` and nonvanishing gradient away from `0`).
4. Exact plane-intersection criterion: a Euclidean plane `{x ∈ ℝ^3 : a_0 x_0 + a_1 x_1 + a_2 x_2 = c}`
   (with `(a_0, a_1, a_2) ≠ 0`) intersects the open Klein ball iff `a_0² + a_1² + a_2² > c²`
   (spacelike dual covector), plus an explicit regular hyperbolic tetrahedron face witness with
   four linearly independent planes all intersecting the Klein ball.

Not formalized here: existence of a hyperkähler metric on the 12-real-dimensional configuration
space or an algebraic structure on the 6-real-dimensional moduli space of hyperbolic tetrahedra.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_321936

/-- Open Klein ball model `H^3 = {x ∈ ℝ^3 : x_0^2 + x_1^2 + x_2^2 < 1}`. -/
def kleinBall : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1}

/-- Ideal boundary sphere `S^2 = {x ∈ ℝ^3 : x_0^2 + x_1^2 + x_2^2 = 1}`. -/
def kleinBoundary : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

/-- Homogenized Lorentzian quadratic form `x_0^2 + x_1^2 + x_2^2 - x_3^2` defining `Q`. -/
def minkQuad (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2

/-- Symmetric matrix `diag(1, 1, 1, -1)` representing `minkQuad`. -/
def minkMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1]

/-- Symmetric `4 × 4` complex matrices representing `Sym^2((ℂ^4)*)`. -/
def symMat4C : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {M | M.transpose = M}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' := fun c _ hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.transpose_smul, hA]

/-- Traceless `4 × 4` complex matrices `sl_4(ℂ)` (Lie algebra of `PGL_4(ℂ)`). -/
def sl4C : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 4) ℂ ℂ)

/-- An almost hypercomplex triple `(I, J, K)` of `ℝ`-linear endomorphisms. -/
def IsQuatTriple (V : Type u) [AddCommGroup V] [Module ℝ V]
    (I J K : Module.End ℝ V) : Prop :=
  I * I = -1 ∧ J * J = -1 ∧ K * K = -1 ∧ I * J = K

/-- Affine Euclidean plane `{x ∈ ℝ^3 : a_0 x_0 + a_1 x_1 + a_2 x_2 = c}`. -/
def eucPlane (a : Fin 3 → ℝ) (c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = c}

theorem main :
    (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (I J K : Module.End ℝ V), IsQuatTriple V I J K → 4 ∣ Module.finrank ℝ V) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = 6 → ¬ ∃ I J K : Module.End ℝ V, IsQuatTriple V I J K) ∧
    (Module.finrank ℂ symMat4C = 10 ∧
      Module.finrank ℂ sl4C = 15 ∧
      (Module.finrank ℂ symMat4C - 1) + 4 * (Module.finrank ℂ (Fin 4 → ℂ) - 1) -
        Module.finrank ℂ sl4C = 6 ∧
      4 ∣ 12 ∧ ¬ 4 ∣ 6) ∧
    (∀ x : Fin 4 → ℝ, x 3 ≠ 0 →
      (minkQuad x < 0 ↔ (fun i : Fin 3 => x i.castSucc / x 3) ∈ kleinBall) ∧
      (minkQuad x = 0 ↔ (fun i : Fin 3 => x i.castSucc / x 3) ∈ kleinBoundary)) ∧
    (minkMat.det = -1 ∧ ∀ x : Fin 4 → ℝ, x ≠ 0 → (2 : ℝ) • minkMat.mulVec x ≠ 0) ∧
    (∀ (a : Fin 3 → ℝ) (c : ℝ), a ≠ 0 →
      ((eucPlane a c ∩ kleinBall).Nonempty ↔ c ^ 2 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) ∧
    (let faces : Fin 4 → (Fin 3 → ℝ) × ℝ :=
        ![(![1, 1, 1], 1 / 2), (![1, -1, -1], 1 / 2), (![-1, 1, -1], 1 / 2), (![-1, -1, 1], 1 / 2)];
      (∀ i : Fin 4, (eucPlane (faces i).1 (faces i).2 ∩ kleinBall).Nonempty) ∧
      Matrix.det (Matrix.of (fun i j : Fin 4 =>
        if h : j.1 < 3 then (faces i).1 ⟨j.1, h⟩ else -(faces i).2)) ≠ 0) := by
  sorry

end OMA.S_mo_321936
