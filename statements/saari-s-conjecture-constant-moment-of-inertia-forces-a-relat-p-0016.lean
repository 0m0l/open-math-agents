import Mathlib

/-!
# Saari's conjecture: constant moment of inertia forces a relative equilibrium (n ≥ 4 bodies)

Source: https://www.ams.org/journals/tran/2005-357-08/S0002-9947-04-03527-5/ (the conjecture as recalled in the
abstract of R. Moeckel, A computer-assisted proof of Saari's conjecture for the planar three-body problem,
Trans. Amer. Math. Soc. 357 (2005), 3105-3117; the setting, the definitions and the range `n ≥ 4` are those of the
Left to Solve record https://lefttosolve.com/p/saari-s-conjecture-constant-moment-of-inertia-forces-a-relat-p-0016)

Fix a dimension `d ∈ {2, 3}`, a number `n` of bodies and masses `m₁, …, mₙ > 0`. A solution of the Newtonian
`n`-body problem is a twice differentiable map `q = (q₁, …, qₙ) : J → (ℝ^d)ⁿ` on an open interval `J ⊆ ℝ` with
`qᵢ(t) ≠ qⱼ(t)` for all `t ∈ J` and all `i ≠ j`, such that for every `i`

  `mᵢ d²qᵢ/dt² = ∑_{j ≠ i} mᵢ mⱼ (qⱼ - qᵢ) / |qⱼ - qᵢ|³`   (gravitational constant `1`).

Let `M = ∑ᵢ mᵢ`, let `c = (1/M) ∑ᵢ mᵢ qᵢ` be the centre of mass and let
`I(t) = ∑ᵢ mᵢ |qᵢ(t) - c(t)|² = (1/M) ∑_{i<j} mᵢ mⱼ |qᵢ(t) - qⱼ(t)|²` be the moment of inertia about the centre of
mass. The solution is a relative equilibrium if every mutual distance `|qᵢ(t) - qⱼ(t)|` is constant on `J`, i.e. the
bodies move as a rigid body (in the words of the abstract, Saari conjectured that these rigid motions are the only
solutions with constant moment of inertia).

Saari's conjecture (1970): if `I` is constant on `J`, then the solution is a relative equilibrium. The converse is
trivial. The record asks for a proof or a refutation covering every `n ≥ 4`, every `d ∈ {2, 3}` and all positive
masses; `main` states the conjecture in that range. A refutation (a proof of `¬ main`) is one such solution with
constant `I` and at least one non-constant mutual distance.

Conventions:
- `n : ℕ` with `4 ≤ n`; the bodies are indexed by `Fin n`, i.e. by `0, …, n - 1` instead of `1, …, n`.
- Positions lie in `EuclideanSpace ℝ (Fin d)` with `d = 2 ∨ d = 3`, so `‖·‖` and `dist` are Euclidean (on
  `Fin d → ℝ` they would be the sup norm).
- Masses `m : Fin n → ℝ` with `0 < m i` for every `i`; the gravitational constant is `1`.
- An open interval is a set `J : Set ℝ` with `IsOpen J`, `J.OrdConnected` and `J.Nonempty`: bounded open intervals,
  open half-lines and `ℝ` itself (for empty `J` the conclusion would hold vacuously anyway).
- A motion is a map `q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)`, of which only the values on `J` matter. Twice
  differentiable on `J` means `DifferentiableAt ℝ q t` and `DifferentiableAt ℝ (deriv q) t` at every `t ∈ J`, and
  the acceleration is `deriv (deriv q) t`; as `J` is open, both only depend on `q` on `J`. No `C²` assumption is
  added (the equations of motion make the second derivative continuous anyway).
- Newton's equations hold at every `t ∈ J` for every `i`, written as above with the sum over
  `j ∈ Finset.univ.erase i` (all `j ≠ i`): `m i • deriv (deriv q) t i` equals the sum of
  `(m i * m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)`. There is no collision anywhere on `J`, so no denominator
  vanishes.
- `centreOfMass` and `momentOfInertia` are the record's `c` and its first formula for `I`; positive masses give
  `M > 0`, so `M⁻¹` is a true inverse.
- `I` is constant on `J`: it takes the same value at any two times of `J`. Relative equilibrium is taken exactly as the
  record defines it: `dist (q s i) (q s j) = dist (q t i) (q t j)` for all `i, j` and all `s, t ∈ J` (the uniformly
  rotating description is not used).

Not stated here: the cases `n = 2` (immediate, as `I` is then a multiple of the squared distance) and `n = 3`
(Moeckel's theorem) of the 1970 conjecture, which the record's question leaves out.

Credit: @cenyejinxi
-/

namespace OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

/-- `q` is a solution of the Newtonian `n`-body problem on `J` with masses `m` and gravitational constant `1`: at every
`t ∈ J` the motion `q` is twice differentiable, no two bodies coincide, and Newton's equations hold. -/
def IsNewtonianSolution {n d : ℕ} (m : Fin n → ℝ) (J : Set ℝ) (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ t ∈ J,
    DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ (deriv q) t ∧
    (∀ i j : Fin n, i ≠ j → q t i ≠ q t j) ∧
    ∀ i : Fin n, m i • deriv (deriv q) t i =
      ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)

/-- The centre of mass `(∑ i, m i)⁻¹ • ∑ i, m i • x i` of the configuration `x` with masses `m`. -/
noncomputable def centreOfMass {n d : ℕ} (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- The moment of inertia `∑ i, m i * ‖x i - c‖ ^ 2` of the configuration `x` about its centre of mass `c`. -/
noncomputable def momentOfInertia {n d : ℕ} (m : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, m i * ‖x i - centreOfMass m x‖ ^ 2

/-- Saari's conjecture for `n ≥ 4` bodies in dimension `2` or `3`: a solution of the Newtonian `n`-body problem whose
moment of inertia is constant on an open interval `J` keeps every mutual distance constant on `J`. -/
theorem main :
    ∀ (n d : ℕ), 4 ≤ n → (d = 2 ∨ d = 3) →
      ∀ m : Fin n → ℝ, (∀ i, 0 < m i) →
      ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J.Nonempty →
      ∀ q : ℝ → Fin n → EuclideanSpace ℝ (Fin d), IsNewtonianSolution m J q →
      (∀ s ∈ J, ∀ t ∈ J, momentOfInertia m (q s) = momentOfInertia m (q t)) →
      ∀ i j : Fin n, ∀ s ∈ J, ∀ t ∈ J, dist (q s i) (q s j) = dist (q t i) (q t j) := by
  sorry

end OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016
