import Mathlib

/-!
# Find a maximizing solution to an ODE which depends on a parameter function

Source: https://mathoverflow.net/questions/173225

A rocket moving under gravity `g > 0` with drag law `k ∈ C¹([0,∞))` is controlled by a
thrust profile `f ≥ 0` with `f ∈ L¹([0,∞))` and `∫₀^∞ f < 1` (the source writes `∫f ≤ c < 1`,
read as `∫f < 1`). For each such `f` the altitude `x_f` solves the Cauchy problem
  x_f''(t) = (f(t) - x_f'(t)² · k(x_f(t))) / (1 - ∫₀^∞ f) - g,
  x_f(0) = 0,  x_f'(0) = 0.
The problem asks for an admissible `f` whose peak altitude `sup_{[0,∞)} x_f` is maximal among
all admissible thrust profiles.

Since `f` is only `L¹`, the right-hand side is not continuous in time, so we use the
source-sanctioned weak (Carathéodory) reading — the source explicitly invites the "weak
formulation with distributional derivatives": a trajectory is absolutely continuous on every
compact subinterval of `[0,∞)` and the ODE holds almost everywhere. The supremum is taken in
`WithTop ℝ`, so an unbounded trajectory has peak `⊤`. The source refers to `x_f` as the
(implicitly unique) Cauchy solution; here `IsRocketTrajectory` quantifies over trajectories
for each `f`, which is equivalent under the source's implicit well-posedness and is the
natural variational reading in general.
-/

namespace OMA.S_mo_173225

open MeasureTheory Set

/-- `1 - ∫₀^∞ f`, the denominator appearing in the equation of motion. -/
noncomputable def fuelWeight (f : ℝ → ℝ) : ℝ :=
  1 - ∫ (t : ℝ) in Ici 0, f t

/-- An admissible thrust profile: nonnegative, integrable on `[0,∞)`, with `∫₀^∞ f < 1`
(equivalently `fuelWeight f > 0`). -/
def AdmissibleThrust (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ IntegrableOn f (Ici 0) volume ∧ fuelWeight f > 0

/-- A trajectory `(x, v)` for the parameters `(g, k, f)`: absolutely continuous on every
compact subinterval `[0, T]` of `[0,∞)`, with initial data `(x(0), v(0)) = (0, 0)`, satisfying
the first-order system `x' = v` and `v' = (f - v² · k(x)) / fuelWeight f - g` almost everywhere
on `[0,∞)`. The statement always pairs this predicate with `AdmissibleThrust f`, so the
denominator `fuelWeight f` is positive. -/
def IsRocketTrajectory (g : ℝ) (k f x v : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ v 0 = 0 ∧
  (∀ T : ℝ, 0 ≤ T →
    AbsolutelyContinuousOnInterval x 0 T ∧ AbsolutelyContinuousOnInterval v 0 T) ∧
  ∀ᵐ t ∂(volume.restrict (Ici 0)),
    HasDerivAt x (v t) t ∧
    HasDerivAt v ((f t - (v t) ^ 2 * k (x t)) / fuelWeight f - g) t

/-- The peak altitude `sup_{[0,∞)} x`, as an element of `WithTop ℝ` (`⊤` if unbounded above). -/
noncomputable def peak (x : ℝ → ℝ) : WithTop ℝ :=
  match Classical.dec (BddAbove (x '' Ici 0)) with
  | isTrue _ => ↑(sSup (x '' Ici 0))
  | isFalse _ => ⊤

/-! Warning: taken literally this statement is **false**; the expected outcome is a
disproof (`¬ main`), not a proof. The source asks "find an `f` maximizing `sup x_f`"
with denominator `1 - ∫₀^∞ f` (a constant). For `k ≡ 0` (a legal `C¹` function) the
ODE integrates to `x_f(t) = (∫₀ᵗ (t-s) f(s) ds)/(1-∫f) - g·t²/2`, so each admissible
`f` has a finite peak, yet concentrating `∫f → 1` near `t = 0` drives
`peak x_f ≈ (∫f)²/(2 g (1-∫f)²) → +∞`. Thus `sup {peak x_f | AdmissibleThrust f} = ⊯`
is unattained, and no single `f` dominates the rest: the `∃` in `main` fails already
for `k ≡ 0` (and `main` quantifies `∀ g k`). This is faithful to the source, which read
literally has no maximizer; the parameter `c` from `∫f ≤ c < 1` is read here as `∫f < 1`
(see `AdmissibleThrust`), but fixing `c` does not help: the supremum `c²/(2 g (1-c)²)` is
still unattained (it would require a Dirac mass at `t = 0`, not in `L¹`). The physically
meaningful open problem (Tsiolkovsky variable-mass rocket, denominator `1 - ∫₀ᵗ f`,
Goddard bang-singular-bang) is a different, corrected statement. A `k ≡ 0` disproof of
`main` via `peak x_f < (∫f)²/(2 g (1-∫f)²)` is elementary once this lands on `main`. -/
theorem main :
    ∀ (g : ℝ) (k : ℝ → ℝ),
      0 < g → ContDiffOn ℝ 1 k (Ici 0) →
      ∃ (f : ℝ → ℝ) (hf : AdmissibleThrust f) (x : ℝ → ℝ) (v : ℝ → ℝ),
        IsRocketTrajectory g k f x v ∧
        ∀ (f' : ℝ → ℝ) (hf' : AdmissibleThrust f') (x' : ℝ → ℝ) (v' : ℝ → ℝ),
          IsRocketTrajectory g k f' x' v' →
          peak x' ≤ peak x := by
  sorry

end OMA.S_mo_173225
