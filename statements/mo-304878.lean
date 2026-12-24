import Mathlib

/-!
# Neumann, periodic and Dirichlet ground energies of `-Δ + V` on large cubes

Source: https://mathoverflow.net/questions/304878

Credit: @pankajarm

Question: for `H = -Δ + V` on a nice bounded domain (a ball or a cube), with ground energies
`λ_D, λ_N, λ_P` for Dirichlet, Neumann and periodic boundary conditions, are there bounds on
`|λ_P - λ_D|`, `|λ_N - λ_D|`, `|λ_N - λ_P|` in terms of the domain and `V`? In particular, can an
asymptotic statement about `λ_D` on growing domains be transferred to `λ_N` and `λ_P`?

Answer formalized here (IMS localization on the cube `Q_R = [-R, R]ⁿ`). There is an absolute
constant `C > 0` (independent of the dimension, the potential and the size) such that for every
continuous `V`:
* `λ_N(R) ≤ λ_P(R) ≤ λ_D(R)` (inclusion of trial classes);
* if `a ≤ V ≤ b` on `Q_R` then `λ_P - λ_N ≤ b - a` and `λ_D - λ_N ≤ n (π / 2R)² + (b - a)`;
* localization bound: if `V ≥ m` on the boundary layer `{x ∈ Q_R : |xᵢ| > R/4 for some i}`, then
  `λ_N(R) ≥ min (λ_D(R), m) - C n / R²`. So whenever the potential near the boundary lies above
  the Dirichlet level, `0 ≤ λ_D - λ_P ≤ λ_D - λ_N ≤ C n / R²`;
* transfer at infinity: if `V(x) → L` as `|x| → ∞` then `λ_D(R) - λ_N(R) → 0`; if `V(x) → +∞`
  (a confining potential) then `λ_D(R) - λ_N(R) ≤ C n / R²` for all large `R`. In both cases the
  three ground energies share the same asymptotics as `R → ∞` (since `λ_N ≤ λ_P ≤ λ_D`).

Reading choices:
* The domain is the closed cube `Q_R = [-R, R]ⁿ` in `ℝⁿ = Fin n → ℝ` (the question allows a cube),
  with Lebesgue measure; `n ≥ 1`.
* Ground energies are defined variationally, as infima of the Rayleigh quotient
  `(∫_{Q_R} (|∇u|² + V u²)) / ∫_{Q_R} u²` over trial functions `u : ℝⁿ → ℝ` that are `C¹` with
  `∫_{Q_R} u² > 0`, where `|∇u|² = ∑ᵢ (∂ᵢ u)²`. The boundary condition is imposed on the trial
  class, as in the form domain: Neumann = no condition; Dirichlet = `u = 0` on the boundary of
  `Q_R`; periodic = `u` takes equal values at opposite boundary points `xᵢ = -R` and `xᵢ = R`.
  `C¹` functions are dense in the respective form domains, so these are the usual ground energies.
* `V` is continuous on `ℝⁿ` (the question assumes `V` smooth); limits at infinity are along the
  cocompact filter.
-/

namespace OMA.S_mo_304878

open MeasureTheory Set Filter

/-- Points of `ℝⁿ` in coordinates. -/
abbrev Pt (n : ℕ) := Fin n → ℝ

/-- The closed cube `[-R, R]ⁿ`. -/
def box (n : ℕ) (R : ℝ) : Set (Pt n) := Icc (fun _ => -R) (fun _ => R)

/-- A point with some coordinate equal to `±R` (a boundary point of the cube when it lies in it). -/
def OnFace {n : ℕ} (R : ℝ) (x : Pt n) : Prop := ∃ i, x i = -R ∨ x i = R

/-- Dirichlet trial condition: vanishing on the boundary of the cube. -/
def VanishOnFaces {n : ℕ} (R : ℝ) (u : Pt n → ℝ) : Prop :=
  ∀ x ∈ box n R, OnFace R x → u x = 0

/-- Periodic trial condition: equal values at opposite faces. -/
def MatchOnFaces {n : ℕ} (R : ℝ) (u : Pt n → ℝ) : Prop :=
  ∀ x ∈ box n R, ∀ i, x i = -R → u (Function.update x i R) = u x

/-- `|∇u|²` at a point, as the sum of squared partial derivatives. -/
noncomputable def gradSq {n : ℕ} (u : Pt n → ℝ) (x : Pt n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2

/-- The Rayleigh quotient of `-Δ + V` on the cube `[-R, R]ⁿ`. -/
noncomputable def rayleigh {n : ℕ} (R : ℝ) (V : Pt n → ℝ) (u : Pt n → ℝ) : ℝ :=
  (∫ x in box n R, gradSq u x + V x * u x ^ 2) / ∫ x in box n R, u x ^ 2

/-- Ground energy: infimum of the Rayleigh quotient over nonzero `C¹` trial functions
satisfying the boundary condition `bc`. -/
noncomputable def groundEnergy {n : ℕ} (R : ℝ) (V : Pt n → ℝ) (bc : (Pt n → ℝ) → Prop) : ℝ :=
  sInf (rayleigh R V '' {u | ContDiff ℝ 1 u ∧ bc u ∧ 0 < ∫ x in box n R, u x ^ 2})

/-- Neumann ground energy. -/
noncomputable def lamN {n : ℕ} (V : Pt n → ℝ) (R : ℝ) : ℝ := groundEnergy R V (fun _ => True)

/-- Periodic ground energy. -/
noncomputable def lamP {n : ℕ} (V : Pt n → ℝ) (R : ℝ) : ℝ := groundEnergy R V (MatchOnFaces R)

/-- Dirichlet ground energy. -/
noncomputable def lamD {n : ℕ} (V : Pt n → ℝ) (R : ℝ) : ℝ := groundEnergy R V (VanishOnFaces R)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ V : Pt n → ℝ, Continuous V →
      (∀ R : ℝ, 0 < R → lamN V R ≤ lamP V R ∧ lamP V R ≤ lamD V R) ∧
      (∀ R a b : ℝ, 0 < R → (∀ x ∈ box n R, a ≤ V x ∧ V x ≤ b) →
        lamP V R - lamN V R ≤ b - a ∧
        lamD V R - lamN V R ≤ (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + (b - a)) ∧
      (∀ R m : ℝ, 0 < R → (∀ x ∈ box n R, (∃ i, R / 4 < |x i|) → m ≤ V x) →
        min (lamD V R) m - C * n / R ^ 2 ≤ lamN V R) ∧
      (∀ L : ℝ, Tendsto V (cocompact (Pt n)) (nhds L) →
        Tendsto (fun R => lamD V R - lamN V R) atTop (nhds 0)) ∧
      (Tendsto V (cocompact (Pt n)) atTop →
        ∀ᶠ R in atTop, lamD V R - lamN V R ≤ C * n / R ^ 2) := by
  sorry

end OMA.S_mo_304878
