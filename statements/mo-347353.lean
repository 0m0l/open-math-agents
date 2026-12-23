import Mathlib

/-!
# Is the Wronskian of holomorphic differentials a line bundle on a Riemann surface?

Source: https://mathoverflow.net/questions/347353
Credit: @pankajarm

What is asked: for holomorphic 1-forms `ω_1, ..., ω_g` on a Riemann surface, written `ω_k = f_k dz`
in a coordinate `z`, the asker sets `W_z = det (f_k^(m))` (rows `m = 0, ..., g-1` are derivative
orders, columns `k` are the forms) and notes that `W_z = (dz'/dz)^N W_z'` on overlaps with
`N = g(g+1)/2`, and that a change of basis `ω_j = sum_k c_jk ω'_k` multiplies `W` by `det (c_jk)`.
Is the Wronskian a line bundle? If not, how should one think of it?

What is stated (the answer): the Wronskian is not a line bundle but a holomorphic SECTION of the
line bundle `K^N`, `K` the canonical bundle, that is a holomorphic `N`-differential, determined by the
basis up to the nonzero constant `det (c_jk)`, and it is a nonzero section with isolated zeros
when the forms are linearly independent and the surface is connected. Precisely, for every complex
one-dimensional manifold `X` (charts `chartAt ℂ x`, holomorphic transition maps) and every family of
`g` holomorphic 1-forms:
(a) the derivative `dz'/dz` of each transition map is nonzero on the overlap and these derivatives
    satisfy the cocycle rule on triple overlaps, so their `N`-th powers are the transition functions
    of a holomorphic line bundle (this is `K^N`);
(b) each local Wronskian is holomorphic on its chart;
(c) on every overlap `W_z = (dz'/dz)^N W_z'`, which says exactly that the local Wronskians are the
    local representatives of one section of the line bundle in (a);
(d) a change of basis by a matrix `C` multiplies the section by `det C`;
(e) if `X` is connected and the forms are linearly independent, then near every point of every
    chart the local Wronskian has no zero other than possibly that point (the section is nonzero
    and its zeros are isolated, so it gives a divisor, the Weierstrass divisor).

Reading choices:
- A Riemann surface is modelled as a topological space with a `ChartedSpace ℂ X` structure whose
  transition maps `chartAt ℂ y ∘ (chartAt ℂ x).symm` are complex analytic on the overlap
  (`HolomorphicAtlas`). Charts are indexed by points through `chartAt`. Hausdorffness,
  compactness and the genus are not needed and are dropped, so this is more general than asked:
  `g` is any number of forms (for a compact surface of genus `g` and a basis of `Ω(X)` this is the
  asker's setting).
- A holomorphic 1-form is given by its local coefficients: a function `f x` on the target of each
  chart `chartAt ℂ x`, analytic there, with `f x z = f y (τ z) * τ'(z)` on overlaps, where `τ` is the
  transition map from the chart at `x` to the chart at `y`; this is `f dz = f' dz'`.
- Derivatives are `iteratedDeriv`; all claims are made only at points of chart targets, where the
  coefficient functions are analytic, so no junk value enters.
- Linear independence of the forms: the only constants `c_k` with `sum_k c_k ω_k = 0` (as local
  coefficients on every chart target) are all zero.
- `N = g * (g + 1) / 2` uses natural number division, which is exact since `g * (g + 1)` is even.
Asks left out: none of substance; how else to visualize it is answered by (c) and (e).
-/

namespace OMA.S_mo_347353

/-- The transition map from the chart at `x` to the chart at `y`. -/
noncomputable def transition {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (x y : X) : ℂ → ℂ :=
  fun z => chartAt ℂ y ((chartAt ℂ x).symm z)

/-- The overlap of the charts at `x` and at `y`, seen in the coordinate of the chart at `x`. -/
def overlap {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (x y : X) : Set ℂ :=
  (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source

/-- All transition maps are holomorphic: `X` is a Riemann surface (a complex curve). -/
def HolomorphicAtlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∀ x y : X, AnalyticOnNhd ℂ (transition x y) (overlap x y)

/-- `f` gives the local coefficients of a holomorphic 1-form: `f x` is holomorphic on the chart at
`x`, and `f x dz = f y dz'` on overlaps. -/
def IsHolomorphicOneForm {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : X → ℂ → ℂ) : Prop :=
  (∀ x, AnalyticOnNhd ℂ (f x) (chartAt ℂ x).target) ∧
    ∀ x y : X, ∀ z ∈ overlap x y, f x z = f y (transition x y z) * deriv (transition x y) z

/-- The Wronskian matrix: the entry in row `m`, column `k` is the `m`-th derivative of `h k`. -/
noncomputable def wronskianMatrix {g : ℕ} (h : Fin g → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  fun m k => iteratedDeriv m (h k) z

/-- The Wronskian determinant of `g` functions. -/
noncomputable def wronskian {g : ℕ} (h : Fin g → ℂ → ℂ) (z : ℂ) : ℂ :=
  (wronskianMatrix h z).det

/-- The Wronskian `W_z` of the forms `ω` in the coordinate of the chart at `x`. -/
noncomputable def localWronskian {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}
    (ω : Fin g → X → ℂ → ℂ) (x : X) (z : ℂ) : ℂ :=
  wronskian (fun k => ω k x) z

/-- The forms `ω` are linearly independent over `ℂ`. -/
def FormsLinearIndependent {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}
    (ω : Fin g → X → ℂ → ℂ) : Prop :=
  ∀ c : Fin g → ℂ, (∀ x : X, ∀ z ∈ (chartAt ℂ x).target, ∑ k, c k * ω k x z = 0) → c = 0

theorem main : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X], HolomorphicAtlas X →
    ∀ (g : ℕ) (ω : Fin g → X → ℂ → ℂ), (∀ k, IsHolomorphicOneForm (ω k)) →
      ((∀ x y : X, ∀ z ∈ overlap x y, deriv (transition x y) z ≠ 0) ∧
        (∀ x y w : X, ∀ z ∈ overlap x y, transition x y z ∈ overlap y w →
          deriv (transition x w) z =
            deriv (transition y w) (transition x y z) * deriv (transition x y) z)) ∧
      (∀ x : X, AnalyticOnNhd ℂ (localWronskian ω x) (chartAt ℂ x).target) ∧
      (∀ x y : X, ∀ z ∈ overlap x y,
        localWronskian ω x z =
          deriv (transition x y) z ^ (g * (g + 1) / 2) * localWronskian ω y (transition x y z)) ∧
      (∀ (C : Matrix (Fin g) (Fin g) ℂ) (x : X), ∀ z ∈ (chartAt ℂ x).target,
        localWronskian (fun j y w => ∑ k, C j k * ω k y w) x z = C.det * localWronskian ω x z) ∧
      (PreconnectedSpace X → FormsLinearIndependent ω →
        ∀ x : X, ∀ z ∈ (chartAt ℂ x).target,
          ∀ᶠ w in nhdsWithin z {z}ᶜ, localWronskian ω x w ≠ 0) := by sorry

end OMA.S_mo_347353
