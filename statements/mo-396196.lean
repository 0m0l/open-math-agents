import Mathlib

/-!
# Does Euclidean-like ball growth force homogeneous Hörmander vector fields to form a Carnot group?

Source: https://mathoverflow.net/questions/396196 (see also https://arxiv.org/abs/2003.09845)
Problem page: https://lefttosolve.com/p/mo-396196
Credit: @nlhoahiep

Let `X = (X_1, …, X_m)` be smooth vector fields on `ℝⁿ` with
* (H1) a dilation `δ_t(x) = (t^α₁ x₁, …, t^αₙ xₙ)`, integers `1 = α₁ ≤ ⋯ ≤ αₙ`, such that
  `X_j (f ∘ δ_t) = t (X_j f) ∘ δ_t` for all `t > 0`, smooth `f` and `j`;
* (H2) Hörmander's rank condition at `0`: `{Y(0) : Y ∈ Lie(X)}` spans `ℝⁿ`, where `Lie(X)` is the smallest Lie
  algebra of smooth vector fields containing `X_1, …, X_m`.
Let `N = dim Lie(X)`, `d_X` the Carnot–Carathéodory distance, `B(x, r) = {y : d_X(y, x) < r}` and
`Q = α₁ + ⋯ + αₙ`. It is known that `N = n` implies `|B(x, r)| = C r^Q` for all `x` and `r > 0`. Question: does the
converse hold?

Formalisation: points are `Fin n → ℝ` with Lebesgue measure. A vector field acts on functions by
`(X f)(x) = Df(x) (X(x))`, and `[Y, Z](x) = DZ(x) (Y(x)) - DY(x) (Z(x))`. `Lie(X)` is the smallest real subspace of
vector fields containing the `X_j` and closed under brackets; its members are smooth, smooth fields being closed under
brackets. `d_X(x, y) < r` means that some sub-unit curve joins `x` to `y` in a time `T < r`: a continuous `γ` with
`γ(t) = x + ∫₀ᵗ ∑_j u_j(s) X_j(γ(s)) ds` on `[0, T]` for a measurable control with `∑_j u_j(s)² ≤ 1`. `main` states
the converse: if `|B(x, r)| = C r^Q` for all `x` and `r > 0`, then `N = n`.
-/

namespace OMA.S_mo_396196

open MeasureTheory

/-- The Lie bracket `[Y, Z](x) = DZ(x) (Y(x)) - DY(x) (Z(x))` of vector fields on `ℝⁿ`. -/
noncomputable def bracket {n : ℕ} (Y Z : (Fin n → ℝ) → Fin n → ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  fun x => fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)

/-- `Lie(X)`: the smallest subspace of vector fields containing the `X_j` and closed under brackets. -/
noncomputable def lieAlgebra {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) :
    Submodule ℝ ((Fin n → ℝ) → Fin n → ℝ) :=
  sInf {L | (∀ j, X j ∈ L) ∧ ∀ Y ∈ L, ∀ Z ∈ L, bracket Y Z ∈ L}

/-- The dilation `δ_t(x) = (t^α₁ x₁, …, t^αₙ xₙ)`. -/
def dilation {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => t ^ α i * x i

/-- (H1): the `X_j` are homogeneous of degree 1 for the dilations with exponents `1 = α₁ ≤ ⋯ ≤ αₙ`. -/
def Homogeneous {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (α : Fin n → ℕ) : Prop :=
  Monotone α ∧ (∀ i : Fin n, i.val = 0 → α i = 1) ∧
    ∀ (t : ℝ) (f : (Fin n → ℝ) → ℝ), 0 < t → ContDiff ℝ (⊤ : ℕ∞) f → ∀ j x,
      fderiv ℝ (f ∘ dilation α t) x (X j x) = t * fderiv ℝ f (dilation α t x) (X j (dilation α t x))

/-- (H2): Hörmander's rank condition at `0`. -/
def RankConditionAtZero {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  Submodule.span ℝ ((fun Y : (Fin n → ℝ) → Fin n → ℝ => Y 0) '' (lieAlgebra X : Set _)) = ⊤

/-- `y` is reached from `x` in time `T` along a sub-unit curve. -/
def Reaches {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (x y : Fin n → ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧ ∃ (γ : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous γ ∧ Measurable u ∧
    (∀ s, ∑ j, u s j ^ 2 ≤ 1) ∧ γ T = y ∧
    ∀ t ∈ Set.Icc 0 T, γ t = x + ∫ s in (0 : ℝ)..t, ∑ j, u s j • X j (γ s)

/-- The Carnot–Carathéodory ball `B(x, r) = {y : d_X(y, x) < r}`. -/
def ball {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ T < r, Reaches X x y T}

/-- If the Carnot–Carathéodory balls of homogeneous Hörmander vector fields all have volume `C r^Q`, then
`dim Lie(X) = n`. -/
theorem main : ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (α : Fin n → ℕ), 1 ≤ n →
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) → Homogeneous X α → RankConditionAtZero X →
    (∃ C : ℝ, ∀ x r, 0 < r → volume (ball X x r) = ENNReal.ofReal (C * r ^ (∑ i, α i))) →
    Module.finrank ℝ (lieAlgebra X) = n := by
  sorry

end OMA.S_mo_396196
