import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENat

/-!
# At what rates can creatures in a conservative cellular automata expand?

Source: https://mathoverflow.net/questions/283819

Let `A` be a finite set containing `0` equipped with the discrete topology and a weight function
`w : A → ℕ` with `w 0 = 0` and `0 < w a` for every `a ≠ 0`. A one-dimensional cellular automaton
`φ : (ℤ → A) → (ℤ → A)` is a continuous map commuting with the shift `τ(x)_n = x_{n - 1}`, and `φ`
is conservative for `w` if `Σ(φ(x)) = Σ(x)` for all `x : ℤ → A`, where `Σ(x) = ∑' n : ℤ, w(x_n)`.
For a configuration `x` with `Σ(x) < ∞`, define its width `W(x) = max {m - n | x_m ≠ 0, x_n ≠ 0}`
(equal to `0` when at most one coordinate is nonzero) and growth `G(φ, x)(n) = W(φ^n(x))`. Writing
`f ≃ g` when `f(n) ≤ r * g(r * n)` and `g(n) ≤ s * f(s * n)` for all `n : ℕ` and some `r, s > 0`,
and `f_r(n) = ⌊1 + n^r⌋₊`, Joseph Van Name asks whether the set of realizable power-law exponents
`r ∈ [0, 1]` with `f_r ≃ G(φ, x)` equals `ℚ ∩ [0, 1]`.
-/

namespace OMA.S_mo_283819

/-- The right shift `τ(x)_n = x_{n - 1}` on bi-infinite configurations `ℤ → A`. -/
def shift {A : Type*} (x : ℤ → A) (n : ℤ) : A :=
  x (n - 1)

/-- A one-dimensional cellular automaton on `A^ℤ`: a continuous map commuting with `shift`. -/
def IsCellularAutomaton {A : Type*} [TopologicalSpace A] (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Continuous φ ∧ ∀ x : ℤ → A, φ (shift x) = shift (φ x)

/-- An admissible weight function on `(A, 0)`: `w 0 = 0` and `0 < w a` for all `a ≠ 0`. -/
def IsWeightFunction {A : Type*} [Zero A] (w : A → ℕ) : Prop :=
  w 0 = 0 ∧ ∀ a : A, a ≠ 0 → 0 < w a

/-- Total weight `Σ(x) = ∑' n : ℤ, (w (x n) : ℕ∞)` of a configuration `x : ℤ → A`. -/
noncomputable def totalWeight {A : Type*} (w : A → ℕ) (x : ℤ → A) : ℕ∞ :=
  ∑' n : ℤ, (w (x n) : ℕ∞)

/-- A map `φ : A^ℤ → A^ℤ` is conservative for `w` if it preserves `totalWeight w` everywhere. -/
def IsConservative {A : Type*} (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∀ x : ℤ → A, totalWeight w (φ x) = totalWeight w x

/-- Spatial width `W(x) = sup {d : ℕ | ∃ m n : ℤ, x m ≠ 0 ∧ x n ≠ 0 ∧ (d : ℤ) = m - n}` of `x`. -/
noncomputable def width {A : Type*} [Zero A] (x : ℤ → A) : ℕ :=
  sSup {d : ℕ | ∃ m n : ℤ, x m ≠ 0 ∧ x n ≠ 0 ∧ (d : ℤ) = m - n}

/-- Width-expansion function `G(φ, x)(n) = W(φ^n(x))`. -/
noncomputable def growth {A : Type*} [Zero A] (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A) (n : ℕ) : ℕ :=
  width ((φ^[n]) x)

/-- Coarse growth equivalence `f ≃ g`: `f(n) ≤ r * g(r * n)` and `g(n) ≤ s * f(s * n)` for all
`n : ℕ` and some positive integers `r, s`. -/
def AsympEquiv (f g : ℕ → ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (∀ n : ℕ, f n ≤ r * g (r * n)) ∧ (∀ n : ℕ, g n ≤ s * f (s * n))

/-- The power-law test function `f_r(n) = ⌊1 + n^r⌋₊`. -/
noncomputable def powerGrowth (r : ℝ) (n : ℕ) : ℕ :=
  ⌊1 + (n : ℝ) ^ r⌋₊

/-- A function `f : ℕ → ℕ` is a realizable expansion rate if `f ≃ G(φ, x)` for some finite
discrete pointed alphabet `A`, admissible weight `w`, conservative one-dimensional cellular
automaton `φ`, and finite-weight configuration `x`. -/
def IsRealizableGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Zero A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) (x : ℤ → A),
    IsWeightFunction w ∧ IsCellularAutomaton φ ∧ IsConservative w φ ∧
    totalWeight w x ≠ ⊤ ∧ AsympEquiv f (growth φ x)

/-- A real number `r` is a realizable expansion exponent if `powerGrowth r` is realizable. -/
def IsRealizableExponent (r : ℝ) : Prop :=
  IsRealizableGrowth (powerGrowth r)

/-- Does the set of realizable conservative cellular automaton power-law exponents `r ∈ [0, 1]`
equal `ℚ ∩ [0, 1]`? -/
theorem main :
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ IsRealizableExponent r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = r} := by
  sorry

end OMA.S_mo_283819
