import Mathlib

/-!
# MathOverflow 214610: When is the time one map of a suspension flow ergodic?

Source: https://mathoverflow.net/questions/214610
Credit: @YevhenDiachenko0

Setting of the post: `(Σ, σ)` is the full shift on `k` symbols, `μ` an ergodic `σ`-invariant
probability measure, `f : Σ → ℝ⁺` a Hölder roof function, `Σ_f = {(a, t) : 0 ≤ t ≤ f a}`,
`μ_f = (μ × Leb)|_{Σ_f}`, `φ` the suspension flow and `T` its time-one map. The asker guesses that
`(Σ_f, T, μ_f)` is ergodic unless `f` is cohomologous to a rational constant. We state this guess:
if `f` is not cohomologous to any rational constant, then `T` is ergodic for `μ_f`.

Conventions. `Σ = ℕ → Fin k` (one-sided full shift, product sigma-algebra). Hölder means: there
are `C` and `0 < θ < 1` with `|f x - f y| ≤ C θ^n` whenever `x` and `y` agree on the first `n`
coordinates (Hölder for the usual metrics `β^{n(x,y)}`, any exponent). `f` is cohomologous to the
constant `c` if `f = c + u ∘ σ - u` holds `μ`-almost everywhere for some measurable `u : Σ → ℝ`
(the weakest notion, so the stated guess is as weak as possible). The flow moves `(a, t)` up at
unit speed with `(a, f a)` identified with `(σ a, 0)`; on the fundamental domain `0 ≤ t < f a` its
time-one map is `(a, t) ↦ (σ^N a, t + 1 - S_N f a)`, `S_n f = ∑_{i<n} f ∘ σ^i`, `N` least with
`t + 1 < S_{N+1} f a` (`timeOne`; points where no such `N` exists are left fixed).
-/

namespace OMA.S_mo_214610

open MeasureTheory

/-- The shift `σ` on `Σ = ℕ → Fin k`. -/
def shift {k : ℕ} (a : ℕ → Fin k) : ℕ → Fin k := fun n => a (n + 1)

/-- The Birkhoff sum `S_n f (a) = ∑_{i < n} f (σ^i a)`. -/
noncomputable def birkhoffS {k : ℕ} (f : (ℕ → Fin k) → ℝ) (n : ℕ) (a : ℕ → Fin k) : ℝ :=
  ∑ i ∈ Finset.range n, f (shift^[i] a)

/-- The time-one map of the suspension flow under the roof `f`, on `Σ × ℝ`. -/
noncomputable def timeOne {k : ℕ} (f : (ℕ → Fin k) → ℝ) (p : (ℕ → Fin k) × ℝ) :
    (ℕ → Fin k) × ℝ := by
  classical
  exact if h : ∃ n : ℕ, p.2 + 1 < birkhoffS f (n + 1) p.1 then
    (shift^[Nat.find h] p.1, p.2 + 1 - birkhoffS f (Nat.find h) p.1)
  else p

/-- `Σ_f = {(a, t) : 0 ≤ t ≤ f a}`. -/
def suspSet {k : ℕ} (f : (ℕ → Fin k) → ℝ) : Set ((ℕ → Fin k) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ f p.1}

/-- `μ_f = (μ × Leb)` restricted to `Σ_f`. -/
noncomputable def suspMeasure {k : ℕ} (μ : Measure (ℕ → Fin k)) (f : (ℕ → Fin k) → ℝ) :
    Measure ((ℕ → Fin k) × ℝ) :=
  (μ.prod volume).restrict (suspSet f)

/-- Hölder continuity on the full shift. -/
def IsHolder {k : ℕ} (f : (ℕ → Fin k) → ℝ) : Prop :=
  ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (x y : ℕ → Fin k) (n : ℕ), (∀ i < n, x i = y i) → |f x - f y| ≤ C * θ ^ n

/-- `f` is cohomologous (mod `μ`, measurable transfer function) to the constant `c`. -/
def CohomologousToConst {k : ℕ} (μ : Measure (ℕ → Fin k)) (f : (ℕ → Fin k) → ℝ) (c : ℝ) :
    Prop :=
  ∃ u : (ℕ → Fin k) → ℝ, Measurable u ∧ ∀ᵐ a ∂μ, f a = c + u (shift a) - u a

theorem main : ∀ (k : ℕ) (μ : Measure (ℕ → Fin k)) (f : (ℕ → Fin k) → ℝ),
    IsProbabilityMeasure μ → Ergodic shift μ → IsHolder f → (∀ a, 0 < f a) →
    (¬ ∃ c : ℚ, CohomologousToConst μ f (c : ℝ)) →
    Ergodic (timeOne f) (suspMeasure μ f) := by
  sorry

end OMA.S_mo_214610
