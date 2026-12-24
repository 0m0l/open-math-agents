import Mathlib

/-!
LeftToSolve finance-erlang-dividend-barrier
Source: https://zenodo.org/records/24852662
Credit: @asieke
-/

namespace OMA.S_finance_erlang_dividend_barrier

open MeasureTheory Set

/-- The Erlang(3,1) density `y² e^{-y} / 2` (only used for `y ≥ 0`). -/
noncomputable def f (y : ℝ) : ℝ := y ^ 2 * Real.exp (-y) / 2

/-- The distribution function `F(x) = ∫₀ˣ f`. -/
noncomputable def F (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y

/-- `W` is the scale function for discount rate `q` and premium `c`: it is continuous on
`[0,∞)` and, for all large `s`, its Laplace integral converges absolutely and equals
`1 / (c s - (1+q) + (1+s)⁻³)`. Values of `W` on the negative axis are irrelevant. -/
def IsScale (q c : ℝ) (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Ici 0) ∧
  ∃ S : ℝ, ∀ s : ℝ, S < s →
    IntegrableOn (fun x => Real.exp (-(s * x)) * W x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * W x =
      1 / (c * s - (1 + q) + ((1 + s) ^ 3)⁻¹)

/-- The derivative on `[0,∞)`: one-sided at `0`, two-sided at every `x > 0`. -/
noncomputable def D (W : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin W (Ici 0) x

/-- The critical value `c₀`. -/
noncomputable def c₀ (q : ℝ) : ℝ :=
  (1 + q) * sInf ((fun x => (q * x + ∫ y in (0 : ℝ)..x, (1 - F y)) / F x) '' Ioi 0)

/-- The premiums `c > c₀` with `W_c'(x) ≤ W_c'(0+)` for some `x > 0`. -/
def lowSet (q : ℝ) (W : ℝ → ℝ → ℝ) : Set ℝ :=
  {c | c₀ q < c ∧ ∃ x > 0, D (W c) x ≤ D (W c) 0}

/-- `a` is the largest global minimiser of `W'` on `[0,∞)`. -/
def IsLastMin (W : ℝ → ℝ) (a : ℝ) : Prop :=
  IsGreatest {b | 0 ≤ b ∧ ∀ x, 0 ≤ x → D W b ≤ D W x} a

/-- The value function of the barrier strategy at level `a`. -/
noncomputable def v (W : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x ≤ a then W x / D W a else x - a + W a / D W a

/-- `W c` is the scale function for each `c > 0`. The critical premium `c₁` is a genuine
real infimum (so the set is nonempty), and the largest minimiser exists. -/
theorem main :
    ∀ q : ℝ, 0 < q → ∀ W : ℝ → ℝ → ℝ, (∀ c, 0 < c → IsScale q c (W c)) →
      ∃ c₁ : ℝ, 0 < c₁ ∧ IsGLB (lowSet q W) c₁ ∧
        ∀ c, c₁ ≤ c → ∃ a, IsLastMin (W c) a ∧ 0 < D (W c) a ∧
          ∀ x, a < x →
            c - (1 + q) * v (W c) a x + ∫ y in (0 : ℝ)..x, v (W c) a (x - y) * f y ≤ 0 := by
  sorry

end OMA.S_finance_erlang_dividend_barrier
