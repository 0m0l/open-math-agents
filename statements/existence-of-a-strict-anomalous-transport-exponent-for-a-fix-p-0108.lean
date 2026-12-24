import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Existence of a strict anomalous transport exponent for a fixed Fibonacci quantum walk

Let `α = (√5 - 1) / 2` and `w(x) = ⌊(x + 1) α⌋ - ⌊x α⌋ ∈ {0, 1}` for `x ∈ ℤ`.
At each site `x`, apply the real orthogonal coin `[[u_x, v_x], [-v_x, u_x]]` with
`(u_x, v_x) = (3/5, 4/5)` when `w(x) = 0` and `(12/13, 5/13)` when `w(x) = 1`,
then shift the first (`+`) component one step right (`x ↦ x + 1`) and the second (`-`)
component one step left (`x ↦ x - 1`). Starting from `ψ_0(0) = (1, 0)` and `0` elsewhere,
let `ψ_t = U^t ψ_0`, `P_t(x) = |ψ_{t,+}(x)|² + |ψ_{t,-}(x)|²`, and
`M_2(T) = (1 / T) ∑_{t=1}^T ∑_{x ∈ ℤ} x² P_t(x)`.

Conjecture: `β_2 = lim_{T → ∞} log M_2(T) / (2 log T)` exists and satisfies `0 < β_2 < 1`.
-/

open scoped BigOperators

namespace OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

/-- Inverse golden ratio `α = (√5 - 1) / 2`. -/
noncomputable def alpha : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- The Sturmian Fibonacci word `w(x) = ⌊(x + 1) α⌋ - ⌊x α⌋ ∈ {0, 1}` on `ℤ`. -/
noncomputable def fibWord (x : ℤ) : ℤ :=
  Int.floor (((x + 1 : ℤ) : ℝ) * alpha) - Int.floor ((x : ℝ) * alpha)

/-- Coin entry `u_x`: `3/5` when `w(x) = 0`, and `12/13` when `w(x) = 1`. -/
noncomputable def coinU (x : ℤ) : ℂ :=
  if fibWord x = 0 then (3 / 5 : ℂ) else (12 / 13 : ℂ)

/-- Coin entry `v_x`: `4/5` when `w(x) = 0`, and `5/13` when `w(x) = 1`. -/
noncomputable def coinV (x : ℤ) : ℂ :=
  if fibWord x = 0 then (4 / 5 : ℂ) else (5 / 13 : ℂ)

/-- One step of the Fibonacci quantum walk `U = S ∘ C` on `ℤ → ℂ × ℂ`:
apply coin `[[u_x, v_x], [-v_x, u_x]]` at each site `x`, then shift the first component
one step right (`(S φ)_+(x) = φ_+(x - 1)`) and the second one step left (`(S φ)_-(x) = φ_-(x + 1)`). -/
noncomputable def walkStep (ψ : ℤ → ℂ × ℂ) : ℤ → ℂ × ℂ :=
  fun x =>
    (coinU (x - 1) * (ψ (x - 1)).1 + coinV (x - 1) * (ψ (x - 1)).2,
     -coinV (x + 1) * (ψ (x + 1)).1 + coinU (x + 1) * (ψ (x + 1)).2)

/-- Initial localized state `ψ_0(0) = (1, 0)` and `ψ_0(x) = (0, 0)` for `x ≠ 0`. -/
def initState : ℤ → ℂ × ℂ :=
  fun x => if x = 0 then (1, 0) else (0, 0)

/-- State `ψ_t = U^t ψ_0` after `t` discrete time steps. -/
noncomputable def stateAt (t : ℕ) : ℤ → ℂ × ℂ :=
  walkStep^[t] initState

/-- Position probability `P_t(x) = |ψ_{t,+}(x)|² + |ψ_{t,-}(x)|²`. -/
noncomputable def probAt (t : ℕ) (x : ℤ) : ℝ :=
  Complex.normSq (stateAt t x).1 + Complex.normSq (stateAt t x).2

/-- Cesàro time-averaged second moment `M_2(T) = (1 / T) ∑_{t=1}^T ∑_{x ∈ ℤ} x² P_t(x)`. -/
noncomputable def moment2 (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑' x : ℤ, ((x : ℝ) ^ 2) * probAt t x

/-- Conjecture: the anomalous transport exponent `β_2 = lim_{T → ∞} log M_2(T) / (2 log T)`
exists and satisfies `0 < β_2 < 1`. -/
theorem main :
    ∃ β₂ : ℝ, 0 < β₂ ∧ β₂ < 1 ∧
      Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
        Filter.atTop (nhds β₂) := by
  sorry

end OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
