import Mathlib

/-!
# Does the count of polymer chains grow by a steady factor at each added monomer in three and four dimensions?

Source: https://arxiv.org/abs/2612.09165
Problem page: https://lefttosolve.com/chemistry/p/saw-one-step-ratio-limit
Credit: @nlhoahiep

For `d ≥ 1` let `c_n` be the number of self-avoiding walks with `n` steps on `ℤ^d` from the origin and
`μ = lim c_n^(1/n)`, a limit known to exist. Prove or disprove: for `d = 3` and for `d = 4`, `c_{n+1}/c_n → μ`.

Formalisation: `c_n` is the cardinality of the finite set `saw d n`. The limit `μ` is not named: `main` says that
whenever `c_n^(1/n) → μ` (which holds for some `μ`, by Hammersley and Morton), also `c_{n+1}/c_n → μ`.
-/

namespace OMA.S_saw_one_step_ratio_limit

open Filter Topology

/-- The self-avoiding walks with `n` steps on `ℤ^d` from the origin: `w 0 = 0`, consecutive points at `ℓ¹` distance 1
(one unit lattice step), and no point visited twice. -/
def saw (d n : ℕ) : Set (Fin (n + 1) → Fin d → ℤ) :=
  {w | w 0 = 0 ∧ Function.Injective w ∧ ∀ j : Fin n, ∑ i, |w j.succ i - w j.castSucc i| = 1}

/-- `c_n`, the number of `n`-step self-avoiding walks on `ℤ^d`. -/
noncomputable def count (d n : ℕ) : ℕ := (saw d n).ncard

/-- In dimensions 3 and 4 the one-step ratio `c_{n+1}/c_n` tends to the connective constant. -/
theorem main : ∀ d : ℕ, d = 3 ∨ d = 4 → ∀ μ : ℝ,
    Tendsto (fun n : ℕ => (count d n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 μ) →
    Tendsto (fun n : ℕ => (count d (n + 1) : ℝ) / count d n) atTop (𝓝 μ) := by
  sorry

end OMA.S_saw_one_step_ratio_limit
