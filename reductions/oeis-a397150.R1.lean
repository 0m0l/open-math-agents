import OMAStatements.S_oeis_a397150

/-!
For the particular irrational in A397150 a metric theorem for almost all
numbers does not suffice. Separate the logarithmic cylinder length from
approximation by decimal rationals. A fixed additive loss is harmless.
-/

namespace OMA.R_oeis_a397150_R1

open OMA.S_oeis_a397150 Filter
open scoped Topology

/-- At the first disagreement the interval contains a decimal grid point.
One step earlier the scaled length was at most one. -/
def H1 : Prop :=
  ∀ (x y : ℚ) (z : ℝ), x ≠ y → |(x : ℝ)-y| ≤ 1 → z ∈ Set.uIcc (x : ℝ) (y : ℝ) →
  let k := sInf {j : ℕ | ⌊(10 : ℚ)^j*x⌋ ≠ ⌊(10 : ℚ)^j*y⌋}
  (k : ℝ) ≤ -Real.log |(x : ℝ)-y| / Real.log 10 + 1 ∧
  ∃ j : ℤ, |z - (j : ℝ) / 10^k| ≤ |(x : ℝ)-y|

/-- Convert a two-sided family of precision estimates to the inverse rate. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℕ) (D : ℕ → ℝ) (L : ℝ), 0 < L →
    Tendsto (fun n : ℕ => D n / n) atTop (𝓝 L⁻¹) →
    (∀ n, (b n : ℝ) ≤ D n + 1) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, D n ≤ C + (1+ε) * b n) →
    Tendsto (fun n : ℕ => (n : ℝ) / b n) atTop (𝓝 L)

/-- Denominator growth for the ordered Euclidean expansions, with the
fixed infinite continued fraction inside every cylinder. -/
def H3 : Prop :=
  let x := fun n => ev (0 :: s n)
  let y := fun n => ev ((0 :: s n) ++ [1])
  let D := fun n => -Real.log |(x n : ℝ)-y n| / Real.log 10
  ∃ z : ℝ, Irrational z ∧ Tendsto (fun n => (x n : ℝ)) atTop (𝓝 z) ∧
    (∀ n, x n ≠ y n ∧ |(x n : ℝ)-y n| ≤ 1 ∧ z ∈ Set.uIcc (x n : ℝ) (y n : ℝ)) ∧
    Tendsto (fun n : ℕ => D n / n) atTop
      (𝓝 ((6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)⁻¹))

/-- The limit has decimal approximation exponent one. Equivalently,
blocks of only zeros or only nines have sublinear length. -/
def H4 : Prop :=
  ∀ z : ℝ, Irrational z →
    Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (k : ℕ) (j : ℤ),
      -Real.log |z - (j : ℝ) / 10^k| / Real.log 10 ≤ C + (1+ε)*k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a397150.main := by
  intro grid rate geometry digits
  obtain ⟨z,irr,conv,seg,width⟩ := geometry
  have lg : 0 < Real.log 10 := Real.log_pos (by norm_num)
  apply rate a _ _ (by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity) width
  · intro n
    exact (grid _ _ z (seg n).1 (seg n).2.1 (seg n).2.2).1
  · intro ε he
    obtain ⟨C,bound⟩ := digits z irr conv ε he
    refine ⟨C, fun n => ?_⟩
    obtain ⟨j,hj⟩ := (grid _ _ z (seg n).1 (seg n).2.1 (seg n).2.2).2
    have ne : z ≠ (j : ℝ) / 10^(a n) := by
      intro h
      apply irr
      exact ⟨(j : ℚ) / 10^(a n), by push_cast; exact h.symm⟩
    apply le_trans _ (bound (a n) j)
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr ne)) hj)) lg.le

end OMA.R_oeis_a397150_R1
