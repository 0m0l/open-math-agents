import OMAStatements.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

/-!
Normalize the summatory function by its argument and use logarithmic
coordinates. The order k forward difference then kills the entire main
term. To invert the difference operator we only need a qualitative
asymptotic to fix the boundary values at infinity.

For a negative exponent a, a bound C exp(a t) for a first difference
costs a factor 1 / (1 - exp a) on inversion. The argument works on
every translate of the integer lattice with the same constant.
-/

namespace OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x
open Filter Asymptotics Real
open scoped Topology

/-- Qualitative main term with no prescribed rate of convergence. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    Tendsto (fun t : ℝ => Dk k (exp t) / exp t - P.eval t) atTop (𝓝 0)

/-- Cancellation in an alternating sum of normalized counts at k+1
geometrically spaced arguments. No polynomial occurs in this estimate. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℝ, ((k : ℝ) - 1) / (2 * k) - 1 < a → a < 0 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      |(fwdDiff 1)^[k] (fun u : ℝ => Dk k (exp u) / exp u) t| ≤ C * exp (a * t)

lemma invertStep (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    {a C : ℝ} (ha : a < 0) (hc : 0 ≤ C)
    (h : ∀ᶠ t : ℝ in atTop, |fwdDiff 1 f t| ≤ C * exp (a * t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop, |f t| ≤ K * exp (a * t) := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr ha)
  let K := C / (1 - exp a)
  have hK : 0 ≤ K := div_nonneg hc hp.le
  have ratio : K * (1 - exp a) = C := div_mul_cancel₀ C hp.ne'
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  let E (t : ℝ) := |f t| - K * exp (a * t)
  have step (t : ℝ) (ht : T ≤ t) : E t ≤ E (t + 1) := by
    have b : |f (t + 1) - f t| ≤ C * exp (a * t) := hT t ht
    have tri : |f t| ≤ |f (t + 1)| + |f (t + 1) - f t| := by
      simpa using abs_sub (f (t + 1)) (f (t + 1) - f t)
    unfold E
    rw [mul_add, mul_one, exp_add]
    linarith [congrArg (fun u => u * exp (a * t)) ratio]
  refine ⟨K, hK, eventually_atTop.2 ⟨T, fun t ht => ?_⟩⟩
  have it (n : ℕ) : E t ≤ E (t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (step _ (ht.trans (le_add_of_nonneg_right (by positivity))))
  have lim : Tendsto (fun n : ℕ => f (t + n)) atTop (𝓝 0) :=
    hf.comp (tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop)
  have z : E t ≤ |(0 : ℝ)| := ge_of_tendsto lim.abs (Eventually.of_forall fun n =>
    (it n).trans (sub_le_self _ (mul_nonneg hK (exp_pos _).le)))
  rw [abs_zero] at z
  exact sub_nonpos.mp z

private lemma invertAll (k : ℕ) (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    {a : ℝ} (ha : a < 0)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, |(fwdDiff 1)^[k] f t| ≤ C * exp (a * t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop, |f t| ≤ K * exp (a * t) := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih =>
    have lim : Tendsto (fwdDiff 1 f) atTop (𝓝 0) := by
      change Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 0)
      simpa only [sub_zero, Function.comp_def, id_eq] using
        (hf.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hf
    rw [Function.iterate_succ_apply] at h
    obtain ⟨C, hc, hC⟩ := ih _ lim h
    exact invertStep f hf ha hc hC

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x.main := by
  intro asymp cancel k hk
  obtain ⟨P, deg, lim⟩ := asymp k hk
  refine ⟨P, deg, fun ε hε => ?_⟩
  let θ := ((k : ℝ) - 1) / (2 * k)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have small : θ < 1 := by
    unfold θ
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let a := min (θ + ε - 1) ((θ - 1) / 2)
  have ha : a < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hlo : θ - 1 < a := lt_min (by linarith) (by linarith)
  have hhi : 1 + a ≤ θ + ε := by
    have : a ≤ θ + ε - 1 := min_le_left _ _
    linarith
  let f (t : ℝ) := Dk k (exp t) / exp t - P.eval t
  have eq : (fun t : ℝ => Dk k (exp t) / exp t) = f + P.eval := by
    ext t
    simp [f]
  have vanish : (fwdDiff 1)^[k] P.eval = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)
  have b := cancel k hk a hlo ha
  rw [eq, fwdDiff_iter_add, vanish, add_zero] at b
  obtain ⟨C, hc, bound⟩ := invertAll k f lim ha b
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually bound, eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hx0 : 0 < x := zero_lt_one.trans_le h1
  have err : Dk k x - x * P.eval (log x) = x * f (log x) := by
    unfold f
    rw [exp_log hx0, mul_sub, mul_div_cancel₀ _ hx0.ne']
  simp only [Real.norm_eq_abs, err, abs_mul, abs_of_pos hx0, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc
    _ ≤ x * (C * exp (a * log x)) := mul_le_mul_of_nonneg_left hx hx0.le
    _ = C * x ^ (1 + a) := by
      rw [rpow_def_of_pos hx0, mul_add, mul_one, exp_add, exp_log hx0, mul_comm a]
      ring
    _ ≤ C * x ^ (θ + ε) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1 hhi) hc

end OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2
