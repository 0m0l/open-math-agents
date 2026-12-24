import OMAReductions.R_oeis_a151800_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Monotonicity of the allowance follows from an exponential lower bound
and a polynomial identity expressed as a sum of squares.
The initial inequality follows by comparing fourth powers.
-/

namespace A151800AllowanceProof

lemma cube_le_exp (t : ℝ) (ht : 0 ≤ t) : t ^ 3 ≤ 2 * Real.exp t + t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  norm_num [Finset.sum_range_succ] at h
  nlinarith [sq_nonneg (t ^ 2 - 4 * t - 4), sq_nonneg (2 * t + 1)]

lemma log_cube_le (x : ℝ) (hx : 1 ≤ x) : (Real.log x) ^ 3 ≤ 2 * x + Real.log x := by
  have h := cube_le_exp (Real.log x) (Real.log_nonneg hx)
  rwa [Real.exp_log (by linarith : 0 < x)] at h

noncomputable def allowance (x : ℝ) : ℝ :=
  Real.exp (Real.log x * Real.exp (Real.log x / x)) - x

noncomputable def allowanceDeriv (x : ℝ) : ℝ :=
  Real.exp (Real.log x * (Real.exp (Real.log x / x) - 1) + Real.log x / x) *
    (1 - Real.log x * (Real.log x - 1) / x) - 1

lemma allowance_eq {x : ℝ} (hx : 0 < x) :
    allowance x = x ^ (x ^ (1 / x)) - x := by
  simp [allowance, Real.rpow_def_of_pos hx, div_eq_mul_inv]

lemma allowance_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt allowance (allowanceDeriv x) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hd := (hlog.mul (hlog.div (hasDerivAt_id x) hx.ne').exp).exp.sub
    (hasDerivAt_id x)
  have he : Real.exp (Real.log x * Real.exp (Real.log x / x)) =
      x * Real.exp (Real.log x * (Real.exp (Real.log x / x) - 1)) := by
    calc
      _ = Real.exp (Real.log x + Real.log x * (Real.exp (Real.log x / x) - 1)) := by
        congr 1
        ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hx]
  apply hd.congr_deriv
  unfold allowanceDeriv
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  rw [Real.exp_add, he]
  field_simp
  ring

lemma derivative_nonneg_algebra {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L)
    (hL3 : L ^ 3 ≤ 2 * x + L) :
    0 ≤ Real.exp (L * (Real.exp (L / x) - 1) + L / x) *
      (1 - L * (L - 1) / x) - 1 := by
  let A := L * (L + 1) / x
  let T := L * (L - 1) / x
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hprod : 1 ≤ (1 + A) * (1 - T) := by
    have hnonneg : 0 ≤ L * (2 * x - L ^ 3 + L) :=
      mul_nonneg hL (by linarith)
    have heq : ((1 + A) * (1 - T) - 1) * x ^ 2 =
        L * (2 * x - L ^ 3 + L) := by
      dsimp [A, T]
      field_simp
      ring
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    nlinarith
  have hT : 0 ≤ 1 - T := by
    by_contra hn
    have hn' : 1 - T < 0 := lt_of_not_ge hn
    have hh : (1 + A) * (1 - T) < 0 := mul_neg_of_pos_of_neg (by linarith) hn'
    linarith
  have hE : 1 + L / x ≤ Real.exp (L / x) := by
    linarith [Real.add_one_le_exp (L / x)]
  have hb : A ≤ L * (Real.exp (L / x) - 1) + L / x := by
    have hm := mul_le_mul_of_nonneg_left hE hL
    have hAid : A = L * (L / x) + L / x := by dsimp [A]; ring
    rw [hAid]
    nlinarith
  have hExp : 1 + A ≤ Real.exp (L * (Real.exp (L / x) - 1) + L / x) := by
    linarith [Real.add_one_le_exp (L * (Real.exp (L / x) - 1) + L / x)]
  have hm := mul_le_mul_of_nonneg_right hExp hT
  dsimp [T] at hm hprod
  linarith

lemma allowance_monotone :
    MonotoneOn allowance (Set.Ici 4) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := allowanceDeriv) (convex_Ici 4)
    ?_ ?_ ?_
  · intro x hx
    exact (allowance_hasDerivAt (by change 4 ≤ x at hx; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    have hx4 : 4 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    exact (allowance_hasDerivAt (by linarith)).hasDerivWithinAt
  · intro x hx
    have hx4 : 4 < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
    exact derivative_nonneg_algebra (by linarith)
      (Real.log_nonneg (by linarith)) (log_cube_le x (by linarith))

lemma rpow_allowance_monotone :
    MonotoneOn (fun x : ℝ => x ^ (x ^ (1 / x)) - x) (Set.Ici 4) := by
  intro x hx y hy hxy
  change x ^ (x ^ (1 / x)) - x ≤ y ^ (y ^ (1 / y)) - y
  rw [← allowance_eq (x := x) (by change 4 ≤ x at hx; linarith),
    ← allowance_eq (x := y) (by change 4 ≤ y at hy; linarith)]
  exact allowance_monotone hx hy hxy

lemma initial_bound : (5 : ℝ) < (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hpow : ((4 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 := by
    simpa using Real.rpow_inv_natCast_pow (show (0 : ℝ) ≤ 4 by norm_num)
      (show (4 : ℕ) ≠ 0 by norm_num)
  have hroot : (5 / 4 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 4) := by
    apply lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _)
    rw [hpow]
    norm_num
  have houter : (4 : ℝ) ^ (5 / 4 : ℝ) <
      (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hroot
  have hbase : (5 : ℝ) < (4 : ℝ) ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
      Real.rpow_add_one (show (4 : ℝ) ≠ 0 by norm_num)]
    have hmul := mul_lt_mul_of_pos_right hroot (show (0 : ℝ) < 4 by norm_num)
    norm_num at hmul
    exact hmul
  exact hbase.trans houter

end A151800AllowanceProof

theorem OMA.solution : OMA.R_oeis_a151800_R1.H2 := by
  exact ⟨A151800AllowanceProof.rpow_allowance_monotone,
    A151800AllowanceProof.initial_bound⟩
