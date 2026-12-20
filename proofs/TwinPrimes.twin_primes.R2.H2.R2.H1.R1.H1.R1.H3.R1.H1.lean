import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Conditional zero-free estimates for complex Dirichlet L-functions. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 Lean material from Bombieri-Vinogradov in Lean 0.1.4,
-- PrimeNumberTheoremAnd, and Robin1984. The common inputs are explicit premises.
section
namespace BombieriVinogradov.SiegelWalfisz
noncomputable def symmetricCompletedLFunction {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * chi.completedLFunction s
theorem differentiable_symmetricCompletedLFunction {N : ℕ} [NeZero N]
    {chi : DirichletCharacter ℂ N} (hchi : Ne chi 1) :
    Differentiable ℂ (symmetricCompletedLFunction chi) := by
  have hN : Ne (N : ℂ) 0 := by exact_mod_cast NeZero.ne N
  have hpower : Differentiable ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const 2).const_cpow (.inl hN)
  exact hpower.mul (chi.differentiable_completedLFunction hchi)
end BombieriVinogradov.SiegelWalfisz
end
section
section
open scoped BigOperators
namespace Real
lemma pow_div_one_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have hpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left hpow (by positivity) hhalf'
    _ = 2 * r ^ (m + 1) := by ring
end Real
namespace Complex
open scoped BigOperators in
lemma neg_log_one_sub_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, logTaylor_succ, logTaylor_zero]
@[simp]
lemma partialLogSum_at_zero (m : ℕ) : partialLogSum m 0 = 0 := by
  simp [partialLogSum, logTaylor_at_zero]
lemma logTaylor_succ_neg (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have hzpow : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [hzpow, mul_pow, ← mul_assoc, ← pow_add]
    have hpow : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [hsign]
    ring]
  abel
lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [logTaylor_succ_neg, hm, Finset.sum_range_succ]
      have hcast : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      ring_nf
lemma partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [partialLogSum] using congrArg Neg.neg (logTaylor_neg_eq_neg_sum m z)
lemma hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have hzero : partialLogSum 0 = fun _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact partialLogSum_zero w
      simpa [hzero] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have hsum :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [hsum]
      simpa [partialLogSum] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => partialLogSum m z) := by
  intro z
  exact (hasDerivAt_partialLogSum m z).differentiableAt
noncomputable
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have h_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k) h_geom ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [hnorm]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _ = ‖z‖ ^ k := one_mul _
lemma norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [logTail]
  have h_rhs_summable : Summable (fun k => ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have h_norm_summable : Summable (fun k => ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h_rhs_summable
    intro k
    rw [norm_div, norm_pow]
    have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [hnorm]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine h_norm_summable.tsum_le_tsum ?_ h_rhs_summable
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [hnorm]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have h_eq :
              (fun k => ‖z‖ ^ (m + 1 + k)) = fun k => ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [h_eq, tsum_mul_left]
          have h_geom := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [h_geom.tsum_eq, div_eq_mul_inv]
lemma norm_logTail_le_two_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (norm_logTail_le hz m).trans (Real.pow_div_one_sub_le_two_mul (norm_nonneg z) hzhalf m)
lemma neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = partialLogSum m z + logTail m z := by
  let f : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have h_summable : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (summable_logTail hz 0)
  have h_decomp := h_summable.sum_add_tsum_nat_add m
  rw [neg_log_one_sub_eq_tsum hz, partialLogSum_eq_sum, ← h_decomp]
  congr 1
  dsimp only [logTail]
  refine tsum_congr fun k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf
end Complex
end
end
section
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (partialLogSum m z)
lemma weierstrassFactor_def (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = (1 - z) * exp (partialLogSum m z) := by
  simp [weierstrassFactor]
@[simp]
lemma weierstrassFactor_at_zero (m : ℕ) : weierstrassFactor m 0 = 1 := by
  simp [weierstrassFactor, partialLogSum_at_zero]
@[simp]
lemma weierstrassFactor_at_one (m : ℕ) : weierstrassFactor m 1 = 0 := by
  simp [weierstrassFactor]
lemma weierstrassFactor_eq_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    rw [weierstrassFactor] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [weierstrassFactor]
lemma weierstrassFactor_ne_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z ≠ 0 ↔ z ≠ 1 := by
  simpa [ne_eq] using (not_congr (weierstrassFactor_eq_zero_iff (m := m) (z := z)))
lemma weierstrassFactor_ne_zero_of_ne_one (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor m z ≠ 0 :=
  (weierstrassFactor_ne_zero_iff (m := m) (z := z)).2 hz
lemma differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m z) := by
  simpa [weierstrassFactor] using!
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (differentiable_partialLogSum m))
theorem analyticOrderAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ => weierstrassFactor m (z / a)) a = (1 : ℕ∞) := by
  set F : ℂ → ℂ := fun z => weierstrassFactor m (z / a)
  have hF : AnalyticAt ℂ F a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hdiff : Differentiable ℂ F := (differentiable_weierstrassFactor m).comp hdiv
    exact Differentiable.analyticAt (f := F) hdiff a
  let g : ℂ → ℂ := fun z => (-a⁻¹) * Complex.exp (partialLogSum m (z / a))
  have hg : AnalyticAt ℂ g a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hpls : Differentiable ℂ (fun z : ℂ => partialLogSum m (z / a)) :=
      (differentiable_partialLogSum m).comp hdiv
    have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (partialLogSum m (z / a))) :=
      (Complex.differentiable_exp).comp hpls
    have hdiffg : Differentiable ℂ g := by
      simpa [g] using hexp.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f := g) hdiffg a
  have hg0 : g a ≠ 0 := by
    have hconst : (-a⁻¹ : ℂ) ≠ 0 := by simp [ha]
    have hexp0 : Complex.exp (partialLogSum m (a / a)) ≠ 0 :=
      Complex.exp_ne_zero (partialLogSum m (a / a))
    simpa [g] using mul_ne_zero hconst hexp0
  refine (hF.analyticOrderAt_eq_natCast (n := 1)).2 ?_
  refine ⟨g, hg, hg0, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro z
  have hlin : (1 - z / a) = (z - a) * (-a⁻¹) := by
    have h1 : (1 : ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [weierstrassFactor_def]
  simp [hlin, mul_assoc]
lemma weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (hz1 : z ≠ 1) :
    weierstrassFactor m z = exp (-logTail m z) := by
  unfold weierstrassFactor
  have hz_ne_1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [← exp_log hz_ne_1, ← Complex.exp_add]
  have hsum : log (1 - z) + partialLogSum m z = -logTail m z := by
    have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
    calc
      log (1 - z) + partialLogSum m z
          = log (1 - z) + (partialLogSum m z + logTail m z) - logTail m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - logTail m z := by rw [hdecomp]
      _ = -logTail m z := by ring
  simp [hsum]
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have hmain : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [weierstrassFactor] using hmain
  · have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    by_cases hz1 : z = 1
    · exfalso; rw [hz1] at hz; norm_num at hz
    have h_eq : weierstrassFactor m z = exp (-logTail m z) :=
      weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
    rw [h_eq]
    have h_tail_bound := norm_logTail_le_two_mul_norm_pow hz_lt hz m
    have hw_le_one : ‖-logTail m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖logTail m z‖ ≤ 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m + 1 := by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 hm_pos)
        have hpow : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have hz1' : ‖z‖ ≤ 1 := by nlinarith [hz]
          have hz0' : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one hz0' hz1' h2
        have hmul : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have hsq : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
          have hz_sq : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz 2
          nlinarith
        exact (h_tail_bound.trans hmul).trans hsq
      linarith
    have h_exp_sub_one : ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖-logTail m z‖ :=
      Complex.norm_exp_sub_one_le hw_le_one
    simp only [norm_neg] at h_exp_sub_one
    calc
      ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖logTail m z‖ := h_exp_sub_one
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring
end Complex
end
end
end
section
section
noncomputable section
open Filter Topology
namespace Complex
theorem logDeriv_weierstrassFactor_one_div {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / a)) z =
      1 / (z - a) + 1 / a := by
  have hE :
      (fun w : ℂ => weierstrassFactor 1 (w / a)) =
        fun w : ℂ => (1 - w / a) * exp (w / a) := by
    ext w
    simp [weierstrassFactor_def, partialLogSum_eq_sum]
  have hf : (1 - z / a) ≠ 0 := by
    intro hzero
    have hdiv : z / a = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    exact hz ((div_eq_one_iff_eq ha).1 hdiv)
  rw [hE, logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have hleft : logDeriv (fun w : ℂ => 1 - w / a) z = 1 / (z - a) := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => 1 - w / a) z = -(1 / a) := by
      simp [one_div]
    rw [hderiv]
    have haz : -z + a ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm hz)
    field_simp [ha, sub_ne_zero.mpr hz, haz]
    have haz' : a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hza : z - a = -(a - z) := by ring
    rw [hza]
    field_simp [haz']
  have hright : logDeriv (fun w : ℂ => exp (w / a)) z = 1 / a := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => exp (w / a)) z =
        exp (z / a) * (1 / a) := by
      simp [one_div]
    rw [hderiv]
    field_simp [exp_ne_zero (z / a)]
  rw [hleft, hright]
end Complex
end
end
end
section
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma divisor_support_inter_compact_finite (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hloc :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (hKU hxK) with ⟨V, hV, hfin⟩
    exact ⟨V, hV, hfin⟩
  choose V hVnhds hVfin using hloc
  rcases hK.elim_nhds_subcover' (U := fun x hx => V x hx) (hU := fun x hx => hVnhds x hx) with
    ⟨t, ht⟩
  have hsub :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have hycov : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 hycov with ⟨x, hycov'⟩
    rcases Set.mem_iUnion.1 hycov' with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have hfinU : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (hVfin (x : 𝕜) x.2)
  exact hfinU.subset hsub
end MeromorphicOn
end
end
section
section
open Set
namespace Complex.Hadamard
def divisorZeroIndex (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev divisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : divisorZeroIndex f U // p.1 ≠ 0}
abbrev divisorZeroIndex₀_val {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) : ℂ :=
  p.1.1
@[simp]
lemma divisorZeroIndex₀_val_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) :
    divisorZeroIndex₀_val p ≠ 0 := p.2
@[simp]
lemma divisorZeroIndex₀_val_mem_divisor_support {f : ℂ → ℂ} {U : Set ℂ}
    (p : divisorZeroIndex₀ f U) :
    MeromorphicOn.divisor f U (divisorZeroIndex₀_val p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [divisorZeroIndex₀_val, h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have : Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) = 0 := by
    simp [hdiv]
  exact hn this
noncomputable def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f U, weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
lemma divisorCanonicalProduct_zero (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    divisorCanonicalProduct m f U 0 = 1 := by
  simp [divisorCanonicalProduct]
end Complex.Hadamard
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
abbrev SymmetricCompletedZeroIndex
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) :=
  Complex.Hadamard.divisorZeroIndex₀
    (symmetricCompletedLFunction chi) (Set.univ : Set Complex)
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.mul_left_bounded {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {h : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (fun n z => h z * F n z) (fun z => h z * f z) p K := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hεpos, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hC' : ∀ z ∈ K, ‖h z‖ ≤ C' := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  have hv : {p : ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    Metric.mem_uniformity_dist.2 ⟨ε / C', div_pos hεpos hC'pos, fun _ _ hab => hab⟩
  have hF' : ∀ᶠ n in p, ∀ z : ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [hF'] with n hn z hzK
  have hn' : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z hzK
  have hle : ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    mul_le_mul_of_nonneg_right (hC' z hzK) (norm_nonneg _)
  have hlt : C' * ‖f z - F n z‖ < C' * (ε / C') := mul_lt_mul_of_pos_left hn' hC'pos
  have hnorm :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have hdist : dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, hnorm]
    have hlt' : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := hle
        _ < C' * (ε / C') := hlt
        _ = ε := by field_simp [hC'pos.ne']
    exact hlt'
  exact hεu hdist
end UniformMul
end Complex
end
end
section
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma finite_divisorZeroIndex₀_subtype_norm_le {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have hpts0 : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK hBU
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have hpts : pts.Finite := hpts0.sdiff
  letI : Fintype pts := hpts.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  haveI : Finite T := by infer_instance
  let F :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} → T := fun p =>
    ⟨⟨divisorZeroIndex₀_val p.1, by
        have hball : divisorZeroIndex₀_val p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have hsupport : divisorZeroIndex₀_val p.1 ∈ D.support := by
          have hne_toNat :
              Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1)) ≠ 0 := by
            intro h0
            have hpfin :
                Fin (Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using hpfin
            exact Fin.elim0 this
          have hne_D : D (divisorZeroIndex₀_val p.1) ≠ 0 := by
            intro hD0
            apply hne_toNat
            simp [D, hD0]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have hne0 : divisorZeroIndex₀_val p.1 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
        exact ⟨⟨hball, hsupport⟩, by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 hpq)
  have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma divisorZeroIndex₀_norm_le_finite {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : divisorZeroIndex₀ f U | ‖divisorZeroIndex₀_val p‖ ≤ B} : Set _).Finite := by
  let s : Set (divisorZeroIndex₀ f U) := {p | ‖divisorZeroIndex₀_val p‖ ≤ B}
  haveI : Finite (↥s) :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) B hBU
  exact Set.toFinite s
lemma norm_div_le_half_of_norm_le_of_two_mul_lt {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have hinv : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt h2R_pos ha
  have hmul_le : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have hmul_lt : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hR
  have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [hRne]
  have hnorm : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact le_of_lt <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := hnorm
      _ ≤ R * ‖a‖⁻¹ := hmul_le
      _ < R * (2 * R)⁻¹ := hmul_lt
      _ = (1 / 2 : ℝ) := hRhalf
theorem summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hzle : ‖z‖ ≤ R := le_max_left _ _
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (2 * R) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [h_big] with p hp
  let a : ℂ := divisorZeroIndex₀_val p
  have ha0 : a ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hza0 : z - a ≠ 0 := sub_ne_zero.mpr (hz p)
  have hterm : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [ha0, hza0]
    ring
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have hraw : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := norm_add_le z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using hraw
  have hza_lower : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [htri, hzle, hp]
  have hnorm : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [hterm, norm_div, norm_mul]
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hza_norm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza0
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [ha_norm_pos.ne', hza_norm_pos.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have hhalf_pos : 0 < ‖a‖ / 2 := by positivity
              have hinv : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hza_lower
              have hhalf_inv : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [ha_norm_pos.ne']
              simpa [hhalf_inv] using hinv
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using hnorm
theorem hasProdUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    have hzle : ‖z‖ ≤ R := hnormK z hzK
    have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      exact norm_div_le_half_of_norm_le_of_two_mul_lt hRpos hzle hp
    have hE :
        ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
      (differentiable_weierstrassFactor m).continuous
    have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
      hcontE.comp hdiv
    simpa only [g] using hcont.continuousOn.fun_sub continuous_const.continuousOn
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  simpa [g, divisorCanonicalProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! hprod
theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (g := divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) (K := K) hK h_sum)
theorem differentiableOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using
      (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum)
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hdiff :
        Differentiable ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
      let F : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
        fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      have hF' : ∀ p ∈ s, Differentiable ℂ (F p) := by
        intro p hp
        have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
          have : Differentiable ℂ (fun z : ℂ => z * ((divisorZeroIndex₀_val p)⁻¹)) :=
            (differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const
              ((divisorZeroIndex₀_val p)⁻¹)
          simp [div_eq_mul_inv]
        exact (differentiable_weierstrassFactor m).comp hdiv
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := F) (u := s) hF')
    simpa using hdiff.differentiableOn
  haveI : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
theorem differentiableAt_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    DifferentiableAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
  ((differentiableOn_divisorCanonicalProduct_univ m f h_sum) z (by simp)).differentiableAt
    (by simp)
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p)
    (hprod_ne : divisorCanonicalProduct 1 f (Set.univ : Set ℂ) z ≠ 0) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p w => weierstrassFactor 1 (w / divisorZeroIndex₀_val p)
  have hf : ∀ p, Φ p z ≠ 0 := by
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    refine weierstrassFactor_ne_zero_of_ne_one 1 ?_
    intro h
    exact hz p ((div_eq_one_iff_eq hp0).1 h)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ : Set ℂ) := by
    intro p
    have hdiv : Differentiable ℂ (fun w : ℂ => w / divisorZeroIndex₀_val p) := by
      have : Differentiable ℂ (fun w : ℂ => w * ((divisorZeroIndex₀_val p)⁻¹)) :=
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w)).mul_const
          ((divisorZeroIndex₀_val p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((differentiable_weierstrassFactor 1).comp hdiv).differentiableOn
  have hm' : Summable fun p => logDeriv (Φ p) z := by
    have hm :
        Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
      summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq h_sum hz
    refine hm.congr ?_
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    simpa [Φ] using
      (Complex.logDeriv_weierstrassFactor_one_div
        (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)).symm
  have htend : MultipliableLocallyUniformlyOn Φ (Set.univ : Set ℂ) := by
    have hprod := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
      (m := 1) (f := f) h_sum
    simpa [Φ, divisorCanonicalProduct] using hprod.multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := by
    simpa [Φ, divisorCanonicalProduct] using hprod_ne
  have hlog : logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s := (Set.univ : Set ℂ)) isOpen_univ (by simp)
      hf hd hm' htend hnez
  calc
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z := by
          simpa [Φ, divisorCanonicalProduct] using! hlog
    _ = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
          refine tsum_congr fun p => ?_
          have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
          simpa [Φ] using
            Complex.logDeriv_weierstrassFactor_one_div
              (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)
end Complex.Hadamard
end
end
section
namespace BombieriVinogradov
theorem DirichletCharacter.inv_ne_one_of_ne_one
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) : chi⁻¹ ≠ 1 := by
  intro hInverse
  apply hchi
  calc
    chi = (chi⁻¹)⁻¹ := by simp
    _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
    _ = 1 := by simp
theorem DirichletCharacter.IsPrimitive.inv
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    DirichletCharacter.IsPrimitive chi⁻¹ := by
  rw [DirichletCharacter.IsPrimitive,
    DirichletCharacter.conductor_inv, hPrimitive]
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem Complex.differentiableAt_Gammaℝ_of_re_pos
    {s : Complex} (hs : 0 < s.re) :
    DifferentiableAt Complex Complex.Gammaℝ s := by
  unfold Complex.Gammaℝ
  apply DifferentiableAt.mul
  · exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  · apply (Complex.differentiableAt_Gamma (s / 2) ?_).comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    intro m hPole
    have hPositive : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]
      exact div_pos hs (by norm_num)
    have hNonpositive : (s / 2).re ≤ 0 := by
      rw [hPole]
      simp
    linarith
theorem DirichletCharacter.gammaFactor_ne_zero_of_re_pos
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 0 < s.re) : chi.gammaFactor s ≠ 0 := by
  rcases chi.even_or_odd with hEven | hOdd
  · rw [hEven.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hOdd.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp
    linarith
theorem DirichletCharacter.differentiableAt_gammaFactor_of_re_pos
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 0 < s.re) : DifferentiableAt Complex chi.gammaFactor s := by
  rcases chi.even_or_odd with hEven | hOdd
  · have hFunction : chi.gammaFactor = Complex.Gammaℝ := by
      funext z
      exact hEven.gammaFactor_def z
    rw [hFunction]
    exact Complex.differentiableAt_Gammaℝ_of_re_pos hs
  · have hFunction : chi.gammaFactor = fun z => Complex.Gammaℝ (z + 1) := by
      funext z
      exact hOdd.gammaFactor_def z
    rw [hFunction]
    apply (Complex.differentiableAt_Gammaℝ_of_re_pos (s := s + 1) ?_).comp s
      ((differentiable_id.add_const (1 : Complex)).differentiableAt)
    simp
    linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 0 < s.re) :
    chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s := by
  have hsNeZero : s ≠ 0 := by
    intro hsZero
    subst s
    norm_num at hs
  have hGammaNe :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hs
  exact ((eq_div_iff hGammaNe).mp
    (chi.LFunction_eq_completed_div_gammaFactor s (.inl hsNeZero))).symm
theorem DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 1 < s.re) :
    chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s :=
  DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
    chi (lt_trans zero_lt_one hs)
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov
theorem DirichletCharacter.conj_apply_eq_inv_apply
    {N : Nat} (chi : DirichletCharacter Complex N) (a : ZMod N) :
    conj (chi a) = chi⁻¹ a := by
  simpa [RCLike.star_def] using MulChar.star_apply' chi a
theorem DirichletCharacter.Even.inv
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) :
    DirichletCharacter.Even chi⁻¹ := by
  rw [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', hEven]
  simp
theorem DirichletCharacter.Odd.inv
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) :
    DirichletCharacter.Odd chi⁻¹ := by
  rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hOdd]
  simp
theorem Complex.conj_natCast_cpow_conj
    (n : Nat) (s : Complex) :
    conj ((n : Complex) ^ conj s) = (n : Complex) ^ s := by
  have hArg : Complex.arg (n : Complex) ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  simpa using congrArg conj (Complex.cpow_conj (n : Complex) s hArg)
theorem DirichletCharacter.conj_LSeries_conj_eq_inv_LSeries
    {N : Nat} (chi : DirichletCharacter Complex N) (s : Complex) :
    conj (LSeries (chi ·) (conj s)) =
      LSeries (chi⁻¹ ·) s := by
  rw [LSeries, LSeries, RCLike.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    rw [map_div₀ (starRingEnd Complex),
      DirichletCharacter.conj_apply_eq_inv_apply,
      Complex.conj_natCast_cpow_conj]
end BombieriVinogradov
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem Complex.Gammaℝ_conj (s : Complex) :
    Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hArg : Complex.arg (Real.pi : Complex) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have hPow := Complex.cpow_conj (Real.pi : Complex) (-s / 2) hArg
  have hGamma := Complex.Gamma_conj (s / 2)
  simp only [map_neg, map_div₀, map_ofNat] at hPow hGamma
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · simpa using hPow
theorem DirichletCharacter.gammaFactor_inv_eq_conj_conj
    {N : Nat} (chi : DirichletCharacter Complex N) (s : Complex) :
    chi⁻¹.gammaFactor s = conj (chi.gammaFactor (conj s)) := by
  rcases chi.even_or_odd with hEven | hOdd
  · have hEvenInv : DirichletCharacter.Even chi⁻¹ :=
      BombieriVinogradov.DirichletCharacter.Even.inv hEven
    rw [hEvenInv.gammaFactor_def, hEven.gammaFactor_def]
    simpa using Complex.Gammaℝ_conj (conj s)
  · have hOddInv : DirichletCharacter.Odd chi⁻¹ :=
      BombieriVinogradov.DirichletCharacter.Odd.inv hOdd
    rw [hOddInv.gammaFactor_def, hOdd.gammaFactor_def]
    simpa using Complex.Gammaℝ_conj (conj s + 1)
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.LFunction_inv_eq_conj_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (s : Complex) :
    chi⁻¹.LFunction s = conj (chi.LFunction (conj s)) := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  let g : Complex -> Complex := conj ∘ chi.LFunction ∘ conj
  have hDifferentiableG : Differentiable Complex g := by
    intro z
    have hAtConj : DifferentiableAt Complex chi.LFunction (conj z) :=
      (chi.differentiable_LFunction hchi).differentiableAt
    simpa [g] using hAtConj.conj_conj
  have hAnalyticInv :
      AnalyticOnNhd Complex chi⁻¹.LFunction (Set.univ : Set Complex) :=
    (chi⁻¹.differentiable_LFunction hInverseNe).differentiableOn.analyticOnNhd
      isOpen_univ
  have hAnalyticG : AnalyticOnNhd Complex g (Set.univ : Set Complex) :=
    hDifferentiableG.differentiableOn.analyticOnNhd isOpen_univ
  have hRightHalfPlane : {z : Complex | 1 < z.re} ∈ nhds (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hEventually : chi⁻¹.LFunction =ᶠ[nhds (2 : Complex)] g := by
    filter_upwards [hRightHalfPlane] with z hz
    have hzConj : 1 < (conj z).re := by simpa using hz
    change chi⁻¹.LFunction z = conj (chi.LFunction (conj z))
    rw [chi⁻¹.LFunction_eq_LSeries hz,
      chi.LFunction_eq_LSeries hzConj]
    exact (BombieriVinogradov.DirichletCharacter.conj_LSeries_conj_eq_inv_LSeries
      chi z).symm
  have hFunctions : chi⁻¹.LFunction = g :=
    AnalyticOnNhd.eq_of_eventuallyEq hAnalyticInv hAnalyticG hEventually
  simpa [g] using congrFun hFunctions s
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_inv_eq_conj_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (s : Complex) :
    symmetricCompletedLFunction chi⁻¹ s =
      conj (symmetricCompletedLFunction chi (conj s)) := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  let g : Complex -> Complex :=
    conj ∘ symmetricCompletedLFunction chi ∘ conj
  have hDifferentiableG : Differentiable Complex g := by
    intro z
    have hAtConj :
        DifferentiableAt Complex (symmetricCompletedLFunction chi) (conj z) :=
      (differentiable_symmetricCompletedLFunction hchi).differentiableAt
    simpa [g] using hAtConj.conj_conj
  have hAnalyticInv :
      AnalyticOnNhd Complex (symmetricCompletedLFunction chi⁻¹)
        (Set.univ : Set Complex) :=
    (differentiable_symmetricCompletedLFunction hInverseNe).differentiableOn.analyticOnNhd
      isOpen_univ
  have hAnalyticG : AnalyticOnNhd Complex g (Set.univ : Set Complex) :=
    hDifferentiableG.differentiableOn.analyticOnNhd isOpen_univ
  have hRightHalfPlane : {z : Complex | 1 < z.re} ∈ nhds (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hEventually :
      symmetricCompletedLFunction chi⁻¹ =ᶠ[nhds (2 : Complex)] g := by
    filter_upwards [hRightHalfPlane] with z hz
    have hzConj : 1 < (conj z).re := by simpa using hz
    have hPower :
        conj ((N : Complex) ^ (conj z / 2)) = (N : Complex) ^ (z / 2) := by
      simpa only [map_div₀, map_ofNat] using
        (Complex.conj_natCast_cpow_conj N (z / 2))
    have hLFunction :=
      DirichletCharacter.LFunction_inv_eq_conj_conj hchi z
    have hGammaFactor :=
      DirichletCharacter.gammaFactor_inv_eq_conj_conj chi z
    change symmetricCompletedLFunction chi⁻¹ z =
      conj (symmetricCompletedLFunction chi (conj z))
    rw [symmetricCompletedLFunction, symmetricCompletedLFunction,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
        chi⁻¹ hz,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
        chi hzConj]
    change (N : Complex) ^ (z / 2) *
        (chi⁻¹.LFunction z * chi⁻¹.gammaFactor z) =
      conj ((N : Complex) ^ (conj z / 2) *
        (chi.LFunction (conj z) * chi.gammaFactor (conj z)))
    rw [map_mul, map_mul, hPower, ← hLFunction, ← hGammaFactor]
  have hFunctions : symmetricCompletedLFunction chi⁻¹ = g :=
    AnalyticOnNhd.eq_of_eventuallyEq hAnalyticInv hAnalyticG hEventually
  simpa [g] using congrFun hFunctions s
theorem logDeriv_symmetricCompletedLFunction_inv_eq_conj_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (s : Complex) :
    logDeriv (symmetricCompletedLFunction chi⁻¹) s =
      conj (logDeriv (symmetricCompletedLFunction chi) (conj s)) := by
  have hFunctions : symmetricCompletedLFunction chi⁻¹ =
      conj ∘ symmetricCompletedLFunction chi ∘ conj := by
    funext z
    exact symmetricCompletedLFunction_inv_eq_conj_conj hchi z
  rw [hFunctions, logDeriv_apply, logDeriv_apply, deriv_conj_conj,
    map_div₀ (starRingEnd Complex)]
  rfl
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_one_sub {N : ℕ} [NeZero N]
    {chi : DirichletCharacter ℂ N} (hchi : DirichletCharacter.IsPrimitive chi)
    (s : ℂ) :
    symmetricCompletedLFunction chi (1 - s) =
      chi.rootNumber * symmetricCompletedLFunction chi⁻¹ s := by
  have hN : Ne (N : ℂ) 0 := by exact_mod_cast NeZero.ne N
  have hpower :
      (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) =
        (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1
    ring
  rw [symmetricCompletedLFunction,
    hchi.completedLFunction_one_sub]
  change (N : ℂ) ^ ((1 - s) / 2) *
      ((N : ℂ) ^ (s - 1 / 2) * chi.rootNumber *
        chi⁻¹.completedLFunction s) =
    chi.rootNumber *
      ((N : ℂ) ^ (s / 2) * chi⁻¹.completedLFunction s)
  calc
    (N : ℂ) ^ ((1 - s) / 2) *
        ((N : ℂ) ^ (s - 1 / 2) * chi.rootNumber *
          chi⁻¹.completedLFunction s) =
      ((N : ℂ) ^ ((1 - s) / 2) *
        (N : ℂ) ^ (s - 1 / 2)) * chi.rootNumber *
          chi⁻¹.completedLFunction s := by ring
    _ = (N : ℂ) ^ (s / 2) * chi.rootNumber *
          chi⁻¹.completedLFunction s := by rw [hpower]
    _ = chi.rootNumber *
        ((N : ℂ) ^ (s / 2) * chi⁻¹.completedLFunction s) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑ n ∈ range N, chi n = 0 := by
  calc
    ∑ n ∈ range N, chi n = ∑ a : ZMod N, chi a := by
      refine Finset.sum_bij (s := range N) (t := univ)
        (f := fun n : ℕ => chi n) (g := fun a : ZMod N => chi a)
        (fun n _hn => (n : ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val, mem_range.mpr a.val_lt, a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0 := chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
end
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_eq_sum_mod {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, chi k = ∑ k ∈ range (n % N), chi k := by
  have hfull : ∀ q : ℕ, ∑ k ∈ range (q * N), chi k = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        simpa using sum_character_range_modulus_eq_zero chi hchi
  have hn : n = (n / N) * N + n % N := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod n N).symm
  nth_rewrite 1 [hn]
  rw [Finset.sum_range_add, hfull, zero_add]
  exact Finset.sum_congr rfl fun k _hk => by simp
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
noncomputable def characterAbelIntegral {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : ℂ) ^ (-(s + 1))
end BombieriVinogradov
end
section
open Filter Finset Set
namespace BombieriVinogradov
theorem characterAbelKernel_hasDerivAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) {t : Real} (ht : 1 < t) (s : Complex) :
    HasDerivAt
      (fun z : Complex => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
      (-((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))) s := by
  have htPos : 0 < t := zero_lt_one.trans ht
  have htZero : Not ((t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr htPos.ne'
  have hExponent : HasDerivAt (fun z : Complex => -(z + 1)) (-1) s := by
    have hRaw := ((hasDerivAt_id' s).add_const 1).neg
    exact hRaw.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hPower := hExponent.const_cpow (Or.inl htZero)
  have hProduct := hPower.const_smul (∑ k ∈ Icc 1 ⌊t⌋₊, chi k)
  convert hProduct using 1 <;> try rfl
  rw [Complex.ofReal_log htPos.le]
  ring
end BombieriVinogradov
end
section
open Finset
namespace BombieriVinogradov
theorem norm_sum_character_Icc_le_modulus {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) (n : ℕ) :
    ‖(∑ k ∈ Icc 1 n, chi k)‖ ≤ (N : ℝ) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hchi (Subsingleton.elim _ _)
  have hzero : chi 0 = 0 := chi.map_zero' hN
  have hIcc : (∑ k ∈ Icc 1 n, chi k) = ∑ k ∈ range (n + 1), chi k := by
    rw [Nat.range_succ_eq_Icc_zero]
    symm
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
    simp [hzero]
  have hRange (m : ℕ) : ‖(∑ k ∈ range m, chi k)‖ ≤ (N : ℝ) := by
    rw [sum_character_range_eq_sum_mod chi hchi]
    calc
      ‖(∑ k ∈ range (m % N), chi k)‖ ≤ ∑ k ∈ range (m % N), ‖chi k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (m % N), (1 : ℝ) := by
        exact Finset.sum_le_sum fun k _hk => chi.norm_le_one k
      _ = (m % N : ℕ) := by simp
      _ ≤ (N : ℝ) := by
        exact_mod_cast (Nat.mod_lt m (NeZero.pos N)).le
  rw [hIcc]
  exact hRange (n + 1)
end BombieriVinogradov
end
section
open Finset Set
namespace BombieriVinogradov
theorem norm_characterAbelKernelDerivative_le {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s0 z : Complex} (hz : z ∈ Metric.ball s0 (s0.re / 2))
    {t : Real} (ht : 1 < t) :
    ‖-((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))‖ ≤
      (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1))) := by
  have hDist : ‖z - s0‖ < s0.re / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hReAbs : |z.re - s0.re| ≤ ‖z - s0‖ := by
    simpa using Complex.abs_re_le_norm (z - s0)
  have hReLower : s0.re / 2 < z.re := by
    have hAbsLt : |z.re - s0.re| < s0.re / 2 := lt_of_le_of_lt hReAbs hDist
    linarith [(abs_lt.mp hAbsLt).1]
  have htPos : 0 < t := zero_lt_one.trans ht
  have htOne : 1 ≤ t := ht.le
  have hLogNonneg : 0 ≤ Real.log t := Real.log_nonneg htOne
  have hPower : ‖(t : Complex) ^ (-(z + 1))‖ ≤
      t ^ (-(s0.re / 2 + 1)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    apply Real.rpow_le_rpow_of_exponent_le htOne
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hLogNonneg, norm_mul]
  calc
    Real.log t *
          (‖∑ k ∈ Icc 1 ⌊t⌋₊, chi k‖ * ‖(t : Complex) ^ (-(z + 1))‖) ≤
        Real.log t * ((N : Real) * t ^ (-(s0.re / 2 + 1))) := by
      gcongr
      exact norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊
    _ = (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1))) := by ring
end BombieriVinogradov
end
section
open Asymptotics Filter MeasureTheory Set
namespace BombieriVinogradov
theorem integrableOn_log_mul_rpow_neg_add_one {sigma : Real} (hsigma : 0 < sigma) :
    IntegrableOn (fun t : Real => Real.log t * t ^ (-(sigma + 1))) (Ioi 1) := by
  have hsigmaHalf : 0 < sigma / 2 := half_pos hsigma
  have hLog : Real.log =O[atTop] fun t : Real => t ^ (sigma / 2) :=
    (isLittleO_log_rpow_atTop hsigmaHalf).isBigO
  have hPower : (fun t : Real => t ^ (-(sigma + 1))) =O[atTop]
      fun t : Real => t ^ (-(sigma + 1)) :=
    isBigO_refl _ _
  have hMajorant : (fun t : Real => Real.log t * t ^ (-(sigma + 1))) =O[atTop]
      fun t : Real => t ^ (-(sigma / 2 + 1)) := by
    simpa using!
      IsBigO.mul_atTop_rpow_of_isBigO_rpow (sigma / 2) (-(sigma + 1))
        (-(sigma / 2 + 1)) hLog hPower (by linarith)
  have hIntegrable : IntegrableAtFilter (fun t : Real => t ^ (-(sigma / 2 + 1))) atTop := by
    rw [integrableAtFilter_rpow_atTop_iff]
    linarith
  have hContinuous : ContinuousOn
      (fun t : Real => Real.log t * t ^ (-(sigma + 1))) (Ici 1) := by
    intro t ht
    have htPos : 0 < t := zero_lt_one.trans_le ht
    exact ((Real.continuousAt_log htPos.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl htPos.ne'))).continuousWithinAt
  have hIntegrableIci :=
    (hContinuous.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
      hMajorant hIntegrable
  exact hIntegrableIci.mono_set Ioi_subset_Ici_self
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem integrableOn_characterAbelDerivativeMajorant {N : Nat} {s0 : Complex}
    (hs0 : 0 < s0.re) :
    IntegrableOn
      (fun t : Real => (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1)))) (Ioi 1) := by
  exact (integrableOn_log_mul_rpow_neg_add_one (half_pos hs0)).const_mul (N : Real)
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem locallyIntegrableOn_ofReal_cpow_neg_add_one (s : Complex) :
    LocallyIntegrableOn (fun t : Real => (t : Complex) ^ (-(s + 1))) (Ici 1) := by
  have hContinuous : ContinuousOn
      (fun t : Real => (t : Complex) ^ (-(s + 1))) (Ici 1) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  exact hContinuous.locallyIntegrableOn measurableSet_Ici
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_locallyIntegrableOn {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (s : Complex) :
    LocallyIntegrableOn
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (Ici 1) := by
  have hLocal := locallyIntegrableOn_mul_sum_Icc (fun n : Nat => chi n)
    (a := 1) (m := 1) zero_le_one (locallyIntegrableOn_ofReal_cpow_neg_add_one s)
  simpa only [mul_comm] using hLocal
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_aestronglyMeasurable {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (s : Complex) :
    AEStronglyMeasurable
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  exact ((characterAbelKernel_locallyIntegrableOn chi s).mono_set
    Ioi_subset_Ici_self).aestronglyMeasurable
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernelDerivative_aestronglyMeasurable
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) (s : Complex) :
    AEStronglyMeasurable
      (fun t : Real => -((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))))
      (volume.restrict (Ioi 1)) := by
  have hRealLogOn : ContinuousOn (fun t : Real => Real.log t) (Ioi 1) := by
    apply Real.continuousOn_log.mono
    intro t ht
    exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans ht).ne'
  have hRealLog : AEStronglyMeasurable (fun t : Real => Real.log t)
      (volume.restrict (Ioi 1)) :=
    hRealLogOn.aestronglyMeasurable measurableSet_Ioi
  have hLog : AEStronglyMeasurable
      (fun t : Real => ((Real.log t : Real) : Complex))
      (volume.restrict (Ioi 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hRealLog
  exact hLog.neg.mul (characterAbelKernel_aestronglyMeasurable chi s)
end BombieriVinogradov
end
section
open Asymptotics Filter Finset
namespace BombieriVinogradov
theorem characterPartialSum_isBigO_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, chi k) =O[atTop] fun _n : ℕ => (1 : ℝ) := by
  refine IsBigO.of_bound (N : ℝ) (Filter.Eventually.of_forall fun n => ?_)
  simpa using norm_sum_character_Icc_le_modulus chi hchi n
theorem characterPartialSum_isBigO_rpow_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, chi k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
  simpa using characterPartialSum_isBigO_one chi hchi
end BombieriVinogradov
end
section
open Filter MeasureTheory
namespace BombieriVinogradov
theorem integrableAtFilter_rpow_neg_add_one_re {s : ℂ} (hs : 0 < s.re) :
    IntegrableAtFilter (fun t : ℝ => t ^ (-(s + 1).re)) atTop := by
  refine integrableAtFilter_rpow_atTop_iff.mpr ?_
  simp only [Complex.add_re, Complex.one_re]
  linarith
end BombieriVinogradov
end
section
open Asymptotics Filter Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_integrableOn {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (Ioi 1) := by
  have hMajorant :
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))) =O[atTop]
        fun t : Real => t ^ (-(s + 1).re) := by
    refine IsBigO.of_bound (N : Real) ?_
    filter_upwards [eventually_gt_atTop (1 : Real)] with t ht
    have htPos : 0 < t := zero_lt_one.trans ht
    have hPowerNonneg : 0 ≤ t ^ (-(s + 1).re) := Real.rpow_nonneg htPos.le _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos,
      Real.norm_of_nonneg hPowerNonneg]
    exact mul_le_mul_of_nonneg_right
      (norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊) hPowerNonneg
  have hIntegrableIci :=
    (characterAbelKernel_locallyIntegrableOn chi s).integrableOn_of_isBigO_atTop
      hMajorant (integrableAtFilter_rpow_neg_add_one_re hs)
  exact hIntegrableIci.mono_set Ioi_subset_Ici_self
end BombieriVinogradov
end
section
open Filter Finset MeasureTheory Set Topology
namespace BombieriVinogradov
theorem characterAbelKernelIntegral_hasDerivAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s0 : Complex} (hs0 : 0 < s0.re) :
    HasDerivAt
      (fun z : Complex => ∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
      (∫ t in Ioi (1 : Real), -((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s0 + 1)))) s0 := by
  let F : Complex → Real → Complex := fun z t =>
    (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1))
  let F' : Complex → Real → Complex := fun z t =>
    -((Real.log t : Real) : Complex) *
      ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
  let bound : Real → Real := fun t =>
    (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1)))
  have hNeighborhood : Metric.ball s0 (s0.re / 2) ∈ 𝓝 s0 :=
    Metric.ball_mem_nhds s0 (half_pos hs0)
  have hFMeasurable : ∀ᶠ z in 𝓝 s0,
      AEStronglyMeasurable (F z) (volume.restrict (Ioi (1 : Real))) := by
    exact Eventually.of_forall fun z => characterAbelKernel_aestronglyMeasurable chi z
  have hFIntegrable : Integrable (F s0) (volume.restrict (Ioi (1 : Real))) := by
    exact characterAbelKernel_integrableOn chi hchi hs0
  have hF'DerivativeMeasurable : AEStronglyMeasurable (F' s0)
      (volume.restrict (Ioi (1 : Real))) := by
    exact characterAbelKernelDerivative_aestronglyMeasurable chi s0
  have hBound : ∀ᵐ t ∂volume.restrict (Ioi (1 : Real)),
      ∀ z ∈ Metric.ball s0 (s0.re / 2), ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact norm_characterAbelKernelDerivative_le chi hchi hz (mem_Ioi.mp ht)
  have hBoundIntegrable : Integrable bound (volume.restrict (Ioi (1 : Real))) := by
    exact integrableOn_characterAbelDerivativeMajorant (N := N) hs0
  have hDerivative : ∀ᵐ t ∂volume.restrict (Ioi (1 : Real)),
      ∀ z ∈ Metric.ball s0 (s0.re / 2), HasDerivAt (fun w : Complex => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _hz
    exact characterAbelKernel_hasDerivAt chi (mem_Ioi.mp ht) z
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) hNeighborhood hFMeasurable
    hFIntegrable hF'DerivativeMeasurable hBound hBoundIntegrable hDerivative
  simpa [F, F', bound] using hMain.2
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_differentiableAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    DifferentiableAt Complex (characterAbelIntegral chi) s := by
  unfold characterAbelIntegral
  exact (hasDerivAt_id' s).differentiableAt.mul
    (characterAbelKernelIntegral_hasDerivAt chi hchi hs).differentiableAt
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_analyticOnNhd {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    AnalyticOnNhd Complex (characterAbelIntegral chi) {s : Complex | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) ?_
  · exact (characterAbelIntegral_differentiableAt chi hchi hs).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    characterAbelIntegral chi s = ZMod.LFunction chi s := by
  rw [characterAbelIntegral, ZMod.LFunction_eq_LSeries chi hs]
  symm
  exact LSeries_eq_mul_integral (fun n : ℕ => chi n) (r := 0) (by positivity)
    (by linarith) (ZMod.LSeriesSummable_of_one_lt_re chi hs)
    (characterPartialSum_isBigO_rpow_zero chi hchi)
end BombieriVinogradov
end
section
open Filter Set Topology
namespace BombieriVinogradov
theorem characterAbelIntegral_eq_LFunction {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    characterAbelIntegral chi s = ZMod.LFunction chi s := by
  let U : Set Complex := {z : Complex | 0 < z.re}
  have hUOpen : IsOpen U := by
    exact Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hAbel : AnalyticOnNhd Complex (characterAbelIntegral chi) U := by
    exact characterAbelIntegral_analyticOnNhd chi hchi
  have hLFunction : AnalyticOnNhd Complex (ZMod.LFunction chi) U := by
    refine DifferentiableOn.analyticOnNhd (fun z _hz => ?_) hUOpen
    exact (ZMod.differentiableAt_LFunction chi z
      (Or.inr (chi.sum_eq_zero_of_ne_one hchi))).differentiableWithinAt
  have hUPreconnected : IsPreconnected U := by
    exact (convex_halfSpace_re_gt 0).isPreconnected
  have hTwoMem : (2 : Complex) ∈ U := by
    norm_num [U]
  have hAgreementNeighborhood :
      {z : Complex | 1 < z.re} ∈ 𝓝 (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hAgreement : characterAbelIntegral chi =ᶠ[𝓝 (2 : Complex)] ZMod.LFunction chi :=
    eventually_of_mem hAgreementNeighborhood fun z hz =>
      characterAbelIntegral_eq_LFunction_of_one_lt_re chi hchi hz
  exact hAbel.eqOn_of_preconnected_of_eventuallyEq hLFunction hUPreconnected
    hTwoMem hAgreement hs
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem integral_Ioi_rpow_neg_add_one {sigma : Real} (hsigma : 0 < sigma) :
    ∫ t : Real in Ioi 1, t ^ (-(sigma + 1)) = 1 / sigma := by
  rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
  have hDenominator : -(sigma + 1) + 1 = -sigma := by ring
  rw [hDenominator]
  field_simp [hsigma.ne']
end BombieriVinogradov
end
section
open Filter Finset MeasureTheory Set
namespace BombieriVinogradov
theorem norm_characterAbelKernelIntegral_le {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
      (N : Real) / s.re := by
  have hRpowIntegrable : IntegrableOn
      (fun t : Real => t ^ (-(s.re + 1))) (Ioi 1) := by
    exact (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hMajorantIntegrable : IntegrableOn
      (fun t : Real => (N : Real) * t ^ (-(s.re + 1))) (Ioi 1) :=
    hRpowIntegrable.const_mul (N : Real)
  have hNormBound : ∀ᵐ t : Real ∂volume.restrict (Ioi (1 : Real)),
      ‖(∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        (N : Real) * t ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htPos : 0 < t := zero_lt_one.trans ht
    have hPowerNonneg : 0 ≤ t ^ (-(s.re + 1)) := Real.rpow_nonneg htPos.le _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right
      (norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊) hPowerNonneg
  calc
    ‖∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        ∫ t in Ioi (1 : Real), (N : Real) * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le hMajorantIntegrable hNormBound
    _ = (N : Real) * (1 / s.re) := by
      rw [integral_const_mul, integral_Ioi_rpow_neg_add_one hs]
    _ = (N : Real) / s.re := by ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem norm_LFunction_le_two_mul_modulus_mul_norm {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : (1 : Real) / 2 ≤ s.re) :
    ‖ZMod.LFunction chi s‖ ≤ 2 * (N : Real) * ‖s‖ := by
  have hsPos : 0 < s.re := by linarith
  have hTwoRe : 1 ≤ 2 * s.re := by linarith
  have hRatio : (N : Real) / s.re ≤ 2 * (N : Real) := by
    apply (div_le_iff₀ hsPos).2
    calc
      (N : Real) = (N : Real) * 1 := by ring
      _ ≤ (N : Real) * (2 * s.re) :=
        mul_le_mul_of_nonneg_left hTwoRe (Nat.cast_nonneg N)
      _ = (2 * (N : Real)) * s.re := by ring
  rw [← characterAbelIntegral_eq_LFunction chi hchi hsPos, characterAbelIntegral, norm_mul]
  calc
    ‖s‖ * ‖∫ t in Set.Ioi (1 : Real),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        ‖s‖ * ((N : Real) / s.re) :=
      mul_le_mul_of_nonneg_left (norm_characterAbelKernelIntegral_le chi hchi hsPos)
        (norm_nonneg s)
    _ ≤ ‖s‖ * (2 * (N : Real)) := mul_le_mul_of_nonneg_left hRatio (norm_nonneg s)
    _ = 2 * (N : Real) * ‖s‖ := by ring
end BombieriVinogradov
end
section
section
open Real Complex Set MeasureTheory
noncomputable section
namespace Real
namespace Gamma
theorem le_one_of_mem_Icc {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Gamma x ≤ 1 := by
  have h_convex := Real.convexOn_Gamma
  have h1 : Gamma 1 = 1 := Gamma_one
  have h2 : Gamma 2 = 1 := Gamma_two
  let t := 2 - x
  have ht_nonneg : 0 ≤ t := by linarith
  have hx_conv : x = t * 1 + (1 - t) * 2 := by field_simp [t]; ring
  have := h_convex.2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    ht_nonneg (by linarith : 0 ≤ 1 - t) (by ring : t + (1 - t) = 1)
  rw [smul_eq_mul, smul_eq_mul] at this
  calc
    Gamma x = Gamma (t * 1 + (1 - t) * 2) := by rw [hx_conv]
    _ ≤ t * Gamma 1 + (1 - t) * Gamma 2 := this
    _ = 1 := by rw [h1, h2]; ring
end Gamma
end Real
namespace Complex
namespace Gamma
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  have h_norm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    have hcpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      simpa using norm_cpow_eq_rpow_re_of_pos ht (z - 1)
    simp [norm_exp, hcpow]
  calc
    ‖GammaIntegral z‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ := by
          unfold GammaIntegral
          exact norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
          exact setIntegral_congr_fun measurableSet_Ioi h_norm_eq
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Gamma z‖ ≤ 1 := by
  have hz_pos : 0 < z.re := by linarith
  calc
    ‖Gamma z‖ ≤ Real.Gamma z.re := norm_le_Gamma_re hz_pos
    _ ≤ 1 := Real.Gamma.le_one_of_mem_Icc hlo hhi
end Gamma
end Complex
end
end
end
section
section
open Complex
open scoped Topology BigOperators
namespace Stirling.GammaAux
lemma norm_sub_real_le {s : ℂ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < s.re) : ‖s - a‖ ≤ ‖s‖ := by
  have h_sq : (s.re - a) ^ 2 ≤ s.re ^ 2 := by nlinarith
  have h1 : Complex.normSq (s - a) ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
               Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith [sq_nonneg s.im]
  calc
    ‖s - a‖ = Real.sqrt (Complex.normSq (s - a)) := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (Complex.normSq s) := Real.sqrt_le_sqrt h1
    _ = ‖s‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
lemma norm_shift_le {s : ℂ} {k : ℕ} (hk : (k : ℝ) + 1 < s.re) : ‖s - 1 - k‖ ≤ ‖s‖ := by
  have ha_pos : (0 : ℝ) < 1 + k := by linarith
  have ha_lt : (1 : ℝ) + k < s.re := by linarith
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    norm_sub_real_le (s := s) (a := (1 + k : ℝ)) ha_pos ha_lt
lemma prod_norm_le_pow {s : ℂ} {m : ℕ} (h : ∀ k < m, (k : ℝ) + 1 < s.re) :
    ‖∏ k ∈ Finset.range m, (s - 1 - k)‖ ≤ ‖s‖ ^ m := by
  calc ‖∏ k ∈ Finset.range m, (s - 1 - k)‖
      = ∏ k ∈ Finset.range m, ‖s - 1 - k‖ := norm_prod _ _
    _ ≤ ∏ _k ∈ Finset.range m, ‖s‖ := by
        apply Finset.prod_le_prod (fun k _ => norm_nonneg _)
        intro k hk; exact norm_shift_le (h k (Finset.mem_range.mp hk))
    _ = ‖s‖ ^ m := by rw [Finset.prod_const, Finset.card_range]
lemma Gamma_iterate {s : ℂ} {n : ℕ} (hs : ∀ k < n, s - 1 - k ≠ 0) :
    Complex.Gamma s = Complex.Gamma (s - n) * ∏ k ∈ Finset.range n, (s - 1 - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_prev : ∀ k < m, s - 1 - k ≠ 0 := fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have h_curr : s - 1 - m ≠ 0 := hs m (Nat.lt_succ_self m)
    have h_func : Complex.Gamma (s - m) = (s - m - 1) * Complex.Gamma (s - m - 1) := by
      have h_ne : s - ↑m - 1 ≠ 0 := by convert h_curr using 1; ring
      have := Complex.Gamma_add_one (s - m - 1) h_ne
      simp only [sub_add_cancel] at this
      exact this
    have h_cast : s - ↑(m + 1) = s - m - 1 := by simp only [Nat.cast_add, Nat.cast_one]; ring
    have h_prod_eq : (s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k) =
        ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
      rw [Finset.prod_range_succ]; ring
    calc
      Complex.Gamma s
          = Complex.Gamma (s - m) * ∏ k ∈ Finset.range m, (s - 1 - k) := ih h_prev
      _ = (s - m - 1) * Complex.Gamma (s - m - 1)
            * ∏ k ∈ Finset.range m, (s - 1 - k) := by
          rw [h_func]
      _ = Complex.Gamma (s - m - 1) *
            ((s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k)) := by
          ring
      _ = Complex.Gamma (s - m - 1) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [h_prod_eq]
      _ = Complex.Gamma (s - ↑(m + 1)) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [← h_cast]
end Stirling.GammaAux
end
end
section
section
noncomputable section
open Complex Real Set Metric
namespace Real.Stirling
lemma log_one_add_ge_log_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ Real.log (1 + x) := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hle : (2 : ℝ) ≤ 1 + x := by linarith
  exact Real.log_le_log h₂ hle
lemma log_two_le_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ x * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_le := log_one_add_ge_log_two hx
  have hx_mul : x * Real.log 2 ≤ x * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hlog2_le (by linarith)
  have hx_ge : Real.log 2 ≤ x * Real.log 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hx hlog2_pos.le
  exact le_trans hx_ge hx_mul
lemma log_three_le_coef_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 3 ≤ (Real.log 3 / Real.log 2) * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 := div_nonneg hlog3_pos.le hlog2_pos.le
  have hscaled :
      (Real.log 3 / Real.log 2) * Real.log 2 ≤
        (Real.log 3 / Real.log 2) * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left (log_one_add_ge_log_two hx) hcoef_nonneg
  simpa [div_mul_cancel₀ _ hlog2_ne] using hscaled
noncomputable def half_shift_log_constant : ℝ :=
  (3 / 2 : ℝ) * (Real.log 3 / Real.log 2 + 1)
lemma half_shift_log_constant_pos : 0 < half_shift_log_constant := by
  have hthree : 0 < (3 / 2 : ℝ) := by norm_num
  have hcoef : 0 < Real.log 3 / Real.log 2 + 1 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 :=
      div_nonneg hlog3_pos.le hlog2_pos.le
    linarith
  simpa [half_shift_log_constant] using mul_pos hthree hcoef
end Real.Stirling
namespace Complex.Gamma
open Real
lemma norm_add_one_le_two_mul_norm {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ ≤ 2 * ‖s‖ := by
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
  nlinarith [h1, hs]
lemma norm_div_two_add_one_le_three_halves_mul {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ ≤ (3 / 2) * ‖s‖ := by
  have h1 : ‖s / 2 + 1‖ ≤ ‖s / 2‖ + 1 := by simpa using norm_add_le (s / 2) (1 : ℂ)
  have h1' : ‖s / 2 + 1‖ ≤ ‖s‖ / 2 + 1 := by simpa using h1
  nlinarith [h1', hs]
lemma log_one_add_norm_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s + 1‖) ≤ Real.log 2 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s + 1‖ : ℝ) := by linarith [norm_nonneg (s + 1)]
  have hle : (1 + ‖s + 1‖ : ℝ) ≤ 2 * (1 + ‖s‖) := by
    have hn : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
    nlinarith [hn, hs]
  have hlog' : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (2 * (1 + ‖s‖)) = Real.log 2 + Real.log (1 + ‖s‖) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h2 h1
  simpa [hmul] using hlog'
lemma log_one_add_norm_div_two_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log 3 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s / 2 + 1‖ : ℝ) := by linarith [norm_nonneg (s / 2 + 1)]
  have hle : (1 + ‖s / 2 + 1‖ : ℝ) ≤ 3 * (1 + ‖s‖) := by
    nlinarith [norm_div_two_add_one_le_three_halves_mul hs]
  have hlog' : Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log (3 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (3 * (1 + ‖s‖)) = Real.log 3 + Real.log (1 + ‖s‖) := by
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h3 h1
  simpa [hmul] using hlog'
lemma norm_mul_log_shift_add_one_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤ 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog2_le := Real.Stirling.log_one_add_ge_log_two hs
  have hlog_add_le : Real.log (1 + ‖s + 1‖) ≤ 2 * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_add_one_le hs, hlog2_le]
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
  calc
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖)
        ≤ (2 * ‖s‖) * Real.log (1 + ‖s + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_add_one_le_two_mul_norm hs) hlog_nonneg
    _ ≤ (2 * ‖s‖) * (2 * Real.log (1 + ‖s‖)) :=
          mul_le_mul_of_nonneg_left hlog_add_le (by positivity)
    _ = 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
lemma norm_mul_log_shift_half_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
      Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s / 2 + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s / 2 + 1)])
  have hlog_w' :
      Real.log (1 + ‖s / 2 + 1‖) ≤
        (Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_div_two_add_one_le hs,
      Real.Stirling.log_three_le_coef_mul_log_one_add hs]
  calc
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
        ≤ ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_div_two_add_one_le_three_halves_mul hs) hlog_nonneg
    _ ≤ Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have hstep2 :
          ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) ≤
            ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) :=
        mul_le_mul_of_nonneg_left hlog_w' (by positivity)
      have hEq :
          ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) =
            Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
        simp [Real.Stirling.half_shift_log_constant, mul_assoc, mul_left_comm, mul_comm]
      exact le_trans hstep2 (by simp [hEq])
lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz : z ≠ 0) (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖Gamma z‖ ≤ 2 * ‖Gamma (z + 1)‖ := by
  have hfunc := Gamma_add_one z hz
  have hnorm_mul : ‖Gamma (z + 1)‖ = ‖z‖ * ‖Gamma z‖ := by
    calc
      ‖Gamma (z + 1)‖ = ‖z * Gamma z‖ := by simp [hfunc]
      _ = ‖z‖ * ‖Gamma z‖ := by simp
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lb
  have hz_ne : ‖z‖ ≠ 0 := ne_of_gt hz_pos
  have h_inv : 1 / ‖z‖ ≤ (2 : ℝ) := by
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    simpa using one_div_le_one_div_of_le hhalf_pos hz_lb
  have : ‖Gamma z‖ = ‖Gamma (z + 1)‖ / ‖z‖ := by
    calc
      ‖Gamma z‖ = (‖z‖ * ‖Gamma z‖) / ‖z‖ := by field_simp [hz_ne]
      _ = ‖Gamma (z + 1)‖ / ‖z‖ := by simp [hnorm_mul]
  rw [this, div_eq_mul_inv]
  have :
      (‖Gamma (z + 1)‖ : ℝ) * (1 / ‖z‖) ≤ ‖Gamma (z + 1)‖ * 2 :=
    mul_le_mul_of_nonneg_left h_inv (norm_nonneg _)
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
theorem norm_bound_re_ge_one :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 1 ≤ s.re →
        ‖Gamma s‖ ≤ C * (1 + ‖s‖) ^ (‖s‖ + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  intro s hs_re
  classical
  by_cases hs_small : s.re < 2
  ·
    have hΓ : ‖Gamma s‖ ≤ 1 := Complex.Gamma.norm_le_one hs_re
      (le_of_lt hs_small)
    have hpow : (1 : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hbase : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hexp : (0 : ℝ) ≤ ‖s‖ + 1 := by linarith [norm_nonneg s]
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hexp
      simpa [Real.one_rpow] using h
    simpa [one_mul] using le_trans hΓ hpow
  ·
    have hs_ge_two : 2 ≤ s.re := le_of_not_gt hs_small
    let m : ℕ := ⌊s.re⌋₊ - 1
    have h_floor_ge2 : 2 ≤ ⌊s.re⌋₊ := Nat.le_floor (by exact_mod_cast hs_ge_two)
    have h_floor_le : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
    have h_floor_gt : s.re < (⌊s.re⌋₊ : ℝ) + 1 := by
      simpa using (Nat.lt_floor_add_one s.re)
    have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
      have : (1 : ℕ) ≤ ⌊s.re⌋₊ := by omega
      simp [m, Nat.cast_sub this, Nat.cast_one]
    have hm_pos : 0 < m := by simp [m]; omega
    have h_re_lo : 1 ≤ (s - (m : ℂ)).re := by
      simp [sub_re, hm_eq]
      linarith [h_floor_le]
    have h_re_hi : (s - (m : ℂ)).re < 2 := by
      simp [sub_re, hm_eq]
      linarith [h_floor_gt]
    have h_k_bound : ∀ k < m, (k : ℝ) + 1 < s.re := by
      intro k hk
      calc (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hk)
        _ = (⌊s.re⌋₊ : ℝ) - 1 := hm_eq
        _ < (⌊s.re⌋₊ : ℝ) := by linarith
        _ ≤ s.re := h_floor_le
    have prod_norm_le_pow :
        ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ ≤ ‖s‖ ^ m := by
      simpa using Stirling.GammaAux.prod_norm_le_pow (s := s) (m := m) h_k_bound
    have Gamma_iterate :
        Gamma s = Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ)) := by
      have hs_nonzero : ∀ k < m, s - 1 - (k : ℂ) ≠ 0 := by
        intro k hk hk0
        have : (s - 1 - (k : ℂ)).re = 0 := by simp [hk0]
        have hk' : (k : ℝ) + 1 < s.re := h_k_bound k hk
        simp [Complex.sub_re] at this
        linarith
      simpa using Stirling.GammaAux.Gamma_iterate (s := s) (n := m) hs_nonzero
    have h_gamma_base : ‖Gamma (s - (m : ℂ))‖ ≤ 1 :=
      Complex.Gamma.norm_le_one h_re_lo (le_of_lt h_re_hi)
    have hΓ_le_pow : ‖Gamma s‖ ≤ ‖s‖ ^ m := by
      calc
        ‖Gamma s‖ =
            ‖Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp [Gamma_iterate]
        _ =
            ‖Gamma (s - (m : ℂ))‖ *
              ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp
        _ ≤ 1 * ‖s‖ ^ m :=
            mul_le_mul h_gamma_base prod_norm_le_pow (norm_nonneg _) (by norm_num)
        _ = ‖s‖ ^ m := by ring
    have hm_le_norm : (m : ℝ) ≤ ‖s‖ := by
      have hm_le_floor : m ≤ ⌊s.re⌋₊ := Nat.sub_le _ _
      have hm_le_re : (m : ℝ) ≤ s.re := by
        have h_floor_le' : (⌊s.re⌋₊ : ℝ) ≤ s.re :=
          Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
        exact le_trans (by exact_mod_cast hm_le_floor) h_floor_le'
      exact le_trans hm_le_re (Complex.re_le_norm s)
    have hpow_le : ‖s‖ ^ m ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hx0 : (0 : ℝ) ≤ ‖s‖ := norm_nonneg _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.cast_nonneg m)
      have hbase_le : ‖s‖ ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have h1 : (‖s‖ : ℝ) ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := by
        simp [Real.rpow_natCast]
      have h2 : (‖s‖ : ℝ) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow hx0 hbase_le hm0
      have hbase1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hm_le : (m : ℝ) ≤ ‖s‖ + 1 := by linarith [hm_le_norm]
      have h3 : (1 + ‖s‖) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hm_le
      calc
        ‖s‖ ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := h1
        _ ≤ (1 + ‖s‖) ^ (m : ℝ) := h2
        _ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := h3
    have : ‖Gamma s‖ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := le_trans hΓ_le_pow hpow_le
    simpa [one_mul] using this
theorem stirling_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases norm_bound_re_ge_one with ⟨C₁, hC₁_pos, hC₁⟩
  have hlog2_pos : 0 < Real.log 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    exact Real.log_pos this
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  let K : ℝ := |Real.log C₁| + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ |Real.log C₁| := abs_nonneg _
    linarith [K]
  have hC₁_exp : C₁ ≤ Real.exp K := by
    have hlog : Real.log C₁ ≤ |Real.log C₁| + 1 := by
      have : Real.log C₁ ≤ |Real.log C₁| := le_abs_self _
      linarith
    have h := Real.exp_le_exp.mpr hlog
    simpa [K, Real.exp_log hC₁_pos] using h
  let Cbase : ℝ := K / Real.log 2 + 2
  have hCbase_pos : 0 < Cbase := by
    have hK_div_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    linarith [Cbase, hK_div_nonneg]
  let C : ℝ := 4 * Cbase
  refine ⟨C, by nlinarith [hCbase_pos], ?_⟩
  have h_re_ge_one :
      ∀ z : ℂ, 1 ≤ z.re →
        ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by
    intro z hz_re
    have hz_norm : (1 : ℝ) ≤ ‖z‖ := le_trans hz_re (Complex.re_le_norm z)
    have hx_pos : 0 < (1 + ‖z‖ : ℝ) := by linarith [norm_nonneg z]
    have hL_nonneg : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hlog2_le_log : Real.log 2 ≤ Real.log (1 + ‖z‖) :=
      Real.Stirling.log_one_add_ge_log_two hz_norm
    have hlog2_le : Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) := by
      have hx_mul : ‖z‖ * Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_left hlog2_le_log (by linarith)
      have hx_ge : Real.log 2 ≤ ‖z‖ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hz_norm hlog2_pos.le
        simpa [one_mul] using this
      exact le_trans hx_ge hx_mul
    have hcoef_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    have hscaled :
        (K / Real.log 2) * Real.log 2 ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) :=
      mul_le_mul_of_nonneg_left hlog2_le hcoef_nonneg
    have hK_le : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have : (K / Real.log 2) * Real.log 2 = K := by field_simp [hlog2_ne]
      simpa [this] using hscaled
    have hlin :
        Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
          2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have hz_le : ‖z‖ + 1 ≤ 2 * ‖z‖ := by linarith [hz_norm]
      have hmul :
          Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
            Real.log (1 + ‖z‖) * (2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hz_le hL_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm, two_mul] using hmul
    have hpoly : ‖Gamma z‖ ≤ C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) := hC₁ z hz_re
    have hnonneg_rpow : 0 ≤ (1 + ‖z‖) ^ (‖z‖ + 1) :=
      Real.rpow_nonneg (by linarith [norm_nonneg z]) _
    have hmul :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) :=
      mul_le_mul_of_nonneg_right hC₁_exp hnonneg_rpow
    have hrpow :
        (1 + ‖z‖) ^ (‖z‖ + 1) =
          Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      simp [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hexp1 :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      calc
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1)
            ≤ Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) := hmul
        _ = Real.exp K * Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by simp [hrpow]
        _ = Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
              simp [Real.exp_add]
    have hexp2 :
        Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1))
          ≤ Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖))) := by
      apply Real.exp_le_exp.mpr
      have hsum :
          K + Real.log (1 + ‖z‖) * (‖z‖ + 1)
            ≤ (K / Real.log 2 + 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
        have hK_term : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
          simpa [mul_assoc] using hK_le
        have h2_term :
            Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤ 2 * (‖z‖ * Real.log (1 + ‖z‖)) := hlin
        have :
            K + Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
              (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) +
                2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
          nlinarith [hK_term, h2_term]
        simpa [Cbase, add_mul, mul_add, two_mul, mul_assoc, mul_left_comm, mul_comm] using this
      simpa [Cbase, mul_assoc] using hsum
    have hexp3 :
        Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖)))
          = Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by ring_nf
    have : ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) :=
      le_trans hpoly (le_trans hexp1 (le_trans hexp2 (by simp [hexp3] )))
    simpa [mul_assoc] using this
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  by_cases hs_ge_one : 1 ≤ s.re
  · have h1 := h_re_ge_one s hs_ge_one
    have hmul_nonneg : 0 ≤ ‖s‖ * Real.log (1 + ‖s‖) := by
      have : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
      exact mul_nonneg (norm_nonneg _) this
    have hC_le : Cbase * (‖s‖ * Real.log (1 + ‖s‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have : Cbase ≤ C := by simp [C, le_mul_of_one_le_left, hCbase_pos.le]
      exact mul_le_mul_of_nonneg_right this hmul_nonneg
    have h2 : Real.exp (Cbase * ‖s‖ * Real.log (1 + ‖s‖))
        ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      apply Real.exp_le_exp.mpr
      have hleft : Cbase * ‖s‖ * Real.log (1 + ‖s‖) = Cbase * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      have hright : C * ‖s‖ * Real.log (1 + ‖s‖) = C * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      simpa [hleft, hright] using hC_le
    exact le_trans h1 h2
  · have hs_lt_one : s.re < 1 := lt_of_not_ge hs_ge_one
    have hnorm_eq : ‖Gamma s‖ = ‖Gamma (s + 1)‖ / ‖s‖ := by
      have h := Complex.Gamma_add_one s hs0
      have hn : ‖Gamma (s + 1)‖ = ‖s‖ * ‖Gamma s‖ := by
        calc
          ‖Gamma (s + 1)‖ = ‖s * Gamma s‖ := by simp [h]
          _ = ‖s‖ * ‖Gamma s‖ := by simp
      have hs_norm_ne : ‖s‖ ≠ 0 := (norm_ne_zero_iff).2 hs0
      calc
        ‖Gamma s‖ = (‖s‖ * ‖Gamma s‖) / ‖s‖ := by field_simp [hs_norm_ne]
        _ = ‖Gamma (s + 1)‖ / ‖s‖ := by simp [hn]
    have hdiv : ‖Gamma s‖ ≤ ‖Gamma (s + 1)‖ := by
      rw [hnorm_eq]
      exact div_le_self (norm_nonneg _) hs_norm
    have hs1 : (1 : ℝ) ≤ (s + 1).re := by
      simp [Complex.add_re]
      linarith [hs_re]
    have hG1 : ‖Gamma (s + 1)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      have h0 := h_re_ge_one (s + 1) hs1
      have hshift := norm_mul_log_shift_add_one_bound hs_norm
      have hC_nonneg : 0 ≤ Cbase := le_of_lt hCbase_pos
      have hCshift :
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        calc
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖))
              ≤ Cbase * (4 * (‖s‖ * Real.log (1 + ‖s‖))) := by
                    exact mul_le_mul_of_nonneg_left hshift hC_nonneg
          _ = C * (‖s‖ * Real.log (1 + ‖s‖)) := by simp [C, mul_assoc, mul_left_comm, mul_comm]
      have h0' :
          Cbase * ‖s + 1‖ * Real.log (1 + ‖s + 1‖) =
            Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) := by
        ring
      have h1' :
          C * ‖s‖ * Real.log (1 + ‖s‖) =
            C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        ring
      exact le_trans h0 (by
        apply Real.exp_le_exp.mpr
        simpa [h0', h1'] using hCshift)
    exact le_trans hdiv hG1
theorem half_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases stirling_bound_re_ge_zero with ⟨C₀, hC₀_pos, hC₀⟩
  let A : ℝ := Real.Stirling.half_shift_log_constant
  have hA_pos := Real.Stirling.half_shift_log_constant_pos
  let C : ℝ := 1 + C₀ * A
  refine ⟨C, by nlinarith [hC₀_pos, hA_pos], ?_⟩
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  have hs2_neq : s / 2 ≠ 0 := div_ne_zero hs0 (by norm_num : (2 : ℂ) ≠ 0)
  have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
    simpa using (show (1 / 2 : ℝ) ≤ ‖s‖ / 2 by nlinarith)
  have hdiv := norm_Gamma_le_two_mul_norm_Gamma_add_one hs2_neq hs2_lb
  have hz_re : 0 ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
  have hz_norm : (1 : ℝ) ≤ ‖s / 2 + 1‖ := by
    have : (1 : ℝ) ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
    exact le_trans this (Complex.re_le_norm (s / 2 + 1))
  have hΓz :
      ‖Gamma (s / 2 + 1)‖ ≤
        Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
    hC₀ (s / 2 + 1) hz_re hz_norm
  have hprod_w :
      ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤ A * (‖s‖ * Real.log (1 + ‖s‖)) := by
    simpa [A] using norm_mul_log_shift_half_bound hs_norm
  have hlog2_le_xlog := Real.Stirling.log_two_le_mul_log_one_add hs_norm
  have hmain :
      ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
    have htmp :
        ‖Gamma (s / 2)‖ ≤
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
      le_trans hdiv (mul_le_mul_of_nonneg_left hΓz (by norm_num))
    have htmp' :
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
          = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
      have htwo : Real.exp (Real.log 2) = (2 : ℝ) := by
        have : (0 : ℝ) < 2 := by norm_num
        simp [Real.exp_log this]
      calc
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            = Real.exp (Real.log 2) *
                Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
                simp [htwo, mul_assoc]
        _ = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
              simp [Real.exp_add]
    refine le_trans htmp (by
      have hexp_le :
          Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
            ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        have hC0_nonneg : 0 ≤ C₀ := le_of_lt hC₀_pos
        have hA_term :
            C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
              (C₀ * A) * (‖s‖ * Real.log (1 + ‖s‖)) := by
          have := mul_le_mul_of_nonneg_left hprod_w hC0_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hlog2_term : Real.log 2 ≤ 1 * (‖s‖ * Real.log (1 + ‖s‖)) := by
          simpa using hlog2_le_xlog
        nlinarith [hA_term, hlog2_term, C]
      have h_exp :
          Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) :=
        Real.exp_le_exp.mpr hexp_le
      have :
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := by
        calc
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
              = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := htmp'
          _ ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := h_exp
      simpa [mul_assoc] using this)
  simpa [mul_assoc] using hmain
end Complex.Gamma
namespace Complex.Gammaℝ.Stirling
open Real
lemma norm_cpow_pi_neg_half_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
  have h_re : (-s / 2).re = -s.re / 2 := by simp [Complex.neg_re]
  rw [h_re]
  have h_exp : -s.re / 2 ≤ 0 := by linarith
  have hpi_gt_1 : (1 : ℝ) < Real.pi := by
    calc (1 : ℝ) < 3 := by norm_num
      _ < Real.pi := Real.pi_gt_three
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hpi_gt_1) h_exp
theorem bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Complex.Gammaℝ s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Complex.Gamma.half_bound_re_ge_zero
  refine ⟨C₁ + 2, by linarith, ?_⟩
  intro s hs_re hs_norm
  have hdef : Complex.Gammaℝ s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    simp [Complex.Gammaℝ_def]
  have hΓ : ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) :=
    hC₁ s hs_re hs_norm
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := norm_cpow_pi_neg_half_le_one hs_re
  have h1 : ‖Complex.Gammaℝ s‖ ≤ ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := by
    rw [hdef]; exact norm_mul_le _ _
  have h2 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := by
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * ‖Complex.Gamma (s / 2)‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ = ‖Complex.Gamma (s / 2)‖ := by ring
      _ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := hΓ
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
  have hnorm_nonneg : 0 ≤ ‖s‖ := norm_nonneg _
  have hC_le : C₁ * ‖s‖ * Real.log (1 + ‖s‖) ≤ (C₁ + 2) * ‖s‖ * Real.log (1 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
    linarith
  exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr hC_le)
end Complex.Gammaℝ.Stirling
end
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_gammaFactor_le_exp_growth :
    exists C : Real, 0 < C ∧
      forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        (1 : Real) / 2 ≤ s.re -> 1 ≤ ‖s‖ ->
          ‖chi.gammaFactor s‖ ≤
            Real.exp (C * (2 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨C, hCPos, hC⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  refine ⟨C, hCPos, ?_⟩
  intro N chi s hsRe hsNorm
  have hLogNonneg : 0 ≤ Real.log (2 + ‖s‖) :=
    Real.log_nonneg (by linarith [norm_nonneg s])
  rcases chi.even_or_odd with hEven | hOdd
  · rw [hEven.gammaFactor_def]
    have hGamma := hC s (by linarith) hsNorm
    apply hGamma.trans
    apply Real.exp_le_exp.mpr
    have hNormLe : ‖s‖ ≤ 2 + ‖s‖ := by linarith
    have hLogLe : Real.log (1 + ‖s‖) ≤ Real.log (2 + ‖s‖) := by
      apply Real.log_le_log
      · positivity
      · linarith
    have hLogSmallNonneg : 0 ≤ Real.log (1 + ‖s‖) :=
      Real.log_nonneg (by linarith [norm_nonneg s])
    have hFirst : C * ‖s‖ * Real.log (1 + ‖s‖) ≤
        C * (2 + ‖s‖) * Real.log (1 + ‖s‖) := by
      gcongr
    exact hFirst.trans (by gcongr)
  · rw [hOdd.gammaFactor_def]
    have hShiftRe : 0 ≤ (s + 1).re := by simp; linarith
    have hShiftNorm : 1 ≤ ‖s + 1‖ := by
      have hReLe : (s + 1).re ≤ ‖s + 1‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm (s + 1))
      simp at hReLe
      linarith
    have hGamma := hC (s + 1) hShiftRe hShiftNorm
    apply hGamma.trans
    apply Real.exp_le_exp.mpr
    have hNormLe : ‖s + 1‖ ≤ 2 + ‖s‖ := by
      calc
        ‖s + 1‖ ≤ ‖s‖ + ‖(1 : Complex)‖ := norm_add_le _ _
        _ ≤ 2 + ‖s‖ := by simp; linarith
    have hOneNormLe : 1 + ‖s + 1‖ ≤ 2 + ‖s‖ := by
      have h := norm_add_le s (1 : Complex)
      simp only [norm_one] at h
      linarith
    have hLogLe : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 + ‖s‖) := by
      apply Real.log_le_log
      · positivity
      · exact hOneNormLe
    have hLogSmallNonneg : 0 ≤ Real.log (1 + ‖s + 1‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
    have hFirst : C * ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤
        C * (2 + ‖s‖) * Real.log (1 + ‖s + 1‖) := by
      gcongr
    exact hFirst.trans (by gcongr)
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Real
theorem le_exp_self (x : ℝ) : x ≤ exp x :=
  le_trans (by linarith : x ≤ x + 1) (add_one_le_exp x)
end Real
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_rightHalfPlane_order_bound
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    forall epsilon : Real, 0 < epsilon ->
      exists C : Real, 0 < C ∧ forall s : Complex,
        (1 : Real) / 2 ≤ s.re -> 1 ≤ ‖s‖ ->
          ‖symmetricCompletedLFunction chi s‖ ≤
            Real.exp (C * (2 + ‖s‖) ^ (1 + epsilon)) := by
  intro epsilon hEpsilon
  obtain ⟨Cgamma, hCgammaPos, hGamma⟩ := exists_norm_gammaFactor_le_exp_growth
  have hNPosNat : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNPos : 0 < (N : Real) := by exact_mod_cast hNPosNat
  have hNOne : 1 ≤ (N : Real) := by exact_mod_cast hNPosNat
  have hLogNNonneg : 0 ≤ Real.log (N : Real) := Real.log_nonneg hNOne
  let C : Real := Real.log (N : Real) + 2 * (N : Real) + Cgamma / epsilon + 1
  have hCPos : 0 < C := by
    dsimp [C]
    have hRatioPos : 0 < Cgamma / epsilon := div_pos hCgammaPos hEpsilon
    positivity
  refine ⟨C, hCPos, ?_⟩
  intro s hsRe hsNorm
  let R : Real := 2 + ‖s‖
  have hRPos : 0 < R := by dsimp [R]; positivity
  have hROne : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg s]
  have hExponentNonneg : 0 ≤ (1 + epsilon : Real) := by linarith
  have hRLePow : R ≤ R ^ (1 + epsilon) := by
    have hPower := Real.rpow_le_rpow_of_exponent_le hROne
      (show (1 : Real) ≤ 1 + epsilon by linarith)
    simpa [Real.rpow_one] using hPower
  have hCpow : ‖(N : Complex) ^ (s / 2)‖ ≤
      Real.exp (Real.log (N : Real) * R) := by
    change ‖((N : Real) : Complex) ^ (s / 2)‖ ≤
      Real.exp (Real.log (N : Real) * R)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNPos,
      Real.rpow_def_of_pos hNPos]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hLogNNonneg
    have hReLeNorm : s.re ≤ ‖s‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm s)
    have hHalfRe : (s / 2).re = s.re / 2 := by simp
    rw [hHalfRe]
    dsimp [R]
    linarith
  have hLFunction : ‖chi.LFunction s‖ ≤
      Real.exp ((2 * (N : Real)) * R) := by
    have hL := BombieriVinogradov.norm_LFunction_le_two_mul_modulus_mul_norm
      chi hchi hsRe
    apply hL.trans
    have hLinear : 2 * (N : Real) * ‖s‖ ≤ 2 * (N : Real) * R := by
      gcongr
      dsimp [R]
      linarith
    exact hLinear.trans (Real.le_exp_self _)
  have hGammaFactor : ‖chi.gammaFactor s‖ ≤
      Real.exp (Cgamma * R * Real.log R) := by
    simpa [R] using hGamma chi hsRe hsNorm
  have hGammaFactorNe : chi.gammaFactor s ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hCompleted : chi.completedLFunction s =
      chi.LFunction s * chi.gammaFactor s := by
    have hNNeOne : N ≠ 1 := by
      intro hN
      exact hchi (chi.level_one' hN)
    exact ((eq_div_iff hGammaFactorNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor s (.inr hNNeOne))).symm
  have hRaw : ‖symmetricCompletedLFunction chi s‖ ≤
      Real.exp (Real.log (N : Real) * R) *
        (Real.exp ((2 * (N : Real)) * R) *
          Real.exp (Cgamma * R * Real.log R)) := by
    rw [symmetricCompletedLFunction, hCompleted, norm_mul, norm_mul]
    exact mul_le_mul hCpow
      (mul_le_mul hLFunction hGammaFactor (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.exp_pos _).le
  have hRawExp : ‖symmetricCompletedLFunction chi s‖ ≤
      Real.exp ((Real.log (N : Real) + 2 * (N : Real)) * R +
        Cgamma * R * Real.log R) := by
    apply hRaw.trans_eq
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hLog : Real.log R ≤ R ^ epsilon / epsilon :=
    Real.log_le_rpow_div hRPos.le hEpsilon
  have hRLog : R * Real.log R ≤ (1 / epsilon) * R ^ (1 + epsilon) := by
    have hStep := mul_le_mul_of_nonneg_left hLog hRPos.le
    calc
      R * Real.log R ≤ R * (R ^ epsilon / epsilon) := hStep
      _ = (1 / epsilon) * R ^ (1 + epsilon) := by
        rw [Real.rpow_add hRPos]
        simp [Real.rpow_one]
        field_simp [hEpsilon.ne']
  have hMainExponent :
      (Real.log (N : Real) + 2 * (N : Real)) * R +
          Cgamma * R * Real.log R ≤
        C * R ^ (1 + epsilon) := by
    have hLinearCoeff : 0 ≤ Real.log (N : Real) + 2 * (N : Real) := by positivity
    have hLinear : (Real.log (N : Real) + 2 * (N : Real)) * R ≤
        (Real.log (N : Real) + 2 * (N : Real)) * R ^ (1 + epsilon) :=
      mul_le_mul_of_nonneg_left hRLePow hLinearCoeff
    have hGammaPower : Cgamma * (R * Real.log R) ≤
        (Cgamma / epsilon) * R ^ (1 + epsilon) := by
      have hStep := mul_le_mul_of_nonneg_left hRLog hCgammaPos.le
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hStep
    calc
      (Real.log (N : Real) + 2 * (N : Real)) * R +
          Cgamma * R * Real.log R ≤
        (Real.log (N : Real) + 2 * (N : Real)) * R ^ (1 + epsilon) +
          (Cgamma / epsilon) * R ^ (1 + epsilon) := by
            exact add_le_add hLinear (by simpa [mul_assoc] using hGammaPower)
      _ = (Real.log (N : Real) + 2 * (N : Real) + Cgamma / epsilon) *
          R ^ (1 + epsilon) := by ring
      _ ≤ C * R ^ (1 + epsilon) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hRPos.le _)
        dsimp [C]
        linarith
  exact hRawExp.trans (Real.exp_le_exp.mpr hMainExponent)
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Complex
lemma exists_norm_bound_on_closedBall {f : ℂ → ℂ} {R : ℝ}
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  exact (hM z (Metric.mem_closedBall.mpr (by simpa using hz))).trans (le_max_left _ _)
end Complex
end
end
section
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma divisor_univ_eq_analyticOrderNatAt_int {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have hmero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply hmero (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have han : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [han.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [han.meromorphicOrderAt_eq, h]
theorem divisorZeroIndex₀_fiber_finite (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} :
      Set _).Finite := by
  have hsub :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} : Set _)
        ⊆ ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : divisorZeroIndex₀_val p = z₀ := hp
    simp [this]
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact hfin.subset hsub
def divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
  (divisorZeroIndex₀_fiber_finite (f := f) z₀).toFinset
@[simp]
lemma mem_divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p = z₀ := by
  simp [divisorZeroIndex₀_fiberFinset]
theorem eventually_atTop_subset_fiberFinset
    (f : ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s := by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨divisorZeroIndex₀_fiberFinset (f := f) z₀, ?_⟩
  intro s hs
  exact hs
lemma divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | divisorZeroIndex₀_val p = z₀}
  have hS : S.Finite := divisorZeroIndex₀_fiber_finite (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have hcard : Nat.card S = n := by
    classical
    haveI : Fintype S := hS.fintype
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, hz₀⟩, ?_⟩
          · simpa [n] using q
          · simp [S, divisorZeroIndex₀_val]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have hSncard : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using hcard
  have hto : hS.toFinset = divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    rfl
  have htoFinset : S.ncard = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact htoFinset.symm.trans hSncard
lemma divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have hdiv :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    divisor_univ_eq_analyticOrderNatAt_int (f := f) hf z₀
  have htoNat : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [hdiv]
  exact (divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f := f) (z₀ := z₀) hz₀).trans htoNat
lemma not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne
    {f : ℂ → ℂ} (z₀ : ℂ) (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p ≠ z₀ := by
  simp [mem_divisorZeroIndex₀_fiberFinset]
end Complex.Hadamard
end
end
end
section
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
noncomputable def divisorComplementFactor
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ then (1 : ℂ)
    else weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
theorem divisorComplementFactor_eq_one_of_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z = 1 := by
  classical
  simp [divisorComplementFactor, hp]
@[simp]
theorem divisorComplementFactor_eq_weierstrassFactor_of_not_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z =
      weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  simp [divisorComplementFactor, hp]
lemma divisorComplementFactor_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) :
    divisorComplementFactor m f z₀ p z =
      if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  by_cases h : divisorZeroIndex₀_val p = z₀
  · have hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      simpa [mem_divisorZeroIndex₀_fiberFinset] using h
    simp [divisorComplementFactor_eq_one_of_mem, hp, h]
  · have hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      intro hmem
      exact h ((mem_divisorZeroIndex₀_fiberFinset f z₀ p).1 hmem)
    simp [divisorComplementFactor_eq_weierstrassFactor_of_not_mem, hp, h]
noncomputable def divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
theorem differentiable_weierstrassFactor_divisorZeroIndex₀ (m : ℕ) {f : ℂ → ℂ}
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
  have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
    simp [div_eq_mul_inv]
  exact (differentiable_weierstrassFactor m).comp hdiv
theorem differentiable_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorPartialProduct m f s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  simpa [divisorPartialProduct, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
theorem analyticAt_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (divisorPartialProduct m f s) z₀ :=
  (differentiable_divisorPartialProduct m f s).analyticAt z₀
noncomputable def divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, divisorComplementFactor m f z₀ p z
@[simp]
lemma divisorComplementPartialProduct_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) :
    divisorComplementPartialProduct m f z₀ s z =
      ∏ p ∈ s, if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
        else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  simp [divisorComplementPartialProduct, divisorComplementFactor,
    mem_divisorZeroIndex₀_fiberFinset]
theorem differentiable_divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorComplementPartialProduct m f z₀ s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => divisorComplementFactor m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hΦp : Φ p = fun _ => (1 : ℂ) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_one_of_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_const (1 : ℂ)
    · have hΦp : Φ p = fun z => weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_weierstrassFactor_of_not_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  have hEq : (fun z : ℂ => ∏ p ∈ s, Φ p z) =
      divisorComplementPartialProduct m f z₀ s := by
    ext z
    simp [Φ, divisorComplementPartialProduct]
  have : Differentiable ℂ (fun z : ℂ => ∏ p ∈ s, Φ p z) := by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
  simpa [hEq] using this
noncomputable def divisorComplementCanonicalProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), divisorComplementFactor m f z₀ p z
theorem hasProdUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z) (divisorComplementCanonicalProduct m f z₀)
      K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z =>
    divisorComplementFactor m f z₀ p z
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z => term p z - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
          Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      have hu0 : 0 ≤ u p := by
        dsimp [u]
        refine mul_nonneg ?_ ?_
        · nlinarith [pow_nonneg (show 0 ≤ R from le_of_lt hRpos) (m + 1)]
        · exact pow_nonneg (inv_nonneg.2 (norm_nonneg _)) (m + 1)
      simp [g, term, divisorComplementFactor, hval, hu0, sub_eq_add_neg]
    · have hzle : ‖z‖ ≤ R := hnormK z hzK
      have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
        have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
        have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
        have hmul_le : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right hzle ?_
          exact inv_nonneg.2 (norm_nonneg _)
        have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          mul_lt_mul_of_pos_left hinv hRpos
        have hlt : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          lt_of_le_of_lt hmul_le hmul_lt
        have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
          have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
          rw [this]
          field_simp [hRne]
        have hnorm : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have hzlt : ‖z / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
          calc
            ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
            _ < R * (2 * R)⁻¹ := hlt
            _ = (1 / 2 : ℝ) := hRhalf
        exact le_of_lt hzlt
      have hE : ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
            4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
        weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
      have hz_pow : ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
          simp [mul_pow]
        rw [this]
        have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [divisorComplementFactor, hpF] at *
      nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      simpa [g, term, divisorComplementFactor, hval, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) K)
    · have hvalne : divisorZeroIndex₀_val p ≠ z₀ :=
        (not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne (f := f) z₀ p).1 hpF
      have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
        (differentiable_weierstrassFactor m).continuous
      have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
        simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
      have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
        hcontE.comp hdiv
      have : ContinuousOn (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1) K :=
        (hcont.continuousOn.sub continuous_const.continuousOn)
      simpa [g, term, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset, hvalne] using this
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  have hterm :
      HasProdUniformlyOn (fun p z ↦ term p z) (fun z ↦ ∏' p, term p z) K := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hprod
  refine hterm.congr_right ?_
  intro z hz
  simp [term, divisorComplementCanonicalProduct, divisorComplementFactor]
theorem hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z)
      (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => divisorComplementFactor m f z₀ p z)
      (g := divisorComplementCanonicalProduct m f z₀) (s := (Set.univ : Set ℂ))
      isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀)
      (K := K) hK h_sum)
theorem tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
        divisorComplementPartialProduct m f z₀ s)
      (divisorComplementCanonicalProduct m f z₀)
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          divisorComplementFactor m f z₀ p z)
        (divisorComplementCanonicalProduct m f z₀)
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s,
            if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
            else weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset]
      using hprod
  refine h.congr (G := fun s z => divisorComplementPartialProduct m f z₀ s z) ?_
  intro s z hz
  simp [divisorComplementPartialProduct_def]
theorem differentiableOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (divisorComplementPartialProduct m f z₀ s) (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    exact (differentiable_divisorComplementPartialProduct m f z₀ s).differentiableOn
  haveI : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
lemma divisorPartialProduct_eq_fiber_mul_complement_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ z : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    divisorPartialProduct m f s z =
      divisorPartialProduct m f (divisorZeroIndex₀_fiberFinset (f := f) z₀) z *
        divisorComplementPartialProduct m f z₀ s z := by
  classical
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  let P : divisorZeroIndex₀ f (Set.univ : Set ℂ) → Prop := fun p => p ∈ fiber
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hfilter : s.filter P = fiber := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hs hp, hp⟩
  have hsplit :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p := by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s := s) (p := P) (f := term))
  have hP : (∏ p ∈ s with P p, term p) = divisorPartialProduct m f fiber z := by
    have hg : ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1 : ℂ)) = 1 := by
      intro x hx
      have hxnot : x ∉ fiber := (Finset.mem_sdiff.mp hx).2
      simp [hxnot]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1 : ℂ)) := by
      intro x hx
      simp [hx]
    have hsub := (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f := term) (g := fun x => if x ∈ fiber then term x else (1 : ℂ)) hs hg hfg)
    simpa [divisorPartialProduct, term, P, fiber, Finset.prod_filter] using hsub.symm
  have hnotP : (∏ p ∈ s with ¬ P p, term p) = divisorComplementPartialProduct m f z₀ s z := by
    simp [divisorComplementPartialProduct, divisorComplementFactor, term, P, fiber,
      Finset.prod_filter, mem_divisorZeroIndex₀_fiberFinset]
  have hsplit' : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    hsplit.symm
  calc
    divisorPartialProduct m f s z
        = ∏ p ∈ s, term p := by simp [divisorPartialProduct, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) := hsplit'
    _ = divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simp [hP, hnotP, fiber]
end Complex.Hadamard
end
end
section
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
    (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((s.filter (fun p => divisorZeroIndex₀_val p = z₀)).card : ℕ∞) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases hEq : divisorZeroIndex₀_val p = z₀
    · have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
      have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card + 1 := by
        simp [hEq, hp, Finset.filter_insert]
      have hfac : analyticOrderAt fac z₀ = (1 : ℕ∞) := by
        simpa [fac, hEq] using
          (analyticOrderAt_weierstrassFactor_div_self (m := m) (a := divisorZeroIndex₀_val p) hp0)
      have hrest : analyticOrderAt rest z₀ = ((s.filter
          (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
        simpa [rest] using hs
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
            (z / divisorZeroIndex₀_val q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := hmul
        _ = (1 : ℕ∞) + ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hfac, hrest]
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hcard, Nat.add_comm]
    · have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have hfac0 : analyticOrderAt (fun z : ℂ => weierstrassFactor m
          (z / divisorZeroIndex₀_val p)) z₀ = 0 := by
        have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
        have hval : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
          have : (z₀ / divisorZeroIndex₀_val p) ≠ 1 := by
            intro h1
            have : z₀ = divisorZeroIndex₀_val p := by
              have : z₀ = (z₀ / divisorZeroIndex₀_val p) * (divisorZeroIndex₀_val p) := by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, hp0] using this
            exact hEq (this.symm)
          exact (weierstrassFactor_ne_zero_iff m (z₀ / divisorZeroIndex₀_val p)).2 this
        simpa using (han_fac.analyticOrderAt_eq_zero).2 (by simpa using hval)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card := by
        simp [hEq, Finset.filter_insert]
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
        (z / divisorZeroIndex₀_val q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := hmul
                _ = analyticOrderAt rest z₀ := by
                      have hfac0' : analyticOrderAt fac z₀ = 0 := by
                        simpa [fac] using hfac0
                      simp [hfac0']
        _ = ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa [rest] using hs
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard.symm
theorem analyticOrderAt_partialProduct_eq_fiberCard_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    analyticOrderAt
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  have h :=
    analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
      (m := m) (f := f) (s := s) (z₀ := z₀)
  have hfilter :
      s.filter (fun p => divisorZeroIndex₀_val p = z₀) =
        divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    ext p
    constructor
    · intro hp'
      have hpv : divisorZeroIndex₀_val p = z₀ := (Finset.mem_filter.mp hp').2
      simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv
    · intro hp_fiber
      have hpv : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hp_fiber
      have hps : p ∈ s := hs (by simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv)
      exact Finset.mem_filter.2 ⟨hps, hpv⟩
  simpa [hfilter] using h
theorem exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          =ᶠ[𝓝 z₀]
          fun z : ℂ => (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card • g z := by
  let F : ℂ → ℂ := fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hF_ana : AnalyticAt ℂ F z₀ := by
    simpa [F, divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
  have hOrder :
      analyticOrderAt F z₀ =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simpa [F] using
      (analyticOrderAt_partialProduct_eq_fiberCard_of_subset (m := m)
      (f := f) (z₀ := z₀) (s := s) hs)
  refine (hF_ana.analyticOrderAt_eq_natCast (n := (divisorZeroIndex₀_fiberFinset
    (f := f) z₀).card)).1 ?_
  simp [hOrder]
end Complex.Hadamard
end
end
end
section
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  simpa [HasProdLocallyUniformlyOn, divisorPartialProduct] using! hprod
theorem tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKz : ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      K := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_divisorPartialProduct_univ (m := m) (f := f) h_sum).mono
      (by intro z hz; simp)
  have hunif :
      TendstoUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hloc
  let h : ℂ → ℂ := fun z => ((z - z₀) ^ k)⁻¹
  have hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C := by
    have hcont : ContinuousOn h K := by
      have hpow : ContinuousOn (fun z : ℂ => (z - z₀) ^ k) K := by
        fun_prop
      refine hpow.inv₀ ?_
      intro z hz
      have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr (hKz z hz)
      exact pow_ne_zero k hz0
    have hKimg : IsCompact (h '' K) := hK.image_of_continuousOn hcont
    rcases (isBounded_iff_forall_norm_le.1 hKimg.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have hunif' :=
    (TendstoUniformlyOn.mul_left_bounded (p := (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f
    (Set.univ : Set ℂ)))))
        (K := K)
        (F := fun s z => divisorPartialProduct m f s z)
        (f := fun z => divisorCanonicalProduct m f (Set.univ : Set ℂ) z)
        (h := h)
        hunif hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hunif'
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [hset]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).2 ?_
  intro K hKsub hK
  have hKz : ∀ z ∈ K, z ≠ z₀ := by
    intro z hzK
    have : z ∈ (Set.univ : Set ℂ) \ {z₀} := hKsub hzK
    exact by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this.2
  exact tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m := m) (f := f) h_sum (z₀ := z₀) (k := k) (hK := hK) hKz
open Filter
theorem exists_ball_eq_divisorCanonicalProduct_div_pow_eq
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z : ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
            (divisorComplementCanonicalProduct m f z₀ z) * u z := by
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  have hfib : ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (fun z : ℂ => divisorPartialProduct m f fiber z) =ᶠ[𝓝 z₀]
            fun z : ℂ => (z - z₀) ^ fiber.card • u z := by
    simpa [fiber, divisorPartialProduct] using
      (exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber (m := m) (f := f) (z₀ := z₀)
        (s := fiber) (by rfl : fiber ⊆ fiber))
  rcases hfib with ⟨u, huA, hu0, huEq⟩
  have hmem : {z : ℂ | divisorPartialProduct m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := huEq
  rcases Metric.mem_nhds_iff.1 hmem with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, u, huA, hu0, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
        ((Set.univ : Set ℂ) \ {z₀}) :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) (k := fiber.card)
  have hcomp :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
    (z₀ := z₀) h_sum
  intro z hz hzne
  have hz' : z ∈ ((Set.univ : Set ℂ) \ {z₀}) := by
    refine ⟨by simp, ?_⟩
    simpa [Set.mem_singleton_iff] using hzne
  have hF : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop : Filter _)
        (𝓝 ((divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at hz'
  have hG0 : Tendsto  (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s z) (Filter.atTop : Filter _)
        (𝓝 (divisorComplementCanonicalProduct m f z₀ z)) :=
    hcomp.tendsto_at (by simp : z ∈ (Set.univ : Set ℂ))
  have hG : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorComplementPartialProduct m f z₀ s z) * u z) (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) :=
    (hG0.mul tendsto_const_nhds)
  have hsub : ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      fiber ⊆ s := eventually_atTop_subset_fiberFinset (f := f) z₀
  have heq_eventually :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
        (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card
          = (divisorComplementPartialProduct m f z₀ s z) * u z := by
    filter_upwards [hsub] with s hs
    have hsplit :
        divisorPartialProduct m f s z =
          divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simpa [fiber] using
        (divisorPartialProduct_eq_fiber_mul_complement_of_subset (m := m) (f := f) (z₀ := z₀)
          (z := z) (s := s) hs)
    have hfibz :
        divisorPartialProduct m f fiber z = (z - z₀) ^ fiber.card • u z := by
      exact hball hz
    have hzpow : (z - z₀) ^ fiber.card ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hzne)
    set a : ℂ := (z - z₀) ^ fiber.card
    have ha : a ≠ 0 := by simpa [a] using hzpow
    set c : ℂ := divisorComplementPartialProduct m f z₀ s z with hc
    rw [hsplit, hfibz, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a := by simp [mul_assoc]
      _ = u z * c := by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z := by ac_rfl
      _ = (divisorComplementPartialProduct m f z₀ s z) * u z := by
            simp [c]
  have hG' :
      Tendsto
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) := by
    have heq' :
        ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
          (divisorComplementPartialProduct m f z₀ s z) * u z
            = (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card := by
      filter_upwards [heq_eventually] with s hs
      exact hs.symm
    exact (hG.congr' heq')
  exact tendsto_nhds_unique hF hG'
theorem bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, BddAbove (norm ∘ (fun z : ℂ =>
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})) := by
  rcases exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, huA, hu0, hEq⟩
  have huC : ContinuousAt u z₀ := huA.continuousAt
  have hpre : {z : ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have : u ⁻¹' Metric.ball (u z₀) (1 : ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (Metric.ball_mem_nhds (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases Metric.mem_nhds_iff.1 hpre with ⟨r0, hr0pos, hr0sub⟩
  set r : ℝ := min (ε / 2) r0
  have hrpos : 0 < r := lt_min (by nlinarith [hε]) hr0pos
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hε])
  have huBound : ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1 := by
    intro z hz
    have hz0 : z ∈ Metric.ball z₀ r0 := by
      have : r ≤ r0 := min_le_right _ _
      exact Metric.ball_subset_ball this hz
    have hdiff : ‖u z - u z₀‖ < 1 := hr0sub hz0
    have htri : ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (norm_add_le (u z - u z₀) (u z₀))
    have : ‖u z‖ ≤ 1 + ‖u z₀‖ := le_trans htri (by nlinarith [le_of_lt hdiff])
    nlinarith [this]
  have hdiffC :
      DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcontC : ContinuousOn (divisorComplementCanonicalProduct m f z₀) (Metric.closedBall z₀ r) :=
    (hdiffC.continuousOn).mono (by intro z hz; simp)
  have hK : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hcontC).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, hzset, rfl⟩
  rcases hzset with ⟨hzr, hzne⟩
  have hz_in_ε : z ∈ Metric.ball z₀ ε := Metric.ball_subset_ball hr_lt_ε.le hzr
  have hz_ne : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hzne
  have hq :
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
        = divisorComplementCanonicalProduct m f z₀ z * u z :=
    hEq z hz_in_ε hz_ne
  have hCz : ‖divisorComplementCanonicalProduct m f z₀ z‖ ≤ C := by
    have hzK : z ∈ Metric.closedBall z₀ r := Metric.mem_closedBall.2 (le_of_lt hzr)
    exact hC _ ⟨z, hzK, rfl⟩
  have huZ : ‖u z‖ ≤ ‖u z₀‖ + 1 := huBound z hzr
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) hCz
  have hmul : ‖divisorComplementCanonicalProduct m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1) := by
    calc
      ‖divisorComplementCanonicalProduct m f z₀ z * u z‖
          = ‖divisorComplementCanonicalProduct m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1) := by
            exact mul_le_mul hCz huZ (norm_nonneg _) hCnonneg
  simpa [Function.comp, hq] using hmul
theorem divisorComplementCanonicalProduct_ne_zero_at
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z₀ / divisorZeroIndex₀_val p)
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ := fun p => Φ p - 1
  have hΦ_ne : ∀ p, Φ p ≠ 0 := by
    intro p
    by_cases hp : divisorZeroIndex₀_val p = z₀
    · simp [Φ, hp]
    · have hval : divisorZeroIndex₀_val p ≠ z₀ := hp
      have hz : z₀ / divisorZeroIndex₀_val p ≠ (1 : ℂ) := by
        intro h
        by_cases hp0 : divisorZeroIndex₀_val p = 0
        · have : z₀ / divisorZeroIndex₀_val p = (0 : ℂ) := by simp [hp0]
          have h01 := h
          rw [this] at h01
          exact (show False from (by simpa using (show (0 : ℂ) ≠ (1 : ℂ) from by simp) h01))
        · have : z₀ = divisorZeroIndex₀_val p := (div_eq_one_iff_eq hp0).1 h
          exact hval this.symm
      have hE : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
        intro h0
        have : z₀ / divisorZeroIndex₀_val p = (1 : ℂ) :=
          (weierstrassFactor_eq_zero_iff (m := m) (z := z₀ / divisorZeroIndex₀_val p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have hz0_le : ‖z₀‖ ≤ max ‖z₀‖ 1 := le_max_left _ _
  set R : ℝ := max ‖z₀‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin : ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
        2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p := by
    filter_upwards [h_big] with p hp
    have ha_pos : 0 < ‖divisorZeroIndex₀_val p‖ := lt_trans (by nlinarith [hRpos]) hp
    have hz_div : ‖z₀ / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
      have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
      have hmul_le : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
        exact hz0_le
      have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        mul_lt_mul_of_pos_left hinv hRpos
      have hlt : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        lt_of_le_of_lt hmul_le hmul_lt
      have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
        have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
        have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
        rw [this]
        field_simp [hRne]
      have hnorm : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have hzlt : ‖z₀ / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
        calc
          ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
          _ < R * (2 * R)⁻¹ := hlt
          _ = (1 / 2 : ℝ) := hRhalf
      exact le_of_lt hzlt
    have hE :
        ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z₀ / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) hz0_le (m + 1)
      gcongr
    have hp_ne : divisorZeroIndex₀_val p ≠ z₀ := by
      intro h
      have : ‖divisorZeroIndex₀_val p‖ ≤ R := by
        simp [h, R]
      exact (not_lt_of_ge this) (lt_trans (by nlinarith [hRpos]) hp)
    have ha : ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := by
      simp [a, Φ, hp_ne, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) := by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) := by
            gcongr
      _ = u p := by
            simp [u, mul_assoc, mul_comm]
  have hsum_norm : Summable (fun p => ‖a p‖) := by
    refine (Summable.of_norm_bounded_eventually (E := ℝ) (f := fun p => ‖a p‖) (g := u) hu ?_)
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (a p))] using hp
  have htprod_ne :
      (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R := ℂ) (f := a) (hf := fun p => by
      simpa [a, Φ, add_sub_cancel] using hΦ_ne p) hsum_norm
  have : (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) =
      divisorComplementCanonicalProduct m f z₀ z₀ := by
    simp [a, Φ, divisorComplementCanonicalProduct, divisorComplementFactor_def]
  exact by
    intro h0
    exact htprod_ne (by simpa [this] using h0)
end Complex.Hadamard
end
end
section
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem differentiableOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    DifferentiableOn ℂ (fun z : ℂ => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hdiff_prod : DifferentiableOn ℂ (divisorPartialProduct m f s) (Set.univ : Set ℂ) := by
    exact (differentiable_divisorPartialProduct m f s).differentiableOn
  have hdiff_den : DifferentiableOn ℂ (fun z : ℂ => (z - z₀) ^ k) ((Set.univ : Set ℂ) \ {z₀}) := by
    have : Differentiable ℂ (fun z : ℂ => (z - z₀) ^ k) := by
      fun_prop
    exact this.differentiableOn
  by_cases hk : k = 0
  · subst hk
    simpa [pow_zero] using! (hdiff_prod.mono (by intro z hz; exact hz.1))
  · have hne : ∀ z ∈ ((Set.univ : Set ℂ) \ {z₀}), (fun z : ℂ => (z - z₀) ^ k) z ≠ 0 := by
      intro z hz
      have hz' : z ≠ z₀ := by
        simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hz.2
      exact pow_ne_zero _ (sub_ne_zero.mpr hz')
    have hdiff_inv :
        DifferentiableOn ℂ (fun z : ℂ => ((z - z₀) ^ k)⁻¹) ((Set.univ : Set ℂ) \ {z₀}) :=
      hdiff_den.inv hne
    simpa [div_eq_mul_inv] using! (hdiff_prod.mono (by intro z hz; exact hz.1)).mul hdiff_inv
theorem differentiableOn_divisorCanonicalProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [hset]
  have hconv :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) h_sum (z₀ := z₀) (k := k)
  refine hconv.differentiableOn ?_ hopen
  refine Filter.Eventually.of_forall ?_
  intro s
  exact differentiableOn_divisorPartialProduct_div_pow_sub (m := m) (f := f) (z₀ := z₀) (k := k) s
theorem differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, DifferentiableOn ℂ (Function.update
          (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
            (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
                (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
        (Metric.ball z₀ r) := by
  rcases bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall (m := m) (f := f)
      (h_sum := h_sum) (z₀ := z₀) with ⟨r, hrpos, hbdd⟩
  refine ⟨r, hrpos, ?_⟩
  have hnhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hrpos
  have hdiff : DifferentiableOn ℂ (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}) := by
    have hglob :=
      differentiableOn_divisorCanonicalProduct_div_pow_sub
        (m := m) (f := f) h_sum (z₀ := z₀)
        (k := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
    refine hglob.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb : BddAbove (norm ∘ (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
      (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})) := hbdd
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f := fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      (s := Metric.ball z₀ r) (c := z₀) hnhds hdiff hb)
theorem analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : AnalyticAt ℂ (Function.update (fun z : ℂ =>
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
      z₀ := by
  rcases
      differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) h_sum (z₀ := z₀) with ⟨r, hrpos, hdiff⟩
  let g : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  have hcont : ContinuousAt g z₀ :=
    (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
    have hballWithin : Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [hballWithin] with z hz
    exact (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont
theorem exists_analyticAt_divisorCanonicalProduct_quotient
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (fun z : ℂ =>
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ∧
        ∀ z : ℂ, z ≠ z₀ →
          q z =
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  let q : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  set k : ℕ := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  let q0 : ℂ → ℂ := fun z => F z / (z - z₀) ^ k
  rcases exists_analyticAt_divisorCanonicalProduct_quotient
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) with
    ⟨q, hqA, hq_self, hq_ne⟩
  have hdiff_univ : DifferentiableOn ℂ F (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have han : AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have : DifferentiableWithinAt ℂ F (Set.univ : Set ℂ) z := hdiff_univ z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, huA, hu0, hEq⟩
  let g : ℂ → ℂ := fun z => (divisorComplementCanonicalProduct m f z₀ z) * u z
  have hcompDiff : DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcompCont : ContinuousAt (divisorComplementCanonicalProduct m f z₀) z₀ :=
    (hcompDiff z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hgCont : ContinuousAt g z₀ := (hcompCont.mul huA.continuousAt)
  have hg0 : g z₀ ≠ 0 := by
    have hcomp0 : divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 :=
      divisorComplementCanonicalProduct_ne_zero_at (m := m) (f := f) (z₀ := z₀) h_sum
    exact mul_ne_zero hcomp0 hu0
  have hne_mem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    Filter.eventually_of_mem
      (self_mem_nhdsWithin : (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (fun _ hz => hz)
  have hne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [hne_mem] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have ht_q0 : Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have hball : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hε)) (fun _ hz => hz)
    have heq : q0 =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [hball, hne] with z hz hzne
      have hq := hEq z hz hzne
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (hgCont.continuousWithinAt.tendsto.congr' heq.symm)
  have hlim : limUnder (𝓝[≠] z₀) q0 = g z₀ := ht_q0.limUnder_eq
  have hq0 : q z₀ ≠ 0 := by
    have hq_self' : q z₀ = limUnder (𝓝[≠] z₀) q0 := by
      simpa [q0, F, k] using hq_self
    have : q z₀ = g z₀ := hq_self'.trans hlim
    exact this.symm ▸ hg0
  have heq_punct : (fun z : ℂ => F z) =ᶠ[𝓝[≠] z₀] fun z : ℂ => (z - z₀) ^ k • q z := by
    filter_upwards [hne] with z hz
    have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz
    have hmul : (z - z₀) ^ k * q0 z = F z := by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z := by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
    have : F z = (z - z₀) ^ k * q z := by
      calc
        F z = (z - z₀) ^ k * q0 z := hmul.symm
        _ = (z - z₀) ^ k * q z := by simp [hq]
    simpa [smul_eq_mul] using this
  have hcontF : ContinuousAt F z₀ :=
    (hdiff_univ z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hcontq : ContinuousAt q z₀ := hqA.continuousAt
  have h_at_z0 : F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1 : Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)) := hcontF.continuousWithinAt.tendsto
    have hpow :
        Tendsto (fun z : ℂ => (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (fun z : ℂ => (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      hpow.mul (hcontq.continuousWithinAt.tendsto)
    have ht2' : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' heq_punct.symm
    exact tendsto_nhds_unique ht1 ht2'
  have hfac : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z := by
    have hball1 : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by norm_num)
    have hball1' : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      Filter.eventually_of_mem hball1 (fun _ hz => hz)
    filter_upwards [hball1'] with z _hz
    by_cases hz0 : z = z₀
    · subst hz0
      simpa using h_at_z0
    · have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz0)
      have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz0
      have hmul : (z - z₀) ^ k * q0 z = F z := by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z := by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
      have : F z = (z - z₀) ^ k * q z := by
        calc
          F z = (z - z₀) ^ k * q0 z := hmul.symm
          _ = (z - z₀) ^ k * q z := by simp [hq]
      simpa [smul_eq_mul] using this
  have hk' : analyticOrderAt F z₀ = k :=
    (han.analyticOrderAt_eq_natCast (n := k)).2 ⟨q, hqA, hq0, hfac⟩
  have hkNat : analyticOrderNatAt F z₀ = k := by
    simp [analyticOrderNatAt, hk']
  simpa [F, k] using hkNat
end Complex.Hadamard
end
end
section
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, hz1⟩
  have hf_an : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have hz1_not_top : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 hz1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) hz1_not_top
theorem divisorCanonicalProduct_eq_zero_of_exists
    (m : ℕ) (f : ℂ → ℂ) (z : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (h0 : ∃ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      weierstrassFactor m (z / divisorZeroIndex₀_val p) = 0) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z = 0 := by
  have hloc :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (w : ℂ) =>
          weierstrassFactor m (w / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hprod :
      HasProd (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :=
    hloc.hasProd (by simp : z ∈ (Set.univ : Set ℂ))
  have hzero :
      HasProd (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        0 := by
    refine hasProd_zero_of_exists_eq_zero (L := (SummationFilter.unconditional
      (divisorZeroIndex₀ f (Set.univ : Set ℂ)))) ?_
    rcases h0 with ⟨p, hp⟩
    exact ⟨p, hp⟩
  exact (hprod.unique hzero)
theorem divisorCanonicalProduct_eq_zero_at_index
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) (divisorZeroIndex₀_val p) = 0 := by
  refine divisorCanonicalProduct_eq_zero_of_exists (m := m) (f := f)
    (z := divisorZeroIndex₀_val p) h_sum ?_
  refine ⟨p, ?_⟩
  have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
  simp [weierstrassFactor_at_one]
theorem analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hNat :
      analyticOrderNatAt F z₀ = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    simpa [F] using
      (analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀))
  have hdiffOn : DifferentiableOn ℂ F (Set.univ : Set ℂ) := by
    simpa [F] using differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hdiff : Differentiable ℂ F := by
    intro z
    exact (hdiffOn z (by simp)).differentiableAt (by simp)
  have hnotTop : analyticOrderAt F z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hdiff)
      ⟨0, by simp [F, divisorCanonicalProduct_zero]⟩ z₀
  have hcast : (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f := F) (z₀ := z₀) hnotTop
  have hNatCast :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simp [hNat]
  simpa [F, hcast] using hNatCast
theorem divisorCanonicalProduct_ne_zero_of_forall_ne
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z : ℂ} (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hfiber_empty : divisorZeroIndex₀_fiberFinset (f := f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have horder :
      analyticOrderAt F z = (0 : ℕ∞) := by
    have h :=
      analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z)
    simpa [F, hfiber_empty] using h
  have han : AnalyticAt ℂ F z := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    exact (((differentiableOn_divisorCanonicalProduct_univ m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (han.analyticOrderAt_eq_zero).1 horder
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
  logDeriv_divisorCanonicalProduct_one_eq_tsum h_sum hz
    (divisorCanonicalProduct_ne_zero_of_forall_ne 1 f h_sum hz)
end Hadamard
end Complex
end
section
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E : Type*} [NormedAddCommGroup E]
lemma norm_le_abs_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using hz_ball
lemma toClosedBall_eval_eq_of_norm_le_abs {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) hz_ball
lemma mem_toClosedBall_support_of_mem_support_of_norm_le_abs
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (hzD : z ∈ D.support) (hzR : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [Function.mem_support]
  rw [toClosedBall_eval_eq_of_norm_le_abs hzR]
  rwa [Function.mem_support] at hzD
lemma mem_support_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have hnorm : ‖z‖ ≤ |r| := norm_le_abs_of_mem_toClosedBall_support hz
  rw [Function.mem_support] at hz ⊢
  rw [toClosedBall_eval_eq_of_norm_le_abs hnorm] at hz
  exact hz
noncomputable def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (fun z => z ≠ (0 : E))).sum fun z => (D z : ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_eq_circleAverage_sub_const_of_differentiable
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hmero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) hmero hR
end Function.locallyFinsuppWithin
end
end
section
section
namespace Real
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp_one : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have hadd : 1 + exp x ≤ 2 * exp x := by linarith
  have hlog : log (1 + exp x) ≤ log (2 * exp x) :=
    log_le_log (by positivity) hadd
  calc
    log (1 + exp x) ≤ log (2 * exp x) := hlog
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)
end Real
end
end
section
section
namespace Real
variable {α E : Type*} [SeminormedAddCommGroup E]
theorem log_norm_le_log_one_add_norm (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log hpos (by linarith [norm_nonneg w])
variable {F : Type*} [NormedAddCommGroup F]
theorem log_nonneg_mul_inv_norm_of_norm_le {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (one_le_div hzpos).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {z : F} {R : ℝ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hRdiv : (1 : ℝ) ≤ R / ‖z‖ := (one_le_div hzpos).2 hz
  have hle2 : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.log_le_log (by norm_num) hle2
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Real.one_le_rpow (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have hlog :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _) hB (hbound x)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hlog, hX, hlog2_nonneg]
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 ≤ τ) (hxy : x ≤ B * y) : Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ) := by
  refine Real.exp_le_exp.2 ?_
  have hpow : x ^ τ ≤ (B * y) ^ τ := Real.rpow_le_rpow hx hxy hτ
  have hsplit : (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (Real.mul_rpow (x := B) (y := y) (z := τ) hB hy)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans_eq hsplit) hA
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Nat.lt_floor_add_one (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := le_trans hρ (le_of_lt hτ)
  have hfloorτ : Nat.floor τ = m := by
    have hm_le_τ : (m : ℝ) ≤ τ := le_trans (Nat.floor_le hρ) (le_of_lt hτ)
    have hτ_lt_m1 : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hτ_lt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨hm_le_τ, hτ_lt_m1⟩
  exact ⟨τ, hτ, by simpa [m] using hτ_lt, hτ_nonneg, by simpa [m] using hfloorτ⟩
open Metric Complex
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have hz_norm : ‖z‖ = |R| := by
    simpa [mem_sphere, dist_zero_right] using hz
  simpa [hz_norm] using le_trans (log_norm_le_log_one_add_norm (f z)) (hC z)
end Real
end
end
section
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := ne_of_gt hR0
  have hEq :=
    logCounting_divisor_eq_circleAverage_sub_const_of_differentiable (f := f) hf hR
  have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hInt : CircleIntegrable (fun z : ℂ => log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm hf_sphere
  have hbound_circle : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact log_norm_le_of_log_one_add_growth_on_sphere hC hz
  have hCircleAvg_le :
      circleAverage (fun z : ℂ => log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := fun z => log ‖f z‖) hInt hbound_circle
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (fun z : ℂ => log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using hEq
    _ ≤ circleAverage (fun z : ℂ => log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [hCircleAvg_le]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem log_two_mul_massClosedBall₀_le_logCounting {D : locallyFinsupp E ℤ} (hDnonneg : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * massClosedBall₀ D R ≤ logCounting D (2 * R) := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have hDr_fin : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := hDr_fin.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter fun z => z ≠ (0 : E)
  have hS_sub : S ⊆ F := by
    intro z hzS
    have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
    have hzR : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        hz_mem_SR
    have hz_norm_le_R : ‖z‖ ≤ R := by
      have := norm_le_abs_of_mem_toClosedBall_support hzR
      simpa [abs_of_pos hR0] using this
    have hz_norm_le_r : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hzD : z ∈ D.support := mem_support_of_mem_toClosedBall_support hzR
    have : z ∈ Dr.support := by
      simpa [Dr] using
        mem_toClosedBall_support_of_mem_support_of_norm_le_abs (D := D) (r := r) hzD hz_norm_le_r
    exact hDr_fin.mem_toFinset.2 this
  have hlogCounting :
      logCounting D r
        = (F.sum fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have hsupp : Function.support (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [Function.mem_support, h0] at hz
      have : z ∈ Dr.support := by simpa [Function.mem_support] using this
      exact hDr_fin.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) hsupp]
  have hsum_le :
      (log 2) * (S.sum fun z => (D z : ℝ))
        ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have hterm_nonneg : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzF
      have hz_sup : z ∈ Dr.support := hDr_fin.mem_toFinset.1 hzF
      have hDz : 0 ≤ Dr z := by
        have hDz' : 0 ≤ D z := hDnonneg z
        have hDrz : Dr z = D z :=
          toClosedBall_eval_eq_of_norm_le_abs (norm_le_abs_of_mem_toClosedBall_support hz_sup)
        simpa [hDrz] using hDz'
      have hlog : 0 ≤ log (r * ‖z‖⁻¹) := by
        have hzle : ‖z‖ ≤ r := by
          have hnorm := norm_le_abs_of_mem_toClosedBall_support hz_sup
          simpa [abs_of_pos hrpos] using hnorm
        exact log_nonneg_mul_inv_norm_of_norm_le hzle
      exact mul_nonneg (by exact_mod_cast hDz) hlog
    have hsumSF :
        S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (by
        intro z hzF _; exact hterm_nonneg z hzF)
    have hterm_ge : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzS
      have hz0 : z ≠ (0 : E) := (Finset.mem_filter.1 hzS).2
      have hz_norm_le_R : ‖z‖ ≤ R := by
        have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
        have hzRsup : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            hz_mem_SR
        have hnorm := norm_le_abs_of_mem_toClosedBall_support hzRsup
        simpa [abs_of_pos hR0] using hnorm
      have hlog_le : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using log_two_le_log_two_mul_mul_inv_norm_of_norm_le hz0 hz_norm_le_R
      have hDz_nonneg : 0 ≤ D z := hDnonneg z
      have hz_in_ballr : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hrpos] using this
      have hDrz : Dr z = D z := by
        have hz_norm_le : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using hz_in_ballr
        simpa [Dr] using toClosedBall_eval_eq_of_norm_le_abs (D := D) (r := r) (z := z) hz_norm_le
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (by exact_mod_cast hDz_nonneg)
      simpa [hDrz, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum fun z => (D z : ℝ))
          = S.sum (fun z => (log 2) * (D z : ℝ)) := by simp [Finset.mul_sum]
      _ ≤ S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Finset.sum_le_sum fun z hz => hterm_ge z hz
      _ ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := hsumSF
  have hcenter_nonneg : 0 ≤ (D 0 : ℝ) * log r := by
    have hD0 : 0 ≤ D 0 := hDnonneg 0
    have hlogr : 0 ≤ log r := log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hD0) hlogr
  have : (log 2) * (S.sum fun z => (D z : ℝ)) ≤ logCounting D r := by
    rw [hlogCounting]
    nlinarith [hsum_le, hcenter_nonneg]
  simpa [massClosedBall₀, r, S, SR] using this
theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    log_two_mul_massClosedBall₀_le_logCounting
      (D := divisor f (Set.univ : Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have hupp :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h2R0 : 0 < 2 * R := by nlinarith [hR0]
    simpa using logCounting_divisor_le_of_log_growth (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) h2R0
  have hmul :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    hlow.trans hupp
  have hmul' :
      massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact (le_div_iff₀ hlog2pos).2 hmul'
end Function.locallyFinsuppWithin
end
end
section
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
end
section
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le
lemma lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt
lemma dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this
lemma dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)
lemma exists_nat_le_two_pow (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 htend) A)
lemma one_le_dyadicRadius_succ_of_inv_le_two_pow
    {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hpow_nat : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := hk0 (kk + 1) hkk
  have hpow_rpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [hcast] using hpow_nat
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hpow_rpow hr0.le
  simpa [one_div, hr0ne, mul_assoc] using this
lemma one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hRk' : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact mul_nonneg hr0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Real.rpow_add, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [Real.rpow_one]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := abs_of_nonneg hnonneg
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := hmul
  have hbase :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have habs :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [hRk']
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (add_le_add_right h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have hfac :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact habs.trans (le_of_eq hfac)
  have hRnonneg : 0 ≤ (1 + |2 * Rk|) := by linarith [abs_nonneg (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Real.rpow_le_rpow hRnonneg hbase hρ
  have hsplit :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [hr0.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z := ρ))
  have hpow : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Real.rpow_mul]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Real.rpow_mul (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) h2nonneg)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := hsplit
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (fun t => (1 + 4 * r0) ^ ρ * t) hpow
lemma tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have hsum_le :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ha_lower x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (ha_nonneg x)) hinv hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le
lemma inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (Real.mul_rpow hr0 h2k_nonneg (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have hr0' : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [Real.rpow_neg_eq_inv_rpow]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Real.rpow_mul (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              h2nonneg).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Real.rpow_mul (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) h2nonneg
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [hr0']
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']
lemma two_rpow_sub_eq_mul_neg (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Real.rpow_add h2pos]
lemma two_rpow_sub_pow_eq_mul_pow (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [two_rpow_sub_eq_mul_neg, mul_pow]
lemma dyadic_growth_inv_term_eq (C L M r0 ρ τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have hrk_inv :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    inv_dyadicRadius_rpow_eq r0 τ k hr0
  rw [hrk_inv, two_rpow_sub_pow_eq_mul_pow]
  ac_rfl
lemma dyadic_trailing_inv_term_le (C L r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0]
  have hcoeff : C / L ≤ C / L + 1 := by linarith
  have hr0Inv_nonneg : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have hmul :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    mul_le_mul_of_nonneg_right hcoeff hr0Inv_nonneg
  have hqpow_nonneg : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) _
  have := mul_le_mul_of_nonneg_right hmul hqpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hmul : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    mul_le_mul_of_nonneg_left hX hC
  have hnum : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    add_le_add hmul le_rfl
  have hdiv :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    div_le_div_of_nonneg_right hnum hL.le
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have hrk_nonneg : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    mul_nonneg hr0 h2k_nonneg
  have hfactor_nonneg : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (inv_nonneg.2 hrk_nonneg) τ
  have hmul' :=
    mul_le_mul_of_nonneg_right hdiv hfactor_nonneg
  have hdecomp :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have hpre :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (hmul'.trans_eq hdecomp)
  have hA := le_of_eq (dyadic_growth_inv_term_eq C L M r0 ρ τ k hr0)
  have hB := dyadic_trailing_inv_term_le Ctrail L r0 τ k hr0
  exact hpre.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using add_le_add hA hB)
lemma two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl
end Real
end
end
end
section
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.Hadamard
open scoped Real
noncomputable def divisorMassClosedBall₀ (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R
lemma divisorMassClosedBall₀_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    divisorMassClosedBall₀ f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [divisorMassClosedBall₀] using
    (Function.locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
      (f := f) (ρ := ρ) (C := C) hf hC hR)
lemma exists_r0_le_norm_divisorZeroIndex₀_val {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have hzero : ∀ p : divisorZeroIndex₀ f U, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    set z : ℂ := divisorZeroIndex₀_val p
    have hneTop : meromorphicOrderAt f z ≠ ⊤ := by
      have hzAnal : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := z)
      intro htop
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        hzAnal.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using htop)
    have hmon : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have hdiv : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (MeromorphicOn.divisor_apply (f := f) (U := U) (z := z) hmon (by aesop))
    have hDz : MeromorphicOn.divisor f U z ≠ 0 := by
      have hzsup : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [Function.mem_support] using hzsup
    have hposZ : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have hge0 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using hDnonneg z
        simpa [hdiv] using this
      have hne0 : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [hdiv] using hDz
      exact lt_of_le_of_ne hge0 (by simpa [eq_comm] using hne0)
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        WithTop.coe_lt_coe.2 hposZ
      simpa [WithTop.coe_untop₀_of_ne_top hneTop] using this
    have htend0 : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) hpos
    have hcontz : ContinuousAt f z := (hf z).continuousAt
    have htendz : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (hcontz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact tendsto_nhds_unique htendz htend0
  by_cases h0 : f 0 = 0
  · have hD0 : D 0 ≠ 0 := by
      have hmero0 : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have hneTop0 : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have hA0 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := 0)
        intro htop
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h hA0
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using htop)
      have htend0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using hcont0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have hpos0 : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos hmero0).1 htend0
      have hpos0' : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top hneTop0] using hpos0
        simpa using (WithTop.coe_lt_coe.1 this)
      have hdiv0 : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have hmon : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (MeromorphicOn.divisor_apply (f := f) (U := U) (z := (0 : ℂ))
            hmon (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := ne_of_gt hpos0'
        simpa [hdiv0] using this
    have hmem0 : (0 : ℂ) ∈ D.support := by
      simp [Function.mem_support, hD0]
    have hdisc : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete hdisc hmem0 with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have hp : divisorZeroIndex₀_val p ∈ D.support := by
      simp [D, divisorZeroIndex₀_val_mem_divisor_support (f := f) (U := U) p]
    have hnotBall : divisorZeroIndex₀_val p ∉ Metric.ball (0 : ℂ) r0 := by
      intro hball
      have : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨hball, hp⟩
      have : divisorZeroIndex₀_val p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [hr0] at this
      have : divisorZeroIndex₀_val p = 0 := by simp [Set.mem_singleton_iff] at this
      exact (divisorZeroIndex₀_val_ne_zero p) this
    have : r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
      have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
        intro hlt
        exact hnotBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact le_of_not_gt this
    exact this
  · have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := hcont0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hne with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
      intro hlt
      have hzball : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have : f (divisorZeroIndex₀_val p) ≠ 0 := hr0 hzball
      exact this (hzero p)
    exact le_of_not_gt this
open scoped BigOperators
lemma card_ball_le_divisorMassClosedBall₀
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
      ≤ divisorMassClosedBall₀ f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  haveI :
      Fintype {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
    have : Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter fun z : ℂ => z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} → T := fun p =>
    let z0 : ℂ := divisorZeroIndex₀_val p.1
    have hz0_memSR : z0 ∈ SR := by
      have hz0_norm : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [abs_of_pos hR] using this
      have hz0_support : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have hz0_suppD : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.mem_toClosedBall_support_of_mem_support_of_norm_le_abs
          hz0_suppD hz0_norm
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 hz0_support
    have hz0_ne0 : z0 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
    have hz0_memS : z0 ∈ S := Finset.mem_filter.2 ⟨hz0_memSR, hz0_ne0⟩
    ⟨⟨z0, hz0_memS⟩, by
        simpa [z0, divisorZeroIndex₀_val, D] using p.1.1.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hσ := (Sigma.mk.inj_iff).1 hpq
    have hzS : (φ p).1 = (φ q).1 := hσ.1
    have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := by
      simpa [φ] using congrArg Subtype.val hzS
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have hcard_le :
      Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hT_card :
      (Fintype.card T : ℝ) =
        (S.sum fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
    have hNat :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (fun z : S => Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := fun z : S => Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast hNat
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := fun z : ℂ => (Int.toNat (D z) : ℝ)))
  have htoNat_le : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have hDz_nonneg : 0 ≤ D z := by simpa [D] using hDnonneg z
    have hEqZ : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg hDz_nonneg)
    have hEqR : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast hEqZ
    exact le_of_eq hEqR
  calc
    (Nat.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
        = (Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ) := by
          simp [Nat.card_eq_fintype_card]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := hT_card
    _ ≤ S.sum (fun z : ℂ => (D z : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact htoNat_le z hz
    _ = divisorMassClosedBall₀ f R := by
      rfl
lemma card_subtype_le_divisorMassClosedBall₀_of_norm_le
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖divisorZeroIndex₀_val p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ divisorMassClosedBall₀ f R := by
  let Aball : Type :=
    {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R}
  haveI : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have hinj : Function.Injective (fun p : s => (⟨p.1, hs p⟩ : Aball)) := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x : Aball => x.1) hpq
  have hcard_le : Fintype.card s ≤ Fintype.card Aball :=
    Fintype.card_le_of_injective _ hinj
  have hAball : (Nat.card Aball : ℝ) ≤ divisorMassClosedBall₀ f R := by
    simpa [Aball] using card_ball_le_divisorMassClosedBall₀ (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.card Aball : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ divisorMassClosedBall₀ f R := hAball
lemma divisorZeroIndex₀_dyadicShell_upper_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.dyadicShell_upper_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma divisorZeroIndex₀_dyadicShell_lower_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
  exact Real.dyadicShell_lower_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma finite_divisorZeroIndex₀_dyadicShell
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have hsub :
      {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} ⊆
        {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
          ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact divisorZeroIndex₀_dyadicShell_upper_bound hr0pos hr0 hp
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact hfin.subset hsub
lemma tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (hτpos : 0 < τ) (hf : Differentiable ℂ f)
    (hCgrow_pos : 0 < Cgrow)
    (hCgrow : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) (hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
      fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
    let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := mul_pos hr0pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hrk0 : 0 ≤ rk := le_of_lt hrk_pos
  haveI : Finite S := by
    simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
      (f := f) hr0pos hr0 k).to_subtype
  haveI : Fintype S := Fintype.ofFinite S
  have hk_upper : ∀ p : S, ‖divisorZeroIndex₀_val p.1‖ ≤ Rk := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      divisorZeroIndex₀_dyadicShell_upper_bound (f := f) hr0pos hr0 hk'
  have hk_lower : ∀ p : S, rk ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      divisorZeroIndex₀_dyadicShell_lower_bound (f := f) hr0pos hr0 hk'
  have htsum_le :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.tsum_inv_rpow_le_card_mul_of_lower_bound
      (a := fun p : S => ‖divisorZeroIndex₀_val p.1‖)
      hrk_pos hτpos (fun _ => norm_nonneg _) hk_lower
  have hmass_le_growth :
      divisorMassClosedBall₀ f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (divisorMassClosedBall₀_le_of_growth (f := f) (ρ := ρ) (C := Cgrow) hf hCgrow
        (R := Rk) hk_ge_one)
  have hcard_le_mass :
      (Fintype.card S : ℝ) ≤ divisorMassClosedBall₀ f Rk := by
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (by norm_num) hk_ge_one
    exact card_subtype_le_divisorMassClosedBall₀_of_norm_le (f := f) hf hRk_pos hk_upper
  have htsum' :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have hcard_le_growth :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      le_trans hcard_le_mass hmass_le_growth
    exact le_trans htsum_le <|
      mul_le_mul_of_nonneg_right hcard_le_growth (Real.rpow_nonneg (inv_nonneg.2 hrk0) τ)
  have hpow_bound :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := r0) (ρ := ρ) k hr0pos hρ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.dyadic_growth_mass_mul_inv_le_geometric
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      hlog2pos hCgrow_pos.le hr0pos.le hpow_bound
      (by simpa [rk] using htsum')
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  rcases hgrowth with ⟨Cgrow, hCgrow_pos, hCgrow⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  rcases exists_r0_le_norm_divisorZeroIndex₀_val (f := f) hf hnot with ⟨r0, hr0pos, hr0⟩
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0pos
  let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
  let S : ℕ → Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    fun k => {p | kfun p = k}
  have hS : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have hnonneg : 0 ≤ fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have hSk_summable : ∀ k : ℕ, Summable fun p : S k => ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    intro k
    haveI : Finite (S k) := by
      simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
        (f := f) hr0pos hr0 k).to_subtype
    exact Summable.of_finite
  have hshell_summable :
      Summable fun k : ℕ => ∑' p : S k, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hq_lt_one : q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have hqσ_nonneg : 0 ≤ qσ := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hqσ_lt_one : qσ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos hτpos))
    have hgeom_q : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hgeom_qσ : Summable (fun k : ℕ => qσ ^ k) :=
      summable_geometric_of_lt_one hqσ_nonneg hqσ_lt_one
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.exists_nat_le_two_pow (1 / r0) with ⟨k0, hk0⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have hmajor : Summable (fun k : ℕ => A0 * q ^ k + B0 * qσ ^ k) :=
      (hgeom_q.mul_left A0).add (hgeom_qσ.mul_left B0)
    have hshell_summable_shift :
        Summable fun k : ℕ => ∑' p : S (k + k0), ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
      refine hmajor.of_nonneg_of_le
        (fun k => by
          have : ∀ p : S (k + k0), 0 ≤ ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
            intro p; exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k => by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have hRk_ge_one : (1 : ℝ) ≤ Rk := by
            have hkk : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.one_le_dyadicRadius_succ_of_inv_le_two_pow hr0pos hk0 hkk
          have hmain :
              (∑' p : S kk, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
                (f := f) (ρ := ρ) (τ := τ) hρ hτpos hf hCgrow_pos hCgrow hr0pos hr0 kk hRk_ge_one
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.two_geometric_shift_add A B q qσ k k0
          simpa [kk] using (hmain.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 hshell_summable_shift
  have hpart :=
    (summable_partition (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) hnonneg (s := S) hS)
  exact (hpart.2 ⟨hSk_summable, hshell_summable⟩)
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a := ρ))
  have hs :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot hgrowth
  exact hs.congr fun p => by
    have hcast : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [hcast, Real.rpow_natCast]
end Complex.Hadamard
end
end
end
section
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace EntireOfOrderAtMost
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, hfloorτ⟩
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.exists_log_growth hτ hτ_nonneg
  have hsummable :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_growth
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot hgrowthτ
  simpa [hfloorτ] using hsummable
end EntireOfOrderAtMost
class HadamardBound : Prop where
  bound {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem hadamard_factorization_of_order {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := h2Hadamard.bound hρ hnot horder
end
end Complex.Hadamard
end
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_entireOfOrderAtMost_one
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Complex.Hadamard.EntireOfOrderAtMost (1 : Real)
      (symmetricCompletedLFunction chi) := by
  refine ⟨differentiable_symmetricCompletedLFunction hchi, ?_⟩
  intro epsilon hEpsilon
  have hInverseNe : chi⁻¹ ≠ 1 := by
    intro hInverse
    apply hchi
    calc
      chi = (chi⁻¹)⁻¹ := by simp
      _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
      _ = 1 := by simp
  obtain ⟨Cchi, hCchiPos, hRightChi⟩ :=
    symmetricCompletedLFunction_rightHalfPlane_order_bound chi hchi epsilon hEpsilon
  obtain ⟨Cinv, hCinvPos, hRightInv⟩ :=
    symmetricCompletedLFunction_rightHalfPlane_order_bound chi⁻¹ hInverseNe epsilon hEpsilon
  have hContinuous : ContinuousOn (symmetricCompletedLFunction chi)
      (Metric.closedBall (0 : Complex) 4) :=
    (differentiable_symmetricCompletedLFunction hchi).continuous.continuousOn
  obtain ⟨M, hMNonneg, hM⟩ := Complex.exists_norm_bound_on_closedBall hContinuous
  let exponent : Real := 1 + epsilon
  let scale : Real := (3 : Real) ^ exponent
  let C : Real := M + 1 + ‖chi.rootNumber‖ +
    scale * max Cchi Cinv + 1
  have hExponentNonneg : 0 ≤ exponent := by dsimp [exponent]; linarith
  have hScaleNonneg : 0 ≤ scale := by dsimp [scale]; positivity
  have hCPos : 0 < C := by
    dsimp [C]
    have hMaxPos : 0 < max Cchi Cinv := lt_of_lt_of_le hCchiPos (le_max_left _ _)
    positivity
  refine ⟨C, hCPos, ?_⟩
  intro z
  let base : Real := 1 + ‖z‖
  have hBaseOne : 1 ≤ base := by dsimp [base]; linarith [norm_nonneg z]
  have hBaseNonneg : 0 ≤ base := zero_le_one.trans hBaseOne
  have hBasePowerOne : 1 ≤ base ^ exponent :=
    Real.one_le_rpow hBaseOne hExponentNonneg
  by_cases hSmall : ‖z‖ ≤ 4
  · have hBound := hM z hSmall
    have hMLeC : M ≤ C := by
      have hMaxNonneg : 0 ≤ max Cchi Cinv :=
        (le_max_left Cchi Cinv).trans' hCchiPos.le
      have hScaledNonneg : 0 ≤ scale * max Cchi Cinv :=
        mul_nonneg hScaleNonneg hMaxNonneg
      dsimp [C]
      nlinarith [norm_nonneg chi.rootNumber]
    have hCNonneg : 0 ≤ C := hCPos.le
    have hCLePower : C ≤ C * base ^ exponent := by
      have h := mul_le_mul_of_nonneg_left hBasePowerOne hCNonneg
      simpa using h
    exact hBound.trans hMLeC |>.trans hCLePower |>.trans (Real.le_exp_self _)
  · have hLarge : 1 ≤ ‖z‖ := by linarith
    by_cases hRight : (1 : Real) / 2 ≤ z.re
    · have hBound := hRightChi z hRight hLarge
      have hRadius : 2 + ‖z‖ ≤ 3 * base := by
        dsimp [base]
        nlinarith [norm_nonneg z]
      have hScaleBound :
          Real.exp (Cchi * (2 + ‖z‖) ^ exponent) ≤
            Real.exp ((Cchi * (3 : Real) ^ exponent) * base ^ exponent) :=
        Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hCchiPos.le (by norm_num)
          (by positivity) hBaseNonneg hExponentNonneg hRadius
      have hCoeff : Cchi * (3 : Real) ^ exponent ≤ C := by
        have hMax : Cchi ≤ max Cchi Cinv := le_max_left _ _
        have hScaled : scale * Cchi ≤ scale * max Cchi Cinv :=
          mul_le_mul_of_nonneg_left hMax hScaleNonneg
        dsimp [C, scale]
        nlinarith [hScaled, hMNonneg, norm_nonneg chi.rootNumber]
      have hFinalExponent :
          (Cchi * (3 : Real) ^ exponent) * base ^ exponent ≤
            C * base ^ exponent :=
        mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hBaseNonneg _)
      exact hBound.trans hScaleBound |>.trans
        (Real.exp_le_exp.mpr hFinalExponent)
    · have hLeft : z.re < (1 : Real) / 2 := lt_of_not_ge hRight
      let w : Complex := 1 - z
      have hwRe : (1 : Real) / 2 ≤ w.re := by
        dsimp [w]
        linarith
      have hzNormLe : ‖z‖ ≤ ‖w‖ + 1 := by
        have hzIdentity : z = 1 - w := by dsimp [w]; ring
        rw [hzIdentity]
        calc
          ‖1 - w‖ ≤ ‖(1 : Complex)‖ + ‖w‖ := norm_sub_le _ _
          _ = ‖w‖ + 1 := by norm_num; ring
      have hwNorm : 1 ≤ ‖w‖ := by linarith
      have hBoundInv := hRightInv w hwRe hwNorm
      have hwNormUpper : ‖w‖ ≤ 1 + ‖z‖ := by
        dsimp [w]
        calc
          ‖1 - z‖ ≤ ‖(1 : Complex)‖ + ‖z‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ := by norm_num
      have hRadius : 2 + ‖w‖ ≤ 3 * base := by
        dsimp [base]
        nlinarith [norm_nonneg z, hwNormUpper]
      have hScaleBound :
          Real.exp (Cinv * (2 + ‖w‖) ^ exponent) ≤
            Real.exp ((Cinv * (3 : Real) ^ exponent) * base ^ exponent) :=
        Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hCinvPos.le (by norm_num)
          (by positivity) hBaseNonneg hExponentNonneg hRadius
      have hFunctional := symmetricCompletedLFunction_one_sub hPrimitive w
      have hOneSub : 1 - w = z := by dsimp [w]; ring
      rw [hOneSub] at hFunctional
      have hRootExp : ‖chi.rootNumber‖ ≤ Real.exp ‖chi.rootNumber‖ :=
        Real.le_exp_self _
      have hCombined : ‖symmetricCompletedLFunction chi z‖ ≤
          Real.exp (‖chi.rootNumber‖ +
            (Cinv * (3 : Real) ^ exponent) * base ^ exponent) := by
        rw [hFunctional, norm_mul]
        calc
          ‖chi.rootNumber‖ * ‖symmetricCompletedLFunction chi⁻¹ w‖ ≤
              ‖chi.rootNumber‖ *
                Real.exp (Cinv * (2 + ‖w‖) ^ exponent) :=
            mul_le_mul_of_nonneg_left hBoundInv (norm_nonneg _)
          _ ≤ Real.exp ‖chi.rootNumber‖ *
                Real.exp ((Cinv * (3 : Real) ^ exponent) * base ^ exponent) :=
            mul_le_mul hRootExp hScaleBound (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (‖chi.rootNumber‖ +
                (Cinv * (3 : Real) ^ exponent) * base ^ exponent) := by
            rw [Real.exp_add]
      have hCoeff : ‖chi.rootNumber‖ +
          Cinv * (3 : Real) ^ exponent ≤ C := by
        have hMax : Cinv ≤ max Cchi Cinv := le_max_right _ _
        have hScaled : scale * Cinv ≤ scale * max Cchi Cinv :=
          mul_le_mul_of_nonneg_left hMax hScaleNonneg
        dsimp [C, scale]
        nlinarith [hScaled, hMNonneg]
      have hRootToPower : ‖chi.rootNumber‖ ≤
          ‖chi.rootNumber‖ * base ^ exponent := by
        have h := mul_le_mul_of_nonneg_left hBasePowerOne (norm_nonneg chi.rootNumber)
        simpa using h
      have hExponentBound : ‖chi.rootNumber‖ +
            (Cinv * (3 : Real) ^ exponent) * base ^ exponent ≤
          C * base ^ exponent := by
        calc
          ‖chi.rootNumber‖ +
              (Cinv * (3 : Real) ^ exponent) * base ^ exponent ≤
            ‖chi.rootNumber‖ * base ^ exponent +
              (Cinv * (3 : Real) ^ exponent) * base ^ exponent :=
            add_le_add hRootToPower (le_refl _)
          _ = (‖chi.rootNumber‖ + Cinv * (3 : Real) ^ exponent) *
              base ^ exponent := by ring
          _ ≤ C * base ^ exponent :=
            mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hBaseNonneg _)
      exact hCombined.trans (Real.exp_le_exp.mpr hExponentBound)
end BombieriVinogradov.SiegelWalfisz
end
section
open Set
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_two_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) :
    symmetricCompletedLFunction chi 2 ≠ 0 := by
  have hNNeOne : N ≠ 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hGammaNe : chi.gammaFactor 2 ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hCompleted : chi.completedLFunction 2 =
      chi.LFunction 2 * chi.gammaFactor 2 := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor 2 (.inr hNNeOne))).symm
  have hLFunction : chi.LFunction 2 ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) (by norm_num)
  rw [symmetricCompletedLFunction, hCompleted]
  apply mul_ne_zero
  · have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
    simpa using hNCast
  · exact mul_ne_zero hLFunction hGammaNe
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamard_factorization
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    exists P : Polynomial Complex,
      P.degree ≤ 1 ∧ forall z : Complex,
        symmetricCompletedLFunction chi z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt (symmetricCompletedLFunction chi) 0) *
            Complex.Hadamard.divisorCanonicalProduct 1
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z := by
  obtain ⟨P, hDegree, hFactorization⟩ :=
    Complex.Hadamard.hadamard_factorization_of_order
      (f := symmetricCompletedLFunction chi) (ρ := (1 : Real))
      (by norm_num) ⟨2, symmetricCompletedLFunction_two_ne_zero hchi⟩
      (symmetricCompletedLFunction_entireOfOrderAtMost_one hchi hPrimitive)
  have hFloor : Nat.floor (1 : Real) = 1 := by norm_num
  rw [hFloor] at hDegree hFactorization
  exact ⟨P, hDegree, hFactorization⟩
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov
theorem primitive_gaussSum_stdAddChar_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    gaussSum chi ZMod.stdAddChar ≠ 0 := by
  intro hGauss
  have hFourierZero : ZMod.dft (fun x : ZMod N => chi x) = 0 := by
    funext k
    rw [hPrimitive.fourierTransform_eq_inv_mul_gaussSum, hGauss, mul_zero]
    rfl
  have hDouble := ZMod.dft_dft (fun x : ZMod N => chi x)
  rw [hFourierZero] at hDouble
  have hAt := congrFun hDouble (-1 : ZMod N)
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hZero : (N : Complex) = 0 := by
    simpa using hAt.symm
  exact hNCast hZero
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem primitive_rootNumber_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    chi.rootNumber ≠ 0 := by
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNCpow : (N : Complex) ^ (1 / 2 : Complex) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  rw [DirichletCharacter.rootNumber]
  exact div_ne_zero
    (div_ne_zero (primitive_gaussSum_stdAddChar_ne_zero hPrimitive)
      (pow_ne_zero _ Complex.I_ne_zero))
    hNCpow
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_one_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) :
    symmetricCompletedLFunction chi 1 ≠ 0 := by
  have hNNeOne : N ≠ 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hGammaNe : chi.gammaFactor 1 ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hCompleted : chi.completedLFunction 1 =
      chi.LFunction 1 * chi.gammaFactor 1 := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor 1 (.inr hNNeOne))).symm
  have hLFunction : chi.LFunction 1 ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) (by norm_num)
  rw [symmetricCompletedLFunction, hCompleted]
  apply mul_ne_zero
  · have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  · exact mul_ne_zero hLFunction hGammaNe
theorem symmetricCompletedLFunction_zero_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    symmetricCompletedLFunction chi 0 ≠ 0 := by
  have hInverseNe : chi⁻¹ ≠ 1 := by
    intro hInverse
    apply hchi
    calc
      chi = (chi⁻¹)⁻¹ := by simp
      _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
      _ = 1 := by simp
  have hFunctional :
      symmetricCompletedLFunction chi 0 =
        chi.rootNumber * symmetricCompletedLFunction chi⁻¹ 1 := by
    simpa using symmetricCompletedLFunction_one_sub hPrimitive (1 : Complex)
  rw [hFunctional]
  exact mul_ne_zero (BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive)
    (symmetricCompletedLFunction_one_ne_zero hInverseNe)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_symmetricCompletedLFunction_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    analyticOrderNatAt (symmetricCompletedLFunction chi) 0 = 0 := by
  rw [analyticOrderNatAt,
    analyticOrderAt_eq_zero.mpr (.inr
      (symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive))]
  rfl
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamard_factorization_no_monomial
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    exists P : Polynomial Complex,
      P.degree ≤ 1 ∧ forall z : Complex,
        symmetricCompletedLFunction chi z =
          Complex.exp (Polynomial.eval z P) *
            Complex.Hadamard.divisorCanonicalProduct 1
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z := by
  obtain ⟨P, hDegree, hFactorization⟩ :=
    symmetricCompletedLFunction_hadamard_factorization hchi hPrimitive
  refine ⟨P, hDegree, ?_⟩
  intro z
  simpa [analyticOrderNatAt_symmetricCompletedLFunction_zero hchi hPrimitive,
    mul_assoc] using hFactorization z
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable
      (fun p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) =>
        ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : Nat)) := by
  simpa using
    (Complex.Hadamard.EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀
      (ρ := (1 : Real))
      (symmetricCompletedLFunction_entireOfOrderAtMost_one hchi hPrimitive)
      (by norm_num)
      (Exists.intro 2 (symmetricCompletedLFunction_two_ne_zero hchi)))
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_apply_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    symmetricCompletedLFunction chi
        (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 := by
  have hProductAtIndex :=
    Complex.Hadamard.divisorCanonicalProduct_eq_zero_at_index
      1 (symmetricCompletedLFunction chi)
      (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
        hchi hPrimitive) p
  choose P _hDegree hFactorization using
    symmetricCompletedLFunction_hadamard_factorization_no_monomial hchi hPrimitive
  have hValue :=
    hFactorization (Complex.Hadamard.divisorZeroIndex₀_val p)
  rw [hProductAtIndex, mul_zero] at hValue
  exact hValue
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_ne_zero_of_one_le_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) {s : Complex} (hs : 1 <= s.re) :
    symmetricCompletedLFunction chi s ≠ 0 := by
  have hsPos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hPower : (N : Complex) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  have hLFunction : chi.LFunction s ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) hs
  have hGamma : chi.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hsPos
  rw [symmetricCompletedLFunction,
    DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
      chi hsPos]
  exact mul_ne_zero hPower (mul_ne_zero hLFunction hGamma)
theorem symmetricCompletedLFunction_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    symmetricCompletedLFunction chi (1 - (starRingEnd Complex) s) =
      chi.rootNumber *
        (starRingEnd Complex) (symmetricCompletedLFunction chi s) := by
  rw [symmetricCompletedLFunction_one_sub hPrimitive]
  rw [symmetricCompletedLFunction_inv_eq_conj_conj hchi]
  simp only [Complex.conj_conj]
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    (Complex.Hadamard.divisorZeroIndex₀_val p).re ∈ Set.Ioo 0 1 := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hZero : symmetricCompletedLFunction chi rho = 0 :=
    symmetricCompletedLFunction_divisorZeroIndex₀_apply_eq_zero
      hchi hPrimitive p
  have hUpper : rho.re < 1 := by
    by_contra hNot
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi (le_of_not_gt hNot) hZero
  have hLower : 0 < rho.re := by
    by_contra hNot
    have hReflectedRe : 1 <= (1 - (starRingEnd Complex) rho).re := by
      have hConjRe : ((starRingEnd Complex) rho).re = rho.re := by simp
      rw [Complex.sub_re, hConjRe]
      norm_num
      linarith
    have hReflectedZero :
        symmetricCompletedLFunction chi (1 - (starRingEnd Complex) rho) = 0 := by
      rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive, hZero,
        map_zero, mul_zero]
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi hReflectedRe hReflectedZero
  exact Set.mem_Ioo.mpr (And.intro hLower hUpper)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
def symmetricCompletedZeroValue
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (p : SymmetricCompletedZeroIndex chi) : Complex :=
  p.1.1
theorem symmetricCompletedZeroValue_apply_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (p : SymmetricCompletedZeroIndex chi) :
    symmetricCompletedLFunction chi (symmetricCompletedZeroValue p) = 0 := by
  have hEntire := differentiable_symmetricCompletedLFunction hchi
  by_contra hValue
  have hAnalytic : AnalyticAt Complex (symmetricCompletedLFunction chi)
      (symmetricCompletedZeroValue p) :=
    Differentiable.analyticAt hEntire _
  have hOrderZero :
      analyticOrderAt (symmetricCompletedLFunction chi)
          (symmetricCompletedZeroValue p) = 0 :=
    (hAnalytic.analyticOrderAt_eq_zero).2 hValue
  have hAnalyticOn :
      AnalyticOnNhd Complex (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) :=
    hEntire.differentiableOn.analyticOnNhd isOpen_univ
  have hMeromorphic :
      MeromorphicOn (symmetricCompletedLFunction chi) (Set.univ : Set Complex) :=
    hAnalyticOn.meromorphicOn
  have hDivisor :=
    hMeromorphic.divisor_apply (Set.mem_univ (symmetricCompletedZeroValue p))
  rw [hAnalytic.meromorphicOrderAt_eq, hOrderZero] at hDivisor
  simp at hDivisor
  have hEmpty : Fin 0 := by
    have hp := p.1.2
    change Fin (Int.toNat
      (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) (symmetricCompletedZeroValue p))) at hp
    rw [hDivisor] at hp
    simpa using hp
  exact Fin.elim0 hEmpty
theorem symmetricCompletedZeroValue_re_mem_Ioo
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    Set.Ioo 0 1 (symmetricCompletedZeroValue p).re := by
  let rho : Complex := symmetricCompletedZeroValue p
  have hZero : symmetricCompletedLFunction chi rho = 0 :=
    symmetricCompletedZeroValue_apply_eq_zero hchi p
  have hUpper : rho.re < 1 := by
    by_contra hNot
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi (le_of_not_gt hNot) hZero
  have hLower : 0 < rho.re := by
    by_contra hNot
    have hReflectedRe : 1 <=
        (1 - (starRingEnd Complex) rho).re := by
      have hConjRe : ((starRingEnd Complex) rho).re = rho.re := by
        simp
      rw [Complex.sub_re, hConjRe]
      norm_num
      linarith
    have hReflectedZero :
        symmetricCompletedLFunction chi
            (1 - (starRingEnd Complex) rho) = 0 := by
      rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive,
        hZero, map_zero, mul_zero]
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi hReflectedRe hReflectedZero
  exact Set.mem_Ioo.mpr (And.intro hLower hUpper)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
def zeroHeightWindow
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (T : Real) : Set (SymmetricCompletedZeroIndex chi) :=
  {p | abs (T - (symmetricCompletedZeroValue p).im) < 1}
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem one_div_vertical_gap_sq_le_zeroKernel_re
    {T : Real} {rho : Complex}
    (hrhoLower : 0 < rho.re) (hrhoUpper : rho.re < 1) :
    1 / (4 * (1 + (T - rho.im) ^ 2)) <=
      (1 / (((2 : Real) : Complex) +
        (T : Complex) * Complex.I - rho)).re := by
  have haOne : 1 <= 2 - rho.re := by
    linarith
  have haTwo : 2 - rho.re <= 2 := by
    linarith
  have haPos : 0 < 2 - rho.re := lt_of_lt_of_le (by norm_num) haOne
  have hDenPos :
      0 < (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 := by
    nlinarith [sq_nonneg (T - rho.im)]
  have hDenNonneg :
      0 <= (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 := hDenPos.le
  have hDenUpper :
      (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 <=
        4 * (1 + (T - rho.im) ^ 2) := by
    have hASq : (2 - rho.re) ^ 2 <= 4 := by
      nlinarith [mul_nonneg haPos.le (sub_nonneg.mpr haTwo)]
    nlinarith [sq_nonneg (T - rho.im)]
  have hOneDiv :
      (1 / (((2 : Real) : Complex) +
        (T : Complex) * Complex.I - rho) : Complex) =
        Inv.inv (((2 : Real) : Complex) +
          (T : Complex) * Complex.I - rho) := by
    rw [one_div]
  rw [hOneDiv, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.add_im, zero_add]
  calc
    1 / (4 * (1 + (T - rho.im) ^ 2)) <=
        1 / ((2 - rho.re) * (2 - rho.re) +
          (T - rho.im) * (T - rho.im)) :=
      one_div_le_one_div_of_le (by simpa [pow_two] using hDenPos)
        (by simpa [pow_two] using hDenUpper)
    _ <= (2 - rho.re) /
        ((2 - rho.re) * (2 - rho.re) +
          (T - rho.im) * (T - rho.im)) :=
      div_le_div_of_nonneg_right haOne
        (by simpa [pow_two] using hDenNonneg)
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {z : Complex}
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    Summable
      (fun p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) =>
        1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
  Complex.Hadamard.summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq hchi hPrimitive) hz
theorem logDeriv_symmetricCompletedLFunction_divisorCanonicalProduct_one_eq_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {z : Complex}
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    logDeriv
        (Complex.Hadamard.divisorCanonicalProduct 1
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex)) z =
      ∑' p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
        (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
  Complex.Hadamard.logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne
    (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq hchi hPrimitive) hz
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_nonneg
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    0 <= (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hRe : 0 < rho.re :=
    (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
      hchi hPrimitive p).1
  have hNormSq : 0 < Complex.normSq rho :=
    Complex.normSq_pos.mpr p.property
  rw [one_div, Complex.inv_re]
  exact div_nonneg hRe.le hNormSq.le
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_le_norm_inv_sq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re <=
      ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : Nat) := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hRe : rho.re < 1 :=
    (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
      hchi hPrimitive p).2
  have hNormSq : 0 < Complex.normSq rho :=
    Complex.normSq_pos.mpr p.property
  rw [one_div, Complex.inv_re]
  calc
    rho.re / Complex.normSq rho <= 1 / Complex.normSq rho :=
      (div_le_div_iff_of_pos_right hNormSq).2 hRe.le
    _ = ‖rho‖⁻¹ ^ (2 : Nat) := by
      rw [Complex.normSq_eq_norm_sq]
      simp [one_div]
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) :=
  Summable.of_nonneg_of_le
    (symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_nonneg
      hchi hPrimitive)
    (symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_le_norm_inv_sq
      hchi hPrimitive)
    (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
      hchi hPrimitive)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem zeroKernel_re_nonneg {s rho : ℂ}
    (hs : 1 < s.re) (hrho : rho.re ≤ 1) :
    0 ≤ ((s - rho)⁻¹).re := by
  rw [Complex.inv_re, Complex.sub_re]
  exact div_nonneg (sub_nonneg.mpr (hrho.trans hs.le))
    (Complex.normSq_nonneg (s - rho))
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_zeroKernel_re_nonneg
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 1 < s.re) (p : SymmetricCompletedZeroIndex chi) :
    0 ≤ (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re := by
  rw [one_div]
  exact zeroKernel_re_nonneg hs
    (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
      hchi hPrimitive p).2.le
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_symmetricCompletedLFunction_zeroKernel_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 1 < s.re) :
    Summable
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re) := by
  have hAway : forall p : SymmetricCompletedZeroIndex chi,
      s ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
    intro p hEqual
    have hUpper :=
      (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
        hchi hPrimitive p).2
    rw [← hEqual] at hUpper
    linarith
  have hCombined :=
    summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
      hchi hPrimitive hAway
  have hCombinedRe :
      Summable
        (fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) := by
    have hMapped := Complex.reCLM.summable hCombined
    exact hMapped.congr (fun p => by rfl)
  have hReciprocalRe :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
      hchi hPrimitive
  have hDifference := hCombinedRe.sub hReciprocalRe
  exact hDifference.congr (fun p => by
    simp)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_zero_vertical_weight
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) := by
  let s : Complex := ((2 : Real) : Complex) +
    (T : Complex) * Complex.I
  have hsRight : 1 < s.re := by
    dsimp [s]
    simp [Complex.mul_re]
  have hKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) := by
    simpa [symmetricCompletedZeroValue] using
      summable_symmetricCompletedLFunction_zeroKernel_re
        hchi hPrimitive hsRight
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= 1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hWeightPointwise : forall p : SymmetricCompletedZeroIndex chi,
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) <=
        4 * (1 / (s - symmetricCompletedZeroValue p)).re := by
    intro p
    have hStrip : Set.Ioo 0 1 (symmetricCompletedZeroValue p).re :=
      symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
    have hKernel :=
      BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
        (T := T) hStrip.1 hStrip.2
    rw [show s = ((2 : Real) : Complex) +
        (T : Complex) * Complex.I by rfl]
    calc
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) =
        4 * (1 / (4 *
          (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2))) := by
          field_simp
      _ <= 4 * (1 /
          (((2 : Real) : Complex) + (T : Complex) * Complex.I -
            symmetricCompletedZeroValue p)).re :=
        mul_le_mul_of_nonneg_left hKernel (by norm_num)
  exact Summable.of_nonneg_of_le hWeightNonneg hWeightPointwise
    (hKernelSummable.mul_left 4)
end
end BombieriVinogradov.SiegelWalfisz
end
section
open ArithmeticFunction hiding log
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_logDeriv_LFunction_eq_twist_vonMangoldt {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -deriv chi.LFunction s / chi.LFunction s = LSeries ((fun n : ℕ => chi (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  rw [chi.deriv_LFunction_eq_deriv_LSeries hs,
    chi.LFunction_eq_LSeries hs]
  exact (chi.LSeries_twist_vonMangoldt_eq hs).symm
end BombieriVinogradov.SiegelWalfisz
end
section
open ArithmeticFunction hiding log
open Complex
open scoped ComplexOrder
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_neg_logDeriv_LFunction_le_zeta_re
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 1 < s.re) :
    norm (-deriv chi.LFunction s / chi.LFunction s) <=
      norm (-deriv riemannZeta (s.re : Complex) /
        riemannZeta (s.re : Complex)) := by
  let twisted : Nat -> Complex :=
    fun n => chi n * (vonMangoldt n : Complex)
  let untwisted : Nat -> Complex :=
    fun n => (vonMangoldt n : Complex)
  have hsReal : 1 < ((s.re : Real) : Complex).re := by simpa
  have hZetaIdentity :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsReal
  rw [neg_logDeriv_LFunction_eq_twist_vonMangoldt chi hs,
    hZetaIdentity.symm]
  change norm (LSeries twisted s) <=
    norm (LSeries untwisted (s.re : Complex))
  have hCharacterSeries :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs
  change LSeriesSummable twisted s at hCharacterSeries
  have hZeta := ArithmeticFunction.LSeriesSummable_vonMangoldt hsReal
  change LSeriesSummable untwisted (s.re : Complex) at hZeta
  have hZetaNonneg : forall n : Nat,
      0 <= LSeries.term untwisted (s.re : Complex) n := by
    intro n
    apply LSeries.term_nonneg
    simp only [untwisted]
    norm_cast
    exact ArithmeticFunction.vonMangoldt_nonneg
  have hCoefficient : forall n : Nat,
      norm (twisted n) <= norm (untwisted n) := by
    intro n
    simp only [twisted, untwisted, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (n : ZMod N))
  have hTerm : forall n : Nat,
      norm (LSeries.term twisted s n) <=
        norm (LSeries.term untwisted (s.re : Complex) n) := by
    intro n
    calc
      norm (LSeries.term twisted s n) <=
          norm (LSeries.term untwisted s n) :=
        LSeries.norm_term_le s (hCoefficient n)
      _ = norm (LSeries.term untwisted (s.re : Complex) n) := by
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        simp
  have hZetaNorm :
      tsum (fun n : Nat =>
        norm (LSeries.term untwisted (s.re : Complex) n)) =
        norm (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)) := by
    have hPointwise : forall n : Nat,
        norm (LSeries.term untwisted (s.re : Complex) n) =
          (LSeries.term untwisted (s.re : Complex) n).re := by
      intro n
      exact (Complex.re_eq_norm.mpr (hZetaNonneg n)).symm
    calc
      tsum (fun n : Nat =>
          norm (LSeries.term untwisted (s.re : Complex) n)) =
          tsum (fun n : Nat =>
            (LSeries.term untwisted (s.re : Complex) n).re) :=
        tsum_congr hPointwise
      _ = (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)).re :=
        (Complex.re_tsum hZeta).symm
      _ = norm (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)) := by
        apply Complex.re_eq_norm.mpr
        apply tsum_nonneg
        exact hZetaNonneg
  unfold LSeries
  calc
    norm (tsum (fun n : Nat => LSeries.term twisted s n)) <=
        tsum (fun n : Nat => norm (LSeries.term twisted s n)) :=
      norm_tsum_le_tsum_norm hCharacterSeries.norm
    _ <= tsum (fun n : Nat =>
        norm (LSeries.term untwisted (s.re : Complex) n)) :=
      hCharacterSeries.norm.tsum_le_tsum hTerm hZeta.norm
    _ = norm (tsum (fun n : Nat =>
        LSeries.term untwisted (s.re : Complex) n)) := hZetaNorm
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Polynomial
theorem logDeriv_exp_eval (P : ℂ[X]) (z : ℂ) :
    logDeriv (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z =
      Polynomial.eval z P.derivative := by
  have hderiv :
      deriv (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z =
        Complex.exp (Polynomial.eval z P) * Polynomial.eval z P.derivative := by
    simpa [Function.comp_def, mul_comm] using
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).deriv
  rw [logDeriv_apply, hderiv]
  field_simp [Complex.exp_ne_zero (Polynomial.eval z P)]
theorem degree_derivative_le_zero_of_degree_le_one {P : Polynomial ℂ}
    (hP : P.degree ≤ 1) :
    P.derivative.degree ≤ 0 := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_derivative]
  have hmpos : 0 < m := by exact_mod_cast hm
  have hlt : (1 : WithBot ℕ) < (m + 1 : ℕ) := by
    norm_cast
    exact Nat.succ_lt_succ hmpos
  have hcoeff := (Polynomial.degree_le_iff_coeff_zero P 1).mp hP (m + 1) hlt
  simp [hcoeff]
theorem eval_derivative_eq_eval_derivative_zero_of_degree_le_one {P : Polynomial ℂ}
    (hP : P.degree ≤ 1) (z : ℂ) :
    Polynomial.eval z P.derivative = Polynomial.eval 0 P.derivative := by
  have hder :
      P.derivative.degree ≤ 0 :=
    degree_derivative_le_zero_of_degree_le_one hP
  rw [Polynomial.eq_C_of_degree_le_zero hder]
  simp
end Polynomial
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_polynomial_derivative_add_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {P : Polynomial Complex} {z : Complex}
    (hfac : forall w : Complex,
      symmetricCompletedLFunction chi w =
        Complex.exp (Polynomial.eval w P) *
          Complex.Hadamard.divisorCanonicalProduct 1
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex) w)
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    logDeriv (symmetricCompletedLFunction chi) z =
      Polynomial.eval z P.derivative +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
  let G : Complex -> Complex :=
    Complex.Hadamard.divisorCanonicalProduct 1
      (symmetricCompletedLFunction chi) (Set.univ : Set Complex)
  have hfun : symmetricCompletedLFunction chi =
      fun w : Complex => Complex.exp (Polynomial.eval w P) * G w := by
    funext w
    simpa [G] using hfac w
  have hdiffExp : DifferentiableAt Complex
      (fun w : Complex => Complex.exp (Polynomial.eval w P)) z :=
    ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z
      (P.hasDerivAt z)).differentiableAt
  have hprodNe :
      Complex.Hadamard.divisorCanonicalProduct 1
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z ≠ 0 :=
    Complex.Hadamard.divisorCanonicalProduct_ne_zero_of_forall_ne
      1 (symmetricCompletedLFunction chi)
      (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
        hchi hPrimitive) hz
  calc
    logDeriv (symmetricCompletedLFunction chi) z =
        logDeriv
          (fun w : Complex => Complex.exp (Polynomial.eval w P) * G w) z := by
      rw [hfun]
    _ = logDeriv (fun w : Complex => Complex.exp (Polynomial.eval w P)) z +
        logDeriv G z := by
      exact logDeriv_mul z (Complex.exp_ne_zero _)
        (by simpa [G] using hprodNe) hdiffExp
        (by
          simpa [G] using
            Complex.Hadamard.differentiableAt_divisorCanonicalProduct_univ
              1 (symmetricCompletedLFunction chi)
              (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
                hchi hPrimitive) z)
    _ = Polynomial.eval z P.derivative +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
      rw [Polynomial.logDeriv_exp_eval]
      rw [show logDeriv G z =
          ∑' p : Complex.Hadamard.divisorZeroIndex₀
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
            (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
              1 / Complex.Hadamard.divisorZeroIndex₀_val p) from
        by
          simpa [G] using
            logDeriv_symmetricCompletedLFunction_divisorCanonicalProduct_one_eq_tsum
              hchi hPrimitive hz]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
def IsCompletedLFunctionHadamardConstant
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (B : Complex) : Prop :=
  exists P : Polynomial Complex,
    P.degree <= 1 ∧
      (forall z : Complex,
        symmetricCompletedLFunction chi z =
          Complex.exp (Polynomial.eval z P) *
            Complex.Hadamard.divisorCanonicalProduct 1
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z) ∧
      B = Polynomial.eval 0 P.derivative
theorem symmetricCompletedLFunction_hadamard_polynomial_derivative_eval_eq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {P Q : Polynomial Complex} {z : Complex}
    (hPfac : forall w : Complex,
      symmetricCompletedLFunction chi w =
        Complex.exp (Polynomial.eval w P) *
          Complex.Hadamard.divisorCanonicalProduct 1
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex) w)
    (hQfac : forall w : Complex,
      symmetricCompletedLFunction chi w =
        Complex.exp (Polynomial.eval w Q) *
          Complex.Hadamard.divisorCanonicalProduct 1
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex) w)
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    Polynomial.eval z P.derivative = Polynomial.eval z Q.derivative := by
  let S : Complex :=
    ∑' p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
        1 / Complex.Hadamard.divisorZeroIndex₀_val p)
  have hP :=
    logDeriv_symmetricCompletedLFunction_eq_polynomial_derivative_add_tsum
      hchi hPrimitive hPfac hz
  have hQ :=
    logDeriv_symmetricCompletedLFunction_eq_polynomial_derivative_add_tsum
      hchi hPrimitive hQfac hz
  have hsum : Polynomial.eval z P.derivative + S =
      Polynomial.eval z Q.derivative + S := by
    rw [← hP, ← hQ]
  exact add_right_cancel hsum
theorem symmetricCompletedLFunction_hadamard_polynomial_derivative_eval_zero_eq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {P Q : Polynomial Complex}
    (hPfac : forall w : Complex,
      symmetricCompletedLFunction chi w =
        Complex.exp (Polynomial.eval w P) *
          Complex.Hadamard.divisorCanonicalProduct 1
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex) w)
    (hQfac : forall w : Complex,
      symmetricCompletedLFunction chi w =
        Complex.exp (Polynomial.eval w Q) *
          Complex.Hadamard.divisorCanonicalProduct 1
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex) w) :
    Polynomial.eval 0 P.derivative = Polynomial.eval 0 Q.derivative := by
  apply symmetricCompletedLFunction_hadamard_polynomial_derivative_eval_eq
    hchi hPrimitive hPfac hQfac
  intro p
  exact (Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p).symm
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem existsUnique_symmetricCompletedLFunction_hadamardConstant
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    ∃! B : Complex, IsCompletedLFunctionHadamardConstant chi B := by
  choose P hDegree hFactorization using
    symmetricCompletedLFunction_hadamard_factorization_no_monomial hchi hPrimitive
  refine ExistsUnique.intro (Polynomial.eval 0 P.derivative) ?_ ?_
  · exact Exists.intro P
      (And.intro hDegree (And.intro hFactorization rfl))
  · intro B hB
    choose Q _hQDegree hQFactorization hBEq using hB
    rw [hBEq]
    exact
      (symmetricCompletedLFunction_hadamard_polynomial_derivative_eval_zero_eq
        hchi hPrimitive hFactorization hQFactorization).symm
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_Gammaℝ_eq_digamma
    {s : Complex} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  let power : Complex -> Complex := fun z => (Real.pi : Complex) ^ (-z / 2)
  let gamma : Complex -> Complex := fun z => Complex.Gamma (z / 2)
  have hPowerNe : power s ≠ 0 := by
    simp [power, Real.pi_ne_zero]
  have hPowerDifferentiable : DifferentiableAt Complex power s := by
    exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  have hHalfRe : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hs (by norm_num)
  have hGammaNe : gamma s ≠ 0 := by
    exact Complex.Gamma_ne_zero_of_re_pos hHalfRe
  have hGammaBaseDifferentiable :
      DifferentiableAt Complex Complex.Gamma (s / 2) := by
    apply Complex.differentiableAt_Gamma (s / 2)
    intro m hPole
    have hNonpositive : (s / 2).re ≤ 0 := by
      rw [hPole]
      simp
    linarith
  have hGammaDifferentiable : DifferentiableAt Complex gamma s :=
    hGammaBaseDifferentiable.comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
  have hProduct : Complex.Gammaℝ = fun z => power z * gamma z := by
    funext z
    exact Complex.Gammaℝ_def z
  have hSplit :
      logDeriv Complex.Gammaℝ s = logDeriv power s + logDeriv gamma s := by
    rw [hProduct]
    exact logDeriv_mul s hPowerNe hGammaNe
      hPowerDifferentiable hGammaDifferentiable
  have hPower :
      logDeriv power s = -(Real.log Real.pi : Complex) / 2 := by
    rw [logDeriv_apply,
      Complex.deriv_const_cpow
        (f := fun z : Complex => -z / 2) (by fun_prop)]
    simp [power, Real.pi_ne_zero, Complex.ofReal_log Real.pi_pos.le]
    ring
  have hGamma :
      logDeriv gamma s = (1 / 2 : Complex) * Complex.digamma (s / 2) := by
    have hComp :=
      logDeriv_comp
        (f := Complex.Gamma) (g := fun z : Complex => z / 2) (x := s)
        hGammaBaseDifferentiable
        ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    change logDeriv (Complex.Gamma ∘ fun z : Complex => z / 2) s = _
    rw [hComp, ← Complex.digamma_def]
    simp
    ring
  rw [hSplit, hPower, hGamma]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_gammaFactor_of_even
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) {s : Complex} (hs : 0 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  have hFunction : chi.gammaFactor = Complex.Gammaℝ := by
    funext z
    exact hEven.gammaFactor_def z
  rw [hFunction]
  exact logDeriv_Gammaℝ_eq_digamma hs
theorem logDeriv_gammaFactor_of_odd
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) {s : Complex} (hs : 0 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + 1) / 2) := by
  have hShiftPositive : 0 < (s + 1).re := by
    simp
    linarith
  have hFunction : chi.gammaFactor =
      Complex.Gammaℝ ∘ fun z : Complex => z + 1 := by
    funext z
    exact hOdd.gammaFactor_def z
  rw [hFunction]
  have hComp :=
    logDeriv_comp
      (f := Complex.Gammaℝ) (g := fun z : Complex => z + 1) (x := s)
      (Complex.differentiableAt_Gammaℝ_of_re_pos hShiftPositive)
      ((differentiable_id.add_const (1 : Complex)).differentiableAt)
  rw [hComp, logDeriv_Gammaℝ_eq_digamma hShiftPositive]
  simp
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_logDeriv_gammaFactor_le_log_of_formula
    {N : Nat} {chi : DirichletCharacter Complex N} {s z : Complex}
    {D : Real} (hDPos : 0 < D)
    (hFormula :
      logDeriv chi.gammaFactor s =
        -(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma z)
    (hDigamma :
      ‖Complex.digamma z‖ ≤ D * Real.log (|s.im| + 2)) :
    0 < Real.log Real.pi / Real.log 2 + D ∧
      ‖logDeriv chi.gammaFactor s‖ ≤
        (Real.log Real.pi / Real.log 2 + D) *
          Real.log (|s.im| + 2) := by
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply And.intro
  · positivity
  · have hLogTwoLe : Real.log 2 ≤ Real.log (|s.im| + 2) := by
      apply Real.log_le_log (by norm_num)
      linarith [abs_nonneg s.im]
    have hPiAbsorb :
        Real.log Real.pi ≤
          (Real.log Real.pi / Real.log 2) * Real.log (|s.im| + 2) := by
      calc
        Real.log Real.pi =
            (Real.log Real.pi / Real.log 2) * Real.log 2 := by
          field_simp
        _ ≤ (Real.log Real.pi / Real.log 2) *
            Real.log (|s.im| + 2) := by
          exact mul_le_mul_of_nonneg_left hLogTwoLe
            (div_nonneg hLogPi.le hLogTwo.le)
    have hPiTerm :
        ‖-(Real.log Real.pi : Complex) / 2‖ ≤ Real.log Real.pi := by
      simp [abs_of_pos hLogPi]
      linarith
    have hHalfTerm :
        ‖(1 / 2 : Complex) * Complex.digamma z‖ ≤
          ‖Complex.digamma z‖ := by
      rw [norm_mul]
      norm_num
      nlinarith [norm_nonneg (Complex.digamma z)]
    rw [hFormula]
    calc
      ‖-(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma z‖ ≤
          ‖-(Real.log Real.pi : Complex) / 2‖ +
            ‖(1 / 2 : Complex) * Complex.digamma z‖ :=
        norm_add_le _ _
      _ ≤ Real.log Real.pi + ‖Complex.digamma z‖ :=
        add_le_add hPiTerm hHalfTerm
      _ ≤ Real.log Real.pi + D * Real.log (|s.im| + 2) :=
        add_le_add le_rfl hDigamma
      _ ≤ (Real.log Real.pi / Real.log 2) *
          Real.log (|s.im| + 2) + D * Real.log (|s.im| + 2) :=
        add_le_add hPiAbsorb le_rfl
      _ = (Real.log Real.pi / Real.log 2 + D) *
          Real.log (|s.im| + 2) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem log_abs_im_div_two_add_two_le (s : Complex) :
    Real.log (|(s / 2).im| + 2) ≤ Real.log (|s.im| + 2) := by
  apply Real.log_le_log
  · positivity
  · rw [Complex.div_ofNat_im, abs_div]
    norm_num
theorem log_abs_im_add_one_div_two_add_two_le (s : Complex) :
    Real.log (|((s + 1) / 2).im| + 2) ≤ Real.log (|s.im| + 2) := by
  have hIm : ((s + 1) / 2).im = (s / 2).im := by
    simp
  rw [hIm]
  exact log_abs_im_div_two_add_two_le s
end BombieriVinogradov.SiegelWalfisz
end
section
section
open Filter Topology Finset Nat
namespace Complex
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl
lemma sum_inv_natCast_add_one_real (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ = ((harmonic n : ℚ) : ℝ) := by
  rw [harmonic]
  push_cast
  rfl
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf
lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hinv : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hnorm_zm
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by
        rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + N := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + N)⁻¹ with hu_def
  have h0 : Tendsto u atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdiff : ∀ i : ℕ, u i - u (i + 1) = (((i : ℝ) + N) * ((i : ℝ) + 1 + N))⁻¹ := by
    intro i
    simp only [hu_def]
    have h1 : ((i : ℝ) + N) ≠ 0 := (hpos i).ne'
    have h2 : ((i : ℝ) + 1 + N) ≠ 0 := by
      have := hpos i
      intro h
      linarith
    push_cast
    rw [inv_sub_inv h1 h2]
    have e1 : (i : ℝ) + 1 + N - ((i : ℝ) + N) = 1 := by ring
    rw [e1, one_div]
  have hsumu : Summable (fun i : ℕ => u i - u (i + 1)) := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) ?_ ?_
      summable_one_div_natCast_add_one_sq
    · intro i
      rw [hdiff i]
      positivity
    · intro i
      rw [hdiff i, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have htel := hasSum_sub_succ_of_tendsto_zero h0 hsumu
  have hu0 : u 0 = (N : ℝ)⁻¹ := by
    simp only [hu_def]
    norm_num
  have hsumL : Summable (fun i : ℕ => 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq
  have hcomp : ∀ i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ u i - u (i + 1) := by
    intro i
    rw [hdiff i, ← one_div]
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (0 : ℝ) < ((i : ℝ) + N) * ((i : ℝ) + 1 + N) := by
      have := hpos i
      nlinarith
    push_cast
    apply one_div_le_one_div_of_le h4
    nlinarith
  calc ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, (u i - u (i + 1)) := hsumL.tsum_le_tsum hcomp htel.summable
    _ = u 0 := htel.tsum_eq
    _ = (N : ℝ)⁻¹ := hu0
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rw [e]
    exact h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re :=
    ⟨⌈-z.re⌉₊ + 1, by have := Nat.le_ceil (-z.re); push_cast; linarith⟩
  induction N generalizing z with
  | zero =>
    apply hasSum_digamma_of_re_pos
    simpa using hN
  | succ N ih =>
    by_cases hcase : -(N : ℝ) < z.re
    · exact ih hz hcase
    ·
      have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
        intro n hcon
        apply hz (n + 1)
        push_cast
        linear_combination hcon
      have hre1 : -(N : ℝ) < (z + 1).re := by
        rw [add_re, one_re]
        push_cast at hN
        linarith
      have hih := ih hz1 hre1
      rw [digamma_apply_add_one z hz] at hih
      have hzm : ∀ n : ℕ, z + (n : ℂ) ≠ 0 := fun n hcon => hz n (by linear_combination hcon)
      have hnorm_lb : ∀ n : ℕ, (n : ℝ) - ‖z‖ ≤ ‖z + n‖ := by
        intro n
        have h := norm_sub_norm_le (n : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, norm_natCast] at h
        rw [show z + (n : ℂ) = (n : ℂ) + z from add_comm _ _]
        exact h
      have ha0 : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        apply Filter.Tendsto.inv_tendsto_atTop
        apply tendsto_atTop_mono hnorm_lb
        have h := tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop
        exact h.congr fun n => by ring
      have hts : Summable (fun n : ℕ => (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) := by
        apply Summable.of_norm_bounded_eventually_nat
          (g := fun n : ℕ => 4 * (1 / ((n : ℝ) + 1) ^ 2))
          (summable_one_div_natCast_add_one_sq.mul_left _)
        filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖ + 1⌉₊] with n hn
        have hnR : 2 * ‖z‖ + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
        have hb1 : ((n : ℝ) + 1) / 2 ≤ ‖z + n‖ := le_trans (by linarith) (hnorm_lb n)
        have hb2 : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
          refine le_trans ?_ (hnorm_lb (n + 1))
          push_cast
          linarith
        have hid : (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹
            = ((z + n) * (z + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
          have h1 := hzm n
          have h2 := hzm (n + 1)
          field_simp
          push_cast
          ring
        rw [hid, norm_inv, norm_mul,
          show (4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)
            = ((((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2))⁻¹ by field_simp; ring]
        gcongr
      have htel := hasSum_sub_succ_of_tendsto_zero ha0 hts
      simp only [Nat.cast_zero, add_zero] at htel
      have hfin := hih.sub htel
      have e2 : (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - (z + 1 + n)⁻¹)
            - ((z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹))
          = fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ := by
        funext n
        push_cast
        ring
      rw [e2] at hfin
      convert! hfin using 1
      ring
set_option maxHeartbeats 1200000 in
theorem exists_norm_digamma_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  set c : ℝ := min a 1 with hc_def
  have hc : 0 < c := lt_min ha one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |Real.eulerMascheroniConstant| + 2 / c + (|b| + 2) / c with hD_def
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D / Real.log 2 + 2 / c, ?_, fun z hza hzb => ?_⟩
  · have h1 : 0 ≤ D / Real.log 2 := div_nonneg hD0 hlog2.le
    have h2 : 0 < 2 / c := by positivity
    linarith
  have hre : 0 < z.re := lt_of_lt_of_le ha hza
  have hzc : c ≤ z.re := le_trans (min_le_left _ _) hza
  have hb0 : 0 < b := lt_of_lt_of_le hre hzb
  have hpoles : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hre
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsum : HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) := by
    have h := hasSum_digamma hpoles
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rwa [e] at h
  set N : ℕ := ⌈|z.im|⌉₊ + 1 with hN_def
  have him0 : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNim : |z.im| ≤ (N : ℝ) := by
    rw [hN_def]
    push_cast
    have := Nat.le_ceil |z.im|
    linarith
  have hNle : (N : ℝ) ≤ |z.im| + 2 := by
    rw [hN_def]
    push_cast
    have := Nat.ceil_lt_add_one him0
    linarith
  set L : ℝ := Real.log (|z.im| + 2) with hL_def
  have hL2 : Real.log 2 ≤ L := by
    rw [hL_def]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hmaj : Summable (fun m : ℕ => (‖z‖ + 1) / (c * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((‖z‖ + 1) / c)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hnormsum : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) n) hmaj
  have hhead : ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
      ≤ 2 / c + 2 / c * L := by
    calc ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
        ≤ ∑ n ∈ Finset.range N, 2 / (c * ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun n _ => norm_inv_add_one_sub_inv_le' hc hc1 hzc n
      _ = 2 / c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [← div_div, div_eq_mul_inv]
      _ = 2 / c * ((harmonic N : ℚ) : ℝ) := by rw [sum_inv_natCast_add_one_real]
      _ ≤ 2 / c * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
      _ ≤ 2 / c * (1 + L) := by
          have h3 : Real.log N ≤ L := by
            rw [hL_def]
            exact Real.log_le_log hNpos hNle
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / c + 2 / c * L := by ring
  have hshift_norm : Summable (fun i : ℕ => ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖) :=
    (summable_nat_add_iff N).mpr hnormsum
  have hshift_maj : Summable (fun i : ℕ => (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_nat_add_iff N).mpr hmaj
  have htail : ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
      ≤ (b + 2) / c := by
    have hz_norm : ‖z‖ ≤ b + |z.im| := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      have h2 : |z.re| = z.re := abs_of_pos hre
      linarith
    have hN_key : ‖z‖ + 1 ≤ (b + 2) * (N : ℝ) := by
      have h1 : b * 1 ≤ b * (N : ℝ) := mul_le_mul_of_nonneg_left hN1R hb0.le
      have h2 : (b + 2) * (N : ℝ) = b * N + 2 * N := by ring
      rw [h2]
      linarith
    calc ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
        ≤ ∑' i : ℕ, ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖ :=
          norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' i : ℕ, (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
          hshift_norm.tsum_le_tsum
            (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) (i + N)) hshift_maj
      _ = (‖z‖ + 1) / c * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 := by
          rw [← tsum_mul_left]
          exact tsum_congr fun i => by rw [mul_one_div, div_div]
      _ ≤ (‖z‖ + 1) / c * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN1)
            (by positivity)
      _ = ((‖z‖ + 1) * (N : ℝ)⁻¹) / c := by ring
      _ ≤ (b + 2) / c := by
          have h2 : (‖z‖ + 1) * (N : ℝ)⁻¹ ≤ b + 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hNpos]
            linarith
          gcongr
  have hsplit : (∑ n ∈ Finset.range N, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      + ∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) :=
    hsum.summable.sum_add_tsum_nat_add N
  have h5 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)‖
      ≤ (2 / c + 2 / c * L) + (b + 2) / c := by
    rw [← hsplit]
    refine le_trans (norm_add_le _ _) ?_
    exact _root_.add_le_add (le_trans (norm_sum_le _ _) hhead) htail
  have hdig_eq : digamma z = (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      - (Real.eulerMascheroniConstant : ℂ) := by
    rw [hsum.tsum_eq]
    ring
  have h7 : ‖digamma z‖
      ≤ |Real.eulerMascheroniConstant| + ((2 / c + 2 / c * L) + (b + 2) / c) := by
    rw [hdig_eq]
    refine le_trans (norm_sub_le _ _) ?_
    have h8 : ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| := by
      rw [norm_real, Real.norm_eq_abs]
    rw [h8]
    linarith [h5]
  have habs : D ≤ D / Real.log 2 * L := by
    calc D = D / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ D / Real.log 2 * L :=
          mul_le_mul_of_nonneg_left hL2 (div_nonneg hD0 hlog2.le)
  have hb_abs : (b + 2) / c ≤ (|b| + 2) / c := by
    gcongr
    exact le_abs_self b
  have hexpand : (D / Real.log 2 + 2 / c) * L = D / Real.log 2 * L + 2 / c * L := by ring
  rw [hexpand]
  linarith [h7, habs, hb_abs]
end Complex
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_even :
    exists C : Real, 0 < C ∧
      forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Even chi ->
          forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
            ‖logDeriv chi.gammaFactor s‖ ≤
              C * Real.log (|s.im| + 2) := by
  obtain ⟨D, hDPos, hD⟩ :=
    Complex.exists_norm_digamma_le_log
      (a := (1 : Real) / 2) (b := 1) (by norm_num)
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hEven s hsLower hsUpper
  have hPositive : 0 < s.re := lt_trans zero_lt_one hsLower
  have hArgumentLower : (1 : Real) / 2 ≤ (s / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hArgumentUpper : (s / 2).re ≤ 1 := by
    rw [Complex.div_ofNat_re]
    linarith
  have hDigamma := hD (s / 2) hArgumentLower hArgumentUpper
  have hDigammaLog :
      ‖Complex.digamma (s / 2)‖ ≤
        D * Real.log (|s.im| + 2) :=
    hDigamma.trans
      (mul_le_mul_of_nonneg_left
        (log_abs_im_div_two_add_two_le s) hDPos.le)
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_even hEven hPositive) hDigammaLog
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_odd :
    exists C : Real, 0 < C ∧
      forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Odd chi ->
          forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
            ‖logDeriv chi.gammaFactor s‖ ≤
              C * Real.log (|s.im| + 2) := by
  obtain ⟨D, hDPos, hD⟩ :=
    Complex.exists_norm_digamma_le_log
      (a := 1) (b := (3 : Real) / 2) (by norm_num)
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hOdd s hsLower hsUpper
  have hPositive : 0 < s.re := lt_trans zero_lt_one hsLower
  have hArgumentLower : 1 ≤ ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hArgumentUpper : ((s + 1) / 2).re ≤ (3 : Real) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hDigamma := hD ((s + 1) / 2) hArgumentLower hArgumentUpper
  have hDigammaLog :
      ‖Complex.digamma ((s + 1) / 2)‖ ≤
        D * Real.log (|s.im| + 2) :=
    hDigamma.trans
      (mul_le_mul_of_nonneg_left
        (log_abs_im_add_one_div_two_add_two_le s) hDPos.le)
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_odd hOdd hPositive) hDigammaLog
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log :
    exists C : Real, 0 < C ∧
      forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        1 < s.re -> s.re ≤ 2 ->
          ‖logDeriv chi.gammaFactor s‖ ≤
            C * Real.log (|s.im| + 2) := by
  obtain ⟨Ceven, hCevenPos, hCeven⟩ :=
    exists_norm_logDeriv_gammaFactor_le_log_of_even
  obtain ⟨Codd, hCoddPos, hCodd⟩ :=
    exists_norm_logDeriv_gammaFactor_le_log_of_odd
  refine Exists.intro (Ceven + Codd) (And.intro (add_pos hCevenPos hCoddPos) ?_)
  intro N chi s hsLower hsUpper
  have hLogNonneg : 0 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  rcases chi.even_or_odd with hEven | hOdd
  · calc
      ‖logDeriv chi.gammaFactor s‖ ≤
          Ceven * Real.log (|s.im| + 2) :=
        hCeven hEven hsLower hsUpper
      _ ≤ (Ceven + Codd) * Real.log (|s.im| + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hCoddPos.le) hLogNonneg
  · calc
      ‖logDeriv chi.gammaFactor s‖ ≤
          Codd * Real.log (|s.im| + 2) :=
        hCodd hOdd hsLower hsUpper
      _ ≤ (Ceven + Codd) * Real.log (|s.im| + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCevenPos.le) hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : Complex.Hadamard.divisorZeroIndex₀
      (symmetricCompletedLFunction chi) (Set.univ : Set Complex)) :
    (1 : Complex) ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
  intro hOne
  have hProductAtIndex :=
    Complex.Hadamard.divisorCanonicalProduct_eq_zero_at_index
      1 (symmetricCompletedLFunction chi)
      (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
        hchi hPrimitive) p
  rw [← hOne] at hProductAtIndex
  choose P _hDegree hFactorization using
    symmetricCompletedLFunction_hadamard_factorization_no_monomial hchi hPrimitive
  have hFunctionOne := hFactorization 1
  rw [hProductAtIndex, mul_zero] at hFunctionOne
  exact symmetricCompletedLFunction_one_ne_zero hchi hFunctionOne
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {B : Complex}
    (hB : IsCompletedLFunctionHadamardConstant chi B)
    {z : Complex}
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    logDeriv (symmetricCompletedLFunction chi) z =
      B +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
  choose P hDegree hFactorization hBEq using hB
  calc
    logDeriv (symmetricCompletedLFunction chi) z =
        Polynomial.eval z P.derivative +
          ∑' p : Complex.Hadamard.divisorZeroIndex₀
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
            (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
              1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
      logDeriv_symmetricCompletedLFunction_eq_polynomial_derivative_add_tsum
        hchi hPrimitive hFactorization hz
    _ = B +
        ∑' p : Complex.Hadamard.divisorZeroIndex₀
            (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
          (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
      rw [Polynomial.eval_derivative_eq_eval_derivative_zero_of_degree_le_one
        hDegree z, ← hBEq]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_one_sub
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    logDeriv (symmetricCompletedLFunction chi) (1 - s) =
      -logDeriv (symmetricCompletedLFunction chi⁻¹) s := by
  have hFunction :
      (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) =
        fun w : Complex =>
          chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w := by
    funext w
    exact symmetricCompletedLFunction_one_sub hPrimitive w
  have hLeft :
      logDeriv (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        -logDeriv (symmetricCompletedLFunction chi) (1 - s) := by
    have hComp := logDeriv_comp
      (f := symmetricCompletedLFunction chi)
      (g := fun w : Complex => 1 - w)
      (x := s)
      ((differentiable_symmetricCompletedLFunction hchi).differentiableAt)
      (by fun_prop)
    simpa [Function.comp_def] using hComp
  have hRight :
      logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        logDeriv (symmetricCompletedLFunction chi⁻¹) s :=
    logDeriv_const_mul s chi.rootNumber
      (BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive)
  have hLogDerivEquality :
      logDeriv (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s :=
    congrArg (fun f : Complex -> Complex => logDeriv f s) hFunction
  calc
    logDeriv (symmetricCompletedLFunction chi) (1 - s) =
        -logDeriv
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s := by
      rw [hLeft]
      ring
    _ = -logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s := by
      rw [hLogDerivEquality]
    _ = -logDeriv (symmetricCompletedLFunction chi⁻¹) s := by
      rw [hRight]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_zero_eq_hadamardConstant
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {B : Complex} (hB : IsCompletedLFunctionHadamardConstant chi B) :
    logDeriv (symmetricCompletedLFunction chi) 0 = B := by
  have hFormula :=
    logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
      hchi hPrimitive hB
      (z := (0 : Complex))
      (fun p => (Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p).symm)
  have hTermsZero :
      (fun p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) =>
        1 / ((0 : Complex) - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) = 0 := by
    funext p
    simp
  have hZeroSum :
      (∑' p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
        (1 / ((0 : Complex) - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p)) = 0 := by
    rw [hTermsZero]
    exact tsum_zero
  rw [hZeroSum, add_zero] at hFormula
  exact hFormula
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamardConstant_add_inv_eq_neg_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {Bchi Binv : Complex}
    (hBchi : IsCompletedLFunctionHadamardConstant chi Bchi)
    (hBinv : IsCompletedLFunctionHadamardConstant chi⁻¹ Binv) :
    Bchi + Binv =
      -∑' p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
        (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hPrimitiveInv : DirichletCharacter.IsPrimitive chi⁻¹ :=
    BombieriVinogradov.DirichletCharacter.IsPrimitive.inv hPrimitive
  let S : Complex :=
    ∑' p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) +
        1 / Complex.Hadamard.divisorZeroIndex₀_val p)
  have hAtOne : logDeriv (symmetricCompletedLFunction chi) 1 = Bchi + S := by
    simpa [S] using
      (logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
        hchi hPrimitive hBchi
        (z := (1 : Complex))
        (symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
          hchi hPrimitive))
  have hAtZeroInv :
      logDeriv (symmetricCompletedLFunction chi⁻¹) 0 = Binv :=
    logDeriv_symmetricCompletedLFunction_zero_eq_hadamardConstant
      hInverseNe hPrimitiveInv hBinv
  have hReflection :
      logDeriv (symmetricCompletedLFunction chi) 1 =
        -logDeriv (symmetricCompletedLFunction chi⁻¹) 0 := by
    simpa using
      (logDeriv_symmetricCompletedLFunction_one_sub
        hchi hPrimitive (0 : Complex))
  have hMain : Bchi + S = -Binv := by
    calc
      Bchi + S = logDeriv (symmetricCompletedLFunction chi) 1 := hAtOne.symm
      _ = -logDeriv (symmetricCompletedLFunction chi⁻¹) 0 := hReflection
      _ = -Binv := by rw [hAtZeroInv]
  change Bchi + Binv = -S
  linear_combination hMain
end
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_hadamardConstant_inv_eq_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {Bchi Binv : Complex}
    (hBchi : IsCompletedLFunctionHadamardConstant chi Bchi)
    (hBinv : IsCompletedLFunctionHadamardConstant chi⁻¹ Binv) :
    Binv = conj Bchi := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hPrimitiveInv : DirichletCharacter.IsPrimitive chi⁻¹ :=
    BombieriVinogradov.DirichletCharacter.IsPrimitive.inv hPrimitive
  have hBchiValue :
      logDeriv (symmetricCompletedLFunction chi) 0 = Bchi :=
    logDeriv_symmetricCompletedLFunction_zero_eq_hadamardConstant
      hchi hPrimitive hBchi
  have hBinvValue :
      logDeriv (symmetricCompletedLFunction chi⁻¹) 0 = Binv :=
    logDeriv_symmetricCompletedLFunction_zero_eq_hadamardConstant
      hInverseNe hPrimitiveInv hBinv
  calc
    Binv = logDeriv (symmetricCompletedLFunction chi⁻¹) 0 := hBinvValue.symm
    _ = conj (logDeriv (symmetricCompletedLFunction chi) (conj 0)) :=
      logDeriv_symmetricCompletedLFunction_inv_eq_conj_conj hchi 0
    _ = conj (logDeriv (symmetricCompletedLFunction chi) 0) := by norm_num
    _ = conj Bchi := by rw [hBchiValue]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.ComplexAnalysis
private theorem hasDerivAt_doubleConjugate
    {f : Complex -> Complex} {f' z : Complex}
    (hf : HasDerivAt f f' ((starRingEnd Complex) z)) :
    HasDerivAt
      (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w)))
      ((starRingEnd Complex) f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hConjTendsto : Filter.Tendsto (starRingEnd Complex)
      (nhdsWithin z {z}ᶜ)
      (nhdsWithin ((starRingEnd Complex) z) {(starRingEnd Complex) z}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro hEqual
      apply hw
      have := congrArg (starRingEnd Complex) hEqual
      simpa [Complex.conj_conj] using this
  have hComposition :=
    (Complex.continuous_conj.tendsto f').comp (hf.comp hConjTendsto)
  refine Filter.Tendsto.congr (fun u => ?_) hComposition
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub,
    Complex.conj_conj]
theorem AnalyticAt.conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    AnalyticAt Complex
      (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have hConj : Filter.Tendsto (starRingEnd Complex)
      (nhds z) (nhds ((starRingEnd Complex) z)) :=
    Complex.continuous_conj.tendsto z
  filter_upwards [hConj.eventually hf] with w hw
  exact (hasDerivAt_doubleConjugate hw.hasDerivAt).differentiableAt
theorem AnalyticAt.analyticOrderAt_conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    analyticOrderAt
        (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z =
      analyticOrderAt f ((starRingEnd Complex) z) := by
  have hConjugateAnalytic :=
    BombieriVinogradov.ComplexAnalysis.AnalyticAt.conj_conj hf
  have hConj : Filter.Tendsto (starRingEnd Complex)
      (nhds z) (nhds ((starRingEnd Complex) z)) :=
    Complex.continuous_conj.tendsto z
  cases hOrder : analyticOrderAt f ((starRingEnd Complex) z) with
  | top =>
      rw [analyticOrderAt_eq_top] at hOrder ⊢
      filter_upwards [hConj.eventually hOrder] with w hw
      rw [hw, map_zero]
  | coe n =>
      rw [hf.analyticOrderAt_eq_natCast] at hOrder
      choose g hg hgZero hFactorization using hOrder
      rw [hConjugateAnalytic.analyticOrderAt_eq_natCast]
      refine Exists.intro
        (fun w : Complex => (starRingEnd Complex) (g ((starRingEnd Complex) w))) ?_
      refine And.intro
        (BombieriVinogradov.ComplexAnalysis.AnalyticAt.conj_conj hg)
        (And.intro ?_ ?_)
      · intro hZero
        apply hgZero
        have := congrArg (starRingEnd Complex) hZero
        simpa [Complex.conj_conj] using this
      · filter_upwards [hConj.eventually hFactorization] with w hw
        rw [hw]
        simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]
theorem AnalyticAt.analyticOrderNatAt_conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    analyticOrderNatAt
        (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z =
      analyticOrderNatAt f ((starRingEnd Complex) z) := by
  simpa [analyticOrderNatAt] using congrArg ENat.toNat
    (BombieriVinogradov.ComplexAnalysis.AnalyticAt.analyticOrderAt_conj_conj hf)
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_symmetricCompletedLFunction_inv_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (rho : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹)
        ((starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi) rho := by
  have hAnalytic :
      AnalyticAt Complex (symmetricCompletedLFunction chi) rho :=
    (differentiable_symmetricCompletedLFunction hchi).analyticAt rho
  have hOrder :=
    BombieriVinogradov.ComplexAnalysis.AnalyticAt.analyticOrderNatAt_conj_conj
        (f := symmetricCompletedLFunction chi)
        (z := (starRingEnd Complex) rho)
        (by simpa [Complex.conj_conj] using hAnalytic)
  have hFunctions :
      (fun w : Complex =>
        (starRingEnd Complex)
          (symmetricCompletedLFunction chi ((starRingEnd Complex) w))) =
        symmetricCompletedLFunction chi⁻¹ := by
    funext w
    exact (symmetricCompletedLFunction_inv_eq_conj_conj hchi w).symm
  rw [hFunctions, Complex.conj_conj] at hOrder
  exact hOrder
theorem analyticOrderNatAt_symmetricCompletedLFunction_one_sub
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) =
      analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s := by
  let reflect : Complex -> Complex := fun w => 1 - w
  have hReflectAnalytic : AnalyticAt Complex reflect s := by
    fun_prop
  have hReflectDeriv : deriv reflect s ≠ 0 := by
    simp [reflect]
  have hCompositionOrder :=
    analyticOrderAt_comp_of_deriv_ne_zero
      (f := symmetricCompletedLFunction chi) (g := reflect) (z₀ := s)
      hReflectAnalytic hReflectDeriv
  have hCompositionOrderNat :
      analyticOrderNatAt
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) := by
    simpa [analyticOrderNatAt, reflect, Function.comp_def] using
      congrArg ENat.toNat hCompositionOrder
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hInverseAnalytic :
      AnalyticAt Complex (symmetricCompletedLFunction chi⁻¹) s :=
    (differentiable_symmetricCompletedLFunction hInverseNe).analyticAt s
  have hRootNe := BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive
  have hRootOrder :
      analyticOrderAt (fun _w : Complex => chi.rootNumber) s = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.mpr hRootNe
  have hProductOrder :
      analyticOrderAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        analyticOrderAt (symmetricCompletedLFunction chi⁻¹) s := by
    change analyticOrderAt
        ((fun _w : Complex => chi.rootNumber) *
          symmetricCompletedLFunction chi⁻¹) s = _
    rw [analyticOrderAt_mul analyticAt_const hInverseAnalytic, hRootOrder, zero_add]
  have hProductOrderNat :
      analyticOrderNatAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s := by
    simpa [analyticOrderNatAt] using congrArg ENat.toNat hProductOrder
  have hFunctions :
      (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) =
        fun w : Complex =>
          chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w := by
    funext w
    exact symmetricCompletedLFunction_one_sub hPrimitive w
  calc
    analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) =
        analyticOrderNatAt
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s :=
      hCompositionOrderNat.symm
    _ = analyticOrderNatAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s := by
      rw [hFunctions]
    _ = analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s :=
      hProductOrderNat
theorem analyticOrderNatAt_symmetricCompletedLFunction_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (rho : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi)
        (1 - (starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi) rho := by
  calc
    analyticOrderNatAt (symmetricCompletedLFunction chi)
        (1 - (starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹)
        ((starRingEnd Complex) rho) :=
      analyticOrderNatAt_symmetricCompletedLFunction_one_sub
        hchi hPrimitive ((starRingEnd Complex) rho)
    _ = analyticOrderNatAt (symmetricCompletedLFunction chi) rho :=
      analyticOrderNatAt_symmetricCompletedLFunction_inv_conj hchi rho
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_divisorMultiplicity_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (rho : Complex) :
    Int.toNat
        (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
          (Set.univ : Set Complex) (1 - (starRingEnd Complex) rho)) =
      Int.toNat
        (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
          (Set.univ : Set Complex) rho) := by
  rw [Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      (differentiable_symmetricCompletedLFunction hchi),
    Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      (differentiable_symmetricCompletedLFunction hchi)]
  simp only [Int.toNat_natCast]
  exact analyticOrderNatAt_symmetricCompletedLFunction_one_sub_conj
    hchi hPrimitive rho
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
noncomputable def symmetricCompletedZeroReflection
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    SymmetricCompletedZeroIndex chi -> SymmetricCompletedZeroIndex chi :=
  fun p =>
    let rho := Complex.Hadamard.divisorZeroIndex₀_val p
    have hCount :
        Int.toNat
            (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
              (Set.univ : Set Complex) (1 - (starRingEnd Complex) rho)) =
          Int.toNat
            (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
              (Set.univ : Set Complex) rho) :=
      symmetricCompletedLFunction_divisorMultiplicity_one_sub_conj
        hchi hPrimitive rho
    have hOne : (1 : Complex) ≠ rho :=
      symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
        hchi hPrimitive p
    have hNonzero : 1 - (starRingEnd Complex) rho ≠ 0 := by
      intro hZero
      have hReflected := congrArg (starRingEnd Complex) hZero
      have hOneEq : (1 : Complex) = rho := by
        have : (1 : Complex) - rho = 0 := by
          simpa only [map_sub, map_one, map_zero, Complex.conj_conj] using hReflected
        exact sub_eq_zero.mp this
      exact hOne hOneEq
    Subtype.mk
      (Sigma.mk (1 - (starRingEnd Complex) rho)
        (Fin.cast hCount.symm p.1.2))
      hNonzero
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
@[simp]
theorem symmetricCompletedZeroReflection_val
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    Complex.Hadamard.divisorZeroIndex₀_val
        (symmetricCompletedZeroReflection hchi hPrimitive p) =
      1 - (starRingEnd Complex)
        (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  rfl
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedZeroReflection_involutive
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Function.Involutive (symmetricCompletedZeroReflection hchi hPrimitive) := by
  intro p
  have hVal :
      Complex.Hadamard.divisorZeroIndex₀_val
          (symmetricCompletedZeroReflection hchi hPrimitive
            (symmetricCompletedZeroReflection hchi hPrimitive p)) =
        Complex.Hadamard.divisorZeroIndex₀_val p := by
    rw [symmetricCompletedZeroReflection_val,
      symmetricCompletedZeroReflection_val]
    simp only [map_sub, map_one, Complex.conj_conj]
    ring
  have hBounds := congrArg
    (fun z : Complex =>
      Int.toNat
        (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
          (Set.univ : Set Complex) z)) hVal
  apply Subtype.ext
  apply Sigma.ext hVal
  exact (Fin.heq_ext_iff hBounds).2 rfl
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
noncomputable def symmetricCompletedZeroReflectionEquiv
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    SymmetricCompletedZeroIndex chi ≃ SymmetricCompletedZeroIndex chi :=
  Equiv.ofBijective
    (symmetricCompletedZeroReflection hchi hPrimitive)
    (And.intro
      (symmetricCompletedZeroReflection_involutive hchi hPrimitive).injective
      (symmetricCompletedZeroReflection_involutive hchi hPrimitive).surjective)
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
@[simp]
theorem symmetricCompletedZeroReflectionEquiv_val
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    Complex.Hadamard.divisorZeroIndex₀_val
        (symmetricCompletedZeroReflectionEquiv hchi hPrimitive p) =
      1 - (starRingEnd Complex)
        (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  exact symmetricCompletedZeroReflection_val hchi hPrimitive p
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedZeroReflection_one_sub_inv_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val
        (symmetricCompletedZeroReflectionEquiv hchi hPrimitive p))).re =
      (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
  rw [symmetricCompletedZeroReflectionEquiv_val]
  have hDenominator :
      (1 : Complex) -
          (1 - (starRingEnd Complex)
            (Complex.Hadamard.divisorZeroIndex₀_val p)) =
        (starRingEnd Complex)
          (Complex.Hadamard.divisorZeroIndex₀_val p) := by
    ring
  rw [hDenominator, one_div]
  rw [← map_inv₀ (starRingEnd Complex)]
  simp
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_symmetricCompletedLFunction_divisorZeroIndex₀_one_sub_inv_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re) := by
  let e := symmetricCompletedZeroReflectionEquiv hchi hPrimitive
  let f : SymmetricCompletedZeroIndex chi -> Real :=
    fun p => (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re
  let g : SymmetricCompletedZeroIndex chi -> Real :=
    fun p => (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re
  have hPointwise : f ∘ e = g := by
    funext p
    exact symmetricCompletedZeroReflection_one_sub_inv_re hchi hPrimitive p
  have hG : Summable g :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
      hchi hPrimitive
  have hCompose : Summable (f ∘ e) := by
    rw [hPointwise]
    exact hG
  exact e.summable_iff.mp hCompose
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem tsum_symmetricCompletedLFunction_divisorZeroIndex₀_one_sub_inv_re_eq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    (∑' p : SymmetricCompletedZeroIndex chi,
        (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re) =
      ∑' p : SymmetricCompletedZeroIndex chi,
        (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
  let e := symmetricCompletedZeroReflectionEquiv hchi hPrimitive
  let f : SymmetricCompletedZeroIndex chi -> Real :=
    fun p => (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re
  let g : SymmetricCompletedZeroIndex chi -> Real :=
    fun p => (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re
  have hPointwise : f ∘ e = g := by
    funext p
    exact symmetricCompletedZeroReflection_one_sub_inv_re hchi hPrimitive p
  have hReindexed := e.tsum_eq f
  have hReindexedFunction : (fun p => f (e p)) = g := by
    simpa [Function.comp_def] using hPointwise
  rw [hReindexedFunction] at hReindexed
  simpa [f, g] using hReindexed.symm
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamardConstant_re_eq_neg_tsum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {Bchi Binv : Complex}
    (hBchi : IsCompletedLFunctionHadamardConstant chi Bchi)
    (hBinv : IsCompletedLFunctionHadamardConstant chi⁻¹ Binv) :
    Bchi.re =
      -∑' p : SymmetricCompletedZeroIndex chi,
        (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
  have hCombined :
      Summable
        (fun p : SymmetricCompletedZeroIndex chi =>
          1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
    summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
      hchi hPrimitive
      (symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
        hchi hPrimitive)
  have hFirst :
      Summable
        (fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re) :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_one_sub_inv_re
      hchi hPrimitive
  have hSecond :
      Summable
        (fun p : SymmetricCompletedZeroIndex chi =>
          (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
      hchi hPrimitive
  have hEndpoint :=
    symmetricCompletedLFunction_hadamardConstant_add_inv_eq_neg_tsum
      hchi hPrimitive hBchi hBinv
  have hEndpointRe :
      (Bchi + Binv).re =
        -∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
    change Complex.reCLM (Bchi + Binv) = _
    rw [hEndpoint, map_neg, Complex.reCLM.map_tsum hCombined]
    congr 1
  have hSplit :
      (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) =
        (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (1 - Complex.Hadamard.divisorZeroIndex₀_val p)).re) +
          ∑' p : SymmetricCompletedZeroIndex chi,
            (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
    simpa using hFirst.tsum_add hSecond
  have hConjugate :=
    symmetricCompletedLFunction_hadamardConstant_inv_eq_conj
      hchi hPrimitive hBchi hBinv
  have hLeft : (Bchi + Binv).re = 2 * Bchi.re := by
    rw [hConjugate]
    simp
    ring
  have hReindexed :=
    tsum_symmetricCompletedLFunction_divisorZeroIndex₀_one_sub_inv_re_eq
      hchi hPrimitive
  rw [hLeft, hSplit, hReindexed] at hEndpointRe
  linarith
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricNormalization
    {N : Nat} [NeZero N] (s : Complex) :
    logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s =
      (Real.log N : Complex) / 2 := by
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  rw [logDeriv_apply,
    Complex.deriv_const_cpow (f := fun z : Complex => z / 2) (by fun_prop)]
  simp [hN, Complex.natCast_log]
  ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_three_factors
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) {s : Complex} (hs : 1 < s.re) :
    logDeriv (symmetricCompletedLFunction chi) s =
      (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
  have hPositive : 0 < s.re := lt_trans zero_lt_one hs
  have hHalfPlane : {z : Complex | 0 < z.re} ∈ nhds s :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hPositive
  have hEventually :
      symmetricCompletedLFunction chi =ᶠ[nhds s]
        fun z : Complex =>
          (N : Complex) ^ (z / 2) *
            (chi.LFunction z * chi.gammaFactor z) := by
    filter_upwards [hHalfPlane] with z hz
    rw [symmetricCompletedLFunction,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
        chi hz]
  have hCongruent :
      logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s :=
    (logDeriv_congr_nhds hEventually).self_of_nhds
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  have hNormalizationNe : (N : Complex) ^ (s / 2) ≠ 0 := by
    simp [hN]
  have hNormalizationDifferentiable :
      DifferentiableAt Complex (fun z : Complex => (N : Complex) ^ (z / 2)) s :=
    ((differentiable_id.div_const (2 : Complex)).const_cpow (.inl hN)).differentiableAt
  have hLFunctionNe : chi.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re
      chi (.inl hchi) hs.le
  have hLFunctionDifferentiable :
      DifferentiableAt Complex chi.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction chi s (.inr hchi)
  have hGammaNe : chi.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hPositive
  have hGammaDifferentiable : DifferentiableAt Complex chi.gammaFactor s :=
    DirichletCharacter.differentiableAt_gammaFactor_of_re_pos chi hPositive
  have hProductNe : chi.LFunction s * chi.gammaFactor s ≠ 0 :=
    mul_ne_zero hLFunctionNe hGammaNe
  have hOuter :=
    logDeriv_mul s hNormalizationNe hProductNe
      hNormalizationDifferentiable
      (hLFunctionDifferentiable.mul hGammaDifferentiable)
  have hInner :=
    logDeriv_mul s hLFunctionNe hGammaNe
      hLFunctionDifferentiable hGammaDifferentiable
  calc
    logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s := hCongruent
    _ = logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s +
        logDeriv (fun z : Complex => chi.LFunction z * chi.gammaFactor z) s :=
      hOuter
    _ = (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
      rw [hInner, logDeriv_symmetricNormalization]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem logDeriv_LFunction_eq_hadamardConstant_add_zero_sum
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {B : Complex} (hB : IsCompletedLFunctionHadamardConstant chi B)
    {s : Complex} (hs : 1 < s.re) :
    logDeriv chi.LFunction s =
      -(Real.log N : Complex) / 2 - logDeriv chi.gammaFactor s + B +
        ∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
  have hAway : forall p : SymmetricCompletedZeroIndex chi,
      s ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
    intro p hEqual
    have hUpper :=
      (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
        hchi hPrimitive p).2
    rw [← hEqual] at hUpper
    linarith
  have hHadamard :=
    logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
      hchi hPrimitive hB hAway
  have hProduct :=
    logDeriv_symmetricCompletedLFunction_eq_three_factors hchi hs
  calc
    logDeriv chi.LFunction s =
        logDeriv (symmetricCompletedLFunction chi) s -
          (Real.log N : Complex) / 2 - logDeriv chi.gammaFactor s := by
      rw [hProduct]
      ring
    _ = -(Real.log N : Complex) / 2 - logDeriv chi.gammaFactor s + B +
        ∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
      rw [hHadamard]
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem neg_re_logDeriv_LFunction_eq_modulus_gamma_sub_zeroKernel
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {Bchi Binv : Complex}
    (hBchi : IsCompletedLFunctionHadamardConstant chi Bchi)
    (hBinv : IsCompletedLFunctionHadamardConstant chi⁻¹ Binv)
    {s : Complex} (hs : 1 < s.re) :
    -(logDeriv chi.LFunction s).re =
      Real.log N / 2 + (logDeriv chi.gammaFactor s).re -
        ∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re := by
  have hAway : forall p : SymmetricCompletedZeroIndex chi,
      s ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
    intro p hEqual
    have hUpper :=
      (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
        hchi hPrimitive p).2
    rw [← hEqual] at hUpper
    linarith
  have hCombined :=
    summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
      hchi hPrimitive hAway
  have hMapped :
      (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p)).re =
        ∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
    change Complex.reCLM
        (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p)) = _
    rw [Complex.reCLM.map_tsum hCombined]
    congr 1
  have hFirst :=
    summable_symmetricCompletedLFunction_zeroKernel_re
      hchi hPrimitive hs
  have hSecond :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
      hchi hPrimitive
  have hSplit :
      (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) =
        (∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re) +
          ∑' p : SymmetricCompletedZeroIndex chi,
            (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
    simpa using hFirst.tsum_add hSecond
  have hLFunction :=
    logDeriv_LFunction_eq_hadamardConstant_add_zero_sum
      hchi hPrimitive hBchi hs
  have hConstant :=
    symmetricCompletedLFunction_hadamardConstant_re_eq_neg_tsum
      hchi hPrimitive hBchi hBinv
  rw [hLFunction]
  simp only [Complex.add_re, Complex.sub_re]
  rw [hMapped, hSplit, hConstant]
  simp
  rw [← Complex.natCast_log]
  rw [Complex.ofReal_re]
  ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem tsum_symmetricCompletedLFunction_zeroKernel_subtype_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 1 < s.re)
    (selected : Set (SymmetricCompletedZeroIndex chi)) :
    (∑' p : selected,
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re) ≤
      ∑' p : SymmetricCompletedZeroIndex chi,
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re := by
  exact
    (summable_symmetricCompletedLFunction_zeroKernel_re hchi hPrimitive hs).tsum_subtype_le
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re)
      selected
      (symmetricCompletedLFunction_zeroKernel_re_nonneg hchi hPrimitive hs)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_primitive_selectableZero_logDeriv_bound :
    exists A : Real, 0 < A ∧
      forall {N : Nat} [NeZero N], 3 ≤ N ->
        forall {chi : DirichletCharacter Complex N},
          chi ≠ 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
              forall selected : Set (SymmetricCompletedZeroIndex chi),
                -(logDeriv chi.LFunction s).re ≤
                  -(∑' p : selected,
                    (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re) +
                    A * (Real.log N + Real.log (|s.im| + 2)) := by
  obtain ⟨Cgamma, hCgammaPos, hGamma⟩ :=
    exists_norm_logDeriv_gammaFactor_le_log
  refine Exists.intro (Cgamma + 1)
    (And.intro (add_pos hCgammaPos zero_lt_one) ?_)
  intro N _hN hNLower chi hchi hPrimitive s hsLower hsUpper selected
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hPrimitiveInv : DirichletCharacter.IsPrimitive chi⁻¹ :=
    BombieriVinogradov.DirichletCharacter.IsPrimitive.inv hPrimitive
  obtain ⟨Bchi, hBchi, _hBchiUnique⟩ :=
    existsUnique_symmetricCompletedLFunction_hadamardConstant hchi hPrimitive
  obtain ⟨Binv, hBinv, _hBinvUnique⟩ :=
    existsUnique_symmetricCompletedLFunction_hadamardConstant
      hInverseNe hPrimitiveInv
  have hIdentity :=
    neg_re_logDeriv_LFunction_eq_modulus_gamma_sub_zeroKernel
      hchi hPrimitive hBchi hBinv hsLower
  have hGammaNorm := hGamma chi hsLower hsUpper
  have hGammaRe :
      (logDeriv chi.gammaFactor s).re ≤
        Cgamma * Real.log (|s.im| + 2) :=
    (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans hGammaNorm
  have hSelected :=
    tsum_symmetricCompletedLFunction_zeroKernel_subtype_le
      hchi hPrimitive hsLower selected
  have hLogNNonneg : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) hNLower)
  have hLogHeightNonneg : 0 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  have hRemainder :
      Real.log N / 2 + Cgamma * Real.log (|s.im| + 2) ≤
        (Cgamma + 1) * (Real.log N + Real.log (|s.im| + 2)) := by
    nlinarith [mul_nonneg hCgammaPos.le hLogNNonneg,
      mul_nonneg hCgammaPos.le hLogHeightNonneg]
  calc
    -(logDeriv chi.LFunction s).re =
        Real.log N / 2 + (logDeriv chi.gammaFactor s).re -
          ∑' p : SymmetricCompletedZeroIndex chi,
            (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re :=
      hIdentity
    _ ≤ Real.log N / 2 + Cgamma * Real.log (|s.im| + 2) -
        ∑' p : SymmetricCompletedZeroIndex chi,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re := by
      exact sub_le_sub_right (add_le_add le_rfl hGammaRe) _
    _ ≤ Real.log N / 2 + Cgamma * Real.log (|s.im| + 2) -
        ∑' p : selected,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re := by
      exact sub_le_sub_left hSelected _
    _ ≤ -(∑' p : selected,
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re) +
        (Cgamma + 1) * (Real.log N + Real.log (|s.im| + 2)) := by
      linarith
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_tsum_zero_vertical_weight_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real,
              (tsum fun p : SymmetricCompletedZeroIndex chi =>
                1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
                C * (Real.log N + Real.log (abs T + 2))) := by
  choose A hAPos hSelectable using
    exists_primitive_selectableZero_logDeriv_bound
  let Z : Real :=
    norm (-deriv riemannZeta (((2 : Real) : Complex)) /
      riemannZeta (((2 : Real) : Complex)))
  let D : Real := Real.log 3
  let C : Real := 4 * (A + Z / D)
  have hDPos : 0 < D := by
    dsimp [D]
    exact Real.log_pos (by norm_num)
  have hZNonneg : 0 <= Z := by
    dsimp [Z]
    exact norm_nonneg _
  have hZDivNonneg : 0 <= Z / D :=
    div_nonneg hZNonneg hDPos.le
  have hCPos : 0 < C := by
    dsimp [C]
    nlinarith
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T
  let s : Complex := ((2 : Real) : Complex) +
    (T : Complex) * Complex.I
  let L : Real := Real.log N + Real.log (abs T + 2)
  have hsRe : s.re = 2 := by
    simp [s, Complex.mul_re]
  have hsIm : s.im = T := by
    simp [s, Complex.mul_im]
  have hsRight : 1 < s.re := by
    rw [hsRe]
    norm_num
  have hsUpper : s.re <= 2 := hsRe.le
  have hSelectableAt :=
    hSelectable hN hchi hPrimitive hsRight hsUpper
      (Set.univ : Set (SymmetricCompletedZeroIndex chi))
  have hSelectableFull :
      -(logDeriv chi.LFunction s).re <=
        -(tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) +
          A * L := by
    have hSelectableAscii :
        -(logDeriv chi.LFunction s).re <=
          -(tsum fun p :
              (Set.univ : Set (SymmetricCompletedZeroIndex chi)) =>
            (1 / (s - symmetricCompletedZeroValue p.1)).re) +
            A * L := by
      simpa [symmetricCompletedZeroValue, L, hsIm] using hSelectableAt
    have hUnivKernel :
        (tsum fun p :
            (Set.univ : Set (SymmetricCompletedZeroIndex chi)) =>
          (1 / (s - symmetricCompletedZeroValue p.1)).re) =
          tsum fun p : SymmetricCompletedZeroIndex chi =>
            (1 / (s - symmetricCompletedZeroValue p)).re := by
      simpa using
        (tsum_subtype
          (Set.univ : Set (SymmetricCompletedZeroIndex chi))
          (fun p : SymmetricCompletedZeroIndex chi =>
            (1 / (s - symmetricCompletedZeroValue p)).re))
    rw [hUnivKernel] at hSelectableAscii
    exact hSelectableAscii
  have hRight :=
    norm_neg_logDeriv_LFunction_le_zeta_re chi hsRight
  have hLogNorm : norm (logDeriv chi.LFunction s) <= Z := by
    rw [logDeriv_apply]
    rw [hsRe] at hRight
    simpa [Z] using hRight
  have hLogRe : (logDeriv chi.LFunction s).re <= Z :=
    (Complex.re_le_norm _).trans hLogNorm
  have hKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) := by
    simpa [symmetricCompletedZeroValue] using
      summable_symmetricCompletedLFunction_zeroKernel_re
        hchi hPrimitive hsRight
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= 1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hWeightPointwise : forall p : SymmetricCompletedZeroIndex chi,
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) <=
        4 * (1 / (s - symmetricCompletedZeroValue p)).re := by
    intro p
    have hStrip : Set.Ioo 0 1 (symmetricCompletedZeroValue p).re :=
      symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
    have hKernel :=
      BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
        (T := T) hStrip.1 hStrip.2
    rw [show s = ((2 : Real) : Complex) +
        (T : Complex) * Complex.I by rfl]
    calc
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) =
        4 * (1 / (4 *
          (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2))) := by
          field_simp
      _ <= 4 * (1 /
          (((2 : Real) : Complex) + (T : Complex) * Complex.I -
            symmetricCompletedZeroValue p)).re :=
        mul_le_mul_of_nonneg_left hKernel (by norm_num)
  have hScaledKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        4 * (1 / (s - symmetricCompletedZeroValue p)).re) :=
    hKernelSummable.mul_left 4
  have hWeightSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) :=
    Summable.of_nonneg_of_le hWeightNonneg hWeightPointwise
      hScaledKernelSummable
  have hWeightLeKernel :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        4 * (tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) := by
    calc
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
          1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        tsum (fun p : SymmetricCompletedZeroIndex chi =>
          4 * (1 / (s - symmetricCompletedZeroValue p)).re) :=
        hWeightSummable.tsum_le_tsum hWeightPointwise
          hScaledKernelSummable
      _ = 4 * (tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) :=
        hKernelSummable.tsum_mul_left 4
  have hKernelUpper :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) <=
        Z + A * L := by
    linarith
  have hRaw :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        4 * (Z + A * L) :=
    hWeightLeKernel.trans
      (mul_le_mul_of_nonneg_left hKernelUpper (by norm_num))
  have hLogNLower : Real.log 3 <= Real.log N := by
    apply Real.log_le_log (by norm_num)
    exact Nat.cast_le.mpr hN
  have hLogHeightNonneg : 0 <= Real.log (abs T + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg T])
  have hDLeL : D <= L := by
    dsimp [D, L]
    linarith
  have hZAbsorb : Z <= (Z / D) * L := by
    calc
      Z = (Z / D) * D := by
        field_simp [ne_of_gt hDPos]
      _ <= (Z / D) * L :=
        mul_le_mul_of_nonneg_left hDLeL hZDivNonneg
  calc
    (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
      4 * (Z + A * L) := hRaw
    _ <= 4 * ((Z / D) * L + A * L) := by
      nlinarith
    _ = C * (Real.log N + Real.log (abs T + 2)) := by
      dsimp [C, L]
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_half_le_zero_vertical_weight_of_lt
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : abs (T - (symmetricCompletedZeroValue p).im) < 1) :
    (1 : Real) / 2 <=
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
  have hSq : (T - (symmetricCompletedZeroValue p).im) ^ 2 < 1 := by
    have hSqAbs :
        (T - (symmetricCompletedZeroValue p).im) ^ 2 < (1 : Real) ^ 2 :=
      (sq_lt_sq).2 (by simpa using hp)
    simpa using hSqAbs
  have hDenPos :
      0 < 1 + (T - (symmetricCompletedZeroValue p).im) ^ 2 := by
    nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)]
  have hDenLe :
      1 + (T - (symmetricCompletedZeroValue p).im) ^ 2 <= 2 := by
    linarith
  exact one_div_le_one_div_of_le hDenPos hDenLe
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem finite_zeroHeightWindow
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) :
    Set.Finite (zeroHeightWindow (chi := chi) T) := by
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)
  have hSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive T
  have hEventually :
      Filter.Eventually (fun p => weight p < (1 : Real) / 2)
        Filter.cofinite :=
    hSummable.tendsto_cofinite_zero.eventually_lt_const (by norm_num)
  have hLargeFinite :
      Set.Finite {p | Not (weight p < (1 : Real) / 2)} :=
    Filter.eventually_cofinite.mp hEventually
  refine hLargeFinite.subset ?_
  intro p hp
  change abs (T - (symmetricCompletedZeroValue p).im) < 1 at hp
  change Not (weight p < (1 : Real) / 2)
  exact not_lt_of_ge
    (by
      simpa [weight] using
        one_half_le_zero_vertical_weight_of_lt hp)
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_ncard_zeroHeightWindow_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real,
              And (Set.Finite (zeroHeightWindow (chi := chi) T))
                (((zeroHeightWindow (chi := chi) T).ncard : Real) <=
                  C * (Real.log N + Real.log (abs T + 2)))) := by
  choose C hCPos hBound using exists_tsum_zero_vertical_weight_le
  refine Exists.intro (2 * C) (And.intro (by nlinarith) ?_)
  intro N inst hN chi hchi hPrimitive T
  have hFinite : Set.Finite (zeroHeightWindow (chi := chi) T) :=
    finite_zeroHeightWindow hchi hPrimitive T
  refine And.intro hFinite ?_
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)
  have hSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive T
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= weight p := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hCardHalf :
      ((zeroHeightWindow (chi := chi) T).ncard : Real) / 2 <=
        Finset.sum hFinite.toFinset weight := by
    rw [Set.ncard_eq_toFinset_card _ hFinite]
    calc
      (hFinite.toFinset.card : Real) / 2 =
          Finset.sum hFinite.toFinset (fun _ => (1 : Real) / 2) := by
        simp [div_eq_mul_inv]
      _ <= Finset.sum hFinite.toFinset weight :=
        Finset.sum_le_sum (fun p hp => by
          have hpWindow := (hFinite.mem_toFinset).mp hp
          change abs (T - (symmetricCompletedZeroValue p).im) < 1
            at hpWindow
          simpa [weight] using
            one_half_le_zero_vertical_weight_of_lt hpWindow)
  have hFiniteSumLeTsum :
      Finset.sum hFinite.toFinset weight <= tsum weight :=
    Summable.sum_le_tsum hFinite.toFinset
      (fun p _ => hWeightNonneg p) hSummable
  have hCountLeTsum :
      ((zeroHeightWindow (chi := chi) T).ncard : Real) / 2 <=
        tsum weight :=
    hCardHalf.trans hFiniteSumLeTsum
  have hTsumBound :
      tsum weight <= C * (Real.log N + Real.log (abs T + 2)) := by
    simpa [weight] using hBound hN hchi hPrimitive T
  nlinarith [hCountLeTsum.trans hTsumBound]
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov
theorem exists_divisorZeroIndex₀_val_eq_of_apply_eq_zero
    {f : Complex → Complex} (hf : Differentiable Complex f)
    (hnot : exists w : Complex, f w ≠ 0) {z : Complex}
    (hz : z ≠ 0) (hfz : f z = 0) :
    exists p : Complex.Hadamard.divisorZeroIndex₀ f (Set.univ : Set Complex),
      Complex.Hadamard.divisorZeroIndex₀_val p = z := by
  have hnotTop : analyticOrderAt f z ≠ ⊤ :=
    Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero hf hnot z
  have hOrderNe : analyticOrderNatAt f z ≠ 0 := by
    intro hOrder
    have hENat : (analyticOrderNatAt f z : ENat) = 0 := by
      simp [hOrder]
    have hOrderZero : analyticOrderAt f z = 0 := by
      have hCast : (analyticOrderNatAt f z : ENat) = analyticOrderAt f z :=
        Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) hnotTop
      simpa [hCast] using hENat
    have hAnalytic : AnalyticAt Complex f z :=
      Differentiable.analyticAt (f := f) hf z
    exact ((hAnalytic.analyticOrderAt_eq_zero).1 hOrderZero) hfz
  have hCardPos :
      0 < (Complex.Hadamard.divisorZeroIndex₀_fiberFinset (f := f) z).card := by
    have hCard :=
      Complex.Hadamard.divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
        (hf := hf) (z₀ := z) hz
    have hOrderPos : 0 < analyticOrderNatAt f z := Nat.pos_of_ne_zero hOrderNe
    simpa [hCard] using hOrderPos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hCardPos
  exact Exists.intro p
    ((Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset
      (f := f) (z₀ := z) p).1 hp)
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_completedZeroIndex_of_LFunction_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 0 < s.re)
    (hzero : chi.LFunction s = 0) :
    exists p : SymmetricCompletedZeroIndex chi,
      Complex.Hadamard.divisorZeroIndex₀_val p = s := by
  have hCompleted :=
    DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
      chi hs
  rw [hzero, zero_mul] at hCompleted
  have hSymmetric : symmetricCompletedLFunction chi s = 0 := by
    rw [symmetricCompletedLFunction, hCompleted, mul_zero]
  have hsNe : s ≠ 0 := by
    intro hsZero
    rw [hsZero] at hs
    norm_num at hs
  have hEntire := differentiable_symmetricCompletedLFunction hchi
  have hNonzero : exists w : Complex,
      symmetricCompletedLFunction chi w ≠ 0 :=
    Exists.intro 0
      (symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive)
  exact BombieriVinogradov.exists_divisorZeroIndex₀_val_eq_of_apply_eq_zero
    hEntire hNonzero hsNe hSymmetric
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
noncomputable def zeroHeightLogScale (N : Nat) (T : Real) : Real :=
  Real.log N + Real.log (T + 3) + 1
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    Ne (chi.gammaFactor s) 0 := by
  cases chi.even_or_odd with
  | inl hEven =>
    rw [DirichletCharacter.gammaFactor, if_pos hEven]
    change Ne
      ((Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2)) 0
    have hPower : Ne ((Real.pi : Complex) ^ (-s / 2)) 0 :=
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hGamma : Ne (Complex.Gamma (s / 2)) 0 := by
      apply Complex.Gamma_ne_zero
      intro n hn
      have hEq : s = -(2 * (n : Complex)) := by
        calc
          s = (s / 2) * 2 := by ring
          _ = (-(n : Complex)) * 2 := by rw [hn]
          _ = -(2 * (n : Complex)) := by ring
      cases n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
        exact hs0 hEq
      | succ n =>
        have hRe : s.re <= -2 := by
          rw [hEq]
          norm_num [Complex.mul_re]
        linarith
    exact mul_ne_zero hPower hGamma
  | inr hOdd =>
    rw [DirichletCharacter.gammaFactor, if_neg hOdd.not_even]
    change Ne
      ((Real.pi : Complex) ^ (-(s + 1) / 2) *
        Complex.Gamma ((s + 1) / 2)) 0
    have hPower : Ne ((Real.pi : Complex) ^ (-(s + 1) / 2)) 0 :=
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hGamma : Ne (Complex.Gamma ((s + 1) / 2)) 0 := by
      apply Complex.Gamma_ne_zero
      intro n hn
      have hPositive : 0 < ((s + 1) / 2).re := by
        rw [Complex.div_ofNat_re]
        simp only [Complex.add_re, Complex.one_re]
        linarith
      rw [hn] at hPositive
      have hNonpositive : (-(n : Complex)).re <= 0 := by norm_num
      exact (not_lt_of_ge hNonpositive) hPositive
    exact mul_ne_zero hPower hGamma
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero
    {s : Complex} (hs : -1 < s.re) (hs0 : Ne s 0) (m : Nat) :
    Ne (s / 2) (-(m : Complex)) := by
  intro hPole
  have hEq : s = -(2 * (m : Complex)) := by
    calc
      s = (s / 2) * 2 := by ring
      _ = (-(m : Complex)) * 2 := by rw [hPole]
      _ = -(2 * (m : Complex)) := by ring
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
    exact hs0 hEq
  | succ m =>
    have hRe : s.re <= -2 := by
      rw [hEq]
      norm_num [Complex.mul_re]
    linarith
theorem Gamma_half_ne_zero_of_neg_one_lt_re_of_ne_zero
    {s : Complex} (hs : -1 < s.re) (hs0 : Ne s 0) :
    Ne (Complex.Gamma (s / 2)) 0 := by
  apply Complex.Gamma_ne_zero
  exact half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hs hs0
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_pi_cpow_mul_Gamma_half_add
    {shift s : Complex}
    (hGammaNe : Ne (Complex.Gamma ((s + shift) / 2)) 0)
    (hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma ((s + shift) / 2)) :
    logDeriv
        (fun z : Complex =>
          (Real.pi : Complex) ^ (-(z + shift) / 2) *
            Complex.Gamma ((z + shift) / 2)) s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + shift) / 2) := by
  let power : Complex -> Complex :=
    fun z => (Real.pi : Complex) ^ (-(z + shift) / 2)
  let gamma : Complex -> Complex :=
    fun z => Complex.Gamma ((z + shift) / 2)
  have hPowerNe : Ne (power s) 0 := by
    simp [power, Real.pi_ne_zero]
  have hPowerDifferentiable : DifferentiableAt Complex power s := by
    exact (((differentiable_id.add_const shift).neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  have hGammaDifferentiableAt : DifferentiableAt Complex gamma s :=
    hGammaDifferentiable.comp s
      (((differentiable_id.add_const shift).div_const
        (2 : Complex)).differentiableAt)
  have hSplit :
      logDeriv (fun z : Complex => power z * gamma z) s =
        logDeriv power s + logDeriv gamma s :=
    logDeriv_mul s hPowerNe hGammaNe
      hPowerDifferentiable hGammaDifferentiableAt
  have hPower :
      logDeriv power s = -(Real.log Real.pi : Complex) / 2 := by
    rw [logDeriv_apply,
      Complex.deriv_const_cpow
        (f := fun z : Complex => -(z + shift) / 2) (by fun_prop)]
    simp [power, Real.pi_ne_zero, Complex.ofReal_log Real.pi_pos.le]
    ring
  have hGamma :
      logDeriv gamma s =
        (1 / 2 : Complex) * Complex.digamma ((s + shift) / 2) := by
    have hComp :=
      logDeriv_comp
        (f := Complex.Gamma)
        (g := fun z : Complex => (z + shift) / 2)
        (x := s)
        hGammaDifferentiable
        (((differentiable_id.add_const shift).div_const
          (2 : Complex)).differentiableAt)
    change logDeriv
      (Function.comp Complex.Gamma (fun z : Complex => (z + shift) / 2)) s = _
    rw [hComp, Complex.digamma_def]
    simp
    ring
  change logDeriv (fun z : Complex => power z * gamma z) s = _
  rw [hSplit, hPower, hGamma]
theorem logDeriv_gammaFactor_of_even_of_neg_one_lt_re_of_ne_zero
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  unfold DirichletCharacter.gammaFactor
  simp only [if_pos hEven]
  change logDeriv
    (fun z : Complex =>
      (Real.pi : Complex) ^ (-z / 2) * Complex.Gamma (z / 2)) s = _
  have hGammaNe :=
    Gamma_half_ne_zero_of_neg_one_lt_re_of_ne_zero hs hs0
  have hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma (s / 2) :=
    Complex.differentiableAt_Gamma (s / 2)
      (half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hs hs0)
  have hIdentity :=
    logDeriv_pi_cpow_mul_Gamma_half_add
      (shift := 0) (s := s)
      (by simpa only [add_zero] using hGammaNe)
      (by simpa only [add_zero] using hGammaDifferentiable)
  simpa only [add_zero] using hIdentity
theorem logDeriv_gammaFactor_of_odd_of_neg_one_lt_re
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) {s : Complex}
    (hs : -1 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + 1) / 2) := by
  have hArgumentPositive : 0 < ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re]
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hGammaNe : Ne (Complex.Gamma ((s + 1) / 2)) 0 :=
    Complex.Gamma_ne_zero_of_re_pos hArgumentPositive
  have hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma ((s + 1) / 2) := by
    apply Complex.differentiableAt_Gamma
    intro m hPole
    have hNonpositive : (-(m : Complex)).re <= 0 := by norm_num
    rw [hPole] at hArgumentPositive
    exact (not_lt_of_ge hNonpositive) hArgumentPositive
  unfold DirichletCharacter.gammaFactor
  simp only [if_neg hOdd.not_even]
  change logDeriv
    (fun z : Complex =>
      (Real.pi : Complex) ^ (-(z + 1) / 2) *
        Complex.Gamma ((z + 1) / 2)) s = _
  exact logDeriv_pi_cpow_mul_Gamma_half_add
    (shift := 1) (s := s) hGammaNe hGammaDifferentiable
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_three_factors_of_regular
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) {s : Complex}
    (hLFunctionNe : Ne (chi.LFunction s) 0)
    (hGammaNe : Ne (chi.gammaFactor s) 0)
    (hGammaDifferentiable :
      DifferentiableAt Complex chi.gammaFactor s) :
    logDeriv (symmetricCompletedLFunction chi) s =
      (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hCompletedValue :=
    chi.LFunction_eq_completed_div_gammaFactor s (Or.inr hNNeOne)
  have hCompletedNe : Ne (chi.completedLFunction s) 0 := by
    intro hCompletedZero
    apply hLFunctionNe
    rw [hCompletedValue, hCompletedZero]
    simp
  have hLFunctionDifferentiable :
      DifferentiableAt Complex chi.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction chi s (Or.inr hchi)
  have hCompletedDifferentiable :
      DifferentiableAt Complex chi.completedLFunction s :=
    (chi.differentiable_completedLFunction hchi).differentiableAt
  have hLFunctionAsQuotient :
      chi.LFunction = fun z : Complex =>
        chi.completedLFunction z / chi.gammaFactor z := by
    funext z
    exact chi.LFunction_eq_completed_div_gammaFactor z (Or.inr hNNeOne)
  have hLFunctionLogDerivative :
      logDeriv chi.LFunction s =
        logDeriv chi.completedLFunction s -
          logDeriv chi.gammaFactor s := by
    rw [hLFunctionAsQuotient]
    exact logDeriv_div s hCompletedNe hGammaNe
      hCompletedDifferentiable hGammaDifferentiable
  have hNCast : Ne (N : Complex) 0 := by
    norm_num [NeZero.ne N]
  have hNormalizationNe :
      Ne ((N : Complex) ^ (s / 2)) 0 := by
    simp [hNCast]
  have hNormalizationDifferentiable :
      DifferentiableAt Complex
        (fun z : Complex => (N : Complex) ^ (z / 2)) s :=
    ((differentiable_id.div_const (2 : Complex)).const_cpow
      (.inl hNCast)).differentiableAt
  have hOuter :=
    logDeriv_mul s hNormalizationNe hCompletedNe
      hNormalizationDifferentiable hCompletedDifferentiable
  calc
    logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s +
          logDeriv chi.completedLFunction s := by
      exact hOuter
    _ = (Real.log N : Complex) / 2 +
        logDeriv chi.completedLFunction s := by
      rw [logDeriv_symmetricNormalization]
    _ = (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
      rw [hLFunctionLogDerivative]
      ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.differentiableAt_gammaFactor_of_neg_one_lt_re_of_ne_zero
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    DifferentiableAt Complex chi.gammaFactor s := by
  cases chi.even_or_odd with
  | inl hEven =>
    unfold DirichletCharacter.gammaFactor
    simp only [if_pos hEven]
    refine DifferentiableAt.mul ?_ ?_
    exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
    apply (Complex.differentiableAt_Gamma (s / 2) ?_).comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    intro m hPole
    have hEq : s = -(2 * (m : Complex)) := by
      calc
        s = (s / 2) * 2 := by ring
        _ = (-(m : Complex)) * 2 := by rw [hPole]
        _ = -(2 * (m : Complex)) := by ring
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
      exact hs0 hEq
    | succ m =>
      have hRe : s.re <= -2 := by
        rw [hEq]
        norm_num [Complex.mul_re]
      linarith
  | inr hOdd =>
    unfold DirichletCharacter.gammaFactor
    simp only [if_neg hOdd.not_even]
    refine DifferentiableAt.mul ?_ ?_
    exact (((differentiable_id.add_const (1 : Complex)).neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
    apply (Complex.differentiableAt_Gamma ((s + 1) / 2) ?_).comp s
      (((differentiable_id.add_const (1 : Complex)).div_const
        (2 : Complex)).differentiableAt)
    intro m hPole
    have hPositive : 0 < ((s + 1) / 2).re := by
      rw [Complex.div_ofNat_re]
      simp only [Complex.add_re, Complex.one_re]
      linarith
    rw [hPole] at hPositive
    have hNonpositive : (-(m : Complex)).re <= 0 := by norm_num
    exact (not_lt_of_ge hNonpositive) hPositive
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hsLower : -1 < s.re) (hs0 : Ne s 0)
    (hzero : chi.LFunction s = 0) :
    0 < s.re := by
  have hGammaNe : Ne (chi.gammaFactor s) 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
      chi hsLower hs0
  have hCompletedProduct :
      chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0))).symm
  have hSymmetricZero : symmetricCompletedLFunction chi s = 0 := by
    rw [symmetricCompletedLFunction, hCompletedProduct, hzero]
    simp
  by_contra hnot
  have hReflectedRe :
      1 <= (1 - (starRingEnd Complex) s).re := by
    have hConjRe : ((starRingEnd Complex) s).re = s.re := by simp
    rw [Complex.sub_re, hConjRe]
    norm_num
    linarith
  have hReflectedZero :
      symmetricCompletedLFunction chi
        (1 - (starRingEnd Complex) s) = 0 := by
    rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive,
      hSymmetricZero, map_zero, mul_zero]
  exact symmetricCompletedLFunction_ne_zero_of_one_le_re
    hchi hReflectedRe hReflectedZero
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem selectedHeight_scale_data
    {N : Nat} [NeZero N] (hN : 3 <= N)
    {T Tprime : Real} (hT : 2 <= T)
    (hLower : T <= Tprime) (hUpper : Tprime <= T + 1) :
    And (1 <= zeroHeightLogScale N T)
      (And (2 <= abs Tprime)
        (Real.log N + Real.log (abs Tprime + 2) <=
          zeroHeightLogScale N T)) := by
  have hNOneNat : 1 < N :=
    lt_of_lt_of_le (by norm_num) hN
  have hNOneRealRaw : ((1 : Nat) : Real) < (N : Real) :=
    (Nat.cast_lt).2 hNOneNat
  have hNOneReal : (1 : Real) < (N : Real) := by
    simpa using hNOneRealRaw
  have hLogNPos : 0 < Real.log N :=
    Real.log_pos hNOneReal
  have hTArgOne : (1 : Real) < T + 3 := by
    linarith
  have hLogTPos : 0 < Real.log (T + 3) :=
    Real.log_pos hTArgOne
  have hScaleOne : 1 <= zeroHeightLogScale N T := by
    dsimp [zeroHeightLogScale]
    linarith
  have hTprimeNonneg : 0 <= Tprime := by
    linarith
  have hAbsTprime : abs Tprime = Tprime :=
    abs_of_nonneg hTprimeNonneg
  have hAbsTprimeLower : 2 <= abs Tprime := by
    rw [hAbsTprime]
    exact hT.trans hLower
  have hCurrentArgPos : 0 < abs Tprime + 2 := by
    linarith [abs_nonneg Tprime]
  have hCurrentArgLe : abs Tprime + 2 <= T + 3 := by
    rw [hAbsTprime]
    linarith
  have hCurrentLogLe :
      Real.log (abs Tprime + 2) <= Real.log (T + 3) :=
    Real.log_le_log hCurrentArgPos hCurrentArgLe
  refine And.intro hScaleOne (And.intro hAbsTprimeLower ?_)
  dsimp [zeroHeightLogScale]
  linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem exists_unitInterval_away_from_finset
    (s : Finset Real) (T : Real) :
    exists t : Real, And (T <= t)
      (And (t <= T + 1)
        (forall x : s,
          1 / (2 * ((s.card : Real) + 2)) <= abs (t - (x : Real)))) := by
  classical
  let denominator : Real := (s.card : Real) + 2
  let radius : Real := 1 / (2 * denominator)
  let grid : Fin (s.card + 1) -> Real := fun k =>
    T + ((k.val + 1 : Nat) : Real) / denominator
  have hDenPos : 0 < denominator := by
    dsimp [denominator]
    positivity
  have hGridLower : forall k : Fin (s.card + 1), T <= grid k := by
    intro k
    have hNumNonneg : 0 <= ((k.val + 1 : Nat) : Real) := by
      positivity
    have hFracNonneg :
        0 <= ((k.val + 1 : Nat) : Real) / denominator :=
      div_nonneg hNumNonneg (le_of_lt hDenPos)
    dsimp [grid]
    linarith
  have hGridUpper : forall k : Fin (s.card + 1), grid k <= T + 1 := by
    intro k
    have hkNat : k.val + 1 <= s.card + 2 :=
      Nat.le_trans (Nat.succ_le_iff.mpr k.isLt)
        (Nat.le_succ (s.card + 1))
    have hkCast : ((k.val + 1 : Nat) : Real) <= denominator := by
      have hkCastRaw :
          ((k.val + 1 : Nat) : Real) <= ((s.card + 2 : Nat) : Real) :=
        (Nat.cast_le).2 hkNat
      simpa [denominator] using hkCastRaw
    have hFracLe :
        ((k.val + 1 : Nat) : Real) / denominator <= 1 :=
      (div_le_one hDenPos).2 hkCast
    dsimp [grid]
    linarith
  by_cases hGood : exists k : Fin (s.card + 1),
      forall x : s, radius <= abs (grid k - (x : Real))
  case pos =>
    choose k hk using hGood
    exact Exists.intro (grid k)
      (And.intro (hGridLower k)
        (And.intro (hGridUpper k) (by
          intro x
          simpa [radius, denominator] using hk x)))
  case neg =>
    have hBad : forall k : Fin (s.card + 1),
        exists x : s, abs (grid k - (x : Real)) < radius := by
      intro k
      by_contra hNone
      apply hGood
      exact Exists.intro k (fun x =>
        le_of_not_gt (fun hx => hNone (Exists.intro x hx)))
    let chosen : Fin (s.card + 1) -> s := fun k =>
      Classical.choose (hBad k)
    have hChosen : forall k : Fin (s.card + 1),
        abs (grid k - (chosen k : Real)) < radius := by
      intro k
      exact Classical.choose_spec (hBad k)
    have hCard :
        Fintype.card s < Fintype.card (Fin (s.card + 1)) := by
      simp
    have hCollision : exists k l,
        And (Ne k l) (chosen k = chosen l) :=
      Fintype.exists_ne_map_eq_of_card_lt chosen hCard
    choose k l hkl hEq using hCollision
    have hCloseRight :
        abs ((chosen k : Real) - grid l) < radius := by
      have hl := hChosen l
      rw [abs_sub_comm] at hl
      simpa [hEq] using hl
    have hClose : abs (grid k - grid l) < 2 * radius := by
      calc
        abs (grid k - grid l) <=
            abs (grid k - (chosen k : Real)) +
              abs ((chosen k : Real) - grid l) :=
          abs_sub_le _ _ _
        _ < radius + radius :=
          add_lt_add (hChosen k) hCloseRight
        _ = 2 * radius := by ring
    have hValNe : Ne k.val l.val := by
      intro hVal
      exact hkl (Fin.ext hVal)
    have hIndexGap :
        (1 : Real) <= abs ((k.val : Real) - (l.val : Real)) :=
      Or.elim (lt_or_gt_of_ne hValNe)
        (fun hlt => by
          have hNat : k.val + 1 <= l.val :=
            Nat.succ_le_iff.mpr hlt
          have hCast : (k.val : Real) + 1 <= (l.val : Real) := by
            have hCastRaw :
                ((k.val + 1 : Nat) : Real) <= (l.val : Real) :=
              (Nat.cast_le).2 hNat
            simpa using hCastRaw
          rw [abs_of_nonpos (by linarith)]
          linarith)
        (fun hgt => by
          have hNat : l.val + 1 <= k.val :=
            Nat.succ_le_iff.mpr hgt
          have hCast : (l.val : Real) + 1 <= (k.val : Real) := by
            have hCastRaw :
                ((l.val + 1 : Nat) : Real) <= (k.val : Real) :=
              (Nat.cast_le).2 hNat
            simpa using hCastRaw
          rw [abs_of_nonneg (by linarith)]
          linarith)
    have hGridDifference :
        grid k - grid l =
          ((k.val : Real) - (l.val : Real)) * (1 / denominator) := by
      dsimp [grid]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have hGridGap : 1 / denominator <= abs (grid k - grid l) := by
      rw [hGridDifference, abs_mul, abs_of_pos (by positivity :
        0 < (1 / denominator))]
      simpa using
        mul_le_mul_of_nonneg_right hIndexGap
          (le_of_lt (show 0 < 1 / denominator by positivity))
    have hTwiceRadius : 2 * radius = 1 / denominator := by
      dsimp [radius]
      field_simp
    linarith
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_twoSidedZeroHeight_separated_by_ncard
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) :
    exists Tprime : Real, And (T <= Tprime)
      (And (Tprime <= T + 1)
        (forall p : SymmetricCompletedZeroIndex chi,
          And
            (1 / (2 *
              ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
                (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
                  Real) + 2)) <=
                abs (Tprime - (symmetricCompletedZeroValue p).im))
            (1 / (2 *
              ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
                (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
                  Real) + 2)) <=
                abs ((-Tprime) - (symmetricCompletedZeroValue p).im)))) := by
  classical
  let center : Real := T + 1 / 2
  let posWindow : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) center
  let negWindow : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) (-center)
  have hPosFinite : Set.Finite posWindow := by
    simpa [posWindow, center] using
      finite_zeroHeightWindow hchi hPrimitive (T + 1 / 2)
  have hNegFinite : Set.Finite negWindow := by
    simpa [negWindow, center] using
      finite_zeroHeightWindow hchi hPrimitive (-(T + 1 / 2))
  let posOrdinates : Finset Real :=
    hPosFinite.toFinset.image
      (fun p => (symmetricCompletedZeroValue p).im)
  let negOrdinates : Finset Real :=
    hNegFinite.toFinset.image
      (fun p => -(symmetricCompletedZeroValue p).im)
  let forbidden : Finset Real := Union.union posOrdinates negOrdinates
  choose Tprime hTprimeLower hTprimeUpper hAvoid using
    BombieriVinogradov.RealAnalysis.exists_unitInterval_away_from_finset
      forbidden T
  refine Exists.intro Tprime
    (And.intro hTprimeLower (And.intro hTprimeUpper ?_))
  intro p
  change And
    (1 / (2 *
      ((((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2))) <=
        abs (Tprime - (symmetricCompletedZeroValue p).im))
    (1 / (2 *
      ((((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2))) <=
        abs ((-Tprime) - (symmetricCompletedZeroValue p).im))
  have hForbiddenCardLe :
      forbidden.card <= posWindow.ncard + negWindow.ncard := by
    calc
      forbidden.card <= posOrdinates.card + negOrdinates.card := by
        dsimp [forbidden]
        exact Finset.card_union_le _ _
      _ <= hPosFinite.toFinset.card + hNegFinite.toFinset.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = posWindow.ncard + negWindow.ncard := by
        rw [Set.ncard_eq_toFinset_card posWindow hPosFinite,
          Set.ncard_eq_toFinset_card negWindow hNegFinite]
  have hForbiddenCardCast :
      (forbidden.card : Real) <=
        ((posWindow.ncard + negWindow.ncard : Nat) : Real) :=
    (Nat.cast_le).2 hForbiddenCardLe
  have hSmallDenPos : 0 < 2 * ((forbidden.card : Real) + 2) := by
    positivity
  have hDenLe :
      2 * ((forbidden.card : Real) + 2) <=
        2 * (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2) := by
    linarith
  have hRadiusMono :
      1 / (2 *
          (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2)) <=
        1 / (2 * ((forbidden.card : Real) + 2)) :=
    one_div_le_one_div_of_le hSmallDenPos hDenLe
  have hRadiusHalf :
      1 / (2 *
          (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2)) <=
        1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hCountNonneg :
        0 <= ((posWindow.ncard + negWindow.ncard : Nat) : Real) := by
      positivity
    linarith
  have hPositive :
      1 / (2 *
          (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2)) <=
        abs (Tprime - (symmetricCompletedZeroValue p).im) := by
    by_cases hp :
        abs (center - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      have hpFinite := (hPosFinite.mem_toFinset).2 (by
        change abs (center - (symmetricCompletedZeroValue p).im) < 1
        exact hp)
      have hInside := hAvoid
        (Subtype.mk (symmetricCompletedZeroValue p).im (by
          dsimp [forbidden]
          exact Finset.mem_union.mpr (Or.inl (by
            dsimp [posOrdinates]
            exact Finset.mem_image.mpr
              (Exists.intro p (And.intro hpFinite rfl))))))
      exact hRadiusMono.trans (by simpa using hInside)
    case neg =>
      have hOutsideCenter :
          1 <= abs (center - (symmetricCompletedZeroValue p).im) :=
        le_of_not_gt hp
      have hCenterToTprime : abs (center - Tprime) <= 1 / 2 := by
        apply (abs_le).2
        exact And.intro (by
          dsimp [center]
          linarith)
          (by
            dsimp [center]
            linarith)
      have hTriangle :
          abs (center - (symmetricCompletedZeroValue p).im) <=
            abs (center - Tprime) +
              abs (Tprime - (symmetricCompletedZeroValue p).im) :=
        abs_sub_le _ _ _
      have hHalfLe :
          1 / 2 <= abs (Tprime - (symmetricCompletedZeroValue p).im) := by
        linarith
      exact hRadiusHalf.trans hHalfLe
  have hNegative :
      1 / (2 *
          (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2)) <=
        abs ((-Tprime) - (symmetricCompletedZeroValue p).im) := by
    by_cases hp :
        abs ((-center) - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      have hpFinite := (hNegFinite.mem_toFinset).2 (by
        change abs ((-center) - (symmetricCompletedZeroValue p).im) < 1
        exact hp)
      have hInside := hAvoid
        (Subtype.mk (-(symmetricCompletedZeroValue p).im) (by
          dsimp [forbidden]
          exact Finset.mem_union.mpr (Or.inr (by
            dsimp [negOrdinates]
            exact Finset.mem_image.mpr
              (Exists.intro p (And.intro hpFinite rfl))))))
      calc
        1 / (2 *
            (((posWindow.ncard + negWindow.ncard : Nat) : Real) + 2)) <=
            abs (Tprime - (-(symmetricCompletedZeroValue p).im)) :=
          hRadiusMono.trans (by simpa using hInside)
        _ = abs ((-Tprime) - (symmetricCompletedZeroValue p).im) := by
          rw [show (-Tprime) - (symmetricCompletedZeroValue p).im =
              -(Tprime - (-(symmetricCompletedZeroValue p).im)) by ring,
            abs_neg]
    case neg =>
      have hOutsideCenter :
          1 <= abs ((-center) - (symmetricCompletedZeroValue p).im) :=
        le_of_not_gt hp
      have hCenterToTprime : abs (center - Tprime) <= 1 / 2 := by
        apply (abs_le).2
        exact And.intro (by
          dsimp [center]
          linarith)
          (by
            dsimp [center]
            linarith)
      have hNegCenterToNegTprime :
          abs ((-center) - (-Tprime)) <= 1 / 2 := by
        calc
          abs ((-center) - (-Tprime)) = abs (center - Tprime) := by
            rw [show (-center) - (-Tprime) = -(center - Tprime) by ring,
              abs_neg]
          _ <= 1 / 2 := hCenterToTprime
      have hTriangle :
          abs ((-center) - (symmetricCompletedZeroValue p).im) <=
            abs ((-center) - (-Tprime)) +
              abs ((-Tprime) - (symmetricCompletedZeroValue p).im) :=
        abs_sub_le _ _ _
      have hHalfLe :
          1 / 2 <= abs ((-Tprime) - (symmetricCompletedZeroValue p).im) := by
        linarith
      exact hRadiusHalf.trans hHalfLe
  exact And.intro hPositive hNegative
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_twoSidedZeroHeightDenominator_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              2 *
                  ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
                    (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard :
                      Nat) : Real) + 2) <=
                C * zeroHeightLogScale N T) := by
  choose C0 hC0Pos hCount using exists_ncard_zeroHeightWindow_le
  let C : Real := 4 * C0 + 4
  have hCPos : 0 < C := by
    dsimp [C]
    linarith
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T hT
  have hNOneNat : 1 < N :=
    lt_of_lt_of_le (by norm_num) hN
  have hNOneRealRaw : ((1 : Nat) : Real) < (N : Real) :=
    (Nat.cast_lt).2 hNOneNat
  have hNOneReal : (1 : Real) < (N : Real) := by
    simpa using hNOneRealRaw
  have hLogNPos : 0 < Real.log N :=
    Real.log_pos hNOneReal
  have hTArgOne : (1 : Real) < T + 3 := by
    linarith
  have hLogTPos : 0 < Real.log (T + 3) :=
    Real.log_pos hTArgOne
  let L : Real := zeroHeightLogScale N T
  have hScaleOne : 1 <= L := by
    dsimp [L, zeroHeightLogScale]
    linarith
  have hCenterArgPos : 0 < abs (T + 1 / 2) + 2 := by
    positivity
  have hCenterArgLe : abs (T + 1 / 2) + 2 <= T + 3 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hCenterLogLe :
      Real.log (abs (T + 1 / 2) + 2) <= Real.log (T + 3) :=
    Real.log_le_log hCenterArgPos hCenterArgLe
  have hBaseLeScale :
      Real.log N + Real.log (abs (T + 1 / 2) + 2) <= L := by
    dsimp [L, zeroHeightLogScale]
    linarith
  have hPosCountRaw :
      ((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard : Real) <=
        C0 * (Real.log N + Real.log (abs (T + 1 / 2) + 2)) :=
    (hCount hN hchi hPrimitive (T + 1 / 2)).2
  have hPosCountScale :
      ((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard : Real) <=
        C0 * L :=
    hPosCountRaw.trans
      (mul_le_mul_of_nonneg_left hBaseLeScale hC0Pos.le)
  have hNegCountRaw :
      ((zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Real) <=
        C0 *
          (Real.log N + Real.log (abs (-(T + 1 / 2)) + 2)) :=
    (hCount hN hchi hPrimitive (-(T + 1 / 2))).2
  have hNegBaseLeScale :
      Real.log N + Real.log (abs (-(T + 1 / 2)) + 2) <= L := by
    simpa only [abs_neg] using hBaseLeScale
  have hNegCountScale :
      ((zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Real) <=
        C0 * L :=
    hNegCountRaw.trans
      (mul_le_mul_of_nonneg_left hNegBaseLeScale hC0Pos.le)
  have hCombinedCountScale :
      (((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
          (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
        Real) <= 2 * C0 * L := by
    rw [Nat.cast_add]
    linarith
  dsimp [C]
  nlinarith
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_goodTwoSidedZeroHeight :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              exists Tprime : Real, And (T <= Tprime)
                (And (Tprime <= T + 1)
                  (forall p : SymmetricCompletedZeroIndex chi,
                    And
                      (1 / (C * zeroHeightLogScale N T) <=
                        abs (Tprime -
                          (symmetricCompletedZeroValue p).im))
                      (1 / (C * zeroHeightLogScale N T) <=
                        abs ((-Tprime) -
                          (symmetricCompletedZeroValue p).im))))) := by
  choose C hCPos hDenBound using
    exists_twoSidedZeroHeightDenominator_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T hT
  choose Tprime hTprimeLower hTprimeUpper hGap using
    exists_twoSidedZeroHeight_separated_by_ncard hchi hPrimitive T
  refine Exists.intro Tprime
    (And.intro hTprimeLower (And.intro hTprimeUpper ?_))
  intro p
  have hActualDenPos :
      0 < 2 *
        ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
          (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
            Real) + 2) := by
    positivity
  have hRadiusMono :
      1 / (C * zeroHeightLogScale N T) <=
        1 / (2 *
          ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
            (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
              Real) + 2)) :=
    one_div_le_one_div_of_le hActualDenPos
      (hDenBound hN hchi hPrimitive T hT)
  exact And.intro
    (hRadiusMono.trans (hGap p).1)
    (hRadiusMono.trans (hGap p).2)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_ne_zero_of_completedZero_ordinate_avoidance
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {T : Real} {s : Complex} (hsIm : s.im = T)
    (hsLower : -(1 : Real) / 2 <= s.re) (hT : Ne T 0)
    (hAvoid : forall p : SymmetricCompletedZeroIndex chi,
      Ne T (symmetricCompletedZeroValue p).im) :
    Ne (chi.LFunction s) 0 := by
  intro hzero
  have hsNe : Ne s 0 := by
    intro hsZero
    have hImZero := congrArg Complex.im hsZero
    rw [hsIm] at hImZero
    simp at hImZero
    exact hT hImZero
  have hsLowerWide : -1 < s.re := by linarith
  have hsPos : 0 < s.re :=
    re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
      hchi hPrimitive hsLowerWide hsNe hzero
  choose p hp using
    exists_completedZeroIndex_of_LFunction_eq_zero
      hchi hPrimitive hsPos hzero
  change symmetricCompletedZeroValue p = s at hp
  have hIm := congrArg Complex.im hp
  have hValueIm : (symmetricCompletedZeroValue p).im = T := by
    rw [hIm, hsIm]
  exact hAvoid p hValueIm.symm
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_ne_zero_of_completedZero_ordinate_gap
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {T K L : Real} {s : Complex} (hsIm : s.im = T)
    (hsLower : -(1 : Real) / 2 <= s.re) (hT : Ne T 0)
    (hDenPos : 0 < K * L)
    (hGap : forall p : SymmetricCompletedZeroIndex chi,
      1 / (K * L) <=
        abs (T - (symmetricCompletedZeroValue p).im)) :
    Ne (chi.LFunction s) 0 := by
  apply LFunction_ne_zero_of_completedZero_ordinate_avoidance
    hchi hPrimitive hsIm hsLower hT
  intro p hEq
  have hGapP := hGap p
  rw [hEq, sub_self, abs_zero] at hGapP
  have hInvPos : 0 < 1 / (K * L) :=
    one_div_pos.mpr hDenPos
  linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_completedZero_norm_inv_sq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      (1 / norm (symmetricCompletedZeroValue p)) ^ 2) := by
  let term : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    (1 / norm (symmetricCompletedZeroValue p)) ^ 2
  let nearTerm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if abs (0 - (symmetricCompletedZeroValue p).im) < 1 then
      term p
    else 0
  let farTerm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if 1 <= abs (0 - (symmetricCompletedZeroValue p).im) then
      term p
    else 0
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (0 - (symmetricCompletedZeroValue p).im) ^ 2)
  have hNearSupport : Function.HasFiniteSupport nearTerm := by
    refine (finite_zeroHeightWindow hchi hPrimitive 0).subset ?_
    intro p hp
    change abs (0 - (symmetricCompletedZeroValue p).im) < 1
    by_contra hNot
    apply hp
    dsimp [nearTerm]
    rw [if_neg hNot]
  have hNearSummable : Summable nearTerm :=
    summable_of_hasFiniteSupport hNearSupport
  have hWeightSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive 0
  have hFarNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= farTerm p := by
    intro p
    dsimp [farTerm]
    by_cases hp : 1 <= abs (0 - (symmetricCompletedZeroValue p).im)
    case pos =>
      rw [if_pos hp]
      exact sq_nonneg (1 / norm (symmetricCompletedZeroValue p))
    case neg =>
      rw [if_neg hp]
  have hFarPointwise : forall p : SymmetricCompletedZeroIndex chi,
      farTerm p <= 2 * weight p := by
    intro p
    have hWeightNonneg : 0 <= weight p := by
      dsimp [weight]
      have hSquareNonneg :
          0 <= (0 - (symmetricCompletedZeroValue p).im) ^ 2 :=
        sq_nonneg (0 - (symmetricCompletedZeroValue p).im)
      have hDenNonneg :
          0 <= 1 + (0 - (symmetricCompletedZeroValue p).im) ^ 2 := by
        linarith
      exact div_nonneg (by norm_num) hDenNonneg
    dsimp [farTerm]
    by_cases hp : 1 <= abs (0 - (symmetricCompletedZeroValue p).im)
    case neg =>
      rw [if_neg hp]
      exact mul_nonneg (by norm_num) hWeightNonneg
    case pos =>
      rw [if_pos hp]
      let rho : Complex := symmetricCompletedZeroValue p
      let d : Real := abs (0 - rho.im)
      have hDOne : 1 <= d := by
        simpa [d, rho] using hp
      have hDPos : 0 < d := lt_of_lt_of_le (by norm_num) hDOne
      have hStrip : Set.Ioo 0 1 rho.re := by
        simpa [rho] using
          symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
      have hRhoNe : Ne rho 0 := by
        intro hRhoZero
        have hRhoRePos := hStrip.1
        rw [hRhoZero] at hRhoRePos
        norm_num at hRhoRePos
      have hNormPos : 0 < norm rho := norm_pos_iff.mpr hRhoNe
      have hDNorm : d <= norm rho := by
        dsimp [d]
        calc
          abs (0 - rho.im) = abs rho.im := by
            rw [zero_sub, abs_neg]
          _ <= norm rho := Complex.abs_im_le_norm rho
      have hInv : 1 / norm rho <= 1 / d :=
        one_div_le_one_div_of_le hDPos hDNorm
      have hTermLeInvSq : term p <= (1 / d) ^ 2 := by
        dsimp [term, rho]
        rw [pow_two, pow_two]
        exact mul_self_le_mul_self
          (div_nonneg (by norm_num) hNormPos.le) hInv
      have hWeightDen : 1 + d ^ 2 <= 2 * d ^ 2 := by
        nlinarith
      have hReciprocal :
          1 / (2 * d ^ 2) <= 1 / (1 + d ^ 2) :=
        one_div_le_one_div_of_le
          (by nlinarith [sq_nonneg d]) hWeightDen
      have hInvSqIdentity :
          (1 / d) ^ 2 = 2 * (1 / (2 * d ^ 2)) := by
        field_simp [ne_of_gt hDPos]
      have hInvSqWeight :
          (1 / d) ^ 2 <= 2 * (1 / (1 + d ^ 2)) := by
        rw [hInvSqIdentity]
        exact mul_le_mul_of_nonneg_left hReciprocal (by norm_num)
      have hDsq : d ^ 2 = (0 - rho.im) ^ 2 := by
        dsimp [d]
        exact sq_abs (0 - rho.im)
      calc
        term p <= (1 / d) ^ 2 := hTermLeInvSq
        _ <= 2 * (1 / (1 + d ^ 2)) := hInvSqWeight
        _ = 2 * weight p := by
          rw [hDsq]
  have hScaledWeightSummable : Summable (fun p => 2 * weight p) :=
    hWeightSummable.mul_left 2
  have hFarSummable : Summable farTerm :=
    Summable.of_nonneg_of_le hFarNonneg hFarPointwise
      hScaledWeightSummable
  have hTermSplit : forall p : SymmetricCompletedZeroIndex chi,
      term p = nearTerm p + farTerm p := by
    intro p
    dsimp [nearTerm, farTerm]
    by_cases hp : abs (0 - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      have hNotFar : Not (1 <=
          abs (0 - (symmetricCompletedZeroValue p).im)) :=
        not_le_of_gt hp
      rw [if_pos hp, if_neg hNotFar, add_zero]
    case neg =>
      have hIsFar : 1 <=
          abs (0 - (symmetricCompletedZeroValue p).im) :=
        le_of_not_gt hp
      rw [if_neg hp, if_pos hIsFar, zero_add]
  have hCombined : Summable (fun p => nearTerm p + farTerm p) :=
    hNearSummable.add hFarSummable
  have hFunction : term = fun p => nearTerm p + farTerm p := by
    funext p
    exact hTermSplit p
  change Summable term
  rw [hFunction]
  exact hCombined
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_completedZero_canonicalTerm
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {z : Complex}
    (hz : forall p : SymmetricCompletedZeroIndex chi,
      Ne z (symmetricCompletedZeroValue p)) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      1 / (z - symmetricCompletedZeroValue p) +
        1 / symmetricCompletedZeroValue p) := by
  let R : Real := max (norm z) 1
  have hRPos : 0 < R :=
    lt_of_lt_of_le (by norm_num) (le_max_right (norm z) 1)
  have hzNormLe : norm z <= R := le_max_left (norm z) 1
  have hInvSq := summable_completedZero_norm_inv_sq hchi hPrimitive
  let majorant : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    (2 * R) * (1 / norm (symmetricCompletedZeroValue p)) ^ 2
  have hMajorant : Summable majorant := by
    simpa [majorant] using hInvSq.mul_left (2 * R)
  refine hMajorant.of_norm_bounded_eventually ?_
  have hTwoRPos : 0 < 2 * R := by nlinarith
  have hInvTwoRPos : 0 < 1 / (2 * R) :=
    div_pos (by norm_num) hTwoRPos
  have hThresholdPos : 0 < (1 / (2 * R)) ^ 2 := by
    rw [pow_two]
    exact mul_pos hInvTwoRPos hInvTwoRPos
  have hSmall :
      Filter.Eventually
        (fun p : SymmetricCompletedZeroIndex chi =>
          (1 / norm (symmetricCompletedZeroValue p)) ^ 2 <
            (1 / (2 * R)) ^ 2)
        Filter.cofinite :=
    hInvSq.tendsto_cofinite_zero.eventually_lt_const hThresholdPos
  have hBig :
      Filter.Eventually
        (fun p : SymmetricCompletedZeroIndex chi =>
          2 * R < norm (symmetricCompletedZeroValue p))
        Filter.cofinite := by
    refine hSmall.mono ?_
    intro p hp
    let rho : Complex := symmetricCompletedZeroValue p
    have hStrip : Set.Ioo 0 1 rho.re := by
      simpa [rho] using
        symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
    have hRhoNe : Ne rho 0 := by
      intro hRhoZero
      have hRhoRePos := hStrip.1
      rw [hRhoZero] at hRhoRePos
      norm_num at hRhoRePos
    have hRhoNormPos : 0 < norm rho := norm_pos_iff.mpr hRhoNe
    by_contra hNot
    have hNormLe : norm rho <= 2 * R := le_of_not_gt hNot
    have hInvLower : 1 / (2 * R) <= 1 / norm rho :=
      one_div_le_one_div_of_le hRhoNormPos hNormLe
    have hSquareLower :
        (1 / (2 * R)) ^ 2 <= (1 / norm rho) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self hInvTwoRPos.le hInvLower
    have hpAscii :
        (1 / norm rho) ^ 2 < (1 / (2 * R)) ^ 2 := by
      simpa [rho] using hp
    exact (not_le_of_gt hpAscii) hSquareLower
  refine hBig.mono ?_
  intro p hp
  let rho : Complex := symmetricCompletedZeroValue p
  have hStrip : Set.Ioo 0 1 rho.re := by
    simpa [rho] using
      symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
  have hRhoNe : Ne rho 0 := by
    intro hRhoZero
    have hRhoRePos := hStrip.1
    rw [hRhoZero] at hRhoRePos
    norm_num at hRhoRePos
  have hzRho : Ne z rho := by
    simpa [rho] using hz p
  have hzSubNe : Ne (z - rho) 0 := sub_ne_zero.mpr hzRho
  have hTerm :
      1 / (z - rho) + 1 / rho = z / (rho * (z - rho)) := by
    field_simp [hRhoNe, hzSubNe]
    ring
  have hTriangle : norm rho <= norm z + norm (z - rho) := by
    have hRhoIdentity : z - (z - rho) = rho := by ring
    calc
      norm rho = norm (z - (z - rho)) :=
        congrArg norm (Eq.symm hRhoIdentity)
      _ <= norm z + norm (z - rho) := norm_sub_le z (z - rho)
  have hzSubLower : norm rho / 2 <= norm (z - rho) := by
    nlinarith
  have hRhoNormPos : 0 < norm rho := norm_pos_iff.mpr hRhoNe
  have hzSubNormPos : 0 < norm (z - rho) :=
    norm_pos_iff.mpr hzSubNe
  have hBasePos : 0 < norm rho * (norm rho / 2) :=
    mul_pos hRhoNormPos (div_pos hRhoNormPos (by norm_num))
  have hDenLower :
      norm rho * (norm rho / 2) <=
        norm rho * norm (z - rho) :=
    mul_le_mul_of_nonneg_left hzSubLower hRhoNormPos.le
  have hNorm :
      norm (1 / (z - rho) + 1 / rho) <=
        (2 * R) * (1 / norm rho) ^ 2 := by
    rw [hTerm, Complex.norm_div, Complex.norm_mul]
    calc
      norm z / (norm rho * norm (z - rho)) <=
          norm z / (norm rho * (norm rho / 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg z) hBasePos hDenLower
      _ <= R / (norm rho * (norm rho / 2)) :=
        div_le_div_of_nonneg_right hzNormLe hBasePos.le
      _ = (2 * R) * (1 / norm rho) ^ 2 := by
        field_simp [hRhoNormPos.ne']
  simpa [majorant, rho] using hNorm
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem logDeriv_LFunction_eq_reference_add_zero_difference
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex}
    (hLFunctionNe : Ne (chi.LFunction s) 0)
    (hGammaNe : Ne (chi.gammaFactor s) 0)
    (hGammaDifferentiable : DifferentiableAt Complex chi.gammaFactor s)
    (T : Real) :
    logDeriv chi.LFunction s =
      logDeriv chi.LFunction
          (((2 : Real) : Complex) + (T : Complex) * Complex.I) -
        logDeriv chi.gammaFactor s +
        logDeriv chi.gammaFactor
          (((2 : Real) : Complex) + (T : Complex) * Complex.I) +
        (tsum fun p : SymmetricCompletedZeroIndex chi =>
          1 / (s - symmetricCompletedZeroValue p) -
            1 / (((2 : Real) : Complex) +
              (T : Complex) * Complex.I -
                symmetricCompletedZeroValue p)) := by
  let w : Complex :=
    ((2 : Real) : Complex) + (T : Complex) * Complex.I
  let canonicalAt :
      Complex -> SymmetricCompletedZeroIndex chi -> Complex :=
    fun z p =>
      1 / (z - symmetricCompletedZeroValue p) +
        1 / symmetricCompletedZeroValue p
  have hwRe : w.re = 2 := by
    simp [w, Complex.mul_re]
  have hwRight : 1 < w.re := by
    rw [hwRe]
    norm_num
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hCompletedValue :=
    chi.LFunction_eq_completed_div_gammaFactor s (Or.inr hNNeOne)
  have hCompletedNe : Ne (chi.completedLFunction s) 0 := by
    intro hCompletedZero
    apply hLFunctionNe
    rw [hCompletedValue, hCompletedZero]
    simp
  have hNCast : Ne (N : Complex) 0 := by
    norm_num [NeZero.ne N]
  have hNormalizationNe : Ne ((N : Complex) ^ (s / 2)) 0 := by
    simp [hNCast]
  have hSymmetricNe : Ne (symmetricCompletedLFunction chi s) 0 := by
    unfold symmetricCompletedLFunction
    exact mul_ne_zero hNormalizationNe hCompletedNe
  have hAwayS : forall p : SymmetricCompletedZeroIndex chi,
      Ne s (symmetricCompletedZeroValue p) := by
    intro p hEqual
    apply hSymmetricNe
    rw [hEqual]
    exact symmetricCompletedZeroValue_apply_eq_zero hchi p
  have hAwayW : forall p : SymmetricCompletedZeroIndex chi,
      Ne w (symmetricCompletedZeroValue p) := by
    intro p hEqual
    have hUpper : (symmetricCompletedZeroValue p).re < 1 :=
      (symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p).2
    rw [Eq.symm hEqual, hwRe] at hUpper
    norm_num at hUpper
  choose B hB _hBUnique using
    existsUnique_symmetricCompletedLFunction_hadamardConstant
      hchi hPrimitive
  have hHadamardS :
      logDeriv (symmetricCompletedLFunction chi) s =
        B + tsum (canonicalAt s) := by
    have hRaw :=
      logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
        hchi hPrimitive hB
        (by simpa [symmetricCompletedZeroValue] using hAwayS)
    simpa [canonicalAt, symmetricCompletedZeroValue] using hRaw
  have hHadamardW :
      logDeriv (symmetricCompletedLFunction chi) w =
        B + tsum (canonicalAt w) := by
    have hRaw :=
      logDeriv_symmetricCompletedLFunction_eq_hadamardConstant_add_tsum
        hchi hPrimitive hB
        (by simpa [symmetricCompletedZeroValue] using hAwayW)
    simpa [canonicalAt, symmetricCompletedZeroValue] using hRaw
  have hSummableS : Summable (canonicalAt s) := by
    simpa [canonicalAt] using
      summable_completedZero_canonicalTerm hchi hPrimitive hAwayS
  have hSummableW : Summable (canonicalAt w) := by
    simpa [canonicalAt] using
      summable_completedZero_canonicalTerm hchi hPrimitive hAwayW
  have hTsumDifference :
      tsum (canonicalAt s) - tsum (canonicalAt w) =
        (tsum fun p : SymmetricCompletedZeroIndex chi =>
          1 / (s - symmetricCompletedZeroValue p) -
            1 / (w - symmetricCompletedZeroValue p)) := by
    calc
      tsum (canonicalAt s) - tsum (canonicalAt w) =
          tsum (fun p : SymmetricCompletedZeroIndex chi =>
            canonicalAt s p - canonicalAt w p) :=
        Eq.symm (hSummableS.tsum_sub hSummableW)
      _ = tsum (fun p : SymmetricCompletedZeroIndex chi =>
          1 / (s - symmetricCompletedZeroValue p) -
            1 / (w - symmetricCompletedZeroValue p)) :=
        tsum_congr (fun p => by
          dsimp [canonicalAt]
          ring)
  have hProductS :
      logDeriv (symmetricCompletedLFunction chi) s =
        (Real.log N : Complex) / 2 +
          (logDeriv chi.LFunction s +
            logDeriv chi.gammaFactor s) :=
    logDeriv_symmetricCompletedLFunction_eq_three_factors_of_regular
      hchi hLFunctionNe hGammaNe hGammaDifferentiable
  have hProductW :
      logDeriv (symmetricCompletedLFunction chi) w =
        (Real.log N : Complex) / 2 +
          (logDeriv chi.LFunction w +
            logDeriv chi.gammaFactor w) :=
    logDeriv_symmetricCompletedLFunction_eq_three_factors hchi hwRight
  have hReference :
      B + tsum (canonicalAt w) - (Real.log N : Complex) / 2 -
          logDeriv chi.gammaFactor w =
        logDeriv chi.LFunction w := by
    calc
      B + tsum (canonicalAt w) - (Real.log N : Complex) / 2 -
          logDeriv chi.gammaFactor w =
        logDeriv (symmetricCompletedLFunction chi) w -
            (Real.log N : Complex) / 2 -
          logDeriv chi.gammaFactor w := by
            rw [hHadamardW]
      _ = logDeriv chi.LFunction w := by
        rw [hProductW]
        ring
  rw [show
      (((2 : Real) : Complex) + (T : Complex) * Complex.I) = w by rfl]
  calc
    logDeriv chi.LFunction s =
        logDeriv (symmetricCompletedLFunction chi) s -
            (Real.log N : Complex) / 2 -
          logDeriv chi.gammaFactor s := by
      rw [hProductS]
      ring
    _ = B + tsum (canonicalAt s) - (Real.log N : Complex) / 2 -
          logDeriv chi.gammaFactor s := by
      rw [hHadamardS]
    _ =
        (B + tsum (canonicalAt w) - (Real.log N : Complex) / 2 -
            logDeriv chi.gammaFactor w) -
          logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w +
          (tsum (canonicalAt s) - tsum (canonicalAt w)) := by
      ring
    _ = logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w +
          (tsum (canonicalAt s) - tsum (canonicalAt w)) := by
      rw [hReference]
    _ = logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w +
          (tsum fun p : SymmetricCompletedZeroIndex chi =>
            1 / (s - symmetricCompletedZeroValue p) -
              1 / (w - symmetricCompletedZeroValue p)) := by
      rw [hTsumDifference]
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem norm_horizontal_reciprocal_difference_le
    {s rho : Complex} {T : Real}
    (hsIm : s.im = T)
    (hsLower : -(1 : Real) / 2 <= s.re)
    (hsUpper : s.re <= 2)
    (hFar : 1 <= abs (T - rho.im)) :
    norm (1 / (s - rho) -
      1 / (((2 : Real) : Complex) + (T : Complex) * Complex.I - rho)) <=
        6 * (1 / (1 + (T - rho.im) ^ 2)) := by
  let w : Complex :=
    ((2 : Real) : Complex) + (T : Complex) * Complex.I
  let d : Real := abs (T - rho.im)
  have hDOne : 1 <= d := by
    simpa [d] using hFar
  have hDPos : 0 < d := lt_of_lt_of_le (by norm_num) hDOne
  have hGapNe : Ne (T - rho.im) 0 := by
    intro hGapZero
    rw [hGapZero, abs_zero] at hFar
    norm_num at hFar
  have hwIm : w.im = T := by
    simp [w, Complex.mul_im]
  have hwRe : w.re = 2 := by
    simp [w, Complex.mul_re]
  have hsDenNe : Ne (s - rho) 0 := by
    intro hZero
    apply hGapNe
    have hImZero := congrArg Complex.im hZero
    simpa [Complex.sub_im, hsIm] using hImZero
  have hwDenNe : Ne (w - rho) 0 := by
    intro hZero
    apply hGapNe
    have hImZero := congrArg Complex.im hZero
    simpa [Complex.sub_im, hwIm] using hImZero
  have hIdentity :
      1 / (s - rho) - 1 / (w - rho) =
        (w - s) / ((s - rho) * (w - rho)) := by
    simp only [one_div]
    rw [inv_sub_inv hsDenNe hwDenNe]
    ring
  have hwSub : w - s = ((2 - s.re : Real) : Complex) := by
    exact Complex.ext (by simp [hwRe]) (by simp [hwIm, hsIm])
  have hNumerator : norm (w - s) <= (3 : Real) := by
    rw [hwSub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hsDenLower : d <= norm (s - rho) := by
    dsimp [d]
    calc
      abs (T - rho.im) = abs (s - rho).im := by
        rw [Complex.sub_im, hsIm]
      _ <= norm (s - rho) := Complex.abs_im_le_norm (s - rho)
  have hwDenLower : d <= norm (w - rho) := by
    dsimp [d]
    calc
      abs (T - rho.im) = abs (w - rho).im := by
        rw [Complex.sub_im, hwIm]
      _ <= norm (w - rho) := Complex.abs_im_le_norm (w - rho)
  have hDenLower :
      d * d <= norm (s - rho) * norm (w - rho) :=
    mul_le_mul hsDenLower hwDenLower (le_of_lt hDPos)
      (norm_nonneg (s - rho))
  have hRaw :
      norm ((w - s) / ((s - rho) * (w - rho))) <=
        3 / (d * d) := by
    rw [Complex.norm_div, Complex.norm_mul]
    calc
      norm (w - s) / (norm (s - rho) * norm (w - rho)) <=
          norm (w - s) / (d * d) :=
        div_le_div_of_nonneg_left (norm_nonneg (w - s))
          (mul_pos hDPos hDPos) hDenLower
      _ <= 3 / (d * d) :=
        div_le_div_of_nonneg_right hNumerator
          (mul_nonneg hDPos.le hDPos.le)
  have hWeightDen : 1 + d ^ 2 <= 2 * d ^ 2 := by
    nlinarith
  have hReciprocal :
      1 / (2 * d ^ 2) <= 1 / (1 + d ^ 2) :=
    one_div_le_one_div_of_le (by nlinarith [sq_nonneg d]) hWeightDen
  have hThree :
      3 / (d * d) = 6 * (1 / (2 * d ^ 2)) := by
    field_simp [ne_of_gt hDPos]
    ring
  have hWeight :
      3 / (d * d) <= 6 * (1 / (1 + d ^ 2)) := by
    rw [hThree]
    exact mul_le_mul_of_nonneg_left hReciprocal (by norm_num)
  rw [show
      (((2 : Real) : Complex) + (T : Complex) * Complex.I) = w by rfl]
  rw [hIdentity]
  simpa [d] using hRaw.trans hWeight
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_tsum_norm_horizontal_reciprocal_difference_far_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T : Real} {s : Complex},
              s.im = T ->
              -(1 : Real) / 2 <= s.re ->
              s.re <= 2 ->
                (tsum fun p : SymmetricCompletedZeroIndex chi =>
                  if 1 <= abs (T - (symmetricCompletedZeroValue p).im) then
                    norm (1 / (s - symmetricCompletedZeroValue p) -
                      1 / (((2 : Real) : Complex) +
                        (T : Complex) * Complex.I -
                          symmetricCompletedZeroValue p))
                  else 0) <=
                    C * (Real.log N + Real.log (abs T + 2))) := by
  choose C hCPos hWeightBound using exists_tsum_zero_vertical_weight_le
  refine Exists.intro (6 * C) (And.intro (by nlinarith) ?_)
  intro N inst hN chi hchi hPrimitive T s hsIm hsLower hsUpper
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)
  let farTerm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if 1 <= abs (T - (symmetricCompletedZeroValue p).im) then
      norm (1 / (s - symmetricCompletedZeroValue p) -
        1 / (((2 : Real) : Complex) + (T : Complex) * Complex.I -
          symmetricCompletedZeroValue p))
    else 0
  have hWeightSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive T
  have hFarTermNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= farTerm p := by
    intro p
    dsimp [farTerm]
    by_cases hp : 1 <= abs (T - (symmetricCompletedZeroValue p).im)
    case pos =>
      rw [if_pos hp]
      exact norm_nonneg _
    case neg =>
      rw [if_neg hp]
  have hPointwise : forall p : SymmetricCompletedZeroIndex chi,
      farTerm p <= 6 * weight p := by
    intro p
    dsimp [farTerm, weight]
    by_cases hp : 1 <= abs (T - (symmetricCompletedZeroValue p).im)
    case pos =>
      rw [if_pos hp]
      exact
        BombieriVinogradov.ComplexAnalysis.norm_horizontal_reciprocal_difference_le
          hsIm hsLower hsUpper hp
    case neg =>
      rw [if_neg hp]
      have hDenNonneg :
          0 <= 1 + (T - (symmetricCompletedZeroValue p).im) ^ 2 := by
        nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)]
      exact mul_nonneg (by norm_num)
        (div_nonneg (by norm_num) hDenNonneg)
  have hScaledWeightSummable : Summable (fun p => 6 * weight p) :=
    hWeightSummable.mul_left 6
  have hFarTermSummable : Summable farTerm :=
    Summable.of_nonneg_of_le hFarTermNonneg hPointwise
      hScaledWeightSummable
  have hWeightAtT :
      tsum weight <=
        C * (Real.log N + Real.log (abs T + 2)) := by
    simpa [weight] using hWeightBound hN hchi hPrimitive T
  change tsum farTerm <=
    6 * C * (Real.log N + Real.log (abs T + 2))
  calc
    tsum farTerm <= tsum (fun p => 6 * weight p) :=
      hFarTermSummable.tsum_le_tsum hPointwise hScaledWeightSummable
    _ = 6 * tsum weight := hWeightSummable.tsum_mul_left 6
    _ <= 6 * (C * (Real.log N + Real.log (abs T + 2))) :=
      mul_le_mul_of_nonneg_left hWeightAtT (by norm_num)
    _ = 6 * C * (Real.log N + Real.log (abs T + 2)) := by
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_tsum_norm_reference_reciprocal_near_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real,
              (tsum fun p : SymmetricCompletedZeroIndex chi =>
                if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
                  norm (1 / (((2 : Real) : Complex) +
                    (T : Complex) * Complex.I -
                      symmetricCompletedZeroValue p))
                else 0) <=
                  C * (Real.log N + Real.log (abs T + 2))) := by
  choose C hCPos hCount using exists_ncard_zeroHeightWindow_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T
  have hWindowData := hCount hN hchi hPrimitive T
  have hFinite := hWindowData.1
  have hCardBound := hWindowData.2
  let nearTerm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      norm (1 / (((2 : Real) : Complex) +
        (T : Complex) * Complex.I - symmetricCompletedZeroValue p))
    else 0
  change tsum nearTerm <=
    C * (Real.log N + Real.log (abs T + 2))
  rw [tsum_eq_sum (fun p hpOutside => by
    dsimp [nearTerm]
    rw [if_neg]
    intro hpNear
    apply hpOutside
    apply (hFinite.mem_toFinset).mpr
    change abs (T - (symmetricCompletedZeroValue p).im) < 1
    exact hpNear)]
  calc
    Finset.sum hFinite.toFinset nearTerm <=
        Finset.sum hFinite.toFinset (fun _ => (1 : Real)) :=
      Finset.sum_le_sum (fun p hp => by
        have hpWindow := (hFinite.mem_toFinset).mp hp
        change abs (T - (symmetricCompletedZeroValue p).im) < 1
          at hpWindow
        dsimp [nearTerm]
        rw [if_pos hpWindow]
        have hZeroReUpper : (symmetricCompletedZeroValue p).re < 1 :=
          (symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p).2
        have hExactRe :
            ((((2 : Real) : Complex) +
              (T : Complex) * Complex.I -
                symmetricCompletedZeroValue p)).re =
              2 - (symmetricCompletedZeroValue p).re := by
          norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re]
        have hDenRe :
            1 < ((((2 : Real) : Complex) +
              (T : Complex) * Complex.I -
                symmetricCompletedZeroValue p)).re := by
          rw [hExactRe]
          linarith
        have hNormLower :
            1 <= norm (((2 : Real) : Complex) +
              (T : Complex) * Complex.I -
                symmetricCompletedZeroValue p) := by
          have hAbsRe :
              1 <= abs ((((2 : Real) : Complex) +
                (T : Complex) * Complex.I -
                  symmetricCompletedZeroValue p)).re := by
            rw [abs_of_pos (lt_trans (by norm_num) hDenRe)]
            exact hDenRe.le
          exact hAbsRe.trans (Complex.abs_re_le_norm _)
        calc
          norm (1 / (((2 : Real) : Complex) +
              (T : Complex) * Complex.I -
                symmetricCompletedZeroValue p)) =
              1 / norm (((2 : Real) : Complex) +
                (T : Complex) * Complex.I -
                  symmetricCompletedZeroValue p) := by
            rw [norm_div, norm_one]
          _ <= 1 / (1 : Real) :=
            one_div_le_one_div_of_le (by norm_num) hNormLower
          _ = 1 := by norm_num)
    _ = (hFinite.toFinset.card : Real) := by simp
    _ = ((zeroHeightWindow (chi := chi) T).ncard : Real) := by
      rw [Set.ncard_eq_toFinset_card _ hFinite]
    _ <= C * (Real.log N + Real.log (abs T + 2)) := hCardBound
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_nearZero_reciprocal
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) (s : Complex) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
        1 / (s - symmetricCompletedZeroValue p)
      else 0) := by
  let nearTarget : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      1 / (s - symmetricCompletedZeroValue p)
    else 0
  have hWindowFinite :
      Set.Finite (zeroHeightWindow (chi := chi) T) :=
    finite_zeroHeightWindow hchi hPrimitive T
  have hSupportFinite : Set.Finite (Function.support nearTarget) := by
    refine hWindowFinite.subset ?_
    intro p hpSupport
    change abs (T - (symmetricCompletedZeroValue p).im) < 1
    by_contra hpNotNear
    apply hpSupport
    dsimp [nearTarget]
    rw [if_neg hpNotNear]
  simpa [nearTarget] using summable_of_hasFiniteSupport hSupportFinite
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_completedZero_reciprocalDifference
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s w : Complex}
    (hsAway : forall p : SymmetricCompletedZeroIndex chi,
      Ne s (symmetricCompletedZeroValue p))
    (hwAway : forall p : SymmetricCompletedZeroIndex chi,
      Ne w (symmetricCompletedZeroValue p)) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      1 / (s - symmetricCompletedZeroValue p) -
        1 / (w - symmetricCompletedZeroValue p)) := by
  have hsCanonical :=
    summable_completedZero_canonicalTerm hchi hPrimitive hsAway
  have hwCanonical :=
    summable_completedZero_canonicalTerm hchi hPrimitive hwAway
  have hDifference := hsCanonical.sub hwCanonical
  refine hDifference.congr ?_
  intro p
  ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_norm_tsum_zeroDifference_sub_near_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T : Real} {s : Complex},
              s.im = T ->
              -(1 : Real) / 2 <= s.re ->
              s.re <= 2 ->
              (forall p : SymmetricCompletedZeroIndex chi,
                Ne s (symmetricCompletedZeroValue p)) ->
                norm (
                  (tsum fun p : SymmetricCompletedZeroIndex chi =>
                    1 / (s - symmetricCompletedZeroValue p) -
                      1 / (((2 : Real) : Complex) +
                        (T : Complex) * Complex.I -
                          symmetricCompletedZeroValue p)) -
                  (tsum fun p : SymmetricCompletedZeroIndex chi =>
                    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
                      1 / (s - symmetricCompletedZeroValue p)
                    else 0)) <=
                      C * (Real.log N + Real.log (abs T + 2))) := by
  choose CNear hCNearPos hNear using
    exists_tsum_norm_reference_reciprocal_near_le
  choose CFar hCFarPos hFar using
    exists_tsum_norm_horizontal_reciprocal_difference_far_le
  refine Exists.intro (CNear + CFar)
    (And.intro (add_pos hCNearPos hCFarPos) ?_)
  intro N inst hN chi hchi hPrimitive T s hsIm hsLower hsUpper hsAway
  let w : Complex :=
    ((2 : Real) : Complex) + (T : Complex) * Complex.I
  let zeroDiff : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    1 / (s - symmetricCompletedZeroValue p) -
      1 / (w - symmetricCompletedZeroValue p)
  let nearTarget : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      1 / (s - symmetricCompletedZeroValue p)
    else 0
  let remTerm : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    zeroDiff p - nearTarget p
  let nearNorm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      norm (1 / (w - symmetricCompletedZeroValue p))
    else 0
  let farNorm : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    if 1 <= abs (T - (symmetricCompletedZeroValue p).im) then
      norm (1 / (s - symmetricCompletedZeroValue p) -
        1 / (w - symmetricCompletedZeroValue p))
    else 0
  have hwRe : w.re = 2 := by
    simp [w, Complex.mul_re]
  have hwAway : forall p : SymmetricCompletedZeroIndex chi,
      Ne w (symmetricCompletedZeroValue p) := by
    intro p hEqual
    have hUpper : (symmetricCompletedZeroValue p).re < 1 :=
      (symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p).2
    rw [Eq.symm hEqual, hwRe] at hUpper
    norm_num at hUpper
  have hZeroDiffSummable : Summable zeroDiff := by
    simpa [zeroDiff] using
      summable_completedZero_reciprocalDifference
        hchi hPrimitive hsAway hwAway
  have hNearTargetSummable : Summable nearTarget := by
    simpa [nearTarget] using
      summable_nearZero_reciprocal hchi hPrimitive T s
  have hRemSummable : Summable remTerm := by
    simpa [remTerm] using hZeroDiffSummable.sub hNearTargetSummable
  have hNearNormNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= nearNorm p := by
    intro p
    by_cases hp : abs (T - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      dsimp [nearNorm]
      rw [if_pos hp]
      exact norm_nonneg _
    case neg =>
      dsimp [nearNorm]
      rw [if_neg hp]
  have hFarNormNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= farNorm p := by
    intro p
    by_cases hp : 1 <= abs (T - (symmetricCompletedZeroValue p).im)
    case pos =>
      dsimp [farNorm]
      rw [if_pos hp]
      exact norm_nonneg _
    case neg =>
      dsimp [farNorm]
      rw [if_neg hp]
  have hNormSplit : forall p : SymmetricCompletedZeroIndex chi,
      norm (remTerm p) = nearNorm p + farNorm p := by
    intro p
    by_cases hpNear : abs (T - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      have hpFar : Not (1 <= abs (T -
          (symmetricCompletedZeroValue p).im)) :=
        not_le_of_gt hpNear
      have hAlgebra :
          (1 / (s - symmetricCompletedZeroValue p) -
              1 / (w - symmetricCompletedZeroValue p)) -
            1 / (s - symmetricCompletedZeroValue p) =
              -(1 / (w - symmetricCompletedZeroValue p)) := by
        ring
      dsimp [remTerm, zeroDiff, nearTarget, nearNorm, farNorm]
      rw [if_pos hpNear, if_neg hpFar, hAlgebra, norm_neg, add_zero]
      rw [if_pos hpNear]
    case neg =>
      have hpFar : 1 <= abs (T -
          (symmetricCompletedZeroValue p).im) :=
        le_of_not_gt hpNear
      dsimp [remTerm, zeroDiff, nearTarget, nearNorm, farNorm]
      rw [if_neg hpNear, if_pos hpFar, sub_zero]
      rw [if_neg hpNear, zero_add]
  have hRemNormSummable : Summable (fun p => norm (remTerm p)) :=
    hRemSummable.norm
  have hNearNormLe : forall p : SymmetricCompletedZeroIndex chi,
      nearNorm p <= norm (remTerm p) := by
    intro p
    calc
      nearNorm p <= nearNorm p + farNorm p :=
        le_add_of_nonneg_right (hFarNormNonneg p)
      _ = norm (remTerm p) := Eq.symm (hNormSplit p)
  have hFarNormLe : forall p : SymmetricCompletedZeroIndex chi,
      farNorm p <= norm (remTerm p) := by
    intro p
    calc
      farNorm p <= nearNorm p + farNorm p :=
        le_add_of_nonneg_left (hNearNormNonneg p)
      _ = norm (remTerm p) := Eq.symm (hNormSplit p)
  have hNearNormSummable : Summable nearNorm :=
    Summable.of_nonneg_of_le hNearNormNonneg hNearNormLe hRemNormSummable
  have hFarNormSummable : Summable farNorm :=
    Summable.of_nonneg_of_le hFarNormNonneg hFarNormLe hRemNormSummable
  have hNearBound :
      tsum nearNorm <=
        CNear * (Real.log N + Real.log (abs T + 2)) := by
    simpa [nearNorm, w] using hNear hN hchi hPrimitive T
  have hFarBound :
      tsum farNorm <=
        CFar * (Real.log N + Real.log (abs T + 2)) := by
    simpa [farNorm, w] using
      hFar hN hchi hPrimitive hsIm hsLower hsUpper
  have hTsumDifference :
      tsum remTerm = tsum zeroDiff - tsum nearTarget :=
    hZeroDiffSummable.tsum_sub hNearTargetSummable
  change norm (tsum zeroDiff - tsum nearTarget) <=
    (CNear + CFar) * (Real.log N + Real.log (abs T + 2))
  rw [Eq.symm hTsumDifference]
  calc
    norm (tsum remTerm) <=
        tsum (fun p => norm (remTerm p)) :=
      norm_tsum_le_tsum_norm hRemNormSummable
    _ = tsum (fun p => nearNorm p + farNorm p) :=
      tsum_congr hNormSplit
    _ = tsum nearNorm + tsum farNorm :=
      hNearNormSummable.tsum_add hFarNormSummable
    _ <= CNear * (Real.log N + Real.log (abs T + 2)) +
        CFar * (Real.log N + Real.log (abs T + 2)) :=
      add_le_add hNearBound hFarBound
    _ = (CNear + CFar) *
        (Real.log N + Real.log (abs T + 2)) := by
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem ne_symmetricCompletedZeroValue_of_LFunction_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) {s : Complex}
    (hLFunctionNe : Ne (chi.LFunction s) 0) :
    forall p : SymmetricCompletedZeroIndex chi,
      Ne s (symmetricCompletedZeroValue p) := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hCompletedValue :=
    chi.LFunction_eq_completed_div_gammaFactor s (Or.inr hNNeOne)
  have hCompletedNe : Ne (chi.completedLFunction s) 0 := by
    intro hCompletedZero
    apply hLFunctionNe
    rw [hCompletedValue, hCompletedZero]
    simp
  have hNCast : Ne (N : Complex) 0 := by
    norm_num [NeZero.ne N]
  have hNormalizationNe : Ne ((N : Complex) ^ (s / 2)) 0 := by
    simp [hNCast]
  have hSymmetricNe : Ne (symmetricCompletedLFunction chi s) 0 := by
    unfold symmetricCompletedLFunction
    exact mul_ne_zero hNormalizationNe hCompletedNe
  intro p hEqual
  apply hSymmetricNe
  rw [hEqual]
  exact symmetricCompletedZeroValue_apply_eq_zero hchi p
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_even_horizontal_strip :
    exists C : Real, And (0 < C)
      (forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Even chi ->
          forall {s : Complex},
            -(1 : Real) / 2 <= s.re ->
            s.re <= 2 ->
            2 <= abs s.im ->
              norm (logDeriv chi.gammaFactor s) <=
                C * Real.log (abs s.im + 2)) := by
  choose D hDPos hD using
    Complex.exists_norm_digamma_le_log
      (a := (3 : Real) / 4) (b := 2) (by norm_num)
  have hLogFourPos : 0 < Real.log 4 :=
    Real.log_pos (by norm_num)
  let E : Real := D + 1 / Real.log 4
  have hEPos : 0 < E := by
    dsimp [E]
    positivity
  let C : Real := Real.log Real.pi / Real.log 2 + E
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hEven s hsLower hsUpper hsIm
  have hsNegOne : -1 < s.re := by
    linarith
  have hs0 : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsIm
    norm_num at hsIm
  have hFormula :
      logDeriv chi.gammaFactor s =
        -(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma (s / 2) :=
    logDeriv_gammaFactor_of_even_of_neg_one_lt_re_of_ne_zero
      hEven hsNegOne hs0
  have hRecurrence :=
    Complex.digamma_apply_add_one (s / 2)
      (half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hsNegOne hs0)
  have hShift : s / 2 + 1 = (s + 2) / 2 := by
    ring
  rw [hShift] at hRecurrence
  have hDigammaIdentity :
      Complex.digamma (s / 2) =
        Complex.digamma ((s + 2) / 2) - Inv.inv (s / 2) := by
    rw [hRecurrence]
    ring
  have hShiftLower :
      (3 : Real) / 4 <= ((s + 2) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hShiftUpper :
      ((s + 2) / 2).re <= 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hShiftedDigamma :
      norm (Complex.digamma ((s + 2) / 2)) <=
        D * Real.log (abs ((s + 2) / 2).im + 2) :=
    hD ((s + 2) / 2) hShiftLower hShiftUpper
  have hShiftIm : ((s + 2) / 2).im = (s / 2).im := by
    simp
  have hScale :
      Real.log (abs ((s + 2) / 2).im + 2) <=
        Real.log (abs s.im + 2) := by
    rw [hShiftIm]
    exact log_abs_im_div_two_add_two_le s
  have hShiftedDigammaLog :
      norm (Complex.digamma ((s + 2) / 2)) <=
        D * Real.log (abs s.im + 2) :=
    hShiftedDigamma.trans
      (mul_le_mul_of_nonneg_left hScale hDPos.le)
  have hHalfIm : abs (s / 2).im = abs s.im / 2 := by
    rw [Complex.div_ofNat_im, abs_div]
    norm_num
  have hHalfImLower : 1 <= abs (s / 2).im := by
    rw [hHalfIm]
    linarith
  have hHalfNormLower : 1 <= norm (s / 2) :=
    hHalfImLower.trans (Complex.abs_im_le_norm (s / 2))
  have hInv : norm (Inv.inv (s / 2)) <= (1 : Real) := by
    calc
      norm (Inv.inv (s / 2)) = Inv.inv (norm (s / 2)) := by
        rw [norm_inv]
      _ = 1 / norm (s / 2) := by rw [one_div]
      _ <= 1 / (1 : Real) :=
        one_div_le_one_div_of_le (by norm_num) hHalfNormLower
      _ = 1 := by norm_num
  have hLogFourLower :
      Real.log 4 <= Real.log (abs s.im + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hOneAbsorb :
      (1 : Real) <=
        (1 / Real.log 4) * Real.log (abs s.im + 2) := by
    calc
      (1 : Real) = (1 / Real.log 4) * Real.log 4 := by
        field_simp
      _ <= (1 / Real.log 4) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_left hLogFourLower
          (div_nonneg (by norm_num) hLogFourPos.le)
  have hDigammaLog :
      norm (Complex.digamma (s / 2)) <=
        E * Real.log (abs s.im + 2) := by
    rw [hDigammaIdentity]
    calc
      norm (Complex.digamma ((s + 2) / 2) - Inv.inv (s / 2)) <=
          norm (Complex.digamma ((s + 2) / 2)) +
            norm (Inv.inv (s / 2)) :=
        norm_sub_le _ _
      _ <= D * Real.log (abs s.im + 2) + 1 :=
        add_le_add hShiftedDigammaLog hInv
      _ <= D * Real.log (abs s.im + 2) +
          (1 / Real.log 4) * Real.log (abs s.im + 2) :=
        add_le_add le_rfl hOneAbsorb
      _ = E * Real.log (abs s.im + 2) := by
        dsimp [E]
        ring
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hEPos hFormula hDigammaLog
  simpa [C] using hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_odd_horizontal_strip :
    exists C : Real, And (0 < C)
      (forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Odd chi ->
          forall {s : Complex},
            -(1 : Real) / 2 <= s.re ->
            s.re <= 2 ->
            2 <= abs s.im ->
              norm (logDeriv chi.gammaFactor s) <=
                C * Real.log (abs s.im + 2)) := by
  choose D hDPos hD using
    Complex.exists_norm_digamma_le_log
      (a := (1 : Real) / 4) (b := (3 : Real) / 2) (by norm_num)
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hOdd s hsLower hsUpper _hsIm
  have hsNegOne : -1 < s.re := by
    linarith
  have hArgumentLower :
      (1 : Real) / 4 <= ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hArgumentUpper :
      ((s + 1) / 2).re <= (3 : Real) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hDigamma :
      norm (Complex.digamma ((s + 1) / 2)) <=
        D * Real.log (abs ((s + 1) / 2).im + 2) :=
    hD ((s + 1) / 2) hArgumentLower hArgumentUpper
  have hDigammaLog :
      norm (Complex.digamma ((s + 1) / 2)) <=
        D * Real.log (abs s.im + 2) :=
    hDigamma.trans
      (mul_le_mul_of_nonneg_left
        (log_abs_im_add_one_div_two_add_two_le s) hDPos.le)
  have hFormula :
      logDeriv chi.gammaFactor s =
        -(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma ((s + 1) / 2) :=
    logDeriv_gammaFactor_of_odd_of_neg_one_lt_re hOdd hsNegOne
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos hFormula hDigammaLog
  simpa [C] using hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_horizontal_strip_le_log :
    exists C : Real, And (0 < C)
      (forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        -(1 : Real) / 2 <= s.re ->
        s.re <= 2 ->
        2 <= abs s.im ->
          norm (logDeriv chi.gammaFactor s) <=
            C * Real.log (abs s.im + 2)) := by
  choose Ceven hCevenPos hCeven using
    exists_norm_logDeriv_gammaFactor_le_log_of_even_horizontal_strip
  choose Codd hCoddPos hCodd using
    exists_norm_logDeriv_gammaFactor_le_log_of_odd_horizontal_strip
  refine Exists.intro (Ceven + Codd)
    (And.intro (add_pos hCevenPos hCoddPos) ?_)
  intro N chi s hsLower hsUpper hsIm
  have hLogNonneg : 0 <= Real.log (abs s.im + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  cases chi.even_or_odd with
  | inl hEven =>
    calc
      norm (logDeriv chi.gammaFactor s) <=
          Ceven * Real.log (abs s.im + 2) :=
        hCeven hEven hsLower hsUpper hsIm
      _ <= (Ceven + Codd) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hCoddPos.le) hLogNonneg
  | inr hOdd =>
    calc
      norm (logDeriv chi.gammaFactor s) <=
          Codd * Real.log (abs s.im + 2) :=
        hCodd hOdd hsLower hsUpper hsIm
      _ <= (Ceven + Codd) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCevenPos.le) hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_LFunction_le_log_of_re_eq_two :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N]
        (chi : DirichletCharacter Complex N) {s : Complex},
          s.re = 2 ->
            norm (logDeriv chi.LFunction s) <=
              C * Real.log (abs s.im + 2)) := by
  let Z : Real :=
    norm (-deriv riemannZeta (2 : Complex) /
      riemannZeta (2 : Complex))
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : Real := Z / Real.log 2 + 1
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst chi s hsRe
  have hsRight : 1 < s.re := by
    rw [hsRe]
    norm_num
  have hMajorant := norm_neg_logDeriv_LFunction_le_zeta_re chi hsRight
  have hRaw : norm (logDeriv chi.LFunction s) <= Z := by
    rw [logDeriv_apply]
    rw [hsRe] at hMajorant
    simpa [Z] using hMajorant
  have hLogLower : Real.log 2 <= Real.log (abs s.im + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hZAbsorb :
      Z <= (Z / Real.log 2) * Real.log (abs s.im + 2) := by
    calc
      Z = (Z / Real.log 2) * Real.log 2 := by
        field_simp
      _ <= (Z / Real.log 2) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_left hLogLower
          (div_nonneg (norm_nonneg _) hLogTwo.le)
  have hLogNonneg : 0 <= Real.log (abs s.im + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg s.im])
  calc
    norm (logDeriv chi.LFunction s) <= Z := hRaw
    _ <= (Z / Real.log 2) * Real.log (abs s.im + 2) := hZAbsorb
    _ <= C * Real.log (abs s.im + 2) := by
      apply mul_le_mul_of_nonneg_right
      exact le_add_of_nonneg_right (by norm_num)
      exact hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_norm_logDeriv_LFunction_sub_nearZeroSum_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T : Real} {s : Complex},
              s.im = T ->
              -(1 : Real) / 2 <= s.re ->
              s.re <= 2 ->
              2 <= abs T ->
              Ne (chi.LFunction s) 0 ->
                norm (logDeriv chi.LFunction s -
                  (tsum fun p : SymmetricCompletedZeroIndex chi =>
                    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
                      1 / (s - symmetricCompletedZeroValue p)
                    else 0)) <=
                      C * (Real.log N + Real.log (abs T + 2))) := by
  choose CReference hCReferencePos hReference using
    exists_norm_logDeriv_LFunction_le_log_of_re_eq_two
  choose CGamma hCGammaPos hGamma using
    exists_norm_logDeriv_gammaFactor_horizontal_strip_le_log
  choose CZero hCZeroPos hZero using
    exists_norm_tsum_zeroDifference_sub_near_le
  let C : Real := CReference + 2 * CGamma + CZero
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T s hsIm hsLower hsUpper
    hAbsT hLFunctionNe
  let w : Complex :=
    ((2 : Real) : Complex) + (T : Complex) * Complex.I
  let zeroDiff : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    1 / (s - symmetricCompletedZeroValue p) -
      1 / (w - symmetricCompletedZeroValue p)
  let nearTarget : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      1 / (s - symmetricCompletedZeroValue p)
    else 0
  let A : Real := Real.log N + Real.log (abs T + 2)
  have hsAbsIm : 2 <= abs s.im := by
    rw [hsIm]
    exact hAbsT
  have hsNe : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsAbsIm
    norm_num at hsAbsIm
  have hsNegOne : -1 < s.re := by
    linarith
  have hGammaNe : Ne (chi.gammaFactor s) 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
      chi hsNegOne hsNe
  have hGammaDifferentiable :
      DifferentiableAt Complex chi.gammaFactor s :=
    DirichletCharacter.differentiableAt_gammaFactor_of_neg_one_lt_re_of_ne_zero
      chi hsNegOne hsNe
  have hsAway : forall p : SymmetricCompletedZeroIndex chi,
      Ne s (symmetricCompletedZeroValue p) :=
    ne_symmetricCompletedZeroValue_of_LFunction_ne_zero
      hchi hLFunctionNe
  have hwRe : w.re = 2 := by
    simp [w, Complex.mul_re]
  have hwIm : w.im = T := by
    simp [w, Complex.mul_im]
  have hwLower : -(1 : Real) / 2 <= w.re := by
    rw [hwRe]
    norm_num
  have hwUpper : w.re <= 2 := by
    rw [hwRe]
  have hwAbsIm : 2 <= abs w.im := by
    rw [hwIm]
    exact hAbsT
  have hExact :
      logDeriv chi.LFunction s =
        logDeriv chi.LFunction w -
          logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w + tsum zeroDiff := by
    simpa [w, zeroDiff] using
      logDeriv_LFunction_eq_reference_add_zero_difference
        hchi hPrimitive hLFunctionNe hGammaNe
          hGammaDifferentiable T
  have hZeroBound :
      norm (tsum zeroDiff - tsum nearTarget) <= CZero * A := by
    simpa [A, w, zeroDiff, nearTarget] using
      hZero hN hchi hPrimitive hsIm hsLower hsUpper hsAway
  have hReferenceRaw :
      norm (logDeriv chi.LFunction w) <=
        CReference * Real.log (abs T + 2) := by
    have hRaw := hReference chi hwRe
    simpa [hwIm] using hRaw
  have hGammaSRaw :
      norm (logDeriv chi.gammaFactor s) <=
        CGamma * Real.log (abs T + 2) := by
    have hRaw := hGamma chi hsLower hsUpper hsAbsIm
    simpa [hsIm] using hRaw
  have hGammaWRaw :
      norm (logDeriv chi.gammaFactor w) <=
        CGamma * Real.log (abs T + 2) := by
    have hRaw := hGamma chi hwLower hwUpper hwAbsIm
    simpa [hwIm] using hRaw
  have hNOne : 1 <= N := le_trans (by norm_num) hN
  have hNCastOne : ((1 : Nat) : Real) <= (N : Real) :=
    Nat.cast_le.mpr hNOne
  have hNReal : (1 : Real) <= (N : Real) := by
    simpa using hNCastOne
  have hLogNNonneg : 0 <= Real.log N :=
    Real.log_nonneg hNReal
  have hLogHeightNonneg : 0 <= Real.log (abs T + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg T])
  have hLogHeightLeA : Real.log (abs T + 2) <= A := by
    dsimp [A]
    exact le_add_of_nonneg_left hLogNNonneg
  have hReferenceBound :
      norm (logDeriv chi.LFunction w) <= CReference * A :=
    hReferenceRaw.trans
      (mul_le_mul_of_nonneg_left hLogHeightLeA hCReferencePos.le)
  have hGammaSBound :
      norm (logDeriv chi.gammaFactor s) <= CGamma * A :=
    hGammaSRaw.trans
      (mul_le_mul_of_nonneg_left hLogHeightLeA hCGammaPos.le)
  have hGammaWBound :
      norm (logDeriv chi.gammaFactor w) <= CGamma * A :=
    hGammaWRaw.trans
      (mul_le_mul_of_nonneg_left hLogHeightLeA hCGammaPos.le)
  have hResidualIdentity :
      logDeriv chi.LFunction s - tsum nearTarget =
        (logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w) +
            (tsum zeroDiff - tsum nearTarget) := by
    calc
      logDeriv chi.LFunction s - tsum nearTarget =
          (logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
            logDeriv chi.gammaFactor w + tsum zeroDiff) -
              tsum nearTarget :=
        congrArg (fun z => z - tsum nearTarget) hExact
      _ =
          (logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
            logDeriv chi.gammaFactor w) +
              (tsum zeroDiff - tsum nearTarget) := by
        ring
  change norm (logDeriv chi.LFunction s - tsum nearTarget) <= C * A
  rw [hResidualIdentity]
  calc
    norm ((logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
        logDeriv chi.gammaFactor w) +
          (tsum zeroDiff - tsum nearTarget)) <=
        norm (logDeriv chi.LFunction w - logDeriv chi.gammaFactor s +
          logDeriv chi.gammaFactor w) +
            norm (tsum zeroDiff - tsum nearTarget) :=
      norm_add_le _ _
    _ <= (norm (logDeriv chi.LFunction w -
          logDeriv chi.gammaFactor s) +
        norm (logDeriv chi.gammaFactor w)) +
          norm (tsum zeroDiff - tsum nearTarget) :=
      add_le_add (norm_add_le _ _) le_rfl
    _ <= ((norm (logDeriv chi.LFunction w) +
          norm (logDeriv chi.gammaFactor s)) +
        norm (logDeriv chi.gammaFactor w)) +
          norm (tsum zeroDiff - tsum nearTarget) :=
      add_le_add
        (add_le_add (norm_sub_le _ _) le_rfl)
        le_rfl
    _ <= ((CReference * A + CGamma * A) + CGamma * A) + CZero * A :=
      add_le_add
        (add_le_add (add_le_add hReferenceBound hGammaSBound)
          hGammaWBound)
        hZeroBound
    _ = C * A := by
      dsimp [C]
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_norm_nearZeroSum_le_of_separation :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T K L : Real} {s : Complex},
              s.im = T ->
              0 < K ->
              0 < L ->
              Real.log N + Real.log (abs T + 2) <= L ->
              (forall p : SymmetricCompletedZeroIndex chi,
                1 / (K * L) <=
                  abs (T - (symmetricCompletedZeroValue p).im)) ->
                norm (tsum fun p : SymmetricCompletedZeroIndex chi =>
                  if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
                    1 / (s - symmetricCompletedZeroValue p)
                  else 0) <= C * K * L ^ 2) := by
  choose C hCPos hCount using exists_ncard_zeroHeightWindow_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T K L s hsIm hK hL hScaleLe hGap
  let nearTarget : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      1 / (s - symmetricCompletedZeroValue p)
    else 0
  have hWindowData := hCount hN hchi hPrimitive T
  have hFinite := hWindowData.1
  have hCountRaw := hWindowData.2
  have hNearSummable : Summable nearTarget := by
    simpa [nearTarget] using
      summable_nearZero_reciprocal hchi hPrimitive T s
  have hKLPos : 0 < K * L := mul_pos hK hL
  have hTermBound : forall p : SymmetricCompletedZeroIndex chi,
      norm (nearTarget p) <= K * L := by
    intro p
    by_cases hpWindow :
        abs (T - (symmetricCompletedZeroValue p).im) < 1
    case pos =>
      have hDenIm :
          (s - symmetricCompletedZeroValue p).im =
            T - (symmetricCompletedZeroValue p).im := by
        rw [Complex.sub_im, hsIm]
      have hAbsImLe :
          abs (T - (symmetricCompletedZeroValue p).im) <=
            norm (s - symmetricCompletedZeroValue p) := by
        calc
          abs (T - (symmetricCompletedZeroValue p).im) =
              abs (s - symmetricCompletedZeroValue p).im := by
            rw [hDenIm]
          _ <= norm (s - symmetricCompletedZeroValue p) :=
            Complex.abs_im_le_norm _
      have hDenLower :
          1 / (K * L) <= norm (s - symmetricCompletedZeroValue p) :=
        (hGap p).trans hAbsImLe
      have hBasePos : 0 < 1 / (K * L) :=
        div_pos (by norm_num) hKLPos
      have hReciprocalBound :
          norm (1 / (s - symmetricCompletedZeroValue p)) <= K * L := by
        calc
          norm (1 / (s - symmetricCompletedZeroValue p)) =
              1 / norm (s - symmetricCompletedZeroValue p) := by
            rw [norm_div, norm_one]
          _ <= 1 / (1 / (K * L)) :=
            one_div_le_one_div_of_le hBasePos hDenLower
          _ = K * L := by
            field_simp
      calc
        norm (nearTarget p) =
            norm (1 / (s - symmetricCompletedZeroValue p)) := by
          dsimp [nearTarget]
          rw [if_pos hpWindow]
        _ <= K * L := hReciprocalBound
    case neg =>
      calc
        norm (nearTarget p) = 0 := by
          dsimp [nearTarget]
          rw [if_neg hpWindow, norm_zero]
        _ <= K * L := hKLPos.le
  have hCardBound :
      (hFinite.toFinset.card : Real) <= C * L := by
    calc
      (hFinite.toFinset.card : Real) =
          ((zeroHeightWindow (chi := chi) T).ncard : Real) := by
        rw [Set.ncard_eq_toFinset_card _ hFinite]
      _ <= C * (Real.log N + Real.log (abs T + 2)) := hCountRaw
      _ <= C * L :=
        mul_le_mul_of_nonneg_left hScaleLe hCPos.le
  change norm (tsum nearTarget) <= C * K * L ^ 2
  calc
    norm (tsum nearTarget) <=
        tsum (fun p => norm (nearTarget p)) :=
      norm_tsum_le_tsum_norm hNearSummable.norm
    _ = Finset.sum hFinite.toFinset (fun p => norm (nearTarget p)) :=
      tsum_eq_sum (fun p hpOutside => by
        have hpNotNear :
            Not (abs (T - (symmetricCompletedZeroValue p).im) < 1) := by
          intro hpNear
          apply hpOutside
          apply (hFinite.mem_toFinset).mpr
          change abs (T - (symmetricCompletedZeroValue p).im) < 1
          exact hpNear
        dsimp [nearTarget]
        rw [if_neg hpNotNear, norm_zero])
    _ <= Finset.sum hFinite.toFinset (fun _ => K * L) :=
      Finset.sum_le_sum (fun p _ => hTermBound p)
    _ = (hFinite.toFinset.card : Real) * (K * L) := by
      simp
    _ <= (C * L) * (K * L) :=
      mul_le_mul_of_nonneg_right hCardBound hKLPos.le
    _ = C * K * L ^ 2 := by
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_norm_logDeriv_LFunction_le_sq_of_separation :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T K L : Real} {s : Complex},
              s.im = T ->
              -(1 : Real) / 2 <= s.re ->
              s.re <= 2 ->
              2 <= abs T ->
              Ne (chi.LFunction s) 0 ->
              0 < K ->
              1 <= L ->
              Real.log N + Real.log (abs T + 2) <= L ->
              (forall p : SymmetricCompletedZeroIndex chi,
                1 / (K * L) <=
                  abs (T - (symmetricCompletedZeroValue p).im)) ->
                norm (logDeriv chi.LFunction s) <=
                  C * (K + 1) * L ^ 2) := by
  choose CNear hCNearPos hNear using
    exists_norm_nearZeroSum_le_of_separation
  choose CLocal hCLocalPos hLocal using
    exists_norm_logDeriv_LFunction_sub_nearZeroSum_le
  let C : Real := CLocal + CNear
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T K L s hsIm hsLower hsUpper
    hAbsT hLFunctionNe hK hLOne hScaleLe hGap
  let nearTarget : SymmetricCompletedZeroIndex chi -> Complex := fun p =>
    if abs (T - (symmetricCompletedZeroValue p).im) < 1 then
      1 / (s - symmetricCompletedZeroValue p)
    else 0
  have hLPos : 0 < L := by
    linarith
  have hNearBound :
      norm (tsum nearTarget) <= CNear * K * L ^ 2 := by
    simpa [nearTarget] using
      hNear hN hchi hPrimitive hsIm hK hLPos hScaleLe hGap
  have hLocalRaw :
      norm (logDeriv chi.LFunction s - tsum nearTarget) <=
        CLocal *
          (Real.log N + Real.log (abs T + 2)) := by
    simpa [nearTarget] using
      hLocal hN hchi hPrimitive hsIm hsLower hsUpper
        hAbsT hLFunctionNe
  have hLocalLeL :
      norm (logDeriv chi.LFunction s - tsum nearTarget) <=
        CLocal * L :=
    hLocalRaw.trans
      (mul_le_mul_of_nonneg_left hScaleLe hCLocalPos.le)
  have hScaleLeSq : L <= L ^ 2 := by
    nlinarith [mul_nonneg hLPos.le (sub_nonneg.mpr hLOne)]
  have hLocalBound :
      norm (logDeriv chi.LFunction s - tsum nearTarget) <=
        CLocal * L ^ 2 :=
    hLocalLeL.trans
      (mul_le_mul_of_nonneg_left hScaleLeSq hCLocalPos.le)
  have hDecompose :
      logDeriv chi.LFunction s =
        (logDeriv chi.LFunction s - tsum nearTarget) +
          tsum nearTarget := by
    ring
  calc
    norm (logDeriv chi.LFunction s) =
        norm ((logDeriv chi.LFunction s - tsum nearTarget) +
          tsum nearTarget) :=
      congrArg norm hDecompose
    _ <= norm (logDeriv chi.LFunction s - tsum nearTarget) +
        norm (tsum nearTarget) :=
      norm_add_le _ _
    _ <= CLocal * L ^ 2 + CNear * K * L ^ 2 :=
      add_le_add hLocalBound hNearBound
    _ = (CLocal + CNear * K) * L ^ 2 := by
      ring
    _ <= C * (K + 1) * L ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
      dsimp [C]
      nlinarith
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_LFunction_data_of_separation :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T K L : Real} {s : Complex},
              s.im = T ->
              -(1 : Real) / 2 <= s.re ->
              s.re <= 2 ->
              2 <= abs T ->
              Ne T 0 ->
              0 < K ->
              1 <= L ->
              Real.log N + Real.log (abs T + 2) <= L ->
              (forall p : SymmetricCompletedZeroIndex chi,
                1 / (K * L) <=
                  abs (T - (symmetricCompletedZeroValue p).im)) ->
                And (Ne (chi.LFunction s) 0)
                  (norm (logDeriv chi.LFunction s) <=
                    C * (K + 1) * L ^ 2)) := by
  choose C hCPos hBound using
    exists_norm_logDeriv_LFunction_le_sq_of_separation
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T K L s hsIm hsLower hsUpper
    hAbsT hT hK hLOne hScaleLe hGap
  have hLPos : 0 < L :=
    zero_lt_one.trans_le hLOne
  have hNonzero : Ne (chi.LFunction s) 0 :=
    LFunction_ne_zero_of_completedZero_ordinate_gap
      hchi hPrimitive hsIm hsLower hT (mul_pos hK hLPos) hGap
  exact And.intro hNonzero
    (hBound hN hchi hPrimitive hsIm hsLower hsUpper hAbsT
      hNonzero hK hLOne hScaleLe hGap)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem exists_goodTwoSidedHeight_logDeriv_LFunction_le_sq :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              exists Tprime : Real, And (T <= Tprime)
                (And (Tprime <= T + 1)
                  (And
                    (forall {s : Complex},
                      s.im = Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2))
                    (forall {s : Complex},
                      s.im = -Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2))))) := by
  choose CHeight hCHeightPos hHeight using
    exists_goodTwoSidedZeroHeight
  choose CData hCDataPos hData using
    exists_LFunction_data_of_separation
  let C : Real := CData * (CHeight + 1)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T hT
  choose Tprime hTprimeLower hTprimeUpper hGap using
    hHeight hN hchi hPrimitive T hT
  have hScaleData :=
    selectedHeight_scale_data hN hT hTprimeLower hTprimeUpper
  let L : Real := zeroHeightLogScale N T
  have hLOne : 1 <= L := by
    simpa [L] using hScaleData.1
  have hAbsTprime : 2 <= abs Tprime :=
    hScaleData.2.1
  have hScaleLe :
      Real.log N + Real.log (abs Tprime + 2) <= L := by
    simpa [L] using hScaleData.2.2
  have hTprimePos : 0 < Tprime := by
    linarith
  have hTprimeNe : Ne Tprime 0 :=
    ne_of_gt hTprimePos
  have hNegTprimeNe : Ne (-Tprime) 0 :=
    neg_ne_zero.mpr hTprimeNe
  have hTopGap : forall p : SymmetricCompletedZeroIndex chi,
      1 / (CHeight * L) <=
        abs (Tprime - (symmetricCompletedZeroValue p).im) := by
    intro p
    simpa [L] using (hGap p).1
  have hBottomGap : forall p : SymmetricCompletedZeroIndex chi,
      1 / (CHeight * L) <=
        abs ((-Tprime) - (symmetricCompletedZeroValue p).im) := by
    intro p
    simpa [L] using (hGap p).2
  have hTop : forall {s : Complex},
      s.im = Tprime ->
      -(1 : Real) / 2 <= s.re ->
      s.re <= 2 ->
        And (Ne (chi.LFunction s) 0)
          (norm (logDeriv chi.LFunction s) <=
            C * (zeroHeightLogScale N T) ^ 2) := by
    intro s hsIm hsLower hsUpper
    have hTopData :=
      hData hN hchi hPrimitive hsIm hsLower hsUpper
        hAbsTprime hTprimeNe hCHeightPos hLOne hScaleLe hTopGap
    exact And.intro hTopData.1 (by
      simpa [C, L] using hTopData.2)
  have hBottom : forall {s : Complex},
      s.im = -Tprime ->
      -(1 : Real) / 2 <= s.re ->
      s.re <= 2 ->
        And (Ne (chi.LFunction s) 0)
          (norm (logDeriv chi.LFunction s) <=
            C * (zeroHeightLogScale N T) ^ 2) := by
    intro s hsIm hsLower hsUpper
    have hAbsNegTprime : 2 <= abs (-Tprime) := by
      simpa only [abs_neg] using hAbsTprime
    have hNegScaleLe :
        Real.log N + Real.log (abs (-Tprime) + 2) <= L := by
      simpa only [abs_neg] using hScaleLe
    have hBottomData :=
      hData hN hchi hPrimitive hsIm hsLower hsUpper
        hAbsNegTprime hNegTprimeNe hCHeightPos hLOne hNegScaleLe
        hBottomGap
    exact And.intro hBottomData.1 (by
      simpa [C, L] using hBottomData.2)
  exact Exists.intro Tprime
    (And.intro hTprimeLower (And.intro hTprimeUpper
      (And.intro hTop hBottom)))
end
end BombieriVinogradov.SiegelWalfisz
end

open Finset Real

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro hHadamard
  letI : Complex.Hadamard.HadamardBound := ⟨by
    intro f r hr hn horder
    exact hHadamard f r hr hn horder.1 horder.2⟩
  refine ⟨?_, BombieriVinogradov.SiegelWalfisz.exists_primitive_selectableZero_logDeriv_bound⟩
  obtain ⟨C,hC,h⟩ := BombieriVinogradov.SiegelWalfisz.exists_goodTwoSidedHeight_logDeriv_LFunction_le_sq
  refine ⟨C,hC,?_⟩
  intro q inst hq χ hχ hprim T hT
  obtain ⟨U,hU,hUT,hPositive,hNegative⟩ := h hq hχ hprim T hT
  refine ⟨U,hU,hUT,?_⟩
  intro s hs hleft hright
  by_cases hsign : 0 ≤ s.im
  · rw [abs_of_nonneg hsign] at hs
    exact hPositive hs hleft hright
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hs
    exact hNegative (by linarith) hleft hright

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
