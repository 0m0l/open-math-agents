import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1
import Mathlib

-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- and PrimeNumberTheoremAnd (Apache-2.0), formalizing Guy Robin (1984),
-- Jean-Louis Nicolas (1983), and Jeffrey Lagarias (2002).

noncomputable section


namespace Mertens
abbrev M_eq_summand (p : ℕ) : ℝ :=
  if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0
def M [h : Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)] : ℝ := h.out.choose
lemma M_eq_summable [h : Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)] : Summable M_eq_summand := h.out.choose_spec.2.2.2.1
lemma tsum_M_eq_summand_eq [h : Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)] :
    ∑' p : ℕ, M_eq_summand p = M - Real.eulerMascheroniConstant := h.out.choose_spec.2.2.2.2
lemma gamma_eq_eulerMascheroni : Real.eulerMascheroniConstant = Real.eulerMascheroniConstant := rfl
private lemma abs_log_one_sub_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have hup : Real.log (1 - t) + t ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1]
  have hlo : -2 * t ^ 2 ≤ Real.log (1 - t) + t := by
    have hinv : Real.log (1 - t) = -Real.log (1 + t / (1 - t)) := by
      have : (1 + t / (1 - t)) = (1 - t)⁻¹ := by field_simp [h1.ne']; ring
      rw [this, Real.log_inv, neg_neg]
    have h2 : Real.log (1 + t / (1 - t)) ≤ t / (1 - t) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t / (1 - t) by positivity)]
    have h3 : t / (1 - t) - t = t ^ 2 / (1 - t) := by field_simp [h1.ne']; ring
    have h4 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg t]
    linarith
  rw [abs_of_nonpos hup]; linarith
private lemma M_eq_summand_abs_le (n : ℕ) : |M_eq_summand n| ≤ 2 / (n : ℝ) ^ 2 := by
  unfold M_eq_summand
  by_cases hp : n.Prime
  · rw [if_pos hp]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have ht0 : 0 ≤ (1 : ℝ) / n := by positivity
    have ht1 : (1 : ℝ) / n ≤ 1 / 2 := by exact one_div_le_one_div_of_le (by norm_num) hn2
    have h := abs_log_one_sub_add_le ht0 ht1
    have heq : 2 * ((1 : ℝ) / (n : ℝ)) ^ 2 = 2 / (n : ℝ) ^ 2 := by ring
    rwa [heq] at h
  · rw [if_neg hp, abs_zero]; positivity
private lemma tsum_inv_sq_add_le {N : ℕ} (hN : 0 < N) :
    ∑' k : ℕ, (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 ≤ 2 / (N : ℝ) := by
  have hs1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff N).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine hs1.tsum_le_of_sum_range_le fun m => ?_
  have hbd : ∑ k ∈ Finset.range m, (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 ≤
      2 / (N : ℝ) - 2 / ((m + N : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hx1 : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left_of_le hN
      have hx0 : (0 : ℝ) < ((m + N : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hx1
      have hxp : (0 : ℝ) < ((m + 1 + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_right (m + 1) hN
      have hstep : (1 : ℝ) / ((m + N : ℕ) : ℝ) ^ 2 ≤ 2 / ((m + N : ℕ) : ℝ) - 2 / ((m + 1 + N : ℕ) : ℝ) := by
        have hEq : ((m + 1 + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hEq, div_sub_div _ _ hx0.ne' (by linarith)]
        rw [div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 (by linarith))]
        nlinarith
      linarith
  have hpos : (0 : ℝ) ≤ 2 / ((m + N : ℕ) : ℝ) := by positivity
  linarith
private lemma sum_M_eq_summand_le_aux {c : ℝ} (hsum : Summable M_eq_summand)
    (hval : ∑' p : ℕ, M_eq_summand p = c) {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, M_eq_summand n - c| ≤ 4 / x := by
  let N : ℕ := ⌊x⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hsplit : ∑ n ∈ Finset.range N, M_eq_summand n + ∑' k : ℕ, M_eq_summand (k + N) = c := by
    rw [hsum.sum_add_tsum_nat_add N, hval]
  have hrange : ∑ n ∈ Finset.range N, M_eq_summand n = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, M_eq_summand n := by
    have h1 : Finset.range N = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc, N]; omega
    have h0 : M_eq_summand 0 = 0 := by unfold M_eq_summand; rw [if_neg Nat.not_prime_zero]
    rw [h1, Finset.sum_insert (by simp), h0, zero_add]
  have hdiff : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, M_eq_summand n - c = -(∑' k : ℕ, M_eq_summand (k + N)) := by
    rw [← hsplit, hrange]; ring
  rw [hdiff, abs_neg, ← Real.norm_eq_abs]
  have hsBase : Summable (fun k : ℕ => (1 : ℝ) / ((k + N : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff N).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hsB : Summable (fun k : ℕ => (2 : ℝ) * (1 / ((k + N : ℕ) : ℝ) ^ 2)) := hsBase.mul_left 2
  have hsM : Summable (fun k : ℕ => ‖M_eq_summand (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (M_eq_summand_abs_le (k + N)).trans_eq (by ring)) hsB
  have hstep1 : ‖∑' k : ℕ, M_eq_summand (k + N)‖ ≤ ∑' k : ℕ, ‖M_eq_summand (k + N)‖ :=
    norm_tsum_le_tsum_norm hsM
  have hstep2 : ∑' k : ℕ, ‖M_eq_summand (k + N)‖ ≤ ∑' k : ℕ, 2 * (1 / ((k + N : ℕ) : ℝ) ^ 2) :=
    hsM.tsum_le_tsum (fun k => by
      have hb := M_eq_summand_abs_le (k + N)
      rw [Real.norm_eq_abs]
      exact hb.trans_eq (by ring)) hsB
  have hstep3 : ∑' k : ℕ, 2 * (1 / ((k + N : ℕ) : ℝ) ^ 2) = 2 * ∑' k : ℕ, (1 / ((k + N : ℕ) : ℝ) ^ 2) :=
    tsum_mul_left
  have hstep4 : 2 * ∑' k : ℕ, (1 / ((k + N : ℕ) : ℝ) ^ 2) ≤ 2 * (2 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_left (tsum_inv_sq_add_le hN) (by norm_num)
  have hstep5 : 2 * (2 / (N : ℝ)) ≤ 4 / x := by
    rw [show 2 * (2 / (N : ℝ)) = 4 / (N : ℝ) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by exact_mod_cast (Nat.lt_floor_add_one x).le)
  exact hstep1.trans (hstep2.trans (hstep3.le.trans (hstep4.trans hstep5)))
lemma sum_M_eq_summand_le' [h : Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)] {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - Real.eulerMascheroniConstant)| ≤ 4 / x :=
  sum_M_eq_summand_le_aux M_eq_summable tsum_M_eq_summand_eq hx
end Mertens


namespace Complex
def riemannXi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by simp [riemannXi]
theorem differentiable_riemannXi : Differentiable ℂ riemannXi :=
  (((differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).mul
    differentiable_completedZeta₀).add (differentiable_const (1 : ℂ))).div_const 2
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [riemannXi, completedRiemannZeta_eq]
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hs0, h1ms]; ring
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi, riemannXi, completedRiemannZeta₀_one_sub]; ring
end Complex

section WithXiFact
variable [Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H1] [Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H2]
private lemma xi_hadamard_pack :
    ∃ (ι : Type) (ρ : ι → ℂ),
      (∀ p : ι, ρ p ≠ 0) ∧
      (∀ p : ι, Complex.riemannXi (ρ p) = 0) ∧
      (∀ a : ℝ, 1 < a → Summable (fun p : ι => ‖ρ p‖⁻¹ ^ a)) ∧
      (∀ s : ℂ, (∀ p : ι, s ≠ ρ p) →
        logDeriv Complex.riemannXi s =
          logDeriv Complex.riemannXi 0 + ∑' p : ι, (1 / (s - ρ p) + 1 / ρ p)) :=
  (Fact.out : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H1) Complex.riemannXi
    ⟨Complex.differentiable_riemannXi, (Fact.out : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H2)⟩
    (by simp [Complex.riemannXi_zero])
def RiemannXiDivisorZeroIndex : Type := xi_hadamard_pack.choose
def riemannXiDivisorZeroValue (p : RiemannXiDivisorZeroIndex) : ℂ := xi_hadamard_pack.choose_spec.choose p
@[simp] theorem riemannXiDivisorZeroValue_ne_zero (p : RiemannXiDivisorZeroIndex) :
    riemannXiDivisorZeroValue p ≠ 0 := xi_hadamard_pack.choose_spec.choose_spec.1 p
theorem riemannXiDivisorZeroValue_eq_zero (p : RiemannXiDivisorZeroIndex) :
    Complex.riemannXi (riemannXiDivisorZeroValue p) = 0 := xi_hadamard_pack.choose_spec.choose_spec.2.1 p
theorem summable_riemannXiDivisorZero_norm_inv_rpow {a : ℝ} (ha : 1 < a) :
    Summable (fun p : RiemannXiDivisorZeroIndex => ‖riemannXiDivisorZeroValue p‖⁻¹ ^ a) :=
  xi_hadamard_pack.choose_spec.choose_spec.2.2.1 a ha
theorem summable_riemannXiDivisorZero_norm_inv_sq :
    Summable (fun p : RiemannXiDivisorZeroIndex => ‖riemannXiDivisorZeroValue p‖⁻¹ ^ (2 : ℕ)) := by
  simpa using summable_riemannXiDivisorZero_norm_inv_rpow (by norm_num : (1 : ℝ) < 2)
theorem logDeriv_riemannXi_eq_zero_add_tsum {s : ℂ}
    (hs : ∀ p : RiemannXiDivisorZeroIndex, s ≠ riemannXiDivisorZeroValue p) :
    logDeriv Complex.riemannXi s =
      logDeriv Complex.riemannXi 0 +
        ∑' p : RiemannXiDivisorZeroIndex,
          (1 / (s - riemannXiDivisorZeroValue p) + 1 / riemannXiDivisorZeroValue p) :=
  xi_hadamard_pack.choose_spec.choose_spec.2.2.2 s hs
theorem completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta
    {s : ℂ} (hs0 : s ≠ 0) (hGamma : Complex.Gamma (s / 2) ≠ 0) :
    completedRiemannZeta s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, Complex.Gammaℝ_def]; field_simp [hGamma]
theorem neg_two_mul_logDeriv_riemannXi_zero_eq :
    (-2 : ℂ) * logDeriv Complex.riemannXi 0 =
      (Real.eulerMascheroniConstant : ℂ) + 2 - (Real.log (4 * Real.pi) : ℂ) := by
  have hCompletedDeriv : HasDerivAt completedRiemannZeta₀ (deriv completedRiemannZeta₀ 0) 0 :=
    differentiable_completedZeta₀.differentiableAt.hasDerivAt
  have hQuadratic : HasDerivAt (fun s : ℂ => s * (s - 1)) (-1) 0 := by
    have hRaw := (hasDerivAt_id (0 : ℂ)).mul ((hasDerivAt_id (0 : ℂ)).sub (hasDerivAt_const (0 : ℂ) (1 : ℂ)))
    exact (hRaw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
  have hXiDeriv : HasDerivAt Complex.riemannXi (-completedRiemannZeta₀ 0 / 2) 0 := by
    have hRaw := (((hQuadratic.mul hCompletedDeriv).add (hasDerivAt_const (0 : ℂ) (1 : ℂ))).div_const 2)
    exact (hRaw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have h01 : completedRiemannZeta₀ (0 : ℂ) = completedRiemannZeta₀ (1 : ℂ) := by
    simpa using (completedRiemannZeta₀_one_sub (0 : ℂ)).symm
  rw [logDeriv_apply, hXiDeriv.deriv, Complex.riemannXi_zero, h01, completedRiemannZeta₀_one]
  rw [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]; push_cast; ring
end WithXiFact

section WithAllFacts
variable [Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)] [Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H1] [Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H2]

section S_0
namespace Robin1984
theorem robin_log_two_lower : (69314 / 100000 : Real) <= Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith
theorem robin_log_four_pi_lower : (253 / 100 : Real) <= Real.log (4 * Real.pi) := by
  have hSmall := Real.sum_range_le_log_div (x := (57 / 257 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hSmall
  have hArg : (8 : Real) * (157 / 100) <= 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have hLog := Real.log_le_log (by norm_num : (0 : Real) < 8 * (157 / 100)) hArg
  rw [Real.log_mul (by norm_num : Not ((8 : Real) = 0))
    (by norm_num : Not ((157 / 100 : Real) = 0))] at hLog
  have hEight : Real.log (8 : Real) = 3 * Real.log 2 := by
    rw [show (8 : Real) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [hEight] at hLog
  linarith [robin_log_two_lower]
set_option maxRecDepth 2048 in
theorem robin_harmonic_256_upper : (harmonic 256 : Real) <= (15311 / 2500 : Real) := by
  have hRat : harmonic 256 <= (15311 / 2500 : Rat) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hCast : (harmonic 256 : Real) <= ((15311 / 2500 : Rat) : Real) :=
    Rat.cast_mono hRat
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hCast
  exact hCast
theorem robin_zero_constant_le_one_twentieth :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) <= (1 / 20 : Real) := by
  have hGamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : Real) - Real.log (256 : Real) at hGamma
  have hLog256 : Real.log (256 : Real) = 8 * Real.log 2 := by
    rw [show (256 : Real) = 2^8 by norm_num, Real.log_pow]
    norm_num
  rw [hLog256] at hGamma
  linarith [robin_harmonic_256_upper, robin_log_two_lower, robin_log_four_pi_lower]
end Robin1984
end S_0

section S_1
namespace Robin1984
theorem robin_log_two_upper : Real.log 2 <= (69315 / 100000 : Real) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : Real)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith
theorem robin_log_ten_bounds :
    And ((23 / 10 : Real) <= Real.log 10) (Real.log 10 <= (288 / 125 : Real)) := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  have hHigh := Real.log_div_le_sum_range_add (x := (1 / 9 : Real)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hLow hHigh
  have hTen : Real.log (10 : Real) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : Real) = 2^3 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num : Not ((2 : Real)^3 = 0))
        (by norm_num : Not ((5 / 4 : Real) = 0)), Real.log_pow]
    norm_num
  constructor <;> linarith [robin_log_two_lower, robin_log_two_upper]
theorem robin_log_149_div_20_bounds :
    And ((2 : Real) <= Real.log (149 / 20 : Real))
      (Real.log (149 / 20 : Real) <= (201 / 100 : Real)) := by
  have hLow := Real.sum_range_le_log_div
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  have hHigh := Real.log_div_le_sum_range_add
    (x := (129 / 169 : Real)) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hLow hHigh
  constructor <;> linarith
theorem robin_log_74500_bounds :
    And ((56 / 5 : Real) <= Real.log 74500)
      (Real.log 74500 <= (1123 / 100 : Real)) := by
  have hEq : Real.log (74500 : Real) =
      4 * Real.log 10 + Real.log (149 / 20 : Real) := by
    rw [show (74500 : Real) = 10^4 * (149 / 20) by norm_num,
      Real.log_mul (by norm_num : Not ((10 : Real)^4 = 0))
        (by norm_num : Not ((149 / 20 : Real) = 0)), Real.log_pow]
    norm_num
  rw [hEq]
  constructor
  . linarith [robin_log_ten_bounds.1, robin_log_149_div_20_bounds.1]
  . linarith [robin_log_ten_bounds.2, robin_log_149_div_20_bounds.2]
theorem robin_log_two_pi_upper :
    Real.log (2 * Real.pi) <= (46 / 25 : Real) := by
  have hSeries := Real.log_div_le_sum_range_add
    (x := (1651 / 2276 : Real)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hSeries
  have hArg : 2 * Real.pi <= (3927 / 625 : Real) := by
    linarith [Real.pi_lt_d4]
  have hLog := Real.log_le_log
    (mul_pos (by norm_num : (0 : Real) < 2) Real.pi_pos) hArg
  linarith
end Robin1984
end S_1

section S_2
namespace Robin1984
section
open Complex
theorem completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    completedRiemannZeta z = 0 := by
  rw [riemannXi_eq_mul_completedRiemannZeta hzZero hzOne] at hXi
  have hNumerator :
      z * (z - 1) * completedRiemannZeta z = 0 :=
    (div_eq_zero_iff.mp hXi).resolve_right (by norm_num)
  rcases mul_eq_zero.mp hNumerator with hFactor | hCompleted
  . rcases mul_eq_zero.mp hFactor with hz | hzSub
    . exact (hzZero hz).elim
    . exact (hzOne (sub_eq_zero.mp hzSub)).elim
  . exact hCompleted
theorem riemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    riemannZeta z = 0 := by
  have hCompleted :
      completedRiemannZeta z = 0 :=
    completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
      hzZero hzOne hXi
  rw [riemannZeta_def_of_ne_zero hzZero, hCompleted, zero_div]
theorem riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis
    (hRH : RiemannHypothesis) (p : RiemannXiDivisorZeroIndex) :
    (riemannXiDivisorZeroValue p).re = (1 / 2 : Real) := by
  let z : Complex := riemannXiDivisorZeroValue p
  have hzZero : Not (z = 0) :=
    riemannXiDivisorZeroValue_ne_zero p
  have hXi : riemannXi z = 0 :=
    riemannXiDivisorZeroValue_eq_zero p
  have hXiOne : riemannXi (1 : Complex) = 1 / 2 := by
    simpa [riemannXi_zero] using (riemannXi_one_sub (0 : Complex))
  have hzOne : Not (z = 1) := by
    intro hz
    rw [hz, hXiOne] at hXi
    norm_num at hXi
  have hZeta : riemannZeta z = 0 :=
    riemannZeta_eq_zero_of_riemannXi_eq_zero hzZero hzOne hXi
  have hPos : 0 < z.re := by
    by_contra hNotPos
    have hNonpos : z.re <= 0 := le_of_not_gt hNotPos
    have hMirrorXi : riemannXi (1 - z) = 0 := by
      rw [riemannXi_one_sub]
      exact hXi
    have hMirrorZero : Not (1 - z = 0) :=
      sub_ne_zero.mpr (Ne.symm hzOne)
    have hMirrorOne : Not (1 - z = 1) := by
      intro h
      apply hzZero
      exact sub_eq_self.mp h
    have hMirrorZeta : riemannZeta (1 - z) = 0 :=
      riemannZeta_eq_zero_of_riemannXi_eq_zero
        hMirrorZero hMirrorOne hMirrorXi
    have hMirrorRe : 1 <= (1 - z).re := by
      change 1 <= 1 - z.re
      linarith
    exact (riemannZeta_ne_zero_of_one_le_re hMirrorRe hMirrorZeta).elim
  apply hRH z hZeta
  . intro hTrivial
    choose n hn using hTrivial
    rw [hn] at hPos
    norm_num at hPos
    have hFactorNonneg :
        (0 : Real) <= 2 * ((n : Real) + 1) := by
      positivity
    exact (not_lt_of_ge hFactorNonneg) hPos
  . exact hzOne
end
end Robin1984
end S_2

section S_3
namespace Robin1984
section
open Complex
open scoped BigOperators
open scoped ComplexConjugate
theorem riemannXi_one_eq_half :
    riemannXi (1 : Complex) = 1 / 2 := by
  simpa [riemannXi_zero] using (riemannXi_one_sub (0 : Complex))
theorem logDeriv_riemannXi_one_eq_neg_zero :
    logDeriv riemannXi (1 : Complex) = -logDeriv riemannXi 0 := by
  have hOuter :
      HasDerivAt riemannXi
        (deriv riemannXi (1 - (0 : Complex))) (1 - (0 : Complex)) :=
    differentiable_riemannXi.differentiableAt.hasDerivAt
  have hInner :
      HasDerivAt (fun z : Complex => 1 - z) (-1) 0 :=
    (hasDerivAt_id (0 : Complex)).const_sub 1
  have hRaw := hOuter.comp (0 : Complex) hInner
  have hComposite :
      HasDerivAt (fun z : Complex => riemannXi (1 - z))
        (-deriv riemannXi (1 : Complex)) 0 := by
    refine
      (hRaw.congr_of_eventuallyEq
        (Filter.Eventually.of_forall ?_)).congr_deriv ?_
    . intro z
      rfl
    . simp
  have hFunction :
      (fun z : Complex => riemannXi (1 - z)) = riemannXi := by
    funext z
    exact riemannXi_one_sub z
  have hDerivZero :
      deriv riemannXi 0 = -deriv riemannXi (1 : Complex) := by
    have h := hComposite.deriv
    rw [hFunction] at h
    exact h
  have hDerivOne :
      deriv riemannXi (1 : Complex) = -deriv riemannXi 0 := by
    have h := congrArg Neg.neg hDerivZero
    simpa using h.symm
  rw [logDeriv_apply, logDeriv_apply, hDerivOne,
    riemannXi_one_eq_half, riemannXi_zero]
  ring
theorem riemannXiDivisor_symmetricTerm_eq_norm_inv_sq
    (hRH : RiemannHypothesis) (p : RiemannXiDivisorZeroIndex) :
    1 / (1 - riemannXiDivisorZeroValue p) +
        1 / riemannXiDivisorZeroValue p =
      (((Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) : Real) :
        Complex) := by
  let rho : Complex := riemannXiDivisorZeroValue p
  have hRhoZero : Not (rho = 0) :=
    riemannXiDivisorZeroValue_ne_zero p
  have hRe : rho.re = (1 / 2 : Real) :=
    riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p
  have hConj : 1 - rho = conj rho := by
    apply Complex.ext
    . rw [Complex.sub_re, Complex.one_re, Complex.conj_re, hRe]
      norm_num
    . simp
  have hOneSubZero : Not (1 - rho = 0) := by
    intro h
    rw [hConj] at h
    apply hRhoZero
    have h' := congrArg conj h
    simpa using h'
  have hNormZero : Not (norm rho = 0) :=
    norm_ne_zero_iff.mpr hRhoZero
  change
    1 / (1 - rho) + 1 / rho =
      (((Inv.inv (norm rho)) ^ (2 : Nat) : Real) : Complex)
  calc
    1 / (1 - rho) + 1 / rho =
        1 / (rho * (1 - rho)) := by
          field_simp [hRhoZero, hOneSubZero]
          ring
    _ = (((Inv.inv (norm rho)) ^ (2 : Nat) : Real) : Complex) := by
      rw [hConj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hNormZero]
theorem summable_robinXiZeroWeight :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) :=
  summable_riemannXiDivisorZero_norm_inv_sq
theorem robinXiZeroConstant_eq_of_riemannHypothesis
    (hRH : RiemannHypothesis) :
    tsum (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) =
      Real.eulerMascheroniConstant + 2 -
        Real.log (4 * Real.pi) := by
  have hZeroAway :
      forall p : RiemannXiDivisorZeroIndex,
        Not ((0 : Complex) = riemannXiDivisorZeroValue p) := by
    intro p
    exact (riemannXiDivisorZeroValue_ne_zero p).symm
  have hOneAway :
      forall p : RiemannXiDivisorZeroIndex,
        Not ((1 : Complex) = riemannXiDivisorZeroValue p) := by
    intro p hOne
    have hXi := riemannXiDivisorZeroValue_eq_zero p
    rw [<- hOne, riemannXi_one_eq_half] at hXi
    norm_num at hXi
  have hAtOne := logDeriv_riemannXi_eq_zero_add_tsum hOneAway
  have hSymmetricSum :
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        (1 / (1 - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) =
        (-2 : Complex) * logDeriv riemannXi 0 := by
    calc
      tsum (fun p : RiemannXiDivisorZeroIndex =>
          (1 / (1 - riemannXiDivisorZeroValue p) +
            1 / riemannXiDivisorZeroValue p)) =
          logDeriv riemannXi 1 - logDeriv riemannXi 0 := by
              rw [hAtOne]; ring
      _ = (-2 : Complex) * logDeriv riemannXi 0 := by
              rw [logDeriv_riemannXi_one_eq_neg_zero]; ring
  have hSymmetricConstant :
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        (1 / (1 - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) =
        (Real.eulerMascheroniConstant : Complex) + 2 -
          (Real.log (4 * Real.pi) : Complex) :=
    hSymmetricSum.trans neg_two_mul_logDeriv_riemannXi_zero_eq
  have hComplex :
      ((tsum (fun p : RiemannXiDivisorZeroIndex =>
          (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) :
          Real) :
          Complex) =
        (Real.eulerMascheroniConstant : Complex) + 2 -
          (Real.log (4 * Real.pi) : Complex) := by
    rw [Complex.ofReal_tsum]
    calc
      tsum (fun p : RiemannXiDivisorZeroIndex =>
          (((Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) : Real) :
            Complex)) =
          tsum (fun p : RiemannXiDivisorZeroIndex =>
            (1 / (1 - riemannXiDivisorZeroValue p) +
              1 / riemannXiDivisorZeroValue p)) := by
                apply tsum_congr
                intro p
                exact
                  (riemannXiDivisor_symmetricTerm_eq_norm_inv_sq
                    hRH p).symm
      _ = (Real.eulerMascheroniConstant : Complex) + 2 -
          (Real.log (4 * Real.pi) : Complex) :=
            hSymmetricConstant
  exact Complex.ofReal_inj.mp (by simpa using hComplex)
end
end Robin1984
end S_3

section S_4
namespace Robin1984
section
open Complex MeasureTheory Set
open scoped BigOperators
def robinZeroKernel (n : Nat) (rho : Complex) (x : Real) : Complex :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (t : Complex) ^ (rho - (n : Complex) - 1) *
      (((n : Real) * Real.log t + 1) /
        (Real.log t) ^ (2 : Nat) : Real))
theorem integrableOn_cpow_div_log_pow
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < -1)
    (k : Nat) :
    IntegrableOn (fun t : Real =>
      (t : Complex) ^ a *
        (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))) (Ioi x) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hBase :
      IntegrableOn (fun t : Real => (t : Complex) ^ a) (Ioi x) :=
    integrableOn_Ioi_cpow_of_lt ha hxPos
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  apply hBase.mul_bdd (c := Inv.inv ((Real.log x) ^ k))
  . have hMeasReal :
        Measurable (fun t : Real => Inv.inv ((Real.log t) ^ k)) :=
      (Measurable.pow_const Real.measurable_log k).inv
    exact
      (Complex.continuous_ofReal.measurable.comp hMeasReal).aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x <= t := ht.le
    have hLog : Real.log x <= Real.log t := Real.log_le_log hxPos hxt
    have hLogTPos : 0 < Real.log t := lt_of_lt_of_le hLogPos hLog
    have hPow : (Real.log x) ^ k <= (Real.log t) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul ih hLog hLogPos.le
            (pow_nonneg hLogTPos.le k)
    have hPowPos : 0 < (Real.log t) ^ k := pow_pos hLogTPos k
    have hPowXPos : 0 < (Real.log x) ^ k := pow_pos hLogPos k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPowPos)]
    simpa [one_div] using one_div_le_one_div_of_le hPowXPos hPow
def robinCpowLogTail (a : Complex) (k : Nat) (x : Real) : Complex :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (t : Complex) ^ (a - 1) *
      (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)))
def robinZeroKernelRemainder
    (n : Nat) (rho : Complex) (x : Real) : Complex :=
  rho / (rho - (n : Complex)) ^ (2 : Nat) *
    (-((x : Complex) ^ (rho - (n : Complex))) /
        ((Real.log x : Real) : Complex) ^ (2 : Nat) +
      2 * robinCpowLogTail (rho - (n : Complex)) 3 x)
theorem robinZeroKernelRemainder_div_rho
    {n : Nat} {rho : Complex} {x : Real} (hRho : Not (rho = 0)) :
    robinZeroKernelRemainder n rho x / rho =
      Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) := by
  unfold robinZeroKernelRemainder
  simp only [div_eq_mul_inv]
  calc
    rho * Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
          (-((x : Complex) ^ (rho - (n : Complex))) *
              Inv.inv (((Real.log x : Real) : Complex) ^ (2 : Nat)) +
            2 * robinCpowLogTail (rho - (n : Complex)) 3 x) *
        Inv.inv rho =
        (rho * Inv.inv rho) *
          (Inv.inv ((rho - (n : Complex)) ^ (2 : Nat)) *
            (-((x : Complex) ^ (rho - (n : Complex))) *
                Inv.inv (((Real.log x : Real) : Complex) ^ (2 : Nat)) +
              2 * robinCpowLogTail (rho - (n : Complex)) 3 x)) := by
      ring
    _ = _ := by
      simp [hRho]
theorem norm_le_norm_sub_nat_of_re_eq_half
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRe : rho.re = (1 / 2 : Real)) :
    norm rho <= norm (rho - (n : Complex)) := by
  apply le_of_sq_le_sq
  case h =>
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, sub_zero, hRe]
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    nlinarith
  case hb => exact norm_nonneg _
theorem norm_nat_div_sub_div_le_robinXiZeroWeight
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real)) :
    norm (((n : Complex) / ((n : Complex) - rho)) / rho) <=
      (n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat) := by
  have hNormLe : norm rho <= norm (rho - (n : Complex)) :=
    norm_le_norm_sub_nat_of_re_eq_half hn hRe
  have hOppNorm :
      norm ((n : Complex) - rho) = norm (rho - (n : Complex)) := by
    rw [show (n : Complex) - rho = -(rho - (n : Complex)) by ring,
      norm_neg]
  have hNormPos : 0 < norm rho := norm_pos_iff.mpr hRho
  have hInvLe :
      Inv.inv (norm ((n : Complex) - rho)) <= Inv.inv (norm rho) := by
    rw [hOppNorm]
    simpa [one_div] using one_div_le_one_div_of_le hNormPos hNormLe
  rw [norm_div, norm_div, Complex.norm_natCast]
  calc
    (n : Real) / norm ((n : Complex) - rho) / norm rho =
        (n : Real) * Inv.inv (norm ((n : Complex) - rho)) *
          Inv.inv (norm rho) := by ring
    _ <= (n : Real) * Inv.inv (norm rho) * Inv.inv (norm rho) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hInvLe (Nat.cast_nonneg n))
        (inv_nonneg.mpr (norm_nonneg rho))
    _ = (n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat) := by
      ring
def robinCpowLogPrimitive (a : Complex) (k : Nat) (t : Real) : Complex :=
  Inv.inv a * (t : Complex) ^ a *
    (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))
theorem hasDerivAt_robinCpowLogPrimitive
    {a : Complex} (ha : Not (a = 0)) (k : Nat)
    {t : Real} (ht : 1 < t) :
    HasDerivAt (robinCpowLogPrimitive a k)
      ((t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
        ((k : Complex) * Inv.inv a) *
          (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))) t := by
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one ht)
  have htOne : Not (t = 1) := ne_of_gt ht
  have hLogZero : Not (Real.log t = 0) :=
    Real.log_ne_zero_of_pos_of_ne_one
      (lt_trans Real.zero_lt_one ht) htOne
  have hPower := hasDerivAt_ofReal_cpow_const htZero ha
  cases k with
  | zero =>
      have hFunction :
          robinCpowLogPrimitive a 0 =
            (fun y : Real => Inv.inv a * (y : Complex) ^ a) := by
        funext y
        simp [robinCpowLogPrimitive]
      rw [hFunction]
      simpa [ha] using hPower.const_mul (Inv.inv a)
  | succ k =>
      have hLogPower := (Real.hasDerivAt_log htZero).pow (k + 1)
      have hLogPowerZero :
          Not ((Real.log t) ^ (k + 1) = 0) :=
        pow_ne_zero (k + 1) hLogZero
      have hInverse := (hLogPower.inv hLogPowerZero).ofReal_comp
      have hRaw := (hPower.mul hInverse).const_mul (Inv.inv a)
      have hFunction :
          robinCpowLogPrimitive a (k + 1) =
            (fun y : Real => Inv.inv a *
              ((fun z : Real => (z : Complex) ^ a) y *
                (fun z : Real =>
                  (((Inv.inv ((Real.log z) ^ (k + 1)) : Real) : Complex))) y)) := by
        funext y
        simp [robinCpowLogPrimitive, mul_assoc]
      have hCoefficient :
          Inv.inv a *
              (a * (t : Complex) ^ (a - 1) *
                  (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)) +
                (t : Complex) ^ a *
                  (((-( (k + 1 : Real) * (Real.log t) ^ k * Inv.inv t) /
                    ((Real.log t) ^ (k + 1)) ^ (2 : Nat) : Real) : Complex))) =
            (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)) -
              (((k + 1 : Nat) : Complex) * Inv.inv a) *
                (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 2)) : Real) : Complex)) := by
        rw [Complex.cpow_sub a 1 (Complex.ofReal_ne_zero.mpr htZero),
          Complex.cpow_one]
        push_cast
        field_simp [ha, hLogZero, htZero]
        ring
      rw [hFunction]
      have hNormalized := hRaw
      simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_add, Nat.cast_one,
        add_tsub_cancel_right] at hNormalized
      rw [hCoefficient] at hNormalized
      simpa [Nat.add_assoc] using hNormalized
theorem tendsto_robinCpowLogPrimitive_atTop
    {a : Complex} (ha : a.re < 0) (k : Nat) :
    Filter.Tendsto (robinCpowLogPrimitive a k) Filter.atTop (nhds 0) := by
  have haZero : Not (a = 0) := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hRpow :
      Filter.Tendsto (fun t : Real => t ^ a.re) Filter.atTop (nhds 0) := by
    have hNeg : 0 < -a.re := neg_pos.mpr ha
    simpa [neg_neg] using tendsto_rpow_neg_atTop hNeg
  have hCpowNorm :
      Filter.Tendsto (fun t : Real => norm ((t : Complex) ^ a))
        Filter.atTop (nhds 0) :=
    (Filter.tendsto_congr' (norm_ofReal_cpow_eventually_eq_atTop a)).mpr hRpow
  have hMajor :
      Filter.Tendsto
        (fun t : Real => norm (Inv.inv a) * norm ((t : Complex) ^ a))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hCpowNorm)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_ hMajor
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with t ht
  have htPos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hLogOne : 1 <= Real.log t := by
    rw [<- Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ht
  have hPowOne : 1 <= (Real.log t) ^ k := by
    induction k with
    | zero => simp
      | succ k ih =>
        rw [pow_succ]
        simpa using mul_le_mul ih hLogOne zero_le_one
          (pow_nonneg (le_trans zero_le_one hLogOne) k)
  have hPowPos : 0 < (Real.log t) ^ k := lt_of_lt_of_le zero_lt_one hPowOne
  have hInvLe : Inv.inv ((Real.log t) ^ k) <= 1 := by
    simpa [one_div] using one_div_le_one_div_of_le zero_lt_one hPowOne
  rw [robinCpowLogPrimitive, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPowPos)]
  simpa using mul_le_mul_of_nonneg_left hInvLe
    (mul_nonneg (norm_nonneg (Inv.inv a))
      (norm_nonneg ((t : Complex) ^ a)))
theorem robinCpowLogTail_recurrence
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < 0)
    (k : Nat) :
    robinCpowLogTail a k x =
      -Inv.inv a * (x : Complex) ^ a *
          (((Inv.inv ((Real.log x) ^ k) : Real) : Complex)) +
        ((k : Complex) * Inv.inv a) * robinCpowLogTail a (k + 1) x := by
  have haZero : Not (a = 0) := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hExponent : (a - 1).re < -1 := by
    simp
    linarith
  have hFirst :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex))) (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent k
  have hNext :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))) (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent (k + 1)
  have hScaledNext :
      IntegrableOn (fun t : Real =>
        ((k : Complex) * Inv.inv a) *
          ((t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
        (Ioi x) :=
    hNext.const_mul ((k : Complex) * Inv.inv a)
  have hDifference :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
          ((k : Complex) * Inv.inv a) *
            ((t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
        (Ioi x) :=
    hFirst.sub hScaledNext
  have hIntegral :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := robinCpowLogPrimitive a k)
      (f' := fun t : Real =>
        (t : Complex) ^ (a - 1) *
            (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
          ((k : Complex) * Inv.inv a) *
            ((t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex))))
      (fun t ht => by
        simpa [mul_assoc] using
          hasDerivAt_robinCpowLogPrimitive haZero k
            (lt_of_lt_of_le hx ht))
      hDifference (tendsto_robinCpowLogPrimitive_atTop ha k)
  have hSplit :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          (t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)) -
            ((k : Complex) * Inv.inv a) *
              ((t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (k + 1)) : Real) : Complex)))) =
        robinCpowLogTail a k x -
          ((k : Complex) * Inv.inv a) * robinCpowLogTail a (k + 1) x := by
    rw [integral_sub hFirst hScaledNext, integral_const_mul]
    rfl
  rw [hSplit] at hIntegral
  unfold robinCpowLogPrimitive at hIntegral
  linear_combination hIntegral
theorem norm_robinCpowLogTail_le
    {a : Complex} {x : Real} (hx : 1 < x) (ha : a.re < 0)
    (k : Nat) :
    norm (robinCpowLogTail a k x) <=
      (-x ^ a.re / a.re) * Inv.inv ((Real.log x) ^ k) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogXPos : 0 < Real.log x := Real.log_pos hx
  have hExponent : a.re - 1 < -1 := by
    linarith
  have hBase :
      IntegrableOn (fun t : Real => t ^ (a.re - 1)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt hExponent hxPos
  have hMajor :
      IntegrableOn (fun t : Real =>
        t ^ (a.re - 1) * Inv.inv ((Real.log x) ^ k)) (Ioi x) :=
    hBase.mul_const _
  unfold robinCpowLogTail
  calc
    norm (integral (volume.restrict (Ioi x)) (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ k) : Real) : Complex)))) <=
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          t ^ (a.re - 1) * Inv.inv ((Real.log x) ^ k)) := by
      apply norm_integral_le_of_norm_le hMajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hxt : x <= t := ht.le
      have htPos : 0 < t := lt_of_lt_of_le hxPos hxt
      have hLogLe : Real.log x <= Real.log t :=
        Real.log_le_log hxPos hxt
      have hLogTPos : 0 < Real.log t :=
        lt_of_lt_of_le hLogXPos hLogLe
      have hPowLe : (Real.log x) ^ k <= (Real.log t) ^ k := by
        clear hMajor
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ, pow_succ]
            exact mul_le_mul ih hLogLe hLogXPos.le
              (pow_nonneg hLogTPos.le k)
      have hPowXPos : 0 < (Real.log x) ^ k := pow_pos hLogXPos k
      have hPowTPos : 0 < (Real.log t) ^ k := pow_pos hLogTPos k
      have hInvLe :
          Inv.inv ((Real.log t) ^ k) <=
            Inv.inv ((Real.log x) ^ k) := by
        simpa [one_div] using one_div_le_one_div_of_le hPowXPos hPowLe
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hPowTPos)]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left hInvLe
        (Real.rpow_nonneg htPos.le _)
    _ = (-x ^ a.re / a.re) * Inv.inv ((Real.log x) ^ k) := by
      rw [integral_mul_const,
        integral_Ioi_rpow_of_lt hExponent hxPos]
      ring_nf
theorem norm_robinZeroKernelRemainder_bracket_le
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRe : rho.re = (1 / 2 : Real)) {x : Real} (hx : 1 < x) :
    norm
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) <=
      x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have haRe : (rho - (n : Complex)).re < 0 := by
    rw [Complex.sub_re, Complex.natCast_re, hRe]
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    linarith
  have hMainNorm :
      norm
          (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat)) =
        x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) := by
    rw [norm_div, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxPos, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLogPos]
    simp only [Complex.sub_re, Complex.natCast_re, hRe]
    rw [div_eq_mul_inv]
  have hTail := norm_robinCpowLogTail_le hx haRe 3
  have hTailExact :
      norm (robinCpowLogTail (rho - (n : Complex)) 3 x) <=
        (-x ^ ((1 / 2 : Real) - (n : Real)) /
            ((1 / 2 : Real) - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)) := by
    simpa only [Complex.sub_re, Complex.natCast_re, hRe] using hTail
  calc
    norm
        (-((x : Complex) ^ (rho - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (rho - (n : Complex)) 3 x) <=
        norm
            (-((x : Complex) ^ (rho - (n : Complex))) /
              ((Real.log x : Real) : Complex) ^ (2 : Nat)) +
          norm (2 * robinCpowLogTail (rho - (n : Complex)) 3 x) :=
      norm_add_le _ _
    _ = x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * norm (robinCpowLogTail (rho - (n : Complex)) 3 x) := by
      rw [hMainNorm, norm_mul]
      norm_num
    _ <= x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hTailExact zero_le_two)
theorem norm_robinZeroKernelRemainder_div_rho_le
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {x : Real} (hx : 1 < x) :
    norm (robinZeroKernelRemainder n rho x / rho) <=
      (Inv.inv (norm rho)) ^ (2 : Nat) *
        (x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 *
            ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                  ((1 / 2 : Real) - (n : Real))) *
              Inv.inv ((Real.log x) ^ (3 : Nat)))) := by
  have hNormLe : norm rho <= norm (rho - (n : Complex)) :=
    norm_le_norm_sub_nat_of_re_eq_half hn hRe
  have hNormPos : 0 < norm rho := norm_pos_iff.mpr hRho
  have hNormSqPos : 0 < (norm rho) ^ (2 : Nat) :=
    pow_pos hNormPos 2
  have hNormSqLe :
      (norm rho) ^ (2 : Nat) <=
        (norm (rho - (n : Complex))) ^ (2 : Nat) := by
    nlinarith [norm_nonneg (rho - (n : Complex))]
  have hInvNormLe :
      norm (Inv.inv ((rho - (n : Complex)) ^ (2 : Nat))) <=
        (Inv.inv (norm rho)) ^ (2 : Nat) := by
    rw [norm_inv, norm_pow]
    simpa [one_div, inv_pow] using
      one_div_le_one_div_of_le hNormSqPos hNormSqLe
  have hBracket :=
    norm_robinZeroKernelRemainder_bracket_le hn hRe hx
  rw [robinZeroKernelRemainder_div_rho hRho, norm_mul]
  exact mul_le_mul hInvNormLe hBracket (norm_nonneg _)
    (pow_nonneg (inv_nonneg.mpr (norm_nonneg rho)) 2)
theorem robinZeroKernel_eq_nat_mul_tail_one_add_tail_two
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x)
    (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      (n : Complex) * robinCpowLogTail (rho - (n : Complex)) 1 x +
        robinCpowLogTail (rho - (n : Complex)) 2 x := by
  let a : Complex := rho - (n : Complex)
  have hExponent : (a - 1).re < -1 := by
    dsimp [a]
    linarith
  have hOne :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hExponent 1
  have hTwo :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex)))
        (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent 2
  change robinZeroKernel n rho x =
    (n : Complex) * robinCpowLogTail a 1 x +
      robinCpowLogTail a 2 x
  unfold robinZeroKernel robinCpowLogTail
  have hFunctions :
      (fun t : Real =>
        (t : Complex) ^ (rho - (n : Complex) - 1) *
          (((n : Real) * Real.log t + 1) /
            (Real.log t) ^ (2 : Nat) : Real)) =
        (fun t : Real =>
          (n : Complex) *
              ((t : Complex) ^ (a - 1) *
                (((Inv.inv (Real.log t) : Real) : Complex))) +
            (t : Complex) ^ (a - 1) *
              (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex))) := by
    funext t
    dsimp [a]
    rw [show rho - (n : Complex) - 1 =
        (rho - (n : Complex)) - 1 by ring]
    push_cast
    by_cases hLog : Real.log t = 0
    case pos => simp [hLog]
    case neg => field_simp [hLog]
  rw [hFunctions, integral_add (hOne.const_mul (n : Complex)) hTwo,
    integral_const_mul]
  simp only [pow_one]
theorem robinZeroKernel_eq_boundary_add_rho_mul_tail_one
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x)
    (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      (x : Complex) ^ (rho - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex)) +
        rho * robinCpowLogTail (rho - (n : Complex)) 1 x := by
  let a : Complex := rho - (n : Complex)
  have haRe : a.re < 0 := by
    dsimp [a]
    simp
    exact hRe
  have haZero : Not (a = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    rw [Complex.zero_re] at hReal
    linarith
  rw [robinZeroKernel_eq_nat_mul_tail_one_add_tail_two hx hRe]
  have hRecOne := robinCpowLogTail_recurrence hx haRe 1
  have hRecScaled :
      a * robinCpowLogTail a 1 x =
        -(x : Complex) ^ a *
            (((Inv.inv (Real.log x) : Real) : Complex)) +
          robinCpowLogTail a 2 x := by
    rw [hRecOne]
    push_cast
    field_simp [haZero]
  have hRho : rho = (n : Complex) + a := by
    dsimp [a]
    ring
  have hTailTwo :
      robinCpowLogTail a 2 x =
        a * robinCpowLogTail a 1 x +
          (x : Complex) ^ a *
            (((Inv.inv (Real.log x) : Real) : Complex)) := by
    clear hRho
    linear_combination -hRecScaled
  change (n : Complex) * robinCpowLogTail a 1 x +
      robinCpowLogTail a 2 x =
    (x : Complex) ^ a *
        (((Inv.inv (Real.log x) : Real) : Complex)) +
      rho * robinCpowLogTail a 1 x
  rw [hTailTwo, hRho]
  ring
theorem robinZeroKernel_div_rho_eq_boundary_div_add_tail_one
    {n : Nat} {rho : Complex} (hRho : Not (rho = 0))
    {x : Real} (hx : 1 < x) (hRe : rho.re < n) :
    robinZeroKernel n rho x / rho =
      (x : Complex) ^ (rho - (n : Complex)) /
          (rho * ((Real.log x : Real) : Complex)) +
        robinCpowLogTail (rho - (n : Complex)) 1 x := by
  rw [robinZeroKernel_eq_boundary_add_rho_mul_tail_one hx hRe]
  push_cast
  field_simp [hRho]
theorem robinZeroKernel_eq_main_add_remainder
    {n : Nat} (hn : 1 <= n) {rho : Complex} {x : Real}
    (hx : 1 < x) (hRe : rho.re < n) :
    robinZeroKernel n rho x =
      ((n : Complex) / ((n : Complex) - rho)) *
          (x : Complex) ^ (rho - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex)) +
        robinZeroKernelRemainder n rho x := by
  let a : Complex := rho - (n : Complex)
  have haRe : a.re < 0 := by
    dsimp [a]
    simp
    exact hRe
  have haZero : Not (a = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    rw [Complex.zero_re] at hReal
    linarith
  have hExponent : (a - 1).re < -1 := by
    simp
    linarith
  have hOne :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hExponent 1
  have hTwo :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (a - 1) *
          (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex)))
        (Ioi x) :=
    integrableOn_cpow_div_log_pow hx hExponent 2
  have hKernelSplit :
      robinZeroKernel n rho x =
        (n : Complex) * robinCpowLogTail a 1 x +
          robinCpowLogTail a 2 x := by
    unfold robinZeroKernel robinCpowLogTail
    have hFunctions :
        (fun t : Real =>
          (t : Complex) ^ (rho - (n : Complex) - 1) *
            (((n : Real) * Real.log t + 1) /
              (Real.log t) ^ (2 : Nat) : Real)) =
          (fun t : Real =>
            (n : Complex) *
                ((t : Complex) ^ (a - 1) *
                  (((Inv.inv (Real.log t) : Real) : Complex))) +
              (t : Complex) ^ (a - 1) *
                (((Inv.inv ((Real.log t) ^ (2 : Nat)) : Real) : Complex))) := by
      funext t
      dsimp [a]
      rw [show rho - (n : Complex) - 1 =
          (rho - (n : Complex)) - 1 by ring]
      push_cast
      by_cases hLog : Real.log t = 0
      case pos => simp [hLog]
      case neg =>
        field_simp [hLog]
    rw [hFunctions, integral_add (hOne.const_mul (n : Complex)) hTwo,
      integral_const_mul]
    simp only [pow_one]
  have hRecOne := robinCpowLogTail_recurrence hx haRe 1
  have hRecTwo := robinCpowLogTail_recurrence hx haRe 2
  rw [hKernelSplit, hRecOne, hRecTwo]
  unfold robinZeroKernelRemainder
  have hLog : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hOpp : (n : Complex) - rho = -a := by
    dsimp [a]
    ring
  have hDiff : rho - (n : Complex) = a := by
    rfl
  rw [hOpp, hDiff]
  push_cast
  field_simp [haZero, hLog]
  ring
theorem norm_robinZeroKernel_div_rho_le_robinXiZeroWeight
    {n : Nat} (hn : 1 <= n) {rho : Complex}
    (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {x : Real} (hx : 1 < x) :
    norm (robinZeroKernel n rho x / rho) <=
      (Inv.inv (norm rho)) ^ (2 : Nat) *
        ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x) +
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat))))) := by
  have hReLt : rho.re < (n : Real) := by
    have hnReal : (1 : Real) <= (n : Real) := by
      exact_mod_cast hn
    rw [hRe]
    linarith
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have hCoefficient :=
    norm_nat_div_sub_div_le_robinXiZeroWeight hn hRho hRe
  have hFactorNorm :
      norm
          ((x : Complex) ^ (rho - (n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) =
        x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos
      (lt_trans Real.zero_lt_one hx), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hLogPos)]
    simp only [Complex.sub_re, Complex.natCast_re, hRe]
  have hMain :
      norm
          ((((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho) <=
        (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) := by
    have hRewrite :
        (((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho =
          (((n : Complex) / ((n : Complex) - rho)) / rho) *
            ((x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) := by
      ring
    rw [hRewrite, norm_mul, hFactorNorm]
    have hFactorNonneg :
        0 <= x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans Real.zero_lt_one hx)) _)
        (inv_nonneg.mpr hLogPos.le)
    calc
      norm (((n : Complex) / ((n : Complex) - rho)) / rho) *
          (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x)) <=
        ((n : Real) * (Inv.inv (norm rho)) ^ (2 : Nat)) *
          (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x)) :=
        mul_le_mul_of_nonneg_right hCoefficient hFactorNonneg
      _ = (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) := by ring
  have hRemainder :=
    norm_robinZeroKernelRemainder_div_rho_le hn hRho hRe hx
  rw [robinZeroKernel_eq_main_add_remainder hn hx hReLt, add_div]
  calc
    norm
        ((((n : Complex) / ((n : Complex) - rho)) *
              (x : Complex) ^ (rho - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) / rho +
          robinZeroKernelRemainder n rho x / rho) <=
        norm
            ((((n : Complex) / ((n : Complex) - rho)) *
                (x : Complex) ^ (rho - (n : Complex)) *
                (((Inv.inv (Real.log x) : Real) : Complex))) / rho) +
          norm (robinZeroKernelRemainder n rho x / rho) :=
      norm_add_le _ _
    _ <= (Inv.inv (norm rho)) ^ (2 : Nat) *
          ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x)) +
        (Inv.inv (norm rho)) ^ (2 : Nat) *
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat)))) :=
      add_le_add hMain hRemainder
    _ = _ := by ring
theorem summable_robinZeroKernel_div_rho
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      robinZeroKernel n (riemannXiDivisorZeroValue p) x /
        riemannXiDivisorZeroValue p) := by
  let C : Real :=
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
        Inv.inv (Real.log x) +
      (x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))))
  have hMajor :
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
    summable_robinXiZeroWeight.mul_right C
  apply hMajor.of_norm_bounded
  intro p
  dsimp [C]
  exact norm_robinZeroKernel_div_rho_le_robinXiZeroWeight hn
    (riemannXiDivisorZeroValue_ne_zero p)
    (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p) hx
theorem norm_tsum_robinZeroKernel_div_rho_le
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv (Real.log x) +
          (x ^ ((1 / 2 : Real) - (n : Real)) *
              Inv.inv ((Real.log x) ^ (2 : Nat)) +
            2 *
              ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                    ((1 / 2 : Real) - (n : Real))) *
                Inv.inv ((Real.log x) ^ (3 : Nat))))) := by
  let C : Real :=
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
        Inv.inv (Real.log x) +
      (x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))))
  have hSeries := summable_robinZeroKernel_div_rho hRH hn hx
  have hNormSeries := hSeries.norm
  have hMajor :
      Summable (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
    summable_robinXiZeroWeight.mul_right C
  have hPointwise : forall p : RiemannXiDivisorZeroIndex,
      norm (robinZeroKernel n (riemannXiDivisorZeroValue p) x /
        riemannXiDivisorZeroValue p) <=
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C := by
    intro p
    dsimp [C]
    exact norm_robinZeroKernel_div_rho_le_robinXiZeroWeight hn
      (riemannXiDivisorZeroValue_ne_zero p)
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p) hx
  calc
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          norm (robinZeroKernel n (riemannXiDivisorZeroValue p) x /
            riemannXiDivisorZeroValue p)) :=
      norm_tsum_le_tsum_norm hNormSeries
    _ <= tsum (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat) * C) :=
      hNormSeries.tsum_le_tsum hPointwise hMajor
    _ = (tsum (fun p : RiemannXiDivisorZeroIndex =>
          (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat))) * C := by
      rw [tsum_mul_right]
    _ = (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) * C := by
      rw [robinXiZeroConstant_eq_of_riemannHypothesis hRH]
    _ = _ := by rfl
theorem robinCriticalLineKernelScalar_eq_paper
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    (n : Real) * x ^ ((1 / 2 : Real) - (n : Real)) *
          Inv.inv (Real.log x) +
        (x ^ ((1 / 2 : Real) - (n : Real)) *
            Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 *
            ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                  ((1 / 2 : Real) - (n : Real))) *
              Inv.inv ((Real.log x) ^ (3 : Nat)))) =
      x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
        ((n : Real) + Inv.inv (Real.log x) +
          4 * Inv.inv (((2 * n - 1 : Nat) : Real) *
            (Real.log x) ^ (2 : Nat))) := by
  have hLog : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hOddNat : Not (2 * n - 1 = 0) := by
    omega
  have hOddReal : Not ((((2 * n - 1 : Nat) : Real)) = 0) := by
    exact_mod_cast hOddNat
  have hOneLeTwoN : 1 <= 2 * n := by
    omega
  have hOddCast :
      (((2 * n - 1 : Nat) : Real)) = 2 * (n : Real) - 1 := by
    rw [Nat.cast_sub hOneLeTwoN]
    push_cast
    rfl
  have hExponentEq :
      (1 / 2 : Real) - (n : Real) =
        -(((2 * n - 1 : Nat) : Real)) / 2 := by
    rw [hOddCast]
    ring
  have hInvSq :
      Inv.inv ((Real.log x) ^ (2 : Nat)) =
        Inv.inv (Real.log x) * Inv.inv (Real.log x) := by
    rw [<- inv_pow]
    ring
  have hThird :
      2 *
          ((-x ^ ((1 / 2 : Real) - (n : Real)) /
                ((1 / 2 : Real) - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat))) =
        x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
          (4 * Inv.inv ((((2 * n - 1 : Nat) : Real)) *
            (Real.log x) ^ (2 : Nat))) := by
    rw [hExponentEq]
    field_simp [hLog, hOddReal]
    ring
  rw [hThird, hInvSq]
  ring
theorem norm_tsum_robinZeroKernel_div_rho_le_paper
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n)
    {x : Real} (hx : 1 < x) :
    norm (tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x /
          riemannXiDivisorZeroValue p)) <=
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
          ((n : Real) + Inv.inv (Real.log x) +
            4 * Inv.inv (((2 * n - 1 : Nat) : Real) *
              (Real.log x) ^ (2 : Nat)))) := by
  have hBound := norm_tsum_robinZeroKernel_div_rho_le hRH hn hx
  rw [robinCriticalLineKernelScalar_eq_paper hn hx] at hBound
  exact hBound
def robinRealWeight (n : Nat) (t : Real) : Real :=
  t ^ (-(n : Real) - 1) *
    (((n : Real) * Real.log t + 1) /
      (Real.log t) ^ (2 : Nat))
def robinRealWeightPrimitive (n : Nat) (t : Real) : Real :=
  -(t ^ (-(n : Real)) * Inv.inv (Real.log t))
theorem hasDerivAt_robinRealWeightPrimitive
    (n : Nat) {t : Real} (ht : 1 < t) :
    HasDerivAt (robinRealWeightPrimitive n)
      (robinRealWeight n t) t := by
  have htZero : Not (t = 0) :=
    ne_of_gt (lt_trans Real.zero_lt_one ht)
  have hLogZero : Not (Real.log t = 0) :=
    ne_of_gt (Real.log_pos ht)
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hRpow :
      t ^ (-(n : Real)) = t ^ (-(n : Real) - 1) * t := by
    calc
      t ^ (-(n : Real)) = t ^ ((-(n : Real) - 1) + 1) := by
        congr 1
        ring
      _ = t ^ (-(n : Real) - 1) * t ^ (1 : Real) :=
        Real.rpow_add htPos _ _
      _ = t ^ (-(n : Real) - 1) * t := by
        rw [Real.rpow_one]
  have hPow :=
    Real.hasDerivAt_rpow_const (p := -(n : Real)) (Or.inl htZero)
  have hLogInv := (Real.hasDerivAt_log htZero).inv hLogZero
  have hRaw := (hPow.mul hLogInv).neg
  refine hRaw.congr_deriv ?_
  simp only [Pi.inv_apply]
  unfold robinRealWeight
  rw [hRpow]
  field_simp [htZero, hLogZero] <;> ring
theorem robinRealWeight_nonneg
    {n : Nat} {t : Real} (ht : 1 < t) :
    0 <= robinRealWeight n t := by
  unfold robinRealWeight
  have hLogPos : 0 < Real.log t := Real.log_pos ht
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans Real.zero_lt_one ht)) _)
    (div_nonneg
      (add_nonneg
        (mul_nonneg (Nat.cast_nonneg n) hLogPos.le) zero_le_one)
      (sq_nonneg (Real.log t)))
theorem tendsto_robinRealWeightPrimitive_atTop
    {n : Nat} (hn : 1 <= n) :
    Filter.Tendsto (robinRealWeightPrimitive n) Filter.atTop (nhds 0) := by
  have hnReal : 0 < (n : Real) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hPow :
      Filter.Tendsto (fun t : Real => t ^ (-(n : Real)))
        Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop hnReal
  have hLogInv :
      Filter.Tendsto (fun t : Real => Inv.inv (Real.log t))
        Filter.atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  change Filter.Tendsto
    (fun t : Real => -(t ^ (-(n : Real)) * Inv.inv (Real.log t)))
    Filter.atTop (nhds 0)
  simpa only [zero_mul, neg_zero] using (hPow.mul hLogInv).neg
theorem integral_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (robinRealWeight n) =
      x ^ (-(n : Real)) * Inv.inv (Real.log x) := by
  have hDeriv : forall t : Real, Membership.mem (Ici x) t ->
      HasDerivAt (robinRealWeightPrimitive n)
        (robinRealWeight n t) t := by
    intro t ht
    exact hasDerivAt_robinRealWeightPrimitive n (lt_of_lt_of_le hx ht)
  have hNonneg : forall t : Real, Membership.mem (Ioi x) t ->
      0 <= robinRealWeight n t := by
    intro t ht
    exact robinRealWeight_nonneg (lt_trans hx ht)
  have hIntegral := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    hDeriv hNonneg (tendsto_robinRealWeightPrimitive_atTop hn)
  rw [hIntegral]
  simp [robinRealWeightPrimitive]
theorem integrableOn_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (robinRealWeight n) (Ioi x) := by
  apply MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := robinRealWeightPrimitive n)
  . intro t ht
    exact hasDerivAt_robinRealWeightPrimitive n (lt_of_lt_of_le hx ht)
  . intro t ht
    exact robinRealWeight_nonneg (lt_trans hx ht)
  . exact tendsto_robinRealWeightPrimitive_atTop hn
def robinTrivialZeroCorrectionFactor (t : Real) : Real :=
  Real.log (2 * Real.pi) +
    (1 / 2 : Real) * Real.log (1 - 1 / t ^ (2 : Nat))
theorem robinTrivialZeroCorrectionFactor_bounds
    {t : Real} (ht : 2 <= t) :
    And (0 <= robinTrivialZeroCorrectionFactor t)
      (robinTrivialZeroCorrectionFactor t <= Real.log (2 * Real.pi)) := by
  have htSq : (4 : Real) <= t ^ (2 : Nat) := by
    nlinarith
  have hInvLe : (1 : Real) / t ^ (2 : Nat) <= 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) htSq
  have hInvNonneg : 0 <= (1 : Real) / t ^ (2 : Nat) := by
    positivity
  have hInnerHalf : (1 / 2 : Real) <= 1 - 1 / t ^ (2 : Nat) := by
    linarith
  have hInnerPos : 0 < 1 - 1 / t ^ (2 : Nat) := by
    linarith
  have hInnerLeOne : 1 - 1 / t ^ (2 : Nat) <= 1 := by
    linarith
  have hLogNonpos : Real.log (1 - 1 / t ^ (2 : Nat)) <= 0 :=
    Real.log_nonpos hInnerPos.le hInnerLeOne
  have hLogLower :
      Real.log (1 / 2 : Real) <= Real.log (1 - 1 / t ^ (2 : Nat)) :=
    Real.log_le_log (by norm_num) hInnerHalf
  have hLogHalf : Real.log (1 / 2 : Real) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hLogTwoPos : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have hTwoPi : (2 : Real) <= 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hLogTwoPi : Real.log (2 : Real) <= Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) hTwoPi
  rw [hLogHalf] at hLogLower
  unfold robinTrivialZeroCorrectionFactor
  exact And.intro (by nlinarith) (by linarith)
def robinTrivialZeroCorrection (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    robinRealWeight n t * robinTrivialZeroCorrectionFactor t)
theorem integrableOn_robinTrivialZeroCorrection_integrand
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    IntegrableOn (fun t : Real =>
      robinRealWeight n t * robinTrivialZeroCorrectionFactor t) (Ioi x) := by
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hWeight := integrableOn_robinRealWeight hn hxOne
  apply hWeight.mul_bdd (c := Real.log (2 * Real.pi))
  . have hMeas : Measurable robinTrivialZeroCorrectionFactor := by
      unfold robinTrivialZeroCorrectionFactor
      fun_prop
    exact hMeas.aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hBounds :=
      robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hBounds.1]
    exact hBounds.2
theorem robinTrivialZeroCorrection_bounds
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    And (0 <= robinTrivialZeroCorrection n x)
      (robinTrivialZeroCorrection n x <=
        Real.log (2 * Real.pi) * x ^ (-(n : Real)) *
          Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hCorrection := integrableOn_robinTrivialZeroCorrection_integrand hn hx
  refine And.intro ?_ ?_
  . unfold robinTrivialZeroCorrection
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg
      (robinRealWeight_nonneg (lt_trans hxOne ht))
      (robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)).1
  . unfold robinTrivialZeroCorrection
    have hCompare :
        integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * robinTrivialZeroCorrectionFactor t) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * Real.log (2 * Real.pi)) := by
      apply integral_mono_ae hCorrection (hWeight.mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_le_mul_of_nonneg_left
        (robinTrivialZeroCorrectionFactor_bounds (le_trans hx ht.le)).2
        (robinRealWeight_nonneg (lt_trans hxOne ht))
    calc
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          robinRealWeight n t * robinTrivialZeroCorrectionFactor t) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            robinRealWeight n t * Real.log (2 * Real.pi)) := hCompare
      _ = Real.log (2 * Real.pi) * x ^ (-(n : Real)) *
          Inv.inv (Real.log x) := by
        rw [integral_mul_const, integral_robinRealWeight hn hxOne]
        ring
end
end Robin1984
end S_4

section S_5
namespace Robin1984
section
open MeasureTheory Set
theorem robinCpowLogTail_ofReal_eq
    (a : Real) (k : Nat) {x : Real} (hx : 1 < x) :
    robinCpowLogTail (a : Complex) k x =
      ((integral (volume.restrict (Ioi x)) (fun t : Real =>
        t^(a - 1) * Inv.inv ((Real.log t)^k)) : Real) : Complex) := by
  unfold robinCpowLogTail
  rw [<- integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have htPos : 0 < t := lt_trans Real.zero_lt_one (lt_trans hx ht)
  rw [Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  push_cast
  rfl
theorem robinCpowLogTail_ofReal_re_nonneg
    (a : Real) (k : Nat) {x : Real} (hx : 1 < x) :
    0 <= (robinCpowLogTail (a : Complex) k x).re := by
  rw [robinCpowLogTail_ofReal_eq a k hx, Complex.ofReal_re]
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have htOne : 1 < t := lt_trans hx ht
  have htPos : 0 < t := lt_trans Real.zero_lt_one htOne
  exact mul_nonneg (Real.rpow_nonneg htPos.le _)
    (inv_nonneg.mpr (pow_nonneg (Real.log_pos htOne).le k))
theorem robinCpowLogTail_ofReal_re_le
    {a : Real} (ha : a < 0) (k : Nat) {x : Real} (hx : 1 < x) :
    (robinCpowLogTail (a : Complex) k x).re <=
      (-x^a / a) * Inv.inv ((Real.log x)^k) := by
  exact (Complex.re_le_norm _).trans
    (norm_robinCpowLogTail_le hx (show (a : Complex).re < 0 from ha) k)
theorem robinCpowLogTail_ofReal_recurrence
    {a : Real} (ha : a < 0) (k : Nat) {x : Real} (hx : 1 < x) :
    (robinCpowLogTail (a : Complex) k x).re =
      -Inv.inv a * x^a * Inv.inv ((Real.log x)^k) +
        ((k : Real) * Inv.inv a) * (robinCpowLogTail (a : Complex) (k + 1) x).re := by
  have hRaw := robinCpowLogTail_recurrence hx (show (a : Complex).re < 0 from ha) k
  have hPow : (x : Complex)^(a : Complex) = ((x^a : Real) : Complex) :=
    (Complex.ofReal_cpow (lt_trans Real.zero_lt_one hx).le a).symm
  rw [hPow, <- Complex.ofReal_inv] at hRaw
  have hRe := congrArg Complex.re hRaw
  simpa only [Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero, neg_zero,
    zero_add, add_zero] using hRe
theorem robinZeroKernel_ofReal_eq_main_add_signed_tail
    (n : Nat) {r : Real} (hr : r < n) {x : Real} (hx : 1 < x) :
    (robinZeroKernel n (r : Complex) x).re =
      -(n : Real) * Inv.inv (r - n) * x^(r - n) * Inv.inv (Real.log x) +
        ((n : Real) * Inv.inv (r - n) + 1) *
          (robinCpowLogTail ((r - n : Real) : Complex) 2 x).re := by
  have hKernel := robinZeroKernel_eq_nat_mul_tail_one_add_tail_two
    (n := n) (rho := (r : Complex)) hx (show (r : Complex).re < n from hr)
  have hCast : (r : Complex) - (n : Complex) = ((r - n : Real) : Complex) := by push_cast; rfl
  rw [hCast] at hKernel
  have hKernelRe := congrArg Complex.re hKernel
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hKernelRe
  have hRec := robinCpowLogTail_ofReal_recurrence (show r - n < 0 by linarith) 1 hx
  simp only [Nat.cast_one, pow_one, one_mul] at hRec
  rw [hKernelRe, hRec]
  ring
theorem robinZeroKernel_half_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 2 : Complex) x).re <=
      2 * x^(-(1 / 2 : Real)) * Inv.inv (Real.log x) -
        2 * x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^2) +
        8 * x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^3) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 2 : Real)) (by norm_num) hx
  have hRec := robinCpowLogTail_ofReal_recurrence (a := -(1 / 2 : Real)) (by norm_num) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(1 / 2 : Real)) (by norm_num) 3 hx
  norm_num at hF hRec hBound
  linarith
theorem robinZeroKernel_third_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 3 : Complex) x).re <=
      (3 / 2 : Real) * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(2 / 3 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
theorem robinZeroKernel_half_two_bounds {x : Real} (hx : 1 < x) :
    And ((4 / 3 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
        (2 / 9 : Real) * x^(-(3 / 2 : Real)) * Inv.inv ((Real.log x)^2) <=
          (robinZeroKernel 2 (1 / 2 : Complex) x).re)
      ((robinZeroKernel 2 (1 / 2 : Complex) x).re <=
        (4 / 3 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 2 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(3 / 2 : Real)) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(3 / 2 : Real)) (by norm_num) 2 hx
  norm_num at hF hNonneg hBound
  constructor <;> linarith
theorem robinZeroKernel_third_two_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 2 (1 / 3 : Complex) x).re <=
      (6 / 5 : Real) * x^(-(5 / 3 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(5 / 3 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
end
end Robin1984
end S_5

section S_6
namespace Asymptotics
open Asymptotics Filter
section
def AtTopOmegaPlus (g h : Real -> Real) : Prop :=
  Exists fun c : Real =>
    0 < c /\
      forall X : Real, Exists fun x : Real => X <= x /\ c * h x <= g x
def AtTopOmegaMinus (g h : Real -> Real) : Prop :=
  AtTopOmegaPlus (fun x => -g x) h
theorem AtTopOmegaPlus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaPlus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaPlus (fun x => g x + e x) h := by
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorLower : -(c / 2) * h x <= e x := by
    calc
      -(c / 2) * h x <= -|e x| := by linarith
      _ <= e x := neg_abs_le (e x)
  linarith
theorem AtTopOmegaMinus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaMinus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaMinus (fun x => g x + e x) h := by
  unfold AtTopOmegaMinus at hg
  unfold AtTopOmegaMinus
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorUpper : e x <= (c / 2) * h x := by
    calc
      e x <= |e x| := le_abs_self (e x)
      _ <= (c / 2) * h x := hErrorX
  dsimp only
  linarith
theorem rpow_neg_oneHalf_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hDecay : Filter.Tendsto
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)) < c)
      Filter.atTop := hDecay.eventually_lt_const hc
  filter_upwards [hSmall, Filter.eventually_gt_atTop (0 : Real)] with x hxSmall hxPos
  have hHalfPos : 0 < x ^ (-(1 / 2 : Real)) :=
    Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHalfPos,
    abs_of_pos hMainPos]
  have hFactor :
      x ^ (-(1 / 2 : Real)) =
        x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) := by
    rw [<- Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) <= x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring
end
end Asymptotics
end S_6

section S_7
namespace Robin1984
open Asymptotics Filter
section
abbrev AtTopOmegaPlus : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.AtTopOmegaPlus
abbrev AtTopOmegaMinus : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.AtTopOmegaMinus
theorem AtTopOmegaPlus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaPlus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaPlus (fun x => g x + e x) h :=
  Asymptotics.AtTopOmegaPlus.add_isLittleO hg hPos he
theorem AtTopOmegaMinus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaMinus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaMinus (fun x => g x + e x) h :=
  Asymptotics.AtTopOmegaMinus.add_isLittleO hg hPos he
theorem rpow_neg_oneHalf_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) :=
  Asymptotics.rpow_neg_oneHalf_isLittleO_rpow_neg hb
end
end Robin1984
end S_7

section S_8
namespace Chebyshev
section
def mertensProduct (x : Real) : Real := by
  classical
  exact Finset.prod (Nat.primesLE (Nat.floor x))
    (fun p => 1 - 1 / (p : Real))
theorem mertensProduct_natFloor (x : Real) :
    mertensProduct (Nat.floor x : Real) = mertensProduct x := by
  unfold mertensProduct
  simp only [Nat.floor_natCast]
end
end Chebyshev
end S_8

section S_9
namespace Robin1984
section
noncomputable abbrev nicolasMertensProduct : Real -> Real :=
  Chebyshev.mertensProduct
def nicolasFunction (x : Real) : Real :=
  Real.exp Real.eulerMascheroniConstant *
    Real.log (Chebyshev.theta x) * nicolasMertensProduct x
def nicolasLogMertensOscillation (x : Real) : Real :=
  Real.log (nicolasFunction x)
theorem nicolasMertensProduct_natFloor (x : Real) :
    nicolasMertensProduct (Nat.floor x : Real) = nicolasMertensProduct x :=
  Chebyshev.mertensProduct_natFloor x
theorem nicolasFunction_natFloor (x : Real) :
    nicolasFunction (Nat.floor x : Real) = nicolasFunction x := by
  unfold nicolasFunction
  rw [nicolasMertensProduct_natFloor]
  have hTheta :
      Chebyshev.theta (Nat.floor x : Real) = Chebyshev.theta x :=
    (Chebyshev.theta_eq_theta_coe_floor x).symm
  rw [hTheta]
theorem nicolasLogMertensOscillation_natFloor (x : Real) :
    nicolasLogMertensOscillation (Nat.floor x : Real) =
      nicolasLogMertensOscillation x := by
  unfold nicolasLogMertensOscillation
  rw [nicolasFunction_natFloor]
end
end Robin1984
end S_9

section S_10
namespace Robin1984
open Asymptotics Filter MeasureTheory Set
section
def nicolasThetaError (x : Real) : Real :=
  Chebyshev.theta x - x
def nicolasPsiError (x : Real) : Real :=
  Chebyshev.psi x - x
def nicolasTailKernel (t : Real) : Real :=
  (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2
def nicolasK (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => nicolasThetaError t * nicolasTailKernel t)
def nicolasJ (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => nicolasPsiError t * nicolasTailKernel t)
def nicolasPrimePowerTail (x : Real) : Real :=
  integral (volume.restrict (Ioi x))
    (fun t => (Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t)
theorem nicolasPsiError_sub_thetaError (x : Real) :
    nicolasPsiError x - nicolasThetaError x =
      Chebyshev.psi x - Chebyshev.theta x := by
  unfold nicolasPsiError nicolasThetaError
  ring
theorem nicolasTailKernel_nonneg {t : Real} (ht : 1 <= t) :
    0 <= nicolasTailKernel t := by
  unfold nicolasTailKernel
  have hLog : 0 <= Real.log t := Real.log_nonneg ht
  positivity
theorem nicolasPrimePowerTail_nonneg {x : Real} (hx : 1 <= x) :
    0 <= nicolasPrimePowerTail x := by
  unfold nicolasPrimePowerTail
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))
    (nicolasTailKernel_nonneg (le_trans hx ht.le))
theorem nicolasMertensSummandTail_le {x : Real} (hx : 2 <= x) :
    |Finset.sum (Finset.Ioc 0 (Nat.floor x))
        (fun n => Mertens.M_eq_summand n) -
      (Mertens.M - Real.eulerMascheroniConstant)| <= 4 / x := by
  have hTail := Mertens.sum_M_eq_summand_le' hx
  simpa only [Mertens.gamma_eq_eulerMascheroni] using hTail
theorem nicolasMertensProduct_pos (x : Real) :
    0 < nicolasMertensProduct x := by
  classical
  unfold nicolasMertensProduct Chebyshev.mertensProduct
  apply Finset.prod_pos
  intro p hp
  have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
  have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
  have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
  have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).2 hpOne
  linarith
theorem nicolasLogMertensProduct_eq_summandPrefix_sub_primeReciprocal
    (x : Real) :
    Real.log (nicolasMertensProduct x) =
      Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.M_eq_summand n) -
        Finset.sum (Nat.primesLE (Nat.floor x))
          (fun p => 1 / (p : Real)) := by
  classical
  unfold nicolasMertensProduct Chebyshev.mertensProduct
  have hFactors : forall p : Nat,
      Membership.mem (Nat.primesLE (Nat.floor x)) p ->
      Not (1 - 1 / (p : Real) = 0) := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
    have hpPos : (0 : Real) < p := by exact_mod_cast hpPrime.pos
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).2 hpOne
    linarith
  rw [Real.log_prod hFactors]
  change Finset.sum (Nat.primesLE (Nat.floor x))
      (fun p => Real.log (1 - 1 / (p : Real))) = _
  simp only [Mertens.M_eq_summand]
  rw [<- Finset.sum_filter]
  rw [<- Nat.primesLE_eq_filter_Ioc_zero]
  rw [Finset.sum_add_distrib]
  ring
theorem log_sub_log_le_sub_div
    {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b <= (a - b) / b := by
  calc
    Real.log a - Real.log b = Real.log (a / b) := by
      rw [Real.log_div ha.ne' hb.ne']
    _ <= a / b - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (a - b) / b := by
      field_simp [hb.ne']
theorem one_lt_chebyshevTheta_of_three_le
    {x : Real} (hx : 3 <= x) :
    1 < Chebyshev.theta x := by
  have hThetaThree : Chebyshev.theta (3 : Real) = Real.log 6 := by
    rw [Chebyshev.theta_eq_log_primorial]
    have hPrimorial : primorial 3 = 6 := by decide
    have hFloor : Nat.floor (3 : Real) = 3 := by norm_num
    rw [hFloor, hPrimorial]
    norm_num
  have hLogSix : (1 : Real) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 6)]
    exact lt_trans Real.exp_one_lt_three (by norm_num)
  have hThetaMono := Chebyshev.theta_mono hx
  rw [hThetaThree] at hThetaMono
  exact lt_of_lt_of_le hLogSix hThetaMono
theorem nicolasHeightShift_le_thetaEndpoint
    {x : Real} (hx : 3 <= x) :
    Real.log (Real.log (Chebyshev.theta x)) -
        Real.log (Real.log x) <=
      nicolasThetaError x / (x * Real.log x) := by
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : Real) < 3) hx
  have hxOne : 1 < x := lt_of_lt_of_le (by norm_num : (1 : Real) < 3) hx
  have hThetaOne : 1 < Chebyshev.theta x :=
    one_lt_chebyshevTheta_of_three_le hx
  have hLogX : 0 < Real.log x := Real.log_pos hxOne
  have hLogTheta : 0 < Real.log (Chebyshev.theta x) :=
    Real.log_pos hThetaOne
  have hOuter := log_sub_log_le_sub_div hLogTheta hLogX
  have hInner := log_sub_log_le_sub_div
    (lt_trans (by norm_num : (0 : Real) < 1) hThetaOne) hxPos
  calc
    Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)
        <= (Real.log (Chebyshev.theta x) - Real.log x) / Real.log x := hOuter
    _ <= ((Chebyshev.theta x - x) / x) / Real.log x :=
      (div_le_div_iff_of_pos_right hLogX).2 hInner
    _ = nicolasThetaError x / (x * Real.log x) := by
      unfold nicolasThetaError
      field_simp [hxPos.ne', hLogX.ne'] <;> ring
theorem nicolasPrimeReciprocalSum_eq {x : Real} (hx : 2 <= x) :
    Finset.sum (Nat.primesLE (Nat.floor x)) (fun p => 1 / (p : Real)) =
      Real.log (Real.log x) + Mertens.M + nicolasThetaError x / (x * Real.log x) - nicolasK x := by
  have hFinset : Finset.filter Nat.Prime (Finset.Iic (Nat.floor x)) = Nat.primesLE (Nat.floor x) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesLE]
  have hRS := (Fact.out : (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)).choose_spec.2.2.1 x hx
  rw [hFinset] at hRS
  have hIntegral : integral (volume.restrict (Ioi x)) (fun y => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * Real.log y ^ 2)) =
      integral (volume.restrict (Ioi x)) (fun y => nicolasThetaError y * nicolasTailKernel y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hyPos : 0 < y := lt_trans (by norm_num) (lt_of_le_of_lt hx hy)
    have hyOne : y ≠ 1 := ne_of_gt (lt_trans (by norm_num) (lt_of_le_of_lt hx hy))
    have hLog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hyPos hyOne
    unfold nicolasThetaError nicolasTailKernel; field_simp; ring
  rw [hIntegral] at hRS
  simpa only [nicolasThetaError, nicolasK, Mertens.M] using hRS
theorem nicolasThetaTail_integrableOn_Ioi_two :
    IntegrableOn (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi 2) := by
  have h := (Fact.out : (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)).choose_spec.1
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hyPos : 0 < y := lt_trans (by norm_num) hy
  have hLog : Real.log y ≠ 0 := (Real.log_pos (lt_trans (by norm_num) hy)).ne'
  unfold nicolasThetaError nicolasTailKernel; field_simp; ring
theorem nicolasPsiTail_integrableOn_Ioi_three :
    IntegrableOn (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi 3) := by
  have h := (Fact.out : (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant)).choose_spec.2.1
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  unfold nicolasPsiError nicolasTailKernel; ring
theorem nicolasLogMertensOscillation_eq_components
    {x : Real} (hx : 3 <= x) :
    nicolasLogMertensOscillation x =
      (Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.M_eq_summand n) -
        (Mertens.M - Real.eulerMascheroniConstant)) +
      (Real.log (Real.log (Chebyshev.theta x)) -
        Real.log (Real.log x) -
        nicolasThetaError x / (x * Real.log x)) +
      nicolasK x := by
  have hxTwo : (2 : Real) <= x := le_trans (by norm_num) hx
  have hThetaOne : 1 < Chebyshev.theta x :=
    one_lt_chebyshevTheta_of_three_le hx
  have hLogTheta : 0 < Real.log (Chebyshev.theta x) :=
    Real.log_pos hThetaOne
  have hProduct : 0 < nicolasMertensProduct x :=
    nicolasMertensProduct_pos x
  unfold nicolasLogMertensOscillation nicolasFunction
  rw [Real.log_mul
      (mul_ne_zero (Real.exp_pos _).ne' hLogTheta.ne') hProduct.ne',
    Real.log_mul (Real.exp_pos _).ne' hLogTheta.ne', Real.log_exp,
    nicolasLogMertensProduct_eq_summandPrefix_sub_primeReciprocal,
    nicolasPrimeReciprocalSum_eq hxTwo]
  ring
theorem nicolasLogMertensOscillation_le_K_add_four_div
    {x : Real} (hx : 3 <= x) :
    nicolasLogMertensOscillation x <= nicolasK x + 4 / x := by
  have hxTwo : (2 : Real) <= x := le_trans (by norm_num) hx
  have hSummand := nicolasMertensSummandTail_le hxTwo
  have hSummandUpper :
      Finset.sum (Finset.Ioc 0 (Nat.floor x))
          (fun n => Mertens.M_eq_summand n) -
        (Mertens.M - Real.eulerMascheroniConstant) <= 4 / x :=
    le_trans (le_abs_self _) hSummand
  have hHeight := nicolasHeightShift_le_thetaEndpoint hx
  rw [nicolasLogMertensOscillation_eq_components hx]
  linarith
theorem nicolasTailKernel_eq_neg_deriv_inv_mul_log
    {t : Real} (ht : 1 < t) :
    nicolasTailKernel t =
      -deriv (fun s : Real => 1 / s / Real.log s) t := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos ht
  have hDeriv := deriv_fun_inv''
    (t.hasDerivAt_mul_log htPos.ne').differentiableAt
    (mul_ne_zero htPos.ne' hLog.ne')
  have hMulDeriv :
      deriv (fun s : Real => s * Real.log s) t = 1 + Real.log t := by
    have hMul := (hasDerivAt_id t).mul (Real.hasDerivAt_log htPos.ne')
    have hMulValue := hMul.deriv
    have hFun : (id * Real.log : Real -> Real) =
        (fun s : Real => s * Real.log s) := by
      funext s
      rfl
    rw [hFun] at hMulValue
    simp only [id_eq, one_mul] at hMulValue
    rw [hMulValue]
    field_simp [htPos.ne']
    ring
  simp only [div_div, fun s : Real => one_div (s * Real.log s), hDeriv,
    hMulDeriv]
  unfold nicolasTailKernel
  field_simp [htPos.ne', hLog.ne']
  ring
theorem nicolasPrimePowerIntegrand_norm_le
    {t : Real} (ht : 3 < t) :
    norm ((Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t) <=
      4 * t ^ (-(3 / 2 : Real)) := by
  have htPos : 0 < t := lt_trans (by norm_num) ht
  have htOne : 1 < t := lt_trans (by norm_num) ht
  have hLog : 0 < Real.log t := Real.log_pos htOne
  have hLogOne : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt htPos]
    exact lt_trans Real.exp_one_lt_three ht
  have hGapNonneg : 0 <= Chebyshev.psi t - Chebyshev.theta t :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi t)
  have hKernelNonneg : 0 <= nicolasTailKernel t :=
    nicolasTailKernel_nonneg htOne.le
  have hGap := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (le_trans (by norm_num) ht.le)
  rw [abs_of_nonneg hGapNonneg] at hGap
  have hInvLog : 1 / Real.log t <= 1 :=
    (div_le_one hLog).2 hLogOne.le
  have hPower : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : Real)) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast t 2, div_eq_mul_inv,
      <- Real.rpow_neg htPos.le, <- Real.rpow_add htPos]
    norm_num
  calc
    norm ((Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t) =
        (Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t := by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hGapNonneg hKernelNonneg)]
    _ <= (2 * Real.sqrt t * Real.log t) * nicolasTailKernel t :=
      mul_le_mul_of_nonneg_right hGap hKernelNonneg
    _ = (2 * Real.sqrt t / t ^ 2) *
        (1 + 1 / Real.log t) := by
      unfold nicolasTailKernel
      field_simp [htPos.ne', hLog.ne']
    _ <= (2 * Real.sqrt t / t ^ 2) * 2 := by
      apply mul_le_mul_of_nonneg_left
      . linarith
      . positivity
    _ = 4 * t ^ (-(3 / 2 : Real)) := by
      rw [show 2 * Real.sqrt t / t ^ 2 =
        2 * (Real.sqrt t / t ^ 2) by ring, hPower]
      ring
theorem nicolasPrimePowerIntegrand_integrableOn_Ioi_three :
    IntegrableOn
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) *
        nicolasTailKernel t) (Ioi 3) := by
  apply Integrable.mono'
    (g := fun t : Real => 4 * t ^ (-(3 / 2 : Real)))
  . exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 4
  . have hKernelMeas : Measurable nicolasTailKernel := by
      unfold nicolasTailKernel
      measurability
    exact ((Chebyshev.psi_mono.measurable.sub
      Chebyshev.theta_mono.measurable).mul hKernelMeas).aestronglyMeasurable
  . filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact nicolasPrimePowerIntegrand_norm_le ht
theorem nicolasTails_integrableEventually :
    Filter.Eventually (fun x : Real =>
      And
        (IntegrableOn
          (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi x))
        (IntegrableOn
          (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi x))) atTop := by
  filter_upwards [eventually_ge_atTop (3 : Real)] with x hx
  exact And.intro
    (nicolasThetaTail_integrableOn_Ioi_two.mono_set
      (Ioi_subset_Ioi (le_trans (by norm_num) hx)))
    (nicolasPsiTail_integrableOn_Ioi_three.mono_set (Ioi_subset_Ioi hx))
theorem nicolasJ_eq_K_add_primePowerTail
    {x : Real}
    (hK : IntegrableOn
      (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi x)) :
    nicolasJ x = nicolasK x + nicolasPrimePowerTail x := by
  have hGap : IntegrableOn
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) *
        nicolasTailKernel t) (Ioi x) := by
    have hSub := hJ.sub hK
    apply hSub.congr_fun
    . intro t ht
      change nicolasPsiError t * nicolasTailKernel t -
        nicolasThetaError t * nicolasTailKernel t =
          (Chebyshev.psi t - Chebyshev.theta t) * nicolasTailKernel t
      rw [<- sub_mul, nicolasPsiError_sub_thetaError]
    . exact measurableSet_Ioi
  unfold nicolasJ nicolasK nicolasPrimePowerTail
  rw [<- integral_add hK hGap]
  apply integral_congr_ae
  filter_upwards with t
  unfold nicolasPsiError nicolasThetaError
  ring
theorem nicolasK_le_J
    {x : Real} (hx : 1 <= x)
    (hK : IntegrableOn
      (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi x)) :
    nicolasK x <= nicolasJ x := by
  rw [nicolasJ_eq_K_add_primePowerTail hK hJ]
  exact le_add_of_nonneg_right (nicolasPrimePowerTail_nonneg hx)
theorem nicolasLogMertensOscillation_le_J_add_four_div
    {x : Real} (hx : 3 <= x)
    (hK : IntegrableOn
      (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi x))
    (hJ : IntegrableOn
      (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi x)) :
    nicolasLogMertensOscillation x <= nicolasJ x + 4 / x := by
  exact (nicolasLogMertensOscillation_le_K_add_four_div hx).trans
    (add_le_add (nicolasK_le_J (le_trans (by norm_num) hx) hK hJ)
      (le_refl (4 / x)))
theorem AtTopOmegaMinus.of_eventuallyLE
    {f g h : Real -> Real}
    (hg : AtTopOmegaMinus g h)
    (hfg : Filter.Eventually (fun x => f x <= g x) atTop) :
    AtTopOmegaMinus f h := by
  unfold AtTopOmegaMinus Asymptotics.AtTopOmegaMinus at hg
  unfold AtTopOmegaMinus Asymptotics.AtTopOmegaMinus
  choose c hc hLarge using hg
  refine Exists.intro c (And.intro hc ?_)
  intro X
  choose Y hY using eventually_atTop.mp hfg
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  exact hMain.trans (neg_le_neg (hY x hxY))
theorem rpow_neg_one_isLittleO_rpow_neg
    {b : Real} (hb : b < 1) :
    IsLittleO atTop
      (fun x : Real => x ^ (-(1 : Real)))
      (fun x : Real => x ^ (-b)) := by
  apply IsLittleO.of_bound
  intro c hc
  have hDecay : Tendsto
      (fun x : Real => x ^ (-(1 - b))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually
      (fun x : Real => x ^ (-(1 - b)) < c) atTop :=
    hDecay.eventually_lt_const hc
  filter_upwards [hSmall, eventually_gt_atTop (0 : Real)] with x hxSmall hxPos
  have hRecipPos : 0 < x ^ (-(1 : Real)) :=
    Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hRecipPos,
    abs_of_pos hMainPos]
  have hFactor :
      x ^ (-(1 : Real)) = x ^ (-b) * x ^ (-(1 - b)) := by
    rw [<- Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-(1 - b)) <= x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring
theorem four_div_isLittleO_rpow_neg
    {b : Real} (hb : b < 1) :
    IsLittleO atTop
      (fun x : Real => 4 / x)
      (fun x : Real => x ^ (-b)) := by
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using
    (rpow_neg_one_isLittleO_rpow_neg hb).const_mul_left 4
theorem nicolasLogMertensOscillation_omegaMinus_of_J
    {b : Real} {e : Real -> Real}
    (hJ : AtTopOmegaMinus nicolasJ (fun x : Real => x ^ (-b)))
    (he : IsLittleO atTop e (fun x : Real => x ^ (-b)))
    (hUpper : Filter.Eventually (fun x =>
      nicolasLogMertensOscillation x <= nicolasJ x + e x) atTop) :
    AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b)) := by
  have hScalePos : Filter.Eventually
      (fun x : Real => 0 < x ^ (-b)) atTop := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    exact Real.rpow_pos_of_pos hx _
  exact (hJ.add_isLittleO hScalePos he).of_eventuallyLE hUpper
theorem nicolasLogMertensOscillation_omegaMinus_of_J_integrable
    {b : Real} (hb : b < 1)
    (hJ : AtTopOmegaMinus nicolasJ (fun x : Real => x ^ (-b)))
    (hIntegrable : Filter.Eventually (fun x : Real =>
      And
        (IntegrableOn
          (fun t => nicolasThetaError t * nicolasTailKernel t) (Ioi x))
        (IntegrableOn
          (fun t => nicolasPsiError t * nicolasTailKernel t) (Ioi x))) atTop) :
    AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b)) := by
  apply nicolasLogMertensOscillation_omegaMinus_of_J hJ
    (four_div_isLittleO_rpow_neg hb)
  filter_upwards [hIntegrable, eventually_ge_atTop (3 : Real)] with x hInt hx
  exact nicolasLogMertensOscillation_le_J_add_four_div hx hInt.1 hInt.2
theorem nicolasLogMertensOscillation_omegaMinus_of_J_proved_upper
    {b : Real} (hb : b < 1)
    (hJ : AtTopOmegaMinus nicolasJ (fun x : Real => x ^ (-b))) :
    AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b)) := by
  exact nicolasLogMertensOscillation_omegaMinus_of_J_integrable hb hJ
    nicolasTails_integrableEventually
end
end Robin1984
end S_10

section S_11
open Set
namespace MeasureTheory
section
def tailTriangle (v : Real → Real) (F : Real → Complex) (a t : Real) : Complex :=
  if a ≤ t then (v a : Complex) * F t else 0
theorem integral_tailTriangle_left
    {x t : Real} (v : Real → Real) (F : Real → Complex) :
    integral (volume.restrict (Ioi x)) (fun a => tailTriangle v F a t) =
      ((integral (volume.restrict (Ioc x t)) v : Real) : Complex) * F t := by
  have hFunction : (fun a => tailTriangle v F a t) =
      (Iic t).indicator (fun a : Real => (v a : Complex) * F t) := by
    funext a
    simp [tailTriangle, Set.indicator]
  rw [hFunction, setIntegral_indicator measurableSet_Iic]
  have hSet : Set.inter (Ioi x) (Iic t) = Ioc x t := by
    ext a
    rfl
  change integral (volume.restrict (Set.inter (Ioi x) (Iic t)))
    (fun a : Real => (v a : Complex) * F t) = _
  rw [hSet, integral_mul_const, integral_complex_ofReal]
theorem integral_norm_tailTriangle_left
    {x t : Real} {v : Real → Real} (F : Real → Complex)
    (hv : ∀ a : Real, x < a → 0 ≤ v a) :
    integral (volume.restrict (Ioi x)) (fun a => ‖tailTriangle v F a t‖) =
      integral (volume.restrict (Ioc x t)) v * ‖F t‖ := by
  have hFunction : (fun a : Real => ‖tailTriangle v F a t‖) =
      (Iic t).indicator (fun a : Real => ‖(v a : Complex)‖ * ‖F t‖) := by
    funext a
    by_cases ha : a ≤ t <;> simp [tailTriangle, Set.indicator, ha]
  rw [hFunction, setIntegral_indicator measurableSet_Iic]
  have hSet : Set.inter (Ioi x) (Iic t) = Ioc x t := by
    ext a
    rfl
  change integral (volume.restrict (Set.inter (Ioi x) (Iic t)))
    (fun a : Real => ‖(v a : Complex)‖ * ‖F t‖) = _
  rw [hSet, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a ha
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv a ha.1)]
theorem integral_tailTriangle_right
    {x a : Real} (ha : x < a) (v : Real → Real) (F : Real → Complex) :
    integral (volume.restrict (Ioi x)) (fun t => tailTriangle v F a t) =
      (v a : Complex) * integral (volume.restrict (Ioi a)) F := by
  have hFunction : (fun t => tailTriangle v F a t) =
      (Ici a).indicator (fun t : Real => (v a : Complex) * F t) := by
    funext t
    simp [tailTriangle, Set.indicator]
  rw [hFunction, setIntegral_indicator measurableSet_Ici]
  have hSet : Set.inter (Ioi x) (Ici a) = Ici a := by
    apply inter_eq_right.mpr
    intro t ht
    exact lt_of_lt_of_le ha ht
  change integral (volume.restrict (Set.inter (Ioi x) (Ici a)))
    (fun t : Real => (v a : Complex) * F t) = _
  rw [hSet, integral_Ici_eq_integral_Ioi, integral_const_mul]
theorem complete_tail_reweight
    {x : Real} {h v : Real → Real} {F : Real → Complex}
    (hvMeas : Measurable v) (hFMeas : Measurable F)
    (hv : ∀ a : Real, x < a → 0 ≤ v a)
    (hvInt : ∀ t : Real, x < t → IntegrableOn v (Ioc x t))
    (hPrimitive : ∀ t : Real, x < t →
      integral (volume.restrict (Ioc x t)) v = h t - h x)
    (hF : IntegrableOn F (Ioi x))
    (hWeighted : IntegrableOn (fun t : Real => (h t : Complex) * F t) (Ioi x)) :
    And (IntegrableOn (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x))
      (integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) =
        (h x : Complex) * integral (volume.restrict (Ioi x)) F +
          integral (volume.restrict (Ioi x)) (fun a : Real =>
            (v a : Complex) * integral (volume.restrict (Ioi a)) F)) := by
  let J : Prod Real Real → Complex := fun z => tailTriangle v F z.1 z.2
  have hMeas : Measurable J := by
    unfold J tailTriangle
    apply Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    · fun_prop
    · exact measurable_const
  have hLeftInt : ∀ t : Real, x < t →
      IntegrableOn (fun a : Real => tailTriangle v F a t) (Ioi x) := by
    intro t ht
    have hFunction : (fun a => tailTriangle v F a t) =
        (Iic t).indicator (fun a : Real => (v a : Complex) * F t) := by
      funext a
      simp [tailTriangle, Set.indicator]
    rw [hFunction, integrableOn_indicator_iff measurableSet_Iic]
    have hSet : Set.inter (Iic t) (Ioi x) = Ioc x t := by
      ext a
      change And (a ≤ t) (x < a) ↔ And (x < a) (a ≤ t)
      exact and_comm
    change IntegrableOn (fun a : Real => (v a : Complex) * F t)
      (Set.inter (Iic t) (Ioi x))
    rw [hSet]
    exact (hvInt t ht).ofReal.mul_const (F t)
  have hNormInt : IntegrableOn (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => ‖J (a, t)‖)) (Ioi x) := by
    have hRaw := (hWeighted.sub (hF.const_mul (h x : Complex))).norm
    apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.sub_apply, J]
    rw [integral_norm_tailTriangle_left F hv, hPrimitive t ht]
    have hDiff : 0 ≤ h t - h x := by
      rw [← hPrimitive t ht]
      apply setIntegral_nonneg measurableSet_Ioc
      intro a ha
      exact hv a ha.1
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDiff]
  have hJoint : Integrable J
      ((volume.restrict (Ioi x)).prod (volume.restrict (Ioi x))) := by
    apply (integrable_prod_iff' hMeas.aestronglyMeasurable).mpr
    refine And.intro ?_ hNormInt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hLeftInt t ht
  have hRightInt : IntegrableOn (fun a : Real =>
      (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x) := by
    apply IntegrableOn.congr_fun hJoint.integral_prod_left _ measurableSet_Ioi
    intro a ha
    exact integral_tailTriangle_right ha v F
  have hSwap := integral_integral_swap (f := tailTriangle v F) hJoint
  have hLeft : integral (volume.restrict (Ioi x)) (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => J (a, t))) =
      integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) -
        (h x : Complex) * integral (volume.restrict (Ioi x)) F := by
    calc
      _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
          (h t : Complex) * F t - (h x : Complex) * F t) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only [J]
        rw [integral_tailTriangle_left, hPrimitive t ht, Complex.ofReal_sub, sub_mul]
      _ = _ := by
        rw [integral_sub hWeighted (hF.const_mul (h x : Complex)), integral_const_mul]
  have hRight : integral (volume.restrict (Ioi x)) (fun a : Real =>
      integral (volume.restrict (Ioi x)) (fun t : Real => J (a, t))) =
      integral (volume.restrict (Ioi x)) (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    exact integral_tailTriangle_right ha v F
  change integral (volume.restrict (Ioi x)) (fun a : Real =>
      integral (volume.restrict (Ioi x)) (fun t : Real => J (a, t))) =
    integral (volume.restrict (Ioi x)) (fun t : Real =>
      integral (volume.restrict (Ioi x)) (fun a : Real => J (a, t))) at hSwap
  rw [hLeft, hRight] at hSwap
  refine And.intro hRightInt ?_
  exact (sub_eq_iff_eq_add.mp hSwap.symm).trans (add_comm _ _)
end
end MeasureTheory
end S_11

section S_12
namespace Robin1984
section
open MeasureTheory Set
abbrev robinTailTriangle :
    (Real -> Real) -> (Real -> Complex) -> Real -> Real -> Complex :=
  MeasureTheory.tailTriangle
theorem integral_robinTailTriangle_left
    {x t : Real} (v : Real -> Real) (F : Real -> Complex) :
    integral (volume.restrict (Ioi x)) (fun a => robinTailTriangle v F a t) =
      ((integral (volume.restrict (Ioc x t)) v : Real) : Complex) * F t :=
  MeasureTheory.integral_tailTriangle_left v F
theorem integral_norm_robinTailTriangle_left
    {x t : Real} {v : Real -> Real} (F : Real -> Complex)
    (hv : forall a : Real, x < a -> 0 <= v a) :
    integral (volume.restrict (Ioi x)) (fun a => norm (robinTailTriangle v F a t)) =
      integral (volume.restrict (Ioc x t)) v * norm (F t) :=
  MeasureTheory.integral_norm_tailTriangle_left F hv
theorem integral_robinTailTriangle_right
    {x a : Real} (ha : x < a) (v : Real -> Real) (F : Real -> Complex) :
    integral (volume.restrict (Ioi x)) (fun t => robinTailTriangle v F a t) =
      (v a : Complex) * integral (volume.restrict (Ioi a)) F :=
  MeasureTheory.integral_tailTriangle_right ha v F
theorem robin_complete_tail_reweight
    {x : Real} {h v : Real -> Real} {F : Real -> Complex}
    (hvMeas : Measurable v) (hFMeas : Measurable F)
    (hv : forall a : Real, x < a -> 0 <= v a)
    (hvInt : forall t : Real, x < t -> IntegrableOn v (Ioc x t))
    (hPrimitive : forall t : Real, x < t ->
      integral (volume.restrict (Ioc x t)) v = h t - h x)
    (hF : IntegrableOn F (Ioi x))
    (hWeighted : IntegrableOn (fun t : Real => (h t : Complex) * F t) (Ioi x)) :
    And (IntegrableOn (fun a : Real =>
        (v a : Complex) * integral (volume.restrict (Ioi a)) F) (Ioi x))
      (integral (volume.restrict (Ioi x)) (fun t : Real => (h t : Complex) * F t) =
        (h x : Complex) * integral (volume.restrict (Ioi x)) F +
          integral (volume.restrict (Ioi x)) (fun a : Real =>
            (v a : Complex) * integral (volume.restrict (Ioi a)) F)) :=
  MeasureTheory.complete_tail_reweight hvMeas hFMeas hv hvInt hPrimitive hF hWeighted
end
end Robin1984
end S_12

section S_13
namespace Robin1984
section
open MeasureTheory Set
def robinEndpointReweight (t : Real) : Real :=
  t * (Real.log t + 1) / (2 * Real.log t + 1)
def robinEndpointReweightDerivative (t : Real) : Real :=
  Real.log t * (2 * Real.log t + 3) / (2 * Real.log t + 1)^2
theorem hasDerivAt_robinEndpointReweight {t : Real} (ht : 1 < t) :
    HasDerivAt robinEndpointReweight (robinEndpointReweightDerivative t) t := by
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one ht)
  have hLog := Real.log_pos ht
  have hDenom : Not (2 * Real.log t + 1 = 0) := by positivity
  have hNumerator := (hasDerivAt_id t).mul ((Real.hasDerivAt_log htZero).add_const 1)
  have hDenominator := ((Real.hasDerivAt_log htZero).const_mul 2).add_const 1
  have hRaw := hNumerator.div hDenominator hDenom
  change HasDerivAt robinEndpointReweight _ t at hRaw
  apply hRaw.congr_deriv
  unfold robinEndpointReweightDerivative
  dsimp only [Pi.mul_apply, id_eq]
  field_simp [htZero, hDenom] <;> ring
theorem robinEndpointReweightDerivative_bounds {t : Real} (ht : 1 < t) :
    And (0 <= robinEndpointReweightDerivative t) (robinEndpointReweightDerivative t <= 1) := by
  have hLog := Real.log_pos ht
  have hDenom : 0 < (2 * Real.log t + 1)^2 := by positivity
  unfold robinEndpointReweightDerivative
  constructor
  . positivity
  . apply (div_le_one hDenom).mpr
    nlinarith [sq_nonneg (Real.log t)]
theorem robinEndpointReweight_mul_weight_two {t : Real} (ht : 1 < t) :
    robinEndpointReweight t * robinRealWeight 2 t = robinRealWeight 1 t := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hDenom : Not (2 * Real.log t + 1 = 0) := by
    have hLog := Real.log_pos ht
    positivity
  have hDenom' : Not (Real.log t * 2 + 1 = 0) := by
    simpa only [mul_comm] using hDenom
  unfold robinEndpointReweight robinRealWeight
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hTwo : t^(-2 : Real) = Inv.inv (t^2) := by
    norm_num [Real.rpow_neg htPos.le]
  have hThree : t^(-3 : Real) = Inv.inv (t^3) := by
    norm_num [Real.rpow_neg htPos.le]
  rw [hTwo, hThree]
  field_simp [htPos.ne', hDenom, hDenom', (Real.log_pos ht).ne'] <;> ring
theorem continuousOn_robinEndpointReweightDerivative {x : Real} (hx : 1 < x) :
    ContinuousOn robinEndpointReweightDerivative (Ici x) := by
  intro t ht
  have htOne : 1 < t := lt_of_lt_of_le hx ht
  have htZero : Not (t = 0) := ne_of_gt (lt_trans Real.zero_lt_one htOne)
  have hDenom : Not (2 * Real.log t + 1 = 0) := by
    have hLog := Real.log_pos htOne
    positivity
  have hPow : Not ((2 * Real.log t + 1)^2 = 0) := pow_ne_zero 2 hDenom
  apply ContinuousAt.continuousWithinAt
  unfold robinEndpointReweightDerivative
  fun_prop (disch := assumption)
theorem integral_robinEndpointReweightDerivative
    {x t : Real} (hx : 1 < x) (ht : x <= t) :
    integral (volume.restrict (Ioc x t)) robinEndpointReweightDerivative =
      robinEndpointReweight t - robinEndpointReweight x := by
  have hCont : ContinuousOn robinEndpointReweightDerivative (Icc x t) :=
    (continuousOn_robinEndpointReweightDerivative hx).mono (fun a ha => ha.1)
  have hInt : IntervalIntegrable robinEndpointReweightDerivative volume x t :=
    hCont.intervalIntegrable_of_Icc ht
  rw [<- intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hInt
  intro a ha
  rw [uIcc_of_le ht] at ha
  exact hasDerivAt_robinEndpointReweight (lt_of_lt_of_le hx ha.1)
theorem robin_weighted_integral_reweight
    {x : Real} (hx : 1 < x) {G : Real -> Complex} (hG : Measurable G)
    (hOne : IntegrableOn (fun t : Real => G t * (robinRealWeight 1 t : Complex)) (Ioi x))
    (hTwo : IntegrableOn (fun t : Real => G t * (robinRealWeight 2 t : Complex)) (Ioi x)) :
    And (IntegrableOn (fun a : Real => (robinEndpointReweightDerivative a : Complex) *
        integral (volume.restrict (Ioi a))
          (fun t : Real => G t * (robinRealWeight 2 t : Complex))) (Ioi x))
      (integral (volume.restrict (Ioi x))
          (fun t : Real => G t * (robinRealWeight 1 t : Complex)) =
        (robinEndpointReweight x : Complex) * integral (volume.restrict (Ioi x))
          (fun t : Real => G t * (robinRealWeight 2 t : Complex)) +
        integral (volume.restrict (Ioi x)) (fun a : Real =>
          (robinEndpointReweightDerivative a : Complex) * integral (volume.restrict (Ioi a))
            (fun t : Real => G t * (robinRealWeight 2 t : Complex)))) := by
  have hProduct (t : Real) (ht : x < t) :
      (robinEndpointReweight t : Complex) * (G t * (robinRealWeight 2 t : Complex)) =
        G t * (robinRealWeight 1 t : Complex) := by
    calc
      _ = G t * ((robinEndpointReweight t * robinRealWeight 2 t : Real) : Complex) := by
        push_cast
        ring
      _ = _ := by rw [robinEndpointReweight_mul_weight_two (lt_trans hx ht)]
  have hWeighted : IntegrableOn (fun t : Real =>
      (robinEndpointReweight t : Complex) * (G t * (robinRealWeight 2 t : Complex))) (Ioi x) := by
    apply hOne.congr_fun _ measurableSet_Ioi
    intro t ht
    exact (hProduct t ht).symm
  have hResult := robin_complete_tail_reweight
    (h := robinEndpointReweight) (v := robinEndpointReweightDerivative)
    (F := fun t : Real => G t * (robinRealWeight 2 t : Complex))
    (by unfold robinEndpointReweightDerivative; fun_prop)
    (by unfold robinRealWeight; fun_prop)
    (fun a ha => (robinEndpointReweightDerivative_bounds (lt_trans hx ha)).1)
    (fun t ht => ((continuousOn_robinEndpointReweightDerivative hx).mono
      (show Icc x t <= Ici x from fun a ha => ha.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun t ht => integral_robinEndpointReweightDerivative hx ht.le) hTwo hWeighted
  refine And.intro hResult.1 ?_
  rw [<- hResult.2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (hProduct t ht).symm
theorem cpow_mul_robinRealWeight_eq
    (n : Nat) (rho : Complex) {t : Real} (ht : 1 < t) :
    (t : Complex)^rho * (robinRealWeight n t : Complex) =
      (t : Complex)^(rho - (n : Complex) - 1) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have htZero : Not ((t : Complex) = 0) := Complex.ofReal_ne_zero.mpr htPos.ne'
  unfold robinRealWeight
  rw [Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  push_cast
  rw [<- mul_assoc, <- Complex.cpow_add _ _ htZero]
  congr 2
  ring
theorem robinZeroKernel_eq_integral_cpow_weight
    (n : Nat) (rho : Complex) {x : Real} (hx : 1 < x) :
    robinZeroKernel n rho x = integral (volume.restrict (Ioi x))
      (fun t : Real => (t : Complex)^rho * (robinRealWeight n t : Complex)) := by
  unfold robinZeroKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (cpow_mul_robinRealWeight_eq n rho (lt_trans hx ht)).symm
theorem integrableOn_cpow_mul_robinRealWeight
    {n : Nat} {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < n) :
    IntegrableOn (fun t : Real => (t : Complex)^rho * (robinRealWeight n t : Complex)) (Ioi x) := by
  have hExp : (rho - (n : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hOne := integrableOn_cpow_div_log_pow hx hExp 1
  have hTwo := integrableOn_cpow_div_log_pow hx hExp 2
  have hRaw := (hOne.const_mul (n : Complex)).add hTwo
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only [Pi.add_apply]
  rw [cpow_mul_robinRealWeight_eq n rho (lt_trans hx ht)]
  simp only [pow_one]
  push_cast
  have hLog : Not ((Real.log t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (lt_trans hx ht)).ne'
  field_simp [hLog] <;> ring
theorem robinZeroKernel_one_reweight
    {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < 1) :
    And (IntegrableOn (fun a : Real =>
        (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a) (Ioi x))
      (robinZeroKernel 1 rho x = (robinEndpointReweight x : Complex) * robinZeroKernel 2 rho x +
        integral (volume.restrict (Ioi x)) (fun a : Real =>
          (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a)) := by
  have hOne : rho.re < (1 : Nat) := by simpa using hRe
  have hTwo : rho.re < (2 : Nat) := by norm_num; linarith
  have hRaw := robin_weighted_integral_reweight hx
    (G := fun t : Real => (t : Complex)^rho) (by fun_prop)
    (integrableOn_cpow_mul_robinRealWeight hx hOne)
    (integrableOn_cpow_mul_robinRealWeight hx hTwo)
  have hInt : IntegrableOn (fun a : Real =>
      (robinEndpointReweightDerivative a : Complex) * robinZeroKernel 2 rho a) (Ioi x) := by
    apply hRaw.1.congr_fun _ measurableSet_Ioi
    intro a ha
    dsimp only
    rw [robinZeroKernel_eq_integral_cpow_weight 2 rho (lt_trans hx ha)]
  refine And.intro hInt ?_
  rw [robinZeroKernel_eq_integral_cpow_weight 1 rho hx,
    robinZeroKernel_eq_integral_cpow_weight 2 rho hx]
  rw [hRaw.2]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [robinZeroKernel_eq_integral_cpow_weight 2 rho (lt_trans hx ha)]
end
end Robin1984
end S_13

section S_14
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
theorem digamma_eq_tsum {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    digamma z = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)) := by
  rw [(hasSum_digamma hz).tsum_eq]
  ring
theorem continuousOn_digamma_of_re_ge_norm_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn digamma ({z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}) := by
  set s : Set ℂ := {z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hseries : ContinuousOn
      (fun z : ℂ => ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + z))) s := by
    refine continuousOn_tsum
      (f := fun m (z : ℂ) => 1 / ((m : ℂ) + 1) - 1 / ((m : ℂ) + z))
      (u := fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) ?hf hu ?hbound
    · intro m
      have hden : ContinuousOn (fun z : ℂ => ((m : ℂ) + z)⁻¹) s := by
        refine (continuousOn_const.add continuousOn_id).inv₀ ?_
        intro z hz hzero
        change (m : ℂ) + z = 0 at hzero
        have hza : a ≤ z.re := hz.1
        have hzpos : 0 < (((m : ℂ) + z) : ℂ).re := by
          rw [add_re, natCast_re]
          have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
          linarith [ha, hza, hm_nonneg]
        rw [hzero] at hzpos
        norm_num at hzpos
      simpa only [one_div] using continuousOn_const.fun_sub hden
    · intro m z hz
      have h := norm_inv_add_one_sub_inv_le ha ha1 hz.1 hz.2 m
      simpa [one_div, add_comm] using h
  exact (continuousOn_const.add hseries).congr fun z hz => by
    exact digamma_eq_tsum fun n hzn => by
      have hre := congrArg Complex.re hzn
      have hza : a ≤ z.re := hz.1
      have hzpos : 0 < z.re := lt_of_lt_of_le ha hz.1
      have hre' : z.re = -(n : ℝ) := by
        simpa using hre
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
theorem continuousAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    ContinuousAt digamma z₀ := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := by
    rw [ha_def]
    exact lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact min_le_right _ _
  have hcont := continuousOn_digamma_of_re_ge_norm_le (a := a) (R := R) ha ha1
  have hs_mem :
      ({z : ℂ | a ≤ z.re} ∩ {z : ℂ | ‖z‖ ≤ R}) ∈ 𝓝 z₀ := by
    have hopen : IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hzopen : z₀ ∈ ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
      constructor
      · have hale : a ≤ z₀.re / 2 := by
          rw [ha_def]
          exact min_le_left _ _
        exact lt_of_le_of_lt hale (by linarith)
      · rw [hR_def]
        exact lt_add_of_pos_right ‖z₀‖ (by norm_num : (0 : ℝ) < 1)
    exact mem_of_superset (hopen.mem_nhds hzopen) fun z hz => by
      have hleft : a < z.re := hz.1
      have hright : ‖z‖ < R := hz.2
      constructor
      · exact le_of_lt hleft
      · exact le_of_lt hright
  exact hcont.continuousAt hs_mem
theorem differentiableOn_digamma_of_re_gt_norm_lt {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    DifferentiableOn ℂ digamma ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
  set s : Set ℂ := {z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hseries : DifferentiableOn ℂ
      (fun z : ℂ => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)) s := by
    refine (differentiableOn_const (-(Real.eulerMascheroniConstant : ℂ))).add ?_
    refine differentiableOn_tsum_of_summable_norm hu ?hterm hs_open ?hbound
    · intro m z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      have hden : z + (m : ℂ) ≠ 0 := by
        intro hzero
        have hza : a < z.re := hz.1
        have hpos : 0 < (z + (m : ℂ)).re := by
          rw [add_re, natCast_re]
          have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
          linarith [hza, hm_nonneg]
        rw [hzero] at hpos
        norm_num at hpos
      have hc : DifferentiableAt ℂ (fun _ : ℂ => (((m : ℂ) + 1)⁻¹ : ℂ)) z :=
        differentiableAt_const _
      have hinv : DifferentiableAt ℂ (fun w : ℂ => (w + (m : ℂ))⁻¹) z :=
        (differentiableAt_id.add_const (m : ℂ)).inv hden
      simpa [one_div, add_comm] using hc.sub hinv
    · intro m z hz
      exact norm_inv_add_one_sub_inv_le ha ha1 (le_of_lt hz.1) (le_of_lt hz.2) m
  refine hseries.congr fun z hz => ?_
  have hpoles : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n hzn
    have hre := congrArg Complex.re hzn
    simp only [neg_re, natCast_re] at hre
    have hzpos : 0 < z.re := lt_trans ha hz.1
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  rw [digamma_eq_tsum hpoles]
  congr 1
  apply tsum_congr
  intro n
  rw [one_div, one_div, add_comm z (n : ℂ)]
theorem differentiableAt_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ digamma z₀ := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := by
    rw [ha_def]
    exact lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact min_le_right _ _
  have hdiff := differentiableOn_digamma_of_re_gt_norm_lt (a := a) (R := R) ha ha1
  have hs_mem :
      ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) ∈ 𝓝 z₀ := by
    have hopen : IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hzopen : z₀ ∈ ({z : ℂ | a < z.re} ∩ {z : ℂ | ‖z‖ < R}) := by
      constructor
      · have hale : a ≤ z₀.re / 2 := by
          rw [ha_def]
          exact min_le_left _ _
        exact lt_of_le_of_lt hale (by linarith)
      · rw [hR_def]
        exact lt_add_of_pos_right ‖z₀‖ (by norm_num : (0 : ℝ) < 1)
    exact hopen.mem_nhds hzopen
  exact hdiff.differentiableAt hs_mem
set_option maxHeartbeats 800000 in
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
theorem exists_norm_digamma_div_two_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖digamma (w / 2)‖ ≤ C * Real.log (|w.im| + 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_digamma_le_log (a := a / 2) (b := b / 2) (by linarith)
  refine ⟨C, hC, fun w hwa hwb => ?_⟩
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hre2 : (w / 2).re = w.re / 2 := by rw [h2, div_ofReal_re]
  have him2 : (w / 2).im = w.im / 2 := by rw [h2, div_ofReal_im]
  have h := hbound (w / 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
  refine le_trans h ?_
  have him_le : |(w / 2).im| + 2 ≤ |w.im| + 2 := by
    rw [him2, abs_div]
    have h4 : (0 : ℝ) ≤ |w.im| := abs_nonneg _
    have h5 : |(2 : ℝ)| = 2 := by norm_num
    rw [h5]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) him_le) hC.le
end Complex
end S_14

section S_15
namespace Robin1984
section
open Complex MeasureTheory Set
def robinCutoffMellinTest (n : Nat) (x t : Real) : Complex :=
  if t <= x then
    (x : Complex) ^ (-(n : Complex)) *
      (((Inv.inv (Real.log x) : Real) : Complex))
  else
    (t : Complex) ^ (-(n : Complex)) *
      (((Inv.inv (Real.log t) : Real) : Complex))
theorem continuous_robinCutoffMellinTest
    (n : Nat) {x : Real} (hx : 1 < x) :
    Continuous (robinCutoffMellinTest n x) := by
  unfold robinCutoffMellinTest
  apply continuous_if_le continuous_id continuous_const
  . exact continuous_const.continuousOn
  . intro t ht
    have htOne : 1 < t := lt_of_lt_of_le hx ht
    have htZero : Not (t = 0) :=
      ne_of_gt (lt_trans Real.zero_lt_one htOne)
    have hLogZero : Not (Real.log t = 0) :=
      ne_of_gt (Real.log_pos htOne)
    have hPower : ContinuousAt (fun y : Real =>
        (y : Complex) ^ (-(n : Complex))) t :=
      Complex.continuousAt_ofReal_cpow_const t (-(n : Complex)) (Or.inr htZero)
    have hLogInv : ContinuousAt (fun y : Real => Inv.inv (Real.log y)) t :=
      ((Real.hasDerivAt_log htZero).inv hLogZero).continuousAt
    exact (hPower.mul
      (Complex.continuous_ofReal.continuousAt.comp hLogInv)).continuousWithinAt
  . intro t ht
    dsimp at ht
    rw [ht]
theorem robinCutoffMellinIntegrand_eq_lower
    (n : Nat) (s : Complex) {x t : Real} (ht : t <= x) :
    (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t =
      (t : Complex) ^ (s - 1) *
        ((x : Complex) ^ (-(n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex))) := by
  simp only [robinCutoffMellinTest, if_pos ht]
theorem robinCutoffMellinIntegrand_eq_upper
    (n : Nat) (s : Complex) {x t : Real} (hx : 1 < x) (ht : x < t) :
    (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t =
      (t : Complex) ^ (s - (n : Complex) - 1) *
        (((Inv.inv (Real.log t) : Real) : Complex)) := by
  have htZero : Not ((t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_trans (lt_trans Real.zero_lt_one hx) ht))
  simp only [robinCutoffMellinTest, if_neg (not_le.mpr ht)]
  rw [<- mul_assoc, <- Complex.cpow_add (s - 1) (-(n : Complex)) htZero]
  congr 1
  congr 1
  ring
theorem mellinConvergent_robinCutoffMellinTest
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x)
    (hsPos : 0 < s.re) (hsLt : s.re < n) :
    MellinConvergent (robinCutoffMellinTest n x) s := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLowExponent : -1 < (s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hHighExponent : (s - (n : Complex) - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
    linarith
  have hLowBase :
      IntegrableOn (fun t : Real => (t : Complex) ^ (s - 1)) (Ioc 0 x) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxPos.le).mp
      (intervalIntegral.intervalIntegrable_cpow' hLowExponent)
  have hLow :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioc 0 x) := by
    have hLowScaled :
        IntegrableOn (fun t : Real =>
          (t : Complex) ^ (s - 1) *
            ((x : Complex) ^ (-(n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex)))) (Ioc 0 x) :=
      hLowBase.mul_const _
    exact hLowScaled.congr_fun
      (fun t ht => (robinCutoffMellinIntegrand_eq_lower n s ht.2).symm)
      measurableSet_Ioc
  have hHighBase :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - (n : Complex) - 1) *
          (((Inv.inv (Real.log t) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx hHighExponent 1
  have hHigh :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioi x) := by
    exact hHighBase.congr_fun
      (fun t ht => (robinCutoffMellinIntegrand_eq_upper n s hx ht).symm)
      measurableSet_Ioi
  unfold MellinConvergent
  simp only [smul_eq_mul]
  rw [<- Ioc_union_Ioi_eq_Ioi hxPos.le]
  exact hLow.union hHigh
theorem mellin_robinCutoffMellinTest_eq_zeroKernel_div
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x)
    (hsPos : 0 < s.re) (hsLt : s.re < n) :
    mellin (robinCutoffMellinTest n x) s = robinZeroKernel n s x / s := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hxZero : Not ((x : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hxPos)
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsPos
    norm_num at hsPos
  have hLogZero : Not (Real.log x = 0) := ne_of_gt (Real.log_pos hx)
  have hConv := mellinConvergent_robinCutoffMellinTest hx hsPos hsLt
  have hIntegrable :
      IntegrableOn (fun t : Real =>
        (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using hConv
  have hLow := hIntegrable.mono_set (Ioc_subset_Ioi_self : Ioc 0 x <= Ioi 0)
  have hHigh := hIntegrable.mono_set (Ioi_subset_Ioi hxPos.le)
  unfold mellin
  simp only [smul_eq_mul]
  rw [<- Ioc_union_Ioi_eq_Ioi hxPos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLow hHigh]
  have hLower :
      integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
        (x : Complex) ^ (s - (n : Complex)) /
          (s * ((Real.log x : Real) : Complex)) := by
    calc
      integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
          integral (volume.restrict (Ioc 0 x)) (fun t : Real =>
            (t : Complex) ^ (s - 1) *
              ((x : Complex) ^ (-(n : Complex)) *
                (((Inv.inv (Real.log x) : Real) : Complex)))) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        exact robinCutoffMellinIntegrand_eq_lower n s ht.2
      _ = ((x : Complex) ^ s / s) *
          ((x : Complex) ^ (-(n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) := by
        rw [integral_mul_const,
          <- intervalIntegral.integral_of_le hxPos.le,
          integral_cpow (Or.inl (by
            simp only [Complex.sub_re, Complex.one_re]
            linarith : -1 < (s - 1).re))]
        rw [show s - 1 + 1 = s by ring]
        simp only [Complex.ofReal_zero, Complex.zero_cpow hsZero, sub_zero]
      _ = ((x : Complex) ^ s * (x : Complex) ^ (-(n : Complex))) /
          (s * ((Real.log x : Real) : Complex)) := by
        push_cast
        field_simp [hsZero, hLogZero]
      _ = (x : Complex) ^ (s - (n : Complex)) /
          (s * ((Real.log x : Real) : Complex)) := by
        rw [<- Complex.cpow_add s (-(n : Complex)) hxZero]
        congr 2
  have hUpper :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
          (t : Complex) ^ (s - 1) * robinCutoffMellinTest n x t) =
        robinCpowLogTail (s - (n : Complex)) 1 x := by
    unfold robinCpowLogTail
    simp only [pow_one]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact robinCutoffMellinIntegrand_eq_upper n s hx ht
  rw [hLower, hUpper]
  exact (robinZeroKernel_div_rho_eq_boundary_div_add_tail_one hsZero hx hsLt).symm
theorem integrable_inverseSquare_verticalLine
    {a : Real} (ha : Not (a = 0)) :
    Integrable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) := by
  have hScaled :
      Integrable (fun t : Real => Inv.inv (1 + (t / a) ^ (2 : Nat))) :=
    integrable_inv_one_add_sq.comp_div ha
  have hMajor :
      Integrable (fun t : Real =>
        Inv.inv (1 + (t / a) ^ (2 : Nat)) * Inv.inv (a ^ (2 : Nat))) :=
    hScaled.mul_const _
  apply hMajor.congr
  filter_upwards with t
  have hNormSq :
      norm ((a : Complex) + (t : Complex) * Complex.I) ^ (2 : Nat) =
        a ^ (2 : Nat) + t ^ (2 : Nat) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hSumPos : 0 < a ^ (2 : Nat) + t ^ (2 : Nat) := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)
  rw [inv_pow, hNormSq]
  field_simp [ha, ne_of_gt hSumPos]
theorem norm_robinZeroKernelRemainder_bracket_le_re
    {n : Nat} {s : Complex} {x : Real} (hx : 1 < x) (hs : s.re < n) :
    norm
        (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (s - (n : Complex)) 3 x) <=
      x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat))) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have haRe : (s - (n : Complex)).re < 0 := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hMainNorm :
      norm
          (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat)) =
        x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) := by
    rw [norm_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxPos,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLogPos]
    simp only [Complex.sub_re, Complex.natCast_re]
    rw [div_eq_mul_inv]
  have hTail :
      norm (robinCpowLogTail (s - (n : Complex)) 3 x) <=
        (-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)) := by
    simpa only [Complex.sub_re, Complex.natCast_re] using
      norm_robinCpowLogTail_le hx haRe 3
  calc
    norm
        (-((x : Complex) ^ (s - (n : Complex))) /
            ((Real.log x : Real) : Complex) ^ (2 : Nat) +
          2 * robinCpowLogTail (s - (n : Complex)) 3 x) <=
        norm (-((x : Complex) ^ (s - (n : Complex))) /
          ((Real.log x : Real) : Complex) ^ (2 : Nat)) +
          norm (2 * robinCpowLogTail (s - (n : Complex)) 3 x) :=
      norm_add_le _ _
    _ = x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * norm (robinCpowLogTail (s - (n : Complex)) 3 x) := by
      rw [hMainNorm, norm_mul]
      norm_num
    _ <= _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail zero_le_two)
theorem norm_nat_div_sub_div_le_inverseSquares
    (n : Nat) (s : Complex) :
    norm (((n : Complex) / ((n : Complex) - s)) / s) <=
      ((n : Real) / 2) *
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) := by
  have hOppNorm :
      norm ((n : Complex) - s) = norm (s - (n : Complex)) := by
    rw [show (n : Complex) - s = -(s - (n : Complex)) by ring, norm_neg]
  have hAM :
      Inv.inv (norm (s - (n : Complex))) * Inv.inv (norm s) <=
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) / 2 := by
    nlinarith [sq_nonneg
      (Inv.inv (norm s) - Inv.inv (norm (s - (n : Complex))))]
  rw [norm_div, norm_div, Complex.norm_natCast, hOppNorm]
  calc
    (n : Real) / norm (s - (n : Complex)) / norm s =
        (n : Real) *
          (Inv.inv (norm (s - (n : Complex))) * Inv.inv (norm s)) := by ring
    _ <= (n : Real) *
        (((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) / 2) :=
      mul_le_mul_of_nonneg_left hAM (Nat.cast_nonneg n)
    _ = _ := by ring
theorem norm_robinZeroKernel_div_le_inverseSquares
    {n : Nat} (hn : 1 <= n) {s : Complex} (hsZero : Not (s = 0))
    {x : Real} (hx : 1 < x) (hs : s.re < n) :
    norm (robinZeroKernel n s x / s) <=
      (((n : Real) / 2) * x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) *
        ((Inv.inv (norm s)) ^ (2 : Nat) +
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) +
      (x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
        2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
          Inv.inv ((Real.log x) ^ (3 : Nat)))) *
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos : 0 < Real.log x := Real.log_pos hx
  have hFactorNorm :
      norm ((x : Complex) ^ (s - (n : Complex)) *
        (((Inv.inv (Real.log x) : Real) : Complex))) =
        x ^ (s.re - (n : Real)) * Inv.inv (Real.log x) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxPos,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLogPos)]
    simp only [Complex.sub_re, Complex.natCast_re]
  have hFactorNonneg : 0 <= x ^ (s.re - (n : Real)) * Inv.inv (Real.log x) :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) (inv_nonneg.mpr hLogPos.le)
  have hMain :
      norm ((((n : Complex) / ((n : Complex) - s)) *
          (x : Complex) ^ (s - (n : Complex)) *
          (((Inv.inv (Real.log x) : Real) : Complex))) / s) <=
        (((n : Real) / 2) * x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) *
          ((Inv.inv (norm s)) ^ (2 : Nat) +
            (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) := by
    have hRewrite :
        (((n : Complex) / ((n : Complex) - s)) *
            (x : Complex) ^ (s - (n : Complex)) *
            (((Inv.inv (Real.log x) : Real) : Complex))) / s =
          (((n : Complex) / ((n : Complex) - s)) / s) *
            ((x : Complex) ^ (s - (n : Complex)) *
              (((Inv.inv (Real.log x) : Real) : Complex))) := by ring
    rw [hRewrite, norm_mul, hFactorNorm]
    calc
      norm (((n : Complex) / ((n : Complex) - s)) / s) *
          (x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) <=
          (((n : Real) / 2) *
            ((Inv.inv (norm s)) ^ (2 : Nat) +
              (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat))) *
            (x ^ (s.re - (n : Real)) * Inv.inv (Real.log x)) :=
        mul_le_mul_of_nonneg_right
          (norm_nat_div_sub_div_le_inverseSquares n s) hFactorNonneg
      _ = _ := by ring
  have hRem :
      norm (robinZeroKernelRemainder n s x / s) <=
        (x ^ (s.re - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
          2 * ((-x ^ (s.re - (n : Real)) / (s.re - (n : Real))) *
            Inv.inv ((Real.log x) ^ (3 : Nat)))) *
          (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
    rw [robinZeroKernelRemainder_div_rho hsZero, norm_mul, norm_inv, norm_pow]
    have hB := norm_robinZeroKernelRemainder_bracket_le_re hx hs
    have h := mul_le_mul_of_nonneg_left hB
      (inv_nonneg.mpr (sq_nonneg (norm (s - (n : Complex)))))
    simpa only [inv_pow, mul_comm] using h
  rw [robinZeroKernel_eq_main_add_remainder hn hx hs, add_div]
  exact (norm_add_le _ _).trans (add_le_add hMain hRem)
theorem verticalIntegrable_mellin_robinCutoffMellinTest
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) :
    Complex.VerticalIntegrable (mellin (robinCutoffMellinTest n x)) c := by
  let A : Real := ((n : Real) / 2) * x ^ (c - (n : Real)) * Inv.inv (Real.log x)
  let B : Real := x ^ (c - (n : Real)) * Inv.inv ((Real.log x) ^ (2 : Nat)) +
    2 * ((-x ^ (c - (n : Real)) / (c - (n : Real))) *
      Inv.inv ((Real.log x) ^ (3 : Nat)))
  have hcZero : Not (c = 0) := ne_of_gt hcPos
  have hcnZero : Not (c - (n : Real) = 0) := ne_of_lt (sub_neg.mpr hcLt)
  have hC := integrable_inverseSquare_verticalLine hcZero
  have hN := integrable_inverseSquare_verticalLine hcnZero
  have hMajor : Integrable (fun t : Real =>
      A *
          ((Inv.inv (norm ((c : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat) +
            (Inv.inv (norm (((c - (n : Real) : Real) : Complex) +
              (t : Complex) * Complex.I))) ^ (2 : Nat)) +
        B * (Inv.inv (norm (((c - (n : Real) : Real) : Complex) +
          (t : Complex) * Complex.I))) ^ (2 : Nat)) :=
    ((hC.add hN).const_mul A).add (hN.const_mul B)
  have hPowerMeas : Measurable (fun z : Prod Real Real =>
      (z.2 : Complex) ^ ((c : Complex) + (z.1 : Complex) * Complex.I - 1)) := by
    fun_prop
  have hTestMeas : Measurable (fun z : Prod Real Real => robinCutoffMellinTest n x z.2) :=
    (continuous_robinCutoffMellinTest n hx).measurable.comp measurable_snd
  have hJoint := (hPowerMeas.mul hTestMeas).stronglyMeasurable
  have hLineMeas : AEStronglyMeasurable (fun t : Real =>
      mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I))
      volume := by
    have h : StronglyMeasurable (fun t : Real =>
        integral (volume.restrict (Ioi (0 : Real))) (fun u : Real =>
          (u : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I - 1) *
            robinCutoffMellinTest n x u)) := hJoint.integral_prod_right'
    simpa only [mellin, smul_eq_mul] using h.aestronglyMeasurable
  unfold Complex.VerticalIntegrable
  apply hMajor.mono' hLineMeas
  filter_upwards with t
  have hsRe : ((c : Complex) + (t : Complex) * Complex.I).re = c := by simp
  have hsZero : Not (((c : Complex) + (t : Complex) * Complex.I) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    rw [hsRe, Complex.zero_re] at hRe
    exact hcZero hRe
  have hsPos : 0 < ((c : Complex) + (t : Complex) * Complex.I).re := by
    rw [hsRe]
    exact hcPos
  have hsLt : ((c : Complex) + (t : Complex) * Complex.I).re < (n : Real) := by
    rw [hsRe]
    exact hcLt
  rw [mellin_robinCutoffMellinTest_eq_zeroKernel_div hx hsPos hsLt]
  have hBound := norm_robinZeroKernel_div_le_inverseSquares hn hsZero hx hsLt
  have hShift :
      (c : Complex) + (t : Complex) * Complex.I - (n : Complex) =
        ((c - (n : Real) : Real) : Complex) + (t : Complex) * Complex.I := by
    push_cast
    ring
  simpa only [hsRe, hShift, A, B] using hBound
theorem mellinInv_mellin_robinCutoffMellinTest
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {t : Real} (ht : 0 < t) :
    mellinInv c (mellin (robinCutoffMellinTest n x)) t =
      robinCutoffMellinTest n x t := by
  apply mellinInv_mellin_eq c (robinCutoffMellinTest n x) ht
  . exact mellinConvergent_robinCutoffMellinTest hx
      (by simpa using hcPos) (by simpa using hcLt)
  . exact verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  . exact (continuous_robinCutoffMellinTest n hx).continuousAt
theorem robin_summable_vonMangoldt_cpow
    {s : Complex} (hs : 1 < s.re) :
    Summable (fun m : Nat =>
      (ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ s) := by
  refine (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).congr ?_
  intro m
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg => rw [LSeries.term_of_ne_zero hm]
theorem robin_tsum_vonMangoldt_eq_neg_logDeriv
    {s : Complex} (hs : 1 < s.re) :
    tsum (fun m : Nat =>
      (ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ s) =
      -deriv riemannZeta s / riemannZeta s := by
  rw [<- ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg => rw [LSeries.term_of_ne_zero hm]
theorem norm_vonMangoldt_vertical_eq
    (c t : Real) (m : Nat) :
    norm ((ArithmeticFunction.vonMangoldt m : Complex) /
        (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) =
      norm ((ArithmeticFunction.vonMangoldt m : Complex) /
        (m : Complex) ^ (c : Complex)) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m),
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
      simp
theorem integral_vonMangoldt_series_mul
    {c : Real} (hc : 1 < c) {H : Real -> Complex} (hH : Integrable H) :
    tsum (fun m : Nat => integral volume (fun t : Real =>
        ((ArithmeticFunction.vonMangoldt m : Complex) /
          (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) * H t)) =
      integral volume (fun t : Real =>
        (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) * H t) := by
  let F : Nat -> Real -> Complex := fun m t =>
    ((ArithmeticFunction.vonMangoldt m : Complex) /
      (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) * H t
  let A : Nat -> Real := fun m =>
    norm ((ArithmeticFunction.vonMangoldt m : Complex) /
      (m : Complex) ^ (c : Complex))
  have hNorm : forall m : Nat, forall t : Real, norm (F m t) = A m * norm (H t) := by
    intro m t
    dsimp [F, A]
    rw [norm_mul, norm_vonMangoldt_vertical_eq]
  have hFInt : forall m : Nat, Integrable (F m) := by
    intro m
    have hCoeffMeas : Measurable (fun t : Real =>
        (ArithmeticFunction.vonMangoldt m : Complex) /
          (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) := by
      fun_prop
    have hFMeas : AEStronglyMeasurable (F m) volume :=
      hCoeffMeas.aestronglyMeasurable.mul hH.aestronglyMeasurable
    apply (hH.norm.const_mul (A m)).mono' hFMeas
    filter_upwards with t
    rw [hNorm]
  have hNormIntegral : forall m : Nat,
      integral volume (fun t : Real => norm (F m t)) =
        A m * integral volume (fun t : Real => norm (H t)) := by
    intro m
    have hFunction : (fun t : Real => norm (F m t)) =
        (fun t : Real => A m * norm (H t)) := by
      funext t
      exact hNorm m t
    rw [hFunction, integral_const_mul]
  have hASum : Summable A := by
    exact (robin_summable_vonMangoldt_cpow (s := (c : Complex)) (by simpa using hc)).norm
  have hNormSum : Summable (fun m : Nat => integral volume (fun t : Real => norm (F m t))) := by
    have h := hASum.mul_right (integral volume (fun t : Real => norm (H t)))
    exact h.congr (fun m => (hNormIntegral m).symm)
  calc
    tsum (fun m : Nat => integral volume (F m)) =
        integral volume (fun t : Real => tsum (fun m : Nat => F m t)) :=
      integral_tsum_of_summable_integral_norm hFInt hNormSum
    _ = integral volume (fun t : Real =>
        (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) * H t) := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F]
      rw [tsum_mul_right, robin_tsum_vonMangoldt_eq_neg_logDeriv (by simpa using hc)]
theorem vonMangoldt_mul_robinCutoffMellinTest_eq_integral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) (m : Nat) :
    (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real) =
      (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          ((ArithmeticFunction.vonMangoldt m : Complex) /
            (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I)) := by
  by_cases hm : m = 0
  case pos => simp [hm]
  case neg =>
    have hmPos : 0 < (m : Real) := by
      exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hInv := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt hmPos
    simp only [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
      Complex.ofReal_natCast] at hInv
    rw [<- hInv]
    calc
      (ArithmeticFunction.vonMangoldt m : Complex) *
          ((((1 / (2 * Real.pi) : Real) : Complex)) *
            integral volume (fun t : Real =>
              (m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) =
          (((1 / (2 * Real.pi) : Real) : Complex)) *
            ((ArithmeticFunction.vonMangoldt m : Complex) *
              integral volume (fun t : Real =>
                (m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                  mellin (robinCutoffMellinTest n x)
                    ((c : Complex) + (t : Complex) * Complex.I))) := by ring
      _ = (((1 / (2 * Real.pi) : Real) : Complex)) *
          integral volume (fun t : Real =>
            (ArithmeticFunction.vonMangoldt m : Complex) *
              ((m : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) := by
        rw [integral_const_mul]
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        rw [Complex.cpow_neg, div_eq_mul_inv]
        ring
theorem robinPrimePowerSum_eq_safeLineIntegral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hc : 1 < c) (hcLt : c < n) :
    tsum (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) *
          robinCutoffMellinTest n x (m : Real)) =
      (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          (-deriv riemannZeta ((c : Complex) + (t : Complex) * Complex.I) /
            riemannZeta ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I)) := by
  have hcPos : 0 < c := lt_trans Real.zero_lt_one hc
  have hVertical := verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  have hSwap := integral_vonMangoldt_series_mul hc hVertical
  calc
    tsum (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) *
          robinCutoffMellinTest n x (m : Real)) =
        tsum (fun m : Nat =>
          (((1 / (2 * Real.pi) : Real) : Complex)) *
            integral volume (fun t : Real =>
              ((ArithmeticFunction.vonMangoldt m : Complex) /
                (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
                mellin (robinCutoffMellinTest n x)
                  ((c : Complex) + (t : Complex) * Complex.I))) := by
      apply tsum_congr
      intro m
      exact vonMangoldt_mul_robinCutoffMellinTest_eq_integral hn hx hcPos hcLt m
    _ = (((1 / (2 * Real.pi) : Real) : Complex)) *
        tsum (fun m : Nat => integral volume (fun t : Real =>
          ((ArithmeticFunction.vonMangoldt m : Complex) /
            (m : Complex) ^ ((c : Complex) + (t : Complex) * Complex.I)) *
            mellin (robinCutoffMellinTest n x)
              ((c : Complex) + (t : Complex) * Complex.I))) := by
      rw [tsum_mul_left]
    _ = _ := by rw [hSwap]
theorem integrable_vertical_resolvent_joint
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    Integrable (fun z : Prod Real Real => H z.1 *
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1))
      (volume.prod (volume.restrict (Ioi (1 : Real)))) := by
  have hPower : IntegrableOn (fun u : Real => u ^ (rho.re - c - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) Real.zero_lt_one
  have hMajor := hH.norm.mul_prod hPower
  have hPowerMeas : Measurable (fun z : Prod Real Real =>
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1)) := by
    fun_prop
  have hMeas : AEStronglyMeasurable (fun z : Prod Real Real => H z.1 *
      (z.2 : Complex) ^ (rho - ((c : Complex) + (z.1 : Complex) * Complex.I) - 1))
      (volume.prod (volume.restrict (Ioi (1 : Real)))) :=
    hH.aestronglyMeasurable.comp_fst.mul hPowerMeas.aestronglyMeasurable
  apply hMajor.mono' hMeas
  have hMem : Filter.Eventually (fun z : Prod Real Real => 1 < z.2)
      (ae (volume.prod (volume.restrict (Ioi (1 : Real))))) := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioi.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hMem] with z hz
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < z.2)]
  simp
theorem integral_vertical_resolvent_eq_inverse_tail
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        (u : Complex) ^ (rho - 1) * integral volume (fun t : Real =>
          (u : Complex) ^ (-((c : Complex) + (t : Complex) * Complex.I)) * H t)) := by
  have hJoint := integrable_vertical_resolvent_joint hH hRho
  have hInner : forall t : Real,
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1)) =
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho) := by
    intro t
    rw [integral_const_mul, integral_Ioi_cpow_of_lt (by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      linarith : (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1).re < -1)
        Real.zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow, sub_add_cancel]
    have hDen : rho - ((c : Complex) + (t : Complex) * Complex.I) =
        -((c : Complex) + (t : Complex) * Complex.I - rho) := by ring
    rw [hDen]
    simp only [div_eq_mul_inv, inv_neg, neg_mul, one_mul, neg_neg]
  calc
    integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral volume (fun t : Real =>
        integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
          H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1))) := by
        apply integral_congr_ae
        filter_upwards with t
        exact (hInner t).symm
    _ = integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        integral volume (fun t : Real =>
          H t * (u : Complex) ^ (rho - ((c : Complex) + (t : Complex) * Complex.I) - 1))) :=
      integral_integral_swap hJoint
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      have huZero : Not ((u : Complex) = 0) :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans Real.zero_lt_one hu))
      rw [<- integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [show rho - ((c : Complex) + (t : Complex) * Complex.I) - 1 =
          (rho - 1) + (-((c : Complex) + (t : Complex) * Complex.I)) by ring,
        Complex.cpow_add _ _ huZero]
      ring
theorem robinCutoffMellin_resolvent_pairing
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {rho : Complex} (hRho : rho.re < c) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) /
            ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
        (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) := by
  rw [integral_vertical_resolvent_eq_inverse_tail
    (verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt) hRho,
    <- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have hInv := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt
    (lt_trans Real.zero_lt_one hu)
  simp only [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul] at hInv
  have hScaled := congrArg (fun v : Complex => (u : Complex) ^ (rho - 1) * v) hInv
  simpa only [mul_left_comm, mul_assoc, mul_comm] using! hScaled
end
end Robin1984
end S_15

section S_16
namespace Robin1984
section
open Complex MeasureTheory Set
theorem integrableOn_robinCutoffMellinTest_power_tail
    {n : Nat} {x : Real} (hx : 1 < x) {rho : Complex} (hRho : rho.re < n) :
    IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioi 1) := by
  have hInterval : Not (Membership.mem (uIcc (1 : Real) x) 0) := by
    rw [uIcc_of_le hx.le]
    simp
  have hLowBase : IntegrableOn (fun u : Real => (u : Complex) ^ (rho - 1))
      (Ioc 1 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
      (intervalIntegral.intervalIntegrable_cpow (Or.inr hInterval))
  have hLowScaled : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) *
        ((x : Complex)^(-(n : Complex)) * (((Inv.inv (Real.log x) : Real) : Complex))))
      (Ioc 1 x) := hLowBase.mul_const _
  have hLow : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioc 1 x) :=
    hLowScaled.congr_fun
      (fun u hu => (robinCutoffMellinIntegrand_eq_lower n rho hu.2).symm)
      measurableSet_Ioc
  have hHighBase : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - (n : Complex) - 1) *
        (((Inv.inv (Real.log u) : Real) : Complex))) (Ioi x) := by
    simpa using integrableOn_cpow_div_log_pow hx (by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
      linarith : (rho - (n : Complex) - 1).re < -1) 1
  have hHigh : IntegrableOn (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) (Ioi x) :=
    hHighBase.congr_fun
      (fun u hu => (robinCutoffMellinIntegrand_eq_upper n rho hx hu).symm)
      measurableSet_Ioi
  rw [<- Ioc_union_Ioi_eq_Ioi hx.le]
  exact hLow.union hHigh
theorem robinCutoffMellinTest_power_tail_eq
    {n : Nat} {x : Real} (hx : 1 < x) {rho : Complex}
    (hRhoZero : Not (rho = 0)) (hRho : rho.re < n) :
    integral (volume.restrict (Ioi (1 : Real))) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      robinZeroKernel n rho x / rho - robinCutoffMellinTest n x 1 / rho := by
  have hxZero : Not ((x : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans Real.zero_lt_one hx))
  have hInterval : Not (Membership.mem (uIcc (1 : Real) x) 0) := by
    rw [uIcc_of_le hx.le]
    simp
  have hExpZero : Not (rho - 1 = -1) := by
    intro h
    apply hRhoZero
    linear_combination h
  have hInt := integrableOn_robinCutoffMellinTest_power_tail hx hRho
  have hLow := hInt.mono_set (Ioc_subset_Ioi_self : Ioc 1 x <= Ioi 1)
  have hHigh := hInt.mono_set (Ioi_subset_Ioi hx.le)
  rw [<- Ioc_union_Ioi_eq_Ioi hx.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLow hHigh]
  have hLowValue : integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      ((x : Complex)^rho - 1) / rho * robinCutoffMellinTest n x 1 := by
    calc
      integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
          (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
        integral (volume.restrict (Ioc (1 : Real) x)) (fun u : Real =>
          (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x 1) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        simp only [robinCutoffMellinTest, if_pos hu.2, if_pos hx.le]
      _ = _ := by
        rw [integral_mul_const, <- intervalIntegral.integral_of_le hx.le,
          integral_cpow (Or.inr (And.intro hExpZero hInterval))]
        simp
  have hHighValue : integral (volume.restrict (Ioi x)) (fun u : Real =>
      (u : Complex) ^ (rho - 1) * robinCutoffMellinTest n x u) =
      robinCpowLogTail (rho - (n : Complex)) 1 x := by
    unfold robinCpowLogTail
    simp only [pow_one]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact robinCutoffMellinIntegrand_eq_upper n rho hx hu
  rw [hLowValue, hHighValue,
    robinZeroKernel_div_rho_eq_boundary_div_add_tail_one hRhoZero hx hRho]
  have hCpow : (x : Complex)^rho * (x : Complex)^(-(n : Complex)) =
      (x : Complex)^(rho - (n : Complex)) := by
    rw [<- Complex.cpow_add _ _ hxZero]
    congr 1
  simp only [robinCutoffMellinTest, if_pos hx.le, Complex.ofReal_inv]
  have hLog : Not (((Real.log x : Real) : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hx))
  field_simp [hRhoZero, hLog]
  linear_combination hCpow
theorem integrable_vertical_resolvent
    {H : Real -> Complex} (hH : Integrable H) {c : Real} {rho : Complex}
    (hRho : rho.re < c) :
    Integrable (fun t : Real =>
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) := by
  have hPos : 0 < c - rho.re := sub_pos.mpr hRho
  have hCoeffMeas : Measurable (fun t : Real =>
      Inv.inv ((c : Complex) + (t : Complex) * Complex.I - rho)) := by
    fun_prop
  have hMeas : AEStronglyMeasurable (fun t : Real =>
      H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) volume := by
    simpa only [div_eq_mul_inv] using!
      hH.aestronglyMeasurable.mul hCoeffMeas.aestronglyMeasurable
  apply (hH.norm.div_const (c - rho.re)).mono' hMeas
  filter_upwards with t
  have hDen : c - rho.re <= norm ((c : Complex) + (t : Complex) * Complex.I - rho) := by
    calc
      c - rho.re <= abs (c - rho.re) := le_abs_self _
      _ <= norm ((c : Complex) + (t : Complex) * Complex.I - rho) := by
        simpa using Complex.abs_re_le_norm
          ((c : Complex) + (t : Complex) * Complex.I - rho)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg (H t)) hPos hDen
theorem robinCutoffMellin_paired_zero_atom
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n)
    {rho : Complex} (hRhoZero : Not (rho = 0)) (hRho : rho.re < c) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
            (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) =
      robinZeroKernel n rho x / rho := by
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I)
  have hLine : Integrable H :=
    verticalIntegrable_mellin_robinCutoffMellinTest hn hx hcPos hcLt
  have hResolvent := integrable_vertical_resolvent hLine hRho
  have hConst := hLine.div_const rho
  have hAtOne : (((1 / (2 * Real.pi) : Real) : Complex)) *
      integral volume H = robinCutoffMellinTest n x 1 := by
    have h := mellinInv_mellin_robinCutoffMellinTest hn hx hcPos hcLt Real.zero_lt_one
    simpa only [mellinInv, Complex.ofReal_one, Complex.one_cpow,
      RCLike.real_smul_eq_coe_mul, smul_eq_mul, one_mul, H] using! h
  have hFunction : (fun t : Real => H t *
      (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) =
      (fun t : Real => H t / ((c : Complex) + (t : Complex) * Complex.I - rho) +
        H t / rho) := by
    funext t
    ring
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) = _
  rw [hFunction, integral_add hResolvent hConst, mul_add]
  have hPair : (((1 / (2 * Real.pi) : Real) : Complex)) *
      integral volume (fun t : Real =>
        H t / ((c : Complex) + (t : Complex) * Complex.I - rho)) =
      robinZeroKernel n rho x / rho - robinCutoffMellinTest n x 1 / rho := by
    rw [robinCutoffMellin_resolvent_pairing hn hx hcPos hcLt hRho,
      robinCutoffMellinTest_power_tail_eq hx hRhoZero (lt_trans hRho hcLt)]
  rw [hPair, integral_div, <- mul_div_assoc, hAtOne]
  ring
end
end Robin1984
end S_16

section S_17
namespace Robin1984
section
open Complex MeasureTheory Set
theorem inv_rpow_three_halves_eq {r : Real} (hr : 0 < r) :
    (Inv.inv r) ^ (3 / 2 : Real) = 1 / (r * Real.sqrt r) := by
  rw [<- Real.rpow_neg_eq_inv_rpow, Real.rpow_neg hr.le]
  rw [show (3 / 2 : Real) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hr, Real.rpow_one, <- Real.sqrt_eq_rpow, one_div]
theorem inv_triple_product_le_three_halves
    {R a b : Real} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hTriangle : R <= a + b) :
    1 / (R * a * b) <=
      2 * (Inv.inv R) ^ (3 / 2 : Real) *
        ((Inv.inv a) ^ (3 / 2 : Real) + (Inv.inv b) ^ (3 / 2 : Real)) := by
  rw [inv_rpow_three_halves_eq hR, inv_rpow_three_halves_eq ha,
    inv_rpow_three_halves_eq hb]
  have hRSqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have haSqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hbSqrt : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hOrdered : forall u v : Real, 0 < u -> 0 < v -> u <= v ->
      R <= u + v ->
      1 / (R * u * v) <= 2 * (1 / (R * Real.sqrt R)) * (1 / (u * Real.sqrt u)) := by
    intro u v hu hv huv hRuv
    have hUSqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hProductSq : (Real.sqrt R * Real.sqrt u)^2 <= (2 * v)^2 := by
      rw [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hu.le]
      have hRu : R * u <= (u + v) * u := mul_le_mul_of_nonneg_right hRuv hu.le
      have huSq : u * u <= v * v := mul_self_le_mul_self hu.le huv
      have hvu : v * u <= v * v := mul_le_mul_of_nonneg_left huv hv.le
      nlinarith [sq_nonneg v]
    have hProduct : Real.sqrt R * Real.sqrt u <= 2 * v := by
      nlinarith [sq_nonneg (Real.sqrt R * Real.sqrt u - 2 * v)]
    have hDen : R * Real.sqrt R * (u * Real.sqrt u) / 2 <= R * u * v := by
      nlinarith [mul_le_mul_of_nonneg_left hProduct (by positivity : 0 <= R * u)]
    calc
      1 / (R * u * v) <= 1 / (R * Real.sqrt R * (u * Real.sqrt u) / 2) :=
        one_div_le_one_div_of_le (by positivity) hDen
      _ = 2 * (1 / (R * Real.sqrt R)) * (1 / (u * Real.sqrt u)) := by
        field_simp
  rcases le_total a b with hab | hba
  . have h := hOrdered a b ha hb hab hTriangle
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  . have h := hOrdered b a hb ha hba (by linarith)
    have hSwap : R * a * b = R * b * a := by ring
    rw [hSwap]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)
theorem integrable_three_halves_verticalLine
    {a : Real} (ha : 1 <= a) :
    Integrable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)) := by
  have hBase : Integrable (fun t : Real => (1 + norm t) ^ (-(3 / 2 : Real))) :=
    integrable_one_add_norm (by norm_num)
  have hMajor := hBase.const_mul ((2 : Real) ^ (3 / 2 : Real))
  have hMeas : Measurable (fun t : Real =>
      (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)) := by
    fun_prop
  apply hMajor.mono' hMeas.aestronglyMeasurable
  filter_upwards with t
  let s : Complex := (a : Complex) + (t : Complex) * Complex.I
  have hRe : a <= norm s := by
    calc
      a <= abs a := le_abs_self a
      _ <= norm s := by simpa [s] using Complex.abs_re_le_norm s
  have hIm : norm t <= norm s := by
    simpa [s, Real.norm_eq_abs] using Complex.abs_im_le_norm s
  have hNormPos : 0 < norm s := by linarith
  have hOnePos : 0 < 1 + norm t := by positivity
  have hLower : (1 + norm t) / 2 <= norm s := by linarith
  have hInv : Inv.inv (norm s) <= 2 * Inv.inv (1 + norm t) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < (1 + norm t) / 2) hLower
    simpa only [one_div, inv_div, div_eq_mul_inv, mul_inv, inv_inv,
      one_mul, mul_one, mul_comm] using h
  have hNonneg : 0 <= (Inv.inv (norm s)) ^ (3 / 2 : Real) :=
    Real.rpow_nonneg (inv_nonneg.mpr hNormPos.le) _
  change norm ((Inv.inv (norm s)) ^ (3 / 2 : Real)) <= _
  rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
  calc
    (Inv.inv (norm s)) ^ (3 / 2 : Real) <=
        (2 * Inv.inv (1 + norm t)) ^ (3 / 2 : Real) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hNormPos.le) hInv (by norm_num)
    _ = (2 : Real) ^ (3 / 2 : Real) * (1 + norm t) ^ (-(3 / 2 : Real)) := by
      rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hOnePos.le),
        <- Real.rpow_neg_eq_inv_rpow]
theorem exists_robinCutoffMellin_safeLine_majorant
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Exists fun C : Real => And (0 <= C) (forall t : Real,
      norm (mellin (robinCutoffMellinTest n x)
        ((3 / 2 : Complex) + (t : Complex) * Complex.I)) <=
        C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) := by
  let A : Real := ((n : Real) / 2) * x ^ ((3 / 2 : Real) - n) * Inv.inv (Real.log x)
  let B : Real := x ^ ((3 / 2 : Real) - n) * Inv.inv ((Real.log x)^2) +
    2 * ((-x ^ ((3 / 2 : Real) - n) / ((3 / 2 : Real) - n)) *
      Inv.inv ((Real.log x)^3))
  refine Exists.intro (10 * abs A + 9 * abs B) (And.intro (by positivity) ?_)
  intro t
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hsPos : 0 < s.re := by rw [hsRe]; norm_num
  have hsLt : s.re < (n : Real) := by rw [hsRe]; linarith
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsPos
    norm_num at hsPos
  have hnZero : Not (s - (n : Complex) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re, hsRe] at hRe
    linarith
  have hsNorm : 0 < norm s := norm_pos_iff.mpr hsZero
  have hnNorm : 0 < norm (s - (n : Complex)) := norm_pos_iff.mpr hnZero
  have hSq : norm s ^ (2 : Nat) <= 9 * norm (s - (n : Complex)) ^ (2 : Nat) := by
    have hSqS : norm s ^ (2 : Nat) = (9 / 4 : Real) + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      ring
    have hSqN : norm (s - (n : Complex)) ^ (2 : Nat) =
        ((3 / 2 : Real) - n)^2 + t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      ring
    rw [hSqS, hSqN]
    have hProduct : 0 <= ((n : Real) - 1) * ((n : Real) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg t]
  have hInv : (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) <=
      9 * (Inv.inv (norm s)) ^ (2 : Nat) := by
    have h := one_div_le_one_div_of_le
      (by positivity : 0 < norm s ^ (2 : Nat) / 9)
      (by linarith : norm s ^ (2 : Nat) / 9 <= norm (s - (n : Complex)) ^ (2 : Nat))
    simpa only [inv_pow, one_div, inv_div, div_eq_mul_inv, mul_inv, inv_inv,
      one_mul, mul_one, mul_comm] using h
  have hRaw : norm (mellin (robinCutoffMellinTest n x) s) <=
      A * ((Inv.inv (norm s)) ^ (2 : Nat) +
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)) +
      B * (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat) := by
    rw [mellin_robinCutoffMellinTest_eq_zeroKernel_div hx hsPos hsLt]
    simpa only [hsRe, A, B] using
      norm_robinZeroKernel_div_le_inverseSquares (by omega : 1 <= n) hsZero hx hsLt
  apply hRaw.trans
  have hAbs := add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity :
      0 <= (Inv.inv (norm s)) ^ (2 : Nat) +
        (Inv.inv (norm (s - (n : Complex)))) ^ (2 : Nat)))
    (mul_le_mul_of_nonneg_right (le_abs_self B)
      (sq_nonneg (Inv.inv (norm (s - (n : Complex))))))
  have hTransport := mul_le_mul_of_nonneg_left hInv
    (add_nonneg (abs_nonneg A) (abs_nonneg B))
  change _ <= (10 * abs A + 9 * abs B) * (Inv.inv (norm s)) ^ (2 : Nat)
  nlinarith
theorem norm_paired_hadamard_atom_mul_le
    {C : Real} (hC : 0 <= C) {z rho : Complex} {t : Real}
    (hRho : rho.re = (1 / 2 : Real))
    (hz : norm z <= C *
      (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    norm (z * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) <=
      2 * C * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real) +
         (Inv.inv (norm ((1 : Complex) + ((t - rho.im : Real) : Complex) * Complex.I))) ^
           (3 / 2 : Real)) := by
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hShift : s - rho =
      (1 : Complex) + ((t - rho.im : Real) : Complex) * Complex.I := by
    apply Complex.ext
    . simp [s, hRho]
      ring
    . simp [s]
  have hRhoZero : Not (rho = 0) := by
    intro h
    rw [h] at hRho
    norm_num at hRho
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsRe
    norm_num at hsRe
  have hSubZero : Not (s - rho = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, hsRe, hRho] at hReal
    norm_num at hReal
  have hR : 0 < norm rho := norm_pos_iff.mpr hRhoZero
  have ha : 0 < norm s := norm_pos_iff.mpr hsZero
  have hb : 0 < norm (s - rho) := norm_pos_iff.mpr hSubZero
  have hTriangle : norm rho <= norm s + norm (s - rho) := by
    calc
      norm rho = norm (s - (s - rho)) := by congr 1; ring
      _ <= norm s + norm (s - rho) := norm_sub_le _ _
  have hAtom : 1 / (s - rho) + 1 / rho = s / (rho * (s - rho)) := by
    field_simp
    ring
  change norm (z * (1 / (s - rho) + 1 / rho)) <= _
  change norm z <= C * (Inv.inv (norm s)) ^ (2 : Nat) at hz
  rw [norm_mul, hAtom, norm_div, norm_mul]
  calc
    norm z * (norm s / (norm rho * norm (s - rho))) <=
        (C * (Inv.inv (norm s)) ^ (2 : Nat)) *
          (norm s / (norm rho * norm (s - rho))) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = C * (1 / (norm rho * norm s * norm (s - rho))) := by
      field_simp
    _ <= C * (2 * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real))) :=
      mul_le_mul_of_nonneg_left (inv_triple_product_le_three_halves hR ha hb hTriangle) hC
    _ = _ := by
      rw [hShift]
      ring
theorem integrable_paired_xi_atom
    {H : Real -> Complex} (hH : Integrable H) {rho : Complex}
    (hRho : rho.re = (1 / 2 : Real)) :
    Integrable (fun t : Real => H t *
      (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho)) := by
  have hR : Integrable (fun t : Real =>
      H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I - rho)) := by
    simpa using! integrable_vertical_resolvent hH
      (c := (3 / 2 : Real)) (by rw [hRho]; norm_num)
  apply (hR.add (hH.div_const rho)).congr
  filter_upwards with t
  simp only [Pi.add_apply]
  ring
theorem summable_integral_norm_paired_xi_atoms
    (hRH : RiemannHypothesis) {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral volume (fun t : Real => norm (H t *
        (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)))) := by
  let K : Real -> Real -> Real := fun a t =>
    (Inv.inv (norm ((a : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)
  let F : RiemannXiDivisorZeroIndex -> Real -> Complex := fun p t => H t *
    (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
      1 / riemannXiDivisorZeroValue p)
  have hKLeft : Integrable (K (3 / 2)) :=
    integrable_three_halves_verticalLine (by norm_num)
  have hKRight : Integrable (K 1) :=
    integrable_three_halves_verticalLine le_rfl
  have hF : forall p : RiemannXiDivisorZeroIndex, Integrable (F p) := by
    intro p
    exact integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p)
  have hMajorIntegral : forall p : RiemannXiDivisorZeroIndex,
      integral volume (fun t : Real => norm (F p t)) <=
        (2 * C * (integral volume (K (3 / 2)) + integral volume (K 1))) *
          (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (3 / 2 : Real) := by
    intro p
    let rho : Complex := riemannXiDivisorZeroValue p
    let W : Real := (Inv.inv (norm rho)) ^ (3 / 2 : Real)
    have hShiftInt : Integrable (fun t : Real => K 1 (t - rho.im)) :=
      hKRight.comp_sub_right rho.im
    have hMajorInt : Integrable (fun t : Real =>
        2 * C * W * (K (3 / 2) t + K 1 (t - rho.im))) :=
      (hKLeft.add hShiftInt).const_mul _
    calc
      integral volume (fun t : Real => norm (F p t)) <=
          integral volume (fun t : Real =>
            2 * C * W * (K (3 / 2) t + K 1 (t - rho.im))) := by
        apply integral_mono_ae (hF p).norm hMajorInt
        filter_upwards with t
        simpa [F, K, W, rho] using norm_paired_hadamard_atom_mul_le hC
          (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p) (hBound t)
      _ = _ := by
        rw [integral_const_mul, integral_add hKLeft hShiftInt,
          integral_sub_right_eq_self]
        dsimp [W, rho]
        ring
  have hSum : Summable (fun p : RiemannXiDivisorZeroIndex =>
      (2 * C * (integral volume (K (3 / 2)) + integral volume (K 1))) *
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (3 / 2 : Real)) :=
    (summable_riemannXiDivisorZero_norm_inv_rpow (by norm_num : (1 : Real) < 3 / 2)).mul_left _
  exact Summable.of_nonneg_of_le
    (fun p => integral_nonneg (fun t => norm_nonneg (F p t))) hMajorIntegral hSum
theorem integral_tsum_paired_xi_atoms
    (hRH : RiemannHypothesis) {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    tsum (fun p : RiemannXiDivisorZeroIndex => integral volume (fun t : Real =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) =
      integral volume (fun t : Real => tsum (fun p : RiemannXiDivisorZeroIndex =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) := by
  have hSupport : Function.support (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) = Set.univ := by
    ext p
    simp only [Function.mem_support, mem_univ, iff_true]
    exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr
      (riemannXiDivisorZeroValue_ne_zero p)))
  have hCount := summable_riemannXiDivisorZero_norm_inv_sq.countable_support
  rw [hSupport] at hCount
  letI : Countable RiemannXiDivisorZeroIndex := Set.countable_univ_iff.mp hCount
  exact integral_tsum_of_summable_integral_norm
    (fun p => integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p))
    (summable_integral_norm_paired_xi_atoms hRH hH hC hBound)
theorem robinCutoffMellin_complete_zero_pairing
    (hRH : RiemannHypothesis) {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I) *
            tsum (fun p : RiemannXiDivisorZeroIndex =>
              1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
                1 / riemannXiDivisorZeroValue p)) =
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcLt : (3 / 2 : Real) < n := by linarith
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest hnOne hx
      (by norm_num : (0 : Real) < 3 / 2) hcLt
  have hSwap := integral_tsum_paired_xi_atoms hRH hH hC hBound
  have hIntegral : integral volume (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) =
      tsum (fun p : RiemannXiDivisorZeroIndex => integral volume (fun t : Real =>
        H t * (1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))) := by
    rw [hSwap]
    apply integral_congr_ae
    filter_upwards with t
    rw [tsum_mul_left]
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) = _
  rw [hIntegral, <- tsum_mul_left]
  apply tsum_congr
  intro p
  have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p
  simpa [H] using! robinCutoffMellin_paired_zero_atom hnOne hx
    (by norm_num : (0 : Real) < 3 / 2) hcLt (riemannXiDivisorZeroValue_ne_zero p)
    (by rw [hRe]; norm_num : (riemannXiDivisorZeroValue p).re < (3 / 2 : Real))
end
end Robin1984
end S_17

section S_18
namespace Robin1984
section
open Complex MeasureTheory Set
theorem half_digamma_eq_trivial_zero_series
    {s : Complex} (hs : 1 < s.re) :
    (1 / 2 : Complex) * Complex.digamma (s / 2 + 1) =
      -(Real.eulerMascheroniConstant : Complex) / 2 +
        tsum (fun k : Nat =>
          1 / (2 * ((k : Complex) + 1)) - 1 / (s + 2 * ((k : Complex) + 1))) := by
  have hPole : forall k : Nat, Not (s / 2 + 1 = -(k : Complex)) := by
    intro k h
    have hRe := congrArg Complex.re h
    simp at hRe
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  rw [Complex.digamma_eq_tsum hPole, mul_add]
  have hConstant : (1 / 2 : Complex) * -(Real.eulerMascheroniConstant : Complex) =
      -(Real.eulerMascheroniConstant : Complex) / 2 := by ring
  rw [hConstant, <- tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  have hk : Not ((k : Complex) + 1 = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hRe
    have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hDen : Not (s + 2 * ((k : Complex) + 1) = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp at hRe
    have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  rw [show (k : Complex) + (s / 2 + 1) =
    (s + 2 * ((k : Complex) + 1)) / 2 by ring]
  field_simp [hk, hDen]
theorem norm_regularized_resolvent_mul_le
    {s rho z : Complex} (hs : Not (s = 0)) (hRho : Not (rho = 0))
    (hSub : Not (s - rho = 0)) {C : Real} (hC : 0 <= C)
    (hz : norm z <= C * (Inv.inv (norm s)) ^ (2 : Nat)) :
    norm (z * (1 / (s - rho) + 1 / rho)) <=
      2 * C * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real)) := by
  have hR : 0 < norm rho := norm_pos_iff.mpr hRho
  have ha : 0 < norm s := norm_pos_iff.mpr hs
  have hb : 0 < norm (s - rho) := norm_pos_iff.mpr hSub
  have hTriangle : norm rho <= norm s + norm (s - rho) := by
    calc
      norm rho = norm (s - (s - rho)) := by congr 1; ring
      _ <= norm s + norm (s - rho) := norm_sub_le _ _
  have hAtom : 1 / (s - rho) + 1 / rho = s / (rho * (s - rho)) := by
    field_simp [hRho, hSub] <;> ring
  rw [norm_mul, hAtom, norm_div, norm_mul]
  calc
    norm z * (norm s / (norm rho * norm (s - rho))) <=
        (C * (Inv.inv (norm s)) ^ (2 : Nat)) *
          (norm s / (norm rho * norm (s - rho))) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = C * (1 / (norm rho * norm s * norm (s - rho))) := by
      field_simp
    _ <= C * (2 * (Inv.inv (norm rho)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real))) :=
      mul_le_mul_of_nonneg_left (inv_triple_product_le_three_halves hR ha hb hTriangle) hC
    _ = _ := by ring
theorem norm_gamma_atom_mul_le
    {C : Real} (hC : 0 <= C) {z : Complex} {t : Real} (k : Nat)
    (hz : norm z <= C *
      (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    norm (z * (1 / (2 * ((k : Complex) + 1)) -
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) <=
      4 * C * (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) *
        (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real) := by
  let s : Complex := (3 / 2 : Complex) + (t : Complex) * Complex.I
  let u : Real := 2 * ((k : Real) + 1)
  let rho : Complex := -(u : Complex)
  have hk : 0 < (k : Real) + 1 := by positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have huCast : (u : Complex) = 2 * ((k : Complex) + 1) := by
    dsimp [u]
    push_cast
    ring
  have hsRe : s.re = (3 / 2 : Real) := by simp [s]
  have hRhoRe : rho.re = -u := by simp [rho]
  have hsZero : Not (s = 0) := by
    intro h
    rw [h] at hsRe
    norm_num at hsRe
  have hRhoZero : Not (rho = 0) := by
    intro h
    rw [h] at hRhoRe
    simp at hRhoRe
    linarith
  have hSubZero : Not (s - rho = 0) := by
    intro h
    have hReal := congrArg Complex.re h
    simp only [Complex.sub_re, hsRe, hRhoRe, Complex.zero_re] at hReal
    linarith
  have hsNorm : 0 < norm s := norm_pos_iff.mpr hsZero
  have hRhoNorm : norm rho = u := by
    simp [rho, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have hNormLe : norm s <= norm (s - rho) := by
    have hSquare : norm s ^ (2 : Nat) <= norm (s - rho) ^ (2 : Nat) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hsRe, hRhoRe]
      have hRhoIm : rho.im = 0 := by simp [rho]
      rw [hRhoIm]
      nlinarith
    nlinarith [norm_nonneg s, norm_nonneg (s - rho)]
  have hInvB : Inv.inv (norm (s - rho)) <= Inv.inv (norm s) := by
    simpa only [one_div] using one_div_le_one_div_of_le hsNorm hNormLe
  have hWeightB : (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real) <=
      (Inv.inv (norm s)) ^ (3 / 2 : Real) :=
    Real.rpow_le_rpow (by positivity) hInvB (by norm_num)
  have hInvU : Inv.inv u <= Inv.inv ((k : Real) + 1) := by
    have hku : (k : Real) + 1 <= u := by dsimp [u]; linarith
    simpa only [one_div] using one_div_le_one_div_of_le hk hku
  have hWeightU : (Inv.inv u) ^ (3 / 2 : Real) <=
      (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) :=
    Real.rpow_le_rpow (by positivity) hInvU (by norm_num)
  have hAtom : z * (1 / (u : Complex) - 1 / (s + (u : Complex))) =
      -(z * (1 / (s - rho) + 1 / rho)) := by
    dsimp [rho]
    simp only [sub_neg_eq_add, div_neg]
    ring
  rw [<- huCast]
  change norm (z * (1 / (u : Complex) - 1 / (s + (u : Complex)))) <= _
  rw [hAtom, norm_neg]
  have hGeneric := norm_regularized_resolvent_mul_le hsZero hRhoZero hSubZero hC hz
  rw [hRhoNorm] at hGeneric
  apply hGeneric.trans
  calc
    2 * C * (Inv.inv u) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm (s - rho))) ^ (3 / 2 : Real)) <=
      2 * C * (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real) *
        ((Inv.inv (norm s)) ^ (3 / 2 : Real) +
          (Inv.inv (norm s)) ^ (3 / 2 : Real)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hWeightU (by positivity))
        (add_le_add le_rfl hWeightB) (by positivity) (by positivity)
    _ = _ := by ring
theorem integrable_gamma_atom
    {H : Real -> Complex} (hH : Integrable H) (k : Nat) :
    Integrable (fun t : Real => H t *
      (1 / (2 * ((k : Complex) + 1)) -
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) := by
  have hRho : (-(2 * ((k : Complex) + 1))).re < (3 / 2 : Real) := by
    simp
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hR : Integrable (fun t : Real =>
      H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))) := by
    simpa using! integrable_vertical_resolvent hH (c := (3 / 2 : Real)) hRho
  apply ((hH.div_const (2 * ((k : Complex) + 1))).sub hR).congr
  filter_upwards with t
  simp only [Pi.sub_apply]
  ring
theorem summable_integral_norm_gamma_atoms
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Summable (fun k : Nat => integral volume (fun t : Real => norm (H t *
      (1 / (2 * ((k : Complex) + 1)) -
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))))) := by
  let K : Real -> Real := fun t =>
    (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (3 / 2 : Real)
  let W : Nat -> Real := fun k => (Inv.inv ((k : Real) + 1)) ^ (3 / 2 : Real)
  let F : Nat -> Real -> Complex := fun k t => H t *
    (1 / (2 * ((k : Complex) + 1)) -
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))
  have hK : Integrable K := by
    simpa [K] using! integrable_three_halves_verticalLine (by norm_num : (1 : Real) <= 3 / 2)
  have hW : Summable W := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr (by norm_num)
    apply h.congr
    intro k
    dsimp [W]
    rw [abs_of_pos (by positivity : (0 : Real) < k + 1), one_div,
      Real.inv_rpow (by positivity)]
  have hMajor : forall k : Nat, integral volume (fun t : Real => norm (F k t)) <=
      (4 * C * integral volume K) * W k := by
    intro k
    have hF : Integrable (F k) := integrable_gamma_atom hH k
    have hM : Integrable (fun t : Real => 4 * C * W k * K t) := hK.const_mul _
    calc
      integral volume (fun t : Real => norm (F k t)) <=
          integral volume (fun t : Real => 4 * C * W k * K t) := by
        apply integral_mono_ae hF.norm hM
        filter_upwards with t
        exact norm_gamma_atom_mul_le hC k (hBound t)
      _ = _ := by rw [integral_const_mul]; ring
  exact Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun t => norm_nonneg (F k t))) hMajor (hW.mul_left _)
theorem integral_tsum_gamma_atoms
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    tsum (fun k : Nat => integral volume (fun t : Real => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) =
      integral volume (fun t : Real => tsum (fun k : Nat => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) :=
  integral_tsum_of_summable_integral_norm (integrable_gamma_atom hH)
    (summable_integral_norm_gamma_atoms hH hC hBound)
theorem integrable_complex_series_of_integral_norm
    {Iota : Type*} [Countable Iota] {mu : Measure Real} {F : Iota -> Real -> Complex}
    (hF : forall i : Iota, Integrable (F i) mu)
    (hSum : Summable (fun i : Iota => integral mu (fun t : Real => norm (F i t)))) :
    Integrable (fun t : Real => tsum (fun i : Iota => F i t)) mu := by
  have hMeas : AEStronglyMeasurable (fun t : Real => tsum (fun i : Iota => F i t)) mu :=
    (AEMeasurable.tsum (fun i => (hF i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  refine And.intro hMeas ?_
  rw [hasFiniteIntegral_iff_enorm]
  calc
    lintegral mu (fun t : Real => enorm (tsum (fun i : Iota => F i t))) <=
        lintegral mu (fun t : Real => tsum (fun i : Iota => enorm (F i t))) :=
      lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)
    _ = tsum (fun i : Iota => lintegral mu (fun t : Real => enorm (F i t))) :=
      lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)
    _ = tsum (fun i : Iota => ENNReal.ofReal (integral mu (fun t : Real => norm (F i t)))) := by
      apply tsum_congr
      intro i
      exact (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
    _ < Top.top := hSum.tsum_ofReal_lt_top
theorem robinCutoffMellin_gamma_atom_pairing
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x)
    {c : Real} (hcPos : 0 < c) (hcLt : c < n) (k : Nat) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
            (1 / (2 * ((k : Complex) + 1)) -
              1 / ((c : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) =
      robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1)) := by
  let rho : Complex := -(2 * ((k : Complex) + 1))
  have hRhoZero : Not (rho = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    simp [rho] at hRe
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hRho : rho.re < c := by
    simp [rho]
    have hk : 0 <= (k : Real) := Nat.cast_nonneg k
    linarith
  have hPair := robinCutoffMellin_paired_zero_atom hn hx hcPos hcLt hRhoZero hRho
  have hFunction : (fun t : Real =>
      mellin (robinCutoffMellinTest n x) ((c : Complex) + (t : Complex) * Complex.I) *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((c : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1)))) =
      (fun t : Real => -(mellin (robinCutoffMellinTest n x)
        ((c : Complex) + (t : Complex) * Complex.I) *
          (1 / ((c : Complex) + (t : Complex) * Complex.I - rho) + 1 / rho))) := by
    funext t
    dsimp [rho]
    simp only [sub_neg_eq_add, div_neg]
    ring
  rw [hFunction, integral_neg, mul_neg, hPair]
  simp only [rho, div_neg, neg_neg]
theorem integrable_shifted_gamma_test
    {H : Real -> Complex} (hH : Integrable H) {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Integrable (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) := by
  have hInt := integrable_complex_series_of_integral_norm
    (integrable_gamma_atom hH) (summable_integral_norm_gamma_atoms hH hC hBound)
  apply hInt.congr
  filter_upwards with t
  rw [tsum_mul_left, half_digamma_eq_trivial_zero_series (by simp; norm_num)]
  ring
theorem robinCutoffMellin_complete_gamma_pairing
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    (((1 / (2 * Real.pi) : Real) : Complex)) *
        integral volume (fun t : Real =>
          mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I) *
            ((1 / 2 : Complex) * Complex.digamma
              (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
                (Real.eulerMascheroniConstant : Complex) / 2)) =
      tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcLt : (3 / 2 : Real) < n := by linarith
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest
      hnOne hx (by norm_num : (0 : Real) < 3 / 2) hcLt
  have hSwap := integral_tsum_gamma_atoms hH hC hBound
  have hIntegral : integral volume (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) =
      tsum (fun k : Nat => integral volume (fun t : Real => H t *
        (1 / (2 * ((k : Complex) + 1)) -
          1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I + 2 * ((k : Complex) + 1))))) := by
    rw [hSwap]
    apply integral_congr_ae
    filter_upwards with t
    rw [tsum_mul_left, half_digamma_eq_trivial_zero_series (by simp; norm_num)]
    ring
  change (((1 / (2 * Real.pi) : Real) : Complex)) *
    integral volume (fun t : Real => H t *
      ((1 / 2 : Complex) * Complex.digamma
        (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
          (Real.eulerMascheroniConstant : Complex) / 2)) = _
  rw [hIntegral, <- tsum_mul_left]
  apply tsum_congr
  intro k
  simpa [H] using! robinCutoffMellin_gamma_atom_pairing hnOne hx
    (by norm_num : (0 : Real) < 3 / 2) hcLt k
end
end Robin1984
end S_18

section S_19
open Real
noncomputable def riemannZeta.zeroes : Set ℂ := {s : ℂ | riemannZeta s = 0}
noncomputable def riemannZeta.zeroes_rect (I J : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I ∧ s.im ∈ J ∧ s ∈ zeroes}
lemma riemannZeta.zeroes_rect_eq (I J : Set ℝ) :
    zeroes_rect I J = (Complex.re ⁻¹' I ∩ Complex.im ⁻¹' J) ∩ zeroes := by
  ext x; simp only [zeroes_rect, Set.mem_setOf_eq, Set.mem_inter_iff,
    Set.mem_preimage, and_assoc]
lemma riemannZeta.zeroes_rect_disjoint₁ (I₁ I₂ J : Set ℝ) (h : Disjoint I₁ I₂) :
    Disjoint (zeroes_rect I₁ J) (zeroes_rect I₂ J) :=
  fun _ h1 h2 _ hs ↦ False.elim <| (Set.disjoint_left.1 h) (h1 hs).1 (h2 hs).1
lemma riemannZeta.zeroes_rect_union (I₁ I₂ J : Set ℝ) :
    (zeroes_rect I₁ J) ∪ (zeroes_rect I₂ J) = zeroes_rect (I₁ ∪ I₂) J := by
  ext x; simp only [zeroes_rect, Set.mem_union, Set.mem_setOf_eq]; tauto
section
lemma riemannZeta_differentiableOn_compl_one :
    DifferentiableOn ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
  fun _ hs ↦ (differentiableAt_riemannZeta hs).differentiableWithinAt
lemma riemannZeta_analyticOn_compl_one :
    AnalyticOnNhd ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
  riemannZeta_differentiableOn_compl_one.analyticOnNhd isOpen_compl_singleton
lemma riemannZeta.zeroes_codiscreteWithin_compl_one :
    zeroesᶜ ∈ Filter.codiscreteWithin ({1} : Set ℂ)ᶜ := by
  refine riemannZeta_analyticOn_compl_one.preimage_zero_mem_codiscreteWithin
    ?_ ?_ ?_ (x := 2)
  · exact riemannZeta_ne_zero_of_one_le_re Nat.one_le_ofNat
  · exact Set.mem_compl_singleton_iff.2 (OfNat.one_ne_ofNat 2).symm
  · refine isConnected_compl_singleton_of_one_lt_rank ?_ 1
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
lemma riemannZeta.zeroes_on_Compact_finite {S : Set ℂ} (hS1 : IsCompact S) (hS2 : 1 ∉ S) :
    (S ∩ zeroes : Set ℂ).Finite := by
  have sub := Set.subset_compl_singleton_iff.mpr hS2
  refine IsCompact.finite ?_ ?_
  · have := riemannZeta_analyticOn_compl_one.continuousOn.mono sub
      |>.preimage_isClosed_of_isClosed (t := {0}) hS1.isClosed isClosed_singleton
    exact hS1.of_isClosed_subset this Set.inter_subset_left
  · rw [Set.inter_comm]
    exact IsDiscrete.mono (isDiscrete_of_codiscreteWithin zeroes_codiscreteWithin_compl_one)
      <| Set.inter_subset_inter_right zeroes sub
open Topology in
lemma riemannZeta_eventually_ne_zero :
    ∀ᶠ s in 𝓝[≠] 1, riemannZeta s ≠ 0 := by
  filter_upwards [riemannZeta_residue_one.eventually_ne (zero_ne_one' ℂ).symm,
    eventually_nhdsWithin_of_forall (fun _ hs ↦ hs)] with s hmul hne
  intro hzero
  rw [hzero, mul_zero] at hmul
  exact false_of_ne hmul
lemma riemannZeta_no_zeroes_near_one : ∃ ε, ε > 0 ∧ ∀ s,
    s ∈ Metric.ball 1 ε → riemannZeta s ≠ 0 := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.1 <|
      eventually_nhdsWithin_iff.1 riemannZeta_eventually_ne_zero
  refine ⟨ε, hε_pos, fun s hs hzero ↦ ?_⟩
  by_cases h : s = 1
  · exact riemannZeta_one_ne_zero (h ▸ hzero)
  · exact hball (Metric.mem_ball.1 hs) (Set.mem_compl_singleton_iff.2 h) hzero
lemma riemannZeta.zeroes_on_Compact_finite' {S : Set ℂ} (hS1 : IsCompact S) :
    (S ∩ zeroes : Set ℂ).Finite := by
  obtain ⟨ε, hε, hball⟩ := riemannZeta_no_zeroes_near_one
  have : S ∩ zeroes ⊆ (S ∩ (Metric.ball 1 ε)ᶜ) ∩ zeroes :=
    fun s ⟨hs, hz⟩ ↦ ⟨⟨hs, fun hmem ↦ hball s hmem hz⟩, hz⟩
  refine Set.Finite.subset (zeroes_on_Compact_finite ?_ ?_) this
  · exact hS1.inter_right Metric.isOpen_ball.isClosed_compl
  · exact fun ⟨_, h⟩ ↦ h (Metric.mem_ball_self hε)
end
noncomputable def riemannZeta.order (s : ℂ) : ℤ := (meromorphicOrderAt (riemannZeta) s).untopD 0
noncomputable def riemannZeta.zeroes_sum {α : Type*} [RCLike α]
    (I J : Set ℝ) (f : ℂ → α) : α :=
  ∑' ρ : riemannZeta.zeroes_rect I J, (f ρ) * (riemannZeta.order ρ)
noncomputable def riemannZeta.RH_up_to (T : ℝ) : Prop :=
  IsEmpty (riemannZeta.zeroes_rect (Set.Ioo 0.5 1) (Set.Icc 0 T))
noncomputable def riemannZeta.classicalZeroFree (R : ℝ) :=
  ∀ (σ t : ℝ), t ≥ 3 → σ ≥ 1 - 1 / (R * Real.log t) →
  riemannZeta (σ + t * Complex.I) ≠ 0
noncomputable def riemannZeta.N (T : ℝ) : ℝ := zeroes_sum Set.univ (Set.Ioo 0 T) (fun _ ↦ 1)
noncomputable def riemannZeta.N' (σ T : ℝ) : ℝ := zeroes_sum (Set.Ioo σ 1) (Set.Ioo 0 T) 1
noncomputable def riemannZeta.RvM (b₁ b₂ b₃ T : ℝ) : ℝ :=
  b₁ * Real.log T + b₂ * Real.log (Real.log T) + b₃
def riemannZeta.Riemann_vonMangoldt_bound (b₁ b₂ b₃ : ℝ) : Prop :=
  ∀ T ≥ 2, |riemannZeta.N T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
    RvM b₁ b₂ b₃ T
structure zero_density_bound where
  T₀ : ℝ
  σ_range : Set ℝ
  c₁ : ℝ → ℝ
  c₂ : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  bound : ∀ T ≥ T₀, ∀ σ ∈ σ_range,
      riemannZeta.N' σ T ≤ (c₁ σ) * T ^ (p σ) * (Real.log T) ^ (q σ) + (c₂ σ) * (Real.log T) ^ 2
noncomputable def zero_density_bound.N {ZDB : zero_density_bound} (σ T : ℝ) : ℝ :=
  (ZDB.c₁ σ) * T ^ (ZDB.p σ) * (log T) ^ (ZDB.q σ) + (ZDB.c₂ σ) * (Real.log T) ^ 2
end S_19

section S_20
namespace Kadiri
open Complex
noncomputable def hadamardGenusOneFactor (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp z
theorem hadamardGenusOneFactor_pair_cancellation (α w : ℂ) (hα : α ≠ 0) :
    hadamardGenusOneFactor (w / α) * hadamardGenusOneFactor (w / (-α)) = 1 - w ^ 2 / α ^ 2 := by
  unfold hadamardGenusOneFactor
  have hsum : w / α + w / (-α) = 0 := by
    field_simp [hα]
    ring
  have hexp : Complex.exp (w / α) * Complex.exp (w / (-α)) = 1 := by
    rw [← Complex.exp_add, hsum, Complex.exp_zero]
  calc
    (1 - w / α) * Complex.exp (w / α) *
        ((1 - w / (-α)) * Complex.exp (w / (-α)))
        = ((1 - w / α) * (1 - w / (-α))) *
            (Complex.exp (w / α) * Complex.exp (w / (-α))) := by
          ring
    _ = 1 - w ^ 2 / α ^ 2 := by
      rw [hexp]
      field_simp [hα]
      ring
noncomputable def centeredHadamardOrbitBlock (w₀ α w : ℂ) : ℂ :=
  (α ^ 2 - w ^ 2) / (α ^ 2 - w₀ ^ 2)
theorem centeredHadamardOrbitBlock_base {w₀ α : ℂ} (hden : α ^ 2 - w₀ ^ 2 ≠ 0) :
    centeredHadamardOrbitBlock w₀ α w₀ = 1 := by
  unfold centeredHadamardOrbitBlock
  field_simp [hden]
theorem centeredHadamardOrbitBlock_zero_pos {w₀ α : ℂ} :
    centeredHadamardOrbitBlock w₀ α α = 0 := by
  unfold centeredHadamardOrbitBlock
  simp
theorem centeredHadamardOrbitBlock_zero_neg {w₀ α : ℂ} :
    centeredHadamardOrbitBlock w₀ α (-α) = 0 := by
  unfold centeredHadamardOrbitBlock
  simp
theorem centeredHadamardOrbitBlock_ne_zero {w₀ α w : ℂ}
    (hden : α ^ 2 - w₀ ^ 2 ≠ 0) (hw : w ^ 2 ≠ α ^ 2) :
    centeredHadamardOrbitBlock w₀ α w ≠ 0 := by
  unfold centeredHadamardOrbitBlock
  have hnum : α ^ 2 - w ^ 2 ≠ 0 := by
    intro h
    exact hw (sub_eq_zero.mp h).symm
  exact div_ne_zero hnum hden
theorem normalized_hadamardGenusOneFactor_pair_cancellation (α w₀ w : ℂ)
    (hα : α ≠ 0) (hden : α ^ 2 - w₀ ^ 2 ≠ 0) :
    (hadamardGenusOneFactor (w / α) * hadamardGenusOneFactor (w / (-α))) /
        (hadamardGenusOneFactor (w₀ / α) * hadamardGenusOneFactor (w₀ / (-α))) =
      centeredHadamardOrbitBlock w₀ α w := by
  rw [hadamardGenusOneFactor_pair_cancellation α w hα, hadamardGenusOneFactor_pair_cancellation α w₀ hα]
  unfold centeredHadamardOrbitBlock
  field_simp [hα, hden]
theorem logDeriv_centeredHadamardOrbitBlock (w₀ α w : ℂ)
    (hden : α ^ 2 - w₀ ^ 2 ≠ 0) (hw : w ^ 2 ≠ α ^ 2) :
    logDeriv (fun z : ℂ => centeredHadamardOrbitBlock w₀ α z) w =
      2 * w / (w ^ 2 - α ^ 2) := by
  unfold centeredHadamardOrbitBlock
  rw [logDeriv_apply]
  have hderiv :
      deriv (fun z : ℂ => (α ^ 2 - z ^ 2) / (α ^ 2 - w₀ ^ 2)) w =
        (-2 * w) / (α ^ 2 - w₀ ^ 2) := by
    simp
  rw [hderiv]
  have hden' : w ^ 2 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hw
  have hden'' : α ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp [hden, hden', hden'']
  ring
noncomputable def finiteCenteredHadamardOrbitProduct (w₀ : ℂ) (A : Finset ℂ) (w : ℂ) : ℂ :=
  ∏ α ∈ A, centeredHadamardOrbitBlock w₀ α w
noncomputable def finiteCenteredHadamardOrbitLogDerivSum (A : Finset ℂ) (w : ℂ) : ℂ :=
  ∑ α ∈ A, 2 * w / (w ^ 2 - α ^ 2)
noncomputable def genusOneZeroLogTerm (ρ s : ℂ) : ℂ :=
  1 / ρ + 1 / (s - ρ)
noncomputable def genusOneZeroLogSum {ι : Type*} (zero : ι → ℂ) (s : ℂ) : ℂ :=
  ∑' i : ι, genusOneZeroLogTerm (zero i) s
noncomputable def centeredHadamardOrbitLogTerm (α s : ℂ) : ℂ :=
  let w := s - (1 / 2 : ℂ)
  2 * w / (w ^ 2 - α ^ 2)
noncomputable def centeredHadamardOrbitLogSum {ι : Type*} (orbit : ι → ℂ) (s : ℂ) : ℂ :=
  ∑' i : ι, centeredHadamardOrbitLogTerm (orbit i) s
theorem logDeriv_finiteCenteredHadamardOrbitProduct (w₀ w : ℂ) (A : Finset ℂ)
    (hden : ∀ α ∈ A, α ^ 2 - w₀ ^ 2 ≠ 0)
    (hw : ∀ α ∈ A, w ^ 2 ≠ α ^ 2) :
    logDeriv (fun z : ℂ => finiteCenteredHadamardOrbitProduct w₀ A z) w =
      finiteCenteredHadamardOrbitLogDerivSum A w := by
  classical
  unfold finiteCenteredHadamardOrbitProduct finiteCenteredHadamardOrbitLogDerivSum
  rw [logDeriv_prod]
  · exact Finset.sum_congr rfl fun α hα =>
      logDeriv_centeredHadamardOrbitBlock w₀ α w (hden α hα) (hw α hα)
  · exact fun α hα => centeredHadamardOrbitBlock_ne_zero (hden α hα) (hw α hα)
  · intro α hα
    unfold centeredHadamardOrbitBlock
    fun_prop
noncomputable def zetaPoleFactor (s : ℂ) : ℂ :=
  s - 1
noncomputable def zetaPiFactor (s : ℂ) : ℂ :=
  Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ))
noncomputable def zetaGammaFactor (s : ℂ) : ℂ :=
  Gamma (s / 2 + 1)
noncomputable def completedZetaFactor (s : ℂ) : ℂ :=
  zetaPoleFactor s * zetaPiFactor s * zetaGammaFactor s * riemannZeta s
theorem logDeriv_zetaPoleFactor (s : ℂ) :
    logDeriv zetaPoleFactor s = 1 / (s - 1) := by
  unfold zetaPoleFactor
  rw [logDeriv_apply]
  simp
theorem logDeriv_zetaPiFactor (s : ℂ) :
    logDeriv zetaPiFactor s = -(1 / 2 : ℂ) * Real.log Real.pi := by
  unfold zetaPiFactor
  rw [show (fun s : ℂ => Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ))) =
      Complex.exp ∘ (fun s : ℂ => -(s / 2) * (Real.log Real.pi : ℂ)) by rfl]
  rw [logDeriv_comp]
  · simp
  · fun_prop
  · fun_prop
theorem logDeriv_zetaGammaFactor (s : ℂ)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m) :
    logDeriv zetaGammaFactor s = (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  unfold zetaGammaFactor
  rw [show (fun s : ℂ => Gamma (s / 2 + 1)) =
      Gamma ∘ (fun s : ℂ => s / 2 + 1) by rfl]
  rw [logDeriv_comp]
  · simp [digamma_def]
    ring
  · exact differentiableAt_Gamma _ hΓdiff
  · fun_prop
theorem logDeriv_completedZetaFactor (s : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv completedZetaFactor s =
      1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1)
      + deriv riemannZeta s / riemannZeta s := by
  have hpole : zetaPoleFactor s ≠ 0 := by
    simp [zetaPoleFactor, sub_ne_zero, hs1]
  have hpi : zetaPiFactor s ≠ 0 := by
    simp [zetaPiFactor]
  have hpole_diff : DifferentiableAt ℂ zetaPoleFactor s := by
    unfold zetaPoleFactor
    fun_prop
  have hpi_diff : DifferentiableAt ℂ zetaPiFactor s := by
    unfold zetaPiFactor
    fun_prop
  have hgamma_diff : DifferentiableAt ℂ zetaGammaFactor s := by
    unfold zetaGammaFactor
    exact (differentiableAt_Gamma _ hΓdiff).comp s (by fun_prop)
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta hs1
  unfold completedZetaFactor
  rw [logDeriv_mul]
  · rw [logDeriv_mul]
    · rw [logDeriv_mul]
      · rw [logDeriv_zetaPoleFactor, logDeriv_zetaPiFactor,
          logDeriv_zetaGammaFactor s hΓdiff, logDeriv_apply]
        ring
      · exact hpole
      · exact hpi
      · exact hpole_diff
      · exact hpi_diff
    · exact mul_ne_zero hpole hpi
    · exact hΓ
    · exact hpole_diff.mul hpi_diff
    · exact hgamma_diff
  · exact mul_ne_zero (mul_ne_zero hpole hpi) hΓ
  · exact hζ
  · exact (hpole_diff.mul hpi_diff).mul hgamma_diff
  · exact hzeta_diff
theorem neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv
    (s : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      -logDeriv completedZetaFactor s
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  rw [logDeriv_completedZetaFactor s hs1 hΓdiff hΓ hζ]
  ring
theorem neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv
    (s B Z : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0)
    (hHad : logDeriv completedZetaFactor s = B + Z) :
    -deriv riemannZeta s / riemannZeta s =
      -B - Z
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  rw [neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv s hs1 hΓdiff hΓ hζ, hHad]
  ring
theorem neg_zeta_logDeriv_eq_of_genusOne_hadamard
    {ι : Type*} (zero : ι → ℂ) (s B : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0)
    (hHad : logDeriv completedZetaFactor s = B + genusOneZeroLogSum zero s) :
    -deriv riemannZeta s / riemannZeta s =
      -B - genusOneZeroLogSum zero s
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) :=
  neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv s B (genusOneZeroLogSum zero s)
    hs1 hΓdiff hΓ hζ hHad
theorem neg_zeta_logDeriv_eq_of_centered_orbit_hadamard
    {ι : Type*} (orbit : ι → ℂ) (s B : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0)
    (hHad : logDeriv completedZetaFactor s = B + centeredHadamardOrbitLogSum orbit s) :
    -deriv riemannZeta s / riemannZeta s =
      -B - centeredHadamardOrbitLogSum orbit s
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) :=
  neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv s B (centeredHadamardOrbitLogSum orbit s)
    hs1 hΓdiff hΓ hζ hHad
end Kadiri
end S_20

section S_21
namespace Robin1984
section
open Complex
open scoped BigOperators
theorem zetaPiFactor_eq_cpow_ascii (s : Complex) :
    Kadiri.zetaPiFactor s = (Real.pi : Complex) ^ (-(s / 2)) := by
  unfold Kadiri.zetaPiFactor
  rw [Complex.cpow_def_of_ne_zero, Complex.ofReal_log Real.pi_pos.le]
  . ring_nf
  . exact_mod_cast Real.pi_ne_zero
theorem completedZetaFactor_eq_riemannXi_of_one_lt_re
    {s : Complex} (hs : 1 < s.re) :
    Kadiri.completedZetaFactor s = riemannXi s := by
  have hsZero : Not (s = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hsOne : Not (s = 1) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hHalfRe : 0 < (s / 2).re := by
    simp
    linarith
  have hGammaHalf : Not (Gamma (s / 2) = 0) :=
    Complex.Gamma_ne_zero_of_re_pos hHalfRe
  have hGammaShift :
      Gamma (s / 2 + 1) = (s / 2) * Gamma (s / 2) :=
    Gamma_add_one (s / 2) (div_ne_zero hsZero two_ne_zero)
  have hCompleted :=
    completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta
      hsZero hGammaHalf
  calc
    Kadiri.completedZetaFactor s =
        (s * (s - 1) / 2) *
          ((Real.pi : Complex) ^ (-s / 2) *
            Gamma (s / 2) * riemannZeta s) := by
      rw [Kadiri.completedZetaFactor, Kadiri.zetaPoleFactor,
        Kadiri.zetaGammaFactor, zetaPiFactor_eq_cpow_ascii,
        hGammaShift]
      rw [show (-(s / 2)) = -s / 2 by ring]
      ring
    _ = (s * (s - 1) / 2) * completedRiemannZeta s := by
      rw [hCompleted]
    _ = riemannXi s := by
      rw [riemannXi_eq_mul_completedRiemannZeta hsZero hsOne]
      ring
theorem logDeriv_completedZetaFactor_eq_riemannXi_of_one_lt_re
    {s : Complex} (hs : 1 < s.re) :
    logDeriv Kadiri.completedZetaFactor s = logDeriv riemannXi s := by
  have hEventually :
      Filter.EventuallyEq (nhds s)
        Kadiri.completedZetaFactor riemannXi := by
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with w hw
    exact completedZetaFactor_eq_riemannXi_of_one_lt_re hw
  exact (logDeriv_congr_nhds hEventually).self_of_nhds
theorem neg_riemannZeta_logDeriv_eq_xiDivisor_tsum
    {s : Complex} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      -logDeriv riemannXi 0 -
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          1 / (s - riemannXiDivisorZeroValue p) +
            1 / riemannXiDivisorZeroValue p) +
      1 / (s - 1) -
      (1 / 2 : Complex) * Real.log Real.pi +
      (1 / 2 : Complex) * digamma (s / 2 + 1) := by
  have hsZero : Not (s = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hsOne : Not (s = 1) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hZeta : Not (riemannZeta s = 0) :=
    riemannZeta_ne_zero_of_one_lt_re hs
  have hGammaDiff :
      forall m : Nat, Not (s / 2 + 1 = -(m : Complex)) := by
    intro m h
    have hRe := congrArg Complex.re h
    simp at hRe
    have hmNonneg : (0 : Real) <= m := by
      exact_mod_cast Nat.zero_le m
    linarith
  have hGamma : Not (Kadiri.zetaGammaFactor s = 0) := by
    unfold Kadiri.zetaGammaFactor
    exact Gamma_ne_zero hGammaDiff
  have hZeroAway :
      forall p : RiemannXiDivisorZeroIndex,
        Not (s = riemannXiDivisorZeroValue p) := by
    intro p hEqual
    have hXi : riemannXi s = 0 := by
      rw [hEqual]
      exact riemannXiDivisorZeroValue_eq_zero p
    have hZetaZero : riemannZeta s = 0 :=
      riemannZeta_eq_zero_of_riemannXi_eq_zero hsZero hsOne hXi
    exact hZeta hZetaZero
  have hXiLog := logDeriv_riemannXi_eq_zero_add_tsum hZeroAway
  have hHadamard :
      logDeriv Kadiri.completedZetaFactor s =
        logDeriv riemannXi 0 +
          tsum (fun p : RiemannXiDivisorZeroIndex =>
            1 / (s - riemannXiDivisorZeroValue p) +
              1 / riemannXiDivisorZeroValue p) := by
    rw [logDeriv_completedZetaFactor_eq_riemannXi_of_one_lt_re hs,
      hXiLog]
  exact Kadiri.neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv
    s (logDeriv riemannXi 0)
      (tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / (s - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p))
    hsOne hGammaDiff hGamma hZeta hHadamard
end
end Robin1984
end S_21

section S_22
namespace Robin1984
section
open Complex MeasureTheory Set
theorem robin_weighted_explicit_constant :
    -logDeriv riemannXi 0 - (1 / 2 : Complex) * (Real.log Real.pi : Complex) -
      (Real.eulerMascheroniConstant : Complex) / 2 - 1 =
        -(Real.log (2 * Real.pi) : Complex) := by
  have hLogs : Real.log (4 * Real.pi) + Real.log Real.pi =
      2 * Real.log (2 * Real.pi) := by
    rw [Real.log_mul (by norm_num : Not ((4 : Real) = 0)) Real.pi_ne_zero,
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) Real.pi_ne_zero]
    have hFour : Real.log (4 : Real) = Real.log 2 + Real.log 2 := by
      rw [show (4 : Real) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : Not ((2 : Real) = 0)) (by norm_num : Not ((2 : Real) = 0))]
    rw [hFour]
    ring
  have hLogsC := congrArg Complex.ofReal hLogs
  push_cast at hLogsC
  have hXi := neg_two_mul_logDeriv_riemannXi_zero_eq
  linear_combination (1 / 2 : Complex) * hXi - (1 / 2 : Complex) * hLogsC
theorem countable_robinXiDivisorZeroIndex : Countable RiemannXiDivisorZeroIndex := by
  have hSupport : Function.support (fun p : RiemannXiDivisorZeroIndex =>
      (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) = Set.univ := by
    ext p
    simp only [Function.mem_support, mem_univ, iff_true]
    exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr
      (riemannXiDivisorZeroValue_ne_zero p)))
  have hCount := summable_riemannXiDivisorZero_norm_inv_sq.countable_support
  rw [hSupport] at hCount
  exact Set.countable_univ_iff.mp hCount
theorem integrable_complete_xi_test
    (hRH : RiemannHypothesis) {H : Real -> Complex} (hH : Integrable H)
    {C : Real} (hC : 0 <= C)
    (hBound : forall t : Real, norm (H t) <=
      C * (Inv.inv (norm ((3 / 2 : Complex) + (t : Complex) * Complex.I))) ^ (2 : Nat)) :
    Integrable (fun t : Real => H t *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
          1 / riemannXiDivisorZeroValue p)) := by
  letI := countable_robinXiDivisorZeroIndex
  have hInt := integrable_complex_series_of_integral_norm
    (fun p => integrable_paired_xi_atom hH
      (riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p))
    (summable_integral_norm_paired_xi_atoms hRH hH hC hBound)
  apply hInt.congr
  filter_upwards with t
  rw [tsum_mul_left]
theorem robinPrimePowerSum_eq_weighted_explicit_series
    (hRH : RiemannHypothesis) {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) =
      robinZeroKernel n 1 x -
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
        (Real.log (2 * Real.pi) : Complex) * robinCutoffMellinTest n x 1 +
        tsum (fun k : Nat =>
          robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
  choose C hC hBound using exists_robinCutoffMellin_safeLine_majorant hn hx
  have hnOne : 1 <= n := by omega
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hcPos : (0 : Real) < 3 / 2 := by norm_num
  have hc : (1 : Real) < 3 / 2 := by norm_num
  have hcLt : (3 / 2 : Real) < n := by linarith
  let K : Complex := (((1 / (2 * Real.pi) : Real) : Complex))
  let H : Real -> Complex := fun t =>
    mellin (robinCutoffMellinTest n x) ((3 / 2 : Complex) + (t : Complex) * Complex.I)
  let C0 : Complex := -logDeriv riemannXi 0 -
    (1 / 2 : Complex) * (Real.log Real.pi : Complex) -
      (Real.eulerMascheroniConstant : Complex) / 2
  let Z : Real -> Complex := fun t => H t *
    tsum (fun p : RiemannXiDivisorZeroIndex =>
      1 / ((3 / 2 : Complex) + (t : Complex) * Complex.I - riemannXiDivisorZeroValue p) +
        1 / riemannXiDivisorZeroValue p)
  let B : Real -> Complex := fun t =>
    H t / ((3 / 2 : Complex) + (t : Complex) * Complex.I - 1)
  let G : Real -> Complex := fun t => H t *
    ((1 / 2 : Complex) * Complex.digamma
      (((3 / 2 : Complex) + (t : Complex) * Complex.I) / 2 + 1) +
        (Real.eulerMascheroniConstant : Complex) / 2)
  have hH : Integrable H := by
    simpa [H, Complex.VerticalIntegrable] using! verticalIntegrable_mellin_robinCutoffMellinTest
      hnOne hx hcPos hcLt
  have hZ : Integrable Z := integrable_complete_xi_test hRH hH hC hBound
  have hB : Integrable B := by
    simpa [B] using! integrable_vertical_resolvent hH
      (c := (3 / 2 : Real)) (rho := 1) (by norm_num)
  have hG : Integrable G := integrable_shifted_gamma_test hH hC hBound
  have hConst : Integrable (fun t : Real => C0 * H t) := hH.const_mul C0
  have hSource : forall t : Real,
      (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
        riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t =
        C0 * H t - Z t + B t + G t := by
    intro t
    rw [neg_riemannZeta_logDeriv_eq_xiDivisor_tsum (by simp; norm_num)]
    dsimp only [C0, Z, B, G]
    ring
  have hArithmetic : tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) =
      K * integral volume (fun t : Real =>
        (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
          riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) := by
    simpa [K, H] using! robinPrimePowerSum_eq_safeLineIntegral hnOne hx hc hcLt
  have hIntegral : integral volume (fun t : Real =>
      (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
        riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) =
      C0 * integral volume H - integral volume Z + integral volume B + integral volume G := by
    calc
      integral volume (fun t : Real =>
          (-deriv riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I) /
            riemannZeta ((3 / 2 : Complex) + (t : Complex) * Complex.I)) * H t) =
          integral volume (fun t : Real => C0 * H t - Z t + B t + G t) :=
        integral_congr_ae (Filter.Eventually.of_forall hSource)
      _ = _ := by
        have hAdd := integral_add ((hConst.sub hZ).add hB) hG
        have hMid := integral_add (hConst.sub hZ) hB
        have hSub := integral_sub hConst hZ
        simp only [Pi.add_apply, Pi.sub_apply] at hAdd hMid hSub
        rw [hAdd, hMid, hSub, integral_const_mul]
  have hAtOne : K * integral volume H = robinCutoffMellinTest n x 1 := by
    have h := mellinInv_mellin_robinCutoffMellinTest hnOne hx hcPos hcLt Real.zero_lt_one
    simpa [mellinInv, RCLike.real_smul_eq_coe_mul, smul_eq_mul, H, K] using! h
  have hZeros : K * integral volume Z =
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) := by
    simpa [K, Z, H] using! robinCutoffMellin_complete_zero_pairing hRH hn hx
  have hGamma : K * integral volume G =
      tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) := by
    simpa [K, G, H] using! robinCutoffMellin_complete_gamma_pairing hn hx
  have hPole : K * integral volume B = robinZeroKernel n 1 x - robinCutoffMellinTest n x 1 := by
    have h := robinCutoffMellin_resolvent_pairing hnOne hx hcPos hcLt
      (rho := 1) (by norm_num)
    rw [robinCutoffMellinTest_power_tail_eq hx (by norm_num : Not ((1 : Complex) = 0))
      (by simp; linarith : (1 : Complex).re < (n : Real))] at h
    simpa [K, B, H] using! h
  have hC0 : C0 - 1 = -(Real.log (2 * Real.pi) : Complex) := robin_weighted_explicit_constant
  rw [hArithmetic, hIntegral]
  have hAlgebra : K * (C0 * integral volume H - integral volume Z +
      integral volume B + integral volume G) =
      C0 * (K * integral volume H) - K * integral volume Z +
        K * integral volume B + K * integral volume G := by ring
  rw [hAlgebra, hAtOne, hZeros, hPole, hGamma]
  linear_combination robinCutoffMellinTest n x 1 * hC0
end
end Robin1984
end S_22

section S_23
namespace Robin1984
section
open Complex MeasureTheory Set
theorem norm_robinCutoffMellinTest_le
    (n : Nat) {x y : Real} (hx : 1 < x) (hy : 0 < y) :
    norm (robinCutoffMellinTest n x y) <=
      Inv.inv (Real.log x) * y ^ (-(n : Real)) := by
  have hNorm : forall r : Real, 1 < r ->
      norm ((r : Complex)^(-(n : Complex)) *
        (((Inv.inv (Real.log r) : Real) : Complex))) =
      r ^ (-(n : Real)) * Inv.inv (Real.log r) := by
    intro r hr
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one hr),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.log_pos hr))]
    simp
  by_cases hxy : y <= x
  . simp only [robinCutoffMellinTest, if_pos hxy]
    rw [hNorm x hx]
    have hPow : x ^ (-(n : Real)) <= y ^ (-(n : Real)) :=
      Real.rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.mpr (Nat.cast_nonneg n))
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hPow (inv_nonneg.mpr (Real.log_pos hx).le)
  . have hyOne : 1 < y := lt_trans hx (lt_of_not_ge hxy)
    simp only [robinCutoffMellinTest, if_neg hxy]
    rw [hNorm y hyOne]
    have hLog : Real.log x <= Real.log y :=
      (Real.log_le_log_iff (lt_trans Real.zero_lt_one hx) hy).mpr (le_of_not_ge hxy)
    have hInv : Inv.inv (Real.log y) <= Inv.inv (Real.log x) := by
      simpa only [one_div] using one_div_le_one_div_of_le (Real.log_pos hx) hLog
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hInv (Real.rpow_nonneg hy.le _)
theorem summable_robinPrimePowerCutoff
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Summable (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
      robinCutoffMellinTest n x (m : Real)) := by
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hnRe : 1 < (n : Complex).re := by simp; linarith
  have hMajor := (robin_summable_vonMangoldt_cpow hnRe).norm.mul_left (Inv.inv (Real.log x))
  apply hMajor.of_norm_bounded
  intro m
  by_cases hm : m = 0
  . simp [hm]
  . have hmPos : 0 < (m : Real) := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [norm_mul]
    calc
      norm (ArithmeticFunction.vonMangoldt m : Complex) * norm (robinCutoffMellinTest n x m) <=
          norm (ArithmeticFunction.vonMangoldt m : Complex) *
            (Inv.inv (Real.log x) * (m : Real) ^ (-(n : Real))) :=
        mul_le_mul_of_nonneg_left (norm_robinCutoffMellinTest_le n hx hmPos) (norm_nonneg _)
      _ = Inv.inv (Real.log x) *
          norm ((ArithmeticFunction.vonMangoldt m : Complex) / (m : Complex) ^ (n : Complex)) := by
        rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]
        simp only [Complex.natCast_re]
        rw [Real.rpow_neg hmPos.le]
        ring
def robinPrimePowerIndicator (n m : Nat) (t : Real) : Real :=
  (Ici (m : Real)).indicator
    (fun u : Real => ArithmeticFunction.vonMangoldt m * robinRealWeight n u) t
theorem robinPrimePowerIndicator_nonneg
    {n m : Nat} {t : Real} (ht : 1 < t) :
    0 <= robinPrimePowerIndicator n m t := by
  unfold robinPrimePowerIndicator
  by_cases hm : (m : Real) <= t
  . rw [Set.indicator_of_mem (s := Ici (m : Real)) hm]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (robinRealWeight_nonneg ht)
  . rw [Set.indicator_of_notMem (s := Ici (m : Real)) hm]
theorem integrableOn_robinPrimePowerIndicator
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) (m : Nat) :
    IntegrableOn (robinPrimePowerIndicator n m) (Ioi x) := by
  exact ((integrableOn_robinRealWeight hn hx).const_mul (ArithmeticFunction.vonMangoldt m)).indicator
    measurableSet_Ici
theorem complex_integral_robinRealWeight
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) =
      (x : Complex) ^ (-(n : Complex)) * (((Inv.inv (Real.log x) : Real) : Complex)) := by
  rw [integral_robinRealWeight hn hx, Complex.ofReal_mul,
    Complex.ofReal_cpow (lt_trans Real.zero_lt_one hx).le]
  simp
theorem integral_robinPrimePowerIndicator
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) (m : Nat) :
    integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) =
      (ArithmeticFunction.vonMangoldt m : Complex) * robinCutoffMellinTest n x (m : Real) := by
  rw [integral_complex_ofReal]
  by_cases hm : (m : Real) <= x
  . have hIntegral : integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
        ArithmeticFunction.vonMangoldt m *
          integral (volume.restrict (Ioi x)) (robinRealWeight n) := by
      calc
        integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
            integral (volume.restrict (Ioi x)) (fun t : Real =>
              ArithmeticFunction.vonMangoldt m * robinRealWeight n t) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact Set.indicator_of_mem (s := Ici (m : Real)) (le_trans hm (le_of_lt ht)) _
        _ = _ := integral_const_mul _ _
    rw [hIntegral, Complex.ofReal_mul, complex_integral_robinRealWeight hn hx]
    simp only [robinCutoffMellinTest, if_pos hm]
  . have hmGt : x < (m : Real) := lt_of_not_ge hm
    have hmOne : 1 < (m : Real) := lt_trans hx hmGt
    have hSet : Set.inter (Ioi x) (Ici (m : Real)) = Ici (m : Real) := by
      apply inter_eq_right.mpr
      intro t ht
      exact lt_of_lt_of_le hmGt ht
    have hIntegral : integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) =
        ArithmeticFunction.vonMangoldt m *
          integral (volume.restrict (Ioi (m : Real))) (robinRealWeight n) := by
      unfold robinPrimePowerIndicator
      rw [setIntegral_indicator measurableSet_Ici]
      change integral (volume.restrict (Set.inter (Ioi x) (Ici (m : Real))))
        (fun t : Real => ArithmeticFunction.vonMangoldt m * robinRealWeight n t) = _
      rw [hSet, integral_Ici_eq_integral_Ioi, integral_const_mul]
    rw [hIntegral, Complex.ofReal_mul, complex_integral_robinRealWeight hn hmOne]
    simp only [robinCutoffMellinTest, if_neg hm]
theorem summable_integral_norm_robinPrimePowerIndicators
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    Summable (fun m : Nat => integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinPrimePowerIndicator n m t : Complex))) := by
  have hnOne : 1 <= n := by omega
  have hMajor := (summable_robinPrimePowerCutoff hn hx).norm
  apply Summable.of_nonneg_of_le
    (fun m => integral_nonneg (fun t => norm_nonneg (robinPrimePowerIndicator n m t : Complex)))
    (fun m => ?_) hMajor
  have hReal := integrableOn_robinPrimePowerIndicator hnOne hx m
  have hComplex : IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := hReal.ofReal
  calc
    integral (volume.restrict (Ioi x)) (fun t : Real => norm (robinPrimePowerIndicator n m t : Complex)) =
        integral (volume.restrict (Ioi x)) (robinPrimePowerIndicator n m) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (robinPrimePowerIndicator_nonneg (lt_trans hx ht))]
    _ = (integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex))).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    _ = ((ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)).re := by
      rw [integral_robinPrimePowerIndicator hnOne hx]
    _ <= norm ((ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
theorem tsum_robinPrimePowerIndicators
    (n : Nat) {t : Real} (ht : 0 <= t) :
    tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex)) =
      (Chebyshev.psi t : Complex) * (robinRealWeight n t : Complex) := by
  have hSupport : forall m : Nat, Not (Membership.mem (Finset.Icc 0 (Nat.floor t)) m) ->
      (robinPrimePowerIndicator n m t : Complex) = 0 := by
    intro m hm
    have hmFloor : Not (m <= Nat.floor t) := by
      intro hmLe
      exact hm (Finset.mem_Icc.mpr (And.intro (Nat.zero_le m) hmLe))
    have hmT : Not ((m : Real) <= t) := by
      intro hmLe
      exact hmFloor ((Nat.le_floor_iff ht).mpr hmLe)
    simp only [robinPrimePowerIndicator,
      Set.indicator_of_notMem (s := Ici (m : Real)) hmT, Complex.ofReal_zero]
  rw [tsum_eq_sum hSupport]
  calc
    Finset.sum (Finset.Icc 0 (Nat.floor t)) (fun m : Nat =>
        (robinPrimePowerIndicator n m t : Complex)) =
      Finset.sum (Finset.Icc 0 (Nat.floor t)) (fun m : Nat =>
        (ArithmeticFunction.vonMangoldt m : Complex) * (robinRealWeight n t : Complex)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmT : (m : Real) <= t := (Nat.le_floor_iff ht).mp (Finset.mem_Icc.mp hm).2
      simp only [robinPrimePowerIndicator,
        Set.indicator_of_mem (s := Ici (m : Real)) hmT, Complex.ofReal_mul]
    _ = _ := by
      rw [<- Finset.sum_mul, Chebyshev.psi_eq_sum_Icc]
      push_cast
      rfl
theorem robinPrimePowerSum_eq_integral_psi_weight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex)) := by
  have hnOne : 1 <= n := by omega
  have hF : forall m : Nat, IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := by
    intro m
    exact (integrableOn_robinPrimePowerIndicator hnOne hx m).ofReal
  calc
    tsum (fun m : Nat => (ArithmeticFunction.vonMangoldt m : Complex) *
        robinCutoffMellinTest n x (m : Real)) =
      tsum (fun m : Nat => integral (volume.restrict (Ioi x))
        (fun t : Real => (robinPrimePowerIndicator n m t : Complex))) := by
      apply tsum_congr
      intro m
      exact (integral_robinPrimePowerIndicator hnOne hx m).symm
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex))) :=
      integral_tsum_of_summable_integral_norm hF (summable_integral_norm_robinPrimePowerIndicators hn hx)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [tsum_robinPrimePowerIndicators n (lt_trans (lt_trans Real.zero_lt_one hx) ht).le,
        Complex.ofReal_mul]
theorem integrableOn_complex_psi_robinRealWeight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex))
      (Ioi x) := by
  have hnOne : 1 <= n := by omega
  have hF : forall m : Nat, IntegrableOn
      (fun t : Real => (robinPrimePowerIndicator n m t : Complex)) (Ioi x) := by
    intro m
    exact (integrableOn_robinPrimePowerIndicator hnOne hx m).ofReal
  have hInt : IntegrableOn (fun t : Real =>
      tsum (fun m : Nat => (robinPrimePowerIndicator n m t : Complex))) (Ioi x) :=
    integrable_complex_series_of_integral_norm hF (summable_integral_norm_robinPrimePowerIndicators hn hx)
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tsum_robinPrimePowerIndicators n (lt_trans (lt_trans Real.zero_lt_one hx) ht).le,
    Complex.ofReal_mul]
end
end Robin1984
end S_23

section S_24
namespace Robin1984
section
open Complex MeasureTheory Set
def robinNegativeEvenAtom (n k : Nat) (t : Real) : Real :=
  robinRealWeight n t * (1 / t^2)^(k + 1) / (2 * ((k : Real) + 1))
theorem robinNegativeEvenAtom_bounds
    (n k : Nat) {t : Real} (ht : 2 <= t) :
    And (0 <= robinNegativeEvenAtom n k t)
      (robinNegativeEvenAtom n k t <= (1 / 4 : Real)^(k + 1) * robinRealWeight n t) := by
  have hWeight : 0 <= robinRealWeight n t := robinRealWeight_nonneg (by linarith)
  have hSquare : (4 : Real) <= t^2 := by nlinarith
  have hRatio : 1 / t^2 <= (1 / 4 : Real) :=
    one_div_le_one_div_of_le (by norm_num) hSquare
  have hRatioNonneg : 0 <= 1 / t^2 := by positivity
  have hk : 0 <= (k : Real) := Nat.cast_nonneg k
  have hDen : 1 <= 2 * ((k : Real) + 1) := by linarith
  have hPower : (1 / t^2)^(k + 1) <= (1 / 4 : Real)^(k + 1) := by
    gcongr
  refine And.intro ?_ ?_
  . unfold robinNegativeEvenAtom
    positivity
  . have hDiv : (1 / t^2)^(k + 1) / (2 * ((k : Real) + 1)) <= (1 / t^2)^(k + 1) := by
      have h := div_le_div_of_nonneg_left (pow_nonneg hRatioNonneg (k + 1))
        (by norm_num : (0 : Real) < 1) hDen
      simpa only [div_one] using h
    unfold robinNegativeEvenAtom
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hDiv.trans hPower) hWeight).trans_eq (mul_comm _ _)
theorem integrableOn_robinNegativeEvenAtom
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) (k : Nat) :
    IntegrableOn (robinNegativeEvenAtom n k) (Ioi x) := by
  have hxOne : 1 < x := by linarith
  have hMeas : Measurable (robinNegativeEvenAtom n k) := by
    unfold robinNegativeEvenAtom robinRealWeight
    fun_prop
  apply ((integrableOn_robinRealWeight hn hxOne).const_mul ((1 / 4 : Real)^(k + 1))).mono'
    hMeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hBounds := robinNegativeEvenAtom_bounds n k (le_trans hx (le_of_lt ht))
  rw [Real.norm_eq_abs, abs_of_nonneg hBounds.1]
  exact hBounds.2
theorem summable_integral_norm_robinNegativeEvenAtoms
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    Summable (fun k : Nat => integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hGeom : Summable (fun k : Nat => (1 / 4 : Real)^(k + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_norm_lt_one (by norm_num : norm (1 / 4 : Real) < 1)).mul_right (1 / 4)
  have hBound : forall k : Nat, integral (volume.restrict (Ioi x))
      (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex)) <=
      (1 / 4 : Real)^(k + 1) * integral (volume.restrict (Ioi x)) (robinRealWeight n) := by
    intro k
    have hF : IntegrableOn (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) (Ioi x) :=
      (integrableOn_robinNegativeEvenAtom hn hx k).ofReal
    calc
      integral (volume.restrict (Ioi x)) (fun t : Real => norm (robinNegativeEvenAtom n k t : Complex)) <=
          integral (volume.restrict (Ioi x)) (fun t : Real =>
            (1 / 4 : Real)^(k + 1) * robinRealWeight n t) := by
        apply integral_mono_ae hF.norm (hWeight.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hBounds := robinNegativeEvenAtom_bounds n k (le_trans hx (le_of_lt ht))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBounds.1]
        exact hBounds.2
      _ = _ := integral_const_mul _ _
  exact Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun t => norm_nonneg (robinNegativeEvenAtom n k t : Complex)))
    hBound (hGeom.mul_right _)
theorem tsum_robinNegativeEvenAtoms
    (n : Nat) {t : Real} (ht : 2 <= t) :
    tsum (fun k : Nat => robinNegativeEvenAtom n k t) =
      -(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2) := by
  have hSquare : (4 : Real) <= t^2 := by nlinarith
  have hRatio : 1 / t^2 <= (1 / 4 : Real) :=
    one_div_le_one_div_of_le (by norm_num) hSquare
  have hAbs : abs (1 / t^2) < (1 : Real) := by
    rw [abs_of_nonneg (by positivity : (0 : Real) <= 1 / t^2)]
    linarith
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hAbs).mul_left (robinRealWeight n t / 2)
  have hFunction : (fun k : Nat =>
      (robinRealWeight n t / 2) * ((1 / t^2)^(k + 1) / ((k : Real) + 1))) =
      (fun k : Nat => robinNegativeEvenAtom n k t) := by
    funext k
    unfold robinNegativeEvenAtom
    field_simp [ne_of_gt (show 0 < t by linarith)] <;> ring
  rw [hFunction] at h
  rw [h.tsum_eq]
  ring
theorem robinNegativeEvenAtom_eq_kernel_integrand
    (n k : Nat) {t : Real} (ht : 1 < t) :
    ((t : Complex) ^ (-(2 * ((k : Complex) + 1)) - (n : Complex) - 1) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real)) /
          (2 * ((k : Complex) + 1)) =
      (robinNegativeEvenAtom n k t : Complex) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hPower : t ^ (-(2 * ((k : Real) + 1)) - (n : Real) - 1) =
      t ^ (-(n : Real) - 1) * (1 / t^2)^(k + 1) := by
    rw [show -(2 * ((k : Real) + 1)) - (n : Real) - 1 =
        (-(n : Real) - 1) + (-2) * ((k : Real) + 1) by ring,
      Real.rpow_add htPos, Real.rpow_mul htPos.le]
    rw [show (k : Real) + 1 = ((k + 1 : Nat) : Real) by simp,
      Real.rpow_natCast, Real.rpow_neg htPos.le, Real.rpow_two]
    simp only [one_div]
  have hExponent : -(2 * ((k : Complex) + 1)) - (n : Complex) - 1 =
      ((-(2 * ((k : Real) + 1)) - (n : Real) - 1 : Real) : Complex) := by
    push_cast
    ring
  rw [hExponent, <- Complex.ofReal_cpow htPos.le, hPower]
  unfold robinNegativeEvenAtom robinRealWeight
  push_cast
  ring
theorem robinNegativeEvenKernel_eq_integral
    (n k : Nat) {x : Real} (hx : 1 < x) :
    robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1)) =
      integral (volume.restrict (Ioi x))
        (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) := by
  unfold robinZeroKernel
  rw [<- integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  exact robinNegativeEvenAtom_eq_kernel_integrand n k (lt_trans hx ht)
theorem tsum_robinNegativeEvenKernels_eq_log_integral
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((-(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2) : Real) : Complex)) := by
  have hxOne : 1 < x := by linarith
  have hF : forall k : Nat, IntegrableOn
      (fun t : Real => (robinNegativeEvenAtom n k t : Complex)) (Ioi x) := by
    intro k
    exact (integrableOn_robinNegativeEvenAtom hn hx k).ofReal
  calc
    tsum (fun k : Nat =>
        robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      tsum (fun k : Nat => integral (volume.restrict (Ioi x))
        (fun t : Real => (robinNegativeEvenAtom n k t : Complex))) := by
      apply tsum_congr
      intro k
      exact robinNegativeEvenKernel_eq_integral n k hxOne
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        tsum (fun k : Nat => (robinNegativeEvenAtom n k t : Complex))) :=
      integral_tsum_of_summable_integral_norm hF (summable_integral_norm_robinNegativeEvenAtoms hn hx)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [<- Complex.ofReal_tsum, tsum_robinNegativeEvenAtoms n (le_trans hx (le_of_lt ht))]
theorem robin_explicit_correction_eq
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    -(Real.log (2 * Real.pi) : Complex) * robinCutoffMellinTest n x 1 +
        tsum (fun k : Nat =>
          robinZeroKernel n (-(2 * ((k : Complex) + 1))) x / (2 * ((k : Complex) + 1))) =
      -(robinTrivialZeroCorrection n x : Complex) := by
  have hxOne : 1 < x := by linarith
  have hWeight := integrableOn_robinRealWeight hn hxOne
  have hCorr := integrableOn_robinTrivialZeroCorrection_integrand hn hx
  have hOne : robinCutoffMellinTest n x 1 =
      ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) := by
    simp only [robinCutoffMellinTest, if_pos hxOne.le]
    exact (complex_integral_robinRealWeight hn hxOne).symm
  have hFunction : (fun t : Real =>
      -(robinRealWeight n t / 2) * Real.log (1 - 1 / t^2)) =
      (fun t : Real => Real.log (2 * Real.pi) * robinRealWeight n t -
        robinRealWeight n t * robinTrivialZeroCorrectionFactor t) := by
    funext t
    unfold robinTrivialZeroCorrectionFactor
    ring
  rw [tsum_robinNegativeEvenKernels_eq_log_integral hn hx,
    integral_complex_ofReal, hFunction]
  have hSub := integral_sub (hWeight.const_mul (Real.log (2 * Real.pi))) hCorr
  rw [hSub, integral_const_mul, hOne]
  change -(Real.log (2 * Real.pi) : Complex) *
      ((integral (volume.restrict (Ioi x)) (robinRealWeight n) : Real) : Complex) +
      ((Real.log (2 * Real.pi) * integral (volume.restrict (Ioi x)) (robinRealWeight n) -
        robinTrivialZeroCorrection n x : Real) : Complex) = _
  push_cast
  ring
end
end Robin1984
end S_24

section S_25
namespace Robin1984
section
open Complex MeasureTheory Set
def robinPsiWeightedErrorIntegral (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (Chebyshev.psi t - t) * robinRealWeight n t)
theorem complex_t_mul_robinRealWeight_eq
    (n : Nat) {t : Real} (ht : 1 < t) :
    ((t * robinRealWeight n t : Real) : Complex) =
      (t : Complex)^(-(n : Complex)) *
        (((n : Real) * Real.log t + 1) / (Real.log t)^2 : Real) := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  have hPower : t * t^(-(n : Real) - 1) = t^(-(n : Real)) := by
    calc
      t * t^(-(n : Real) - 1) = t^(1 : Real) * t^(-(n : Real) - 1) := by rw [Real.rpow_one]
      _ = t^((1 : Real) + (-(n : Real) - 1)) := (Real.rpow_add htPos _ _).symm
      _ = _ := by congr 1; ring
  have hReal : t * robinRealWeight n t =
      t^(-(n : Real)) * (((n : Real) * Real.log t + 1) / (Real.log t)^2) := by
    unfold robinRealWeight
    rw [<- mul_assoc, hPower]
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_cpow htPos.le]
  simp
theorem robinZeroKernel_one_eq_integral_t_weight
    (n : Nat) {x : Real} (hx : 1 < x) :
    robinZeroKernel n 1 x = integral (volume.restrict (Ioi x))
      (fun t : Real => ((t * robinRealWeight n t : Real) : Complex)) := by
  unfold robinZeroKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [show (1 : Complex) - (n : Complex) - 1 = -(n : Complex) by ring]
  exact (complex_t_mul_robinRealWeight_eq n (lt_trans hx ht)).symm
theorem integrableOn_complex_t_robinRealWeight
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => ((t * robinRealWeight n t : Real) : Complex)) (Ioi x) := by
  have hnReal : (2 : Real) <= n := by exact_mod_cast hn
  have hExp : (-(n : Complex)).re < -1 := by simp; linarith
  have hOne := integrableOn_cpow_div_log_pow hx hExp 1
  have hTwo := integrableOn_cpow_div_log_pow hx hExp 2
  have hInt : IntegrableOn (fun t : Real =>
      (n : Complex) * ((t : Complex)^(-(n : Complex)) *
        (((Inv.inv ((Real.log t)^1) : Real) : Complex))) +
      (t : Complex)^(-(n : Complex)) * (((Inv.inv ((Real.log t)^2) : Real) : Complex)))
      (Ioi x) := (hOne.const_mul (n : Complex)).add hTwo
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [complex_t_mul_robinRealWeight_eq n (lt_trans hx ht)]
  simp only [pow_one]
  push_cast
  have hLog : Not (((Real.log t : Real) : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (lt_trans hx ht)))
  field_simp [hLog] <;> ring
theorem integrableOn_robinPsiWeightedError
    {n : Nat} (hn : 2 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => (Chebyshev.psi t - t) * robinRealWeight n t) (Ioi x) := by
  have hPsi := integrableOn_complex_psi_robinRealWeight hn hx
  have hMain := integrableOn_complex_t_robinRealWeight hn hx
  have hRaw := (hPsi.sub hMain).re
  have hInt : IntegrableOn (fun t : Real =>
      (((Chebyshev.psi t * robinRealWeight n t : Real) : Complex) -
        ((t * robinRealWeight n t : Real) : Complex)).re) (Ioi x) := by
    simpa only [Pi.sub_apply, RCLike.re_to_complex] using! hRaw
  apply hInt.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  simp only [Complex.sub_re, Complex.ofReal_re]
  ring
theorem robinPsiWeightedErrorIntegral_eq_zero_sum_correction
    (hRH : RiemannHypothesis) {n : Nat} (hn : 2 <= n) {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral n x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection n x : Complex) := by
  have hxOne : 1 < x := by linarith
  have hnOne : 1 <= n := by omega
  have hPsi := integrableOn_complex_psi_robinRealWeight hn hxOne
  have hMain := integrableOn_complex_t_robinRealWeight hn hxOne
  have hError : (robinPsiWeightedErrorIntegral n x : Complex) =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex)) -
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        ((t * robinRealWeight n t : Real) : Complex)) := by
    rw [robinPsiWeightedErrorIntegral, <- integral_complex_ofReal]
    have hFunction : (fun t : Real => (((Chebyshev.psi t - t) * robinRealWeight n t : Real) : Complex)) =
        (fun t : Real => ((Chebyshev.psi t * robinRealWeight n t : Real) : Complex) -
          ((t * robinRealWeight n t : Real) : Complex)) := by
      funext t
      push_cast
      ring
    rw [hFunction]
    exact integral_sub hPsi hMain
  rw [hError, <- robinPrimePowerSum_eq_integral_psi_weight hn hxOne,
    <- robinZeroKernel_one_eq_integral_t_weight n hxOne,
    robinPrimePowerSum_eq_weighted_explicit_series hRH hn hxOne]
  have hCorrection := robin_explicit_correction_eq hnOne hx
  linear_combination hCorrection
def robinPsiWeightedErrorScalar (n : Nat) (x : Real) : Real :=
  (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
    (x ^ ((1 / 2 : Real) - (n : Real)) * Inv.inv (Real.log x) *
      ((n : Real) + Inv.inv (Real.log x) +
        4 * Inv.inv (((2 * n - 1 : Nat) : Real) * (Real.log x)^2)))
end
end Robin1984
end S_25

section S_26
namespace Robin1984
section
open MeasureTheory Set
theorem robinRealWeight_one_eq_nicolasTailKernel {t : Real} (ht : 1 < t) :
    robinRealWeight 1 t = nicolasTailKernel t := by
  have htPos : 0 < t := lt_trans Real.zero_lt_one ht
  unfold robinRealWeight nicolasTailKernel
  norm_num [Real.rpow_neg htPos.le]
  field_simp [htPos.ne', (Real.log_pos ht).ne'] <;> ring
theorem integrableOn_robinPsiWeightedError_one
    {x : Real} (hx : 2 <= x) :
    IntegrableOn (fun t : Real => (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioi x) := by
  have hTail : IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioi 3) := by
    apply nicolasPsiTail_integrableOn_Ioi_three.congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [robinRealWeight_one_eq_nicolasTailKernel (lt_trans (by norm_num : (1 : Real) < 3) ht)]
    rfl
  have hWeight : IntegrableOn (robinRealWeight 1) (Ioc 2 3) :=
    (integrableOn_robinRealWeight (by norm_num : 1 <= (1 : Nat)) (by norm_num : (1 : Real) < 2)).mono_set
      Ioc_subset_Ioi_self
  have hProduct : IntegrableOn (fun t : Real =>
      robinRealWeight 1 t * (Chebyshev.psi t - t)) (Ioc 2 3) := by
    apply hWeight.mul_bdd (c := Chebyshev.psi 3 + 3)
    . exact (Chebyshev.psi_mono.measurable.sub measurable_id).aestronglyMeasurable
    . filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      calc
        abs (Chebyshev.psi t - t) <= abs (Chebyshev.psi t) + abs t := abs_sub _ _
        _ = Chebyshev.psi t + t := by
          rw [abs_of_nonneg (Chebyshev.psi_nonneg t), abs_of_nonneg (by linarith [ht.1])]
        _ <= Chebyshev.psi 3 + 3 := add_le_add (Chebyshev.psi_mono ht.2) ht.2
  have hCompact : IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - t) * robinRealWeight 1 t) (Ioc 2 3) := by
    simpa only [mul_comm] using hProduct
  have hAll := hCompact.union hTail
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (2 : Real) <= 3)] at hAll
  exact hAll.mono_set (Ioi_subset_Ioi hx)
theorem complex_integral_mul_robinRealWeight
    (g : Real -> Real) (n : Nat) (x : Real) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        (g t : Complex) * (robinRealWeight n t : Complex)) =
      ((integral (volume.restrict (Ioi x)) (fun t : Real => g t * robinRealWeight n t) : Real) : Complex) := by
  simp_rw [<- Complex.ofReal_mul]
  exact integral_complex_ofReal
theorem robinPsiWeightedErrorIntegral_one_reweight {x : Real} (hx : 2 <= x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        (robinPsiWeightedErrorIntegral 2 t : Complex)) (Ioi x))
      ((robinPsiWeightedErrorIntegral 1 x : Complex) =
        (robinEndpointReweight x : Complex) * (robinPsiWeightedErrorIntegral 2 x : Complex) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinPsiWeightedErrorIntegral 2 t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hOne : IntegrableOn (fun t : Real =>
      ((Chebyshev.psi t - t : Real) : Complex) * (robinRealWeight 1 t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        (((Chebyshev.psi t - t) * robinRealWeight 1 t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinPsiWeightedError_one hx).ofReal
    simpa only [Complex.ofReal_mul] using! hCast
  have hTwo : IntegrableOn (fun t : Real =>
      ((Chebyshev.psi t - t : Real) : Complex) * (robinRealWeight 2 t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        (((Chebyshev.psi t - t) * robinRealWeight 2 t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinPsiWeightedError (by norm_num : 2 <= (2 : Nat)) hxOne).ofReal
    simpa only [Complex.ofReal_mul] using! hCast
  have hRaw := robin_weighted_integral_reweight hxOne
    (G := fun t : Real => ((Chebyshev.psi t - t : Real) : Complex))
    (Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)) hOne hTwo
  simpa only [complex_integral_mul_robinRealWeight, robinPsiWeightedErrorIntegral] using! hRaw
theorem robinTrivialZeroCorrection_one_reweight {x : Real} (hx : 2 <= x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        (robinTrivialZeroCorrection 2 t : Complex)) (Ioi x))
      ((robinTrivialZeroCorrection 1 x : Complex) =
        (robinEndpointReweight x : Complex) * (robinTrivialZeroCorrection 2 x : Complex) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex))) := by
  have hxOne : 1 < x := by linarith
  have hInt (n : Nat) (hn : 1 <= n) : IntegrableOn (fun t : Real =>
      (robinTrivialZeroCorrectionFactor t : Complex) * (robinRealWeight n t : Complex)) (Ioi x) := by
    have hCast : IntegrableOn (fun t : Real =>
        ((robinRealWeight n t * robinTrivialZeroCorrectionFactor t : Real) : Complex)) (Ioi x) :=
      (integrableOn_robinTrivialZeroCorrection_integrand hn hx).ofReal
    simpa only [Complex.ofReal_mul, mul_comm] using! hCast
  have hEq (n : Nat) (a : Real) :
      integral (volume.restrict (Ioi a)) (fun t : Real =>
        (robinTrivialZeroCorrectionFactor t : Complex) * (robinRealWeight n t : Complex)) =
        (robinTrivialZeroCorrection n a : Complex) := by
    rw [complex_integral_mul_robinRealWeight]
    unfold robinTrivialZeroCorrection
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    exact mul_comm _ _
  have hRaw := robin_weighted_integral_reweight hxOne
    (G := fun t : Real => (robinTrivialZeroCorrectionFactor t : Complex))
    (by unfold robinTrivialZeroCorrectionFactor; fun_prop)
    (hInt 1 (by norm_num)) (hInt 2 (by norm_num))
  simpa only [hEq] using! hRaw
end
end Robin1984
end S_26

section S_27
namespace Robin1984
section
open MeasureTheory Set
def robinEndpointZeroMajorant (t : Real) : Real :=
  2 * (t^(-(3 / 2 : Real)) * Inv.inv (Real.log t)) +
    t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^2) +
    (4 / 3 : Real) * (t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^3))
theorem integrableOn_robinEndpointZeroMajorant {x : Real} (hx : 1 < x) :
    IntegrableOn robinEndpointZeroMajorant (Ioi x) := by
  have hTerm (k : Nat) : IntegrableOn (fun t : Real =>
      t^(-(3 / 2 : Real)) * Inv.inv ((Real.log t)^k)) (Ioi x) := by
    have hRaw := (integrableOn_cpow_div_log_pow (a := -(3 / 2 : Complex)) hx (by norm_num) k).norm
    apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one (lt_trans hx ht)),
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.log_pos (lt_trans hx ht)).le k))]
    norm_num
  have hRaw := ((hTerm 1).const_mul 2).add (hTerm 2) |>.add ((hTerm 3).const_mul (4 / 3 : Real))
  simpa only [robinEndpointZeroMajorant, Pi.add_apply, pow_one] using! hRaw
theorem norm_robinEndpointZeroAtom_le
    {rho : Complex} (hRho : Not (rho = 0)) (hRe : rho.re = (1 / 2 : Real))
    {t : Real} (ht : 1 < t) :
    norm ((robinEndpointReweightDerivative t : Complex) * (robinZeroKernel 2 rho t / rho)) <=
      (Inv.inv (norm rho))^2 * robinEndpointZeroMajorant t := by
  have hDerivative := robinEndpointReweightDerivative_bounds ht
  have hKernel := norm_robinZeroKernel_div_rho_le_robinXiZeroWeight
    (n := 2) (by norm_num) hRho hRe ht
  have hKernel' : norm (robinZeroKernel 2 rho t / rho) <=
      (Inv.inv (norm rho))^2 * robinEndpointZeroMajorant t := by
    convert hKernel using 1
    unfold robinEndpointZeroMajorant
    norm_num
    ring_nf
    simp
  calc
    _ = robinEndpointReweightDerivative t * norm (robinZeroKernel 2 rho t / rho) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDerivative.1]
    _ <= 1 * norm (robinZeroKernel 2 rho t / rho) :=
      mul_le_mul_of_nonneg_right hDerivative.2 (norm_nonneg _)
    _ <= _ := by simpa only [one_mul] using hKernel'
theorem integrableOn_robinEndpointZeroAtom
    {rho : Complex} {x : Real} (hx : 1 < x) (hRe : rho.re < 1) :
    IntegrableOn (fun t : Real =>
      (robinEndpointReweightDerivative t : Complex) * (robinZeroKernel 2 rho t / rho)) (Ioi x) := by
  have hRaw := (robinZeroKernel_one_reweight hx hRe).1.div_const rho
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only
  ring
theorem summable_integral_norm_robinEndpointZeroAtoms
    (hRH : RiemannHypothesis) {x : Real} (hx : 1 < x) :
    Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        norm ((robinEndpointReweightDerivative t : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)))) := by
  have hM := integrableOn_robinEndpointZeroMajorant hx
  have hMajor (p : RiemannXiDivisorZeroIndex) :
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        norm ((robinEndpointReweightDerivative t : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p))) <=
      (Inv.inv (norm (riemannXiDivisorZeroValue p)))^2 *
        integral (volume.restrict (Ioi x)) robinEndpointZeroMajorant := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p
    have hInt := integrableOn_robinEndpointZeroAtom hx (show (riemannXiDivisorZeroValue p).re < 1 by linarith)
    calc
      _ <= integral (volume.restrict (Ioi x)) (fun t : Real =>
          (Inv.inv (norm (riemannXiDivisorZeroValue p)))^2 * robinEndpointZeroMajorant t) := by
        apply integral_mono_ae hInt.norm (hM.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_robinEndpointZeroAtom_le (riemannXiDivisorZeroValue_ne_zero p) hRe (lt_trans hx ht)
      _ = _ := integral_const_mul _ _
  exact Summable.of_nonneg_of_le
    (fun p => integral_nonneg (fun t => norm_nonneg _)) hMajor
    (summable_robinXiZeroWeight.mul_right _)
theorem robin_complete_zero_sum_one_reweight
    (hRH : RiemannHypothesis) {x : Real} (hx : 1 < x) :
    And (IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
        tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)) (Ioi x))
      (tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) =
        (robinEndpointReweight x : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
            robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p))) := by
  letI := countable_robinXiDivisorZeroIndex
  let Z (p : RiemannXiDivisorZeroIndex) (t : Real) : Complex :=
    (robinEndpointReweightDerivative t : Complex) *
      (robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)
  have hInt (p : RiemannXiDivisorZeroIndex) : IntegrableOn (Z p) (Ioi x) := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p
    exact integrableOn_robinEndpointZeroAtom hx (by linarith)
  have hNorm : Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (fun t : Real => norm (Z p t))) :=
    summable_integral_norm_robinEndpointZeroAtoms hRH hx
  have hSumInt : Summable (fun p : RiemannXiDivisorZeroIndex =>
      integral (volume.restrict (Ioi x)) (Z p)) :=
    hNorm.of_norm_bounded (fun p => norm_integral_le_integral_norm _)
  have hSeries := integrable_complex_series_of_integral_norm hInt hNorm
  have hWholeInt : IntegrableOn (fun t : Real => (robinEndpointReweightDerivative t : Complex) *
      tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)) (Ioi x) := by
    apply IntegrableOn.congr_fun hSeries _ measurableSet_Ioi
    intro t ht
    dsimp only [Z]
    rw [tsum_mul_left]
  have hAtom (p : RiemannXiDivisorZeroIndex) :
      robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p =
        (robinEndpointReweight x : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          integral (volume.restrict (Ioi x)) (Z p) := by
    have hRe := riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hRH p
    have hRaw := (robinZeroKernel_one_reweight hx (show (riemannXiDivisorZeroValue p).re < 1 by linarith)).2
    rw [hRaw, add_div, mul_div_assoc]
    congr 1
    rw [<- integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [Z]
    ring
  refine And.intro hWholeInt ?_
  calc
    _ = tsum (fun p : RiemannXiDivisorZeroIndex =>
        (robinEndpointReweight x : Complex) *
          (robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          integral (volume.restrict (Ioi x)) (Z p)) := tsum_congr hAtom
    _ = (robinEndpointReweight x : Complex) * tsum (fun p : RiemannXiDivisorZeroIndex =>
          robinZeroKernel 2 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) +
          tsum (fun p : RiemannXiDivisorZeroIndex => integral (volume.restrict (Ioi x)) (Z p)) := by
      rw [((summable_robinZeroKernel_div_rho hRH (by norm_num : 1 <= (2 : Nat)) hx).mul_left
        (robinEndpointReweight x : Complex)).tsum_add hSumInt, tsum_mul_left]
    _ = _ := by
      rw [integral_tsum_of_summable_integral_norm hInt hNorm]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [Z]
      rw [tsum_mul_left]
end
end Robin1984
end S_27

section S_28
namespace Robin1984
section
open MeasureTheory Set
theorem robinPsiWeightedErrorIntegral_one_eq_zero_sum_correction
    (hRH : RiemannHypothesis) {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral 1 x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel 1 (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection 1 x : Complex) := by
  have hxOne : 1 < x := by linarith
  let Z (t : Real) : Complex := tsum (fun p : RiemannXiDivisorZeroIndex =>
    robinZeroKernel 2 (riemannXiDivisorZeroValue p) t / riemannXiDivisorZeroValue p)
  have hJ := robinPsiWeightedErrorIntegral_one_reweight hx
  have hC := robinTrivialZeroCorrection_one_reweight hx
  have hZ := robin_complete_zero_sum_one_reweight hRH hxOne
  have hInside : integral (volume.restrict (Ioi x)) (fun t : Real =>
      (robinEndpointReweightDerivative t : Complex) * (robinPsiWeightedErrorIntegral 2 t : Complex)) =
      -integral (volume.restrict (Ioi x)) (fun t : Real =>
        (robinEndpointReweightDerivative t : Complex) * Z t) -
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex)) := by
    calc
      _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
          -((robinEndpointReweightDerivative t : Complex) * Z t) -
            (robinEndpointReweightDerivative t : Complex) * (robinTrivialZeroCorrection 2 t : Complex)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [robinPsiWeightedErrorIntegral_eq_zero_sum_correction hRH
          (by norm_num : 2 <= (2 : Nat)) (le_trans hx ht.le)]
        dsimp only [Z]
        ring
      _ = _ := by
        have hNeg : IntegrableOn (fun t : Real =>
            -((robinEndpointReweightDerivative t : Complex) * Z t)) (Ioi x) := hZ.1.neg
        rw [integral_sub hNeg hC.1, integral_neg]
  rw [hJ.2, robinPsiWeightedErrorIntegral_eq_zero_sum_correction hRH
    (by norm_num : 2 <= (2 : Nat)) hx, hInside, hZ.2, hC.2]
  dsimp only [Z]
  ring
theorem robinPsiWeightedErrorIntegral_eq_zero_sum_correction_all
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    (robinPsiWeightedErrorIntegral n x : Complex) =
      -tsum (fun p : RiemannXiDivisorZeroIndex =>
        robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p) -
          (robinTrivialZeroCorrection n x : Complex) := by
  by_cases hOne : n = 1
  . subst n
    exact robinPsiWeightedErrorIntegral_one_eq_zero_sum_correction hRH hx
  . exact robinPsiWeightedErrorIntegral_eq_zero_sum_correction hRH (by omega) hx
theorem robinPsiWeightedErrorIntegral_bounds_all
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n) {x : Real} (hx : 2 <= x) :
    And (-robinPsiWeightedErrorScalar n x -
        Real.log (2 * Real.pi) * x^(-(n : Real)) * Inv.inv (Real.log x) <=
          robinPsiWeightedErrorIntegral n x)
      (robinPsiWeightedErrorIntegral n x <= robinPsiWeightedErrorScalar n x) := by
  have hxOne : 1 < x := by linarith
  let Z : Complex := tsum (fun p : RiemannXiDivisorZeroIndex =>
    robinZeroKernel n (riemannXiDivisorZeroValue p) x / riemannXiDivisorZeroValue p)
  have hNorm : norm Z <= robinPsiWeightedErrorScalar n x :=
    norm_tsum_robinZeroKernel_div_rho_le_paper hRH hn hxOne
  have hReal := abs_le.mp ((Complex.abs_re_le_norm Z).trans hNorm)
  have hIdentity := congrArg Complex.re
    (robinPsiWeightedErrorIntegral_eq_zero_sum_correction_all hRH hn hx)
  change robinPsiWeightedErrorIntegral n x =
    -Z.re - robinTrivialZeroCorrection n x at hIdentity
  have hCorr := robinTrivialZeroCorrection_bounds hn hx
  constructor <;> linarith [hReal.1, hReal.2, hCorr.1, hCorr.2]
end
end Robin1984
end S_28

section S_29
namespace Robin1984
section
open MeasureTheory Set
theorem robinRealWeight_rpow_pullback
    (n k : Nat) (hk : 0 < k) {u : Real} (hu : 1 < u) :
    (k : Real) * u^((k : Real) - 1) * robinRealWeight n (u^(k : Real)) =
      Inv.inv (k : Real) * robinRealWeight (k * n) u := by
  have huPos : 0 < u := lt_trans Real.zero_lt_one hu
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hPowers : u^((k : Real) - 1) * (u^(k : Real))^(-(n : Real) - 1) =
      u^(-((k : Real) * n) - 1) := by
    rw [<- Real.rpow_mul huPos.le, <- Real.rpow_add huPos]
    congr 1
    ring
  unfold robinRealWeight
  rw [Real.log_rpow huPos]
  simp only [Nat.cast_mul]
  calc
    _ = (k : Real) * (u^((k : Real) - 1) * (u^(k : Real))^(-(n : Real) - 1)) *
        (((n : Real) * ((k : Real) * Real.log u) + 1) / ((k : Real) * Real.log u)^2) := by ring
    _ = _ := by
      rw [hPowers]
      field_simp [hkPos.ne', (Real.log_pos hu).ne'] <;> ring
theorem integral_root_mul_robinRealWeight
    (g : Real -> Real) (n k : Nat) (hk : 0 < k) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        g (t^(Inv.inv (k : Real))) * robinRealWeight n t) =
      Inv.inv (k : Real) * integral (volume.restrict (Ioi (x^(Inv.inv (k : Real)))))
        (fun u : Real => g u * robinRealWeight (k * n) u) := by
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hRoot : 1 < x^(Inv.inv (k : Real)) := Real.one_lt_rpow hx (inv_pos.mpr hkPos)
  have hChange := integral_comp_rpow_Ioi_of_pos'
    (g := fun t : Real => g (t^(Inv.inv (k : Real))) * robinRealWeight n t)
    hkPos hxPos.le
  rw [<- hChange, <- integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  have huOne : 1 < u := lt_trans hRoot hu
  have huPos : 0 < u := lt_trans Real.zero_lt_one huOne
  have hRootBack : (u^(k : Real))^(Inv.inv (k : Real)) = u := by
    rw [<- Real.rpow_mul huPos.le]
    have hCancel : (k : Real) * Inv.inv (k : Real) = 1 := by field_simp
    rw [hCancel, Real.rpow_one]
  rw [smul_eq_mul, hRootBack]
  calc
    _ = g u * ((k : Real) * u^((k : Real) - 1) * robinRealWeight n (u^(k : Real))) := by ring
    _ = _ := by rw [robinRealWeight_rpow_pullback n k hk huOne]; ring
theorem integrableOn_rpow_mul_robinRealWeight
    {n : Nat} {r x : Real} (hx : 1 < x) (hr : r < n) :
    IntegrableOn (fun t : Real => t^r * robinRealWeight n t) (Ioi x) := by
  have hRaw := (integrableOn_cpow_mul_robinRealWeight (rho := (r : Complex)) hx hr).norm
  apply IntegrableOn.congr_fun hRaw _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans Real.zero_lt_one (lt_trans hx ht)),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (robinRealWeight_nonneg (lt_trans hx ht))]
  rfl
theorem integral_rpow_mul_robinRealWeight
    (n : Nat) (r : Real) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real => t^r * robinRealWeight n t) =
      (robinZeroKernel n (r : Complex) x).re := by
  have hEq : robinZeroKernel n (r : Complex) x =
      ((integral (volume.restrict (Ioi x)) (fun t : Real => t^r * robinRealWeight n t) : Real) : Complex) := by
    rw [robinZeroKernel_eq_integral_cpow_weight n (r : Complex) hx, <- integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (lt_trans Real.zero_lt_one (lt_trans hx ht)).le]
  rw [hEq, Complex.ofReal_re]
theorem inv_nat_lt_nat_of_two_le
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) : Inv.inv (k : Real) < n := by
  have hkGt : (1 : Real) < k := by exact_mod_cast (show 1 < k by omega)
  have hnReal : (1 : Real) <= n := by exact_mod_cast hn
  have hInv : Inv.inv (k : Real) < 1 := by
    simpa only [one_div, inv_one] using one_div_lt_one_div_of_lt Real.zero_lt_one hkGt
  exact lt_of_lt_of_le hInv hnReal
theorem integrableOn_psi_root_mul_robinRealWeight
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real =>
      Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) (Ioi x) := by
  have hMain := integrableOn_rpow_mul_robinRealWeight hx (inv_nat_lt_nat_of_two_le hn hk)
  have hPsiMeas : Measurable (fun t : Real => Chebyshev.psi (t^(Inv.inv (k : Real)))) :=
    Chebyshev.psi_mono.measurable.comp (by fun_prop)
  have hWeightMeas : Measurable (robinRealWeight n) := by unfold robinRealWeight; fun_prop
  apply Integrable.mono' (hMain.const_mul (Real.log 4 + 4))
    (hPsiMeas.mul hWeightMeas).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htOne : 1 < t := lt_trans hx ht
  have htNonneg : 0 <= t := le_of_lt (lt_trans Real.zero_lt_one htOne)
  have hWeight := robinRealWeight_nonneg (n := n) htOne
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Chebyshev.psi_nonneg _) hWeight)]
  calc
    _ <= ((Real.log 4 + 4) * t^(Inv.inv (k : Real))) * robinRealWeight n t :=
      mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg htNonneg _)) hWeight
    _ = _ := by ring
theorem integral_psi_root_mul_robinRealWeight_eq
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real =>
        Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) =
      (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
        Inv.inv (k : Real) * robinPsiWeightedErrorIntegral (k * n) (x^(Inv.inv (k : Real))) := by
  have hPsi := integrableOn_psi_root_mul_robinRealWeight hn hk hx
  have hMain := integrableOn_rpow_mul_robinRealWeight hx (inv_nat_lt_nat_of_two_le hn hk)
  have hError : IntegrableOn (fun t : Real =>
      (Chebyshev.psi (t^(Inv.inv (k : Real))) - t^(Inv.inv (k : Real))) * robinRealWeight n t) (Ioi x) := by
    apply IntegrableOn.congr_fun (hPsi.sub hMain) _ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.sub_apply]
    ring
  calc
    _ = integral (volume.restrict (Ioi x)) (fun t : Real =>
        t^(Inv.inv (k : Real)) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        (Chebyshev.psi (t^(Inv.inv (k : Real))) - t^(Inv.inv (k : Real))) * robinRealWeight n t) := by
      rw [<- integral_add hMain hError]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      ring
    _ = _ := by
      rw [integral_rpow_mul_robinRealWeight n _ hx,
        integral_root_mul_robinRealWeight (fun u : Real => Chebyshev.psi u - u) n k (by omega) hx]
      simp only [Complex.ofReal_inv, robinPsiWeightedErrorIntegral]
def robinPrimePowerWeightedTail (n : Nat) (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real =>
    (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight n t)
theorem integrableOn_robinPrimePowerWeightedTail
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real =>
      (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight n t) (Ioi x) := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hFive := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (5 : Nat)) hx
  have hWeightMeas : Measurable (robinRealWeight n) := by unfold robinRealWeight; fun_prop
  apply Integrable.mono' ((hTwo.add hThree).add hFive)
    (((Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable).mul hWeightMeas).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hWeight := robinRealWeight_nonneg (n := n) (lt_trans hx ht)
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t)) hWeight)]
  simpa only [add_mul, Nat.cast_ofNat] using
    mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t) hWeight
theorem robinPrimePowerWeightedTail_le_three_root_integrals
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    robinPrimePowerWeightedTail n x <=
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (5 : Real))) * robinRealWeight n t) := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hFive := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (5 : Nat)) hx
  have hAdd := integral_add (hTwo.add hThree) hFive
  simp only [Pi.add_apply] at hAdd
  rw [integral_add hTwo hThree] at hAdd
  norm_num at hAdd
  norm_num
  have hMono : robinPrimePowerWeightedTail n x <= integral (volume.restrict (Ioi x))
      (fun t : Real =>
        Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t +
        Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t +
        Chebyshev.psi (t^(Inv.inv (5 : Real))) * robinRealWeight n t) := by
    unfold robinPrimePowerWeightedTail
    apply integral_mono_ae (integrableOn_robinPrimePowerWeightedTail hn hx) ((hTwo.add hThree).add hFive)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.add_apply]
    simpa only [add_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t)
        (robinRealWeight_nonneg (n := n) (lt_trans hx ht))
  norm_num at hMono
  exact hMono.trans_eq hAdd
theorem three_root_integrals_le_robinPrimePowerWeightedTail
    {n : Nat} (hn : 1 <= n) {x : Real} (hx : 1 < x) :
    integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t) +
      integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.psi (t^(Inv.inv (7 : Real))) * robinRealWeight n t) <=
        robinPrimePowerWeightedTail n x := by
  have hTwo := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (2 : Nat)) hx
  have hThree := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (3 : Nat)) hx
  have hSeven := integrableOn_psi_root_mul_robinRealWeight hn (by norm_num : 2 <= (7 : Nat)) hx
  have hAdd := integral_add (hTwo.add hThree) hSeven
  simp only [Pi.add_apply] at hAdd
  rw [integral_add hTwo hThree] at hAdd
  norm_num at hAdd
  norm_num
  have hMono : integral (volume.restrict (Ioi x)) (fun t : Real =>
      Chebyshev.psi (t^(Inv.inv (2 : Real))) * robinRealWeight n t +
      Chebyshev.psi (t^(Inv.inv (3 : Real))) * robinRealWeight n t +
      Chebyshev.psi (t^(Inv.inv (7 : Real))) * robinRealWeight n t) <=
      robinPrimePowerWeightedTail n x := by
    unfold robinPrimePowerWeightedTail
    apply integral_mono_ae ((hTwo.add hThree).add hSeven) (integrableOn_robinPrimePowerWeightedTail hn hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Pi.add_apply]
    have htNonneg : 0 <= t := le_of_lt (lt_trans Real.zero_lt_one (lt_trans hx ht))
    simpa only [add_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi htNonneg)
        (robinRealWeight_nonneg (n := n) (lt_trans hx ht))
  norm_num at hMono
  exact hAdd.symm.trans_le hMono
def robinRootPsiTailUpper (n k : Nat) (x : Real) : Real :=
  (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real)))
def robinRootPsiTailLower (n k : Nat) (x : Real) : Real :=
  (robinZeroKernel n ((Inv.inv (k : Real)) : Complex) x).re +
    Inv.inv (k : Real) * (-robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) -
      Real.log (2 * Real.pi) * (x^(Inv.inv (k : Real)))^(-((k * n : Nat) : Real)) *
        Inv.inv (Real.log (x^(Inv.inv (k : Real)))))
theorem integral_psi_root_mul_robinRealWeight_bounds
    (hRH : RiemannHypothesis) {n k : Nat} (hn : 1 <= n) (hk : 2 <= k)
    {x : Real} (hx : 1 < x) (hRoot : 2 <= x^(Inv.inv (k : Real))) :
    And (robinRootPsiTailLower n k x <=
        integral (volume.restrict (Ioi x)) (fun t : Real =>
          Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t))
      (integral (volume.restrict (Ioi x)) (fun t : Real =>
          Chebyshev.psi (t^(Inv.inv (k : Real))) * robinRealWeight n t) <=
        robinRootPsiTailUpper n k x) := by
  have hkn : 1 <= k * n := by nlinarith
  have hBounds := robinPsiWeightedErrorIntegral_bounds_all hRH hkn hRoot
  have hkNonneg : 0 <= Inv.inv (k : Real) := inv_nonneg.mpr (Nat.cast_nonneg k)
  rw [integral_psi_root_mul_robinRealWeight_eq hn hk hx]
  constructor
  . exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBounds.1 hkNonneg)
  . exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBounds.2 hkNonneg)
theorem two_le_root_of_pow_le
    {k : Nat} (hk : 0 < k) {x : Real} (hx : (2 : Real)^k <= x) :
    2 <= x^(Inv.inv (k : Real)) := by
  have hkPos : (0 : Real) < k := by exact_mod_cast hk
  have hPower : ((2 : Real)^k)^(Inv.inv (k : Real)) = 2 := by
    rw [<- Real.rpow_natCast, <- Real.rpow_mul (by norm_num : (0 : Real) <= 2)]
    have hCancel : (k : Real) * Inv.inv (k : Real) = 1 := by field_simp
    rw [hCancel, Real.rpow_one]
  have hCompare := Real.rpow_le_rpow (by positivity : (0 : Real) <= 2^k) hx (inv_nonneg.mpr hkPos.le)
  rw [hPower] at hCompare
  exact hCompare
theorem robinPrimePowerWeightedTail_root_bounds
    (hRH : RiemannHypothesis) {n : Nat} (hn : 1 <= n) {x : Real} (hx : 128 <= x) :
    And (robinRootPsiTailLower n 2 x + robinRootPsiTailLower n 3 x + robinRootPsiTailLower n 7 x <=
        robinPrimePowerWeightedTail n x)
      (robinPrimePowerWeightedTail n x <=
        robinRootPsiTailUpper n 2 x + robinRootPsiTailUpper n 3 x + robinRootPsiTailUpper n 5 x) := by
  have hxOne : 1 < x := by linarith
  have hRootTwo : 2 <= x^(Inv.inv ((2 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (2 : Nat)) (by norm_num; linarith)
  have hRootThree : 2 <= x^(Inv.inv ((3 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (3 : Nat)) (by norm_num; linarith)
  have hRootFive : 2 <= x^(Inv.inv ((5 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (5 : Nat)) (by norm_num; linarith)
  have hRootSeven : 2 <= x^(Inv.inv ((7 : Nat) : Real)) :=
    two_le_root_of_pow_le (by norm_num : 0 < (7 : Nat)) (by norm_num; linarith)
  have hTwo := integral_psi_root_mul_robinRealWeight_bounds hRH hn (by norm_num : 2 <= (2 : Nat)) hxOne hRootTwo
  have hThree := integral_psi_root_mul_robinRealWeight_bounds hRH hn (by norm_num : 2 <= (3 : Nat)) hxOne hRootThree
  have hFive := integral_psi_root_mul_robinRealWeight_bounds hRH hn (by norm_num : 2 <= (5 : Nat)) hxOne hRootFive
  have hSeven := integral_psi_root_mul_robinRealWeight_bounds hRH hn (by norm_num : 2 <= (7 : Nat)) hxOne hRootSeven
  have hUpper := robinPrimePowerWeightedTail_le_three_root_integrals hn hxOne
  have hLower := three_root_integrals_le_robinPrimePowerWeightedTail hn hxOne
  constructor
  . exact (add_le_add (add_le_add hTwo.1 hThree.1) hSeven.1).trans hLower
  . exact hUpper.trans (add_le_add (add_le_add hTwo.2 hThree.2) hFive.2)
end
end Robin1984
end S_29

section S_30
namespace Robin1984
section
theorem robinZeroKernel_third_one_lower {x : Real} (hx : 1 < x) :
    (3 / 2 : Real) * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) -
      (3 / 4 : Real) * x^(-(2 / 3 : Real)) * Inv.inv ((Real.log x)^2) <=
        (robinZeroKernel 1 (1 / 3 : Complex) x).re := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 3 : Real)) (by norm_num) hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(2 / 3 : Real)) (by norm_num) 2 hx
  norm_num at hF hBound
  linarith
theorem robinZeroKernel_fifth_one_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 1 (1 / 5 : Complex) x).re <=
      (5 / 4 : Real) * x^(-(4 / 5 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 1
    (r := (1 / 5 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(4 / 5 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
theorem robin_root_error_scalar_eq
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 1 < x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        x^((1 / 2 : Real) * Inv.inv (k : Real) - n) * Inv.inv (Real.log x) *
          (((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
            4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2)) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hkPos : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn : 1 <= k * n := by nlinarith
  have hOddNat : 0 < 2 * (k * n) - 1 := by omega
  have hOdd : Not (((2 * (k * n) - 1 : Nat) : Real) = 0) := by
    exact_mod_cast (Nat.ne_of_gt hOddNat)
  have hExp : Inv.inv (k : Real) * ((1 / 2 : Real) - ((k * n : Nat) : Real)) =
      (1 / 2 : Real) * Inv.inv (k : Real) - n := by
    rw [Nat.cast_mul]
    field_simp [hkPos.ne'] <;> ring
  unfold robinPsiWeightedErrorScalar
  rw [<- Real.rpow_mul hxPos.le, Real.log_rpow hxPos, hExp]
  field_simp [hkPos.ne', (Real.log_pos hx).ne', hOdd] <;> ring
theorem robin_log_ge_nine {x : Real} (hx : 20000 <= x) :
    9 <= Real.log x := by
  have h : Real.log ((2 : Real)^14) <= Real.log x :=
    Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [Real.log_pow] at h
  have hTwo := robin_log_two_lower
  norm_num at h
  linarith
theorem robin_rpow_neg_div_le_of_pow
    {x b : Real} {a d : Nat} (hx : 0 < x) (hb : 0 <= b) (hd : 0 < d)
    (h : 1 <= b^d * x^a) : x^(-((a : Real) / (d : Real))) <= b := by
  have hdPos : (0 : Real) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb hdPos).mp
  rw [<- Real.rpow_mul hx.le]
  have hExp : (-((a : Real) / (d : Real))) * (d : Real) = -(a : Real) := by
    field_simp
  rw [hExp, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have hPos := pow_pos hx a
  have hCancel : Inv.inv (x^a) * x^a = 1 := by field_simp
  nlinarith
theorem robin_root_power_ratios {x : Real} (hx : 20000 <= x) :
    And (x^(-(2 / 15 : Real)) <= 27 / 100)
      (And (x^(-(1 / 12 : Real)) <= 11 / 25)
        (And (x^(-(1 / 6 : Real)) <= 1 / 5)
          (x^(-(7 / 30 : Real)) <= 1 / 10))) := by
  have hxPos : 0 < x := by linarith
  have hTwo : x^(-(2 / 15 : Real)) <= 27 / 100 := by
    apply robin_rpow_neg_div_le_of_pow (a := 2) (d := 15) hxPos (by norm_num) (by omega)
    have hPow : (20000 : Real)^2 <= x^2 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  have hTwelve : x^(-(1 / 12 : Real)) <= 11 / 25 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 12) (b := (11 / 25 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hSix : x^(-(1 / 6 : Real)) <= 1 / 5 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 6) (b := (1 / 5 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hThirty : x^(-(7 / 30 : Real)) <= 1 / 10 := by
    apply robin_rpow_neg_div_le_of_pow (a := 7) (d := 30) hxPos (by norm_num) (by omega)
    have hPow : (20000 : Real)^7 <= x^7 := by gcongr
    norm_num at hPow
    norm_num
    linarith
  exact And.intro hTwo (And.intro hTwelve (And.intro hSix hThirty))
theorem robin_root_error_one_upper
    {k : Nat} (hk : 2 <= k) {x : Real} (hx : 20000 <= x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar k (x^(Inv.inv (k : Real))) <=
      (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - 1) *
        Inv.inv (Real.log x) *
          ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
            (((2 * k - 1 : Nat) : Real) * 81)) := by
  have hxOne : 1 < x := by linarith
  have hLog := robin_log_ge_nine hx
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 9 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 9) hLog
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hOddNat : 0 < 2 * k - 1 := by omega
  have hOdd : (0 : Real) < ((2 * k - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hBracket : (k : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2) <=
      (k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
        (((2 * k - 1 : Nat) : Real) * 81) := by
    rw [mul_inv, <- inv_pow]
    have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 9 : Real)^2 := by gcongr
    calc
      _ <= (k : Real) + (k : Real) * (1 / 9 : Real) +
          4 * (k : Real)^2 * (Inv.inv (((2 * k - 1 : Nat) : Real)) * (1 / 9 : Real)^2) := by
        gcongr
      _ = _ := by field_simp; ring
  have hBracketNonneg : 0 <= (k : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2) := by positivity
  have hEq := robin_root_error_scalar_eq (n := 1) (by omega) hk hxOne
  simp only [Nat.mul_one, Nat.cast_one] at hEq
  rw [hEq]
  calc
    _ <= (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - 1) *
        Inv.inv (Real.log x) *
        ((k : Real) + (k : Real) * Inv.inv (Real.log x) +
          4 * (k : Real)^2 * Inv.inv (((2 * k - 1 : Nat) : Real) * (Real.log x)^2)) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= _ := by gcongr
theorem robin_scaled_rpow_log_le
    {x r s a b : Real} (hx : 1 < x) (ha : 0 <= a) (h : x^s <= b) :
    a * x^(r + s) * Inv.inv (Real.log x) <=
      a * b * (x^r * Inv.inv (Real.log x)) := by
  have hxPos : 0 < x := lt_trans Real.zero_lt_one hx
  have hLogPos := Real.log_pos hx
  have hScale : 0 <= x^r * Inv.inv (Real.log x) := by positivity
  rw [Real.rpow_add hxPos]
  calc
    _ = a * x^s * (x^r * Inv.inv (Real.log x)) := by ring
    _ <= _ := by gcongr
theorem robin_root_error_one_normalized
    {k : Nat} (hk : 2 <= k) {x b : Real} (hx : 20000 <= x)
    (hPower : x^((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 3) <= b) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar k (x^(Inv.inv (k : Real))) <=
      ((1 / 20 : Real) *
        ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
          (((2 * k - 1 : Nat) : Real) * 81)) * b) *
            (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hOddNat : 0 < 2 * k - 1 := by omega
  have hOdd : (0 : Real) < ((2 * k - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hCoef : 0 <= (1 / 20 : Real) *
      ((k : Real) + (k : Real) / 9 + 4 * (k : Real)^2 /
        (((2 * k - 1 : Nat) : Real) * 81)) := by positivity
  have h := robin_scaled_rpow_log_le (r := -(2 / 3 : Real)) hxOne hCoef hPower
  have hExp : -(2 / 3 : Real) + ((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 3) =
      (1 / 2 : Real) * Inv.inv (k : Real) - 1 := by ring
  rw [hExp] at h
  have hUpper := robin_root_error_one_upper hk hx
  nlinarith
theorem robinPrimePowerWeightedTail_one_upper
    (hRH : RiemannHypothesis) {x : Real} (hx : 20000 <= x) :
    robinPrimePowerWeightedTail 1 x <=
      (robinZeroKernel 1 (1 / 2 : Complex) x).re +
        (4 / 3 : Real) * (robinZeroKernel 1 (1 / 3 : Complex) x).re := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hScale : 0 <= x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) := by positivity
  have hRatios := robin_root_power_ratios hx
  have hTwo := robin_root_error_one_normalized (k := 2) (by omega) hx
    (b := (11 / 25 : Real)) (by norm_num; exact hRatios.2.1)
  have hThree := robin_root_error_one_normalized (k := 3) (by omega) hx
    (b := (1 / 5 : Real)) (by norm_num; exact hRatios.2.2.1)
  have hFive := robin_root_error_one_normalized (k := 5) (by omega) hx
    (b := (1 / 10 : Real)) (by norm_num; exact hRatios.2.2.2)
  norm_num at hTwo hThree hFive
  have hTwoBound : (1 / 2 : Real) * robinPsiWeightedErrorScalar 2 (x^(1 / 2 : Real)) <=
      (51 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hThreeBound : (1 / 3 : Real) * robinPsiWeightedErrorScalar 3 (x^(1 / 3 : Real)) <=
      (35 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hFiveBound : (1 / 5 : Real) * robinPsiWeightedErrorScalar 5 (x^(1 / 5 : Real)) <=
      (29 / 1000 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hFifthPower := robin_scaled_rpow_log_le (r := -(2 / 3 : Real)) hxOne
    (by norm_num : (0 : Real) <= 5 / 4) hRatios.1
  norm_num at hFifthPower
  have hFifth := robinZeroKernel_fifth_one_upper hxOne
  have hFifthBound : (robinZeroKernel 1 (1 / 5 : Complex) x).re <=
      (27 / 80 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by nlinarith
  have hq : Inv.inv (Real.log x) <= (1 / 9 : Real) := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : Real) < 9) (robin_log_ge_nine hx)
  have hCorrection : (3 / 4 : Real) * x^(-(2 / 3 : Real)) * Inv.inv ((Real.log x)^2) <=
      (1 / 12 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by
    rw [<- inv_pow]
    have h := mul_le_mul_of_nonneg_right hq hScale
    nlinarith
  have hThirdLower := robinZeroKernel_third_one_lower hxOne
  have hThirdBound : (17 / 12 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) <=
      (robinZeroKernel 1 (1 / 3 : Complex) x).re := by nlinarith
  have hRoot := (robinPrimePowerWeightedTail_root_bounds hRH (n := 1) (by omega)
    (by linarith : 128 <= x)).2
  unfold robinRootPsiTailUpper at hRoot
  norm_num at hRoot
  linarith
end
end Robin1984
end S_30

section S_31
namespace Robin1984
section
theorem robin_log_mul_rpow_neg_le
    {b x r : Real} (hb : 1 < b) (hbx : b <= x) (hr : 0 < r)
    (hStart : 1 <= r * Real.log b) :
    Real.log x * x^(-r) <= Real.log b * b^(-r) := by
  have hbPos : 0 < b := by linarith
  have hxPos : 0 < x := by linarith
  let t : Real := (x / b)^r
  have ht : 1 <= t := Real.one_le_rpow ((one_le_div hbPos).mpr hbx) hr.le
  have htPos : 0 < t := by linarith
  have hLogT : Real.log t = r * (Real.log x - Real.log b) := by
    dsimp [t]
    rw [Real.log_rpow (div_pos hxPos hbPos), Real.log_div hxPos.ne' hbPos.ne']
  have hLog := Real.log_le_sub_one_of_pos htPos
  have hFirst : Real.log x <= Real.log b * t := by nlinarith
  have hEq : t * x^(-r) = b^(-r) := by
    dsimp [t]
    rw [Real.div_rpow hxPos.le hbPos.le, Real.rpow_neg hxPos.le, Real.rpow_neg hbPos.le]
    have hXPow : Not (x^r = 0) := (Real.rpow_pos_of_pos hxPos r).ne'
    field_simp
  have h := mul_le_mul_of_nonneg_right hFirst (Real.rpow_nonneg hxPos.le (-r))
  calc
    _ <= (Real.log b * t) * x^(-r) := h
    _ = _ := by rw [mul_assoc, hEq]
theorem robin_74500_power_sixth :
    (74500 : Real)^(-(1 / 6 : Real)) <= (1549 / 10000 : Real) := by
  have h := robin_rpow_neg_div_le_of_pow (x := (74500 : Real)) (a := 1) (d := 6)
    (b := (1549 / 10000 : Real)) (by norm_num) (by norm_num) (by omega) (by norm_num)
  norm_num at h
  exact h
theorem robin_log_times_sixth_power_bound {H : Real} (hH : 74500 <= H) :
    Real.log H * H^(-(1 / 6 : Real)) <= (87 / 50 : Real) := by
  have hMono := robin_log_mul_rpow_neg_le (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 6 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hProduct : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 6 : Real)) <=
      (1123 / 100 : Real) * (1549 / 10000 : Real) := by
    exact mul_le_mul robin_log_74500_bounds.2 robin_74500_power_sixth
      (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
      (by norm_num : (0 : Real) <= 1123 / 100)
  nlinarith
theorem robin_large_height_log_and_powers {H : Real} (hH : 74500 <= H) :
    And ((56 / 5 : Real) <= Real.log H)
      (And (H^(-(1 / 4 : Real)) <= (61 / 1000 : Real))
        (H^(-(1 / 2 : Real)) <= (1 / 272 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hLog := Real.log_le_log (by norm_num : (0 : Real) < 74500) hH
  have hQuarter := robin_rpow_neg_div_le_of_pow (a := 1) (d := 4) (b := (61 / 1000 : Real))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  have hHalf := robin_rpow_neg_div_le_of_pow (a := 1) (d := 2) (b := (1 / 272 : Real))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at hQuarter hHalf
  exact And.intro (robin_log_74500_bounds.1.trans hLog) (And.intro hQuarter hHalf)
theorem robin_sqrt_two_lower : (7071 / 5000 : Real) <= Real.sqrt 2 := by
  have hSquare := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
  have hNonneg := Real.sqrt_nonneg (2 : Real)
  nlinarith
theorem robin_fourth_root_two_upper : (2 : Real)^(1 / 4 : Real) <= (119 / 100 : Real) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : Real) < 4)).mp
  rw [<- Real.rpow_mul (by norm_num : (0 : Real) <= 2)]
  norm_num [Real.rpow_natCast]
end
end Robin1984
end S_31

section S_32
namespace Robin1984
section
open MeasureTheory Set
theorem robin_mertens_summand_nonpos (p : Nat) : Mertens.M_eq_summand p <= 0 := by
  classical
  unfold Mertens.M_eq_summand
  split_ifs with hp
  . have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
    have hpPos : (0 : Real) < p := by linarith
    have hFrac : (1 : Real) / p < 1 := (div_lt_one hpPos).mpr hpOne
    have hLog := Real.log_le_sub_one_of_pos (by linarith : (0 : Real) < 1 - 1 / p)
    linarith
  . exact le_rfl
theorem robin_theta_tail_eq_psi_sub_prime_power {x : Real} (hx : 2 <= x) :
    nicolasK x = robinPsiWeightedErrorIntegral 1 x - robinPrimePowerWeightedTail 1 x := by
  have hPsi := integrableOn_robinPsiWeightedError_one hx
  have hPowers := integrableOn_robinPrimePowerWeightedTail (n := 1) (by omega)
    (by linarith : 1 < x)
  unfold nicolasK robinPsiWeightedErrorIntegral robinPrimePowerWeightedTail
  rw [<- integral_sub hPsi hPowers]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have htX : x < t := ht
  rw [robinRealWeight_one_eq_nicolasTailKernel (by linarith : 1 < t)]
  unfold nicolasThetaError
  ring
def robinMertensWeightedScalar (x : Real) : Real :=
  (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv (Real.log x) +
    ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^2) +
    (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^3) +
    2 * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) +
    Real.log (2 * Real.pi) * x^(-(1 : Real)) * Inv.inv (Real.log x)
theorem robin_prime_power_sub_psi_tail_le_scalar
    (hRH : RiemannHypothesis) {x : Real} (hx : 20000 <= x) :
    robinPrimePowerWeightedTail 1 x - robinPsiWeightedErrorIntegral 1 x <=
      robinMertensWeightedScalar x := by
  have hxOne : 1 < x := by linarith
  have hPower := robinPrimePowerWeightedTail_one_upper hRH hx
  have hHalf := robinZeroKernel_half_one_upper hxOne
  have hThird := robinZeroKernel_third_one_upper hxOne
  have hPsi := (robinPsiWeightedErrorIntegral_bounds_all hRH (n := 1) (by omega)
    (by linarith : 2 <= x)).1
  have hScalar : robinPsiWeightedErrorScalar 1 x =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        x^(-(1 / 2 : Real)) *
          (Inv.inv (Real.log x) + Inv.inv ((Real.log x)^2) +
            4 * Inv.inv ((Real.log x)^3)) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
    field_simp [(Real.log_pos hxOne).ne']
  rw [hScalar] at hPsi
  norm_num at hPsi
  unfold robinMertensWeightedScalar
  linarith
end
end Robin1984
end S_32

section S_33
namespace Robin1984
section
theorem robinMertensWeightedScalar_normalized {H : Real} (hH : 1 < H) :
    robinMertensWeightedScalar H = (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
      ((2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        2 * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hThird : H^(-(2 / 3 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 6 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hFull : H^(-(1 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  unfold robinMertensWeightedScalar
  rw [hThird, hFull]
  simp only [<- inv_pow]
  ring
theorem robinMertensWeightedScalar_lt_113_div_50
    {H : Real} (hH : 74500 <= H) :
    robinMertensWeightedScalar H <
      (113 / 50 : Real) * (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) := by
  have hHOne : 1 < H := by linarith
  have hHPos : 0 < H := by linarith
  have hLogPos := Real.log_pos hHOne
  have hData := robin_large_height_log_and_powers hH
  have hQ : Inv.inv (Real.log H) <= (5 / 56 : Real) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 56 / 5) hData.1
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQNonneg : 0 <= Inv.inv (Real.log H) := inv_nonneg.mpr hLogPos.le
  have hQSq : (Inv.inv (Real.log H))^2 <= (5 / 56 : Real)^2 := by gcongr
  have hLogQ : Real.log H * Inv.inv (Real.log H) = 1 := by field_simp
  have hSixth : H^(-(1 / 6 : Real)) <= (87 / 50 : Real) * Inv.inv (Real.log H) := by
    have h := mul_le_mul_of_nonneg_right (robin_log_times_sixth_power_bound hH) hQNonneg
    calc
      _ = (Real.log H * H^(-(1 / 6 : Real))) * Inv.inv (Real.log H) := by
        rw [mul_right_comm, hLogQ, one_mul]
      _ <= _ := h
  have hC := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
    (show 0 <= 1 + Inv.inv (Real.log H) + 4 * (Inv.inv (Real.log H))^2 by positivity)
  have hPi := mul_le_mul robin_log_two_pi_upper hData.2.2
    (Real.rpow_nonneg hHPos.le _) (by norm_num : (0 : Real) <= 46 / 25)
  have hPoly :
      (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        2 * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) <
          (113 / 50 : Real) := by
    nlinarith
  rw [robinMertensWeightedScalar_normalized hHOne]
  have hScalePos : 0 < H^(-(1 / 2 : Real)) * Inv.inv (Real.log H) := by
    exact mul_pos (Real.rpow_pos_of_pos hHPos _) (inv_pos.mpr hLogPos)
  nlinarith [mul_lt_mul_of_pos_left hPoly hScalePos]
end
end Robin1984
end S_33

section S_34
namespace Robin1984
section
theorem robin_prime_square_reference_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> Real.log u / (v^2 * Real.log v) <= (Inv.inv u)^2)
      (v <= u -> (Inv.inv u)^2 <= Real.log u / (v^2 * Real.log v)) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u^2 * (v^2 * Real.log v) := by positivity
  have hEq : ((Inv.inv u)^2 - Real.log u / (v^2 * Real.log v)) *
      (u^2 * (v^2 * Real.log v)) = v^2 * Real.log v - u^2 * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u^2 * Real.log u <= v^2 * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v^2 * Real.log v <= u^2 * Real.log u := by gcongr
    nlinarith
theorem robin_minimum_prime_cost_ge_block
    {H s b : Real} (hH : 1 < H) (hs : 1 < s) (hsb : s <= b)
    (hDen : H * Real.log H <= s^2 * Real.log s) :
    Chebyshev.theta s / (s^2 * Real.log s) +
        Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
          (fun p => (Inv.inv (p : Real))^2) <=
      Finset.sum (Nat.primesLE (Nat.floor b))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
  classical
  have hsNonneg : 0 <= s := by linarith
  have hbNonneg : 0 <= b := by linarith
  have hHPos : 0 < H := by linarith
  have hLogH := Real.log_pos hH
  have hSubset : Nat.primesLE (Nat.floor s) <= Nat.primesLE (Nat.floor b) :=
    Nat.primesLE_mono (Nat.floor_mono hsb)
  have hSmall : Chebyshev.theta s / (s^2 * Real.log s) <=
      Finset.sum (Nat.primesLE (Nat.floor s))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hpPrime := Nat.prime_of_mem_primesLE hp
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hpLe : (p : Real) <= s := (Nat.le_floor_iff hsNonneg).mp (Nat.le_of_mem_primesLE hp)
    have hAlpha : Real.log (p : Real) / (s^2 * Real.log s) <=
        Real.log p / (H * Real.log H) :=
      div_le_div_of_nonneg_left (Real.log_pos hpOne).le (mul_pos hHPos hLogH) hDen
    exact le_min hAlpha ((robin_prime_square_reference_sign hpOne hs).1 hpLe)
  have hLarge :
      Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
        (fun p => (Inv.inv (p : Real))^2) <=
      Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpPrime := (Finset.mem_filter.mp hp).2
    have hpOne : (1 : Real) < p := by exact_mod_cast hpPrime.one_lt
    have hpGt : Nat.floor s < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpGe : s <= (p : Real) := by
      by_contra h
      have hpLe : p <= Nat.floor s := Nat.le_floor (le_of_lt (lt_of_not_ge h))
      omega
    have hAlpha : Real.log (p : Real) / (s^2 * Real.log s) <=
        Real.log p / (H * Real.log H) :=
      div_le_div_of_nonneg_left (Real.log_pos hpOne).le (mul_pos hHPos hLogH) hDen
    exact le_min (((robin_prime_square_reference_sign hpOne hs).2 hpGe).trans hAlpha) le_rfl
  have hDiff : SDiff.sdiff (Nat.primesLE (Nat.floor b)) (Nat.primesLE (Nat.floor s)) =
      (Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    . intro h
      have hGt : Nat.floor s < p := by
        by_contra hNot
        exact h.2 (And.intro (Nat.le_of_not_gt hNot) h.1.2)
      exact And.intro (And.intro hGt h.1.1) h.1.2
    . intro h
      exact And.intro (And.intro h.1.2 h.2)
        (fun hOther => (Nat.not_lt_of_ge hOther.1) h.1.1)
  have hSum := Finset.sum_sdiff hSubset
    (f := fun p : Nat => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2))
  rw [hDiff] at hSum
  linarith
end
end Robin1984
end S_34

section S_35
namespace Robin1984
section
theorem robin_log_ge_five {x : Real} (hx : 366 <= x) : 5 <= Real.log x := by
  have h : Real.log ((2 : Real)^8) <= Real.log x :=
    Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [Real.log_pow] at h
  have hTwo := robin_log_two_lower
  norm_num at h
  linarith
theorem robin_root_error_upper_log_five
    {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) {x : Real} (hx : 366 <= x) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * n) (x^(Inv.inv (k : Real))) <=
      (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - n) *
        Inv.inv (Real.log x) *
          (((k * n : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
            (((2 * (k * n) - 1 : Nat) : Real) * 25)) := by
  have hxOne : 1 < x := by linarith
  have hLog := robin_log_ge_five hx
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 5 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 5) hLog
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hkn : 1 <= k * n := by nlinarith
  have hOddNat : 0 < 2 * (k * n) - 1 := by omega
  have hOdd : (0 : Real) < ((2 * (k * n) - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hBracket : ((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2) <=
      ((k * n : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
        (((2 * (k * n) - 1 : Nat) : Real) * 25) := by
    rw [mul_inv, <- inv_pow]
    have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 5 : Real)^2 := by gcongr
    calc
      _ <= ((k * n : Nat) : Real) + (k : Real) * (1 / 5 : Real) +
          4 * (k : Real)^2 * (Inv.inv (((2 * (k * n) - 1 : Nat) : Real)) * (1 / 5 : Real)^2) := by
        gcongr
      _ = _ := by field_simp; ring
  have hBracketNonneg : 0 <= ((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
      4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2) := by positivity
  rw [robin_root_error_scalar_eq hn hk hxOne]
  calc
    _ <= (1 / 20 : Real) * x^((1 / 2 : Real) * Inv.inv (k : Real) - n) *
        Inv.inv (Real.log x) *
        (((k * n : Nat) : Real) + (k : Real) * Inv.inv (Real.log x) +
          4 * (k : Real)^2 * Inv.inv (((2 * (k * n) - 1 : Nat) : Real) * (Real.log x)^2)) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= _ := by gcongr
theorem robin_root_error_two_normalized
    {k : Nat} (hk : 2 <= k) {x b : Real} (hx : 366 <= x)
    (hPower : x^((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 2) <= b) :
    Inv.inv (k : Real) * robinPsiWeightedErrorScalar (k * 2) (x^(Inv.inv (k : Real))) <=
      ((1 / 20 : Real) *
        (((k * 2 : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
          (((2 * (k * 2) - 1 : Nat) : Real) * 25)) * b) *
            (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hOddNat : 0 < 2 * (k * 2) - 1 := by omega
  have hOdd : (0 : Real) < ((2 * (k * 2) - 1 : Nat) : Real) := by exact_mod_cast hOddNat
  have hCoef : 0 <= (1 / 20 : Real) *
      (((k * 2 : Nat) : Real) + (k : Real) / 5 + 4 * (k : Real)^2 /
        (((2 * (k * 2) - 1 : Nat) : Real) * 25)) := by positivity
  have h := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne hCoef hPower
  have hExp : -(3 / 2 : Real) + ((1 / 2 : Real) * Inv.inv (k : Real) - 1 / 2) =
      (1 / 2 : Real) * Inv.inv (k : Real) - 2 := by ring
  rw [hExp] at h
  have hUpper := robin_root_error_upper_log_five (n := 2) (by omega) hk hx
  norm_num only [Nat.cast_ofNat] at hUpper
  nlinarith
theorem robin_second_weight_root_ratios {x : Real} (hx : 366 <= x) :
    And (x^(-(1 / 6 : Real)) <= 3 / 8)
      (And (x^(-(3 / 10 : Real)) <= 171 / 1000)
        (And (x^(-(1 / 4 : Real)) <= 229 / 1000)
          (And (x^(-(1 / 3 : Real)) <= 7 / 50)
            (x^(-(2 / 5 : Real)) <= 19 / 200)))) := by
  have hxPos : 0 < x := by linarith
  have hSix := robin_rpow_neg_div_le_of_pow (a := 1) (d := 6) (b := (3 / 8 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hTen : x^(-(3 / 10 : Real)) <= 171 / 1000 := by
    apply robin_rpow_neg_div_le_of_pow (a := 3) (d := 10) hxPos (by norm_num) (by omega)
    have hPow : (366 : Real)^3 <= x^3 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  have hFour := robin_rpow_neg_div_le_of_pow (a := 1) (d := 4) (b := (229 / 1000 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hThree := robin_rpow_neg_div_le_of_pow (a := 1) (d := 3) (b := (7 / 50 : Real))
    hxPos (by norm_num) (by omega) (by norm_num; linarith)
  have hFive : x^(-(2 / 5 : Real)) <= 19 / 200 := by
    apply robin_rpow_neg_div_le_of_pow (a := 2) (d := 5) hxPos (by norm_num) (by omega)
    have hPow : (366 : Real)^2 <= x^2 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  norm_num at hSix hFour hThree
  exact And.intro hSix (And.intro hTen (And.intro hFour (And.intro hThree hFive)))
theorem robinZeroKernel_fifth_two_upper {x : Real} (hx : 1 < x) :
    (robinZeroKernel 2 (1 / 5 : Complex) x).re <=
      (10 / 9 : Real) * x^(-(9 / 5 : Real)) * Inv.inv (Real.log x) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 / 5 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(9 / 5 : Real)) 2 hx
  norm_num at hF hNonneg
  linarith
theorem robinPrimePowerWeightedTail_two_upper
    (hRH : RiemannHypothesis) {x : Real} (hx : 366 <= x) :
    robinPrimePowerWeightedTail 2 x <=
      (213 / 100 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by positivity
  have hRatios := robin_second_weight_root_ratios hx
  have hHalf := (robinZeroKernel_half_two_bounds hxOne).2
  have hThird := robinZeroKernel_third_two_upper hxOne
  have hFifth := robinZeroKernel_fifth_two_upper hxOne
  have hThirdPower := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne
    (by norm_num : (0 : Real) <= 6 / 5) hRatios.1
  have hFifthPower := robin_scaled_rpow_log_le (r := -(3 / 2 : Real)) hxOne
    (by norm_num : (0 : Real) <= 10 / 9) hRatios.2.1
  norm_num at hThirdPower hFifthPower
  have hTwoError := robin_root_error_two_normalized (k := 2) (by omega) hx
    (b := (229 / 1000 : Real)) (by norm_num; exact hRatios.2.2.1)
  have hThreeError := robin_root_error_two_normalized (k := 3) (by omega) hx
    (b := (7 / 50 : Real)) (by norm_num; exact hRatios.2.2.2.1)
  have hFiveError := robin_root_error_two_normalized (k := 5) (by omega) hx
    (b := (19 / 200 : Real)) (by norm_num; exact hRatios.2.2.2.2)
  norm_num at hTwoError hThreeError hFiveError
  have hRoot := (robinPrimePowerWeightedTail_root_bounds hRH (n := 2) (by omega)
    (by linarith : 128 <= x)).2
  unfold robinRootPsiTailUpper at hRoot
  norm_num at hRoot
  linarith
theorem robinPsiWeightedErrorScalar_two_upper {x : Real} (hx : 366 <= x) :
    robinPsiWeightedErrorScalar 2 x <=
      (7 / 60 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hq : Inv.inv (Real.log x) <= (1 / 5 : Real) := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : Real) < 5) (robin_log_ge_five hx)
  have hqNonneg : 0 <= Inv.inv (Real.log x) := inv_nonneg.mpr hLogPos.le
  have hqSq : (Inv.inv (Real.log x))^2 <= (1 / 5 : Real)^2 := by gcongr
  have hPoly : 2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2 <=
      (7 / 3 : Real) := by nlinarith
  have hPolyNonneg : 0 <= 2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2 := by positivity
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by positivity
  have hEq : robinPsiWeightedErrorScalar 2 x =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) *
          (2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
    field_simp [hLogPos.ne']
  rw [hEq]
  calc
    _ <= (1 / 20 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) *
        (2 + Inv.inv (Real.log x) + (4 / 3 : Real) * (Inv.inv (Real.log x))^2) := by
      gcongr
      exact robin_zero_constant_le_one_twentieth
    _ <= (1 / 20 : Real) * (x^(-(3 / 2 : Real)) * Inv.inv (Real.log x)) * (7 / 3) := by gcongr
    _ = _ := by ring
theorem robin_second_theta_error_tail_lower
    (hRH : RiemannHypothesis) {x : Real} (hx : 366 <= x) :
    -(9 / 4 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
        Real.log (2 * Real.pi) * x^(-(2 : Real)) * Inv.inv (Real.log x) <=
      robinPsiWeightedErrorIntegral 2 x - robinPrimePowerWeightedTail 2 x := by
  have hK := robinPrimePowerWeightedTail_two_upper hRH hx
  have hS := robinPsiWeightedErrorScalar_two_upper hx
  have hJ := (robinPsiWeightedErrorIntegral_bounds_all hRH (n := 2) (by omega)
    (by linarith : 2 <= x)).1
  have hScale : 0 <= x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) := by
    have hxOne : 1 < x := by linarith
    exact mul_nonneg (Real.rpow_nonneg (by linarith : (0 : Real) <= x) _)
      (inv_nonneg.mpr (Real.log_pos hxOne).le)
  norm_num only [Nat.cast_ofNat] at hJ
  nlinarith
end
end Robin1984
end S_35

section S_36
open Finset MeasureTheory
namespace Chebyshev
section
noncomputable def primeLogCoeff (n : Nat) : Real :=
  if Nat.Prime n then Real.log (n : Real) else 0
theorem sum_primeLogCoeff_Icc_eq_theta (x : Real) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogCoeff n) = theta x := by
  rw [theta_eq_sum_Icc]
  simp [primeLogCoeff, Finset.sum_filter]
theorem primeLogCoeff_abel
    {f : Real → Real} {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt Real f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * primeLogCoeff k =
      f b * theta b - f a * theta a -
        ∫ t in Set.Ioc a b, deriv f t * theta t := by
  rw [sum_mul_eq_sub_sub_integral_mul primeLogCoeff ha hab hf_diff hf_int]
  rw [sum_primeLogCoeff_Icc_eq_theta b, sum_primeLogCoeff_Icc_eq_theta a]
  have hInt :
      ∫ t in Set.Ioc a b,
          deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k) =
        ∫ t in Set.Ioc a b, deriv f t * theta t := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t _ht
    change deriv f t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k) =
      deriv f t * theta t
    rw [sum_primeLogCoeff_Icc_eq_theta t]
  rw [hInt]
end
end Chebyshev
end S_36

section S_37
namespace Robin1984.FiniteSupport
open Finset
open MeasureTheory
section
noncomputable abbrev primeLogCoeff : Nat → Real := Chebyshev.primeLogCoeff
theorem sum_primeLogCoeff_Icc_eq_theta (x : Real) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogCoeff n) =
      Chebyshev.theta x :=
  Chebyshev.sum_primeLogCoeff_Icc_eq_theta x
theorem primeLogCoeff_abel
    {f : Real → Real} {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt Real f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * primeLogCoeff k =
      f b * Chebyshev.theta b - f a * Chebyshev.theta a -
        ∫ t in Set.Ioc a b, deriv f t * Chebyshev.theta t :=
  Chebyshev.primeLogCoeff_abel ha hab hf_diff hf_int
end
end Robin1984.FiniteSupport
end S_37

section S_38
open Finset MeasureTheory
namespace Chebyshev
section
noncomputable def primeSquareKernel (x : Real) : Real :=
  1 / (x ^ 2 * Real.log x)
noncomputable def primeSquareTailKernel (x : Real) : Real :=
  (2 * Real.log x + 1) / (x ^ 3 * Real.log x ^ 2)
theorem primeSquareKernel_mul_primeLogCoeff (n : Nat) :
    primeSquareKernel n * primeLogCoeff n =
      if Nat.Prime n then (n : Real)⁻¹ ^ 2 else 0 := by
  by_cases hp : Nat.Prime n
  · have hnpos : 0 < (n : Real) := by exact_mod_cast hp.pos
    have hn : (n : Real) ≠ 0 := ne_of_gt hnpos
    have hlog : Real.log (n : Real) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hp.one_lt))
    simp [primeSquareKernel, primeLogCoeff, hp, div_eq_mul_inv]
    field_simp [hn, hlog]
  · simp [primeSquareKernel, primeLogCoeff, hp]
theorem sum_primeSquareKernel_mul_primeLogCoeff (s : Finset Nat) :
    (∑ n ∈ s, primeSquareKernel n * primeLogCoeff n) =
      ∑ n ∈ s with Nat.Prime n, (n : Real)⁻¹ ^ 2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [primeSquareKernel_mul_primeLogCoeff n]
theorem differentiableAt_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    DifferentiableAt Real primeSquareKernel x := by
  have hden : x ^ 2 * Real.log x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) hlog
  have hdiff :
      DifferentiableAt Real (fun y : Real => y ^ 2 * Real.log y) x := by
    exact (differentiableAt_id.pow 2).mul (Real.differentiableAt_log hx)
  have hfun : primeSquareKernel =
      (fun y : Real => Inv.inv (y ^ 2 * Real.log y)) := by
    funext y
    unfold primeSquareKernel
    rw [one_div]
  rw [hfun]
  exact hdiff.inv hden
theorem deriv_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x =
      - (2 * Real.log x + 1) / (x ^ 3 * Real.log x ^ 2) := by
  have hden : x ^ 2 * Real.log x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) hlog
  have hdiff :
      DifferentiableAt Real (fun y : Real => y ^ 2 * Real.log y) x := by
    exact (differentiableAt_id.pow 2).mul (Real.differentiableAt_log hx)
  have hsq : HasDerivAt (fun y : Real => y ^ 2) (2 * x) x := by
    refine ((hasDerivAt_id' x).pow 2).congr_deriv ?_
    ring
  have hden_deriv :
      HasDerivAt (fun y : Real => y ^ 2 * Real.log y)
        (x * (2 * Real.log x + 1)) x := by
    refine (hsq.mul (Real.hasDerivAt_log hx)).congr_deriv ?_
    field_simp [hx]
  have hfun : primeSquareKernel =
      (fun y : Real => Inv.inv (y ^ 2 * Real.log y)) := by
    funext y
    unfold primeSquareKernel
    rw [one_div]
  rw [hfun]
  rw [deriv_fun_inv'' hdiff hden, hden_deriv.deriv]
  field_simp [hx, hlog]
theorem deriv_primeSquareKernel_eq_neg_tailKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x = -primeSquareTailKernel x := by
  rw [deriv_primeSquareKernel x hx hlog]
  simp [primeSquareTailKernel]
  ring
theorem continuousAt_primeSquareTailKernel {x : Real}
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    ContinuousAt primeSquareTailKernel x := by
  change ContinuousAt
    (fun y : Real =>
      (2 * Real.log y + 1) / (y ^ 3 * Real.log y ^ 2)) x
  have hden : x ^ 3 * Real.log x ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hlog)
  exact
    (((Real.continuousAt_log hx).const_mul 2).add continuousAt_const).div
      ((continuousAt_id.pow 3).mul ((Real.continuousAt_log hx).pow 2))
      hden
theorem continuousOn_primeSquareTailKernel {a b : Real} (ha : 1 < a) :
    ContinuousOn primeSquareTailKernel (Set.Icc a b) := by
  intro x hx
  have hx_gt_one : 1 < x := lt_of_lt_of_le ha hx.1
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
  exact (continuousAt_primeSquareTailKernel
    (ne_of_gt hx_pos)
    (ne_of_gt (Real.log_pos hx_gt_one))).continuousWithinAt
theorem integrableOn_deriv_primeSquareKernel_Icc {a b : Real} (ha : 1 < a) :
    IntegrableOn (deriv primeSquareKernel) (Set.Icc a b) := by
  have hK :
      IntegrableOn (fun t : Real => -primeSquareTailKernel t)
        (Set.Icc a b) :=
    (continuousOn_primeSquareTailKernel (a := a) (b := b) ha).neg.integrableOn_Icc
  refine hK.congr_fun ?_ measurableSet_Icc
  intro x hx
  have hx_gt_one : 1 < x := lt_of_lt_of_le ha hx.1
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
  rw [deriv_primeSquareKernel_eq_neg_tailKernel x
    (ne_of_gt hx_pos) (ne_of_gt (Real.log_pos hx_gt_one))]
theorem primeSquareKernel_abel
    {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hk_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt Real primeSquareKernel t)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t := by
  rw [← sum_primeSquareKernel_mul_primeLogCoeff
    (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)]
  exact primeLogCoeff_abel ha hab hk_diff hk_int
theorem primeSquareKernel_abel_gt_one
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t := by
  refine primeSquareKernel_abel (le_trans zero_le_one ha.le) hab ?_ hk_int
  intro t ht
  have ht_gt_one : 1 < t := lt_of_lt_of_le ha ht.1
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
  exact differentiableAt_primeSquareKernel t
    (ne_of_gt ht_pos)
    (ne_of_gt (Real.log_pos ht_gt_one))
theorem primeSquareKernel_abel_tailKernel_form
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a +
          ∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t := by
  have hAbel := primeSquareKernel_abel_gt_one ha hab hk_int
  have hDerivInt :
      (∫ t in Set.Ioc a b, deriv primeSquareKernel t * theta t) =
        -∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t := by
    rw [← integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht_gt_one : 1 < t := lt_trans ha ht.1
    have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
    change deriv primeSquareKernel t * theta t =
      -(primeSquareTailKernel t * theta t)
    rw [deriv_primeSquareKernel_eq_neg_tailKernel t
      (ne_of_gt ht_pos) (ne_of_gt (Real.log_pos ht_gt_one))]
    ring
  rw [hDerivInt] at hAbel
  linarith
theorem primeSquareKernel_abel_tailKernel_form_finite
    {a b : Real} (ha : 1 < a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * theta b -
        primeSquareKernel a * theta a +
          ∫ t in Set.Ioc a b, primeSquareTailKernel t * theta t :=
  primeSquareKernel_abel_tailKernel_form
    ha hab (integrableOn_deriv_primeSquareKernel_Icc (a := a) (b := b) ha)
end
end Chebyshev
end S_38

section S_39
namespace Robin1984.FiniteSupport
open Finset
open MeasureTheory
section
noncomputable abbrev primeSquareKernel : Real → Real :=
  Chebyshev.primeSquareKernel
noncomputable abbrev primeSquareTailKernel : Real → Real :=
  Chebyshev.primeSquareTailKernel
theorem primeSquareKernel_mul_primeLogCoeff (n : Nat) :
    primeSquareKernel n * primeLogCoeff n =
      if Nat.Prime n then (n : Real)⁻¹ ^ 2 else 0 :=
  Chebyshev.primeSquareKernel_mul_primeLogCoeff n
theorem sum_primeSquareKernel_mul_primeLogCoeff
    (s : Finset Nat) :
    (∑ n ∈ s, primeSquareKernel n * primeLogCoeff n) =
      ∑ n ∈ s with Nat.Prime n, (n : Real)⁻¹ ^ 2 :=
  Chebyshev.sum_primeSquareKernel_mul_primeLogCoeff s
theorem differentiableAt_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    DifferentiableAt Real primeSquareKernel x :=
  Chebyshev.differentiableAt_primeSquareKernel x hx hlog
theorem deriv_primeSquareKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x =
      -(2 * Real.log x + 1) / (x ^ 3 * Real.log x ^ 2) :=
  Chebyshev.deriv_primeSquareKernel x hx hlog
theorem deriv_primeSquareKernel_eq_neg_tailKernel (x : Real)
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv primeSquareKernel x = -primeSquareTailKernel x :=
  Chebyshev.deriv_primeSquareKernel_eq_neg_tailKernel x hx hlog
theorem continuousAt_primeSquareTailKernel {x : Real}
    (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    ContinuousAt primeSquareTailKernel x :=
  Chebyshev.continuousAt_primeSquareTailKernel hx hlog
theorem continuousOn_primeSquareTailKernel
    {a b : Real} (ha : 1 < a) :
    ContinuousOn primeSquareTailKernel (Set.Icc a b) :=
  Chebyshev.continuousOn_primeSquareTailKernel ha
theorem integrableOn_deriv_primeSquareKernel_Icc
    {a b : Real} (ha : 1 < a) :
    IntegrableOn (deriv primeSquareKernel) (Set.Icc a b) :=
  Chebyshev.integrableOn_deriv_primeSquareKernel_Icc ha
theorem primeSquareKernel_abel
    {a b : Real}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hk_diff :
      ∀ t ∈ Set.Icc a b, DifferentiableAt Real primeSquareKernel t)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * Chebyshev.theta b -
        primeSquareKernel a * Chebyshev.theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * Chebyshev.theta t :=
  Chebyshev.primeSquareKernel_abel ha hab hk_diff hk_int
theorem primeSquareKernel_abel_gt_one
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * Chebyshev.theta b -
        primeSquareKernel a * Chebyshev.theta a -
          ∫ t in Set.Ioc a b, deriv primeSquareKernel t * Chebyshev.theta t :=
  Chebyshev.primeSquareKernel_abel_gt_one ha hab hk_int
theorem primeSquareKernel_abel_tailKernel_form
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b)
    (hk_int : IntegrableOn (deriv primeSquareKernel) (Set.Icc a b)) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * Chebyshev.theta b -
        primeSquareKernel a * Chebyshev.theta a +
          ∫ t in Set.Ioc a b,
            primeSquareTailKernel t * Chebyshev.theta t :=
  Chebyshev.primeSquareKernel_abel_tailKernel_form ha hab hk_int
theorem primeSquareKernel_abel_tailKernel_form_finite
    {a b : Real}
    (ha : 1 < a) (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime k, (k : Real)⁻¹ ^ 2) =
      primeSquareKernel b * Chebyshev.theta b -
        primeSquareKernel a * Chebyshev.theta a +
          ∫ t in Set.Ioc a b,
            primeSquareTailKernel t * Chebyshev.theta t :=
  Chebyshev.primeSquareKernel_abel_tailKernel_form_finite ha hab
end
end Robin1984.FiniteSupport
end S_39

section S_40
namespace Robin1984
section
open MeasureTheory Set
def robinThetaWeightedTailTwo (x : Real) : Real :=
  integral (volume.restrict (Ioi x)) (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t)
theorem integrableOn_robinThetaWeightedTailTwo {x : Real} (hx : 1 < x) :
    IntegrableOn (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t) (Ioi x) := by
  have hMain : IntegrableOn (fun t : Real => t * robinRealWeight 2 t) (Ioi x) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_robinRealWeight (n := 2) (r := 1) hx (by norm_num)
  have hJ := integrableOn_robinPsiWeightedError (n := 2) (by omega) hx
  have hK := integrableOn_robinPrimePowerWeightedTail (n := 2) (by omega) hx
  apply ((hJ.add hMain).sub hK).congr_fun _ measurableSet_Ioi
  intro t _
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring
theorem robinThetaWeightedTailTwo_eq_main_add_errors {x : Real} (hx : 1 < x) :
    robinThetaWeightedTailTwo x = (robinZeroKernel 2 (1 : Complex) x).re +
      robinPsiWeightedErrorIntegral 2 x - robinPrimePowerWeightedTail 2 x := by
  have hMain : IntegrableOn (fun t : Real => t * robinRealWeight 2 t) (Ioi x) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_robinRealWeight (n := 2) (r := 1) hx (by norm_num)
  have hMainEq : integral (volume.restrict (Ioi x)) (fun t : Real => t * robinRealWeight 2 t) =
      (robinZeroKernel 2 (1 : Complex) x).re := by
    simpa only [Real.rpow_one, Complex.ofReal_one] using integral_rpow_mul_robinRealWeight 2 1 hx
  have hJ := integrableOn_robinPsiWeightedError (n := 2) (by omega) hx
  have hK := integrableOn_robinPrimePowerWeightedTail (n := 2) (by omega) hx
  have hEq : robinThetaWeightedTailTwo x =
      integral (volume.restrict (Ioi x)) (fun t : Real =>
        (t * robinRealWeight 2 t + (Chebyshev.psi t - t) * robinRealWeight 2 t) -
          (Chebyshev.psi t - Chebyshev.theta t) * robinRealWeight 2 t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    ring
  have hPlus : IntegrableOn (fun t : Real =>
      t * robinRealWeight 2 t + (Chebyshev.psi t - t) * robinRealWeight 2 t) (Ioi x) := hMain.add hJ
  rw [hEq, integral_sub hPlus hK, integral_add hMain hJ, hMainEq]
  rfl
theorem robinZeroKernel_one_two_bounds {x : Real} (hx : 1 < x) :
    And (2 * x^(-(1 : Real)) * Inv.inv (Real.log x) -
        x^(-(1 : Real)) * Inv.inv ((Real.log x)^2) <=
          (robinZeroKernel 2 (1 : Complex) x).re)
      ((robinZeroKernel 2 (1 : Complex) x).re <=
        2 * x^(-(1 : Real)) * Inv.inv (Real.log x)) := by
  have hF := robinZeroKernel_ofReal_eq_main_add_signed_tail 2
    (r := (1 : Real)) (by norm_num) hx
  have hNonneg := robinCpowLogTail_ofReal_re_nonneg (-(1 : Real)) 2 hx
  have hBound := robinCpowLogTail_ofReal_re_le (a := -(1 : Real)) (by norm_num) 2 hx
  norm_num at hF hNonneg hBound
  constructor <;> linarith
theorem robinPrimePowerWeightedTail_nonneg
    {n : Nat} {x : Real} (hx : 1 <= x) :
    0 <= robinPrimePowerWeightedTail n x := by
  unfold robinPrimePowerWeightedTail
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))
    (robinRealWeight_nonneg (n := n) (lt_of_le_of_lt hx ht))
theorem robinThetaWeightedTailTwo_upper
    (hRH : RiemannHypothesis) {x : Real} (hx : 2 <= x) :
    robinThetaWeightedTailTwo x <=
      2 * x^(-(1 : Real)) * Inv.inv (Real.log x) +
        robinPsiWeightedErrorScalar 2 x := by
  have hxOne : 1 < x := by linarith
  have hIdentity := robinThetaWeightedTailTwo_eq_main_add_errors hxOne
  have hZero := (robinZeroKernel_one_two_bounds hxOne).2
  have hPsi :=
    (robinPsiWeightedErrorIntegral_bounds_all hRH
      (n := 2) (by omega) hx).2
  have hPrime := robinPrimePowerWeightedTail_nonneg
    (n := 2) (by linarith : (1 : Real) <= x)
  rw [hIdentity]
  linarith
theorem robinThetaWeightedTailTwo_lower
    (hRH : RiemannHypothesis) {x : Real} (hx : 366 <= x) :
    2 * x^(-(1 : Real)) * Inv.inv (Real.log x) -
      x^(-(1 : Real)) * Inv.inv ((Real.log x)^2) -
      (9 / 4 : Real) * x^(-(3 / 2 : Real)) * Inv.inv (Real.log x) -
      Real.log (2 * Real.pi) * x^(-(2 : Real)) * Inv.inv (Real.log x) <=
        robinThetaWeightedTailTwo x := by
  have hxOne : 1 < x := by linarith
  have hMain := (robinZeroKernel_one_two_bounds hxOne).1
  have hErrors := robin_second_theta_error_tail_lower hRH hx
  rw [robinThetaWeightedTailTwo_eq_main_add_errors hxOne]
  linarith
theorem robinRealWeight_two_eq_primeSquareTailKernel {t : Real} (ht : 1 < t) :
    robinRealWeight 2 t = Robin1984.FiniteSupport.primeSquareTailKernel t := by
  have htPos : 0 < t := by linarith
  unfold robinRealWeight Robin1984.FiniteSupport.primeSquareTailKernel
    Chebyshev.primeSquareTailKernel
  norm_num [Real.rpow_neg htPos.le]
  field_simp
theorem robin_complete_prime_square_block_eq
    {s b : Real} (hs : 1 < s) (hsb : s <= b) :
    Chebyshev.theta s / (s^2 * Real.log s) +
        Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
          (fun p => (Inv.inv (p : Real))^2) =
      Chebyshev.theta b / (b^2 * Real.log b) +
        robinThetaWeightedTailTwo s - robinThetaWeightedTailTwo b := by
  have hAbel := Robin1984.FiniteSupport.primeSquareKernel_abel_tailKernel_form_finite hs hsb
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_robinThetaWeightedTailTwo hs) hsb
  rw [intervalIntegral.integral_of_le hsb] at hSplit
  have hKernel : integral (volume.restrict (Ioc s b)) (fun t : Real =>
        Robin1984.FiniteSupport.primeSquareTailKernel t * Chebyshev.theta t) =
      integral (volume.restrict (Ioc s b)) (fun t : Real => Chebyshev.theta t * robinRealWeight 2 t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [robinRealWeight_two_eq_primeSquareTailKernel (lt_trans hs ht.1)]
    exact mul_comm _ _
  rw [hKernel] at hAbel
  unfold Robin1984.FiniteSupport.primeSquareKernel
    Chebyshev.primeSquareKernel at hAbel
  change robinThetaWeightedTailTwo s - robinThetaWeightedTailTwo b = _ at hSplit
  rw [<- hSplit] at hAbel
  rw [hAbel]
  ring
theorem robin_complete_prime_square_block_lower
    (hRH : RiemannHypothesis) {s b : Real} (hs : 366 <= s) (hsb : s <= b) :
    2 * s^(-(1 : Real)) * Inv.inv (Real.log s) -
      s^(-(1 : Real)) * Inv.inv ((Real.log s)^2) -
      (9 / 4 : Real) * s^(-(3 / 2 : Real)) * Inv.inv (Real.log s) -
      Real.log (2 * Real.pi) * s^(-(2 : Real)) * Inv.inv (Real.log s) -
      2 * b^(-(1 : Real)) * Inv.inv (Real.log b) -
      robinPsiWeightedErrorScalar 2 b <=
        Chebyshev.theta s / (s^2 * Real.log s) +
          Finset.sum ((Finset.Ioc (Nat.floor s) (Nat.floor b)).filter Nat.Prime)
            (fun p => (Inv.inv (p : Real))^2) := by
  have hsOne : 1 < s := by linarith
  have hbOne : 1 < b := lt_of_lt_of_le hsOne hsb
  have hbLog := Real.log_pos hbOne
  have hBoundary : 0 <= Chebyshev.theta b / (b^2 * Real.log b) := by
    exact div_nonneg (Chebyshev.theta_nonneg b) (by positivity)
  have hLower := robinThetaWeightedTailTwo_lower hRH hs
  have hUpper := robinThetaWeightedTailTwo_upper hRH (by linarith : 2 <= b)
  rw [robin_complete_prime_square_block_eq hsOne hsb]
  linarith
end
end Robin1984
end S_40

section S_41
namespace Robin1984
section
theorem robin_large_log_ratios {H : Real} (hH : 74500 <= H) :
    And ((16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2))
      (And (Real.log H / (Real.log H + Real.log 2) <= 1)
        (And (Inv.inv (Real.log H + Real.log 2) <= (17 / 202 : Real))
          (Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real)))) := by
  have hL := (robin_large_height_log_and_powers hH).1
  have hTwoLower : (69 / 100 : Real) <= Real.log 2 := by linarith [robin_log_two_lower]
  have hTwoUpper : Real.log 2 <= (7 / 10 : Real) := by linarith [robin_log_two_upper]
  have hPlus : 0 < Real.log H + Real.log 2 := by linarith
  have hMinus : 0 < Real.log H - Real.log 2 := by linarith
  have hUeq : (Real.log H / (Real.log H + Real.log 2)) *
      (Real.log H + Real.log 2) = Real.log H := by field_simp
  have hWeq : (Real.log H / (Real.log H - Real.log 2)) *
      (Real.log H - Real.log 2) = Real.log H := by field_simp
  have hUlo : (16 / 17 : Real) <= Real.log H / (Real.log H + Real.log 2) := by
    nlinarith
  have hUhi : Real.log H / (Real.log H + Real.log 2) <= 1 := by
    apply (div_le_one hPlus).mpr
    linarith
  have hV := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 202 / 17)
    (show (202 / 17 : Real) <= Real.log H + Real.log 2 by linarith)
  norm_num only [one_div, inv_div, inv_inv] at hV
  have hW : Real.log H / (Real.log H - Real.log 2) <= (107 / 100 : Real) := by
    nlinarith
  exact And.intro hUlo (And.intro hUhi (And.intro hV hW))
theorem robin_prime_cost_products {H : Real} (hH : 74500 <= H) :
    And
      (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
        (573 / 10000 : Real))
      (And
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2)) <=
          (7 / 2000 : Real))
        (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H - Real.log 2)) <=
          (197 / 50000 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hRatios := robin_large_log_ratios hH
  have hQuarterAtCutoff :
      (74500 : Real)^(-(1 / 4 : Real)) <= (303 / 5000 : Real) := by
    have h := robin_rpow_neg_div_le_of_pow
      (x := (74500 : Real)) (a := 1) (d := 4) (b := (303 / 5000 : Real))
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h
    exact h
  have hQuarterMono := robin_log_mul_rpow_neg_le
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 4 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hQuarterNumerator : Real.log H * H^(-(1 / 4 : Real)) <=
      (1123 / 100 : Real) * (303 / 5000 : Real) := by
    have hAtCutoff : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 4 : Real)) <=
        (1123 / 100 : Real) * (303 / 5000 : Real) := by
      exact mul_le_mul robin_log_74500_bounds.2 hQuarterAtCutoff
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact hQuarterMono.trans hAtCutoff
  have hHalfMono := robin_log_mul_rpow_neg_le
    (b := (74500 : Real)) (by norm_num) hH
    (r := (1 / 2 : Real)) (by norm_num)
    (by nlinarith [robin_log_74500_bounds.1])
  have hHalfNumerator : Real.log H * H^(-(1 / 2 : Real)) <=
      (1123 / 100 : Real) * (1 / 272 : Real) := by
    have hAtCutoff : Real.log (74500 : Real) * (74500 : Real)^(-(1 / 2 : Real)) <=
        (1123 / 100 : Real) * (1 / 272 : Real) := by
      exact mul_le_mul robin_log_74500_bounds.2
        ((robin_large_height_log_and_powers (show (74500 : Real) <= 74500 by norm_num)).2.2)
        (Real.rpow_nonneg (by norm_num : (0 : Real) <= 74500) _)
        (by norm_num : (0 : Real) <= 1123 / 100)
    exact hHalfMono.trans hAtCutoff
  have hPlus : 0 < Real.log H + Real.log 2 := by
    nlinarith [(robin_large_height_log_and_powers hH).1, robin_log_two_lower]
  have hMinus : 0 < Real.log H - Real.log 2 := by
    nlinarith [(robin_large_height_log_and_powers hH).1, robin_log_two_upper]
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    exact div_nonneg (Real.log_nonneg (by linarith)) hMinus.le
  have hQuarterEq : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 4 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have hHalfEq : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) =
      (Real.log H * H^(-(1 / 2 : Real))) * Inv.inv (Real.log H + Real.log 2) := by
    field_simp
  have hQuarter : H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (573 / 10000 : Real) := by
    rw [hQuarterEq]
    calc
      _ <= ((1123 / 100 : Real) * (303 / 5000 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul hQuarterNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le)
          (by positivity)
      _ <= _ := by norm_num
  have hHalf : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <= (7 / 2000 : Real) := by
    rw [hHalfEq]
    calc
      _ <= ((1123 / 100 : Real) * (1 / 272 : Real)) * (17 / 202 : Real) := by
        exact mul_le_mul hHalfNumerator hRatios.2.2.1 (inv_nonneg.mpr hPlus.le)
          (by positivity)
      _ <= _ := by norm_num
  have hFar : H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <= (197 / 50000 : Real) := by
    calc
      _ <= (1 / 272 : Real) * (107 / 100 : Real) := by
        exact mul_le_mul (robin_large_height_log_and_powers hH).2.2 hRatios.2.2.2
          hW (by norm_num)
      _ <= _ := by norm_num
  exact And.intro hQuarter (And.intro hHalf hFar)
def robinPrimeCostNormalized (H : Real) : Real :=
  2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
      (1 - Inv.inv (Real.log H + Real.log 2)) -
    (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) -
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (2 * Real.sqrt 2) * H^(-(1 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) *
      (2 + Inv.inv (Real.log H - Real.log 2) +
        (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2)
theorem robinPrimeCostNormalized_ge
    {H : Real} (hH : 74500 <= H) :
    (113 / 50 : Real) <= robinPrimeCostNormalized H := by
  have hHPos : 0 < H := by linarith
  have hData := robin_large_height_log_and_powers hH
  have hRatios := robin_large_log_ratios hH
  have hProducts := robin_prime_cost_products hH
  have hLogTwoPos : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogHPos : 0 < Real.log H := by linarith [hData.1]
  have hU : 0 <= Real.log H / (Real.log H + Real.log 2) := by positivity
  have hW : 0 <= Real.log H / (Real.log H - Real.log 2) := by
    have hMinus : 0 < Real.log H - Real.log 2 := by linarith [hData.1, robin_log_two_upper]
    positivity
  have hV : 0 <= 1 - Inv.inv (Real.log H + Real.log 2) := by linarith [hRatios.2.2.1]
  have hMain : 2 * (7071 / 5000 : Real) * (16 / 17 : Real) *
      (1 - (17 / 202 : Real)) <=
      2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
        (1 - Inv.inv (Real.log H + Real.log 2)) := by
    have hOne := mul_le_mul_of_nonneg_left robin_sqrt_two_lower (by norm_num : (0 : Real) <= 2)
    have hTwo := mul_le_mul hOne hRatios.1 (by norm_num : (0 : Real) <= 16 / 17)
      (by positivity : (0 : Real) <= 2 * Real.sqrt 2)
    exact mul_le_mul hTwo (sub_le_sub_left hRatios.2.2.1 1)
      (by norm_num : (0 : Real) <= 1 - 17 / 202) (by positivity)
  have hRoot : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) * H^(-(1 / 4 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (9 / 4 : Real) * (119 / 100 : Real) * (573 / 10000 : Real) := by
    calc
      _ = (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) *
          (H^(-(1 / 4 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        have hCoeff : (9 / 4 : Real) * (2 : Real)^(1 / 4 : Real) <=
            (9 / 4 : Real) * (119 / 100 : Real) :=
          mul_le_mul_of_nonneg_left robin_fourth_root_two_upper (by norm_num)
        exact mul_le_mul hCoeff hProducts.1
          (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU)
          (by positivity)
  have hPi : Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H + Real.log 2)) <=
        (46 / 25 : Real) * (7 / 2000 : Real) := by
    calc
      _ = Real.log (2 * Real.pi) *
          (H^(-(1 / 2 : Real)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ <= _ := by
        exact mul_le_mul robin_log_two_pi_upper hProducts.2.1
          (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU)
          (by norm_num)
  have hFar : 4 * H^(-(1 / 2 : Real)) *
      (Real.log H / (Real.log H - Real.log 2)) <=
        4 * (197 / 50000 : Real) := by nlinarith [hProducts.2.2]
  have hSqrtUpper : Real.sqrt 2 <= (3 / 2 : Real) := by
    have hSquare := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hNonneg := Real.sqrt_nonneg (2 : Real)
    nlinarith
  have hInvH : H^(-(1 : Real)) <= (1 / 74500 : Real) := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 74500) hH
  have hQMinus : Inv.inv (Real.log H - Real.log 2) <= (2 / 21 : Real) := by
    have hDen : (21 / 2 : Real) <= Real.log H - Real.log 2 := by
      nlinarith [hData.1, robin_log_two_upper]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 21 / 2) hDen
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQMinusNonneg : 0 <= Inv.inv (Real.log H - Real.log 2) := by
    exact inv_nonneg.mpr (by nlinarith [hData.1, robin_log_two_upper])
  have hQMinusSq : (Inv.inv (Real.log H - Real.log 2))^2 <= (2 / 21 : Real)^2 := by
    nlinarith [mul_self_le_mul_self hQMinusNonneg hQMinus]
  have hTailPoly : 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 <= (211 / 100 : Real) := by
    nlinarith
  have hTailPolyNonneg : 0 <= 2 + Inv.inv (Real.log H - Real.log 2) +
      (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2 := by positivity
  have hInvHNonneg : 0 <= H^(-(1 : Real)) :=
    Real.rpow_nonneg hHPos.le (-(1 : Real))
  have hTail :
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
          (1 / 10000 : Real) := by
    have hFirst := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 <= 2 * Real.sqrt 2)
        hInvHNonneg) hW) hTailPolyNonneg)
    have hSqrtFactor : (1 / 20 : Real) * (2 * Real.sqrt 2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSqrtUpper (by norm_num)) (by norm_num)
    have hWithH : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) := by
      exact mul_le_mul hSqrtFactor hInvH hInvHNonneg (by positivity)
    have hWithW : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) := by
      exact mul_le_mul hWithH hRatios.2.2.2 hW (by positivity)
    have hWithPoly : (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
        (Real.log H / (Real.log H - Real.log 2)) *
        (2 + Inv.inv (Real.log H - Real.log 2) +
          (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) <=
        (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
      exact mul_le_mul hWithW hTailPoly hTailPolyNonneg (by positivity)
    calc
      _ <= (1 / 20 : Real) * (2 * Real.sqrt 2) * H^(-(1 : Real)) *
          (Real.log H / (Real.log H - Real.log 2)) *
          (2 + Inv.inv (Real.log H - Real.log 2) +
            (4 / 3 : Real) * (Inv.inv (Real.log H - Real.log 2))^2) := by
        simpa only [mul_assoc] using hFirst
      _ <= (1 / 20 : Real) * (2 * (3 / 2 : Real)) * (1 / 74500 : Real) *
          (107 / 100 : Real) * (211 / 100 : Real) := by
        exact hWithPoly
      _ <= _ := by norm_num
  unfold robinPrimeCostNormalized
  nlinarith
theorem robin_prime_cost_root_geometry {H : Real} (hH : 74500 <= H) :
    And (366 <= Real.sqrt (2 * H))
      (And (Real.sqrt (2 * H) <= H / 2)
        (H * Real.log H <=
          (Real.sqrt (2 * H))^2 * Real.log (Real.sqrt (2 * H)))) := by
  have hHPos : 0 < H := by linarith
  have hSq := Real.sq_sqrt (show 0 <= 2 * H by linarith)
  have hNonneg := Real.sqrt_nonneg (2 * H)
  have hRoot : 366 <= Real.sqrt (2 * H) := by nlinarith
  have hHalf : Real.sqrt (2 * H) <= H / 2 := by
    nlinarith [mul_nonneg hHPos.le (show 0 <= H - 8 by linarith)]
  have hLog : Real.log (Real.sqrt (2 * H)) =
      (1 / 2 : Real) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hHPos.ne']
    ring
  have hDen : H * Real.log H <=
      (Real.sqrt (2 * H))^2 * Real.log (Real.sqrt (2 * H)) := by
    rw [hSq, hLog]
    nlinarith [mul_nonneg hHPos.le
      (Real.log_nonneg (by norm_num : (1 : Real) <= 2))]
  exact And.intro hRoot (And.intro hHalf hDen)
theorem robin_prime_cost_block_normalized {H : Real} (hH : 74500 <= H) :
    (let s := Real.sqrt (2 * H)
     let b := H / 2
     2 * s^(-(1 : Real)) * Inv.inv (Real.log s) -
       s^(-(1 : Real)) * Inv.inv ((Real.log s)^2) -
       (9 / 4 : Real) * s^(-(3 / 2 : Real)) * Inv.inv (Real.log s) -
       Real.log (2 * Real.pi) * s^(-(2 : Real)) * Inv.inv (Real.log s) -
       2 * b^(-(1 : Real)) * Inv.inv (Real.log b) -
       robinPsiWeightedErrorScalar 2 b) =
      (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
        robinPrimeCostNormalized H := by
  have hHPos : 0 < H := by linarith
  have hLogHPos : 0 < Real.log H := Real.log_pos (by linarith)
  have hPlus : Not (Real.log H + Real.log 2 = 0) := by positivity
  have hMinus : Not (Real.log H - Real.log 2 = 0) := by
    have hL := (robin_large_height_log_and_powers hH).1
    have hU := robin_log_two_upper
    linarith
  have hRootPow (r : Real) : (Real.sqrt (2 * H))^r =
      (2 : Real)^(r / 2) * H^(r / 2) := by
    rw [Real.sqrt_eq_rpow, <- Real.rpow_mul (show 0 <= 2 * H by linarith),
      show (1 / 2 : Real) * r = r / 2 by ring,
      Real.mul_rpow (by norm_num) hHPos.le]
  have hHalfTwo : (2 : Real)^(-(1 / 2 : Real)) = Real.sqrt 2 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : Real) <= 2), <- Real.sqrt_eq_rpow]
    have hSq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have hQuarterTwo : (2 : Real)^(-(3 / 4 : Real)) =
      (2 : Real)^(1 / 4 : Real) / 2 := by
    have h := Real.rpow_add (by norm_num : (0 : Real) < 2)
      (1 / 4 : Real) (-1 : Real)
    norm_num at h
    linarith
  have hThreeQuarter : H^(-(3 / 4 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hFull : H^(-(1 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hThreeFull : H^(-(3 / 2 : Real)) =
      H^(-(1 / 2 : Real)) * H^(-(1 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hOne : (Real.sqrt (2 * H))^(-(1 : Real)) =
      (Real.sqrt 2 / 2) * H^(-(1 / 2 : Real)) := by
    have h := hRootPow (-1)
    rw [show (-1 : Real) / 2 = -(1 / 2 : Real) by norm_num, hHalfTwo] at h
    exact h
  have hThree : (Real.sqrt (2 * H))^(-(3 / 2 : Real)) =
      ((2 : Real)^(1 / 4 : Real) / 2) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 4 : Real))) := by
    have h := hRootPow (-(3 / 2 : Real))
    rw [show (-(3 / 2 : Real)) / 2 = -(3 / 4 : Real) by norm_num,
      hQuarterTwo, hThreeQuarter] at h
    exact h
  have hTwo : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) * H^(-(1 : Real)) := by
    have h := hRootPow (-2)
    norm_num at h
    norm_num
    exact h
  have hB : (H / 2)^(-(1 : Real)) = 2 * H^(-(1 : Real)) := by
    rw [Real.div_rpow hHPos.le (by norm_num)]
    norm_num
    ring
  have hTwoScaled : (Real.sqrt (2 * H))^(-(2 : Real)) =
      (1 / 2 : Real) *
        (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [hTwo, hFull]
  have hBScaled : (H / 2)^(-(1 : Real)) =
      2 * (H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real))) := by
    rw [hB, hFull]
  have hTwoThree : (2 : Real)^(-(3 / 2 : Real)) = Real.sqrt 2 / 4 := by
    rw [show (-(3 / 2 : Real)) = -(1 / 2 : Real) + (-1 : Real) by ring,
      Real.rpow_add (by norm_num : (0 : Real) < 2), hHalfTwo]
    norm_num
    ring
  have hBThree : (H / 2)^(-(3 / 2 : Real)) =
      (2 * Real.sqrt 2) * (H^(-(1 / 2 : Real)) * H^(-(1 : Real))) := by
    rw [Real.div_rpow hHPos.le (by norm_num), hTwoThree, hThreeFull]
    have hSq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : Real) < 2)
    field_simp
    nlinarith
  have hLogS : Real.log (Real.sqrt (2 * H)) =
      (1 / 2 : Real) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hHPos.ne']
    ring
  have hLogB : Real.log (H / 2) = Real.log H - Real.log 2 :=
    Real.log_div hHPos.ne' (by norm_num)
  have hScalar : robinPsiWeightedErrorScalar 2 (H / 2) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((H / 2)^(-(3 / 2 : Real)) * Inv.inv (Real.log (H / 2)) *
          (2 + Inv.inv (Real.log (H / 2)) +
            4 * Inv.inv (3 * (Real.log (H / 2))^2))) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
  dsimp only
  rw [hScalar, hOne, hThree, hTwoScaled, hBScaled, hBThree, hLogS, hLogB]
  unfold robinPrimeCostNormalized
  field_simp [hLogHPos.ne', hPlus, hMinus]
  ring
theorem robin_minimum_prime_cost_ge_large_scalar
    (hRH : RiemannHypothesis) {H : Real} (hH : 74500 <= H) :
    (113 / 50 : Real) *
        (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) <=
      Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
        (fun p => min (Real.log p / (H * Real.log H))
          ((Inv.inv (p : Real))^2)) := by
  have hGeometry := robin_prime_cost_root_geometry hH
  have hHOne : 1 < H := by linarith
  have hSOne : 1 < Real.sqrt (2 * H) := by linarith [hGeometry.1]
  have hBlock := robin_complete_prime_square_block_lower
    hRH hGeometry.1 hGeometry.2.1
  have hMin := robin_minimum_prime_cost_ge_block
    hHOne hSOne hGeometry.2.1 hGeometry.2.2
  have hNorm := robin_prime_cost_block_normalized hH
  dsimp only at hNorm
  rw [hNorm] at hBlock
  have hLogPos := Real.log_pos hHOne
  have hScale : 0 <= H^(-(1 / 2 : Real)) * Inv.inv (Real.log H) := by
    positivity
  have h := (mul_le_mul_of_nonneg_left
    (robinPrimeCostNormalized_ge hH) hScale).trans (hBlock.trans hMin)
  linarith
end
end Robin1984
end S_41

section S_42
namespace Robin1984.Core
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
noncomputable def NativeRobinInequality (n : Nat) : Prop :=
  (sigmaOneNat n : Real) <
    Real.exp Real.eulerMascheroniConstant * (n : Real) *
      Real.log (Real.log (n : Real))
noncomputable def NativeRobinInequalityAll : Prop :=
  forall n : Nat, 5040 < n -> NativeRobinInequality n
end Robin1984.Core
namespace Robin1984
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
end Robin1984
end S_42

section S_43
namespace Robin1984
noncomputable def abundancy (n : Nat) : Real :=
  (Core.sigmaOneNat n : Real) / (n : Real)
noncomputable def robinBoundRatio (n : Nat) : Real :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))
noncomputable def robinFrontierCutoff (n : Nat) : Real :=
  (Real.log (n : Real) * Real.log (Real.log (n : Real)))⁻¹
theorem robinBoundRatio_pos_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    0 < robinBoundRatio n := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  positivity
theorem log_robinBoundRatio_eq_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    Real.log (robinBoundRatio n) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Real.log (n : Real))) := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hloglogPos), Real.log_exp]
theorem robinFrontierCutoff_pos_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    0 < robinFrontierCutoff n := by
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogPos : 0 < Real.log (n : Real) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  unfold robinFrontierCutoff
  exact inv_pos.mpr (mul_pos hlogPos hloglogPos)
theorem nativeRobinInequality_iff_abundancy_lt_bound
    {n : Nat} (hn : 0 < n) :
    Core.NativeRobinInequality n <-> abundancy n < robinBoundRatio n := by
  unfold Core.NativeRobinInequality abundancy robinBoundRatio
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  constructor
  . intro h
    have hdiv := div_lt_div_of_pos_right h hnReal
    have hright :
        (Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real))) / (n : Real) =
          Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real)) := by
      field_simp [hnReal.ne']
    simpa [abundancy, robinBoundRatio, hright] using hdiv
  . intro h
    have hmul := mul_lt_mul_of_pos_right h hnReal
    have hleft :
        ((Core.sigmaOneNat n : Real) / (n : Real)) * (n : Real) =
          (Core.sigmaOneNat n : Real) := by
      field_simp [hnReal.ne']
    have hright :
        (Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real))) * (n : Real) =
          Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real)) := by
      ring
    simpa [abundancy, robinBoundRatio, hleft, hright] using hmul
theorem robinFrontierCutoff_antitone_above_cutoff
    {n m : Nat} (hnCut : 5040 < n) (hnm : n <= m) :
    robinFrontierCutoff m <= robinFrontierCutoff n := by
  have hnPosNat : 0 < n := Nat.zero_lt_of_lt hnCut
  have hmPosNat : 0 < m := lt_of_lt_of_le hnPosNat hnm
  have hnRealPos : (0 : Real) < (n : Real) := by exact_mod_cast hnPosNat
  have hmRealPos : (0 : Real) < (m : Real) := by exact_mod_cast hmPosNat
  have hnmReal : (n : Real) <= (m : Real) := by exact_mod_cast hnm
  have hlognPos : 0 < Real.log (n : Real) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hloglognPos : 0 < Real.log (Real.log (n : Real)) := by
    have hlognGtOne : (1 : Real) < Real.log (n : Real) := by
      rw [Real.lt_log_iff_exp_lt hnRealPos]
      exact lt_trans Real.exp_one_lt_three
        (by exact_mod_cast (by omega : 3 < n))
    exact Real.log_pos hlognGtOne
  have hlogLe : Real.log (n : Real) <= Real.log (m : Real) :=
    Real.log_le_log hnRealPos hnmReal
  have hloglogLe :
      Real.log (Real.log (n : Real)) <= Real.log (Real.log (m : Real)) :=
    Real.log_le_log hlognPos hlogLe
  have hlogmPos : 0 < Real.log (m : Real) := lt_of_lt_of_le hlognPos hlogLe
  have hloglogmPos : 0 < Real.log (Real.log (m : Real)) :=
    lt_of_lt_of_le hloglognPos hloglogLe
  have hProd :
      Real.log (n : Real) * Real.log (Real.log (n : Real)) <=
        Real.log (m : Real) * Real.log (Real.log (m : Real)) := by
    exact mul_le_mul hlogLe hloglogLe
      (le_of_lt hloglognPos) (le_of_lt hlogmPos)
  have hnProdPos :
      0 < Real.log (n : Real) * Real.log (Real.log (n : Real)) :=
    mul_pos hlognPos hloglognPos
  have hmProdPos :
      0 < Real.log (m : Real) * Real.log (Real.log (m : Real)) :=
    mul_pos hlogmPos hloglogmPos
  unfold robinFrontierCutoff
  exact (inv_le_inv₀ hmProdPos hnProdPos).2 hProd
theorem sigmaOneNat_pos {n : Nat} (hn : 0 < n) :
    0 < Core.sigmaOneNat n := by
  unfold Core.sigmaOneNat
  exact ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt hn)
theorem abundancy_pos {n : Nat} (hn : 0 < n) :
    0 < abundancy n := by
  unfold abundancy
  exact div_pos
    (by exact_mod_cast sigmaOneNat_pos hn)
    (by exact_mod_cast hn)
end Robin1984
end S_43

section S_44
namespace Robin1984
structure Event where
  p : ℕ
  j : ℕ
  hp : Nat.Prime p
  hj : 0 < j
deriving Repr, DecidableEq
namespace Event
noncomputable def gain (e : Event) : ℝ :=
  Real.log ((1 - (e.p : ℝ) ^ (-(e.j + 1 : ℤ))) /
    (1 - (e.p : ℝ) ^ (-(e.j : ℤ))))
noncomputable def threshold (e : Event) : ℝ :=
  e.gain / Real.log e.p
lemma prime_pos (e : Event) : 0 < (e.p : ℝ) := by
  exact_mod_cast Nat.Prime.pos e.hp
lemma log_prime_pos (e : Event) : 0 < Real.log (e.p : ℝ) := by
  exact Real.log_pos (by exact_mod_cast e.hp.one_lt)
lemma threshold_mul_log (e : Event) :
    e.threshold * Real.log e.p = e.gain := by
  unfold threshold
  field_simp [ne_of_gt e.log_prime_pos]
lemma gain_eq_firstLayerContinuousGain_of_j_eq_one
    {e : Event}
    (hj : e.j = 1) :
    e.gain = Real.log (1 + (e.p : ℝ)⁻¹) := by
  unfold gain
  rw [hj]
  have hpne : (e.p : ℝ) ≠ 0 := ne_of_gt e.prime_pos
  have hpone : (e.p : ℝ) ≠ 1 := by
    have hpgt : (1 : ℝ) < e.p := by exact_mod_cast e.hp.one_lt
    exact ne_of_gt hpgt
  have hden : 1 - (e.p : ℝ) ^ (-(1 : ℤ)) ≠ 0 := by
    have hpgt : (1 : ℝ) < e.p := by exact_mod_cast e.hp.one_lt
    have hinvlt : (e.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpgt
    rw [zpow_neg, zpow_one]
    linarith
  have hratio :
      (1 - ((e.p : ℝ) ^ 2)⁻¹) / (1 - ((e.p : ℝ))⁻¹) =
        1 + 1 / (e.p : ℝ) := by
    have hden' : -1 + (e.p : ℝ) ≠ 0 := by
      intro h
      apply hpone
      linarith
    field_simp [hpne, hden']
    ring
  norm_num
  exact (congrArg Real.log hratio).trans (by simp [one_div])
lemma threshold_eq_firstLayer_of_j_eq_one
    {e : Event}
    (hj : e.j = 1) :
    e.threshold = Real.log (1 + (e.p : ℝ)⁻¹) / Real.log (e.p : ℝ) := by
  unfold threshold
  rw [gain_eq_firstLayerContinuousGain_of_j_eq_one hj]
end Event
end Robin1984
end S_44

section S_45
namespace Robin1984
structure CAState where
  logN : ℝ
  logSigmaOverN : ℝ
def zeroCAState : CAState where
  logN := 0
  logSigmaOverN := 0
noncomputable def lyapunov (s : CAState) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log s.logN) - s.logSigmaOverN
noncomputable def applyPacket (s : CAState) (events : Finset Event) : CAState where
  logN := s.logN + (∑ e ∈ events, Real.log (e.p : ℝ))
  logSigmaOverN := s.logSigmaOverN + (∑ e ∈ events, e.gain)
noncomputable def eventLogMass (events : Finset Event) : ℝ :=
  ∑ e ∈ events, Real.log (e.p : ℝ)
def primesUpToSet (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime
def layerEventOfPrime (p j : ℕ) (hp : Nat.Prime p) (hj : 0 < j) : Event where
  p := p
  j := j
  hp := hp
  hj := hj
noncomputable def eventGainSum (events : Finset Event) : ℝ :=
  ∑ e ∈ events, e.gain
end Robin1984
end S_45

section S_46
namespace Robin1984
noncomputable def eventReducedWeight (lambda : Real) (e : Event) : Real :=
  e.gain - lambda * Real.log (e.p : Real)
theorem eventReducedWeight_eq_threshold_sub_mul
    (lambda : Real) (e : Event) :
    eventReducedWeight lambda e =
      (e.threshold - lambda) * Real.log (e.p : Real) := by
  unfold eventReducedWeight
  rw [← e.threshold_mul_log]
  ring
theorem eventReducedWeight_nonneg_iff_threshold
    (lambda : Real) (e : Event) :
    0 <= eventReducedWeight lambda e <-> lambda <= e.threshold := by
  unfold eventReducedWeight
  constructor
  · intro h
    have hmul : lambda * Real.log (e.p : Real) <=
        e.threshold * Real.log (e.p : Real) := by
      rw [e.threshold_mul_log]
      linarith
    have hmulLeft :
        Real.log (e.p : Real) * lambda <=
          Real.log (e.p : Real) * e.threshold := by
      simpa [mul_comm] using hmul
    exact (mul_le_mul_iff_right₀ e.log_prime_pos).mp hmulLeft
  · intro h
    have hmulLeft :
        Real.log (e.p : Real) * lambda <=
          Real.log (e.p : Real) * e.threshold :=
      (mul_le_mul_iff_right₀ e.log_prime_pos).mpr h
    have hmul : lambda * Real.log (e.p : Real) <=
        e.threshold * Real.log (e.p : Real) := by
      simpa [mul_comm] using hmulLeft
    rw [e.threshold_mul_log] at hmul
    linarith
theorem eventReducedWeight_nonpos_iff_threshold
    (lambda : Real) (e : Event) :
    eventReducedWeight lambda e <= 0 <-> e.threshold <= lambda := by
  rw [eventReducedWeight_eq_threshold_sub_mul]
  constructor
  · intro h
    have hgap :
        e.threshold - lambda <= 0 := by
      have hmul :
          (e.threshold - lambda) * Real.log (e.p : Real) <=
            0 * Real.log (e.p : Real) := by
        simpa using h
      exact (mul_le_mul_iff_right₀ e.log_prime_pos).mp
        (by simpa [mul_comm] using hmul)
    linarith
  · intro h
    have hgap : e.threshold - lambda <= 0 := by linarith
    have hmul :
        (e.threshold - lambda) * Real.log (e.p : Real) <=
          0 * Real.log (e.p : Real) :=
      by
        simpa [mul_comm] using
          ((mul_le_mul_iff_right₀ e.log_prime_pos).mpr hgap)
    simpa using hmul
theorem eventReducedWeight_eq_zero_of_threshold_eq
    {lambda : Real} {e : Event} (hTie : e.threshold = lambda) :
    eventReducedWeight lambda e = 0 := by
  rw [eventReducedWeight_eq_threshold_sub_mul, hTie]
  ring
noncomputable def eventPacketReducedWeight
    (lambda : Real) (events : Finset Event) : Real :=
  ∑ e ∈ events, eventReducedWeight lambda e
theorem eventPacketReducedWeight_eq_eventGainSum_sub
    (lambda : Real) (events : Finset Event) :
    eventPacketReducedWeight lambda events =
      eventGainSum events - lambda * eventLogMass events := by
  unfold eventPacketReducedWeight eventReducedWeight eventGainSum eventLogMass
  rw [Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
noncomputable def eventGainRatio (q : Real) (j : Nat) : Real :=
  (1 - q ^ (j + 1)) / (1 - q ^ j)
theorem eventGainRatio_pos
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j : Nat} (hj : 0 < j) :
    0 < eventGainRatio q j := by
  unfold eventGainRatio
  have hq0le : 0 <= q := le_of_lt hq0
  have hjne : j ≠ 0 := Nat.ne_of_gt hj
  have hj1ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hpowj_lt : q ^ j < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hjne).mpr hq1
  have hpowj1_lt : q ^ (j + 1) < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hj1ne).mpr hq1
  exact div_pos (by linarith) (by linarith)
theorem eventGainRatio_step_le
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j : Nat} (hj : 0 < j) :
    eventGainRatio q (j + 1) <= eventGainRatio q j := by
  unfold eventGainRatio
  have hq0le : 0 <= q := le_of_lt hq0
  have hjne : j ≠ 0 := Nat.ne_of_gt hj
  have hj1ne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hpowj_lt : q ^ j < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hjne).mpr hq1
  have hpowj1_lt : q ^ (j + 1) < 1 :=
    (pow_lt_one_iff_of_nonneg hq0le hj1ne).mpr hq1
  have hdenj : 0 < 1 - q ^ j := by linarith
  have hdenj1 : 0 < 1 - q ^ (j + 1) := by linarith
  have hsq : 0 <= q ^ j * (1 - q) ^ 2 :=
    mul_nonneg (pow_nonneg hq0le j) (sq_nonneg (1 - q))
  field_simp [hdenj.ne', hdenj1.ne']
  ring_nf
  nlinarith [hsq]
theorem eventGainRatio_le_of_le
    {q : Real} (hq0 : 0 < q) (hq1 : q < 1)
    {j k : Nat} (hj : 0 < j) (hjk : j <= k) :
    eventGainRatio q k <= eventGainRatio q j := by
  induction hjk with
  | refl => exact le_rfl
  | step hm ih =>
      have hmpos : 0 < _ := lt_of_lt_of_le hj hm
      exact le_trans (eventGainRatio_step_le hq0 hq1 hmpos) ih
theorem event_gain_eq_log_eventGainRatio (e : Event) :
    e.gain = Real.log (eventGainRatio ((e.p : Real)⁻¹) e.j) := by
  unfold Event.gain eventGainRatio
  have hExp1 :
      -((e.j : Int) + 1) = -(((e.j + 1 : Nat) : Int)) := by
    omega
  have hExp0 : -((e.j : Int)) = -(((e.j : Nat) : Int)) := rfl
  rw [hExp1, hExp0]
  rw [zpow_neg, zpow_natCast, inv_pow]
  rw [zpow_neg, zpow_natCast, inv_pow]
theorem event_gain_antitone_same_prime
    {e f : Event} (hSame : e.p = f.p) (hLayer : e.j <= f.j) :
    f.gain <= e.gain := by
  let q : Real := (e.p : Real)⁻¹
  have hq0 : 0 < q := by
    dsimp [q]
    exact inv_pos.mpr e.prime_pos
  have hpgt : (1 : Real) < (e.p : Real) := by
    exact_mod_cast e.hp.one_lt
  have hq1 : q < 1 := by
    dsimp [q]
    exact inv_lt_one_of_one_lt₀ hpgt
  have hle : eventGainRatio q f.j <= eventGainRatio q e.j :=
    eventGainRatio_le_of_le hq0 hq1 e.hj hLayer
  have hpos : 0 < eventGainRatio q f.j :=
    eventGainRatio_pos hq0 hq1 f.hj
  rw [event_gain_eq_log_eventGainRatio e,
    event_gain_eq_log_eventGainRatio f]
  change
    Real.log (eventGainRatio ((f.p : Real)⁻¹) f.j) <=
      Real.log (eventGainRatio q e.j)
  rw [← hSame]
  exact Real.log_le_log hpos hle
theorem event_threshold_antitone_same_prime
    {e f : Event} (hSame : e.p = f.p) (hLayer : e.j <= f.j) :
    f.threshold <= e.threshold := by
  unfold Event.threshold
  have hgain := event_gain_antitone_same_prime hSame hLayer
  have hlogpos : 0 < Real.log (e.p : Real) := e.log_prime_pos
  have hlogeq : Real.log (f.p : Real) = Real.log (e.p : Real) := by
    rw [← hSame]
  rw [hlogeq]
  exact (div_le_div_iff_of_pos_right hlogpos).mpr hgain
end Robin1984
namespace Robin1984
noncomputable def caObjective (eps : Real) (n : Nat) : Real :=
  (sigmaOneNat n : Real) /
    ((n : Real) ^ (1 + eps))
noncomputable def caLogObjective (eps : Real) (n : Nat) : Real :=
  Real.log (caObjective eps n)
noncomputable def IsColossallyAbundantWith (n : Nat) (eps : Real) : Prop :=
  0 < eps ∧ 1 < n ∧
    ∀ k : Nat, 1 < k -> caObjective eps k <= caObjective eps n
theorem IsColossallyAbundantWith.eps_pos
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps) :
    0 < eps := h.1
theorem IsColossallyAbundantWith.one_lt
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps) :
    1 < n := h.2.1
theorem IsColossallyAbundantWith.objective_max
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps)
    {k : Nat} (hk : 1 < k) :
    caObjective eps k <= caObjective eps n := h.2.2 k hk
theorem exists_colossallyAbundantWith_of_tail_le_two
    {eps : Real} (heps : 0 < eps) {B : Nat} (hB : 2 <= B)
    (hTail :
      ∀ k : Nat, B < k -> caObjective eps k <= caObjective eps 2) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  classical
  let candidates : Finset Nat :=
    (Finset.range (B + 1)).filter (fun k => 1 < k)
  have h2Candidates : 2 ∈ candidates := by
    unfold candidates
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hB), by norm_num⟩
  have hCandidatesNonempty : candidates.Nonempty := ⟨2, h2Candidates⟩
  rcases Finset.exists_max_image candidates (fun k => caObjective eps k)
      hCandidatesNonempty with
    ⟨m, hmCandidates, hmMax⟩
  have hmOne : 1 < m := (Finset.mem_filter.mp hmCandidates).2
  refine ⟨m, heps, hmOne, ?_⟩
  intro k hk
  by_cases hkB : k <= B
  · have hkCandidates : k ∈ candidates := by
      unfold candidates
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkB), hk⟩
    exact hmMax k hkCandidates
  · have hTailK : caObjective eps k <= caObjective eps 2 :=
      hTail k (Nat.lt_of_not_ge hkB)
    have hTwoLeM : caObjective eps 2 <= caObjective eps m :=
      hmMax 2 h2Candidates
    exact le_trans hTailK hTwoLeM
theorem exists_colossallyAbundantWith_of_eventual_tail_le_two
    {eps : Real} (heps : 0 < eps)
    (hTail :
      ∃ B : Nat, ∀ k : Nat, B < k -> caObjective eps k <= caObjective eps 2) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  rcases hTail with ⟨B, hTailB⟩
  exact exists_colossallyAbundantWith_of_tail_le_two heps
    (B := max 2 B) (le_max_left 2 B)
    (fun k hk => hTailB k (lt_of_le_of_lt (le_max_right 2 B) hk))
theorem caObjective_pos {eps : Real} {n : Nat} (hn : 0 < n) :
    0 < caObjective eps n := by
  unfold caObjective
  exact div_pos
    (by exact_mod_cast sigmaOneNat_pos hn)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) (1 + eps))
theorem exists_colossallyAbundantWith_of_tendsto_caObjective_zero
    {eps : Real} (heps : 0 < eps)
    (hTendsto :
      Filter.Tendsto (fun k : Nat => caObjective eps k) Filter.atTop
        (nhds 0)) :
    ∃ m : Nat, IsColossallyAbundantWith m eps := by
  have hTwoPos : 0 < caObjective eps 2 :=
    caObjective_pos (eps := eps) (n := 2) (by norm_num)
  have hEventuallyLt :
      ∀ᶠ k : Nat in Filter.atTop, caObjective eps k < caObjective eps 2 :=
    hTendsto.eventually (eventually_lt_nhds hTwoPos)
  rcases Filter.eventually_atTop.mp hEventuallyLt with ⟨B, hB⟩
  exact exists_colossallyAbundantWith_of_eventual_tail_le_two heps
    ⟨B, fun k hk => le_of_lt (hB k (le_of_lt hk))⟩
theorem caObjective_eq_abundancy_div_rpow
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caObjective eps n = abundancy n / ((n : Real) ^ eps) := by
  unfold caObjective abundancy
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hpow : 0 < (n : Real) ^ eps := Real.rpow_pos_of_pos hnR eps
  rw [show (1 + eps) = (1 : Real) + eps by ring]
  rw [Real.rpow_add hnR, Real.rpow_one]
  field_simp [hnR.ne', hpow.ne']
  rfl
theorem caLogObjective_eq_log_abundancy_sub
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caLogObjective eps n =
      Real.log (abundancy n) - eps * Real.log (n : Real) := by
  unfold caLogObjective
  rw [caObjective_eq_abundancy_div_rpow (eps := eps) hn]
  have hab : 0 < abundancy n := abundancy_pos hn
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hpow : 0 < (n : Real) ^ eps := Real.rpow_pos_of_pos hnR eps
  rw [Real.log_div hab.ne' hpow.ne']
  rw [Real.log_rpow hnR]
theorem abundancy_le_harmonic {n : Nat} (hn : 0 < n) :
    abundancy n <= (harmonic n : Real) := by
  unfold abundancy Robin1984.Core.sigmaOneNat
  rw [ArithmeticFunction.sigma_eq_sum_div]
  have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
  calc
    ((∑ d ∈ n.divisors, (n / d) ^ 1 : Nat) : Real) / (n : Real)
        = (∑ d ∈ n.divisors, ((n / d : Nat) : Real)) / (n : Real) := by
      simp
    _ = ∑ d ∈ n.divisors, (((n / d : Nat) : Real) / (n : Real)) := by
      rw [Finset.sum_div]
    _ = ∑ d ∈ n.divisors, ((d : Real)⁻¹) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdR : (d : Real) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
      have hmulNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hmulReal :
          (d : Real) * ((n / d : Nat) : Real) = (n : Real) := by
        exact_mod_cast hmulNat
      field_simp [hdR, ne_of_gt hnR]
      nlinarith
    _ ≤ ∑ d ∈ Finset.Icc 1 n, ((d : Real)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      · intro d _hdIcc _hdNot
        exact inv_nonneg.mpr (by positivity)
    _ = (harmonic n : Real) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]
theorem abundancy_le_one_add_log {n : Nat} (hn : 0 < n) :
    abundancy n <= 1 + Real.log (n : Real) :=
  (abundancy_le_harmonic hn).trans (harmonic_le_one_add_log n)
theorem tendsto_nat_one_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat => (1 : Real) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  have hpow :
      Filter.Tendsto (fun x : Real => x ^ (-eps))
        Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop heps
  have hnat :
      Filter.Tendsto (fun n : Nat => (n : Real) ^ (-eps))
        Filter.atTop (nhds 0) :=
    hpow.comp tendsto_natCast_atTop_atTop
  refine hnat.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
  have hnR : 0 <= (n : Real) := by positivity
  rw [Real.rpow_neg hnR eps]
  simp [one_div]
theorem tendsto_nat_log_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat => Real.log (n : Real) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  exact ((isLittleO_log_rpow_atTop heps).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop
theorem tendsto_nat_one_add_log_div_rpow_atTop_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto
      (fun n : Nat =>
        (1 + Real.log (n : Real)) / ((n : Real) ^ eps))
      Filter.atTop (nhds 0) := by
  have hone := tendsto_nat_one_div_rpow_atTop_zero (eps := eps) heps
  have hlog := tendsto_nat_log_div_rpow_atTop_zero (eps := eps) heps
  have hsum := hone.add hlog
  have hsum0 :
      Filter.Tendsto
        (fun n : Nat =>
          (1 : Real) / ((n : Real) ^ eps) +
            Real.log (n : Real) / ((n : Real) ^ eps))
        Filter.atTop (nhds 0) := by
    simpa using hsum
  refine hsum0.congr' ?_
  filter_upwards with n
  ring
theorem caObjective_le_one_add_log_div_rpow
    {eps : Real} {n : Nat} (hn : 0 < n) :
    caObjective eps n <=
      (1 + Real.log (n : Real)) / ((n : Real) ^ eps) := by
  rw [caObjective_eq_abundancy_div_rpow (eps := eps) hn]
  have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hden : 0 <= (((n : Real) ^ eps)⁻¹) :=
    inv_nonneg.mpr (le_of_lt (Real.rpow_pos_of_pos hnR eps))
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right (abundancy_le_one_add_log hn) hden
theorem tendsto_caObjective_zero
    {eps : Real} (heps : 0 < eps) :
    Filter.Tendsto (fun n : Nat => caObjective eps n)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_nat_one_add_log_div_rpow_atTop_zero (eps := eps) heps)
    ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
    exact le_of_lt (caObjective_pos (eps := eps) hn)
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with n hn
    exact caObjective_le_one_add_log_div_rpow (eps := eps) hn
theorem exists_colossallyAbundantWith
    {eps : Real} (heps : 0 < eps) :
    ∃ m : Nat, IsColossallyAbundantWith m eps :=
  exists_colossallyAbundantWith_of_tendsto_caObjective_zero heps
    (tendsto_caObjective_zero heps)
theorem sigma_one_prime_pow_real_closed {p a : Nat} (hp : Nat.Prime p) :
    ((Robin1984.Core.sigmaOneNat (p ^ a) : Nat) : Real) =
      (((p : Real) ^ (a + 1) - 1) / ((p : Real) - 1)) := by
  unfold Robin1984.Core.sigmaOneNat
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  norm_num
  have hpne : (p : Real) ≠ 1 := by exact_mod_cast hp.ne_one
  rw [geom_sum_eq (x := (p : Real)) hpne (a + 1)]
theorem eventGainRatio_inv_eq {p : Real} (hp0 : p ≠ 0)
    {k : Nat} (hden : p ^ (k + 1) - 1 ≠ 0) :
    Robin1984.eventGainRatio p⁻¹ (k + 1) =
      (p ^ (k + 2) - 1) / (p * (p ^ (k + 1) - 1)) := by
  unfold Robin1984.eventGainRatio
  rw [inv_pow, inv_pow]
  field_simp [hp0, hden]
  ring
theorem primePowAbundancyRatio_succ_eq_eventGainRatio {p k : Nat}
    (hp : Nat.Prime p) :
    (((Robin1984.Core.sigmaOneNat (p ^ (k + 1)) : Real) /
          ((p : Real) ^ (k + 1))) /
        ((Robin1984.Core.sigmaOneNat (p ^ k) : Real) /
          ((p : Real) ^ k))) =
      Robin1984.eventGainRatio ((p : Real)⁻¹) (k + 1) := by
  have hpRpos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hpRone : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hpRne0 : (p : Real) ≠ 0 := ne_of_gt hpRpos
  have hpRne1 : (p : Real) ≠ 1 := by exact_mod_cast hp.ne_one
  have hdenSig : (p : Real) ^ (k + 1) - 1 ≠ 0 := by
    have hpowgt : 1 < (p : Real) ^ (k + 1) := by
      induction k with
      | zero =>
          simpa using hpRone
      | succ k ih =>
          rw [pow_succ]
          have hpowpos : 0 < (p : Real) ^ (k + 1) :=
            pow_pos hpRpos (k + 1)
          nlinarith [ih, hpRone, hpowpos]
    exact ne_of_gt (by linarith)
  have hsig1 := sigma_one_prime_pow_real_closed (p := p) (a := k + 1) hp
  have hsig0 := sigma_one_prime_pow_real_closed (p := p) (a := k) hp
  rw [eventGainRatio_inv_eq hpRne0 hdenSig]
  rw [hsig1, hsig0]
  field_simp [hpRne0, hpRne1, hdenSig]
  ring
theorem sigmaOneNat_mul_primePow_ordCompl {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    Robin1984.Core.sigmaOneNat n =
      Robin1984.Core.sigmaOneNat (p ^ n.factorization p) *
        Robin1984.Core.sigmaOneNat
          (n / p ^ n.factorization p) := by
  have hcop :
      (p ^ n.factorization p).Coprime
        (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left (n.factorization p) (Nat.coprime_ordCompl hp hn)
  have hmul :=
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
      hcop
  unfold Robin1984.Core.sigmaOneNat
  conv_lhs =>
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  exact hmul
theorem abundancy_eq_primePow_mul_ordCompl {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    abundancy n =
      ((Robin1984.Core.sigmaOneNat (p ^ n.factorization p) : Real) /
        ((p : Real) ^ n.factorization p)) *
      abundancy (n / p ^ n.factorization p) := by
  have hcompPosNat : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn
  have hpRpos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hpPowRealPos : 0 < (p : Real) ^ n.factorization p :=
    pow_pos hpRpos _
  have hcompPos : (0 : Real) <
      (n / p ^ n.factorization p : Nat) := by
    exact_mod_cast hcompPosNat
  have hsig := sigmaOneNat_mul_primePow_ordCompl hp hn
  have hnCast :
      (n : Real) =
        ((p ^ n.factorization p : Nat) : Real) *
          ((n / p ^ n.factorization p : Nat) : Real) := by
    exact_mod_cast (Eq.symm (Nat.ordProj_mul_ordCompl_eq_self n p))
  unfold abundancy
  rw [hsig, hnCast]
  norm_num
  field_simp [hpPowRealPos.ne', hcompPos.ne']
theorem factorization_mul_prime_self {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    (n * p).factorization p = n.factorization p + 1 := by
  have hmul := Nat.factorization_mul hn hp.ne_zero
  have happly := congrArg (fun f => f p) hmul
  simpa [Finsupp.add_apply, hp.factorization_self] using happly
theorem ordCompl_mul_prime_eq {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    (n * p) / p ^ ((n * p).factorization p) =
      n / p ^ n.factorization p := by
  let a := n.factorization p
  let m := n / p ^ a
  have hfac : (n * p).factorization p = a + 1 := by
    simpa [a] using factorization_mul_prime_self hp hn
  have hrepr : p ^ a * m = n := by
    simpa [a, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hnum : n * p = p ^ (a + 1) * m := by
    rw [← hrepr]
    rw [pow_succ]
    ring
  rw [hfac, hnum]
  exact Nat.mul_div_right m (Nat.pow_pos (a := p) (n := a + 1) hp.pos)
theorem abundancy_mul_prime_ratio_eq_eventGainRatio {n p : Nat}
    (hp : Nat.Prime p) (hn : n ≠ 0) :
    abundancy (n * p) / abundancy n =
      Robin1984.eventGainRatio ((p : Real)⁻¹) (n.factorization p + 1) := by
  have hmul :=
    abundancy_eq_primePow_mul_ordCompl hp (Nat.mul_ne_zero hn hp.ne_zero)
  have hbase := abundancy_eq_primePow_mul_ordCompl hp hn
  have hfac := factorization_mul_prime_self hp hn
  have hcompl := ordCompl_mul_prime_eq hp hn
  rw [hmul, hbase, hcompl, hfac]
  have hCpos : 0 < abundancy (n / p ^ n.factorization p) :=
    abundancy_pos (Nat.ordCompl_pos p hn)
  have hApos : 0 <
      ((Robin1984.Core.sigmaOneNat (p ^ n.factorization p) : Real) /
        ((p : Real) ^ n.factorization p)) := by
    exact div_pos
      (by
        exact_mod_cast
          sigmaOneNat_pos
            (Nat.pow_pos (a := p) (n := n.factorization p) hp.pos))
      (pow_pos (by exact_mod_cast hp.pos : (0 : Real) < p) _)
  have hratio :=
    primePowAbundancyRatio_succ_eq_eventGainRatio
      (p := p) (k := n.factorization p) hp
  rw [← hratio]
  field_simp [hCpos.ne', hApos.ne']
theorem eventReducedWeight_add_first_eq_logVariation
    {n : Nat} {eps : Real} {first : Robin1984.Event}
    (hn : 0 < n)
    (hfirst : first.j = n.factorization first.p + 1) :
    Robin1984.eventReducedWeight eps first =
      caLogObjective eps (n * first.p) - caLogObjective eps n := by
  have hnNe : n ≠ 0 := Nat.ne_of_gt hn
  have hpRpos : (0 : Real) < first.p := first.prime_pos
  have hnRpos : (0 : Real) < n := by exact_mod_cast hn
  have hnpPos : 0 < n * first.p := Nat.mul_pos hn first.hp.pos
  have hratio :=
    abundancy_mul_prime_ratio_eq_eventGainRatio first.hp hnNe
  have hlogAb :
      Real.log (abundancy (n * first.p)) - Real.log (abundancy n) =
        Real.log
          (Robin1984.eventGainRatio ((first.p : Real)⁻¹)
            (n.factorization first.p + 1)) := by
    have hdiv :=
      Real.log_div
        (ne_of_gt (abundancy_pos hnpPos))
        (ne_of_gt (abundancy_pos hn))
    rw [hratio] at hdiv
    linarith
  have hlogN :
      Real.log ((n * first.p : Nat) : Real) - Real.log (n : Real) =
        Real.log (first.p : Real) := by
    have hmul : Real.log ((n * first.p : Nat) : Real) =
        Real.log (n : Real) + Real.log (first.p : Real) := by
      rw [Nat.cast_mul]
      exact Real.log_mul (ne_of_gt hnRpos) (ne_of_gt hpRpos)
    linarith
  rw [caLogObjective_eq_log_abundancy_sub (eps := eps) hnpPos,
    caLogObjective_eq_log_abundancy_sub (eps := eps) hn]
  unfold Robin1984.eventReducedWeight
  rw [Robin1984.event_gain_eq_log_eventGainRatio first, hfirst]
  rw [show
      Real.log (abundancy (n * first.p)) -
          eps * Real.log ((n * first.p : Nat) : Real) -
        (Real.log (abundancy n) - eps * Real.log (n : Real)) =
        (Real.log (abundancy (n * first.p)) - Real.log (abundancy n)) -
          eps *
            (Real.log ((n * first.p : Nat) : Real) -
              Real.log (n : Real)) by
    ring]
  rw [hlogAb, hlogN]
theorem IsColossallyAbundantWith.logObjective_max
    {n : Nat} {eps : Real} (h : IsColossallyAbundantWith n eps)
    {k : Nat} (hk : 1 < k) :
    caLogObjective eps k <= caLogObjective eps n := by
  unfold caLogObjective
  exact Real.log_le_log
    (caObjective_pos (Nat.zero_lt_of_lt hk))
    (h.objective_max hk)
noncomputable def actualExponentEvents (n : Nat) : Finset Event := by
  classical
  exact (primesUpToSet n).attach.biUnion fun p =>
    ((Finset.range (n.factorization p.val + 1)).filter (fun j => 0 < j)).attach.image
      (fun j => {
        p := p.val
        j := j.val
        hp := (Finset.mem_filter.mp p.property).2
        hj := (Finset.mem_filter.mp j.property).2
      })
noncomputable def actualExponentState (n : Nat) : CAState :=
  applyPacket zeroCAState (actualExponentEvents n)
theorem mem_actualExponentEvents_iff
    {n : Nat} (hn : n ≠ 0) {e : Robin1984.Event} :
    e ∈ actualExponentEvents n ↔ e.j <= n.factorization e.p := by
  classical
  constructor
  · intro he
    unfold actualExponentEvents at he
    rcases Finset.mem_biUnion.mp he with ⟨p, _hpMem, heImage⟩
    rcases Finset.mem_image.mp heImage with ⟨j, _hjMem, hje⟩
    rw [← hje]
    exact Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp j.property).1)
  · intro hle
    unfold actualExponentEvents
    have hfacpos : n.factorization e.p ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le e.hj hle)
    have hpdvd : e.p ∣ n := Nat.dvd_of_factorization_pos hfacpos
    have hp_le_n : e.p <= n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpdvd
    have hpMem : e.p ∈ Robin1984.primesUpToSet n := by
      unfold Robin1984.primesUpToSet
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hp_le_n), e.hp⟩
    refine
      Finset.mem_biUnion.mpr
        ⟨⟨e.p, hpMem⟩, Finset.mem_attach _ _, ?_⟩
    apply Finset.mem_image.mpr
    have hjMem :
        e.j ∈ (Finset.range (n.factorization e.p + 1)).filter
          (fun j => 0 < j) := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle), e.hj⟩
    refine ⟨⟨e.j, hjMem⟩, Finset.mem_attach _ _, ?_⟩
    cases e
    rfl
noncomputable def actualFactorizationTowerEventsForPrime
    (n : Nat) (p : {p : Nat // p ∈ n.factorization.support}) :
    Finset Robin1984.Event := by
  classical
  exact (Finset.Icc 1 (n.factorization p.val)).attach.image
    (fun j => {
      p := p.val
      j := j.val
      hp := by
        have hpPrimeFactors : p.val ∈ n.primeFactors := by
          exact p.property
        exact Nat.prime_of_mem_primeFactors hpPrimeFactors
      hj := (Finset.mem_Icc.mp j.property).1
    })
noncomputable def actualFactorizationTowerEvents (n : Nat) :
    Finset Robin1984.Event :=
  n.factorization.support.attach.biUnion
    (actualFactorizationTowerEventsForPrime n)
theorem mem_actualFactorizationTowerEvents_iff
    {n : Nat} {e : Robin1984.Event} :
    e ∈ actualFactorizationTowerEvents n ↔
      e.j <= n.factorization e.p := by
  classical
  constructor
  · intro he
    unfold actualFactorizationTowerEvents at he
    rcases Finset.mem_biUnion.mp he with ⟨p, _hpMem, heImage⟩
    rcases Finset.mem_image.mp heImage with ⟨j, _hjMem, hje⟩
    rw [← hje]
    exact (Finset.mem_Icc.mp j.property).2
  · intro hle
    unfold actualFactorizationTowerEvents
    have hfacpos : n.factorization e.p ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le e.hj hle)
    have hpSupport : e.p ∈ n.factorization.support :=
      Finsupp.mem_support_iff.mpr hfacpos
    refine
      Finset.mem_biUnion.mpr
        ⟨⟨e.p, hpSupport⟩, Finset.mem_attach _ _, ?_⟩
    apply Finset.mem_image.mpr
    have hjMem : e.j ∈ Finset.Icc 1 (n.factorization e.p) :=
      Finset.mem_Icc.mpr ⟨e.hj, hle⟩
    refine ⟨⟨e.j, hjMem⟩, Finset.mem_attach _ _, ?_⟩
    cases e
    rfl
theorem actualExponentEvents_eq_actualFactorizationTowerEvents
    {n : Nat} (hn : n ≠ 0) :
    actualExponentEvents n = actualFactorizationTowerEvents n := by
  classical
  ext e
  rw [mem_actualExponentEvents_iff (n := n) hn,
    mem_actualFactorizationTowerEvents_iff]
theorem pairwiseDisjoint_actualFactorizationTowerEventsForPrime
    (n : Nat) :
    Set.PairwiseDisjoint (↑(n.factorization.support.attach))
      (actualFactorizationTowerEventsForPrime n) := by
  rw [Set.PairwiseDisjoint]
  intro p _hp q _hq hpq
  change Disjoint (actualFactorizationTowerEventsForPrime n p)
    (actualFactorizationTowerEventsForPrime n q)
  rw [Finset.disjoint_left]
  intro e hep heq
  unfold actualFactorizationTowerEventsForPrime at hep heq
  rcases Finset.mem_image.mp hep with ⟨j, _hj, hje⟩
  rcases Finset.mem_image.mp heq with ⟨k, _hk, hke⟩
  have hpvalq : p.val = q.val := by
    have hbase := congrArg Robin1984.Event.p (hje.trans hke.symm)
    simpa using hbase
  exact hpq (Subtype.ext hpvalq)
theorem actualFactorizationTowerEvents_sum_log_eq_factorization_log
    (n : Nat) :
    (actualFactorizationTowerEvents n).sum
        (fun e => Real.log (e.p : Real)) =
      n.factorization.sum
        (fun p t => (t : Real) * Real.log (p : Real)) := by
  classical
  unfold actualFactorizationTowerEvents
  rw [Finset.sum_biUnion
    (pairwiseDisjoint_actualFactorizationTowerEventsForPrime n)]
  rw [Finsupp.sum]
  conv_rhs =>
    rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p hp
  unfold actualFactorizationTowerEventsForPrime
  rw [Finset.sum_image]
  · simp [Finset.sum_const, Nat.card_Icc, mul_comm]
  · intro a _ha b _hb h
    exact Subtype.ext (congrArg Robin1984.Event.j h)
theorem actualExponentEvents_eventLogMass_eq_log
    {n : Nat} (hn : n ≠ 0) :
    Robin1984.eventLogMass (actualExponentEvents n) = Real.log (n : Real) := by
  rw [actualExponentEvents_eq_actualFactorizationTowerEvents hn]
  unfold Robin1984.eventLogMass
  rw [actualFactorizationTowerEvents_sum_log_eq_factorization_log]
  rw [← Real.log_nat_eq_sum_factorization n]
theorem actualExponentState_logN_eq_log
    {n : Nat} (hn : n ≠ 0) :
    (actualExponentState n).logN = Real.log (n : Real) := by
  unfold actualExponentState Robin1984.applyPacket
  simpa [Robin1984.zeroCAState, Robin1984.eventLogMass] using
    actualExponentEvents_eventLogMass_eq_log (n := n) hn
noncomputable def primeTowerTopCorrection (p j : Nat) : Real :=
  - Real.log (1 - (p : Real) ^ (-(j + 1 : Int)))
theorem one_sub_prime_zpow_neg_pos
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one
theorem primeTowerEventGain_succ_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    ({ p := p, j := d + 1, hp := hpPrime, hj := Nat.succ_pos d } :
        Robin1984.Event).gain =
      primeTowerTopCorrection p d - primeTowerTopCorrection p (d + 1) := by
  have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
  have hA : 0 < 1 - (p : Real) ^ (-(d + 2 : Int)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hpReal
      (j := d + 2) (by omega)
  have hB : 0 < 1 - (p : Real) ^ (-(d + 1 : Int)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hpReal
      (j := d + 1) (Nat.succ_pos d)
  change
    Real.log
        ((1 - (p : Real) ^ (-(d + 2 : Int))) /
          (1 - (p : Real) ^ (-(d + 1 : Int)))) =
      -Real.log (1 - (p : Real) ^ (-(d + 1 : Int))) -
        -Real.log (1 - (p : Real) ^ (-(d + 2 : Int)))
  rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
  ring
theorem primeTowerEventGains_sum_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    (Finset.Icc 1 d).sum
        (fun j =>
          if hj : 0 < j then
            ({ p := p, j := j, hp := hpPrime, hj := hj } : Robin1984.Event).gain
          else 0) =
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p d := by
  induction d with
  | zero =>
      simp [primeTowerTopCorrection]
  | succ d ih =>
      have hIcc :
          Finset.Icc 1 (d + 1) =
            insert (d + 1) (Finset.Icc 1 d) := by
        ext j
        simp
        omega
      have hnotmem : d + 1 ∉ Finset.Icc 1 d := by
        simp
      have hgain :
          (if hj : 0 < d + 1 then
              ({ p := p, j := d + 1, hp := hpPrime, hj := hj } :
                Robin1984.Event).gain
            else 0) =
            primeTowerTopCorrection p d -
              primeTowerTopCorrection p (d + 1) := by
        split
        · simpa using
            primeTowerEventGain_succ_eq_topCorrection_sub
              (p := p) (d := d) hpPrime
        · omega
      rw [hIcc, Finset.sum_insert hnotmem, ih, hgain]
      ring
theorem primeTowerEventGains_attach_sum_eq_topCorrection_sub
    {p d : Nat} (hpPrime : Nat.Prime p) :
    (Finset.Icc 1 d).attach.sum
        (fun j =>
          ({ p := p, j := j.val, hp := hpPrime,
              hj := (Finset.mem_Icc.mp j.property).1 } : Robin1984.Event).gain) =
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p d := by
  have hattach :
      (Finset.Icc 1 d).attach.sum
          (fun j =>
            ({ p := p, j := j.val, hp := hpPrime,
                hj := (Finset.mem_Icc.mp j.property).1 } : Robin1984.Event).gain) =
        (Finset.Icc 1 d).sum
          (fun j =>
            if hj : 0 < j then
              ({ p := p, j := j, hp := hpPrime, hj := hj } :
                Robin1984.Event).gain
            else 0) := by
    rw [← Finset.sum_attach (s := Finset.Icc 1 d)
      (f := fun j =>
        if hj : 0 < j then
          ({ p := p, j := j, hp := hpPrime, hj := hj } : Robin1984.Event).gain
        else 0)]
    apply Finset.sum_congr rfl
    intro j _hj
    have hpos : 0 < (j : Nat) := (Finset.mem_Icc.mp j.property).1
    simp [hpos]
  rw [hattach]
  exact primeTowerEventGains_sum_eq_topCorrection_sub
    (p := p) (d := d) hpPrime
theorem primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : Nat} (hp : 1 < (p : Real)) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    dsimp [primeTowerTopCorrection]
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring
theorem actualFactorizationTowerEvents_sum_gain_eq_factorization_topCorrection
    (n : Nat) :
    (actualFactorizationTowerEvents n).sum (fun e => e.gain) =
      n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) := by
  classical
  unfold actualFactorizationTowerEvents
  rw [Finset.sum_biUnion
    (pairwiseDisjoint_actualFactorizationTowerEventsForPrime n)]
  rw [Finsupp.sum]
  conv_rhs =>
    rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p hp
  unfold actualFactorizationTowerEventsForPrime
  rw [Finset.sum_image]
  · have hpPrime : Nat.Prime p.val := by
      have hpPrimeFactors : p.val ∈ n.primeFactors := by
        exact p.property
      exact Nat.prime_of_mem_primeFactors hpPrimeFactors
    simpa using
      primeTowerEventGains_attach_sum_eq_topCorrection_sub
        (p := p.val) (d := n.factorization p.val) hpPrime
  · intro a _ha b _hb h
    exact Subtype.ext (congrArg Robin1984.Event.j h)
theorem factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
      Real.log (abundancy n) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    simp [localGain,
      primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
        (p := p) (k := n.factorization p) hpReal]
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  unfold abundancy
  have hsigma :
      (Robin1984.Core.sigmaOneNat n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    unfold Robin1984.Core.sigmaOneNat
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]
theorem actualExponentEvents_eventGainSum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    Robin1984.eventGainSum (actualExponentEvents n) = Real.log (abundancy n) := by
  rw [actualExponentEvents_eq_actualFactorizationTowerEvents hn]
  unfold Robin1984.eventGainSum
  rw [actualFactorizationTowerEvents_sum_gain_eq_factorization_topCorrection]
  exact factorization_primeTowerTopCorrection_sum_eq_log_abundancy (n := n) hn
theorem caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight
    {eps : Real} {n : Nat} (hn : n ≠ 0) :
    caLogObjective eps n =
      Robin1984.eventPacketReducedWeight eps (actualExponentEvents n) := by
  rw [caLogObjective_eq_log_abundancy_sub (eps := eps)
    (n := n) (Nat.pos_of_ne_zero hn)]
  rw [Robin1984.eventPacketReducedWeight_eq_eventGainSum_sub]
  rw [actualExponentEvents_eventGainSum_eq_log_abundancy (n := n) hn,
    actualExponentEvents_eventLogMass_eq_log (n := n) hn]
theorem actualExponentState_logSigmaOverN_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    (actualExponentState n).logSigmaOverN = Real.log (abundancy n) := by
  unfold actualExponentState Robin1984.applyPacket
  simpa [Robin1984.zeroCAState, Robin1984.eventGainSum] using
    actualExponentEvents_eventGainSum_eq_log_abundancy (n := n) hn
theorem log_log_sub_le_frontier_tangent_global
    {L U : Real} (hL : 1 < L) (hU : 1 < U) :
    Real.log (Real.log U) - Real.log (Real.log L) <=
      (L * Real.log L)⁻¹ * (U - L) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hUpos : 0 < U := lt_trans zero_lt_one hU
  have hLogLpos : 0 < Real.log L := Real.log_pos hL
  have hLogUpos : 0 < Real.log U := Real.log_pos hU
  have hLogRatioPos : 0 < Real.log U / Real.log L :=
    div_pos hLogUpos hLogLpos
  have hLogRatio := Real.log_le_sub_one_of_pos hLogRatioPos
  have hLogDivLogs :
      Real.log (Real.log U / Real.log L) =
        Real.log (Real.log U) - Real.log (Real.log L) :=
    Real.log_div (ne_of_gt hLogUpos) (ne_of_gt hLogLpos)
  have hStep1 :
      Real.log (Real.log U) - Real.log (Real.log L) <=
        Real.log U / Real.log L - 1 := by
    rw [← hLogDivLogs]
    exact hLogRatio
  have hURatioPos : 0 < U / L := div_pos hUpos hLpos
  have hLogURatio := Real.log_le_sub_one_of_pos hURatioPos
  have hLogDivUL : Real.log (U / L) = Real.log U - Real.log L :=
    Real.log_div (ne_of_gt hUpos) (ne_of_gt hLpos)
  have hLogDiff_le : Real.log U - Real.log L <= U / L - 1 := by
    rw [← hLogDivUL]
    exact hLogURatio
  have hUL_sub : U / L - 1 = (U - L) / L := by
    field_simp [ne_of_gt hLpos]
  have hLogDiff_le' : Real.log U - Real.log L <= (U - L) / L := by
    simpa [hUL_sub] using hLogDiff_le
  have hStep2 :
      Real.log U / Real.log L - 1 <=
        ((U - L) / L) / Real.log L := by
    have hEq :
        Real.log U / Real.log L - 1 =
          (Real.log U - Real.log L) / Real.log L := by
      field_simp [ne_of_gt hLogLpos]
    rw [hEq]
    exact div_le_div_of_nonneg_right hLogDiff_le' (le_of_lt hLogLpos)
  have hStep3 :
      ((U - L) / L) / Real.log L =
        (L * Real.log L)⁻¹ * (U - L) := by
    field_simp [ne_of_gt hLpos, ne_of_gt hLogLpos]
  exact hStep1.trans (hStep2.trans (le_of_eq hStep3))
end Robin1984
end S_46

section S_47
namespace Robin1984
section
theorem robin_prime_reference_atom_sign {u v : Real} (hu : 1 < u) (hv : 1 < v) :
    And (u <= v -> 0 <= 1 / u - Real.log u / (v * Real.log v))
      (v <= u -> 1 / u - Real.log u / (v * Real.log v) <= 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by
    field_simp
  constructor
  . intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u <= v * Real.log v := by gcongr
    nlinarith
  . intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v <= u * Real.log u := by gcongr
    nlinarith
end
end Robin1984
end S_47

section S_48
namespace Robin1984
section
def robinExponentLogProxy (H p : Real) (a : Nat) : Real :=
  if a = 0 then 0 else
    1 / p - (a : Real) * Real.log p / (H * Real.log H) - (Inv.inv p)^(a + 1)
theorem robin_absent_prime_cost {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (hpH : p <= H / 2) :
    (Inv.inv p)^2 <= 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLogP := Real.log_pos hpOne
  have hLog : Real.log p <= Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) <= 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H <= 1 / (2 * p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : (Inv.inv p)^2 <= 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < Inv.inv p := inv_pos.mpr hpPos
    have hInvLe : Inv.inv p <= (1 / 2 : Real) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : Real) * Inv.inv p := by ring
    rw [hEq]
    nlinarith
  linarith
theorem robin_exponent_proxy_plus_cost_le_benchmark
    {H p : Real} (hH : 2 <= H) (hp : 2 <= p) (a : Nat) :
    robinExponentLogProxy H p a +
        (if p <= H / 2 then min (Real.log p / (H * Real.log H)) ((Inv.inv p)^2) else 0) <=
      (if p <= H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 <= Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 <= (Inv.inv p)^(a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  . subst a
    rw [robinExponentLogProxy, if_pos rfl, zero_add]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    . rw [if_neg hpHalf]
      split_ifs with hpFull
      . exact hSigns.1 hpFull
      . exact le_rfl
  . have haOne : 1 <= a := by omega
    have haReal : (1 : Real) <= a := by exact_mod_cast haOne
    unfold robinExponentLogProxy
    rw [if_neg ha]
    have hMul : (a : Real) * Real.log p / (H * Real.log H) =
        (a : Real) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p <= H / 2
    . have hpFull : p <= H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      . subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (Inv.inv (p^2))]
      . have haTwo : (2 : Real) <= a := by exact_mod_cast (show 2 <= a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) ((Inv.inv p)^2)
        nlinarith
    . rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p <= H
      . rw [if_pos hpFull]
        nlinarith
      . rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith
theorem robin_complete_exponent_proxy_bound
    {H : Real} (hH : 2 <= H) (a : Nat -> Nat) (S : Finset Nat)
    (hPrime : forall p, Membership.mem S p -> Nat.Prime p)
    (hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p) :
    Finset.sum S (fun p => robinExponentLogProxy H p (a p)) +
        Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
          (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2)) <=
      Finset.sum (Nat.primesLE (Nat.floor H))
        (fun p => 1 / (p : Real) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 <= H := by linarith
  have hHalfNonneg : 0 <= H / 2 := by linarith
  have hSubset : Nat.primesLE (Nat.floor H) <= S := hContains
  have hHalfSubset : Nat.primesLE (Nat.floor (H / 2)) <= S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 <= H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : Real)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : Real) (hy : 0 <= y)
      (hSub : Nat.primesLE (Nat.floor y) <= S) :
      S.filter (fun p : Nat => (p : Real) <= y) = Nat.primesLE (Nat.floor y) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    . intro hp
      exact And.intro (Nat.le_floor hp.2) (hPrime p hp.1)
    . intro hp
      exact And.intro (hSub (Nat.mem_primesLE.mpr hp)) ((Nat.le_floor_iff hy).mp hp.1)
  rw [<- Finset.sum_filter, <- Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum
end
end Robin1984
end S_48

section S_49
namespace Robin1984
section
theorem robin_mertens_summand_sum_lower (S : Finset Nat) :
    Mertens.M - Real.eulerMascheroniConstant <= Finset.sum S Mertens.M_eq_summand := by
  have h := Mertens.M_eq_summable.neg.sum_le_tsum S
    (fun p _ => neg_nonneg.mpr (robin_mertens_summand_nonpos p))
  simp only [Finset.sum_neg_distrib, tsum_neg, Mertens.tsum_M_eq_summand_eq,
    Mertens.gamma_eq_eulerMascheroni] at h
  linarith
theorem robin_prime_factor_gain_le {p : Nat} (hp : Nat.Prime p) (a : Nat) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p a <=
      1 / (p : Real) - (Inv.inv (p : Real))^(a + 1) - Mertens.M_eq_summand p := by
  have hpOne : (1 : Real) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : Real)^(-(a + 1 : Int)) = (Inv.inv (p : Real))^(a + 1) := by
    rw [zpow_neg, show (a : Int) + 1 = ((a + 1 : Nat) : Int) by omega,
      zpow_natCast, <- inv_pow]
  have hNext : 0 < 1 - (Inv.inv (p : Real))^(a + 1) := by
    rw [<- hPow]
    exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : primeTowerTopCorrection p a = -Real.log (1 - (Inv.inv (p : Real))^(a + 1)) := by
    unfold primeTowerTopCorrection
    rw [hPow]
  have hZero : primeTowerTopCorrection p 0 = -Real.log (1 - 1 / (p : Real)) := by
    norm_num [primeTowerTopCorrection, one_div]
  rw [hZero, hTop]
  simp only [Mertens.M_eq_summand, if_pos hp]
  linarith
theorem robin_log_abundancy_le_actual_proxy {n : Nat} (hn : Not (n = 0)) (H : Real) :
    Real.log (abundancy n) <= Real.eulerMascheroniConstant - Mertens.M +
      Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
        Real.log (n : Real) / (H * Real.log H) := by
  classical
  have hPrime (p : Nat) (hp : Membership.mem n.factorization.support p) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  have hM := robin_mertens_summand_sum_lower n.factorization.support
  have hHeight : Finset.sum n.factorization.support
      (fun p => (n.factorization p : Real) * Real.log p / (H * Real.log H)) =
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum n.factorization.support (fun p => 1 / (p : Real) - (Inv.inv (p : Real))^(n.factorization p + 1)) -
        Real.log (n : Real) / (H * Real.log H) := by
    rw [<- hHeight, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : Not (n.factorization p = 0) := Finsupp.mem_support_iff.mp hp
    rw [robinExponentLogProxy, if_neg hNe]
    ring
  linarith
theorem robin_log_abundancy_le_complete_prime_cost
    (hRH : RiemannHypothesis) {n : Nat} (hn : Not (n = 0))
    (hH : 20000 <= Real.log (n : Real)) :
    Real.log (abundancy n) - Real.eulerMascheroniConstant -
        Real.log (Real.log (Real.log (n : Real))) <=
      robinMertensWeightedScalar (Real.log (n : Real)) -
        Finset.sum (Nat.primesLE (Nat.floor (Real.log (n : Real) / 2)))
          (fun p => min (Real.log p / (Real.log (n : Real) * Real.log (Real.log (n : Real))))
            ((Inv.inv (p : Real))^2)) := by
  classical
  let H : Real := Real.log (n : Real)
  let S : Finset Nat := Union.union n.factorization.support (Nat.primesLE (Nat.floor H))
  have hHTwo : 2 <= H := by dsimp [H]; linarith
  have hPrime (p : Nat) (hp : Membership.mem S p) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with hLeft | hRight
    . exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hLeft)
    . exact Nat.prime_of_mem_primesLE hRight
  have hContains : forall p, Membership.mem (Nat.primesLE (Nat.floor H)) p -> Membership.mem S p :=
    fun p hp => Finset.mem_union_right _ hp
  have hProxy := robin_complete_exponent_proxy_bound hHTwo n.factorization S hPrime hContains
  have hSubset : n.factorization.support <= S := Finset.subset_union_left
  have hSumEq : Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) =
      Finset.sum S (fun p => robinExponentLogProxy H p (n.factorization p)) := by
    apply Finset.sum_subset hSubset
    intro p _ hp
    have hZero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [robinExponentLogProxy, hZero, if_pos rfl]
  rw [<- hSumEq] at hProxy
  have hArithmetic := robin_log_abundancy_le_actual_proxy hn H
  have hPrimeSum := nicolasPrimeReciprocalSum_eq hHTwo
  rw [robin_theta_tail_eq_psi_sub_prime_power hHTwo] at hPrimeSum
  unfold nicolasThetaError at hPrimeSum
  have hTail := robin_prime_power_sub_psi_tail_le_scalar hRH hH
  rw [Finset.sum_sub_distrib, <- Finset.sum_div, <- Chebyshev.theta_eq_sum_primesLE] at hProxy
  simp only [sub_div] at hPrimeSum
  change Real.log (abundancy n) - Real.eulerMascheroniConstant - Real.log (Real.log H) <=
    robinMertensWeightedScalar H -
      Finset.sum (Nat.primesLE (Nat.floor (H / 2)))
        (fun p => min (Real.log p / (H * Real.log H)) ((Inv.inv (p : Real))^2))
  change robinPrimePowerWeightedTail 1 H - robinPsiWeightedErrorIntegral 1 H <=
    robinMertensWeightedScalar H at hTail
  change Real.log (abundancy n) <= Real.eulerMascheroniConstant - Mertens.M +
    Finset.sum n.factorization.support (fun p => robinExponentLogProxy H p (n.factorization p)) +
      H / (H * Real.log H) at hArithmetic
  linarith
end
end Robin1984
end S_49

section S_50
namespace Robin1984
section
theorem robin_log_margin_lt_zero_of_RH
    (hRH : RiemannHypothesis) {n : Nat} (hn : Not (n = 0))
    (hH : 74500 <= Real.log (n : Real)) :
    Real.log (abundancy n) - Real.eulerMascheroniConstant -
        Real.log (Real.log (Real.log (n : Real))) < 0 := by
  have hArithmetic := robin_log_abundancy_le_complete_prime_cost hRH hn (by linarith : 20000 <= Real.log (n : Real))
  have hMertens := robinMertensWeightedScalar_lt_113_div_50 hH
  have hCost := robin_minimum_prime_cost_ge_large_scalar hRH hH
  linarith
theorem nativeRobinInequality_of_RH_large_log
    (hRH : RiemannHypothesis) {n : Nat} (hH : 74500 <= Real.log (n : Real)) :
    Robin1984.Core.NativeRobinInequality n := by
  have hn : Not (n = 0) := by
    intro hZero
    subst n
    norm_num at hH
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn
  have hHeightOne : 1 < Real.log (n : Real) := by linarith
  have hLogHeightPos := Real.log_pos hHeightOne
  have hMargin := robin_log_margin_lt_zero_of_RH hRH hn hH
  have hLog : Real.log (abundancy n) < Real.eulerMascheroniConstant +
      Real.log (Real.log (Real.log (n : Real))) := by nlinarith
  have hBoundPos : 0 < robinBoundRatio n := by
    unfold robinBoundRatio
    exact mul_pos (Real.exp_pos _) hLogHeightPos
  have hBoundLog : Real.log (robinBoundRatio n) = Real.eulerMascheroniConstant +
      Real.log (Real.log (Real.log (n : Real))) := by
    unfold robinBoundRatio
    rw [Real.log_mul (Real.exp_pos _).ne' hLogHeightPos.ne', Real.log_exp]
  apply (nativeRobinInequality_iff_abundancy_lt_bound hnPos).mpr
  apply (Real.log_lt_log_iff (abundancy_pos hnPos) hBoundPos).mp
  rwa [hBoundLog]
end
end Robin1984
end S_50


end WithAllFacts

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 hM hRH n hH
  letI : Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H1 := ⟨h1⟩
  letI : Fact OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R2_H1_R1_H3_R1.H2 := ⟨h2⟩
  letI : Fact (∃ M : ℝ,
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) (Set.Ioi 2) ∧
  MeasureTheory.IntegrableOn (fun y : ℝ => (Chebyshev.psi y - y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / y ^ 2) (Set.Ioi 3) ∧
  (∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ y in Set.Ioi x, (Chebyshev.theta y - y) * (1 + Real.log y) / (y ^ 2 * (Real.log y) ^ 2)) ∧
  Summable (fun p : ℕ => if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ∧
  (∑' p : ℕ, (if p.Prime then Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0)) =
    M - Real.eulerMascheroniConstant) := ⟨hM⟩
  exact Robin1984.nativeRobinInequality_of_RH_large_log hRH hH
