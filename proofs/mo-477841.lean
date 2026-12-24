import OMAStatements.S_mo_477841
import Mathlib.Analysis.Normed.Group.Tannery

open OMA.S_mo_477841
open Filter Topology

namespace OMA.P_mo_477841

lemma pochSucc (a : ℂ) (n : ℕ) :
    pochhammer a (n + 1) = pochhammer a n * (a + n) :=
  Finset.prod_range_succ _ _

lemma halfFactorial (n : ℕ) :
    pochhammer (1 / 2) n * (n.factorial : ℂ) * 4 ^ n =
      ((2 * n).factorial : ℂ) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
      pochSucc, Nat.factorial_succ n, pow_succ]
    push_cast
    linear_combination (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1) * ih

noncomputable def cosTerm (w : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)

lemma halfTerm (w : ℂ) (n : ℕ) :
    (-w ^ 2 / 4) ^ n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) =
      cosTerm w n := by
  unfold cosTerm
  rw [div_pow, div_div, mul_comm ((4 : ℂ) ^ n), halfFactorial,
    ← neg_one_mul (w ^ 2), mul_pow, ← pow_mul]

noncomputable def scaledPoch (a : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹)

lemma scaledPoch_eq (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    scaledPoch a n = pochhammer a n * (a⁻¹) ^ n := by
  unfold scaledPoch pochhammer
  have hp : (∏ _j ∈ Finset.range n, a⁻¹) = (a⁻¹) ^ n := by
    rw [Finset.prod_const, Finset.card_range]
  rw [← hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [add_mul, mul_inv_cancel₀ ha]

lemma normalizedTerm (w a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    pochhammer a n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) *
        (-w ^ 2 / (4 * a)) ^ n = scaledPoch a n * cosTerm w n := by
  rw [← halfTerm, scaledPoch_eq a ha]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
  ring

lemma scaledPoch_bound (a : ℂ) (ha : 1 ≤ ‖a‖) (n : ℕ) :
    ‖scaledPoch a n‖ ≤ (n.factorial : ℝ) := by
  have hInv : ‖a⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one₀ (lt_of_lt_of_le zero_lt_one ha)]
    exact ha
  induction n with
  | zero => simp [scaledPoch]
  | succ n ih =>
    simp only [scaledPoch, Finset.prod_range_succ, norm_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ] at ih ⊢
    rw [mul_comm ((n : ℝ) + 1)]
    apply mul_le_mul ih _ (norm_nonneg _) (by positivity)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(n : ℂ) * a⁻¹‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by
        rw [norm_one, norm_mul, Complex.norm_natCast, add_comm 1]
        have hn : (0 : ℝ) ≤ n := by positivity
        exact add_le_add (mul_le_of_le_one_right hn hInv) le_rfl

lemma normalizedBound (w a : ℂ) (ha : 1 ≤ ‖a‖) (n : ℕ) :
    ‖scaledPoch a n * cosTerm w n‖ ≤ (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  unfold cosTerm
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, pow_mul]
  refine (mul_le_mul_of_nonneg_right (scaledPoch_bound a ha n) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    exact_mod_cast (show n.factorial * n.factorial ≤ (2 * n).factorial from by
      rw [two_mul]
      exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n n))
  calc
    _ = (‖w‖ ^ 2) ^ n * ((n.factorial : ℝ) * (n.factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)

lemma scaledPoch_tendsto (n : ℕ) :
    Tendsto (fun a : ℂ => scaledPoch a n) (Bornology.cobounded ℂ) (𝓝 1) := by
  unfold scaledPoch
  have h : Tendsto (fun a : ℂ => ∏ j ∈ Finset.range n, (1 + (j : ℂ) * a⁻¹))
      (Bornology.cobounded ℂ) (𝓝 (∏ _j ∈ Finset.range n, (1 : ℂ))) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℂ))).add
        ((Filter.tendsto_inv₀_cobounded (α := ℂ)).const_mul (j : ℂ))
  simpa only [Finset.prod_const_one] using h

end OMA.P_mo_477841

open OMA.P_mo_477841

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  have hcos : (∑' n, cosTerm w n) = Complex.cos w := (Complex.hasSum_cos w).tsum_eq
  constructor
  · simpa only [hyp0F1, halfTerm] using hcos
  · rw [← Metric.cobounded_eq_cocompact, ← hcos]
    have ha : ∀ᶠ a : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖a‖ :=
      eventually_cobounded_le_norm 1
    have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (‖w‖ ^ 2))
      (f := fun a n => scaledPoch a n * cosTerm w n) (g := cosTerm w)
      (fun n => by simpa only [one_mul] using (scaledPoch_tendsto n).mul_const (cosTerm w n))
      (ha.mono fun a h n => normalizedBound w a h n)
    refine ht.congr' (ha.mono fun a h => ?_)
    have hne : a ≠ 0 := by
      intro he
      norm_num [he] at h
    unfold hyp1F1
    exact tsum_congr fun n => (normalizedTerm w a hne n).symm
