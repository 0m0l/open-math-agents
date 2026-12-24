import OMAStatements.S_mo_186364

open Filter
open scoped Topology Asymptotics

namespace OMA.P_mo_186364

open OMA.S_mo_186364

private noncomputable def realTerm (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (n + 1) / (↑(n + 1) : ℝ) ^ 2

private lemma summable_realTerm {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Summable (realTerm x) := by
  have hgeom : Summable (fun n : ℕ => x ^ (n + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hx hx').mul_right x
  refine hgeom.of_nonneg_of_le (fun n => by unfold realTerm; positivity) (fun n => ?_)
  unfold realTerm
  have hden : (1 : ℝ) ≤ (↑(n + 1) : ℝ) ^ 2 := by
    have hcast : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  exact div_le_self (by positivity) hden

private lemma dilog_real (x : ℝ) :
    dilog (x : ℂ) = (↑(∑' n, realTerm x n) : ℂ) := by
  rw [dilog, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [realTerm]

private lemma coefficient_gap :
    0 < (dilog (1 / 2 : ℂ) - dilog ((1 / 2 : ℂ) ^ (2 : ℕ)) / 4).re := by
  let a : ℝ := 1 / 2
  let b : ℝ := 1 / 4
  have ha0 : 0 ≤ a := by norm_num [a]
  have hb0 : 0 ≤ b := by norm_num [b]
  have ha1 : a < 1 := by norm_num [a]
  have hb1 : b < 1 := by norm_num [b]
  have hba : b ≤ a := by norm_num [a, b]
  have hsumA := summable_realTerm ha0 ha1
  have hsumB := summable_realTerm hb0 hb1
  have hmono : (∑' n, realTerm b n) ≤ ∑' n, realTerm a n :=
    hsumB.tsum_le_tsum (fun n => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hb0 hba _) (sq_nonneg _)) hsumA
  have hpos : 0 < ∑' n, realTerm a n := by
    have hfirst := hsumA.le_tsum 0 (fun n _ => by unfold realTerm; positivity)
    exact lt_of_lt_of_le (by norm_num [realTerm, a]) hfirst
  have haC : (1 / 2 : ℂ) = (a : ℂ) := by norm_num [a]
  have hbC : (a : ℂ) ^ (2 : ℕ) = (b : ℂ) := by norm_num [a, b]
  rw [haC, hbC, dilog_real, dilog_real]
  change 0 < ((↑(∑' n, realTerm a n) : ℂ) - ↑(∑' n, realTerm b n) / (↑(4 : ℝ) : ℂ)).re
  simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re]
  linarith

private lemma prefactor_two_ne_zero : prefactor 2 1 (1 / 2) ≠ 0 := by
  unfold prefactor
  apply mul_ne_zero
  · apply Complex.cpow_ne_zero_iff.mpr
    left
    norm_num
  · apply Finset.prod_ne_zero_iff.mpr
    intro m _
    apply Complex.cpow_ne_zero_iff.mpr
    left
    simp only [one_pow, one_mul]
    norm_num

private lemma exponential_ratio {a b c d : ℂ} (hab : 0 < (a - b).re) :
    Tendsto (fun h : ℝ => (Complex.exp (a / (h : ℂ)) * c) /
      (Complex.exp (b / (h : ℂ)) * d)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbot : Tendsto (fun h : ℝ => (a - b).re * h⁻¹) (𝓝[<] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_pos hab).mpr tendsto_inv_nhdsLT_zero
  have h := (Real.tendsto_exp_atBot.comp hbot).mul
    (tendsto_const_nhds (x := ‖c / d‖) (f := 𝓝[<] (0 : ℝ)))
  simp only [zero_mul] at h
  refine h.congr (fun t => ?_)
  rw [mul_div_mul_comm, ← Complex.exp_sub, ← sub_div, norm_mul, Complex.norm_exp,
    Complex.div_ofReal_re]
  simp only [Function.comp_apply, div_eq_mul_inv]

private lemma leading_ratio :
    Tendsto (fun h : ℝ => leading 1 1 (1 / 2) h / leading 2 1 (1 / 2) h)
      (𝓝[<] (0 : ℝ)) (𝓝 0) := by
  unfold leading
  apply exponential_ratio
  norm_num only [Nat.cast_one, one_pow, div_one, pow_one, Nat.cast_ofNat]
  simpa only [show (2 : ℂ) ^ (2 : ℕ) = 4 by norm_num,
    show (1 / 2 : ℂ) ^ (2 : ℕ) = 1 / 4 by norm_num] using coefficient_gap

end OMA.P_mo_186364

open OMA.S_mo_186364 OMA.P_mo_186364

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186364.main) := by
  intro claim
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]
  -- The two choices of N leave the infinite product identical.
  obtain ⟨e₁, he₁, h₁⟩ := claim 1 1 (1 / 2) (by decide) (one_pow _) hz
  obtain ⟨e₂, he₂, h₂⟩ := claim 2 1 (1 / 2) (by decide) (one_pow _) hz
  have hleft : Tendsto (fun h : ℝ => h) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hlim₁ : Tendsto (fun h => 1 + e₁ h) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (he₁.trans_tendsto hleft)
  have hlim₂ : Tendsto (fun h => 1 + e₂ h) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (he₂.trans_tendsto hleft)
  have hlim₀ : Tendsto (fun h => 1 + e₂ h) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hratio : Tendsto (fun h => (leading 1 1 (1 / 2) h / leading 2 1 (1 / 2) h) *
        (1 + e₁ h)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using leading_ratio.mul hlim₁
    refine hratio.congr' ?_
    filter_upwards [h₁, h₂] with h heq₁ heq₂
    have hne : leading 2 1 (1 / 2) h ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) prefactor_two_ne_zero
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hne).mpr
    rw [mul_comm (1 + e₂ h), ← heq₂, ← heq₁]
  exact zero_ne_one (tendsto_nhds_unique hlim₀ hlim₂)
