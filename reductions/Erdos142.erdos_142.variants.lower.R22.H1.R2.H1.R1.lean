import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R2

/-! A summable envelope for dyadic progression-free densities yields uniform reciprocal tails. -/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ b : ℕ → ℝ, Summable b →
    (∀ j : ℕ, (Erdos142.r k (2 ^ (j + 1)) : ℝ) ≤ (2 : ℝ) ^ j * b j) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ T : Finset ℕ,
      (∀ m ∈ T, M < m) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) →
      ∑ m ∈ T, (m : ℝ)⁻¹ ≤ ε

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C A c : ℝ, 0 < C ∧ 1 < A ∧ 0 < c ∧ ∀ N : ℕ, 3 ≤ N →
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

lemma eventually_decay_sq {A c L : ℝ} (hA : 1 < A) (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ x : ℝ in atTop, exp (-c * log (x * L) ^ A) * x ^ 2 ≤ 1 := by
  have ht : Tendsto (fun x : ℝ => log (x * L)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_mul_const hL)
  have hr := (tendsto_rpow_atTop (sub_pos.mpr hA)).comp ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_gt_atTop 0,
    ht.eventually_ge_atTop (-log L), hr.eventually_ge_atTop (4 / c)] with x hx htpos hshift hg
  let t := log (x * L)
  change 0 < t at htpos
  change -log L ≤ t at hshift
  change 4 / c ≤ t ^ (A - 1) at hg
  have hp : t ^ A = t ^ (A - 1) * t := by
    conv_lhs => rw [← sub_add_cancel A 1, rpow_add htpos, rpow_one]
  have hlog : log x + log L = t := (log_mul hx.ne' hL.ne').symm
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hg) htpos.le
  have hbound : -c * t ^ A + (log x + log x) ≤ 0 := by rw [hp]; nlinarith
  change exp (-c * t ^ A) * x ^ 2 ≤ 1
  calc
    _ = exp (-c * t ^ A + (log x + log x)) := by rw [exp_add, exp_add, exp_log hx, sq]
    _ ≤ exp 0 := exp_le_exp.mpr hbound
    _ = 1 := exp_zero

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2.H1 := by
  intro htail hdensity k hk
  obtain ⟨C, A, c, hC, hA, hc, hN⟩ := hdensity k hk
  let b (j : ℕ) : ℝ := if j = 0 then (r k 2 : ℝ) else
    2 * C * exp (-c * log (log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ A)
  apply htail k hk b
  · have hs : Summable (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply (hs.mul_left (2 * C)).of_norm_bounded_eventually_nat
    have ht : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually (eventually_decay_sq hA hc (log_pos (by norm_num : (1 : ℝ) < 2))),
      eventually_gt_atTop (0 : ℕ)] with j h hj
    have hlog : log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    change exp (-c * log (((j + 1 : ℕ) : ℝ) * log 2) ^ A) * _ ≤ 1 at h
    rw [← hlog] at h
    have hdiv := (le_div_iff₀ (show 0 < ((j + 1 : ℕ) : ℝ) ^ 2 by positivity)).mpr h
    change ‖b j‖ ≤ 2 * C * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)
    simp only [b, if_neg hj.ne']
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  · intro j
    by_cases hj : j = 0
    · subst j
      simp [b]
    · have hfour : 2 ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN (2 ^ (j + 1)) (by omega)
      simp only [b, if_neg hj]
      calc
        _ ≤ _ := h
        _ = _ := by push_cast; rw [pow_succ]; ring

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1
