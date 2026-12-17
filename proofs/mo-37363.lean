import OMAStatements.S_mo_37363
import Mathlib

namespace OMA.P37363
open MeasureTheory

noncomputable def h (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

lemma h_pos (x : ℝ) : 0 < h x := by unfold h; positivity

lemma h_le_one (x : ℝ) : h x ≤ 1 := by
  unfold h; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]

lemma h_cont : Continuous h := by
  unfold h; exact continuous_const.div (by fun_prop) (fun x => by positivity)

noncomputable def ff (x : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 - h x else if n = 1 then h x else 0

def gg (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma h_int (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable h μ :=
  (integrable_const (1 : ℝ)).mono' h_cont.aestronglyMeasurable
    (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (h_pos x)]; exact h_le_one x))

lemma cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    OMA.S_mo_37363.cost gg ff μ = 2 * ∫ x, h x ∂μ := by
  unfold OMA.S_mo_37363.cost
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.S_mo_37363.mixed, ff, gg]
    simp only [if_true, one_ne_zero, if_false, zero_add]
    rw [integral_sub (integrable_const 1) (h_int μ)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have : 0 ≤ ∫ x, h x ∂μ := integral_nonneg (fun x => (h_pos x).le)
    rw [show (1:ℝ) - (1 - ∫ x, h x ∂μ) = ∫ x, h x ∂μ by ring, zero_sub, abs_neg,
      abs_of_nonneg this]
    ring
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [OMA.S_mo_37363.mixed, ff, gg, show n ≠ 0 by omega, show n ≠ 1 by omega]

end OMA.P37363

open OMA.P37363 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro H
  have hg : OMA.S_mo_37363.IsProbSeq gg := by
    refine ⟨fun n => by unfold gg; split_ifs <;> norm_num, ?_⟩
    rw [tsum_eq_sum (s := Finset.range 1)]
    · simp [gg]
    · intro n hn; simp only [Finset.mem_range, not_lt] at hn; simp [gg, show n ≠ 0 by omega]
  have hf : ∀ x, OMA.S_mo_37363.IsProbSeq (ff x) := by
    intro x
    refine ⟨fun n => ?_, ?_⟩
    · unfold ff; split_ifs
      · linarith [h_le_one x]
      · exact (h_pos x).le
      · exact le_rfl
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [ff, Finset.sum_range_succ]
    · intro n hn; simp only [Finset.mem_range, not_lt] at hn
      simp [ff, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hc : ∀ n, Continuous (fun x => ff x n) := by
    intro n; unfold ff; split_ifs
    · exact continuous_const.sub h_cont
    · exact h_cont
    · exact continuous_const
  obtain ⟨μ, hμ, -, hmin⟩ := H gg ff hg hf hc
  have hI : 0 < ∫ x, h x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (h_pos x).le) (h_int μ)]
    have : Function.support h = Set.univ :=
      Set.eq_univ_of_forall (fun x => (h_pos x).ne')
    rw [this]; simp
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ∫ x, h x ∂μ)
  set ν : Measure ℝ := volume.restrict (Set.Icc (N:ℝ) (N + 1)) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν, Real.volume_Icc]⟩
  have hνac : ν ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have key := hmin ν this hνac
  rw [cost_eq, cost_eq] at key
  have hb : ∫ x, h x ∂ν ≤ 1 / (N:ℝ) := by
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (N:ℝ) (N + 1))
      (f := h) (C := 1 / (N:ℝ)) (by simp [Real.volume_Icc]) (by
        intro x hx
        rw [Real.norm_eq_abs, abs_of_pos (h_pos x)]
        unfold h
        apply one_div_le_one_div_of_le hNpos
        nlinarith [hx.1, sq_nonneg (x - 1)])
    rw [Real.volume_real_Icc] at this
    have h2 : max ((N:ℝ) + 1 - N) 0 = 1 := by norm_num
    rw [h2, mul_one] at this
    exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact this)
  have : 1 / (N:ℝ) < ∫ x, h x ∂μ := by
    have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hI] at hN; linarith
  linarith
