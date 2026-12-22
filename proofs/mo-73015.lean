import OMAStatements.S_mo_73015
import Mathlib

namespace OMA.P_mo_73015
open OMA.S_mo_73015

theorem pw (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hx : m = x
  · subst hx; simp [quadraticTaylor]
  obtain ⟨x', hx', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx
    (hg.contDiffOn.of_le (by exact_mod_cast le_top))
  have hu := uniqueDiffOn_uIcc hx
  have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
  have hD : ∀ k : ℕ, iteratedDerivWithin k g (Set.uIcc m x) m = iteratedDeriv k g m := fun k =>
    iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by exact_mod_cast le_top)).contDiffAt) hm
  have hT : taylorWithinEval g 2 (Set.uIcc m x) m x = quadraticTaylor g m x := by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, hD]
    simp [quadraticTaylor, iteratedDeriv_one]
    ring
  rw [hT] at h
  rw [h]
  have hb := hM x' (Set.Ioo_subset_Icc_self hx')
  rw [abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  have : 0 ≤ |x - m| ^ 3 := by positivity
  rw [abs_sub_comm] at this ⊢
  nlinarith

end OMA.P_mo_73015

open MeasureTheory OMA.S_mo_73015 in
theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM m
  have hXi : Integrable X μ := hX.integrable (by norm_num)
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hgm : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hTi : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    simp only [quadraticTaylor]
    have h2 : Integrable (fun ω => (X ω - m) ^ 2) μ := (hX2.sub (memLp_const m)).integrable_sq
    exact ((integrable_const _).add ((hXi.sub (integrable_const m)).const_mul _)).add
      (h2.const_mul _)
  have hC : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have h3 : MemLp (X - fun _ => m) ((3 : ℕ) : ENNReal) μ := by
      have := hX.sub (memLp_const m)
      exact_mod_cast this
    have := h3.integrable_norm_pow (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hpw : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 :=
    hM.mono fun ω h => OMA.P_mo_73015.pw g hg m (X ω) M h
  have hdiff : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ :=
    Integrable.mono' (hC.const_mul (M / 6)) (hgm.sub hTi.aestronglyMeasurable)
      (hpw.mono fun ω h => by rwa [Real.norm_eq_abs])
  have hgi : Integrable (fun ω => g (X ω)) μ :=
    (hdiff.add hTi).congr (ae_of_all _ fun ω => by simp)
  rw [← integral_sub hgi hTi, ← integral_const_mul]
  calc |∫ ω, g (X ω) - quadraticTaylor g m (X ω) ∂μ|
      ≤ ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ := integral_mono_ae hdiff.abs (hC.const_mul _) hpw
