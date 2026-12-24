import OMAStatements.S_mo_124903

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω 𝓕 P inst 𝓕₁ _hsub D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hui : UnifIntegrable D 1 P := by
    intro ε hε
    have hpos : 0 < ENNReal.ofReal ε / C :=
      ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.coe_ne_top
    obtain ⟨δ, hδ, hsmall⟩ :=
      exists_eLpNorm_indicator_le (μ := P) (p := 2) (by norm_num) (1 : ℝ) hpos.ne'
    refine ⟨δ, by exact_mod_cast hδ, ?_⟩
    intro n s hs hPs
    rw [ENNReal.ofReal_coe_nnreal] at hPs
    have heq : s.indicator (D n) = (s.indicator fun _ => (1 : ℝ)) • D n := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq]
    have hm : AEStronglyMeasurable[𝓕] (s.indicator fun _ => (1 : ℝ)) P :=
      (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
    exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      (hD n).aestronglyMeasurable hm).trans
        ((mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans (ENNReal.mul_le_of_le_div (hsmall s hPs)))
  have hconv := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hD n).aestronglyMeasurable) (hd.mono_exponent h12) hui hlim
  apply (eLpNorm_eq_zero_iff integrable_condExp.aestronglyMeasurable one_ne_zero).mp
  refine le_antisymm (ge_of_tendsto' hconv fun n => ?_) zero_le
  have heq : P[D n - d | 𝓕₁] =ᵐ[P] -P[d | 𝓕₁] := by
    refine (condExp_sub ((hD n).integrable h12) (hd.integrable h12) 𝓕₁).trans ?_
    filter_upwards [hmean n] with x hx
    simp only [Pi.sub_apply, hx, Pi.zero_apply, zero_sub, Pi.neg_apply]
  calc
    eLpNorm (P[d | 𝓕₁]) 1 P = eLpNorm (-P[d | 𝓕₁]) 1 P := (eLpNorm_neg _ _ _).symm
    _ = eLpNorm (P[D n - d | 𝓕₁]) 1 P := eLpNorm_congr_ae heq.symm
    _ ≤ eLpNorm (D n - d) 1 P := eLpNorm_one_condExp_le_eLpNorm _
