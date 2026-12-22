import OMAStatements.S_mo_332575
import Mathlib

open Filter Topology OMA.S_mo_332575

namespace P_mo_332575

lemma reebF_eq : reebF = fun y => -Real.log (1 - y ^ 2) := by
  funext y
  simp only [reebF, Real.log_abs]

lemma hasDerivAt_inner (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
  have h := (hasDerivAt_pow 2 x).const_sub 1
  simpa using h

lemma deriv_reebF {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv reebF x = 2 * x / (1 - x ^ 2) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [reebF_eq]
  have h2 : HasDerivAt (fun y : ℝ => -Real.log (1 - y ^ 2)) (-(-(2 * x) / (1 - x ^ 2))) x :=
    ((hasDerivAt_inner x).log hpos.ne').neg
  rw [h2.deriv]
  ring

/-- The derivative of `1 / f'` in closed form. -/
noncomputable def D (x : ℝ) : ℝ := ((-(2 * x)) * (2 * x) - (1 - x ^ 2) * 2) / (2 * x) ^ 2

lemma deriv_g {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    deriv (fun y => 1 / deriv reebF y) x = D x := by
  have heq : (fun y => 1 / deriv reebF y) =ᶠ[𝓝 x] fun y => (1 - y ^ 2) / (2 * y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [deriv_reebF hy, one_div_div]
  rw [heq.deriv_eq]
  have hden : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / (2 * y)) (D x) x :=
    (hasDerivAt_inner x).div hden (by simpa using hx0)
  exact h.deriv

lemma D_tendsto (a : ℝ) (ha : a ^ 2 = 1) : Tendsto D (𝓝 a) (𝓝 (-1)) := by
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hc : ContinuousAt D a := by
    unfold D
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using ha0
  have hv : D a = -1 := by
    unfold D
    have h4 : (2 * a) ^ 2 = 4 := by rw [mul_pow, ha]; norm_num
    rw [h4]
    nlinarith [ha]
  simpa [hv] using hc.tendsto

end P_mo_332575

open P_mo_332575 in
theorem OMA.solution : type_of% @OMA.S_mo_332575.main := by
  have hlog : Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝[<] 1) (𝓝[≠] 0) ∧
      Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝[>] (-1)) (𝓝[≠] 0) := by
    constructor
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
          (continuous_const.sub (continuous_pow 2)).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [hx.1, hx.2]
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝 (-1)) (𝓝 (1 - (-1) ^ 2)) :=
          (continuous_const.sub (continuous_pow 2)).tendsto (-1)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [hx.1, hx.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reebF_eq]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hlog.1)
  · rw [reebF_eq]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hlog.2)
  · refine ((D_tendsto 1 (by norm_num)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact (deriv_g ⟨by linarith [hx.1], hx.2⟩ hx.1.ne').symm
  · refine ((D_tendsto (-1) (by norm_num)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact (deriv_g ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne).symm
