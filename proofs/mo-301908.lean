import OMAStatements.S_mo_301908
import Mathlib
open OMA.S_mo_301908 Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_301908.main := by
  rintro x ⟨c,hc,ha,hb,hd,K,hK⟩
  let d := (x.b-x.a)/2
  have dp : 0 < d := by dsimp [d]; linarith [x.ordered]
  have hgap : ∀ᶠ t in 𝓝 (0:ℝ), d < x.b - (c t).a := by
    apply (continuousAt_const.sub ha).tendsto.eventually (Ioi_mem_nhds _)
    aesop
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd
  have hs := hsl.eventually (Ioi_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have hk : ∀ᶠ t in 𝓝 (0:ℝ), K*t < d^2/2 := by
    apply (continuousAt_const.mul continuousAt_id).tendsto.eventually (Iio_mem_nhds _)
    simp [sq_pos_of_pos dp]
  have hn : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
    filter_upwards [hs.filter_mono hn, hgap.filter_mono nhdsWithin_le_nhds, hk.filter_mono nhdsWithin_le_nhds, hK.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hg hsmall hcost hpos
    change 0 < t at hpos
    simp [slope, hc, div_eq_inv_mul, smul_eq_mul] at ht
    rcases hcost with ⟨u,v,w,z,hu,hv,hw,hz,h1,_,h2,_,hcost⟩
    have hmass : t/2 < (c t).p-x.p := by
      have hh := mul_lt_mul_of_pos_left ht hpos
      field_simp [ne_of_gt hpos] at hh
      linarith
    have hwd : w*d^2 ≤ w*(x.b-(c t).a)^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x.b-(c t).a-d)]) hw
    have hcross : w*d^2 ≤ K*t^2 := by nlinarith [mul_nonneg hu (sq_nonneg (x.a-(c t).a)), mul_nonneg hv (sq_nonneg (x.a-(c t).b)), mul_nonneg hz (sq_nonneg (x.b-(c t).b))]
    nlinarith [mul_lt_mul_of_pos_right (show t/2 < w by linarith) (sq_pos_of_pos dp), mul_lt_mul_of_pos_right hsmall hpos]
  exact H.exists.elim (fun _ h => h)
