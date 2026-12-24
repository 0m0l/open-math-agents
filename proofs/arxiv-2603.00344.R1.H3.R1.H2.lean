import OMAReductions.R_arxiv_2603_00344_R1_H3_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1_H3_R1.H2 := by
  rintro f g hf ⟨⟨z,hz,hz1,hf',hg'⟩,c,hc,hl⟩
  let S (x : ℝ) := {t : ℝ | 0 ≤ t ∧ ∃ w : ℝ, 0 ≤ w ∧ w < 1 ∧
    Real.exp t * f w ≤ w ∧ Real.exp ((1+x^2)*t) * g w ≤ 1}
  let θ (x : ℝ) := sSup (S x)
  have ex (x : ℝ) : ∃ t ∈ S x, 0 < t := by
    have hu : Continuous (fun t => Real.exp t * f z) := by fun_prop
    have hv : Continuous (fun t => Real.exp ((1+x^2)*t) * g z) := by fun_prop
    have a : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.exp t * f z < z :=
      hu.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hf'))
    have b : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.exp ((1+x^2)*t) * g z < 1 :=
      hv.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hg'))
    obtain ⟨t,ht,hu,hv⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (a.and b)).exists
    exact ⟨t,⟨ht.le,z,hz,hz1,hu.le,hv.le⟩,ht⟩
  have ne (x) : (S x).Nonempty := (ex x).imp fun _ h => h.1
  have ub (x : ℝ) : Real.log (1/c) * (1+x^2)⁻¹ ∈ upperBounds (S x) := by
    rintro t ⟨ht,w,hw,hw1,h1,h2⟩
    have lw := hl w hw hw1 ((le_mul_of_one_le_left (hf w hw)
      (Real.one_le_exp_iff.mpr ht)).trans h1)
    have r := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hc).mpr
      ((mul_le_mul_of_nonneg_left lw (Real.exp_pos _).le).trans h2))
    rw [Real.log_exp,mul_comm] at r
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact r
  have bd (x) : BddAbove (S x) := ⟨_,ub x⟩
  have pos (x) : 0 < θ x := by
    obtain ⟨t,ht,hp⟩ := ex x
    exact hp.trans_le (le_csSup (bd x) ht)
  have mono : Antitone (fun x : ℝ => θ (max x 0)) := by
    intro x y h
    apply csSup_le (ne _)
    rintro t ⟨ht,w,hw,hw1,h1,h2⟩
    apply le_csSup (bd _)
    refine ⟨ht,w,hw,hw1,h1,?_⟩
    have lw := hl w hw hw1 ((le_mul_of_one_le_left (hf w hw)
      (Real.one_le_exp_iff.mpr ht)).trans h1)
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (pow_le_pow_left₀ (le_max_right x 0) (max_le_max_right _ h) 2) _) ht)) (hc.le.trans lw)) h2
  have mθ : Measurable θ := by
    have e : θ = fun x => θ (max |x| 0) := by
      funext x
      simp [θ,S,max_eq_left (abs_nonneg x),sq_abs]
    exact e.symm ▸ mono.measurable.comp measurable_abs
  have int : Integrable θ volume := by
    apply (integrable_inv_one_add_sq.const_mul (Real.log (1/c))).mono' mθ.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (pos x)]
    exact csSup_le (ne _) (ub x)
  apply (integral_pos_iff_support_of_nonneg (fun x => (pos x).le)
    (int.integrableOn (s := Set.Ici 0))).mpr
  rw [show Function.support θ = Set.univ from Set.eq_univ_of_forall (fun x => (pos x).ne'),
    Measure.restrict_apply_univ,Real.volume_Ici]
  exact ENNReal.zero_lt_top
