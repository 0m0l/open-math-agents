import OMAStatements.S_mo_254671
import Mathlib.Analysis.Normed.Group.Uniform

open MeasureTheory Set OMA.S_mo_254671
open scoped ENNReal

private lemma sum_finite {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedVariationOn f S) (hg : BoundedVariationOn g S) :
    BoundedVariationOn (fun x => f x + g x) S := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩ :
    eVariationOn f S + eVariationOn g S ≠ ∞) ?_
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := f) (n := n) hu hs)
    (eVariationOn.sum_le (f := g) (n := n) hu hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_254671.main := by
  intro Ω m P _ F T c b hb X hx Y
  obtain ⟨M,D,τ,he,hm,hc,hd,hmono,hstop,ht,hmg⟩ := hx
  have eq : Y = c • M + (c • D + b) := by
    funext t ω
    simp [Y, he, mul_add, add_assoc]
  have cont (ω : Ω) : Continuous (fun t => Y t ω) := by
    rw [eq]
    exact (continuous_const.mul (hc ω)).add
      ((continuous_const.mul (hd.2.1 ω)).add (hb.2.1 ω))
  have adapt : StronglyAdapted F Y := by
    rw [eq]
    exact (hm.smul c).add ((hd.1.smul c).add hb.1)
  refine ⟨adapt.isStronglyProgressive_of_continuous cont,
    fun ω => ((cont ω).pow 2).integrableOn_Icc, c • M, c • D + b, τ, eq,
    hm.smul c, fun ω => continuous_const.mul (hc ω), ?_, hmono, hstop, ht, ?_⟩
  · refine ⟨(hd.1.smul c).add hb.1,
      fun ω => (continuous_const.mul (hd.2.1 ω)).add (hb.2.1 ω), ?_⟩
    intro ω
    have const : BoundedVariationOn (fun _ : ℝ => c) (Icc 0 T) := by
      unfold BoundedVariationOn
      rw [eVariationOn.constant_on (by rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩; rfl)]
      exact ENNReal.zero_ne_top
    exact sum_finite (const.mul (hd.2.2 ω)) (hb.2.2 ω)
  · intro n
    rw [stoppedProcess_const_smul]
    exact (hmg n).smul c
