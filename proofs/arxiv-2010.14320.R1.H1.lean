import OMAReductions.R_arxiv_2010_14320_R1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1.H1 := by
  intro μ hμ g δ hδ
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Y := fun (i : ℕ) (z : ℕ → ℂ) => g (z i)
  have hg := g.continuous.measurable
  have mp (i : ℕ) : MeasurePreserving (fun z : ℕ → ℂ => z i) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hind : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => ⇑g) (fun _ => hg)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((mp i).hasLaw.identDistrib (mp 0).hasLaw).comp hg
  have hint : Integrable (Y 0) P := (mp 0).integrable_comp_of_integrable (g.integrable μ)
  have he : (∫ z, Y 0 z ∂P) = ∫ w, g w ∂μ := by
    exact (integral_map (mp 0).measurable.aemeasurable
      (hg.stronglyMeasurable.aestronglyMeasurable (μ := P.map (fun z => z 0)))).symm.trans
      (by rw [(mp 0).map_eq]; rfl)
  have hs := strong_law_ae_real Y hint (fun _ _ h => hind.indepFun h) hid
  rw [he] at hs
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun z => (∑ i ∈ range n, Y i z) / (n:ℝ)) P := by
    apply Measurable.aestronglyMeasurable
    unfold Y
    fun_prop
  have hv := tendstoInMeasure_of_tendsto_ae (g := fun _ => ∫ w, g w ∂μ) hm hs
  simpa only [Real.dist_eq] using tendstoInMeasure_iff_dist.mp hv δ hδ
