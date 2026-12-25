import OMAStatements.S_mo_450502
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_450502
open Set

theorem OMA.solution : type_of% @OMA.S_mo_450502.main := by
  intro t b₁ b₂ f g _ hlt hf hg ht s hs
  by_contra! hsg
  have hsub : Icc s t ⊆ Icc 0 t := fun _ hx => ⟨hs.1.trans hx.1, hx.2⟩
  have hfc : ContinuousOn f (Icc s t) :=
    fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc s t) :=
    fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hleast⟩ :=
    (isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hfc hgc)
      (fun _ hx => hx.1)).exists_isLeast
      ⟨t, right_mem_Icc.mpr hs.2, ht⟩
  have huI : u ∈ Icc s t := hu.1
  have hue : f u = g u := hu.2
  have hsu : s < u := lt_of_le_of_ne huI.1 (fun h => hsg.ne (h.symm ▸ hue))
  have hder := (hf u (hsub huI)).sub (hg u (hsub huI))
  have hneg : b₁ u (f u) - b₂ u (g u) < 0 := by
    rw [← hue]
    exact sub_neg.mpr (hlt u (f u))
  have hnear := (hder.hasDerivWithinAt (s := Iio u)).limsup_slope_le'
    (show u ∉ Iio u from lt_irrefl u) hneg
  obtain ⟨v, hv, hvslope⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT hsu) hnear)
  have hvpos : 0 < f v - g v := by
    change slope (f - g) u v < 0 at hvslope
    rw [slope_def_field] at hvslope
    change ((f v - g v) - (f u - g u)) / (v - u) < 0 at hvslope
    rw [sub_eq_zero.mpr hue, sub_zero] at hvslope
    exact lt_of_not_ge (fun h =>
      (not_lt_of_ge (div_nonneg_of_nonpos h (sub_nonpos.mpr hv.2.le))) hvslope)
  have hvc : ContinuousOn (fun x => f x - g x) (Icc s v) :=
    (hfc.sub hgc).mono (Icc_subset_Icc_right (hv.2.le.trans huI.2))
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hv.1.le hvc
    (show (0 : ℝ) ∈ Icc (f s - g s) (f v - g v) from
      ⟨sub_nonpos.mpr hsg.le, hvpos.le⟩)
  exact (not_le_of_gt (lt_of_le_of_lt hw.2 hv.2))
    (hleast ⟨⟨hw.1, hw.2.trans (hv.2.le.trans huI.2)⟩, sub_eq_zero.mp hwe⟩)
