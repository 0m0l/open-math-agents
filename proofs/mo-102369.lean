import OMAStatements.S_mo_102369
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open OMA.S_mo_102369
open MeasureTheory Filter

namespace OMA.P_mo_102369

theorem epoch_convergence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ)
    (hs : (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≠ ⊤)
    (he : Tendsto ε atTop (nhds 0)) (hd : Tendsto δ atTop (nhds 0))
    (hb : ∀ i, |I_mol i - I| ≤ δ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I) := by
  filter_upwards [ae_eventually_notMem (μ := μ)
    (s := fun i => {ω | ε i < |X i ω - I_mol i|}) hs] with ω hω
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun i => ε i + δ i) atTop (nhds 0) := by
    simpa only [add_zero] using he.add hd
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [hω] with i hi
  change ¬ ε i < |X i ω - I_mol i| at hi
  calc
    dist (X i ω) I ≤ dist (X i ω) (I_mol i) + dist (I_mol i) I := dist_triangle _ _ _
    _ ≤ ε i + δ i := by
      simpa only [Real.dist_eq] using add_le_add (le_of_not_gt hi) (hb i)

end OMA.P_mo_102369

theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  constructor
  · intro Ω _ μ X I_mol I ε δ hs he hd hb
    exact OMA.P_mo_102369.epoch_convergence μ X I_mol I ε δ hs he hd hb
  · intro Ω _ μ X I_mol I ε δ h he hd hb
    refine OMA.P_mo_102369.epoch_convergence μ X I_mol I ε δ ?_ he hd hb
    have hs : Summable (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) 1).2
          (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))
    have hn (i : ℕ) : 0 ≤ (((i : ℝ) + 1) ^ 2)⁻¹ :=
      inv_nonneg.mpr (sq_nonneg _)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
