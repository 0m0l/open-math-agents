import OMAStatements.S_mo_492461

open OMA.S_mo_492461
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA

lemma truncBoundaryTrace {n : ℕ} {U : Set (E n)} [IsFiniteMeasure (surface U)]
    {f F : E n → ℝ} (hF : Trace U f F) (k : ℝ) :
    Trace U (fun x => max (f x) k) (fun x => max (F x) k) := by
  refine ⟨hF.1.sup (memLp_const k), ?_⟩
  filter_upwards [hF.2] with x hx
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx δ hδ)
    (fun _ => zero_le) ?_
  intro r
  apply ENNReal.div_le_div_right _ _
  apply measure_mono
  rintro y ⟨hy, hbad⟩
  exact ⟨hy, lt_of_lt_of_le hbad (abs_max_sub_max_le_abs (f y) (F x) k)⟩

lemma h1ConstantOne {n : ℕ} {U : Set (E n)} (hU : Bornology.IsBounded U) :
    H1 U (fun _ => 1) := by
  let _ : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (hU.measure_lt_top (μ := volume)).ne
  refine ⟨fun _ => 1, EventuallyEq.rfl, memLp_const 1, ?_⟩
  intro i
  constructor
  · simpa only [deriv_const] using
      (memLp_const (μ := volume.restrict U) (p := 2) (0 : ℝ))
  · exact Eventually.of_forall fun _ a b _ => by
      unfold AbsolutelyContinuousOnInterval
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ × (ℕ → ℝ × ℝ) => (0 : ℝ)) _ (𝓝 0))

lemma traceConstantOne {n : ℕ} {U : Set (E n)} [IsFiniteMeasure (surface U)] :
    Trace U (fun _ => 1) (fun _ => 1) := by
  refine ⟨memLp_const 1, Eventually.of_forall fun x δ hδ => ?_⟩
  simp [hδ.not_gt]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_492461.main := by
  intro n _ U _ hU _ hfinite f F c ε _ _ _ hF _
  let _ : IsFiniteMeasure (surface U) := hfinite
  let G : E n → ℝ := fun x => max (F x) (c + ε)
  have hG := OMA.truncBoundaryTrace hF (c + ε)
  refine ⟨hG, ?_⟩
  constructor
  · intro hp
    have hGF : (∫ x, G x ∂surface U) ≤ ∫ x, F x ∂surface U := by
      simpa only [mul_one] using hp (fun _ => 1) (fun _ => 1)
        (OMA.h1ConstantOne hU) OMA.traceConstantOne
    have hle : F ≤ᵐ[surface U] G := Eventually.of_forall fun x => le_max_left _ _
    have hFi := hF.1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hGi := hG.1.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq := (integral_eq_iff_of_ae_le hFi hGi hle).mp
      (le_antisymm (integral_mono_ae hFi hGi hle) hGF)
    filter_upwards [heq] with x hx
    exact (le_max_right (F x) (c + ε)).trans_eq hx.symm
  · intro hle h H _ _
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hle] with x hx
    rw [max_eq_left hx]

