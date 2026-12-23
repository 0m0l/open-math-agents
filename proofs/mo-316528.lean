import OMAStatements.S_mo_316528

namespace OMA.S_mo_316528

open MeasureTheory
open scoped ENNReal

theorem selected_hit_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → Submodule ℤ (Space n)) (hmean : BallMean μ L)
    (c : Space n) {r : ℝ} (hr : 0 < r) (u : Ω → Space n) (hu : Measurable u)
    (hL : ∀ ω, u ω ∈ L ω) :
    μ {ω | u ω ≠ 0 ∧ dist (u ω) c ≤ r} ≤ (ENNReal.ofReal r)^n := by
  let s := {ω | u ω ≠ 0 ∧ dist (u ω) c ≤ r}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun hu measurable_const).compl.inter
      (measurableSet_le (hu.dist measurable_const) measurable_const)
  change μ s ≤ _
  rw [← hmean c r hr, ← lintegral_indicator_one hs]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
    let v : L ω := ⟨u ω, hL ω⟩
    change 1 ≤ Measure.count {z : L ω | (z : Space n) ≠ 0 ∧ dist (z : Space n) c ≤ r}
    rw [← Measure.count_singleton v]
    exact measure_mono (Set.singleton_subset_iff.mpr hω)
  · simp [Set.indicator_of_notMem hω]

theorem exceptional_fraction_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) {A : ℝ≥0∞}
    (hA : (∫⁻ ω, f ω ∂μ) ≤ A) {η : ℝ} (hη : 0 < η) :
    μ {ω | ENNReal.ofReal η ≤ f ω} ≤ A / ENNReal.ofReal η := by
  exact (meas_ge_le_lintegral_div hf.aemeasurable
    (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans
      (by gcongr)

theorem cell_volume {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (q : Space n → Space n) (hq : Measurable q) (hmem : ∀ x, q x ∈ L)
    (htrans : ∀ (z : L) (x : Space n), q ((z : Space n) + x) = (z : Space n) + q x) :
    volume {x | q x = 0} = MeasureTheory.addCovolume L (Space n) volume := by
  have hf : IsAddFundamentalDomain L {x | q x = 0} volume := by
    apply IsAddFundamentalDomain.mk' (hq (measurableSet_singleton 0) |>.nullMeasurableSet)
    intro x
    let a : L := ⟨-q x, L.neg_mem (hmem x)⟩
    refine ⟨a, ?_, ?_⟩
    · change q ((a : Space n) + x) = 0
      rw [htrans]
      exact neg_add_cancel _
    · intro z hz
      change q ((z : Space n) + x) = 0 at hz
      rw [htrans] at hz
      exact Subtype.ext (eq_neg_of_add_eq_zero_left hz)
  have : MeasurableVAdd L (Space n) := (inferInstance : MeasurableVAdd L.toAddSubgroup (Space n))
  have : VAddInvariantMeasure L (Space n) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space n) volume)
  exact (hf.covolume_eq_volume volume).symm

theorem ballLaw_prob (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (ballLaw n R) := by
  constructor
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne]

theorem ballLaw_ae_mem (n : ℕ) (R : ℝ) :
    ∀ᵐ x ∂ballLaw n R, x ∈ Metric.ball 0 R :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

theorem ballLaw_cell_le (n : ℕ) {R : ℝ} (hR : 0 < R) (C : Set (Space n))
    (hC : volume C ≤ volume (Metric.ball (0 : Space n) 1)) :
    ballLaw n R C ≤ ((ENNReal.ofReal R)^n)⁻¹ := by
  let V := volume (Metric.ball (0 : Space n) 1)
  have hpos : V ≠ 0 := (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hfin : V ≠ ⊤ := measure_ball_lt_top.ne
  have hvol : volume (Metric.ball (0 : Space n) R) = (ENNReal.ofReal R)^n * V := by
    rw [Measure.addHaar_ball_of_pos volume _ hR, ENNReal.ofReal_pow hR.le, finrank_euclideanSpace_fin]
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, hvol]
  calc
    _ ≤ ((ENNReal.ofReal R)^n * V)⁻¹ * V :=
      mul_le_mul_right ((Measure.restrict_le_self C).trans hC) _
    _ = _ := by
      rw [ENNReal.mul_inv (Or.inr hfin) (Or.inr hpos), mul_assoc, ENNReal.inv_mul_cancel hpos hfin, mul_one]

theorem slice_swap {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Ω × X)) (hS : MeasurableSet S) :
    (∫⁻ ω, ν {x | (ω,x) ∈ S} ∂μ) = ∫⁻ x, μ {ω | (ω,x) ∈ S} ∂ν :=
  (Measure.prod_apply hS).symm.trans (Measure.prod_apply_symm hS)

theorem slice_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Ω × X)) (hS : MeasurableSet S) {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, μ {ω | (ω,x) ∈ S} ≤ b) :
    (∫⁻ ω, ν {x | (ω,x) ∈ S} ∂μ) ≤ b := by
  rw [slice_swap μ ν S hS]
  simpa using lintegral_mono_ae h

private theorem radial_measurable (n : ℕ) : Measurable (radial (n := n)) := by
  unfold radial
  fun_prop

private theorem radial_small {n : ℕ} {x : Space n} (h : ‖x‖ < 1) : radial x = x := by
  have hz : ⌊‖x‖ / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩
  by_cases hx : x = 0
  · simp [hx, radial]
  · simp [radial, hz, norm_ne_zero_iff.mpr hx]

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem fraction_of_mean (μ : Measure Ω) (R : ℝ) (hR : 0 < R)
    (S : Set (Ω × Space n)) (hs : MeasurableSet S) {b : ℝ≥0∞}
    (hb : (∫⁻ ω, ballLaw n R {x | (ω,x) ∈ S} ∂μ) ≤ b) : FractionBound μ R S b := by
  let := ballLaw_prob n hR
  exact ⟨hb, fun _ hη => exceptional_fraction_le μ _ (measurable_measure_prodMk_left hs) hb hη⟩

private theorem inner_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Rounding n Ω)
    (hm : BallMean μ q.lattice) (R : ℝ) (hR : 0 < R) (h1 : R < 1) :
    FractionBound μ R {z | radial z.2 ≠ q.remainder z.1 z.2} ((ENNReal.ofReal R)^n) := by
  let S : Set (Ω × Space n) := {z | radial z.2 ≠ q.remainder z.1 z.2}
  have hs : MeasurableSet S := (measurableSet_eq_fun ((radial_measurable n).comp measurable_snd)
    (measurable_snd.sub q.measurable)).compl
  let := ballLaw_prob n hR
  apply fraction_of_mean μ R hR S hs
  apply slice_bound μ _ S hs
  filter_upwards [ballLaw_ae_mem n R] with x hx
  have hn : ‖x‖ < R := by simpa using hx
  have hu : Measurable (fun ω => q.point ω x) :=
    q.measurable.comp (show Measurable (fun ω : Ω => (ω,x)) by fun_prop)
  apply le_trans _ (selected_hit_le μ q.lattice hm x hR _ hu (fun ω => q.member ω x))
  apply measure_mono
  intro ω hw
  change radial x ≠ q.remainder ω x at hw
  refine ⟨fun hz => hw (by simp [Rounding.remainder, hz, radial_small (hn.trans h1)]), ?_⟩
  rw [dist_comm]
  exact (q.nearest ω x 0 (q.lattice ω).zero_mem).trans (by simpa using hn.le)

private theorem outer_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Rounding n Ω)
    (hm : BallMean μ q.lattice) (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε)
    (g : Space n → Space n) (hg : Measurable g) :
    FractionBound μ R {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
      (((ENNReal.ofReal R)^n)⁻¹ + (ENNReal.ofReal ε)^n) := by
  let S : Set (Ω × Space n) := {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
  let T : Set (Ω × Space n) := {z | q.point z.1 z.2 ≠ 0 ∧ dist (q.point z.1 z.2) (z.2 - g z.2) ≤ ε}
  have hs : MeasurableSet S := measurableSet_lt ((hg.comp measurable_snd).dist
    (measurable_snd.sub q.measurable)) measurable_const
  have ht : MeasurableSet T := (measurableSet_eq_fun q.measurable measurable_const).compl.inter
    (measurableSet_le (q.measurable.dist (measurable_snd.sub (hg.comp measurable_snd))) measurable_const)
  have hpos : 0 < R := zero_lt_one.trans hR
  let := ballLaw_prob n hpos
  have htmean : (∫⁻ ω, ballLaw n R {x | (ω,x) ∈ T} ∂μ) ≤ (ENNReal.ofReal ε)^n := by
    apply slice_bound μ _ T ht
    apply Filter.Eventually.of_forall
    intro x
    apply selected_hit_le μ q.lattice hm (x - g x) hε (fun ω => q.point ω x)
    · exact q.measurable.comp (show Measurable (fun ω : Ω => (ω,x)) by fun_prop)
    · exact fun ω => q.member ω x
  have hcell (ω : Ω) : ballLaw n R {x | q.point ω x = 0} ≤ ((ENNReal.ofReal R)^n)⁻¹ := by
    let := q.discrete ω
    let := q.fullRank ω
    apply ballLaw_cell_le n hpos
    have hq : Measurable (q.point ω) :=
      q.measurable.comp (show Measurable (fun x : Space n => (ω,x)) by fun_prop)
    exact ((cell_volume (q.lattice ω) (q.point ω) hq (q.member ω) (q.translate ω)).trans (q.covolume ω)).le
  have heach (ω : Ω) : ballLaw n R {x | (ω,x) ∈ S} ≤
      ((ENNReal.ofReal R)^n)⁻¹ + ballLaw n R {x | (ω,x) ∈ T} := by
    apply le_trans _ (add_le_add_left (hcell ω) _)
    apply le_trans _ (measure_union_le {x | q.point ω x = 0} {x | (ω,x) ∈ T})
    apply measure_mono
    intro x hx
    by_cases hz : q.point ω x = 0
    · exact Or.inl hz
    · refine Or.inr ⟨hz, ?_⟩
      change dist (g x) (x - q.point ω x) < ε at hx
      have heq : dist (q.point ω x) (x - g x) = dist (g x) (x - q.point ω x) := by
        simp only [dist_eq_norm]
        congr 1
        abel
      exact heq ▸ hx.le
  apply fraction_of_mean μ R hpos S hs
  calc
    _ ≤ ∫⁻ ω, ((ENNReal.ofReal R)^n)⁻¹ + ballLaw n R {x | (ω,x) ∈ T} ∂μ := lintegral_mono heach
    _ = ((ENNReal.ofReal R)^n)⁻¹ + ∫⁻ ω, ballLaw n R {x | (ω,x) ∈ T} ∂μ := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := add_le_add_right htmean _

end OMA.S_mo_316528

open OMA.S_mo_316528

theorem OMA.solution : type_of% @OMA.S_mo_316528.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ Ω _ μ _ q hm
    exact ⟨inner_bound μ q hm,
      fun R ε hR hε _ g hg => outer_bound μ q hm R ε hR hε g hg,
      fun R ε hR hε _ => outer_bound μ q hm R ε hR hε radial (radial_measurable n)⟩
  · intro R hR h1
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hR.le h1
  · intro R ε hR hε he
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_lt_one.trans hR).le) (inv_lt_one_of_one_lt₀ hR)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hε.le he)
