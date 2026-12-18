import OMAStatements.S_mo_308084
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic

namespace OMA.S_mo_308084

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

private def mesh (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private noncomputable def up (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * mesh n⌉₊ : ℝ≥0) / mesh n

private lemma le_up (n : ℕ) (t : ℝ≥0) : t ≤ up n t :=
  (le_div_iff₀ (mesh_pos n)).2 (Nat.le_ceil _)

private lemma up_mono (n : ℕ) : Monotone (up n) := by
  intro a b hab
  unfold up
  gcongr

private lemma up_le_add_one (n : ℕ) (t : ℝ≥0) : up n t ≤ t + 1 := by
  apply (div_le_iff₀ (mesh_pos n)).2
  rw [add_mul, one_mul]
  have h := Nat.ceil_lt_add_one (a := t * mesh n) (zero_le)
  have hm : 1 ≤ mesh n := le_add_of_nonneg_left zero_le
  exact h.le.trans (add_le_add_right hm _)

set_option maxHeartbeats 800000 in
private lemma tendsto_up (t : ℝ≥0) : Tendsto (fun n => up n t) atTop (𝓝 t) := by
  have hm : Tendsto mesh atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact le_add_of_nonneg_right zero_le_one
  apply NNReal.tendsto_coe.1
  have hmr : Tendsto (fun n => (mesh n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hm
  have h := (tendsto_nat_ceil_mul_div_atTop (a := (t : ℝ)) t.2).comp hmr
  have ceil_real (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := by
    apply le_antisymm
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil a)
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (a : ℝ))
  simpa only [up, Function.comp_def, NNReal.coe_div, NNReal.coe_natCast, ← NNReal.coe_mul,
    ceil_real] using h

private lemma up_stopping {F : Filtration ℝ≥0 m} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (liftTime T)) (n : ℕ) :
    IsStoppingTime F (liftTime (fun ω => up n (T ω))) := by
  intro t
  let b : ℝ≥0 := (⌊t * mesh n⌋₊ : ℝ≥0) / mesh n
  have hb : b ≤ t := (div_le_iff₀ (mesh_pos n)).2 (Nat.floor_le zero_le)
  have heq : {ω | liftTime (fun ω => up n (T ω)) ω ≤ (t : WithTop ℝ≥0)} =
      {ω | liftTime T ω ≤ (b : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, liftTime, WithTop.coe_le_coe, up, b,
      div_le_iff₀ (mesh_pos n), le_div_iff₀ (mesh_pos n)]
    exact (Nat.le_floor_iff zero_le).symm.trans Nat.ceil_le
  rw [heq]
  exact F.mono hb _ (hT b)

private lemma up_countable (T : Ω → ℝ≥0) (n : ℕ) :
    (range (liftTime (fun ω => up n (T ω)))).Countable := by
  let g : ℕ → WithTop ℝ≥0 := fun k => ↑((k : ℝ≥0) / mesh n)
  apply (countable_range g).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈T ω * mesh n⌉₊, rfl⟩

private lemma up_countable' (T : Ω → ℝ≥0) (n : ℕ) :
    (range (fun ω => up n (T ω))).Countable := by
  let g : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) / mesh n
  apply (countable_range g).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈T ω * mesh n⌉₊, rfl⟩

private lemma measurable_sample {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : StronglyAdapted F Z) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) :
    StronglyMeasurable[hT.measurableSpace] (fun ω => Z (T ω) ω) := by
  exact (measurable_stoppedValue (hZ.isStronglyProgressive_of_continuous hcont)
    hT).stronglyMeasurable

set_option maxHeartbeats 1000000 in
private lemma sample_from_grids {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T))
    {G : Ω → ℝ} (hG : Integrable G P)
    (hcond : ∀ n : ℕ, (fun ω => Z (up n (T ω)) ω) =ᵐ[P]
      P[G | (up_stopping hT n).measurableSpace]) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, G ω ∂P := by
  let U (n : ℕ) : Ω → ℝ := fun ω => Z (up n (T ω)) ω
  have hui : UniformIntegrable U 1 P := by
    have h := hG.uniformIntegrable_condExp
      (fun n => (up_stopping hT n).measurableSpace_le)
    exact h.ae_eq (fun n => (hcond n).symm)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (Z (T ω) ω)) :=
    ae_of_all _ fun ω => (hcont ω).continuousAt.tendsto.comp (tendsto_up (T ω))
  have hi := hui.integrable_of_ae_tendsto htend
  refine ⟨hi, ?_⟩
  intro A hA
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl (by simp) hui.1
    (memLp_one_iff_integrable.mpr hi) hui.2.1 htend
  have hL1A : Tendsto (fun n => eLpNorm (U n - (fun ω => Z (T ω) ω)) 1
      (P.restrict A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure (U n - _) Measure.restrict_le_self)
  have hlim : Tendsto (fun n => ∫ ω in A, U n ω ∂P) atTop
      (𝓝 (∫ ω in A, Z (T ω) ω ∂P)) :=
    tendsto_integral_of_L1' _ (hi.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun n => ((hui.memLp n).integrable le_rfl).mono_measure
        Measure.restrict_le_self) hL1A
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  have hAn : MeasurableSet[(up_stopping hT n).measurableSpace] A :=
    hT.measurableSpace_mono (up_stopping hT n)
      (fun ω => WithTop.coe_le_coe.2 (le_up n (T ω))) _ hA
  rw [← setIntegral_condExp (up_stopping hT n).measurableSpace_le hG hAn]
  exact setIntegral_congr_ae ((up_stopping hT n).measurableSpace_le _ hAn)
    (by filter_upwards [hcond n] with ω hω _ using hω.symm)

private lemma sample_bounded {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, Z (b + 1) ω ∂P := by
  apply sample_from_grids hcont hT (hZ.integrable (b + 1))
  intro n
  exact hZ.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (up_stopping hT n)
    (fun ω => WithTop.coe_le_coe.2 ((up_le_add_one n _).trans (add_le_add_left (hb ω) 1)))
    (up_countable T n)

private lemma sample_closed {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {G : Ω → ℝ} (hG : Integrable G P) (hZG : ∀ u, Z u =ᵐ[P] P[G | F u])
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, G ω ∂P := by
  apply sample_from_grids hcont hT hG
  intro n
  let A : Ω → ℝ≥0 := fun ω => up n (T ω)
  have hA := up_stopping hT n
  have hset : (Set.univ : Set Ω) = ⋃ u ∈ range A, {ω | A ω = u} := by
    ext ω
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨A ω, mem_range_self _, rfl⟩
  change (fun ω => Z (A ω) ω) =ᵐ[P] P[G | hA.measurableSpace]
  nth_rw 1 [← @Measure.restrict_univ Ω _ P]
  rw [hset, ae_eq_restrict_biUnion_iff _ (up_countable' T n)]
  intro u _
  have hAu : {ω | A ω = u} = {ω | liftTime A ω = (u : WithTop ℝ≥0)} := by
    ext ω
    exact WithTop.coe_eq_coe.symm
  rw [hAu]
  have hval : (fun ω => Z (A ω) ω) =ᵐ[P.restrict {ω | liftTime A ω = (u : WithTop ℝ≥0)}]
      Z u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (F.le _ _ (hA.measurableSet_eq u))]
    exact Eventually.of_forall fun ω hω => congrArg (fun v => Z v ω) (WithTop.coe_eq_coe.1 hω)
  have hZu : Z u =ᵐ[P.restrict {ω | liftTime A ω = (u : WithTop ℝ≥0)}]
      P[G | F u] := ae_restrict_of_ae (hZG u)
  refine hval.trans (hZu.trans ?_)
  refine (condExp_ae_eq_restrict_of_measurableSpace_eq_on hA.measurableSpace_le (F.le u)
    (hA.measurableSet_eq' u) fun s => ?_).symm
  rw [Set.inter_comm _ s, IsStoppingTime.measurableSet_inter_eq_iff]

private lemma sample_ordered {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {S T : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S))
    (hT : IsStoppingTime F (liftTime T)) (hST : S ≤ T) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) {A : Set Ω}
    (hA : MeasurableSet[hS.measurableSpace] A) :
    ∫ ω in A, Z (S ω) ω ∂P = ∫ ω in A, Z (T ω) ω ∂P := by
  rw [(sample_bounded hZ hcont hS (fun ω => (hST ω).trans (hb ω))).2 A hA,
    (sample_bounded hZ hcont hT hb).2 A
      (hS.measurableSpace_mono hT (fun ω => WithTop.coe_le_coe.2 (hST ω)) _ hA)]

private lemma compose_countable {F : Filtration ℝ≥0 m} {C : ℝ≥0 → Ω → ℝ≥0}
    {hC : ∀ t, IsStoppingTime F (liftTime (C t))}
    {hmono : ∀ ω, Monotone (fun t => C t ω)}
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (clockFiltration F C hC hmono) (liftTime T))
    (hc : (range T).Countable) :
    IsStoppingTime F (liftTime (fun ω => C (T ω) ω)) := by
  intro i
  have heq : {ω | liftTime (fun ω => C (T ω) ω) ω ≤ (i : WithTop ℝ≥0)} =
      ⋃ v ∈ range T, {ω | liftTime T ω = (v : WithTop ℝ≥0)} ∩
        {ω | liftTime (C v) ω ≤ (i : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, liftTime, WithTop.coe_le_coe,
      WithTop.coe_eq_coe]
    constructor
    · exact fun h => ⟨T ω, mem_range_self _, rfl, h⟩
    · rintro ⟨v, _, hv, h⟩
      rwa [hv]
  rw [heq]
  refine MeasurableSet.biUnion hc fun v _ => ?_
  exact ((hT.measurableSet_eq v).2 i)

private lemma compose_stopping {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    {C : ℝ≥0 → Ω → ℝ≥0} {hC : ∀ t, IsStoppingTime F (liftTime (C t))}
    {hmono : ∀ ω, Monotone (fun t => C t ω)}
    (hcr : RightContinuousClock C)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (clockFiltration F C hC hmono) (liftTime T)) :
    IsStoppingTime F (liftTime (fun ω => C (T ω) ω)) := by
  let V (n : ℕ) := liftTime (fun ω => C (up n (T ω)) ω)
  have hV (n : ℕ) : IsStoppingTime F (V n) :=
    compose_countable (up_stopping hT n) (up_countable' T n)
  have he : liftTime (fun ω => C (T ω) ω) = fun ω => ⨅ n, V n ω := by
    funext ω
    have ht : Tendsto (fun n => up n (T ω)) atTop (𝓝[Ici (T ω)] (T ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_up _, Eventually.of_forall fun n => le_up n _⟩
    have hlim : Tendsto (fun n => V n ω) atTop (𝓝 (liftTime (fun ω => C (T ω) ω) ω)) :=
      WithTop.continuous_coe.continuousAt.tendsto.comp ((hcr ω (T ω)).tendsto.comp ht)
    apply le_antisymm
    · exact le_iInf fun n => WithTop.coe_le_coe.2 (hmono ω (le_up n _))
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => iInf_le _ n)
  rw [he]
  exact IsStoppingTime.iInf hV

private lemma lift_cut (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    liftTime (cut R t) = fun ω => min (R ω) (t : WithTop ℝ≥0) := by
  funext ω
  change (↑((min (t : WithTop ℝ≥0) (R ω)).untopA) : WithTop ℝ≥0) =
    min (R ω) (t : WithTop ℝ≥0)
  rw [min_comm (R ω)]
  have hfinite : min (t : WithTop ℝ≥0) (R ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  lift (min (t : WithTop ℝ≥0) (R ω)) to ℝ≥0 using hfinite with v
  rfl

private lemma cut_le (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : cut R t ω ≤ t :=
  WithTop.untopA_le (min_le_left _ _)

private lemma cut_mono (R : Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun t => cut R t ω) := by
  intro s t hst
  apply WithTop.coe_le_coe.1
  change liftTime (cut R s) ω ≤ liftTime (cut R t) ω
  rw [lift_cut, lift_cut]
  exact min_le_min_left _ (WithTop.coe_le_coe.2 hst)

private lemma cut_eq_of_le {R : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) ≤ R ω) : cut R t ω = t := by
  unfold cut
  rw [min_eq_left h]
  rfl

private lemma stopped_continuous {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (R : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => stoppedProcess X R t ω) := by
  change Continuous (fun t => X (cut R t ω) ω)
  cases h : R ω using WithTop.recTopCoe with
  | top =>
    have he (t : ℝ≥0) : cut R t ω = t := cut_eq_of_le (h ▸ le_top)
    simpa only [he] using hcont ω
  | coe r =>
    have he (t : ℝ≥0) : cut R t ω = min t r := by
      unfold cut
      rw [h, ← WithTop.coe_min]
      rfl
    simp only [he]
    exact (hcont ω).comp (continuous_id.min continuous_const)

private lemma bounded_clock_martingale {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X F P) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {C : ℝ≥0 → Ω → ℝ≥0} (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω))
    (hb : ∀ t, ∃ b, ∀ ω, C t ω ≤ b) :
    Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P := by
  have hm (t : ℝ≥0) := measurable_sample hX.stronglyAdapted hcont (hC t)
  have hi (t : ℝ≥0) : Integrable (fun ω => X (C t ω) ω) P := by
    obtain ⟨b, hb⟩ := hb t
    exact (sample_bounded hX hcont (hC t) hb).1
  refine ⟨hm, fun s t hst => EventuallyEq.symm
    (ae_eq_condExp_of_forall_setIntegral_eq ((hC s).measurableSpace_le)
      (hi t) (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable)⟩
  intro A hA _
  obtain ⟨b, hbt⟩ := hb t
  exact sample_ordered hX hcont (hC s) (hC t) (fun ω => hmono ω hst) hbt hA

set_option maxHeartbeats 1000000 in
private lemma stopped_clock_martingale {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted F X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {C : ℝ≥0 → Ω → ℝ≥0} {hC : ∀ t, IsStoppingTime F (liftTime (C t))}
    {hmono : ∀ ω, Monotone (fun t => C t ω)} (hcr : RightContinuousClock C)
    {R S : Ω → WithTop ℝ≥0}
    (hR : IsStoppingTime (clockFiltration F C hC hmono) R)
    (hS : Martingale (stoppedProcess X S) F P)
    (hb : ∀ t, ∃ b, ∀ ω, C (cut R t ω) ω ≤ b)
    (hcover : ∀ t, ∀ᵐ ω ∂P, ⊥ < R ω → liftTime (fun x => C (cut R t x) x) ω ≤ S ω) :
    Martingale
      (stoppedProcess (fun t => {ω | ⊥ < R ω}.indicator (fun ω => X (C t ω) ω)) R)
      (clockFiltration F C hC hmono) P := by
  classical
  let H := clockFiltration F C hC hmono
  let Z := stoppedProcess X S
  let D (t : ℝ≥0) (ω : Ω) := C (cut R t ω) ω
  let B : Set Ω := {ω | ⊥ < R ω}
  let W (t : ℝ≥0) := B.indicator (fun ω => X (D t ω) ω)
  let V (t : ℝ≥0) := B.indicator (fun ω => Z (D t ω) ω)
  have hD (t : ℝ≥0) : IsStoppingTime F (liftTime (D t)) := by
    apply compose_stopping hcr
    rw [lift_cut]
    exact hR.min_const t
  have hDH (t : ℝ≥0) : (hD t).measurableSpace ≤ H t :=
    (hD t).measurableSpace_mono (hC t)
      (fun ω => WithTop.coe_le_coe.2 (hmono ω (cut_le R t ω)))
  have hBH (t : ℝ≥0) : MeasurableSet[H t] B := by
    exact H.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (hR.measurableSet_gt 0)
  have hW (t : ℝ≥0) : StronglyMeasurable[H t] (W t) :=
    ((measurable_sample hX hcont (hD t)).mono (hDH t)).indicator (hBH t)
  have hZc := stopped_continuous hcont S
  have hZi (t : ℝ≥0) : Integrable (fun ω => Z (D t ω) ω) P := by
    obtain ⟨b, hb⟩ := hb t
    exact (sample_bounded hS hZc (hD t) hb).1
  have hVi (t : ℝ≥0) : Integrable (V t) P := (hZi t).indicator (H.le t _ (hBH t))
  have hWV (t : ℝ≥0) : W t =ᵐ[P] V t := by
    filter_upwards [hcover t] with ω hω
    by_cases hB : ω ∈ B
    · have hh : (D t ω : WithTop ℝ≥0) ≤ S ω := hω hB
      simp only [W, V, indicator_of_mem hB, Z, stoppedProcess]
      rw [min_eq_left hh]
      rfl
    · simp [W, V, hB]
  have hWi (t : ℝ≥0) : Integrable (W t) P := (hVi t).congr (hWV t).symm
  change Martingale W H P
  refine ⟨hW, fun s t hst => EventuallyEq.symm
    (ae_eq_condExp_of_forall_setIntegral_eq (H.le s)
      (hWi t) (fun _ _ _ => (hWi s).integrableOn) ?_ (hW s).aestronglyMeasurable)⟩
  intro A hA _
  have hAm := H.le s _ hA
  have hcongr (u : ℝ≥0) : ∫ ω in A, W u ω ∂P = ∫ ω in A, V u ω ∂P :=
    setIntegral_congr_ae hAm (by filter_upwards [hWV u] with ω hω _ using hω)
  rw [hcongr s, hcongr t]
  let E : Set Ω := {ω | (s : WithTop ℝ≥0) < R ω}
  have hE : MeasurableSet[H s] E := hR.measurableSet_gt s
  have hAE : MeasurableSet[(hD s).measurableSpace] (A ∩ E) := by
    have hj : MeasurableSet[(hC s).measurableSpace] (A ∩ E) := hA.inter hE
    refine ⟨hj.1, fun u => ?_⟩
    convert hj.2 u using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    by_cases he : ω ∈ E
    · have hle : (s : WithTop ℝ≥0) ≤ R ω := (show (s : WithTop ℝ≥0) < R ω from he).le
      simp [he, D, liftTime, cut_eq_of_le hle]
    · simp [he]
  obtain ⟨b, hbt⟩ := hb t
  have hsample := sample_ordered hS hZc (hD s) (hD t)
    (fun ω => hmono ω (cut_mono R ω hst)) hbt hAE
  have hsub : (fun ω => V s ω - V t ω) =
      E.indicator (fun ω => Z (D s ω) ω - Z (D t ω) ω) := by
    funext ω
    by_cases he : ω ∈ E
    · have hB : ω ∈ B := bot_le.trans_lt (show (s : WithTop ℝ≥0) < R ω from he)
      simp [V, he, hB]
    · have hs : R ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt he
      have ht := hs.trans (WithTop.coe_le_coe.2 hst)
      have hh : D s ω = D t ω := by
        change C ((min (s : WithTop ℝ≥0) (R ω)).untopA) ω =
          C ((min (t : WithTop ℝ≥0) (R ω)).untopA) ω
        rw [min_eq_right hs, min_eq_right ht]
      by_cases hB : ω ∈ B <;> simp [V, he, hB, hh]
  have hzero : ∫ ω in A, (V s ω - V t ω) ∂P = 0 := by
    rw [hsub, setIntegral_indicator (H.le s _ hE), integral_sub (hZi s).integrableOn
      (hZi t).integrableOn, hsample, sub_self]
  rw [integral_sub (hVi s).integrableOn (hVi t).integrableOn, sub_eq_zero] at hzero
  exact hzero

private lemma closed_clock_martingale {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted F X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    {G : Ω → ℝ} (hG : Integrable G P) (hXG : ∀ u, X u =ᵐ[P] P[G | F u])
    {C : ℝ≥0 → Ω → ℝ≥0} (hC : ∀ t, IsStoppingTime F (liftTime (C t)))
    (hmono : ∀ ω, Monotone (fun t => C t ω)) :
    Martingale (fun t ω => X (C t ω) ω) (clockFiltration F C hC hmono) P := by
  have hm (t : ℝ≥0) := measurable_sample hX hcont (hC t)
  have hi (t : ℝ≥0) := sample_closed hcont hG hXG (hC t)
  refine ⟨hm, fun s t hst => EventuallyEq.symm
    (ae_eq_condExp_of_forall_setIntegral_eq ((hC s).measurableSpace_le)
      (hi t).1 (fun _ _ _ => (hi s).1.integrableOn) ?_ (hm s).aestronglyMeasurable)⟩
  intro A hA _
  rw [(hi s).2 A hA, (hi t).2 A ((hC s).measurableSpace_mono (hC t)
    (fun ω => WithTop.coe_le_coe.2 (hmono ω hst)) _ hA)]

private noncomputable def stepClock (b : ℝ≥0) (t : ℝ≥0) (_ : Ω) : ℝ≥0 :=
  if t < 1 then 0 else b

private lemma stepClock_mono (b : ℝ≥0) (ω : Ω) : Monotone (fun t => stepClock b t ω) := by
  intro s t hst
  by_cases ht : t < 1
  · simp [stepClock, ht, hst.trans_lt ht]
  · by_cases hs : s < 1 <;> simp [stepClock, hs, ht]

private lemma stepClock_right (b : ℝ≥0) : RightContinuousClock (stepClock (Ω := Ω) b) := by
  intro ω t
  by_cases ht : t < 1
  · apply tendsto_const_nhds.congr'
    have he : ∀ᶠ u in 𝓝[Ici t] t, u < (1 : ℝ≥0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht)
    filter_upwards [he] with u hu
    simp [stepClock, hu, ht]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h : ¬ u < (1 : ℝ≥0) := not_lt_of_ge ((not_lt.mp ht).trans hu)
    simp [stepClock, ht, h]

private lemma stepClock_jump {X : ℝ≥0 → Ω → ℝ} (b : ℝ≥0) (ω : Ω) :
    (¬ ContinuousAt (fun t => X (stepClock b t ω) ω) 1) ↔ X b ω ≠ X 0 ω := by
  constructor
  · intro h he
    apply h
    have hh : (fun t => X (stepClock b t ω) ω) = fun _ => X 0 ω := by
      funext t
      by_cases ht : t < (1 : ℝ≥0) <;> simp [stepClock, ht, he]
    rw [hh]
    exact continuousAt_const
  · intro h hc
    have : NeBot (𝓝[<] (1 : ℝ≥0)) :=
      nhdsWithin_Iio_neBot' ⟨0, show (0 : ℝ≥0) < 1 from zero_lt_one⟩ le_rfl
    have hlimit : Tendsto (fun t => X (stepClock b t ω) ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (X 0 ω)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [stepClock, show t < (1 : ℝ≥0) from ht]
    have he : Tendsto (fun t => X (stepClock b t ω) ω) (𝓝[<] (1 : ℝ≥0)) (𝓝 (X b ω)) := by
      simpa [stepClock] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact h (tendsto_nhds_unique he hlimit)

end OMA.S_mo_308084

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_308084
open scoped NNReal Topology MeasureTheory

/-- Time-change criteria and a clock with a single possible jump. -/
theorem OMA.solution : type_of% @OMA.S_mo_308084.main := by
  intro Ω m P _ F
  constructor
  · intro hF X hX hc Xclock hC hm hcr S R _ hS hR hb hcover
    refine ⟨R, hR, fun n => ?_⟩
    exact stopped_clock_martingale hX hc hcr (hR.isStoppingTime n) (hS n) (hb n) (hcover n)
  · refine ⟨?_, ?_, ?_⟩
    · intro X hX hc C hC hmono hb
      exact bounded_clock_martingale hX hc hC hmono hb
    · intro X hX hc G hG hXG C hC hmono
      exact closed_clock_martingale hX hc hG hXG hC hmono
    · intro X hX hc b
      have ht (t : ℝ≥0) : IsStoppingTime F (liftTime (stepClock (Ω := Ω) b t)) := by
        exact isStoppingTime_const F _
      have hb (t : ℝ≥0) : ∀ ω : Ω, stepClock b t ω ≤ b := by
        intro ω
        by_cases ht : t < (1 : ℝ≥0) <;> simp [stepClock, ht]
      exact ⟨stepClock b, ht, stepClock_mono b, fun _ _ => rfl, stepClock_right b,
        bounded_clock_martingale hX hc ht (stepClock_mono b) fun t => ⟨b, hb t⟩,
        stepClock_jump b⟩

