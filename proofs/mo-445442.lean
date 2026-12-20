import OMAStatements.S_mo_445442
import Mathlib

-- Problem: mo-445442
-- Upstream: https://mathoverflow.net/questions/445442
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open Set MeasureTheory ContDiff OMA.S_mo_445442

theorem OMA.solution : type_of% @OMA.S_mo_445442.main := by
  intro n _ _ F _ _ _ _ u hc
  let z : Test n := ⟨0, contDiff_const, HasCompactSupport.zero⟩
  let : Nonempty F := ⟨u.symm ⟨0, contDiff_const⟩⟩
  let U := fun t : Test n => {p : F × F | pair (u p.1) t ≠ pair (u p.2) t}
  have ho : ∀ t, IsOpen (U t) := fun t =>
    isClosed_eq ((hc t).comp continuous_fst) ((hc t).comp continuous_snd) |>.isOpen_compl
  obtain ⟨s, hs, he⟩ := eq_open_union_countable U ho
  let φ := enumerateCountable hs z
  let P := fun (f : F) (i : ℕ) => pair (u f) (φ i)
  have hi : Function.Injective P := by
    intro f g h
    apply u.injective
    apply Subtype.ext
    apply Measure.eq_of_ae_eq (μ := volume) _ (u f).2.continuous (u g).2.continuous
    apply ae_eq_of_integral_contDiff_smul_eq (u f).2.continuous.locallyIntegrable
      (u g).2.continuous.locallyIntegrable
    intro t ht hk
    change pair (u f) ⟨t, ht, hk⟩ = pair (u g) ⟨t, ht, hk⟩
    by_contra hn
    have hm : (f, g) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨t, ht, hk⟩, hn⟩
    rw [← he] at hm
    obtain ⟨a, ha, hab⟩ := mem_iUnion₂.mp hm
    obtain ⟨i, rfl⟩ := subset_range_enumerate hs z ha
    exact hab (congrFun h i)
  have emb : MeasurableEmbedding P :=
    (show Continuous P from continuous_pi fun i => hc (φ i)).measurableEmbedding hi
  let Q := fun (T : Ambient n) (i : ℕ) => observe T (φ i)
  have hQ : Measurable Q := by
    apply Continuous.measurable
    apply continuous_pi
    intro i
    exact continuous_eval_const _
  let r := emb.invFun ∘ Q
  have hr : Measurable r := emb.measurable_invFun.comp hQ
  have left : ∀ T f, represents T (u f) → r T = f := by
    intro T f hf
    have e : Q T = P f := funext fun i => hf (φ i)
    exact (congrArg emb.invFun e).trans (emb.leftInverse_invFun f)
  refine ⟨r, φ, hr, left, ?_, ?_⟩
  · intro A hA
    refine ⟨r ⁻¹' A, hr hA, fun T f hf => ?_⟩
    rw [mem_preimage, left T f hf]
  intro μ hμ
  constructor
  · intro hreg
    have ha : ∀ᵐ T ∂μ, represents T (u (r T)) := by
      filter_upwards [hreg] with T hT
      obtain ⟨f, hf⟩ := hT
      obtain ⟨g, rfl⟩ := u.surjective f
      rwa [left T g hf]
    refine ⟨Measure.isProbabilityMeasure_map hr.aemeasurable, ha, fun ν => ?_⟩
    have eq : (μ.map r).map P = μ.map Q := by
      rw [Measure.map_map emb.measurable hr]
      apply Measure.map_congr
      filter_upwards [ha] with T ht
      exact funext fun i => (ht (φ i)).symm
    change ν.map P = μ.map Q ↔ ν = μ.map r
    rw [← eq, emb.map_injective.eq_iff]
  · intro h
    exact ⟨fun hs' => ⟨μ.support, Measure.isClosed_support,
      Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen h, hs'⟩,
      fun ⟨_, hc', ha, hs'⟩ => (Measure.support_subset_of_isClosed hc' ha).trans hs'⟩
