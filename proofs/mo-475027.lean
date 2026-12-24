import OMAStatements.S_mo_475027
import Mathlib

/-!
The test functions are analytic and vanish on an open ray, hence vanish everywhere.
Both weak identities therefore hold for zero position and unit velocity.
Continuity forces these representatives on the interior, contradicting differentiation.
-/

open OMA.S_mo_475027 MeasureTheory Set Filter in
open scoped ENNReal Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475027.main) := by
  intro h
  obtain ⟨F, hd, hp, hv⟩ := (h (ULift ℝ) (ULift ℝ) (ULift ℝ) (ULift ℝ) 0 2 ∞ ∞
    (ContinuousLinearEquiv.ulift.trans ContinuousLinearEquiv.ulift.symm).toContinuousLinearMap
    (ContinuousLinearEquiv.ulift.trans ContinuousLinearEquiv.ulift.symm).toContinuousLinearMap
    (ContinuousLinearEquiv.ulift.trans ContinuousLinearEquiv.ulift.symm).toContinuousLinearMap
    (by norm_num) le_top ENNReal.one_lt_top
    (by intro x y he; have hh := congrArg ULift.down he; exact ULift.ext _ _ hh)
    (by intro x y he; have hh := congrArg ULift.down he; exact ULift.ext _ _ hh)
    (by intro x y he; have hh := congrArg ULift.down he; exact ULift.ext _ _ hh)
    (by
      apply IsCompactOperator.clm_comp (isCompactOperator_of_locallyCompactSpace_dom
        (ContinuousLinearEquiv.ulift : ULift ℝ ≃L[ℝ] ℝ).toContinuousLinearMap)
        (ContinuousLinearEquiv.ulift.symm : ℝ ≃L[ℝ] ULift ℝ).toContinuousLinearMap)).1
      ⟨fun _ => 0, fun _ => 1, fun _ => 0⟩ (by
    refine ⟨MemLp.zero, memLp_top_const 1, MemLp.zero, ?_, ?_⟩ <;> (
      intro φ hφ _ hs
      have hz : φ =ᶠ[𝓝 (-1 : ℝ)] (fun _ => 0) := by
        filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        exact image_eq_zero_of_notMem_tsupport (fun hm => (not_lt_of_ge ht.le) (hs hm).1)
      have he : φ = fun _ => 0 :=
        AnalyticOnNhd.eq_of_eventuallyEq hφ.analyticOnNhd analyticOnNhd_const hz
      rw [he]
      simp)
    )
  let W := (fun {A : Type _} (_ : A) => A) (F.2 ⟨1, by constructor <;> norm_num⟩)
  have hc (G : C(Icc (0 : ℝ) 2, W)) : ContinuousOn (extendCurve 0 2 G) (Ioo 0 2) := by
    apply ContinuousOn.mono _ Ioo_subset_Icc_self
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (Icc (0 : ℝ) 2).domRestrict (extendCurve 0 2 G) = ⇑G := by
      funext t
      exact dif_pos t.property
    rw [he]
    exact G.continuous
  have he (G : C(Icc (0 : ℝ) 2, W)) (c : W)
      (hg : extendCurve 0 2 G =ᵐ[timeMeasure 0 2] fun _ => c) :
      EqOn (extendCurve 0 2 G) (fun _ => c) (Ioo 0 2) :=
    Measure.eqOn_Ioo_of_ae_eq volume hg (hc G) continuousOn_const
  have hm : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  let t : Icc (0 : ℝ) 2 := ⟨1, Ioo_subset_Icc_self hm⟩
  have hd' : HasDerivAt (extendCurve 0 2 F.1) (F.2 t) 1 :=
    (hd t).hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds hm) Ioo_subset_Icc_self)
  have hz : extendCurve 0 2 F.1 =ᶠ[𝓝 (1 : ℝ)] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx using he F.1 0 hp hx
  have hzero := hd'.unique ((hasDerivAt_const (1 : ℝ) (0 : W)).congr_of_eventuallyEq hz)
  have hone : F.2 t = 1 := by
    have hh := he F.2 1 hv hm
    unfold extendCurve at hh
    rw [dif_pos (Ioo_subset_Icc_self hm)] at hh
    exact hh
  exact zero_ne_one (hzero.symm.trans hone)
