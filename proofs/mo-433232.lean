import OMAStatements.S_mo_433232
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_433232
open Set

namespace OMA.P_mo_433232

universe u

noncomputable def equator (t : ℝ) : E :=
  WithLp.toLp 2 ![0, Real.cos t, Real.sin t]

theorem equator_norm (t : ℝ) : ‖equator t‖ = 1 := by
  have h : ‖equator t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1
    linarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (equator t)]

noncomputable def circle (t : ℝ) : Ball :=
  ⟨equator t, by simp [Metric.mem_closedBall, dist_zero_right, equator_norm]⟩

theorem circle_continuous : Continuous circle := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem circle_period : circle (Real.pi + Real.pi) = circle 0 := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change Real.cos (Real.pi + Real.pi) = Real.cos 0
    simp [Real.cos_add_pi]
  · change Real.sin (Real.pi + Real.pi) = Real.sin 0
    simp [Real.sin_add_pi]

theorem circle_ne (t : ℝ) : circle t ≠ circle (t + Real.pi) := by
  intro h
  have hc := congrArg (fun x : Ball => (x : E) 1) h
  have hs := congrArg (fun x : Ball => (x : E) 2) h
  change Real.cos t = Real.cos (t + Real.pi) at hc
  change Real.sin t = Real.sin (t + Real.pi) at hs
  rw [Real.cos_add_pi] at hc
  rw [Real.sin_add_pi] at hs
  have hc' : Real.cos t = 0 := by linarith
  have hs' : Real.sin t = 0 := by linarith
  simpa [hc', hs'] using Real.sin_sq_add_cos_sq t

set_option maxHeartbeats 800000 in
theorem counterexample (M : Type u) [TopologicalSpace M] (e : M ≃ₜ E) :
    ∃ F G : Set M, LocallyFlatSurface F ∧ LocallyFlatSurface G ∧ Transverse F G ∧
      CanReduceIntersections F G ∧ ¬ HasBigon F G := by
  let U : Set M := {x | -1 < e x 1}
  let F : Set M := {x | e x 0 = 0 ∧ x ∈ U}
  let G : Set M := {x | e x 1 = 0}
  have hU : IsOpen U := isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp e.continuous)
  let chart := e.toOpenPartialHomeomorph.restrOpen U hU
  have hsource (x : M) : x ∈ chart.source ↔ x ∈ U := by
    simp [chart, OpenPartialHomeomorph.restrOpen_source]
  have hF : InCoordinatePlane chart F 0 := by
    intro y hy
    change (e y 0 = 0 ∧ y ∈ U) ↔ e y 0 = 0
    exact and_iff_left_of_imp fun _ => (hsource y).mp hy
  have hG : InCoordinatePlane chart G 1 := by
    intro y _
    rfl
  let swap := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 3) 1)).toHomeomorph
  refine ⟨F, G, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => ⟨chart, (hsource x).mpr hx.2, hF⟩
  · intro x _
    refine ⟨(e.trans swap).toOpenPartialHomeomorph, by simp, ?_⟩
    intro y _
    change e y 1 = 0 ↔ swap (e y) 0 = 0
    simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  · exact fun x hx => ⟨chart, (hsource x).mpr hx.1.2, hF, hG⟩
  · let v : E := PiLp.single 2 1 2
    let H (t : unitInterval) := (e.trans (Homeomorph.addRight ((t : ℝ) • v))).trans e.symm
    have hempty : (H 1 '' F) ∩ G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨y, hy, rfl⟩, hx⟩ := hx
      have hy' : -1 < e y 1 := hy.2
      change e (e.symm (e y + (1 : ℝ) • v)) 1 = 0 at hx
      simp [v, PiLp.add_apply] at hx
      linarith
    refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      simp [H]
    · exact e.symm.continuous.comp ((e.continuous.comp continuous_snd).add
        (continuous_subtype_val.comp continuous_fst |>.smul continuous_const))
    · change Continuous (fun p : unitInterval × M => e.symm (e p.2 - (p.1 : ℝ) • v))
      exact e.symm.continuous.comp ((e.continuous.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst |>.smul continuous_const))
    · intro x hx
      rw [hempty] at hx
      exact hx.elim
    · haveI : Nonempty ↥(F ∩ G) := ⟨⟨e.symm 0, by simp [F, G, U]⟩⟩
      unfold intersectionCount
      haveI : IsEmpty (ConnectedComponents ↥(∅ : Set M)) :=
        ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
      rw [hempty, (ENat.card_eq_zero_iff_empty (ConnectedComponents ↥(∅ : Set M))).2 inferInstance]
      exact ENat.card_pos
  · rintro ⟨b, hb, _, hbF, hbG⟩
    have hmem (t : ℝ) : b (circle t) ∈ F ∩ G := by
      have hs : ((circle t : Ball) : E) ∈ Metric.sphere 0 1 := by
        simp [circle, Metric.mem_sphere, dist_zero_right, equator_norm]
      exact ⟨hbF ⟨circle t, ⟨hs, le_rfl⟩, rfl⟩, hbG ⟨circle t, ⟨hs, le_rfl⟩, rfl⟩⟩
    let f (t : ℝ) := e (b (circle t)) 2
    let g (t : ℝ) := f (t + Real.pi)
    have hf : Continuous f :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp (e.continuous.comp (hb.continuous.comp circle_continuous))
    have hg : Continuous g := hf.comp (continuous_id.add continuous_const)
    have hp : g Real.pi = f 0 := congrArg (fun x => e (b x) 2) circle_period
    have hzero : g 0 = f Real.pi := by simp only [g, zero_add]
    obtain ⟨t, ht⟩ : ∃ t, f t = g t := by
      rcases le_total (f 0) (g 0) with h | h
      · apply intermediate_value_univ₂ hf hg (a := 0) (b := Real.pi) h
        rw [hp, ← hzero]
        exact h
      · apply intermediate_value_univ₂ hf hg (a := Real.pi) (b := 0) _ h
        rw [hp, ← hzero]
        exact h
    apply circle_ne t
    apply hb.injective
    apply e.injective
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (hmem t).1.1.trans (hmem (t + Real.pi)).1.1.symm
    · exact (hmem t).2.trans (hmem (t + Real.pi)).2.symm
    · exact ht

end OMA.P_mo_433232

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433232.main) := by
  intro h
  let e : ULift E ≃ₜ E := Homeomorph.ulift
  letI : ChartedSpace E (ULift E) := e.symm.chartedSpace
  obtain ⟨F, G, hF, hG, ht, hr, hn⟩ := OMA.P_mo_433232.counterexample _ e
  exact hn (h _ F G hF hG ht hr)
