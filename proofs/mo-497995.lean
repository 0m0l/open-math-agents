import OMAStatements.S_mo_497995

namespace OMA.P_mo_497995

open OMA.S_mo_497995
open scoped ContDiff

private theorem torusCohomology (n : ℕ) : HasTorusCohomology (torus n) := by
  exact ⟨fun _ => Equiv.refl _, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩

private noncomputable def coordinate : Model 1 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

private theorem coordinate_ne_zero {v : Model 1} (hv : v ≠ 0) : coordinate v ≠ 0 := by
  intro h
  apply hv
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

private noncomputable def flatMetric : Metric (torus 1) :=
  fun _ => coordinate.smulRight coordinate

private theorem flatMetric_apply (x : (torus 1).Point) (u v : Model 1) :
    flatMetric x u v = coordinate u * coordinate v :=
  rfl

private theorem flatMetric_isRiemannian : IsRiemannian flatMetric := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u v
    simp only [flatMetric_apply, mul_comm]
  · intro x v hv
    rw [flatMetric_apply]
    exact mul_self_pos.mpr (coordinate_ne_zero hv)
  · intro c i j
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    change ContDiffOn ℝ ∞
      (fun _ : Model 1 => flatMetric (fun _ => 0) (e i) (e j)) Set.univ
    exact contDiffOn_const

private noncomputable def flatVolume : Form (torus 1) 1 :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Model 1) ℝ 0 coordinate

private theorem flatVolume_apply (x : (torus 1).Point) (v : Fin 1 → Model 1) :
    flatVolume x v = coordinate (v 0) :=
  rfl

private theorem flatVolume_isMetricVolume : IsMetricVolume flatMetric flatVolume := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    change ContDiffOn ℝ ∞ (fun _ : Model 1 => pull (torus 1) flatVolume c 0) Set.univ
    exact contDiffOn_const
  · intro x h
    let v : Model 1 := EuclideanSpace.single 0 1
    have hv : coordinate v ≠ 0 := by
      change v 0 ≠ 0
      simp [v]
    apply hv
    simpa only [flatVolume_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using
      congrArg (fun a : Model 1 [⋀^Fin 1]→L[ℝ] ℝ => a (fun _ => v)) h
  · intro x v
    rw [Matrix.det_fin_one]
    change (flatVolume x v) ^ 2 = flatMetric x (v 0) (v 0)
    rw [flatVolume_apply, flatMetric_apply, pow_two]

private theorem zero_closed (p : ℕ) : IsClosed (0 : Form (torus 1) p) := by
  have hp (c : (torus 1).Chart) :
      pull (torus 1) (0 : Form (torus 1) p) c =
        fun _ => (0 : Model 1 [⋀^Fin p]→L[ℝ] ℝ) := by
    funext x
    ext v
    simp [pull]
  refine ⟨fun c => ?_, fun c x _ => ?_⟩
  · rw [hp]
    exact contDiffOn_const
  · rw [hp]
    rw [extDeriv, fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

private theorem zero_dual :
    IsHodgeDual flatMetric flatVolume (0 : Form (torus 1) 1) (0 : Form (torus 1) 0) := by
  intro x
  refine ⟨0, fun v => ?_, fun v => ?_⟩
  · simp
  · simp [flatVolume_apply]

end OMA.P_mo_497995

open OMA.S_mo_497995 OMA.P_mo_497995 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497995.main) := by
  intro h
  obtain ⟨beta, hb⟩ :=
    h 0 .standardTorus (torusCohomology 1) flatMetric flatVolume 0 0
      flatMetric_isRiemannian flatVolume_isMetricVolume zero_dual (zero_closed 1) (zero_closed 0)
  have hEntry := hb (fun _ => 0) (fun i => Fin.elim0 i)
  rw [Matrix.det_fin_zero] at hEntry
  exact zero_ne_one (show (0 : ℝ) = 1 from hEntry)
