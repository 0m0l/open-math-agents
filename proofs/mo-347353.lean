import OMAStatements.S_mo_347353
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_347353 in
/-- The line bundle core with the given cocycle power. -/
noncomputable def OMA.mo347353_core {X I : Type} [TopologicalSpace X] (A : CanonicalCharts X I)
    (N : ℕ) : VectorBundleCore ℂ X ℂ I where
  baseSet := A.domain
  isOpen_baseSet i := (A.chart i).open_source
  indexAt := A.chartAt
  mem_baseSet_at := A.mem_chartAt
  coordChange i j x := (A.jacobian i j x ^ N) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x hx v := by
    simp [A.jacobian_self i x hx]
  continuousOn_coordChange i j :=
    ((A.continuousOn_jacobian i j).pow N).smul continuousOn_const
  coordChange_comp i j k x hx v := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_pow, A.jacobian_comp i j k x hx]

open OMA.S_mo_347353 in
theorem OMA.mo347353_aux : ∀ (X I : Type) [TopologicalSpace X] (A : CanonicalCharts X I)
    (g : ℕ) (jets : I → X → Matrix (Fin g) (Fin g) ℂ),
    (∀ i, ContinuousOn (wronskian jets i) (A.domain i)) →
    (∀ i, AnalyticOnNhd ℂ (wronskian jets i ∘ (A.chart i).symm) (A.chart i).target) →
    (∀ i j x, x ∈ A.domain i ∩ A.domain j →
      wronskian jets j x = A.jacobian i j x ^ (g * (g + 1) / 2) * wronskian jets i x) →
    ∃ (L : VectorBundleCore ℂ X ℂ I) (s : ∀ x, L.Fiber x),
      L.baseSet = A.domain ∧
      (∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ (g * (g + 1) / 2) * v) ∧
      Continuous (fun x => Bundle.TotalSpace.mk' ℂ x (s x)) ∧
      (∀ i x, x ∈ A.domain i → (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun z => (L.localTriv i ⟨(A.chart i).symm z, s ((A.chart i).symm z)⟩).2)
        (A.chart i).target) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => L.coordChange i j ((A.chart i).symm z) 1)
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' A.domain j)) ∧
      (∀ (C : Matrix (Fin g) (Fin g) ℂ) (i : I) (x : X),
        C.det ≠ 0 →
        wronskian (fun j y => C * jets j y) i x =
            C.det * wronskian jets i x ∧
          (wronskian (fun j y => C * jets j y) i x = 0 ↔ wronskian jets i x = 0)) := by
  intro X I _ A g jets hc ha hw
  set N := g * (g + 1) / 2
  let L := OMA.mo347353_core A N
  have hL : ∀ i j x v, L.coordChange i j x v = A.jacobian i j x ^ N * v := by
    intro i j x v
    simp [L, OMA.mo347353_core]
  let s : ∀ x, L.Fiber x := fun x => wronskian jets (A.chartAt x) x
  have hloc : ∀ i x, x ∈ A.domain i → (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x := by
    intro i x hx
    rw [VectorBundleCore.localTriv_apply]
    show L.coordChange (A.chartAt x) i x (s x) = _
    rw [hL, hw (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩]
  refine ⟨L, s, rfl, hL, ?_, hloc, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x0
    rw [FiberBundle.continuousAt_section]
    show ContinuousAt (fun x => (L.localTriv (A.chartAt x0) ⟨x, s x⟩).2) x0
    have hopen : IsOpen (A.domain (A.chartAt x0)) := (A.chart _).open_source
    have hmem : x0 ∈ A.domain (A.chartAt x0) := A.mem_chartAt x0
    apply ((hc _).continuousAt (hopen.mem_nhds hmem)).congr
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact (hloc _ y hy).symm
  · intro i
    apply (ha i).congr (A.chart i).open_target
    intro z hz
    exact (hloc i _ ((A.chart i).map_target hz)).symm
  · intro i j z hz
    have h1 := ((A.analytic_jacobian i j z hz).pow N).mul (analyticAt_const (v := (1 : ℂ)))
    have heq : (fun z => L.coordChange i j ((A.chart i).symm z) 1) =
        (fun z => A.jacobian i j ((A.chart i).symm z)) ^ N * fun _ => (1 : ℂ) := by
      funext w
      simp only [hL, Pi.mul_apply, Pi.pow_apply]
    rw [heq]
    exact h1
  · intro C i x hC
    have : wronskian (fun j y => C * jets j y) i x = C.det * wronskian jets i x := by
      simp [wronskian, Matrix.det_mul]
    refine ⟨this, ?_⟩
    rw [this, mul_eq_zero]
    simp [hC]

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := OMA.mo347353_aux
