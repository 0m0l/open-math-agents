import OMAStatements.S_mo_272053
import Mathlib
open Set MeasureTheory OMA.S_mo_272053
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_272053.main := by
  classical
  intro m k V C hV hC hCV J S φ hJ hS hφ hz h
  set A := amplitude V J S φ h with hA
  have T : tsupport A ⊆ C := closure_minimal (fun z hz' => by_contra fun hc => hz' (by
    by_cases hv : z ∈ V
    · simp [hA, amplitude, hv, hz z ⟨hv, hc⟩]
    · simp [hA, amplitude, hv])) hC.isClosed
  have Z (z) (hc : z ∉ C) : A z = 0 := image_eq_zero_of_notMem_tsupport fun h => hc (T h)
  have hsm : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun z => if hv : z ∈ V then
      (((hJ.mul (((contDiffOn_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_const (c := h)).mul hS))).cexp)).mul hφ).congr fun z hz => by simp [hA, amplitude, hz]).contDiffAt (hV.mem_nhds hv)
    else contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h => hv (hCV (T h)))
  refine ⟨hsm, T, fun a b => ⟨((hsm.continuous.comp (by fun_prop)).mul (by unfold kernel; fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.intro (hC.image continuous_snd) fun p hp => by simp [Z (a, p) fun h => hp ⟨_, h, rfl⟩]), ?_⟩⟩
  rw [← integral_indicator (by exact hV.measurableSet.preimage (by fun_prop))]
  congr 1; ext p
  by_cases hv : (a, p) ∈ V <;> simp [hA, amplitude, indicator, hv]
