import OMAStatements.S_mo_103121
import Mathlib

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT L D C
  have LD : L → ∀ h, T h = h * T 1 := fun hL h => by rw [← hL h 1, mul_one]
  have hL_of : (∀ h, ∃ c : A, T h = h * c ∧ ∀ h', T h' = h' * c) → L := by
    intro H v w
    obtain ⟨c, -, hc⟩ := H 0
    rw [hc, hc, mul_assoc]
  refine ⟨⟨fun hL => ⟨T 1, ?_⟩, fun ⟨c, hc⟩ => ?_⟩, ⟨fun hL i j => ?_, fun hC => ?_⟩⟩
  · refine (hasFDerivAt_iff_isLittleO_nhds_zero.mp hT).congr_left fun h => ?_
    rw [LD hL h]
  · have hM : HasFDerivAt f ((ContinuousLinearMap.mul ℝ A).flip c) x :=
      hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by simpa using hc)
    have hTM := hT.unique hM
    intro v w
    rw [hTM]
    simp [mul_assoc]
  · rw [LD hL]
  · have hb : ∀ i, T (b i) = b i * T 1 := fun i => b.ext_elem (hC i)
    have hlin : T.toLinearMap = LinearMap.mulRight ℝ (T 1) := b.ext fun i => by simp [hb i]
    intro v w
    have hv : ∀ h, T h = h * T 1 := fun h => by
      have := LinearMap.congr_fun hlin h; simpa using this
    rw [hv (v * w), hv w, mul_assoc]
