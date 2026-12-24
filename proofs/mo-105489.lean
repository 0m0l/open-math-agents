import OMAStatements.S_mo_105489
import Mathlib
-- Credit: @pankajarm

namespace OMA.X105489

lemma deriv_symm (w : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (hz : z ∈ w.source)
    (h1 : DifferentiableAt ℂ w z) (h2 : DifferentiableAt ℂ w.symm (w z)) :
    deriv w.symm (w z) = (deriv w z)⁻¹ := by
  have hc : HasDerivAt (w.symm ∘ w) (deriv w.symm (w z) * deriv w z) z :=
    h2.hasDerivAt.comp z h1.hasDerivAt
  have hev : (w.symm ∘ w) =ᶠ[nhds z] id := by
    filter_upwards [w.open_source.mem_nhds hz] with y hy
    simp [w.left_inv hy]
  have hid : HasDerivAt (w.symm ∘ w) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq hev
  have e := hc.unique hid
  exact eq_inv_of_mul_eq_one_left e

end OMA.X105489

open OMA.S_mo_105489 OMA.X105489 in
theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hs harg
  have key : ∀ z ∈ w.source, (deriv w.symm (w z)) ^ (h : ℂ) = (deriv w z) ^ (-(h : ℂ)) := by
    intro z hz
    rw [deriv_symm w z hz (hw z hz) (hs _ (w.map_source hz)), Complex.inv_cpow _ _ (harg z hz),
      Complex.cpow_neg]
  constructor
  · intro H u hu
    have hz := w.map_target hu
    have := H _ hz
    rw [w.right_inv hu] at this
    rw [this, ← key _ hz, w.right_inv hu]
  · intro H z hz
    rw [H _ (w.map_source hz), w.left_inv hz, key z hz]

