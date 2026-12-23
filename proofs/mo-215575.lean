import OMAStatements.S_mo_215575
import Mathlib

namespace LocalProof
open Complex
lemma expand (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L I := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [map_add]
  have h (r : ℝ) (v : ℂ) : L ((r : ℂ) * v) = (r : ℂ) * L v := by
    simpa only [Complex.real_smul] using L.map_smul r v
  rw [h]
  simpa using congrArg (fun t => t + (w.im : ℂ) * L I) (h w.re 1)
lemma minus (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    L c - I * L (I * c) = c * (L 1 - I * L I) := by
  rw [expand L c, expand L (I*c)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
lemma plus (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    L c + I * L (I * c) = star c * (L 1 + I * L I) := by
  rw [expand L c, expand L (I*c)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
end LocalProof

open OMA.S_mo_215575 in
 theorem OMA.solution : type_of% @OMA.S_mo_215575.main := by
  intro f φ z hf hφ hI hc hz
  have chain := fderiv_comp z hf hφ
  have hi : fderiv ℝ φ z Complex.I = Complex.I * fderiv ℝ φ z 1 := by
    simpa using hI 1
  have hz' : fz (f ∘ φ) z = fderiv ℝ φ z 1 * fz f (φ z) := by
    unfold fz
    rw [chain]
    simp only [ContinuousLinearMap.comp_apply, hi]
    rw [LocalProof.minus]
    ring
  have hb' : fbarz (f ∘ φ) z = star (fderiv ℝ φ z 1) * fbarz f (φ z) := by
    unfold fbarz
    rw [chain]
    simp only [ContinuousLinearMap.comp_apply, hi]
    rw [LocalProof.plus]
    ring
  unfold beltrami
  rw [hz', hb']
  field_simp
  <;> ring
