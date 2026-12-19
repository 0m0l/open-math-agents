import OMAStatements.S_mo_260421
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H hsmul hadd hsymm
  dsimp only
  have hanti : ∀ u v : V, (H v u).im = -(H u v).im := by
    intro u v
    rw [hsymm u v, Complex.star_def, Complex.conj_im]
  refine ⟨fun u => ?_, hanti, fun r u v => ?_, fun u₁ u₂ v => ?_,
    fun r u v => ?_, fun u v₁ v₂ => ?_, fun u v => ?_⟩
  · have h := hanti u u
    linarith
  · rw [hsmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  · rw [hadd, Complex.add_im]
  · rw [hanti, hsmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hanti]
    ring
  · have h1 := hanti (v₁ + v₂) u
    have h2 := hanti v₁ u
    have h3 := hanti v₂ u
    rw [hadd, Complex.add_im] at h1
    linarith
  · apply Complex.ext
    · simp [hsmul]
    · simp [hsmul]
