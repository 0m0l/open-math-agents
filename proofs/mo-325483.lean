import OMAStatements.S_mo_325483
import Mathlib

namespace R325483

open OMA.S_mo_325483 Polynomial

noncomputable def rt : OMA.S_mo_325483.R := AdjoinRoot.root (X ^ 2 + 1 : ℤ[X])

lemma root_sq : rt ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℤ[X])
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact h

lemma pt_im (r : Points OMA.S_mo_325483.R) : (r rt).im ≠ 0 := by
  have hz : r rt ^ 2 + 1 = 0 := by
    have := congrArg r root_sq
    simpa using this
  intro him
  have h2 := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, pow_two, Complex.mul_re, him,
    mul_zero, sub_zero] at h2
  nlinarith [mul_self_nonneg (r rt).re]

end R325483

theorem OMA.solution : type_of% @OMA.S_mo_325483.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T U _ _ g h hgh
    obtain ⟨F⟩ := hgh
    funext x
    induction x using Quotient.inductionOn with
    | h t =>
      have hc : Continuous fun s : unitInterval => F (s, t) := by fun_prop
      let γ : Path (g t) (h t) :=
        { toFun := fun s => F (s, t)
          continuous_toFun := hc
          source' := F.apply_zero t
          target' := F.apply_one t }
      exact Quotient.sound ⟨γ⟩
  · intro A B T U _ _ _ _ g a b ⟨f, hf⟩ x
    rw [hf, Equiv.apply_symm_apply, hf, Equiv.apply_symm_apply]
    induction x using Quotient.inductionOn with
    | h p => rfl
  · let p : OMA.S_mo_325483.Points OMA.S_mo_325483.R :=
      AdjoinRoot.lift (Int.castRingHom ℂ) Complex.I (by simp [Complex.I_sq])
    refine ⟨p, ?_⟩
    rintro ⟨a, b, f, hf⟩
    let q : OMA.S_mo_325483.Points OMA.S_mo_325483.R := (starRingEnd ℂ).comp p
    have hc : ∀ t, OMA.S_mo_325483.components
        (ContinuousMap.const (OMA.S_mo_325483.Points OMA.S_mo_325483.R) p) t =
          ZerothHomotopy.mk p := by
      intro t
      induction t using Quotient.inductionOn with
      | h t => rfl
    have e1 := hf (a.symm (ZerothHomotopy.mk p))
    have e2 := hf (a.symm (ZerothHomotopy.mk q))
    rw [hc, Equiv.apply_symm_apply] at e1 e2
    have e3 : ZerothHomotopy.mk (OMA.S_mo_325483.evalPoints f p) =
        ZerothHomotopy.mk (OMA.S_mo_325483.evalPoints f q) := e1.symm.trans e2
    have hj : Joined (OMA.S_mo_325483.evalPoints f p) (OMA.S_mo_325483.evalPoints f q) :=
      Quotient.exact e3
    obtain ⟨γ⟩ := hj
    have hcont : Continuous (fun s : unitInterval => ((γ s) R325483.rt).im) :=
      Complex.continuous_im.comp ((continuous_apply _).comp (continuous_induced_dom.comp γ.continuous))
    have h0 : ((γ 0) R325483.rt).im = ((OMA.S_mo_325483.evalPoints f p) R325483.rt).im := by
      rw [γ.source]
    have h1 : ((γ 1) R325483.rt).im = -((OMA.S_mo_325483.evalPoints f p) R325483.rt).im := by
      rw [γ.target]
      exact Complex.conj_im _
    have hz := R325483.pt_im (OMA.S_mo_325483.evalPoints f p)
    obtain ⟨s, hs⟩ : ∃ s, ((γ s) R325483.rt).im = 0 := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · exact intermediate_value_univ 0 1 hcont
          (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by beta_reduce; rw [h0]; linarith,
            by beta_reduce; rw [h1]; linarith⟩)
      · exact intermediate_value_univ 1 0 hcont
          (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by beta_reduce; rw [h1]; linarith,
            by beta_reduce; rw [h0]; linarith⟩)
    exact R325483.pt_im (γ s) hs
