import OMAStatements.S_mo_366614
import Mathlib

namespace OMA.S_mo_366614
open Complex

lemma not_diff : ¬ Differentiable ℂ (fun z : ℂ => (starRingEnd ℂ) z) := by
  intro h
  have hd := (h 0).hasDerivAt
  set d := deriv (fun z : ℂ => (starRingEnd ℂ) z) 0
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ => (starRingEnd ℂ) (y : ℂ)) d 0 := by
    have := hd.comp_ofReal (z := 0)
    simpa using this
  have h1' : HasDerivAt (fun y : ℝ => (starRingEnd ℂ) (y : ℂ)) 1 0 := by
    simp only [Complex.conj_ofReal]; exact hid
  have e1 : d = 1 := h1.unique h1'
  have hd' : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) z) d ((fun w : ℂ => w * I) 0) := by
    simpa using hd
  have h2 : HasDerivAt ((fun z : ℂ => (starRingEnd ℂ) z) ∘ (fun w : ℂ => w * I)) (d * (1 * I)) 0 :=
    hd'.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).mul_const I)
  have h3 : HasDerivAt (fun y : ℝ => ((fun z : ℂ => (starRingEnd ℂ) z) ∘ (fun w : ℂ => w * I)) (y : ℂ))
      (d * (1 * I)) 0 := by
    have := h2.comp_ofReal (z := 0)
    simpa using this
  have h3' : HasDerivAt (fun y : ℝ => ((fun z : ℂ => (starRingEnd ℂ) z) ∘ (fun w : ℂ => w * I)) (y : ℂ))
      (-(1 * I)) 0 := by
    have : (fun y : ℝ => ((fun z : ℂ => (starRingEnd ℂ) z) ∘ (fun w : ℂ => w * I)) (y : ℂ)) =
        fun y : ℝ => -((y : ℂ) * I) := by
      funext y; simp
    rw [this]
    exact (hid.mul_const I).neg
  have e2 := h3.unique h3'
  rw [e1] at e2
  have : (2 : ℂ) * I = 0 := by linear_combination e2
  simp at this

end OMA.S_mo_366614

open Complex OMA.S_mo_366614 in
theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  refine ⟨fun z => (starRingEnd ℂ) z, Complex.continuous_conj, not_diff, ?_, ?_, ?_⟩
  · intro A _ _ _ ε _ z
    exact
      { toFun := fun a => ⟨a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z), by
          rw [map_add, AlgHom.commutes, a.property]; simp⟩
        invFun := fun b => ⟨b.val - algebraMap ℂ A ((starRingEnd ℂ) z - z), by
          rw [map_sub, AlgHom.commutes, b.property]; simp⟩
        left_inv := fun a => Subtype.ext (by simp)
        right_inv := fun b => Subtype.ext (by simp) }
  · intro A B _ _ _ _ _ _ ε δ hε hδ g hg z a
    show g a.val + algebraMap ℂ B ((starRingEnd ℂ) z - z) =
      g (a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z))
    rw [map_add, AlgHom.commutes]
  · intro ε hε z a
    show (a.val + algebraMap ℂ (DualNumber ℂ) ((starRingEnd ℂ) z - z)).snd = a.val.snd
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, add_zero]
