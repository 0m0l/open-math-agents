import OMAStatements.S_mo_356784
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
-- Credit: @NotAnonymous33

namespace CircleExample
open OMA.S_mo_356784 Polynomial
open scoped Real ContDiff
noncomputable section

def first (p : ℂ[X]) : torus := by
  refine ⟨fun z => p.eval (Real.cos z.2 : ℂ),?_,fun _ _ => rfl,?_⟩
  · have hp : ContDiff ℝ ∞ (fun z : ℂ => p.eval z) := by
      simpa using (p.contDiff_aeval (𝕜 := ℂ) ∞).restrict_scalars ℝ
    exact hp.comp (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.cos z.2) by fun_prop))
  · intro x y
    simp only [Real.cos_add_two_pi]

def firstMap : ℂ[X] →ₗ[ℂ] torus where
  toFun := first
  map_add' := by
    intro p q
    apply Subtype.ext
    funext z
    simp [first]
  map_smul' := by
    intro c p
    apply Subtype.ext
    funext z
    simp [first,Polynomial.smul_eq_C_mul]

lemma inj : Function.Injective firstMap := by
  intro p q he
  apply eq_of_infinite_eval_eq
  apply (Real.range_cos_infinite.image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  exact congrArg (fun f : torus => f.val (0,y)) he

lemma obstruction (U : torus ≃ₗ[ℂ] torus) (P : torus →ₗ[ℂ] torus)
    (hd : ∀ (f : torus) (x y : ℝ), (U (P f)).val (x,y) =
        deriv (fun t => (U f).val (t,y)) x) :
    ¬ FiniteDimensional ℂ (LinearMap.ker P) := by
  let I := U.symm.toLinearMap.comp firstMap
  have hi : Function.Injective I := U.symm.injective.comp inj
  have hv : ∀ p, I p ∈ LinearMap.ker P := by
    intro p
    apply LinearMap.mem_ker.mpr
    apply U.injective
    rw [map_zero]
    apply Subtype.ext
    funext z
    obtain ⟨x,y⟩ := z
    rw [hd]
    simp [I,firstMap,first,deriv_const']
  intro h
  exact Polynomial.not_finite (R := ℂ)
    (FiniteDimensional.of_injective (I.codRestrict (LinearMap.ker P) hv)
      (fun _ _ he => hi (congrArg (fun a : LinearMap.ker P => a.val) he)))

end
end CircleExample

namespace CircleExample
open OMA.S_mo_356784
open scoped Real ContDiff
noncomputable section

lemma circData (f : ℝ → ℂ) (h : circ f) :
    circ (F f) ∧ circ (B f) ∧ B (F f) = f ∧ F (B f) = f ∧
    deriv (F f) = F (-deriv f) := by
  obtain ⟨hd,hp⟩ := h
  have hneg (x : ℝ) : f (-(x + 2*π)) = f (-x) := by
    rw [show -(x + 2*π) = -x - 2*π by ring,hp.sub_eq]
  have hsub (x : ℝ) : f (π - (x + 2*π)) = f (π-x) := by
    rw [show π - (x + 2*π) = (π-x) - 2*π by ring,hp.sub_eq]
  have he (x : ℝ) : f (π - -x) = f (-(π-x)) := by
    rw [show π - -x = -(π-x) + 2*π by ring,hp]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · unfold F; fun_prop
  · intro x; rw [F,F,hneg,hsub]
  · unfold B; fun_prop
  · intro x; rw [B,B,hneg,hsub]
  · funext x
    simp only [F,B,neg_neg,he,sub_sub_cancel]
    ring
  · funext x
    simp only [F,B,neg_neg,he,sub_sub_cancel]
    ring
  · have hd' := hd.differentiable (by simp)
    have h₁ : Differentiable ℝ (fun t : ℝ => f (-t)) := by fun_prop
    have h₂ : Differentiable ℝ (fun t : ℝ => f (π-t)) := by fun_prop
    funext x
    have h3 := (((h₁ x).hasDerivAt.const_mul (2:ℂ)).add (h₂ x).hasDerivAt).deriv
    rw [deriv_comp_neg,deriv_comp_const_sub] at h3
    exact h3

end
end CircleExample

open CircleExample OMA.S_mo_356784 in
theorem OMA.solution : type_of% @OMA.S_mo_356784.main := by
  refine ⟨?_,circData,fun _ => neg_ne_zero.mpr,obstruction⟩
  intro f g c
  funext x
  simp only [F,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
