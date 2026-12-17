import OMAStatements.S_mo_23454
import Mathlib

open OMA.S_mo_23454

lemma h234_slice (g : E → ℝ) (hg : Differentiable ℝ g) (a b z : ℝ) :
    HasDerivAt (fun s : ℝ => g ((s, b), z)) (fderiv ℝ g ((a, b), z) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) a := by
  have hl : HasDerivAt (fun s : ℝ => (((s, b), z) : E)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) a := by
    refine ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)).prodMk (hasDerivAt_const a z) |>.congr_deriv ?_
    rfl
  have := (hg ((a, b), z)).hasFDerivAt.comp_hasDerivAt a hl
  exact this

lemma h234_slice2 (g : E → ℝ) (hg : Differentiable ℝ g) (a b z : ℝ) :
    HasDerivAt (fun t : ℝ => g ((a, t), z)) (fderiv ℝ g ((a, b), z) (((0 : ℝ), (1 : ℝ)), (0 : ℝ))) b := by
  have hl : HasDerivAt (fun t : ℝ => (((a, t), z) : E)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) b := by
    refine ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)).prodMk (hasDerivAt_const b z) |>.congr_deriv ?_
    rfl
  have := (hg ((a, b), z)).hasFDerivAt.comp_hasDerivAt b hl
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_23454.main := by
  refine ⟨fun _ => 0, fun p => (0, p.1), contDiff_const, ?_, ?_⟩
  · exact contDiff_const.prodMk (contDiff_fst)
  rintro ⟨g, k, hg, hk, hkg, hgk, hD⟩
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  set z := k ((1, 0), 1) with hz
  have hg1 : g ((1, 0), z) = 1 := hgk (1, 0) 1
  -- derivative in the first coordinate vanishes
  have hs : ∀ a b, fderiv ℝ g ((a, b), z) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) = 0 := by
    intro a b
    have := hD ((a, b), z) (1, 0)
    simpa [liftV] using this
  have ht : ∀ a b, fderiv ℝ g ((a, b), z) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) = g ((a, b), z) * a := by
    intro a b
    have := hD ((a, b), z) (0, 1)
    simpa [liftV] using this
  have hconst : ∀ b, g ((1, b), z) = g ((0, b), z) := by
    intro b
    have hd : ∀ s, HasDerivAt (fun s : ℝ => g ((s, b), z)) 0 s := by
      intro s
      have := h234_slice g hgd s b z
      rwa [hs] at this
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 1 0
  have hfun : (fun t : ℝ => g ((1, t), z)) = (fun t : ℝ => g ((0, t), z)) := funext hconst
  have d1 := h234_slice2 g hgd 1 0 z
  have d0 := h234_slice2 g hgd 0 0 z
  rw [ht] at d1 d0
  rw [hfun] at d1
  have := d1.unique d0
  rw [hg1] at this
  norm_num at this
