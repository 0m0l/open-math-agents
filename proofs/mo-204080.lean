import OMAStatements.S_mo_204080
import Mathlib

open scoped ContDiff in
open OMA.S_mo_204080 in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  let f : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  let R0 : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (((0 : ℝ), (-(1 / 2) : ℝ)) : E)
  let T0 : E →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (((1 : ℝ), (0 : ℝ)) : E))
      + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (((0 : ℝ), (1 : ℝ)) : E))
  have hf : ∀ x : E, f x = (x.1, -x.2) := fun x => rfl
  have hR : ∀ a : E, R0 a = (0, -(1 / 2) * a.1) := by
    intro a
    simp [R0, mul_comm]
  have hT : ∀ a b : E, T0 a b = (a.2 * b.2, a.1 * b.1) := by
    intro a b
    simp [T0]
  refine ⟨f, fun _ => ((1 : ℝ), (0 : ℝ)), fun _ => R0, fun _ => T0, ?_, ?_, f.contDiff,
    contDiff_const, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf, hf]
    simp
  · simp
  · intro x
    simp [pullVector, hf]
  · intro x a b
    rw [hT, hT]
    simp [mul_comm]
  · intro x a
    simp only [pullOne]
    rw [hT, hR, hR, hf, hf]
    ext <;> simp
    ring
  · intro x
    refine ⟨((1 : ℝ), (0 : ℝ)), ?_⟩
    simp only [pullOne]
    rw [hR, hR, hf, hf]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  · rintro ⟨Q, hQ⟩
    have h := hQ 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))
    simp only [pullTwo] at h
    rw [hT] at h
    have h1 := congrArg Prod.fst h
    have e0 : f 0 = 0 := map_zero f
    have e1 : f ((0 : ℝ), (1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by
      rw [hf]; ext <;> simp
    have hq : Q 0 (-((0 : ℝ), (1 : ℝ))) (-((0 : ℝ), (1 : ℝ))) = Q 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
      simp only [map_neg, neg_apply, neg_neg]
    rw [e0, e1, hq, hf] at h1
    simp at h1
