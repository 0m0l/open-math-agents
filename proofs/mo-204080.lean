import OMAStatements.S_mo_204080
import Mathlib

namespace OMA.S_mo_204080_proof
open OMA.S_mo_204080

lemma exists_T : ∃ T : E →L[ℝ] E →L[ℝ] E,
    ∀ u v : E, T u v = (0, u.1 * v.1 + u.1 * v.2 + u.2 * v.1) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ
    (fun u v : E => ((0 : ℝ), u.1 * v.1 + u.1 * v.2 + u.2 * v.1))
    (by intro u u' v; ext <;> simp; ring)
    (by intro c u v; ext <;> simp; ring)
    (by intro u v v'; ext <;> simp; ring)
    (by intro c u v; ext <;> simp; ring)
  let B' : E →ₗ[ℝ] E →L[ℝ] E :=
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap) ∘ₗ B
  refine ⟨LinearMap.toContinuousLinearMap B', fun u v => ?_⟩
  simp [B', B]

lemma exists_R : ∃ R : E →L[ℝ] E, ∀ a : E, R a = (0, -(a.1 / 2)) := by
  let R : E →L[ℝ] E := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
    ((-(1/2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine ⟨R, fun a => ?_⟩
  simp [R]
  ring

end OMA.S_mo_204080_proof

open OMA.S_mo_204080 OMA.S_mo_204080_proof in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  obtain ⟨T, hT⟩ := exists_T
  obtain ⟨R, hR⟩ := exists_R
  let f : E →L[ℝ] E := (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf : ∀ a : E, f a = (-a.1, a.2) := fun a => rfl
  refine ⟨f, fun _ => (0, 1), fun _ => R, fun _ => T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [hf]
  · simp [hf]
  · exact f.contDiff
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · intro x
    simp [pullVector, hf]
  · intro x a b
    rw [hT, hT]
    ext <;> simp
    ring
  · intro x a
    simp only [pullOne, hR, hT, hf]
    ext <;> simp
    ring
  · intro x
    refine ⟨(1, 0), ?_⟩
    simp only [pullOne, hR, hf]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  · rintro ⟨Q, hQ⟩
    have h := hQ 0 (1, 0) (1, 0)
    rw [hT] at h
    have h2 := congrArg Prod.snd h
    have h3 : f (1, 0) = -(1, 0) := by
      rw [hf]; ext <;> simp
    simp only [pullTwo, map_zero, h3, map_neg, neg_apply, neg_neg] at h2
    simp [hf] at h2
