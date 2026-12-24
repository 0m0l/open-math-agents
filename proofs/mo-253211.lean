import OMAStatements.S_mo_253211
import Mathlib

open OMA.S_mo_253211
open scoped ComplexOrder CStarAlgebra
noncomputable section
namespace OMA_Helpers

theorem lift_norm {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (q : A →⋆ₙₐ[ℂ] B) (x : A) : ∃ y : A, q y = q x ∧ ‖y‖ ≤ ‖q x‖ := by
  rcases (norm_nonneg (q x)).eq_or_lt with h0 | hc
  · exact ⟨0, by rw [map_zero, eq_comm, ← norm_eq_zero, ← h0], by simp⟩
  set c := ‖q x‖ with hcdef
  let g : ℝ → ℝ := fun t => 1 - c / max c (√|t|)
  have hm (t : ℝ) : 0 < max c (√|t|) := lt_max_of_lt_left hc
  have hg : Continuous g := by
    unfold g
    exact continuous_const.sub (continuous_const.div (by fun_prop) fun t => (hm t).ne')
  have hg0 : g 0 = 0 := by simp [g, hc.le, hc.ne']
  have hP : IsSelfAdjoint (star x * x) := IsSelfAdjoint.star_mul_self x
  have hG : IsSelfAdjoint (cfcₙ g (star x * x)) := cfcₙ_predicate g _
  have hqG : q (cfcₙ g (star x * x)) = 0 := by
    have hq : Continuous q := by fun_prop
    have hs : IsSelfAdjoint (q (star x * x)) := hP.map q
    rw [q.map_cfcₙ g (star x * x) hg.continuousOn hg0 hq hP hs]
    rw [← cfcₙ_zero ℝ (q (star x * x))]
    apply cfcₙ_congr
    intro t ht
    have h1 := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le (𝕜 := ℝ) (q (star x * x)) ht hs
    rw [map_mul, map_star, CStarRing.norm_star_mul_self, ← hcdef, Real.norm_eq_abs] at h1
    have h2 : √|t| ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, by nlinarith⟩
    simp [g, max_eq_left h2, hc.ne']
  refine ⟨x - x * cfcₙ g (star x * x), by rw [map_sub, map_mul, hqG, mul_zero, sub_zero], ?_⟩
  have key : star (x - x * cfcₙ g (star x * x)) * (x - x * cfcₙ g (star x * x)) =
      cfcₙ (fun t => (t - g t * t) - (t - g t * t) * g t) (star x * x) := by
    have hgc := hg.continuousOn (s := quasispectrum ℝ (star x * x))
    rw [cfcₙ_sub (fun t => t - g t * t) (fun t => (t - g t * t) * g t) _ (by fun_prop) (by simp)
        (by fun_prop) (by simp),
      cfcₙ_mul (fun t => t - g t * t) g _ (by fun_prop) (by simp) hgc hg0,
      cfcₙ_sub (fun t => t) (fun t => g t * t) _ (by fun_prop) (by simp)
        (by fun_prop) (by simp),
      cfcₙ_mul g (fun t => t) _ hgc hg0 (by fun_prop) (by simp), cfcₙ_id' ℝ (star x * x)]
    rw [star_sub, star_mul, hG.star_eq]
    noncomm_ring
  have hn : ‖x - x * cfcₙ g (star x * x)‖ * ‖x - x * cfcₙ g (star x * x)‖ ≤ c * c := by
    rw [← CStarRing.norm_star_mul_self, key]
    apply norm_cfcₙ_le
    intro t _
    have e : (t - g t * t) - (t - g t * t) * g t = t * (c / max c (√|t|)) ^ 2 := by
      simp only [g]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (c / max c (√|t|))), div_pow,
      mul_div_assoc', div_le_iff₀ (pow_pos (hm t) 2)]
    have h3 : |t| ≤ max c (√|t|) ^ 2 := by
      calc |t| = √|t| ^ 2 := (Real.sq_sqrt (abs_nonneg t)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg c)]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) hc.le).mpr hn

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_253211.main := by
  intro J A B _ _ _ _ _ _ _ _ _ i q _ _ hq _ hA H _ _ _ π T K hK hT n Y
  choose s hs using hq
  obtain ⟨X, hX, hXn⟩ := OMA_Helpers.lift_norm (CStarMatrix.mapₙₐ (n := Fin n) q) (Y.map s)
  have e : CStarMatrix.mapₙₐ (n := Fin n) q (Y.map s) = Y := by
    ext i j
    exact hs _
  rw [e] at hX hXn
  have h := hA H (π.comp q) T K hK (fun a => (hT (q a)).trans
    (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le q a) hK)) n X
  have e2 : X.map (fun a => (π.comp q) a * T - T * (π.comp q) a) =
      Y.map (fun a => π a * T - T * π a) := by
    rw [← hX]
    ext i j
    rfl
  rw [e2] at h
  exact h.trans (mul_le_mul_of_nonneg_left hXn (by positivity))
