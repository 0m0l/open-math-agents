import OMAStatements.S_mo_435102
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_435102.main := by
  have hx3 : OMA.S_mo_435102.x ^ 3 = 0 := by
    have := AdjoinRoot.eval₂_root ((X : ℚ[X]) ^ 3)
    simpa [OMA.S_mo_435102.x] using this
  set x := OMA.S_mo_435102.x with hxdef
  have h1 : ((X : ℚ[X]) ^ 3).eval₂ (Algebra.ofId ℚ OMA.S_mo_435102.Jet) (x + x ^ 2) = 0 := by
    rw [eval₂_X_pow, show (x + x ^ 2) ^ 3 = x ^ 3 * (1 + x) ^ 3 by ring, hx3, zero_mul]
  have h2 : ((X : ℚ[X]) ^ 3).eval₂ (Algebra.ofId ℚ OMA.S_mo_435102.Jet) (x - x ^ 2) = 0 := by
    rw [eval₂_X_pow, show (x - x ^ 2) ^ 3 = x ^ 3 * (1 - x) ^ 3 by ring, hx3, zero_mul]
  let f := AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ _) (x + x ^ 2) h1
  let g := AdjoinRoot.liftAlgHom ((X : ℚ[X]) ^ 3) (Algebra.ofId ℚ _) (x - x ^ 2) h2
  have hf : f x = x + x ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g x = x - x ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfg : f.comp g = AlgHom.id ℚ _ := by
    apply AdjoinRoot.algHom_ext
    show f (g x) = x
    rw [hg, map_sub, map_pow, hf]
    linear_combination (-(2 + x)) * hx3
  have hgf : g.comp f = AlgHom.id ℚ _ := by
    apply AdjoinRoot.algHom_ext
    show g (f x) = x
    rw [hf, map_add, map_pow, hg]
    linear_combination (x - 2) * hx3
  let σ := AlgEquiv.ofAlgHom f g hfg hgf
  have hσx : σ x = x + x ^ 2 := hf
  have hb : ∀ z : OMA.S_mo_435102.Jet, x ^ 2 * σ z = x ^ 2 * z := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      have hz : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) p = aeval x p := (AdjoinRoot.aeval_eq p).symm
      have hσ : σ (AdjoinRoot.mk ((X : ℚ[X]) ^ 3) p) = aeval (x + x ^ 2) p := by
        rw [hz, ← hσx, Polynomial.aeval_algHom_apply]
      rw [hσ, hz]
      obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (x + x ^ 2) x
        (p.map (algebraMap ℚ OMA.S_mo_435102.Jet))
      rw [eval_map_algebraMap, eval_map_algebraMap,
        show x + x ^ 2 - x = x ^ 2 by ring] at hc
      linear_combination x ^ 2 * hc + x * c * hx3
  have hx2 : x ^ 2 ≠ 0 := by
    intro h
    have h0 : AdjoinRoot.mk ((X : ℚ[X]) ^ 3) (X ^ 2) = 0 := by
      rw [map_pow, AdjoinRoot.mk_X]; exact h
    rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at h0
    have := h0 2 (by norm_num)
    simp at this
  refine ⟨σ, hσx, hb, fun y hy => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
  obtain ⟨u, hu⟩ := hy
  have hyu : y = x + u * x ^ 2 := by linear_combination -hu
  intro hσy
  have hσx2 : σ (x ^ 2) = x ^ 2 := by
    rw [map_pow, hσx]; linear_combination (2 + x) * hx3
  have key : σ y = y + x ^ 2 := by
    rw [hyu, map_add, map_mul, hσx2, mul_comm (σ u), hb u, hσx]; ring
  rw [hσy] at key
  exact hx2 (by linear_combination -key)
