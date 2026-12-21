import OMAStatements.S_mo_290277
import Mathlib

-- Problem: mo-290277
-- Upstream: https://mathoverflow.net/questions/290277
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_290277 in
theorem OMA.solution : type_of% @OMA.S_mo_290277.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c d hc z
      show ((a*(c*z.1.1+d)+b, z.1.2/c/a), z.2) = ((a*c*z.1.1+(a*d+b), z.1.2/(a*c)), z.2)
      rw [div_div, mul_comm c a, show a*(c*z.1.1+d)+b = a*c*z.1.1+(a*d+b) by ring]
    · intro z
      show ((1*z.1.1+0, z.1.2/1), z.2) = z ∧ ((a⁻¹*(a*z.1.1+b) + -b/a, z.1.2/a/a⁻¹), z.2) = z
      refine ⟨by simp, Prod.ext (Prod.ext ?_ ?_) rfl⟩ <;> dsimp only <;>
        first | (field_simp; ring) | field_simp | simp
    · intro h
      have h1 := h ((0, 1), (0, 0))
      simp only [act, Prod.mk.injEq] at h1
      obtain ⟨⟨hb, ha1⟩, -⟩ := h1
      refine ⟨?_, by simpa using hb⟩
      field_simp at ha1
      linarith
    · intro u v
      simp only [omega, act]
      field_simp
      ring
    · intro z
      simp only [J, act, Prod.mk.injEq]
      refine ⟨?_, trivial⟩
      rw [show (a*z.1.1+b)*(z.1.2/a) = z.1.1*(a*(z.1.2/a)) + b/a*z.1.2 by ring, mul_div_cancel₀ _ ha]
  · intro r s z u
    refine ⟨?_, ?_⟩
    · show HasDerivAt (fun t : ℝ => ((((1+t*r)*z.1.1 + t*s, z.1.2/(1+t*r)), z.2) : Phase)) _ 0
      have h1 : HasDerivAt (fun t : ℝ => (1+t*r)*z.1.1 + t*s) (r*z.1.1+s) 0 := by
        have := (((hasDerivAt_id (0:ℝ)).mul_const r).const_add 1).mul_const z.1.1
        have := this.add ((hasDerivAt_id (0:ℝ)).mul_const s)
        convert this using 1 <;> first | rfl | ring | simp
      have h2 : HasDerivAt (fun t : ℝ => z.1.2/(1+t*r)) (-r*z.1.2) 0 := by
        have h' : HasDerivAt (fun t : ℝ => 1+t*r) r 0 := by
          simpa using ((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1
        have := (hasDerivAt_const (0:ℝ) z.1.2).div h' (by simp)
        exact this.congr_deriv (by ring)
      exact (h1.prodMk h2).prodMk (hasDerivAt_const _ _)
    · show HasDerivAt (fun t : ℝ => r*((z.1.1 + t*u.1.1)*(z.1.2+t*u.1.2)) + s*(z.1.2+t*u.1.2)) _ 0
      have hx : HasDerivAt (fun t : ℝ => z.1.1 + t*u.1.1) u.1.1 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const u.1.1).const_add z.1.1
      have hy : HasDerivAt (fun t : ℝ => z.1.2 + t*u.1.2) u.1.2 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const u.1.2).const_add z.1.2
      have := ((hx.mul hy).const_mul r).add (hy.const_mul s)
      exact this.congr_deriv (by unfold omega; ring)
  · intro z hz
    have g1 : OMA.S_mo_290277.gradient (fun p => (J p).1) z = ((z.1.2, z.1.1), (0, 0)) := by
      simp [OMA.S_mo_290277.gradient, J]
    have g2 : OMA.S_mo_290277.gradient (fun p => (J p).2) z = ((0, 1), (0, 0)) := by
      simp [OMA.S_mo_290277.gradient, J]
    simp only [g1, g2]
    refine ⟨?_, by simp [omega]⟩
    intro r s h
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at h
    have hr : r = 0 := by
      have := h.1.1
      have : r * z.1.2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hz
    subst hr
    refine ⟨rfl, by linarith [h.1.2]⟩
  · intro F G z
    have gF : ∀ H : ℝ × ℝ → ℝ, ∃ p q : ℝ, OMA.S_mo_290277.gradient (H ∘ J) z = ((p, q), (0, 0)) := by
      intro H
      exact ⟨_, _, Prod.ext rfl (by simp [OMA.S_mo_290277.gradient, J])⟩
    obtain ⟨p, q, hu⟩ := gF F
    obtain ⟨p', q', hv⟩ := gF G
    simp only [hu, hv]
    intro hom hind
    simp only [omega] at hom
    by_cases h1 : p = 0
    · by_cases h2 : q = 0
      · have := hind 1 0 (by simp [h1, h2])
        simp at this
      · have := hind q' (-q) (by
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero, h1]
          refine ⟨⟨?_, by ring⟩, by ring, by ring⟩
          subst h1; nlinarith)
        exact h2 (by linarith [this.2])
    · have := hind p' (-p) (by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero]
        refine ⟨⟨by ring, by linarith⟩, by ring, by ring⟩)
      exact h1 (by linarith [this.2])
