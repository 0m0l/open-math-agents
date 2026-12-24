import OMAStatements.S_mo_422884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422884.main := by
  intro Λ μ β δ γ a u v S I R hμ ha hI hS hI' hR t ht
  set f : ℝ → ℝ := fun s => (S s + I s + R s - Λ / μ) * Real.exp (μ * s) with hf
  have hd : ∀ s, 0 ≤ s → HasDerivAt f (-(a * I s) * Real.exp (μ * s)) s := by
    intro s hs
    have h1 := (((hS s hs).add (hI' s hs)).add (hR s hs)).sub_const (Λ / μ)
    have h2 := ((hasDerivAt_id s).const_mul μ).exp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    simp only [id, Pi.add_apply]
    field_simp
    ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro s hs
      exact (hd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hd s (le_of_lt hs)).deriv]
      have := mul_nonneg (mul_nonneg ha (hI s (le_of_lt hs))) (Real.exp_pos (μ * s)).le
      linarith
  have key := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hf, mul_zero, Real.exp_zero, mul_one] at key
  have h4 := mul_le_mul_of_nonneg_right key (Real.exp_pos (-μ * t)).le
  rw [mul_assoc, ← Real.exp_add] at h4
  have : μ * t + -μ * t = 0 := by ring
  rw [this, Real.exp_zero, mul_one] at h4
  linarith
