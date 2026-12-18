import OMAStatements.S_mo_172931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172931.main := by
  intro E _ _ _ _ _ hdim U hU hconn ω hnd s hs hcyc
  haveI hfin : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hrank : 4 ≤ Module.finrank ℝ E := by
    have h := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex] at h
    omega
  have hzero : ∀ p ∈ U, fderiv ℝ s p = 0 := by
    intro p hp
    by_contra hne
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, fderiv ℝ s p x₀ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (ContinuousLinearMap.ext fun x => by simpa using hcon x)
    let L : E →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun y => (fderiv ℝ s p y, ω p ![y, x₀])
        map_add' := fun y z => by
          simp [AlternatingMap.map_vecCons_add]
        map_smul' := fun c y => by
          simp [AlternatingMap.map_vecCons_smul] }
    have hlt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by
      rw [Module.finrank_prod, Module.finrank_self]
      omega
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
    have hLy : (fderiv ℝ s p y, ω p ![y, x₀]) = ((0 : ℝ), (0 : ℝ)) := hy
    have h1 : fderiv ℝ s p y = 0 := (Prod.mk.inj hLy).1
    have h2 : ω p ![y, x₀] = 0 := (Prod.mk.inj hLy).2
    have h4 : ω p ![x₀, y] = 0 := by
      have h := hcyc p hp x₀ x₀ y
      rw [h1, h2] at h
      simp only [mul_zero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hx₀
    apply hy0
    apply hnd p hp y
    intro v
    have h := hcyc p hp x₀ y v
    rw [h1, h4] at h
    simp only [mul_zero, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx₀
  exact fun p hp q hq =>
    hU.is_const_of_fderiv_eq_zero hconn hs (fun x hx => hzero x hx) hp hq
