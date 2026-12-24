import OMAStatements.S_mo_512906
import Mathlib

open OMA.S_mo_512906

theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hxy hn
    have hs : x + y ≠ 0 := by
      rcases mul_eq_zero.mp hxy with h | h <;> simp_all
    refine ⟨(x + y)⁻¹, ⟨inv_ne_zero hs, ?_⟩, ?_⟩
    · refine ⟨⟨(_, _, _), ?_⟩, rfl⟩
      change ((x + y)⁻¹ * x) * ((x + y)⁻¹ * y) = 0 ∧
        (x + y)⁻¹ * x + (x + y)⁻¹ * y = 1
      constructor
      · rcases mul_eq_zero.mp hxy with h | h <;> simp [h]
      · rw [← mul_add, inv_mul_cancel₀ hs]
    · rintro r ⟨_, p, hp⟩
      have e := p.property.2
      rw [hp] at e
      change r * x + r * y = 1 at e
      rw [← mul_add] at e
      exact eq_inv_of_mul_eq_one_left e
  · intro a b
    refine ⟨?_, by simp [classes, left], by simp [classes, right]⟩
    intro γ hγ
    let s := {t : unitInterval | (γ t).val.1 = 0}
    have hc : IsClopen s := by
      constructor
      · exact isClosed_eq hγ.subtype_val.fst continuous_const
      · apply isClosed_compl_iff.mp
        have e : sᶜ = {t | (γ t).val.2.1 = 0} := by
          ext t
          change (γ t).val.1 ≠ 0 ↔ (γ t).val.2.1 = 0
          have h := (γ t).property.2
          rcases mul_eq_zero.mp (γ t).property.1 with hx | hy <;> simp_all
        rw [e]
        exact isClosed_eq hγ.subtype_val.snd.fst continuous_const
    have e : (γ 0).val.1 = 0 ↔ (γ 1).val.1 = 0 := by
      change (0 : unitInterval) ∈ s ↔ (1 : unitInterval) ∈ s
      rcases isClopen_iff.mp hc with h | h <;> simp [h]
    simp only [classes, e]
  · intro f hf
    funext p
    obtain ⟨⟨x, y, z⟩, hxy, hs⟩ := p
    change x * y = 0 at hxy
    change x + y = 1 at hs
    rcases mul_eq_zero.mp hxy with hx | hy
    · subst x
      simp only [zero_add] at hs
      subst y
      symm
      simpa [classes, right] using
        hf (fun t => right ((t : ℝ) * z)) (by unfold right; fun_prop)
    · subst y
      simp only [add_zero] at hs
      subst x
      symm
      simpa [classes, left] using
        hf (fun t => left ((t : ℝ) * z)) (by unfold left; fun_prop)
  · rintro ⟨g, hg, he⟩
    let L : unitInterval → Cone := fun t =>
      ⟨((t : ℝ), 0, 1 - (t : ℝ)), by simp; intro ht; simp [ht]⟩
    let R : unitInterval → Cone := fun t =>
      ⟨(0, (t : ℝ), 1 - (t : ℝ)), by simp; intro ht; simp [ht]⟩
    have hl := hg L (by unfold L; fun_prop)
    have hr := hg R (by unfold R; fun_prop)
    have h0 : L 0 = R 0 := by ext <;> simp [L, R]
    rw [h0, hr, he (left 0) (L 1) (by simp [L, left]),
      he (right 0) (R 1) (by simp [R, right])] at hl
    simp [classes, left, right] at hl
