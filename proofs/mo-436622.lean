import OMAStatements.S_mo_436622
import Mathlib

open OMA.S_mo_436622

private lemma hrel : y⁻¹ * x ^ 2 * y = x ^ 3 := by
  have h := PresentedGroup.one_of_mem (rels := ({(FreeGroup.of 1)⁻¹ * FreeGroup.of 0 ^ 2 *
    FreeGroup.of 1 * (FreeGroup.of 0 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
    (Set.mem_singleton _)
  simp only [map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.mp h

private lemma hconj (k : ℕ) : y⁻¹ * x ^ (2 * k) * y = x ^ (3 * k) := by
  have : ∀ g : BS23, MulAut.conj y⁻¹ g = y⁻¹ * g * y := by
    intro g; simp [MulAut.conj_apply]
  have h2 := this (x ^ 2)
  rw [hrel] at h2
  rw [← this, pow_mul, map_pow, h2, ← pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_436622.main := by
  let F : Fin 2 → BS23 := ![x ^ 6, y]
  have hF : ∀ r ∈ ({(FreeGroup.of 1)⁻¹ * FreeGroup.of 0 ^ 2 * FreeGroup.of 1 *
      (FreeGroup.of 0 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))), FreeGroup.lift F r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, F, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_inv_eq_one, ← pow_mul, ← pow_mul]
    exact hconj 6
  let f : BS23 →* BS23 := PresentedGroup.toGroup hF
  have hfx : f x = x ^ 6 := PresentedGroup.toGroup.of hF
  have hfy : f y = y := PresentedGroup.toGroup.of hF
  refine ⟨f, hfx, hfy, ?_⟩
  have hx6 : x ^ 6 ∈ f.range := ⟨x, hfx⟩
  have hy : y ∈ f.range := ⟨y, hfy⟩
  have hx9 : x ^ 9 ∈ f.range := by
    have := hconj 3
    rw [show 2 * 3 = 6 by rfl, show 3 * 3 = 9 by rfl] at this
    rw [← this]
    exact mul_mem (mul_mem (inv_mem hy) hx6) hy
  have hx3 : x ^ 3 ∈ f.range := by
    have : x ^ 3 = x ^ 9 * (x ^ 6)⁻¹ := by group
    rw [this]; exact mul_mem hx9 (inv_mem hx6)
  have hx2 : x ^ 2 ∈ f.range := by
    have : x ^ 2 = y * x ^ 3 * y⁻¹ := by rw [← hrel]; group
    rw [this]; exact mul_mem (mul_mem hy hx3) (inv_mem hy)
  have hx1 : x ∈ f.range := by
    have : x = x ^ 3 * (x ^ 2)⁻¹ := by group
    rw [this]; exact mul_mem hx3 (inv_mem hx2)
  intro g
  have : g ∈ f.range := by
    apply PresentedGroup.generated_by
    intro j
    fin_cases j
    · exact hx1
    · exact hy
  exact this
