import OMAStatements.S_mo_262524
import Mathlib

open OMA.S_mo_262524

theorem OMA.aux_jac_mo_262524 {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (ι : E →ₗ[ℂ] F) (hι : Function.Injective ι) (T₁ : E →ₗ[ℂ] E) (T₂ : F →ₗ[ℂ] F)
    (h1 : ∀ x, T₂ (ι x) = ι (T₁ x)) (h2 : ∀ y, ∃ x, ι x = T₂ y) (z : ℂ) (hz : z ≠ 0) :
    Function.Bijective (fun y => z • y - T₂ y) ↔ Function.Bijective (fun x => z • x - T₁ x) := by
  choose S hS using h2
  have hc : ∀ v, z • ι v - T₂ (ι v) = ι (z • v - T₁ v) := by
    intro v; rw [map_sub, map_smul, h1]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro x x' hxx'
      simp only at hxx'
      apply hι
      apply hinj
      show z • ι x - T₂ (ι x) = z • ι x' - T₂ (ι x')
      rw [hc, hc, hxx']
    · intro b
      obtain ⟨y, hy⟩ := hsurj (ι b)
      simp only at hy
      refine ⟨z⁻¹ • (b + S y), ?_⟩
      show z • (z⁻¹ • (b + S y)) - T₁ (z⁻¹ • (b + S y)) = b
      apply hι
      rw [← hc]
      have hv : ι (z⁻¹ • (b + S y)) = z⁻¹ • (ι b + T₂ y) := by rw [map_smul, map_add, hS]
      rw [hv, map_smul, map_add, ← hy, map_sub, map_smul]
      simp only [sub_add_cancel, smul_smul, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz, mul_one, one_smul]
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro y y' hyy'
      simp only at hyy'
      have hT : ∀ v, z • v - T₂ v = 0 → v = 0 := by
        intro v hv
        have hSv : S v = 0 := by
          apply hinj
          show z • S v - T₁ (S v) = z • 0 - T₁ 0
          rw [smul_zero, map_zero, sub_zero]
          apply hι
          rw [map_sub, map_smul, ← h1, hS, map_zero, ← map_smul, ← map_sub, hv, map_zero]
        have : T₂ v = 0 := by rw [← hS, hSv, map_zero]
        rw [this, sub_zero] at hv
        exact (smul_eq_zero.1 hv).resolve_left hz
      have e : z • (y - y') - T₂ (y - y') = (z • y - T₂ y) - (z • y' - T₂ y') := by
        rw [map_sub, smul_sub]; abel
      exact sub_eq_zero.1 (hT _ (by rw [e, hyy', sub_self]))
    · intro c
      obtain ⟨x, hx⟩ := hsurj (S c)
      simp only at hx
      refine ⟨z⁻¹ • (c + ι x), ?_⟩
      show z • (z⁻¹ • (c + ι x)) - T₂ (z⁻¹ • (c + ι x)) = c
      rw [map_smul, map_add, h1, ← hS c, ← map_add]
      have e1 : S c + T₁ x = z • x := by rw [← hx]; abel
      rw [e1, map_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, smul_smul,
        inv_mul_cancel₀ hz, one_smul, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ h1 h2 z hz
  have hι : Function.Injective inclusion := by
    intro x y hxy
    ext i
    have := congrArg (fun v : Seq 2 => (v : ℕ → ℂ) i) hxy
    exact this
  have h1' : ∀ x, T₂.toLinearMap (inclusion x) = inclusion (T₁.toLinearMap x) := fun x => h1 x
  have h2' : ∀ y, ∃ x, inclusion x = T₂.toLinearMap y := h2
  have key := OMA.aux_jac_mo_262524 inclusion hι T₁.toLinearMap T₂.toLinearMap h1' h2' z hz
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  have e1 : ⇑(algebraMap ℂ (Seq 2 →L[ℂ] Seq 2) z - T₂) = fun y => z • y - T₂ y := by
    funext y; simp [Algebra.algebraMap_eq_smul_one]
  have e2 : ⇑(algebraMap ℂ (Seq 1 →L[ℂ] Seq 1) z - T₁) = fun x => z • x - T₁ x := by
    funext x; simp [Algebra.algebraMap_eq_smul_one]
  rw [e1, e2]
  exact not_congr key
