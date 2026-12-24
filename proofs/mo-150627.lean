import OMAStatements.S_mo_150627
import Mathlib

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_150627.main := by
  intro H _ _ _
  constructor
  · intro ι b L R
    set r := (toDual ℂ H).symm R with hr
    set l := (toDual ℂ H).symm L with hl
    have hR : ∀ x, R x = ⟪r, x⟫_ℂ := fun x => by
      rw [hr, toDual_symm_apply]
    have hL : ∀ x, L x = ⟪l, x⟫_ℂ := fun x => by
      rw [hl, toDual_symm_apply]
    have key : ∀ i, L (b i) * conj (R (b i)) = ⟪l, b i⟫_ℂ * ⟪b i, r⟫_ℂ := by
      intro i
      rw [hL, hR, inner_conj_symm]
    have h := b.hasSum_inner_mul_inner l r
    rw [← hL] at h
    simp only [← key] at h
    exact ⟨h, h.summable.norm⟩
  · intro b
    let c : ℕ → ℂ := fun n => (1/2 : ℂ)^n
    have hc : Memℓp c 2 := by
      apply memℓp_gen
      have : (fun i => ‖c i‖ ^ (2 : ENNReal).toReal) = fun i => (1/4 : ℝ)^i := by
        funext i
        simp only [c, norm_pow, ENNReal.toReal_ofNat, Real.rpow_two]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [this]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let v : H := b.repr.symm ⟨c, hc⟩
    have hv : ∀ i, ⟪v, b i⟫_ℂ = (1/2 : ℂ)^i := by
      intro i
      have h1 : ⟪b i, v⟫_ℂ = c i := by
        rw [← b.repr_apply_apply]
        simp [v]
      rw [← inner_conj_symm, h1]
      simp [c, map_ofNat]
    refine ⟨toDual ℂ H v, ?_, ?_⟩
    · intro i
      simp [toDual_apply_apply, hv, map_ofNat]
    · have : (fun i => (toDual ℂ H v) (b i) * conj ((toDual ℂ H v) (b i))) = fun i => (1/4 : ℂ)^i := by
        funext i
        simp only [toDual_apply_apply, hv, map_pow, map_div₀, map_one, map_ofNat]
        rw [← mul_pow]
        norm_num
      rw [this]
      have e : (4/3 : ℂ) = (1 - 1/4)⁻¹ := by norm_num
      rw [e]
      exact hasSum_geometric_of_norm_lt_one (by norm_num)
