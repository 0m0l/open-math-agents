import OMAStatements.S_mo_150627
import Mathlib.Tactic.NormNum

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_150627.main := by
  intro H _ _ _
  constructor
  · intro ι b L R
    have h := b.hasSum_inner_mul_inner ((toDual ℂ H).symm L) ((toDual ℂ H).symm R)
    have e (i : ι) : ⟪b i, (toDual ℂ H).symm R⟫_ℂ = conj (R (b i)) := by
      rw [← inner_conj_symm, toDual_symm_apply]
    simp only [e,toDual_symm_apply] at h
    exact ⟨h,h.summable.norm⟩
  · intro b
    let a : ℕ → ℂ := fun n => (1 / 2 : ℂ)^n
    have ha : Memℓp a 2 := by
      apply memℓp_gen
      have g := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)^2) (by norm_num) (by norm_num)
      simpa [a,norm_pow,Real.rpow_two,← pow_mul,Nat.mul_comm] using g
    let w := b.repr.symm ⟨a,ha⟩
    let L := toDual ℂ H w
    have coef (n : ℕ) : conj (L (b n)) = a n := by
      change conj ⟪w,b n⟫_ℂ = _
      rw [inner_conj_symm,← b.repr_apply_apply]
      simp [w]
    have term (n : ℕ) : L (b n) * conj (L (b n)) = (1 / 4 : ℂ)^n := by
      have u := congrArg (fun z : ℂ => conj z) (coef n)
      simp only [a,starRingEnd_self_apply,map_pow,map_div₀,map_one,map_ofNat] at u
      rw [coef,u]
      simp only [a,← mul_pow]
      norm_num
    refine ⟨L,fun n => by rw [term]; exact pow_ne_zero n (by norm_num),?_⟩
    simp only [term]
    have g := hasSum_geometric_of_norm_lt_one (ξ := (1 / 4 : ℂ)) (by norm_num)
    rw [show (4 / 3 : ℂ) = (1 - 1 / 4)⁻¹ by norm_num]
    exact g
