import OMAStatements.S_mo_413704
import Mathlib

open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  intro N _
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar with hψ
  have hprim : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  set e : ZMod N → (ZMod N → ℂ) := fun k x => ψ (x * k) with he
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have horth : ∀ k l, ∑ x, e k x * conj (e l x) = if k = l then (N : ℂ) else 0 := by
    intro k l
    have : ∀ x, e k x * conj (e l x) = ψ (x * (k - l)) := by
      intro x
      simp only [he]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp only [this]
    rw [AddChar.sum_mulShift _ hprim, ZMod.card]
    simp [sub_eq_zero]
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun f : ZMod N → ℂ => ∑ x, f x * conj (e i x)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    simp only [mul_assoc, ← Finset.mul_sum, horth] at h1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact (mul_eq_zero.1 h1).resolve_right hN
  have hcard : Fintype.card (ZMod N) = Module.finrank ℂ (ZMod N → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, ?_, ?_, ?_⟩
  · intro k
    refine ⟨Complex.I * (N : ℂ) * (ψ k - 1), ?_⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    funext x
    simp only [OMA.S_mo_413704.diffOp, he, Pi.smul_apply, smul_eq_mul]
    rw [add_mul, one_mul, AddChar.map_add_eq_mul]
    ring
  · intro k l
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp only [OMA.S_mo_413704.innerPer]
    rw [horth]
    split_ifs <;> field_simp <;> simp
  · intro k l
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp only [OMA.S_mo_413704.innerLit]
    rw [horth]
    have h0 : ∀ m : ZMod N, e m 0 = 1 := by
      intro m; simp [he]
    rw [h0, h0, map_one, mul_one]
    have : (1 / (N : ℂ)) * ((if k = l then (N : ℂ) else 0) + 1) - (if k = l then 1 else 0) =
        1 / (N : ℂ) := by
      split_ifs <;> field_simp <;> ring
    rw [this, norm_div, norm_one, Complex.norm_natCast]
