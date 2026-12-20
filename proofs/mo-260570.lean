import OMAStatements.S_mo_260570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨fun x y => ?_, ⟨((((1/4 : ℝ)) : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ))), ?_⟩, ?_, ?_⟩
  · unfold OMA.S_mo_260570.cover
    rw [Quotient.eq]
    rfl
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_neg] at h1
    have h2 : (((1/2 : ℝ)) : AddCircle (1:ℝ)) = 0 := by
      rw [show (1/2:ℝ) = 1/4 + 1/4 by norm_num, AddCircle.coe_add]
      nth_rewrite 2 [h1]; exact add_neg_cancel _
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    simp only [zsmul_eq_mul, mul_one] at hn
    have h3 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega
  · intro y
    obtain ⟨a, b⟩ := y
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨(((s/2 : ℝ) : AddCircle (1:ℝ)), ((t/2 : ℝ) : AddCircle (1:ℝ))), ?_⟩
    show ((((s/2 : ℝ) : AddCircle (1:ℝ)), ((t/2 : ℝ) : AddCircle (1:ℝ))) -
      -(((s/2 : ℝ) : AddCircle (1:ℝ)), ((t/2 : ℝ) : AddCircle (1:ℝ)))) = _
    rw [sub_neg_eq_add, Prod.mk_add_mk, ← AddCircle.coe_add, ← AddCircle.coe_add, add_halves,
      add_halves]
  · rintro ⟨B, hB⟩
    have := hB (1, 0) (0, 1)
    simp [OMA.S_mo_260570.theta] at this
    omega
