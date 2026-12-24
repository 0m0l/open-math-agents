import OMAStatements.S_mo_260570
import Mathlib
open OMA.S_mo_260570

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    change Quotient.mk orbit x = Quotient.mk orbit y ↔ orbit.r x y
    exact Quotient.eq
  · refine ⟨(((1/4 : ℝ) : CircleT), 0), ?_⟩
    intro h
    have h₁ := congrArg Prod.fst h
    change ((1/4 : ℝ) : CircleT) = -((1/4 : ℝ) : CircleT) at h₁
    have h₂ : ((1/2 : ℝ) : CircleT) = 0 := by
      have h₃ := eq_neg_iff_add_eq_zero.mp h₁
      rw [← AddCircle.coe_add] at h₃
      convert h₃ using 1 <;> norm_num
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h₂
    simp [zsmul_eq_mul] at hn
    have : (2 : ℤ) * n = 1 := by
      exact_mod_cast (show (2 : ℝ) * n = 1 by linarith)
    omega
  · rintro ⟨x, y⟩
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        refine ⟨(((a/2 : ℝ) : CircleT), ((b/2 : ℝ) : CircleT)), ?_⟩
        apply Prod.ext <;> change _ - (-_) = _
        · simp only [sub_neg_eq_add, ← AddCircle.coe_add]
          congr 1
          ring
        · simp only [sub_neg_eq_add, ← AddCircle.coe_add]
          congr 1
          ring
  · rintro ⟨B, hB⟩
    have h := hB (1,0) (0,1)
    norm_num [theta] at h
    omega
