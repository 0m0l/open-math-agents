import OMAStatements.S_mo_397360
import Mathlib.Tactic.Abel

open OMA.S_mo_397360

theorem OMA.solution : type_of% @OMA.S_mo_397360.main := by
  constructor
  · intro A V _ _ _ K
    have skew (X Y : V) : torsion K X Y = -torsion K Y X := by
      unfold torsion
      rw [K.br_antisymm X Y]
      abel
    have right (f : A) (X Y : V) : torsion K X (f • Y) = f • torsion K X Y := by
      unfold torsion
      rw [K.nabla_smul_right, K.nabla_smul_left, K.br_smul_right, smul_sub, smul_sub]
      abel
    refine ⟨skew, ?_, right, ?_, ?_⟩
    · intro f X Y
      rw [skew (f • X) Y, right, skew Y X, smul_neg, neg_neg]
    · intro X Y h₁ h₂
      simp [torsion, h₁, h₂]
    · intro X Y h h₁ h₂
      simp [torsion, h, h₁, h₂]
  · intro n Γ
    constructor
    · intro h
      exact ⟨Γ, fun i j k => sub_eq_zero.mp (h i j k), fun i j k => sub_self _⟩
    · rintro ⟨Q, hsym, h⟩ i j k
      rw [sub_eq_zero.mp (h i j k), sub_eq_zero.mp (h j i k), hsym i j k, sub_self]
