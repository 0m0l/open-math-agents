import OMAStatements.S_mo_84173
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w1F
open OMA.S_mo_84173

lemma rd_zero {A : Type} [CommRing A] (D : RingDeriv A) : D.toFun 0 = 0 := by
  have := D.map_add 0 0
  simp only [add_zero] at this
  exact (left_eq_add.mp this)

lemma rd_neg {A : Type} [CommRing A] (D : RingDeriv A) (x : A) : D.toFun (-x) = -D.toFun x := by
  have := D.map_add x (-x)
  rw [add_neg_cancel, rd_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma rd_sub {A : Type} [CommRing A] (D : RingDeriv A) (x y : A) :
    D.toFun (x - y) = D.toFun x - D.toFun y := by
  rw [sub_eq_add_neg, D.map_add, rd_neg, ← sub_eq_add_neg]

end OMA.X216w1F

open OMA.S_mo_84173 OMA.X216w1F in
theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A _ X₁ X₂ P₁ P₂ c11 c12 c21 c22 cpp
  have jac : ∀ f g h : A,
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
          (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
            (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
          (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
            (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
          (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
            (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g) := by
    intro f g h
    simp only [nhBracket, rd_sub, RingDeriv.map_add, RingDeriv.map_mul, c11, c12, c21, c22, cpp]
    ring
  refine ⟨?_, ?_, jac, ?_⟩
  · intro f g
    simp only [nhBracket]; ring
  · intro f g h
    simp only [nhBracket, RingDeriv.map_mul]; ring
  · intro p₁ p₂ h11 h12 h21 h22 x11 x12 x21 x22
    constructor
    · intro hJ f
      have := jac f p₁ p₂
      rw [hJ] at this
      simp only [h11, h12, h21, h22, x11, x12, x21, x22, rd_zero, sub_zero, mul_zero, zero_mul,
        add_zero, mul_one] at this
      exact (sub_eq_zero.mp this.symm).symm
    · intro hc f g h
      rw [jac]
      simp only [hc, sub_self, zero_mul, add_zero]
