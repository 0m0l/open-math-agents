import OMAStatements.S_mo_386903
import Mathlib
open Polynomial OMA.S_mo_386903

private lemma changeVars (f d : ℝ → ℝ) (h : ∀ y, HasDerivAt f (d y) y) :
    ((∃ x, MultipleZero (fun t => f (Real.exp t)) x) ↔ ∃ y, 0 < y ∧ f y = 0 ∧ d y = 0) ∧
    ((∃ x, 0 < x ∧ MultipleZero (fun t => f (Real.log t)) x) ↔ ∃ y, f y = 0 ∧ d y = 0) := by
  have E (x : ℝ) : MultipleZero (fun t => f (Real.exp t)) x ↔ f (Real.exp x) = 0 ∧ d (Real.exp x) = 0 := by
    have H := ((h (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
    change (_ ∧ deriv (f ∘ Real.exp) x = _) ↔ _
    rw [H]; simp [Real.exp_ne_zero] 
  have L (x : ℝ) (hx : 0 < x) : MultipleZero (fun t => f (Real.log t)) x ↔ f (Real.log x) = 0 ∧ d (Real.log x) = 0 := by
    unfold MultipleZero
    have H := ((h (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).deriv
    change (_ ∧ deriv (f ∘ Real.log) x = _) ↔ _
    rw [H]; simp [hx.ne']
  constructor <;> constructor
  · rintro ⟨x,hx⟩; exact ⟨_, Real.exp_pos x, (E x).mp hx⟩
  · rintro ⟨y,hy,H⟩; exact ⟨_, (E (Real.log y)).mpr (by simpa [Real.exp_log hy] using H)⟩
  · rintro ⟨x,hx,H⟩; exact ⟨_, (L x hx).mp H⟩
  · rintro ⟨y,H⟩; exact ⟨_, Real.exp_pos y, (L _ (Real.exp_pos y)).mpr (by simpa using H)⟩

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  constructor
  · intro p; exact changeVars _ _ p.hasDerivAt
  · intro a b c ha
    have H := changeVars (fun y => a*y^2+b*y+c) (fun y => 2*a*y+b) (by
      intro y
      convert ((((hasDerivAt_id y).pow 2).const_mul a).add ((hasDerivAt_id y).const_mul b)).add_const c using 1 <;> first | rfl | (dsimp; ring) | ring)
    have hn : 2*a ≠ 0 := mul_ne_zero (by norm_num) ha
    have Q (y : ℝ) : (a*y^2+b*y+c = 0 ∧ 2*a*y+b = 0) ↔ discrim a b c = 0 ∧ y = -b/(2*a) := by
      unfold discrim
      rw [eq_div_iff hn]
      constructor
      · rintro ⟨h,k⟩; constructor
        · linear_combination (2*a*y+b)*k - 4*a*h
        · linarith
      · rintro ⟨h,k⟩; constructor
        · apply (mul_right_injective₀ (show 4*a ≠ 0 by exact mul_ne_zero (by norm_num) ha))
          linear_combination (2*a*y+b)*k - h
        · linarith
    rw [H.1,H.2]
    simp_rw [Q]
    constructor <;> constructor
    · rintro ⟨y,hy,h,rfl⟩; exact ⟨h,hy⟩
    · rintro ⟨h,hy⟩; exact ⟨_,hy,h,rfl⟩
    · rintro ⟨_,h,_⟩; exact h
    · intro h; exact ⟨_,h,rfl⟩
