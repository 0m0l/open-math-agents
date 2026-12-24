import OMAStatements.S_mo_254144
import Mathlib

namespace OMA_H_C

open OMA.S_mo_254144

theorem posShape {p : ℤ} (hp : p ≠ 0) (x : Cycle p 1) :
    x.a = 0 ∧ x.b = 0 ∧ x.hi = 0 := by
  have hab := (mul_eq_zero.mp x.closed.1).resolve_left hp
  have hh := (mul_eq_zero.mp x.closed.2).resolve_left hp
  have hba := x.fixed.2.1
  norm_num at hba
  exact ⟨by omega, by omega, hh⟩

theorem negShape {p : ℤ} (hp : p ≠ 0) (x : Cycle p (-1)) :
    x.lo = 0 ∧ x.b = -x.a ∧ x.hi = 0 := by
  have hl := x.fixed.1
  have hb := x.fixed.2.2.1
  norm_num at hl hb
  exact ⟨by omega, hb.symm, (mul_eq_zero.mp x.closed.2).resolve_left hp⟩

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_254144.main := by
  open OMA.S_mo_254144 OMA_H_C in
  intro p hp
  have hn := ne_of_gt hp
  refine ⟨⟨posShape hn, ?_, ?_⟩, ⟨negShape hn, ?_, ?_⟩⟩
  · intro r
    exact ⟨⟨r, 0, 0, 0, by simp, by simp⟩, rfl⟩
  · intro x y
    rcases posShape hn x with ⟨xa, xb, xh⟩
    rcases posShape hn y with ⟨ya, yb, yh⟩
    constructor
    · rintro ⟨a, b, c, hba, _, _, hl, _, _, _⟩
      simp only [one_mul] at hba
      subst b
      exact ⟨a, hl.trans (by ring)⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, k, 0, by simp, by simp, by simp, ?_, by simp [xa, ya],
        by simp [xb, yb], by simp [xh, yh]⟩
      exact hk.trans (by ring)
  · intro r
    exact ⟨⟨0, r, -r, 0, by simp, by simp⟩, rfl⟩
  · intro x y
    rcases negShape hn x with ⟨xl, xb, xh⟩
    rcases negShape hn y with ⟨yl, yb, yh⟩
    constructor
    · rintro ⟨a, b, c, _, _, _, _, ha, _, _⟩
      exact ⟨-c, ha.trans (by ring)⟩
    · rintro ⟨k, hk⟩
      refine ⟨0, 0, -k, by simp, by simp, by simp, by simp [xl, yl],
        hk.trans (by ring), ?_, by simp [xh, yh]⟩
      rw [xb, yb, show -x.a - -y.a = -(x.a - y.a) by ring, hk]
      ring
