import OMAStatements.S_mo_322475
import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  have hexp : ∀ x y z : L,
      deformedBracket b x (deformedBracket b y z) +
      deformedBracket b y (deformedBracket b z x) +
      deformedBracket b z (deformedBracket b x y) =
      (⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
      (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
      (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) := by
    intro x y z
    have hjac : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := lie_jacobi x y z
    unfold deformedBracket
    simp only [lie_add, map_add]
    have h1 :
        (⁅x, ⁅y, z⁆⁆ + ⁅x, b y z⁆ + (b x ⁅y, z⁆ + b x (b y z))) +
        (⁅y, ⁅z, x⁆⁆ + ⁅y, b z x⁆ + (b y ⁅z, x⁆ + b y (b z x))) +
        (⁅z, ⁅x, y⁆⁆ + ⁅z, b x y⁆ + (b z ⁅x, y⁆ + b z (b x y))) =
        (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
        ((⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
         (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
         (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y))) := by abel
    rw [h1, hjac, zero_add]
  have halt : ∀ x : L, deformedBracket b x x = b x x := by
    intro x
    unfold deformedBracket
    rw [lie_self, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [← halt x]; exact h1 x
    · rw [← hexp x y z]; exact h2 x y z
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · rw [halt x]; exact h1 x
    · rw [hexp x y z]; exact h2 x y z
