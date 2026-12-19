import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1
-- Credit: @survexman
-- Northcott for the naive height: the x-coordinates of bounded height form a finite set
-- (Mathlib's Northcott instance for number fields), and each x carries at most two y.

open WeierstrassCurve in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1.H2 := by
  intro E _ B
  classical
  have hX : {x : ℚ | Height.logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have hY : ∀ x : ℚ, {y : ℚ | E.Equation x y}.Finite := by
    intro x
    by_cases hne : {y : ℚ | E.Equation x y}.Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      refine (Set.toFinite ({y0, -y0 - E.a₁ * x - E.a₃} : Set ℚ)).subset ?_
      intro y hy
      simp only [Set.mem_setOf_eq] at hy hy0
      rw [Affine.equation_iff] at hy hy0
      have hm : (y - y0) * (y - (-y0 - E.a₁ * x - E.a₃)) = 0 := by
        linear_combination hy - hy0
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]; exact Set.finite_empty
  let f : ℚ × ℚ → E.Point := fun p =>
    if h : E.Nonsingular p.1 p.2 then Affine.Point.some (x := p.1) (y := p.2) h else 0
  let T : Set (ℚ × ℚ) := ⋃ x ∈ {x : ℚ | Height.logHeight₁ x ≤ B},
    (fun y => (x, y)) '' {y : ℚ | E.Equation x y}
  have hT : T.Finite := hX.biUnion fun x _ => (hY x).image _
  refine ((Set.finite_singleton (0 : E.Point)).union (hT.image f)).subset ?_
  intro P hP
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [T, Set.mem_iUnion, Set.mem_image]
      refine ⟨x, ?_, y, h.1, rfl⟩
      have := hP
      simp only [Set.mem_setOf_eq, Affine.Point.naiveHeight] at this
      exact le_trans (le_abs_self _) this
    · simp only [f, dif_pos h]
