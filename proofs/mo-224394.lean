import OMAStatements.S_mo_224394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224394.main := by
  intro G H _ _ D E f hf
  have key : ∀ (K : Type) [Group K] (D : OMA.S_mo_224394.Symmetries K),
      Abelianization.of (D.s D.base) ≠ 1 ∧
      (∀ x : Abelianization K, x = 1 ∨ x = Abelianization.of (D.s D.base)) := by
    intro K _ D
    have hedge : ∀ v w, D.edge v w → Abelianization.of (D.s v) = Abelianization.of (D.s w) := by
      intro v w h
      obtain ⟨u, hu⟩ := D.localRel v w h
      have := congrArg Abelianization.of hu
      rw [map_mul, map_mul, mul_comm (Abelianization.of (D.s w))] at this
      exact mul_left_cancel this
    have hall : ∀ v, Abelianization.of (D.s v) = Abelianization.of (D.s D.base) := by
      intro v
      rcases D.diameter v D.base with h | h | ⟨z, h1, h2⟩
      · rw [h]
      · exact hedge _ _ h
      · exact (hedge _ _ h1).trans (hedge _ _ h2)
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨A, _, d, hd⟩ := D.detect
      apply hd
      have := congrArg (Abelianization.lift d) h
      simpa using this
    · have h2 : Abelianization.of (D.s D.base) * Abelianization.of (D.s D.base) = 1 := by
        rw [← map_mul, D.invol, map_one]
      have hl : ∀ l : List D.V, Abelianization.of (l.map D.s).prod = 1 ∨
          Abelianization.of (l.map D.s).prod = Abelianization.of (D.s D.base) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.prod_cons, map_mul, hall a]
          rcases ih with ih | ih
          · right; rw [ih, mul_one]
          · left; rw [ih, h2]
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨l, rfl⟩ := D.generate g
      exact hl l
  obtain ⟨g1, g2⟩ := key G D
  obtain ⟨h1, h2⟩ := key H E
  have hm : Abelianization.map f (Abelianization.of (D.s D.base)) = Abelianization.of (E.s E.base) := by
    rw [Abelianization.map_of, hf]
  refine ⟨g1, g2, ?_, ?_⟩
  · intro x y hxy
    rcases g2 x with rfl | rfl <;> rcases g2 y with rfl | rfl
    · rfl
    · rw [map_one, hm] at hxy; exact absurd hxy.symm h1
    · rw [map_one, hm] at hxy; exact absurd hxy h1
    · rfl
  · intro y
    rcases h2 y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨_, hm⟩
