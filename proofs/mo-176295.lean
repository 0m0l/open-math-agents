import OMAStatements.S_mo_176295
import Mathlib.Tactic
/-- Case analysis on Bool sheets with t an involution without fixed points, the witness (0,1), and explicit field algebra for the two-sheet splitting. -/
theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  intro E K _ t htt hfix
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x a h
    exact hfix a (Prod.mk.inj h).2
  · intro a
    exact ⟨(false, a), rfl⟩
  · rintro ⟨b1, a1⟩ ⟨b2, a2⟩
    have tinj : ∀ u v, t u = t v → u = v := fun u v h => by
      rw [← htt u, ← htt v, h]
    cases b1 <;> cases b2 <;>
      simp only [OMA.S_mo_176295.down, OMA.S_mo_176295.flip, Prod.mk.injEq,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        if_true, if_false, true_and, false_and, or_false, false_or]
    · constructor
      · rintro rfl; rw [htt]
      · rintro rfl; rw [htt]
    · exact ⟨tinj _ _, fun h => h ▸ rfl⟩
  · exact ⟨(0, 1), by simp, by simp [OMA.S_mo_176295.prodQuad]⟩
  · intro s h2 hs
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [OMA.S_mo_176295.sheets, OMA.S_mo_176295.prodQuad, Prod.mk.injEq]
      constructor <;> ring
    · intro y
      refine ⟨((y.1 + y.2) / 2, (y.1 - y.2) / (2 * s)), ?_, ?_⟩
      · simp only [OMA.S_mo_176295.sheets]
        ext
        · field_simp; ring
        · field_simp; ring
      · rintro ⟨x1, x2⟩ hx
        simp only [OMA.S_mo_176295.sheets] at hx
        rw [← hx]
        simp only [Prod.mk.injEq]
        constructor
        · field_simp; ring
        · field_simp; ring
    · rintro ⟨x1, x2⟩ hx
      simp only [OMA.S_mo_176295.prodQuad, Prod.mk.injEq] at hx
      obtain ⟨h1, h2'⟩ := hx
      have : x1 * x2 = 0 := by
        have : (2 : K) * (x1 * x2) = 0 := by linear_combination h2'
        exact (mul_eq_zero.mp this).resolve_left h2
      rcases mul_eq_zero.mp this with h | h
      · subst h
        have : (s * x2) * (s * x2) = 0 := by linear_combination h1
        have := mul_self_eq_zero.mp this
        simp [hs] at this
        simp [this]
      · subst h
        have : x1 * x1 = 0 := by linear_combination h1
        simp [mul_self_eq_zero.mp this]
