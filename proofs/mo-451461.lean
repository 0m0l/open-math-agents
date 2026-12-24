import OMAStatements.S_mo_451461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451461.main := by
  intro Q _ p H hp hs hper hH
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hH' : ∀ q, ∃ x y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ p (x,y) = q := by
      intro q
      obtain ⟨⟨x, y⟩, rfl⟩ := hs q
      refine ⟨x, Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, ?_⟩
      unfold Int.fract
      exact hper x y _
    have : {q : Q | H q ≤ r} = p '' (Set.Icc (-(r-1)) (r-1) ×ˢ Set.Icc (0:ℝ) 1) := by
      ext q
      constructor
      · intro hq
        obtain ⟨x, y, hy, rfl⟩ := hH' q
        have hq' : H (p (x,y)) ≤ r := hq
        rw [hH] at hq'
        have hx : |x| ≤ r - 1 := by linarith
        exact ⟨(x,y), ⟨abs_le.1 hx, hy⟩, rfl⟩
      · rintro ⟨⟨x,y⟩, ⟨hx, _⟩, rfl⟩
        show H (p (x,y)) ≤ r
        rw [hH]
        have := abs_le.2 hx
        linarith
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image hp
  · intro x y a b
    rw [hH, hH]
    have := abs_abs_sub_abs_le_abs_sub (x+a) x
    simpa using this
  · intro r
    refine ⟨p (|r|, 0), ?_⟩
    rw [hH, abs_abs]
    linarith [le_abs_self r]
