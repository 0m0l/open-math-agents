import OMAStatements.S_arxiv_2605_31397
import Mathlib

open OMA.S_arxiv_2605_31397

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_31397.main := by
  intro c d v
  have hkey : ∀ p : ℝ × ℝ,
      timedRotation v (surface c d p) = surface c (-d) (-p.1, -(p.2 + v)) := by
    intro p
    ext <;>
      simp [surface, timedRotation, Real.cosh_add, Real.sinh_add, Real.cosh_neg, Real.sinh_neg] <;>
      nlinarith [Real.cosh_sq_sub_sinh_sq v]
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨p, hp⟩
    rw [← hp]
    exact ⟨_, (hkey p).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨surface c d (-q.1, -(q.2 + v)), ⟨_, rfl⟩, ?_⟩
    rw [hkey]
    simp
