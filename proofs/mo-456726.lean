import OMAStatements.S_mo_456726
import Mathlib

open OMA.S_mo_456726

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u cancel empty point curve dep total split secant tangent
  dsimp only
  have tooSmall (L : List A) (hr : r L ≤ 7)
      (hu : ∀ i, u L i + 2 ≤ N) : False := by
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    have h3 := hu 3
    have ht := total L
    have hs := split L
    omega
  constructor
  · intro x x' y y' hx hx' hy hy' he
    by_cases h : y = y'
    · subst y'
      exact ⟨cancel x x' y he, rfl⟩
    · exfalso
      have hxRank := curve x' [] hx'
      have hxxRank := curve x [x'] hx
      have hyRank := point y [x, x']
      have hy'Rank := dep x x' y y' he
      apply tooSmall [y', y, x, x']
      · omega
      · intro i
        exact secant _ i y y' (by simp) (by simp) h (hy i) (hy' i)
  · intro x y hx hy hj
    have hxRank := curve x [] hx
    have hyRank := point y [x]
    apply tooSmall [y, x]
    · omega
    · intro i
      exact tangent _ i x y (by simp) (by simp) hx (hy i) (hj i)
