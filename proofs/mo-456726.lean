import OMAStatements.S_mo_456726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u cancel hzero hpoint hX hadd hlower hsum hvan hjet
  have rank (L : List A) (h : ∀ i, u L i + 2 ≤ N) : 8 ≤ r L := by
    have := hlower L
    have hs := hsum L
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    omega
  constructor
  · intro x x' y y' hx hx' hy hy' heq
    by_cases h : y = y'
    · subst y'
      exact ⟨cancel x x' y heq, rfl⟩
    have H := rank [y', y, x, x'] fun i =>
      hvan _ i y y' (by simp) (by simp) h (hy i) (hy' i)
    have ha := hadd x x' y y' heq
    have hb := hpoint y [x, x']
    have hc := hX x [x'] hx
    have hd := hX x' [] hx'
    omega
  · intro x y hx hy hj
    have H := rank [y, x] fun i =>
      hjet _ i x y (by simp) (by simp) hx (hy i) (hj i)
    have ha := hpoint y [x]
    have hb := hX x [] hx
    omega
