import OMAStatements.S_mo_316377

/-!
Source: https://mathoverflow.net/questions/316377
Credit: @Kay0k1

Normalized increasing lifts of circle actions: the integer translation defect is a bounded Euler cocycle with values zero and one. This constructs the invariant, not a Fuchsian rigidity theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316377.main := by
  intro G _ F c mono lo hi shift comp g h k
  constructor
  · have a := (mono g).monotone (lo h)
    have b := mono g (hi h)
    have e : F g 1 = F g 0 + 1 := by simpa using shift g 0 1
    have l : (0 : ℝ) ≤ c g h := by
      by_contra! hn
      have z : c g h < 0 := by exact_mod_cast hn
      have w : (c g h : ℝ) ≤ -1 := by exact_mod_cast (show c g h ≤ -1 by omega)
      linarith [comp g h 0, lo g, hi (g*h)]
    have u : (c g h : ℝ) < 2 := by linarith [comp g h 0, hi g, lo (g*h)]
    have ll : 0 ≤ c g h := by exact_mod_cast l
    have uu : c g h < 2 := by exact_mod_cast u
    omega
  · have e := comp g h (F k 0)
    rw [comp h k, shift, comp g (h*k), comp (g*h) k, mul_assoc] at e
    have q : (c (g*h) k : ℝ) + c g h = c g (h*k) + (c h k : ℝ) := by linarith
    exact_mod_cast q
