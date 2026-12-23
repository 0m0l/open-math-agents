import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Idea: pairSum is the sum of the bilinear, antisymmetric bracket over ordered pairs; merging x, y into x + y
-- drops exactly bracket x y, swapping them changes the sum by -2 * bracket x y, and bracket x y > 0 by the signs.

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  open OMA.S_arxiv_2409_06655 in
  have hl : ∀ (a x y : ℤ × ℤ), bracket a (x + y) = bracket a x + bracket a y := by
    intro a x y; simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have hr : ∀ (x y z : ℤ × ℤ), bracket (x + y) z = bracket x z + bracket y z := by
    intro x y z; simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have hanti : ∀ (x y : ℤ × ℤ), bracket y x = - bracket x y := by
    intro x y; simp only [bracket]; ring
  have hmap : ∀ (r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
    intro r x y
    induction r with
    | nil => simp
    | cons z r ih => simp only [List.map_cons, List.sum_cons, ih, hr]; ring
  have key : ∀ (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
      pairSum (l ++ x :: y :: r) = pairSum (l ++ (x + y) :: r) + bracket x y ∧
      pairSum (l ++ y :: x :: r) = pairSum (l ++ x :: y :: r) - 2 * bracket x y := by
    intro l r x y
    induction l with
    | nil =>
      simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, hmap, hanti x y]
      constructor <;> ring
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, hl, h1, h2]
      constructor <;> ring
  intro k l r x y hx1 hx2 hy1 hy2 hy
  obtain ⟨h1, h2⟩ := key l r x y
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · simp only [score, h1, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Prod.snd_add]
    ring
  · simp only [bracket]
    rcases lt_or_eq_of_le hy1 with h | h
    · have : 0 < -y.1 * x.2 := mul_pos (by linarith) hx2
      nlinarith [mul_nonneg hx1.le hy2]
    · have := hy (le_of_eq h.symm)
      rw [h]; simpa using mul_pos hx1 this
  · simp only [score, h2, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
