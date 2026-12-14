import OMAStatements.S_arxiv_2409_06655

namespace OMA.S_arxiv_2409_06655

private lemma bracket_add_left (x y z : ℤ × ℤ) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

private lemma bracket_add_right (z x y : ℤ × ℤ) :
    bracket z (x + y) = bracket z x + bracket z y := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

private lemma bracket_swap (x y : ℤ × ℤ) : bracket y x = -bracket x y := by
  simp only [bracket]; ring

private lemma map_bracket_add_left (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, bracket_add_left, ih]
    ring

private lemma pairSum_append (l r : List (ℤ × ℤ)) :
    pairSum (l ++ r) = pairSum l + pairSum r + (l.map fun a => (r.map (bracket a)).sum).sum := by
  induction l with
  | nil => simp [pairSum]
  | cons a t ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    ring

private lemma w_main : ∀ (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ),
    0 < x.1 → 0 < x.2 → y.1 ≤ 0 → 0 ≤ y.2 → (0 ≤ y.1 → 0 < y.2) →
    score (k + bracket x y) (l ++ (x + y) :: r) = score k (l ++ x :: y :: r) ∧
    ∃ t : ℤ, 0 < t ∧
      score k (l ++ y :: x :: r) = score k (l ++ x :: y :: r) - 2 * t := by
  intro k l r x y hx1 hx2 hy1 hy2 hy_nz
  constructor
  · unfold score
    rw [pairSum_append, pairSum_append]
    have hcross : (l.map fun a => (((x + y) :: r).map (bracket a)).sum).sum =
        (l.map fun a => ((x :: y :: r).map (bracket a)).sum).sum := by
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp only [List.map_cons, List.sum_cons, bracket_add_right]
      ring
    rw [hcross]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Prod.snd_add,
      pairSum, map_bracket_add_left]
    ring
  · refine ⟨bracket x y, ?_, ?_⟩
    · unfold bracket
      rcases lt_or_eq_of_le hy1 with hy1_lt | hy1_eq
      · nlinarith
      · have hy2_pos : 0 < y.2 := hy_nz (le_of_eq hy1_eq.symm)
        nlinarith
    · unfold score
      rw [pairSum_append, pairSum_append]
      have hcross : (l.map fun a => ((y :: x :: r).map (bracket a)).sum).sum =
          (l.map fun a => ((x :: y :: r).map (bracket a)).sum).sum := by
        congr 1
        refine List.map_congr_left fun a _ => ?_
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hcross]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, pairSum]
      rw [bracket_swap y x]
      ring

end OMA.S_arxiv_2409_06655

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := OMA.S_arxiv_2409_06655.w_main
