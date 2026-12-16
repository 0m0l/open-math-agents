import OMAStatements.S_arxiv_2409_06655

namespace OMA.Aux2409_06655
open OMA.S_arxiv_2409_06655

def cross (l m : List (ℤ × ℤ)) : ℤ := (l.map (fun a => (m.map (bracket a)).sum)).sum

theorem pairSum_append (l m : List (ℤ × ℤ)) :
    pairSum (l ++ m) = pairSum l + pairSum m + cross l m := by
  induction l with
  | nil => simp [pairSum, cross]
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, ih, cross,
      List.map_cons, List.sum_cons]
    ring

theorem bracket_add_right (a x y : ℤ × ℤ) : bracket a (x + y) = bracket a x + bracket a y := by
  simp only [bracket, Prod.fst_add, Prod.snd_add]; ring

theorem cross_merge (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    cross l ((x + y) :: r) = cross l (x :: y :: r) := by
  unfold cross
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [List.map_cons, List.sum_cons, bracket_add_right]
  ring

theorem cross_swap (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    cross l (y :: x :: r) = cross l (x :: y :: r) := by
  unfold cross
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [List.map_cons, List.sum_cons]
  ring

end OMA.Aux2409_06655

open OMA.S_arxiv_2409_06655 OMA.Aux2409_06655 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy3
  have hsplit : ∀ b, bracket (x + y) b = bracket x b + bracket y b := by
    intro b; simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have hp1 : pairSum (x :: y :: r) = pairSum ((x + y) :: r) + bracket x y := by
    have hfun : bracket (x + y) = fun b => bracket x b + bracket y b := funext hsplit
    simp only [pairSum, List.map_cons, List.sum_cons]
    rw [hfun, List.sum_map_add]
    ring
  have hp2 : pairSum (y :: x :: r) = pairSum (x :: y :: r) - 2 * bracket x y := by
    simp only [pairSum, List.map_cons, List.sum_cons, bracket]
    ring
  have hsnd : ∀ m : List (ℤ × ℤ), ((l ++ m).map Prod.snd).sum =
      (l.map Prod.snd).sum + (m.map Prod.snd).sum := by
    intro m; simp
  refine ⟨?_, bracket x y, ?_, ?_⟩
  · unfold score
    rw [hsnd, hsnd, pairSum_append, pairSum_append, cross_merge, hp1]
    simp only [List.map_cons, List.sum_cons, Prod.snd_add]
    ring
  · unfold bracket
    rcases lt_or_eq_of_le hy1 with h | h
    · nlinarith
    · have : 0 < y.2 := hy3 h.symm.le
      rw [h]; nlinarith
  · unfold score
    rw [hsnd, hsnd, pairSum_append, pairSum_append, cross_swap, hp2]
    simp only [List.map_cons, List.sum_cons]
    ring
