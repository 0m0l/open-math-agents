import OMAStatements.S_mo_122378
import Mathlib

open OMA.S_mo_122378

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  let h : X → adouble2Tree := fun x xs =>
    (f (List.foldl (fun y b => cond b (f y).2.2 (f y).2.1) x xs)).1
  refine ⟨h, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · simp [adouble2Unfold, h]
    · apply Prod.ext
      · funext xs
        simp [adouble2Unfold, h, List.foldl]
      · funext xs
        simp [adouble2Unfold, h, List.foldl]
  · intro g hg
    funext x xs
    induction xs generalizing x with
    | nil =>
        have hx := congrArg Prod.fst (hg x)
        simpa [adouble2Unfold, h] using hx
    | cons b xs ih =>
        cases b with
        | false =>
            have hx := congrArg
              (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.1) (hg x)
            simp only [adouble2Unfold] at hx
            calc
              g x (false :: xs) = g (f x).2.1 xs := congrFun hx xs
              _ = h (f x).2.1 xs := ih (f x).2.1
              _ = h x (false :: xs) := by simp [h, List.foldl]
        | true =>
            have hx := congrArg
              (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.2) (hg x)
            simp only [adouble2Unfold] at hx
            calc
              g x (true :: xs) = g (f x).2.2 xs := congrFun hx xs
              _ = h (f x).2.2 xs := ih (f x).2.2
              _ = h x (true :: xs) := by simp [h, List.foldl]
