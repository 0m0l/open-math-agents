import OMAStatements.S_mo_207466
import Mathlib

/-!
Take g = 1 and U = ℝ (as the set univ): g is smooth, U = {x | 0 < g x}, g has no zeros, and ℝ is
homeomorphic to the unit ball. No bi-Lipschitz surjection exists, since U is unbounded: the points
0 and 2K are at distance 2K, but their images in the ball are at distance less than 2, so
2K ≤ K * (something < 2), a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.univ, fun _ => 1, contDiff_const, ?_, fun x hx => absurd hx one_ne_zero,
    ⟨(Homeomorph.Set.univ ℝ).trans Homeomorph.unitBall⟩, ?_⟩
  · ext x
    simp
  · rintro ⟨f, K, hK, -, hf⟩
    let x : (Set.univ : Set ℝ) := ⟨0, Set.mem_univ _⟩
    let y : (Set.univ : Set ℝ) := ⟨2 * K, Set.mem_univ _⟩
    have h : dist (0 : ℝ) (2 * K) ≤ K * dist (f x : ℝ) (f y) := (hf x y).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)] at h
    have h1 := Metric.mem_ball.1 (f x).2
    have h2 := Metric.mem_ball.1 (f y).2
    have h3 := dist_triangle_right (f x : ℝ) (f y) 0
    have h4 : dist (f x : ℝ) (f y) < 2 := by linarith
    nlinarith
