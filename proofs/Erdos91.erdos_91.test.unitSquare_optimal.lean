import FormalConjectures.ErdosProblems.«91»

/-!
# The unit square is an optimal four-point configuration

The unit square determines at most the two distances `1` and `√2`. Conversely, if four points of
the plane determined a single distance, the difference vectors `a - b`, `a - c`, `a - d` would be
three equidistant vectors of equal length in dimension two; `grind` shows that length is zero.
-/

-- Credit: earlier proofs on main by @rorcores, @MMexicann, @nikkkitp, @jacklarmer and @Tarard.
-- This shortening replaces the explicit Gram determinant identity by `grind`, takes the four points
-- from `three_lt_card`, and computes the distances of the square with `norm_num`.

open Finset Erdos91 EuclideanGeometry

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.unitSquare_optimal := by
  refine ⟨by simp [unitSquare], .symm <| IsLeast.csInf_eq ⟨⟨unitSquare, by simp [unitSquare], rfl⟩, ?_⟩⟩
  rintro _ ⟨S, h, rfl⟩
  trans 2
  · norm_num [distinctDistances, distanceSet, unitSquare, offDiag_insert, EuclideanSpace.dist_eq,
      Real.dist_eq]
    exact card_le_two
  by_contra! k
  obtain ⟨a, A, b, B, c, C, d, D, u, v, w, x, y, z⟩ := three_lt_card.1 h.ge
  have H {p q} (P : p ∈ S) (Q : q ∈ S) (n : p ≠ q) :
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = dist a b ^ 2 := by
    rw [← card_le_one.1 (Nat.le_of_lt_succ k) _ (mem_image.2 ⟨(p, q), by simp [*], rfl⟩) _
      (mem_image.2 ⟨(a, b), by simp [*], rfl⟩)]
    simp [EuclideanSpace.dist_sq_eq, Real.dist_eq]
  have g (a b c d e f D : ℝ) (_ : a ^ 2 + b ^ 2 = D) (_ : c ^ 2 + d ^ 2 = D) (_ : e ^ 2 + f ^ 2 = D)
      (_ : (a - c) ^ 2 + (b - d) ^ 2 = D) (_ : (a - e) ^ 2 + (b - f) ^ 2 = D)
      (_ : (c - e) ^ 2 + (d - f) ^ 2 = D) : D = 0 := by grind
  simpa [u] using g _ _ _ _ _ _ _ (H A B u) (H A C v) (H A D w) (by simpa using H C B x.symm)
    (by simpa using H D B y.symm) (by simpa using H D C z.symm)
