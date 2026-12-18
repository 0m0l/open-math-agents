import OMAStatements.S_mo_449918
import Mathlib

/-!
Proof of mo-449918: a finite check. For each pair of triangles and each corner `P`, the
barycentric-type coordinates `s, t` with `P = A + s (B - A) + t (C - A)` are determined by two
linear equations, and then `s² + s t + t² < s + t` fails.
-/

open OMA.S_mo_449918 in
theorem OMA.solution : type_of% @OMA.S_mo_449918.main := by
  constructor <;>
  · intro t ht t' ht' P hP ⟨s, u, hPe, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rcases hP with rfl | rfl | rfl <;>
    · have h1 := congrArg Prod.fst hPe
      have h2 := congrArg Prod.snd hPe
      simp at h1 h2
      nlinarith [sq_nonneg s, sq_nonneg u, sq_nonneg (s + u), sq_nonneg (s - u)]
