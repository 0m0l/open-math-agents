import OMAStatements.S_mo_290561
import Mathlib

-- Problem: mo-290561
-- Upstream: https://mathoverflow.net/questions/290561
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_290561

theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    simp only [chernChar, whitneySum, chowAdd, ChowClass.mk.injEq]
    exact ⟨True.intro, True.intro, by ring, by ring⟩
  · intro R _ C E
    have h := C.two_mul_inv2
    have k := C.three_mul_inv3
    have s : 6 * C.inv2 * C.inv3 = 1 := by
      linear_combination 3 * C.inv3 * h + k
    change _ = BundleChern.mk E.rk E.c1 E.c2 E.c3
    simp only [chernFromChar, chernChar, BundleChern.mk.injEq]
    refine ⟨True.intro, True.intro, ?_, ?_⟩
    · linear_combination E.c2 * h
    · linear_combination C.inv2 * (E.c1 ^ 3 - 2 * E.c1 * E.c2) * k + E.c3 * s
  · intro R _ C a
    have h := C.two_mul_inv2
    have k := C.three_mul_inv3
    have s : 6 * C.inv2 * C.inv3 = 1 := by
      linear_combination 3 * C.inv3 * h + k
    change _ = ChowClass.mk a.d0 a.d1 a.d2 a.d3
    simp only [chernChar, chernFromChar, ChowClass.mk.injEq]
    refine ⟨True.intro, True.intro, ?_, ?_⟩
    · linear_combination (a.d2 - C.inv2 * a.d1 ^ 2) * h
    · linear_combination C.inv2 * C.inv3 * a.d1 ^ 3 * (C.inv2 * k - h) + a.d3 * s
  · intro R _ C x y
    simp only [chernChar, lineBundle, chowMul, ChowClass.mk.injEq]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination x * y * C.two_mul_inv2
    · linear_combination C.inv2 * x * y * (x + y) * C.three_mul_inv3
  · intro R _ C E
    refine ⟨fun hr => ⟨hr, rfl⟩, fun hr hx => ⟨hr, hx, ?_⟩,
      fun hr hx hy => ⟨hr, hx, ?_, ?_⟩⟩
    · simp only [chernChar, hx]
      linear_combination -E.c2 * C.two_mul_inv2
    · simp [chernChar, hx, hy]
    · simp only [chernChar, hx, hy]
      linear_combination E.c3 * (3 * C.inv3 * C.two_mul_inv2 + C.three_mul_inv3)
