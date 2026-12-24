import OMAStatements.S_mo_126365
import Mathlib

-- Problem: mo-126365
-- Upstream: https://mathoverflow.net/questions/126365
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_126365

theorem OMA.solution : type_of% @OMA.S_mo_126365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul m assoc hm
    have hn : m ≠ 0 := by omega
    constructor
    · intro c hc x y z w
      apply mul_left_cancel₀ hn
      simp only [cobound3, bockstein, mul_sub, mul_add, Int.mul_ediv_cancel' (hc _ _ _),
        mul_zero]
      simp only [cobound2, assoc]
      ring
    · intro c d f hc hd
      let a := fun x y => (d x y - c x y - cobound1 mul f x y) / m
      have ha (x y : G) : m * a x y = d x y - c x y - cobound1 mul f x y :=
        Int.mul_ediv_cancel' (hd x y)
      refine ⟨a, ?_⟩
      intro x y z
      have he : cobound2 mul d x y z =
          m * (cobound2 mul a x y z + bockstein mul m c x y z) := by
        rw [mul_add, bockstein, Int.mul_ediv_cancel' (hc _ _ _)]
        simp only [cobound2, mul_sub, mul_add, ha, cobound1, assoc]
        ring
      unfold bockstein
      rw [he, mul_comm m, Int.mul_ediv_cancel _ hn, bockstein, add_sub_cancel_right]
  · intro G mul e m c assoc unit hm norm hc
    have ha (x y z : G × Int) :
        extMul mul m c (extMul mul m c x y) z =
          extMul mul m c x (extMul mul m c y z) := by
      apply Prod.ext
      · exact assoc _ _ _
      · simp only [extMul]
        rw [add_assoc (_ % m), Int.emod_add_emod, add_comm x.2 (_ % m), add_assoc (_ % m),
          Int.emod_add_emod]
        apply Int.modEq_iff_dvd.mpr
        convert hc x.1 y.1 z.1 using 1
        unfold cobound2
        ring
    refine ⟨fun _ _ _ _ _ _ => ha _ _ _, ?_, ?_, ?_⟩
    · intro g z hz ht
      simp [extMul, (unit g).1, (unit g).2, (norm g).1, (norm g).2,
        Int.emod_eq_of_lt hz ht]
    · intro x y
      simp [transgrCochain, fiberFundCocycle, (norm e).1]
    · intro x y z i j k _ _ _ _ _ _
      have ht (p q : G × Int) :
          m * transgrCochain m c p q = p.2 + q.2 + c p.1 q.1 - (extMul mul m c p q).2 := by
        apply Int.mul_ediv_cancel'
        exact ⟨(p.2 + q.2 + c p.1 q.1) / m, by
          linarith [Int.emod_add_mul_ediv (p.2 + q.2 + c p.1 q.1) m]⟩
      apply mul_left_cancel₀ (show m ≠ 0 by omega)
      rw [bockstein, Int.mul_ediv_cancel' (hc _ _ _)]
      simp only [cobound2, mul_sub, mul_add, ht, ha]
      simp only [extMul]
      ring
  · refine ⟨?_, ?_, ?_⟩
    · intro g
      simp [d8Cocycle]
    · decide
    · intro f h
      let x := (true, false)
      let y := (false, true)
      let e := (false, false)
      have a := h x x y
      have b := h x y x
      have d := h y x x
      have u := h y e y
      simp only [x, y, e, bockstein, cobound2, v4Mul, d8Cocycle] at a b d u
      norm_num at a b d u
      omega
