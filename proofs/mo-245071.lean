import OMAStatements.S_mo_245071
import Mathlib

-- Problem: mo-245071
-- Upstream: https://mathoverflow.net/questions/245071
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_245071.main := by
  intro K _ _ _
  let : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
    ⟨fun r => by nlinarith [sq_nonneg r]⟩
  let e : OMA.S_mo_245071.PairExt K ≃ QuadraticAlgebra K (-1) 0 :=
    ⟨fun z => ⟨z.re, z.im⟩, fun z => ⟨z.re, z.im⟩, fun _ => rfl, fun _ => rfl⟩
  let := e.field
  have mul (z w : OMA.S_mo_245071.PairExt K) :
      z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := by
    change OMA.S_mo_245071.PairExt.mk (z.re * w.re + -1 * z.im * w.im)
      (z.re * w.im + z.im * w.re + 0 * z.im * w.im) = _
    simp [sub_eq_add_neg]
  refine ⟨e.field, fun z w => ⟨rfl, mul z w⟩, ?_, ?_⟩
  · rw [mul]
    change OMA.S_mo_245071.PairExt.mk (0 * 0 - 1 * 1 : K) (0 * 1 + 1 * 0) =
      ⟨-1, -0⟩
    simp
  intro root z
  obtain ⟨a, b⟩ := z
  obtain ⟨r, hr⟩ := root (a ^ 2 + b ^ 2) (by positivity)
  have bound : |a| ≤ |r| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg b]
  obtain ⟨x, hx⟩ := root ((|r| + a) / 2) (by linarith [neg_le_abs a])
  obtain ⟨y, hy⟩ := root ((|r| - a) / 2) (by linarith [le_abs_self a])
  have hs : (x * y + y * x) ^ 2 = b ^ 2 := by
    calc
      _ = 4 * (x * x) * (y * y) := by ring
      _ = |r| ^ 2 - a ^ 2 := by rw [hx, hy]; ring
      _ = b ^ 2 := by rw [sq_abs]; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · refine ⟨⟨x, y⟩, ?_⟩
    rw [mul]
    congr 1; dsimp; linarith
  · refine ⟨⟨x, -y⟩, ?_⟩
    rw [mul]
    congr 1 <;> dsimp <;> linarith
