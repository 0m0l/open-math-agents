import OMAStatements.S_arxiv_2009_07614
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2009_07614
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614.main := by
  intro G V _ _ _ _ g hg y z
  have pair_eq (a x : G) : pair g a x = g (x + a) + g (x - a) := by
    rw [pair, add_comm a x, ← hg (x - a), neg_sub]
  have wedge_add_left (u v w : V) : wedge (u + v) w = wedge u w + wedge v w := by
    simp only [wedge, map_add, add_mul]
  have wedge_add_right (u v w : V) : wedge u (v + w) = wedge u v + wedge u w := by
    simp only [wedge, map_add, mul_add]
  have wedge_swap (u v : V) : wedge u v + wedge v u = 0 :=
    ExteriorAlgebra.ι_add_mul_swap u v
  have sum_translate (a : G) : (∑ x : G, g (x + a)) = ∑ x : G, g x :=
    Equiv.sum_comp (Equiv.addRight a) g
  have sum_pair (a : G) : (∑ x : G, pair g a x) = (∑ x : G, g x) + ∑ x : G, g x := by
    simp only [pair_eq, Finset.sum_add_distrib, sub_eq_add_neg, sum_translate]
  -- Translating by a + b reverses the order of the two wedge factors.
  have sum_cross (a b : G) :
      (∑ x : G, wedge (g (x + a)) (g (x + b))) +
        (∑ x : G, wedge (g (x - a)) (g (x - b))) = 0 := by
    have hreindex :
        (∑ x : G, wedge (g (x + b)) (g (x + a))) =
          ∑ x : G, wedge (g (x - a)) (g (x - b)) := by
      apply Fintype.sum_equiv (Equiv.addRight (a + b))
      intro x
      change wedge (g (x + b)) (g (x + a)) =
        wedge (g (x + (a + b) - a)) (g (x + (a + b) - b))
      rw [show x + (a + b) - a = x + b by abel, show x + (a + b) - b = x + a by abel]
    rw [← hreindex, ← Finset.sum_add_distrib]
    simp only [wedge_swap, Finset.sum_const_zero]
  have sum_wedge_pair (a b : G) : (∑ x : G, wedge (pair g a x) (pair g b x)) = 0 := by
    simp only [pair_eq, wedge_add_left, wedge_add_right, Finset.sum_add_distrib]
    calc
      _ = ((∑ x : G, wedge (g (x + a)) (g (x + b))) +
            ∑ x : G, wedge (g (x - a)) (g (x - b))) +
          ((∑ x : G, wedge (g (x + a)) (g (x - b))) +
            ∑ x : G, wedge (g (x - a)) (g (x + b))) := by abel
      _ = 0 := by
        have h := sum_cross a (-b)
        simp only [← sub_eq_add_neg, sub_neg_eq_add] at h
        rw [sum_cross a b, h, add_zero]
  simp only [phi, Finset.sum_add_distrib, sum_wedge_pair, zero_add]
  simp only [wedge, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_pair]
  exact ExteriorAlgebra.ι_add_mul_swap _ _
