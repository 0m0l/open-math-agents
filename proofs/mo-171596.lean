import OMAStatements.S_mo_171596
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

open Polynomial OMA.S_mo_171596

namespace RP7Proof

lemma relations (a b : ℤ[X]) :
    Ideal.Quotient.mk (Ideal.span ({a, b} : Set ℤ[X])) a = 0 ∧
    Ideal.Quotient.mk (Ideal.span ({a, b} : Set ℤ[X])) b = 0 := by
  constructor <;> apply Ideal.Quotient.eq_zero_iff_mem.mpr <;>
    apply Ideal.subset_span <;> simp

lemma detect {R : Type} [CommRing R] (z : R) (a b p : ℤ[X])
    (ha : aeval z a = 0) (hb : aeval z b = 0) (hp : aeval z p ≠ 0) :
    Ideal.Quotient.mk (Ideal.span ({a, b} : Set ℤ[X])) p ≠ 0 := by
  have h : Ideal.span ({a, b} : Set ℤ[X]) ≤ RingHom.ker (aeval z : ℤ[X] →ₐ[ℤ] R).toRingHom := by
    apply Ideal.span_le.mpr
    intro q hq
    change aeval z q = 0
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ha
    · exact (Set.mem_singleton_iff.mp hq).symm ▸ hb
  intro e
  exact hp (h (Ideal.Quotient.eq_zero_iff_mem.mp e))

end RP7Proof

open RP7Proof

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  intro x y
  obtain ⟨hx, hx4⟩ := relations (2 * X) (X ^ 4)
  obtain ⟨hy, hy4⟩ := relations (X ^ 2 + 2 * X) (X ^ 4)
  simp only [map_add, map_mul, map_ofNat, map_pow] at hx hx4 hy hy4
  change 2 * x = 0 at hx
  change x ^ 4 = 0 at hx4
  change y ^ 2 + 2 * y = 0 at hy
  change y ^ 4 = 0 at hy4
  refine ⟨?_, ?_, ?_, hy4, ?_, ?_⟩
  · exact detect (2 : ZMod 4) (2 * X) (X ^ 4) X
      (by simp only [map_mul, map_ofNat, aeval_X]; decide)
      (by rw [map_pow, aeval_X]; decide)
      (by rw [aeval_X]; decide)
  · linear_combination (2 + 3 * x + 2 * x ^ 2) * hx + hx4
  · linear_combination hy
  · linear_combination (y ^ 2 - 2 * y + 4) * hy - hy4
  · have h := detect (-2 : ZMod 16) (X ^ 2 + 2 * X) (X ^ 4) (4 * X)
      (by simp only [map_add, map_pow, map_mul, map_ofNat, aeval_X]; decide)
      (by rw [map_pow, aeval_X]; decide)
      (by simp only [map_mul, map_ofNat, aeval_X]; decide)
    rw [map_mul, map_ofNat] at h
    exact h
