import OMAStatements.S_mo_98900
import Mathlib

open HurwitzZeta

namespace M98900

lemma chi_sum (s : ℂ) :
    ∑ j : ZMod 3, (1 : DirichletCharacter ℂ 3) j * hurwitzZeta (ZMod.toAddCircle j) s =
      hurwitzZeta (((1 : ℝ) / 3 : ℝ) : UnitAddCircle) s +
        hurwitzZeta (((2 : ℝ) / 3 : ℝ) : UnitAddCircle) s := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (1 : DirichletCharacter ℂ 3) 0 = 0 := MulChar.map_nonunit _ not_isUnit_zero
  have h1 : (1 : DirichletCharacter ℂ 3) 1 = 1 := MulChar.map_one _
  have h2u : IsUnit (2 : ZMod 3) := IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide)
  have h2 : (1 : DirichletCharacter ℂ 3) 2 = 1 := MulChar.one_apply h2u
  rw [h0, h1, h2, zero_mul, zero_add, one_mul, one_mul]
  have e1 : ZMod.toAddCircle (1 : ZMod 3) = (((1 : ℝ) / 3 : ℝ) : UnitAddCircle) := by
    have := ZMod.toAddCircle_natCast (N := 3) 1
    simpa using this
  have e2 : ZMod.toAddCircle (2 : ZMod 3) = (((2 : ℝ) / 3 : ℝ) : UnitAddCircle) := by
    have := ZMod.toAddCircle_natCast (N := 3) 2
    simpa using this
  rw [e1, e2]

lemma key (s : ℂ) (hs : s ≠ 1) :
    hurwitzZeta (((2 / 3 : ℝ)) : UnitAddCircle) s +
        hurwitzZeta (((1 - 2 / 3 : ℝ)) : UnitAddCircle) s =
      (3 : ℂ) ^ s * ((1 - (3 : ℂ) ^ (-s)) * riemannZeta s) := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 3) hs
  rw [Nat.Prime.primeFactors Nat.prime_three, Finset.prod_singleton] at h
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction, ZMod.LFunction,
    chi_sum] at h
  push_cast at h
  rw [← h, ← mul_assoc, ← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero,
    one_mul]
  have e : (1 - 2 / 3 : ℝ) = 1 / 3 := by norm_num
  have e' : (2 / 3 : ℝ) = 2 / 3 := rfl
  rw [e, add_comm]

end M98900

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98900.main) := by
  intro h
  have h1 := (h (2 / 3) (by norm_num) (by norm_num)).1 ?_
  · norm_num at h1
  · intro s hs0 hs1
    have hs : s ≠ 1 := by rintro rfl; simp at hs1
    rw [M98900.key s hs]
    have h3 : (3 : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
    have h3' : (1 - (3 : ℂ) ^ (-s)) ≠ 0 := by
      intro hc
      have hx : (3 : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 hc).symm
      have hn : ‖((3 : ℕ) : ℂ) ^ (-s)‖ = (3 : ℝ) ^ ((-s).re) := by
        have := Complex.norm_natCast_cpow_of_pos (n := 3) (by norm_num) (-s)
        simpa using this
      have hn' : ‖((3 : ℕ) : ℂ) ^ (-s)‖ = 1 := by
        push_cast; rw [hx]; simp
      have hlt : (3 : ℝ) ^ ((-s).re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp; linarith)
      linarith
    constructor
    · intro hz
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h h3
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h h3'
        · exact h
    · intro hz; rw [hz]; ring
