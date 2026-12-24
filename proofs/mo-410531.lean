import OMAStatements.S_mo_410531
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open OMA.S_mo_410531

theorem OMA.solution : type_of% @OMA.S_mo_410531.main := by
  have twist (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
      twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ) := by
    unfold twistedDivisor
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  refine ⟨twist, ?_⟩
  intro q hq a ha N h
  have ht : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [twist, Finset.sum_filter, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [← mul_assoc, ← Finset.sum_mul]
  simp only [mul_assoc (q.totient : ℂ)⁻¹]
  rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  by_cases hn : (n : ZMod q) = a
  · simp [hn, ht]
  · simp [hn, Ne.symm hn]
