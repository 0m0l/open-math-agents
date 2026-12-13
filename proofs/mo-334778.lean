import OMAStatements.S_mo_334778
import Mathlib

open Polynomial in
theorem OMA.W275.aux334778 (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ^ k).trace = ∑ j ∈ Finset.range N,
      ((X : Polynomial ℂ) ^ k %ₘ A.charpoly).coeff j * (A ^ j).trace := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  have hm : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : (X ^ k %ₘ A.charpoly).natDegree < N := by
    have h1 := degree_modByMonic_lt (X ^ k : ℂ[X]) hm
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at h1
    rcases eq_or_ne (X ^ k %ₘ A.charpoly) 0 with h | h
    · rw [h]; simpa using hN
    · rw [degree_eq_natDegree h] at h1; exact_mod_cast h1
  have hA : A ^ k = aeval A (X ^ k %ₘ A.charpoly) := by
    have := modByMonic_add_div (X ^ k : ℂ[X]) A.charpoly
    conv_lhs => rw [← aeval_X_pow (R := ℂ) (x := A) (n := k), ← this]
    simp [Matrix.aeval_self_charpoly]
  rw [hA, aeval_eq_sum_range' hdeg, Matrix.trace_sum]
  simp [Matrix.trace_smul]

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  exact OMA.W275.aux334778 N k _
