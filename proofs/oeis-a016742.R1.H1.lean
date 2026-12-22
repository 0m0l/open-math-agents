import OMAReductions.R_oeis_a016742_R1
import Mathlib

/-! Step oeis-a016742.R1.H1, the classical direction: the order of a regular Hadamard matrix is
an even square. Summing all entries of `H Hᵀ = n I` gives `n s² = n²` for the common line sum
`s`, so `n = s²`. Rows `0` and `1` are orthogonal ±1 vectors, so `n` is even (reduce mod 2), and
hence `s` is even. -/

namespace OMA.A016742H1

open Matrix Finset OMA.S_oeis_a016742

theorem main (n : ℕ) (h : 2 ≤ n) (k : ∃ H : Matrix (Fin n) (Fin n) ℤ, IsRegularHadamard H) :
    ∃ m : ℕ, n = (2 * m) ^ 2 := by
  obtain ⟨H, p, g, s, r, c⟩ := k
  have e : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℤ) else 0 := by
    intro i k
    have := congrFun (congrFun g i) k
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at this
    rw [this]; split_ifs <;> simp
  -- total sum: `n s² = n²`
  have t : (n : ℤ) * s ^ 2 = (n : ℤ) * n := by
    have a : ∑ i, ∑ k, ∑ j, H i j * H k j = ∑ j, (∑ i, H i j) * (∑ k, H k j) := by
      simp only [sum_mul_sum]
      exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    have b : ∑ i, ∑ k, ∑ j, H i j * H k j = (n : ℤ) * n := by
      simp only [e, sum_ite_eq, mem_univ, if_true, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [a] at b
    simp only [c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    linarith
  have h : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have q : s ^ 2 = n := mul_left_cancel₀ h t
  -- `n` is even: rows `0` and `1` are orthogonal
  have v : Even n := by
    have o := e ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [if_neg (by simp [Fin.ext_iff])] at o
    have z : ((∑ j, H ⟨0, by omega⟩ j * H ⟨1, by omega⟩ j : ℤ) : ZMod 2) = (n : ZMod 2) := by
      push_cast
      have w : ∀ j, ((H ⟨0, by omega⟩ j : ℤ) : ZMod 2) * ((H ⟨1, by omega⟩ j : ℤ) : ZMod 2) = 1 := by
        intro j
        rcases p ⟨0, by omega⟩ j with h | h <;> rcases p ⟨1, by omega⟩ j with h' | h' <;>
          simp [h, h']
      simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [o, Int.cast_zero] at z
    exact (ZMod.natCast_eq_zero_iff_even).1 z.symm
  -- hence `s` is even
  obtain ⟨t, u⟩ := (Int.even_pow.1 (show Even (s ^ 2) by rw [q]; exact_mod_cast v)).1
  refine ⟨t.natAbs, ?_⟩
  have : ((n : ℕ) : ℤ) = ((2 * t.natAbs) ^ 2 : ℕ) := by
    push_cast
    rw [← q, u, mul_pow, sq_abs]
    ring
  exact_mod_cast this

end OMA.A016742H1

theorem OMA.solution : OMA.R_oeis_a016742_R1.H1 :=
  OMA.A016742H1.main

