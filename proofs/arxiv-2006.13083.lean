import OMAStatements.S_arxiv_2006_13083
import Mathlib

open OMA.S_arxiv_2006_13083 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : j < 0
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, not_le.2 hj]
  push_neg at hj
  set k := j.toNat
  have hcoef : ∀ n : ℕ, (integerCoeff (f ^ n) j : ℚ) = ((f ^ n).coeff k : ℚ) := by
    intro n; simp [integerCoeff, hj, k]
  have vanish : ∀ g : Polynomial ℤ, g.coeff 0 = 0 → ∀ m, k < m → (g ^ m).coeff k = 0 := by
    intro g hg m hm
    obtain ⟨h, rfl⟩ := Polynomial.X_dvd_iff.2 hg
    rw [mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rcases hf with h0 | h1
  · exact ⟨0, k + 1, fun n hn => by rw [hcoef, vanish f h0 n (by omega)]; simp⟩
  · set g := f - 1 with hgdef
    have hg : g.coeff 0 = 0 := by simp [g, h1]
    refine ⟨∑ i ∈ Finset.range (k + 1),
      Polynomial.C (((g ^ i).coeff k : ℚ) / (i.factorial : ℚ)) * descPochhammer ℚ i, k,
      fun n hn => ?_⟩
    rw [hcoef]
    have hf' : f = g + 1 := by simp [g]
    rw [hf', add_pow]
    simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_natCast]
    push_cast
    rw [Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset hsub (fun m _ hm => by
      rw [vanish g hg m (by simp at hm; omega)]; simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (i.factorial : ℚ) ≠ 0 := by positivity
    field_simp
