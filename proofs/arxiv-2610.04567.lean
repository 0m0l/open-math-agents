import OMAStatements.S_arxiv_2610_04567

-- The original formalization is by ceejcake in PR 96233.
-- Source: https://arxiv.org/abs/2610.04567, Lemmas 3.2–3.4.

namespace OMA.P_arxiv_2610_04567

open Polynomial Matrix OMA.S_arxiv_2610_04567

theorem charpoly_eq (N : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) (ht : N.trace = u + v)
    (hd : N.det = u * v) : N.charpoly = (X - C u) * (X - C v) := by
  rw [Matrix.charpoly_fin_two, ht, hd, C_add, C_mul]
  ring

theorem exist (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsSingularValues M ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| := by
  have hp : rPlus M ^ 2 = (M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hq : rMinus M ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ rPlus M := Real.sqrt_nonneg _
  have hq0 : 0 ≤ rMinus M := Real.sqrt_nonneg _
  refine ⟨?_, abs_nonneg _, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · apply charpoly_eq
    · rw [sq_abs, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      nlinarith
    · rw [sq_abs, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two]
      have h1 : (rPlus M + rMinus M) / 2 * ((rPlus M - rMinus M) / 2)
          = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by nlinarith
      rw [← h1]
      ring

theorem uniq (M : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ t₁ t₂ : ℝ)
    (hs : IsSingularValues M s₁ s₂) (ht : IsSingularValues M t₁ t₂) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  let values (p : ℝ[X]) := (p.roots.map Real.sqrt).sort (· ≥ ·)
  have sorted (a b : ℝ) (hab : b ≤ a) (hb : 0 ≤ b) :
      values ((X - C (a ^ 2)) * (X - C (b ^ 2))) = [a, b] := by
    have h := mul_ne_zero (X_sub_C_ne_zero (a ^ 2)) (X_sub_C_ne_zero (b ^ 2))
    have hm : (((X - C (a ^ 2)) * (X - C (b ^ 2))).roots.map Real.sqrt) =
        a ::ₘ ({b} : Multiset ℝ) := by
      rw [roots_mul h, roots_X_sub_C, roots_X_sub_C]
      simp [Real.sqrt_sq (hb.trans hab), Real.sqrt_sq hb, Multiset.singleton_add]
    unfold values
    rw [hm, Multiset.sort_cons a {b} (· ≥ ·) (by simpa using hab), Multiset.sort_singleton]
  simpa only [sorted _ _ hs.1 hs.2.1, sorted _ _ ht.1 ht.2.1, List.cons.injEq, eq_self, and_true] using
    congrArg values (hs.2.2.symm.trans ht.2.2)

end OMA.P_arxiv_2610_04567

open OMA.S_arxiv_2610_04567 OMA.P_arxiv_2610_04567 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04567.main := by
  intro M
  refine ⟨exist M, fun s₁ s₂ hs => ?_⟩
  obtain ⟨h1, h2⟩ := uniq M s₁ s₂ _ _ hs (exist M)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  rcases le_total (rPlus M) (rMinus M) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    ring
