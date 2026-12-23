import OMAStatements.S_arxiv_2604_15189
import Mathlib

open scoped BigOperators

open OMA.S_arxiv_2604_15189

private lemma count_bound {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) : Q.support.card ≤ (Q.totalDegree + 1)^n := by
  let f (m : ↥Q.support) (i : Fin n) : Fin (Q.totalDegree+1) := ⟨m.val i, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i m.property).trans (MvPolynomial.degreeOf_le_totalDegree Q i))⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hi

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main := by
  intro n Q δ τ hQ hδ hτ hd hc
  have hp : 0 < δ := by linarith
  have hcard : (Q.support.card : ℝ) ≤ ((Q.totalDegree : ℝ)+1)^n := by exact_mod_cast count_bound Q
  have hb : (Q.totalDegree : ℝ)+1 ≤ δ^2 := by nlinarith [sq_nonneg (δ-1)]
  have hs : projectiveNormSq Q ≤ (Real.exp τ * δ^n)^2 := by
    unfold projectiveNormSq
    calc
      _ ≤ ∑ m ∈ Q.support, (Real.exp τ)^2 := by
        apply Finset.sum_le_sum
        intro m hm
        apply le_trans (div_le_self (sq_nonneg _) (_ : (1:ℝ) ≤ _))
        · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc m hm) 2
        · exact_mod_cast Nat.multinomial_pos _ _
      _ = (Q.support.card : ℝ) * (Real.exp τ)^2 := by simp
      _ ≤ (δ^2)^n * (Real.exp τ)^2 := mul_le_mul_of_nonneg_right (hcard.trans (pow_le_pow_left₀ (by positivity) hb n)) (sq_nonneg _)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2 n, pow_mul]; ring
  have hg : 0 ≤ τ + n * Real.log δ := by positivity [Real.log_nonneg (by linarith : 1 ≤ δ)]
  by_cases hz : Real.sqrt (projectiveNormSq Q) = 0
  · simpa [hz] using hg
  · apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))).2
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hp]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩
