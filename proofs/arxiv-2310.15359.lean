import OMAStatements.S_arxiv_2310_15359
import Mathlib

namespace OMA.P_arxiv_2310_15359

open OMA.S_arxiv_2310_15359

lemma term_deriv (ν : ℝ) (hν : 0 < ν) (a c : ℝ) :
    HasDerivAt (fun t : ℝ => smoothAbs ν (a + c * t)) (c * smoothSlope ν a) 0 := by
  have hpos : 0 < a ^ 2 + ν ^ 2 := by positivity
  have hl : HasDerivAt (fun t : ℝ => a + c * t) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).const_add a
  have h1 := (hl.pow 2).add_const (ν ^ 2)
  have hne : (a + c * 0) ^ 2 + ν ^ 2 ≠ 0 := by simp; exact hpos.ne'
  have h2 := h1.sqrt hne
  unfold smoothAbs smoothSlope smoothAbs
  convert h2 using 1
  have hs : 0 < Real.sqrt (a ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  simp only [Pi.pow_apply]
  norm_num
  field_simp

theorem solution_main : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  set c : R → ℕ → ℝ := fun r j =>
    (if r = r₀ ∧ j + 1 = k then 1 else 0) - (if r = r₀ ∧ j = k then 1 else 0) with hc
  set a : R → ℕ → ℝ := fun r j => u r (j + 1) - u r j with ha
  have hfun : (fun t => totalVariation n ν
      (fun r j => u r j + if r = r₀ ∧ j = k then t else 0)) =
      (fun t => ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν (a r j + c r j * t)) := by
    funext t
    unfold totalVariation
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    simp only [ha, hc]
    split_ifs <;> ring
  rw [hfun]
  have hd : HasDerivAt (fun t => ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν (a r j + c r j * t))
      (∑ r, ∑ j ∈ Finset.range n, c r j * smoothSlope ν (a r j)) 0 := by
    apply HasDerivAt.fun_sum
    intro r _
    apply HasDerivAt.fun_sum
    intro j _
    exact term_deriv ν hν (a r j) (c r j)
  convert hd using 1
  rw [Finset.sum_eq_single r₀]
  · simp only [hc, ha, true_and, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib]
    congr 1
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hj
          have : ¬ (j + 1 = m + 1) := by omega
          simp only [this, if_false]
        · intro h; exact absurd hm h
    · rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
  · intro r _ hr
    simp [hc, hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h

end OMA.P_arxiv_2310_15359

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main :=
  OMA.P_arxiv_2310_15359.solution_main
