import OMAStatements.S_mo_345734

open OMA.S_mo_345734 Nat Finset Complex

namespace OMA.P_mo_345734

lemma indices_eq (d N : ℕ) :
    multiIndices d N = piAntidiag univ N := by
  classical
  ext k
  simp only [multiIndices, mem_filter, Fintype.mem_piFinset,
    mem_range, mem_piAntidiag, mem_univ, implies_true, and_true]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun j => lt_succ_of_le ?_, h⟩
    rw [← h]
    exact single_le_sum (fun i _ => zero_le (k i)) (mem_univ j)

noncomputable def weight {d : ℕ} (x : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∏ j, x j ^ k j / (factorial (k j) : ℝ)

lemma sum_weight (d N : ℕ) (x : Fin d → ℝ) :
    ∑ k ∈ multiIndices d N, weight x k = (∑ j, x j) ^ N / (factorial N : ℝ) := by
  classical
  rw [indices_eq, sum_pow_eq_sum_piAntidiag, sum_div]
  apply sum_congr rfl
  intro k hk
  have hsum := (Finset.mem_piAntidiag.mp hk).1
  have h := multinomial_spec (s := (univ : Finset (Fin d))) (f := k)
  rw [hsum] at h
  have hreal : (∏ j, (factorial (k j) : ℝ)) *
      (multinomial univ k : ℝ) = (factorial N : ℝ) := by
    exact_mod_cast h
  have hpos : 0 < (∏ j, (factorial (k j) : ℝ)) :=
    prod_pos fun j _ => by positivity
  have hn : 0 < (factorial N : ℝ) := by positivity
  rw [weight, prod_div_distrib]
  apply (div_eq_div_iff hpos.ne' hn.ne').2
  rw [← hreal]
  ring

noncomputable def term {d : ℕ} (ξ : Fin d → ℤ) (z : ℂ)
    (k : Fin d → ℕ) (t : Fin d → ℝ) : ℂ :=
  z * (∏ j : Fin d, ((I * (ξ j : ℂ)) ^ (k j) / (factorial (k j) : ℂ))) *
      exp (((∑ j : Fin d, (ξ j : ℝ) * t j : ℝ) : ℂ) * I)

lemma term_zero {d : ℕ} (ξ : Fin d → ℤ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    term ξ 0 k t = 0 := by simp [term]

lemma term_norm {d : ℕ} (ξ : Fin d → ℤ) (z : ℂ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    ‖term ξ z k t‖ = ‖z‖ * weight (fun j => |(ξ j : ℝ)|) k := by
  simp only [term, weight, norm_mul, norm_prod, norm_pow,
    norm_div, norm_natCast, norm_intCast, norm_exp_ofReal_mul_I,
    norm_I, one_mul, mul_one]

lemma deriv_eq_sum {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv a k t = a.sum (fun ξ z => term ξ z k t) := rfl

lemma deriv_single {d : ℕ} (ξ : Fin d → ℤ) (z : ℂ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv (Finsupp.single ξ z) k t = term ξ z k t := by
  rw [deriv_eq_sum, Finsupp.sum_single_index (term_zero ξ k t)]

lemma deriv_add {d : ℕ} (a b : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv (a + b) k t = fourierDeriv a k t + fourierDeriv b k t := by
  simp only [deriv_eq_sum]
  apply Finsupp.sum_add_index'
  · intro ξ
    exact term_zero ξ k t
  · intro ξ z w
    simp [term, add_mul]

lemma deriv_smul {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ) (c : ℂ)
    (k : Fin d → ℕ) (t : Fin d → ℝ) :
    fourierDeriv (c • a) k t = c * fourierDeriv a k t := by
  simp only [deriv_eq_sum]
  rw [Finsupp.sum_smul_index (fun ξ => term_zero ξ k t)]
  simp only [Finsupp.sum, mul_sum, term, mul_assoc]

end OMA.P_mo_345734

open OMA.P_mo_345734

theorem OMA.solution : type_of% @OMA.S_mo_345734.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d N ξ c t
    simp only [derivSum, deriv_single, term_norm, ← mul_sum, sum_weight]
    ring
  · intro d N a t
    unfold derivSum
    calc
      _ ≤ ∑ k ∈ multiIndices d N, ∑ ξ ∈ a.support, ‖term ξ (a ξ) k t‖ := by
        apply sum_le_sum
        intro k _
        exact norm_sum_le _ _
      _ = _ := by
        rw [sum_comm]
        simp only [term_norm, ← mul_sum, sum_weight]
        apply sum_congr rfl
        intro ξ _
        ring
  · intro d N a b c t
    refine ⟨?_, ?_, ?_⟩
    · exact sum_nonneg fun k _ => norm_nonneg _
    · simp only [derivSum, deriv_smul, norm_mul, mul_sum]
    · simp only [derivSum, deriv_add, ← sum_add_distrib]
      exact sum_le_sum fun k _ => norm_add_le _ _
