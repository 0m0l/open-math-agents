import OMAStatements.S_mo_281510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281510.main := by
  unfold OMA.S_mo_281510.cOmega OMA.S_mo_281510.cJ OMA.S_mo_281510.cIp OMA.S_mo_281510.torusTan OMA.S_mo_281510.torusH OMA.S_mo_281510.torusPt
  refine ⟨?_, ?_, ?_⟩
  · intro n u v h
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.add_apply] at h ⊢
    have h1 : (∑ i, u.1 i * -v.2 i) + (∑ i, u.2 i * v.1 i) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib]; linarith
    refine ⟨h1, ?_⟩
    have e : (∑ i, (u.1 i + -v.2 i) * (u.1 i + -v.2 i)) + (∑ i, (u.2 i + v.1 i) * (u.2 i + v.1 i))
        = ((∑ i, u.1 i * u.1 i) + (∑ i, u.2 i * u.2 i)) + ((∑ i, v.1 i * v.1 i) + (∑ i, v.2 i * v.2 i))
          + 2 * ((∑ i, u.1 i * -v.2 i) + (∑ i, u.2 i * v.1 i)) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, h1]; ring
  · intro n r θ j k hr
    have hr' : ∀ i, r i ≠ 0 := fun i => (hr i).ne'
    have key : ∀ (θ : Fin (n+1) → ℝ) (k : Fin (n+1)),
        (∑ i, (-(Pi.single k (r k * Real.cos (θ k)) : Fin (n+1) → ℝ)) i * -(Real.cos (θ i) / r i))
          + (∑ i, (Pi.single k (-r k * Real.sin (θ k)) : Fin (n+1) → ℝ) i * -(Real.sin (θ i) / r i)) = 1 := by
      intro θ k
      simp only [Pi.neg_apply, Pi.single_apply, neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := hr' k
      field_simp
      linear_combination Real.sin_sq_add_cos_sq (θ k)
    refine ⟨?_, ?_, key θ k, ?_, ?_⟩
    · simp only [Pi.neg_apply, Pi.single_apply, neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h : j = k
      · subst h; simp; ring
      · simp [h]
    · simp only [Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h : j = k
      · subst h; simp; linear_combination (r j)^2 * Real.sin_sq_add_cos_sq (θ j)
      · simp [h]
    · simp only [key]; simp
    · intro S Hproj
      have hS : S ≠ 0 := (Finset.sum_pos (fun i _ => pow_pos (hr i) 2) Finset.univ_nonempty).ne'
      simp only [Hproj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.single_apply, neg_mul, ite_mul, zero_mul, Finset.sum_neg_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := hr' k
      field_simp
      linear_combination (S - (n+1 : ℝ) * r k ^ 2) * Real.sin_sq_add_cos_sq (θ k)
  · intro n r hr S
    have hS : S ≠ 0 := (Finset.sum_pos (fun i _ => pow_pos (hr i) 2) Finset.univ_nonempty).ne'
    constructor
    · rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      change _ - _ * S / S = 0
      rw [mul_div_cancel_right₀ _ hS]; simp
    · have hn : (n+1 : ℝ) ≠ 0 := by positivity
      constructor
      · intro h j k
        have f : ∀ i, (n+1 : ℝ) * r i ^ 2 = S := fun i => by
          have := h i
          rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hS] at this
          exact this
        have : r j ^ 2 = r k ^ 2 := mul_left_cancel₀ hn (by rw [f, f])
        exact (pow_left_inj₀ (hr j).le (hr k).le two_ne_zero).1 this
      · intro h k
        have : S = (n+1 : ℝ) * r k ^ 2 := by
          simp only [S, fun i => h i k]; simp
        rw [← this, div_self hS, sub_self]
