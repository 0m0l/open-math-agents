import OMAStatements.S_mo_178186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178186.main := by
  refine ⟨fun rl r ran h1 h2 ↦ ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega, fun h1' h2' ↦ by omega⟩, ?_, ?_⟩
  · intro R _ _ P hP
    have hrec : ∀ (n : ℕ), ∀ P : Polynomial R, P.natDegree = n → P ≠ 0 →
        ∃ (r : ℕ) (Q : Polynomial R), P = Polynomial.X ^ r * Q ∧ Q.eval 0 ≠ 0 ∧
          (∀ k < r, P.coeff k = 0) ∧ P.coeff r ≠ 0 ∧ r ≤ P.natDegree := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro P hdeg hP
        by_cases h0 : P.eval 0 = 0
        · have hdvd : Polynomial.X ∣ P := by
            rw [Polynomial.X_dvd_iff]; exact Polynomial.coeff_zero_eq_eval_zero P ▸ h0
          obtain ⟨P₁, hP₁⟩ := hdvd
          have hP₁_ne : P₁ ≠ 0 := fun hz ↦ hP (by rw [hP₁, hz, mul_zero])
          have hP₁_deg : P₁.natDegree + 1 = P.natDegree := by
            rw [hP₁, Polynomial.natDegree_mul Polynomial.X_ne_zero hP₁_ne, Polynomial.natDegree_X]; omega
          obtain ⟨r, Q, hfac, hQ0, hlt, hne, hle⟩ := ih P₁.natDegree (by omega) P₁ rfl hP₁_ne
          refine ⟨r + 1, Q, by rw [hP₁, hfac, pow_succ', mul_assoc], hQ0, ?_, ?_, by omega⟩
          · intro k hk
            cases k with
            | zero => simp [hP₁]
            | succ m => rw [hP₁, Polynomial.coeff_X_mul]; exact hlt m (by omega)
          · rw [hP₁, Polynomial.coeff_X_mul]; exact hne
        · refine ⟨0, P, by simp, h0, fun k hk ↦ by omega, ?_, Nat.zero_le _⟩
          rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0
    exact hrec P.natDegree P rfl hP
  · intro R _ _ P Q₁ Q₂ r₁ r₂ h1 h2 hQ₁ hQ₂
    have heq : Polynomial.X ^ r₁ * Q₁ = Polynomial.X ^ r₂ * Q₂ := h1.symm.trans h2
    have hcoeff : ∀ (Q : Polynomial R) (r k : ℕ), (Polynomial.X ^ r * Q).coeff k = if k < r then 0 else Q.coeff (k - r) := by
      intro Q r k
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with h1 h2 <;> try omega
      · rfl
      · rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrArg (fun p : Polynomial R ↦ p.coeff r₁) heq
      rw [hcoeff Q₁ r₁ r₁, hcoeff Q₂ r₂ r₁, if_neg (lt_irrefl r₁), if_pos hlt, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero] at this
      exact hQ₁ this
    · have := congrArg (fun p : Polynomial R ↦ p.coeff r₂) heq
      rw [hcoeff Q₁ r₁ r₂, hcoeff Q₂ r₂ r₂, if_pos hgt, if_neg (lt_irrefl r₂), Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero] at this
      exact hQ₂ this.symm
