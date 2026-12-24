import OMAStatements.S_mo_373696
import Mathlib

private lemma prod_one_sub_facts {K : Type} [CommRing K] [IsDomain K]
    (b : ℕ) (α : Fin b → K) (hα : ∀ j : Fin b, α j ≠ 0) :
    let P : Polynomial K := ∏ j : Fin b, (1 - Polynomial.C (α j) * Polynomial.X)
    P.natDegree = b ∧ P.coeff 0 = 1 ∧ P.coeff 1 = -∑ j : Fin b, α j := by
  induction b with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    have hprev := ih (fun j ↦ α j.castSucc) (fun j ↦ hα j.castSucc)
    set Q : Polynomial K := ∏ j : Fin m, (1 - Polynomial.C (α j.castSucc) * Polynomial.X)
    set R : Polynomial K := 1 - Polynomial.C (α (Fin.last m)) * Polynomial.X
    have hP : ∏ j : Fin (m + 1), (1 - Polynomial.C (α j) * Polynomial.X) = Q * R :=
      Fin.prod_univ_castSucc _
    have hQne : Q ≠ 0 := by
      intro h0; have := hprev.2.1; rw [h0] at this; simp at this
    have hRdeg : R.natDegree = 1 := by
      have hne : -α (Fin.last m) ≠ 0 := neg_ne_zero.mpr (hα (Fin.last m))
      have hReq : R = Polynomial.C (-α (Fin.last m)) * Polynomial.X + Polynomial.C 1 := by
        simp [R, sub_eq_add_neg]; ring
      rw [hReq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hne]
    have hRne : R ≠ 0 := by
      intro h0; have h := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
      simp [R] at h
    have hR0 : R.coeff 0 = 1 := by simp [R, Polynomial.coeff_one]
    have hR1 : R.coeff 1 = -α (Fin.last m) := by simp [R, Polynomial.coeff_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, Polynomial.natDegree_mul hQne hRne, hprev.1, hRdeg]
    · rw [hP, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        hprev.2.1, hR0, mul_one]
    · rw [hP, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [hprev.2.1, hprev.2.2, hR0, hR1, Fin.sum_univ_castSucc]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_373696.main := by
  refine ⟨fun K _ _ b α hα ↦ prod_one_sub_facts b α hα, ?_, ?_, ?_⟩
  · -- 2. Equality of zeta factors forces equal Betti numbers and Frobenius traces
    intro K _ _ b₁ b₂ α β hα hβ heq
    have h1 := prod_one_sub_facts b₁ α hα
    have h2 := prod_one_sub_facts b₂ β hβ
    have hb : b₁ = b₂ := by
      calc b₁ = (∏ j : Fin b₁, (1 - Polynomial.C (α j) * Polynomial.X)).natDegree := h1.1.symm
        _ = (∏ j : Fin b₂, (1 - Polynomial.C (β j) * Polynomial.X)).natDegree := by rw [heq]
        _ = b₂ := h2.1
    have htr : ∑ j : Fin b₁, α j = ∑ j : Fin b₂, β j := by
      have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) heq
      rw [h1.2.2, h2.2.2] at hc
      exact neg_inj.mp hc
    exact ⟨hb, htr⟩
  · -- 3. Alternating sum of abelian variety Betti numbers = 0 for g >= 1
    intro g hg
    refine ⟨?_, Nat.choose_one_right (2 * g)⟩
    have hbin := add_pow (-1 : ℤ) (1 : ℤ) (2 * g)
    rw [neg_add_cancel, zero_pow (by omega : 2 * g ≠ 0)] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  · -- 4. Total Betti number sum of abelian variety = 2^(2g)
    intro g
    have hbin := add_pow (1 : ℕ) (1 : ℕ) (2 * g)
    simp only [one_pow, one_mul, mul_one, show (1 : ℕ) + 1 = 2 by norm_num] at hbin
    exact hbin.symm
