import OMAStatements.S_mo_408535

/-!
Source: https://mathoverflow.net/questions/408535
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_408535 Polynomial

theorem OMA.fiber {k : Type} [Field k] [Finite k] (m : ℕ) (hm : m ≠ 0) (T : Finset k[X])
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P ∧ P.natDegree = m) :
    m * T.card ≤ Nat.card k ^ m := by
  classical
  have hdvd : (∏ P ∈ T, (fun Q : k[X] => Q) P) ∣ (X ^ Nat.card k ^ m - X : k[X]) := by
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      have hPi := (hT P hP).2.1
      show IsCoprime P Q
      rw [hPi.coprime_iff_not_dvd]
      intro hd
      apply hPQ
      exact eq_of_monic_of_associated (hT P hP).1 (hT Q hQ).1
        (hPi.associated_of_dvd (hT Q hQ).2.1 hd)
    · intro P hP
      have hPi := (hT P hP).2.1
      show P ∣ _
      rw [← hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, (hT P hP).2.2]
  have hne : (X ^ Nat.card k ^ m - X : k[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero k hm Finite.one_lt_card
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq k hm Finite.one_lt_card,
    Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (hT P hP).1),
    Finset.sum_congr rfl (fun P hP => (hT P hP).2.2), Finset.sum_const, smul_eq_mul,
    mul_comm] at hdeg
  exact hdeg

theorem OMA.solution : type_of% @OMA.S_mo_408535.main := by
  classical
  intro k _ _ n S hS
  have hmaps : ∀ P ∈ S, P.natDegree ∈ Finset.Icc 1 n := by
    intro P hP
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hS P hP).2.1.natDegree_pos, (hS P hP).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  apply OMA.fiber m (by omega)
  intro P hP
  rw [Finset.mem_filter] at hP
  exact ⟨(hS P hP.1).1, (hS P hP.1).2.1, hP.2⟩
