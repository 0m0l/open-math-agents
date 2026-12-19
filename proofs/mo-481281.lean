import OMAStatements.S_mo_481281

open OMA.S_mo_481281

/-! ### Section 1: Divided difference operators and the nil-Hecke algebra -/

private lemma adjTransp_self (i : ℕ) : adjTransp i * adjTransp i = 1 := by
  ext x
  simp [adjTransp]

private lemma adjTransp_comm {i j : ℕ} (hij : i + 2 ≤ j) :
    adjTransp i * adjTransp j = adjTransp j * adjTransp i := by
  ext x
  simp only [Equiv.Perm.mul_apply, adjTransp]
  have h1 : i ≠ j := by omega
  have h2 : i ≠ j + 1 := by omega
  have h3 : i + 1 ≠ j := by omega
  have h4 : i + 1 ≠ j + 1 := by omega
  by_cases hxi : x = i
  · subst hxi
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hxi1 : x = i + 1
    · subst hxi1
      simp [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hxj : x = j
      · subst hxj
        simp [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
          Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
      · by_cases hxj1 : x = j + 1
        · subst hxj1
          simp [Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
            Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hxi hxi1, Equiv.swap_apply_of_ne_of_ne hxj hxj1]

private lemma adjTransp_braid (i : ℕ) :
    adjTransp i * adjTransp (i + 1) * adjTransp i =
      adjTransp (i + 1) * adjTransp i * adjTransp (i + 1) := by
  ext x
  simp only [Equiv.Perm.mul_apply, adjTransp]
  have h01 : i ≠ i + 1 := by omega
  have h02 : i ≠ i + 2 := by omega
  have h12 : i + 1 ≠ i + 2 := by omega
  by_cases hx0 : x = i
  · subst hx0
    simp [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  · by_cases hx1 : x = i + 1
    · subst hx1
      simp [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · by_cases hx2 : x = i + 2
      · subst hx2
        simp [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
          Equiv.swap_apply_of_ne_of_ne h01 h02]
      · simp [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

private lemma X_sub_X_ne_zero {i j : ℕ} (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ℕ ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hij.symm] at hc

private lemma X_mul_monomial_update_left (i : ℕ) (m : ℕ →₀ ℕ) (a b : ℕ) :
    (MvPolynomial.X i : MvPolynomial ℕ ℤ) *
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i a) (i + 1) b) 1 =
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + 1)) (i + 1) b) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext k
  by_cases hk1 : k = i + 1
  · subst hk1
    have hne : i + 1 ≠ i := by omega
    simp [Finsupp.single_eq_of_ne hne]
  · by_cases hk0 : k = i
    · subst k
      simp [add_comm]
    · simp [hk1, hk0]

private lemma X_mul_monomial_update_right (i : ℕ) (m : ℕ →₀ ℕ) (a b : ℕ) :
    (MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) *
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i a) (i + 1) b) 1 =
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i a) (i + 1) (b + 1)) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext k
  by_cases hk1 : k = i + 1
  · subst hk1
    simp [add_comm]
  · by_cases hk0 : k = i
    · subst k
      simp
    · simp [hk1, hk0]

private lemma monomial_update_self (i : ℕ) (m : ℕ →₀ ℕ) :
    Finsupp.update (Finsupp.update m i (m i)) (i + 1) (m (i + 1)) = m := by
  ext k
  by_cases hk1 : k = i + 1
  · subst hk1; simp
  · by_cases hk0 : k = i
    · subst k; simp
    · simp

private lemma rename_adjTransp_monomial (i : ℕ) (m : ℕ →₀ ℕ) :
    MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m (1 : ℤ)) =
      MvPolynomial.monomial
        (Finsupp.update (Finsupp.update m i (m (i + 1))) (i + 1) (m i)) 1 := by
  rw [MvPolynomial.rename_monomial]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext k
  rw [Finsupp.mapDomain_equiv_apply]
  simp only [adjTransp, Equiv.symm_swap]
  by_cases hk1 : k = i + 1
  · subst hk1
    simp [Equiv.swap_apply_right]
  · by_cases hk0 : k = i
    · subst k
      simp [Equiv.swap_apply_left]
    · simp [hk1, hk0, Equiv.swap_apply_of_ne_of_ne hk0 hk1]

private lemma divDiffMonomial_mul_sub (i : ℕ) (m : ℕ →₀ ℕ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) * divDiffMonomial i m =
      MvPolynomial.monomial m (1 : ℤ) -
        MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m (1 : ℤ)) := by
  rw [rename_adjTransp_monomial]
  unfold divDiffMonomial
  set a := m i
  set b := m (i + 1)
  by_cases hba : b < a
  · rw [if_pos hba, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (a - b),
        (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) *
          MvPolynomial.monomial
            (Finsupp.update (Finsupp.update m i (a - 1 - k)) (i + 1) (b + k)) (1 : ℤ) =
          MvPolynomial.monomial
            (Finsupp.update (Finsupp.update m i (a - k)) (i + 1) (b + k)) (1 : ℤ) -
          MvPolynomial.monomial
            (Finsupp.update (Finsupp.update m i (a - (k + 1))) (i + 1) (b + (k + 1))) (1 : ℤ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [sub_mul, X_mul_monomial_update_left, X_mul_monomial_update_right]
      have h1 : a - 1 - k + 1 = a - k := by omega
      have h2 : a - 1 - k = a - (k + 1) := by omega
      have h3 : b + k + 1 = b + (k + 1) := by omega
      rw [h1, h2, h3]
    rw [Finset.sum_congr rfl hstep]
    let g : ℕ → MvPolynomial ℕ ℤ := fun k =>
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - k)) (i + 1) (b + k)) (1 : ℤ)
    change ∑ k ∈ Finset.range (a - b), (g k - g (k + 1)) = _
    rw [Finset.sum_range_sub']
    simp only [g, Nat.sub_zero, add_zero]
    have h1 : a - (a - b) = b := by omega
    have h2 : b + (a - b) = a := by omega
    rw [h1, h2]
    change MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (m i)) (i + 1) (m (i + 1))) 1 - _ = _
    rw [monomial_update_self]
  · rw [if_neg hba]
    by_cases hab : a < b
    · rw [if_pos hab, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      have hstep : ∀ k ∈ Finset.range (b - a),
          -((MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) *
            MvPolynomial.monomial
              (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - 1 - k)) (1 : ℤ)) =
            MvPolynomial.monomial
              (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) (1 : ℤ) -
            MvPolynomial.monomial
              (Finsupp.update (Finsupp.update m i (a + (k + 1))) (i + 1) (b - (k + 1))) (1 : ℤ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [sub_mul, X_mul_monomial_update_left, X_mul_monomial_update_right, neg_sub]
        have h1 : b - 1 - k + 1 = b - k := by omega
        have h2 : b - 1 - k = b - (k + 1) := by omega
        have h3 : a + k + 1 = a + (k + 1) := by omega
        rw [h1, h2, h3]
      rw [Finset.sum_congr rfl hstep]
      let g : ℕ → MvPolynomial ℕ ℤ := fun k =>
        MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) (1 : ℤ)
      change ∑ k ∈ Finset.range (b - a), (g k - g (k + 1)) = _
      rw [Finset.sum_range_sub']
      simp only [g, Nat.sub_zero, add_zero]
      have h1 : a + (b - a) = b := by omega
      have h2 : b - (b - a) = a := by omega
      rw [h1, h2]
      change MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (m i)) (i + 1) (m (i + 1))) 1 - _ = _
      rw [monomial_update_self]
    · rw [if_neg hab, mul_zero]
      have heq : m i = m (i + 1) := by omega
      have hupd : Finsupp.update (Finsupp.update m i (m (i + 1))) (i + 1) (m i) = m := by
        conv_lhs => rw [← heq]
        conv_lhs => arg 3; rw [heq]
        exact monomial_update_self i m
      rw [hupd, sub_self]

private lemma divDiff_mul_sub (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff i f =
      f - MvPolynomial.rename (adjTransp i) f := by
  unfold divDiff
  rw [Finset.mul_sum]
  have h1 : ∀ m ∈ f.support,
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
        (MvPolynomial.C (f.coeff m) * divDiffMonomial i m) =
        MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m 1 -
        MvPolynomial.C (f.coeff m) *
          MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m 1) := by
    intro m _
    rw [mul_left_comm, divDiffMonomial_mul_sub, mul_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hsum : ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m 1 = f := by
    conv_rhs => rw [f.as_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hren :
      ∑ m ∈ f.support,
        MvPolynomial.C (f.coeff m) *
          MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m 1) =
        MvPolynomial.rename (adjTransp i) f := by
    conv_rhs => rw [← hsum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, MvPolynomial.rename_C]
  rw [hsum, hren]

private lemma divDiff_eq_of_mul {i : ℕ} {f g : MvPolynomial ℕ ℤ}
    (h : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * g =
      f - MvPolynomial.rename (adjTransp i) f) :
    divDiff i f = g := by
  have hne : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  apply mul_left_cancel₀ hne
  rw [divDiff_mul_sub, h]

private lemma rename_adjTransp_invol (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp i) f) = f := by
  rw [MvPolynomial.rename_rename]
  have hcomp : (adjTransp i : ℕ → ℕ) ∘ (adjTransp i : ℕ → ℕ) = id := by
    funext x
    change (adjTransp i * adjTransp i) x = x
    rw [adjTransp_self]
    rfl
  simp [hcomp]

private lemma rename_adjTransp_X_sub (i : ℕ) :
    MvPolynomial.rename (adjTransp i)
      (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) =
      -(MvPolynomial.X i - MvPolynomial.X (i + 1)) := by
  rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X]
  simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right, neg_sub]

private lemma rename_adjTransp_divDiff (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    MvPolynomial.rename (adjTransp i) (divDiff i f) = divDiff i f := by
  have hne : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  apply mul_left_cancel₀ hne
  have h := congrArg (MvPolynomial.rename (adjTransp i)) (divDiff_mul_sub i f)
  rw [map_mul, rename_adjTransp_X_sub, map_sub, rename_adjTransp_invol, neg_mul] at h
  rw [divDiff_mul_sub]
  have h' := congrArg Neg.neg h
  simp only [neg_neg, neg_sub] at h'
  exact h'

private lemma divDiff_divDiff (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    divDiff i (divDiff i f) = 0 := by
  apply divDiff_eq_of_mul
  rw [mul_zero, rename_adjTransp_divDiff, sub_self]

private lemma divDiff_add (i : ℕ) (f g : MvPolynomial ℕ ℤ) :
    divDiff i (f + g) = divDiff i f + divDiff i g := by
  apply divDiff_eq_of_mul
  rw [mul_add, divDiff_mul_sub, divDiff_mul_sub, map_add]
  abel

private lemma divDiff_zero (i : ℕ) : divDiff i 0 = 0 := by
  apply divDiff_eq_of_mul
  simp

private lemma divDiff_sum {α : Type*} (i : ℕ) (s : Finset α) (f : α → MvPolynomial ℕ ℤ) :
    divDiff i (∑ x ∈ s, f x) = ∑ x ∈ s, divDiff i (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divDiff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divDiff_add, ih]

private lemma divDiff_mul (i : ℕ) (f g : MvPolynomial ℕ ℤ) :
    divDiff i (f * g) =
      divDiff i f * g + MvPolynomial.rename (adjTransp i) f * divDiff i g := by
  apply divDiff_eq_of_mul
  rw [mul_add, ← mul_assoc, divDiff_mul_sub, mul_left_comm, divDiff_mul_sub, map_mul]
  rw [sub_mul, mul_sub]
  abel

private lemma divDiff_mul_alt (i : ℕ) (f g : MvPolynomial ℕ ℤ) :
    divDiff i (f * g) =
      divDiff i f * MvPolynomial.rename (adjTransp i) g + f * divDiff i g := by
  apply divDiff_eq_of_mul
  rw [mul_add, ← mul_assoc, divDiff_mul_sub, mul_left_comm, divDiff_mul_sub, map_mul]
  rw [sub_mul, mul_sub]
  abel

private lemma divDiff_comm {i j : ℕ} (hij : i + 2 ≤ j) (f : MvPolynomial ℕ ℤ) :
    divDiff i (divDiff j f) = divDiff j (divDiff i f) := by
  have hni : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  have hnj : (MvPolynomial.X j - MvPolynomial.X (j + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  apply mul_left_cancel₀ hni
  apply mul_left_cancel₀ hnj
  have hfix_j : MvPolynomial.rename (adjTransp i)
      (MvPolynomial.X j - MvPolynomial.X (j + 1) : MvPolynomial ℕ ℤ) =
      MvPolynomial.X j - MvPolynomial.X (j + 1) := by
    have h1 : j ≠ i := by omega
    have h2 : j ≠ i + 1 := by omega
    have h3 : j + 1 ≠ i := by omega
    have h4 : j + 1 ≠ i + 1 := by omega
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hfix_i : MvPolynomial.rename (adjTransp j)
      (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) =
      MvPolynomial.X i - MvPolynomial.X (i + 1) := by
    have h1 : i ≠ j := by omega
    have h2 : i ≠ j + 1 := by omega
    have h3 : i + 1 ≠ j := by omega
    have h4 : i + 1 ≠ j + 1 := by omega
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hren_comm : ∀ h : MvPolynomial ℕ ℤ,
      MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp j) h) =
        MvPolynomial.rename (adjTransp j) (MvPolynomial.rename (adjTransp i) h) := by
    intro h
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    have hfun : (adjTransp i : ℕ → ℕ) ∘ (adjTransp j : ℕ → ℕ) =
        (adjTransp j : ℕ → ℕ) ∘ (adjTransp i : ℕ → ℕ) := by
      funext x
      change (adjTransp i * adjTransp j) x = (adjTransp j * adjTransp i) x
      rw [adjTransp_comm hij]
    rw [hfun]
  have hL1 : (MvPolynomial.X j - MvPolynomial.X (j + 1)) *
      ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff i (divDiff j f)) =
      (f - MvPolynomial.rename (adjTransp j) f) -
        MvPolynomial.rename (adjTransp i) (f - MvPolynomial.rename (adjTransp j) f) := by
    rw [divDiff_mul_sub, mul_sub, divDiff_mul_sub]
    have hsub := congrArg (MvPolynomial.rename (adjTransp i)) (divDiff_mul_sub j f)
    rw [map_mul, hfix_j] at hsub
    rw [hsub]
  have hR1 : (MvPolynomial.X j - MvPolynomial.X (j + 1)) *
      ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff j (divDiff i f)) =
      (f - MvPolynomial.rename (adjTransp i) f) -
        MvPolynomial.rename (adjTransp j) (f - MvPolynomial.rename (adjTransp i) f) := by
    rw [mul_left_comm, divDiff_mul_sub, mul_sub, divDiff_mul_sub]
    have hsub := congrArg (MvPolynomial.rename (adjTransp j)) (divDiff_mul_sub i f)
    rw [map_mul, hfix_i] at hsub
    rw [hsub]
  rw [hL1, hR1, map_sub, map_sub, hren_comm]
  abel

private lemma divDiff_braid_lhs (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
      ((MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) *
        ((MvPolynomial.X i - MvPolynomial.X (i + 2)) *
          divDiff i (divDiff (i + 1) (divDiff i f)))) =
      f - MvPolynomial.rename (adjTransp i) f - MvPolynomial.rename (adjTransp (i + 1)) f +
        MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp (i + 1)) f) +
        MvPolynomial.rename (adjTransp (i + 1)) (MvPolynomial.rename (adjTransp i) f) -
        MvPolynomial.rename (adjTransp i)
          (MvPolynomial.rename (adjTransp (i + 1)) (MvPolynomial.rename (adjTransp i) f)) := by
  set a : MvPolynomial ℕ ℤ := MvPolynomial.X i
  set b : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 1)
  set c : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 2)
  set s1 : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.rename (adjTransp i)
  set s2 : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.rename (adjTransp (i + 1))
  have hab : a - b ≠ 0 := X_sub_X_ne_zero (by omega)
  have hs1a : s1 a = b := by simp [s1, a, b, adjTransp, Equiv.swap_apply_left]
  have hs1b : s1 b = a := by simp [s1, a, b, adjTransp, Equiv.swap_apply_right]
  have hs1c : s1 c = c := by
    have h1 : i + 2 ≠ i := by omega
    have h2 : i + 2 ≠ i + 1 := by omega
    simp [s1, c, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs2a : s2 a = a := by
    have h1 : i ≠ i + 1 := by omega
    have h2 : i ≠ i + 2 := by omega
    simp [s2, a, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs2b : s2 b = c := by simp [s2, b, c, adjTransp, Equiv.swap_apply_left]
  have hs2c : s2 c = b := by simp [s2, b, c, adjTransp, Equiv.swap_apply_right]
  have hstep2 : (a - b) * ((b - c) * ((a - c) * divDiff (i + 1) (divDiff i f))) =
      (a - c) * (f - s1 f) - (a - b) * (s2 f - s2 (s1 f)) := by
    have h1 : (b - c) * divDiff (i + 1) (divDiff i f) =
        divDiff i f - s2 (divDiff i f) := divDiff_mul_sub (i + 1) (divDiff i f)
    have h2 : (a - b) * divDiff i f = f - s1 f := divDiff_mul_sub i f
    have h3 : (a - c) * s2 (divDiff i f) = s2 f - s2 (s1 f) := by
      have h := congrArg s2 h2
      rw [map_mul, map_sub, map_sub, hs2a, hs2b] at h
      exact h
    calc (a - b) * ((b - c) * ((a - c) * divDiff (i + 1) (divDiff i f)))
        = (a - b) * ((a - c) * ((b - c) * divDiff (i + 1) (divDiff i f))) := by
            rw [mul_left_comm (b - c)]
      _ = (a - b) * ((a - c) * (divDiff i f - s2 (divDiff i f))) := by rw [h1]
      _ = (a - c) * ((a - b) * divDiff i f) - (a - b) * ((a - c) * s2 (divDiff i f)) := by
            rw [mul_sub, mul_sub]; congr 1; rw [mul_left_comm]
      _ = (a - c) * (f - s1 f) - (a - b) * (s2 f - s2 (s1 f)) := by rw [h2, h3]
  have hstep2_s1 : -(a - b) * ((b - c) * ((a - c) * s1 (divDiff (i + 1) (divDiff i f)))) =
      (b - c) * (s1 f - f) + (a - b) * (s1 (s2 f) - s1 (s2 (s1 f))) := by
    have h := congrArg s1 hstep2
    simp only [map_mul, map_sub, hs1a, hs1b, hs1c] at h
    have hinvol : s1 (s1 f) = f := rename_adjTransp_invol i f
    rw [hinvol] at h
    have hneg : b - a = -(a - b) := by abel
    rw [hneg] at h
    calc -(a - b) * ((b - c) * ((a - c) * s1 (divDiff (i + 1) (divDiff i f))))
        = -(a - b) * ((a - c) * ((b - c) * s1 (divDiff (i + 1) (divDiff i f)))) := by
            rw [mul_left_comm (b - c)]
      _ = (b - c) * (s1 f - f) - -(a - b) * (s1 (s2 f) - s1 (s2 (s1 f))) := h
      _ = (b - c) * (s1 f - f) + (a - b) * (s1 (s2 f) - s1 (s2 (s1 f))) := by
            rw [neg_mul, sub_neg_eq_add]
  apply mul_left_cancel₀ hab
  have h3 : (a - b) * ((a - b) * ((b - c) * ((a - c) *
      divDiff i (divDiff (i + 1) (divDiff i f))))) =
      (a - b) * ((b - c) * ((a - c) * (divDiff (i + 1) (divDiff i f) -
        s1 (divDiff (i + 1) (divDiff i f))))) := by
    have h : (a - b) * divDiff i (divDiff (i + 1) (divDiff i f)) =
        divDiff (i + 1) (divDiff i f) - s1 (divDiff (i + 1) (divDiff i f)) :=
      divDiff_mul_sub i (divDiff (i + 1) (divDiff i f))
    calc (a - b) * ((a - b) * ((b - c) * ((a - c) *
            divDiff i (divDiff (i + 1) (divDiff i f)))))
        = (a - b) * ((b - c) * ((a - c) *
            ((a - b) * divDiff i (divDiff (i + 1) (divDiff i f))))) := by
            apply congrArg ((a - b) * ·)
            rw [mul_left_comm (a - b) (b - c), mul_left_comm (a - b) (a - c)]
      _ = (a - b) * ((b - c) * ((a - c) * (divDiff (i + 1) (divDiff i f) -
            s1 (divDiff (i + 1) (divDiff i f))))) := by
            apply congrArg (fun t => (a - b) * ((b - c) * ((a - c) * t)))
            exact h
  rw [h3]
  have hsplit : (a - b) * ((b - c) * ((a - c) * (divDiff (i + 1) (divDiff i f) -
      s1 (divDiff (i + 1) (divDiff i f))))) =
      (a - b) * ((b - c) * ((a - c) * divDiff (i + 1) (divDiff i f))) +
      (-(a - b) * ((b - c) * ((a - c) * s1 (divDiff (i + 1) (divDiff i f))))) := by
    rw [mul_sub, mul_sub, mul_sub, neg_mul, sub_eq_add_neg]
  rw [hsplit, hstep2, hstep2_s1]
  have hcomb : (a - c) * (f - s1 f) + (b - c) * (s1 f - f) = (a - b) * (f - s1 f) := by
    have hsf : s1 f - f = -(f - s1 f) := by abel
    rw [hsf, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    congr 1
    abel
  calc (a - c) * (f - s1 f) - (a - b) * (s2 f - s2 (s1 f)) +
        ((b - c) * (s1 f - f) + (a - b) * (s1 (s2 f) - s1 (s2 (s1 f))))
      = ((a - c) * (f - s1 f) + (b - c) * (s1 f - f)) +
          ((a - b) * (s1 (s2 f) - s1 (s2 (s1 f))) - (a - b) * (s2 f - s2 (s1 f))) := by abel
    _ = (a - b) * (f - s1 f) +
          ((a - b) * (s1 (s2 f) - s1 (s2 (s1 f))) - (a - b) * (s2 f - s2 (s1 f))) := by rw [hcomb]
    _ = (a - b) * (f - s1 f - s2 f + s1 (s2 f) + s2 (s1 f) - s1 (s2 (s1 f))) := by
          rw [← mul_sub, ← mul_add]; congr 1; abel

private lemma divDiff_braid_rhs (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) *
      ((MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2)) *
        ((MvPolynomial.X i - MvPolynomial.X (i + 2)) *
          divDiff (i + 1) (divDiff i (divDiff (i + 1) f)))) =
      f - MvPolynomial.rename (adjTransp i) f - MvPolynomial.rename (adjTransp (i + 1)) f +
        MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp (i + 1)) f) +
        MvPolynomial.rename (adjTransp (i + 1)) (MvPolynomial.rename (adjTransp i) f) -
        MvPolynomial.rename (adjTransp (i + 1))
          (MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp (i + 1)) f)) := by
  set a : MvPolynomial ℕ ℤ := MvPolynomial.X i
  set b : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 1)
  set c : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 2)
  set s1 : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.rename (adjTransp i)
  set s2 : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.rename (adjTransp (i + 1))
  have hbc : b - c ≠ 0 := X_sub_X_ne_zero (by omega)
  have hs1a : s1 a = b := by simp [s1, a, b, adjTransp, Equiv.swap_apply_left]
  have hs1b : s1 b = a := by simp [s1, a, b, adjTransp, Equiv.swap_apply_right]
  have hs1c : s1 c = c := by
    have h1 : i + 2 ≠ i := by omega
    have h2 : i + 2 ≠ i + 1 := by omega
    simp [s1, c, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs2a : s2 a = a := by
    have h1 : i ≠ i + 1 := by omega
    have h2 : i ≠ i + 2 := by omega
    simp [s2, a, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs2b : s2 b = c := by simp [s2, b, c, adjTransp, Equiv.swap_apply_left]
  have hs2c : s2 c = b := by simp [s2, b, c, adjTransp, Equiv.swap_apply_right]
  have hstep2 : (a - b) * ((b - c) * ((a - c) * divDiff i (divDiff (i + 1) f))) =
      (a - c) * (f - s2 f) - (b - c) * (s1 f - s1 (s2 f)) := by
    have h1 : (a - b) * divDiff i (divDiff (i + 1) f) =
        divDiff (i + 1) f - s1 (divDiff (i + 1) f) := divDiff_mul_sub i (divDiff (i + 1) f)
    have h2 : (b - c) * divDiff (i + 1) f = f - s2 f := divDiff_mul_sub (i + 1) f
    have h3 : (a - c) * s1 (divDiff (i + 1) f) = s1 f - s1 (s2 f) := by
      have h := congrArg s1 h2
      rw [map_mul, map_sub, map_sub, hs1b, hs1c] at h
      exact h
    calc (a - b) * ((b - c) * ((a - c) * divDiff i (divDiff (i + 1) f)))
        = (b - c) * ((a - c) * ((a - b) * divDiff i (divDiff (i + 1) f))) := by
            rw [mul_left_comm (a - b) (b - c), mul_left_comm (a - b) (a - c)]
      _ = (b - c) * ((a - c) * (divDiff (i + 1) f - s1 (divDiff (i + 1) f))) := by rw [h1]
      _ = (a - c) * ((b - c) * divDiff (i + 1) f) - (b - c) * ((a - c) * s1 (divDiff (i + 1) f)) := by
            rw [mul_sub, mul_sub]; congr 1; rw [mul_left_comm]
      _ = (a - c) * (f - s2 f) - (b - c) * (s1 f - s1 (s2 f)) := by rw [h2, h3]
  have hstep2_s2 : -(b - c) * ((a - b) * ((a - c) * s2 (divDiff i (divDiff (i + 1) f)))) =
      (a - b) * (s2 f - f) + (b - c) * (s2 (s1 f) - s2 (s1 (s2 f))) := by
    have h := congrArg s2 hstep2
    simp only [map_mul, map_sub, hs2a, hs2b, hs2c] at h
    have hinvol : s2 (s2 f) = f := rename_adjTransp_invol (i + 1) f
    rw [hinvol] at h
    have hneg : c - b = -(b - c) := by abel
    rw [hneg] at h
    calc -(b - c) * ((a - b) * ((a - c) * s2 (divDiff i (divDiff (i + 1) f))))
        = (a - c) * (-(b - c) * ((a - b) * s2 (divDiff i (divDiff (i + 1) f)))) := by
            rw [mul_left_comm (a - b) (a - c), mul_left_comm (-(b - c)) (a - c)]
      _ = (a - b) * (s2 f - f) - -(b - c) * (s2 (s1 f) - s2 (s1 (s2 f))) := h
      _ = (a - b) * (s2 f - f) + (b - c) * (s2 (s1 f) - s2 (s1 (s2 f))) := by
            rw [neg_mul, sub_neg_eq_add]
  apply mul_left_cancel₀ hbc
  have h3 : (b - c) * ((a - b) * ((b - c) * ((a - c) *
      divDiff (i + 1) (divDiff i (divDiff (i + 1) f))))) =
      (a - b) * ((b - c) * ((a - c) * (divDiff i (divDiff (i + 1) f) -
        s2 (divDiff i (divDiff (i + 1) f))))) := by
    have h : (b - c) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f)) =
        divDiff i (divDiff (i + 1) f) - s2 (divDiff i (divDiff (i + 1) f)) :=
      divDiff_mul_sub (i + 1) (divDiff i (divDiff (i + 1) f))
    calc (b - c) * ((a - b) * ((b - c) * ((a - c) *
            divDiff (i + 1) (divDiff i (divDiff (i + 1) f)))))
        = (a - b) * ((b - c) * ((a - c) *
            ((b - c) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f))))) := by
            rw [mul_left_comm (b - c) (a - b)]
            apply congrArg (fun t => (a - b) * ((b - c) * t))
            exact mul_left_comm (b - c) (a - c) _
      _ = (a - b) * ((b - c) * ((a - c) * (divDiff i (divDiff (i + 1) f) -
            s2 (divDiff i (divDiff (i + 1) f))))) := by
            apply congrArg (fun t => (a - b) * ((b - c) * ((a - c) * t)))
            exact h
  rw [h3]
  have hsplit : (a - b) * ((b - c) * ((a - c) * (divDiff i (divDiff (i + 1) f) -
      s2 (divDiff i (divDiff (i + 1) f))))) =
      (a - b) * ((b - c) * ((a - c) * divDiff i (divDiff (i + 1) f))) +
      (-(b - c) * ((a - b) * ((a - c) * s2 (divDiff i (divDiff (i + 1) f))))) := by
    rw [mul_sub, mul_sub, mul_sub, sub_eq_add_neg, neg_mul]
    rw [mul_left_comm (a - b) (b - c) ((a - c) * s2 (divDiff i (divDiff (i + 1) f)))]
  rw [hsplit, hstep2, hstep2_s2]
  have hcomb : (a - c) * (f - s2 f) + (a - b) * (s2 f - f) = (b - c) * (f - s2 f) := by
    have hsf : s2 f - f = -(f - s2 f) := by abel
    rw [hsf, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    congr 1
    abel
  calc (a - c) * (f - s2 f) - (b - c) * (s1 f - s1 (s2 f)) +
        ((a - b) * (s2 f - f) + (b - c) * (s2 (s1 f) - s2 (s1 (s2 f))))
      = ((a - c) * (f - s2 f) + (a - b) * (s2 f - f)) +
          ((b - c) * (s2 (s1 f) - s2 (s1 (s2 f))) - (b - c) * (s1 f - s1 (s2 f))) := by abel
    _ = (b - c) * (f - s2 f) +
          ((b - c) * (s2 (s1 f) - s2 (s1 (s2 f))) - (b - c) * (s1 f - s1 (s2 f))) := by rw [hcomb]
    _ = (b - c) * (f - s1 f - s2 f + s1 (s2 f) + s2 (s1 f) - s2 (s1 (s2 f))) := by
          rw [← mul_sub, ← mul_add]; congr 1; abel

private lemma divDiff_braid (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    divDiff i (divDiff (i + 1) (divDiff i f)) =
      divDiff (i + 1) (divDiff i (divDiff (i + 1) f)) := by
  have hab : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  have hbc : (MvPolynomial.X (i + 1) - MvPolynomial.X (i + 2) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  have hac : (MvPolynomial.X i - MvPolynomial.X (i + 2) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero (by omega)
  apply mul_left_cancel₀ hac
  apply mul_left_cancel₀ hbc
  apply mul_left_cancel₀ hab
  rw [divDiff_braid_lhs, divDiff_braid_rhs]
  have hren :
      MvPolynomial.rename (adjTransp i)
        (MvPolynomial.rename (adjTransp (i + 1)) (MvPolynomial.rename (adjTransp i) f)) =
      MvPolynomial.rename (adjTransp (i + 1))
        (MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp (i + 1)) f)) := by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    apply congrArg (fun g => MvPolynomial.rename g f)
    funext x
    change (adjTransp i * adjTransp (i + 1) * adjTransp i) x =
      (adjTransp (i + 1) * adjTransp i * adjTransp (i + 1)) x
    rw [adjTransp_braid]
  rw [hren]

private lemma divDiff_X_of_ne {i k : ℕ} (hk1 : k ≠ i) (hk2 : k ≠ i + 1) :
    divDiff i (MvPolynomial.X k) = 0 := by
  apply divDiff_eq_of_mul
  simp [adjTransp, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

private lemma divDiff_monomial_step (i : ℕ) (m : ℕ →₀ ℕ) (hm : m i = m (i + 1) + 1) :
    divDiff i (MvPolynomial.monomial m (1 : ℤ)) =
      MvPolynomial.monomial (Finsupp.update m i (m (i + 1))) (1 : ℤ) := by
  apply divDiff_eq_of_mul
  rw [rename_adjTransp_monomial]
  have hupd : Finsupp.update m i (m (i + 1)) =
      Finsupp.update (Finsupp.update m i (m (i + 1))) (i + 1) (m (i + 1)) := by
    ext k
    by_cases hk : k = i + 1
    · subst hk; simp
    · simp [hk]
  conv_lhs => rw [hupd]
  rw [sub_mul, X_mul_monomial_update_left, X_mul_monomial_update_right]
  have hself : Finsupp.update (Finsupp.update m i (m (i + 1) + 1)) (i + 1) (m (i + 1)) = m := by
    rw [← hm]; exact monomial_update_self i m
  rw [hself]
  congr 2
  rw [hm]

/-! ### Section 2: Permutations, `FixesGe`, `invCount`, and `w0` -/

private lemma fixesGe_one (n : ℕ) : FixesGe n 1 := by
  intro k _; rfl

private lemma fixesGe_mul {n : ℕ} {u v : Equiv.Perm ℕ} (hu : FixesGe n u) (hv : FixesGe n v) :
    FixesGe n (u * v) := by
  intro k hk
  simp [Equiv.Perm.mul_apply, hv k hk, hu k hk]

private lemma fixesGe_mono {m n : ℕ} {w : Equiv.Perm ℕ} (hmn : m ≤ n) (hw : FixesGe m w) :
    FixesGe n w := by
  intro k hk
  exact hw k (le_trans hmn hk)

private lemma fixesGe_adjTransp {n i : ℕ} (hi : i + 1 < n) : FixesGe n (adjTransp i) := by
  intro k hk
  have h1 : k ≠ i := by omega
  have h2 : k ≠ i + 1 := by omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma fixesGe_swap {n a b : ℕ} (ha : a < n) (hb : b < n) :
    FixesGe n (Equiv.swap a b) := by
  intro k hk
  have h1 : k ≠ a := by omega
  have h2 : k ≠ b := by omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma fixesGe_lt {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w) {k : ℕ} (hk : k < n) :
    w k < n := by
  by_contra h
  have hge : n ≤ w k := Nat.le_of_not_lt h
  have heq : w (w k) = w k := hw (w k) hge
  have hk_eq : w k = k := w.injective heq
  omega

private lemma fixesGe_symm {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w) :
    FixesGe n w.symm := by
  intro k hk
  have h := congrArg w.symm (hw k hk)
  simpa using h.symm

private lemma invCount_eq_of_fixesGe {m n : ℕ} {w : Equiv.Perm ℕ}
    (hw : FixesGe m w) (hmn : m ≤ n) :
    invCount n w = invCount m w := by
  unfold invCount
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨ha, hb⟩, hab, hwba⟩
    refine ⟨⟨?_, ?_⟩, hab, hwba⟩
    · by_contra hna
      have hge : m ≤ a := Nat.le_of_not_lt hna
      have hgb : m ≤ b := le_trans hge (Nat.le_of_lt hab)
      rw [hw a hge, hw b hgb] at hwba
      omega
    · by_contra hnb
      have hgb : m ≤ b := Nat.le_of_not_lt hnb
      rw [hw b hgb] at hwba
      by_cases ha' : a < m
      · have hwa : w a < m := fixesGe_lt hw ha'
        omega
      · have hga : m ≤ a := Nat.le_of_not_lt ha'
        rw [hw a hga] at hwba
        omega
  · rintro ⟨⟨ha, hb⟩, hab, hwba⟩
    exact ⟨⟨lt_of_lt_of_le ha hmn, lt_of_lt_of_le hb hmn⟩, hab, hwba⟩

private lemma card_lt_pairs (n : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2)).card =
      n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1 < p.2)) =
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 < p.2)) ∪
          ((Finset.range k).image (fun a => (a, k))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbk : b < k
        · exact Or.inl ⟨⟨lt_trans hab hbk, hbk⟩, hab⟩
        · have hbe : b = k := by omega
          exact Or.inr ⟨a, by omega, rfl, hbe.symm⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨x, hx, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, hx⟩
    have hdisj : Disjoint
        ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 < p.2))
        ((Finset.range k).image (fun a => (a, k))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨x, _, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih]
    have hinj : Function.Injective (fun a : ℕ => (a, k)) := fun _ _ h => (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ m =>
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        calc (m + 1 + 1) * (m + 1)
            = (m + 1) * (m + 1) + 1 * (m + 1) := Nat.add_mul (m + 1) 1 (m + 1)
          _ = (m + 1) * m + (m + 1) * 1 + 1 * (m + 1) := by rw [Nat.mul_add]
          _ = (m + 1) * m + 2 * (m + 1) := by omega
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1, hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma invCount_le_max (n : ℕ) (w : Equiv.Perm ℕ) :
    invCount n w ≤ n * (n - 1) / 2 := by
  rw [← card_lt_pairs n]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

private lemma invCount_mul_adjTransp_of_lt {n i : ℕ} {w : Equiv.Perm ℕ}
    (hi : i + 1 < n) (hlt : w i < w (i + 1)) :
    invCount n (w * adjTransp i) = invCount n w + 1 := by
  let S := (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ w p.2 < w p.1)
  let T := (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ (w * adjTransp i) p.2 < (w * adjTransp i) p.1)
  change T.card = S.card + 1
  have hmem : (i, i + 1) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr hi⟩, by omega, by simp [Equiv.Perm.mul_apply, adjTransp, hlt]⟩
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij (fun p _ => (adjTransp i p.1, adjTransp i p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨hne, ⟨ha, hb⟩, hab, hlt'⟩
    have hs : ∀ x < n, adjTransp i x < n := fun x hx => fixesGe_lt (fixesGe_adjTransp hi) hx
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hs a ha, hs b hb⟩, ?_, ?_⟩
    · simp only [adjTransp]
      by_cases ha0 : a = i
      · subst a
        have hb1 : b ≠ i + 1 := fun h => hne (Prod.ext rfl h)
        have hb0 : b ≠ i := by omega
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
        omega
      · by_cases ha1 : a = i + 1
        · subst ha1
          have hb0 : b ≠ i := by omega
          have hb1 : b ≠ i + 1 := by omega
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
          by_cases hb0 : b = i
          · subst hb0; rw [Equiv.swap_apply_left]; omega
          · by_cases hb1 : b = i + 1
            · subst hb1; rw [Equiv.swap_apply_right]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hab
    · simpa [Equiv.Perm.mul_apply] using hlt'
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    ext
    · exact (adjTransp i).injective h.1
    · exact (adjTransp i).injective h.2
  · intro ⟨a, b⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨ha, hb⟩, hab, hlt'⟩
    have hne_pair : ¬(a = i ∧ b = i + 1) := by
      rintro ⟨rfl, rfl⟩; omega
    have hs : ∀ x < n, adjTransp i x < n := fun x hx => fixesGe_lt (fixesGe_adjTransp hi) hx
    refine ⟨(adjTransp i a, adjTransp i b), ?_, ?_⟩
    · simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ⟨hs a ha, hs b hb⟩, ?_, ?_⟩
      · intro hpair
        have h1 : adjTransp i a = i := (Prod.mk.inj hpair).1
        have h2 : adjTransp i b = i + 1 := (Prod.mk.inj hpair).2
        have h1' : a = i + 1 := by
          have := congrArg (adjTransp i) h1
          simpa [adjTransp] using this
        have h2' : b = i := by
          have := congrArg (adjTransp i) h2
          simpa [adjTransp] using this
        omega
      · simp only [adjTransp]
        by_cases ha0 : a = i
        · subst a
          have hb1 : b ≠ i + 1 := fun h => hne_pair ⟨rfl, h⟩
          have hb0 : b ≠ i := by omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
          omega
        · by_cases ha1 : a = i + 1
          · subst ha1
            have hb0 : b ≠ i := by omega
            have hb1 : b ≠ i + 1 := by omega
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
            by_cases hb0 : b = i
            · subst hb0; rw [Equiv.swap_apply_left]; omega
            · by_cases hb1 : b = i + 1
              · subst hb1; rw [Equiv.swap_apply_right]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hab
      · simp only [Equiv.Perm.mul_apply]
        have hinv : ∀ x, adjTransp i (adjTransp i x) = x := fun x => by
          change (adjTransp i * adjTransp i) x = x
          rw [adjTransp_self]; rfl
        rw [hinv, hinv]
        exact hlt'
    · ext
      · change (adjTransp i * adjTransp i) a = a; rw [adjTransp_self]; rfl
      · change (adjTransp i * adjTransp i) b = b; rw [adjTransp_self]; rfl

private lemma invCount_mul_adjTransp_of_gt {n i : ℕ} {w : Equiv.Perm ℕ}
    (hi : i + 1 < n) (hgt : w (i + 1) < w i) :
    invCount n (w * adjTransp i) + 1 = invCount n w := by
  have hlt : (w * adjTransp i) i < (w * adjTransp i) (i + 1) := by
    simp [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right, hgt]
  have h := invCount_mul_adjTransp_of_lt hi hlt
  rw [mul_assoc, adjTransp_self, mul_one] at h
  exact h.symm

private def w0 (n : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < n then n - 1 - k else k
  invFun k := if k < n then n - 1 - k else k
  left_inv k := by
    by_cases hk : k < n
    · have h1 : n - 1 - k < n := by omega
      simp [hk, h1]; omega
    · simp [hk]
  right_inv k := by
    by_cases hk : k < n
    · have h1 : n - 1 - k < n := by omega
      simp [hk, h1]; omega
    · simp [hk]

private lemma fixesGe_w0 (n : ℕ) : FixesGe n (w0 n) := by
  intro k hk
  simp [w0, Nat.not_lt.mpr hk]

private lemma invCount_w0 (n : ℕ) : invCount n (w0 n) = n * (n - 1) / 2 := by
  rw [← card_lt_pairs n]
  unfold invCount
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨h, hab, _⟩; exact ⟨h, hab⟩
  · rintro ⟨⟨ha, hb⟩, hab⟩
    refine ⟨⟨ha, hb⟩, hab, ?_⟩
    simp only [w0, Equiv.coe_fn_mk, if_pos ha, if_pos hb]
    omega

private lemma eq_w0_of_no_ascent {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w)
    (hno : ∀ i, i + 1 < n → ¬(w i < w (i + 1))) : w = w0 n := by
  have hdec : ∀ a b, a < b → b < n → w b < w a := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero =>
      have hne : w a ≠ w (a + 1) := fun h => by
        have := w.injective h; omega
      have hna := hno a (by omega)
      simp only [add_zero] at *; omega
    | succ d ih =>
      have hstep : w (a + d + 1 + 1) < w (a + d + 1) := by
        have hne : w (a + d + 1) ≠ w (a + d + 1 + 1) := fun h => by
          have := w.injective h; omega
        have hna := hno (a + d + 1) (by omega)
        omega
      have hprev : w (a + d + 1) < w a := ih (by omega) (by omega)
      have heq : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
      rw [heq]; omega
  have hval : ∀ k < n, w k = n - 1 - k := by
    have hge : ∀ k < n, n - 1 - k ≤ w k := by
      intro k hk
      obtain ⟨d, hd⟩ : ∃ d, k + d = n - 1 := ⟨n - 1 - k, by omega⟩
      induction d generalizing k with
      | zero => omega
      | succ d ih =>
        have hlt : w (k + 1) < w k := hdec k (k + 1) (by omega) (by omega)
        have hih := ih (k + 1) (by omega) (by omega)
        omega
    have hle : ∀ k < n, w k ≤ n - 1 - k := by
      intro k hk
      induction k with
      | zero =>
        have := fixesGe_lt hw hk
        omega
      | succ m ih =>
        have hlt : w (m + 1) < w m := hdec m (m + 1) (by omega) hk
        have hih := ih (by omega)
        omega
    intro k hk
    exact le_antisymm (hle k hk) (hge k hk)
  ext k
  by_cases hk : k < n
  · simp [w0, hk, hval k hk]
  · simp [w0, hk, hw k (Nat.le_of_not_lt hk)]

/-! ### Section 3: Schubert polynomial recurrence, stability, and identity normalization -/

private lemma find?_eq_none_of_no_ascent {n : ℕ} {w : Equiv.Perm ℕ}
    (hno : ∀ i, i + 1 < n → ¬(w i < w (i + 1))) :
    (List.range (n - 1)).find? (fun i => decide (w i < w (i + 1))) = none := by
  rw [List.find?_eq_none]
  intro i hi
  rw [List.mem_range] at hi
  simp [hno i (by omega)]

private lemma schubertPolyAux_w0 (n fuel : ℕ) :
    schubertPolyAux n fuel (w0 n) = topMonomial n := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold schubertPolyAux
    have hno : ∀ i, i + 1 < n → ¬((w0 n) i < (w0 n) (i + 1)) := by
      intro i hi
      simp [w0, hi, Nat.lt_of_succ_lt hi]
      omega
    rw [find?_eq_none_of_no_ascent hno]

private lemma schubertPolyAux_fuel_indep {n : ℕ} :
    ∀ d fuel1 fuel2 (w : Equiv.Perm ℕ),
      FixesGe n w →
      n * (n - 1) / 2 - invCount n w = d →
      d ≤ fuel1 →
      d ≤ fuel2 →
      schubertPolyAux n fuel1 w = schubertPolyAux n fuel2 w := by
  intro d
  induction d with
  | zero =>
    intro fuel1 fuel2 w hw hd _ _
    have hmax : invCount n w = n * (n - 1) / 2 := by
      have hle := invCount_le_max n w
      omega
    have hno : ∀ i, i + 1 < n → ¬(w i < w (i + 1)) := by
      intro i hi hlt
      have hinc := invCount_mul_adjTransp_of_lt hi hlt
      have hle := invCount_le_max n (w * adjTransp i)
      omega
    have hw0 : w = w0 n := eq_w0_of_no_ascent hw hno
    subst hw0
    rw [schubertPolyAux_w0, schubertPolyAux_w0]
  | succ d ih =>
    intro fuel1 fuel2 w hw hd hf1 hf2
    obtain ⟨f1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel1 ≠ 0)
    obtain ⟨f2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel2 ≠ 0)
    unfold schubertPolyAux
    cases hfind : (List.range (n - 1)).find? (fun i => decide (w i < w (i + 1))) with
    | none => rfl
    | some i =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hsat := List.find?_some hfind
      rw [List.mem_range] at hmem
      simp only [decide_eq_true_eq] at hsat
      have hi : i + 1 < n := by omega
      have hinc := invCount_mul_adjTransp_of_lt hi hsat
      have hw' : FixesGe n (w * adjTransp i) := fixesGe_mul hw (fixesGe_adjTransp hi)
      have hle := invCount_le_max n (w * adjTransp i)
      have hd' : n * (n - 1) / 2 - invCount n (w * adjTransp i) = d := by omega
      exact congrArg (divDiff i) (ih f1 f2 (w * adjTransp i) hw' hd' (by omega) (by omega))

private lemma schubertPoly_w0 (n : ℕ) : schubertPoly n (w0 n) = topMonomial n := by
  unfold schubertPoly
  exact schubertPolyAux_w0 n _

private lemma schubertPoly_eq_divDiff_of_lt {n : ℕ} :
    ∀ d (w : Equiv.Perm ℕ),
      FixesGe n w →
      n * (n - 1) / 2 - invCount n w = d →
      ∀ i, i + 1 < n → w i < w (i + 1) →
        schubertPoly n w = divDiff i (schubertPoly n (w * adjTransp i)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro w hw hd i hi hlt
    have hinc_i := invCount_mul_adjTransp_of_lt hi hlt
    have hle_i := invCount_le_max n (w * adjTransp i)
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hfind_ne : (List.range (n - 1)).find? (fun k => decide (w k < w (k + 1))) ≠ none := by
      rw [ne_eq, List.find?_eq_none]
      push Not
      exact ⟨i, List.mem_range.mpr (by omega), by simp [hlt]⟩
    cases hfind : (List.range (n - 1)).find? (fun k => decide (w k < w (k + 1))) with
    | none => exact absurd hfind hfind_ne
    | some j =>
      have hmem_j := List.mem_of_find?_eq_some hfind
      have hsat_j := List.find?_some hfind
      rw [List.mem_range] at hmem_j
      simp only [decide_eq_true_eq] at hsat_j
      have hj : j + 1 < n := by omega
      have hinc_j := invCount_mul_adjTransp_of_lt hj hsat_j
      have hwj : FixesGe n (w * adjTransp j) := fixesGe_mul hw (fixesGe_adjTransp hj)
      have hwi : FixesGe n (w * adjTransp i) := fixesGe_mul hw (fixesGe_adjTransp hi)
      have hle_j := invCount_le_max n (w * adjTransp j)
      have hd_j : n * (n - 1) / 2 - invCount n (w * adjTransp j) = d' := by omega
      have hd_i : n * (n - 1) / 2 - invCount n (w * adjTransp i) = d' := by omega
      have hdef_w : schubertPoly n w = divDiff j (schubertPoly n (w * adjTransp j)) := by
        unfold schubertPoly
        rw [hd]
        simp only [schubertPolyAux, hfind]
        congr 1
        exact schubertPolyAux_fuel_indep d' d' _ (w * adjTransp j) hwj hd_j le_rfl (by omega)
      by_cases hji : j = i
      · subst hji; exact hdef_w
      · have hj_lt_i : j < i := by
          by_contra hnot
          have hij : i < j := by omega
          have hbef := List.find?_eq_some_iff_append.mp hfind
          rcases hbef with ⟨_, l1, l2, hrange, hnotbefore⟩
          have hi_mem : i ∈ l1 := by
            have hmem_all : i ∈ l1 ++ j :: l2 := by
              rw [← hrange]; exact List.mem_range.mpr (by omega)
            rw [List.mem_append, List.mem_cons] at hmem_all
            rcases hmem_all with h | rfl | h
            · exact h
            · omega
            · exfalso
              have hnodup : (l1 ++ j :: l2).Pairwise (· < ·) := by
                rw [← hrange]; exact List.pairwise_lt_range
              have hj_lt := (List.pairwise_append.mp hnodup).2.1
              have := (List.pairwise_cons.mp hj_lt).1 i h
              omega
          have := hnotbefore i hi_mem
          simp [hlt] at this
        by_cases hfar : j + 2 ≤ i
        · have hlt_ji : (w * adjTransp j) i < (w * adjTransp j) (i + 1) := by
            have h1 : i ≠ j := by omega
            have h2 : i ≠ j + 1 := by omega
            have h3 : i + 1 ≠ j := by omega
            have h4 : i + 1 ≠ j + 1 := by omega
            simpa [Equiv.Perm.mul_apply, adjTransp,
              Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4] using hlt
          have hlt_ij : (w * adjTransp i) j < (w * adjTransp i) (j + 1) := by
            have h1 : j ≠ i := by omega
            have h2 : j ≠ i + 1 := by omega
            have h3 : j + 1 ≠ i := by omega
            have h4 : j + 1 ≠ i + 1 := by omega
            simpa [Equiv.Perm.mul_apply, adjTransp,
              Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4] using hsat_j
          have h1 := ih d' (by omega) (w * adjTransp j) hwj hd_j i hi hlt_ji
          have h2 := ih d' (by omega) (w * adjTransp i) hwi hd_i j hj hlt_ij
          rw [hdef_w, h1, h2, divDiff_comm hfar]
          congr 2
          rw [mul_assoc, adjTransp_comm hfar, ← mul_assoc]
        · have hij_eq : i = j + 1 := by omega
          subst hij_eq
          have hlt1 : (w * adjTransp j) (j + 1) < (w * adjTransp j) (j + 2) := by
            have h1 : j + 2 ≠ j := by omega
            have h2 : j + 2 ≠ j + 1 := by omega
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact lt_trans hsat_j hlt
          have hlt2 : (w * adjTransp j * adjTransp (j + 1)) j <
              (w * adjTransp j * adjTransp (j + 1)) (j + 1) := by
            have h1 : j ≠ j + 1 := by omega
            have h2 : j ≠ j + 2 := by omega
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_left]
            have h3 : j + 2 ≠ j := by omega
            have h4 : j + 2 ≠ j + 1 := by omega
            rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
            exact hlt
          have hlt3 : (w * adjTransp (j + 1)) j < (w * adjTransp (j + 1)) (j + 1) := by
            have h1 : j ≠ j + 1 := by omega
            have h2 : j ≠ j + 2 := by omega
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_left]
            exact lt_trans hsat_j hlt
          have hlt4 : (w * adjTransp (j + 1) * adjTransp j) (j + 1) <
              (w * adjTransp (j + 1) * adjTransp j) (j + 2) := by
            have h1 : j + 2 ≠ j := by omega
            have h2 : j + 2 ≠ j + 1 := by omega
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h1 h2]
            have h3 : j ≠ j + 1 := by omega
            have h4 : j ≠ j + 2 := by omega
            rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
            exact hsat_j
          have hwj1 : FixesGe n (w * adjTransp j * adjTransp (j + 1)) :=
            fixesGe_mul hwj (fixesGe_adjTransp hi)
          have hwi1 : FixesGe n (w * adjTransp (j + 1) * adjTransp j) :=
            fixesGe_mul hwi (fixesGe_adjTransp hj)
          have hinc_j1 := invCount_mul_adjTransp_of_lt hi hlt1
          have hinc_i1 := invCount_mul_adjTransp_of_lt hj hlt3
          have hle_j1 := invCount_le_max n (w * adjTransp j * adjTransp (j + 1))
          have hle_i1 := invCount_le_max n (w * adjTransp (j + 1) * adjTransp j)
          have hd_j1 : n * (n - 1) / 2 - invCount n (w * adjTransp j * adjTransp (j + 1)) =
              d' - 1 := by omega
          have hd_i1 : n * (n - 1) / 2 - invCount n (w * adjTransp (j + 1) * adjTransp j) =
              d' - 1 := by omega
          have ha1 := ih d' (by omega) (w * adjTransp j) hwj hd_j (j + 1) hi hlt1
          have ha2 := ih (d' - 1) (by omega) (w * adjTransp j * adjTransp (j + 1)) hwj1 hd_j1
            j hj hlt2
          have hb1 := ih d' (by omega) (w * adjTransp (j + 1)) hwi hd_i j hj hlt3
          have hb2 := ih (d' - 1) (by omega) (w * adjTransp (j + 1) * adjTransp j) hwi1 hd_i1
            (j + 1) hi hlt4
          rw [hdef_w, ha1, ha2, hb1, hb2, divDiff_braid]
          congr 3
          simp only [mul_assoc]
          rw [← mul_assoc (adjTransp j), adjTransp_braid, mul_assoc]

private lemma divDiff_schubertPoly {n i : ℕ} {w : Equiv.Perm ℕ}
    (hw : FixesGe n w) (hi : i + 1 < n) :
    divDiff i (schubertPoly n w) =
      if w (i + 1) < w i then schubertPoly n (w * adjTransp i) else 0 := by
  by_cases hgt : w (i + 1) < w i
  · rw [if_pos hgt]
    have hlt : (w * adjTransp i) i < (w * adjTransp i) (i + 1) := by
      simp [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right, hgt]
    have h := schubertPoly_eq_divDiff_of_lt _ (w * adjTransp i)
      (fixesGe_mul hw (fixesGe_adjTransp hi)) rfl i hi hlt
    rw [mul_assoc, adjTransp_self, mul_one] at h
    exact h.symm
  · rw [if_neg hgt]
    have hne : w i ≠ w (i + 1) := fun h => by
      have := w.injective h; omega
    have hlt : w i < w (i + 1) := by omega
    rw [schubertPoly_eq_divDiff_of_lt _ w hw rfl i hi hlt, divDiff_divDiff]

private lemma topMonomial_eq_monomial (n : ℕ) :
    topMonomial n =
      MvPolynomial.monomial
        (∑ k ∈ Finset.range n, Finsupp.single k (n - 1 - k)) (1 : ℤ) := by
  unfold topMonomial
  have h1 : ∀ k ∈ Finset.range n,
      (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (n - 1 - k) =
        MvPolynomial.monomial (Finsupp.single k (n - 1 - k)) (1 : ℤ) := by
    intro k _
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [Finset.prod_congr rfl h1]
  clear h1
  induction (Finset.range n) using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]

private lemma sum_single_range_apply (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range n, Finsupp.single j (f j)) k = if k < n then f k else 0 := by
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact Finsupp.single_eq_of_ne hjk.symm
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact Finsupp.single_eq_of_ne (by omega : k ≠ j)

private def w0Tail (n a : ℕ) : Equiv.Perm ℕ :=
  (List.range a).foldl (fun acc k => acc * adjTransp k) (w0 (n + 1))

private lemma w0Tail_apply (n a : ℕ) (ha : a ≤ n) (x : ℕ) :
    w0Tail n a x =
      if x < a then n - 1 - x
      else if x = a then n
      else if x ≤ n then n - x
      else x := by
  induction a generalizing x with
  | zero =>
    simp only [w0Tail, List.range_zero, List.foldl_nil, w0, Equiv.coe_fn_mk,
      Nat.not_lt_zero, ↓reduceIte]
    by_cases hx0 : x = 0
    · subst x; simp
    · rw [if_neg hx0]
      by_cases hxn : x ≤ n
      · have hlt : x < n + 1 := by omega
        simp [hxn, hlt]
      · have hlt : ¬(x < n + 1) := by omega
        simp [hxn, hlt]
  | succ k ih =>
    have hstep : w0Tail n (k + 1) = w0Tail n k * adjTransp k := by
      unfold w0Tail
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hxk : x = k
    · subst x
      simp only [adjTransp, Equiv.swap_apply_left]
      have h1 : ¬(k + 1 < k) := by omega
      have h3 : k + 1 ≤ n := by omega
      simp [h1, h3]
      omega
    · by_cases hxk1 : x = k + 1
      · subst hxk1
        simp only [adjTransp, Equiv.swap_apply_right]
        simp
      · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne hxk hxk1]
        by_cases hlt : x < k
        · have hlt' : x < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(x < k + 1) := by omega
          simp [hlt, hlt', hxk, hxk1]

private lemma fixesGe_w0Tail (n a : ℕ) (ha : a ≤ n) : FixesGe (n + 1) (w0Tail n a) := by
  intro k hk
  rw [w0Tail_apply n a ha k]
  have h1 : ¬(k < a) := by omega
  have h2 : k ≠ a := by omega
  have h3 : ¬(k ≤ n) := by omega
  simp [h1, h2, h3]

private lemma schubertPoly_w0Tail (n a : ℕ) (ha : a ≤ n) :
    schubertPoly (n + 1) (w0Tail n a) =
      MvPolynomial.monomial
        (∑ k ∈ Finset.range (n + 1),
          Finsupp.single k (if k < a then n - 1 - k else n - k)) (1 : ℤ) := by
  induction a with
  | zero =>
    have h0 : w0Tail n 0 = w0 (n + 1) := rfl
    rw [h0, schubertPoly_w0, topMonomial_eq_monomial]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    apply Finset.sum_congr rfl
    intro k _
    simp
  | succ k ih =>
    have hstep : w0Tail n (k + 1) = w0Tail n k * adjTransp k := by
      unfold w0Tail
      rw [List.range_succ, List.foldl_append]
      rfl
    have hgt : w0Tail n k (k + 1) < w0Tail n k k := by
      rw [w0Tail_apply n k (by omega) k, w0Tail_apply n k (by omega) (k + 1)]
      have h2 : ¬(k + 1 < k) := by omega
      have h4 : k + 1 ≤ n := by omega
      simp [h2, h4]
      omega
    have hdiv := divDiff_schubertPoly (fixesGe_w0Tail n k (by omega)) (by omega : k + 1 < n + 1)
    rw [if_pos hgt, ← hstep] at hdiv
    rw [← hdiv, ih (by omega)]
    set m : ℕ →₀ ℕ := ∑ j ∈ Finset.range (n + 1),
      Finsupp.single j (if j < k then n - 1 - j else n - j)
    have hm : m k = m (k + 1) + 1 := by
      simp only [m, sum_single_range_apply]
      have h1 : k < n + 1 := by omega
      have h2 : k + 1 < n + 1 := by omega
      have h4 : ¬(k + 1 < k) := by omega
      simp [h1, h2, h4]
      omega
    rw [divDiff_monomial_step k m hm]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    ext j
    simp only [m, Finsupp.update_apply, sum_single_range_apply]
    by_cases hjk : j = k
    · subst j
      have h1 : k < n + 1 := by omega
      have h2 : k + 1 < n + 1 := by omega
      have h3 : ¬(k + 1 < k) := by omega
      simp [h1, h2, h3]
      omega
    · simp only [hjk, ↓reduceIte]
      by_cases hjn : j < n + 1
      · simp only [hjn, ↓reduceIte]
        by_cases hjlt : j < k
        · have hjlt' : j < k + 1 := by omega
          simp [hjlt, hjlt']
        · have hjlt' : ¬(j < k + 1) := by omega
          simp [hjlt, hjlt']
      · simp [hjn]

private lemma w0Tail_eq_w0 (n : ℕ) : w0Tail n n = w0 n := by
  ext x
  rw [w0Tail_apply n n le_rfl x]
  by_cases hx : x < n
  · simp [w0, hx]
  · by_cases hxe : x = n
    · subst hxe; simp [w0]
    · have h1 : ¬(x ≤ n) := by omega
      simp [w0, hx, hxe, h1]

private lemma schubertPoly_stability_w0 (n : ℕ) :
    schubertPoly (n + 1) (w0 n) = topMonomial n := by
  rw [← w0Tail_eq_w0 n, schubertPoly_w0Tail n n le_rfl, topMonomial_eq_monomial]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext k
  simp only [sum_single_range_apply]
  by_cases hk : k < n
  · have hk1 : k < n + 1 := by omega
    simp [hk, hk1]
  · by_cases hke : k = n
    · subst hke; simp
    · have hk1 : ¬(k < n + 1) := by omega
      simp [hk, hk1]

private lemma schubertPoly_stability {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w) :
    schubertPoly (n + 1) w = schubertPoly n w := by
  suffices h : ∀ d (v : Equiv.Perm ℕ), FixesGe n v →
      n * (n - 1) / 2 - invCount n v = d → schubertPoly (n + 1) v = schubertPoly n v from
    h _ w hw rfl
  intro d
  induction d with
  | zero =>
    intro v hv hd
    have hmax : invCount n v = n * (n - 1) / 2 := by
      have hle := invCount_le_max n v; omega
    have hno : ∀ i, i + 1 < n → ¬(v i < v (i + 1)) := by
      intro i hi hlt
      have hinc := invCount_mul_adjTransp_of_lt hi hlt
      have hle := invCount_le_max n (v * adjTransp i)
      omega
    have hv0 : v = w0 n := eq_w0_of_no_ascent hv hno
    subst hv0
    rw [schubertPoly_stability_w0, schubertPoly_w0]
  | succ d ih =>
    intro v hv hd
    have hne : v ≠ w0 n := by
      intro h; subst h; rw [invCount_w0] at hd; omega
    have hex : ∃ i, i + 1 < n ∧ v i < v (i + 1) := by
      by_contra hall
      push Not at hall
      exact hne (eq_w0_of_no_ascent hv (fun i hi hlt => Nat.not_le_of_lt hlt (hall i hi)))
    rcases hex with ⟨i, hi, hlt⟩
    have hv' : FixesGe n (v * adjTransp i) := fixesGe_mul hv (fixesGe_adjTransp hi)
    have hinc := invCount_mul_adjTransp_of_lt hi hlt
    have hle := invCount_le_max n (v * adjTransp i)
    have hd' : n * (n - 1) / 2 - invCount n (v * adjTransp i) = d := by omega
    rw [schubertPoly_eq_divDiff_of_lt _ v (fixesGe_mono (Nat.le_succ n) hv) rfl i
        (by omega : i + 1 < n + 1) hlt,
      schubertPoly_eq_divDiff_of_lt _ v hv rfl i hi hlt,
      ih (v * adjTransp i) hv' hd']

private lemma schubertPoly_stability_le {m n : ℕ} {w : Equiv.Perm ℕ}
    (hw : FixesGe m w) (hmn : m ≤ n) :
    schubertPoly n w = schubertPoly m w := by
  induction hmn with
  | refl => rfl
  | step hle ih =>
    rw [schubertPoly_stability (fixesGe_mono hle hw), ih]

private lemma schubertPoly_one (n : ℕ) : schubertPoly n 1 = 1 := by
  rw [schubertPoly_stability_le (fixesGe_one 0) (Nat.zero_le n)]
  unfold schubertPoly schubertPolyAux topMonomial
  simp

/-! ### Section 4: Every Coxeter element of S_n has exact length n - 1 -/

private def prodAdj (l : List ℕ) : Equiv.Perm ℕ :=
  l.foldl (fun acc k => acc * adjTransp k) 1

private lemma prodAdj_append (l1 l2 : List ℕ) :
    prodAdj (l1 ++ l2) = prodAdj l1 * prodAdj l2 := by
  have hgen : ∀ (init : Equiv.Perm ℕ) (l : List ℕ),
      l.foldl (fun acc k => acc * adjTransp k) init = init * prodAdj l := by
    intro init l
    induction l generalizing init with
    | nil => simp [prodAdj]
    | cons a t ih =>
      simp only [List.foldl_cons, prodAdj] at ih ⊢
      rw [ih, ih (1 * adjTransp a), one_mul, mul_assoc]
  unfold prodAdj
  rw [List.foldl_append, hgen]
  rfl

private lemma fixesGe_prodAdj {n : ℕ} {l : List ℕ} (hl : ∀ x ∈ l, x + 1 < n) :
    FixesGe n (prodAdj l) := by
  induction l using List.reverseRecOn with
  | nil => exact fixesGe_one n
  | append_singleton l a ih =>
    rw [prodAdj_append]
    apply fixesGe_mul
    · exact ih (fun x hx => hl x (List.mem_append_left _ hx))
    · have ha : a + 1 < n := hl a (List.mem_append_right _ (List.mem_singleton_self a))
      simpa [prodAdj] using fixesGe_adjTransp ha

private lemma invCount_mul_adj_last_of_fixesGe_right {m : ℕ} {A B : Equiv.Perm ℕ}
    (hA : FixesGe (m + 1) A) (hB : FixesGe m B) :
    invCount (m + 2) (A * adjTransp m * B) = invCount (m + 1) (A * B) + 1 := by
  set c := A * adjTransp m * B
  have hc_lt : ∀ k < m, c k = (A * B) k := by
    intro k hk
    have hBk : B k < m := fixesGe_lt hB hk
    have h1 : B k ≠ m := by omega
    have h2 : B k ≠ m + 1 := by omega
    simp [c, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hc_m : c m = m + 1 := by
    simp [c, Equiv.Perm.mul_apply, hB m le_rfl, adjTransp, Equiv.swap_apply_left,
      hA (m + 1) le_rfl]
  have hc_m1 : c (m + 1) = (A * B) m := by
    simp [c, Equiv.Perm.mul_apply, hB (m + 1) (by omega), hB m le_rfl, adjTransp,
      Equiv.swap_apply_right]
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => p.1 < p.2 ∧ (A * B) p.2 < (A * B) p.1)
  let T := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
    (fun p => p.1 < p.2 ∧ c p.2 < c p.1)
  change T.card = S.card + 1
  have hmem : (m, m + 1) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hABm : (A * B) m < m + 1 := fixesGe_lt (fixesGe_mul hA (fixesGe_mono (by omega) hB)) (by omega)
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    rw [hc_m, hc_m1]; exact hABm
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij
    (fun p _ => (p.1, if p.2 = m + 1 then m else p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨hne, ⟨ha, hb⟩, hab, hlt⟩
    have hbm : b ≠ m := by
      intro h; subst b
      rw [hc_m] at hlt
      have hca : c a < m + 1 := by
        rw [hc_lt a (by omega)]
        exact fixesGe_lt (fixesGe_mul hA (fixesGe_mono (by omega) hB)) (by omega)
      omega
    have ham : a < m := by
      by_contra h
      have hae : a = m := by omega
      have hbe : b = m + 1 := by omega
      exact hne (Prod.ext hae hbe)
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    by_cases hbm1 : b = m + 1
    · subst hbm1
      rw [if_pos rfl]
      refine ⟨⟨by omega, by omega⟩, ham, ?_⟩
      rwa [hc_lt a ham, hc_m1] at hlt
    · rw [if_neg hbm1]
      have hblt : b < m := by omega
      refine ⟨⟨by omega, by omega⟩, hab, ?_⟩
      rwa [hc_lt a ham, hc_lt b hblt] at hlt
  · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 h
    simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    simp only [Prod.mk.injEq] at h
    have hbm1 : b1 ≠ m := by
      intro heq; subst b1; rw [hc_m] at hp1
      have hca : c a1 < m + 1 := by
        rw [hc_lt a1 (by omega)]
        exact fixesGe_lt (fixesGe_mul hA (fixesGe_mono (by omega) hB)) (by omega)
      omega
    have hbm2 : b2 ≠ m := by
      intro heq; subst b2; rw [hc_m] at hp2
      have hca : c a2 < m + 1 := by
        rw [hc_lt a2 (by omega)]
        exact fixesGe_lt (fixesGe_mul hA (fixesGe_mono (by omega) hB)) (by omega)
      omega
    ext
    · exact h.1
    · by_cases h1 : b1 = m + 1 <;> by_cases h2 : b2 = m + 1
      · omega
      · rw [if_pos h1, if_neg h2] at h; exact absurd h.2.symm hbm2
      · rw [if_neg h1, if_pos h2] at h; exact absurd h.2 hbm1
      · rw [if_neg h1, if_neg h2] at h; exact h.2
  · intro ⟨a, b⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨ha, hb⟩, hab, hlt⟩
    refine ⟨(a, if b = m then m + 1 else b), ?_, ?_⟩
    · simp only [Finset.mem_erase, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      by_cases hbm : b = m
      · subst b
        rw [if_pos rfl]
        refine ⟨fun h => by have := (Prod.mk.inj h).1; omega, ⟨by omega, by omega⟩, by omega, ?_⟩
        rw [hc_lt a hab, hc_m1]; exact hlt
      · rw [if_neg hbm]
        have hblt : b < m := by omega
        refine ⟨fun h => by have := (Prod.mk.inj h).2; omega, ⟨by omega, by omega⟩, hab, ?_⟩
        rw [hc_lt a (by omega), hc_lt b hblt]; exact hlt
    · ext
      · rfl
      · by_cases hbm : b = m
        · subst b; simp
        · have hne : b ≠ m + 1 := by omega
          simp [hbm, hne]

private lemma invCount_mul_adj_last_of_fixesGe_left {m : ℕ} {A B : Equiv.Perm ℕ}
    (hA : FixesGe m A) (hB : FixesGe (m + 1) B) :
    invCount (m + 2) (A * adjTransp m * B) = invCount (m + 1) (A * B) + 1 := by
  set c := A * adjTransp m * B
  set p := B.symm m
  have hp_lt : p < m + 1 := fixesGe_lt (fixesGe_symm hB) (by omega)
  have hc_p : c p = m + 1 := by
    simp [c, p, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
      hA (m + 1) (by omega)]
  have hc_m1 : c (m + 1) = m := by
    simp [c, Equiv.Perm.mul_apply, hB (m + 1) le_rfl, adjTransp, Equiv.swap_apply_right,
      hA m le_rfl]
  have hc_ne : ∀ k < m + 1, k ≠ p → c k = (A * B) k ∧ (A * B) k < m := by
    intro k hk hkp
    have hBk_ne : B k ≠ m := by
      intro h; apply hkp; have := congrArg B.symm h; simpa [p] using this
    have hBk_lt : B k < m := by
      have := fixesGe_lt hB hk; omega
    have h1 : B k ≠ m + 1 := by omega
    refine ⟨?_, ?_⟩
    · simp [c, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne hBk_ne h1]
    · simp only [Equiv.Perm.mul_apply]
      exact fixesGe_lt hA hBk_lt
  have hAB_p : (A * B) p = m := by
    simp [p, Equiv.Perm.mul_apply, hA m le_rfl]
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun q => q.1 < q.2 ∧ (A * B) q.2 < (A * B) q.1)
  let T := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
    (fun q => q.1 < q.2 ∧ c q.2 < c q.1)
  change T.card = S.card + 1
  have hmem : (p, m + 1) ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    rw [hc_p, hc_m1]; omega
  rw [← Finset.card_erase_add_one hmem]
  apply congrArg (· + 1)
  apply congrArg Finset.card
  ext ⟨a, b⟩
  simp only [Finset.mem_erase, T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hne, ⟨ha, hb⟩, hab, hlt⟩
    have hblt : b < m + 1 := by
      by_contra h
      have hbe : b = m + 1 := by omega
      subst hbe
      have hap : a ≠ p := fun h => hne (Prod.ext h rfl)
      have ha_lt : a < m + 1 := by omega
      have ⟨hca, hABa⟩ := hc_ne a ha_lt hap
      rw [hca, hc_m1] at hlt
      omega
    refine ⟨⟨by omega, hblt⟩, hab, ?_⟩
    by_cases hap : a = p
    · subst hap
      have hbp : b ≠ p := by omega
      rw [hAB_p]
      exact (hc_ne b hblt hbp).2
    · by_cases hbp : b = p
      · subst hbp
        rw [hc_p, (hc_ne a (by omega) hap).1] at hlt
        have := (hc_ne a (by omega) hap).2
        omega
      · rw [(hc_ne a (by omega) hap).1, (hc_ne b hblt hbp).1] at hlt
        exact hlt
  · rintro ⟨⟨ha, hb⟩, hab, hlt⟩
    refine ⟨fun h => by have := (Prod.mk.inj h).2; omega, ⟨by omega, by omega⟩, hab, ?_⟩
    by_cases hap : a = p
    · subst hap
      have hbp : b ≠ p := by omega
      rw [hc_p, (hc_ne b hb hbp).1]
      have := (hc_ne b hb hbp).2
      omega
    · by_cases hbp : b = p
      · subst hbp
        rw [hAB_p] at hlt
        have := (hc_ne a ha hap).2
        omega
      · rw [(hc_ne a ha hap).1, (hc_ne b hb hbp).1]
        exact hlt

private lemma invCount_prodAdj_nodup :
    ∀ m (l : List ℕ), l.Nodup → (∀ x ∈ l, x < m) →
      invCount (m + 1) (prodAdj l) = l.length := by
  intro m
  induction m with
  | zero =>
    intro l _ hl
    cases l with
    | nil => simp [prodAdj, invCount]
    | cons a _ => exact absurd (hl a List.mem_cons_self) (by omega)
  | succ m ih =>
    intro l hnd hl
    by_cases hmem : m ∈ l
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      have hnd_app : (l1 ++ l2).Nodup := by
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, (List.nodup_cons.mp hnd.2.1).2, ?_⟩
        intro a ha b hb
        exact hnd.2.2 a ha b (List.mem_cons_of_mem m hb)
      have hm_not_l1 : m ∉ l1 := by
        intro hm1
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact hdisj m hm1 m List.mem_cons_self rfl
      have hm_not_l2 : m ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hlt_app : ∀ x ∈ l1 ++ l2, x < m := by
        intro x hx
        have hxl : x < m + 1 := by
          rw [List.mem_append] at hx
          rcases hx with h | h
          · exact hl x (List.mem_append_left _ h)
          · exact hl x (List.mem_append_right _ (List.mem_cons_of_mem m h))
        have hne : x ≠ m := by
          rw [List.mem_append] at hx
          rcases hx with h | h
          · exact fun he => hm_not_l1 (he ▸ h)
          · exact fun he => hm_not_l2 (he ▸ h)
        omega
      have hih := ih (l1 ++ l2) hnd_app hlt_app
      rw [prodAdj_append] at hih
      have hprod : prodAdj (l1 ++ m :: l2) = prodAdj l1 * adjTransp m * prodAdj l2 := by
        rw [prodAdj_append]
        have hcons : prodAdj (m :: l2) = adjTransp m * prodAdj l2 := by
          change prodAdj ([m] ++ l2) = _
          rw [prodAdj_append]
          simp [prodAdj]
        rw [hcons, mul_assoc]
      rw [hprod]
      have hA_fix : FixesGe (m + 1) (prodAdj l1) :=
        fixesGe_prodAdj (fun x hx => by have := hlt_app x (List.mem_append_left _ hx); omega)
      have hB_fix : FixesGe (m + 1) (prodAdj l2) :=
        fixesGe_prodAdj (fun x hx => by have := hlt_app x (List.mem_append_right _ hx); omega)
      have hlen : (l1 ++ m :: l2).length = (l1 ++ l2).length + 1 := by simp; omega
      rw [hlen, ← hih]
      by_cases hm1 : m - 1 ∈ l2
      · have hnot_l1 : m - 1 ∉ l1 := by
          intro h1
          exact (List.nodup_append.mp hnd).2.2 (m - 1) h1 (m - 1)
            (List.mem_cons_of_mem m hm1) rfl
        have hm_pos : 1 ≤ m := by
          have := hlt_app (m - 1) (List.mem_append_right _ hm1); omega
        have hA_fix_m : FixesGe m (prodAdj l1) :=
          fixesGe_prodAdj (fun x hx => by
            have hx1 := hlt_app x (List.mem_append_left _ hx)
            have hx2 : x ≠ m - 1 := fun he => hnot_l1 (he ▸ hx)
            omega)
        exact invCount_mul_adj_last_of_fixesGe_left hA_fix_m hB_fix
      · have hB_fix_m : FixesGe m (prodAdj l2) :=
          fixesGe_prodAdj (fun x hx => by
            have hx1 := hlt_app x (List.mem_append_right _ hx)
            have hx2 : x ≠ m - 1 := fun he => hm1 (he ▸ hx)
            omega)
        exact invCount_mul_adj_last_of_fixesGe_right hA_fix hB_fix_m
    · have hlt : ∀ x ∈ l, x < m := by
        intro x hx
        have hx1 := hl x hx
        have hne : x ≠ m := fun he => hmem (he ▸ hx)
        omega
      have hfix : FixesGe (m + 1) (prodAdj l) :=
        fixesGe_prodAdj (fun x hx => by have := hlt x hx; omega)
      rw [invCount_eq_of_fixesGe hfix (Nat.le_succ (m + 1))]
      exact ih l hnd hlt

private lemma isCoxeterElement_props {n : ℕ} {c : Equiv.Perm ℕ}
    (hn : 1 ≤ n) (hc : IsCoxeterElement n c) :
    FixesGe n c ∧ invCount n c = n - 1 := by
  rcases hc with ⟨σ, rfl⟩
  let l : List ℕ := (List.finRange (n - 1)).map (fun k => (σ k).val)
  have hfold : (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp (σ k).val) 1 =
      prodAdj l := by
    simp [prodAdj, l, List.foldl_map]
  rw [hfold]
  have hnd : l.Nodup := by
    apply List.Nodup.map
    · intro a b hab
      exact σ.injective (Fin.ext hab)
    · exact List.nodup_finRange (n - 1)
  have hlt : ∀ x ∈ l, x < n - 1 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩
    exact (σ k).isLt
  have hn_eq : n - 1 + 1 = n := by omega
  refine ⟨?_, ?_⟩
  · exact fixesGe_prodAdj (fun x hx => by have := hlt x hx; omega)
  · rw [← hn_eq, invCount_prodAdj_nodup (n - 1) l hnd hlt]
    simp [l]

/-! ### Section 5: Full Monk's rule -/

private lemma invCount_mid_card {n a b : ℕ} (ha : a < n) (hb : b < n) (v : Equiv.Perm ℕ) :
    (((Finset.range n ×ˢ Finset.range n).filter
        (fun p => p.1 < p.2 ∧ v p.2 < v p.1)).filter
      (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨ (a < p.1 ∧ p.1 < b ∧ p.2 = b))).card =
    ∑ j ∈ Finset.Ioo a b, ((if v j < v a then 1 else 0) + (if v b < v j then 1 else 0)) := by
  let M := (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ v p.2 < v p.1)
  let M1 := M.filter (fun p => p.1 = a ∧ a < p.2 ∧ p.2 < b)
  let M2 := M.filter (fun p => a < p.1 ∧ p.1 < b ∧ p.2 = b)
  have hun : M.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨
      (a < p.1 ∧ p.1 < b ∧ p.2 = b)) = M1 ∪ M2 := by
    ext p
    simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
    exact and_or_left
  have hdj : Disjoint M1 M2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [M1, M2, Finset.mem_filter] at h1 h2; omega
  change (M.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨
      (a < p.1 ∧ p.1 < b ∧ p.2 = b))).card = _
  rw [hun, Finset.card_union_of_disjoint hdj, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [M1, M, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨_, _, hlt⟩, rfl, h1, h2⟩
      simp [Finset.mem_Ioo, h1, h2, hlt]
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 h
      simp only [M1, Finset.mem_filter] at h1 h2
      exact Prod.ext (h1.2.1.trans h2.2.1.symm) h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
      refine ⟨(a, j), ?_, rfl⟩
      simp only [M1, M, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨ha, by omega⟩, hj.1.1, hj.2⟩, trivial, hj.1.1, hj.1.2⟩
  · rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [M2, M, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨_, _, hlt⟩, h1, h2, rfl⟩
      simp [Finset.mem_Ioo, h1, h2, hlt]
    · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 h
      simp only [M2, Finset.mem_filter] at h1 h2
      exact Prod.ext h (h1.2.2.2.trans h2.2.2.2.symm)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
      refine ⟨(j, b), ?_, rfl⟩
      simp only [M2, M, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, hb⟩, hj.1.2, hj.2⟩, hj.1.1, hj.1.2, trivial⟩

private lemma invCount_swap_succ_iff {n a b : ℕ} {u : Equiv.Perm ℕ}
    (ha : a < n) (hb : b < n) (hab : a < b) :
    invCount n (u * Equiv.swap a b) = invCount n u + 1 ↔
      u a < u b ∧ ∀ j, a < j → j < b → ¬(u a < u j ∧ u j < u b) := by
  let S := (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ u p.2 < u p.1)
  let T := (Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 < p.2 ∧ (u * Equiv.swap a b) p.2 < (u * Equiv.swap a b) p.1)
  change T.card = S.card + 1 ↔ _
  let outS := S.filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)
  let outT := T.filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)
  have hout : outT = outS := by
    ext ⟨x, y⟩
    simp only [outT, outS, T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, h1, h2, h3, h4⟩
      refine ⟨⟨⟨hx, hy⟩, hxy, ?_⟩, h1, h2, h3, h4⟩
      simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4] using hlt
    · rintro ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, h1, h2, h3, h4⟩
      refine ⟨⟨⟨hx, hy⟩, hxy, ?_⟩, h1, h2, h3, h4⟩
      simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4] using hlt
  let leftS := S.filter (fun p => p.1 < a ∧ (p.2 = a ∨ p.2 = b))
  let leftT := T.filter (fun p => p.1 < a ∧ (p.2 = a ∨ p.2 = b))
  have hleft : leftT.card = leftS.card := by
    refine Finset.card_bij (fun p _ => (p.1, Equiv.swap a b p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [leftT, leftS, T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, hxa, hyab⟩
      have hx1 : x ≠ a := by omega
      have hx2 : x ≠ b := by omega
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hlt
      rcases hyab with hy' | hy'
      · subst hy'
        simp only [Equiv.swap_apply_left] at hlt ⊢
        exact ⟨⟨⟨hx, hb⟩, by omega, hlt⟩, hxa, Or.inr trivial⟩
      · subst hy'
        simp only [Equiv.swap_apply_right] at hlt ⊢
        exact ⟨⟨⟨hx, ha⟩, hxa, hlt⟩, hxa, Or.inl trivial⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 ((Equiv.swap a b).injective h.2)
    · intro ⟨x, y⟩ hp
      simp only [leftS, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, hxa, hyab⟩
      have hx1 : x ≠ a := by omega
      have hx2 : x ≠ b := by omega
      refine ⟨(x, Equiv.swap a b y), ?_, ?_⟩
      · simp only [leftT, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        rcases hyab with hy' | hy'
        · subst hy'
          simp only [Equiv.swap_apply_left, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_right]
          exact ⟨⟨⟨hx, hb⟩, by omega, hlt⟩, hxa, Or.inr trivial⟩
        · subst hy'
          simp only [Equiv.swap_apply_right, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_left]
          exact ⟨⟨⟨hx, ha⟩, hxa, hlt⟩, hxa, Or.inl trivial⟩
      · exact Prod.ext rfl (Equiv.swap_apply_self a b y)
  let rightS := S.filter (fun p => (p.1 = a ∨ p.1 = b) ∧ b < p.2)
  let rightT := T.filter (fun p => (p.1 = a ∨ p.1 = b) ∧ b < p.2)
  have hright : rightT.card = rightS.card := by
    refine Finset.card_bij (fun p _ => (Equiv.swap a b p.1, p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [rightT, rightS, T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, hxab, hby⟩
      have hy1 : y ≠ a := by omega
      have hy2 : y ≠ b := by omega
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hy1 hy2] at hlt
      rcases hxab with hx' | hx'
      · subst hx'
        simp only [Equiv.swap_apply_left] at hlt ⊢
        exact ⟨⟨⟨hb, hy⟩, hby, hlt⟩, Or.inr trivial, hby⟩
      · subst hx'
        simp only [Equiv.swap_apply_right] at hlt ⊢
        exact ⟨⟨⟨ha, hy⟩, by omega, hlt⟩, Or.inl trivial, hby⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((Equiv.swap a b).injective h.1) h.2
    · intro ⟨x, y⟩ hp
      simp only [rightS, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨⟨hx, hy⟩, hxy, hlt⟩, hxab, hby⟩
      have hy1 : y ≠ a := by omega
      have hy2 : y ≠ b := by omega
      refine ⟨(Equiv.swap a b x, y), ?_, ?_⟩
      · simp only [rightT, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        rcases hxab with hx' | hx'
        · subst hx'
          simp only [Equiv.swap_apply_left, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_right]
          exact ⟨⟨⟨hb, hy⟩, hby, hlt⟩, Or.inr trivial, hby⟩
        · subst hx'
          simp only [Equiv.swap_apply_right, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_left]
          exact ⟨⟨⟨ha, hy⟩, by omega, hlt⟩, Or.inl trivial, hby⟩
      · exact Prod.ext (Equiv.swap_apply_self a b x) rfl
  let midS := S.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨ (a < p.1 ∧ p.1 < b ∧ p.2 = b))
  let midT := T.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨ (a < p.1 ∧ p.1 < b ∧ p.2 = b))
  let pairS := S.filter (fun p => p = (a, b))
  let pairT := T.filter (fun p => p = (a, b))
  have hpart : ∀ (U : Finset (ℕ × ℕ)),
      (∀ p ∈ U, p.1 < p.2) →
      U.card =
        (U.filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)).card +
        (U.filter (fun p => p.1 < a ∧ (p.2 = a ∨ p.2 = b))).card +
        (U.filter (fun p => (p.1 = a ∨ p.1 = b) ∧ b < p.2)).card +
        (U.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨ (a < p.1 ∧ p.1 < b ∧ p.2 = b))).card +
        (U.filter (fun p => p = (a, b))).card := by
    intro U hU
    set U1 := U.filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)
    set U2 := U.filter (fun p => p.1 < a ∧ (p.2 = a ∨ p.2 = b))
    set U3 := U.filter (fun p => (p.1 = a ∨ p.1 = b) ∧ b < p.2)
    set U4 := U.filter (fun p => (p.1 = a ∧ a < p.2 ∧ p.2 < b) ∨ (a < p.1 ∧ p.1 < b ∧ p.2 = b))
    set U5 := U.filter (fun p => p = (a, b))
    have hunion : U = (((U1 ∪ U2) ∪ U3) ∪ U4) ∪ U5 := by
      ext ⟨x, y⟩
      simp only [U1, U2, U3, U4, U5, Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · intro hxy
        have hlt := hU (x, y) hxy
        by_cases hx1 : x = a
        · subst hx1
          by_cases hy2 : y = b
          · exact Or.inr ⟨hxy, rfl, hy2⟩
          · by_cases hylt : y < b
            · exact Or.inl (Or.inr ⟨hxy, Or.inl ⟨rfl, hlt, hylt⟩⟩)
            · exact Or.inl (Or.inl (Or.inr ⟨hxy, Or.inl rfl, by omega⟩))
        · by_cases hx2 : x = b
          · subst hx2
            exact Or.inl (Or.inl (Or.inr ⟨hxy, Or.inr rfl, hlt⟩))
          · by_cases hy1 : y = a
            · subst hy1
              exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxy, hlt, Or.inl rfl⟩)))
            · by_cases hy2 : y = b
              · subst hy2
                by_cases hxlt : x < a
                · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxy, hxlt, Or.inr rfl⟩)))
                · exact Or.inl (Or.inr ⟨hxy, Or.inr ⟨by omega, hlt, rfl⟩⟩)
              · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxy, hx1, hx2, hy1, hy2⟩)))
      · rintro ((((h | h) | h) | h) | h) <;> exact h.1
    have hd12 : Disjoint U1 U2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [U1, U2, Finset.mem_filter] at h1 h2; omega
    have hd123 : Disjoint (U1 ∪ U2) U3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd1234 : Disjoint ((U1 ∪ U2) ∪ U3) U4 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [U1, U2, U3, U4, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd12345 : Disjoint (((U1 ∪ U2) ∪ U3) ∪ U4) U5 := Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by
      simp only [U1, U2, U3, U4, U5, Finset.mem_union, Finset.mem_filter, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨_, rfl, rfl⟩; omega
    rw [hunion, Finset.card_union_of_disjoint hd12345, Finset.card_union_of_disjoint hd1234,
      Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hS_part : S.card = outS.card + leftS.card + rightS.card + midS.card + pairS.card :=
    hpart S (fun p hp => (Finset.mem_filter.mp hp).2.1)
  have hT_part : T.card = outT.card + leftT.card + rightT.card + midT.card + pairT.card :=
    hpart T (fun p hp => (Finset.mem_filter.mp hp).2.1)
  have hmidS : midS.card =
      ∑ j ∈ Finset.Ioo a b, ((if u j < u a then 1 else 0) + (if u b < u j then 1 else 0)) :=
    invCount_mid_card ha hb u
  have hmidT : midT.card =
      ∑ j ∈ Finset.Ioo a b, ((if (u * Equiv.swap a b) j < (u * Equiv.swap a b) a then 1 else 0) +
        (if (u * Equiv.swap a b) b < (u * Equiv.swap a b) j then 1 else 0)) :=
    invCount_mid_card ha hb (u * Equiv.swap a b)
  have hmidT_simp : midT.card =
      ∑ j ∈ Finset.Ioo a b, ((if u j < u b then 1 else 0) + (if u a < u j then 1 else 0)) := by
    rw [hmidT]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have h1 : j ≠ a := by omega
    have h2 : j ≠ b := by omega
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hne_ab : u a ≠ u b := fun h => by have := u.injective h; omega
  by_cases hub : u a < u b
  · have hpS : pairS.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq; subst heq
      simp only [S, Finset.mem_filter] at hp; omega
    have hpT : pairT.card = 1 := by
      have heq : pairT = {(a, b)} := by
        ext p
        simp only [pairT, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · intro h; exact h.2
        · rintro rfl
          exact ⟨⟨⟨ha, hb⟩, hab, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, hub]⟩, rfl⟩
      rw [heq, Finset.card_singleton]
    have hmid_diff : midT.card = midS.card +
        2 * ((Finset.Ioo a b).filter (fun j => u a < u j ∧ u j < u b)).card := by
      rw [hmidT_simp, hmidS, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ioo] at hj
      have h1 : u j ≠ u a := fun h => by have := u.injective h; omega
      have h2 : u j ≠ u b := fun h => by have := u.injective h; omega
      by_cases hj1 : u j < u a
      · have hj2 : u j < u b := lt_trans hj1 hub
        simp [hj1, hj2, Nat.not_lt_of_gt hj1, Nat.not_lt_of_gt hj2]
      · by_cases hj2 : u j < u b
        · have hj1' : u a < u j := by omega
          simp [hj1, hj1', hj2, Nat.not_lt_of_gt hj2]
        · have hj1' : u a < u j := by omega
          have hj2' : u b < u j := by omega
          simp [hj1, hj1', hj2, hj2']
    change T.card = S.card + 1 ↔ _
    rw [hT_part, hS_part, hout, hleft, hright, hpS, hpT, hmid_diff]
    constructor
    · intro h
      have hzero : ((Finset.Ioo a b).filter (fun j => u a < u j ∧ u j < u b)).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
      exact ⟨hub, fun j h1 h2 => hzero (Finset.mem_Ioo.mpr ⟨h1, h2⟩)⟩
    · rintro ⟨_, hno⟩
      have hzero : ((Finset.Ioo a b).filter (fun j => u a < u j ∧ u j < u b)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj
        rw [Finset.mem_Ioo] at hj
        exact hno j hj.1 hj.2
      omega
  · have hba : u b < u a := by omega
    have hpS : pairS.card = 1 := by
      have heq : pairS = {(a, b)} := by
        ext p
        simp only [pairS, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · intro h; exact h.2
        · rintro rfl; exact ⟨⟨⟨ha, hb⟩, hab, hba⟩, rfl⟩
      rw [heq, Finset.card_singleton]
    have hpT : pairT.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hp hxy
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      simp only [T, Finset.mem_filter] at hp
      have hlt := hp.2.2
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
      omega
    have hmid_le : midT.card ≤ midS.card := by
      rw [hmidT_simp, hmidS]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Ioo] at hj
      have h1 : u j ≠ u a := fun h => by have := u.injective h; omega
      have h2 : u j ≠ u b := fun h => by have := u.injective h; omega
      by_cases hj1 : u j < u b
      · have hj2 : u j < u a := lt_trans hj1 hba
        simp [hj1, hj2, Nat.not_lt_of_gt hj1, Nat.not_lt_of_gt hj2]
      · by_cases hj2 : u j < u a
        · have hj1' : u b < u j := by omega
          simp [hj1, hj1', hj2, Nat.not_lt_of_gt hj2]
        · have hj1' : u b < u j := by omega
          have hj2' : u a < u j := by omega
          simp [hj1, hj1', hj2, hj2']
    change T.card = S.card + 1 ↔ _
    rw [hT_part, hS_part, hout, hleft, hright, hpS, hpT]
    constructor
    · intro h; omega
    · rintro ⟨hlt, _⟩; exact absurd hlt hub

private def w0SwapTail (n a k : ℕ) : Equiv.Perm ℕ :=
  ((List.range k).map (fun j => a + 1 + j)).foldl (fun acc j => acc * adjTransp j) (w0Tail n a)

private lemma w0SwapTail_apply (n a k : ℕ) (hak : a + 1 + k ≤ n) (x : ℕ) :
    w0SwapTail n a k x =
      if x < a then n - 1 - x
      else if x = a then n
      else if x < a + 1 + k then n - 1 - x
      else if x = a + 1 + k then n - 1 - a
      else if x ≤ n then n - x
      else x := by
  induction k generalizing x with
  | zero =>
    simp only [w0SwapTail, add_zero, List.range_zero, List.map_nil, List.foldl_nil]
    rw [w0Tail_apply n a (by omega) x]
    by_cases h1 : x < a
    · simp [h1]
    · by_cases h2 : x = a
      · simp [h2]
      · have h3 : ¬(x < a + 1) := by omega
        by_cases h4 : x = a + 1
        · subst h4
          have h5 : a + 1 ≤ n := by omega
          have h6 : ¬(a + 1 < a) := by omega
          simp [h5, h6]; omega
        · simp [h1, h2, h3, h4]
  | succ k ih =>
    have hstep : w0SwapTail n a (k + 1) = w0SwapTail n a k * adjTransp (a + 1 + k) := by
      unfold w0SwapTail
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
      rfl
    rw [hstep, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hx1 : x = a + 1 + k
    · subst hx1
      simp only [adjTransp, Equiv.swap_apply_left]
      have c1 : ¬(a + 1 + k + 1 < a) := by omega
      have c2 : a + 1 + k + 1 ≠ a := by omega
      have c3 : ¬(a + 1 + k + 1 < a + 1 + k) := by omega
      have c5 : a + 1 + k + 1 ≤ n := by omega
      have d1 : ¬(a + 1 + k < a) := by omega
      have d2 : a + 1 + k ≠ a := by omega
      have d3 : a + 1 + k < a + 1 + (k + 1) := by omega
      simp [c1, c2, c3, c5, d1, d2, d3]; omega
    · by_cases hx2 : x = a + 1 + k + 1
      · subst hx2
        simp only [adjTransp, Equiv.swap_apply_right]
        have c1 : ¬(a + 1 + k < a) := by omega
        have c2 : a + 1 + k ≠ a := by omega
        have d1 : ¬(a + 1 + (k + 1) < a) := by omega
        have d2 : a + 1 + (k + 1) ≠ a := by omega
        have d4 : a + 1 + k + 1 = a + 1 + (k + 1) := by omega
        simp [c1, c2, d1, d2, d4]
      · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        by_cases h1 : x < a
        · simp [h1]
        · by_cases h2 : x = a
          · simp [h2]
          · by_cases h3 : x < a + 1 + k
            · have h3' : x < a + 1 + (k + 1) := by omega
              simp [h1, h2, h3, h3']
            · have h3' : ¬(x < a + 1 + (k + 1)) := by omega
              have h4 : x ≠ a + 1 + (k + 1) := by omega
              simp [h1, h2, h3, h3', hx1, h4]

private lemma fixesGe_w0SwapTail (n a k : ℕ) (hak : a + 1 + k ≤ n) :
    FixesGe (n + 1) (w0SwapTail n a k) := by
  intro x hx
  rw [w0SwapTail_apply n a k hak x]
  have h1 : ¬(x < a) := by omega
  have h2 : x ≠ a := by omega
  have h3 : ¬(x < a + 1 + k) := by omega
  have h4 : x ≠ a + 1 + k := by omega
  have h5 : ¬(x ≤ n) := by omega
  simp [h1, h2, h3, h4, h5]

private lemma schubertPoly_w0SwapTail (n a k : ℕ) (hak : a + 1 + k ≤ n) :
    schubertPoly (n + 1) (w0SwapTail n a k) =
      MvPolynomial.monomial
        (∑ j ∈ Finset.range (n + 1),
          Finsupp.single j
            (if j < a then n - 1 - j
             else if j = a then n - a
             else if j < a + 1 + k then n - 1 - j
             else n - j)) (1 : ℤ) := by
  induction k with
  | zero =>
    have h0 : w0SwapTail n a 0 = w0Tail n a := rfl
    rw [h0, schubertPoly_w0Tail n a (by omega)]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : j < a
    · simp [h1]
    · by_cases h2 : j = a
      · simp [h2]
      · have h3 : ¬(j < a + 1 + 0) := by omega
        simp [h1, h2, h3]
  | succ k ih =>
    have hstep : w0SwapTail n a (k + 1) = w0SwapTail n a k * adjTransp (a + 1 + k) := by
      unfold w0SwapTail
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
      rfl
    have hgt : w0SwapTail n a k (a + 1 + k + 1) < w0SwapTail n a k (a + 1 + k) := by
      rw [w0SwapTail_apply n a k (by omega) (a + 1 + k),
        w0SwapTail_apply n a k (by omega) (a + 1 + k + 1)]
      have c1 : ¬(a + 1 + k < a) := by omega
      have c2 : a + 1 + k ≠ a := by omega
      have d1 : ¬(a + 1 + k + 1 < a) := by omega
      have d2 : a + 1 + k + 1 ≠ a := by omega
      have d3 : ¬(a + 1 + k + 1 < a + 1 + k) := by omega
      have d5 : a + 1 + k + 1 ≤ n := by omega
      simp [c1, c2, d1, d2, d3, d5]
      omega
    have hdiv := divDiff_schubertPoly (fixesGe_w0SwapTail n a k (by omega))
      (by omega : (a + 1 + k) + 1 < n + 1)
    rw [if_pos hgt, ← hstep] at hdiv
    rw [← hdiv, ih (by omega)]
    set m : ℕ →₀ ℕ := ∑ j ∈ Finset.range (n + 1),
      Finsupp.single j
        (if j < a then n - 1 - j
         else if j = a then n - a
         else if j < a + 1 + k then n - 1 - j
         else n - j)
    have hm : m (a + 1 + k) = m (a + 1 + k + 1) + 1 := by
      simp only [m, sum_single_range_apply]
      have h1 : a + 1 + k < n + 1 := by omega
      have h2 : a + 1 + k + 1 < n + 1 := by omega
      have c1 : ¬(a + 1 + k < a) := by omega
      have c2 : a + 1 + k ≠ a := by omega
      have d1 : ¬(a + 1 + k + 1 < a) := by omega
      have d2 : a + 1 + k + 1 ≠ a := by omega
      have d3 : ¬(a + 1 + k + 1 < a + 1 + k) := by omega
      simp [h1, h2, c1, c2, d1, d2, d3]
      omega
    rw [divDiff_monomial_step (a + 1 + k) m hm]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
    ext j
    simp only [m, Finsupp.update_apply, sum_single_range_apply]
    by_cases hjk : j = a + 1 + k
    · subst hjk
      have h1 : a + 1 + k < n + 1 := by omega
      have h2 : a + 1 + k + 1 < n + 1 := by omega
      have c1 : ¬(a + 1 + k < a) := by omega
      have c2 : a + 1 + k ≠ a := by omega
      have c3 : a + 1 + k < a + 1 + (k + 1) := by omega
      have d1 : ¬(a + 1 + k + 1 < a) := by omega
      have d2 : a + 1 + k + 1 ≠ a := by omega
      have d3 : ¬(a + 1 + k + 1 < a + 1 + k) := by omega
      simp [h1, h2, c1, c2, c3, d1, d2, d3]
      omega
    · simp only [hjk, ↓reduceIte]
      by_cases hjn : j < n + 1
      · simp only [hjn, ↓reduceIte]
        by_cases h1 : j < a
        · simp [h1]
        · by_cases h2 : j = a
          · simp [h2]
          · by_cases h3 : j < a + 1 + k
            · have h3' : j < a + 1 + (k + 1) := by omega
              simp [h1, h2, h3, h3']
            · have h3' : ¬(j < a + 1 + (k + 1)) := by omega
              simp [h1, h2, h3, h3']
      · simp [hjn]

private lemma schubertPoly_w0_swap {n a : ℕ} (ha : a < n) :
    schubertPoly (n + 1) (w0 n * Equiv.swap a n) =
      MvPolynomial.X a * topMonomial n := by
  have hperm : w0 n * Equiv.swap a n = w0SwapTail n a (n - 1 - a) := by
    ext x
    rw [w0SwapTail_apply n a (n - 1 - a) (by omega) x, Equiv.Perm.mul_apply]
    have hsum : a + 1 + (n - 1 - a) = n := by omega
    rw [hsum]
    by_cases hxa : x = a
    · subst hxa
      simp [Equiv.swap_apply_left, w0]
    · by_cases hxn : x = n
      · subst hxn
        simp [Equiv.swap_apply_right, w0, ha, Nat.not_lt_of_gt ha, Ne.symm (Nat.ne_of_lt ha)]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxn]
        by_cases hxlt : x < n
        · simp only [w0, Equiv.coe_fn_mk, if_pos hxlt]
          by_cases h1 : x < a
          · simp [h1]
          · simp [h1, hxa]
        · have h1 : ¬(x < a) := by omega
          have h2 : ¬(x ≤ n) := by omega
          simp [w0, hxlt, h1, hxa, hxn, h2]
  rw [hperm, schubertPoly_w0SwapTail n a (n - 1 - a) (by omega), topMonomial_eq_monomial,
    MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
  ext k
  simp only [Finsupp.add_apply, sum_single_range_apply]
  have hsum : a + 1 + (n - 1 - a) = n := by omega
  rw [hsum]
  by_cases hka : k = a
  · subst k
    have h1 : a < n + 1 := by omega
    simp [h1, ha]; omega
  · rw [Finsupp.single_eq_of_ne hka, zero_add]
    by_cases hkn : k < n
    · have h1 : k < n + 1 := by omega
      by_cases hlt : k < a
      · simp [h1, hkn, hlt]
      · simp [h1, hkn, hlt, hka]
    · by_cases hke : k = n
      · subst hke
        simp [hka]
      · have h1 : ¬(k < n + 1) := by omega
        simp [h1, hkn]

private lemma monk_rule_w0 {n r : ℕ} (hr : r < n) :
    schubertPoly n (w0 n) *
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (w0 n * Equiv.swap a b) = invCount n (w0 n) + 1 then
          schubertPoly (n + 1) (w0 n * Equiv.swap a b)
        else 0 := by
  symm
  rw [Finset.sum_eq_single n]
  · rw [schubertPoly_w0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    have han : a < n := by omega
    have hinc : invCount (n + 1) (w0 n * Equiv.swap a n) = invCount n (w0 n) + 1 := by
      rw [← invCount_eq_of_fixesGe (fixesGe_w0 n) (Nat.le_succ n)]
      rw [invCount_swap_succ_iff (by omega) (by omega) han]
      refine ⟨?_, ?_⟩
      · simp [w0, han]; omega
      · intro j hj1 hj2
        simp only [w0, Equiv.coe_fn_mk, if_pos han, if_pos hj2, lt_self_iff_false, ↓reduceIte]
        omega
    rw [if_pos hinc, schubertPoly_w0_swap han, mul_comm]
  · intro b hb hbn
    rw [Finset.mem_Ico] at hb
    have hblt : b < n := by omega
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_range] at ha
    have hnot : invCount (n + 1) (w0 n * Equiv.swap a b) ≠ invCount n (w0 n) + 1 := by
      intro h
      rw [← invCount_eq_of_fixesGe (fixesGe_w0 n) (by omega : n ≤ n + 1)] at h
      have hlt := ((invCount_swap_succ_iff (by omega) (by omega) (by omega)).mp h).1
      simp only [w0, Equiv.coe_fn_mk, if_pos (by omega : a < n), if_pos hblt] at hlt
      omega
    rw [if_neg hnot]
  · intro h
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h

private lemma rename_adjTransp_sum_X {i r : ℕ} (hir : i ≠ r) :
    MvPolynomial.rename (adjTransp i)
      (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ a ∈ Finset.range (r + 1), MvPolynomial.X a := by
  rw [map_sum]
  refine Finset.sum_bij (fun a _ => adjTransp i a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha ⊢
    simp only [adjTransp]
    by_cases h1 : a = i
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : a = i + 1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha
  · intro a1 _ a2 _ h; exact (adjTransp i).injective h
  · intro a ha
    rw [Finset.mem_range] at ha
    refine ⟨adjTransp i a, ?_, ?_⟩
    · rw [Finset.mem_range]
      simp only [adjTransp]
      by_cases h1 : a = i
      · subst h1; rw [Equiv.swap_apply_left]; omega
      · by_cases h2 : a = i + 1
        · subst h2; rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha
    · change (adjTransp i * adjTransp i) a = a; rw [adjTransp_self]; rfl
  · intro a _; rw [MvPolynomial.rename_X]

private lemma divDiff_sum_X_of_ne {i r : ℕ} (hir : i ≠ r) :
    divDiff i (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) = 0 := by
  apply divDiff_eq_of_mul
  rw [mul_zero, rename_adjTransp_sum_X hir, sub_self]

private lemma monk_step_ne {n i r : ℕ} {u : Equiv.Perm ℕ}
    (hu : FixesGe n u) (hi : i + 1 < n) (hr : r < n) (hir : i ≠ r)
    (hlt : u i < u (i + 1))
    (hIH : schubertPoly n (u * adjTransp i) *
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * adjTransp i * Equiv.swap a b) =
            invCount n (u * adjTransp i) + 1 then
          schubertPoly (n + 1) (u * adjTransp i * Equiv.swap a b)
        else 0) :
    schubertPoly n u *
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
          schubertPoly (n + 1) (u * Equiv.swap a b)
        else 0 := by
  set v := u * adjTransp i
  have hv : FixesGe n v := fixesGe_mul hu (fixesGe_adjTransp hi)
  have hinc_v : invCount n v = invCount n u + 1 := invCount_mul_adjTransp_of_lt hi hlt
  have hL : divDiff i (schubertPoly n v *
      (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ))) =
      schubertPoly n u *
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) := by
    rw [divDiff_mul_alt, divDiff_sum_X_of_ne hir, mul_zero, add_zero,
      rename_adjTransp_sum_X hir]
    rw [← schubertPoly_eq_divDiff_of_lt _ u hu rfl i hi hlt]
  rw [← hL, hIH, divDiff_sum]
  have hbi : ∀ b ∈ Finset.Ico (r + 1) (n + 1), adjTransp i b ∈ Finset.Ico (r + 1) (n + 1) := by
    intro b hb
    rw [Finset.mem_Ico] at hb ⊢
    simp only [adjTransp]
    by_cases h1 : b = i
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : b = i + 1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hb
  have hai : ∀ a ∈ Finset.range (r + 1), adjTransp i a ∈ Finset.range (r + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha ⊢
    simp only [adjTransp]
    by_cases h1 : a = i
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : a = i + 1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ha
  refine Finset.sum_bij (fun b _ => adjTransp i b) hbi
    (fun _ _ _ _ h => (adjTransp i).injective h)
    (fun b hb => ⟨adjTransp i b, hbi b hb, by
      change (adjTransp i * adjTransp i) b = b; rw [adjTransp_self]; rfl⟩) ?_
  intro b hb
  rw [divDiff_sum]
  refine Finset.sum_bij (fun a _ => adjTransp i a) hai
    (fun _ _ _ _ h => (adjTransp i).injective h)
    (fun a ha => ⟨adjTransp i a, hai a ha, by
      change (adjTransp i * adjTransp i) a = a; rw [adjTransp_self]; rfl⟩) ?_
  intro a ha
  set a' := adjTransp i a
  set b' := adjTransp i b
  have hconj : v * Equiv.swap a b * adjTransp i = u * Equiv.swap a' b' := by
    ext x
    simp only [v, a', b', Equiv.Perm.mul_apply]
    congr 1
    by_cases h1 : adjTransp i x = a
    · have h1' : x = adjTransp i a := by
        have := congrArg (adjTransp i) h1; simpa [adjTransp] using this
      rw [h1, h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : adjTransp i x = b
      · have h2' : x = adjTransp i b := by
          have := congrArg (adjTransp i) h2; simpa [adjTransp] using this
        rw [h2, h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have h1' : x ≠ adjTransp i a := fun h' => h1 (by
          rw [h']; change (adjTransp i * adjTransp i) a = a; rw [adjTransp_self]; rfl)
        have h2' : x ≠ adjTransp i b := fun h' => h2 (by
          rw [h']; change (adjTransp i * adjTransp i) b = b; rw [adjTransp_self]; rfl)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
        change (adjTransp i * adjTransp i) x = x; rw [adjTransp_self]; rfl
  have hfix_vab : FixesGe (n + 1) (v * Equiv.swap a b) := by
    rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb
    exact fixesGe_mul (fixesGe_mono (Nat.le_succ n) hv) (fixesGe_swap (by omega) (by omega))
  have hiff : (invCount (n + 1) (v * Equiv.swap a b) = invCount n v + 1 ∧
      (v * Equiv.swap a b) (i + 1) < (v * Equiv.swap a b) i) ↔
      invCount (n + 1) (u * Equiv.swap a' b') = invCount n u + 1 := by
    constructor
    · rintro ⟨h1, h2⟩
      have hdec := invCount_mul_adjTransp_of_gt (by omega : i + 1 < n + 1) h2
      rw [hconj] at hdec
      omega
    · intro h1
      have ha' := hai a ha; rw [Finset.mem_range] at ha'
      have hb' := hbi b hb; rw [Finset.mem_Ico] at hb'
      have hab' : a' < b' := by omega
      have h1' : invCount (n + 1) (u * Equiv.swap a' b') = invCount (n + 1) u + 1 := by
        rw [invCount_eq_of_fixesGe hu (Nat.le_succ n)]; exact h1
      rw [invCount_swap_succ_iff (by omega) (by omega) hab'] at h1'
      have hlt_uab : (u * Equiv.swap a' b') i < (u * Equiv.swap a' b') (i + 1) := by
        by_cases hir_lt : i < r
        · have hb1 : b' ≠ i := by omega
          have hb2 : b' ≠ i + 1 := by omega
          by_cases ha1 : a' = i
          · rw [ha1] at h1' ⊢
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ i) hb2.symm]
            by_contra hnot
            have hne : u b' ≠ u (i + 1) := fun h => by
              have := u.injective h; omega
            have hlt_mid : u (i + 1) < u b' := by omega
            exact h1'.2 (i + 1) (by omega) (by omega) ⟨hlt, hlt_mid⟩
          · by_cases ha2 : a' = i + 1
            · rw [ha2] at h1' ⊢
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) hb1.symm]
              exact lt_trans hlt h1'.1
            · simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm ha1) hb1.symm,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm ha2) hb2.symm]
              exact hlt
        · have ha1 : a' ≠ i := by omega
          have ha2 : a' ≠ i + 1 := by omega
          by_cases hb1 : b' = i
          · rw [hb1] at h1' ⊢
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne ha2.symm (by omega : i + 1 ≠ i)]
            exact lt_trans h1'.1 hlt
          · by_cases hb2 : b' = i + 1
            · rw [hb2] at h1' ⊢
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne ha1.symm (by omega : i ≠ i + 1)]
              by_contra hnot
              have hne : u i ≠ u a' := fun h => by
                have := u.injective h; omega
              have hlt_mid : u a' < u i := by omega
              exact h1'.2 i (by omega) (by omega) ⟨hlt_mid, hlt⟩
            · simp only [Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne ha1.symm (Ne.symm hb1),
                Equiv.swap_apply_of_ne_of_ne ha2.symm (Ne.symm hb2)]
              exact hlt
      have hinc_uab := invCount_mul_adjTransp_of_lt (by omega : i + 1 < n + 1) hlt_uab
      have hconj' : u * Equiv.swap a' b' * adjTransp i = v * Equiv.swap a b := by
        rw [← hconj, mul_assoc, adjTransp_self, mul_one]
      rw [hconj'] at hinc_uab
      refine ⟨by omega, ?_⟩
      rw [← hconj']
      simpa [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using hlt_uab
  by_cases hcond : invCount (n + 1) (v * Equiv.swap a b) = invCount n v + 1
  · rw [if_pos hcond, divDiff_schubertPoly hfix_vab (by omega : i + 1 < n + 1)]
    by_cases hgt : (v * Equiv.swap a b) (i + 1) < (v * Equiv.swap a b) i
    · rw [if_pos hgt, hconj, if_pos (hiff.mp ⟨hcond, hgt⟩)]
    · rw [if_neg hgt, if_neg (fun h => hgt (hiff.mpr h).2)]
  · rw [if_neg hcond, divDiff_zero, if_neg (fun h => hcond (hiff.mpr h).1)]

private lemma monk_step_eq {n r : ℕ} {u : Equiv.Perm ℕ}
    (hu : FixesGe n u) (hr : r + 1 < n) (hlt : u r < u (r + 1))
    (hIH_prev : r = 0 ∨
      schubertPoly n (u * adjTransp r) *
          (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        ∑ b ∈ Finset.Ico r (n + 1), ∑ a ∈ Finset.range r,
          if invCount (n + 1) (u * adjTransp r * Equiv.swap a b) =
              invCount n (u * adjTransp r) + 1 then
            schubertPoly (n + 1) (u * adjTransp r * Equiv.swap a b)
          else 0)
    (hIH_curr :
      schubertPoly n (u * adjTransp r) *
          (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
          if invCount (n + 1) (u * adjTransp r * Equiv.swap a b) =
              invCount n (u * adjTransp r) + 1 then
            schubertPoly (n + 1) (u * adjTransp r * Equiv.swap a b)
          else 0)
    (hIH_next :
      schubertPoly n (u * adjTransp r) *
          (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range (r + 2),
          if invCount (n + 1) (u * adjTransp r * Equiv.swap a b) =
              invCount n (u * adjTransp r) + 1 then
            schubertPoly (n + 1) (u * adjTransp r * Equiv.swap a b)
          else 0) :
    schubertPoly n u *
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
          schubertPoly (n + 1) (u * Equiv.swap a b)
        else 0 := by
  set v := u * adjTransp r
  have hv : FixesGe n v := fixesGe_mul hu (fixesGe_adjTransp hr)
  have hinc_v : invCount n v = invCount n u + 1 := invCount_mul_adjTransp_of_lt hr hlt
  let S_prev : MvPolynomial ℕ ℤ := ∑ a ∈ Finset.range r, MvPolynomial.X a
  let S_curr : MvPolynomial ℕ ℤ := ∑ a ∈ Finset.range (r + 1), MvPolynomial.X a
  let S_next : MvPolynomial ℕ ℤ := ∑ a ∈ Finset.range (r + 2), MvPolynomial.X a
  have hX_id : S_prev + S_next - S_curr = S_prev + MvPolynomial.X (r + 1) := by
    simp only [S_prev, S_curr, S_next, Finset.sum_range_succ]
    abel
  have hdiv_comb : divDiff r (schubertPoly n v * (S_prev + S_next - S_curr)) +
      schubertPoly n v = schubertPoly n u * S_curr := by
    rw [hX_id, divDiff_mul_alt]
    have hren : MvPolynomial.rename (adjTransp r) (S_prev + MvPolynomial.X (r + 1)) = S_curr := by
      rw [map_add, MvPolynomial.rename_X]
      simp only [adjTransp, Equiv.swap_apply_right, S_curr, Finset.sum_range_succ]
      congr 1
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_range] at ha
      rw [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have hdiv_rhs : divDiff r (S_prev + MvPolynomial.X (r + 1)) = -1 := by
      rw [divDiff_add]
      have h1 : divDiff r S_prev = 0 := by
        simp only [S_prev]; rw [divDiff_sum]
        apply Finset.sum_eq_zero
        intro a ha; rw [Finset.mem_range] at ha
        exact divDiff_X_of_ne (by omega) (by omega)
      have h2 : divDiff r (MvPolynomial.X (r + 1)) = -1 := by
        apply divDiff_eq_of_mul
        simp [adjTransp, Equiv.swap_apply_right]
      rw [h1, h2, zero_add]
    rw [hren, hdiv_rhs, mul_neg_one, ← schubertPoly_eq_divDiff_of_lt _ u hu rfl r hr hlt]
    abel
  let termV : ℕ → ℕ → MvPolynomial ℕ ℤ := fun a b =>
    if invCount (n + 1) (v * Equiv.swap a b) = invCount n v + 1 then
      schubertPoly (n + 1) (v * Equiv.swap a b)
    else 0
  have hterm_rr1 : termV r (r + 1) = 0 := by
    simp only [termV]
    have hnot : invCount (n + 1) (v * Equiv.swap r (r + 1)) ≠ invCount n v + 1 := by
      have h : v * Equiv.swap r (r + 1) = u := by
        change u * adjTransp r * adjTransp r = u
        rw [mul_assoc, adjTransp_self, mul_one]
      rw [h, invCount_eq_of_fixesGe hu (Nat.le_succ n)]
      omega
    rw [if_neg hnot]
  have hIH_prev' : schubertPoly n v * S_prev =
      ∑ b ∈ Finset.Ico r (n + 1), ∑ a ∈ Finset.range r, termV a b := by
    rcases hIH_prev with h0 | h
    · subst h0; simp [S_prev]
    · exact h
  have hcomb_eq : schubertPoly n v * (S_prev + S_next - S_curr) =
      (∑ a ∈ Finset.range r, termV a r) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, termV a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), termV (r + 1) b) := by
    have hIH_curr' : schubertPoly n v * S_curr =
        ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1), termV a b := hIH_curr
    have hIH_next' : schubertPoly n v * S_next =
        ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range (r + 2), termV a b := hIH_next
    rw [mul_sub, mul_add, hIH_prev', hIH_next', hIH_curr']
    have hIco_r : Finset.Ico r (n + 1) =
        insert r (insert (r + 1) (Finset.Ico (r + 2) (n + 1))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIco_r1 : Finset.Ico (r + 1) (n + 1) =
        insert (r + 1) (Finset.Ico (r + 2) (n + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco_r, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [hIco_r1, Finset.sum_insert (by simp)]
    have hsplit2 : ∀ b, ∑ a ∈ Finset.range (r + 2), termV a b =
        (∑ a ∈ Finset.range r, termV a b) + termV r b + termV (r + 1) b := by
      intro b; simp only [Finset.sum_range_succ]
    have hsplit1 : ∀ b, ∑ a ∈ Finset.range (r + 1), termV a b =
        (∑ a ∈ Finset.range r, termV a b) + termV r b := by
      intro b; simp only [Finset.sum_range_succ]
    simp only [hsplit2, hsplit1, Finset.sum_add_distrib, hterm_rr1, add_zero]
    abel
  let termU : ℕ → ℕ → MvPolynomial ℕ ℤ := fun a b =>
    if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
      schubertPoly (n + 1) (u * Equiv.swap a b)
    else 0
  have hdiv_term : ∀ a b, a < b → b ≤ n →
      (a < r ∧ b = r) ∨ (a < r ∧ r + 2 ≤ b) ∨ (a = r + 1 ∧ r + 2 ≤ b) →
      divDiff r (termV a b) = termU (adjTransp r a) (adjTransp r b) := by
    intro a b hab hbn hreg
    set a' := adjTransp r a
    set b' := adjTransp r b
    have hconj : v * Equiv.swap a b * adjTransp r = u * Equiv.swap a' b' := by
      ext x
      simp only [v, a', b', Equiv.Perm.mul_apply]
      congr 1
      by_cases h1 : adjTransp r x = a
      · have h1' : x = adjTransp r a := by
          have := congrArg (adjTransp r) h1; simpa [adjTransp] using this
        rw [h1, h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases h2 : adjTransp r x = b
        · have h2' : x = adjTransp r b := by
            have := congrArg (adjTransp r) h2; simpa [adjTransp] using this
          rw [h2, h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have h1' : x ≠ adjTransp r a := fun h' => h1 (by
            rw [h']; change (adjTransp r * adjTransp r) a = a; rw [adjTransp_self]; rfl)
          have h2' : x ≠ adjTransp r b := fun h' => h2 (by
            rw [h']; change (adjTransp r * adjTransp r) b = b; rw [adjTransp_self]; rfl)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
          change (adjTransp r * adjTransp r) x = x; rw [adjTransp_self]; rfl
    have hfix_vab : FixesGe (n + 1) (v * Equiv.swap a b) :=
      fixesGe_mul (fixesGe_mono (Nat.le_succ n) hv) (fixesGe_swap (by omega) (by omega))
    have hiff : (invCount (n + 1) (v * Equiv.swap a b) = invCount n v + 1 ∧
        (v * Equiv.swap a b) (r + 1) < (v * Equiv.swap a b) r) ↔
        invCount (n + 1) (u * Equiv.swap a' b') = invCount n u + 1 := by
      constructor
      · rintro ⟨h1, h2⟩
        have hdec := invCount_mul_adjTransp_of_gt (by omega : r + 1 < n + 1) h2
        rw [hconj] at hdec; omega
      · intro h1
        have h1' : invCount (n + 1) (u * Equiv.swap a' b') = invCount (n + 1) u + 1 := by
          rw [invCount_eq_of_fixesGe hu (Nat.le_succ n)]; exact h1
        have hlt_uab : (u * Equiv.swap a' b') r < (u * Equiv.swap a' b') (r + 1) := by
          rcases hreg with ⟨ha_lt, hbr⟩ | ⟨ha_lt, hb_ge⟩ | ⟨har1, hb_ge⟩
          · have ha'eq : a' = a :=
              Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)
            have hb'eq : b' = r + 1 := by show adjTransp r b = r + 1; rw [hbr]; exact Equiv.swap_apply_left r (r + 1)
            rw [ha'eq, hb'eq] at h1' ⊢
            rw [invCount_swap_succ_iff (by omega) (by omega) (by omega)] at h1'
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : r ≠ a) (by omega : r ≠ r + 1)]
            by_contra hnot
            have hne : u r ≠ u a := fun h => by have := u.injective h; omega
            have hmid : u a < u r := by omega
            exact h1'.2 r ha_lt (by omega) ⟨hmid, hlt⟩
          · have ha'eq : a' = a :=
              Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)
            have hb'eq : b' = b :=
              Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)
            rw [ha'eq, hb'eq]
            simp only [Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne (by omega : r ≠ a) (by omega : r ≠ b),
              Equiv.swap_apply_of_ne_of_ne (by omega : r + 1 ≠ a) (by omega : r + 1 ≠ b)]
            exact hlt
          · have ha'eq : a' = r := by
              show adjTransp r a = r; rw [har1]; exact Equiv.swap_apply_right r (r + 1)
            have hb'eq : b' = b :=
              Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)
            rw [ha'eq, hb'eq] at h1' ⊢
            rw [invCount_swap_succ_iff (by omega) (by omega) (by omega)] at h1'
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : r + 1 ≠ r) (by omega : r + 1 ≠ b)]
            by_contra hnot
            have hne : u b ≠ u (r + 1) := fun h => by have := u.injective h; omega
            have hmid : u (r + 1) < u b := by omega
            exact h1'.2 (r + 1) (by omega) (by omega) ⟨hlt, hmid⟩
        have hinc_uab := invCount_mul_adjTransp_of_lt (by omega : r + 1 < n + 1) hlt_uab
        have hconj' : u * Equiv.swap a' b' * adjTransp r = v * Equiv.swap a b := by
          rw [← hconj, mul_assoc, adjTransp_self, mul_one]
        rw [hconj'] at hinc_uab
        refine ⟨by omega, ?_⟩
        rw [← hconj']
        simpa [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]
          using hlt_uab
    simp only [termV, termU]
    by_cases hcond : invCount (n + 1) (v * Equiv.swap a b) = invCount n v + 1
    · rw [if_pos hcond, divDiff_schubertPoly hfix_vab (by omega : r + 1 < n + 1)]
      by_cases hgt : (v * Equiv.swap a b) (r + 1) < (v * Equiv.swap a b) r
      · rw [if_pos hgt, hconj, if_pos (hiff.mp ⟨hcond, hgt⟩)]
      · rw [if_neg hgt, if_neg (fun h => hgt (hiff.mpr h).2)]
    · rw [if_neg hcond, divDiff_zero, if_neg (fun h => hcond (hiff.mpr h).1)]
  rw [← hdiv_comb, hcomb_eq, divDiff_add, divDiff_add, divDiff_sum, divDiff_sum, divDiff_sum]
  have h1 : ∑ a ∈ Finset.range r, divDiff r (termV a r) =
      ∑ a ∈ Finset.range r, termU a (r + 1) := by
    apply Finset.sum_congr rfl
    intro a ha; rw [Finset.mem_range] at ha
    rw [hdiv_term a r ha (by omega) (Or.inl ⟨ha, rfl⟩)]
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1),
      Equiv.swap_apply_left]
  have h2 : ∑ b ∈ Finset.Ico (r + 2) (n + 1), divDiff r (∑ a ∈ Finset.range r, termV a b) =
      ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, termU a b := by
    apply Finset.sum_congr rfl
    intro b hb; rw [Finset.mem_Ico] at hb
    rw [divDiff_sum]
    apply Finset.sum_congr rfl
    intro a ha; rw [Finset.mem_range] at ha
    rw [hdiv_term a b (by omega) (by omega) (Or.inr (Or.inl ⟨ha, hb.1⟩))]
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1),
      Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)]
  have h3 : ∑ b ∈ Finset.Ico (r + 2) (n + 1), divDiff r (termV (r + 1) b) =
      ∑ b ∈ Finset.Ico (r + 2) (n + 1), termU r b := by
    apply Finset.sum_congr rfl
    intro b hb; rw [Finset.mem_Ico] at hb
    rw [hdiv_term (r + 1) b (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, hb.1⟩))]
    simp [adjTransp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)]
  rw [h1, h2, h3]
  have htermU_rr1 : termU r (r + 1) = schubertPoly n v := by
    simp only [termU]
    have hswap : u * Equiv.swap r (r + 1) = v := rfl
    rw [hswap, invCount_eq_of_fixesGe hv (Nat.le_succ n), if_pos hinc_v,
      schubertPoly_stability hv]
  have hIco_r1 : Finset.Ico (r + 1) (n + 1) =
      insert (r + 1) (Finset.Ico (r + 2) (n + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco_r1, Finset.sum_insert (by simp)]
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  change (∑ a ∈ Finset.range r, termU a (r + 1)) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, termU a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), termU r b) + schubertPoly n v =
    (∑ a ∈ Finset.range r, termU a (r + 1)) + termU r (r + 1) +
      ((∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, termU a b) +
        ∑ b ∈ Finset.Ico (r + 2) (n + 1), termU r b)
  rw [htermU_rr1]
  abel

private lemma monk_rule {n : ℕ} :
    ∀ d (u : Equiv.Perm ℕ), FixesGe n u → n * (n - 1) / 2 - invCount n u = d →
      ∀ r < n,
        schubertPoly n u *
            (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
          ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
            if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
              schubertPoly (n + 1) (u * Equiv.swap a b)
            else 0 := by
  intro d
  induction d with
  | zero =>
    intro u hu hd r hr
    have hmax : invCount n u = n * (n - 1) / 2 := by
      have hle := invCount_le_max n u; omega
    have hno : ∀ i, i + 1 < n → ¬(u i < u (i + 1)) := by
      intro i hi hlt
      have hinc := invCount_mul_adjTransp_of_lt hi hlt
      have hle := invCount_le_max n (u * adjTransp i)
      omega
    have hu0 : u = w0 n := eq_w0_of_no_ascent hu hno
    subst hu0
    exact monk_rule_w0 hr
  | succ d ih =>
    intro u hu hd r hr
    have hne : u ≠ w0 n := by
      intro h; subst h; rw [invCount_w0] at hd; omega
    have hex : ∃ i, i + 1 < n ∧ u i < u (i + 1) := by
      by_contra hall
      push Not at hall
      exact hne (eq_w0_of_no_ascent hu (fun i hi hlt => Nat.not_le_of_lt hlt (hall i hi)))
    rcases hex with ⟨i, hi, hlt⟩
    have hv : FixesGe n (u * adjTransp i) := fixesGe_mul hu (fixesGe_adjTransp hi)
    have hinc := invCount_mul_adjTransp_of_lt hi hlt
    have hle := invCount_le_max n (u * adjTransp i)
    have hd' : n * (n - 1) / 2 - invCount n (u * adjTransp i) = d := by omega
    by_cases hir : i = r
    · subst hir
      refine monk_step_eq hu hi hlt ?_ (ih _ hv hd' i hr) (ih _ hv hd' (i + 1) hi)
      cases i with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (ih _ hv hd' k (by omega))
    · exact monk_step_ne hu hi hr hir hlt (ih _ hv hd' r hr)

/-! ### Section 6: Standard Coxeter-Schubert polynomials and 0-Monk chains -/

private lemma isCoxeterElement_stdCoxeterDesc {n : ℕ} :
    IsCoxeterElement n (stdCoxeterDesc n) := by
  let σ : Equiv.Perm (Fin (n - 1)) :=
    { toFun := fun k => ⟨n - 1 - 1 - k.val, by omega⟩
      invFun := fun k => ⟨n - 1 - 1 - k.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp; omega)
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  refine ⟨σ, ?_⟩
  unfold stdCoxeterDesc
  have hgen : ∀ m, (List.range m).foldr (fun k acc => acc * adjTransp k) 1 =
      (List.finRange m).foldl (fun acc k => acc * adjTransp (m - 1 - k.val)) 1 := by
    intro m
    have hrev : (List.range m).foldr (fun k acc => acc * adjTransp k) 1 =
        (List.range m).reverse.foldl (fun acc k => acc * adjTransp k) 1 := by
      rw [← List.foldl_reverse]
    rw [hrev]
    have hmap : (List.finRange m).map (fun k => m - 1 - k.val) = (List.range m).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse,
          List.length_range, List.getElem_range, Fin.cast_mk]
    rw [← hmap, List.foldl_map]
  exact hgen (n - 1)

private lemma isCoxeterElement_stdCoxeterAsc {n : ℕ} :
    IsCoxeterElement n (stdCoxeterAsc n) := by
  refine ⟨1, ?_⟩
  unfold stdCoxeterAsc
  have hmap : (List.finRange (n - 1)).map (fun k : Fin (n - 1) => k.val) = List.range (n - 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  rw [← hmap, List.foldl_map]
  rfl

private lemma stdCoxeterDesc_apply (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    stdCoxeterDesc n x =
      if x = 0 then n - 1
      else if x < n then x - 1
      else x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    simp only [stdCoxeterDesc, Nat.add_sub_cancel, List.range_zero, List.foldr_nil,
      Equiv.Perm.one_apply]
    by_cases hx : x = 0
    · subst hx; simp
    · have h1 : ¬(x < 1) := by omega
      simp [hx, h1]
  | succ m ih =>
    have hstep : stdCoxeterDesc (m + 1 + 1) =
        stdCoxeterDesc (m + 1) * Equiv.swap 0 (m + 1) := by
      have hfold : stdCoxeterDesc (m + 1 + 1) = adjTransp m * stdCoxeterDesc (m + 1) := by
        unfold stdCoxeterDesc
        have h1 : m + 1 + 1 - 1 = m + 1 := by omega
        have h2 : m + 1 - 1 = m := by omega
        rw [h1, h2, List.range_succ, List.foldr_append]
        have hgen : ∀ (l : List ℕ) (init : Equiv.Perm ℕ),
            l.foldr (fun k acc => acc * adjTransp k) init =
              init * l.foldr (fun k acc => acc * adjTransp k) 1 := by
          intro l init
          induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.foldr_cons]
            rw [iht, mul_assoc]
        simp only [List.foldr_cons, List.foldr_nil, one_mul]
        exact hgen (List.range m) (adjTransp m)
      rw [hfold]
      ext y
      simp only [Equiv.Perm.mul_apply, ih]
      by_cases hy0 : y = 0
      · subst hy0
        simp [Equiv.swap_apply_left, adjTransp, Equiv.swap_apply_left]
      · by_cases hym1 : y = m + 1
        · subst hym1
          simp [Equiv.swap_apply_right, adjTransp, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hy0 hym1]
          by_cases hylt : y < m + 1
          · have h1 : y - 1 ≠ m := by omega
            have h2 : y - 1 ≠ m + 1 := by omega
            simp [hy0, hylt, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2]
          · have h1 : y ≠ m := by omega
            simp [hy0, hylt, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 hym1]
    rw [hstep, Equiv.Perm.mul_apply, ih]
    by_cases hx0 : x = 0
    · subst x; simp [Equiv.swap_apply_left]
    · by_cases hxm1 : x = m + 1
      · subst hxm1; simp [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxm1]
        by_cases hxlt : x < m + 1
        · have hxlt' : x < m + 1 + 1 := by omega
          simp [hx0, hxlt, hxlt']
        · have hxlt' : ¬(x < m + 1 + 1) := by omega
          simp [hx0, hxlt, hxlt']

private lemma schubertPoly_stdCoxeterDesc {n : ℕ} (hn : 1 ≤ n) :
    schubertPoly n (stdCoxeterDesc n) = (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h1 : stdCoxeterDesc 1 = 1 := rfl
    rw [h1, schubertPoly_one]
    simp
  | succ m ih =>
    have hfix : FixesGe (m + 1) (stdCoxeterDesc (m + 1)) :=
      (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterDesc).1
    have hmonk := monk_rule _ (stdCoxeterDesc (m + 1)) hfix rfl 0 (by omega)
    simp only [Nat.zero_add, Finset.sum_range_one] at hmonk
    rw [ih (by omega)] at hmonk
    have hstep : stdCoxeterDesc (m + 1 + 1) = stdCoxeterDesc (m + 1) * Equiv.swap 0 (m + 1) := by
      ext x
      rw [stdCoxeterDesc_apply (m + 1 + 1) (by omega), Equiv.Perm.mul_apply,
        stdCoxeterDesc_apply (m + 1) (by omega)]
      by_cases hx0 : x = 0
      · subst hx0; simp [Equiv.swap_apply_left]
      · by_cases hxm1 : x = m + 1
        · subst hxm1; simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxm1]
          by_cases hxlt : x < m + 1
          · have hxlt' : x < m + 1 + 1 := by omega
            simp [hx0, hxlt, hxlt']
          · have hxlt' : ¬(x < m + 1 + 1) := by omega
            simp [hx0, hxlt, hxlt']
    have hrhs : ∑ b ∈ Finset.Ico 1 (m + 1 + 1),
        (if invCount (m + 1 + 1) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b) =
            invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1 then
          schubertPoly (m + 1 + 1) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b)
        else 0) = schubertPoly (m + 1 + 1) (stdCoxeterDesc (m + 1 + 1)) := by
      rw [Finset.sum_eq_single (m + 1)]
      · have hinc : invCount (m + 1 + 1) (stdCoxeterDesc (m + 1) * Equiv.swap 0 (m + 1)) =
            invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1 := by
          rw [← hstep,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterDesc).2,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterDesc).2]
          omega
        rw [if_pos hinc, ← hstep]
      · intro b hb hbm
        rw [Finset.mem_Ico] at hb
        have hblt : b < m + 1 := by omega
        have hnot : invCount (m + 1 + 1) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b) ≠
            invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1 := by
          intro h
          rw [← invCount_eq_of_fixesGe hfix (by omega : m + 1 ≤ m + 1 + 1)] at h
          have hlt := ((invCount_swap_succ_iff (by omega) (by omega) (by omega)).mp h).1
          rw [stdCoxeterDesc_apply (m + 1) (by omega) 0,
            stdCoxeterDesc_apply (m + 1) (by omega) b] at hlt
          simp [hblt, Nat.ne_of_gt hb.1] at hlt
          omega
        rw [if_neg hnot]
      · intro h; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h
    rw [hrhs] at hmonk
    rw [← hmonk]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]

private lemma stdCoxeterAsc_apply (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    stdCoxeterAsc n x =
      if x < n - 1 then x + 1
      else if x = n - 1 then 0
      else x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing x with
  | zero =>
    simp only [stdCoxeterAsc, Nat.add_sub_cancel, List.range_zero, List.foldl_nil,
      Equiv.Perm.one_apply, Nat.not_lt_zero, ↓reduceIte]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx]
  | succ m ih =>
    have hstep : stdCoxeterAsc (m + 1 + 1) = stdCoxeterAsc (m + 1) * adjTransp m := by
      unfold stdCoxeterAsc
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2, List.range_succ, List.foldl_append]
      rfl
    rw [hstep, Equiv.Perm.mul_apply, ih]
    by_cases hxm : x = m
    · subst hxm
      simp [adjTransp, Equiv.swap_apply_left]
    · by_cases hxm1 : x = m + 1
      · subst hxm1
        simp [adjTransp, Equiv.swap_apply_right]
      · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne hxm hxm1]
        by_cases hxlt : x < m
        · have hxlt' : x < m + 1 := by omega
          simp [hxlt, hxlt']
        · have hxlt' : ¬(x < m + 1) := by omega
          simp [hxlt, hxlt', hxm, hxm1]

private lemma schubertPoly_stdCoxeterAsc {n : ℕ} (hn : 1 ≤ n) :
    schubertPoly n (stdCoxeterAsc n) =
      ∏ k ∈ Finset.range (n - 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h1 : stdCoxeterAsc 1 = 1 := rfl
    rw [h1, schubertPoly_one]
    simp
  | succ m ih =>
    have hfix : FixesGe (m + 1) (stdCoxeterAsc (m + 1)) :=
      (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterAsc).1
    have hstep : stdCoxeterAsc (m + 1 + 1) = stdCoxeterAsc (m + 1) * Equiv.swap m (m + 1) := by
      unfold stdCoxeterAsc
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2, List.range_succ, List.foldl_append]
      rfl
    have hmonk_top := monk_rule _ (stdCoxeterAsc (m + 1)) hfix rfl m (by omega)
    have hX_mul : schubertPoly (m + 1) (stdCoxeterAsc (m + 1)) * MvPolynomial.X m =
        schubertPoly (m + 1 + 1) (stdCoxeterAsc (m + 1 + 1)) := by
      cases m with
      | zero =>
        simp only [Nat.zero_add, Finset.sum_range_one] at hmonk_top
        have hIco : Finset.Ico 1 2 = {1} := by ext x; simp
        rw [hIco, Finset.sum_singleton] at hmonk_top
        have hinc : invCount 2 (stdCoxeterAsc 1 * Equiv.swap 0 1) =
            invCount 1 (stdCoxeterAsc 1) + 1 := by
          rw [← hstep,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterAsc).2,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterAsc).2]
        rw [if_pos hinc, ← hstep] at hmonk_top
        exact hmonk_top
      | succ k =>
        have hmonk_prev := monk_rule _ (stdCoxeterAsc (k + 2)) hfix rfl k (by omega)
        have hsub : schubertPoly (k + 2) (stdCoxeterAsc (k + 2)) * MvPolynomial.X (k + 1) =
            schubertPoly (k + 2) (stdCoxeterAsc (k + 2)) *
              (∑ a ∈ Finset.range (k + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) -
            schubertPoly (k + 2) (stdCoxeterAsc (k + 2)) *
              (∑ a ∈ Finset.range (k + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) := by
          rw [Finset.sum_range_succ, mul_add, add_sub_cancel_left]
        rw [hsub, hmonk_top, hmonk_prev]
        have hIco_top : Finset.Ico (k + 2) (k + 3) = {k + 2} := by
          ext x; simp
        have hIco_prev : Finset.Ico (k + 1) (k + 3) = {k + 1, k + 2} := by
          ext x; simp; omega
        rw [hIco_top, Finset.sum_singleton, hIco_prev, Finset.sum_pair (by omega : k + 1 ≠ k + 2)]
        have hkill : ∑ a ∈ Finset.range (k + 1),
            (if invCount (k + 3) (stdCoxeterAsc (k + 2) * Equiv.swap a (k + 1)) =
                invCount (k + 2) (stdCoxeterAsc (k + 2)) + 1 then
              schubertPoly (k + 3) (stdCoxeterAsc (k + 2) * Equiv.swap a (k + 1))
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          rw [Finset.mem_range] at ha
          have hnot : invCount (k + 3) (stdCoxeterAsc (k + 2) * Equiv.swap a (k + 1)) ≠
              invCount (k + 2) (stdCoxeterAsc (k + 2)) + 1 := by
            intro h
            have hfix' : FixesGe (k + 2) (stdCoxeterAsc (k + 2)) := hfix
            rw [← invCount_eq_of_fixesGe hfix' (by omega : k + 2 ≤ k + 3)] at h
            have hlt := ((invCount_swap_succ_iff (by omega) (by omega) ha).mp h).1
            rw [stdCoxeterAsc_apply (k + 2) (by omega) a,
              stdCoxeterAsc_apply (k + 2) (by omega) (k + 1)] at hlt
            simp [ha] at hlt
          rw [if_neg hnot]
        rw [hkill, zero_add, Finset.sum_range_succ, add_sub_cancel_left]
        have hinc : invCount (k + 3) (stdCoxeterAsc (k + 2) * Equiv.swap (k + 1) (k + 2)) =
            invCount (k + 2) (stdCoxeterAsc (k + 2)) + 1 := by
          rw [← hstep,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterAsc).2,
            (isCoxeterElement_props (by omega) isCoxeterElement_stdCoxeterAsc).2]
          omega
        rw [if_pos hinc, ← hstep]
    rw [← hX_mul, ih (by omega)]
    have h1 : m + 1 - 1 = m := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2, Finset.prod_range_succ]

private lemma monk0Chains_rule :
    ∀ k m (u : Equiv.Perm ℕ), 1 ≤ m → FixesGe m u →
      schubertPoly m u * (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ k =
        ((monk0Chains k m u).map (fun w => schubertPoly (m + k) w)).sum := by
  intro k
  induction k with
  | zero =>
    intro m u _ _
    simp [monk0Chains]
  | succ k ih =>
    intro m u hm hu
    have hpow : (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ (k + 1) =
        MvPolynomial.X 0 * (MvPolynomial.X 0) ^ k := by
      rw [pow_succ']
    rw [hpow, ← mul_assoc]
    have hmonk := monk_rule _ u hu rfl 0 (by omega)
    simp only [Nat.zero_add, Finset.sum_range_one] at hmonk
    rw [hmonk]
    set L : List ℕ := ((List.range m).map (· + 1)).filter (fun b =>
      decide (invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1))
    have hsum_eq :
        (∑ b ∈ Finset.Ico 1 (m + 1),
          if invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1 then
            schubertPoly (m + 1) (u * Equiv.swap 0 b)
          else 0) =
        (L.map (fun b => schubertPoly (m + 1) (u * Equiv.swap 0 b))).sum := by
      have hico : Finset.Ico 1 (m + 1) = ((List.range m).map (· + 1)).toFinset := by
        ext x
        simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_map, List.mem_range]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      have hnd : ((List.range m).map (· + 1)).Nodup :=
        List.Nodup.map (fun _ _ h => by omega) (List.nodup_range)
      rw [hico, List.sum_toFinset _ hnd]
      clear hico hnd
      have hfilt : ∀ (l : List ℕ),
          (l.map (fun b => if invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1 then
            schubertPoly (m + 1) (u * Equiv.swap 0 b) else 0)).sum =
          ((l.filter (fun b => decide (invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1))).map
            (fun b => schubertPoly (m + 1) (u * Equiv.swap 0 b))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons b t iht =>
          by_cases hc : invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1
          · simp [hc, iht]
          · simp [hc, iht]
      exact hfilt ((List.range m).map (· + 1))
    rw [hsum_eq]
    have hmul_sum : ∀ (ls : List (MvPolynomial ℕ ℤ)) (c : MvPolynomial ℕ ℤ),
        ls.sum * c = (ls.map (· * c)).sum := by
      intro ls c
      induction ls with
      | nil => simp
      | cons x xs ixs => simp [add_mul, ixs]
    have hflat_sum : ∀ (l : List ℕ) (f : ℕ → List (Equiv.Perm ℕ)) (g : Equiv.Perm ℕ → MvPolynomial ℕ ℤ),
        ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons a t iht => simp [List.flatMap_cons, List.map_append, List.sum_append, iht]
    rw [hmul_sum, List.map_map]
    simp only [monk0Chains]
    rw [hflat_sum]
    congr 1
    apply List.map_congr_left
    intro b hb
    simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨x, hx, rfl⟩, _⟩
    have hfix : FixesGe (m + 1) (u * Equiv.swap 0 (x + 1)) :=
      fixesGe_mul (fixesGe_mono (Nat.le_succ m) hu) (fixesGe_swap (by omega) (by omega))
    have h := ih (m + 1) (u * Equiv.swap 0 (x + 1)) (by omega) hfix
    have heq : m + 1 + k = m + (k + 1) := by omega
    simpa [Function.comp_def, heq] using h

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_481281.main := by
  refine ⟨divDiff_mul_sub, divDiff_divDiff, fun i j f hij => divDiff_comm hij f,
    divDiff_braid, divDiff_mul,
    fun n w hw => schubertPoly_stability hw,
    fun n i w hw hi => divDiff_schubertPoly hw hi,
    schubertPoly_one,
    fun n c hn hc => isCoxeterElement_props hn hc,
    fun n hn => ⟨isCoxeterElement_stdCoxeterDesc, schubertPoly_stdCoxeterDesc hn⟩,
    fun n hn => ⟨isCoxeterElement_stdCoxeterAsc, schubertPoly_stdCoxeterAsc hn⟩,
    fun n r u hu hr => monk_rule _ u hu rfl r hr,
    fun m n u hm hn hu => ?_⟩
  rw [schubertPoly_stdCoxeterDesc hn]
  exact monk0Chains_rule (n - 1) m u hm hu
