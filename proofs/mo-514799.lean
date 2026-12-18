import OMAStatements.S_mo_514799

open OMA.S_mo_514799

private lemma lower_mono {z1 z2 : ℤ} (hz : z1 ≤ z2) :
    ∀ k a b p q, lower z2 k a b p q → lower z1 k a b p q
  | 0, _, _, _, _, h => le_trans hz h
  | k + 1, a, b, p, q, h => fun i hi => by
      rcases h i hi with ⟨j, hj, h'⟩
      exact ⟨j, hj, lower_mono hz k (i :: a) (j :: b) (p - i) (q - j) h'⟩

private lemma upper_mono {z1 z2 : ℤ} (hz : z1 ≤ z2) :
    ∀ k a b p q, upper z1 k a b p q → upper z2 k a b p q
  | 0, _, _, _, _, h => le_trans h hz
  | k + 1, a, b, p, q, h => by
      rcases h with ⟨i, hi, h'⟩
      exact ⟨i, hi, fun j hj => upper_mono hz k (i :: a) (j :: b) (p - i) (q - j) (h' j hj)⟩

private lemma lower_and_upper_numerator :
    ∀ k a b p q, lower (numerator k a b p q) k a b p q ∧ upper (numerator k a b p q) k a b p q
  | 0, a, b, _, _ => ⟨le_rfl, le_rfl⟩
  | k + 1, a, b, p, q => by
      constructor
      · intro i hi
        let f : ℕ → ℤ := fun j => numerator k (i :: a) (j :: b) (p - i) (q - j)
        rcases Finset.exists_mem_eq_sup' (choices_nonempty k q) f with ⟨j, hj, hsup⟩
        refine ⟨j, hj, lower_mono ?_ k (i :: a) (j :: b) (p - i) (q - j)
          (lower_and_upper_numerator k (i :: a) (j :: b) (p - i) (q - j)).1⟩
        calc numerator (k + 1) a b p q
            ≤ (choices k q).sup' (choices_nonempty k q) f :=
              Finset.inf'_le (fun i' => (choices k q).sup' (choices_nonempty k q)
                fun j' => numerator k (i' :: a) (j' :: b) (p - i') (q - j')) hi
          _ = f j := hsup
      · let g : ℕ → ℤ := fun i => (choices k q).sup' (choices_nonempty k q)
          fun j => numerator k (i :: a) (j :: b) (p - i) (q - j)
        rcases Finset.exists_mem_eq_inf' (choices_nonempty k p) g with ⟨i, hi, hinf⟩
        refine ⟨i, hi, fun j hj => upper_mono ?_ k (i :: a) (j :: b) (p - i) (q - j)
          (lower_and_upper_numerator k (i :: a) (j :: b) (p - i) (q - j)).2⟩
        calc numerator k (i :: a) (j :: b) (p - i) (q - j)
            ≤ g i := Finset.le_sup'
              (fun j' => numerator k (i :: a) (j' :: b) (p - i) (q - j')) hj
          _ = numerator (k + 1) a b p q := hinf.symm

private lemma lower_le_numerator :
    ∀ k z a b p q, lower z k a b p q → z ≤ numerator k a b p q
  | 0, _, _, _, _, _, h => h
  | k + 1, z, a, b, p, q, h => by
      apply Finset.le_inf' (choices_nonempty k p)
      intro i hi
      rcases h i hi with ⟨j, hj, h'⟩
      exact le_trans (lower_le_numerator k z (i :: a) (j :: b) (p - i) (q - j) h')
        (Finset.le_sup' (fun j' => numerator k (i :: a) (j' :: b) (p - i) (q - j')) hj)

private lemma numerator_le_upper :
    ∀ k z a b p q, upper z k a b p q → numerator k a b p q ≤ z
  | 0, _, _, _, _, _, h => h
  | k + 1, z, a, b, p, q, h => by
      rcases h with ⟨i, hi, h'⟩
      refine le_trans (Finset.inf'_le (fun i' => (choices k q).sup' (choices_nonempty k q)
        fun j' => numerator k (i' :: a) (j' :: b) (p - i') (q - j')) hi) ?_
      apply Finset.sup'_le (choices_nonempty k q)
      intro j hj
      exact numerator_le_upper k z (i :: a) (j :: b) (p - i) (q - j) (h' j hj)

private def checkUpper : Bool :=
  (List.range 10).all fun j0 =>
    (List.range (10 - j0)).all fun j1 =>
      (List.range (10 - j0 - j1)).all fun j2 =>
        decide (payoff [5, 3, 1, 0] [9 - j0 - j1 - j2, j2, j1, j0] ≤ 1)

private lemma checkUpper_eq : checkUpper = true := by decide

private def j1Strat (i0 i1 : ℕ) : ℕ :=
  if i0 = 2 ∨ i1 = 2 then 0
  else if (i0 = 0 ∧ i1 = 5) ∨ (i0 = 5 ∧ i1 = 0) ∨ (i0 = 1 ∧ i1 = 4) ∨ (i0 = 4 ∧ i1 = 1) then 2
  else 1

private def j2Strat (i0 i1 i2 : ℕ) : ℕ :=
  let b1 := j1Strat i0 i1
  let i3 := 9 - i0 - i1 - i2
  if 1 ≤ payoff [i3, i2, i1, i0] [3 - b1, 2, b1, 4] then 2 else 0

private def checkLower : Bool :=
  (List.range 10).all fun i0 =>
    (List.range (10 - i0)).all fun i1 =>
      let b1 := j1Strat i0 i1
      decide (b1 ≤ 5) &&
      (List.range (10 - i0 - i1)).all fun i2 =>
        let b2 := j2Strat i0 i1 i2
        decide (b2 ≤ 5 - b1) &&
        decide (1 ≤ payoff [9 - i0 - i1 - i2, i2, i1, i0] [5 - b1 - b2, b2, b1, 4])

private lemma checkLower_eq : checkLower = true := by decide

private lemma upper_one : upper 1 4 [] [] 9 9 := by
  refine ⟨0, by simp [choices], fun j0 hj0 => ?_⟩
  simp only [choices, Finset.mem_range] at hj0
  refine ⟨1, by simp [choices], fun j1 hj1 => ?_⟩
  simp only [choices, Finset.mem_range] at hj1
  have hj1' : j1 < 10 - j0 := by omega
  refine ⟨3, by simp [choices], fun j2 hj2 => ?_⟩
  simp only [choices, Finset.mem_range] at hj2
  have hj2' : j2 < 10 - j0 - j1 := by omega
  refine ⟨5, by simp [choices], fun j3 hj3 => ?_⟩
  simp only [choices, Finset.mem_singleton] at hj3
  subst hj3
  change payoff [5, 3, 1, 0] [9 - j0 - j1 - j2, j2, j1, j0] ≤ 1
  have h := checkUpper_eq
  unfold checkUpper at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h j0 hj0 j1 hj1' j2 hj2'

private lemma lower_one : lower 1 4 [] [] 9 9 := by
  have h := checkLower_eq
  unfold checkLower at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  intro i0 hi0
  simp only [choices, Finset.mem_range] at hi0
  refine ⟨4, by simp [choices], fun i1 hi1 => ?_⟩
  simp only [choices, Finset.mem_range] at hi1
  have hi1' : i1 < 10 - i0 := by omega
  have hb1 := (h i0 hi0 i1 hi1').1
  refine ⟨j1Strat i0 i1, by simp only [choices, Finset.mem_range]; omega, fun i2 hi2 => ?_⟩
  simp only [choices, Finset.mem_range] at hi2
  have hi2' : i2 < 10 - i0 - i1 := by omega
  have hb2 := ((h i0 hi0 i1 hi1').2 i2 hi2').1
  have hpay := ((h i0 hi0 i1 hi1').2 i2 hi2').2
  refine ⟨j2Strat i0 i1 i2, by simp only [choices, Finset.mem_range]; omega, fun i3 hi3 => ?_⟩
  simp only [choices, Finset.mem_singleton] at hi3
  subst hi3
  refine ⟨5 - j1Strat i0 i1 - j2Strat i0 i1 i2, by simp [choices], ?_⟩
  exact hpay

theorem OMA.solution : type_of% @OMA.S_mo_514799.main := by
  refine ⟨fun n m _ _ => lower_and_upper_numerator n [] [] m m, ?_⟩
  exact le_antisymm
    (numerator_le_upper 4 1 [] [] 9 9 upper_one)
    (lower_le_numerator 4 1 [] [] 9 9 lower_one)
