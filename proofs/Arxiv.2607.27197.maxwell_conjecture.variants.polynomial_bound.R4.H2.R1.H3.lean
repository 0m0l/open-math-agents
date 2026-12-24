import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1

/-!
Proof of `Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R4.H2.R1.H3`:
for any finite set `T` in `ℝ³`, the univariate products `P = ∏_{x ∈ T} (X 0 - C (x 0))`
and `Q = ∏_{x ∈ T} (X 1 - C (x 1))` are nonzero, relatively prime, have `totalDegree ≤ T.card`,
and vanish on `T`.
-/

open MvPolynomial Finset

private noncomputable def splitVar (i : Fin 3) :
    MvPolynomial (Fin 3) ℝ →+* Polynomial (MvPolynomial (Fin 3) ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))

private noncomputable def zeroVar (i : Fin 3) :
    MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 0 else MvPolynomial.X j)

private lemma eval_X_splitVar (i : Fin 3) (F : MvPolynomial (Fin 3) ℝ) :
    Polynomial.eval (MvPolynomial.X i) (splitVar i F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [splitVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    by_cases h : j = i
    · subst h; simp [splitVar]
    · simp [splitVar, h]

private lemma eval_zero_splitVar (i : Fin 3) (F : MvPolynomial (Fin 3) ℝ) :
    Polynomial.eval 0 (splitVar i F) = zeroVar i F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [splitVar, zeroVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    by_cases h : j = i
    · subst h; simp [splitVar, zeroVar]
    · simp [splitVar, zeroVar, h]

private lemma zeroVar_eq_self_of_dvd {i : Fin 3} {D P : MvPolynomial (Fin 3) ℝ}
    (hP0 : P ≠ 0) (hdvd : D ∣ P) (hconst : splitVar i P = Polynomial.C P) :
    zeroVar i D = D := by
  obtain ⟨A, hPA⟩ := hdvd
  have hD0 : D ≠ 0 := by rintro rfl; simp at hPA; exact hP0 hPA
  have hA0 : A ≠ 0 := by rintro rfl; simp at hPA; exact hP0 hPA
  have hφD : splitVar i D ≠ 0 := by
    intro h
    have := eval_X_splitVar i D
    rw [h, Polynomial.eval_zero] at this
    exact hD0 this.symm
  have hφA : splitVar i A ≠ 0 := by
    intro h
    have := eval_X_splitVar i A
    rw [h, Polynomial.eval_zero] at this
    exact hA0 this.symm
  have hdeg : (splitVar i D).natDegree = 0 := by
    have hmul : (splitVar i P).natDegree = (splitVar i D).natDegree + (splitVar i A).natDegree := by
      rw [hPA, map_mul, Polynomial.natDegree_mul hφD hφA]
    rw [hconst, Polynomial.natDegree_C] at hmul
    omega
  have hC : splitVar i D = Polynomial.C ((splitVar i D).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have h1 : D = (splitVar i D).coeff 0 := by
    have := eval_X_splitVar i D
    rw [hC, Polynomial.eval_C] at this
    exact this.symm
  have h2 : zeroVar i D = (splitVar i D).coeff 0 := by
    have := eval_zero_splitVar i D
    rw [hC, Polynomial.eval_C] at this
    exact this.symm
  exact h2.trans h1.symm

private lemma zeroVar_all (F : MvPolynomial (Fin 3) ℝ) :
    zeroVar 2 (zeroVar 1 (zeroVar 0 F)) = MvPolynomial.C (MvPolynomial.eval 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [zeroVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    fin_cases j <;> simp [zeroVar]

private lemma splitVar_prod_linear {k i : Fin 3} (hki : k ≠ i)
    (T : Finset (EuclideanSpace ℝ (Fin 3))) :
    splitVar i (∏ x ∈ T, (MvPolynomial.X k - MvPolynomial.C (x k))) =
      Polynomial.C (∏ x ∈ T, (MvPolynomial.X k - MvPolynomial.C (x k))) := by
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro x _
  simp [splitVar, hki]

private lemma linear_ne_zero (k : Fin 3) (c : ℝ) :
    (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => c + 1)) h
  simp at hev

private lemma totalDegree_prod_linear (k : Fin 3) (T : Finset (EuclideanSpace ℝ (Fin 3))) :
    (∏ x ∈ T, (MvPolynomial.X k - MvPolynomial.C (x k) : MvPolynomial (Fin 3) ℝ)).totalDegree ≤
      T.card := by
  calc (∏ x ∈ T, (MvPolynomial.X k - MvPolynomial.C (x k) : MvPolynomial (Fin 3) ℝ)).totalDegree
      ≤ ∑ x ∈ T, (MvPolynomial.X k - MvPolynomial.C (x k) : MvPolynomial (Fin 3) ℝ).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _x ∈ T, 1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc (MvPolynomial.X k - MvPolynomial.C (x k) : MvPolynomial (Fin 3) ℝ).totalDegree
            ≤ max (MvPolynomial.X k : MvPolynomial (Fin 3) ℝ).totalDegree
                (MvPolynomial.C (x k) : MvPolynomial (Fin 3) ℝ).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
    _ = T.card := by simp

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1.H3 := by
  intro T
  let P : MvPolynomial (Fin 3) ℝ := ∏ x ∈ T, (MvPolynomial.X 0 - MvPolynomial.C (x 0))
  let Q : MvPolynomial (Fin 3) ℝ := ∏ x ∈ T, (MvPolynomial.X 1 - MvPolynomial.C (x 1))
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => linear_ne_zero 0 (x 0)
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => linear_ne_zero 1 (x 1)
  refine ⟨P, Q, hP0, hQ0, ?_, totalDegree_prod_linear 0 T, totalDegree_prod_linear 1 T, ?_⟩
  · intro D hDP hDQ
    have hD0 : D ≠ 0 := by
      rintro rfl
      obtain ⟨A, hPA⟩ := hDP
      simp at hPA
      exact hP0 hPA
    have hz0 : zeroVar 0 D = D :=
      zeroVar_eq_self_of_dvd hQ0 hDQ (splitVar_prod_linear (by decide) T)
    have hz1 : zeroVar 1 D = D :=
      zeroVar_eq_self_of_dvd hP0 hDP (splitVar_prod_linear (by decide) T)
    have hz2 : zeroVar 2 D = D :=
      zeroVar_eq_self_of_dvd hP0 hDP (splitVar_prod_linear (by decide) T)
    have hDC : D = MvPolynomial.C (MvPolynomial.eval 0 D) := by
      have hall := zeroVar_all D
      rw [hz0, hz1, hz2] at hall
      exact hall
    have hev_ne : MvPolynomial.eval 0 D ≠ 0 := by
      intro h
      rw [h, map_zero] at hDC
      exact hD0 hDC
    rw [hDC]
    exact (isUnit_iff_ne_zero.mpr hev_ne).map MvPolynomial.C
  · intro x hx
    constructor
    · dsimp only [P]
      rw [map_prod]
      exact Finset.prod_eq_zero hx (by simp)
    · dsimp only [Q]
      rw [map_prod]
      exact Finset.prod_eq_zero hx (by simp)
