import OMAStatements.S_mo_281692

open OMA.S_mo_281692

open MvPolynomial

variable {K : Type} [Field K]

private theorem homRank (K : Type) [Field K] (m : ℕ) :
    Module.finrank K (homForms K m) = Nat.choose (m + 2) 2 := by
  classical
  have hs : {d : Fin 3 →₀ ℕ | d.degree = m} =
      ↑((Finset.univ : Finset (Fin 3)).finsuppAntidiag m) := by
    ext d
    simp [Finsupp.degree_eq_sum]
  unfold homForms
  rw [homogeneousSubmodule_eq_finsupp_supported, hs]
  change Module.finrank K (restrictSupport K _) = _
  rw [Module.finrank_eq_card_finset_basis (basisRestrictSupport K _),
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simpa [Nat.add_comm 2 m] using (Nat.choose_symm_of_eq_add (n := m + 2) (a := m) (b := 2) rfl)

private noncomputable def restrictLine (K : Type) [Field K] :
    MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![1, Polynomial.X, 0]

private theorem restrictMonomial (d : Fin 3 →₀ ℕ) (a : K) :
    restrictLine K (monomial d a) =
      if d 2 = 0 then Polynomial.C a * Polynomial.X ^ d 1 else 0 := by
  by_cases h : d 2 = 0
  · simp [restrictLine, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, h]
  · simp [restrictLine, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, h]

private theorem exponentSum {m : ℕ} {F : homForms K m} {d : Fin 3 →₀ ℕ}
    (hd : d ∈ F.1.support) : d 0 + d 1 + d 2 = m := by
  have h : F.1.IsHomogeneous m := F.2
  have hs : d.degree = m := (h.degree_eq_sum_deg_support hd).symm
  simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc] using hs

private theorem restrictCoeff {m : ℕ} (F : homForms K m) (i : ℕ) :
    (restrictLine K F.1).coeff i =
      ∑ d ∈ F.1.support, if d 2 = 0 ∧ i = d 1 then coeff d F.1 else 0 := by
  conv_lhs =>
    arg 1
    arg 2
    rw [F.1.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, restrictMonomial]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d 2 = 0 <;> simp [h, Polynomial.coeff_C_mul_X_pow, eq_comm]

private noncomputable def restrictForms (K : Type) [Field K] (m : ℕ) :
    homForms K m →ₗ[K] Polynomial.degreeLE K m :=
  ((restrictLine K).toLinearMap.comp (homForms K m).subtype).codRestrict _ (by
    intro F
    change restrictLine K F.1 ∈ Polynomial.degreeLE K m
    rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
    intro i hi
    rw [restrictCoeff]
    apply Finset.sum_eq_zero
    intro d hd
    have hs := exponentSum hd
    have hh : m < i := by exact_mod_cast hi
    simp [show i ≠ d 1 by omega])

private theorem restrictSurj (m : ℕ) : Function.Surjective (restrictForms K m) := by
  intro P
  let f : Fin 2 → Fin 3 := ![1, 0]
  refine ⟨⟨rename f (P.1.homogenize m), (Polynomial.isHomogeneous_homogenize _).rename_isHomogeneous⟩, ?_⟩
  apply Subtype.ext
  change restrictLine K (rename f (P.1.homogenize m)) = P.1
  unfold restrictLine
  rw [aeval_rename, show (![1, Polynomial.X, 0] : Fin 3 → Polynomial K) ∘ f =
      ![Polynomial.X, 1] by funext i; fin_cases i <;> rfl]
  exact Polynomial.aeval_homogenize_X_one _ (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp P.2))

private noncomputable def pointEval {r : ℕ} (t : Fin r → K) (m : ℕ) :
    Polynomial.degreeLE K m →ₗ[K] (Fin r → K) where
  toFun P j := P.1.eval (t j)
  map_add' P Q := by funext j; simp
  map_smul' a P := by funext j; simp

private theorem evalFactor {m r : ℕ} (t : Fin r → K) :
    lineEval K t m = (pointEval t m).comp (restrictForms K m) := by
  ext F j
  change _ = (restrictLine K F.1).eval (t j)
  rw [← Polynomial.coe_aeval_eq_eval]
  change _ = Polynomial.aeval (t j) (MvPolynomial.aeval _ F.1)
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.aeval ![1, t j, 0] F.1 = _
  congr 2
  funext i
  fin_cases i <;> simp

private theorem pointInj {m r : ℕ} {t : Fin r → K} (ht : Function.Injective t)
    (hr : m + 1 ≤ r) : Function.Injective (pointEval t m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  apply Subtype.ext
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P.1 ht
  · exact congrFun hP
  · have hp := Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp P.2)
    simp only [Fintype.card_fin]
    omega

private theorem pointSurj {m r : ℕ} {t : Fin r → K} (ht : Function.Injective t)
    (hr : r ≤ m + 1) : Function.Surjective (pointEval t m) := by
  classical
  intro a
  have hd := Lagrange.degree_interpolate_lt a ht.injOn (s := Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at hd
  refine ⟨⟨Lagrange.interpolate Finset.univ t a, ?_⟩, ?_⟩
  · rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
    exact hd.trans_le (by exact_mod_cast hr)
  · funext j
    exact Lagrange.eval_interpolate_at_node a ht.injOn (Finset.mem_univ j)

private theorem lineDvd {m r : ℕ} {t : Fin r → K} (ht : Function.Injective t)
    (hr : m + 1 ≤ r) (F : homForms K m) (hF : lineEval K t m F = 0) :
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∣ F.1 := by
  classical
  rw [evalFactor] at hF
  have hz : restrictLine K F.1 = 0 := congrArg Subtype.val
    (pointInj ht hr (hF.trans (map_zero (pointEval t m)).symm))
  rw [F.1.as_sum]
  apply Finset.dvd_sum
  intro d hd
  rw [X_dvd_monomial]
  by_cases h : d 2 = 0
  · left
    have hc := restrictCoeff F (d 1)
    rw [hz, Polynomial.coeff_zero, Finset.sum_eq_single d] at hc
    · simpa [h] using hc.symm
    · intro e he hed
      have hs := exponentSum hd
      have ht' := exponentSum he
      split_ifs with hh
      · exfalso
        apply hed
        ext i
        fin_cases i
        · change e 0 = d 0
          omega
        · exact hh.2.symm
        · exact hh.1.trans h.symm
      · rfl
    · exact fun hn => (hn hd).elim
  · exact Or.inr h

private theorem lineKer {m r : ℕ} {t : Fin r → K} (ht : Function.Injective t) :
    (r ≤ m + 1 → Module.finrank K (LinearMap.ker (lineEval K t m)) = Nat.choose (m + 2) 2 - r) ∧
    (m + 1 ≤ r → Module.finrank K (LinearMap.ker (lineEval K t m)) =
      if m = 0 then 0 else Nat.choose (m + 1) 2) := by
  letI : Module.Finite K (homForms K m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) K m)
  have hn := (lineEval K t m).finrank_range_add_finrank_ker
  rw [homRank] at hn
  have he : LinearMap.range (lineEval K t m) = LinearMap.range (pointEval t m) := by
    rw [evalFactor, LinearMap.range_comp, LinearMap.range_eq_top.mpr (restrictSurj m), Submodule.map_top]
  rw [he] at hn
  constructor
  · intro hr
    rw [LinearMap.range_eq_top.mpr (pointSurj ht hr), finrank_top] at hn
    simp at hn
    omega
  · intro hr
    rw [LinearMap.finrank_range_of_inj (pointInj ht hr),
      ← Polynomial.degreeLT_succ_eq_degreeLE,
      Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (m + 1)), Fintype.card_fin] at hn
    have hc : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      exact Nat.add_comm (m + 1) _
    split_ifs with h
    · subst m
      norm_num at hn ⊢
      omega
    · omega


private theorem twiceChoose (n : ℕ) :
    2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    ring

private theorem chooseStep (k : ℕ) :
    Nat.choose (k + 2) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm (k + 1) _

private theorem rr (q k : ℕ) :
    1 + q * (q + k + 3) + Nat.choose (k + 2) 2 =
      planeGenus (q + k + 3) + Nat.choose (q + 2) 2 := by
  have h₁ := twiceChoose (k + 1)
  change 2 * Nat.choose (k + 2) 2 = _ at h₁
  have h₂ := twiceChoose (q + 1)
  change 2 * Nat.choose (q + 2) 2 = _ at h₂
  have h₃ := twiceChoose (q + k + 1)
  change 2 * Nat.choose (q + k + 2) 2 = _ at h₃
  have hg : planeGenus (q + k + 3) = Nat.choose (q + k + 2) 2 := by
    unfold planeGenus
    rw [show q + k + 3 - 1 = q + k + 2 by omega,
      show q + k + 3 - 2 = q + k + 1 by omega, Nat.choose_two_right,
      show q + k + 2 - 1 = q + k + 1 by omega]
  rw [hg]
  nlinarith only [h₁, h₂, h₃]

theorem OMA.solution : type_of% @OMA.S_mo_281692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact homRank
  · intro K _ m r t
    exact lineDvd (t := t)
  · intro K _ m r t
    exact lineKer (t := t)
  · intro d q r hd
    obtain ⟨k, rfl⟩ : ∃ k, d = q + k + 3 := ⟨d - (q + 3), by omega⟩
    rw [show q + k + 3 - 1 - q = k + 2 by omega,
      show q + k + 3 - 2 - q = k + 1 by omega, chooseStep]
    omega
  · intro d q r hd hr
    obtain ⟨k, rfl⟩ : ∃ k, d = q + k + 3 := ⟨d - (q + 3), by omega⟩
    rw [show q + k + 3 - 1 - q = k + 2 by omega] at *
    have hh := rr q k
    have hc := chooseStep k
    omega
  · intro d q r hd hr _
    obtain ⟨k, rfl⟩ : ∃ k, d = q + k + 3 := ⟨d - (q + 3), by omega⟩
    rw [show q + k + 3 - 2 - q = k + 1 by omega] at *
    have hh := rr q k
    have hc := chooseStep k
    omega
  · decide
  · intro d q r hd hq hr hn
    obtain ⟨k, rfl⟩ : ∃ k, d = q + k + 3 := ⟨d - (q + 3), by omega⟩
    have ha : q * (q + k + 3) = q * (q + 1) + q * k + 2 * q := by ring
    have hc := twiceChoose (q + 1)
    change 2 * Nat.choose (q + 2) 2 = _ at hc
    have hb : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * q + 2 := by ring
    unfold maxCollinearH0
    rw [show q + k + 3 - 2 - q = k + 1 by omega]
    split
    · omega
    · by_cases hk : k = 0
      · subst k
        have hg : 2 * planeGenus (q + 0 + 3) = q * (q + 0 + 3) + 2 := by
          have hh := rr q 0
          change 1 + q * (q + 0 + 3) + 1 =
            planeGenus (q + 0 + 3) + Nat.choose (q + 2) 2 at hh
          omega
        omega
      · have hm : q ≤ q * k := by
          calc
            q = q * 1 := by simp
            _ ≤ q * k := Nat.mul_le_mul_left _ (by omega)
        omega
