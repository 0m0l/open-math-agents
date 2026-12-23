import OMAStatements.S_mo_210566

open MvPolynomial

private lemma coeff_eq_zero_of_dvd_const_finSucc {k : Type} [Field k] {n : ℕ}
    {b c : MvPolynomial (Fin (n + 1)) k} {p : MvPolynomial (Fin n) k}
    (hp : p ≠ 0) (hbc : b * c = MvPolynomial.rename Fin.succ p) :
    ∀ m : Fin (n + 1) →₀ ℕ, m 0 ≠ 0 → b.coeff m = 0 := by
  let e := MvPolynomial.finSuccEquiv k n
  have he : e b * e c = Polynomial.C p := by
    rw [← map_mul, hbc]
    have hcomp : e.toRingHom.comp (MvPolynomial.rename Fin.succ).toRingHom = Polynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_C, AlgEquiv.toRingEquiv_eq_coe,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, RingEquiv.coe_toRingHom]
        rw [← MvPolynomial.algebraMap_eq, e.commutes c,
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Polynomial (MvPolynomial (Fin n) k)),
          MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
      · intro i; simp [e, MvPolynomial.finSuccEquiv_X_succ]
    exact congrFun (congrArg DFunLike.coe hcomp) p
  have hne : e b * e c ≠ 0 := by
    rw [he]
    exact Polynomial.C_ne_zero.mpr hp
  have hb0 : e b ≠ 0 := left_ne_zero_of_mul hne
  have hc0 : e c ≠ 0 := right_ne_zero_of_mul hne
  have hdeg : (e b).natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hb0 hc0
    rw [he, Polynomial.natDegree_C] at hsum
    omega
  intro m hm0
  have hcoeff0 : (e b).coeff (m 0) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcm := MvPolynomial.finSuccEquiv_coeff_coeff (Finsupp.tail m) b (m 0)
  have hcons : Finsupp.cons (m 0) m.tail = m := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hcons, hcoeff0, MvPolynomial.coeff_zero] at hcm
  exact hcm.symm

private lemma isUnit_of_dvd_X_pow {k : Type} [Field k] {b : MvPolynomial (Fin 3) k}
    (h0 : b ∣ X 0 ^ 3) (h1 : b ∣ X 1 ^ 2) : IsUnit b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    rcases h1 with ⟨c, hc⟩
    simp at hc
  have hm0 : ∀ m : Fin 3 →₀ ℕ, m 0 ≠ 0 → b.coeff m = 0 := by
    rcases h1 with ⟨c, hc⟩
    have hren : (X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) k) =
        MvPolynomial.rename Fin.succ (X (0 : Fin 2) ^ 2) := by
      simp
    exact coeff_eq_zero_of_dvd_const_finSucc (by simp) (hc.symm.trans hren)
  have hm1 : ∀ m : Fin 3 →₀ ℕ, m 1 ≠ 0 → b.coeff m = 0 := by
    rcases h0 with ⟨c, hc⟩
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hbc' : MvPolynomial.rename σ b * MvPolynomial.rename σ c =
        MvPolynomial.rename Fin.succ (X (0 : Fin 2) ^ 3) := by
      rw [← map_mul, ← hc]
      simp [σ]
    intro m hm1
    have h := coeff_eq_zero_of_dvd_const_finSucc (by simp) hbc' (Finsupp.mapDomain σ m) (by
      have h0eq : (0 : Fin 3) = σ 1 := by simp [σ]
      rw [h0eq, Finsupp.mapDomain_apply σ.injective]
      exact hm1)
    rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h
    exact h
  have hm2 : ∀ m : Fin 3 →₀ ℕ, m 2 ≠ 0 → b.coeff m = 0 := by
    rcases h0 with ⟨c, hc⟩
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    have hbc' : MvPolynomial.rename σ b * MvPolynomial.rename σ c =
        MvPolynomial.rename Fin.succ (X (1 : Fin 2) ^ 3) := by
      rw [← map_mul, ← hc]
      simp [σ]
    intro m hm2
    have h := coeff_eq_zero_of_dvd_const_finSucc (by simp) hbc' (Finsupp.mapDomain σ m) (by
      have h0eq : (0 : Fin 3) = σ 2 := by simp [σ]
      rw [h0eq, Finsupp.mapDomain_apply σ.injective]
      exact hm2)
    rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h
    exact h
  have hconst : b = C (b.coeff 0) := by
    ext m
    by_cases hmz : m = 0
    · subst hmz; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hmz)]
      have hex : ∃ i : Fin 3, m i ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hmz (Finsupp.ext hall)
      rcases hex with ⟨i, hi⟩
      fin_cases i
      · exact hm0 m hi
      · exact hm1 m hi
      · exact hm2 m hi
  rw [hconst]
  have hc0 : b.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hconst
    exact hb0 hconst
  exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem OMA.solution : type_of% @OMA.S_mo_210566.main := by
  intro k _ _
  refine ⟨X 0 * X 2 ^ 2 - X 1 ^ 3, ?_, ?_, ?_⟩
  · -- IsHomogeneous 3
    have h1 : (X (0 : Fin 4) : MvPolynomial (Fin 4) k).IsHomogeneous 1 := isHomogeneous_X k 0
    have h2 : (X (2 : Fin 4) ^ 2 : MvPolynomial (Fin 4) k).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X k 2).pow 2
    have h3 : (X (1 : Fin 4) ^ 3 : MvPolynomial (Fin 4) k).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X k 1).pow 3
    exact (h1.mul h2).sub h3
  · -- Irreducible
    let e := MvPolynomial.finSuccEquiv k 3
    have hirr : Irreducible (Polynomial.C (X (1 : Fin 3) ^ 2) * Polynomial.X -
        Polynomial.C (X (0 : Fin 3) ^ 3) : Polynomial (MvPolynomial (Fin 3) k)) := by
      refine ⟨?_, ?_⟩
      · intro hu
        have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hlead : (X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) k) ≠ 0 := by simp
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ hlead] at hdeg
        omega
      · intro a b hab
        have hne : (Polynomial.C (X (1 : Fin 3) ^ 2) * Polynomial.X -
            Polynomial.C (X (0 : Fin 3) ^ 3) : Polynomial (MvPolynomial (Fin 3) k)) ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.coeff 1) h0
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
          simp at this
        have ha0 : a ≠ 0 := by rintro rfl; exact hne (by simpa using hab)
        have hb0 : b ≠ 0 := by rintro rfl; exact hne (by simpa using hab)
        have hdeg : (a * b).natDegree = 1 := by
          rw [← hab]
          have hlead : (X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) k) ≠ 0 := by simp
          rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ hlead]
        rw [Polynomial.natDegree_mul ha0 hb0] at hdeg
        have hcases : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
        rcases hcases with ha | hb
        · left
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp ha
          have hc1 : c ∣ X (1 : Fin 3) ^ 2 := by
            refine ⟨b.coeff 1, ?_⟩
            have := congrArg (fun p => p.coeff 1) hab
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
                Polynomial.coeff_C_mul] at this
            simpa using this
          have hc0 : c ∣ X (0 : Fin 3) ^ 3 := by
            refine ⟨-(b.coeff 0), ?_⟩
            have := congrArg (fun p => p.coeff 0) hab
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
                Polynomial.coeff_C_mul] at this
            simp only [if_neg (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, zero_sub] at this
            linear_combination -this
          exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_X_pow hc0 hc1)
        · right
          obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hb
          have hc1 : c ∣ X (1 : Fin 3) ^ 2 := by
            refine ⟨a.coeff 1, ?_⟩
            have := congrArg (fun p => p.coeff 1) hab
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
                Polynomial.coeff_mul_C] at this
            simp only [if_pos rfl, if_neg (by decide : (1 : ℕ) ≠ 0), sub_zero] at this
            rw [mul_comm] at this
            exact this
          have hc0 : c ∣ X (0 : Fin 3) ^ 3 := by
            refine ⟨-(a.coeff 0), ?_⟩
            have := congrArg (fun p => p.coeff 0) hab
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
                Polynomial.coeff_mul_C] at this
            simp only [if_neg (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, zero_sub] at this
            linear_combination -this
          exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_X_pow hc0 hc1)
    have heq : e (X 0 * X 2 ^ 2 - X 1 ^ 3) =
        Polynomial.C (X (1 : Fin 3) ^ 2) * Polynomial.X - Polynomial.C (X (0 : Fin 3) ^ 3) := by
      have h0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
      have h1 : e (X 1) = Polynomial.C (X (0 : Fin 3)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 3))
      have h2 : e (X 2) = Polynomial.C (X (1 : Fin 3)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 3))
      simp only [map_sub, map_mul, map_pow, h0, h1, h2]
      ring
    rw [← heq] at hirr
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr
  · -- Every homogeneous f of degree d ≥ 1 meets the singular locus of g
    intro d f hd hf
    by_cases h0 : MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → k) f = 0
    · refine ⟨![1, 0, 0, 0], ?_, h0, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · simp
      · intro i
        fin_cases i <;> simp [pderiv_X]
    · let φ : MvPolynomial (Fin 4) k →+* Polynomial k :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 1]
      have hdeg : (φ f).natDegree = d := by
        have hcoeff : ∀ n, (φ f).coeff n =
            ∑ m ∈ f.support, if m 1 = 0 ∧ m 2 = 0 ∧ m 0 = n then f.coeff m else 0 := by
          intro n
          conv_lhs => rw [MvPolynomial.as_sum f]
          rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three]
          by_cases hm1 : m 1 = 0
          · by_cases hm2 : m 2 = 0
            · simp [hm1, hm2, eq_comm]
            · simp [hm1, hm2, zero_pow hm2]
          · simp [hm1, zero_pow hm1]
        have hle : (φ f).natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
          rw [hcoeff n]
          refine Finset.sum_eq_zero fun m hm => ?_
          split_ifs with hcond
          · have hsum := hf (MvPolynomial.mem_support_iff.mp hm)
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] at hsum
            omega
          · rfl
        have hne_d : (φ f).coeff d ≠ 0 := by
          rw [hcoeff d]
          have heval : MvPolynomial.eval (![1, 0, 0, 0] : Fin 4 → k) f =
              ∑ m ∈ f.support, if m 1 = 0 ∧ m 2 = 0 ∧ m 0 = d then f.coeff m else 0 := by
            conv_lhs => rw [MvPolynomial.as_sum f]
            rw [map_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three]
            have hsum := hf (MvPolynomial.mem_support_iff.mp hm)
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] at hsum
            by_cases hm1 : m 1 = 0
            · by_cases hm2 : m 2 = 0
              · by_cases hm3 : m 3 = 0
                · have hm0 : m 0 = d := by omega
                  simp [hm1, hm2, hm3, hm0]
                · have hm0 : m 0 ≠ d := by omega
                  simp [hm1, hm2, hm3, hm0, zero_pow hm3]
              · simp [hm1, hm2, zero_pow hm2]
            · simp [hm1, zero_pow hm1]
          rw [← heval]
          exact h0
        exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne_d)
      have hdeg_pos : (φ f).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hdeg; simp at hdeg; omega)]
        rw [hdeg]
        exact_mod_cast (by omega : d ≠ 0)
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (φ f) hdeg_pos
      refine ⟨![a, 0, 0, 1], ?_, ?_, ?_, ?_⟩
      · intro h
        have := congrFun h 3
        simp at this
      · have hcomp : MvPolynomial.eval (![a, 0, 0, 1] : Fin 4 → k) f = (φ f).eval a := by
          have hring : (MvPolynomial.eval (![a, 0, 0, 1] : Fin 4 → k)) =
              (Polynomial.evalRingHom a).comp φ := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [φ]
            · intro i; fin_cases i <;> simp [φ]
          exact congrFun (congrArg DFunLike.coe hring) f
        rw [hcomp]
        exact ha
      · simp
      · intro i
        fin_cases i <;> simp [pderiv_X]
