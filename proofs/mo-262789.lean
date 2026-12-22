import OMAStatements.S_mo_262789

/- References:
Daniel Loughran, Hilbert irreducibility over function fields, MathOverflow (2017), https://mathoverflow.net/questions/262789
Michael D. Fried and Moshe Jarden, Field Arithmetic, 3rd ed. (2008), §13.4, https://doi.org/10.1007/978-3-540-77202-4
Timeroot and contributors, InverseGaloisProblem, Hilbert irreducibility via Dörge (2025–2026), https://github.com/Timeroot/InverseGaloisProblem/tree/973f72c1900fb72c460833448b472899fa659366/InverseGalois
Axiom Math, LeanEval-solutions, KLOSDraft arithmetic and specialization (2026), https://github.com/AxiomMath/LeanEval-solutions/tree/88fe48fb09ede5083add0877f1b2247f68c7a5dd/stacks/LeanEval/KollarLieblichOlssonSawin/KLOSDraft

The sourced Lean code is adapted under Apache-2.0. The HilbertQ files
carry the original copyright notice: Copyright (c) 2025. All rights reserved.
This adaptation combines the needed modules, drops unused lemmas and
ports the proofs to the Mathlib and Lean versions of this repository.
-/

/- Adapted from Arithmetic/HilbertQ/Dorge/IntegralModel.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial

lemma exists_int_multiple_of_rat_poly (a : Polynomial ℚ) :
    ∃ (D : ℕ) (b : Polynomial ℤ), 0 < D ∧
      (D : ℚ) • a = b.map (Int.castRingHom ℚ) := by
  obtain ⟨D, hD_pos, hD_dvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ a.support, (a.coeff i).den ∣ D := by
    refine ⟨∏ i ∈ a.support, (a.coeff i).den, ?_, ?_⟩
    · exact Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (Rat.pos _)
    · exact fun i hi ↦ Finset.dvd_prod_of_mem _ hi
  have hD_range : ∀ i ∈ a.support, D * a.coeff i ∈ Set.range (algebraMap ℤ ℚ) := by
    intro i hi
    obtain ⟨k, hk⟩ := hD_dvd i hi
    use k * (a.coeff i).num
    simp [*, mul_comm, mul_left_comm]
  choose! f hf using hD_range
  use D, ∑ i ∈ a.support, f i • X ^ i
  simp_all only [mem_support_iff, ne_eq, algebraMap_int_eq,
    eq_intCast, zsmul_eq_mul, true_and]
  ext n : 1
  simp_all only [coeff_smul, smul_eq_mul, coeff_map,
    finset_sum_coeff, coeff_intCast_mul, Int.cast_eq,
    coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    mem_support_iff, ne_eq, ite_not, eq_intCast, Int.cast_ite,
    Int.cast_zero, not_false_eq_true, right_eq_ite_iff, implies_true]

lemma exists_common_denominator (f : Polynomial (Polynomial ℚ)) :
    ∃ (D : ℕ), 0 < D ∧ ∀ i, ∃ b : Polynomial ℤ,
      (D : ℚ) • f.coeff i = b.map (Int.castRingHom ℚ) := by
  have hD_exists : ∀ i, ∃ D_i : ℕ, 0 < D_i ∧ ∃ b : Polynomial ℤ,
      (D_i : ℚ) • (f.coeff i) = b.map (Int.castRingHom ℚ) := by
    intro i
    obtain ⟨D, b, hD, hb⟩ := exists_int_multiple_of_rat_poly (f.coeff i)
    exact ⟨D, hD, b, hb⟩
  choose D hD_pos b hb using hD_exists
  refine ⟨∏ i ∈ f.support, D i, Finset.prod_pos ?_, fun i ↦ ?_⟩
  · intro i a
    simp_all only [mem_support_iff, ne_eq]
  · by_cases hi : i ∈ f.support
    · simp_all
      use b i * ∏ j ∈ f.support \ {i}, (D j : ℤ[X])
      simp_all [Finset.prod_eq_prod_diff_singleton_mul (mem_support_iff.mpr hi),
        mul_comm, mul_left_comm, Algebra.smul_def]
      simp [← mul_assoc, ← hb, Polynomial.map_prod]
    · simp_all
      use 0
      norm_num

theorem monic_int_factor_of_monic_int_dvd' {f : Polynomial ℤ} {g : Polynomial ℚ}
    (hf_monic : f.Monic)
    (hg_monic : g.Monic)
    (hg_dvd : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ g' : Polynomial ℤ, g'.Monic ∧ g'.map (Int.castRingHom ℚ) = g ∧
      g'.natDegree = g.natDegree := by
  have h_int_coeffs : ∀ i, ∃ (ci : ℤ), coeff g i = (ci : ℚ) := by
    intro i
    have := isIntegral_coeff_of_dvd f g hf_monic hg_monic hg_dvd i
    simp only [IsIntegrallyClosed.isIntegral_iff] at this
    tauto
  choose ci hci using h_int_coeffs
  refine ⟨∑ i ∈ g.support, C (ci i) * X ^ i, ?_, ?_, ?_⟩ <;> simp_all [ext_iff]
  · rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some]
    any_goals exact g.natDegree
    · have := hg_monic.coeff_natDegree
      simp_all
    · rw [degree_eq_of_le_of_coeff_ne_zero] <;>
        norm_num [coeff_sum, coeff_X_pow, hci]
      · exact le_trans (degree_sum_le _ _)
          (Finset.sup_le fun i hi ↦ le_trans (degree_C_mul_X_pow_le _ _)
            (WithBot.coe_le_coe.mpr (le_natDegree_of_mem_supp _ hi)))
      · have := hg_monic.coeff_natDegree
        simp_all
  · rw [natDegree_eq_of_degree_eq_some]
    rw [degree_eq_of_le_of_coeff_ne_zero] <;> norm_num [coeff_sum, hci]
    · exact le_trans (degree_sum_le _ _)
        (Finset.sup_le fun i hi ↦ le_trans (degree_C_mul_X_pow_le _ _)
          (WithBot.coe_le_coe.mpr (le_natDegree_of_mem_supp _ hi)))
    · have := hg_monic.coeff_natDegree
      simp_all

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/IntegralModelConstruction.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial

lemma scaleRoots_integral_coeffs
    (f : Polynomial (Polynomial ℚ)) (hf_monic : f.Monic) (D : ℕ) (_hD : 0 < D)
    (hD_clears : ∀ i, ∃ b : Polynomial ℤ,
      (D : ℚ) • f.coeff i = b.map (Int.castRingHom ℚ)) :
    ∀ i, ∃ b : Polynomial ℤ,
      (f.scaleRoots (Polynomial.C (D : ℚ))).coeff i =
        b.map (Int.castRingHom ℚ) := by
  intro i
  by_cases hi : i > f.natDegree
  · rw [coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨0, by norm_num⟩
  · by_cases hi' : i < f.natDegree
    · obtain ⟨b, hb⟩ := hD_clears i
      use C (D ^ (f.natDegree - i - 1) : ℤ) * b
      simp_all [coeff_scaleRoots, Polynomial.map_mul, Polynomial.map_pow]
      rw [← hb]
      ring_nf
      rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt hi'), pow_succ, mul_comm]
      norm_num [mul_assoc, mul_comm, mul_left_comm]
      norm_num [Algebra.smul_def]
    · simp_all [le_antisymm (le_of_not_gt hi) (le_of_not_gt hi'), coeff_scaleRoots]
      exact ⟨1, by norm_num⟩

lemma lift_integral_poly (g : Polynomial (Polynomial ℚ))
    (hg : ∀ i, ∃ b : Polynomial ℤ, g.coeff i = b.map (Int.castRingHom ℚ)) :
    ∃ F : Polynomial (Polynomial ℤ),
      F.map (mapRingHom (Int.castRingHom ℚ)) = g := by
  refine ⟨∑ i ∈ g.support, monomial i (Classical.choose (hg i)), ext fun i ↦ ?_⟩
  simp [coeff_monomial]
  split_ifs with hi
  · simp [hi]
  · rw [← Classical.choose_spec (hg i)]

lemma scaleRoots_unit_irreducible
    {R : Type*} [CommRing R] [IsDomain R]
    (f : Polynomial R) (c : R) (hc : IsUnit c)
    (hf : Irreducible f) : Irreducible (f.scaleRoots c) := by
  have h_scale_dvd : ∀ p : R[X], p ∣ f.scaleRoots c → ∃ q : R[X], q ∣ f ∧ p = q.scaleRoots c := by
    intro p hp
    obtain ⟨q, hq⟩ : ∃ q : R[X], p = q.scaleRoots c := by
      use p.scaleRoots (hc.unit.inv)
      ext
      simp [coeff_scaleRoots, mul_assoc, ← mul_pow]
    simp_all [scaleRoots_dvd_iff]
    exact ⟨q, hp, rfl⟩
  have h_scale_surjective : ∀ p q : R[X], f.scaleRoots c = p * q → (IsUnit p ∨ IsUnit q) := by
    intro p q hpq
    obtain ⟨r, hr⟩ := h_scale_dvd p (dvd_of_mul_right_eq _ hpq.symm)
    obtain ⟨s, hs⟩ := h_scale_dvd q (dvd_of_mul_left_eq _ hpq.symm)
    have h_inj {p q : R[X]} (hpq : p.scaleRoots c = q.scaleRoots c) : p = q := by
      refine ext fun i ↦ ?_
      have h_coeff_eq : p.coeff i * c ^ (p.natDegree - i) = q.coeff i * c ^ (q.natDegree - i) := by
        convert congr_arg (fun p ↦ p.coeff i) hpq using 1 <;> simp [coeff_scaleRoots]
      apply_fun natDegree at hpq
      rw [natDegree_scaleRoots, natDegree_scaleRoots] at hpq
      simp_all only [mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
      obtain ⟨left, right⟩ := hr
      obtain ⟨left_1, right_1⟩ := hs
      subst right right_1
      cases h_coeff_eq with
      | inl h => simp_all only
      | inr h_1 => simp_all only [isUnit_zero_iff, zero_ne_one]
    have h_div : r * s = f := by
      apply h_inj
      grind only [mul_scaleRoots_of_noZeroDivisors]
    clear h_inj
    rcases hf.2 h_div.symm with (⟨u, hu⟩ | ⟨u, hu⟩) <;> simp_all [isUnit_iff]
    · rcases isUnit_iff.mp u.isUnit with ⟨k, hk⟩
      refine Or.inl ⟨k, hk.1, ?_⟩
      simpa [← hu] using congr_arg (fun p ↦ p.scaleRoots c) hk.2
    · rcases isUnit_iff.mp u.isUnit with ⟨k, hk⟩
      refine Or.inr ⟨k, hk.1, ?_⟩
      simpa [← hu] using congr_arg (fun p ↦ p.scaleRoots c) hk.2
  constructor
  · intro h_unit
    obtain ⟨q, hq⟩ : ∃ q : R[X], f.scaleRoots c * q = 1 := h_unit.exists_right_inv
    have h_deg : f.natDegree = 0 := by
      have := congr_arg natDegree hq
      rw [natDegree_mul'] at this <;> simp_all [natDegree_scaleRoots]
      refine ⟨hf.ne_zero, ?_⟩
      rintro rfl
      simp at hq
    obtain ⟨r, hr⟩ : ∃ r : R, f = C r :=
      ⟨f.coeff 0, eq_C_of_natDegree_eq_zero h_deg⟩
    have h_unit_r : IsUnit r := by
      replace hq := congr_arg (Polynomial.eval 0) hq
      simp_all [Polynomial.eval]
    exact absurd (hr.symm ▸ isUnit_C.mpr h_unit_r) hf.not_isUnit
  · exact h_scale_surjective

lemma specialize_scaleRoots_comm
    (f : Polynomial (Polynomial ℚ)) (hf_monic : f.Monic)
    (D : ℚ) (t : ℤ) :
    (f.scaleRoots (Polynomial.C D)).map (evalRingHom (t : ℚ)) =
    (f.map (evalRingHom (t : ℚ))).scaleRoots D := by
  ext i
  by_cases hi : i ≤ f.natDegree <;> simp_all [coeff_scaleRoots]

lemma lift_specialize_comm
    (F : Polynomial (Polynomial ℤ)) (g : Polynomial (Polynomial ℚ))
    (hFg : F.map (mapRingHom (Int.castRingHom ℚ)) = g) (t : ℤ) :
    (F.map (evalRingHom t)).map (Int.castRingHom ℚ) =
    g.map (evalRingHom (t : ℚ)) := by
  induction F using Polynomial.induction_on'
  · subst hFg
    simp_all only [Polynomial.map_add, left_eq_add, add_zero, right_eq_add, zero_add]
    ext n : 1
    simp_all only [coeff_add, coeff_map, coe_evalRingHom, eq_intCast, coe_mapRingHom, eval_intCast_map, Int.cast_eq]
  · subst hFg
    simp_all only [map_monomial, coe_evalRingHom, eq_intCast, coe_mapRingHom, eval_intCast_map, Int.cast_eq]

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/IntegralModelExists.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial

theorem integral_model_exists
    (f : Polynomial (Polynomial ℚ))
    (hf_irr : Irreducible f) (hf_monic : f.Monic) :
    ∃ (F : Polynomial (Polynomial ℤ)),
      F.Monic ∧ F.natDegree = f.natDegree ∧ Irreducible F ∧
      ∀ (t : ℤ) (k : ℕ), 1 ≤ k →
        (∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧
          g ∣ f.map (evalRingHom (↑t : ℚ))) →
        (∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
          g ∣ F.map (evalRingHom t)) := by
  by_contra h_contra

  obtain ⟨D, hD_pos, hD_clears⟩ := exists_common_denominator f
  set g := f.scaleRoots (C (D : ℚ)) with hg_def
  have hg_monic : g.Monic := by
    rw [Monic, leadingCoeff, natDegree_scaleRoots]
    simp_all
  have hg_integral : ∀ i, ∃ b : Polynomial ℤ, g.coeff i = b.map (Int.castRingHom ℚ) :=
    scaleRoots_integral_coeffs f hf_monic D hD_pos hD_clears
  have hg_irreducible : Irreducible g :=
    scaleRoots_unit_irreducible f (C (D : ℚ))
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne'))) hf_irr
  obtain ⟨F, hF_map⟩ := lift_integral_poly g hg_integral
  have hF_monic : F.Monic := by
    rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some]
    any_goals exact F.natDegree
    · have hF_leading_coeff : (F.coeff F.natDegree).map (Int.castRingHom ℚ) = 1 := by
        convert hg_monic.leadingCoeff using 1
        rw [← hF_map, leadingCoeff_map_of_leadingCoeff_ne_zero]
        · trivial
        · intro h
          simp_all [ext_iff]
          have hF_lead_zero : F.leadingCoeff = 0 := ext h
          specialize hF_map (natDegree f) 0
          simp_all [coeff_natDegree]
      apply map_injective (Int.castRingHom ℚ) Int.cast_injective
      simpa using hF_leading_coeff
    · rw [degree_eq_natDegree]
      rw [eq_comm] at hF_map
      simp_all [↓existsAndEq, g]
      apply Aesop.BuiltinRules.not_intro
      intro a
      subst a
      simp_all only [Polynomial.map_zero, not_monic_zero]
  have hF_irreducible : Irreducible F :=
    hF_monic.irreducible_of_irreducible_map (mapRingHom (Int.castRingHom ℚ)) F
      (by rwa [hF_map])
  have hF_deg : F.natDegree = f.natDegree := by
    have hF_deg_g : F.natDegree = g.natDegree := by
      rw [← hF_map, natDegree_map_of_leadingCoeff_ne_zero]
      simp_all
    rw [hF_deg_g, natDegree_scaleRoots]
  have hF_factor : ∀ t : ℤ, ∀ k : ℕ, 1 ≤ k →
      (∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧ g ∣ (f.map (evalRingHom (t : ℚ)))) →
      ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧ g ∣ F.map (evalRingHom t) := by
    intros t k hk h_factor
    obtain ⟨g_factor, hg_factor_deg, hg_factor_monic, hg_factor_dvd⟩ := h_factor
    have hg_factor_scale : g_factor.scaleRoots (D : ℚ) ∣ (F.map (evalRingHom t)).map (Int.castRingHom ℚ) := by
      have hg_factor_scale_f : g_factor.scaleRoots (D : ℚ) ∣ (f.map (evalRingHom (t : ℚ))).scaleRoots (D : ℚ) := by
        obtain ⟨q, hq⟩ := hg_factor_dvd
        refine ⟨q.scaleRoots (D : ℚ), ?_⟩
        rw [hq]
        exact mul_scaleRoots_of_noZeroDivisors _ _ _
      convert hg_factor_scale_f using 1
      convert specialize_scaleRoots_comm f hf_monic (D : ℚ) t using 1
      exact lift_specialize_comm F g hF_map t
    have hFt_monic : (F.map (evalRingHom t)).Monic := hF_monic.map _
    have hgs_monic : (g_factor.scaleRoots (D : ℚ)).Monic := by
      rw [Monic, leadingCoeff_scaleRoots]
      trivial
    obtain ⟨g', hg'_monic, hg'_map, hg'_deg⟩ :=
      monic_int_factor_of_monic_int_dvd' hFt_monic hgs_monic hg_factor_scale
    refine ⟨g', ?_, hg'_monic, ?_⟩
    · rw [hg'_deg, natDegree_scaleRoots, hg_factor_deg]
    · rw [← map_dvd_map (Int.castRingHom ℚ)]
      · simp_all
      · exact Int.cast_injective
      · exact hg'_monic
  exact h_contra ⟨F, hF_monic, hF_deg, hF_irreducible, hF_factor⟩

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/ResolventConstruction.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial

namespace ResolventConstruction

def wval {A : Type*} [CommRing A] (k : ℕ) (lam : Fin k → ℤ) (s : Multiset A) : A :=
  ∑ j : Fin k, (lam j : A) * s.esymm (↑j + 1)

def resolventProduct {A : Type*} [CommRing A] (k : ℕ) (lam : Fin k → ℤ)
    (r : Multiset A) : Polynomial A :=
  ((r.powersetCard k).map (fun s ↦ Polynomial.X - Polynomial.C (wval k lam s))).prod

lemma resolventProduct_monic {A : Type*} [CommRing A] (k : ℕ) (lam : Fin k → ℤ)
    (r : Multiset A) : (resolventProduct k lam r).Monic := by
  apply Polynomial.monic_multiset_prod_of_monic
  exact fun _ _ ↦ Polynomial.monic_X_sub_C _

lemma resolventProduct_natDegree {A : Type*} [CommRing A] [Nontrivial A] (k : ℕ)
    (lam : Fin k → ℤ) (r : Multiset A) :
    (resolventProduct k lam r).natDegree = (r.powersetCard k).card := by
  unfold resolventProduct
  rw [Polynomial.natDegree_multiset_prod_of_monic]
  · simp [Multiset.map_map, Function.comp_def, Polynomial.natDegree_X_sub_C]
  · intro f hf
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hf
    exact Polynomial.monic_X_sub_C _

lemma two_le_natDegree_choose {d k : ℕ} (hk : 1 ≤ k) (hk' : k < d) : 2 ≤ d.choose k := by
  induction hk' <;> simp_all
  exact le_trans ‹_› (Nat.choose_le_succ _ _)

lemma esymm_map_ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (s : Multiset A) (n : ℕ) : (s.map φ).esymm n = φ (s.esymm n) := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map]
  induction' (Multiset.powersetCard n s) using Multiset.induction_on with a s ih <;> simp_all [map_multiset_prod]

lemma wval_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℕ) (lam : Fin k → ℤ)
    (s : Multiset A) : φ (wval k lam s) = wval k lam (s.map φ) := by
  unfold wval
  simp [*]
  apply Finset.sum_congr rfl
  intro j _
  rw [esymm_map_ringHom]

lemma resolventProduct_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℕ)
    (lam : Fin k → ℤ) (r : Multiset A) :
    (resolventProduct k lam r).map φ = resolventProduct k lam (r.map φ) := by

  simp [resolventProduct, Polynomial.map_multiset_prod, Multiset.map_map,
    Multiset.powersetCard_map, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp [wval_map]

lemma resolventProduct_univ_isSymmetric (d k : ℕ) (lam : Fin k → ℤ) (i : ℕ) :
    ((resolventProduct k lam
      (Finset.univ.val.map (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ))).coeff i).IsSymmetric := by
  intro σ
  simp [resolventProduct]

  have h_symm :
      (MvPolynomial.rename σ).toRingHom ((resolventProduct k lam
          (Multiset.map (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) Finset.univ.val)).coeff i) =
        ((resolventProduct k lam
          (Multiset.map (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ) Finset.univ.val)).map
            (MvPolynomial.rename σ).toRingHom).coeff i := by
    rw [Polynomial.coeff_map]
  convert h_symm using 1
  · unfold resolventProduct
    simp
  · rw [resolventProduct_map]
    rw [show (Multiset.map (⇑ (MvPolynomial.rename ⇑σ).toRingHom)
        (Multiset.map MvPolynomial.X Finset.univ.val)) =
        Multiset.map MvPolynomial.X (Finset.univ.val.map σ) from ?_]
    · simp [resolventProduct]
    · simp
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      have h_perm : List.Perm (List.map (fun x ↦ σ x) (List.finRange d)) (List.finRange d) := by
        grind only [Equiv.Perm.map_finRange_perm]
      convert h_perm.map _ using 1
      simp [Function.comp]

lemma exists_esymm_lift (d : ℕ) (U : Polynomial (MvPolynomial (Fin d) ℤ))
    (hU : ∀ i, (U.coeff i).IsSymmetric) :
    ∃ Uhat : Polynomial (MvPolynomial (Fin d) ℤ),
      Uhat.map ((MvPolynomial.aeval
        (fun i : Fin d ↦ MvPolynomial.esymm (Fin d) ℤ (↑i + 1))).toRingHom) = U := by

  have h_coeff : ∀ i, ∃ p : Polynomial (MvPolynomial (Fin d) ℤ),
      Polynomial.map (MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.esymm (Fin d) ℤ (i.val + 1))).toRingHom p =
        Polynomial.C (U.coeff i) := by
    intro i
    have := hU i
    obtain ⟨p, hp⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (show Fintype.card (Fin d) ≤ d by simp) ⟨U.coeff i, this⟩
    use Polynomial.C p
    convert congr_arg Subtype.val hp using 1
    simp [MvPolynomial.esymmAlgHom_apply]
  choose p hp using h_coeff
  use ∑ i ∈ U.support, Polynomial.monomial i ((p i).coeff 0)
  ext i
  simp [Polynomial.coeff_monomial]
  split_ifs with h <;> simp_all [Polynomial.ext_iff]

lemma exists_fin_map_eq {A : Type*} (r : Multiset A) (n : ℕ) (h : r.card = n) :
    ∃ ρ : Fin n → A, Finset.univ.val.map ρ = r := by
  rcases r with ⟨l⟩
  simp_all
  refine ⟨fun i ↦ l.get ⟨i, by linarith [Fin.is_lt i]⟩, ?_⟩
  rw [List.ofFn_eq_map]
  subst h
  simp_all only [Fin.eta, List.get_eq_getElem, List.map_getElem_finRange, List.Perm.refl]

lemma resolvent_identity (F : Polynomial (Polynomial ℤ)) (hF : F.Monic)
    (k : ℕ) (lam : Fin k → ℤ) :
    ∃ P : Polynomial (Polynomial ℤ),
      ∀ {A : Type} [Field A] (ev : Polynomial ℤ →+* A),
        (F.map ev).natDegree = F.natDegree →
        (F.map ev).roots.card = F.natDegree →
        P.map ev = resolventProduct k lam (F.map ev).roots := by
  by_contra! h_contra

  set d := F.natDegree with hd
  set R : Multiset (MvPolynomial (Fin d) ℤ) := Finset.univ.val.map (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℤ)
  set U : Polynomial (MvPolynomial (Fin d) ℤ) := resolventProduct k lam R
  have hU : ∀ i : ℕ, (U.coeff i).IsSymmetric := by
    apply resolventProduct_univ_isSymmetric
  obtain ⟨Uhat, hUhat⟩ := exists_esymm_lift d U hU

  set eVals : Fin d → ℤ[X] := fun i ↦ (-1 : ℤ[X]) ^ (i.val + 1) * (F.coeff (d - (i.val + 1)))
  set cval : MvPolynomial (Fin d) ℤ →+* ℤ[X] := (MvPolynomial.aeval eVals).toRingHom
  set P : Polynomial ℤ[X] := Uhat.map cval
  have hP : ∀ {A : Type} [Field A] (ev : ℤ[X] →+* A), (F.map ev).natDegree = d →
      (F.map ev).roots.card = d → (P.map ev) = resolventProduct k lam (F.map ev).roots := by
    intros A _ ev hdeg hcard
    set p : Polynomial A := F.map ev
    set r : Multiset A := p.roots
    obtain ⟨ρ, hρ⟩ := exists_fin_map_eq r d hcard
    set aρ : MvPolynomial (Fin d) ℤ →+* A := (MvPolynomial.aeval ρ).toRingHom
    have h_ring_hom : ev.comp cval =
        aρ.comp ((MvPolynomial.aeval (fun i : Fin d ↦ MvPolynomial.esymm (Fin d) ℤ (i.val + 1))).toRingHom) := by
      ext i
      · simp [cval, aρ]
      · have h_vieta : p.coeff (d - (i.val + 1)) = 1 * (-1 : A) ^ (i.val + 1) * r.esymm (i.val + 1) := by
          have h_vieta_i : p = Polynomial.C (p.leadingCoeff) *
              Multiset.prod (Multiset.map (fun x ↦ Polynomial.X - Polynomial.C x) r) := by
            convert Polynomial.Splits.eq_prod_roots _
            rw [Polynomial.splits_iff_card_roots]
            grind
          conv_lhs => rw [h_vieta_i]
          rw [Polynomial.coeff_C_mul, Multiset.prod_X_sub_C_coeff]
          · have hid : i.val + 1 ≤ d := by linarith [Fin.is_lt i]
            rw [hcard, Nat.sub_sub_self hid]
            ring_nf
            rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero] <;> norm_num [hF]
          · exact hcard.symm ▸ Nat.sub_le _ _
        simp +zetaDelta at *
        rw [h_vieta, mul_left_comm]
        rw [← hρ]
        norm_num [MvPolynomial.aeval_esymm_eq_multiset_esymm]
        ring_nf
        norm_num [pow_mul']
    convert congr_arg (Polynomial.map aρ) hUhat using 1
    · rw [Polynomial.map_map]
      rw [h_ring_hom, Polynomial.map_map]
    · rw [← hρ, resolventProduct_map]
      simp +zetaDelta at *
      congr! 2
      apply List.ext_get
      · simp
      · simp [Function.comp]
  apply absurd (h_contra P)
  push_neg
  tauto

lemma exists_resolvent_poly (F : Polynomial (Polynomial ℤ)) (hF : F.Monic)
    (k : ℕ) (lam : Fin k → ℤ) :
    ∃ P : Polynomial (Polynomial ℤ), P.Monic ∧ P.natDegree = F.natDegree.choose k ∧
      ∀ {A : Type} [Field A] (ev : Polynomial ℤ →+* A),
        (F.map ev).natDegree = F.natDegree →
        (F.map ev).roots.card = F.natDegree →
        P.map ev = resolventProduct k lam (F.map ev).roots := by

  obtain ⟨P, hP⟩ := resolvent_identity F hF k lam
  refine ⟨P, ?_, ?_, hP⟩
  ·
    set A := FractionRing (Polynomial ℤ)
    obtain ⟨ev,hev⟩ : ∃ ev : Polynomial ℤ →+* AlgebraicClosure A, Function.Injective ev := by
      exact ⟨(algebraMap A (AlgebraicClosure A)).comp (algebraMap (Polynomial ℤ) A),
        (algebraMap A (AlgebraicClosure A)).injective.comp (IsFractionRing.injective _ _)⟩
    have hP_monic : (P.map ev).Monic := by
      have hRP_monic : (resolventProduct k lam (map ev F).roots).Monic :=
        resolventProduct_monic k lam (map ev F).roots
      have hcard : (map ev F).Splits := IsAlgClosed.splits _
      rw [Polynomial.splits_iff_card_roots] at hcard
      simp_all
    rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective hev] at hP_monic
    simp_all only [Monic.natDegree_map, forall_const, A]
    apply hev
    simp_all only [map_one]
  · obtain ⟨A, hA⟩ : ∃ A : Type, ∃ (inst : Field A), ∃ (ev : Polynomial ℤ →+* A),
        Function.Injective ev ∧ (F.map ev).natDegree = F.natDegree ∧
          (F.map ev).roots.card = F.natDegree := by
      obtain ⟨A, hA⟩ : ∃ A : Type, ∃ (inst : Field A), ∃ (ev : Polynomial ℤ →+* A),
          Function.Injective ev ∧ (F.map ev).Splits := by
        use AlgebraicClosure (FractionRing (Polynomial ℤ))
        refine ⟨inferInstance,
          (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))).comp
            (algebraMap (Polynomial ℤ) (Polynomial ℤ)) |> RingHom.comp
            (algebraMap (FractionRing (Polynomial ℤ)) (AlgebraicClosure (FractionRing (Polynomial ℤ)))),
          ?_, ?_⟩
        · intro x y hxy
          simpa using hxy
        · exact IsAlgClosed.splits _
      obtain ⟨inst, ev, hev₁, hev₂⟩ := hA
      use A, inst, ev
      simp_all [Polynomial.splits_iff_card_roots]
    obtain ⟨inst, ev, hev, hF₁, hF₂⟩ := hA
    specialize hP ev hF₁ hF₂
    replace hP := congr_arg Polynomial.natDegree hP
    simp_all
    rw [← hF₂, resolventProduct_natDegree] at *
    rw [← Polynomial.natDegree_map_eq_of_injective hev]
    simp_all

lemma exists_esymm_notMem {K L : Type} [Field K] [Field L] [Algebra K L]
    (f : Polynomial K) (hf_irr : Irreducible f) (hf_monic : f.Monic)
    (hsplit : (f.map (algebraMap K L)).roots.card = f.natDegree)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < f.natDegree)
    (s : Multiset L) (hs : s ∈ (f.map (algebraMap K L)).roots.powersetCard k) :
    ∃ j : Fin k, s.esymm (↑j + 1) ∉ Set.range (algebraMap K L) := by
  by_contra! h_contra
  obtain ⟨gK, hgK⟩ : ∃ gK : Polynomial K, gK.Monic ∧
      gK.map (algebraMap K L) = Multiset.prod (s.map (fun β ↦ Polynomial.X - Polynomial.C β)) ∧
        gK.natDegree = k := by
    have h_deg : ∃ gK : Polynomial K,
        gK.map (algebraMap K L) = Multiset.prod (s.map (fun β ↦ Polynomial.X - Polynomial.C β)) ∧
          gK.natDegree = k := by
      have h_map : ∃ gK : Polynomial K,
          gK.map (algebraMap K L) = Multiset.prod (s.map (fun β ↦ Polynomial.X - Polynomial.C β)) := by
        have h_coeff : ∀ j : ℕ, j ≤ k →
            (Multiset.prod (s.map (fun β ↦ Polynomial.X - Polynomial.C β))).coeff j ∈ Set.range (algebraMap K L) := by
          intro j hj
          have hcard : s.card = k := (Multiset.mem_powersetCard.mp hs).2
          rw [Multiset.prod_X_sub_C_coeff s (by rw [hcard]; exact hj), hcard]
          by_cases hj' : j = k
          · subst hj'
            exact ⟨1, by simp [Multiset.esymm]⟩
          · obtain ⟨y, hy⟩ := h_contra ⟨k - j - 1, by omega⟩
            have hkj : k - j - 1 + 1 = k - j := by omega
            refine ⟨(-1) ^ (k - j) * y, ?_⟩
            simp only [map_mul, map_pow, map_neg, map_one]
            rw [hy]
            simp [hkj]
        choose! g hg using h_coeff
        use ∑ j ∈ Finset.range (k + 1), g j • Polynomial.X ^ j
        ext j
        simp [Polynomial.coeff_X_pow]
        split_ifs <;> simp_all [Polynomial.coeff_eq_zero_of_natDegree_lt]
      obtain ⟨gK, hgK⟩ := h_map
      use gK
      have := congr_arg Polynomial.natDegree hgK
      rw [Polynomial.natDegree_map, Polynomial.natDegree_multiset_prod] at this <;> simp_all
      exact fun x hx ↦ Polynomial.X_sub_C_ne_zero x
    obtain ⟨gK, hgK₁, hgK₂⟩ := h_deg
    use gK
    simp_all [Polynomial.Monic.def]
    replace hgK₁ := congr_arg Polynomial.leadingCoeff hgK₁
    simp_all [Polynomial.leadingCoeff_multiset_prod]
  have h_div : gK ∣ f := by
    have h_div_prod : Multiset.prod (s.map (fun β ↦ Polynomial.X - Polynomial.C β)) ∣
        Polynomial.map (algebraMap K L) f := by
      apply dvd_trans (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map <| Multiset.mem_powersetCard.mp hs |>.1))
      exact Polynomial.prod_multiset_X_sub_C_dvd (Polynomial.map (algebraMap K L) f)
    rw [← Polynomial.map_dvd_map' (algebraMap K L)]
    simp_all
  obtain ⟨q, rfl⟩ := h_div
  simp_all [irreducible_mul_iff]
  cases hf_irr <;> simp_all [Polynomial.natDegree_mul', Polynomial.Monic.def]
  · rw [Polynomial.isUnit_iff] at *
    rename_i h
    simp_all only [isUnit_iff_ne_zero, ne_eq]
    obtain ⟨left, right⟩ := hgK
    obtain ⟨left_1, right_1⟩ := hs
    obtain ⟨left_2, right_2⟩ := h
    obtain ⟨left_3, right⟩ := right
    obtain ⟨w, h⟩ := right_2
    obtain ⟨left_4, right_2⟩ := h
    subst right_1 right_2
    simp_all only [leadingCoeff_C, map_one, natDegree_one, lt_self_iff_false]
  · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit (by tauto)) (by linarith)

lemma exists_generic_lam {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
    (f : Polynomial K) (hf_irr : Irreducible f) (hf_monic : f.Monic)
    (hsplit : (f.map (algebraMap K L)).roots.card = f.natDegree)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < f.natDegree) :
    ∃ lam : Fin k → ℤ, ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k,
      wval k lam s ∉ Set.range (algebraMap K L) := by

  set M := Fin k → ℚ

  have h_linear_maps : ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k, ∃ Φ_s : M →ₗ[ℚ] L,
      ∀ μ : M, Φ_s μ = ∑ j : Fin k, algebraMap ℚ L (μ j) * s.esymm (↑j + 1) := by
    intro s hs
    refine ⟨{ toFun := fun μ ↦ ∑ j : Fin k, algebraMap ℚ L (μ j) * s.esymm (j.val + 1)
              map_add' := ?_, map_smul' := ?_ }, ?_⟩
    all_goals norm_num [Finset.sum_add_distrib, Finset.mul_sum _ _ _, mul_assoc, mul_left_comm, Algebra.smul_def]
    · simp +zetaDelta at *
      intro x y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp +zetaDelta at *
      intro m x
      apply Finset.sum_congr rfl
      intro j _
      ring
  choose! Φ hΦ using h_linear_maps

  obtain ⟨μ, hμ⟩ : ∃ μ : M, ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k,
      Φ s μ ∉ Set.range (algebraMap K L) := by
    have h_sub_family : ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k,
        ∃ p : Submodule ℚ M, p ≠ ⊤ ∧ ∀ μ : M, μ ∈ p ↔ Φ s μ ∈ Set.range (algebraMap K L) := by
      intro s hs
      obtain ⟨p, hp⟩ : ∃ p : Submodule ℚ M, ∀ μ : M, μ ∈ p ↔ Φ s μ ∈ Set.range (algebraMap K L) := by
        have h_span : ∃ p : Submodule ℚ L, ∀ x : L, x ∈ p ↔ x ∈ Set.range (algebraMap K L) := by
          refine ⟨Submodule.span ℚ (Set.range (algebraMap K L)), ?_⟩
          intro x
          constructor
          · intro hx
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
            obtain ⟨c, rfl⟩ := hx
            simp [Finsupp.sum]
            use ∑ x ∈ c.support, c x • x
            simp [Algebra.smul_def]
            simp [Rat.smul_def]
          · intro hx
            exact Submodule.subset_span hx
        use Submodule.comap (Φ s) h_span.choose
        intro μ
        simpa using h_span.choose_spec (Φ s μ)
      have := exists_esymm_notMem f hf_irr hf_monic hsplit k hk hk' s hs
      simp_all [Submodule.eq_top_iff']
      refine ⟨p, ?_, hp⟩
      obtain ⟨j, hj⟩ := this
      use fun i ↦ if i = j then 1 else 0
      simp_all
      simp_all [Finset.sum_eq_single j]
    choose! p hp₁ hp₂ using h_sub_family
    have h_exists_mu : ∃ μ : M, ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k, μ ∉ p s := by
      have h_avoid : ∀ (S : Finset (Multiset L)), (∀ s ∈ S, p s ≠ ⊤) → ∃ μ : M, ∀ s ∈ S, μ ∉ p s := by
        intros S hS
        convert Submodule.exists_forall_notMem_of_forall_ne_top (fun s : S ↦ p s) (fun s ↦ hS s s.2) using 1
        simp
      convert h_avoid (Multiset.toFinset (Multiset.powersetCard k (map (algebraMap K L) f |> Polynomial.roots))) _
      · grind +splitImp
      · exact Classical.decEq _
      · grind
    exact ⟨h_exists_mu.choose, fun s hs ↦ fun h ↦ h_exists_mu.choose_spec s hs <| hp₂ s hs _ |>.2 h⟩

  obtain ⟨n, hn_ne_zero, lam, hlam⟩ : ∃ n : ℤ, n ≠ 0 ∧ ∃ lam : Fin k → ℤ, ∀ j : Fin k, (lam j : ℚ) = n * μ j := by

    obtain ⟨n, hn⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∀ j : Fin k, (μ j).den ∣ n := by
      exact ⟨∏ j, (μ j |> Rat.den),
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr <| Rat.den_nz _,
        fun j ↦ Finset.dvd_prod_of_mem _ <| Finset.mem_univ _⟩
    refine ⟨n, mod_cast hn.1, fun j ↦ (n * μ j |> Rat.num), fun j ↦ ?_⟩
    simp
    obtain ⟨m, hm⟩ := hn.2 j
    simp [hm, mul_assoc, mul_left_comm, Rat.mul_num]

  have h_wval : ∀ s ∈ (f.map (algebraMap K L)).roots.powersetCard k, wval k lam s = (n : L) * Φ s μ := by
    intro s hs
    simp [hΦ s hs, wval, Finset.mul_sum _ _ _]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (lam j : L) = n * μ j from mod_cast hlam j]
    ring
  refine ⟨lam, fun s hs ↦ ?_⟩
  contrapose! hμ
  obtain ⟨x, hx⟩ := hμ
  refine ⟨s, hs, ⟨x / n, ?_⟩⟩
  simp_all [mul_comm, div_eq_mul_inv]

lemma isRoot_resolventProduct_of_mem {A : Type*} [CommRing A] (k : ℕ) (lam : Fin k → ℤ)
    (r : Multiset A) {s : Multiset A} (hs : s ∈ r.powersetCard k) :
    (resolventProduct k lam r).IsRoot (wval k lam s) := by
  unfold resolventProduct
  simp [Polynomial.eval_multiset_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨s, hs, sub_self _⟩)

lemma exists_mem_of_isRoot_resolventProduct {A : Type*} [CommRing A] [IsDomain A] (k : ℕ)
    (lam : Fin k → ℤ) (r : Multiset A) {a : A}
    (ha : (resolventProduct k lam r).IsRoot a) :
    ∃ s ∈ r.powersetCard k, wval k lam s = a := by
  simp_all [resolventProduct, Polynomial.eval_multiset_prod]
  exact ⟨ha.choose, ha.choose_spec.1, (sub_eq_zero.mp ha.choose_spec.2).symm⟩

lemma esymm_roots_map_mem_range {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    (φ : R →+* A) (g : Polynomial R) (hg : g.Monic)
    (hcard : (g.map φ).roots.card = g.natDegree) (m : ℕ) :
    (g.map φ).roots.esymm m ∈ Set.range φ := by
  by_cases hm : m ≤ g.natDegree
  · have h_coeff : Polynomial.coeff (Polynomial.map φ g) (Polynomial.natDegree g - m) =
        (-1 : A) ^ m * (Polynomial.roots (Polynomial.map φ g)).esymm m := by
      convert Polynomial.coeff_eq_esymm_roots_of_card
        (show Multiset.card (Polynomial.roots (Polynomial.map φ g)) =
          Polynomial.natDegree (Polynomial.map φ g) from ?_) ?_ using 1
      · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] <;> simp_all [Polynomial.Monic.def]
        rw [Nat.sub_sub_self hm, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero] <;> simp_all
      · rw [hcard, Polynomial.natDegree_map_of_leadingCoeff_ne_zero]
        simp_all
      · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] <;> simp_all
    use (-1 : R) ^ m * g.coeff (Polynomial.natDegree g - m)
    by_cases h : Even m <;> simp_all
  · have hm' : m > Multiset.card (Polynomial.roots (g.map φ)) := hcard.symm ▸ not_le.mp hm
    simp [Multiset.esymm, hm']
    exact ⟨0, map_zero φ⟩

lemma wval_roots_map_mem_range {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    (φ : R →+* A) (g : Polynomial R) (hg : g.Monic)
    (hcard : (g.map φ).roots.card = g.natDegree) (k : ℕ) (lam : Fin k → ℤ) :
    wval k lam (g.map φ).roots ∈ Set.range φ := by
  have h : wval k lam (g.map φ).roots ∈ φ.range := by
    unfold wval
    exact Subring.sum_mem φ.range fun j _ ↦
      Subring.mul_mem φ.range ⟨(lam j : R), by simp⟩
        (esymm_roots_map_mem_range φ g hg hcard (j + 1))
  exact h

end ResolventConstruction

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/SmoothRootBranches.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial Filter Topology Set

namespace SmoothRootBranches

variable (Q : ℝ → Polynomial ℝ)

noncomputable def realRootFinset (x : ℝ) : Finset ℝ := (Q x).roots.toFinset

noncomputable def nRealRoots (x : ℝ) : ℕ := (realRootFinset Q x).card

variable {Q}

lemma mem_realRootFinset {x y : ℝ} (hQ : Q x ≠ 0) :
    y ∈ realRootFinset Q x ↔ (Q x).eval y = 0 := by
  simp only [realRootFinset, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]

lemma eval_derivative_ne_zero_of_separable {p : Polynomial ℝ} (hsep : p.Separable) {y : ℝ}
    (hy : p.eval y = 0) : p.derivative.eval y ≠ 0 := by
  have h := hsep.aeval_derivative_ne_zero (x := y)
    (by simpa [aeval_def, eval_map] using hy)
  simpa [aeval_def, eval_map] using h

lemma local_branch_of_simple
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (x₀ y₀ : ℝ) (hroot : (Q x₀).eval y₀ = 0)
    (hsimple : (Q x₀).derivative.eval y₀ ≠ 0) :
    ∃ φ : ℝ → ℝ, φ x₀ = y₀ ∧ ContDiffAt ℝ ⊤ φ x₀ ∧
      ∀ᶠ x : ℝ in nhds x₀, (Q x).eval (φ x) = 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (Q p.1).eval p.2
  have hF : HasFDerivAt F (fderiv ℝ F (x₀, y₀)) (x₀, y₀) :=
    DifferentiableAt.hasFDerivAt (hsmooth.contDiffAt.differentiableAt (by norm_num))
  have hF_contDiff : ContDiffAt ℝ ⊤ F (x₀, y₀) := hsmooth.contDiffAt
  have hcomp : HasFDerivAt (fun t => F (x₀, t)) (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ) y₀ :=
    hF.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  have hL1 : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ) 1 = (Q x₀).derivative.eval y₀ := by
    rw [← Polynomial.deriv, ← hcomp.hasDerivAt.deriv]
  have if₂ : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hsimple), ?_⟩
    apply ContinuousLinearMap.ext_ring
    rw [hL1]
    simp [ContinuousLinearEquiv.unitsEquivAut]
  have pn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hF_contDiff.implicitFunction pn if₂, ?_, ?_, ?_⟩
  · exact hF_contDiff.implicitFunction_apply_self pn if₂
  · exact hF_contDiff.contDiffAt_implicitFunction pn if₂
  · filter_upwards [hF_contDiff.eventually_apply_implicitFunction pn if₂] with x hx
    exact hx.trans hroot

lemma local_unique_of_simple
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (x₀ y₀ : ℝ) (hsimple : (Q x₀).derivative.eval y₀ ≠ 0) :
    ∃ (u v : Set ℝ), u ∈ nhds x₀ ∧ v ∈ nhds y₀ ∧
      ∀ x ∈ u, ∀ y₁ ∈ v, ∀ y₂ ∈ v, (Q x).eval y₁ = 0 → (Q x).eval y₂ = 0 → y₁ = y₂ := by

  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ x y, abs (x - x₀) < δ → abs (y - y₀) < δ → (Q x).derivative.eval y ≠ 0 := by
    have h_deriv_cont : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ (Q p.1).eval y) p.2) := by
      apply_rules [ContDiff.fderiv_apply]
      any_goals exact le_top
      · exact hsmooth.comp (contDiff_fst.fst.prodMk contDiff_snd)
      · exact contDiff_snd
      · exact contDiff_const
    have h_cont_diff : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (Q p.1).derivative.eval p.2) := by
      convert h_deriv_cont using 1
      ext
      simp [Polynomial.derivative_eval]
    have h_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (Q p.1).derivative.eval p.2) (x₀, y₀) :=
      h_cont_diff.continuous.continuousAt
    have := Metric.continuousAt_iff.mp h_cont
    obtain ⟨δ, hδ⟩ := this (|eval y₀ (derivative (Q x₀))|) (abs_pos.mpr hsimple)
    refine ⟨δ, hδ.1, fun x y hx hy ↦ ?_⟩
    cases abs_cases (eval y₀ (derivative (Q x₀))) <;>
      linarith [abs_lt.mp (hδ.2 (show dist (x, y) (x₀, y₀) < δ from max_lt hx hy))]
  refine ⟨Metric.ball x₀ δ, Metric.ball y₀ δ, Metric.ball_mem_nhds _ hδ_pos, Metric.ball_mem_nhds _ hδ_pos, ?_⟩
  intro x hx y₁ hy₁ y₂ hy₂ h₁ h₂
  contrapose! hδ

  obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo (min y₁ y₂) (max y₁ y₂), deriv (fun y ↦ (Q x).eval y) c = 0 := by
    apply_mod_cast exists_deriv_eq_zero
    · grind
    · exact Continuous.continuousOn (Polynomial.continuous _)
    · cases le_total y₁ y₂ <;> simp_all
  simp_all [Polynomial.derivative_eval]
  refine ⟨x, hx, c, abs_lt.mpr ⟨?_, ?_⟩, hc.2⟩ <;>
    cases hc.1.1 <;> cases hc.1.2 <;> linarith [abs_lt.mp hy₁, abs_lt.mp hy₂]

lemma coeff_continuous
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2)) (k : ℕ) :
    Continuous (fun x ↦ (Q x).coeff k) := by
  have h_two_var : ∀ p : ℕ,
      ContDiff ℝ ⊤ (fun p' : ℝ × ℝ ↦ Polynomial.eval p'.2 (Polynomial.derivative^[p] (Q p'.1))) := by
    intro p
    induction' p with p ih <;> simp_all [Function.iterate_succ_apply']
    have h_eval_cont : ContDiff ℝ ⊤
        (fun p' : ℝ × ℝ ↦ deriv (fun y ↦ Polynomial.eval y (Polynomial.derivative^[p] (Q p'.1))) p'.2) := by
      apply_rules [ContDiff.fderiv_apply, ih]
      · exact ih.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2)) (contDiff_fst.fst.prodMk contDiff_snd)
      · exact contDiff_snd
      · fun_prop
      · norm_num at *
    convert h_eval_cont using 1
    ext
    simp [Polynomial.derivative_eval]
  have h_coeff_cont : ∀ p : ℕ,
      ContDiff ℝ ⊤ (fun x ↦ Polynomial.eval 0 (Polynomial.derivative^[p] (Q x))) :=
    fun p ↦ (h_two_var p).comp (contDiff_id.prodMk contDiff_const)
  convert (h_coeff_cont k).continuous.div_const k.factorial using 1
  ext x
  rw [eq_div_iff (by positivity)]
  simp [Polynomial.eval, Polynomial.coeff_iterate_derivative]
  rw [mul_comm, Nat.descFactorial_self]

lemma exists_uniform_root_bound (d : ℕ) (hd : 1 ≤ d)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (x₀ : ℝ) :
    ∃ (M : ℝ) (u : Set ℝ), u ∈ nhds x₀ ∧
      ∀ x ∈ u, ∀ y : ℝ, (Q x).eval y = 0 → |y| ≤ M := by

  set B : ℝ → ℝ := fun x ↦ 1 + ∑ i ∈ Finset.range d, abs ((Q x).coeff i)

  obtain ⟨M, u, hu⟩ : ∃ M u, u ∈ nhds x₀ ∧ ∀ x ∈ u, B x ≤ M := by
    have hB_cont : Continuous B := by
      refine continuous_const.add (continuous_finset_sum _ fun i hi ↦ ?_)
      exact Continuous.abs (coeff_continuous hsmooth i)
    exact ⟨B x₀ + 1, { x | B x < B x₀ + 1 },
      hB_cont.continuousAt.eventually (gt_mem_nhds <| lt_add_one _), fun x hx ↦ le_of_lt hx⟩
  refine ⟨M, u, hu.1, fun x hx y hy ↦ ?_⟩
  by_cases hy_abs : |y| > 1
  ·
    have h_bound : |y|^d ≤ ∑ i ∈ Finset.range d, |(Q x).coeff i| * |y|^i := by
      have h_abs_bound : |y|^d ≤ |∑ i ∈ Finset.range d, (Q x).coeff i * y^i| := by
        rw [Polynomial.eval_eq_sum_range] at hy
        simp_all [Finset.sum_range_succ]
        simp_all [add_eq_zero_iff_eq_neg, Polynomial.Monic.def, Polynomial.leadingCoeff]
      exact h_abs_bound.trans (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun i hi ↦ by rw [abs_mul, abs_pow]))

    have h_factor : |y|^d ≤ (∑ i ∈ Finset.range d, |(Q x).coeff i|) * |y|^(d-1) := by
      refine h_bound.trans ?_
      rw [Finset.sum_mul _ _ _]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hy_abs.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
    rcases d <;> simp_all [pow_succ']
    nlinarith [hu.2 x hx, pow_pos (zero_lt_one.trans hy_abs) ‹_›,
      show ∑ i ∈ Finset.range (‹_› + 1), |(Q x).coeff i| ≤ M - 1 by linarith [hu.2 x hx]]
  · linarith [hu.2 x hx,
      show 0 ≤ ∑ i ∈ Finset.range d, |(Q x).coeff i| from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]

lemma roots_near_roots (d : ℕ) (hd : 1 ≤ d)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ nhds x₀, ∀ x ∈ u, ∀ y : ℝ, (Q x).eval y = 0 →
      ∃ y₀ : ℝ, (Q x₀).eval y₀ = 0 ∧ |y - y₀| < ε := by

  obtain ⟨M, u₁, hu₁⟩ : ∃ M u₁, u₁ ∈ nhds x₀ ∧ ∀ x ∈ u₁, ∀ y : ℝ, eval y (Q x) = 0 → abs y ≤ M :=
    exists_uniform_root_bound d hd hmonic hdeg hsmooth x₀

  set K := {t : ℝ | t ∈ Set.Icc (-M) M ∧ ∀ y₀ ∈ realRootFinset Q x₀, ε ≤ |t - y₀|}
  have hK_compact : IsCompact K := by
    apply (CompactIccSpace.isCompact_Icc (a := -M) (b := M)).of_isClosed_subset
    · refine isClosed_Icc.inter ?_
      have : {t : ℝ | ∀ y₀ ∈ realRootFinset Q x₀, ε ≤ |t - y₀|} =
          ⋂ y₀ ∈ realRootFinset Q x₀, {t : ℝ | ε ≤ |t - y₀|} := by ext; simp
      change IsClosed {t : ℝ | ∀ y₀ ∈ realRootFinset Q x₀, ε ≤ |t - y₀|}
      rw [this]
      exact isClosed_biInter fun y₀ _ ↦ isClosed_le continuous_const (by fun_prop)
    · exact fun x hx ↦ hx.1

  obtain ⟨u₀, v, hu₀, hv, huv⟩ :
      ∃ u₀ v : Set ℝ, IsOpen u₀ ∧ IsOpen v ∧ x₀ ∈ u₀ ∧ K ⊆ v ∧ u₀ ×ˢ v ⊆ {p : ℝ × ℝ | eval p.2 (Q p.1) ≠ 0} := by
    have h_generalized_tube : {x₀} ×ˢ K ⊆ {p : ℝ × ℝ | eval p.2 (Q p.1) ≠ 0} := by
      simp +zetaDelta at *
      simp +contextual [Set.subset_def, mem_realRootFinset (hmonic x₀).ne_zero]
      intro a b ha hb₁ hb₂ hb₃ hb₄
      exact not_lt_of_ge (hb₃ b hb₄) (by simpa [hb₄] using hε)
    have := @generalized_tube_lemma
    specialize this (isCompact_singleton : IsCompact { x₀ }) hK_compact
      (show IsOpen { p : ℝ × ℝ | eval p.2 (Q p.1) ≠ 0 } from
        isOpen_compl_iff.mpr <| isClosed_eq (hsmooth.continuous) continuous_const) h_generalized_tube
    simp_all [Set.subset_def]
  refine ⟨u₀ ∩ u₁, Filter.inter_mem (hu₀.mem_nhds huv.1) hu₁.1, fun x hx y hy ↦ ?_⟩
  contrapose! huv
  simp_all [Set.not_subset]
  exact fun _ _ ↦ ⟨x, y, ⟨hx.1, ‹K ⊆ v›
    ⟨⟨by linarith [abs_le.mp (hu₁.2 x hx.2 y hy)], by linarith [abs_le.mp (hu₁.2 x hx.2 y hy)]⟩,
      fun y₀ hy₀ ↦ huv y₀ <| by simpa using mem_realRootFinset (hmonic x₀).ne_zero |>.1 hy₀⟩⟩, hy⟩

lemma local_root_cover
    (T₀ : ℝ) (d : ℕ)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (hsep : ∀ x, T₀ ≤ x → (Q x).Separable)
    {x₀ : ℝ} (hx₀ : T₀ ≤ x₀) :
    ∃ (m : ℕ) (φ : Fin m → ℝ → ℝ) (s : Set ℝ),
      s ∈ nhdsWithin x₀ (Set.Ici T₀) ∧ x₀ ∈ s ∧ Convex ℝ s ∧
      (∀ i, ContDiffOn ℝ ⊤ (φ i) s) ∧
      (∀ i, ∀ x ∈ s, (Q x).eval (φ i x) = 0) ∧
      (∀ x ∈ s, Function.Injective (fun i => φ i x)) ∧
      (∀ x ∈ s, ∀ y : ℝ, (Q x).eval y = 0 → ∃ i, φ i x = y) := by

  set S := realRootFinset Q x₀ with hS_def
  obtain ⟨y, hy⟩ : ∃ y : Fin (S.card) → ℝ, StrictMono y ∧ S = Finset.image y Finset.univ := by
    use fun i ↦ S.orderEmbOfFin rfl i
    simp [StrictMono]
  have hroots : ∀ i, (Q x₀).eval (y i) = 0 := by
    intro i
    have hmem : y i ∈ S := hy.2.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
    rw [hS_def] at hmem
    exact (mem_realRootFinset (hmonic x₀).ne_zero).1 hmem

  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (S.card) → ℝ → ℝ,
      (∀ i, φ i x₀ = y i) ∧ (∀ i, ContDiffAt ℝ ⊤ (φ i) x₀) ∧ (∀ i, ∀ᶠ x in nhds x₀, (Q x).eval (φ i x) = 0) := by
    have h_local_branch : ∀ i, ∃ φ : ℝ → ℝ,
        φ x₀ = y i ∧ ContDiffAt ℝ ⊤ φ x₀ ∧ ∀ᶠ x in nhds x₀, (Q x).eval (φ x) = 0 := by
      intro i
      apply local_branch_of_simple hsmooth x₀ (y i) (hroots i)
        (eval_derivative_ne_zero_of_separable (hsep x₀ hx₀) (hroots i))
    choose φ h1 h2 h3 using h_local_branch
    exact ⟨φ, h1, h2, h3⟩

  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u : Fin (S.card) → Set ℝ, ∃ v : Fin (S.card) → Set ℝ,
      (∀ i, u i ∈ nhds x₀) ∧ (∀ i, v i ∈ nhds (y i)) ∧
        (∀ i, ∀ x ∈ u i, ∀ y₁ ∈ v i, ∀ y₂ ∈ v i, (Q x).eval y₁ = 0 → (Q x).eval y₂ = 0 → y₁ = y₂) := by
    have h_unique : ∀ i, ∃ u v : Set ℝ, u ∈ nhds x₀ ∧ v ∈ nhds (y i) ∧
        ∀ x ∈ u, ∀ y₁ ∈ v, ∀ y₂ ∈ v, (Q x).eval y₁ = 0 → (Q x).eval y₂ = 0 → y₁ = y₂ := by
      intro i
      apply local_unique_of_simple hsmooth x₀ (y i)
        (eval_derivative_ne_zero_of_separable (hsep x₀ hx₀) (hroots i))
    choose u v hu hv huv using h_unique
    exact ⟨u, v, hu, hv, huv⟩

  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, (∀ i j, i ≠ j → 2 * ε ≤ |y i - y j|) ∧ (∀ i, Metric.ball (y i) ε ⊆ v i) := by

    obtain ⟨ε₁, hε₁_pos, hε₁⟩ : ∃ ε₁ > 0, ∀ i j, i ≠ j → 2 * ε₁ ≤ |y i - y j| := by
      by_cases h_empty : Finset.card (Finset.image
          (fun p : Fin S.card × Fin S.card ↦ |y p.1 - y p.2|)
          (Finset.filter (fun p ↦ p.1 ≠ p.2) (Finset.univ : Finset (Fin S.card × Fin S.card)))) = 0
      · simp at *
        exact ⟨1, zero_lt_one, fun i j hij ↦ False.elim <| hij <| h_empty i j⟩
      · obtain ⟨ε₁, hε₁⟩ :
            ∃ ε₁ ∈ Finset.image (fun p : Fin S.card × Fin S.card ↦ |y p.1 - y p.2|)
                (Finset.filter (fun p ↦ p.1 ≠ p.2) (Finset.univ : Finset (Fin S.card × Fin S.card))),
              ∀ ε ∈ Finset.image (fun p : Fin S.card × Fin S.card ↦ |y p.1 - y p.2|)
                (Finset.filter (fun p ↦ p.1 ≠ p.2) (Finset.univ : Finset (Fin S.card × Fin S.card))), ε₁ ≤ ε := by
          exact ⟨Finset.min' _ <| Finset.card_pos.mp <| Nat.pos_of_ne_zero h_empty,
            Finset.min'_mem _ _, fun ε hε ↦ Finset.min'_le _ _ hε⟩
        simp at *
        refine ⟨ε₁ / 2, half_pos ?_, fun i j hij ↦ by linarith [hε₁.2 _ i j hij rfl]⟩
        obtain ⟨a, b, hab, rfl⟩ := hε₁.1
        exact abs_pos.mpr (sub_ne_zero.mpr <| hy.1.injective.ne hab)

    obtain ⟨ε₂, hε₂_pos, hε₂⟩ : ∃ ε₂ > 0, ∀ i, Metric.ball (y i) ε₂ ⊆ v i := by
      choose ε₂ hε₂ using fun i ↦ Metric.mem_nhds_iff.mp (hv i)
      by_cases h : Finset.Nonempty (Finset.univ : Finset (Fin S.card)) <;> simp_all [Finset.Nonempty]
      · refine ⟨Finset.min' (Finset.univ.image ε₂) ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ h.some)⟩,
          ?_, ?_⟩
        · have := Finset.min'_mem (Finset.univ.image ε₂) ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ h.some)⟩
          simp_all
          obtain ⟨i, hi⟩ := this
          rw [← hi]
          exact (hε₂ i).1
        · exact fun i ↦
            Set.Subset.trans
              (Metric.ball_subset_ball (Finset.min'_le _ _ <| Finset.mem_image_of_mem _ <| Finset.mem_univ i))
              (hε₂ i |>.2)
      · exact ⟨1, zero_lt_one⟩
    exact ⟨Min.min ε₁ ε₂, lt_min hε₁_pos hε₂_pos,
      fun i j hij ↦ le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two) (hε₁ i j hij),
      fun i ↦ Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _)) (hε₂ i)⟩

  obtain ⟨uε, huε⟩ :
      ∃ uε ∈ nhds x₀, ∀ x ∈ uε, ∀ y : ℝ, (Q x).eval y = 0 → ∃ y₀ : ℝ, (Q x₀).eval y₀ = 0 ∧ |y - y₀| < ε := by
    by_cases hd : 1 ≤ d <;> simp_all [realRootFinset]
    · obtain ⟨u, hu₁, hu₂⟩ := roots_near_roots (Q := Q) d hd hmonic hdeg hsmooth x₀ hε_pos
      exact ⟨u, hu₁, fun x hx y hy ↦ by simpa using hu₂ x hx y hy⟩
    · exact ⟨Set.univ, Filter.univ_mem⟩

  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, Metric.ball x₀ δ ⊆ uε ∧ (∀ i, Metric.ball x₀ δ ⊆ u i) ∧
      (∀ i, ∀ x ∈ Metric.ball x₀ δ, (Q x).eval (φ i x) = 0) ∧
      (∀ i, ∀ x ∈ Metric.ball x₀ δ, φ i x ∈ Metric.ball (y i) ε) ∧
      (∀ i, ContDiffOn ℝ ⊤ (φ i) (Metric.ball x₀ δ)) := by
    have hδ_all : ∀ i, ∃ δi > 0, Metric.ball x₀ δi ⊆ u i ∧ (∀ x ∈ Metric.ball x₀ δi, (Q x).eval (φ i x) = 0) ∧
        (∀ x ∈ Metric.ball x₀ δi, φ i x ∈ Metric.ball (y i) ε) ∧ ContDiffOn ℝ ⊤ (φ i) (Metric.ball x₀ δi) := by
      intro i
      obtain ⟨δi, hδi_pos, hδi⟩ : ∃ δi > 0, Metric.ball x₀ δi ⊆ u i ∧
          (∀ x ∈ Metric.ball x₀ δi, (Q x).eval (φ i x) = 0) ∧
          (∀ x ∈ Metric.ball x₀ δi, φ i x ∈ Metric.ball (y i) ε) := by
        have hev : ∀ᶠ x in nhds x₀, (Q x).eval (φ i x) = 0 ∧ φ i x ∈ Metric.ball (y i) ε :=
          Filter.Eventually.and (hφ.2.2 i)
            (by simpa [hφ.1 i] using
                (hφ.2.1 i).continuousAt.eventually (Metric.ball_mem_nhds _ hε_pos))
        rcases Metric.mem_nhds_iff.mp (hu i) with ⟨δ₁, hδ₁_pos, hδ₁⟩
        rcases Metric.mem_nhds_iff.mp hev with ⟨δ₂, hδ₂_pos, hδ₂⟩
        exact ⟨Min.min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos,
          fun x hx ↦ hδ₁ <| Metric.mem_ball.mpr <| lt_of_lt_of_le hx <| min_le_left _ _,
          fun x hx ↦ hδ₂ (Metric.mem_ball.mpr <| lt_of_lt_of_le hx <| min_le_right _ _) |>.1,
          fun x hx ↦ hδ₂ (Metric.mem_ball.mpr <| lt_of_lt_of_le hx <| min_le_right _ _) |>.2⟩
      obtain ⟨δi', hδi'_pos, hδi'⟩ : ∃ δi' > 0, ContDiffOn ℝ ⊤ (φ i) (Metric.ball x₀ δi') := by
        have := hφ.2.1 i
        have := this.eventually (by norm_num)
        simp_all [Metric.eventually_nhds_iff]
        exact ⟨this.choose, this.choose_spec.1, fun x hx ↦ (this.choose_spec.2 hx).contDiffWithinAt⟩
      exact ⟨Min.min δi δi', lt_min hδi_pos hδi'_pos,
        Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hδi.1,
        fun x hx ↦ hδi.2.1 x (Metric.ball_subset_ball (min_le_left _ _) hx),
        fun x hx ↦ hδi.2.2 x (Metric.ball_subset_ball (min_le_left _ _) hx),
        hδi'.mono (Metric.ball_subset_ball (min_le_right _ _))⟩
    choose δ hδ_pos hδ using hδ_all
    obtain ⟨δ', hδ'_pos, hδ'⟩ : ∃ δ' > 0, Metric.ball x₀ δ' ⊆ uε ∧ ∀ i, δ' ≤ δ i := by
      rcases Metric.mem_nhds_iff.mp huε.1 with ⟨δ', hδ'_pos, hδ'⟩
      by_cases hS_card : S.card = 0
      · exact ⟨δ', hδ'_pos, hδ', fun i ↦ False.elim <| Fin.elim0 <| Fin.castLE (by linarith) i⟩
      · have hmem : (Finset.univ.image δ).Nonempty :=
          ⟨_, Finset.mem_image_of_mem δ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hS_card⟩)⟩
        refine ⟨Min.min δ' (Finset.min' (Finset.univ.image δ) hmem), ?_,
          Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hδ',
          fun i ↦
            min_le_right _ _ |> le_trans <| Finset.min'_le _ _ <| Finset.mem_image_of_mem δ <| Finset.mem_univ i⟩
        refine lt_min hδ'_pos ?_
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δ) hmem)
        linarith [hδ_pos i]
    exact ⟨δ', hδ'_pos, hδ'.1,
      fun i ↦ Set.Subset.trans (Metric.ball_subset_ball (hδ'.2 i)) (hδ i |>.1),
      fun i x hx ↦ hδ i |>.2.1 x (Metric.ball_subset_ball (hδ'.2 i) hx),
      fun i x hx ↦ hδ i |>.2.2.1 x (Metric.ball_subset_ball (hδ'.2 i) hx),
      fun i ↦ ContDiffOn.mono (hδ i |>.2.2.2) (Metric.ball_subset_ball (hδ'.2 i))⟩
  refine ⟨S.card, φ, Set.Ici T₀ ∩ Metric.ball x₀ δ, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [hδ_pos]
  · exact ⟨self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ_pos)⟩
  · linarith
  · exact (convex_Ici _).inter (convex_ball _ _)
  · exact fun i ↦ (hδ.2.2.2.2 i).mono Set.inter_subset_right
  · refine ⟨?_, ?_, ?_⟩
    · exact fun i x hx₁ hx₂ ↦ hδ.2.2.1 i x hx₂
    · intro x hx₁ hx₂ i j hij
      have := hε.1 i j
      contrapose! this
      simp_all [dist_eq_norm]
      refine abs_lt.mpr ⟨?_, ?_⟩ <;>
        linarith [abs_lt.mp (hδ.2.2.2.1 i x hx₂), abs_lt.mp (hδ.2.2.2.1 j x hx₂)]
    · intro x hx₁ hx₂ y hy
      have := huε.2 x (hδ.1 hx₂) y hy
      obtain ⟨y₀, hy₀₁, hy₀₂⟩ := this
      simp_all [Finset.ext_iff]

      obtain ⟨i, hi⟩ : ∃ i : Fin S.card, y₀ = ‹Fin S.card → ℝ› i := by
        exact hS_def y₀ |>.2
          (Multiset.mem_toFinset.mpr <| Polynomial.mem_roots (hmonic x₀).ne_zero |>.2 hy₀₁) |>
          fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩
      specialize huv i x (hδ.2.1 i hx₂) y (hε.2 i <| by simpa [hi, Real.dist_eq] using hy₀₂)
        (φ i x) (hε.2 i (hδ.2.2.2.1 i x hx₂)) hy (hδ.2.2.1 i x hx₂)
      simp_all

lemma nRealRoots_eventuallyConst
    (T₀ : ℝ) (d : ℕ)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (hsep : ∀ x, T₀ ≤ x → (Q x).Separable)
    {x₀ : ℝ} (hx₀ : T₀ ≤ x₀) :
    ∀ᶠ x in nhdsWithin x₀ (Set.Ici T₀), nRealRoots Q x = nRealRoots Q x₀ := by
  obtain ⟨m, φ, s, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇⟩ := local_root_cover T₀ d hmonic hdeg hsmooth hsep hx₀

  have h_realRootFinset_eq : ∀ x ∈ s, realRootFinset Q x = Finset.image (fun i ↦ φ i x) Finset.univ := by
    intro x hx
    ext y
    simp [realRootFinset]
    exact ⟨fun h ↦ hs₇ x hx y h.2, fun ⟨i, hi⟩ ↦ ⟨(hmonic x).ne_zero, by simpa [hi] using hs₅ i x hx⟩⟩
  filter_upwards [hs₁] with x hx
  simp_all [nRealRoots]
  rw [Finset.card_image_of_injective _ (hs₆ x hx), Finset.card_image_of_injective _ (hs₆ x₀ hs₂)]

lemma nRealRoots_const
    (T₀ : ℝ) (d : ℕ)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (hsep : ∀ x, T₀ ≤ x → (Q x).Separable) :
    ∀ x, T₀ ≤ x → nRealRoots Q x = nRealRoots Q T₀ := by

  have h_cont : ContinuousOn (fun x ↦ nRealRoots Q x) (Set.Ici T₀) := by
    intro x hx
    exact tendsto_nhds_of_eventually_eq (nRealRoots_eventuallyConst T₀ d hmonic hdeg hsmooth hsep hx)
  intro x hx
  have h_const : IsPreconnected (Set.Ici T₀) := isPreconnected_Ici
  exact (h_const.image _ h_cont).subsingleton (Set.mem_image_of_mem _ hx)
    (Set.mem_image_of_mem _ Set.self_mem_Ici)

theorem smooth_separable_family_root_branches
    (Q : ℝ → Polynomial ℝ) (T₀ : ℝ) (d : ℕ) (_hd : 1 ≤ d)
    (hmonic : ∀ x, (Q x).Monic) (hdeg : ∀ x, (Q x).natDegree = d)
    (hsmooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (Q p.1).eval p.2))
    (hsep : ∀ x, T₀ ≤ x → (Q x).Separable) :
    ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici T₀)) ∧
      (∀ j, ∀ x, T₀ ≤ x → (Q x).eval (g j x) = 0) ∧
      (∀ x, T₀ ≤ x → ∀ y : ℝ, (Q x).eval y = 0 → ∃ j, g j x = y) ∧
      (∀ x, T₀ ≤ x → Function.Injective (fun j ↦ g j x)) := by

  set n := nRealRoots Q T₀ with hn
  have h_card : ∀ x, T₀ ≤ x → (realRootFinset Q x).card = n :=
    nRealRoots_const T₀ d hmonic hdeg hsmooth hsep

  let g := fun j : Fin n ↦ fun x ↦
    if h : (realRootFinset Q x).card = n then (realRootFinset Q x).orderEmbOfFin h j else 0
  refine ⟨n, g, ?_, ?_, ?_, ?_⟩
  · intro j x₀ hx₀
    obtain ⟨m, φ, s, hs₁, hs₂, hs₃, hs₄, hs₅, hs₆, hs₇⟩ := local_root_cover T₀ d hmonic hdeg hsmooth hsep hx₀

    have hm_eq_n : m = n := by
      have hcard_s : ∀ x ∈ s, (realRootFinset Q x).card = m := by
        intro x hx
        have h_card_eq : (realRootFinset Q x).card = Finset.card (Finset.image (fun i ↦ φ i x) Finset.univ) := by
          congr with y
          simp [mem_realRootFinset (hmonic x).ne_zero]
          exact ⟨fun hy ↦ hs₇ x hx y hy, fun ⟨i, hi⟩ ↦ hi ▸ hs₅ i x hx⟩
        rw [h_card_eq, Finset.card_image_of_injective _ (hs₆ x hx), Finset.card_fin]
      rw [← hcard_s x₀ hs₂, h_card x₀ hx₀]

    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), StrictMono (fun j ↦ φ (Fin.cast hm_eq_n.symm (σ j)) x₀) := by
      have h_order : ∃ σ : Fin n → Fin n, StrictMono (fun j ↦ φ (Fin.cast hm_eq_n.symm (σ j)) x₀) := by
        have h_distinct : ∀ i j : Fin n, i ≠ j → φ (Fin.cast hm_eq_n.symm i) x₀ ≠ φ (Fin.cast hm_eq_n.symm j) x₀ :=
          fun i j hij ↦ fun h ↦ hij <| Fin.ext <| by
            have := hs₆ x₀ hs₂
            have := @this (Fin.cast hm_eq_n.symm i) (Fin.cast hm_eq_n.symm j)
            simp_all
        have h_sorted : ∃ σ : Fin n → ℝ, StrictMono σ ∧
            ∀ i, σ i ∈ Finset.image (fun i : Fin n ↦ φ (Fin.cast hm_eq_n.symm i) x₀) Finset.univ := by
          have h_card_n :
              Finset.card (Finset.image (fun i : Fin n ↦ φ (Fin.cast hm_eq_n.symm i) x₀) Finset.univ) = n := by
            rw [Finset.card_image_of_injective _ fun i j hij ↦ not_imp_not.mp (h_distinct i j) hij,
              Finset.card_fin]
          exact ⟨fun i ↦ Finset.orderEmbOfFin _ (by trivial) i,
            by intro a b a_1; subst hm_eq_n; simp_all only [mem_Ici, ne_eq, Fin.cast_eq_self, OrderEmbedding.lt_iff_lt, n],
            fun i ↦ Finset.orderEmbOfFin_mem _ (by trivial) _⟩
        obtain ⟨σ, hσ₁, hσ₂⟩ := h_sorted
        choose f hf using fun i ↦ Finset.mem_image.mp (hσ₂ i)
        use f
        exact fun i j hij ↦ by simpa [hf i, hf j] using hσ₁ hij
      obtain ⟨σ, hσ⟩ := h_order
      have h_inj : Function.Injective σ :=
        fun i j hij ↦ hσ.injective <| by simp [hij]
      exact ⟨Equiv.ofBijective σ ⟨h_inj, Finite.injective_iff_surjective.mp h_inj⟩, hσ⟩

    have h_strict_mono : ∀ x ∈ s, StrictMono (fun j ↦ φ (Fin.cast hm_eq_n.symm (σ j)) x) := by
      intro x hx
      intros j k hjk
      by_contra h_contra
      have hsub : Set.uIcc x₀ x ⊆ s := by
        intro y hy
        cases Set.mem_uIcc.mp hy <;> [exact hs₃.ordConnected.out hs₂ hx ‹_› ; exact hs₃.ordConnected.out hx hs₂ ‹_›]
      have h_ivt : ∃ c ∈ Set.uIcc x₀ x, φ (Fin.cast hm_eq_n.symm (σ j)) c - φ (Fin.cast hm_eq_n.symm (σ k)) c = 0 := by
        have h_cont_ivt : ContinuousOn
            (fun x ↦ φ (Fin.cast hm_eq_n.symm (σ j)) x - φ (Fin.cast hm_eq_n.symm (σ k)) x) (Set.uIcc x₀ x) :=
          ContinuousOn.sub ((hs₄ _).continuousOn.mono hsub) ((hs₄ _).continuousOn.mono hsub)
        have := h_cont_ivt.image_uIcc
        refine this.symm.subset (Set.mem_Icc.mpr ⟨?_, ?_⟩) <;>
          nlinarith [hσ hjk,
            Set.mem_Icc.mp (this ▸ Set.mem_image_of_mem _ (Set.left_mem_uIcc)),
            Set.mem_Icc.mp (this ▸ Set.mem_image_of_mem _ (Set.right_mem_uIcc))]
      obtain ⟨c, hc₁, hc₂⟩ := h_ivt
      have := hs₆ c (hsub hc₁)
      simp_all [sub_eq_iff_eq_add, Function.Injective.eq_iff this]

    have h_eq : ∀ x ∈ s, T₀ ≤ x → g j x = φ (Fin.cast hm_eq_n.symm (σ j)) x := by
      intros x hx hxT₀
      simp [g, h_card x hxT₀]
      have h_mem : ∀ j : Fin n, φ (Fin.cast hm_eq_n.symm (σ j)) x ∈ realRootFinset Q x :=
        fun j ↦ mem_realRootFinset (hmonic x).ne_zero |>.2 (hs₅ _ _ hx)
      have h_eq_emb : ∀ j : Fin n,
          φ (Fin.cast hm_eq_n.symm (σ j)) x = (realRootFinset Q x).orderEmbOfFin (h_card x hxT₀) j := by
        apply_rules [Finset.orderEmbOfFin_unique]
      rw [h_eq_emb]
    apply ContDiffWithinAt.congr_of_eventuallyEq (f := fun x ↦ φ (Fin.cast hm_eq_n.symm (σ j)) x)
    · exact ContDiffWithinAt.mono_of_mem_nhdsWithin ((hs₄ _).contDiffWithinAt (by trivial)) hs₁
    · filter_upwards [hs₁, self_mem_nhdsWithin] with x hx₁ hx₂ using h_eq x hx₁ hx₂
    · exact h_eq x₀ hs₂ hx₀
  · intro j x hx
    specialize h_card x hx
    simp [g, h_card]
    exact mem_realRootFinset (hmonic x).ne_zero |>.1 (Finset.orderEmbOfFin_mem _ _ _)
  · intro x hx y hy
    specialize h_card x hx
    have := Finset.mem_image.mp
      (show y ∈ Finset.image
          (fun j : Fin n ↦ (realRootFinset Q x).orderEmbOfFin h_card j) Finset.univ from ?_)
    · simp_all only [Finset.mem_univ, true_and, ↓reduceDIte, n, g]
    · simp_all
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots ((hmonic x).ne_zero) |>.2 hy)
  · intro x hx i i' hii
    have hc := h_card x hx
    simp only [g, hc, dif_pos] at hii
    exact (Finset.orderEmbOfFin (realRootFinset Q x) hc).injective hii

end SmoothRootBranches

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/SmoothSeparableReduction.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace SmoothSeparableReduction

lemma radical_monic {F : Polynomial (Polynomial ℝ)} (hF : F.Monic) :
    (radical F).Monic := by

  have h_leading_coeff_unit : IsUnit ((radical F).leadingCoeff : Polynomial ℝ) := by
    have h_leading_coeff_div : (radical F).leadingCoeff ∣ (F).leadingCoeff :=
      Polynomial.leadingCoeff_dvd_leadingCoeff radical_dvd_self
    rw [hF.leadingCoeff] at h_leading_coeff_div
    exact isUnit_of_dvd_one h_leading_coeff_div

  have h_radical_normalized : normalize (radical F) = radical F := by
    unfold radical
    have key : ∀ t : Finset (Polynomial (Polynomial ℝ)),
        (∀ p ∈ t, normalize p = p) → normalize (∏ p ∈ t, p) = ∏ p ∈ t, p := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro h
        rw [Finset.prod_insert hat, normalize_mul, h a (Finset.mem_insert_self _ _),
          ih fun p hp ↦ h p (Finset.mem_insert_of_mem hp)]
    refine key _ fun p hp ↦ ?_
    have hp' : p ∈ normalizedFactors F := by
      simpa only [primeFactors, Multiset.mem_toFinset] using hp
    exact normalize_normalized_factor p hp'
  rw [Polynomial.Monic, ← h_radical_normalized, Polynomial.leadingCoeff_normalize]
  exact normalize_eq_one.mpr h_leading_coeff_unit

lemma dvd_radical_pow {F : Polynomial (Polynomial ℝ)} (hF0 : F ≠ 0) :
    ∃ m, 1 ≤ m ∧ F ∣ (radical F) ^ m := by
  by_contra h_contra

  have h_prime_divisors :
      ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors F, p ∣ radical F := by
    intro p hp
    have h_prime_divisor : p ∈ primeFactors F := by
      convert Multiset.mem_toFinset.2 hp
      unfold primeFactors
      congr
      funext a b
      exact Subsingleton.elim _ _
    exact Finset.dvd_prod_of_mem _ h_prime_divisor

  have h_divides_product :
      F ∣ Multiset.prod (Multiset.map (fun p ↦ p) (UniqueFactorizationMonoid.normalizedFactors F)) := by
    simpa using (UniqueFactorizationMonoid.prod_normalizedFactors hF0).symm.dvd
  refine h_contra ⟨Multiset.card (UniqueFactorizationMonoid.normalizedFactors F) + 1,
    Nat.succ_pos _, dvd_trans h_divides_product ?_⟩
  apply dvd_trans (Multiset.prod_dvd_prod_of_dvd _ _ h_prime_divisors)
  norm_num [pow_succ']

lemma squarefree_map_frac {s : Polynomial (Polynomial ℝ)}
    (hs : Squarefree s) (hmon : s.Monic) :
    Squarefree (s.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))) := by
  intro x hx

  set xm := x * Polynomial.C (Polynomial.leadingCoeff x)⁻¹ with hxm_def
  have hxm_monic : xm.Monic := by
    by_cases hx0 : x = 0 <;> simp_all [Polynomial.Monic]
    rw [Polynomial.map_eq_zero_iff] at hx
    · subst hx
      exact not_squarefree_zero hs
    · exact IsFractionRing.injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hxm_assoc : Associated x xm := by
    by_cases hx : x = 0 <;> simp_all [Polynomial.Monic.def]
    refine associated_of_dvd_dvd ?_ ?_ <;> norm_num [hx]
  have hxm_dvd : xm ∣ Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) s :=
    dvd_trans hxm_assoc.symm.dvd (dvd_of_mul_left_dvd hx)
  have hxm_sq_dvd : xm * xm ∣ Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) s := by
    convert dvd_trans _ hx using 1
    ring_nf
    exact pow_dvd_pow_of_dvd hxm_assoc.symm.dvd 2

  obtain ⟨x', hx'map⟩ :
      ∃ x' : Polynomial (Polynomial ℝ),
        x'.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) = xm := by
    have := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing (Polynomial ℝ)) hmon hxm_dvd
    simp_all
  have hx'mon : x'.Monic := by
    convert hxm_monic using 1
    rw [← hx'map, Polynomial.Monic.def, Polynomial.Monic.def,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
    · simp
    · intro h
      simp_all [Polynomial.Monic.def]

  have hx'_sq_dvd : x' * x' ∣ s := by
    rw [← Polynomial.map_dvd_map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))]
    · simp_all
    · exact IsFractionRing.injective _ _
    · exact hx'mon.mul hx'mon
  have := hs x' ?_
  · convert hxm_assoc.symm.isUnit
    simp [← hx'map]
    refine Or.inl <| Polynomial.isUnit_iff_degree_eq_zero.mpr ?_
    rw [Polynomial.degree_map_eq_of_injective <| IsFractionRing.injective _ _]
    exact Polynomial.degree_eq_zero_of_isUnit this
  · exact hx'_sq_dvd

lemma exists_bezout_of_squarefree {s : Polynomial (Polynomial ℝ)}
    (hs : Squarefree s) (hmon : s.Monic) :
    ∃ (A B : Polynomial (Polynomial ℝ)) (w0 : Polynomial ℝ),
      w0 ≠ 0 ∧ A * s + B * Polynomial.derivative s = C w0 := by
  obtain ⟨U, V, h_bezout⟩ :
      ∃ U V : Polynomial (FractionRing (Polynomial ℝ)),
        U * (s.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))) +
          V * (Polynomial.derivative (s.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))) = 1 :=
    PerfectField.separable_iff_squarefree.mpr (squarefree_map_frac hs hmon)

  obtain ⟨w0, hw0ne, A, B, hAB⟩ :
      ∃ w0 : Polynomial ℝ, w0 ≠ 0 ∧ ∃ A B : Polynomial (Polynomial ℝ),
        A * s + B * (derivative s) = Polynomial.C w0 := by

    obtain ⟨w0, hw0⟩ :
        ∃ w0 : Polynomial ℝ, w0 ≠ 0 ∧ ∃ A B : Polynomial (Polynomial ℝ),
          Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) A =
              U * Polynomial.C (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) w0) ∧
          Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) B =
              V * Polynomial.C (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) w0) := by
      have h_clear_denom : ∀ p : Polynomial (FractionRing (Polynomial ℝ)),
          ∃ w0 : Polynomial ℝ, w0 ≠ 0 ∧ ∃ A : Polynomial (Polynomial ℝ),
            Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) A =
              p * Polynomial.C (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) w0) := by
        intro p
        induction' p using Polynomial.induction_on' with p q ihp ihq n a
        · obtain ⟨w0, hw0, A, hA⟩ := ihp
          obtain ⟨w1, hw1, B, hB⟩ := ihq
          use w0 * w1
          simp_all
          use A * Polynomial.C w1 + B * Polynomial.C w0
          simp [*, add_mul, mul_comm, mul_left_comm]
        · obtain ⟨w0, hw0⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℝ)) a
          refine ⟨w0.2, ?_, ?_⟩
          · simp_all
          · simp_all [← Polynomial.C_mul_X_pow_eq_monomial]
            use Polynomial.C w0.1 * Polynomial.X ^ n
            simp [← hw0, mul_assoc]
      obtain ⟨w0, hw0, A, hA⟩ := h_clear_denom U
      obtain ⟨w1, hw1, B, hB⟩ := h_clear_denom V
      use w0 * w1
      simp_all
      refine ⟨⟨A * Polynomial.C w1, ?_⟩, B * Polynomial.C w0, ?_⟩
      · simp [hA, mul_assoc]
      · simp [hB, mul_comm, mul_left_comm]
    obtain ⟨A, B, hA, hB⟩ := hw0.right
    have h_eq :
        Polynomial.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))) (A * s + B * (derivative s)) =
          Polynomial.C (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) w0) := by
      simp_all [mul_comm, mul_left_comm]
      linear_combination h_bezout * C (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)) w0)
    refine ⟨w0, hw0.1, A, B, ?_⟩
    apply Polynomial.map_injective (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))
      (IsFractionRing.injective _ _)
    simp_all
  exact ⟨A, B, w0, hw0ne, hAB⟩

lemma contDiff_bivar_eval (g : Polynomial (Polynomial ℝ)) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (g.map (evalRingHom p.1)).eval p.2) := by
  induction' g using Polynomial.induction_on' with p q hp hq
  · simpa [Polynomial.eval_map] using hp.add hq
  · rename_i k a
    induction' a using Polynomial.induction_on' with a b ha hb
    · simpa [Polynomial.map_add, Polynomial.eval_add] using ha.add hb
    · simp
      fun_prop

theorem exists_smooth_separable_reduction_real
    (F : Polynomial (Polynomial ℝ)) (hFmon : F.Monic) (hFdeg : 2 ≤ F.natDegree) :
    ∃ (d : ℕ) (R : ℝ → Polynomial ℝ) (T₀ : ℝ), 1 ≤ T₀ ∧ 1 ≤ d ∧
      (∀ x, (R x).Monic) ∧ (∀ x, (R x).natDegree = d) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (R p.1).eval p.2) ∧
      (∀ x : ℝ, T₀ ≤ x → (R x).Separable) ∧
      (∀ x : ℝ, T₀ ≤ x → ∀ y : ℝ,
        (R x).eval y = 0 ↔ (F.map (evalRingHom x)).eval y = 0) := by
  obtain ⟨s, hmon_s, hdvd_s, _, ⟨m, hm⟩, A, B, w0, hw0_ne_zero, h_bezout⟩ :
      ∃ s : Polynomial (Polynomial ℝ), s.Monic ∧ s ∣ F ∧ Squarefree s ∧
        (∃ m : ℕ, 1 ≤ m ∧ F ∣ s ^ m) ∧
        (∃ A B : Polynomial (Polynomial ℝ), ∃ w0 : Polynomial ℝ,
          w0 ≠ 0 ∧ A * s + B * Polynomial.derivative s = C w0) :=
    ⟨radical F, radical_monic hFmon, radical_dvd_self,
      squarefree_radical, dvd_radical_pow (by simp_all only [ne_eq]; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [not_monic_zero]),
      exists_bezout_of_squarefree squarefree_radical (radical_monic hFmon)⟩
  use s.natDegree, fun x ↦ s.map (evalRingHom x)
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ≥ T₀, w0.eval x ≠ 0 := by
    refine ⟨∑ x ∈ w0.roots.toFinset, |x| + 1, ?_, ?_⟩
    · linarith [show 0 ≤ ∑ x ∈ w0.roots.toFinset, |x| by
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
    · intro x hx hx'
      cases abs_cases x <;>
        linarith [Finset.single_le_sum (fun x _ ↦ abs_nonneg x)
          (show x ∈ w0.roots.toFinset from by simp_all)]
  refine ⟨T₀, hT₀.1, ?_, ?_, ?_, contDiff_bivar_eval s, ?_, ?_⟩
  · have := Polynomial.natDegree_le_of_dvd hm.2
    simp_all [Polynomial.natDegree_pow]
    apply Nat.pos_of_ne_zero
    intro h
    have := this (by simp_all)
    nlinarith
  · exact fun x ↦ hmon_s.map _
  · intro x
    apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
    simp_all
  · intro x hx
    have := hT₀.2 x hx
    simp_all [Polynomial.Separable]
    replace h_bezout := congr_arg (Polynomial.map (evalRingHom x)) h_bezout
    simp_all [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    refine ⟨Polynomial.C (eval x w0) ⁻¹ * map (evalRingHom x) A,
      Polynomial.C (eval x w0) ⁻¹ * map (evalRingHom x) B, Polynomial.funext fun y ↦ ?_⟩
    have key : (eval x w0)⁻¹ * (eval y (map (evalRingHom x) A) * eval y (map (evalRingHom x) s)) +
        (eval x w0)⁻¹ * (eval y (map (evalRingHom x) B) *
          eval y (map (evalRingHom x) (derivative s))) = 1 := by
      have := congr_arg (Polynomial.eval y) h_bezout
      norm_num at *
      cases lt_or_gt_of_ne (hT₀.2 x hx) <;> nlinarith [mul_inv_cancel₀ (hT₀.2 x hx)]
    simpa [hT₀.2 x hx, mul_assoc, mul_left_comm, mul_add, add_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X] using key
  · intro x hx y
    constructor <;> intro hy <;> simp_all [Polynomial.eval_map]
    · obtain ⟨k, hk⟩ := hdvd_s
      replace hk := congr_arg (Polynomial.eval₂ (evalRingHom x) y) hk
      simp_all
    · obtain ⟨k, hk⟩ := hm.2
      replace hk := congr_arg (Polynomial.eval₂ (evalRingHom x) y) hk
      simp_all [Polynomial.eval₂_pow, Polynomial.eval₂_mul]

end SmoothSeparableReduction

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/IntegerPointsSublinear.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Set Filter Polynomial
open scoped BigOperators

namespace IntegerPointsSublinear

def goodSet (f : ℝ → ℝ) (N : ℕ) : Set ℤ :=
  {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧ ∃ m : ℤ, f (t : ℝ) = (m : ℝ)}

lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun x => p.eval x) x = (((⇑derivative)^[n]) p).eval x := by
  induction' n with n ih generalizing x
  · rfl
  · rw [iteratedDeriv_succ]
    rw [show iteratedDeriv n _ = _ from funext ih]
    norm_num [Function.iterate_succ_apply']

lemma iteratedDeriv_eval_top (p : ℝ[X]) (k : ℕ) (hp : p.natDegree ≤ k) (x : ℝ) :
    iteratedDeriv k (fun x => p.eval x) x = (k.factorial : ℝ) * p.coeff k := by
  rw [iteratedDeriv_polynomial_eval]
  rw [Polynomial.eval]
  rw [Polynomial.eval₂_eq_sum_range']
  case n => exact 1
  · simp [Polynomial.coeff_iterate_derivative, Nat.descFactorial_self]
  · exact lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le <|
      Polynomial.degree_le_of_natDegree_le <| Polynomial.natDegree_iterate_derivative p k) (by omega)

lemma exists_iteratedDeriv_eq_zero (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ n g (Set.Icc a b))
    (z : Fin (n + 1) → ℝ) (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ Set.Icc a b)
    (hz_zero : ∀ i, g (z i) = 0) :
    ∃ ξ ∈ Set.Ioo a b, iteratedDeriv n g ξ = 0 := by
  induction' n with n ih generalizing g a b
  · grind
  · by_cases hn : 1 ≤ n
    · obtain ⟨w, hw_mono, hw_mem, hw_zero⟩ : ∃ w : Fin (n + 1) → ℝ, StrictMono w ∧ (∀ i : Fin (n + 1),
        w i ∈ Ioo a b) ∧ (∀ i : Fin (n + 1), deriv g (w i) = 0) := by
        have h_rolle : ∀ i : Fin (n + 1), ∃ w ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv g w = 0 := by
          intro i
          apply_mod_cast exists_deriv_eq_zero <;> try linarith [hz_mono i.castSucc_lt_succ]
          · exact hg.continuousOn.mono (Set.Icc_subset_Icc (hz_mem _ |>.1) (hz_mem _ |>.2))
          · rw [hz_zero, hz_zero]
        choose w hw₁ hw₂ using h_rolle
        refine ⟨w, ?_, ?_, hw₂⟩
        · intro i j hij
          exact lt_of_lt_of_le (hw₁ i |>.2) (le_of_lt (hw₁ j |>.1) |>
            le_trans (hz_mono.monotone (Nat.succ_le_of_lt hij)))
        · exact fun i ↦ ⟨by linarith [Set.mem_Ioo.mp (hw₁ i), Set.mem_Icc.mp (hz_mem (Fin.castSucc i))],
            by linarith [Set.mem_Ioo.mp (hw₁ i), Set.mem_Icc.mp (hz_mem (Fin.succ i))]⟩
      specialize ih hn (deriv g) (w 0) (w (Fin.last n)) ?_ ?_ w hw_mono ?_ hw_zero
      · exact hw_mono (Nat.zero_lt_of_lt hn)
      · have h_cont_diff : ContDiffOn ℝ (n + 1) g (Set.Ioo a b) :=
          hg.mono Set.Ioo_subset_Icc_self
        have h_cont_diff' : ContDiffOn ℝ n (deriv g) (Set.Ioo a b) :=
          h_cont_diff.deriv_of_isOpen isOpen_Ioo (by norm_num)
        exact h_cont_diff'.mono (Set.Icc_subset_Ioo (hw_mem 0 |>.1) (hw_mem (Fin.last n) |>.2))
      · exact fun i ↦ ⟨hw_mono.monotone (Nat.zero_le _), hw_mono.monotone (Fin.le_last _)⟩
      · obtain ⟨ξ, hξ₁, hξ₂⟩ := ih
        use ξ
        simp_all [iteratedDeriv_succ']
        constructor <;> linarith [hw_mem 0, hw_mem (Fin.last n)]
    · interval_cases n
      simp_all [iteratedDeriv_succ']
      obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_zero (show z 0 < z 1 from hz_mono (by decide))
        (hg.continuousOn.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) (by simp_all)
      refine ⟨c, ⟨?_, ?_⟩, hc⟩
      · linarith [hc_mem.1]
      · linarith [hc_mem.2]

noncomputable def ddiff (s : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  (Lagrange.interpolate s id f).coeff (s.card - 1)

lemma ddiff_mul_prod_isInt {k : ℕ} (t : Fin (k + 1) → ℤ) (ht : Function.Injective t)
    (f : ℝ → ℝ) (hf : ∀ i, ∃ m : ℤ, f ((t i : ℝ)) = (m : ℝ)) :
    ∃ z : ℤ, ddiff (Finset.image (fun i => ((t i : ℤ) : ℝ)) Finset.univ) f *
        (∏ p ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 ≠ p.2),
          ((t p.1 : ℝ) - (t p.2 : ℝ))) = (z : ℝ) := by

  have h_ddiff : ddiff (Finset.image (fun i : Fin (k + 1) ↦ (t i : ℝ)) Finset.univ) f =
      ∑ i : Fin (k + 1), (f (t i : ℝ)) * (1 / (∏ j ∈ Finset.univ.erase i,
      ((t i : ℝ) - (t j : ℝ)))) := by
    unfold ddiff Lagrange.interpolate
    simp [Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin (k + 1) ↦ (t i : ℝ)) from
      fun i j hij ↦ ht <| by simpa using hij)]
    rw [Finset.sum_image <| fun i hi j hj hij ↦ ht <| by simpa using hij]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    apply congr_arg
    have hinj : Function.Injective (fun i : Fin (k + 1) ↦ (t i : ℝ)) :=
      fun i j hij ↦ ht <| by simpa using hij
    have hvs : Set.InjOn id (↑(Finset.image (fun i : Fin (k + 1) ↦ (t i : ℝ)) Finset.univ) : Set ℝ) :=
      fun x _ y _ h ↦ h
    have hi' : (↑(t i) : ℝ) ∈ Finset.image (fun i : Fin (k + 1) ↦ (t i : ℝ)) Finset.univ :=
      Finset.mem_image_of_mem _ hi
    convert Lagrange.leadingCoeff_basis hvs hi' using 1
    · convert Polynomial.coeff_natDegree using 1
      convert rfl
      rw [Lagrange.natDegree_basis hvs hi']
      norm_num [Finset.card_image_of_injective _ hinj]
    · refine congr_arg _ (Finset.prod_bij (fun j hj ↦ (t j : ℝ)) ?_ ?_ ?_ ?_) <;> simp [ht.eq_iff]
      refine fun b hb x hx ↦ ⟨x, ?_, hx⟩
      rintro rfl
      exact hb hx.symm
  choose m hm using hf

  have h_prod : ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 ≠ p.2), ((t p.1 : ℝ) - (t p.2 : ℝ)) =
      ∏ i : Fin (k + 1), ∏ j ∈ Finset.univ.erase i, ((t i : ℝ) - (t j : ℝ)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p hp ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro a ha
      simp_all only [one_div, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq, and_true, true_and]
      simp_all only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨fst, snd⟩ := a
      simp_all only
      apply Aesop.BuiltinRules.not_intro
      intro a
      subst a
      simp_all only [not_true_eq_false]
    · intro a₁ ha₁ a₂ ha₂ a
      simp_all only [one_div, Sigma.mk.injEq, heq_eq_eq]
      simp_all only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true, and_self]
      obtain ⟨fst, snd⟩ := a₁
      obtain ⟨fst_1, snd_1⟩ := a₂
      obtain ⟨left, right⟩ := a
      subst left right
      simp_all only
    · intro b a
      simp_all only [one_div, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq, and_true, true_and, Finset.mem_filter, exists_prop, Prod.exists]
      obtain ⟨fst, snd⟩ := b
      simp_all only [Sigma.mk.injEq, heq_eq_eq, exists_eq_right_right, exists_eq_right]
      apply Aesop.BuiltinRules.not_intro
      intro a_1
      subst a_1
      simp_all only [not_true_eq_false]
    · intro a ha
      simp_all only [one_div]
  use ∑ i : Fin (k + 1), m i * ∏ j ∈ Finset.univ.erase i, ∏ k ∈ Finset.univ.erase j, (t j - t k)
  simp_all [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_assoc, inv_mul_eq_div, div_eq_mul_inv]
  rw [← Finset.prod_erase_mul _ _ hi, mul_assoc,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero_of_ne <| mod_cast ht.ne <| by simp_all only [Finset.mem_univ, Finset.mem_erase, ne_eq, and_true]; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [not_true_eq_false]), mul_one]

lemma exists_ddiff_eq (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContDiffOn ℝ k f (Set.Icc a b))
    (t : Fin (k + 1) → ℝ) (ht_mono : StrictMono t) (ht_mem : ∀ i, t i ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b,
      ddiff (Finset.image t Finset.univ) f * (k.factorial : ℝ) = iteratedDeriv k f ξ := by

  set L : Polynomial ℝ := Lagrange.interpolate (Finset.image t Finset.univ) id f
  have hL_deriv : ∀ x ∈ Set.Ioo a b, iteratedDeriv k (fun x ↦ L.eval x) x = k.factorial * L.coeff k := by
    intro x hx
    rw [iteratedDeriv_eval_top]
    have hL_deg : L.natDegree ≤ k := by
      have hL_card : (Finset.image t Finset.univ).card = k + 1 := by
        rw [Finset.card_image_of_injective _ ht_mono.injective, Finset.card_fin]
      convert Polynomial.natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ _) using 1
      · omega
      · exact fun x hx y hy hxy ↦ hxy
    exact hL_deg

  obtain ⟨ξ, hξ⟩ : ∃ ξ ∈ Set.Ioo a b, iteratedDeriv k (fun x ↦ f x - L.eval x) ξ = 0 := by
    have hcd : ContDiffOn ℝ k (fun x ↦ f x - L.eval x) (Set.Icc a b) := by
      apply hf.sub
      refine ContDiff.contDiffOn ?_
      simpa only [Polynomial.eval_eq_sum_range] using
        ContDiff.sum fun i hi ↦ ContDiff.mul contDiff_const (by fun_prop)
    apply exists_iteratedDeriv_eq_zero k hk (fun x ↦ f x - L.eval x) a b hab hcd t ht_mono ht_mem
    simp +zetaDelta at *
    intro i
    rw [Polynomial.eval_finset_sum, Finset.sum_eq_single (t i)] <;> simp [Lagrange.basis]
    · simp [Polynomial.eval_prod, Lagrange.basisDivisor]
      rw [Finset.prod_eq_one fun x hx ↦ by
        rw [inv_mul_cancel₀]
        refine sub_ne_zero_of_ne ?_
        intro h
        have := Finset.mem_erase.mp hx
        simp_all]
      ring
    · intro j hj
      rw [Polynomial.eval_prod]
      refine Or.inr <| Finset.prod_eq_zero
        (Finset.mem_erase_of_ne_of_mem (Ne.symm hj) <| Finset.mem_image_of_mem _ <|
          Finset.mem_univ _) ?_
      simp [Lagrange.basisDivisor]

  have hg_deriv : iteratedDeriv k (fun x ↦ f x - L.eval x) ξ =
      iteratedDeriv k f ξ - iteratedDeriv k (fun x ↦ L.eval x) ξ := by
    apply iteratedDeriv_sub
    · exact hf.contDiffAt (Icc_mem_nhds hξ.1.1 hξ.1.2)
    · simp +zetaDelta at *
      simp [Polynomial.eval_finset_sum]
      refine ContDiffAt.sum fun i hi ↦ ?_
      apply ContDiffAt.mul <;> norm_num [Polynomial.eval_eq_sum_range]
      · exact contDiffAt_const
      · exact ContDiffAt.sum fun _ _ ↦ ContDiffAt.mul (contDiffAt_const) (contDiffAt_id.pow _)
  simp_all [ddiff]
  simp +zetaDelta at *
  refine ⟨ξ, hξ.1, ?_⟩
  rw [Finset.card_image_of_injective _ ht_mono.injective]
  norm_num [Finset.card_univ]
  linarith [hL_deriv ξ hξ.1.1 hξ.1.2]

lemma exists_two_iteratedDeriv_eq_zero (n : ℕ) (hn : 1 ≤ n) (g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ n g (Set.Icc a b))
    (z : Fin (n + 2) → ℝ) (hz_mono : StrictMono z) (hz_mem : ∀ i, z i ∈ Set.Icc a b)
    (hz_zero : ∀ i, g (z i) = 0) :
    ∃ ξ₁ ξ₂, ξ₁ ∈ Set.Ioo a b ∧ ξ₂ ∈ Set.Ioo a b ∧ ξ₁ ≠ ξ₂ ∧
      iteratedDeriv n g ξ₁ = 0 ∧ iteratedDeriv n g ξ₂ = 0 := by
  induction' n, hn using Nat.le_induction with n hn ih generalizing g a b
  · simp_all [iteratedDeriv_eq_iterate]

    have h_rolle : ∀ i j : Fin 3, i < j → ∃ ξ ∈ Set.Ioo (z i) (z j), deriv g ξ = 0 := by
      intros i j hij
      apply_mod_cast exists_deriv_eq_zero <;> try linarith [hz_mono hij]
      · exact hg.continuousOn.mono (Set.Icc_subset_Icc (hz_mem i |>.1) (hz_mem j |>.2))
      · rw [hz_zero i, hz_zero j]
    obtain ⟨ξ₁, hξ₁₁, hξ₁₂⟩ := h_rolle 0 1 (by decide)
    obtain ⟨ξ₂, hξ₂₁, hξ₂₂⟩ := h_rolle 1 2 (by decide)
    refine ⟨ξ₁, ⟨?_, ?_⟩, ξ₂, ⟨?_, ?_⟩, ?_, hξ₁₂, hξ₂₂⟩
    · linarith [hz_mem 0, hz_mem 1, hξ₁₁.1]
    · linarith [hz_mem 0, hz_mem 1, hξ₁₁.2]
    · linarith [hz_mem 1, hz_mem 2, hξ₂₁.1]
    · linarith [hz_mem 1, hz_mem 2, hξ₂₁.2]
    · linarith [hξ₁₁.1, hξ₁₁.2, hξ₂₁.1, hξ₂₁.2]
  · obtain ⟨w, hw⟩ : ∃ w : Fin (n + 2) → ℝ, StrictMono w ∧ (∀ i, w i ∈ Set.Ioo a b) ∧ (∀ i, deriv g (w i) = 0) := by
      have h_rolle : ∀ i : Fin (n + 2), ∃ w_i ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv g w_i = 0 := by
        intro i
        apply_mod_cast exists_deriv_eq_zero <;> try linarith [hz_mono i.castSucc_lt_succ]
        · exact hg.continuousOn.mono (Set.Icc_subset_Icc (hz_mem _ |>.1) (hz_mem _ |>.2))
        · rw [hz_zero, hz_zero]
      choose w hw using h_rolle
      refine ⟨w, ?_, ?_, ?_⟩
      · intro i j hij
        exact lt_of_lt_of_le (hw i |>.1.2) (le_of_lt (hw j |>.1.1) |>
          le_trans (hz_mono.monotone (Nat.succ_le_of_lt hij)))
      · grind +qlia
      · exact fun i ↦ hw i |>.2
    specialize ih (deriv g) (w 0) (w (Fin.last _)) ?_ ?_ w hw.1 ?_ hw.2.2
    · exact hw.1 (Nat.zero_lt_succ _)
    · have h_cont_diff : ContDiffOn ℝ (n + 1) g (Set.Ioo a b) :=
        hg.mono Set.Ioo_subset_Icc_self
      exact (h_cont_diff.deriv_of_isOpen isOpen_Ioo (by norm_num)).mono
        (Set.Icc_subset_Ioo (hw.2.1 0 |>.1) (hw.2.1 (Fin.last _) |>.2))
    · exact fun i ↦ ⟨hw.1.monotone (Nat.zero_le _), hw.1.monotone (Fin.le_last _)⟩
    · obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hne, h₁, h₂⟩ := ih
      use ξ₁, ξ₂
      simp_all [iteratedDeriv_succ']
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [hw.2.1 0]
      · linarith [hw.2.1 (Fin.last _)]
      · linarith [hw.2.1 0]
      · linarith [hw.2.1 (Fin.last _)]

lemma block_ddiff_zero (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (a H : ℝ) (ha : 1 ≤ a)
    (hsmall : ∀ x ∈ Set.Icc a (a + H),
      |iteratedDerivWithin k f (Set.Ici 1) x| * H ^ (k * (k + 1)) < (k.factorial : ℝ))
    (p : Fin (k + 1) → ℤ) (hp_mono : StrictMono p)
    (hp_mem : ∀ i, a ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ a + H)
    (hp_int : ∀ i, ∃ m : ℤ, f ((p i : ℤ) : ℝ) = (m : ℝ)) :
    ddiff (Finset.image (fun i => ((p i : ℤ) : ℝ)) Finset.univ) f = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ddiff (Finset.image (fun i ↦ ((p i : ℤ) : ℝ)) Finset.univ) f *
      (∏ p' ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p' ↦ p'.1 ≠ p'.2),
        ((p p'.1 : ℝ) - (p p'.2 : ℝ))) = (z : ℝ) := by
          exact ddiff_mul_prod_isInt p hp_mono.injective f hp_int

  obtain ⟨ξ, hξ⟩ : ∃ ξ ∈ Set.Ioo ((p 0 : ℝ)) ((p (Fin.last k) : ℝ)),
      ddiff (Finset.image (fun i ↦ ((p i : ℤ) : ℝ)) Finset.univ) f * (k.factorial : ℝ) = iteratedDeriv k f ξ := by
    convert exists_ddiff_eq k (by linarith) f (p 0 : ℝ) (p (Fin.last k) : ℝ) _ _ _ _ _ using 1
    · exact_mod_cast hp_mono (Nat.zero_lt_of_lt hk)
    · exact hf.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 <| by linarith [hp_mem 0]))
    · exact fun i j hij ↦ Int.cast_lt.mpr (hp_mono hij)
    · exact fun i ↦ ⟨mod_cast hp_mono.monotone (Nat.zero_le _), mod_cast hp_mono.monotone (Fin.le_last _)⟩

  have hP_bound : |∏ p' ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p' ↦ p'.1 ≠ p'.2),
      ((p p'.1 : ℝ) - (p p'.2 : ℝ))| ≤ H ^ (k * (k + 1)) := by
    rw [Finset.abs_prod]
    have hbd : ∀ p' ∈ (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p' ↦ p'.1 ≠ p'.2),
        |(p p'.1 : ℝ) - p p'.2| ≤ H := by
      intro p' _
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith [hp_mem p'.1, hp_mem p'.2]
    refine le_trans (Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) hbd) ?_
    norm_num [Finset.filter_not, Finset.card_sdiff]
    have hfilter : (Finset.univ.filter fun a : Fin (k + 1) × Fin (k + 1) ↦ a.1 = a.2) =
        Finset.image (fun i : Fin (k + 1) ↦ (i, i)) Finset.univ := by
      ext ⟨i, j⟩
      simp
    rw [hfilter]
    rw [Finset.card_image_of_injective _ fun i j hij ↦ by simpa using hij]
    norm_num [Nat.succ_mul]

  have hz_lt_one : |(z : ℝ)| < 1 := by
    have hderiv_lt : |iteratedDeriv k f ξ| * H ^ (k * (k + 1)) < k.factorial := by
      convert hsmall ξ ⟨by linarith [hξ.1.1, hp_mem 0], by linarith [hξ.1.2, hp_mem (Fin.last k)]⟩ using 1
      rw [iteratedDerivWithin_eq_iteratedDeriv]
      · exact uniqueDiffOn_Ici _
      · exact hf.contDiffAt (Ici_mem_nhds <| by linarith [hξ.1.1, hp_mem 0])
      · exact Set.mem_Ici.mpr (by linarith [hξ.1.1, hp_mem 0])
    rw [← hz, abs_mul]
    rw [← hξ.2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial)] at *
    nlinarith [show (k.factorial : ℝ) > 0 by positivity,
      mul_le_mul_of_nonneg_left hP_bound <|
        show (0 : ℝ) ≤ |ddiff (Finset.image (fun i : Fin (k + 1) ↦ (p i : ℝ)) Finset.univ) f| by positivity]
  norm_cast at hz_lt_one
  simp_all [Finset.prod_eq_zero_iff, sub_eq_zero, hp_mono.injective.eq_iff]

lemma block_common_poly (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (a H : ℝ) (ha : 1 ≤ a)
    (hsmall : ∀ x ∈ Set.Icc a (a + H),
      |iteratedDerivWithin k f (Set.Ici 1) x| * H ^ (k * (k + 1)) < (k.factorial : ℝ))
    (p : Fin (k + 2) → ℤ) (hp_mono : StrictMono p)
    (hp_mem : ∀ i, a ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ a + H)
    (hp_int : ∀ i, ∃ m : ℤ, f ((p i : ℤ) : ℝ) = (m : ℝ)) :
    ∃ Q : Polynomial ℝ, Q.natDegree < k ∧ ∀ i, f ((p i : ℤ) : ℝ) = Q.eval ((p i : ℤ) : ℝ) := by
  have hQ : ∀ (q : Fin (k + 1) → ℤ), StrictMono q → (∀ i, a ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ a + H) →
      (∀ i, ∃ m : ℤ, f ((q i : ℤ) : ℝ) = (m : ℝ)) →
      ∃ Q : Polynomial ℝ, Q.natDegree < k ∧ ∀ i : Fin (k + 1), f ((q i : ℤ) : ℝ) = Q.eval ((q i : ℤ) : ℝ) := by
    intros q hq_mono hq_mem hq_int
    set Q := Lagrange.interpolate (Finset.image (fun i ↦ ((q i : ℤ) : ℝ)) Finset.univ) id f with hQ_def
    have hQ_deg : Q.natDegree < k := by
      have hQ_coeff : Q.coeff k = 0 := by
        convert block_ddiff_zero f k hk hf a H ha hsmall q hq_mono hq_mem hq_int using 1
        rw [show ddiff (Finset.image (fun i : Fin (k + 1) ↦ (q i : ℝ)) Finset.univ) f =
          Q.coeff (Finset.card (Finset.image (fun i : Fin (k + 1) ↦ (q i : ℝ)) Finset.univ) - 1) from rfl]
        rw [Finset.card_image_of_injective _ fun i j hij ↦ by simpa [hq_mono.injective.eq_iff] using hij]
        simp [Finset.card_univ]
      have hQ_degle : Q.degree ≤ k := by
        convert Lagrange.degree_interpolate_le _ _
        · rw [Finset.card_image_of_injective _ fun i j hij ↦ by simpa [hq_mono.injective.eq_iff] using hij]
          simp
        · exact fun x hx y hy hxy ↦ hxy
      refine lt_of_le_of_ne (Polynomial.natDegree_le_of_degree_le hQ_degle) fun h ↦ ?_
      rw [← h, Polynomial.coeff_natDegree] at hQ_coeff
      simp_all only [mem_Icc, and_imp, Lagrange.interpolate_apply, leadingCoeff_eq_zero, degree_zero, bot_le,
        natDegree_zero, Q]
      subst h
      simp_all only [nonpos_iff_eq_zero, OfNat.ofNat_ne_zero]
    use Q
    simp_all
    intro i
    rw [Polynomial.eval_finset_sum, Finset.sum_eq_single (q i : ℝ)] <;> simp [Lagrange.basis]
    · simp [Polynomial.eval_prod, Lagrange.basisDivisor]
      rw [Finset.prod_eq_one fun x hx ↦ by
        rw [inv_mul_cancel₀]
        exact sub_ne_zero_of_ne (by simp_all only [Lagrange.interpolate_apply, Finset.mem_erase, ne_eq, Finset.mem_image, Finset.mem_univ, true_and, Q]; obtain ⟨left, right⟩ := hx; obtain ⟨w, h⟩ := right; subst h; simp_all only [Int.cast_inj]; apply Aesop.BuiltinRules.not_intro; intro a_1; simp_all only [not_true_eq_false])]
      ring
    · intro j hj
      right
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem (by simp_all only [Lagrange.interpolate_apply, ne_eq, Int.cast_inj, Q]; apply Aesop.BuiltinRules.not_intro; intro a_1; simp_all only [not_true_eq_false])
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by simp)
  obtain ⟨Q1, hQ1⟩ := hQ (fun i ↦ p (Fin.castSucc i)) (hp_mono.comp Fin.strictMono_castSucc)
    (fun i ↦ hp_mem _) (fun i ↦ hp_int _)
  obtain ⟨Q2, hQ2⟩ := hQ (fun i ↦ p (Fin.succ i)) (fun i j hij ↦ hp_mono (Nat.succ_lt_succ hij))
    (fun i ↦ hp_mem _) (fun i ↦ hp_int _)
  have hQ_eq : Q1 = Q2 := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (Finset.image (fun i : Fin k ↦ (p (Fin.succ (Fin.castSucc i)) : ℝ)) Finset.univ) ?_ ?_
    · rw [Finset.card_image_of_injective _ fun i j hij ↦ _] <;> norm_num [Fin.ext_iff, hp_mono.injective.eq_iff] at *
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt
        (lt_of_le_of_lt (Polynomial.degree_le_natDegree) (WithBot.coe_lt_coe.mpr hQ1.1))
        (lt_of_le_of_lt (Polynomial.degree_le_natDegree) (WithBot.coe_lt_coe.mpr hQ2.1)))
    · grind +extAll
  use Q1
  simp_all [Fin.forall_fin_succ]

lemma block_card_le (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hone : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≠ y →
      iteratedDerivWithin k f (Set.Ici 1) x = 0 → iteratedDerivWithin k f (Set.Ici 1) y = 0 →
      False)
    (a H : ℝ) (ha : 1 ≤ a)
    (hsmall : ∀ x ∈ Set.Icc a (a + H),
      |iteratedDerivWithin k f (Set.Ici 1) x| * H ^ (k * (k + 1)) < (k.factorial : ℝ)) :
    {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + H ∧ ∃ m : ℤ, f (t : ℝ) = (m : ℝ)}.ncard ≤ k + 1 := by
  contrapose! hone with h
  have h_finite : Set.Finite {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + H ∧ ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} := by
    exact Set.finite_of_ncard_pos (pos_of_gt h)
  obtain ⟨s,
    hs⟩ : ∃ s : Finset ℤ, s.card = k + 2 ∧ ∀ t ∈ s, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + H ∧ ∃ m : ℤ, f (t : ℝ) = (m : ℝ) := by
    have := Set.Finite.exists_finset_coe h_finite
    obtain ⟨s', hs'⟩ := this
    refine Exists.elim (Finset.exists_subset_card_eq
      (by linarith [Set.ncard_coe_finset s' ▸ hs'.symm ▸ h] : k + 2 ≤ s'.card)) fun t ht ↦ ?_
    exact ⟨t, ht.2, fun x hx ↦ hs'.subset <| Finset.mem_coe.1 <| ht.1 hx⟩
  obtain ⟨p, hp_mono, hp_mem⟩ : ∃ p : Fin (k + 2) → ℤ, StrictMono p ∧ ∀ i, p i ∈ s := by
    refine ⟨fun i ↦ s.orderEmbOfFin hs.1 i, ?_, fun i ↦ ?_⟩
    · first | rfl | intro a_1 b a_2; simp_all only [mem_Icc, and_imp, OrderEmbedding.lt_iff_lt]
    · simp
  obtain ⟨Q, hQdeg, hQ⟩ : ∃ Q : Polynomial ℝ, Q.natDegree < k ∧ ∀ i, f ((p i : ℤ) : ℝ) = Q.eval ((p i : ℤ) : ℝ) := by
    apply block_common_poly f k hk hf a H ha hsmall p hp_mono (fun i ↦ ⟨hs.right (p i) (hp_mem i) |>.1,
      hs.right (p i) (hp_mem i) |>.2.1⟩) (fun i ↦ hs.right (p i) (hp_mem i) |>.2.2)
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hξ₁ξ₂, hξ₁_zero, hξ₂_zero⟩ :
      ∃ ξ₁ ξ₂ : ℝ, ξ₁ ∈ Set.Ioo (p 0 : ℝ) (p (Fin.last (k + 1)) : ℝ) ∧
        ξ₂ ∈ Set.Ioo (p 0 : ℝ) (p (Fin.last (k + 1)) : ℝ) ∧ ξ₁ ≠ ξ₂ ∧
        iteratedDeriv k (fun x ↦ f x - Q.eval x) ξ₁ = 0 ∧ iteratedDeriv k (fun x ↦ f x - Q.eval x) ξ₂ = 0 := by
    apply exists_two_iteratedDeriv_eq_zero (n := k) (z := fun i ↦ (p i : ℝ))
    · omega
    · exact_mod_cast hp_mono (Fin.last_pos)
    · apply ContDiffOn.sub
      · exact hf.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 <|
          mod_cast hs.2 _ (hp_mem _) |>.1.trans' ha))
      · refine ContDiff.contDiffOn ?_
        simpa only [Polynomial.eval_eq_sum_range] using
          ContDiff.sum fun i hi ↦ ContDiff.mul contDiff_const (by fun_prop)
    · exact fun i j hij ↦ Int.cast_lt.mpr (hp_mono hij)
    · exact fun i ↦ ⟨mod_cast hp_mono.monotone (Nat.zero_le _), mod_cast hp_mono.monotone (Fin.le_last _)⟩
    · simp_all
  have hξ₁_sub : iteratedDeriv k (fun x ↦ f x - Q.eval x) ξ₁ =
      iteratedDeriv k f ξ₁ - iteratedDeriv k (fun x ↦ Q.eval x) ξ₁ := by
    apply iteratedDeriv_sub
    · exact hf.contDiffAt (Ici_mem_nhds <|
        by linarith [hξ₁.1, show (p 0 : ℝ) ≥ 1 by exact_mod_cast ha.trans (hs.2 _ (hp_mem 0) |>.1)])
    · simp [Polynomial.eval_eq_sum_range]
      fun_prop
  have hξ₂_sub : iteratedDeriv k (fun x ↦ f x - Q.eval x) ξ₂ =
      iteratedDeriv k f ξ₂ - iteratedDeriv k (fun x ↦ Q.eval x) ξ₂ := by
    apply iteratedDeriv_sub
    · refine hf.contDiffAt (Ici_mem_nhds ?_)
      grind +splitIndPred
    · simp [Polynomial.eval_eq_sum_range]
      exact ContDiffAt.sum fun _ _ ↦ ContDiffAt.mul (contDiffAt_const) (contDiffAt_id.pow _)
  have hξ₁_zero : iteratedDeriv k (fun x ↦ Q.eval x) ξ₁ = 0 := by
    convert iteratedDeriv_eval_top Q k (by linarith) ξ₁ using 1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hQdeg, MulZeroClass.mul_zero]
  have hξ₂_zero : iteratedDeriv k (fun x ↦ Q.eval x) ξ₂ = 0 := by
    rw [iteratedDeriv_eval_top] <;> norm_num [hQdeg]
    · exact Or.inr <| Polynomial.coeff_eq_zero_of_natDegree_lt hQdeg
    · linarith
  use ξ₁, ξ₂
  simp_all
  refine ⟨by linarith [hs.2 (p 0) (hp_mem 0)], by linarith [hs.2 (p 0) (hp_mem 0)], ?_, ?_⟩ <;>
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici _)
        (hf.contDiffAt (Ici_mem_nhds (by linarith [hs.2 (p 0) (hp_mem 0)])))
        (by
          norm_num
          linarith [hs.2 (p 0) (hp_mem 0)])] <;>
      linarith

lemma count_of_block_bound (S : Set ℤ) (B : ℕ) (c e : ℝ) (hc : 0 < c) (he0 : 0 < e)
    (he1 : e ≤ 1)
    (hblock : ∀ a : ℝ, 1 ≤ a →
      (S ∩ {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + c * a ^ e}).ncard ≤ B) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (S ∩ {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ)}) : ℝ) ≤
        C * (N : ℝ) ^ α := by

  set g : ℕ → ℕ := fun m ↦ (S ∩ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ (2 ^ m : ℝ)}).ncard

  have h_recurrence : ∀ m : ℕ, g (m + 1) ≤ g m + B * (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1) := by
    intro m
    have h_cover : (S ∩ {t : ℤ | (2 ^ m : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (2 ^ (m + 1) : ℝ)}).ncard ≤
        B * (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1) := by

      have h_cover_sub : {t : ℤ | (2 ^ m : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (2 ^ (m + 1) : ℝ)} ⊆
          ⋃ i ∈ Finset.range (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1),
            {t : ℤ | (2 ^ m + i * c * (2 ^ m) ^ e : ℝ) ≤ (t : ℝ) ∧
              (t : ℝ) ≤ (2 ^ m + (i + 1) * c * (2 ^ m) ^ e : ℝ)} := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := ht
        have h_block : ∃ i ∈ Finset.range (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1),
            (2 ^ m + i * c * (2 ^ m) ^ e : ℝ) ≤ (t : ℝ) ∧
              (t : ℝ) ≤ (2 ^ m + (i + 1) * c * (2 ^ m) ^ e : ℝ) := by
          refine ⟨⌊(t - 2 ^ m) / (c * (2 ^ m) ^ e)⌋₊, ?_, ?_, ?_⟩ <;> norm_num
          · apply Nat.le_of_lt_succ
            rw [Nat.floor_lt', div_lt_iff₀] <;> norm_num [pow_succ'] at *
            · nlinarith [Nat.le_ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)), show (0 : ℝ) < c * (2 ^ m) ^ e by positivity,
                div_mul_cancel₀ (2 ^ m : ℝ) (show (c * (2 ^ m) ^ e) ≠ 0 by positivity)]
            · positivity
          · have hnn : 0 ≤ (t - 2 ^ m : ℝ) / (c * (2 ^ m) ^ e) :=
              div_nonneg (sub_nonneg.mpr ht1.le) (by positivity)
            nlinarith [Nat.floor_le hnn, show 0 < c * (2 ^ m) ^ e by positivity,
              mul_div_cancel₀ (t - 2 ^ m : ℝ) (by positivity : (c * (2 ^ m) ^ e) ≠ 0)]
          · nlinarith [Nat.lt_floor_add_one ((t - 2 ^ m : ℝ) / (c * (2 ^ m) ^ e)),
              show 0 < c * (2 ^ m : ℝ) ^ e by positivity,
              mul_div_cancel₀ (t - 2 ^ m : ℝ) (show (c * (2 ^ m : ℝ) ^ e) ≠ 0 by positivity)]
        simp_all only [Finset.mem_range, Order.lt_add_one_iff, mem_iUnion, mem_setOf_eq, exists_and_left, exists_prop]
        obtain ⟨w, h⟩ := h_block
        obtain ⟨left, right⟩ := h
        obtain ⟨left_1, right⟩ := right
        apply Exists.intro
        · apply And.intro
          on_goal 2 => apply And.intro
          on_goal 3 => { exact right
          }
          · simp_all only
          · simp_all only

      have h_block_bound : ∀ i ∈ Finset.range (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1),
          (S ∩ {t : ℤ | (2 ^ m + i * c * (2 ^ m) ^ e : ℝ) ≤ (t : ℝ) ∧
            (t : ℝ) ≤ (2 ^ m + (i + 1) * c * (2 ^ m) ^ e : ℝ)}).ncard ≤ B := by
        intro i hi
        refine le_trans ?_ (hblock (2 ^ m + i * c * (2 ^ m) ^ e) ?_)
        · fapply Set.ncard_le_ncard
          · intro t ht
            simp_all [add_mul, add_assoc]
            apply le_trans ht.2.2
            gcongr
            exact le_add_of_nonneg_right (by positivity)
          · refine Set.Finite.subset (Set.finite_Icc (⌈2 ^ m + i * c * (2 ^ m) ^ e⌉)
              (⌊2 ^ m + i * c * (2 ^ m) ^ e + c * (2 ^ m + i * c * (2 ^ m) ^ e) ^ e⌋)) ?_
            exact fun x hx ↦ ⟨Int.ceil_le.mpr hx.2.1, Int.le_floor.mpr hx.2.2⟩
        · exact le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (by positivity)
      have h_union_bound : (S ∩ ⋃ i ∈ Finset.range (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1),
          {t : ℤ | (2 ^ m + i * c * (2 ^ m) ^ e : ℝ) ≤ (t : ℝ) ∧
            (t : ℝ) ≤ (2 ^ m + (i + 1) * c * (2 ^ m) ^ e : ℝ)}).ncard ≤
          ∑ i ∈ Finset.range (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m) ^ e)) + 1),
            (S ∩ {t : ℤ | (2 ^ m + i * c * (2 ^ m) ^ e : ℝ) ≤ (t : ℝ) ∧
              (t : ℝ) ≤ (2 ^ m + (i + 1) * c * (2 ^ m) ^ e : ℝ)}).ncard := by
        convert Finset.set_ncard_biUnion_le _ _ using 2
        simp_all only [Finset.mem_range, Order.lt_add_one_iff]
        ext x : 1
        simp_all only [mem_inter_iff, mem_iUnion, mem_setOf_eq, exists_and_left, exists_prop]
      refine le_trans ?_ (h_union_bound.trans ?_)
      · apply Set.ncard_le_ncard
        · exact fun x hx ↦ ⟨hx.1, h_cover_sub hx.2⟩
        · refine Set.Finite.subset (Set.finite_Icc
            (-⌈2 ^ m + (⌈2 ^ m / (c * (2 ^ m) ^ e)⌉₊ + 1) * c * (2 ^ m) ^ e⌉₊ : ℤ)
            ⌈2 ^ m + (⌈2 ^ m / (c * (2 ^ m) ^ e)⌉₊ + 1) * c * (2 ^ m) ^ e⌉₊) ?_
          simp [Set.subset_def]
          intro x hx i hi₁ hi₂ hi₃
          constructor <;> norm_num at *
          · refine Int.le_of_lt_add_one ?_
            rw [← @Int.cast_lt ℝ]
            push_cast
            nlinarith [Nat.le_ceil (2 ^ m + (⌈2 ^ m / (c * (2 ^ m) ^ e)⌉₊ + 1) * c * (2 ^ m) ^ e),
              show (0 : ℝ) ≤ c * (2 ^ m) ^ e by positivity, show (0 : ℝ) ≤ 2 ^ m by positivity]
          · refine Int.le_of_lt_add_one ?_
            rw [← @Int.cast_lt ℝ]
            push_cast
            nlinarith [Nat.le_ceil (2 ^ m + (⌈2 ^ m / (c * (2 ^ m) ^ e)⌉₊ + 1) * c * (2 ^ m) ^ e),
              show (i : ℝ) ≤ ⌈2 ^ m / (c * (2 ^ m) ^ e)⌉₊ by exact_mod_cast hi₂,
              show (0 : ℝ) < c * (2 ^ m) ^ e by positivity]
      · simpa [mul_comm] using Finset.sum_le_sum h_block_bound
    have hfin : (S ∩ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 ^ (m + 1)}).Finite := by
      refine (Set.finite_Icc (0 : ℤ) (2 ^ (m + 1))).subset ?_
      intro t ht
      obtain ⟨_, h1, h2⟩ := ht
      constructor
      · have : (0 : ℝ) < t := by linarith
        exact_mod_cast this.le
      · exact_mod_cast h2
    have hsub : S ∩ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 ^ (m + 1)} ⊆
        (S ∩ {t : ℤ | (2 ^ m : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ (2 ^ (m + 1) : ℝ)}) ∪
          (S ∩ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 ^ m}) := by
      intro t ⟨hS, h1, h2⟩
      by_cases h : (2 ^ m : ℝ) < t
      · exact Or.inl ⟨hS, h, h2⟩
      · exact Or.inr ⟨hS, h1, not_lt.mp h⟩
    calc g (m + 1) ≤ _ := Set.ncard_le_ncard hsub ((hfin.subset (by
              intro t ht; rcases ht with ht | ht
              · exact ⟨ht.1, (by
                  have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
                  have := ht.2.1; linarith), ht.2.2⟩
              · exact ⟨ht.1, ht.2.1, ht.2.2.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩)))
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ _ := by
        have := h_cover
        show _ + g m ≤ g m + _
        omega

  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, g m ≤ C * (2 ^ m : ℝ) ^ (max (1 - e) (1 / 2)) := by

    obtain ⟨C',
      hC'⟩ : ∃ C' : ℝ, ∀ m : ℕ, (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m : ℝ) ^ e)) + 1) ≤
          C' * ((2 ^ m : ℝ) ^ (1 - e) + 1) := by

      have h_ceil_bound : ∀ m : ℕ, (Nat.ceil ((2 ^ m : ℝ) / (c * (2 ^ m : ℝ) ^ e)) : ℝ) ≤
          (2 ^ m : ℝ) / (c * (2 ^ m : ℝ) ^ e) + 1 := by
        exact fun m ↦ le_of_lt <| Nat.ceil_lt_add_one <| by positivity

      have h_exp : ∀ m : ℕ, (2 ^ m : ℝ) / (c * (2 ^ m : ℝ) ^ e) = (2 ^ m : ℝ) ^ (1 - e) / c := by
        intro m
        rw [Real.rpow_sub (by positivity), Real.rpow_one]
        ring
      use 2 / c + 1
      intro m
      specialize h_ceil_bound m
      specialize h_exp m
      ring_nf at *
      nlinarith [inv_pos.mpr hc, mul_inv_cancel₀ hc.ne', show (1 : ℝ) ≤ 2 ^ m from one_le_pow₀ (by norm_num),
        show (2 ^ m : ℝ) ^ (1 - e) ≥ 1 from Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)]

    obtain ⟨C'', hC''⟩ : ∃ C'' : ℝ, ∀ m : ℕ, (g m : ℝ) ≤ C'' * (∑ i ∈ Finset.range m,
      (2 ^ i : ℝ) ^ (1 - e) + m + 1) := by
      use (g 0 + B * C') + 1
      intro m
      induction' m with m ih <;> norm_num [Finset.sum_range_succ] at *
      · refine le_add_of_le_of_nonneg (le_add_of_nonneg_right <| mul_nonneg (Nat.cast_nonneg _) ?_) zero_le_one
        have := hC' 0
        norm_num at this
        linarith
      · refine le_trans (Nat.cast_le.mpr (h_recurrence m)) ?_
        norm_num at *
        refine le_trans (add_le_add ih (mul_le_mul_of_nonneg_left (hC' m) (Nat.cast_nonneg _))) ?_
        have hC'0 : 0 ≤ C' := by
          have := hC' 0
          norm_num at this
          linarith
        nlinarith [show 0 ≤ (B : ℝ) * C' from mul_nonneg (Nat.cast_nonneg _) hC'0,
          show (2 ^ m : ℝ) ^ (1 - e) ≥ 0 by positivity]

    obtain ⟨C''', hC'''⟩ : ∃ C''' : ℝ, ∀ m : ℕ, (∑ i ∈ Finset.range m,
      (2 ^ i : ℝ) ^ (1 - e)) ≤ C''' * (2 ^ m : ℝ) ^ (max (1 - e) (1 / 2)) := by
      by_cases h_case : 1 - e ≤ 1 / 2
      ·
        have h_sum_bound_case1 : ∀ m : ℕ, (∑ i ∈ Finset.range m, (2 ^ i : ℝ) ^ (1 - e)) ≤ (∑ i ∈ Finset.range m,
          (2 ^ i : ℝ) ^ (1 / 2 : ℝ)) := by
          exact fun m ↦ Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) h_case

        have h_geo_series : ∃ C''' : ℝ, ∀ m : ℕ, (∑ i ∈ Finset.range m,
          (2 ^ i : ℝ) ^ (1 / 2 : ℝ)) ≤ C''' * (2 ^ m : ℝ) ^ (1 / 2 : ℝ) := by
          use 2 / (Real.sqrt 2 - 1)
          intro m
          rw [div_mul_eq_mul_div, le_div_iff₀] <;> norm_num [← Real.sqrt_eq_rpow]
          · induction m <;> norm_num [Finset.sum_range_succ, pow_succ'] at *
            nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two, Real.sqrt_nonneg (2 ^ ‹_› : ℝ),
              Real.sq_sqrt (show 0 ≤ 2 ^ ‹_› by positivity)]
          · norm_num [Real.lt_sqrt]
        exact ⟨h_geo_series.choose,
          fun m ↦ le_trans (h_sum_bound_case1 m) (le_trans (h_geo_series.choose_spec m) (by rw [max_eq_right h_case]))⟩
      ·
        have h_sum_bound_case2 : ∀ m : ℕ, (∑ i ∈ Finset.range m,
          (2 ^ i : ℝ) ^ (1 - e)) ≤ (2 ^ m : ℝ) ^ (1 - e) / (2 ^ (1 - e) - 1) := by
          intro m
          rw [le_div_iff₀ (sub_pos.mpr <| Real.one_lt_rpow one_lt_two <| by linarith)]
          induction' m with m ih <;> norm_num [Finset.sum_range_succ, pow_succ'] at *
          rw [Real.mul_rpow (by positivity) (by positivity)]
          linarith
        use 1 / (2 ^ (1 - e) - 1)
        intro m
        convert h_sum_bound_case2 m using 1
        rw [max_eq_left (by linarith)]
        ring

    obtain ⟨C'''', hC''''⟩ : ∃ C'''' : ℝ, ∀ m : ℕ, (m : ℝ) ≤ C'''' * (2 ^ m : ℝ) ^ (max (1 - e) (1 / 2)) := by
      use 2 / Real.log 2
      intro m
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      norm_num [Real.rpow_def_of_pos]
      ring_nf
      (
      have hmnn : (0 : ℝ) ≤ m * Real.log 2 * max (1 - e) (1 / 2) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)) (by positivity)
      nlinarith [Real.add_one_le_exp (m * Real.log 2 * max (1 - e) (1 / 2)), Real.log_pos one_lt_two,
        show (0 : ℝ) ≤ m * Real.log 2 by positivity, hmnn,
        show (max (1 - e) (1 / 2) : ℝ) ≥ 1 / 2 from le_max_right _ _])
    use C'' * (C''' + C'''' + 1)
    intro m
    specialize hC'' m
    specialize hC''' m
    specialize hC'''' m
    rcases lt_trichotomy C'' 0 with hC'' | rfl | hC'' <;> norm_num at *
    · nlinarith [show 0 ≤ ∑ i ∈ Finset.range m,
        (2 ^ i : ℝ) ^ (1 - e) from Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _,
        show 0 ≤ (m : ℝ) by positivity]
    · exact hC''
    · have h1 : (1 : ℝ) ≤ (2 ^ m) ^ max (1 - e) (1 / 2) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
      nlinarith [h1]
  refine ⟨Max.max C 1 * 2 ^ (Max.max (1 - e) (1 / 2)), Max.max (1 - e) (1 / 2), ?_, ?_, ?_, ?_⟩ <;> norm_num
  · positivity
  · linarith
  · intro N hN
    have h_card : (S ∩ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ N}).ncard ≤ g (Nat.log 2 N + 1) := by
      fapply Set.ncard_le_ncard
      · exact fun x hx ↦ ⟨hx.1, hx.2.1,
          hx.2.2.trans <| mod_cast Nat.le_of_lt <| Nat.lt_pow_succ_log_self (by decide) _⟩
      · exact Set.Finite.subset (Set.finite_Icc (1 : ℤ) (2 ^ (Nat.log 2 N + 1))) fun x hx ↦ ⟨mod_cast hx.2.1,
          mod_cast hx.2.2⟩
    refine le_trans (Nat.cast_le.mpr h_card) (le_trans (hC _) ?_)
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    · norm_num
    · exact_mod_cast by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hN.ne')

theorem integerValue_count_sublinear
    (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hmono : StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1))
    (C₀ β : ℝ) (hβ : 0 < β)
    (hrate : ∀ x : ℝ, 1 ≤ x → |iteratedDerivWithin k f (Set.Ici 1) x| ≤ C₀ * x ^ (-β)) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧
          ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} : ℝ) ≤ C * (N : ℝ) ^ α := by

  have hone : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x ≠ y →
      iteratedDerivWithin k f (Set.Ici 1) x = 0 →
      iteratedDerivWithin k f (Set.Ici 1) y = 0 → False := by
    intro x y hx hy hxy hx0 hy0
    apply hxy
    rcases hmono with hm | hm <;>
      exact hm.injOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) (by rw [hx0, hy0])

  set n : ℕ := k * (k + 1) with hn_def
  have hnpos : 0 < n := by
    rw [hn_def]
    positivity
  have hkk : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  set C₀' : ℝ := max C₀ 1 with hC₀'
  have hC₀'pos : 0 < C₀' := lt_of_lt_of_le one_pos (le_max_right _ _)

  set e : ℝ := min (β / (n : ℝ)) 1 with he_def
  have he0 : 0 < e := lt_min (by positivity) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hek : e * (n : ℝ) ≤ β := by
    calc e * (n : ℝ) ≤ (β / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hkk)
      _ = β := by field_simp
  set c : ℝ := (k.factorial / (C₀' + 1)) ^ (1 / (n : ℝ)) with hc_def
  have hcpos : 0 < c := by
    apply Real.rpow_pos_of_pos
    positivity
  have hcpow : c ^ n = k.factorial / (C₀' + 1) := by
    rw [hc_def, ← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity)]
    rw [one_div, inv_mul_cancel₀ (ne_of_gt hkk), Real.rpow_one]
  have hbound_c : C₀' * c ^ n < (k.factorial : ℝ) := by
    rw [hcpow]
    have hkfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 : C₀' / (C₀' + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    calc C₀' * ((k.factorial : ℝ) / (C₀' + 1))
        = (k.factorial : ℝ) * (C₀' / (C₀' + 1)) := by ring
      _ < (k.factorial : ℝ) * 1 := mul_lt_mul_of_pos_left h1 hkfac
      _ = (k.factorial : ℝ) := by ring

  set S : Set ℤ := {t : ℤ | ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} with hS

  have hblock : ∀ a : ℝ, 1 ≤ a →
      (S ∩ {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + c * a ^ e}).ncard ≤ k + 1 := by
    intro a ha
    have hapos : (0 : ℝ) < a := by linarith
    have hHpos : 0 < c * a ^ e := by positivity
    have hsmall : ∀ x ∈ Set.Icc a (a + c * a ^ e),
        |iteratedDerivWithin k f (Set.Ici 1) x| * (c * a ^ e) ^ n <
          (k.factorial : ℝ) := by
      intro x hx
      have hx1 : 1 ≤ x := le_trans ha hx.1
      have hxa : a ≤ x := hx.1
      have hxpos : (0 : ℝ) < x := by linarith

      have hd : |iteratedDerivWithin k f (Set.Ici 1) x| ≤ C₀' * a ^ (-β) := by
        calc |iteratedDerivWithin k f (Set.Ici 1) x| ≤ C₀ * x ^ (-β) := hrate x hx1
          _ ≤ C₀' * x ^ (-β) := by
              apply mul_le_mul_of_nonneg_right (le_max_left _ _)
              positivity
          _ ≤ C₀' * a ^ (-β) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀'pos)
              rw [Real.rpow_neg (le_of_lt hapos), Real.rpow_neg (le_of_lt hxpos)]
              apply inv_anti₀ (by positivity)
              exact Real.rpow_le_rpow (le_of_lt hapos) hxa (le_of_lt hβ)

      have hae : (a ^ e) ^ n = a ^ (e * (n : ℝ)) := by
        rw [← Real.rpow_natCast (a ^ e) n, ← Real.rpow_mul (le_of_lt hapos)]
      have hpow : (c * a ^ e) ^ n = c ^ n * a ^ (e * (n : ℝ)) := by
        rw [mul_pow, hae]
      have haβ : a ^ (e * (n : ℝ)) ≤ a ^ β :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hek

      calc |iteratedDerivWithin k f (Set.Ici 1) x| * (c * a ^ e) ^ n
          = |iteratedDerivWithin k f (Set.Ici 1) x| *
              (c ^ n * a ^ (e * (n : ℝ))) := by rw [hpow]
        _ ≤ (C₀' * a ^ (-β)) * (c ^ n * a ^ β) := by
            apply mul_le_mul hd _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left haβ (by positivity)
        _ = C₀' * c ^ n * (a ^ (-β) * a ^ β) := by ring
        _ = C₀' * c ^ n := by
            rw [← Real.rpow_add hapos]
            norm_num
        _ < (k.factorial : ℝ) := hbound_c
    have hcard := block_card_le f k hk hf hone a (c * a ^ e) ha hsmall
    calc (S ∩ {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + c * a ^ e}).ncard
        = {t : ℤ | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ a + c * a ^ e ∧
            ∃ m : ℤ, f (t : ℝ) = (m : ℝ)}.ncard := by
          congr 1
          ext t
          simp only [hS, Set.mem_inter_iff, Set.mem_setOf_eq]
          tauto
      _ ≤ k + 1 := hcard
  obtain ⟨C, α, hC, hα0, hα1, hbound⟩ :=
    count_of_block_bound S (k + 1) c e hcpos he0 he1 hblock
  refine ⟨C, α, hC, hα0, hα1, fun N hN ↦ ?_⟩
  have hset : {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧
      ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} =
      S ∩ {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ)} := by
    ext t
    simp only [hS, Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  rw [hset]
  exact hbound N hN

end IntegerPointsSublinear

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerAlgebra.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial

open ResolventConstruction

lemma irreducible_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {f : Polynomial R} (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    Irreducible (f.map (algebraMap R K)) := by
  exact (hf_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hf_irr

lemma irreducible_over_ratFunc
    {f : Polynomial (Polynomial ℚ)} (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    Irreducible (f.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
  exact irreducible_map_fractionRing hf_monic hf_irr

lemma cauchy_root_bound {p : Polynomial ℂ} (hp : p.Monic) {α : ℂ} (hα : p.IsRoot α) :
    ‖α‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases hα_le_one : ‖α‖ ≤ 1
  · exact le_add_of_le_of_nonneg hα_le_one <| Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  ·
    have h_div : ‖α‖ ^ p.natDegree ≤ (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖α‖ ^ (p.natDegree - 1) := by
      have h_eq : ‖α‖ ^ p.natDegree = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * α ^ i‖ := by
        simp_all [Polynomial.eval_eq_sum_range]
        simp_all [Finset.sum_range_succ]
        rw [eq_neg_of_add_eq_zero_left hα, norm_neg, norm_pow]
      rw [h_eq]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simpa [abs_mul] using mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
        (by positivity)
    rcases n : p.natDegree with (_ | n) <;> simp_all [pow_succ']
    nlinarith [pow_pos (zero_lt_one.trans hα_le_one) ‹_›]

lemma cauchy_root_bound_max {p : Polynomial ℂ} (hp : p.Monic) {α : ℂ} (hα : p.IsRoot α)
    (_hd : 1 ≤ p.natDegree)
    {B : ℝ} (hB : ∀ i, i < p.natDegree → ‖p.coeff i‖ ≤ B) :
    ‖α‖ ≤ 1 + p.natDegree * B := by

  have h_cauchy : ‖α‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    exact cauchy_root_bound hp hα
  exact h_cauchy.trans
    (by simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.range p.natDegree) ↦ hB i (Finset.mem_range.mp hi))

def boundedMonicPolys (k : ℕ) (B : ℤ) : Set (Polynomial ℤ) :=
  {g : Polynomial ℤ | g.Monic ∧ g.natDegree = k ∧
    ∀ i, i < k → |g.coeff i| ≤ B}

lemma infinite_complement_of_sublinear_ncard {S : Set ℤ} {C : ℝ} {α : ℝ}
    (_hC : 0 < C) (hα : α < 1)
    (hS : ∀ N : ℕ, 0 < N →
      (Set.ncard (S ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α) :
    Set.Infinite Sᶜ := by
  by_contra h

  obtain ⟨m, hm⟩ :
      ∃ m : ℕ, ∀ N : ℕ, 0 < N → (S ∩ Set.Icc (-N : ℤ) N).ncard ≥ (2 * N + 1) - m := by

    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Set.ncard (Sᶜ) := by
      exact ⟨_, rfl⟩

    use m
    intro N hN_pos
    have h_card :
        (S ∩ Set.Icc (-N : ℤ) N).ncard + (Sᶜ ∩ Set.Icc (-N : ℤ) N).ncard = 2 * N + 1 := by
      rw [← Set.ncard_union_eq]
      · rw [show S ∩ Set.Icc (-N : ℤ) N ∪ Sᶜ ∩ Set.Icc (-N : ℤ) N = Set.Icc (-N : ℤ) N by
          ext x
          by_cases hx : x ∈ S <;> simp_all]
        norm_num [Set.ncard_eq_toFinset_card']
        ring_nf
        norm_cast
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.1 hx₁.1
    simp at *
    have hsub : Set.ncard (Sᶜ ∩ Set.Icc (-N : ℤ) N) ≤ m := by
      rw [hm]
      exact Set.ncard_le_ncard (fun x hx ↦ hx.1) h
    linarith

  obtain ⟨N, hN⟩ :
      ∃ N : ℕ, 0 < N ∧ (2 * N + 1 - m : ℝ) > C * N ^ α := by

    have h_lim :
        Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ α / (N : ℝ)) Filter.atTop (nhds 0) := by
      have h_lim_sub : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by linarith : 0 < - (α - 1)) |> Filter.Tendsto.comp
            <| tendsto_natCast_atTop_atTop)
      refine h_lim_sub.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      rw [Real.rpow_sub_one (by positivity)]
      ring
    have := h_lim.eventually (gt_mem_nhds <| show 0 < 1 / 2 by norm_num)
    rw [Filter.eventually_atTop] at this
    rcases this with ⟨N, hN⟩
    refine ⟨N + m + 1, by positivity, ?_⟩
    have := hN (N + m + 1) (by linarith)
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast at *
    linarith
  specialize hm N hN.1
  rw [ge_iff_le, tsub_le_iff_right] at hm
  have hnc : (2 * N + 1 : ℝ) ≤ (S ∩ Set.Icc (-N : ℤ) N |> Set.ncard : ℝ) + m := by
    exact_mod_cast hm
  linarith [hS N hN.1]

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerRootLocus.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial

open ResolventConstruction

def toRatFunc : Polynomial ℤ →+* FractionRing (Polynomial ℚ) :=
  (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp
    (mapRingHom (Int.castRingHom ℚ))

lemma eval_map_evalRingHom_eq (P : Polynomial (Polynomial ℤ)) (t y : ℤ) :
    (P.map (Polynomial.evalRingHom t)).eval y = (P.eval (Polynomial.C y)).eval t := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_eval_map, Polynomial.eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.eval₂_monomial]

lemma eval_C_ne_zero_of_no_root
    (P : Polynomial (Polynomial ℤ))
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a)
    (y : ℤ) : P.eval (Polynomial.C y) ≠ 0 := by
  intro h
  apply hP_no_root (toRatFunc (Polynomial.C y))
  unfold Polynomial.IsRoot
  have : (P.map toRatFunc).eval (toRatFunc (Polynomial.C y))
      = toRatFunc (P.eval (Polynomial.C y)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [this, h, map_zero]

lemma int_root_locus_small_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, y ^ 2 ≤ (N : ℤ) ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by

  set m := ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natDegree
  refine ⟨3 * (m + 1), ?_, ?_⟩ <;> norm_num
  · positivity
  · intro N hN_pos
    set s := Nat.sqrt N
    have h_card :
        Set.ncard ({t : ℤ | ∃ y : ℤ, y^2 ≤ (N : ℤ) ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (2 * s + 1) * m := by
      have h_card_y : ∀ y : ℤ, y^2 ≤ (N : ℤ) →
          Set.ncard ({t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ m := by
        intro y hy
        have hQ_nonzero : P.eval (Polynomial.C y) ≠ 0 := by
          apply eval_C_ne_zero_of_no_root P hP_no_root y
        have hQ_natDegree : (P.eval (Polynomial.C y)).natDegree ≤ m := by
          rw [Polynomial.eval_eq_sum_range]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le ?_)
          intro i hi
          by_cases hi' : P.coeff i = 0 <;> simp_all
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Polynomial.natDegree (P.coeff i)))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          exact le_trans (Polynomial.natDegree_mul_le ..) (by norm_num)
        have hQ_roots :
            Set.ncard ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤
              (P.eval (Polynomial.C y)).natDegree := by
          have hQ_finset :
              Set.ncard ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤
                (P.eval (Polynomial.C y)).roots.toFinset.card := by
            rw [← Set.ncard_coe_finset]
            apply Set.ncard_le_ncard
            · intro t ht
              simp_all
            · exact Finset.finite_toSet _
          exact hQ_finset.trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        have heq : ({t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) =
            ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) := by
          ext t
          simp [eval_map_evalRingHom_eq]
        rw [heq]
        exact hQ_roots.trans hQ_natDegree
      have h_card_union :
          Set.ncard (⋃ y ∈ Finset.Icc (-(s : ℤ)) (s : ℤ),
            {t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (2 * s + 1) * m := by
        have h_card_S : ∀ {S : Finset ℤ}, (∀ y ∈ S, y^2 ≤ (N : ℤ)) →
            Set.ncard (⋃ y ∈ S, {t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
              Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ S.card * m := by
          intros S hS
          induction' S using Finset.induction with y S hyS ih <;> simp_all
          exact le_trans (Set.ncard_union_le _ _) (by linarith [h_card_y y hS.1])
        refine le_trans (h_card_S ?_) ?_
        · exact fun y hy ↦ by nlinarith [Finset.mem_Icc.mp hy, Nat.sqrt_le N]
        · have h2 : ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 := by omega
          rw [Int.card_Icc, h2]
      refine le_trans ?_ h_card_union
      fapply Set.ncard_le_ncard
      · intro t ht
        obtain ⟨y, hy₁, hy₂⟩ := ht.1
        refine Set.mem_iUnion₂.mpr ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hy₂, ht.2⟩
        · nlinarith [Nat.lt_succ_sqrt N]
        · nlinarith [Nat.lt_succ_sqrt N]
      · exact Set.Finite.subset (Set.finite_Icc (-N : ℤ) N) fun x hx ↦ by simp_all only [IsRoot.def, Finset.mem_Icc, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, exists_and_left, exists_prop, m, s]
                                                                          obtain ⟨w, h⟩ := hx
                                                                          obtain ⟨left, right⟩ := h
                                                                          obtain ⟨left_1, right⟩ := right
                                                                          obtain ⟨left_2, right⟩ := right
                                                                          obtain ⟨left_2, right_1⟩ := left_2
                                                                          simp_all only [and_self]
    refine le_trans (Nat.cast_le.mpr h_card) ?_
    norm_num [← Real.sqrt_eq_rpow]
    nlinarith only [show (s : ℝ) ≤ Real.sqrt N by exact Real.le_sqrt_of_sq_le <| mod_cast Nat.sqrt_le' N,
      show (1 : ℝ) ≤ Real.sqrt N by exact Real.le_sqrt_of_sq_le <| mod_cast hN_pos,
      Real.mul_self_sqrt <| Nat.cast_nonneg N]

lemma sublinear_finite_cover {n : ℕ} (S : ℕ → Set ℤ) (T : Fin n → ℕ → Set ℤ)
    (hcover : ∀ N : ℕ, S N ⊆ ⋃ j, T j N)
    (hTfin : ∀ (j : Fin n) (N : ℕ), (T j N).Finite)
    (hsub : ∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (S N) : ℝ) ≤ C * (N : ℝ) ^ α := by

  obtain ⟨C, α, hC_pos, hα_nonneg, hα_lt_1, h_bound⟩ :
      ∃ (C : Fin n → ℝ) (α : Fin n → ℝ), (∀ j, 0 < C j) ∧ (∀ j, 0 ≤ α j) ∧ (∀ j, α j < 1) ∧
        (∀ j, ∀ N : ℕ, 0 < N → (Set.ncard (T j N)) ≤ C j * (N : ℝ) ^ (α j)) := by
    exact ⟨fun j ↦ Classical.choose (hsub j),
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.left,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.left,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.right |> And.left,
      fun j N hN ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.right
        |> And.right |> fun h ↦ h N hN⟩
  by_cases hn : n = 0
  · subst hn
    use 1, 0
    simp_all
  · refine ⟨∑ j, C j,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) fun j ↦ α j,
      ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Finset.sum_nonneg, hC_pos, hα_nonneg, hα_lt_1]
    · exact Finset.sum_pos (fun _ _ ↦ hC_pos _) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    · exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    · intro N hN_pos
      have h_card_union : (Set.ncard (⋃ j, T j N)) ≤ ∑ j, (Set.ncard (T j N)) :=
        Set.ncard_iUnion_le_of_fintype _
      refine le_trans ?_ (le_trans (Nat.cast_le.mpr h_card_union) ?_)
      · gcongr
        · exact Set.finite_iUnion fun j ↦ hTfin j N
        · exact hcover N
      · push_cast [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          le_trans (h_bound i N hN_pos)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (mod_cast hN_pos)
                (Finset.le_sup' (fun j ↦ α j) (Finset.mem_univ i)))
              (le_of_lt (hC_pos i)))

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerSmoothArcs.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial

open ResolventConstruction

def HasKDerivDecay (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C₀ β : ℝ, 0 < β ∧ ∀ x : ℝ, (1 : ℝ) ≤ x →
    |iteratedDerivWithin k f (Set.Ici 1) x| ≤ C₀ * x ^ (-β)

lemma graph_integer_points_sublinear
    (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hmono : StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1))
    (hrate : HasKDerivDecay f k) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧
          ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨C₀, β, hβ, hr⟩ := hrate
  exact IntegerPointsSublinear.integerValue_count_sublinear f k hk hf hmono C₀ β hβ hr

def posBranchesUnion (n : ℕ) (g : Fin n → ℝ → ℝ) (N : ℕ) : Set ℤ :=
  ⋃ j, {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧ ∃ m : ℤ, g j (t : ℝ) = (m : ℝ)}

def negBranchesUnion (n : ℕ) (h : Fin n → ℝ → ℝ) (N : ℕ) : Set ℤ :=
  ⋃ j, {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧
      ∃ m : ℤ, h j (-(t : ℝ)) = (m : ℝ)}

lemma graph_integer_points_sublinear_neg
    (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hmono : StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1))
    (hrate : HasKDerivDecay f k) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧
          ∃ m : ℤ, f (-(t : ℝ)) = (m : ℝ)} : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨C, α, hC, hα, hα', h⟩ := graph_integer_points_sublinear f k hk hf hmono hrate
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩
  convert h N hN using 1
  rw [← Set.ncard_image_of_injective _ neg_injective]
  congr
  ext
  simp

lemma ncard_inter_Icc_sublinear (a b : ℤ) (S : ℕ → Set ℤ)
    (hsub : ∀ N, S N ⊆ Set.Icc a b) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (S N) : ℝ) ≤ C * (N : ℝ) ^ α := by
  refine ⟨1 + (Set.ncard (Set.Icc a b) : ℝ), 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · positivity
  · intro N hN
    norm_cast
    exact le_add_of_nonneg_of_le zero_le_one (Set.ncard_le_ncard (hsub N))

lemma three_cover (S A B D : ℕ → Set ℤ)
    (hcov : ∀ N, S N ⊆ A N ∪ B N ∪ D N)
    (hAf : ∀ N, (A N).Finite) (hBf : ∀ N, (B N).Finite) (hDf : ∀ N, (D N).Finite)
    (hA : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (A N) : ℝ) ≤ C * (N : ℝ) ^ α)
    (hB : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (B N) : ℝ) ≤ C * (N : ℝ) ^ α)
    (hD : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (D N) : ℝ) ≤ C * (N : ℝ) ^ α) :
    ∃ (n : ℕ) (T : Fin n → ℕ → Set ℤ),
      (∀ N : ℕ, S N ⊆ ⋃ j, T j N) ∧
      (∀ (j : Fin n) (N : ℕ), (T j N).Finite) ∧
      (∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
          (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  refine ⟨3, fun j N ↦ if j = 0 then A N else if j = 1 then B N else D N, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_succ]
  · intro N x hx
    specialize hcov N hx
    simp_all [Fin.exists_fin_succ]
    tauto
  · tauto
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hA
      exact ⟨C, hC, α, hα, hα', h⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hB
      exact ⟨C, hC, α, hα, hα', h⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hD
      exact ⟨C, hC, α, hα, hα', h⟩

lemma pos_branches_cover_sublinear (n k : ℕ) (hk : 2 ≤ k) (g : Fin n → ℝ → ℝ)
    (hg_cd : ∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ)))
    (hg_mono : ∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1))
    (hg_rate : ∀ j, HasKDerivDecay (g j) k) :
    (∀ N, (posBranchesUnion n g N).Finite) ∧
    (∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (posBranchesUnion n g N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  constructor
  · intro N
    apply Set.Finite.subset (Set.finite_Icc (1 : ℤ) (N : ℤ))
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    refine ⟨?_, ?_⟩
    · exact_mod_cast hj.1
    · exact_mod_cast hj.2.1
  · convert sublinear_finite_cover (posBranchesUnion n g)
      (fun j N ↦ {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ N ∧ ∃ m : ℤ, g j (t : ℝ) = (m : ℝ)})
      ?_ ?_ ?_ using 1
    · exact fun N ↦ Set.iUnion_subset fun j ↦
        Set.subset_iUnion
          (fun j ↦ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ N ∧ ∃ m : ℤ, g j (t : ℝ) = m}) j
    · exact fun j N ↦ Set.Finite.subset (Set.finite_Icc (1 : ℤ) N) fun x hx ↦ ⟨mod_cast hx.1, mod_cast hx.2.1⟩
    · exact fun j ↦ graph_integer_points_sublinear (g j) k hk (hg_cd j) (hg_mono j) (hg_rate j)

lemma neg_branches_cover_sublinear (n k : ℕ) (hk : 2 ≤ k) (h : Fin n → ℝ → ℝ)
    (hh_cd : ∀ j, ContDiffOn ℝ k (h j) (Set.Ici (1 : ℝ)))
    (hh_mono : ∀ j, StrictMonoOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1))
    (hh_rate : ∀ j, HasKDerivDecay (h j) k) :
    (∀ N, (negBranchesUnion n h N).Finite) ∧
    (∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (negBranchesUnion n h N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  constructor
  · intro N
    have h_finite : ∀ j, Set.Finite
        {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧ ∃ m : ℤ, h j (-(t : ℝ)) = m} := by
      intro j
      apply Set.Finite.subset (Set.finite_Icc (-N : ℤ) (-1 : ℤ))
      intro t ht
      norm_num
      obtain ⟨ht₁, ht₂, m, hm⟩ := ht
      refine ⟨?_, ?_⟩
      · have h1 : (-N : ℝ) ≤ t := by linarith
        exact_mod_cast h1
      · have h2 : (t : ℝ) ≤ -1 := by linarith
        exact_mod_cast h2
    exact Set.finite_iUnion h_finite
  · convert sublinear_finite_cover (negBranchesUnion n h)
      (fun j N ↦ {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ N ∧ ∃ m : ℤ, h j (-(t : ℝ)) = (m : ℝ)})
      ?_ ?_ ?_ using 1
    · exact fun N ↦ Set.iUnion_subset fun j ↦
        Set.subset_iUnion
          (fun j ↦ {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ N ∧ ∃ m : ℤ, h j (-(t : ℝ)) = m}) j
    · intro j N
      apply Set.Finite.subset (Set.finite_Icc (-N : ℤ) (-1 : ℤ))
      intro t ht
      refine ⟨?_, ?_⟩
      · have h1 : (-N : ℝ) ≤ t := by linarith [ht.1, ht.2.1]
        exact_mod_cast h1
      · have h2 : (t : ℝ) ≤ -1 := by linarith [ht.1, ht.2.1]
        exact_mod_cast h2
    · exact fun j ↦ graph_integer_points_sublinear_neg (h j) k hk (hh_cd j) (hh_mono j) (hh_rate j)

lemma rpow_mul_analytic_package (c r : ℝ) (k : ℕ)
    (_hk : 2 ≤ k) (hrk : r < (k : ℝ)) (hc : c ≠ 0)
    (hr : ∀ j : ℕ, r ≠ (j : ℝ)) :
    ContDiffOn ℝ k (fun x ↦ c * x ^ r) (Set.Ici (1 : ℝ)) ∧
    (StrictMonoOn (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) Filter.atTop
      (nhds 0) := by
  constructor
  · refine ContDiffOn.mul contDiffOn_const ?_
    refine ContDiffOn.rpow contDiffOn_id contDiffOn_const <| ?_
    intro x hx
    linarith [Set.mem_Ici.mp hx]
  · constructor

    · have h_deriv : ∀ x ∈ Set.Ici 1, iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1) x
          = c * (Polynomial.eval r (descPochhammer ℝ k)) * x ^ (r - k) := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · have := @Real.iter_deriv_rpow_const r x k
          simp_all [mul_comm, mul_left_comm, iteratedDeriv_eq_iterate]
        · exact uniqueDiffOn_Ici _
        · exact ContDiffAt.mul contDiffAt_const
            (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by linarith [Set.mem_Ici.mp hx])
        · exact hx

      have h_nonzero : c * (Polynomial.eval r (descPochhammer ℝ k)) ≠ 0 := by
        rw [descPochhammer_eval_eq_prod_range]
        exact mul_ne_zero hc <| Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero_of_ne <| hr i
      cases lt_or_gt_of_ne h_nonzero <;> simp_all [StrictMonoOn, StrictAntiOn]
      · exact Or.inl fun a ha b hb hab ↦ by rw [Real.rpow_lt_rpow_iff_of_neg] <;> linarith
      · exact Or.inr fun a ha b hb hab ↦ by rw [Real.rpow_lt_rpow_iff_of_neg] <;> linarith

    · have h_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1) x
          = c * (∏ i ∈ Finset.range k, (r - i)) * x ^ (r - k) := by
        intro x hx
        convert iteratedDerivWithin_eq_iteratedDeriv _ _ _ using 1
        · simp [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
          rw [descPochhammer_eval_eq_prod_range]
          ring
        · exact uniqueDiffOn_Ici _
        · exact ContDiffAt.mul contDiffAt_const (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by linarith [hx.out])
        · exact hx.out.le
      rw [Filter.tendsto_congr' (Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop 1) h_deriv)]
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hrk))

lemma rpow_mul_hasKDerivDecay (c r : ℝ) (k : ℕ) (_hk : 2 ≤ k) (hrk : r < (k : ℝ)) :
    HasKDerivDecay (fun x ↦ c * x ^ r) k := by
  refine ⟨|c * (Polynomial.eval r (descPochhammer ℝ k))|, (k : ℝ) - r, sub_pos.mpr hrk, fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1)]
  · have h_deriv : iteratedDeriv k (fun x ↦ c * x ^ r) x
        = c * (Polynomial.eval r (descPochhammer ℝ k)) * x ^ (r - k) := by
      have := @Real.iter_deriv_rpow_const
      convert congr_arg (fun y ↦ c * y) (this r x k) using 1 <;> norm_num [mul_assoc, iteratedDeriv_eq_iterate]
    rw [h_deriv, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    ring_nf
    norm_num
  · exact ContDiffAt.mul contDiffAt_const (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by positivity)
  · exact hx

lemma analytic_package_of_kSucc_deriv (f : ℝ → ℝ) (k : ℕ) (_hk : 2 ≤ k)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Ici (1 : ℝ)))
    (hsign : (∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) f (Set.Ici 1) x) ∨
             (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) f (Set.Ici 1) x < 0))
    (htend : Filter.Tendsto (iteratedDerivWithin k f (Set.Ici 1)) Filter.atTop (nhds 0)) :
    ContDiffOn ℝ k f (Set.Ici 1) ∧
    (StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k f (Set.Ici 1)) Filter.atTop (nhds 0) := by
  refine ⟨hf.of_le ?_, ?_, htend⟩
  · exact_mod_cast Nat.le_succ _
  · have hcont : ContinuousOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) :=
      hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast Nat.le_succ k)
        (uniqueDiffOn_Ici _)
    have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), deriv (iteratedDerivWithin k f (Set.Ici 1)) x =
        iteratedDerivWithin (k + 1) f (Set.Ici 1) x := by
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    rcases hsign with hsign | hsign
    · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_)
      intro x hx
      rw [interior_Ici] at hx
      rw [hderiv x hx]
      exact hsign x hx
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Ici 1) hcont ?_)
      intro x hx
      rw [interior_Ici] at hx
      rw [hderiv x hx]
      exact hsign x hx

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauer.lean in AxiomMath/LeanEval-solutions. -/
section


end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerBranches/Reflection.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

noncomputable def reflectT (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  P.map (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom

lemma reflectT_evalRingHom (P : Polynomial (Polynomial ℤ)) (s : ℤ) :
    (reflectT P).map (Polynomial.evalRingHom s) = P.map (Polynomial.evalRingHom (-s)) := by
  rw [reflectT, Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n
    simp
  · simp

lemma reflectT_monic {P : Polynomial (Polynomial ℤ)} (hP : P.Monic) : (reflectT P).Monic :=
  hP.map _

lemma reflectT_natDegree (P : Polynomial (Polynomial ℤ)) :
    (reflectT P).natDegree = P.natDegree := by
  rw [reflectT]
  apply natDegree_map_eq_of_injective
  have hinv : ∀ p : Polynomial ℤ,
      (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom
        ((Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom p) = p := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a _ => simp
  exact Function.LeftInverse.injective hinv

lemma reflectT_no_root {P : Polynomial (Polynomial ℤ)}
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∀ a : FractionRing (Polynomial ℚ), ¬ ((reflectT P).map toRatFunc).IsRoot a := by

  intro a
  by_contra h_contra

  obtain ⟨hσ, hσ_inv⟩ : ∃ hσ : Polynomial ℚ ≃+* Polynomial ℚ, ∀ p : Polynomial ℚ, hσ p = p.comp (-Polynomial.X) := by
    refine ⟨{ toFun := fun p ↦ p.comp (-Polynomial.X)
              invFun := fun p ↦ p.comp (-Polynomial.X)
              left_inv := ?_
              right_inv := ?_
              map_mul' := ?_
              map_add' := ?_ }, ?_⟩
    · intro p
      simp [Polynomial.comp_assoc]
    · intro p
      simp [Polynomial.comp_assoc]
    · intro p q
      simp [Polynomial.mul_comp]
    · intro p q
      simp [Polynomial.add_comp]
    · intro p
      rfl

  obtain ⟨τ, hτ⟩ :
      ∃ τ : FractionRing (Polynomial ℚ) ≃+* FractionRing (Polynomial ℚ),
        ∀ p : Polynomial ℚ,
          τ (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p) =
            algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (hσ p) :=
    ⟨IsFractionRing.ringEquivOfRingEquiv hσ, fun p ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap hσ p⟩

  have h_comm :
      τ.toRingHom.comp toRatFunc = toRatFunc.comp (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom := by
    ext
    · simp [toRatFunc]
    · convert hτ (Polynomial.X) using 1
      · simp [toRatFunc]
      · simp [toRatFunc, hσ_inv]

  have h_map : (reflectT P).map toRatFunc = P.map (τ.toRingHom.comp toRatFunc) := by
    unfold reflectT
    simp_all only [IsRoot.def, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe]
    ext n : 1
    simp_all only [coeff_map, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply]

  have h_eval : (P.map (τ.toRingHom.comp toRatFunc)).eval a = τ ((P.map toRatFunc).eval (τ.symm a)) := by
    simp [Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_sum_range]
  simp_all [Polynomial.IsRoot]

noncomputable def dummyBranch : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)

lemma dummyBranch_package (k : ℕ) (hk : 2 ≤ k) :
    ContDiffOn ℝ k dummyBranch (Set.Ici (1 : ℝ)) ∧
    (StrictMonoOn (iteratedDerivWithin k dummyBranch (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k dummyBranch (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k dummyBranch (Set.Ici 1)) Filter.atTop (nhds 0) ∧
    HasKDerivDecay dummyBranch k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := rpow_mul_analytic_package 1 (1 / 2) k hk
    (by linarith) (by norm_num)
    (by
      intro j hj
      have h1 : (1 : ℝ) = 2 * j := by linarith
      have h2 : (1 : ℤ) = 2 * j := by exact_mod_cast h1
      omega)
  have hrate := rpow_mul_hasKDerivDecay 1 (1 / 2) k hk (by linarith)
  have hfun : (fun x : ℝ ↦ (1 : ℝ) * x ^ (1 / 2 : ℝ)) = dummyBranch := by
    funext x
    simp [dummyBranch, one_mul]
  rw [hfun] at h hrate
  exact ⟨h.1, h.2.1, h.2.2, hrate⟩

lemma contDiff_extend_by_zero {n : ℕ} {c : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ici c))
    (hvanish : ∀ j ≤ n, iteratedDerivWithin j f (Set.Ici c) c = 0) :
    ContDiff ℝ n (fun x ↦ if c ≤ x then f x else 0) := by
  induction' n with n ih generalizing f c
  · simp_all [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = c
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have := Metric.continuousOn_iff.mp hf c (by norm_num) ε hε
      simp_all [dist_eq_norm]
      obtain ⟨δ, hδ, H⟩ := this
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      split_ifs <;> simp [*]
    · by_cases hx' : x < c
      · exact ContinuousAt.congr (continuousAt_const)
          (Filter.EventuallyEq.symm <|
            Filter.eventuallyEq_of_mem (Iio_mem_nhds hx') fun y hy ↦ if_neg hy.out.not_ge)
      · have hlt : c < x := lt_of_le_of_ne (le_of_not_gt hx') (Ne.symm hx)
        exact ContinuousAt.congr (hf.continuousAt <| Ici_mem_nhds hlt)
          (Filter.EventuallyEq.symm <| Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun y hy ↦ if_pos hy.out.le)
  · have h_deriv :
        ∀ x, HasDerivAt (fun x ↦ if c ≤ x then f x else 0) (if c ≤ x then derivWithin f (Set.Ici c) x else 0) x := by
      intro x
      by_cases hx : c ≤ x
      · by_cases hx' : x = c
        · have hdz_f : HasDerivWithinAt f 0 (Set.Ici c) c := by
            have hdz_dw : derivWithin f (Set.Ici c) c = 0 := by
              simpa using hvanish 1 (by linarith)
            have hdz_diff : DifferentiableWithinAt ℝ f (Set.Ici c) c :=
              hf.differentiableOn (by norm_num) c (by norm_num)
            rw [← hdz_dw]
            exact hdz_diff.hasDerivWithinAt
          have hdz_Ici : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Ici c) c := by
            apply hdz_f.congr (fun x hx ↦ by simp_all)
            simp
          have hdz_Iic : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Iic c) c := by
            rw [hasDerivWithinAt_iff_tendsto] at *
            rw [Metric.tendsto_nhdsWithin_nhds] at *
            intro ε hε
            use 1
            norm_num
            intro x hx₁ hx₂
            split_ifs <;> norm_num at *
            · norm_num [show x = c by linarith]
              linarith
            · specialize hvanish 0
              simp_all
          have hdz_union : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Ici c ∪ Set.Iic c) c :=
            HasDerivWithinAt.union hdz_Ici hdz_Iic
          have hnhds : Set.Ici c ∪ Set.Iic c ∈ nhds c := by
            rw [show Set.Ici c ∪ Set.Iic c = Set.univ from by ext y; simp [le_total]]
            exact Filter.univ_mem
          have hD := hdz_union.hasDerivAt hnhds
          rw [hx', if_pos le_rfl, hdz_f.derivWithin (uniqueDiffOn_Ici c c <| by norm_num)]
          exact hD
        · have hlt : c < x := lt_of_le_of_ne hx <| Ne.symm hx'
          rw [if_pos hx, derivWithin_of_mem_nhds (Ici_mem_nhds hlt)]
          exact HasDerivAt.congr_of_eventuallyEq
            ((hf.differentiableOn (by norm_num)).hasDerivAt (Ici_mem_nhds hlt))
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun y hy ↦ if_pos hy.out.le)
      · exact HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const _ _)
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds (lt_of_not_ge hx)) fun y hy ↦ if_neg hy.out.not_ge)
          |> HasDerivAt.congr_deriv <| by simp_all
    have := @ih c (derivWithin f (Set.Ici c)) ?_ ?_ <;> simp_all
    · rw [contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (h_deriv x).differentiableAt, ?_, ?_⟩
      · tauto
      · rw [show deriv _ = _ from funext fun x ↦ HasDerivAt.deriv (h_deriv x)]
        exact this
    · exact hf.derivWithin (uniqueDiffOn_Ici c) (by trivial)
    · intro j hj
      specialize hvanish (j + 1) (by linarith)
      simp_all [iteratedDerivWithin_succ']

lemma deriv_taylor_step (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j k : ℝ) * (x - c) ^ (j - k)) x
      = ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j (k + 1) : ℝ) * (x - c) ^ (j - (k + 1)) := by
  have hd : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun x ↦ b j * (Nat.descFactorial j k : ℝ) * (x - c) ^ (j - k))
        (b j * (Nat.descFactorial j (k + 1) : ℝ) * (x - c) ^ (j - (k + 1))) x := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - c) ^ (j - k)) (((j - k : ℕ) : ℝ) * (x - c) ^ (j - k - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const c).fun_pow (j - k)
    have h2 := h1.const_mul (b j * (Nat.descFactorial j k : ℝ))
    refine h2.congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
  have := HasDerivAt.fun_sum hd
  exact this.deriv

lemma iterate_deriv_taylor (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (i : ℕ) :
    deriv^[i] (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) =
      fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j i : ℝ) * (x - c) ^ (j - i) := by
  induction i with
  | zero => funext x; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact deriv_taylor_step m c b i x

lemma iteratedDeriv_pow_sub_sum_at (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (i : ℕ) (hi : i ≤ m) :
    iteratedDeriv i (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) c
      = b i * (Nat.factorial i) := by
  rw [iteratedDeriv_eq_iterate, iterate_deriv_taylor]
  beta_reduce
  rw [Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self]
  · intro j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    · have : j - i ≠ 0 := by omega
      simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma iteratedDeriv_pow_sub_sum_top (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) x
      = b m * (Nat.factorial m) := by
  rw [iteratedDeriv_eq_iterate, iterate_deriv_taylor]
  beta_reduce
  rw [Finset.sum_eq_single m]
  · simp [Nat.descFactorial_self]
  · intro j hj hjm
    have : j < m := by have := Finset.mem_range.1 hj; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr this]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma extend_to_Ici_one (f : ℝ → ℝ) (k : ℕ) (_hk : 2 ≤ k) (T₀ : ℝ) (hT₀ : 1 ≤ T₀)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Ici T₀))
    (hsign : (∀ x ∈ Set.Ioi T₀, 0 < iteratedDerivWithin (k + 1) f (Set.Ici T₀) x) ∨
             (∀ x ∈ Set.Ioi T₀, iteratedDerivWithin (k + 1) f (Set.Ici T₀) x < 0))
    (htend : Filter.Tendsto (iteratedDerivWithin k f (Set.Ici T₀)) Filter.atTop (nhds 0)) :
    ∃ (T₁ : ℝ) (g : ℝ → ℝ), T₀ ≤ T₁ ∧
      ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)) ∧
      ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) g (Set.Ici 1) x) ∨
        (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) g (Set.Ici 1) x < 0)) ∧
      Filter.Tendsto (iteratedDerivWithin k g (Set.Ici 1)) Filter.atTop (nhds 0) ∧
      (∀ x, T₁ ≤ x → g x = f x) := by
  cases' hsign with hsign_pos hsign_neg
  ·
    set c := T₀ + 1 with hc_def
    have hc_pos : 1 < c := by
      linarith
    have hc_gt_T₀ : T₀ < c := by
      linarith
    have hc_mem_Ioi : c ∈ Set.Ioi T₀ := hc_gt_T₀

    set b : ℕ → ℝ := fun j ↦ iteratedDeriv j f c / (Nat.factorial j)
    set p : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 2), b j * (x - c) ^ j
    set e : ℝ → ℝ := fun x ↦ if c ≤ x then (f x - p x) else 0
    set g : ℝ → ℝ := fun x ↦ p x + e x

    have hg_contDiff : ContDiff ℝ (k + 1) g := by
      apply_rules [ContDiff.add, contDiff_extend_by_zero]
      · exact ContDiff.sum fun _ _ ↦
          ContDiff.mul (contDiff_const) (ContDiff.pow (contDiff_id.sub contDiff_const) _)
      · apply ContDiffOn.sub
        · exact hf.mono (Set.Ici_subset_Ici.mpr hc_gt_T₀.le)
        · exact ContDiff.contDiffOn
            (ContDiff.sum fun _ _ ↦
              ContDiff.mul (contDiff_const) (ContDiff.pow (contDiff_id.sub contDiff_const) _))
      · intro j hj
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · have h_sub : iteratedDeriv j (fun x ↦ f x - p x) c = iteratedDeriv j f c - iteratedDeriv j p c := by
            apply iteratedDeriv_sub
            · exact (hf.contDiffAt (Ici_mem_nhds hc_gt_T₀)).of_le (mod_cast hj)
            · fun_prop
          have h_p_val : iteratedDeriv j p c = b j * (Nat.factorial j) :=
            iteratedDeriv_pow_sub_sum_at (k + 1) c b j (Nat.le_trans hj (Nat.le_refl _))
          rw [h_sub, h_p_val, div_mul_cancel₀ _ (by positivity), sub_self]
        · exact uniqueDiffOn_Ici _
        · apply ContDiffAt.sub
          · exact (hf.contDiffAt (Ici_mem_nhds hc_mem_Ioi)).of_le (mod_cast hj)
          · fun_prop
        · norm_num
    refine ⟨c, g, by linarith, hg_contDiff.contDiffOn, ?_, ?_, ?_⟩
    ·
      have h_iteratedDerivWithin_eq_iteratedDeriv :
          ∀ x ∈ Set.Ioi 1, iteratedDerivWithin (k + 1) g (Set.Ici 1) x = iteratedDeriv (k + 1) g x := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hg_contDiff.contDiffAt.of_le (by norm_num)
        · exact hx.out.le

      have h_iteratedDeriv_g_lt_c : ∀ x ∈ Set.Iio c, iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f c := by
        intros x hx
        have h_eq : ∀ y ∈ Set.Iio c, g y = p y := by
          grind only [= Set.mem_Iio]
        have h_gp : iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) p x := by
          apply Filter.EventuallyEq.iteratedDeriv_eq
          filter_upwards [Iio_mem_nhds hx] with y hy using h_eq y hy
        rw [h_gp, iteratedDeriv_pow_sub_sum_top]
        rw [div_mul_cancel₀ _ (by positivity)]

      have h_iteratedDeriv_g_gt_c : ∀ x ∈ Set.Ioi c, iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f x := by
        intro x hx
        have h_eq : ∀ y ∈ Set.Ioi c, g y = f y := by
          grind only [= Set.mem_Ioi]
        rw [Filter.EventuallyEq.iteratedDeriv_eq]
        filter_upwards [Ioi_mem_nhds hx] with y hy using h_eq y hy

      have h_iteratedDeriv_g_eq_c : iteratedDeriv (k + 1) g c = iteratedDeriv (k + 1) f c := by
        have h_tendsto_g :
            Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) g x)
              (nhdsWithin c (Set.Iio c)) (nhds (iteratedDeriv (k + 1) g c)) := by
          have h_cont : Continuous (iteratedDeriv (k + 1) g) := by
            apply_rules [ContDiff.continuous_iteratedDeriv]
            norm_cast
          exact h_cont.continuousWithinAt
        exact tendsto_nhds_unique h_tendsto_g
          (Filter.Tendsto.congr'
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by rw [h_iteratedDeriv_g_lt_c x hx])
            tendsto_const_nhds)
      left
      intro x hx
      by_cases hx' : x < c <;> by_cases hx'' : x = c <;> simp_all
      · convert hsign_pos (T₀ + 1) (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds (by linarith))
        · norm_num
      · convert hsign_pos (T₀ + 1) (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds (by linarith))
        · norm_num
      · rw [h_iteratedDeriv_g_gt_c x (lt_of_le_of_ne hx' (Ne.symm hx''))]
        convert hsign_pos x (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds <| by linarith)
        · exact Set.mem_Ici.mpr (by linarith)
    ·
      have h_eq : ∀ x > c, iteratedDerivWithin k g (Set.Ici 1) x = iteratedDerivWithin k f (Set.Ici T₀) x := by
        intros x hx_gt_c
        have h_deriv_eq : ∀ j ≤ k, iteratedDeriv j g x = iteratedDeriv j f x := by
          intros j hj_le_k
          have h_gf : ∀ y ∈ Set.Ioi c, g y = f y := by
            grind only [= Set.mem_Ioi]
          rw [Filter.EventuallyEq.iteratedDeriv_eq]
          filter_upwards [lt_mem_nhds hx_gt_c] with y hy using h_gf y hy
        convert h_deriv_eq k le_rfl using 1
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact uniqueDiffOn_Ici _
          · exact hg_contDiff.contDiffAt.of_le (by norm_num)
          · exact Set.mem_Ici.mpr (by linarith)
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact uniqueDiffOn_Ici _
          · exact (hf.contDiffAt (Ici_mem_nhds <| by linarith)).of_le (by norm_num)
          · exact Set.mem_Ici.mpr (by linarith)
      apply htend.congr'
      filter_upwards [Filter.eventually_gt_atTop c] with x hx using h_eq x hx ▸ rfl
    · grind only
  · obtain ⟨c, hc⟩ : ∃ c > T₀, iteratedDerivWithin (k + 1) f (Set.Ici T₀) c < 0 := by
      refine ⟨T₀ + 1, by linarith, hsign_neg _ ?_⟩
      norm_num
    obtain ⟨g, hg⟩ :
        ∃ g : ℝ → ℝ, ContDiff ℝ (k + 1) g ∧
          (∀ x, c ≤ x → g x = f x) ∧
          (∀ x, x < c → g x = ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) := by
      obtain ⟨g, hg⟩ :
          ∃ g : ℝ → ℝ, ContDiff ℝ (k + 1) g ∧
            (∀ x, c ≤ x →
              g x = f x - ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) ∧
            (∀ x, x < c → g x = 0) := by
        have := @contDiff_extend_by_zero (k + 1) c
          (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
            iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) ?_ ?_
        · exact ⟨_, this, fun x hx ↦ if_pos hx, fun x hx ↦ if_neg hx.not_ge⟩
        · apply ContDiffOn.sub
          · exact hf.mono (Set.Ici_subset_Ici.mpr hc.1.le)
          · exact ContDiffOn.sum fun _ _ ↦
              ContDiffOn.mul (contDiffOn_const) (ContDiffOn.pow (contDiffOn_id.sub contDiffOn_const) _)
        · intro j hj
          have h_dw :
              iteratedDerivWithin j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) (Set.Ici c) c =
                iteratedDeriv j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c := by
            rw [iteratedDerivWithin_eq_iteratedDeriv]
            · exact uniqueDiffOn_Ici _
            · apply ContDiffAt.sub
              · exact (hf.contDiffAt (Ici_mem_nhds hc.1)).of_le (mod_cast by linarith)
              · fun_prop
            · norm_num
          have h_dsub :
              iteratedDeriv j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c =
                iteratedDeriv j f c - iteratedDeriv j
                  (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c := by
            apply iteratedDeriv_sub
            · exact (hf.contDiffAt (Ici_mem_nhds hc.1)).of_le (mod_cast by linarith)
            · fun_prop
          have h_dpoly :
              iteratedDeriv j
                  (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c = iteratedDeriv j f c := by
            convert iteratedDeriv_pow_sub_sum_at (k + 1) c
              (fun j ↦ iteratedDeriv j f c / (j.factorial : ℝ)) j hj using 1
            rw [div_mul_cancel₀ _ (by positivity)]
          linarith
      use fun x ↦ g x + ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j
      refine ⟨?_, ?_, ?_⟩
      · exact hg.1.add <| ContDiff.sum fun _ _ ↦
          ContDiff.mul (contDiff_const) <| ContDiff.pow (contDiff_id.sub contDiff_const) _
      · exact fun x hx ↦ by simp [hg.2.1 x hx]
      · exact fun x hx ↦ by simp [hg.2.2 x hx]
    refine ⟨c, g, by linarith, hg.1.contDiffOn, ?_, ?_, ?_⟩ <;> norm_num [hg.2]
    · have hdn_split :
          ∀ x, iteratedDeriv (k + 1) g x =
            if x < c then iteratedDeriv (k + 1) g c else iteratedDerivWithin (k + 1) f (Set.Ici T₀) x := by
        intro x
        split_ifs <;> simp_all
        · have hdn_lt :
              ∀ x, x < c → iteratedDeriv (k + 1) g x =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                  (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) x := by
            intro x hx
            rw [Filter.EventuallyEq.iteratedDeriv_eq]
            filter_upwards [Iio_mem_nhds hx] with y hy
            simp_all
          have hdn_poly_const :
              ∀ x, iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) x =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) c := by
            intro x
            rw [iteratedDeriv_pow_sub_sum_top, iteratedDeriv_pow_sub_sum_top]
          have hdn_gc :
              iteratedDeriv (k + 1) g c =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) c := by
            have hdn_tendsto :
                Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) g x)
                  (nhdsWithin c (Set.Iio c)) (nhds (iteratedDeriv (k + 1) g c)) := by
              have hdn_cont : ContinuousAt (iteratedDeriv (k + 1) g) c := by
                have hdn_cd : ContDiff ℝ (k + 1 - (k + 1)) (iteratedDeriv (k + 1) g) := by
                  convert hg.1.continuous_iteratedDeriv (k + 1) using 1
                  norm_num [contDiff_iff_continuous_differentiable]
                exact hdn_cd.continuous.continuousAt
              exact hdn_cont.mono_left inf_le_left
            exact tendsto_nhds_unique hdn_tendsto
              (Filter.Tendsto.congr'
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by simp_all) tendsto_const_nhds)
          grind only
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · have hdn_gt : ∀ x, c < x → iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f x := by
              intro x hx
              apply Filter.EventuallyEq.iteratedDeriv_eq
              filter_upwards [lt_mem_nhds hx] with y hy using hg.2.1 y hy.le
            cases lt_or_eq_of_le ‹_› <;> simp_all
            have hdn_tg :
                Filter.Tendsto (fun y ↦ iteratedDeriv (k + 1) g y)
                  (nhdsWithin x (Set.Ioi x)) (nhds (iteratedDeriv (k + 1) g x)) := by
              have hdn_cg : ContinuousAt (iteratedDeriv (k + 1) g) x := by
                have hdn_cdg : ContDiff ℝ (↑k + 1) g := hg.1
                fun_prop
              exact hdn_cg.mono_left inf_le_left
            have hdn_tf :
                Filter.Tendsto (fun y ↦ iteratedDeriv (k + 1) f y)
                  (nhdsWithin x (Set.Ioi x)) (nhds (iteratedDeriv (k + 1) f x)) := by
              have hdn_cdf : ContDiffOn ℝ (↑(k + 1 - (k + 1))) (iteratedDeriv (k + 1) f) (Set.Ioi T₀) := by
                have hdn_cf : ContDiffOn ℝ (↑(k + 1)) f (Set.Ioi T₀) :=
                  hf.mono Set.Ioi_subset_Ici_self
                have hdn_cdm : ∀ m ≤ k + 1, ContDiffOn ℝ (↑(k + 1 - m)) (iteratedDeriv m f) (Set.Ioi T₀) := by
                  intro m hm
                  induction' m with m ih <;> simp_all [iteratedDeriv_succ]
                  have := ih (by linarith)
                  convert this.deriv_of_isOpen isOpen_Ioi _ using 1
                  norm_cast
                  omega
                exact hdn_cdm _ le_rfl
              exact hdn_cdf.continuousOn.continuousAt (Ioi_mem_nhds hc.1)
                |> fun h ↦ h.mono_left inf_le_left
            exact tendsto_nhds_unique ‹_›
              (hdn_tf.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ by simp_all)
          · exact uniqueDiffOn_Ici _
          · exact (hf.contDiffAt (Ici_mem_nhds (by linarith))).of_le (by norm_num)
          · exact le_trans hc.1.le ‹_›
      have hdn_within : ∀ x, 1 < x → iteratedDerivWithin (k + 1) g (Set.Ici 1) x = iteratedDeriv (k + 1) g x := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hg.1.contDiffAt.of_le (by norm_num)
        · exact hx.le
      grind only [= Set.mem_Ioi]
    · have h_tendsto : Filter.Tendsto (fun x ↦ iteratedDerivWithin k g (Set.Ici 1) x) Filter.atTop (nhds 0) := by
        have key : ∀ j, ∀ y ∈ Set.Ioi c,
            iteratedDerivWithin j g (Set.Ici 1) y = iteratedDerivWithin j f (Set.Ici T₀) y := by
          intro j
          induction' j with j ih <;> intro y hy
          · simp only [iteratedDerivWithin_zero]
            exact hg.2.1 y hy.out.le
          · simp only [iteratedDerivWithin_succ]
            rw [Filter.EventuallyEq.derivWithin_eq]
            any_goals exact fun x ↦ iteratedDerivWithin j f (Set.Ici T₀) x
            · rw [derivWithin_of_mem_nhds (Ici_mem_nhds <| by linarith [hy.out]),
                derivWithin_of_mem_nhds (Ici_mem_nhds <| by linarith [hy.out])]
            · filter_upwards [self_mem_nhdsWithin,
                mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy)]
                with z hz₁ hz₂ using ih z hz₂
            · exact ih y hy
        have h_eq : ∀ x > c, iteratedDerivWithin k g (Set.Ici 1) x = iteratedDerivWithin k f (Set.Ici T₀) x :=
          fun x hx ↦ key k x hx
        exact Filter.Tendsto.congr'
          (Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop c) fun x hx ↦ by rw [h_eq x hx]) htend
      exact h_tendsto
    · exact hg.2.1

lemma asymptotic_deriv_analytic_package
    (f : ℝ → ℝ) (s c : ℝ) (hc : c ≠ 0) (hs : ∀ i : ℕ, s ≠ (i : ℝ)) (m₀ : ℕ)
    (hasymp : ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m f x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m)))) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ T₁ : ℝ,
      ((∀ x, T₁ < x → 0 < iteratedDeriv (k + 1) f x) ∨
        (∀ x, T₁ < x → iteratedDeriv (k + 1) f x < 0)) ∧
      Filter.Tendsto (iteratedDeriv k f) Filter.atTop (nhds 0) := by
  refine ⟨m₀ + ⌈s⌉₊ + 2, ?_, fun k hk ↦ ?_⟩
  · linarith
  ·
    have h_sign : ∃ T₁ : ℝ, (∀ x > T₁, 0 < iteratedDeriv (k + 1) f x) ∨ (∀ x > T₁, iteratedDeriv (k + 1) f x < 0) := by
      have h_sign :
          Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) f x / x ^ (s - (k + 1)))
            Filter.atTop (nhds (c * (descPochhammer ℝ (k + 1)).eval s)) := by
        exact_mod_cast hasymp _ (by linarith)
      have h_sign_ne_zero : c * (descPochhammer ℝ (k + 1)).eval s ≠ 0 := by
        simp_all [descPochhammer_eval_eq_prod_range]
        exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero_of_ne <| hs i
      cases lt_or_gt_of_ne h_sign_ne_zero <;> simp_all [div_eq_mul_inv]
      · have := h_sign.eventually (gt_mem_nhds ‹_›)
        rw [Filter.eventually_atTop] at this
        rcases this with ⟨T₁, hT₁⟩
        refine ⟨Max.max T₁ 1, Or.inr fun x hx ↦ ?_⟩
        have := hT₁ x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx))
        exact lt_of_not_ge fun h ↦ this.not_ge <| mul_nonneg h <|
          inv_nonneg.mpr <| Real.rpow_nonneg (by linarith [le_max_right T₁ 1]) _
      · have := h_sign.eventually (lt_mem_nhds ‹_›)
        rw [Filter.eventually_atTop] at this
        rcases this with ⟨T₁, hT₁⟩
        refine ⟨Max.max T₁ 1, Or.inl fun x hx ↦ ?_⟩
        have := hT₁ x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx))
        have := inv_pos.mpr (Real.rpow_pos_of_pos (by linarith [le_max_right T₁ 1] : 0 < x) (s - (k + 1)))
        nlinarith
    have h_tendsto :
        Filter.Tendsto (fun x ↦ (iteratedDeriv k f x) / x ^ (s - k) * x ^ (s - k))
          Filter.atTop (nhds 0) := by
      have hks : 0 < (k : ℝ) - s := by
        have hkm : (k : ℝ) ≥ m₀ + ⌈s⌉₊ + 2 := by norm_cast
        linarith [Nat.le_ceil s]
      convert Filter.Tendsto.mul (hasymp k (by linarith))
        (tendsto_rpow_neg_atTop hks) using 2
      · ring_nf
      · ring
    refine ⟨h_sign.choose, h_sign.choose_spec, h_tendsto.congr' ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [div_mul_cancel₀ _ <| ne_of_gt <| Real.rpow_pos_of_pos hx _]

lemma dummyBranch_contDiffOn_top (T₀ : ℤ) (hT₀ : 1 ≤ T₀) :
    ContDiffOn ℝ ⊤ dummyBranch (Set.Ici (T₀ : ℝ)) := by
  unfold dummyBranch
  apply ContDiffOn.rpow contDiffOn_id contDiffOn_const
  intro x hx
  have : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  simp only [Set.mem_Ici] at hx
  simp only [id]
  linarith

lemma dummyBranch_deriv_asymptotic (m : ℕ) :
    Filter.Tendsto (fun x ↦ iteratedDeriv m dummyBranch x / x ^ ((1 / 2 : ℝ) - (m : ℝ)))
      Filter.atTop (nhds (1 * Polynomial.eval (1 / 2 : ℝ) (descPochhammer ℝ m))) := by
  unfold dummyBranch
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, one_mul,
    mul_div_assoc, div_self (by positivity), mul_one]

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerBranches/RealBranches.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

noncomputable def evalIntPolyReal (x : ℝ) : Polynomial ℤ →+* ℝ :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

lemma isRoot_evalIntPolyReal_of_isRoot_evalRingHom
    (P : Polynomial (Polynomial ℤ)) (t : ℤ) (y : ℤ)
    (h : (P.map (Polynomial.evalRingHom t)).IsRoot y) :
    (P.map (evalIntPolyReal (t : ℝ))).IsRoot (y : ℝ) := by
  have hev : (evalIntPolyReal (t : ℝ)) = (Int.castRingHom ℝ).comp (Polynomial.evalRingHom t) := by
    ext c <;> simp [evalIntPolyReal]
  unfold Polynomial.IsRoot at h ⊢
  rw [hev, ← Polynomial.map_map, Polynomial.eval_map,
    show ((y : ℤ) : ℝ) = (Int.castRingHom ℝ) y from rfl, eval₂_at_apply, h, map_zero]

lemma realPoly_ratl_of_infinite_int_values (q : Polynomial ℝ)
    (hinf : {t : ℤ | ∃ z : ℤ, q.eval (t : ℝ) = (z : ℝ)}.Infinite) :
    ∃ q' : Polynomial ℚ, q'.map (algebraMap ℚ ℝ) = q := by

  set d := q.natDegree with hd

  obtain ⟨t, ht_distinct, ht_mem⟩ :
      ∃ t : Fin (d + 1) → ℤ, Function.Injective t ∧ ∀ i, ∃ z : ℤ, q.eval (t i : ℝ) = z := by
    have := hinf.exists_subset_card_eq (d + 1)
    obtain ⟨t, ht₁, ht₂⟩ := this
    refine ⟨fun i ↦ t.orderEmbOfFin (by trivial) i, ?_, fun i ↦ ht₁ <| by simp⟩
    intro a₁ a₂ a
    simp_all only [EmbeddingLike.apply_eq_iff_eq, d]
  choose z hz using ht_mem

  obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℚ, q'.degree ≤ d ∧ ∀ i, q'.eval (t i : ℚ) = z i := by
    use Finset.sum Finset.univ fun i ↦
      Polynomial.C (z i : ℚ) * Finset.prod (Finset.erase Finset.univ i) fun j ↦
        Polynomial.C (1 / (t i - t j : ℚ)) * (Polynomial.X - Polynomial.C (t j : ℚ))
    refine ⟨le_trans (Polynomial.degree_sum_le _ _) ?_, ?_⟩
    · simp [Polynomial.degree_prod]
      exact fun i ↦ le_trans
        (add_le_add (Polynomial.degree_C_le)
          (Finset.sum_le_sum fun j hj ↦
            add_le_add (Polynomial.degree_C_le) (Polynomial.degree_X_sub_C_le _)))
        (by norm_num)
    · intro i
      rw [Polynomial.eval_finset_sum, Finset.sum_eq_single i] <;>
        simp_all [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, ht_distinct.eq_iff]
      · rw [Finset.prod_eq_one fun j hj ↦ by
          rw [inv_mul_cancel₀]
          exact sub_ne_zero_of_ne <| mod_cast ht_distinct.ne <| by simp_all only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, d]; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [not_true_eq_false]]
        norm_num
      · exact fun j hj ↦ Or.inr ⟨i, Ne.symm hj, Or.inr rfl⟩
  use q'
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (Finset.image (fun i : Fin (d + 1) ↦ (t i : ℝ)) Finset.univ) ?_ ?_
  · apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    have hinj : Function.Injective (fun i : Fin (d + 1) ↦ (t i : ℝ)) :=
      fun i j hij ↦ by simpa [ht_distinct.eq_iff] using hij
    simp_all [Finset.card_image_of_injective _ hinj]
    exact ⟨lt_of_le_of_lt hq'.1 (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)),
      lt_of_le_of_lt (Polynomial.degree_le_natDegree) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))⟩
  · simp_all [Polynomial.eval_map]

lemma ratl_eventual_root_gives_ratFunc_root
    (P : Polynomial (Polynomial ℤ)) (T₀ : ℝ) (q' : Polynomial ℚ)
    (hroot : ∀ x : ℝ, T₀ ≤ x →
      (P.map (evalIntPolyReal x)).eval ((q'.map (algebraMap ℚ ℝ)).eval x) = 0) :
    ∃ a : FractionRing (Polynomial ℚ), (P.map toRatFunc).IsRoot a := by

  set Ψ : Polynomial ℚ := Polynomial.eval q' (P.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
  have hΨ : Polynomial.map (algebraMap ℚ ℝ) Ψ = 0 := by

    have hΨ_poly : ∀ x : ℝ, T₀ ≤ x → (Ψ.map (algebraMap ℚ ℝ)).eval x = 0 := by
      intro x hx
      have h_eval :
          Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) Ψ) =
            Polynomial.eval (Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) q'))
              (Polynomial.map (evalIntPolyReal x) P) := by
        simp [Ψ]
        simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        simp [evalIntPolyReal, Polynomial.aeval_def, Polynomial.eval_map]
        simp [Polynomial.eval₂_map]
        congr! 2
      rw [h_eval]
      exact hroot x hx
    have hΨ_inf_roots : Set.Infinite {x : ℝ | (Ψ.map (algebraMap ℚ ℝ)).eval x = 0} :=
      Set.Infinite.mono hΨ_poly (Set.Ici_infinite T₀)
    exact Classical.not_not.1 fun h ↦
      hΨ_inf_roots <| Set.Finite.subset
        (Polynomial.map (algebraMap ℚ ℝ) Ψ |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet)
        fun x hx ↦ by simp_all
  simp_all [Polynomial.ext_iff]

  use (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) q'
  convert congr_arg (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))
    (show Ψ = 0 from Polynomial.ext hΨ) using 1
  · unfold Ψ toRatFunc
    simp [Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_sum_range]
  · norm_num

lemma eval_derivative_ne_zero_of_separable {p : Polynomial ℝ} (hsep : p.Separable) {y : ℝ}
    (hy : p.IsRoot y) : p.derivative.eval y ≠ 0 := by
  have h := hsep.aeval_derivative_ne_zero (x := y)
    (by simpa [aeval_def, eval_map, IsRoot] using hy)
  simpa [aeval_def, eval_map] using h

lemma exists_smooth_separable_reduction
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree) :
    ∃ (d : ℕ) (R : ℝ → Polynomial ℝ) (T₀ : ℤ), 1 ≤ T₀ ∧ 1 ≤ d ∧
      (∀ x, (R x).Monic) ∧ (∀ x, (R x).natDegree = d) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (R p.1).eval p.2) ∧
      (∀ x : ℝ, (T₀ : ℝ) ≤ x → (R x).Separable) ∧
      (∀ x : ℝ, (T₀ : ℝ) ≤ x → ∀ y : ℝ,
        (R x).eval y = 0 ↔ (P.map (evalIntPolyReal x)).eval y = 0) := by

  set Fbar : Polynomial (Polynomial ℝ) := P.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) with hFbar
  have hFbar_monic : Fbar.Monic := hP_monic.map _
  have hFbar_deg : 2 ≤ Fbar.natDegree := by
    rw [hFbar, hP_monic.natDegree_map]
    exact hP_deg
  have hbridge : ∀ x : ℝ, P.map (evalIntPolyReal x) = Fbar.map (evalRingHom x) := by
    intro x
    rw [hFbar, Polynomial.map_map]
    rfl
  obtain ⟨d, R, T₀r, hT₀r, hd, hRmon, hRdeg, hRsmooth, hRsep, hRroots⟩ :=
    SmoothSeparableReduction.exists_smooth_separable_reduction_real Fbar hFbar_monic hFbar_deg
  refine ⟨d, R, ⌈T₀r⌉, ?_, hd, hRmon, hRdeg, hRsmooth, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (⌈T₀r⌉ : ℝ) := le_trans hT₀r (Int.le_ceil T₀r)
    exact_mod_cast h1
  · intro x hx
    exact hRsep x (le_trans (Int.le_ceil T₀r) hx)
  · intro x hx y
    rw [hbridge x]
    exact hRroots x (le_trans (Int.le_ceil T₀r) hx) y

lemma real_root_branches_cover
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g j x) = 0) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨d, R, T₀, hT₀, hd, hRmon, hRdeg, hRsmooth, hRsep, hRroots⟩ :=
    exists_smooth_separable_reduction P hP_monic hP_deg
  obtain ⟨n, g, hcd, hgroot, hcov, _hinj⟩ :=
    SmoothRootBranches.smooth_separable_family_root_branches R (T₀ : ℝ) d hd hRmon hRdeg
      hRsmooth hRsep
  refine ⟨n, T₀, g, hT₀, hcd, ?_, ?_⟩
  · intro j x hx
    exact (hRroots x hx (g j x)).mp (hgroot j x hx)
  · intro t ht y hy
    have hr : (P.map (evalIntPolyReal (t : ℝ))).eval (y : ℝ) = 0 :=
      isRoot_evalIntPolyReal_of_isRoot_evalRingHom P t y hy
    have hR0 : (R (t : ℝ)).eval (y : ℝ) = 0 :=
      (hRroots (t : ℝ) (by exact_mod_cast ht) (y : ℝ)).mpr hr
    exact hcov (t : ℝ) (by exact_mod_cast ht) (y : ℝ) hR0

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerBranches/Growth.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerBranches.lean in AxiomMath/LeanEval-solutions. -/
section


end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerAnalytic.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

section PuiseuxDataComputation
open Filter Topology

lemma finite_puiseux_deriv_asymptotic
    (I : Finset ℝ) (a : ℝ → ℝ) (s : ℝ)
    (hsI : s ∈ I) (hstop : ∀ σ ∈ I, σ ≤ s) (m : ℕ) :
    Filter.Tendsto
      (fun x => iteratedDeriv m (fun y => ∑ σ ∈ I, a σ * y ^ σ) x / x ^ (s - (m : ℝ)))
      Filter.atTop (nhds (a s * Polynomial.eval s (descPochhammer ℝ m))) := by
  have h_eq : ∀ x : ℝ, 0 < x → iteratedDeriv m (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x
      = ∑ σ ∈ I, a σ * Polynomial.eval σ (descPochhammer ℝ m) * x ^ (σ - (m:ℝ)) := by
    intro x hx
    clear hsI hstop
    induction I using Finset.induction with
    | empty => simp
    | insert σ' I' hσ' ih =>
      have hrpow : ∀ σ : ℝ, ContDiffAt ℝ (m:ℕ) (fun y : ℝ ↦ y ^ σ) x := fun σ ↦ by
        have : ContDiffAt ℝ (m:ℕ∞) (fun y : ℝ ↦ y ^ σ) x :=
          Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)
        exact_mod_cast this
      have hterm : ContDiffAt ℝ (m:ℕ) (fun y ↦ a σ' * y ^ σ') x :=
        (contDiffAt_const).mul (hrpow σ')
      have hsum : ContDiffAt ℝ (m:ℕ) (fun y ↦ ∑ σ ∈ I', a σ * y ^ σ) x := by
        apply ContDiffAt.sum
        intro σ hσ
        exact (contDiffAt_const).mul (hrpow σ)
      have hfun : (fun y ↦ ∑ σ ∈ insert σ' I', a σ * y ^ σ)
          = (fun y ↦ a σ' * y ^ σ') + (fun y ↦ ∑ σ ∈ I', a σ * y ^ σ) := by
        funext y
        simp [Finset.sum_insert hσ']
      rw [hfun, iteratedDeriv_add hterm hsum, ih, Finset.sum_insert hσ']
      congr 1
      rw [iteratedDeriv_const_mul (a σ') (hrpow σ'), iteratedDeriv_eq_iterate,
        Real.iter_deriv_rpow_const]
      ring
  have h_ev : (fun x ↦ iteratedDeriv m (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x / x ^ (s - (m : ℝ)))
      =ᶠ[atTop] (fun x ↦ ∑ σ ∈ I, a σ * Polynomial.eval σ (descPochhammer ℝ m) * x ^ (σ - s)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [h_eq x hx, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [mul_div_assoc, ← Real.rpow_sub hx, sub_sub_sub_cancel_right]
  rw [tendsto_congr' h_ev]
  have h_lim : Tendsto (fun x ↦ ∑ σ ∈ I, a σ * Polynomial.eval σ (descPochhammer ℝ m) * x ^ (σ - s))
      atTop (nhds (∑ σ ∈ I, if σ = s then a σ * Polynomial.eval σ (descPochhammer ℝ m) else 0)) := by
    apply tendsto_finset_sum
    intro σ hσ
    by_cases hσs : σ = s
    · rw [if_pos hσs, hσs]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [sub_self, Real.rpow_zero, mul_one]
    · rw [if_neg hσs]
      have hlt : σ - s < 0 := by
        have := hstop σ hσ
        rcases lt_or_eq_of_le this with h | h
        · linarith
        · exact absurd h hσs
      have ht : Tendsto (fun x : ℝ ↦ x ^ (σ - s)) atTop (nhds 0) := by
        have := tendsto_rpow_neg_atTop (y := s - σ) (by linarith)
        simpa [neg_sub] using this
      simpa using ht.const_mul (a σ * Polynomial.eval σ (descPochhammer ℝ m))
  have hval : (∑ σ ∈ I, if σ = s then a σ * Polynomial.eval σ (descPochhammer ℝ m) else 0)
      = a s * Polynomial.eval s (descPochhammer ℝ m) := by
    rw [Finset.sum_ite_eq' I s (fun σ ↦ a σ * Polynomial.eval σ (descPochhammer ℝ m))]
    simp [hsI]
  rwa [hval] at h_lim

lemma iteratedDeriv_polynomial_eval (q : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun y => q.eval y) = fun x => (Polynomial.derivative^[m] q).eval x := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ']
    simp only [Function.comp_apply]
    exact Polynomial.deriv _

lemma iteratedDeriv_polynomial_eval_zero (q : Polynomial ℝ) (m : ℕ)
    (h : q.natDegree < m) (x : ℝ) :
    iteratedDeriv m (fun y => q.eval y) x = 0 := by
  rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero h]
  simp

lemma iteratedDeriv_ofReal_eq_of_holo
    (R : ℝ → ℝ) (G : ℂ → ℂ) (x r : ℝ) (hr : 0 < r)
    (hGdiff : DifferentiableOn ℂ G (Metric.ball (x : ℂ) r))
    (hRsmooth : ContDiffOn ℝ ⊤ R (Set.Ioo (x - r) (x + r)))
    (hagree : ∀ y : ℝ, y ∈ Set.Ioo (x - r) (x + r) → G (y : ℂ) = (R y : ℂ))
    (m : ℕ) :
    ∀ y : ℝ, y ∈ Set.Ioo (x - r) (x + r) →
      iteratedDeriv m G (y : ℂ) = ((iteratedDeriv m R y : ℝ) : ℂ) := by
  have := hr
  have := hRsmooth
  induction' m with m ih <;> simp_all [iteratedDeriv_succ]
  intro y hy₁ hy₂
  have h := ih y hy₁ hy₂
  simp_all [Complex.ext_iff]
  have h_deriv : HasDerivAt (fun y ↦ iteratedDeriv m G y) (deriv (iteratedDeriv m G) y) y := by
    have h_an : AnalyticOnNhd ℂ (iteratedDeriv m G) (Metric.ball (x : ℂ) r) := by
      have h_deriv_eq : AnalyticOnNhd ℂ G (Metric.ball (x : ℂ) r) :=
        hGdiff.analyticOnNhd Metric.isOpen_ball
      refine Nat.recOn m ?_ ?_ <;> simp_all [iteratedDeriv_succ]
      exact fun n hn ↦ hn.deriv
    convert h_an.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds <|
      show (y : ℂ) ∈ Metric.ball (x : ℂ) r from ?_) |> DifferentiableAt.hasDerivAt using 1
    simp [Complex.dist_eq, Complex.normSq, Complex.norm_def]
    rw [Real.sqrt_mul_self_eq_abs, abs_lt]
    constructor <;> linarith
  have h_deriv_real : HasDerivAt (fun y : ℝ ↦ (iteratedDeriv m G y).re)
      ((deriv (iteratedDeriv m G) y).re) y ∧
      HasDerivAt (fun y : ℝ ↦ (iteratedDeriv m G y).im) ((deriv (iteratedDeriv m G) y).im) y := by
    have h_dr : HasDerivAt (fun y : ℝ ↦ iteratedDeriv m G y)
        (deriv (iteratedDeriv m G) y) y := h_deriv.comp_ofReal
    refine ⟨?_, ?_⟩
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h_dr
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h_dr
  have h_deriv_real_eq : HasDerivAt (fun y : ℝ ↦ iteratedDeriv m R y)
      ((deriv (iteratedDeriv m G) y).re) y ∧
      HasDerivAt (fun y : ℝ ↦ 0) ((deriv (iteratedDeriv m G) y).im) y := by
    refine ⟨?_, ?_⟩
    · exact h_deriv_real.1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds hy₁ hy₂) fun z hz ↦ by rw [ih z hz.1 hz.2 |>.1])
    · exact h_deriv_real.2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds hy₁ hy₂) fun z hz ↦ by rw [ih z hz.1 hz.2 |>.2])
  refine ⟨?_, ?_⟩
  · rw [← h_deriv_real_eq.1.deriv]
  · simpa using h_deriv_real_eq.2.deriv.symm

lemma abs_iteratedDeriv_le_of_holo_extension
    (R : ℝ → ℝ) (G : ℂ → ℂ) (x r M : ℝ) (m : ℕ)
    (hr : 0 < r)
    (hDC : DiffContOnCl ℂ G (Metric.ball (x : ℂ) r))
    (hRsmooth : ContDiffOn ℝ ⊤ R (Set.Ioo (x - r) (x + r)))
    (hagree : ∀ y : ℝ, y ∈ Set.Ioo (x - r) (x + r) → G (y : ℂ) = (R y : ℂ))
    (hbound : ∀ z ∈ Metric.sphere (x : ℂ) r, ‖G z‖ ≤ M) :
    |iteratedDeriv m R x| ≤ (m.factorial : ℝ) * M / r ^ m := by
  have h_cauchy : ‖iteratedDeriv m G (x : ℂ)‖ ≤ (m.factorial : ℝ) * M / r ^ m := by
    apply_rules [Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le]
  convert h_cauchy using 1
  rw [iteratedDeriv_ofReal_eq_of_holo R G x r hr hDC.differentiableOn hRsmooth hagree m x
    ⟨by linarith, by linarith⟩]
  norm_num

theorem puiseux_principal_part_diffContOnCl
    (x : ℝ) (hx : 2 ≤ x) (poly : Polynomial ℂ) (I : Finset ℝ) (a : ℝ → ℂ) :
    DiffContOnCl ℂ (fun z : ℂ => poly.eval z + ∑ σ ∈ I, a σ * z ^ (σ : ℂ))
      (Metric.ball (x : ℂ) (x / 2)) := by
  apply DifferentiableOn.diffContOnCl
  have hcl : closure (Metric.ball (x : ℂ) (x / 2)) = Metric.closedBall (x : ℂ) (x / 2) := by
    rw [closure_ball]
    positivity
  rw [hcl]
  have hslit : ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2), z ∈ Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have h2 : |z.re - x| ≤ ‖z - x‖ := by simpa using Complex.abs_re_le_norm (z - x)
    have := abs_le.mp (h2.trans hz)
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    linarith [this.1]
  apply DifferentiableOn.add (poly.differentiable.differentiableOn)
  have hrw : (fun z : ℂ ↦ ∑ σ ∈ I, a σ * z ^ (σ : ℂ))
      = ∑ σ ∈ I, (fun z : ℂ ↦ a σ * z ^ (σ : ℂ)) := by
    ext z
    simp [Finset.sum_apply]
  rw [hrw]
  apply DifferentiableOn.sum
  intro σ hσ
  apply DifferentiableOn.const_mul
  intro z hz
  exact (DifferentiableAt.cpow differentiableAt_id (differentiableAt_const _)
    (hslit z hz)).differentiableWithinAt

noncomputable def evalIntPolyComplex (z : ℂ) : Polynomial ℤ →+* ℂ :=
  (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

lemma evalIntPolyComplex_eval_contDiff (P : Polynomial (Polynomial ℤ)) :
    ContDiff ℂ ⊤ (fun p : ℂ × ℂ => (P.map (evalIntPolyComplex p.1)).eval p.2) := by
  unfold evalIntPolyComplex
  simp [Polynomial.eval_map]
  rw [Polynomial.as_sum_range_C_mul_X_pow P]
  simp [Polynomial.eval₂_finset_sum]
  refine ContDiff.sum fun i _ ↦ ContDiff.mul ?_ ?_
  · simp [Polynomial.eval_eq_sum_range]
    exact ContDiff.sum fun _ _ ↦ ContDiff.mul (contDiff_const) (contDiff_fst.pow _)
  · exact contDiff_snd.pow i

lemma evalIntPolyComplex_ofReal (P : Polynomial (Polynomial ℤ)) (x y : ℝ) :
    (P.map (evalIntPolyComplex (x : ℂ))).eval (y : ℂ)
      = (((P.map (evalIntPolyReal x)).eval y : ℝ) : ℂ) := by
  unfold evalIntPolyComplex evalIntPolyReal
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]

lemma complex_branch_at_simple_root (P : Polynomial (Polynomial ℤ)) (z₀ w₀ : ℂ)
    (hroot : (P.map (evalIntPolyComplex z₀)).eval w₀ = 0)
    (hsimple : (P.map (evalIntPolyComplex z₀)).derivative.eval w₀ ≠ 0) :
    ∃ φ : ℂ → ℂ, φ z₀ = w₀ ∧ ContDiffAt ℂ ⊤ φ z₀ ∧
      ∀ᶠ z : ℂ in nhds z₀, (P.map (evalIntPolyComplex z)).eval (φ z) = 0 := by
  let F : ℂ × ℂ → ℂ := fun p ↦ (P.map (evalIntPolyComplex p.1)).eval p.2
  have hsmooth : ContDiff ℂ ⊤ F := evalIntPolyComplex_eval_contDiff P
  have hF : HasFDerivAt F (fderiv ℂ F (z₀, w₀)) (z₀, w₀) :=
    DifferentiableAt.hasFDerivAt (hsmooth.contDiffAt.differentiableAt (by norm_num))
  have hF_contDiff : ContDiffAt ℂ ⊤ F (z₀, w₀) := hsmooth.contDiffAt
  have hcomp : HasFDerivAt (fun t => F (z₀, t)) (fderiv ℂ F (z₀, w₀) ∘L .inr ℂ ℂ ℂ) w₀ :=
    hF.comp w₀ (hasFDerivAt_prodMk_right z₀ w₀)
  have hL1 : (fderiv ℂ F (z₀, w₀) ∘L .inr ℂ ℂ ℂ) 1 =
      (P.map (evalIntPolyComplex z₀)).derivative.eval w₀ := by
    rw [← Polynomial.deriv, ← hcomp.hasDerivAt.deriv]
  have if₂ : (fderiv ℂ F (z₀, w₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hsimple), ?_⟩
    apply ContinuousLinearMap.ext_ring
    rw [hL1]
    simp [ContinuousLinearEquiv.unitsEquivAut]
  have pn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hF_contDiff.implicitFunction pn if₂, ?_, ?_, ?_⟩
  · exact hF_contDiff.implicitFunction_apply_self pn if₂
  · exact hF_contDiff.contDiffAt_implicitFunction pn if₂
  · filter_upwards [hF_contDiff.eventually_apply_implicitFunction pn if₂] with x hx
    exact hx.trans hroot

end PuiseuxDataComputation

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/PuiseuxTail/Growth.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

lemma complex_poly_eval_norm_le (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖) * (1 + ‖z‖) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine le_trans (norm_sum_le _ _) ?_
  norm_num [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg z]) _ |> le_trans <|
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) <| Finset.mem_range_succ_iff.mp hi)
    (norm_nonneg _)

lemma complex_root_branch_poly_growth
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (S : Set ℂ) (H : ℂ → ℂ)
    (hroot : ∀ z ∈ S, (P.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z ∈ S, ‖H z‖ ≤ C * (1 + ‖z‖) ^ N := by

  set N := Finset.sup (Finset.range P.natDegree) (fun i ↦ ((P.coeff i).map (Int.castRingHom ℂ)).natDegree) with hN_def

  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ z ∈ S, ∀ i < P.natDegree,
        ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C * (1 + ‖z‖) ^ N := by
    have h_coeff_bound : ∀ i < P.natDegree, ∃ C_i : ℝ, ∀ z ∈ S,
        ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C_i * (1 + ‖z‖) ^ N := by
      intro i hi
      use ∑ j ∈ Finset.range ((Polynomial.map (Int.castRingHom ℂ) (P.coeff i)).natDegree + 1),
        ‖((Polynomial.map (Int.castRingHom ℂ) (P.coeff i)).coeff j)‖
      intro z hz
      exact (complex_poly_eval_norm_le _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (Finset.le_sup (f := fun i ↦ Polynomial.natDegree (Polynomial.map (Int.castRingHom ℂ) (P.coeff i)))
            (Finset.mem_range.mpr hi)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    choose! C hC using h_coeff_bound
    exact ⟨∑ i ∈ Finset.range P.natDegree, |C i|, fun z hz i hi ↦
      le_trans (hC i hi z hz) (mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self _)
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (C i)) (Finset.mem_range.mpr hi)))
        (by positivity))⟩

  have h_cauchy : ∀ z ∈ S, ‖H z‖ ≤ 1 + P.natDegree * C * (1 + ‖z‖) ^ N := by
    intro z hz
    have h_coeff_cauchy : ∀ i < P.natDegree, ‖((P.map (evalIntPolyComplex z)).coeff i)‖ ≤ C * (1 + ‖z‖) ^ N := by
      intro i hi
      specialize hC z hz i hi
      simp_all [Polynomial.coeff_map]
      exact hC
    have := @cauchy_root_bound_max (Polynomial.map (evalIntPolyComplex z) P)
    simp_all [mul_assoc]
    exact this (Polynomial.Monic.map (evalIntPolyComplex z) hP_monic) (hroot z hz) h_coeff_cauchy
  refine ⟨1 + P.natDegree * |C|, N, ?_, ?_⟩
  · positivity
  · intro z hz
    specialize h_cauchy z hz
    cases abs_cases C <;>
      nlinarith [show 0 ≤ (P.natDegree : ℝ) * (1 + ‖z‖) ^ N by positivity,
        show (1 + ‖z‖) ^ N ≥ 1 from one_le_pow₀ (by linarith [norm_nonneg z])]

lemma H_root_on_ball
    (P : Polynomial (Polynomial ℤ))
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (x : ℝ) (hx : T₁ ≤ x) :
    ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
      (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
  have hF_root_real : ∀ y : ℝ, x - x / 2 < y ∧ y < x + x / 2 →
      (P.map (evalIntPolyComplex (y : ℂ))).eval (H (y : ℂ)) = 0 := by
    intros y hy
    rw [hagree y (by linarith)]
    convert congr_arg ((↑) : ℝ → ℂ)
        (hroot y (by linarith [show (T₀ : ℝ) ≤ y by linarith])) using 1
    norm_num [evalIntPolyComplex_ofReal]
    all_goals simp
  have hF_zero : AnalyticOnNhd ℂ (fun z : ℂ ↦ (P.map (evalIntPolyComplex z)).eval (H z))
      (Metric.ball (x : ℂ) (x / 2)) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (x : ℂ) (x / 2)) := (hcont x hx).differentiableOn
    exact (evalIntPolyComplex_eval_contDiff P |> ContDiff.differentiable <| by norm_num) |>
      Differentiable.comp_differentiableOn <| differentiableOn_id.prodMk hH_diff
  apply hF_zero.eqOn_zero_of_preconnected_of_frequently_eq_zero (z₀ := (x : ℂ))
  · exact convex_ball _ _ |> Convex.isPreconnected
  · exact Metric.mem_ball_self (by linarith)
  · rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro ε ε_pos
    refine ⟨↑ (x + Min.min ε (x / 2) / 2), ?_, ?_⟩ <;> norm_num
    · refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (by linarith [show 0 ≤ min ε (x / 2) from le_min ε_pos.le (by linarith)])]
        linarith [min_le_left ε (x / 2), min_le_right ε (x / 2)]
      · linarith [show 0 < min ε (x / 2) from lt_min ε_pos (by linarith)]
    · have hmin_pos : 0 < Min.min ε (x / 2) := lt_min ε_pos (by linarith)
      convert hF_root_real (x + Min.min ε (x / 2) / 2)
        ⟨by linarith, by linarith [min_le_left ε (x / 2), min_le_right ε (x / 2)]⟩ using 1
      norm_num

lemma H_poly_growth_on_spheres
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2), ‖H z‖ ≤ C * (1 + ‖z‖) ^ N := by

  have hH_root : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2),
      (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
    intros x hx z hz
    have hroot_ball : ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0 :=
      H_root_on_ball P T₀ g hroot T₁ H hT1a hT1b hcont hagree x hx
    have hcont_eval : ContinuousOn (fun z ↦ (P.map (evalIntPolyComplex z)).eval (H z))
        (Metric.closedBall (x : ℂ) (x / 2)) := by
      have hcont_H : ContinuousOn H (Metric.closedBall (x : ℂ) (x / 2)) := by
        convert hcont x hx |> DiffContOnCl.continuousOn using 1
        rw [closure_ball _ (by linarith)]
      have hcont_pair : ContinuousOn (fun p : ℂ × ℂ ↦ (P.map (evalIntPolyComplex p.1)).eval p.2)
          (Metric.closedBall (x : ℂ) (x / 2) ×ˢ Set.univ) :=
        evalIntPolyComplex_eval_contDiff P |> ContDiff.continuous |> Continuous.continuousOn
      exact hcont_pair.comp (continuousOn_id.prodMk hcont_H) fun z hz ↦ ⟨hz, Set.mem_univ _⟩
    have heval_zero : ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
      intro z hz
      have h_seq : ∃ seq : ℕ → ℂ, (∀ n, seq n ∈ Metric.ball (x : ℂ) (x / 2)) ∧
          Filter.Tendsto seq Filter.atTop (nhds z) := by
        have hz_clos : z ∈ closure (Metric.ball (x : ℂ) (x / 2)) := by
          rw [closure_ball] <;> norm_num [show x ≠ 0 by linarith] at *
          simp_all
        rwa [mem_closure_iff_seq_limit] at hz_clos
      obtain ⟨seq, hseq₁, hseq₂⟩ := h_seq
      refine tendsto_nhds_unique (hcont_eval.continuousWithinAt hz |> fun h ↦
          h.tendsto.comp <| Filter.tendsto_inf.mpr ⟨hseq₂, Filter.tendsto_principal.mpr <|
            Filter.Eventually.of_forall fun n ↦ by
              simpa using hseq₁ n |> fun h ↦ Metric.mem_closedBall.mpr <| le_of_lt h⟩)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      simp_all
    exact heval_zero z hz
  obtain ⟨C, N, hC, hCbound⟩ := DorgeBauer.complex_root_branch_poly_growth P hP_monic hP_deg
    { z : ℂ | ∃ x : ℝ, T₁ ≤ x ∧ z ∈ Metric.closedBall (x : ℂ) (x / 2) } H
    (fun z ⟨x, hx₁, hx₂⟩ ↦ hH_root x hx₁ z hx₂)
  exact ⟨C, N, hC, fun x hx z hz ↦ hCbound z ⟨x, hx, Metric.sphere_subset_closedBall hz⟩⟩

lemma removable_pole_factor
    (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ)
    (hρ : 0 < ρ) (_hCf : 0 ≤ Cf)
    (hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (hFgrow : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ) ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf) := by
  refine ⟨Function.update (fun w ↦ w ^ Kf * F w) 0 (limUnder (nhdsWithin 0 { 0 } ᶜ) (fun w ↦ w ^ Kf * F w)), ?_, ?_⟩
  · refine DifferentiableOn.analyticOnNhd ?_ (Metric.isOpen_ball)
    refine Complex.differentiableOn_update_limUnder_of_bddAbove ?_ ?_ ?_
    · exact Metric.ball_mem_nhds _ hρ
    · refine DifferentiableOn.mul (differentiableOn_pow _) (hFan.differentiableOn.mono ?_)
      exact fun x hx ↦ ⟨norm_pos_iff.mpr hx.2, by simpa using hx.1⟩
    · refine ⟨Cf, Set.forall_mem_image.2 fun w hw ↦ ?_⟩
      simp_all
      refine le_trans (mul_le_mul_of_nonneg_left (hFgrow w hw.2 hw.1) (by positivity)) ?_
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw.2))]
  · intro w hw₁ hw₂
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw₁
    rw [Function.update_of_ne hw0, mul_div_cancel_left₀ _ (pow_ne_zero _ hw0)]

lemma laurent_cpow_term (z : ℂ) (hz : 0 < z.re) (e : ℕ) (_he : 1 ≤ e) (j Kf : ℕ) :
    (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ j / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf
      = z ^ ((((Kf : ℝ) - j) / e : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  rw [Complex.cpow_def_of_ne_zero, Complex.cpow_def_of_ne_zero] <;> norm_num [hz0]
  rw [← Complex.exp_sub, Complex.log_inv]
  · ring_nf
    rw [Complex.cpow_def_of_ne_zero hz0]
    ring_nf
  · grind only [Complex.arg_eq_pi_iff]

lemma laurent_sphere_identity (e Kf n : ℕ) (he : 1 ≤ e) (c : ℕ → ℂ) (Rw Gval : ℂ)
    (z : ℂ) (hz : 0 < z.re)
    (hG : Gval = (∑ m ∈ Finset.range n, c m * (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ m)
        + (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ n * Rw) :
    Gval / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf
      = (∑ m ∈ Finset.range n, c m * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ))
        + z ^ ((((Kf : ℝ) - n) / e : ℝ) : ℂ) * Rw := by
  rw [hG, add_div, Finset.sum_div]
  grind only [laurent_cpow_term]

lemma laurent_G_poly_of_vanishing (ρ : ℝ) (_hρ : 0 < ρ) (G : ℂ → ℂ) (Kf : ℕ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hvan : ∀ m : ℕ, Kf < m → iteratedDeriv m G 0 = 0) :
    ∀ w : ℂ, ‖w‖ < ρ →
      G w = ∑ m ∈ Finset.range (Kf + 1),
        (iteratedDeriv m G 0 / (m.factorial : ℂ)) * w ^ m := by
  intro w hw
  have := Complex.taylorSeries_eq_on_ball hG.differentiableOn
    (show w ∈ Metric.ball 0 ρ by simpa using hw)
  rw [← this, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [div_eq_inv_mul, mul_comm, mul_left_comm]
  · intro n hn
    rw [hvan n (by simpa using hn)]
    simp

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/ComplexSeparableReduction.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace ComplexSeparableReduction

lemma radical_monic_int {F : Polynomial (Polynomial ℤ)} (hF : F.Monic) :
    (radical F).Monic := by
  have h_leading_coeff_div : (radical F).leadingCoeff ∣ F.leadingCoeff :=
    Polynomial.leadingCoeff_dvd_leadingCoeff radical_dvd_self
  have h_leading_coeff_unit : IsUnit ((radical F).leadingCoeff : Polynomial ℤ) := by
    refine isUnit_of_dvd_one (h_leading_coeff_div.trans ?_)
    simp_all
  have h_radical_normalized : normalize (radical F) = radical F := by
    unfold radical
    show normalize (∏ x ∈ primeFactors F, x) = ∏ x ∈ primeFactors F, x
    refine (map_prod (normalizeHom : Polynomial (Polynomial ℤ) →*₀ Polynomial (Polynomial ℤ))
      (fun x ↦ x) (primeFactors F)).trans (Finset.prod_congr rfl ?_)
    intro p hp
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors F := by
      simpa only [primeFactors, Multiset.mem_toFinset] using hp
    exact normalize_normalized_factor p hp'
  rw [Polynomial.Monic, ← h_radical_normalized, Polynomial.leadingCoeff_normalize]
  exact normalize_eq_one.mpr h_leading_coeff_unit

lemma dvd_radical_pow_int {F : Polynomial (Polynomial ℤ)} (hF0 : F ≠ 0) :
    ∃ m, 1 ≤ m ∧ F ∣ (radical F) ^ m := by
  by_contra h_contra
  have h_prime_divisors : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors F, p ∣ radical F := by
    intro p hp
    refine Finset.dvd_prod_of_mem _ ?_
    simpa only [primeFactors, Multiset.mem_toFinset] using hp
  have h_divides_product :
      F ∣ Multiset.prod (Multiset.map (fun p ↦ p) (UniqueFactorizationMonoid.normalizedFactors F)) := by
    simpa using (UniqueFactorizationMonoid.prod_normalizedFactors hF0).symm.dvd
  refine h_contra ⟨Multiset.card (UniqueFactorizationMonoid.normalizedFactors F) + 1,
    Nat.succ_pos _, dvd_trans h_divides_product ?_⟩
  refine dvd_trans (Multiset.prod_dvd_prod_of_dvd _ _ h_prime_divisors) ?_
  norm_num [pow_succ']

lemma squarefree_map_frac_int {s : Polynomial (Polynomial ℤ)}
    (hs : Squarefree s) (hmon : s.Monic) :
    Squarefree (s.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) := by
  intro x hx
  set xm := x * Polynomial.C (Polynomial.leadingCoeff x)⁻¹ with hxm_def
  have hxm_monic : xm.Monic := by
    by_cases hx0 : x = 0 <;> simp_all [Polynomial.Monic]
    rw [Polynomial.map_eq_zero_iff] at hx
    · subst hx
      exact not_squarefree_zero hs
    · exact IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  have hxm_assoc : Associated x xm := by
    by_cases hx : x = 0 <;> simp_all [Polynomial.Monic.def]
    refine associated_of_dvd_dvd ?_ ?_ <;> norm_num [hx]
  have hxm_dvd : xm ∣ Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) s :=
    dvd_trans hxm_assoc.symm.dvd (dvd_of_mul_left_dvd hx)
  have hxm_sq_dvd : xm * xm ∣ Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) s := by
    convert dvd_trans _ hx using 1
    ring_nf
    exact pow_dvd_pow_of_dvd hxm_assoc.symm.dvd 2
  obtain ⟨x', hx'eq⟩ :
      ∃ x' : Polynomial (Polynomial ℤ),
        x'.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) = xm := by
    have := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := FractionRing (Polynomial ℤ)) hmon hxm_dvd
    simp_all
  have hx'mon : x'.Monic := by
    convert hxm_monic using 1
    rw [← hx'eq, Polynomial.Monic.def, Polynomial.Monic.def,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
    · simp
    · intro h
      simp_all [Polynomial.Monic.def]
  have hx'_sq_dvd : x' * x' ∣ s := by
    rw [← Polynomial.map_dvd_map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))]
    · simp_all
    · exact IsFractionRing.injective _ _
    · exact hx'mon.mul hx'mon
  have := hs x' hx'_sq_dvd
  convert hxm_assoc.symm.isUnit
  simp [← hx'eq]
  refine Or.inl <| Polynomial.isUnit_iff_degree_eq_zero.mpr ?_
  rw [Polynomial.degree_map_eq_of_injective <| IsFractionRing.injective _ _]
  exact Polynomial.degree_eq_zero_of_isUnit this

lemma exists_bezout_of_squarefree_int {s : Polynomial (Polynomial ℤ)}
    (hs : Squarefree s) (hmon : s.Monic) :
    ∃ (A B : Polynomial (Polynomial ℤ)) (w0 : Polynomial ℤ),
      w0 ≠ 0 ∧ A * s + B * Polynomial.derivative s = Polynomial.C w0 := by
  obtain ⟨U, V, h_bezout⟩ :
      ∃ U V : Polynomial (FractionRing (Polynomial ℤ)),
        U * (s.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) +
          V * (Polynomial.derivative (s.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))))) = 1 := by
    exact PerfectField.separable_iff_squarefree.mpr (squarefree_map_frac_int hs hmon)
  obtain ⟨w0, hw0ne, A, B, hAB⟩ :
      ∃ w0 : Polynomial ℤ, w0 ≠ 0 ∧
        ∃ A B : Polynomial (Polynomial ℤ), A * s + B * (derivative s) = Polynomial.C w0 := by
    obtain ⟨w0, hw0⟩ :
        ∃ w0 : Polynomial ℤ, w0 ≠ 0 ∧ ∃ A B : Polynomial (Polynomial ℤ),
          Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) A =
            U * Polynomial.C (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) w0) ∧
          Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) B =
            V * Polynomial.C (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) w0) := by
      have h_clear_denom :
          ∀ p : Polynomial (FractionRing (Polynomial ℤ)), ∃ w0 : Polynomial ℤ, w0 ≠ 0 ∧
            ∃ A : Polynomial (Polynomial ℤ),
              Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) A =
                p * Polynomial.C (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) w0) := by
        intro p
        induction' p using Polynomial.induction_on' with p hp ih ih2
        · obtain ⟨w0, hw0, A, hA⟩ := ih
          obtain ⟨w1, hw1, B, hB⟩ := ih2
          use w0 * w1
          simp_all
          refine ⟨A * Polynomial.C w1 + B * Polynomial.C w0, ?_⟩
          simp [*, add_mul, mul_comm, mul_left_comm]
        · rename_i n a
          obtain ⟨w0, hw0⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℤ)) a
          refine ⟨w0.2, ?_, ?_⟩ <;> simp_all [← Polynomial.C_mul_X_pow_eq_monomial]
          refine ⟨Polynomial.C w0.1 * Polynomial.X ^ n, ?_⟩
          simp [← hw0, mul_assoc]
      obtain ⟨w0, hw0, A, hA⟩ := h_clear_denom U
      obtain ⟨w1, hw1, B, hB⟩ := h_clear_denom V
      use w0 * w1
      simp_all
      refine ⟨⟨A * Polynomial.C w1, ?_⟩, ⟨B * Polynomial.C w0, ?_⟩⟩
      · simp [hA, mul_assoc]
      · simp [hB, mul_comm, mul_left_comm]
    obtain ⟨A, B, hA, hB⟩ := hw0.right
    have h_eq :
        Polynomial.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) (A * s + B * (derivative s)) =
          Polynomial.C (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) w0) := by
      simp_all [mul_comm, mul_left_comm]
      linear_combination h_bezout * C (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) w0)
    refine ⟨w0, hw0.1, A, B,
      Polynomial.map_injective (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))
        (IsFractionRing.injective _ _) ?_⟩
    simp_all
  exact ⟨A, B, w0, hw0ne, hAB⟩

lemma roots_radical_iff (P : Polynomial (Polynomial ℤ)) (hP0 : P ≠ 0) (z w : ℂ) :
    ((radical P).map (evalIntPolyComplex z)).eval w = 0 ↔
      (P.map (evalIntPolyComplex z)).eval w = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := radical_dvd_self (a := P)
    rw [hk, Polynomial.map_mul, Polynomial.eval_mul, h, zero_mul]
  · intro h
    obtain ⟨m, hm1, k, hk⟩ := dvd_radical_pow_int hP0
    have hh := congrArg (fun q ↦ (q.map (evalIntPolyComplex z)).eval w) hk
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow,
      Polynomial.eval_mul, h, zero_mul] at hh
    have hm0 : m ≠ 0 := by omega
    exact (pow_eq_zero_iff hm0).mp hh

theorem exists_complex_separable_reduction
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree) :
    ∃ (Q : Polynomial (Polynomial ℤ)) (B : ℝ), Q.Monic ∧ Q ∣ P ∧ 1 ≤ B ∧
      (∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable) ∧
      (∀ z w : ℂ, (Q.map (evalIntPolyComplex z)).eval w = 0 ↔
        (P.map (evalIntPolyComplex z)).eval w = 0) := by
  obtain ⟨A, B, w0, hw0ne, hbez⟩ := exists_bezout_of_squarefree_int squarefree_radical (radical_monic_int hP_monic)
  refine ⟨radical P, 1 + ∑ r ∈ (w0.map (Int.castRingHom ℂ) |> Polynomial.roots |> Multiset.toFinset), ‖r‖,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact radical_monic_int hP_monic
  · exact radical_dvd_self
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · intro z hz
    have h_eval : Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) w0) ≠ 0 := by
      contrapose! hz
      refine le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (fun x _ ↦ norm_nonneg x) ?_)
      simp_all [Polynomial.ext_iff]
    have h_bezout :
        (Polynomial.map (evalIntPolyComplex z) A) * (Polynomial.map (evalIntPolyComplex z) (radical P)) +
          (Polynomial.map (evalIntPolyComplex z) B) *
            (Polynomial.derivative (Polynomial.map (evalIntPolyComplex z) (radical P))) =
          Polynomial.C (Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) w0)) := by
      convert congr_arg (Polynomial.map (evalIntPolyComplex z)) hbez using 1 <;> norm_num [Polynomial.derivative_map]
      unfold evalIntPolyComplex
      trivial
    refine ⟨Polynomial.C (Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) w0)) ⁻¹ *
        Polynomial.map (evalIntPolyComplex z) A,
      Polynomial.C (Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) w0)) ⁻¹ *
        Polynomial.map (evalIntPolyComplex z) B, ?_⟩
    convert congr_arg
        (fun p ↦ Polynomial.C (Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) w0)) ⁻¹ * p) h_bezout
      using 1 <;> ring_nf
    rw [← Polynomial.C_mul, inv_mul_cancel₀ h_eval, Polynomial.C_1]
  · have hP0 : P ≠ 0 := by simp_all only [ne_eq]; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [not_monic_zero]
    exact roots_radical_iff P hP0

end ComplexSeparableReduction

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/BranchAnalytic.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

lemma complex_branch_at_simple_root_unique
    (P : Polynomial (Polynomial ℤ)) (z₀ w₀ : ℂ)
    (hroot : (P.map (evalIntPolyComplex z₀)).eval w₀ = 0)
    (hsimple : (P.map (evalIntPolyComplex z₀)).derivative.eval w₀ ≠ 0) :
    ∃ φ : ℂ → ℂ, φ z₀ = w₀ ∧ ContDiffAt ℂ ⊤ φ z₀ ∧
      (∀ᶠ z : ℂ in nhds z₀, (P.map (evalIntPolyComplex z)).eval (φ z) = 0) ∧
      (∀ᶠ p : ℂ × ℂ in nhds (z₀, w₀),
        (P.map (evalIntPolyComplex p.1)).eval p.2 = 0 → φ p.1 = p.2) := by
  obtain ⟨φ, hφ⟩ :
      ∃ φ : ℂ → ℂ, φ z₀ = w₀ ∧ ContDiffAt ℂ ⊤ φ z₀ ∧
        (∀ᶠ z in nhds z₀, (P.map (evalIntPolyComplex z)).eval (φ z) = 0) :=
    complex_branch_at_simple_root P z₀ w₀ hroot hsimple
  refine ⟨φ, hφ.1, hφ.2.1, hφ.2.2, ?_⟩
  set F : ℂ × ℂ → ℂ := fun p ↦ (P.map (evalIntPolyComplex p.1)).eval p.2 with hF
  have hcd : ContDiff ℂ ⊤ F := evalIntPolyComplex_eval_contDiff P
  have hdiffF : Differentiable ℂ F := hcd.differentiable (by norm_num)
  have cdf : ContDiffAt ℂ ⊤ F (z₀, w₀) := hcd.contDiffAt
  have hL : ∀ x : ℂ, (fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) x =
      (P.map (evalIntPolyComplex z₀)).derivative.eval w₀ * x := by
    have hderiv : deriv (fun w ↦ (P.map (evalIntPolyComplex z₀)).eval w) w₀ =
        (fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) 1 := by
      have h1 : HasFDerivAt F (fderiv ℂ F (z₀, w₀)) (z₀, w₀) := (hdiffF _).hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ ↦ ((z₀, w) : ℂ × ℂ)) (ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
        (hasFDerivAt_const z₀ w₀).prodMk (hasFDerivAt_id w₀)
      have := (h1.comp w₀ h2).hasDerivAt
      exact this.deriv
    intro x
    have : (fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) x =
        x • (fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) 1 := by
      rw [← map_smul]; simp
    rw [this, ← hderiv, Polynomial.deriv, smul_eq_mul, mul_comm]
  have hinv : (fderiv ℂ F (z₀, w₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    set d := (P.map (evalIntPolyComplex z₀)).derivative.eval w₀ with hd
    have hbij : Function.Bijective ((fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) := by
      have : ⇑((fderiv ℂ F (z₀, w₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) = fun x ↦ d * x :=
        funext hL
      rw [this]
      exact ⟨fun x y h ↦ mul_left_cancel₀ hsimple h, fun y ↦ ⟨y / d, by field_simp⟩⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  have hev := cdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  have hcont : Filter.Tendsto (fun z ↦ (z, φ z)) (nhds z₀) (nhds (z₀, w₀)) := by
    refine Filter.Tendsto.prodMk_nhds Filter.tendsto_id (hφ.2.1.continuousAt.tendsto.trans ?_)
    rw [hφ.1]
  have hF0 : F (z₀, w₀) = 0 := hroot
  have h_eq : ∀ᶠ z in nhds z₀, cdf.implicitFunction (by simp) hinv z = φ z := by
    filter_upwards [hcont.eventually hev, hφ.2.2] with z hz₁ hz₂
    exact (hz₁.1 (by simp only [hF0]; exact hz₂)).symm.symm
  filter_upwards [hev, h_eq.prod_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds _ zero_lt_one) fun x hx ↦ hx)]
    with p hp hp'
  intro hp0
  have := hp.1 (by simp only [hF0]; exact hp0)
  exact (hp'.1.symm.trans this)

lemma continuous_root_holomorphic
    (P : Polynomial (Polynomial ℤ)) (U : Set ℂ) (hUopen : IsOpen U)
    (H : ℂ → ℂ) (hHc : ContinuousOn H U)
    (hroot : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (hsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable) :
    DifferentiableOn ℂ H U := by
  intro z₀ hz₀

  have hsimple : (P.map (evalIntPolyComplex z₀)).derivative.eval (H z₀) ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero (hsep z₀ hz₀) (hroot z₀ hz₀)
  obtain ⟨φ, hφ0, hφcd, hφroot, hφuniq⟩ :=
    complex_branch_at_simple_root_unique P z₀ (H z₀) (hroot z₀ hz₀) hsimple

  have hHtendsto : Filter.Tendsto (fun z ↦ (z, H z)) (nhds z₀) (nhds (z₀, H z₀)) :=
    (Filter.Tendsto.prodMk_nhds tendsto_id (hHc.continuousAt (hUopen.mem_nhds hz₀)))
  have hEq : H =ᶠ[nhds z₀] φ := by
    filter_upwards [hHtendsto.eventually hφuniq, hUopen.mem_nhds hz₀] with z hz hzU
    exact (hz (hroot z hzU)).symm
  have hd : DifferentiableAt ℂ φ z₀ := hφcd.differentiableAt (by norm_num)
  exact (hd.congr_of_eventuallyEq hEq).differentiableWithinAt

def rootVariety (P : Polynomial (Polynomial ℤ)) : Set (ℂ × ℂ) :=
  {q | (P.map (evalIntPolyComplex q.1)).eval q.2 = 0}

def rootProj (P : Polynomial (Polynomial ℤ)) : rootVariety P → ℂ := fun q ↦ (q : ℂ × ℂ).1

lemma continuous_rootProj (P : Polynomial (Polynomial ℤ)) : Continuous (rootProj P) :=
  (continuous_fst.comp continuous_subtype_val)

lemma rootProj_finite_fiber
    (P : Polynomial (Polynomial ℤ)) (hP : P.Monic) (x : ℂ) :
    ((rootProj P) ⁻¹' {x}).Finite := by

  set Q : Polynomial ℂ := P.map (evalIntPolyComplex x)

  have hQ_nonzero : Q ≠ 0 := Polynomial.Monic.ne_zero (hP.map _)
  refine Set.Finite.of_finite_image (f := fun q ↦ q.val.2) ?_ ?_
  · apply Set.Finite.subset (Q.roots.toFinset.finite_toSet)
    intro y hy
    simp_all only [ne_eq, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists, exists_and_right,
      Prod.exists, exists_eq_right, SetLike.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', not_false_eq_true,
      Polynomial.IsRoot.def, true_and, Q]
    obtain ⟨w, h⟩ := hy
    obtain ⟨w_1, h⟩ := h
    subst h
    exact w_1
  · intro q hq q' hq' h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, rootProj] at hq hq'
    exact Subtype.ext <| Prod.ext (hq.trans hq'.symm) h

lemma rootProj_isClosedMap
    (P : Polynomial (Polynomial ℤ)) (hP : P.Monic) :
    IsClosedMap (rootProj P) := by

  have h_closed_map : ∀ K : Set ℂ, IsCompact K → IsCompact (rootProj P ⁻¹' K) := by
    intro K hK
    set T := {q : ℂ × ℂ | q.1 ∈ K ∧ (P.map (evalIntPolyComplex q.1)).eval q.2 = 0} with hT_def
    have hT_closed : IsClosed T := by
      apply IsClosed.inter (hK.isClosed.preimage continuous_fst)
      have h_cont : Continuous (fun q : ℂ × ℂ ↦ (P.map (evalIntPolyComplex q.1)).eval q.2) :=
        evalIntPolyComplex_eval_contDiff P |> ContDiff.continuous
      exact isClosed_eq h_cont continuous_const
    have hT_bounded : ∃ M : ℝ, ∀ q ∈ T, ‖q.2‖ ≤ M := by

      have h_cauchy_bound : ∀ z ∈ K, ∀ w : ℂ, (P.map (evalIntPolyComplex z)).eval w = 0 →
          ‖w‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖(P.map (evalIntPolyComplex z)).coeff i‖ := by
        intros z hz w hw_root
        have h_cb :
          ‖w‖ ≤ 1 + ∑ i ∈ Finset.range (P.map (evalIntPolyComplex z)).natDegree,
            ‖(P.map (evalIntPolyComplex z)).coeff i‖ := by
          convert cauchy_root_bound _ hw_root using 1
          exact hP.map _
        rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] at h_cb <;> simp_all

      have h_coeff_bounded : ∃ M : ℝ, ∀ z ∈ K, ∀ i ∈ Finset.range P.natDegree,
          ‖(P.map (evalIntPolyComplex z)).coeff i‖ ≤ M := by
        have h_coeff_all : ∀ i ∈ Finset.range P.natDegree, ∃ M : ℝ, ∀ z ∈ K,
            ‖(P.map (evalIntPolyComplex z)).coeff i‖ ≤ M := by
          intro i hi
          have h_coeff_cont : Continuous (fun z : ℂ ↦ (P.map (evalIntPolyComplex z)).coeff i) := by
            simp only [evalIntPolyComplex, RingHom.comp_apply, Polynomial.coeff_map,
              Polynomial.coe_evalRingHom]
            exact Polynomial.continuous _
          exact IsCompact.exists_bound_of_continuousOn hK h_coeff_cont.continuousOn
        choose! M hM using h_coeff_all
        exact ⟨∑ i ∈ Finset.range P.natDegree, M i,
          fun z hz i hi ↦ le_trans (hM i hi z hz)
            (Finset.single_le_sum (fun i _ ↦ le_trans (by positivity) (hM i ‹_› z hz)) hi)⟩
      obtain ⟨M, hM⟩ := h_coeff_bounded
      use 1 + P.natDegree * M
      intro q hq
      specialize h_cauchy_bound q.1 hq.1 q.2 hq.2
      refine le_trans h_cauchy_bound ?_
      simp_all
      exact le_trans (Finset.sum_le_sum fun _ _ ↦ hM _ hq.1 _ (Finset.mem_range.mp ‹_›)) (by norm_num)
    have hT_compact : IsCompact T := by
      apply IsCompact.of_isClosed_subset (hK.prod (ProperSpace.isCompact_closedBall 0 hT_bounded.choose)) hT_closed
      exact fun q hq ↦ ⟨hq.1, mem_closedBall_zero_iff.mpr (hT_bounded.choose_spec q hq)⟩
    have h_preimage_compact : IsCompact ((rootProj P) ⁻¹' K) := by
      convert hT_compact using 1
      constructor <;> intro h <;> rw [isCompact_iff_compactSpace] at * <;> simp_all
      apply isCompact_iff_compactSpace.mp
      convert h.isCompact_univ.image
        (show Continuous (fun q : T ↦ ⟨q.val, by simp_all only [Set.coe_setOf, Set.mem_setOf_eq, T]; obtain ⟨w, h_1⟩ := hT_bounded; obtain ⟨val, property⟩ := q; obtain ⟨fst, snd⟩ := val; simp_all only; simp_all only [Set.mem_setOf_eq, T]; obtain ⟨left, right⟩ := property; exact right⟩ : T → rootVariety P) from ?_) using 1
      · ext
        rename_i x
        simp_all only [Set.coe_setOf, Set.mem_setOf_eq, Set.mem_preimage, Set.image_univ, Set.mem_range, Subtype.exists,
          Prod.exists, T]
        obtain ⟨w, h_1⟩ := hT_bounded
        obtain ⟨val, property⟩ := x
        obtain ⟨fst, snd⟩ := val
        simp_all only [Subtype.mk.injEq, Prod.mk.injEq, exists_and_left, exists_prop, ↓existsAndEq, and_true, exists_eq_left]
        apply Iff.intro
        · intro a
          apply And.intro
          · exact a
          · exact property
        · intro a
          obtain ⟨left, right⟩ := a
          exact left
      · fun_prop (disch := solve_by_elim)
    exact h_preimage_compact
  apply IsProperMap.isClosedMap
  exact isProperMap_iff_isCompact_preimage.mpr ⟨continuous_rootProj P, h_closed_map⟩

lemma rootProj_restrict_isOpenEmbedding
    (P : Polynomial (Polynomial ℤ))
    (Vz Vw : Set ℂ) (hVz : IsOpen Vz)
    (ψ : ℂ → ℂ) (hψcont : ContinuousOn ψ Vz)
    (hψroot : ∀ z ∈ Vz, (P.map (evalIntPolyComplex z)).eval (ψ z) = 0)
    (hψVw : ∀ z ∈ Vz, ψ z ∈ Vw)
    (huniq : ∀ z ∈ Vz, ∀ w ∈ Vw, (P.map (evalIntPolyComplex z)).eval w = 0 → w = ψ z) :
    IsOpenEmbedding
      (Set.restrict {q : rootVariety P | (q : ℂ × ℂ) ∈ Vz ×ˢ Vw} (rootProj P)) := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · ext
    simp [isOpen_induced_iff]
    constructor <;> rintro ⟨t, ht, rfl⟩
    · refine ⟨{ z : ℂ | (z, ψ z) ∈ t } ∩ Vz, ?_, ?_⟩
      · have h_cont : ContinuousOn (fun z ↦ (z, ψ z)) Vz := by
          exact ContinuousOn.prodMk continuousOn_id hψcont
        exact isOpen_iff_mem_nhds.mpr fun x hx ↦
          Filter.inter_mem (h_cont.continuousAt (hVz.mem_nhds hx.2) |> fun h ↦ h.eventually (ht.mem_nhds hx.1))
            (hVz.mem_nhds hx.2)
      · ext ⟨⟨⟨a, b⟩, hr⟩, hS⟩
        have hb : b = ψ a := huniq a hS.1 b hS.2 hr
        subst hb
        simp [Set.restrict, rootProj, hS.1]
    · refine ⟨t ×ˢ Set.univ, ht.prod isOpen_univ, ?_⟩
      ext ⟨⟨⟨a, b⟩, hr⟩, hS⟩
      simp [Set.restrict, rootProj]
  · intro q1 q2 h_eq
    have h1 : q1.1.1.2 = ψ q1.1.1.1 := huniq _ q1.2.1 _ q1.2.2 q1.1.2
    have h2 : q2.1.1.2 = ψ q2.1.1.1 := huniq _ q2.2.1 _ q2.2.2 q2.1.2
    have h3 : q1.1.1.1 = q2.1.1.1 := h_eq
    exact Subtype.ext (Subtype.ext (Prod.ext h3 (by rw [h1, h2, h3])))
  · have : Set.range (Set.restrict {q : rootVariety P | (q : ℂ × ℂ) ∈ Vz ×ˢ Vw} (rootProj P)) = Vz := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact q.2.1
      · intro hz
        exact ⟨⟨⟨(z, ψ z), hψroot z hz⟩, ⟨hz, hψVw z hz⟩⟩, rfl⟩
    rw [this]
    exact hVz

lemma rootProj_isLocalHomeomorphOn
    (P : Polynomial (Polynomial ℤ)) (U : Set ℂ) (hUopen : IsOpen U)
    (hsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable) :
    IsLocalHomeomorphOn (rootProj P) ((rootProj P) ⁻¹' U) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro e he
  have heU : (e : ℂ × ℂ).1 ∈ U := he
  have hroot0 : (P.map (evalIntPolyComplex (e : ℂ × ℂ).1)).eval (e : ℂ × ℂ).2 = 0 := e.2
  have hsimple : (P.map (evalIntPolyComplex (e : ℂ × ℂ).1)).derivative.eval (e : ℂ × ℂ).2 ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero (hsep _ heU) hroot0
  obtain ⟨ψ, hψ0, hψcd, hψroot, hψuniq⟩ :=
    complex_branch_at_simple_root_unique P (e : ℂ × ℂ).1 (e : ℂ × ℂ).2 hroot0 hsimple

  set z₀ : ℂ := (e : ℂ × ℂ).1 with hz₀def
  set w₀ : ℂ := (e : ℂ × ℂ).2 with hw₀def
  have hψcont0 : ContinuousAt ψ z₀ := hψcd.continuousAt

  obtain ⟨Vz, Vw, hVz, hVw, hz₀Vz, hw₀Vw, hbox⟩ :
      ∃ Vz Vw : Set ℂ, IsOpen Vz ∧ IsOpen Vw ∧ z₀ ∈ Vz ∧ w₀ ∈ Vw ∧
        (Vz ⊆ U) ∧ (ContinuousOn ψ Vz) ∧
        (∀ z ∈ Vz, (P.map (evalIntPolyComplex z)).eval (ψ z) = 0) ∧
        (∀ z ∈ Vz, ψ z ∈ Vw) ∧
        (∀ z ∈ Vz, ∀ w ∈ Vw, (P.map (evalIntPolyComplex z)).eval w = 0 → w = ψ z) := by
    obtain ⟨A, B, hA, hB, hAB⟩ :
        ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ z₀ ∈ A ∧ w₀ ∈ B ∧ ∀ z ∈ A, ∀ w ∈ B,
          (P.map (evalIntPolyComplex z)).eval w = 0 → ψ z = w := by
      rcases mem_nhds_prod_iff.mp hψuniq with ⟨A, B, hA, hB, hAB⟩
      exact ⟨interior A, interior hA, isOpen_interior, isOpen_interior, mem_interior_iff_mem_nhds.mpr B,
        mem_interior_iff_mem_nhds.mpr hB,
        fun z hz w hw h ↦ hAB (Set.mk_mem_prod (interior_subset hz) (interior_subset hw)) h⟩
    obtain ⟨C, hC⟩ : ∃ C : Set ℂ, IsOpen C ∧ z₀ ∈ C ∧ ∀ z ∈ C, (P.map (evalIntPolyComplex z)).eval (ψ z) = 0 :=
      Exists.imp (by tauto) (mem_nhds_iff.mp hψroot)
    obtain ⟨E, hE⟩ : ∃ E : Set ℂ, IsOpen E ∧ z₀ ∈ E ∧ ContinuousOn ψ E := by
      obtain ⟨u, hu, h⟩ := hψcd
      obtain ⟨p, hp₁, hp₂⟩ := h
      obtain ⟨E, hE₁, hE₂⟩ := mem_nhdsWithin.mp hu
      refine ⟨E, hE₁, hE₂.1, hp₁.continuousOn.mono ?_⟩
      simp_all
    obtain ⟨D, hD⟩ : ∃ D : Set ℂ, IsOpen D ∧ z₀ ∈ D ∧ ∀ z ∈ D, ψ z ∈ B :=
      Exists.imp (by tauto) (mem_nhds_iff.mp (hψcont0 (hB.mem_nhds (by simp_all))))
    use A ∩ C ∩ D ∩ E ∩ U, B
    simp_all [Set.subset_def]
    exact ⟨IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter hA hC.1) hD.1) hE.1) hUopen,
      hE.2.2.mono (by intro a a_1; simp_all only [Set.mem_inter_iff, z₀, w₀]),
      fun z hz₁ hz₂ hz₃ hz₄ hz₅ w hw₁ hw₂ ↦ hAB.2.2 z hz₁ w hw₁ hw₂ ▸ rfl⟩
  obtain ⟨hVzU, hψcontVz, hψrootVz, hψVwVz, huniqVz⟩ := hbox
  refine ⟨{q : rootVariety P | (q : ℂ × ℂ) ∈ Vz ×ˢ Vw}, ?_,
    rootProj_restrict_isOpenEmbedding P Vz Vw hVz ψ hψcontVz hψrootVz hψVwVz huniqVz⟩

  have hopen : IsOpen {q : rootVariety P | (q : ℂ × ℂ) ∈ Vz ×ˢ Vw} :=
    (hVz.prod hVw).preimage continuous_subtype_val
  refine hopen.mem_nhds ?_
  exact ⟨hz₀Vz, hw₀Vw⟩

lemma rootProj_isCoveringMapOn
    (P : Polynomial (Polynomial ℤ)) (hP : P.Monic)
    (U : Set ℂ) (hUopen : IsOpen U)
    (hsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable) :
    IsCoveringMapOn (rootProj P) U := by
  refine (rootProj_isClosedMap P hP).isCoveringMapOn_of_openPartialHomeomorph
    (fun x _ ↦ rootProj_finite_fiber P hP x) ?_
  intro e he
  obtain ⟨φ, hφsrc, hφeq⟩ := rootProj_isLocalHomeomorphOn P U hUopen hsep e he
  exact ⟨φ, hφsrc, hφeq⟩

lemma complex_branch_holomorphic_on_convex
    (P : Polynomial (Polynomial ℤ)) (hP : P.Monic)
    (U : Set ℂ) (hUconv : Convex ℝ U) (hUopen : IsOpen U)
    (z₀ w₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hw₀ : (P.map (evalIntPolyComplex z₀)).eval w₀ = 0)
    (hsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧ H z₀ = w₀ ∧
      (∀ z ∈ U, (P.map (evalIntPolyComplex z)).eval (H z) = 0) := by
  obtain ⟨F, hF⟩ : ∃ F : U → ↥((rootProj P) ⁻¹' U), Continuous F ∧ F ⟨z₀, hz₀⟩ = ⟨⟨(z₀, w₀), hw₀⟩, hz₀⟩ ∧
      ∀ a : U, (U.restrictPreimage (rootProj P)) (F a) = a := by
    have cov : IsCoveringMap (U.restrictPreimage (rootProj P)) :=
      (rootProj_isCoveringMapOn P hP U hUopen hsep).isCoveringMap_restrictPreimage
    have h_unique_lift : ∃! F : C(U, ↥((rootProj P) ⁻¹' U)), F ⟨z₀, hz₀⟩ = ⟨⟨(z₀, w₀), hw₀⟩, hz₀⟩ ∧
        (U.restrictPreimage (rootProj P)) ∘ F = ContinuousMap.id U := by
      apply_rules [cov.existsUnique_continuousMap_lifts]
      · have h_contractible : ContractibleSpace U := by
          convert hUconv.contractibleSpace ⟨z₀, hz₀⟩
        infer_instance
      · exact hUopen.locPathConnectedSpace
    exact ⟨h_unique_lift.exists.choose, h_unique_lift.exists.choose.2,
      h_unique_lift.exists.choose_spec.1, fun a ↦ congr_fun h_unique_lift.exists.choose_spec.2 a⟩
  obtain ⟨H, hH⟩ : ∃ H : U → ℂ, Continuous H ∧ H ⟨z₀, hz₀⟩ = w₀ ∧ ∀ z : U,
      (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
    refine ⟨fun z ↦ (F z |>.1 |>.1 |>.2), ?_, ?_, ?_⟩ <;> simp_all
    · exact continuous_subtype_val.comp (continuous_subtype_val.comp hF.1) |> Continuous.snd
    · intro a ha
      specialize hF
      have := hF.2.2 a ha
      simp_all [Subtype.ext_iff, rootProj]
      grind only [rootVariety, Set.mem_setOf_eq]
  convert DorgeBauer.continuous_root_holomorphic P U hUopen
    (fun z ↦ if hz : z ∈ U then H ⟨z, hz⟩ else 0) ?_ ?_ ?_ using 1
  any_goals tauto
  any_goals
    intro z
    exact Classical.propDecidable (z ∈ U)
  · constructor <;> intro h
    · convert DorgeBauer.continuous_root_holomorphic P U hUopen
        (fun z ↦ if hz : z ∈ U then H ⟨z, hz⟩ else 0) ?_ ?_ ?_ using 1
      · rw [continuousOn_iff_continuous_restrict]
        convert hH.1 using 1
        ext ⟨z, hz⟩
        simp [hz]
      · grind
      · exact hsep
    · exact ⟨_, h, by simpa [hz₀] using hH.2.1, fun z hz ↦ by simpa [hz] using hH.2.2 ⟨z, hz⟩⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert hH.1 using 1
    ext ⟨z, hz⟩
    simp_all
  · simp_all

lemma branch_agrees_on_real_ray
    (P : Polynomial (Polynomial ℤ)) (a : ℝ) (g : ℝ → ℝ) (H : ℂ → ℂ)
    (hgc : ContinuousOn g (Set.Ici a))
    (hHc : ∀ y : ℝ, a ≤ y → ContinuousAt H (y : ℂ))
    (hgroot : ∀ y : ℝ, a ≤ y → (P.map (evalIntPolyReal y)).eval (g y) = 0)
    (hHroot : ∀ y : ℝ, a ≤ y → (P.map (evalIntPolyComplex (y : ℂ))).eval (H (y : ℂ)) = 0)
    (hsep : ∀ y : ℝ, a ≤ y → (P.map (evalIntPolyComplex (y : ℂ))).Separable)
    (hbase : H (a : ℂ) = (g a : ℂ)) :
    ∀ y : ℝ, a ≤ y → H (y : ℂ) = (g y : ℂ) := by

  set A : Set ℝ := {y : ℝ | H y = g y}

  have h_rel_open : ∀ y ∈ A ∩ Set.Ici a, ∃ ε > 0, ∀ z ∈ Set.Ici a, |z - y| < ε → z ∈ A := by
    intro y hy
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ = H y ∧ (P.map (evalIntPolyComplex y)).eval w₀ = 0 ∧
        (P.map (evalIntPolyComplex y)).derivative.eval w₀ ≠ 0 := by
      have := hsep y hy.2
      refine ⟨_, rfl, hHroot y hy.2, ?_⟩
      simpa using Polynomial.Separable.aeval_derivative_ne_zero this (hHroot y hy.2)
    obtain ⟨φ, hφ⟩ := complex_branch_at_simple_root_unique P y w₀ hw₀.right.left hw₀.right.right
    have h_cont : Filter.Tendsto (fun z : ℝ ↦ (z : ℂ)) (nhdsWithin y (Set.Ici a)) (nhds y) ∧
        Filter.Tendsto (fun z : ℝ ↦ H z) (nhdsWithin y (Set.Ici a)) (nhds w₀) ∧
        Filter.Tendsto (fun z : ℝ ↦ (g z : ℂ)) (nhdsWithin y (Set.Ici a)) (nhds w₀) := by
      refine ⟨?_, ?_, ?_⟩
      · exact Complex.continuous_ofReal.continuousWithinAt
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        rw [hw₀.1]
        exact (hHc y hy.2).tendsto.comp (Complex.continuous_ofReal.tendsto y)
      · have hgy : w₀ = (g y : ℂ) := by rw [hw₀.1]; exact hy.1
        rw [hgy]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hgc.continuousWithinAt hy.2)
    have h_cont : ∀ᶠ z : ℝ in nhdsWithin y (Set.Ici a), φ (z : ℂ) = H z ∧ φ (z : ℂ) = (g z : ℂ) := by
      have h_cont : ∀ᶠ z : ℝ in nhdsWithin y (Set.Ici a),
          (P.map (evalIntPolyComplex (z : ℂ))).eval (H z) = 0 ∧
            (P.map (evalIntPolyComplex (z : ℂ))).eval ((g z : ℂ)) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hz using
          ⟨hHroot z hz, by simpa [evalIntPolyComplex_ofReal] using hgroot z hz⟩
      have := hφ.2.2.2
      simp_all [Metric.eventually_nhds_iff]
      have := hφ.2.2.2
      rcases this with ⟨ε, ε_pos, hε⟩
      simp_all [Prod.dist_eq]
      have h_cont : ∀ᶠ z : ℝ in nhdsWithin y (Set.Ici a),
          dist (z : ℂ) y < ε ∧ dist (H z) (H y) < ε ∧ dist ((g z : ℂ)) (H y) < ε := by
        have hT :
            Tendsto (fun z : ℝ ↦ (z : ℂ)) (𝓝[Set.Ici a] y) (𝓝 (y : ℂ)) ∧
              Tendsto (fun z : ℝ ↦ H (z : ℂ)) (𝓝[Set.Ici a] y) (𝓝 (H (y : ℂ))) ∧
              Tendsto (fun z : ℝ ↦ (g z : ℂ)) (𝓝[Set.Ici a] y) (𝓝 (H (y : ℂ))) := ‹_›
        exact Filter.eventually_and.mpr ⟨hT.1.eventually (Metric.ball_mem_nhds _ ε_pos),
          Filter.eventually_and.mpr ⟨hT.2.1.eventually (Metric.ball_mem_nhds _ ε_pos),
            hT.2.2.eventually (Metric.ball_mem_nhds _ ε_pos)⟩⟩
      have hev :
          (∀ᶠ x : ℝ in 𝓝[Set.Ici a] y, Polynomial.eval (H x) (Polynomial.map (evalIntPolyComplex x) P) = 0) ∧
            ∀ᶠ x : ℝ in 𝓝[Set.Ici a] y, Polynomial.eval (g x : ℂ) (Polynomial.map (evalIntPolyComplex x) P) = 0 := ‹_›
      refine ⟨?_, ?_⟩
      · filter_upwards [h_cont, hev.1] with x hx₁ hx₂ using hε _ _ hx₁.1 hx₁.2.1 hx₂
      · filter_upwards [h_cont, hev.2] with x hx₁ hx₂ using hε _ _ hx₁.1 hx₁.2.2 hx₂
    rw [eventually_nhdsWithin_iff] at h_cont
    rw [Metric.eventually_nhds_iff] at h_cont
    obtain ⟨ε, ε_pos, hε⟩ := h_cont
    refine ⟨ε, ε_pos, fun z hz hz' ↦ ?_⟩
    have := hε hz' hz
    simp_all only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ici, Polynomial.derivative_map, ne_eq, dist_self,
      true_and, gt_iff_lt, A]
    obtain ⟨left, right⟩ := hy
    obtain ⟨left_1, right_1⟩ := hw₀
    obtain ⟨left_2, right_2⟩ := hφ
    obtain ⟨left_3, right_3⟩ := h_cont
    obtain ⟨left_4, right_4⟩ := this
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_2⟩ := right_2
    obtain ⟨left_7, right_3⟩ := right_3
    subst left_1
    simp_all only

  have h_rel_closed : IsClosed {y : ℝ | y ∈ Set.Ici a ∧ H y = g y} := by
    have h_cont : ContinuousOn (fun y : ℝ ↦ H y - g y) (Set.Ici a) := by
      apply ContinuousOn.sub
      · exact continuousOn_of_forall_continuousAt fun y hy ↦
          ContinuousAt.comp (hHc y hy) (Complex.continuous_ofReal.continuousAt)
      · exact Complex.continuous_ofReal.comp_continuousOn hgc
    have h_rel_closed : IsClosed {y : ℝ | y ∈ Set.Ici a ∧ (H y - g y) = 0} :=
      h_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    simpa only [sub_eq_zero] using h_rel_closed

  have h_eq : {y : ℝ | y ∈ Set.Ici a ∧ H y = g y} = Set.Ici a := by
    apply_rules [IsClopen.eq_univ]
    ext y
    refine ⟨fun hy ↦ hy.left, fun hy ↦ ⟨hy, ?_⟩⟩
    contrapose! h_rel_open
    obtain ⟨z, hz⟩ : ∃ z ∈ Set.Icc a y, z ∈ A ∧ ∀ w ∈ Set.Icc a y, w ∈ A → w ≤ z := by
      have h_compact : IsCompact {z ∈ Set.Icc a y | z ∈ A} := by
        have h_compact : IsCompact {z ∈ Set.Icc a y | z ∈ Set.Ici a ∧ H z = g z} :=
          CompactIccSpace.isCompact_Icc.inter_right h_rel_closed
        grind +splitIndPred
      obtain ⟨x, hx⟩ := h_compact.exists_isGreatest ⟨a, ⟨by linarith, by linarith⟩, by trivial⟩
      exact ⟨x, hx.1.1, hx.1.2, fun w hw hw' ↦ hx.2 ⟨hw, hw'⟩⟩
    use z
    simp at *
    refine ⟨⟨hz.2.1, hz.1.1⟩, fun ε ε_pos ↦ ?_⟩
    by_cases hz_eq_y : z = y
    · grind
    ·
      obtain ⟨z_1, hz_1⟩ : ∃ z_1 ∈ Set.Ioo z y, |z_1 - z| < ε := by
        by_cases hz_lt_y : z < y
        · by_cases hε : ε < y - z
          · exact ⟨z + ε / 2, ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exact ⟨(z + y) / 2, ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact False.elim <| hz_eq_y <| le_antisymm hz.1.2 <| not_lt.mp hz_lt_y
      grind +splitImp
  exact fun y hy ↦ h_eq.symm.subset hy |>.2

lemma real_branch_holo_continuation_tail
    (P : Polynomial (Polynomial ℤ)) (hP : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ) (B : ℝ)
    (hgc : ContinuousOn g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hsep : ∀ z : ℂ, B < ‖z‖ → (P.map (evalIntPolyComplex z)).Separable) :
    ∃ (T : ℝ) (H : ℂ → ℂ),
      (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) := by

  set U : Set ℂ := {z : ℂ | B < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconvex : Convex ℝ U := convex_halfSpace_re_gt B
  have hUsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable :=
    fun z hz ↦ hsep z <| lt_of_lt_of_le hz <| Complex.re_le_norm z
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H U ∧
      H ((max (max (2*(T₀:ℝ)) 2) (2*B+1)) / 2 : ℂ) = (g ((max (max (2*(T₀:ℝ)) 2) (2*B+1)) / 2 : ℝ) : ℂ) ∧
      (∀ z ∈ U, (P.map (evalIntPolyComplex z)).eval (H z) = 0) := by
    apply_rules [complex_branch_holomorphic_on_convex]
    · simp +zetaDelta at *
      linarith [le_max_left (max (2 * (T₀ : ℝ)) 2) (2 * B + 1),
        le_max_right (max (2 * (T₀ : ℝ)) 2) (2 * B + 1), le_max_left (2 * (T₀ : ℝ)) 2,
        le_max_right (2 * (T₀ : ℝ)) 2]
    · convert hroot (max (max (2 * T₀ : ℝ) 2) (2 * B + 1) / 2) _ using 1
      · convert evalIntPolyComplex_ofReal P (max (max (2 * T₀ : ℝ) 2) (2 * B + 1) / 2)
          (g (max (max (2 * T₀ : ℝ) 2) (2 * B + 1) / 2)) using 1
        norm_num [Complex.ext_iff]
        grind +qlia
      · linarith [le_max_left (max (2 * T₀ : ℝ) 2) (2 * B + 1),
          le_max_right (max (2 * T₀ : ℝ) 2) (2 * B + 1), le_max_left (2 * T₀ : ℝ) 2,
          le_max_right (2 * T₀ : ℝ) 2]
  refine ⟨max (max (2 * T₀) 2) (2 * B + 1), H, ?_, ?_, ?_, ?_⟩ <;> norm_num at *
  · intro x hx₁ hx₂ hx₃
    refine ⟨?_, ?_⟩
    · apply hH.1.mono
      intro z hz
      rw [Metric.mem_ball] at hz
      rw [dist_eq_norm] at hz
      norm_num [Complex.normSq, Complex.norm_def] at *
      show B < z.re
      rw [Real.sqrt_lt' (by linarith)] at hz
      nlinarith [sq_nonneg (z.re - x), sq_nonneg z.im]
    · apply hH.1.continuousOn.mono
      rw [closure_ball _ (by positivity)]
      intro z hz
      rw [Metric.mem_closedBall] at hz
      rw [dist_eq_norm] at hz
      norm_num [Complex.normSq, Complex.norm_def] at hz ⊢
      show B < z.re
      nlinarith [Real.sqrt_le_iff.mp hz]
  · apply branch_agrees_on_real_ray P ((max (max (2*(T₀:ℝ)) 2) (2*B+1)) / 2) g H
    · exact hgc.mono (Set.Ici_subset_Ici.mpr <| by
        cases max_cases (max (2 * (T₀ : ℝ)) 2) (2 * B + 1) <;> cases max_cases (2 * (T₀ : ℝ)) 2 <;> linarith)
    · intro y hy
      have hre : B < (y : ℂ).re := by
        norm_num
        cases max_cases (max (2 * (T₀ : ℝ)) 2) (2 * B + 1) <;> cases max_cases (2 * (T₀ : ℝ)) 2 <;>
          linarith
      exact (hH.1.differentiableAt (hUopen.mem_nhds hre)).continuousAt
    · intro y hy
      refine hroot y ?_
      cases max_cases (max (2 * (T₀ : ℝ)) 2) (2 * B + 1) <;> cases max_cases (2 * (T₀ : ℝ)) 2 <;> linarith
    · intro y hy
      refine hH.2.2 _ ?_
      show B < (y : ℂ).re
      norm_num
      linarith [le_max_left (max (2 * (T₀ : ℝ)) 2) (2 * B + 1),
        le_max_right (max (2 * (T₀ : ℝ)) 2) (2 * B + 1), le_max_left (2 * (T₀ : ℝ)) 2,
        le_max_right (2 * (T₀ : ℝ)) 2]
    · intro y hy
      specialize hsep y
      simp_all
      have := le_max_left (max (2 * (T₀ : ℝ)) 2) (2 * B + 1)
      have := le_max_right (max (2 * (T₀ : ℝ)) 2) (2 * B + 1)
      have := le_max_left (2 * (T₀ : ℝ)) 2
      have := le_max_right (2 * (T₀ : ℝ)) 2
      refine hsep ?_
      cases abs_cases y <;> linarith
    · simp_all

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/RamifiedSection.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

lemma branch_unique_on_connected
    (P : Polynomial (Polynomial ℤ)) (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (hsep : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).Separable)
    (g₁ g₂ : ℂ → ℂ) (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ U)
    (hr₁ : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).eval (g₁ z) = 0)
    (hr₂ : ∀ z ∈ U, (P.map (evalIntPolyComplex z)).eval (g₂ z) = 0)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hbase : g₁ z₀ = g₂ z₀) :
    ∀ z ∈ U, g₁ z = g₂ z := by

  set A : Set ℂ := {z ∈ U | g₁ z = g₂ z} with hA_def

  have hA_open : IsOpen A := by
    have hA_ball : ∀ z ∈ A, ∃ ε > 0, Metric.ball z ε ∩ U ⊆ A := by
      intro z hz
      have := DorgeBauer.complex_branch_at_simple_root_unique P z (g₁ z) ?_ ?_ <;> simp_all [Set.subset_def]
      · obtain ⟨φ, hφ₁, hφ₂, hφ₃, hφ₄⟩ := this
        have := hφ₂.continuousAt
        simp_all [Metric.eventually_nhds_iff]
        obtain ⟨ε, hε₁, hε₂⟩ := hφ₄
        obtain ⟨δ, hδ₁, hδ₂⟩ := Metric.continuousAt_iff.mp
          (show ContinuousAt (fun x : ℂ ↦ (x, g₁ x)) z from
            ContinuousAt.prodMk continuousAt_id (hg₁.continuousAt (hUopen.mem_nhds hz.1))) ε hε₁
        obtain ⟨δ', hδ'₁, hδ'₂⟩ := Metric.continuousAt_iff.mp
          (show ContinuousAt (fun x : ℂ ↦ (x, g₂ x)) z from
            ContinuousAt.prodMk continuousAt_id (hg₂.continuousAt (hUopen.mem_nhds hz.1))) ε hε₁
        use Min.min δ δ'
        simp_all [Prod.dist_eq]
        grind
      · have := hsep z hz.1
        have := Polynomial.Separable.aeval_derivative_ne_zero this (hr₂ z hz.1)
        simp_all
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hA_ball x hx with ⟨ε, εpos, hε⟩
    exact Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds _ εpos)
      (hUopen.mem_nhds hx.1)) hε

  have hA_compl_open : IsOpen (U \ A) := by
    have hinter_open : IsOpen (U ∩ {z ∈ U | g₁ z - g₂ z ≠ 0}) := by
      have hset_open : IsOpen {z ∈ U | g₁ z - g₂ z ≠ 0} := by
        have h_cont : ContinuousOn (fun z ↦ g₁ z - g₂ z) U := ContinuousOn.sub hg₁ hg₂
        exact isOpen_iff_mem_nhds.mpr fun x hx ↦
          Filter.inter_mem (hUopen.mem_nhds hx.1)
            (h_cont.continuousAt (hUopen.mem_nhds hx.1) |> fun h ↦ h.eventually_ne hx.2)
      exact hUopen.inter hset_open
    convert hinter_open using 1
    ext
    simp [sub_eq_zero]
    grind +splitImp
  contrapose! hUconn
  simp_all [IsPreconnected]
  refine ⟨A, hA_open, {a | a ∈ U ∧ ¬g₁ a = g₂ a}, hA_compl_open, ?_,
    ⟨z₀, hz₀, hz₀, hbase⟩,
    ⟨hUconn.choose, hUconn.choose_spec.1, hUconn.choose_spec.1, hUconn.choose_spec.2⟩, ?_⟩
  · intro x hx
    by_cases h : g₁ x = g₂ x <;> simp_all
  · rintro ⟨x, hx₁, hx₂⟩
    simp_all

lemma branch_unique_on_connected_comp
    (P : Polynomial (Polynomial ℤ)) (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (φ : ℂ → ℂ) (hφ : ContinuousOn φ U)
    (hsep : ∀ ζ ∈ U, (P.map (evalIntPolyComplex (φ ζ))).Separable)
    (g₁ g₂ : ℂ → ℂ) (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ U)
    (hr₁ : ∀ ζ ∈ U, (P.map (evalIntPolyComplex (φ ζ))).eval (g₁ ζ) = 0)
    (hr₂ : ∀ ζ ∈ U, (P.map (evalIntPolyComplex (φ ζ))).eval (g₂ ζ) = 0)
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) (hbase : g₁ z₀ = g₂ z₀) :
    ∀ ζ ∈ U, g₁ ζ = g₂ ζ := by
  contrapose! hUconn
  simp_all [IsPreconnected]
  refine ⟨{ ζ ∈ U | g₁ ζ = g₂ ζ }, ?_, { ζ ∈ U | g₁ ζ ≠ g₂ ζ }, ?_, ?_, ?_, ?_⟩ <;> norm_num [Set.Nonempty]
  · refine isOpen_iff_mem_nhds.mpr fun ζ hζ ↦ ?_
    have hsimple : (P.map (evalIntPolyComplex (φ ζ))).derivative.eval (g₁ ζ) ≠ 0 := by
      intro h
      specialize hsep ζ hζ.1
      simp_all [Polynomial.Separable]
      obtain ⟨a, b, H⟩ := hsep
      replace H := congr_arg (Polynomial.eval (g₂ ζ)) H
      simp_all [Polynomial.eval_map]
    obtain ⟨b, hb⟩ :=
      DorgeBauer.complex_branch_at_simple_root_unique P (φ ζ) (g₁ ζ) (hr₁ ζ hζ.1) hsimple
    have h_cont : Filter.Tendsto (fun ζ ↦ (φ ζ, g₁ ζ)) (nhds ζ) (nhds (φ ζ, g₁ ζ)) ∧
        Filter.Tendsto (fun ζ ↦ (φ ζ, g₂ ζ)) (nhds ζ) (nhds (φ ζ, g₁ ζ)) := by
      refine ⟨Filter.Tendsto.prodMk_nhds (hφ.continuousAt (hUopen.mem_nhds hζ.1))
          (hg₁.continuousAt (hUopen.mem_nhds hζ.1)), ?_⟩
      exact Filter.Tendsto.prodMk_nhds (hφ.continuousAt (hUopen.mem_nhds hζ.1))
        (hg₂.continuousAt (hUopen.mem_nhds hζ.1) |> fun h ↦ h.trans (by simp_all))
    filter_upwards [h_cont.1.eventually hb.2.2.2, h_cont.2.eventually hb.2.2.2,
      hUopen.mem_nhds hζ.1] with ζ hζ₁ hζ₂ hζ₃
    refine ⟨hζ₃, ?_⟩
    have := hζ₁ (hr₁ ζ hζ₃)
    have := hζ₂ (hr₂ ζ hζ₃)
    simp_all
  · have h_open : ∀ ζ ∈ U, g₁ ζ ≠ g₂ ζ → ∃ ε > 0, ∀ z ∈ Metric.ball ζ ε, z ∈ U → g₁ z ≠ g₂ z := by
      intro ζ hζ hneq
      have h_cont : ContinuousAt (fun z ↦ g₁ z - g₂ z) ζ :=
        ContinuousAt.sub (hg₁.continuousAt (hUopen.mem_nhds hζ)) (hg₂.continuousAt (hUopen.mem_nhds hζ))
      have h_neq : g₁ ζ - g₂ ζ ≠ 0 := sub_ne_zero_of_ne hneq
      have h_ball : ∃ ε > 0, ∀ z ∈ Metric.ball ζ ε, z ∈ U → g₁ z - g₂ z ≠ 0 :=
        Metric.mem_nhds_iff.mp (h_cont.eventually_ne h_neq) |> fun ⟨ε, ε_pos, hε⟩ ↦ ⟨ε, ε_pos, fun z hz hzU ↦ hε hz⟩
      obtain ⟨ε, hε_pos, hε⟩ := h_ball
      use ε, hε_pos
      intro z hz hzU
      exact sub_ne_zero.mp (hε z hz hzU)
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases h_open x hx.1 hx.2 with ⟨ε, ε_pos, hε⟩
    filter_upwards [Metric.ball_mem_nhds x ε_pos, hUopen.mem_nhds hx.1] with y hy₁ hy₂
      using ⟨hy₂, hε y hy₁ hy₂⟩
  · exact fun x hx ↦ if h : g₁ x = g₂ x then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩
  · exact ⟨z₀, hz₀, hbase⟩
  · grind +qlia

lemma root_comp_holomorphic
    (P : Polynomial (Polynomial ℤ)) (V : Set ℂ) (hVopen : IsOpen V)
    (φ F : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ V) (hF : ContinuousOn F V)
    (hroot : ∀ w ∈ V, (P.map (evalIntPolyComplex (φ w))).eval (F w) = 0)
    (hsep : ∀ w ∈ V, (P.map (evalIntPolyComplex (φ w))).Separable) :
    DifferentiableOn ℂ F V := by
  intro w hw
  obtain ⟨b, hb⟩ := DorgeBauer.complex_branch_at_simple_root_unique P (φ w) (F w) (hroot w hw)
    (Polynomial.Separable.aeval_derivative_ne_zero (hsep w hw) (hroot w hw))
  have h_eq : ∀ᶠ w' in nhdsWithin w V, F w' = b (φ w') := by
    have h_mem : ∀ᶠ w' in nhdsWithin w V,
        (φ w', F w') ∈ {p : ℂ × ℂ | Polynomial.eval p.2 (Polynomial.map (evalIntPolyComplex p.1) P) = 0} ∧
        (φ w', F w') ∈ {p : ℂ × ℂ | b p.1 = p.2} := by
      have h_tend : Filter.Tendsto (fun w' ↦ (φ w', F w')) (nhdsWithin w V) (nhds (φ w, F w)) :=
        Filter.Tendsto.prodMk_nhds (hφ.continuousOn.continuousWithinAt hw) (hF.continuousWithinAt hw)
      filter_upwards [h_tend.eventually hb.2.2.2, self_mem_nhdsWithin] with w' hw' hw''
        using ⟨hroot w' hw'', hw' (hroot w' hw'')⟩
    filter_upwards [h_mem] with w' hw' using hw'.2.symm
  refine DifferentiableWithinAt.congr_of_eventuallyEq ?_ h_eq ?_
  · exact DifferentiableAt.comp_differentiableWithinAt w (hb.2.1.differentiableAt (by norm_num))
      (hφ.differentiableAt (hVopen.mem_nhds hw) |> DifferentiableAt.differentiableWithinAt)
  · rw [hb.1]

lemma exists_exp_lift
    (Q : Polynomial (Polynomial ℤ)) (hQ_monic : Q.Monic) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (ζ₀ : ℂ) (hζ₀ : Real.log B < ζ₀.re) (w₀ : ℂ)
    (hw₀ : (Q.map (evalIntPolyComplex (Complex.exp ζ₀))).eval w₀ = 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g {ζ : ℂ | Real.log B < ζ.re} ∧ g ζ₀ = w₀ ∧
      (∀ ζ : ℂ, Real.log B < ζ.re →
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g ζ) = 0) := by

  obtain ⟨F, hF⟩ : ∃ F : {ζ : ℂ | Real.log B < ζ.re} → rootVariety Q,
    Continuous F ∧
    F ⟨ζ₀, hζ₀⟩ = ⟨(Complex.exp ζ₀, w₀), hw₀⟩ ∧
    ∀ ζ, (rootProj Q (F ζ)) = Complex.exp ζ := by
      have h_covering : IsCoveringMapOn (rootProj Q) {z : ℂ | B < ‖z‖} := by
        apply DorgeBauer.rootProj_isCoveringMapOn Q hQ_monic {z : ℂ | B < ‖z‖}
        · exact isOpen_lt continuous_const continuous_norm
        · exact hQsep
      have h_contractible : ContractibleSpace {ζ : ℂ | Real.log B < ζ.re} := by
        convert Convex.contractibleSpace (convex_halfSpace_re_gt (Real.log B)) using 1
        exact ⟨fun h ↦ fun _ ↦ h, fun h ↦ h ⟨ζ₀, hζ₀⟩⟩
      have h_simply_connected : SimplyConnectedSpace {ζ : ℂ | Real.log B < ζ.re} := inferInstance
      have h_locally_path_connected : LocallyPathConnectedSpace {ζ : ℂ | Real.log B < ζ.re} :=
        IsOpen.locallyPathConnectedSpace (isOpen_lt continuous_const Complex.continuous_re)
      have := h_covering.existsUnique_continuousMap_lifts
        (f := ⟨fun ζ : {ζ : ℂ | Real.log B < ζ.re} ↦ Complex.exp ζ, by continuity⟩)
        (a₀ := ⟨ζ₀, hζ₀⟩) (e₀ := ⟨(Complex.exp ζ₀, w₀), hw₀⟩) (hs := ?_) ?_ <;> norm_num at *
      · exact ⟨this.exists.choose, this.exists.choose.continuous, this.exists.choose_spec.1,
          fun a ha ↦ congr_fun this.exists.choose_spec.2 ⟨a, ha⟩⟩
      · rfl
      · intro a ha
        rw [Complex.norm_exp]
        exact Real.log_lt_iff_lt_exp (by positivity) |>.1 ha
  refine ⟨fun ζ ↦ if h : Real.log B < ζ.re then (F ⟨ζ, h⟩ : ℂ × ℂ).2 else w₀, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert continuous_snd.comp (continuous_subtype_val.comp hF.1) using 1
    grind
  · simp_all
  · intro ζ hζ
    have := hF.2.2 ⟨ζ, hζ⟩
    simp_all [rootProj]
    convert (F ⟨ζ, hζ⟩) |>.2 using 1
    rw [← hF.2.2 ζ hζ]
    rfl

lemma exists_periodic_exp_lift
    (Q : Polynomial (Polynomial ℤ)) (hQ_monic : Q.Monic) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (ζ₀ : ℂ) (hζ₀ : Real.log B < ζ₀.re) (w₀ : ℂ)
    (hw₀ : (Q.map (evalIntPolyComplex (Complex.exp ζ₀))).eval w₀ = 0) :
    ∃ (e : ℕ) (g : ℂ → ℂ), 1 ≤ e ∧
      ContinuousOn g {ζ : ℂ | Real.log B < ζ.re} ∧ g ζ₀ = w₀ ∧
      (∀ ζ : ℂ, Real.log B < ζ.re →
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g ζ) = 0) ∧
      (∀ ζ : ℂ, Real.log B < ζ.re →
        g (ζ + 2 * Real.pi * Complex.I * (e : ℂ)) = g ζ) := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := DorgeBauer.exists_exp_lift Q hQ_monic B hB hQsep ζ₀ hζ₀ w₀ hw₀

  obtain ⟨m, n, hmn, h_eq⟩ :
      ∃ m n : ℕ, m < n ∧ g (ζ₀ + 2 * Real.pi * Complex.I * m) = g (ζ₀ + 2 * Real.pi * Complex.I * n) := by
    have h_finite : Set.Finite (Set.range (fun n : ℕ ↦ g (ζ₀ + 2 * Real.pi * Complex.I * n))) := by
      refine Set.Finite.subset (Polynomial.map (evalIntPolyComplex (Complex.exp ζ₀)) Q
        |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet) ?_
      rintro _ ⟨n, rfl⟩
      specialize hg₃ (ζ₀ + 2 * Real.pi * Complex.I * n)
      simp_all [Complex.exp_add, mul_assoc, mul_left_comm]
      have hexp1 : Complex.exp (Complex.I * (Real.pi * (2 * n))) = 1 := by
        rw [Complex.exp_eq_one_iff]
        use n
        push_cast
        ring
      simp_all
      exact Polynomial.Monic.ne_zero (hQ_monic.map _)
    contrapose! h_finite
    exact Set.infinite_range_of_injective fun m n hmn ↦ le_antisymm
      (le_of_not_gt fun hmn' ↦ h_finite _ _ hmn' hmn.symm)
      (le_of_not_gt fun hmn' ↦ h_finite _ _ hmn' hmn)
  refine ⟨n - m, g, Nat.sub_pos_of_lt hmn, hg₁, hg₂, hg₃, ?_⟩
  · intro ζ hζ
    have hUopen : IsOpen {ζ : ℂ | Real.log B < ζ.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hsep' : ∀ ζ ∈ {ζ : ℂ | Real.log B < ζ.re},
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).Separable := by
      intro ζ hζ
      apply hQsep
      simp_all [Complex.norm_exp]
      rwa [Real.log_lt_iff_lt_exp (by positivity)] at hζ
    have hr₁' : ∀ ζ ∈ {ζ : ℂ | Real.log B < ζ.re},
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g (ζ + 2 * Real.pi * Complex.I * m)) = 0 := by
      simp_all [mul_comm (2 * Real.pi * Complex.I)]
      intro ζ hζ
      convert hg₃ (ζ + m * (2 * Real.pi * Complex.I)) (by simpa using hζ) using 1
      norm_num [Complex.exp_add, Complex.exp_nat_mul]
    have hr₂' : ∀ ζ ∈ {ζ : ℂ | Real.log B < ζ.re},
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g (ζ + 2 * Real.pi * Complex.I * n)) = 0 := by
      intro ζ hζ
      have h := hg₃ (ζ + 2 * Real.pi * Complex.I * n) (by simpa using hζ)
      have hexp : Complex.exp (ζ + 2 * Real.pi * Complex.I * n) = Complex.exp ζ := by
        rw [Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (n : ℂ),
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      rw [hexp] at h
      exact h
    have := branch_unique_on_connected_comp Q {ζ : ℂ | Real.log B < ζ.re} hUopen
      (convex_halfSpace_re_gt _).isPreconnected (fun ζ ↦ Complex.exp ζ)
      Complex.continuous_exp.continuousOn hsep'
      (fun ζ ↦ g (ζ + 2 * Real.pi * Complex.I * m))
      (fun ζ ↦ g (ζ + 2 * Real.pi * Complex.I * n))
      (hg₁.comp (continuousOn_id.add continuousOn_const) fun x hx ↦ by simpa using hx)
      (hg₁.comp (continuousOn_id.add continuousOn_const) fun x hx ↦ by simpa using hx)
      hr₁' hr₂' ζ₀ hζ₀ h_eq
    convert this (ζ - 2 * Real.pi * Complex.I * m)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hζ) |> Eq.symm using 1 <;>
      push_cast [Nat.cast_sub hmn.le] <;> ring_nf

lemma periodic_log_comp_continuous
    (g : ℂ → ℂ) (B : ℝ) (_hB : 1 ≤ B) (e : ℕ) (he : 1 ≤ e)
    (hgc : ContinuousOn g {ζ : ℂ | Real.log B < ζ.re})
    (hper : ∀ ζ : ℂ, Real.log B < ζ.re →
        g (ζ + 2 * Real.pi * Complex.I * (e : ℂ)) = g ζ) :
    ContinuousOn (fun w : ℂ ↦ g (-(e : ℂ) * Complex.log w))
      {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-(Real.log B) / e)} := by

  have h_eq : ∀ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e) →
      g (-(e : ℂ) * (Complex.log (-w) + Real.pi * Complex.I)) = g (-(e : ℂ) * Complex.log w) := by
    intros w hw
    obtain ⟨k, hk⟩ :
        ∃ k : ℤ, Complex.log (-w) + Real.pi * Complex.I - Complex.log w = k * (2 * Real.pi * Complex.I) := by
      have h_exp : Complex.exp (Complex.log (-w) + Real.pi * Complex.I - Complex.log w) = 1 := by
        have hw0 : w ≠ 0 := by simp_all
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log, Complex.exp_log] <;> norm_num [hw0]
      rw [Complex.exp_eq_one_iff] at h_exp
      obtain ⟨k, hk⟩ := h_exp
      refine ⟨k, ?_⟩
      linear_combination hk
    have h_int_periodic : ∀ j : ℤ, ∀ ζ : ℂ, Real.log B < ζ.re →
        g (ζ + (j : ℂ) * (2 * Real.pi * Complex.I * e)) = g ζ := by
      intro j ζ hζ
      induction j using Int.induction_on <;> simp_all [← add_assoc, add_mul]
      have := hper (ζ + (-↑‹ℕ› - 1) * (2 * Real.pi * Complex.I * e)) ?_ <;> ring_nf at * <;> simp_all
    convert h_int_periodic (-k) (-e * Complex.log w) _ using 1 <;> norm_num [mul_assoc, mul_comm, mul_left_comm]
    · grind
    · rw [Complex.log_re]
      have := Real.log_lt_log hw.1 hw.2
      norm_num at *
      nlinarith [show (e : ℝ) ≥ 1 by norm_cast,
        mul_div_cancel₀ (-Real.log B) (by positivity : (e : ℝ) ≠ 0)]
  intro w hw
  by_cases hw' : w.im = 0 ∧ w.re ≤ 0
  · have h_cont : ContinuousWithinAt (fun w ↦ g (-(e : ℂ) * (Complex.log (-w) + Real.pi * Complex.I)))
        {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e)} w := by
      apply ContinuousAt.continuousWithinAt
      refine hgc.continuousAt ?_ |> ContinuousAt.comp <| ContinuousAt.mul continuousAt_const <|
        ContinuousAt.add (Complex.differentiableAt_log ?_ |> DifferentiableAt.continuousAt |>
          ContinuousAt.comp <| ContinuousAt.neg continuousAt_id) continuousAt_const
      · refine IsOpen.mem_nhds ?_ ?_ <;> norm_num [Complex.log_re, Complex.log_im] at *
        · exact isOpen_lt continuous_const Complex.continuous_re
        · have := Real.log_lt_log (norm_pos_iff.mpr hw.1) hw.2
          simp_all [div_eq_mul_inv]
          nlinarith [show (e : ℝ) ≥ 1 by norm_cast, mul_inv_cancel_left₀ (by positivity : (e : ℝ) ≠ 0) (Real.log B)]
      · simp_all [Complex.slitPlane]
        refine lt_of_le_of_ne hw'.2 ?_
        rintro h
        apply hw.1
        simp [Complex.ext_iff, h, hw'.1]
    exact h_cont.congr (fun x hx ↦ h_eq x hx ▸ rfl) (h_eq w hw ▸ rfl)
  · apply ContinuousAt.continuousWithinAt
    refine hgc.continuousAt ?_ |> ContinuousAt.comp <| ContinuousAt.mul continuousAt_const <|
      Complex.differentiableAt_log ?_ |> DifferentiableAt.continuousAt
    · apply IsOpen.mem_nhds
      · exact isOpen_lt continuous_const Complex.continuous_re
      · simp_all [Complex.log_re]
        have := Real.log_lt_log (norm_pos_iff.mpr hw.1) hw.2
        rw [Real.log_exp] at this
        nlinarith [show (e : ℝ) ≥ 1 by norm_cast,
          mul_div_cancel₀ (-Real.log B) (by positivity : (e : ℝ) ≠ 0)]
    · refine Classical.or_iff_not_imp_left.2 fun h ↦ ?_
      contrapose! hw'
      simp_all

lemma cpow_neg_e_log (e : ℕ) (he : 1 ≤ e) (z : ℂ) (hz : 0 < z.re) :
    -(e : ℂ) * Complex.log (z⁻¹ ^ ((e : ℂ)⁻¹)) = Complex.log z := by
  have h_arg : Complex.arg (z⁻¹) = -Complex.arg z := by
    convert Complex.arg_inv z using 1
    ring_nf
    have harg2 : z.arg < Real.pi / 2 := by
      rw [Complex.arg_lt_pi_div_two_iff]
      simp_all
    rw [if_neg (by linarith [Real.pi_pos, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, harg2])]
  rw [Complex.cpow_def_of_ne_zero] <;> norm_num [h_arg, Complex.exp_ne_zero]
  · rw [Complex.log_exp] <;> norm_num [Complex.log, h_arg]
    · ring_nf
      simp [mul_assoc, mul_comm, ne_of_gt (zero_lt_one.trans_le he)]
    · rw [mul_inv_lt_iff₀ (by positivity)]
      rw [Complex.arg]
      split_ifs <;> nlinarith [Real.pi_pos, show (e : ℝ) ≥ 1 by norm_cast,
        Real.arcsin_le_pi_div_two (z.im / ‖z‖), Real.neg_pi_div_two_le_arcsin (z.im / ‖z‖)]
    · nlinarith [Real.pi_pos, show (e : ℝ) ⁻¹ ≥ 0 by positivity,
        show (e : ℝ) ⁻¹ ≤ 1 from inv_le_one_of_one_le₀ <| mod_cast he,
        Complex.neg_pi_lt_arg z, Complex.arg_le_pi z]
  · apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [Complex.zero_re, lt_self_iff_false]

lemma branch_match_real_ray
    (Q : Polynomial (Polynomial ℤ)) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (T₁ : ℝ) (hT1B : 2 * B < T₁) (H : ℂ → ℂ)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (Q.map (evalIntPolyComplex z)).eval (H z) = 0)
    (g : ℂ → ℂ) (hgc : ContinuousOn g {ζ : ℂ | Real.log B < ζ.re})
    (hgroot : ∀ ζ : ℂ, Real.log B < ζ.re →
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g ζ) = 0)
    (hbase : g (Complex.log (T₁ : ℂ)) = H (T₁ : ℂ)) :
    ∀ x : ℝ, T₁ ≤ x → H (x : ℂ) = g (Complex.log (x : ℂ)) := by

  set A := {x : ℝ | T₁ ≤ x ∧ H (x : ℂ) = g (Complex.log (x : ℂ))}

  have hA_open : ∀ x ∈ A, ∃ ε > 0, ∀ y : ℝ, T₁ ≤ y → |y - x| < ε → y ∈ A := by
    intro x hx
    obtain ⟨hxT₁, hxH⟩ := hx
    have h_simple_root : (Q.map (evalIntPolyComplex (x : ℂ))).derivative.eval (H (x : ℂ)) ≠ 0 := by
      have := hQsep (x : ℂ) ?_ <;> simp_all [Polynomial.Separable]
      · obtain ⟨a, b, h⟩ := this
        replace h := congr_arg (Polynomial.eval (g (Complex.log x))) h
        simp_all [Polynomial.eval_map]
        intro H
        simp_all [Polynomial.eval₂_eq_sum_range]
        specialize hgroot (Complex.log x)
        have hxne : (x : ℂ) ≠ 0 := by
          norm_cast
          linarith
        simp_all [Complex.exp_log hxne]
        simp_all [Complex.log_re, Real.log_lt_log (by linarith : 0 < B) (by linarith : B < x)]
      · cases abs_cases x <;> linarith
    obtain ⟨φ, hφ₁, hφ₂, hφ₃, hφ₄⟩ :=
      DorgeBauer.complex_branch_at_simple_root_unique Q (x : ℂ) (H (x : ℂ)) (hHroot x hxT₁ x (by
      norm_num [show x > 0 by linarith])) h_simple_root
    have hlogc : ContinuousAt Complex.log (x : ℂ) :=
      (Complex.differentiableAt_log (Complex.ofReal_mem_slitPlane.2 (by linarith))).continuousAt

    obtain ⟨ε, hε_pos, hε⟩ :
        ∃ ε > 0, ∀ y : ℂ, ‖y - (x : ℂ)‖ < ε → H y = φ y ∧ g (Complex.log y) = φ y := by
      have hH_eq_phi : ∀ᶠ y in nhds (x : ℂ), H y = φ y := by
        have hH_mem : ∀ᶠ y in nhds (x : ℂ),
            (y, H y) ∈ {p : ℂ × ℂ | Polynomial.eval p.2 (Polynomial.map (evalIntPolyComplex p.1) Q) = 0} := by
          filter_upwards [Metric.ball_mem_nhds _ (show 0 < x / 2 by linarith)] with y hy using hHroot x hxT₁ y hy
        have htend : Filter.Tendsto (fun y : ℂ ↦ (y, H y)) (nhds (x : ℂ)) (nhds (x, H x)) := by
          refine Filter.Tendsto.prodMk_nhds Filter.tendsto_id ?_
          have hca : ContinuousAt H (x : ℂ) :=
            (hcont x hxT₁).continuousOn.continuousAt
              (Filter.mem_of_superset (Metric.ball_mem_nhds (x : ℂ) <| half_pos <| by linarith)
                fun y hy ↦ subset_closure hy)
          exact hca.tendsto
        filter_upwards [hH_mem, hφ₄.filter_mono htend] with y hy₁ hy₂
        simp_all
      have hg_log_eq_phi : ∀ᶠ y in nhds (x : ℂ), g (Complex.log y) = φ y := by
        have hroot_ev : ∀ᶠ y in nhds (x : ℂ), (Q.map (evalIntPolyComplex y)).eval (g (Complex.log y)) = 0 := by
          have h_log_tend :
              Filter.Tendsto (fun y : ℂ ↦ Complex.log y) (nhds (x : ℂ)) (nhds (Complex.log (x : ℂ))) := by
            exact hlogc.tendsto
          have h_log_cont : Filter.Tendsto (fun y : ℂ ↦ (Complex.log y).re) (nhds (x : ℂ)) (nhds (Real.log x)) := by
            convert Complex.continuous_re.continuousAt.tendsto.comp h_log_tend using 2
            all_goals first | rfl | exact (Complex.log_ofReal_re x).symm
          have hlog_re : ∀ᶠ y in nhds (x : ℂ), Real.log B < (Complex.log y).re :=
            h_log_cont.eventually (lt_mem_nhds <| Real.log_lt_log (by linarith) <| by linarith)
          have hxne : (x : ℂ) ≠ 0 := by
            norm_cast
            linarith
          filter_upwards [hlog_re, isOpen_ne.mem_nhds hxne] with y hy₁ hy₂
          convert hgroot (Complex.log y) hy₁ using 1
          rw [Complex.exp_log hy₂]
        have htend : Filter.Tendsto (fun y : ℂ ↦ (y, g (Complex.log y))) (nhds (x : ℂ)) (nhds (x, H x)) := by
          apply Filter.Tendsto.prodMk_nhds
          · exact Filter.tendsto_id
          · have hcont_glog : ContinuousAt (fun y ↦ g (Complex.log y)) (x : ℂ) := by
              refine ContinuousAt.comp (g := g) (f := Complex.log) (x := (x : ℂ)) ?_ hlogc
              refine hgc.continuousAt ?_
              apply IsOpen.mem_nhds
              · exact isOpen_lt continuous_const Complex.continuous_re
              · norm_num [Complex.log_re]
                exact Real.log_lt_log (by linarith) (by linarith)
            apply hcont_glog.tendsto.trans
            simp_all
        filter_upwards [hroot_ev, hφ₄.filter_mono htend] with y hy₁ hy₂
        simp_all
      exact Metric.mem_nhds_iff.mp (hH_eq_phi.and hg_log_eq_phi) |> fun ⟨ε, hε₁, hε₂⟩ ↦ ⟨ε, hε₁, fun y hy ↦ hε₂ (Metric.mem_ball.2 (by rwa [dist_eq_norm]))⟩
    use ε, hε_pos
    intro y hy₁ hy₂
    specialize hε y
    simp_all [Complex.norm_def, Complex.normSq]
    refine ⟨hy₁, ?_⟩
    have hε' := hε (by rwa [Real.sqrt_mul_self_eq_abs])
    simp [hε']

  have hA_closed : ∀ x : ℝ, T₁ ≤ x → (∀ ε > 0, ∃ y : ℝ, T₁ ≤ y ∧ |y - x| < ε ∧ y ∈ A) → x ∈ A := by
    intros x hx hseq
    have h_cont : ContinuousOn (fun y : ℝ ↦ H (y : ℂ) - g (Complex.log (y : ℂ))) (Set.Ici T₁) := by
      apply ContinuousOn.sub
      · intro y hy
        specialize hcont y hy
        have := hcont.continuousOn
        apply ContinuousAt.continuousWithinAt
        refine this.continuousAt ?_ |> ContinuousAt.comp <| Complex.continuous_ofReal.continuousAt
        rw [closure_ball] <;> norm_num [show y ≠ 0 by linarith [Set.mem_Ici.mp hy]]
        exact Metric.closedBall_mem_nhds _ (half_pos (by linarith [Set.mem_Ici.mp hy]))
      · apply hgc.comp
        · apply ContinuousOn.clog
          · exact Complex.continuous_ofReal.continuousOn
          · intro x hx
            refine Or.inl ?_
            norm_num
            linarith [Set.mem_Ici.mp hx]
        · intro y hy
          simp [Complex.log_re]
          exact Real.log_lt_log (by linarith) (by linarith [Set.mem_Ici.mp hy])
    have h_seq : ∃ seq : ℕ → ℝ, (∀ n, T₁ ≤ seq n ∧ seq n ∈ A) ∧ Filter.Tendsto seq Filter.atTop (nhds x) :=
      ⟨fun n ↦ Classical.choose (hseq (1 / (n + 1)) (by positivity)),
        fun n ↦ ⟨Classical.choose_spec (hseq (1 / (n + 1)) (by positivity)) |>.1,
          Classical.choose_spec (hseq (1 / (n + 1)) (by positivity)) |>.2.2⟩,
        tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ Classical.choose_spec (hseq (1 / (n + 1)) (by positivity)) |>.2.1.le) <|
          tendsto_one_div_add_atTop_nhds_zero_nat⟩
    obtain ⟨seq, hseq₁, hseq₂⟩ := h_seq
    have h_seq_zero : Filter.Tendsto (fun n ↦ H (seq n : ℂ) - g (Complex.log (seq n : ℂ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n ↦ by rw [hseq₁ n |>.2.2, sub_self]
    have := h_cont.continuousWithinAt (show x ∈ Set.Ici T₁ from hx)
    refine ⟨hx, ?_⟩
    simpa [sub_eq_zero] using
      tendsto_nhds_unique (this.tendsto.comp (show Filter.Tendsto seq Filter.atTop
        (nhdsWithin x (Set.Ici T₁)) from tendsto_nhdsWithin_iff.mpr
          ⟨hseq₂, Filter.Eventually.of_forall fun n ↦ hseq₁ n |>.1⟩)) h_seq_zero

  have hA_eq : A = Set.Ici T₁ := by
    apply Set.eq_of_subset_of_subset
    · exact fun x hx ↦ hx.1
    · intro x hx
      contrapose! hA_closed
      use sInf { y : ℝ | T₁ ≤ y ∧ y ∉ A }
      refine ⟨le_csInf ⟨x, hx, hA_closed⟩ fun y hy ↦ hy.1, ?_, ?_⟩
      · intro ε ε_pos
        by_cases h_inf : sInf { y : ℝ | T₁ ≤ y ∧ y ∉ A } = T₁
        · exact ⟨T₁, le_rfl, by simpa [h_inf] using ε_pos, ⟨le_rfl, by simp [hbase]⟩⟩
        · obtain ⟨y, hy₁, hy₂⟩ :
              ∃ y ∈ Set.Ioo T₁ (sInf {y : ℝ | T₁ ≤ y ∧ y ∉ A}), |y - sInf {y : ℝ | T₁ ≤ y ∧ y ∉ A}| < ε := by
            have h_inf_gt_T1 : T₁ < sInf { y : ℝ | T₁ ≤ y ∧ y ∉ A } :=
              lt_of_le_of_ne (le_csInf ⟨x, hx, hA_closed⟩ fun y hy ↦ hy.1) (Ne.symm h_inf)
            by_cases h_inf_gt_T1 : sInf { y : ℝ | T₁ ≤ y ∧ y ∉ A } - T₁ < ε
            · exact ⟨(T₁ + sInf {y : ℝ | T₁ ≤ y ∧ y ∉ A}) / 2, ⟨by linarith, by linarith⟩,
                abs_lt.mpr ⟨by linarith, by linarith⟩⟩
            · exact ⟨sInf {y : ℝ | T₁ ≤ y ∧ y ∉ A} - ε / 2, ⟨by linarith, by linarith⟩,
                abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          exact ⟨y, hy₁.1.le, hy₂,
            Classical.not_not.1 fun hy₃ ↦ hy₁.2.not_ge <| csInf_le ⟨T₁, fun x hx ↦ hx.1⟩ ⟨hy₁.1.le, hy₃⟩⟩
      · intro h
        obtain ⟨ε, ε_pos, hε⟩ := hA_open _ h
        obtain ⟨y, hy₁, hy₂⟩ := exists_lt_of_csInf_lt
          (show {y : ℝ | T₁ ≤ y ∧ y ∉ A}.Nonempty from ⟨x, hx, hA_closed⟩) (lt_add_of_pos_right _ ε_pos)
        have hle : sInf {y : ℝ | T₁ ≤ y ∧ y ∉ A} ≤ y := csInf_le ⟨T₁, fun z hz ↦ hz.1⟩ hy₁
        exact hy₁.2 <| hε y hy₁.1 <| abs_lt.mpr ⟨by linarith [hle], by linarith [hle]⟩
  exact fun x hx ↦ hA_eq.symm.subset hx |>.2

lemma branch_match_tail
    (Q : Polynomial (Polynomial ℤ)) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (T₁ : ℝ) (hT1B : 2 * B < T₁) (H : ℂ → ℂ)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (Q.map (evalIntPolyComplex z)).eval (H z) = 0)
    (g : ℂ → ℂ) (hgc : ContinuousOn g {ζ : ℂ | Real.log B < ζ.re})
    (hgroot : ∀ ζ : ℂ, Real.log B < ζ.re →
        (Q.map (evalIntPolyComplex (Complex.exp ζ))).eval (g ζ) = 0)
    (hbase : g (Complex.log (T₁ : ℂ)) = H (T₁ : ℂ)) :
    ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
      H z = g (Complex.log z) := by
  intro x hx z hz
  have h_cont : ContinuousOn (fun z ↦ g (Complex.log z)) (Metric.closedBall (x : ℂ) (x / 2)) := by
    refine hgc.comp (ContinuousOn.clog ?_ ?_) ?_
    · exact continuousOn_id
    · norm_num [Complex.slitPlane]
      intro w hw
      contrapose! hw
      simp_all [Complex.dist_eq, Complex.normSq, Complex.norm_def]
      rw [Real.sqrt_mul_self_eq_abs, abs_of_nonpos] <;> linarith
    · intro z hz
      simp_all [Complex.log_re]
      gcongr
      have := norm_sub_le (z : ℂ) (z - x)
      norm_num at *
      linarith [abs_of_nonneg (by linarith : 0 ≤ x), dist_eq_norm z x]
  have h_eq : ∀ z' ∈ Metric.ball (x : ℂ) (x / 2), H z' = g (Complex.log z') := by
    apply DorgeBauer.branch_unique_on_connected
    · exact Metric.isOpen_ball
    · exact Metric.isPreconnected_ball
    any_goals exact Q
    any_goals exact hcont x hx |>.differentiableOn.continuousOn
    any_goals exact Metric.mem_ball_self (by linarith)
    · intro z hz
      apply hQsep
      have := norm_sub_le (z : ℂ) (z - x)
      norm_num at *
      linarith [abs_of_nonneg (by linarith : 0 ≤ x), dist_eq_norm z x]
    · exact h_cont.mono (Metric.ball_subset_closedBall)
    · exact hHroot x hx
    · intro z hz
      have hz_log : Complex.exp (Complex.log z) = z := by
        rw [Complex.exp_log]
        intro h
        norm_num [h] at hz
        linarith [abs_lt.mp (show |x| < x / 2 by simpa [abs_of_nonneg (by linarith : 0 ≤ x)] using hz)]
      have hz_log_re : Real.log B < (Complex.log z).re := by
        rw [Complex.log_re]
        gcongr
        have := norm_sub_le (z : ℂ) (z - x)
        norm_num at *
        rw [abs_of_nonneg] at this <;> linarith [dist_eq_norm z x]
      simpa only [hz_log] using hgroot (Complex.log z) hz_log_re
    · have := branch_match_real_ray Q B hB hQsep T₁ hT1B H hcont hHroot g hgc hgroot hbase x hx
      trivial
  have h_eq_closure : ∀ z' ∈ Metric.closedBall (x : ℂ) (x / 2), H z' = g (Complex.log z') := by
    intro z' hz'
    have hz'cl : z' ∈ closure (Metric.ball (x : ℂ) (x / 2)) := by
      rw [closure_ball (x : ℂ) (by linarith)]
      exact hz'
    obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp hz'cl
    have h_eq_seq : Filter.Tendsto (fun n ↦ H (seq n)) Filter.atTop (nhds (H z')) := by
      have := hcont x hx
      have := this.continuousOn
      exact this.continuousWithinAt hz'cl |> fun h ↦ h.tendsto.comp <|
        Filter.tendsto_inf.mpr ⟨hseq.2, Filter.tendsto_principal.mpr <|
          Filter.Eventually.of_forall fun n ↦ subset_closure <| hseq.1 n⟩
    refine tendsto_nhds_unique h_eq_seq ?_
    simpa only [h_eq _ (hseq.1 _), Function.comp_def] using
      h_cont.continuousWithinAt (show z' ∈ Metric.closedBall (x : ℂ) (x / 2) from hz') |>
        fun h ↦ h.tendsto.comp <| Filter.tendsto_inf.mpr ⟨hseq.2,
          Filter.tendsto_principal.mpr <| Filter.Eventually.of_forall fun n ↦
            by simpa using hseq.1 n |> Metric.mem_ball.mp |> fun h ↦ by simpa using h.le⟩
  exact h_eq_closure z <| Metric.sphere_subset_closedBall hz

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/PuiseuxTail/RamifiedSection.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

lemma separable_ramified_root_section
    (Q : Polynomial (Polynomial ℤ)) (hQ_monic : Q.Monic) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1B : 2 * B < T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (Q.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (e : ℕ) (ρ : ℝ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧ B < Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
          (Q.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by

  obtain ⟨e, g, he, hg⟩ := DorgeBauer.exists_periodic_exp_lift Q hQ_monic B hB hQsep (Complex.log (T₁ : ℂ)) (by
    rw [Complex.log_re]
    norm_num
    exact Real.log_lt_log (by linarith) (by linarith)) (H (T₁ : ℂ)) (by
    convert hHroot T₁ le_rfl (T₁ : ℂ) _ using 1 <;> norm_num [Complex.exp_log, show T₁ ≠ 0 by linarith]
    linarith)
  refine ⟨e, Real.exp (- (Real.log B) / e), fun w ↦ g (- (e : ℂ) * Complex.log w), T₁, he, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · linarith
  · linarith
  ·
    have hφ : DifferentiableOn ℂ (fun w ↦ (w⁻¹) ^ e)
        {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-(Real.log B) / e)} :=
      DifferentiableOn.pow (differentiableOn_id.inv fun w hw ↦ by
        simp_all only [Metric.mem_ball, norm_pos_iff, ne_eq, Set.mem_setOf_eq, id_eq,
          not_false_eq_true]) _
    have hF : ContinuousOn (fun w ↦ g (-(e : ℂ) * Complex.log w))
        {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-(Real.log B) / e)} :=
      DorgeBauer.periodic_log_comp_continuous g B hB e he hg.1 hg.2.2.2
    have hroot : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < Real.exp (-(Real.log B) / e) →
        (Q.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (g (-(e : ℂ) * Complex.log w)) = 0 := by
      intros w hw_pos hw_lt
      have h_exp : Complex.exp (-(e : ℂ) * Complex.log w) = (w⁻¹) ^ e := by
        have := Complex.exp_int_mul (-Complex.log w) e
        simp_all [Complex.exp_neg, Complex.exp_log]
      rw [← h_exp, hg.2.2.1]
      have := Real.log_lt_log hw_pos hw_lt
      norm_num [Complex.log_re] at *
      rw [lt_div_iff₀] at this <;> first | positivity | linarith
    have hopen : IsOpen { w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e) } :=
      isOpen_Ioi.preimage continuous_norm |> IsOpen.inter <| isOpen_Iio.preimage continuous_norm
    have := DorgeBauer.root_comp_holomorphic Q
      { w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e) } hopen
      (fun w ↦ w⁻¹ ^ e) (fun w ↦ g (-↑e * Complex.log w)) hφ hF
      (fun w hw ↦ hroot w hw.1 hw.2) (fun w hw ↦ ?_)
    · exact this.analyticOnNhd hopen
    · convert hQsep (w⁻¹ ^ e) _ using 1
      simp_all
      rw [lt_inv_comm₀] <;> try positivity
      · refine lt_of_lt_of_le (pow_lt_pow_left₀ hw.2 (norm_nonneg _) (by positivity)) ?_
        rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ (by positivity), Real.exp_neg,
          Real.exp_log (by positivity)]
      · exact pow_pos (norm_pos_iff.mpr hw.1) _
  · constructor
    · intro w hw₁ hw₂
      convert hg.2.2.1 (- (e : ℂ) * Complex.log w) _ using 1 <;>
        norm_num [Complex.exp_neg, Complex.exp_log, hw₁.ne']
      · ring_nf
        rw [Complex.exp_nat_mul, Complex.exp_log (by
            simp_all only [Metric.mem_ball, norm_pos_iff, ne_eq, not_false_eq_true])]
        ring_nf
      · rw [Complex.log_re]
        have := Real.log_lt_log hw₁ hw₂
        norm_num at *
        nlinarith [show (e : ℝ) ≥ 1 by norm_cast, mul_div_cancel₀ (-Real.log B) (by positivity : (e : ℝ) ≠ 0)]
    · intro x hx z hz
      have h_eq : H z = g (Complex.log z) := by
        apply DorgeBauer.branch_match_tail Q B hB hQsep T₁ hT1B H hcont hHroot g hg.1 hg.2.2.1 hg.2.1 x hx z hz
      have h_eq' : -(e : ℂ) * Complex.log (z⁻¹ ^ ((e : ℂ)⁻¹)) = Complex.log z := by
        apply DorgeBauer.cpow_neg_e_log e he z
        norm_num [Complex.normSq, Complex.norm_def] at *
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] at hz <;> nlinarith [sq_nonneg (z.re - x), sq_nonneg z.im]
      rw [h_eq, ← h_eq']

lemma ramified_root_section
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (_hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (_hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (_hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (_hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (e : ℕ) (ρ : ℝ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧
      (2 * (T₀ : ℝ)) ≤ Tr ∧ (2 : ℝ) ≤ Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
          (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by

  have hP_deg : 1 ≤ P.natDegree := by
    by_contra h
    push_neg at h
    interval_cases hd : P.natDegree
    have hP1 : P = 1 := by
      have hlc : P.coeff 0 = 1 := by
        have hm := hP_monic
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, hd] at hm
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [hC, hlc, map_one]
    have hev := hroot (T₀ : ℝ) le_rfl
    rw [hP1] at hev
    simp at hev

  obtain ⟨Q, B, hQmon, hQdvd, hB, hQsep, hiff⟩ :=
    ComplexSeparableReduction.exists_complex_separable_reduction P hP_monic hP_deg

  set T₁' : ℝ := max T₁ (2 * B + 1) with hT1'def
  have hT1'a : T₁ ≤ T₁' := le_max_left _ _
  have hT1'B : 2 * B < T₁' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcont' : ∀ x : ℝ, T₁' ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)) :=
    fun x hx ↦ hcont x (le_trans hT1'a hx)
  have hHrootQ : ∀ x : ℝ, T₁' ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
      (Q.map (evalIntPolyComplex z)).eval (H z) = 0 :=
    fun x hx z hz ↦ (hiff z (H z)).mpr (hHroot x (le_trans hT1'a hx) z hz)

  obtain ⟨e, ρ, F, Tr, he, hρ, hBTr, hT1Tr, hFan, hFrootQ, hrel⟩ :=
    separable_ramified_root_section Q hQmon B hB hQsep T₁' H hT1'B hcont' hHrootQ
  have hTrge : T₁ ≤ Tr := le_trans hT1'a hT1Tr
  refine ⟨e, ρ, F, Tr, he, hρ, ?_, ?_, hTrge, hFan, ?_, hrel⟩
  · linarith [hT1a]
  · linarith
  · exact fun w hw0 hwρ ↦ (hiff ((w⁻¹) ^ e) (F w)).mp (hFrootQ w hw0 hwρ)

lemma root_pole_bound
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (e : ℕ) (ρ : ℝ) (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (F : ℂ → ℂ)
    (hFroot : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
        (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) :
    ∃ (Cf : ℝ) (Kf : ℕ), 0 ≤ Cf ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf := by

  obtain ⟨C, N, hC_nonneg, hC_bound⟩ :
      ∃ C N, 0 ≤ C ∧ ∀ z : ℂ, (P.map (evalIntPolyComplex z)).natDegree = P.natDegree ∧
        ∀ i < (P.map (evalIntPolyComplex z)).natDegree,
          ‖(P.map (evalIntPolyComplex z)).coeff i‖ ≤ C * (1 + ‖z‖) ^ N := by
    obtain ⟨C', N', hC'_nonneg, hC'_bound⟩ :
        ∃ C N, 0 ≤ C ∧ ∀ i < P.natDegree, ∀ z : ℂ,
          ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C * (1 + ‖z‖) ^ N := by
      use ∑ i ∈ Finset.range P.natDegree,
            ∑ j ∈ Finset.range
                ((P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.natDegree) + 1),
              ‖ (P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.coeff) j‖,
        ∑ i ∈ Finset.range P.natDegree,
          ((P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.natDegree))
      refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun i hi z ↦ ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            norm_nonneg (Polynomial.coeff (Polynomial.map (Int.castRingHom ℂ) (P.coeff i)) j))
          (Finset.mem_range.mpr hi))
        (by positivity))
      refine le_trans (complex_poly_eval_norm_le _ _) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg z])
        (Finset.single_le_sum
          (fun i _ ↦ Nat.zero_le (Polynomial.natDegree (Polynomial.map (Int.castRingHom ℂ) (P.coeff i))))
          (Finset.mem_range.mpr hi)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨C', N', hC'_nonneg, fun z ↦ ⟨?_, ?_⟩⟩
    · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero]
      simp_all
    · intro i hi
      specialize hC'_bound i
      simp_all [Polynomial.coeff_map]
      exact hC'_bound z

  have h_cauchy_bound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ 1 + P.natDegree * (C * (1 + ‖w⁻¹ ^ e‖) ^ N) := by
    intros w hw_pos hw_lt_ρ
    have hQz_monic : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).Monic := hP_monic.map _
    have hQz_deg : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).natDegree = P.natDegree := (hC_bound _).1
    have hQz_root : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).IsRoot (F w) := hFroot w hw_pos hw_lt_ρ
    have hQz_bound : ∀ i < (P.map (evalIntPolyComplex (w⁻¹ ^ e))).natDegree,
        ‖(P.map (evalIntPolyComplex (w⁻¹ ^ e))).coeff i‖ ≤ C * (1 + ‖w⁻¹ ^ e‖) ^ N := (hC_bound _).2
    grind only [ComplexSeparableReduction.exists_complex_separable_reduction,
      cauchy_root_bound_max]

  have h_pole_bound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
      1 + P.natDegree * (C * (1 + ‖w⁻¹ ^ e‖) ^ N) ≤ (1 + P.natDegree * C * 2 ^ N) / ‖w‖ ^ (e * N) := by
    intros w hw_pos hw_lt_ρ
    have h_norm_bound : (1 + ‖w⁻¹ ^ e‖) ^ N ≤ 2 ^ N / ‖w‖ ^ (e * N) := by
      have h_norm_base : (1 + ‖w⁻¹ ^ e‖) ≤ 2 / ‖w‖ ^ e := by
        norm_num at *
        rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw_pos) _)]
        nlinarith [pow_le_pow_of_le_one (norm_nonneg w) (by linarith) (show e ≥ 0 by positivity),
          inv_mul_cancel₀ (ne_of_gt (pow_pos (norm_pos_iff.mpr hw_pos) e))]
      calc (1 + ‖w⁻¹ ^ e‖) ^ N ≤ (2 / ‖w‖ ^ e) ^ N := pow_le_pow_left₀ (by positivity) h_norm_base N
        _ = 2 ^ N / ‖w‖ ^ (e * N) := by rw [div_pow, ← pow_mul]
    rw [le_div_iff₀ (by positivity)] at *
    nlinarith [show 0 ≤ (P.natDegree : ℝ) * C by positivity,
      show ‖w‖ ^ (e * N) ≤ 1 from pow_le_one₀ (by positivity) (by linarith)]
  exact ⟨1 + P.natDegree * C * 2 ^ N, e * N, by positivity,
    fun w hw hw' ↦ le_trans (h_cauchy_bound w hw hw') (h_pole_bound w hw hw')⟩

lemma monodromy_ramification_index
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (C : ℝ) (N : ℕ) (_hC : 0 ≤ C)
    (_hgrowth : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ (e : ℕ) (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧ 0 ≤ Cf ∧
      (2 * (T₀ : ℝ)) ≤ Tr ∧ (2 : ℝ) ≤ Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by

  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hdeg
    push_neg at hdeg
    have hz0 : (P.map (evalIntPolyComplex (T₁ : ℂ))).eval (H (T₁ : ℂ)) = 0 :=
      hHroot T₁ le_rfl (T₁ : ℂ) (Metric.mem_ball_self (by linarith))
    have hmoniceval : (P.map (evalIntPolyComplex (T₁ : ℂ))).eval (H (T₁ : ℂ)) = 1 := by
      have hpeq : P = 1 := hP_monic.natDegree_eq_zero.mp (Nat.lt_one_iff.mp hdeg)
      simp [hpeq]
    rw [hmoniceval] at hz0
    exact one_ne_zero hz0

  obtain ⟨e, ρ₀, F, Tr, he, hρ₀, hTra, hTrb, hTrT1, hFan₀, hFroot, hrel⟩ :=
    ramified_root_section P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree hHroot

  set ρ : ℝ := min ρ₀ 1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hρle₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρle1 : ρ ≤ 1 := min_le_right _ _
  have hFroot' : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
      (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0 :=
    fun w hw0 hwρ ↦ hFroot w hw0 (lt_of_lt_of_le hwρ hρle₀)
  obtain ⟨Cf, Kf, hCf, hbound⟩ :=
    root_pole_bound P hP_monic hP_deg e ρ hρ0 hρle1 F hFroot'
  refine ⟨e, ρ, Cf, Kf, F, Tr, he, hρ0, hCf, hTra, hTrb, hTrT1, ?_, hbound, hrel⟩
  exact hFan₀.mono (fun w hw ↦ ⟨hw.1, lt_of_lt_of_le hw.2 hρle₀⟩)

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/LaurentInfra.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open scoped BigOperators
open Filter Topology

namespace DorgeBauer

theorem analytic_taylor_remainder_bound (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) (n : ℕ) :
    ∃ (R : ℂ → ℂ) (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧
      (∀ w : ℂ, ‖w‖ < δ →
        G w = (∑ m ∈ Finset.range n, (iteratedDeriv m G 0 / (m.factorial : ℂ)) * w ^ m)
          + w ^ n * R w) ∧
      (∀ w : ℂ, ‖w‖ < δ → ‖R w‖ ≤ M) := by
  obtain ⟨F, hF₁, hF₂⟩ := hG.exists_eventuallyEq_sum_add_pow_mul n

  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ : ∃ δ₁ > 0, ∀ w, ‖w‖ < δ₁ → ‖F w‖ ≤ ‖F 0‖ + 1 := by
    have := Metric.continuousAt_iff.mp hF₁.continuousAt 1 zero_lt_one
    refine ⟨this.choose, this.choose_spec.1, fun w hw ↦ ?_⟩
    have := this.choose_spec.2 (show dist w 0 < this.choose by simpa using hw)
    have hmem : F w ∈ Metric.closedBall (F 0) 1 := by simpa [dist_eq_norm] using this.le
    exact norm_le_of_mem_closedBall hmem
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hF₂
  refine ⟨F, min δ₁ δ₂, ‖F 0‖ + 1, lt_min hδ₁_pos hδ₂_pos, by positivity, ?_, ?_⟩
  · simp_all [div_eq_inv_mul, mul_assoc, mul_comm]
  · simp_all [div_eq_inv_mul, mul_assoc, mul_comm]

theorem iteratedDeriv_im_zero_of_real_on_pos (G : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r))
    (hreal : ∀ t : ℝ, 0 < t → t < r → (G (t : ℂ)).im = 0) (m : ℕ) :
    (iteratedDeriv m G 0).im = 0 := by

  have h_conj_tendsto : Filter.Tendsto (fun t : ℂ ↦ starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε a
    simp_all only [gt_iff_lt, Set.mem_compl_iff, Set.mem_singleton_iff, dist_zero_right,
      map_eq_zero, not_false_eq_true, RCLike.norm_conj, true_and]
    exact ⟨ε, a, fun _ _ hx ↦ hx⟩
  have h_eq : ∀ m, iteratedDeriv m G 0 = starRingEnd ℂ (iteratedDeriv m G 0) := by
    have h_conj_eq : ∀ w ∈ Metric.ball 0 r, starRingEnd ℂ (G (starRingEnd ℂ w)) = G w := by

      have h_analytic : AnalyticOnNhd ℂ (fun w ↦ (starRingEnd ℂ) (G (starRingEnd ℂ w)))
          (Metric.ball 0 r) := by
        apply DifferentiableOn.analyticOnNhd
        · intro w hw
          have := hG (starRingEnd ℂ w)
          simp_all only [Metric.mem_ball, dist_zero_right, RCLike.norm_conj, forall_const]
          have h_diff : HasDerivAt (fun w ↦ starRingEnd ℂ (G (starRingEnd ℂ w)))
              (starRingEnd ℂ (deriv G (starRingEnd ℂ w))) w := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have := this.differentiableAt.hasDerivAt.tendsto_slope_zero
            convert Complex.continuous_conj.continuousAt.tendsto.comp
              (this.comp h_conj_tendsto) using 2
            norm_num
          exact h_diff.differentiableAt.differentiableWithinAt
        · exact Metric.isOpen_ball
      apply h_analytic.eqOn_of_preconnected_of_frequently_eq
      any_goals exact (r / 2 : ℂ)
      · assumption
      · exact (convex_ball _ _).isPreconnected
      · norm_num [abs_of_pos hr, hr]
      · rw [Metric.nhdsWithin_basis_ball.frequently_iff]
        intro ε ε_pos
        use (r / 2 : ℂ) + min ε (r / 2) / 2
        norm_num [Complex.ext_iff, hr.ne']
        erw [Complex.conj_ofReal]
        norm_num
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [abs_of_nonneg (by positivity)]
          linarith [min_le_left ε (r / 2), min_le_right ε (r / 2)]
        · positivity
        · have := hreal (r / 2 + min ε (r / 2) / 2) (by positivity)
            (by linarith [min_le_left ε (r / 2), min_le_right ε (r / 2)])
          norm_num [Complex.ext_iff] at *
          linarith

    have h_deriv_comp : ∀ m, iteratedDeriv m (fun w ↦ starRingEnd ℂ (G (starRingEnd ℂ w))) 0
        = starRingEnd ℂ (iteratedDeriv m G 0) := by
      intro m
      have h_deriv_comp_ball : ∀ w ∈ Metric.ball 0 r,
          iteratedDeriv m (fun w ↦ starRingEnd ℂ (G (starRingEnd ℂ w))) w
            = starRingEnd ℂ (iteratedDeriv m G (starRingEnd ℂ w)) := by
        induction' m with m ih
        · intro w hw
          simp [iteratedDeriv_zero]
        · intro w hw
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          convert HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq _ <|
            Filter.eventuallyEq_of_mem (IsOpen.mem_nhds (Metric.isOpen_ball) hw) ih)
            using 1
          have h_deriv : HasDerivAt (iteratedDeriv m G) (deriv (iteratedDeriv m G) (starRingEnd ℂ w))
              (starRingEnd ℂ w) := by
            have h_analytic_deriv : AnalyticOnNhd ℂ (iteratedDeriv m G) (Metric.ball 0 r) := by
              refine Nat.recOn m ?_ ?_ <;> simp_all [iteratedDeriv_succ]
              exact fun n hn ↦ hn.deriv
            exact (h_analytic_deriv.differentiableOn.differentiableAt
              (Metric.isOpen_ball.mem_nhds <| by simpa [Complex.norm_conj] using hw)).hasDerivAt
          rw [hasDerivAt_iff_tendsto_slope_zero] at *
          convert Complex.continuous_conj.continuousAt.tendsto.comp
            (h_deriv.comp h_conj_tendsto) using 2
          norm_num
      simpa using h_deriv_comp_ball 0 (Metric.mem_ball_self hr)
    intro m
    rw [← h_deriv_comp m, Filter.EventuallyEq.iteratedDeriv_eq]
    filter_upwards [Metric.ball_mem_nhds 0 hr] with w hw
    exact (h_conj_eq w hw).symm
  specialize h_eq m
  norm_num [Complex.ext_iff] at h_eq
  linarith

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/PuiseuxTail/Laurent.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

lemma laurent_tail_term_bound (z : ℂ) (x σ s' : ℝ) (hx : 2 ≤ x)
    (hz : z ∈ Metric.sphere (x : ℂ) (x / 2)) (hσ : σ ≤ s') :
    ‖z ^ ((σ : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ |s'| * x ^ s' := by
  have h_norm_bound : ‖z‖ ^ σ ≤ ‖z‖ ^ s' := by
    refine Real.rpow_le_rpow_of_exponent_le ?_ hσ
    have := norm_sub_le (z : ℂ) (z - x)
    norm_num at *
    linarith [abs_of_nonneg (by positivity : 0 ≤ x)]

  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ‖z‖ = θ * x ∧ 1 / 2 ≤ θ ∧ θ ≤ 2 := by
    refine ⟨‖z‖ / x, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
    · have := norm_sub_le (z : ℂ) (z - x)
      norm_num at *
      rw [le_div_iff₀] <;> linarith [abs_of_nonneg (by positivity : 0 ≤ x)]
    · rw [div_le_iff₀ (by positivity)]
      have := norm_add_le (z - x) x
      simp_all [Complex.normSq, Complex.norm_def]
      grind

  have h_theta_bound : θ ^ s' ≤ 2 ^ |s'| := by
    by_cases hs' : 0 ≤ s'
    · rw [abs_of_nonneg hs']
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    · rw [abs_of_neg (not_le.mp hs'), Real.rpow_neg (by linarith)]
      rw [← Real.inv_rpow (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  calc ‖z ^ ((σ : ℝ) : ℂ)‖ = ‖z‖ ^ σ := Complex.norm_cpow_real _ _
    _ ≤ ‖z‖ ^ s' := h_norm_bound
    _ = (θ * x) ^ s' := by rw [hθ.1]
    _ = θ ^ s' * x ^ s' := Real.mul_rpow (by linarith [hθ.2.1]) (by linarith)
    _ ≤ (2 : ℝ) ^ |s'| * x ^ s' :=
      mul_le_mul_of_nonneg_right h_theta_bound (Real.rpow_nonneg (by linarith) _)

lemma laurent_coeff_real
    (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (g : ℝ → ℝ) (T₁ Tr : ℝ)
    (hTrb : 2 ≤ Tr) (hTrT1 : T₁ ≤ Tr)
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) (m : ℕ) :
    (iteratedDeriv m G 0).im = 0 := by
  have hr : (0:ℝ) < min ρ ((3 * Tr / 2) ^ (-(1 : ℝ) / e)) := lt_min hρ (by positivity)
  refine DorgeBauer.iteratedDeriv_im_zero_of_real_on_pos G
      (min ρ ((3 * Tr / 2) ^ (-(1 : ℝ) / e))) hr
      (hG.mono (Metric.ball_subset_ball (min_le_left _ _))) ?_ m
  intro t ht ht'
  have := hrel ((2 / 3) * t ^ (- (e : ℝ))) ?_
      ((3 * ((2 / 3) * t ^ (- (e : ℝ))) / 2 : ℝ) : ℂ) ?_ <;> norm_num at *
  · rw [hFG] at this
    · convert congr_arg Complex.im
        (show G t = (g (3 * (2 / 3 * (t ^ e) ⁻¹) / 2) : ℂ) * t ^ Kf from ?_) using 1
      · norm_cast
      · convert congr_arg (fun x : ℂ ↦ x * t ^ Kf) this.symm using 1
        · rw [show (2 / (3 * (2 / 3 * (t ^ e : ℂ) ⁻¹))) = (t ^ e : ℂ) by
            ring_nf
            norm_num [ht.ne']]
          norm_cast
          norm_num [ht.ne', ht.le]
          rw [← Complex.cpow_natCast, ← Complex.cpow_mul, mul_inv_cancel₀ (by
            norm_cast
            linarith), Complex.cpow_one]
          · norm_num [ht.ne']
          · norm_num [Complex.log_im]
            rw [Complex.arg_ofReal_of_nonneg ht.le]
            norm_num
            linarith [Real.pi_pos]
          · norm_num [Complex.log_im]
            rw [Complex.arg_ofReal_of_nonneg ht.le]
            norm_num
            linarith [Real.pi_pos]
        · convert congr_arg (fun x : ℂ ↦ x * t ^ Kf)
            (hagree (3 * (2 / 3 * (t ^ e) ⁻¹) / 2) ?_ |> Eq.symm) using 1
          · norm_num [Complex.ofReal_cpow, ht.le]
          · have h_exp : t ^ e < (3 * Tr / 2) ^ (-1 : ℝ) :=
              lt_of_lt_of_le (pow_lt_pow_left₀ ht'.2 (by positivity) (by positivity))
                (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                    div_mul_cancel₀ _ (by positivity)])
            rw [Real.rpow_neg_one] at h_exp
            nlinarith [inv_mul_cancel₀ (show (3 * Tr / 2) ≠ 0 by positivity),
              inv_mul_cancel₀ (show (t ^ e) ≠ 0 by positivity), pow_pos ht e]
    · norm_num [ht.ne']
    · refine lt_of_eq_of_lt ?_ ht'.1
      ring_nf
      norm_num [ht.ne']
      rw [abs_of_pos ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (by positivity), Real.rpow_one]
  · have h_exp : t ^ e < (3 * Tr / 2) ^ (-1 : ℝ) :=
      lt_of_lt_of_le (pow_lt_pow_left₀ ht'.2 (by positivity) (by positivity))
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ (by positivity)])
    norm_num [Real.rpow_neg_one] at *
    rw [lt_div_iff₀] at h_exp <;> nlinarith [pow_pos ht e, mul_inv_cancel₀ (ne_of_gt (pow_pos ht e))]
  · ring_nf
    norm_num [ht.le]
    rw [abs_of_pos ht]

lemma laurent_H_expansion_of_G
    (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (Tr : ℝ) (hTrb : 2 ≤ Tr)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) (n : ℕ) :
    ∃ (R : ℂ → ℂ) (T M : ℝ), Tr ≤ T ∧ 2 ≤ T ∧ 0 ≤ M ∧
      ∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = (∑ m ∈ Finset.range n,
              (iteratedDeriv m G 0 / (m.factorial : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ))
            + z ^ ((((Kf : ℝ) - n) / e : ℝ) : ℂ) * R (z⁻¹ ^ ((e : ℂ)⁻¹))
          ∧ ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M := by
  obtain ⟨R, δ, M', hδ, hM', htay, hRb⟩ := analytic_taylor_remainder_bound G (hG 0 (Metric.mem_ball_self hρ)) n

  obtain ⟨T, hT⟩ : ∃ T : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ z : ℂ,
      z ∈ Metric.sphere (x : ℂ) (x / 2) → ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < min δ ρ := by

    obtain ⟨T', hT'⟩ : ∃ T : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ z : ℂ,
        z ∈ Metric.sphere (x : ℂ) (x / 2) → ‖z⁻¹‖ < (min δ ρ) ^ e := by
      refine ⟨Tr + 2 + (min δ ρ ^ e) ⁻¹ * 2, ?_, ?_, ?_⟩
      · linarith [inv_nonneg.2 (pow_nonneg (le_min hδ.le hρ.le) e)]
      · exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      · intro x hx z hz
        have hz_norm : ‖z‖ ≥ x / 2 := by
          have := norm_sub_le (z : ℂ) (z - x)
          norm_num at *
          linarith [abs_le.mp this]
        norm_num at *
        rw [inv_eq_one_div, div_lt_iff₀] <;>
          nlinarith [show 0 < min δ ρ ^ e by positivity,
            inv_mul_cancel₀ (show (min δ ρ ^ e) ≠ 0 by positivity)]
    refine ⟨T', hT'.1, hT'.2.1, fun x hx z hz ↦ ?_⟩
    convert Real.rpow_lt_rpow (by positivity) (hT'.2.2 x hx z hz)
      (inv_pos.mpr (by positivity : 0 < (e : ℝ))) using 1
    · rw [← Complex.norm_cpow_real]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.rpow_one]
  refine ⟨R, T, M', hT.1, hT.2.1, hM', ?_⟩
  intro x hx z hz
  have hz_pos : 0 < z.re := by
    have hz_re : Complex.re z ≥ x - x / 2 := by
      have hznorm : ‖z - x‖ = x / 2 := mem_sphere_iff_norm.mp hz
      have hzre_abs : |Complex.re z - x| ≤ x / 2 :=
        hznorm ▸ Complex.abs_re_le_norm (z - x) |> le_trans (by norm_num)
      linarith [abs_le.mp hzre_abs]
    linarith
  have hw_pos : 0 < ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ := by
    by_cases hz_zero : z = 0 <;> simp_all [Complex.cpow_def]
  have hw_δ : ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < δ :=
    lt_of_lt_of_le (hT.2.2 x hx z hz) (min_le_left _ _)
  have hw_ρ : ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < ρ :=
    lt_of_lt_of_le (hT.2.2 x hx z hz) (min_le_right _ _)
  have hH_val : H z = G (z⁻¹ ^ ((e : ℂ)⁻¹)) / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf := by
    rw [hrel x (by linarith) z hz, hFG _ hw_pos hw_ρ]
  have hG_val : G (z⁻¹ ^ ((e : ℂ)⁻¹)) =
      ∑ m ∈ Finset.range n, (iteratedDeriv m G 0 / (m.factorial : ℂ)) * (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ m +
        (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ n * R (z⁻¹ ^ ((e : ℂ)⁻¹)) :=
    htay _ hw_δ
  have hR_bound : ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M' := hRb _ hw_δ
  refine ⟨?_, hR_bound⟩
  convert laurent_sphere_identity e Kf n he
    (fun m ↦ iteratedDeriv m G 0 / (m.factorial : ℂ)) (R (z⁻¹ ^ (e : ℂ) ⁻¹))
    (G (z⁻¹ ^ (e : ℂ) ⁻¹)) z hz_pos (by rw [hG_val]) using 1

lemma eq_poly_of_tail_of_analytic (T₀ : ℤ) (g : ℝ → ℝ) (q : Polynomial ℝ) (T : ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hT : (T₀ : ℝ) < T)
    (htail : ∀ y : ℝ, T ≤ y → g y = q.eval y) :
    ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x := by

  have h_eq_on_Ioi : ∀ x : ℝ, x > T₀ → g x = q.eval x := by
    have h_poly_ana : AnalyticOnNhd ℝ (fun x ↦ q.eval x) (Set.Ioi (T₀ : ℝ)) := by
      apply ContDiff.analyticOnNhd
      simp only [Polynomial.eval_eq_sum_range]
      fun_prop
    apply hgana.eqOn_of_preconnected_of_eventuallyEq h_poly_ana (z₀ := (T + 1 : ℝ))
    · exact isPreconnected_Ioi
    · exact Set.mem_Ioi.mpr (show (T₀ : ℝ) < T + 1 by linarith)
    · filter_upwards [lt_mem_nhds (show T + 1 > T by linarith)] with x hx using htail x hx.le
  intro x hx
  cases lt_or_eq_of_le hx <;> simp_all

  have h_cont_right : Filter.Tendsto g (nhdsWithin x (Set.Ioi x)) (nhds (g x)) := by
    have := hg.continuousOn x (by norm_num)
    exact this.mono_left (nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h_cont_right (Filter.Tendsto.congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ by rw [h_eq_on_Ioi y hy])
    (q.continuous.continuousWithinAt))

lemma laurent_nonnat_exp
    (T₀ : ℤ) (g : ℝ → ℝ) (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (_hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (T₁ Tr : ℝ)
    (hTrb : 2 ≤ Tr) (hTrT1 : T₁ ≤ Tr) (_hT1T0 : (T₀ : ℝ) < T₁)
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) :
    ∃ m : ℕ, iteratedDeriv m G 0 ≠ 0 ∧ ∀ i : ℕ, (((Kf : ℝ) - m) / e) ≠ (i : ℝ) := by
  contrapose! hnp
  simp_all [Polynomial.eval_eq_sum_range]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y →
      g y = ∑ m ∈ Finset.range (Kf + 1),
        (iteratedDeriv m G 0 / (m.factorial : ℂ)).re * y ^ ((Kf - m) / e : ℕ) := by

    obtain ⟨T', hT'⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y →
        (y : ℂ)⁻¹ ^ ((e : ℂ)⁻¹) ∈ Metric.ball 0 ρ ∧ 0 < ‖(y : ℂ)⁻¹ ^ ((e : ℂ)⁻¹)‖ := by

      obtain ⟨T₂, hT₂⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y → (y : ℝ)⁻¹ ^ (1 / e : ℝ) < ρ := by
        have h_lim : Filter.Tendsto (fun y : ℝ ↦ y⁻¹ ^ (1 / e : ℝ)) Filter.atTop (nhds 0) :=
          le_trans (Filter.Tendsto.rpow (tendsto_inv_atTop_zero) tendsto_const_nhds <|
            Or.inr <| by positivity) <| by norm_num [show e ≠ 0 by positivity]
        exact Filter.eventually_atTop.mp (h_lim.eventually (gt_mem_nhds hρ)) |>
          fun ⟨T, hT⟩ ↦ ⟨Max.max (T₀ + 1) T, by norm_num,
            fun y hy ↦ hT y <| le_trans (le_max_right _ _) hy⟩
      refine ⟨Max.max T₂ 1, ?_, ?_⟩ <;> norm_num [hT₂]
      exact fun y hy₁ hy₂ ↦ ⟨by simpa [abs_of_nonneg (by linarith : 0 ≤ y)] using hT₂.2 y hy₁, by positivity⟩
    refine ⟨Max.max T' (Max.max Tr ((3 * Tr) / 2 + 1)), ?_, ?_⟩ <;> norm_num at *
    · exact Or.inl hT'.1
    · intro y hy₁ hy₂ hy₃
      have hH : H (y : ℂ) = ∑ m ∈ Finset.range (Kf + 1),
          (iteratedDeriv m G 0 / (m.factorial : ℂ)) * y ^ (((Kf : ℝ) - m) / e : ℂ) := by
        convert hrel (2 * y / 3) (by linarith) (y : ℂ) _ using 1
        · rw [hFG]
          · rw [laurent_G_poly_of_vanishing ρ hρ G Kf hG]
            · rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [← Complex.cpow_nat_mul]
              ring_nf
              rw [Complex.cpow_sub] <;> norm_num
              · ring_nf
                norm_num [Complex.cpow_def_of_ne_zero, show y ≠ 0 by linarith]
                ring_nf
                rw [Complex.log_inv]
                · norm_num [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
                  ring_nf
                · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
                  linarith [Real.pi_pos]
              · linarith
            · intro m hm
              specialize hnp m
              contrapose! hnp
              refine ⟨hnp, fun i hi ↦ ?_⟩
              rw [div_eq_iff (by positivity)] at hi
              nlinarith [show (Kf : ℝ) + 1 ≤ m by norm_cast, show (e : ℝ) ≥ 1 by norm_cast]
            · convert hT'.2 y hy₁ |>.1 using 1
              norm_num [Complex.norm_cpow_of_ne_zero, show y ≠ 0 by linarith]
          · norm_num [Complex.cpow_def]
            split_ifs <;> norm_num [Complex.exp_ne_zero]
            linarith
          · convert hT'.2 y hy₁ |>.1 using 1
            norm_num [Complex.norm_cpow_of_ne_zero, show y ≠ 0 by linarith]
        · norm_num [Complex.normSq, Complex.norm_def]
          ring_nf
          norm_num [show y ≥ 0 by linarith]
      convert congr_arg Complex.re hH using 1
      · rw [hagree y (by linarith)]
        norm_num
      · rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        by_cases hm' : iteratedDeriv m G 0 = 0 <;> simp_all [Complex.cpow_def]
        ring_nf
        obtain ⟨i, hi⟩ := hnp m hm'
        rw [div_eq_iff (by positivity)] at hi
        norm_cast at *
        simp_all
        ring_nf
        rw [show Kf = m + i * e by linarith [Nat.sub_add_cancel hm]]
        norm_num [Complex.exp_re, Complex.exp_im, Complex.log_re, Complex.log_im, show e ≠ 0 by linarith]
        ring_nf
        split_ifs <;>
          simp_all [Complex.exp_re, Complex.exp_im, Complex.log_re, Complex.log_im, mul_assoc,
            mul_comm, mul_left_comm, ne_of_gt (zero_lt_one.trans_le he)]
        ring_nf
        norm_num [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ y), Real.exp_nat_mul,
          Real.exp_log (by linarith : 0 < y)]
        ring
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℝ, ∀ y : ℝ, T ≤ y → g y = q.eval y := by
    use ∑ m ∈ Finset.range (Kf + 1),
      Polynomial.C ((iteratedDeriv m G 0 / (m.factorial : ℂ)).re) * Polynomial.X ^ ((Kf - m) / e)
    simp_all [Polynomial.eval_finset_sum]
  refine ⟨q, fun x hx ↦ ?_⟩
  rw [eq_poly_of_tail_of_analytic T₀ g q T hg hgana hT.1 hq x hx, Polynomial.eval_eq_sum_range]
end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/PuiseuxTail/TailBound.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open Filter Topology

namespace DorgeBauer

open Classical in

noncomputable def laurentPoly (G : ℂ → ℂ) (e Kf n : ℕ) : Polynomial ℝ :=
  ∑ m ∈ ((Finset.range n).filter
      (fun k ↦ ∃ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) = (i : ℝ)) : Finset ℕ),
    Polynomial.C ((iteratedDeriv m G 0 / (Nat.factorial m : ℂ)).re) * Polynomial.X ^ ((Kf - m) / e)

open Classical in

noncomputable def laurentI (G : ℂ → ℂ) (e Kf n : ℕ) : Finset ℝ :=
  (((Finset.range n).filter
    (fun k ↦ iteratedDeriv k G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) ≠ (i : ℝ)) :
      Finset ℕ)).image (fun m : ℕ ↦ ((Kf : ℝ) - (m : ℝ)) / (e : ℝ))

open Classical in

noncomputable def laurentA (G : ℂ → ℂ) (e Kf n : ℕ) : ℝ → ℝ :=
  fun σ ↦ ∑ m ∈ ((Finset.range n).filter
    (fun k ↦ (iteratedDeriv k G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) ≠ (i : ℝ))
      ∧ ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) = σ) : Finset ℕ),
    (iteratedDeriv m G 0 / (Nat.factorial m : ℂ)).re

lemma laurent_principal_eq (G : ℂ → ℂ) (e Kf n : ℕ) (he : 1 ≤ e) (z : ℂ) (_hz : z ≠ 0)
    (hreal : ∀ m, (iteratedDeriv m G 0).im = 0) :
    ((laurentPoly G e Kf n).map (algebraMap ℝ ℂ)).eval z
      + ∑ σ ∈ laurentI G e Kf n, (laurentA G e Kf n σ : ℂ) * z ^ (σ : ℂ)
      = ∑ m ∈ Finset.range n,
          (iteratedDeriv m G 0 / (m.factorial : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ) := by
  unfold laurentI laurentA laurentPoly
  rw [Finset.sum_image]
  · simp
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    split_ifs <;> simp_all [Complex.ext_iff]
    · rcases ‹_› with ⟨i, hi⟩
      rw [div_eq_iff (by positivity)] at hi
      norm_cast at *
      simp_all
      rw [Int.subNatNat_eq_coe] at hi
      norm_num [show Kf - x = i * e from Nat.sub_eq_of_eq_add <| by linarith]
      norm_cast
      simp [Nat.mul_div_cancel _ he]
      norm_num [Rat.mkRat_eq_div, mul_div_cancel_right₀, show e ≠ 0 by linarith]
    · rw [Finset.sum_eq_single x] <;> simp_all [Complex.ext_iff]
      intro b hb hb' hb'' hb''' hb''''
      simp_all [div_eq_mul_inv]
  · intro m hm m' hm' h
    simp_all [div_eq_iff, ne_of_gt (zero_lt_one.trans_le he)]

lemma convergent_laurent_tail_bound
    (P : Polynomial (Polynomial ℤ)) (_hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (_hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (_hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (e : ℕ) (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ) (Tr : ℝ)
    (he : 1 ≤ e) (hρ : 0 < ρ) (hCf : 0 ≤ Cf)
    (hTra : (2 * (T₀ : ℝ)) ≤ Tr) (hTrb : (2 : ℝ) ≤ Tr) (hTrT1 : T₁ ≤ Tr)
    (hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (hFgrow : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  obtain ⟨G, hGan, hFG⟩ := removable_pole_factor ρ Cf Kf F hρ hCf hFan hFgrow
  obtain ⟨m', hm'ne, hm'nn⟩ :
      ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) ∧
        ∀ m < m', ¬(iteratedDeriv m G 0 ≠ 0 ∧
          ∀ i : ℕ, ((Kf : ℝ) - (m : ℝ)) / (e : ℝ) ≠ (i : ℝ)) := by
    have h_exists_m' : ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧
        ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) := by
      have hT1T0 : (T₀ : ℝ) < T₁ := by
        rcases T₀ with ⟨_ | _ | T₀⟩ <;> norm_num at * <;> linarith
      apply DorgeBauer.laurent_nonnat_exp T₀ g ρ Kf F G hρ hg hgana hGan hFG hFan e he H T₁ Tr
        hTrb hTrT1 hT1T0 hagree hnp hrel
    obtain ⟨m', hm'⟩ :
        ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) ∧
          ∀ m < m', ¬(iteratedDeriv m G 0 ≠ 0 ∧
            ∀ i : ℕ, ((Kf : ℝ) - (m : ℝ)) / (e : ℝ) ≠ (i : ℝ)) := by
      have h_well_founded : WellFounded (fun m n : ℕ ↦ m < n) := wellFounded_lt
      have := h_well_founded.has_min
        { m | iteratedDeriv m G 0 ≠ 0 ∧ ∀ i : ℕ, (Kf - m : ℝ) / e ≠ i }
        ⟨h_exists_m'.choose, h_exists_m'.choose_spec⟩
      exact ⟨this.choose, this.choose_spec.1.1,
        fun i ↦ ⟨this.choose_spec.1.2 i, fun m hm ↦ fun h ↦ this.choose_spec.2 m h hm⟩⟩
    use m'
  obtain ⟨R, T, M, hTrT, hT2, hM, hexp⟩ :
      ∃ R : ℂ → ℂ, ∃ T : ℝ, ∃ M : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ 0 ≤ M ∧
        ∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = (∑ m ∈ Finset.range (Kf + m' + 1),
                (iteratedDeriv m G 0 / (Nat.factorial m : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ)) +
              z ^ ((((Kf : ℝ) - (Kf + m' + 1)) / e : ℝ) : ℂ) * R (z⁻¹ ^ ((e : ℂ)⁻¹)) ∧
            ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M := by
    convert laurent_H_expansion_of_G ρ Kf F G hρ hGan hFG e he H Tr hTrb hrel (Kf + m' + 1) using 1
    norm_cast
  refine ⟨laurentPoly G e Kf (Kf + m' + 1), laurentI G e Kf (Kf + m' + 1),
    laurentA G e Kf (Kf + m' + 1), (Kf - m' : ℝ) / e, (Kf - (Kf + m' + 1) : ℝ) / e,
    2 ^ |(Kf - (Kf + m' + 1) : ℝ) / e| * M, T, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨m', ?_, ?_⟩ <;> norm_num [hm'ne, hm'nn]
  · intro σ hσ
    unfold laurentI at hσ
    obtain ⟨m, hm₁, rfl⟩ := Finset.mem_image.mp hσ
    simp_all [Finset.mem_filter, Finset.mem_range]
    obtain ⟨ha₁, ha₂, ha₃⟩ := hm₁
    gcongr
    exact le_of_not_gt fun h ↦ (hm'nn 0 |>.2 m h ha₂).elim fun x hx ↦ ha₃ x hx
  · exact fun i ↦ hm'nn i |>.1
  · unfold laurentA
    rw [Finset.sum_eq_single m'] <;> simp +contextual [hm'ne, hm'nn]
    · have hreal : ∀ m : ℕ, (iteratedDeriv m G 0).im = 0 :=
        laurent_coeff_real ρ Kf F G hρ hGan hFG e he H g T₁ Tr hTrb hTrT1 hagree hrel
      exact ⟨fun h ↦ hm'ne <| Complex.ext h <| hreal m', Nat.factorial_ne_zero _⟩
    · intro b hb₁ hb₂ hb₃ hb₄ hb₅
      specialize hm'nn b
      simp_all [div_eq_iff, ne_of_gt (zero_lt_one.trans_le he)]
  · have hss' : (Kf - (Kf + m' + 1) : ℝ) / e < (Kf - m' : ℝ) / e := by
      apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (e : ℝ))).2
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals linarith [show (e : ℝ) ≥ 1 by norm_cast, show (m' : ℝ) ≥ 0 by positivity, hss']
    · positivity
    · intro x hx z hz
      have hz_ne : z ≠ 0 := by
        rintro rfl
        norm_num at hz
        linarith [abs_of_nonneg (by linarith : 0 ≤ x)]
      have hreal : ∀ m, (iteratedDeriv m G 0).im = 0 :=
        laurent_coeff_real ρ Kf F G hρ hGan hFG e he H g T₁ Tr hTrb hTrT1 hagree hrel
      rw [hexp x hx z hz |>.1, sub_sub]
      rw [laurent_principal_eq G e Kf (Kf + m' + 1) he z hz_ne hreal]
      simp at *
      refine le_trans (mul_le_mul_of_nonneg_left (hexp x hx z hz |>.2) (by positivity)) ?_
      convert mul_le_mul_of_nonneg_right (laurent_tail_term_bound z x
        ((Kf - (Kf + m' + 1) : ℝ) / e) ((Kf - (Kf + m' + 1) : ℝ) / e)
        (by linarith) (mem_sphere_iff_norm.mpr hz) le_rfl) hM using 1
      · ring_nf
        norm_num [mul_comm]
      · ring

lemma real_branch_analytic
    (P : Polynomial (Polynomial ℤ)) (_hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)) := by
  contrapose! hroot
  contrapose! hg
  intro h_cont_diff
  have h_analytic : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)) := by
    intro x hx
    have := h_cont_diff x (Set.mem_Ici.mpr hx.out.le)
    exact (this.contDiffAt (Ici_mem_nhds hx)).analyticAt
  contradiction

lemma puiseux_tail_of_root_growth
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (C : ℝ) (N : ℕ) (hC : 0 ≤ C)
    (hgrowth : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by

  obtain ⟨e, ρ, Cf, Kf, F, Tr, he, hρ, hCf, hTra, hTrb, hTrT1, hFan, hFgrow, hrel⟩ :=
    monodromy_ramification_index P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
      hHroot C N hC hgrowth

  exact convergent_laurent_tail_bound P hP_monic T₀ g hg
    (real_branch_analytic P hP_monic T₀ g hg hroot) hroot hnp T₁ H hT1a hT1b hcont hagree
    hHroot e ρ Cf Kf F Tr he hρ hCf hTra hTrb hTrT1 hFan hFgrow hrel

lemma sphere_bound_of_continuation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by

  have hP_deg : 1 ≤ P.natDegree := by
    by_contra h
    push_neg at h
    interval_cases hd : P.natDegree
    have hP1 : P = 1 := by
      have hlc : P.coeff 0 = 1 := by
        have hm := hP_monic
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, hd] at hm
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [hC, hlc, map_one]
    have hev := hroot (T₀ : ℝ) le_rfl
    rw [hP1] at hev
    simp at hev

  obtain ⟨C, N, hC, hgrowth⟩ :=
    H_poly_growth_on_spheres P hP_monic hP_deg T₀ g hroot T₁ H hT1a hT1b hcont hagree
  exact puiseux_tail_of_root_growth P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
    (fun x hx ↦ H_root_on_ball P T₀ g hroot T₁ H hT1a hT1b hcont hagree x hx) C N hC hgrowth

theorem real_branch_full_holomorphic_continuation_of_sep
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ) (B : ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (hsep : ∀ z : ℂ, B < ‖z‖ → (P.map (evalIntPolyComplex z)).Separable) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (H : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  obtain ⟨T₁, H, hT1a, hT1b, hcont, hagree⟩ :=
    real_branch_holo_continuation_tail P hP_monic T₀ g B hg.continuousOn hroot hsep
  obtain ⟨poly, I, a, s, s', A, T, hsI, hstop, hsnat, has, hss', hA, hTa, hTb, hTT1, hbound⟩ :=
    sphere_bound_of_continuation P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
  refine ⟨poly, I, a, s, s', A, T, H, hsI, hstop, hsnat, has, hss', hA, hTa, hTb, ?_, ?_, hbound⟩
  · exact fun x hx ↦ hcont x (le_trans hTT1 hx)
  · exact fun y hy ↦ hagree y (le_trans (by linarith [hTT1] : T₁ / 2 ≤ T / 2) hy)

end DorgeBauer

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/PuiseuxTail.lean in AxiomMath/LeanEval-solutions. -/
section


end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerPuiseuxData.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

section PuiseuxDataComputation
open Filter Topology

lemma real_branch_full_holomorphic_continuation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (H : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by

  have hP_deg : 1 ≤ P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
    · exfalso
      have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : P.coeff 0 = 1 := by
        have h : P.leadingCoeff = 1 := hP_monic
        rwa [Polynomial.leadingCoeff, h0] at h
      have hr := hroot (T₀ : ℝ) le_rfl
      rw [hPC, hc0] at hr
      simp [evalIntPolyReal] at hr
    · exact hpos

  obtain ⟨Q, B, hQmonic, hQdvd, hB, hQsep, hQsame⟩ :=
    ComplexSeparableReduction.exists_complex_separable_reduction P hP_monic hP_deg

  have hrootQ : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (Q.map (evalIntPolyReal x)).eval (g x) = 0 := by
    intro x hx
    have hPc : (P.map (evalIntPolyComplex (x : ℂ))).eval ((g x : ℂ)) = 0 := by
      rw [evalIntPolyComplex_ofReal, hroot x hx]
      norm_num
    have hQc : (Q.map (evalIntPolyComplex (x : ℂ))).eval ((g x : ℂ)) = 0 :=
      (hQsame (x : ℂ) ((g x : ℂ))).mpr hPc
    rw [evalIntPolyComplex_ofReal] at hQc
    exact_mod_cast hQc

  exact DorgeBauer.real_branch_full_holomorphic_continuation_of_sep
    Q hQmonic T₀ g B hg hrootQ hnp hQsep

lemma real_branch_holomorphic_puiseux_representation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (G : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ G (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y →
        G (y : ℂ) = ((g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ : ℝ) : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2), ‖G z‖ ≤ A * x ^ s') := by

  obtain ⟨poly, I, a, s, s', A, T, H, hsI, hstop, hsnat, has, hss', hA, hT0, hT2,
      hHdc, hHag, hHb⟩ :=
    real_branch_full_holomorphic_continuation P hP_monic T₀ g hg hroot hnp
  refine ⟨poly, I, a, s, s', A, T,
    (fun z ↦ H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)),
    hsI, hstop, hsnat, has, hss', hA, hT0, hT2, ?_, ?_, ?_⟩
  ·
    intro x hx
    have h1 := hHdc x hx
    have h2 := puiseux_principal_part_diffContOnCl x (le_trans hT2 hx)
      (poly.map (algebraMap ℝ ℂ)) I (fun σ ↦ (a σ : ℂ))
    convert h1.sub h2 using 1
    funext z
    simp [sub_sub]
  ·
    intro y hy
    have hypos : (0 : ℝ) ≤ y := by linarith [hT2, hy]
    show H (y : ℂ) - (poly.map (algebraMap ℝ ℂ)).eval (y : ℂ)
        - ∑ σ ∈ I, (a σ : ℂ) * (y : ℂ) ^ (σ : ℂ)
      = ((g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ : ℝ) : ℂ)
    rw [hHag y hy]
    have hpe : (poly.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((poly.eval y : ℝ) : ℂ) := by
      rw [Polynomial.eval_map, show (y : ℂ) = algebraMap ℝ ℂ y from rfl,
        Polynomial.eval₂_at_apply]
      simp
    rw [hpe]
    have hcpow : ∀ σ : ℝ, (a σ : ℂ) * (y : ℂ) ^ (σ : ℂ) = (((a σ) * y ^ σ : ℝ) : ℂ) := by
      intro σ
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hypos]
    rw [Finset.sum_congr rfl (fun σ _ ↦ hcpow σ)]
    push_cast
    ring
  ·
    intro x hx z hz
    exact hHb x hx z hz

lemma real_root_branch_puiseux_remainder_bound
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      ∃ T : ℝ, ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, T ≤ x →
        |iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x|
          ≤ C * x ^ (s' - (m : ℝ)) := by
  obtain ⟨poly, I, a, s, s', A, T, G, hsI, hstop, hsnat, has, hss', hA, hT1, hT2, hDC,
      hagree, hbound⟩ :=
    real_branch_holomorphic_puiseux_representation P hP_monic T₀ g hg hroot hnp
  use poly, I, a, s, s', hsI, hstop, hsnat, has, hss'
  use T
  intro m
  use (m.factorial : ℝ) * A * 2 ^ m
  intro x hx
  have h_cont_diff : ContDiffOn ℝ ⊤ (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ)
      (Set.Ioo (x - x / 2) (x + x / 2)) := by
    refine ContDiffOn.sub (ContDiffOn.sub (hg.mono ?_) ?_) ?_
    · intro y hy
      have hT2' : (T₀ : ℝ) ≤ T / 2 := by linarith
      show (T₀ : ℝ) ≤ y
      linarith [hy.1, hy.2, hT2']
    · apply ContDiff.contDiffOn
      simp only [Polynomial.eval_eq_sum_range]
      fun_prop
    · apply ContDiffOn.sum
      intro σ hσ
      apply ContDiffOn.mul
      · exact contDiffOn_const
      · exact ContDiffOn.rpow contDiffOn_id contDiffOn_const <| by
          intro y hy
          exact ne_of_gt <| by linarith [hy.1, hy.2]
  have := abs_iteratedDeriv_le_of_holo_extension
    (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) G x (x / 2) (A * x ^ s') m
    (by linarith) (hDC x hx) h_cont_diff (fun y hy ↦ hagree y (by linarith [hy.1, hy.2]))
    (fun z hz ↦ hbound x hx z hz)
  convert this using 1
  norm_num [Real.rpow_sub (by linarith : 0 < x)]
  ring_nf
  norm_num

lemma real_root_branch_puiseux_principal_part
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧
      ∀ m : ℕ, Filter.Tendsto
        (fun x ↦ iteratedDeriv m
            (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x / x ^ (s - (m : ℝ)))
        Filter.atTop (nhds 0) := by

  obtain ⟨poly, I, a, s, s', hsI, hstop, hsnat, has, hss', T, hbound⟩ :=
    real_root_branch_puiseux_remainder_bound P hP_monic T₀ g hg hroot hnp
  refine ⟨poly, I, a, s, hsI, hstop, hsnat, has, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound m

  apply squeeze_zero_norm' (a := fun x ↦ C * x ^ (s' - s))
  · filter_upwards [eventually_ge_atTop (max T 1)] with x hxm
    have hx : T ≤ x := le_trans (le_max_left _ _) hxm
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hxm
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
    have hxpow : (0 : ℝ) < x ^ (s - (m : ℝ)) := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpow, div_le_iff₀ hxpow]
    calc |iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x|
          ≤ C * x ^ (s' - (m : ℝ)) := hC x hx
      _ = C * x ^ (s' - s) * x ^ (s - (m : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hx0,
              show s' - s + (s - (m : ℝ)) = s' - (m : ℝ) by ring]
  · have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (s' - s)) Filter.atTop (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := s - s') (by linarith)
      simpa [neg_sub] using this
    simpa using h0.const_mul C

lemma real_root_branch_puiseux_data
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m g x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m))) := by

  obtain ⟨poly, I, a, s, hsI, hstop, hsnat, has, hrem⟩ :=
    real_root_branch_puiseux_principal_part P hP_monic T₀ g hg hroot hnp

  refine ⟨s, a s, poly.natDegree + 1, has, hsnat, fun m hm ↦ ?_⟩

  have hadd := (hrem m).add (finite_puiseux_deriv_asymptotic I a s hsI hstop m)
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [eventually_gt_atTop (max (T₀ : ℝ) 0)] with x hx
  simp only [max_lt_iff] at hx
  obtain ⟨hxT, hx0⟩ := hx
  have hgat : ContDiffAt ℝ (m:ℕ) g x := (hg.contDiffAt (Ici_mem_nhds hxT)).of_le le_top
  have hFat : ContDiffAt ℝ (m:ℕ) (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x := by
    apply ContDiffAt.sum
    intro σ hσ
    have : ContDiffAt ℝ (m:ℕ∞) (fun y : ℝ ↦ y ^ σ) x :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx0)
    refine contDiffAt_const.mul ?_
    exact_mod_cast this
  have hPat : ContDiffAt ℝ (m:ℕ) (fun y ↦ poly.eval y) x := by
    have heq : (fun y : ℝ ↦ (aeval y) poly) = (fun y ↦ poly.eval y) := by
      funext y
      simp [Polynomial.aeval_def, Polynomial.eval₂_id]
    rw [← heq]
    exact (contDiff_aeval (𝕜 := ℝ) poly (n := (⊤ : WithTop ℕ∞))).contDiffAt.of_le le_top

  have hqzero : iteratedDeriv m (fun y ↦ poly.eval y) x = 0 :=
    iteratedDeriv_polynomial_eval_zero poly m (by omega) x
  have hsub : ContDiffAt ℝ (m:ℕ) (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x :=
    (hgat.sub hPat).sub hFat
  have hfeq : ((fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ)
      + (fun y ↦ poly.eval y) + fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) = g := by
    funext y
    simp only [Pi.add_apply]
    ring
  have h12cd : ContDiffAt ℝ (m:ℕ)
      ((fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) + fun y ↦ poly.eval y) x :=
    hsub.add hPat
  have key : iteratedDeriv m g x
      = iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x
        + iteratedDeriv m (fun y ↦ poly.eval y) x
        + iteratedDeriv m (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x := by
    conv_lhs => rw [← hfeq]
    rw [iteratedDeriv_add h12cd hFat, iteratedDeriv_add hsub hPat]
  rw [key, hqzero]
  ring

end PuiseuxDataComputation

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerPuiseuxBranches.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

lemma real_root_branch_classify
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    (∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) ∨
    (∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m g x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m)))) := by

  by_cases hpoly : ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x
  · exact Or.inl hpoly
  · exact Or.inr (real_root_branch_puiseux_data P hP_monic T₀ g hg hroot hpoly)

lemma real_branches_puiseux
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (_hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (kind : Fin n → Prop)
      (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, kind j → c j ≠ 0) ∧
      (∀ j, kind j → ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, kind j → ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ j, ¬ kind j → ∃ q : Polynomial ℝ,
          (∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x) ∧
          (∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (q.eval x) = 0)) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  classical

  obtain ⟨n, T₀, g, hT₀, hcd, hroot, hcov⟩ := real_root_branches_cover P hP_monic hP_deg

  set kind : Fin n → Prop :=
    fun j ↦ ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x with hkind

  have hgood : ∀ j, kind j → ∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m))) := by
    intro j hj
    rcases real_root_branch_classify P hP_monic T₀ (g j) (hcd j) (hroot j) with hbad | hgood
    · exact absurd hbad hj
    · exact hgood
  choose! s c m₀ hgood' using hgood
  refine ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, ?_, ?_, ?_, ?_, hcov⟩
  · exact fun j hj ↦ (hgood' j hj).1
  · exact fun j hj ↦ (hgood' j hj).2.1
  · exact fun j hj ↦ (hgood' j hj).2.2
  · intro j hj
    have hq : ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x := not_not.mp hj
    obtain ⟨q, hq⟩ := hq
    refine ⟨q, hq, fun x hx ↦ ?_⟩
    rw [← hq x hx]
    exact hroot j x hx

lemma real_algebraic_branches
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (kind : Fin n → Prop)
      (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, kind j → c j ≠ 0) ∧
      (∀ j, kind j → ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, kind j → ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ j, ¬ kind j → ∀ t : ℤ, T₀ ≤ t → ¬ ∃ z : ℤ, g j (t : ℝ) = (z : ℝ)) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hbadpoly, hcov⟩ :=
    real_branches_puiseux P hP_monic hP_deg hP_no_root
  obtain ⟨T₁, hT₁⟩ :
      ∃ T₁ : ℤ, T₀ ≤ T₁ ∧
        ∀ j : Fin n, ¬ kind j → ∀ t : ℤ, T₁ ≤ t → ¬∃ z : ℤ, g j (t : ℝ) = (z : ℝ) := by
    have hT₁_exists : ∀ j : Fin n, ¬ kind j →
        ∃ T₁ : ℤ, T₀ ≤ T₁ ∧ ∀ t : ℤ, T₁ ≤ t → ¬∃ z : ℤ, g j (t : ℝ) = (z : ℝ) := by
      intro j hj
      obtain ⟨q, hq⟩ := hbadpoly j hj
      have hq_inf : Set.Finite {t : ℤ | ∃ z : ℤ, q.eval (t : ℝ) = (z : ℝ)} := by
        by_contra h_inf_int_roots
        obtain ⟨q', hq'⟩ := realPoly_ratl_of_infinite_int_values q h_inf_int_roots
        obtain ⟨a, ha⟩ := ratl_eventual_root_gives_ratFunc_root P (T₀ : ℝ) q' (by simp_all)
        exact hP_no_root a ha
      obtain ⟨T₁, hT₁⟩ := hq_inf.bddAbove
      refine ⟨Max.max T₀ (T₁ + 1), le_max_left _ _, fun t ht ⟨z, hz⟩ ↦ ?_⟩
      have ht' : (T₀ : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_left _ _) ht
      have hz' : q.eval (t : ℝ) = (z : ℝ) := by
        rw [← hq.1 t ht']
        exact hz
      linarith [hT₁ ⟨z, hz'⟩, le_max_right T₀ (T₁ + 1)]
    choose! T₁ hT₁₁ hT₁₂ using hT₁_exists
    use sSup (Set.range T₁) ⊔ T₀
    refine ⟨le_max_right _ _, fun j hj t ht ↦ ?_⟩
    exact hT₁₂ j hj t <| le_trans (le_csSup (Set.finite_range T₁).bddAbove <|
      Set.mem_range_self j) <| le_trans (le_max_left _ _) ht
  use n, T₁, g, kind, s, c, m₀
  refine ⟨by linarith, fun j ↦ ?_, hc, hs, hasymp, hT₁.2,
    fun t ht y hy ↦ hcov t (by linarith) y hy⟩
  exact (hcd j).mono <| Set.Ici_subset_Ici.mpr <| mod_cast by linarith

lemma branch_leading_asymptotics
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, c j ≠ 0) ∧
      (∀ j, ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  classical
  obtain ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hbad, hcov⟩ :=
    real_algebraic_branches P hP_monic hP_deg hP_no_root
  refine ⟨n, T₀,
    fun j ↦ if kind j then g j else dummyBranch,
    fun j ↦ if kind j then s j else (1 / 2 : ℝ),
    fun j ↦ if kind j then c j else 1,
    fun j ↦ if kind j then m₀ j else 0,
    hT₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hk : kind j
    · simpa only [if_pos hk] using hcd j
    · simpa only [if_neg hk] using dummyBranch_contDiffOn_top T₀ hT₀
  · intro j
    by_cases hk : kind j
    · simpa only [if_pos hk] using hc j hk
    · simp only [if_neg hk]
      norm_num
  · intro j i
    by_cases hk : kind j
    · simpa only [if_pos hk] using hs j hk i
    · simp only [if_neg hk]
      intro hi
      have h1 : (1 : ℝ) = 2 * i := by linarith
      have h2 : (1 : ℤ) = 2 * i := by exact_mod_cast h1
      omega
  · intro j m hm
    by_cases hk : kind j
    · simp only [if_pos hk] at hm ⊢
      exact hasymp j hk m hm
    · simp only [if_neg hk] at hm ⊢
      exact dummyBranch_deriv_asymptotic m
  · intro t ht y hy
    obtain ⟨j, hj⟩ := hcov t ht y hy
    have hkj : kind j := by
      by_contra hk
      exact hbad j hk t ht ⟨y, hj⟩
    refine ⟨j, ?_⟩
    simp only [if_pos hkj]
    exact hj

lemma real_branches_on_tail
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j,
          ContDiffOn ℝ (k + 1) (g j) (Set.Ici (T₀ : ℝ)) ∧
          ((∀ x ∈ Set.Ioi (T₀ : ℝ), 0 < iteratedDerivWithin (k + 1) (g j) (Set.Ici (T₀ : ℝ)) x) ∨
            (∀ x ∈ Set.Ioi (T₀ : ℝ), iteratedDerivWithin (k + 1) (g j) (Set.Ici (T₀ : ℝ)) x < 0)) ∧
          Filter.Tendsto (iteratedDerivWithin k (g j) (Set.Ici (T₀ : ℝ))) Filter.atTop (nhds 0) ∧
          (∃ sj Lj : ℝ, sj < (k : ℝ) ∧
            Filter.Tendsto (fun x ↦ iteratedDeriv k (g j) x / x ^ (sj - (k : ℝ)))
              Filter.atTop (nhds Lj))) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, T₀, g, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hcov⟩ :=
    branch_leading_asymptotics P hP_monic hP_deg hP_no_root
  choose k₀ hk₀ using fun j ↦
    asymptotic_deriv_analytic_package (g j) (s j) (c j) (hc j) (hs j) (m₀ j) (hasymp j)
  refine ⟨n, Finset.univ.sup k₀ ⊔ 2 ⊔ Finset.univ.sup (fun j ↦ m₀ j + ⌈s j⌉₊ + 1),
    ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · intro k hk
    have hT₀R : (T₀ : ℝ) ≥ 1 := by norm_cast
    have hkk₀ : ∀ j, k₀ j ≤ k := fun j ↦
      le_trans (Finset.le_sup (f := k₀) (Finset.mem_univ j))
        (le_trans (le_max_left _ 2) (le_trans (le_max_left _ _) hk))
    have hkB : ∀ j, m₀ j + ⌈s j⌉₊ + 1 ≤ k := fun j ↦
      le_trans (Finset.le_sup (f := fun j ↦ m₀ j + ⌈s j⌉₊ + 1) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hk)
    have hkm₀ : ∀ j, m₀ j ≤ k := fun j ↦ by
      have := hkB j
      omega
    have hkss : ∀ j, (s j) < (k : ℝ) := fun j ↦ by
      have h1 : (s j) ≤ (⌈s j⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈s j⌉₊ + 1 ≤ k := by
        have := hkB j
        omega
      have h2' : ((⌈s j⌉₊ : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
      linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j : Fin n, ∃ T₁ : ℝ, T₁ ≤ M ∧
        ((∀ x, T₁ < x → 0 < iteratedDeriv (k + 1) (g j) x) ∨
          (∀ x, T₁ < x → iteratedDeriv (k + 1) (g j) x < 0)) ∧
        Filter.Tendsto (iteratedDeriv k (g j)) Filter.atTop (nhds 0) := by
      choose! T₁ hT₁ using fun j ↦ (hk₀ j).2 k (hkk₀ j)
      exact ⟨⨆ j, T₁ j, fun j ↦ ⟨T₁ j, le_ciSup (Finite.bddAbove_range T₁) j, hT₁ j⟩⟩
    refine ⟨⌈M⌉₊ + T₀ ^ 2, g, ?_, ?_, ?_⟩ <;> norm_num
    · apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      nlinarith
    · intro j
      obtain ⟨T₁, hT₁₁, hT₁₂, hT₁₃⟩ := hM j
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (ContDiffOn.mono (hcd j)
          (Set.Ici_subset_Ici.mpr <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
      · rcases hT₁₂ with h | h
        · left
          intro x hx
          rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact h x (by nlinarith [Nat.le_ceil M, hT₀R])
          · exact uniqueDiffOn_Ici _
          · have := hcd j
            exact (this.contDiffAt
              (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
          · exact le_of_lt hx
        · right
          intro x hx
          convert h x _ using 1
          · rw [iteratedDerivWithin_eq_iteratedDeriv]
            · exact uniqueDiffOn_Ici _
            · have := hcd j
              exact (this.contDiffAt
                (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
            · exact le_of_lt hx
          · nlinarith [Nat.le_ceil M, hT₀R]
      · apply hT₁₃.congr'
        filter_upwards [Filter.eventually_gt_atTop (⌈M⌉₊ + T₀ ^ 2 : ℝ)] with x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact ((hcd j).contDiffAt
            (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
        · exact le_of_lt hx
      · refine ⟨s j, hkss j, c j * Polynomial.eval (s j) (descPochhammer ℝ k), ?_⟩
        exact hasymp j k (hkm₀ j)
    · exact fun t ht y hy ↦ hcov t (by nlinarith [Nat.le_ceil M]) y hy

lemma hasKDerivDecay_of_agree_ratio
    (g f : ℝ → ℝ) (k : ℕ) (s L T₁ : ℝ)
    (hks : s < (k : ℝ))
    (hcd : ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)))
    (hagree : ∀ x, T₁ ≤ x → g x = f x)
    (hratio : Filter.Tendsto (fun x ↦ iteratedDeriv k f x / x ^ (s - (k : ℝ)))
      Filter.atTop (nhds L)) :
    HasKDerivDecay g k := by
  obtain ⟨Tstar, hTstar⟩ :
      ∃ Tstar : ℝ, 1 ≤ Tstar ∧
        ∀ x ≥ Tstar, |iteratedDerivWithin k g (Set.Ici 1) x| ≤ (|L| + 1) * x ^ (s - k : ℝ) := by
    have h_eventually : ∃ Tstar : ℝ, ∀ x ≥ Tstar, |iteratedDeriv k f x| ≤ (|L| + 1) * x ^ (s - k : ℝ) := by
      obtain ⟨Tstar, hTstar⟩ : ∃ Tstar : ℝ, ∀ x ≥ Tstar, |(iteratedDeriv k f x) / x ^ (s - k : ℝ)| ≤ |L| + 1 :=
        Filter.eventually_atTop.mp (hratio.abs.eventually (ge_mem_nhds <| by linarith))
      refine ⟨Max.max Tstar 1, fun x hx ↦ ?_⟩
      have := hTstar x (le_trans (le_max_left _ _) hx)
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right Tstar 1]) _)] at this
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [le_max_right Tstar 1]) _)] at this
    obtain ⟨Tstar, hTstar⟩ := h_eventually
    use max Tstar (max T₁ 1) + 1
    simp only [le_add_iff_nonneg_left, le_sup_iff, zero_le_one, or_true, ge_iff_le, true_and]
    intro x hx
    have hxgt1 : (1 : ℝ) < x := by
      linarith [le_max_left Tstar (max T₁ 1), le_max_right Tstar (max T₁ 1),
        le_max_left T₁ 1, le_max_right T₁ 1]
    have hxgtT₁ : x > T₁ := by
      linarith [le_max_left Tstar (max T₁ 1), le_max_right Tstar (max T₁ 1),
        le_max_left T₁ 1, le_max_right T₁ 1]
    have h_eq : iteratedDerivWithin k g (Set.Ici 1) x = iteratedDeriv k g x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv]
      · exact uniqueDiffOn_Ici _
      · exact (hcd.contDiffAt (Ici_mem_nhds hxgt1)).of_le (by norm_num)
      · grind
    have h_eq_f : iteratedDeriv k g x = iteratedDeriv k f x := by
      apply Filter.EventuallyEq.iteratedDeriv_eq
      filter_upwards [lt_mem_nhds hxgtT₁] with y hy using hagree y hy.le
    rw [h_eq, h_eq_f]
    exact hTstar x (by linarith [le_max_left Tstar (max T₁ 1)])
  obtain ⟨M, hM⟩ :
      ∃ M : ℝ, ∀ x ∈ Set.Icc 1 Tstar, |iteratedDerivWithin k g (Set.Ici 1) x| ≤ M := by
    have h_cont : ContinuousOn (fun x ↦ iteratedDerivWithin k g (Set.Ici 1) x)
        (Set.Icc 1 Tstar) := by
      refine (hcd.continuousOn_iteratedDerivWithin ?_ ?_).mono Set.Icc_subset_Ici_self
      · norm_num
      · exact uniqueDiffOn_Ici _
    exact IsCompact.exists_bound_of_continuousOn (CompactIccSpace.isCompact_Icc) h_cont

  use max (|L| + 1) (M * Tstar ^ ((k : ℝ) - s)), (k : ℝ) - s
  refine ⟨by linarith, ?_⟩
  intro x hx
  by_cases hx' : x ≤ Tstar
  · apply le_trans (hM x ⟨hx, hx'⟩)
    rw [Real.rpow_neg (by linarith)]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM 1 ⟨by norm_num, by linarith⟩)
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hx' (by linarith)) hM0)
  · exact le_trans (le_trans (hTstar.2 x (le_of_not_ge hx'))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
      (by
        ring_nf
        norm_num)

lemma real_branches_sign_deriv_pos
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j,
          ContDiffOn ℝ (k + 1) (g j) (Set.Ici (1 : ℝ)) ∧
          ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) (g j) (Set.Ici 1) x) ∨
            (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) (g j) (Set.Ici 1) x < 0)) ∧
          Filter.Tendsto (iteratedDerivWithin k (g j) (Set.Ici 1)) Filter.atTop (nhds 0) ∧
          HasKDerivDecay (g j) k) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, k₀, hk₀, htail⟩ := real_branches_on_tail P hP_monic hP_deg hP_no_root
  refine ⟨n, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨T₀, f, hT₀, hpack, hcov⟩ := htail k hk
  have hk2 : 2 ≤ k := le_trans hk₀ hk
  have hT₀R : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  have hext : ∀ j, ∃ (T₁ : ℝ) (g : ℝ → ℝ), (T₀ : ℝ) ≤ T₁ ∧
      ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)) ∧
      ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) g (Set.Ici 1) x) ∨
        (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) g (Set.Ici 1) x < 0)) ∧
      Filter.Tendsto (iteratedDerivWithin k g (Set.Ici 1)) Filter.atTop (nhds 0) ∧
      (∀ x, T₁ ≤ x → g x = f j x) := by
    intro j
    obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact extend_to_Ici_one (f j) k hk2 (T₀ : ℝ) hT₀R hcd hsign htend
  choose T₁ g _hT₁ hcd hsign htend hagree using hext
  obtain ⟨M, hM⟩ := Finite.exists_le T₁
  set N : ℤ := max T₀ ⌈M⌉
  have hT₀N : T₀ ≤ N := le_max_left _ _
  have hNR : ∀ j, T₁ j ≤ (N : ℝ) := by
    intro j
    have h1 : T₁ j ≤ M := hM j
    have h2 : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
    have h3 : (⌈M⌉ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right T₀ ⌈M⌉
    linarith
  have hbranch_rate : ∀ j, HasKDerivDecay (g j) k := by

    intro j
    obtain ⟨-, -, -, sj, Lj, hsj, hratio⟩ := hpack j
    exact hasKDerivDecay_of_agree_ratio (g j) (f j) k sj Lj (T₁ j) hsj (hcd j)
      (hagree j) hratio
  refine ⟨N, g, le_trans hT₀ hT₀N, fun j ↦ ⟨hcd j, hsign j, htend j, hbranch_rate j⟩, ?_⟩
  intro t htN y hy
  obtain ⟨j, hj⟩ := hcov t (le_trans hT₀N htN) y hy
  refine ⟨j, ?_⟩
  have htR : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast htN
  rw [hagree j (t : ℝ) (le_trans (hNR j) htR), hj]

lemma branch_data_pos
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ))) ∧
        (∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
            StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1)) ∧
        (∀ j, HasKDerivDecay (g j) k) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, k₀, hk₀, hcore⟩ :=
    real_branches_sign_deriv_pos P hP_monic hP_deg hP_no_root
  refine ⟨n, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨T₀, g, hT₀, hpack, hcov⟩ := hcore k hk
  have hk2 : 2 ≤ k := le_trans hk₀ hk
  refine ⟨T₀, g, hT₀, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hcov⟩
  · obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact (analytic_package_of_kSucc_deriv (g j) k hk2 hcd hsign htend).1
  · obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact (analytic_package_of_kSucc_deriv (g j) k hk2 hcd hsign htend).2.1
  · obtain ⟨hcd, hsign, htend, hrate⟩ := hpack j
    exact hrate

lemma large_root_branch_data
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k : ℕ) (T₀ : ℤ) (g h : Fin n → ℝ → ℝ),
      2 ≤ k ∧ 1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ))) ∧
      (∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
          StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1)) ∧
      (∀ j, HasKDerivDecay (g j) k) ∧
      (∀ j, ContDiffOn ℝ k (h j) (Set.Ici (1 : ℝ))) ∧
      (∀ j, StrictMonoOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1) ∨
          StrictAntiOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1)) ∧
      (∀ j, HasKDerivDecay (h j) k) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) ∧
      (∀ t : ℤ, t ≤ -T₀ → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, h j (-(t : ℝ)) = (y : ℝ)) := by

  obtain ⟨n1, k1, hk1, hgcore⟩ :=
    branch_data_pos P hP_monic hP_deg hP_no_root
  obtain ⟨n2, k2, hk2, hhcore⟩ :=
    branch_data_pos (reflectT P) (reflectT_monic hP_monic)
      (by rw [reflectT_natDegree]
          exact hP_deg) (reflectT_no_root hP_no_root)

  have hkmax : 2 ≤ max k1 k2 := le_trans hk1 (le_max_left _ _)
  obtain ⟨T1, g, hT1, hg_cd, hg_mono, hg_rate, hgcov⟩ := hgcore (max k1 k2) (le_max_left _ _)
  obtain ⟨T2, h0, hT2, hh_cd, hh_mono, hh_rate, hhcov⟩ := hhcore (max k1 k2) (le_max_right _ _)

  refine ⟨n1 + n2, max k1 k2, max T1 T2,
    Fin.append g (fun _ ↦ dummyBranch),
    Fin.append (fun _ : Fin n1 ↦ dummyBranch) h0,
    hkmax, le_trans hT1 (le_max_left _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_cd j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).1
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_mono j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).2.1
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_rate j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).2.2.2
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).1
    · rw [Fin.append_right]
      exact hh_cd j
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).2.1
    · rw [Fin.append_right]
      exact hh_mono j
  ·
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).2.2.2
    · rw [Fin.append_right]
      exact hh_rate j
  ·
    intro t ht y hy
    obtain ⟨j, hj⟩ := hgcov t (le_trans (le_max_left _ _) ht) y hy
    refine ⟨Fin.castAdd n2 j, ?_⟩
    rw [Fin.append_left]
    exact hj
  ·
    intro t ht y hy
    have hs : ((reflectT P).map (Polynomial.evalRingHom (-t))).IsRoot y := by
      have h := reflectT_evalRingHom P (-t)
      rw [neg_neg] at h
      rw [Polynomial.IsRoot, h]
      exact hy
    have hts : T2 ≤ -t := le_trans (le_max_right _ _) (by linarith [ht] : max T1 T2 ≤ -t)
    obtain ⟨j, hj⟩ := hhcov (-t) hts y hs
    refine ⟨Fin.natAdd n1 j, ?_⟩
    rw [Fin.append_right]
    have : ((-t : ℤ) : ℝ) = -(t : ℝ) := by
      push_cast
      ring
    rw [this] at hj
    exact hj

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerPuiseuxLocus.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

lemma int_root_locus_large_cover
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T : Fin n → ℕ → Set ℤ),
      (∀ N : ℕ,
        ({t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
          Set.Icc (-(N : ℤ)) (N : ℤ)) ⊆ ⋃ j, T j N) ∧
      (∀ (j : Fin n) (N : ℕ), (T j N).Finite) ∧
      (∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
          (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  obtain ⟨n, k, T₀, g, h, hk, hT₀, hg_cd, hg_mono, hg_rate, hh_cd, hh_mono, hh_rate,
      hcov_pos, hcov_neg⟩ := large_root_branch_data P hP_monic hP_deg hP_no_root
  obtain ⟨hAfin, hAsub⟩ := pos_branches_cover_sublinear n k hk g hg_cd hg_mono hg_rate
  obtain ⟨hBfin, hBsub⟩ := neg_branches_cover_sublinear n k hk h hh_cd hh_mono hh_rate
  set S : ℕ → Set ℤ := fun N ↦
    {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)
  set A : ℕ → Set ℤ := fun N ↦ posBranchesUnion n g N
  set B : ℕ → Set ℤ := fun N ↦ negBranchesUnion n h N
  set D : ℕ → Set ℤ := fun N ↦ S N ∩ Set.Icc (-(T₀ - 1 : ℤ)) (T₀ - 1 : ℤ)
  have hDfin : ∀ N, (D N).Finite := by
    exact fun N ↦ Set.Finite.subset (Set.finite_Icc _ _) fun x hx ↦ hx.2
  have hDsub : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
    (Set.ncard (D N) : ℝ) ≤ C * (N : ℝ) ^ α := by
      apply ncard_inter_Icc_sublinear (-(T₀ - 1)) (T₀ - 1) D (fun N ↦ Set.inter_subset_right)
  have hcov : ∀ N, S N ⊆ A N ∪ B N ∪ D N := by
    intro N t ht
    rcases ht with ⟨⟨y, hy₁, hy₂⟩, ht₁, ht₂⟩
    by_cases h : t ≤ -T₀ <;> by_cases h' : t ≥ T₀ <;> simp_all
    · linarith
    · refine Or.inl <| Or.inr <| Set.mem_iUnion.mpr ?_
      obtain ⟨j, hj⟩ := hcov_neg t h y hy₂
      have hnt1 : (1 : ℝ) ≤ -t := by
        have : (1 : ℤ) ≤ -t := by linarith
        exact_mod_cast this
      have hntN : (-t : ℝ) ≤ N := by
        have : -t ≤ (N : ℤ) := by linarith
        exact_mod_cast this
      exact ⟨j, Set.mem_setOf.mpr ⟨by linarith, by linarith, ⟨y, hj⟩⟩⟩
    · obtain ⟨j, hj⟩ := hcov_pos t h' y hy₂
      refine Or.inl <| Or.inl <| Set.mem_iUnion.mpr ⟨j, ⟨?_, by norm_cast, ⟨y, hj⟩⟩⟩
      norm_cast
      linarith
    · exact Or.inr ⟨⟨⟨y, hy₁, hy₂⟩, ht₁, ht₂⟩, ⟨by linarith, by linarith⟩⟩
  exact three_cover S A B D hcov hAfin hBfin hDfin hAsub hBsub hDsub

lemma int_root_locus_large_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by

  obtain ⟨n, T, hcover, hTfin, hsub⟩ :=
    int_root_locus_large_cover P hP_monic hP_deg hP_no_root
  exact sublinear_finite_cover
    (fun N ↦ {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧
        (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
    T hcover hTfin hsub

lemma int_root_locus_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨Cs, hCs, hsmall⟩ := int_root_locus_small_sublinear P hP_no_root
  obtain ⟨Cl, αl, hCl, hαl, hαl', hlarge⟩ :=
    int_root_locus_large_sublinear P hP_monic hP_deg hP_no_root
  refine ⟨Cs + Cl, max (1/2) αl, by positivity, le_trans (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hαl', ?_⟩
  intro N hN
  set A := {t : ℤ | ∃ y : ℤ, y ^ 2 ≤ (N : ℤ) ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ) with hA
  set B := {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ) with hB
  have hsub : ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)) ⊆ A ∪ B := by
    rintro t ⟨⟨y, hy⟩, ht⟩
    rcases le_or_gt (y ^ 2) (N : ℤ) with h | h
    · exact Or.inl ⟨⟨y, h, hy⟩, ht⟩
    · exact Or.inr ⟨⟨y, h, hy⟩, ht⟩
  have hAfin : A.Finite := (Set.finite_Icc _ _).inter_of_right _
  have hBfin : B.Finite := (Set.finite_Icc _ _).inter_of_right _
  have hcard : (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
    have h1 : Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hsub (hAfin.union hBfin)
    have h2 : (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    exact_mod_cast le_trans h1 h2
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  calc (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ)
      ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := hcard
    _ ≤ Cs * (N:ℝ) ^ (1/2:ℝ) + Cl * (N:ℝ) ^ αl := add_le_add (hsmall N hN) (hlarge N hN)
    _ ≤ Cs * (N:ℝ) ^ (max (1/2) αl) + Cl * (N:ℝ) ^ (max (1/2) αl) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)) hCs.le
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)) hCl.le
    _ = (Cs + Cl) * (N:ℝ) ^ (max (1/2) αl) := by ring

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerPuiseuxDensity.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial ResolventConstruction

lemma FmapToRatFunc_irreducible
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F) :
    Irreducible (F.map toRatFunc) := by

  set fQ : Polynomial (Polynomial ℚ) := F.map (mapRingHom (Int.castRingHom ℚ))

  have hfQ_irr : Irreducible fQ := by

    have hF_irr_iff_fQ_irr : Irreducible F ↔
        Irreducible (F.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) := by
      apply Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
      assumption
    have h_iso_equiv : ∃ (φ : FractionRing (Polynomial ℤ) ≃+* FractionRing (Polynomial ℚ)),
        ∀ x : Polynomial ℤ, φ (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) =
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
            (Polynomial.map (Int.castRingHom ℚ) x) := by
      have h_iso_hom : ∃ (φ : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ)),
          ∀ x : Polynomial ℤ, φ (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) =
            algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
              (Polynomial.map (Int.castRingHom ℚ) x) := by
        have h_iso_base : ∃ (φ : Polynomial ℤ →+* FractionRing (Polynomial ℚ)),
            ∀ x : Polynomial ℤ, φ x =
              algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
                (Polynomial.map (Int.castRingHom ℚ) x) := by
          exact ⟨RingHom.comp (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))
            (Polynomial.mapRingHom (Int.castRingHom ℚ)), fun x ↦ rfl⟩
        obtain ⟨φ, hφ⟩ := h_iso_base
        have h_iso_lift : ∃ (φ' : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ)),
            ∀ x : Polynomial ℤ,
              φ' (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) x) = φ x := by
          have h_iso_nz : ∀ x : Polynomial ℤ, x ≠ 0 → φ x ≠ 0 := by
            simp_all [Polynomial.ext_iff]
          have hinj : Function.Injective φ := fun x y hxy ↦
            Classical.not_not.1 fun h ↦
              h_iso_nz (x - y) (sub_ne_zero_of_ne h) <| by simpa [sub_eq_zero] using hxy
          exact ⟨IsFractionRing.lift hinj, fun x ↦ by simp⟩
        simp_all
      obtain ⟨φ, hφ⟩ := h_iso_hom
      have h_iso_bijective : Function.Bijective φ := by
        have h_iso_surj : Function.Surjective φ := by
          intro x
          obtain ⟨p, q, hq, rfl⟩ :=
            IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ)) x

          obtain ⟨d, hd⟩ : ∃ d : ℕ, d > 0 ∧ ∀ i ∈ p.1.support ∪ p.2.val.support,
              (d * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ∧
                (d * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := by

            have hd_exists : ∀ i ∈ p.1.support ∪ p.2.val.support, ∃ d : ℕ, d > 0 ∧
                (d * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ∧
                  (d * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := by
              intro i hi
              obtain ⟨d1, hd1⟩ : ∃ d1 : ℕ, d1 > 0 ∧ (d1 * p.1.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) :=
                ⟨p.1.coeff i |> Rat.den, Nat.cast_pos.mpr (Rat.pos _),
                  ⟨p.1.coeff i |> Rat.num, by simp [mul_comm]⟩⟩
              obtain ⟨d2, hd2⟩ : ∃ d2 : ℕ, d2 > 0 ∧ (d2 * p.2.val.coeff i : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) :=
                ⟨p.2.val.coeff i |> Rat.den, Nat.cast_pos.mpr (Rat.pos _),
                  ⟨p.2.val.coeff i |> Rat.num, by simp [mul_comm]⟩⟩
              use d1 * d2
              simp [hd1, hd2]
              refine ⟨?_, ?_⟩
              · obtain ⟨y, hy⟩ := hd1.2
                refine ⟨y * d2, ?_⟩
                push_cast
                linear_combination hy * d2
              · obtain ⟨y, hy⟩ := hd2.2
                refine ⟨y * d1, ?_⟩
                push_cast
                linear_combination hy * d1
            choose! d hd using hd_exists
            use ∏ i ∈ p.1.support ∪ p.2.val.support, d i
            simp_all
            intro i hi
            specialize hd i hi
            simp_all [Finset.prod_eq_prod_diff_singleton_mul
              (show i ∈ p.1.support ∪ (p.2 : Polynomial ℚ).support by simp_all)]
            refine ⟨?_, ?_⟩
            · obtain ⟨y, hy⟩ := hd.2.1
              refine ⟨y * ∏ i ∈ (p.1.support ∪ (p.2 : Polynomial ℚ).support) \ { i }, d i, ?_⟩
              push_cast
              rw [hy]
              ring
            · obtain ⟨y, hy⟩ := hd.2.2
              refine ⟨y * ∏ i ∈ (p.1.support ∪ (p.2 : Polynomial ℚ).support) \ { i }, d i, ?_⟩
              push_cast
              rw [hy]
              ring

          obtain ⟨p', hp'⟩ : ∃ p' : Polynomial ℤ,
              Polynomial.map (Int.castRingHom ℚ) p' = Polynomial.C (d : ℚ) * p.1 := by
            choose! f hf using fun i hi ↦ hd.2 i hi |>.1
            use ∑ i ∈ p.1.support, f i • Polynomial.X ^ i
            ext i
            by_cases hi : i ∈ p.1.support <;> simp_all
          obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℤ,
              Polynomial.map (Int.castRingHom ℚ) q' = Polynomial.C (d : ℚ) * p.2.val := by
            choose! f hf using fun i hi ↦ hd.2 i hi |>.2
            use ∑ i ∈ p.2.val.support, f i • Polynomial.X ^ i
            ext i
            simp
            simp_all
          use algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) p' *
            (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) q')⁻¹
          simp_all [mul_assoc, mul_comm, mul_left_comm]
          rw [← mul_assoc, mul_inv_cancel₀ (by
            norm_cast
            linarith), one_mul, div_eq_mul_inv]
        exact ⟨RingHom.injective φ, h_iso_surj⟩
      exact ⟨RingEquiv.ofBijective φ h_iso_bijective, hφ⟩
    obtain ⟨φ, hφ⟩ := h_iso_equiv
    have h_iso_map_iff : Irreducible (F.map (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))) ↔
        Irreducible (F.map (mapRingHom (Int.castRingHom ℚ)) |>
          Polynomial.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
      have h_iso_map_gen : ∀ p : Polynomial (FractionRing (Polynomial ℤ)), Irreducible p ↔
          Irreducible (p.map (φ : FractionRing (Polynomial ℤ) →+* FractionRing (Polynomial ℚ))) := by
        intro p
        constructor
        · intro hp
          constructor
          · intro h
            have := hp.1
            simp_all [Polynomial.isUnit_iff_degree_eq_zero]
          · intro a b hab
            have h_iso_factor : p =
                (a.map (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) *
                  (b.map (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) := by
              convert congr_arg (Polynomial.map
                (φ.symm : FractionRing (Polynomial ℚ) →+* FractionRing (Polynomial ℤ))) hab using 1
              · simp [Polynomial.map_map]
              · rw [Polynomial.map_mul]
            have := hp.2 h_iso_factor
            simp_all [Polynomial.isUnit_iff_degree_eq_zero]
        · intro hp
          rw [irreducible_iff] at *
          simp_all [Polynomial.isUnit_iff_degree_eq_zero]
          intro a b hab
          specialize hp
          have := hp.2 (show map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) p =
            map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) a *
              map (φ : FractionRing ℤ[X] →+* FractionRing ℚ[X]) b by
                rw [← Polynomial.map_mul, ← hab])
          simp_all
      convert h_iso_map_gen _ using 2
      ext
      simp [hφ]
    have h_iso_map_desc : Irreducible (F.map (mapRingHom (Int.castRingHom ℚ)) |>
        Polynomial.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) →
          Irreducible (F.map (mapRingHom (Int.castRingHom ℚ))) := by
      convert Polynomial.Monic.irreducible_of_irreducible_map
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) _ _ using 1
      exact hF_monic.map _
    grind

  have hfQ_map_irr : Irreducible (fQ.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
    apply irreducible_over_ratFunc
    · exact hF_monic.map _
    · exact hfQ_irr
  convert hfQ_map_irr using 1
  rw [Polynomial.map_map]
  trivial

lemma resolvent_exists
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < F.natDegree) :
    ∃ P : Polynomial (Polynomial ℤ), P.Monic ∧ 2 ≤ P.natDegree ∧
      (∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) ∧
      (∀ t : ℤ, (∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (F.map (Polynomial.evalRingHom t))) →
        ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y) := by
  classical

  set K := FractionRing (Polynomial ℚ) with hK
  set f : Polynomial K := F.map toRatFunc with hf
  have hf_monic : f.Monic := hF_monic.map _
  have hFK_irr : Irreducible f := FmapToRatFunc_irreducible F hF_monic hF_irr

  have htr_inj : Function.Injective (toRatFunc) := by
    unfold toRatFunc
    exact (FaithfulSMul.algebraMap_injective (Polynomial ℚ) K).comp
      (Polynomial.map_injective _ (Int.cast_injective))
  have hf_deg : f.natDegree = F.natDegree := by
    rw [hf]
    exact natDegree_map_eq_of_injective htr_inj F

  set L := f.SplittingField with hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hsplitsL : (f.map (algebraMap K L)).Splits := SplittingField.splits f
  have hcardL : (f.map (algebraMap K L)).roots.card = f.natDegree := by
    have hspl : (f.map (algebraMap K L)).Splits := SplittingField.splits f
    exact (hspl.natDegree_eq_card_roots).symm.trans
      (natDegree_map_eq_of_injective (algebraMap K L).injective f)

  obtain ⟨lam, hlam⟩ :=
    exists_generic_lam f hFK_irr hf_monic hcardL k hk (hf_deg ▸ hk')

  obtain ⟨P, hP_monic, hP_deg, hP_id⟩ := exists_resolvent_poly F hF_monic k lam
  refine ⟨P, hP_monic, ?_, ?_, ?_⟩
  ·
    rw [hP_deg]
    exact two_le_natDegree_choose hk hk'
  ·
    intro a haroot
    set evL : Polynomial ℤ →+* L := (algebraMap K L).comp toRatFunc with hevL
    have hmapL : F.map evL = f.map (algebraMap K L) := by
      rw [hevL, ← map_map, ← hf]
    have hdegL : (F.map evL).natDegree = F.natDegree := by
      rw [hmapL, natDegree_map_eq_of_injective (algebraMap K L).injective, hf_deg]
    have hcardL' : (F.map evL).roots.card = F.natDegree := by
      rw [hmapL, hcardL, hf_deg]
    have hPevL := hP_id evL hdegL hcardL'

    have hroot_L : (P.map evL).IsRoot (algebraMap K L a) := by
      have hmapP : P.map evL = (P.map toRatFunc).map (algebraMap K L) := by
        rw [hevL, ← map_map]
      unfold Polynomial.IsRoot
      rw [hmapP, eval_map, eval₂_at_apply]
      simp only [← hf] at *
      rw [show (P.map toRatFunc).eval a = 0 from haroot, map_zero]
    rw [hPevL] at hroot_L
    obtain ⟨s, hs_mem, hs_eq⟩ := exists_mem_of_isRoot_resolventProduct k lam _ hroot_L
    rw [hmapL] at hs_mem
    exact hlam s hs_mem ⟨a, hs_eq.symm⟩
  ·
    rintro t ⟨g, hg_deg, hg_monic, hg_dvd⟩
    set evC : Polynomial ℤ →+* ℂ := (Int.castRingHom ℂ).comp (Polynomial.evalRingHom t) with hevC
    have hmapC : F.map evC = (F.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ) := by
      rw [hevC, ← map_map]
    have hFt_monic : (F.map (Polynomial.evalRingHom t)).Monic := hF_monic.map _
    have hdegC : (F.map evC).natDegree = F.natDegree := by
      rw [hmapC, hFt_monic.natDegree_map, hF_monic.natDegree_map]
    have hsplitC : (F.map evC).Splits := IsAlgClosed.splits _
    have hcardC : (F.map evC).roots.card = F.natDegree := by
      exact (hsplitC.natDegree_eq_card_roots).symm.trans hdegC
    have hPevC := hP_id evC hdegC hcardC

    set gC : Polynomial ℂ := g.map (Int.castRingHom ℂ) with hgC
    have hgC_monic : gC.Monic := hg_monic.map _
    have hgC_dvd : gC ∣ F.map evC := by
      rw [hmapC]
      exact Polynomial.map_dvd _ hg_dvd
    have hFmapC_ne : F.map evC ≠ 0 := by
      rw [hmapC]
      exact (hFt_monic.map (Int.castRingHom ℂ)).ne_zero
    have hgC_card : gC.roots.card = k := by
      have hspl : gC.Splits := by
        have := hgC_dvd
        exact hsplitC.of_dvd hFmapC_ne this
      rw [(hspl.natDegree_eq_card_roots).symm, hgC, hg_monic.natDegree_map, hg_deg]
    have hgC_le : gC.roots ≤ (F.map evC).roots := Polynomial.roots.le_of_dvd hFmapC_ne hgC_dvd
    have hgC_mem : gC.roots ∈ (F.map evC).roots.powersetCard k :=
      Multiset.mem_powersetCard.mpr ⟨hgC_le, hgC_card⟩
    have hroot := isRoot_resolventProduct_of_mem k lam (F.map evC).roots hgC_mem
    rw [← hPevC] at hroot

    have hg_card' : (g.map (Int.castRingHom ℂ)).roots.card = g.natDegree := by
      rw [← hgC, hgC_card, hg_deg]
    obtain ⟨y, hy⟩ :=
      wval_roots_map_mem_range (Int.castRingHom ℂ) g hg_monic hg_card' k lam
    refine ⟨y, ?_⟩

    have hmapPC : P.map evC = (P.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ) := by
      rw [hevC, ← map_map]
    have : ((P.map (Polynomial.evalRingHom t)).map (Int.castRingHom ℂ)).IsRoot (wval k lam gC.roots) := by
      rw [← hmapPC]
      exact hroot
    unfold Polynomial.IsRoot at this ⊢
    rw [hgC, ← hy, eval_map, eval₂_at_apply] at this
    have h2 : ((eval y (map (evalRingHom t) P) : ℤ) : ℂ) = 0 := this
    exact_mod_cast h2

lemma int_factor_locus_sublinear
    (F : Polynomial (Polynomial ℤ))
    (hF_monic : F.Monic) (hF_irr : Irreducible F)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < F.natDegree) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (F.map (Polynomial.evalRingHom t))} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by

  obtain ⟨P, hP_monic, hP_deg, hP_no_root, hP_trace⟩ :=
    resolvent_exists F hF_monic hF_irr k hk hk'

  obtain ⟨C, α, hC, hα, hα', hbound⟩ :=
    int_root_locus_sublinear P hP_monic hP_deg hP_no_root
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩

  have hsub :
      ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (F.map (Polynomial.evalRingHom t))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
        ⊆ ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
          Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    rintro t ⟨htmem, htIcc⟩
    exact ⟨hP_trace t htmem, htIcc⟩
  refine le_trans ?_ (hbound N hN)
  exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).inter_of_right _)

lemma dorge_density_estimate
    (f : Polynomial (Polynomial ℚ))
    (hf_irr : Irreducible f) (hf_monic : f.Monic)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k < f.natDegree) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧
        g ∣ (f.map (Polynomial.evalRingHom (↑t : ℚ)))} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by

  obtain ⟨F, hF_monic, hF_deg, hF_irr, hF_factor⟩ :=
    integral_model_exists f hf_irr hf_monic
  have hf_deg2 : 2 ≤ f.natDegree := lt_of_le_of_lt hk hk'

  obtain ⟨C, α, hC, hα, hα', hbound⟩ :=
    int_factor_locus_sublinear F hF_monic hF_irr k hk (hF_deg ▸ hk')
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩

  have hsub :
      ({t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (f.map (Polynomial.evalRingHom (↑t : ℚ)))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
        ⊆ ({t : ℤ | ∃ g : Polynomial ℤ, g.natDegree = k ∧ g.Monic ∧
          g ∣ (F.map (Polynomial.evalRingHom t))} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    rintro t ⟨htmem, htIcc⟩
    exact ⟨hF_factor t k hk htmem, htIcc⟩
  refine le_trans ?_ (hbound N hN)
  exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).inter_of_right _)

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/DorgeBauerPuiseux.lean in AxiomMath/LeanEval-solutions. -/
section


end


/- Adapted from Arithmetic/HilbertQ/Dorge/MonicAssociate.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial

def monicAssociate (f : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  ∑ i ∈ Finset.range f.natDegree,
    Polynomial.C (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)) *
      Polynomial.X ^ i
  + Polynomial.X ^ f.natDegree

lemma monicAssociate_monic (f : Polynomial (Polynomial ℚ)) (_hf : f.natDegree ≥ 1) :
    (monicAssociate f).Monic := by
  erw [Polynomial.Monic.def, Polynomial.leadingCoeff_add_of_degree_lt] <;>
    norm_num [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
  intros
  simp only [ge_iff_le, Finset.mem_range, Finset.mem_antidiagonal, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero, ite_eq_right_iff, mul_eq_zero] at *
  intro h
  refine Or.inr (Polynomial.coeff_eq_zero_of_natDegree_lt ?_)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_C]
  norm_num
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp ‹_ ∈ Finset.HasAntidiagonal.antidiagonal m›
  omega

lemma monicAssociate_natDegree (f : Polynomial (Polynomial ℚ)) (hf : f.natDegree ≥ 1) :
    (monicAssociate f).natDegree = f.natDegree := by
  rw [monicAssociate, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · norm_num
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) (Finset.sup_lt_iff ?_ |>.2 ?_)
    · simp_all only [ge_iff_le, Nat.bot_eq_zero, natDegree_pow, natDegree_X, mul_one]; exact hf
    · intro b hb
      by_cases h : f.coeff b = 0 <;> by_cases h' : f.leadingCoeff = 0 <;> simp_all [Polynomial.natDegree_mul']
      linarith

lemma monicAssociate_comp_identity (f : Polynomial (Polynomial ℚ)) (hf : f.natDegree ≥ 1) :
    (monicAssociate f).comp (Polynomial.C f.leadingCoeff * Polynomial.X) =
    Polynomial.C (f.leadingCoeff ^ (f.natDegree - 1)) * f := by
  unfold monicAssociate
  refine Polynomial.funext fun x ↦ ?_
  simp [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [Polynomial.eval_eq_sum_range]
  simp [Finset.sum_range_succ, mul_pow, mul_assoc, mul_comm, mul_left_comm]
  simp [mul_add, mul_assoc, mul_comm, Finset.mul_sum, ← pow_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show f.leadingCoeff ^ (f.natDegree - 1) =
        f.leadingCoeff ^ i * f.leadingCoeff ^ (f.natDegree - 1 - i) by
      rw [← pow_add, add_tsub_cancel_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]]
    ring
  · have hpow : f.leadingCoeff ^ f.natDegree
        = f.leadingCoeff * f.leadingCoeff ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hf]
    rw [hpow]
    ring

lemma monicAssociate_irreducible (f : Polynomial (Polynomial ℚ))
    (hf_irr : Irreducible f) (hf_deg : f.natDegree ≥ 2) :
    Irreducible (monicAssociate f) := by
  have hf1 : f.natDegree ≥ 1 := by linarith
  have h_monic : (monicAssociate f).Monic := monicAssociate_monic f hf1
  set φ := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  have h_map_irr : Irreducible (Polynomial.map φ f) := by
    have h_prim : Polynomial.IsPrimitive f := by
      grind only [Irreducible.isPrimitive]
    exact (IsPrimitive.irreducible_iff_irreducible_map_fraction_map h_prim).mp hf_irr
  have h_scaled_irr : Irreducible (Polynomial.C (φ f.leadingCoeff ^ (f.natDegree - 1))
      * Polynomial.map φ f) := by
    rw [irreducible_mul_iff]
    refine Or.inr ⟨h_map_irr, ?_⟩
    apply Polynomial.isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    apply pow_ne_zero
    simp_all only [ge_iff_le, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff, leadingCoeff_eq_zero, φ]
    apply Aesop.BuiltinRules.not_intro
    intro a
    subst a
    simp_all only [not_irreducible_zero]
  have h_comp_irr : Irreducible (Polynomial.comp (Polynomial.map φ (monicAssociate f))
      (Polynomial.C (φ f.leadingCoeff) * Polynomial.X)) := by
    convert h_scaled_irr using 1
    convert congr_arg (Polynomial.map φ) (monicAssociate_comp_identity f hf1) using 1 <;>
      norm_num [Polynomial.map_comp]
  have h_irred_g : Irreducible ((monicAssociate f).map φ) := by
    constructor
    · intro h
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      simp_all
    · intro a b hab
      have h_comp : Polynomial.comp (Polynomial.map φ (monicAssociate f))
          (Polynomial.C (φ f.leadingCoeff) * Polynomial.X)
          = Polynomial.comp a (Polynomial.C (φ f.leadingCoeff) * Polynomial.X)
            * Polynomial.comp b (Polynomial.C (φ f.leadingCoeff) * Polynomial.X) := by
        rw [hab, Polynomial.mul_comp]
      have := h_comp_irr.2 h_comp
      rcases this with (h | h) <;> have := Polynomial.natDegree_eq_zero_of_isUnit h <;>
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul'] at this <;> norm_num at *
      · rw [Polynomial.eq_C_of_natDegree_eq_zero this] at h ⊢
        simp_all
      · simp_all only [mul_comp, FaithfulSMul.algebraMap_eq_zero_iff, leadingCoeff_eq_zero, φ]; apply Aesop.BuiltinRules.not_intro; intro a_1; subst a_1; simp_all only [not_irreducible_zero]
      · rw [Polynomial.eq_C_of_natDegree_eq_zero this] at h ⊢
        simp_all
      · simp_all only [mul_comp, FaithfulSMul.algebraMap_eq_zero_iff, leadingCoeff_eq_zero, φ]; apply Aesop.BuiltinRules.not_intro; intro a_1; subst a_1; simp_all only [not_irreducible_zero]
  exact (Polynomial.Monic.isPrimitive h_monic).irreducible_iff_irreducible_map_fraction_map.mpr
    h_irred_g

lemma monicAssociate_specialize_iff (f : Polynomial (Polynomial ℚ))
    (hf_deg : f.natDegree ≥ 1) (t : ℤ)
    (ht : Polynomial.eval (t : ℚ) f.leadingCoeff ≠ 0) :
    Irreducible ((monicAssociate f).map (Polynomial.evalRingHom (t : ℚ))) ↔
    Irreducible (f.map (Polynomial.evalRingHom (t : ℚ))) := by
  set c := eval (t : ℚ) f.leadingCoeff
  constructor <;> intro h
  ·
    have h_identity : (map (evalRingHom (t : ℚ)) (monicAssociate f)).comp
        (Polynomial.C c * Polynomial.X)
        = Polynomial.C (c ^ (f.natDegree - 1)) * (map (evalRingHom (t : ℚ)) f) := by
      have hc : c = eval (t : ℚ) f.leadingCoeff := rfl
      convert congr_arg (Polynomial.map (Polynomial.evalRingHom (t : ℚ)))
        (monicAssociate_comp_identity f hf_deg) using 1 <;> simp [Polynomial.map_comp, hc]
    have h_g_irr : Irreducible ((map (evalRingHom (t : ℚ)) (monicAssociate f)).comp
        (Polynomial.C c * Polynomial.X)) := by
      constructor
      · intro H
        have := Polynomial.natDegree_eq_zero_of_isUnit H
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul'] at this <;> simp_all
        rw [Polynomial.eq_C_of_natDegree_eq_zero this] at h
        have := h.1
        simp_all
      · intro a b hab
        have h_factor : (map (evalRingHom (t : ℚ)) (monicAssociate f))
            = (a.comp (Polynomial.C c⁻¹ * Polynomial.X))
              * (b.comp (Polynomial.C c⁻¹ * Polynomial.X)) := by
          convert congr_arg (Polynomial.comp · (Polynomial.C c⁻¹ * Polynomial.X)) hab using 1 <;>
            norm_num [Polynomial.comp_assoc]
          rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ht, Polynomial.C_1, one_mul,
            Polynomial.comp_X]
        have := h.isUnit_or_isUnit h_factor
        have ha : a ≠ 0 := fun h ↦ by simp_all
        have hb : b ≠ 0 := fun h ↦ by simp_all
        simp_all [Polynomial.isUnit_iff_degree_eq_zero]
        have hac : a.comp (C c⁻¹ * X) ≠ 0 := fun h ↦ by simp_all
        have hbc : b.comp (C c⁻¹ * X) ≠ 0 := fun h ↦ by simp_all
        simp_all [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb]
        simp_all [Polynomial.degree_eq_natDegree hac, Polynomial.degree_eq_natDegree hbc]
        simp_all [Polynomial.natDegree_comp, Polynomial.natDegree_mul']
    rw [h_identity, irreducible_mul_iff] at h_g_irr
    exact h_g_irr.resolve_left
      (fun ⟨h₁, h₂⟩ ↦ absurd h₁ (Polynomial.not_irreducible_C _)) |>.1
  ·
    have h_identity : (Polynomial.map (evalRingHom (t : ℚ)) (monicAssociate f)).comp
        (Polynomial.C c * Polynomial.X)
        = Polynomial.C (c ^ (f.natDegree - 1)) * (Polynomial.map (evalRingHom (t : ℚ)) f) := by
      have hc : c = eval (t : ℚ) f.leadingCoeff := rfl
      convert congr_arg (Polynomial.map (evalRingHom (t : ℚ)))
        (monicAssociate_comp_identity f hf_deg) using 1 <;> simp [Polynomial.map_comp, hc]

    have h_div : Irreducible ((Polynomial.map (evalRingHom (t : ℚ)) (monicAssociate f)).comp
        (Polynomial.C c * Polynomial.X)) := by
      rw [h_identity, irreducible_mul_iff]
      exact Or.inr ⟨h, Polynomial.isUnit_C.mpr <| isUnit_iff_ne_zero.mpr <| pow_ne_zero _ ht⟩
    have h_reduce : ∀ {p : Polynomial ℚ}, Irreducible (p.comp (Polynomial.C c * Polynomial.X))
        → Irreducible p := by
      intro p hp
      constructor
      · intro H
        have := Polynomial.degree_eq_zero_of_isUnit H
        rw [Polynomial.eq_C_of_degree_eq_zero this] at hp
        simp at hp
        exact absurd hp (Polynomial.not_irreducible_C _)
      · intro a b hab
        have ha : a ≠ 0 := fun h ↦ by simp_all
        have hb : b ≠ 0 := fun h ↦ by simp_all
        have := hp.2 (show p.comp (C c * X)
            = (a.comp (C c * X)) * (b.comp (C c * X)) by rw [hab, Polynomial.mul_comp])
        simp_all [Polynomial.isUnit_iff_degree_eq_zero]
        have hac : a.comp (C c * X) ≠ 0 := fun h ↦ by simp_all
        have hbc : b.comp (C c * X) ≠ 0 := fun h ↦ by simp_all
        simp_all [Polynomial.degree_eq_natDegree ha, Polynomial.degree_eq_natDegree hb]
        simp_all [Polynomial.degree_eq_natDegree hac, Polynomial.degree_eq_natDegree hbc,
          Polynomial.natDegree_comp, Polynomial.natDegree_mul']
    exact h_reduce h_div

lemma leadingCoeff_roots_finite (f : Polynomial (Polynomial ℚ))
    (hf : f.leadingCoeff ≠ 0) :
    Set.Finite {t : ℤ | Polynomial.eval (t : ℚ) f.leadingCoeff = 0} := by

  have h_fTA : Set.Finite {t : ℚ | Polynomial.eval t f.leadingCoeff = 0} := by
    apply Set.Finite.subset f.leadingCoeff.roots.toFinset.finite_toSet
    intro x hx
    simp_all
  apply Set.Finite.subset (h_fTA.preimage ?_) fun x hx ↦ hx
  intro t _ t' _ h
  simp_all

end KLOS.HilbertQ

end

end


/- Adapted from Arithmetic/HilbertQ/Dorge/HilbertIrreducibility.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

namespace KLOS.HilbertQ

open _root_.Polynomial

def specialize (f : Polynomial (Polynomial ℚ)) (t : ℤ) : Polynomial ℚ :=
  f.map (Polynomial.evalRingHom (↑t : ℚ))

theorem hilbert_irreducibility_monic (f : Polynomial (Polynomial ℚ))
    (hf : Irreducible f) (hf_monic : f.Monic) (hf_deg : 2 ≤ f.natDegree) :
    Set.Infinite {t : ℤ | Irreducible (specialize f t)} := by
  refine Set.Infinite.mono (s := Set.univ \ ⋃ k ∈ Finset.Ico 1 f.natDegree,
    { t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t }) ?_ ?_
  · intro t ht
    simp [specialize] at ht ⊢
    constructor
    · intro h
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] at this <;> simp_all
    · intro a b hab
      contrapose! ht
      simp_all [Polynomial.isUnit_iff_degree_eq_zero]

      have ha_deg : 1 ≤ a.natDegree := by
        by_cases ha : a = 0 <;> simp_all [Polynomial.degree_eq_natDegree]
        · rw [Polynomial.ext_iff] at hab
          specialize hab (Polynomial.natDegree f)
          simp_all [Polynomial.coeff_map]
        · exact Nat.pos_of_ne_zero ht.1
      have hb_deg : 1 ≤ b.natDegree := by
        by_cases hb : b = 0 <;> simp_all [Polynomial.degree_eq_natDegree]
        · replace hab := congr_arg (fun p ↦ p.coeff (Polynomial.natDegree f)) hab
          simp_all [Polynomial.coeff_map]
        · exact Nat.pos_of_ne_zero ht.2
      refine ⟨Polynomial.C (a.leadingCoeff) ⁻¹ * a, ?_, ?_, ?_, ?_⟩
      · rw [Polynomial.natDegree_C_mul]
        · simp_all only
        · simp_all only [ne_eq, inv_eq_zero, leadingCoeff_eq_zero]
          obtain ⟨left, right⟩ := ht
          apply Aesop.BuiltinRules.not_intro
          intro a_1
          subst a_1
          simp_all only [zero_mul, natDegree_zero, nonpos_iff_eq_zero, one_ne_zero]
      · rw [Polynomial.natDegree_C_mul] <;> norm_num [ha_deg, hb_deg]
        · have := congr_arg Polynomial.natDegree hab
          rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] at this <;> norm_num at this ⊢
          · rw [this, Polynomial.natDegree_mul']
            · omega
            · have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha_deg
              have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb_deg
              exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)
                (Polynomial.leadingCoeff_ne_zero.mpr hb0)
          · simp_all
        · obtain ⟨left, right⟩ := ht
          apply Aesop.BuiltinRules.not_intro
          intro a_1
          subst a_1
          simp_all only [zero_mul, natDegree_zero, nonpos_iff_eq_zero, one_ne_zero]
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀]
        simp_all only [ne_eq, leadingCoeff_eq_zero]
        obtain ⟨left, right⟩ := ht
        apply Aesop.BuiltinRules.not_intro
        intro a_1
        subst a_1
        simp_all only [zero_mul, natDegree_zero, nonpos_iff_eq_zero, one_ne_zero]
      · refine ⟨Polynomial.C a.leadingCoeff * b, ?_⟩
        ring_nf
        rw [mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (by simp_all only [ne_eq, leadingCoeff_eq_zero]; obtain ⟨left, right⟩ := ht; apply Aesop.BuiltinRules.not_intro; intro a_1; subst a_1; simp_all only [zero_mul, natDegree_zero, nonpos_iff_eq_zero, one_ne_zero]), Polynomial.C_1, mul_one]
  · have h_union_sublinear : ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ((⋃ k ∈ Finset.Ico 1 f.natDegree, {t : ℤ | ∃ g : Polynomial ℚ,
          g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t}) ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
          have h_per_k : ∀ k ∈ Finset.Ico 1 f.natDegree,
              ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
              (Set.ncard ({t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t} ∩
                Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α :=
            fun k hk ↦
              dorge_density_estimate f hf hf_monic k
                (Finset.mem_Ico.mp hk |>.1) (Finset.mem_Ico.mp hk |>.2)
          choose! C α hC hα hα' h using h_per_k
          refine ⟨∑ k ∈ Finset.Ico 1 f.natDegree, C k, sSup (Finset.image α (Finset.Ico 1 f.natDegree)), ?_, ?_, ?_, ?_⟩
          · exact Finset.sum_pos hC (Finset.nonempty_Ico.mpr hf_deg)
          · apply Real.sSup_nonneg
            intro x a
            simp_all only [Finset.mem_Ico, and_imp, Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
            obtain ⟨w, h_1⟩ := a
            obtain ⟨left, right⟩ := h_1
            obtain ⟨left, right_1⟩ := left
            subst right
            simp_all only
          · rcases Finset.eq_empty_or_nonempty (Finset.image α (Finset.Ico 1 f.natDegree)) with h | ⟨x, hx⟩ <;> simp_all

            obtain ⟨k, hk⟩ : ∃ k ∈ Finset.Ico 1 f.natDegree, ∀ j ∈ Finset.Ico 1 f.natDegree, α j ≤ α k := by
              exact Finset.exists_max_image _ _ ⟨hx.choose, Finset.mem_Ico.mpr hx.choose_spec.1⟩
            exact lt_of_le_of_lt
              (csSup_le (Set.Nonempty.image _ <| Set.nonempty_Ico.mpr <| by linarith) <|
                Set.forall_mem_image.mpr fun j hj ↦ hk.2 j <| Finset.mem_Ico.mpr hj) <|
              hα' k (Finset.mem_Ico.mp hk.1 |>.1) (Finset.mem_Ico.mp hk.1 |>.2)
          · intro N hN_pos
            have h_ncard_le : (Set.ncard ((⋃ k ∈ Finset.Ico 1 f.natDegree, {t : ℤ | ∃ g : Polynomial ℚ,
              g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t}) ∩
              Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤
                ∑ k ∈ Finset.Ico 1 f.natDegree, (Set.ncard ({t : ℤ | ∃ g : Polynomial ℚ,
              g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t} ∩
              Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) := by
                rw [Set.inter_comm, Set.inter_iUnion₂]
                norm_cast
                simpa only [Set.inter_comm] using
                  Finset.set_ncard_biUnion_le (Finset.Ico 1 f.natDegree) fun k ↦
                    Set.Icc (-N : ℤ) N ∩ { t : ℤ | ∃ g : Polynomial ℚ, g.natDegree = k ∧ g.Monic ∧ g ∣ specialize f t }
            refine le_trans h_ncard_le ?_
            rw [Finset.sum_mul]
            have hbdd : ∀ k ∈ Finset.Ico 1 f.natDegree,
                α k ≤ sSup (Finset.image α (Finset.Ico 1 f.natDegree)) :=
              fun k hk ↦ le_csSup (Set.Finite.bddAbove <| Finset.finite_toSet _)
                (Finset.mem_image_of_mem _ hk)
            exact Finset.sum_le_sum fun k hk ↦
              le_trans (h k hk N hN_pos)
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (mod_cast hN_pos) (hbdd k hk))
                  (le_of_lt <| hC k hk))
    obtain ⟨C, α, hC, hα, hα', h⟩ := h_union_sublinear
    rw [← Set.compl_eq_univ_diff]
    exact infinite_complement_of_sublinear_ncard hC hα' h

lemma hit_degree_one (f : Polynomial (Polynomial ℚ))
    (hf : Irreducible f) (hf_deg : f.natDegree = 1) :
    Set.Infinite {t : ℤ | Irreducible (specialize f t)} := by
  obtain ⟨a, b, ha⟩ : ∃ a b : Polynomial ℚ, f = Polynomial.C a * Polynomial.X + Polynomial.C b ∧ a ≠ 0 := by
    refine ⟨f.coeff 1, f.coeff 0, ?_, ?_⟩
    · nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf_deg)]
    · rw [← hf_deg, Polynomial.coeff_natDegree]
      simp_all only [ne_eq, leadingCoeff_eq_zero]
      apply Aesop.BuiltinRules.not_intro
      intro a
      subst a
      simp_all only [not_irreducible_zero]

  have h_finite_roots : Set.Finite {t : ℤ | a.eval (t : ℚ) = 0} :=
    Set.Finite.subset (a.roots.toFinset.finite_toSet.preimage Int.cast_injective.injOn) fun x hx ↦ by simp_all
  refine Set.Infinite.mono ?_ (h_finite_roots.infinite_compl)
  intro t ht
  simp_all [specialize]
  convert Polynomial.irreducible_of_degree_eq_one _
  rw [Polynomial.degree_add_C] <;> rw [Polynomial.degree_C_mul_X] <;> trivial

theorem hilbert_irreducibility_theorem (f : Polynomial (Polynomial ℚ))
    (hf : Irreducible f) (hf_deg : 1 ≤ f.natDegree) :
    Set.Infinite {t : ℤ | Irreducible (specialize f t)} := by
  rcases eq_or_lt_of_le hf_deg with h_eq | h_lt
  · exact hit_degree_one f hf h_eq.symm
  · by_cases hm : f.Monic
    · exact hilbert_irreducibility_monic f hf hm h_lt
    ·

      have hf_deg1 : f.natDegree ≥ 1 := by linarith
      have h_finite_monomial : Set.Finite {t : ℤ | Polynomial.eval (t : ℚ) f.leadingCoeff = 0} := by
        apply leadingCoeff_roots_finite
        simp_all only [ge_iff_le, ne_eq, leadingCoeff_eq_zero]
        apply Aesop.BuiltinRules.not_intro
        intro a
        subst a
        simp_all only [not_irreducible_zero]

      have h_equiv : {t : ℤ | Irreducible (specialize f t)} ⊇
          {t : ℤ | Irreducible (specialize (monicAssociate f) t)} \
            {t : ℤ | Polynomial.eval (t : ℚ) f.leadingCoeff = 0} := by
        intro t ht
        refine (monicAssociate_specialize_iff f hf_deg1 t ?_).mp ht.left
        simp_all
      have h_inf_monomial : Set.Infinite {t : ℤ | Irreducible (specialize (monicAssociate f) t)} := by
        apply hilbert_irreducibility_monic
        · exact monicAssociate_irreducible f hf h_lt
        · exact monicAssociate_monic f hf_deg1
        · rw [monicAssociate_natDegree] <;> linarith
      exact Set.Infinite.mono h_equiv (h_inf_monomial.diff h_finite_monomial)

end KLOS.HilbertQ
end

end


/- Adapted from Arithmetic/HilbertianDef.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS

def IsHilbertian (k : Type*) [Field k] : Prop :=
  ∀ f : (Polynomial k)[X], Irreducible f → 0 < f.natDegree →
    (f.map (algebraMap (Polynomial k) (RatFunc k))).Separable →
    {a : k | Irreducible (f.map (Polynomial.evalRingHom a))}.Infinite

end KLOS

end

end


/- Adapted from Arithmetic/HilbertQ/Main.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS

theorem isHilbertian_rat_aux : IsHilbertian ℚ := by
  intro f hirr hdeg _
  have h := KLOS.HilbertQ.hilbert_irreducibility_theorem f hirr hdeg
  have h2 := h.image (f := fun t : ℤ => ((t : ℤ) : ℚ)) Int.cast_injective.injOn
  refine h2.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ht

end KLOS

end

end


/- Adapted from Arithmetic/HilbertRatFunc/NoetherAux.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc.NoetherAux

section Generic

variable {A B : Type*} [CommRing A] [CommRing B]

def gp (e D : ℕ) (a : ℕ → ℕ → A) : A[X][X] :=
  X ^ e + ∑ i : Fin e, C (∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j) * X ^ (i : ℕ)

lemma gp_degree_lt (e D : ℕ) (a : ℕ → ℕ → A) :
    (∑ i : Fin e, C (∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j) * X ^ (i : ℕ)).degree <
      (e : WithBot ℕ) :=
  degree_sum_fin_lt (fun i : Fin e => ∑ j ∈ Finset.range (D + 1), C (a i j) * X ^ j)

lemma gp_monic [Nontrivial A] (e D : ℕ) (a : ℕ → ℕ → A) : (gp e D a).Monic :=
  monic_X_pow_add (gp_degree_lt e D a)

lemma gp_natDegree [Nontrivial A] (e D : ℕ) (a : ℕ → ℕ → A) : (gp e D a).natDegree = e := by
  unfold gp
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact gp_degree_lt e D a

lemma map_gp (f : A →+* B) (e D : ℕ) (a : ℕ → ℕ → A) :
    (gp e D a).map (mapRingHom f) = gp e D (fun i j => f (a i j)) := by
  simp [gp, Polynomial.map_sum]

lemma gp_congr {e D : ℕ} {a a' : ℕ → ℕ → A} (h : ∀ i < e, ∀ j < D + 1, a i j = a' i j) :
    gp e D a = gp e D a' := by
  unfold gp
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h i i.isLt j (Finset.mem_range.1 hj)]

lemma gp_of {p : A[X][X]} (hp : p.Monic) {e D : ℕ} (he : p.natDegree = e)
    (hD : ∀ i, (p.coeff i).natDegree ≤ D) : gp e D (fun i j => (p.coeff i).coeff j) = p := by
  conv_rhs => rw [hp.as_sum]
  rw [he, gp, ← Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← as_sum_range_C_mul_X_pow' (p.coeff i) (Nat.lt_succ_of_le (hD i))]

end Generic

section Swap

open Polynomial.Bivariate

lemma swap_coeff_coeff {K : Type*} [CommSemiring K] (p : K[X][X]) (i j : ℕ) :
    ((swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : m = j <;> by_cases h2 : n = i <;> simp [h1, h2, coeff_monomial]

lemma natDegree_coeff_le_of_mul_eq {K : Type*} [CommRing K] [IsDomain K] {f h G : K[X][X]}
    (hf : f.Monic) (hh : h.Monic) (hfh : f * h = G) {D : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ D) (i : ℕ) : (f.coeff i).natDegree ≤ D := by
  have hsw : ∀ p : K[X][X], ∀ i, (p.coeff i).natDegree ≤ (swap p).natDegree := fun p i =>
    natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
  have hGD : (swap G).natDegree ≤ D := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    ext i
    rw [swap_coeff_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG i) hj)
  have hf0 : swap f ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]; exact hf.ne_zero
  have hh0 : swap h ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]; exact hh.ne_zero
  have := natDegree_mul hf0 hh0
  rw [← map_mul, hfh] at this
  exact (hsw f i).trans (by omega)

end Swap

section Ideal

variable {R B : Type*} [CommRing R] [CommRing B]

def ex {A : Type*} [Zero A] {n D : ℕ} (x : Bool × Fin n × Fin (D + 1) → A) (b : Bool) :
    ℕ → ℕ → A :=
  fun i j => if h : i < n ∧ j < D + 1 then x (b, ⟨i, h.1⟩, ⟨j, h.2⟩) else 0

def facPoly (g : R[X][X]) (n e D : ℕ) : (MvPolynomial (Bool × Fin n × Fin (D + 1)) R)[X][X] :=
  g.map (mapRingHom MvPolynomial.C) -
    gp e D (ex MvPolynomial.X false) * gp (n - e) D (ex MvPolynomial.X true)

def facIdeal (g : R[X][X]) (n e D : ℕ) : Ideal (MvPolynomial (Bool × Fin n × Fin (D + 1)) R) :=
  Ideal.span (Set.range fun ij : ℕ × ℕ => ((facPoly g n e D).coeff ij.1).coeff ij.2)

lemma facIdeal_le_ker_iff (g : R[X][X]) (n e D : ℕ)
    (ψ : MvPolynomial (Bool × Fin n × Fin (D + 1)) R →+* B) :
    facIdeal g n e D ≤ RingHom.ker ψ ↔
      g.map (mapRingHom (ψ.comp MvPolynomial.C)) =
        gp e D (ex (ψ ∘ MvPolynomial.X) false) * gp (n - e) D (ex (ψ ∘ MvPolynomial.X) true) := by
  have hex : ∀ b, (fun i j => ψ (ex MvPolynomial.X b i j)) = ex (ψ ∘ MvPolynomial.X) b := by
    intro b; funext i j; simp only [ex]; split_ifs <;> simp
  have hmap : (facPoly g n e D).map (mapRingHom ψ) = g.map (mapRingHom (ψ.comp MvPolynomial.C)) -
      gp e D (ex (ψ ∘ MvPolynomial.X) false) * gp (n - e) D (ex (ψ ∘ MvPolynomial.X) true) := by
    simp only [facPoly, Polynomial.map_sub, Polynomial.map_mul, map_gp, hex, Polynomial.map_map,
      Polynomial.mapRingHom_comp]
  rw [facIdeal, Ideal.span_le, Set.range_subset_iff, ← sub_eq_zero, ← hmap]
  constructor
  · intro H; ext i j; simpa [coeff_map] using H (i, j)
  · intro H ij
    have := congrArg (fun p => (p.coeff ij.1).coeff ij.2) H
    simpa [coeff_map] using this

end Ideal

section Main

lemma not_factor_of_C_mem {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (g : R[X][X])
    {n e D : ℕ} (he : e ≤ n) {s : R} (hs : MvPolynomial.C s ∈ facIdeal g n e D) (hφ : φ s ≠ 0)
    {f h : K[X][X]} (hf : f.Monic) (hh : h.Monic) (hfe : f.natDegree = e)
    (hhe : h.natDegree = n - e) (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hhD : ∀ i, (h.coeff i).natDegree ≤ D) (hfh : f * h = g.map (mapRingHom φ)) : False := by
  let x : Bool × Fin n × Fin (D + 1) → K := fun p =>
    (((if p.1 then h else f).coeff p.2.1).coeff p.2.2)
  let ψ := MvPolynomial.eval₂Hom φ x
  have hC : ψ.comp MvPolynomial.C = φ := MvPolynomial.eval₂Hom_comp_C φ x
  have hX : ψ ∘ MvPolynomial.X = x := funext fun p => MvPolynomial.eval₂Hom_X' φ x p
  have hle : facIdeal g n e D ≤ RingHom.ker ψ := by
    rw [facIdeal_le_ker_iff, hC, hX, ← hfh,
      gp_congr (a' := fun i j => (f.coeff i).coeff j), gp_of hf hfe hfD,
      gp_congr (a' := fun i j => (h.coeff i).coeff j), gp_of hh hhe hhD]
    · intro i hi j hj
      simp [ex, x, show i < n by omega, hj]
    · intro i hi j hj
      simp [ex, x, show i < n by omega, hj]
  have := hle hs
  rw [RingHom.mem_ker] at this
  exact hφ (by simpa [ψ] using this)

lemma exists_C_mem {R : Type*} [CommRing R] [IsDomain R]
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (hinj : Function.Injective (algebraMap R Ω)) (g : R[X][X]) {n e D : ℕ}
    (he0 : 0 < e) (hen : e < n)
    (hirr : ∀ f h : Polynomial (Polynomial Ω), f.Monic → h.Monic → f * h = g.map (mapRingHom (algebraMap R Ω)) →
      f.natDegree = 0 ∨ h.natDegree = 0) :
    ∃ s : R, s ≠ 0 ∧ MvPolynomial.C s ∈ facIdeal g n e D := by
  classical
  set σ := Bool × Fin n × Fin (D + 1)
  let L := FractionRing R
  haveI : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hinj
  letI : Algebra L Ω := FractionRing.liftAlgebra R Ω
  haveI : IsScalarTower R L Ω := FractionRing.isScalarTower_liftAlgebra R Ω
  letI : Algebra (MvPolynomial σ R) (MvPolynomial σ L) := MvPolynomial.algebraMvPolynomial
  let J : Ideal (MvPolynomial σ L) :=
    (facIdeal g n e D).map (algebraMap (MvPolynomial σ R) (MvPolynomial σ L))
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    letI : Field (MvPolynomial σ L ⧸ m) := Ideal.Quotient.field m
    haveI : Algebra.FiniteType L (MvPolynomial σ L ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L m) (Ideal.Quotient.mkₐ_surjective L m)
    haveI : Module.Finite L (MvPolynomial σ L ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing L _
    haveI : Algebra.IsAlgebraic L (MvPolynomial σ L ⧸ m) := Algebra.IsAlgebraic.of_finite L _
    haveI : Module.IsTorsionFree L (MvPolynomial σ L ⧸ m) := inferInstance
    haveI : Module.IsTorsionFree L Ω := inferInstance
    let ι : MvPolynomial σ L ⧸ m →ₐ[L] Ω := IsAlgClosed.lift
    let ψ : MvPolynomial σ R →+* Ω := (ι : MvPolynomial σ L ⧸ m →+* Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ L)))
    have hle : facIdeal g n e D ≤ RingHom.ker ψ := by
      intro r hr
      rw [RingHom.mem_ker]
      have : algebraMap (MvPolynomial σ R) (MvPolynomial σ L) r ∈ m :=
        hJm (Ideal.mem_map_of_mem _ hr)
      simp only [ψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 this, map_zero]
    have hC : ψ.comp MvPolynomial.C = algebraMap R Ω := by
      ext r
      have h1 : Ideal.Quotient.mk m (MvPolynomial.C (algebraMap R L r)) =
          algebraMap L (MvPolynomial σ L ⧸ m) (algebraMap R L r) := rfl
      simp only [ψ, RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C, h1]
      rw [RingHom.coe_coe, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    rw [facIdeal_le_ker_iff, hC] at hle
    rcases hirr _ _ (gp_monic _ _ _) (gp_monic _ _ _) hle.symm with h | h <;>
      rw [gp_natDegree] at h <;> omega
  have h1 : (1 : MvPolynomial σ L) ∈ J := hJ ▸ Submodule.mem_top
  obtain ⟨⟨⟨y, hy⟩, ⟨c, hc⟩⟩, hyc⟩ :=
    (IsLocalization.mem_map_algebraMap_iff ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ L)).1 h1
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.1 hc
  refine ⟨s, nonZeroDivisors.ne_zero hs, ?_⟩
  have hinjL : Function.Injective (algebraMap (MvPolynomial σ R) (MvPolynomial σ L)) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R L)
  rw [one_mul] at hyc
  convert hy using 1
  exact hinjL hyc

end Main

end KLOS.HilbertRatFunc.NoetherAux

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Noether.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem exists_spec_irreducible {R : Type*} [CommRing R] [IsDomain R]
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    (hinj : Function.Injective (algebraMap R Ω))
    (g : (Polynomial R)[X]) (hg : g.Monic)
    (hirr : Irreducible (g.map (Polynomial.mapRingHom (algebraMap R Ω)))) :
    ∃ s : R, s ≠ 0 ∧ ∀ (Ω' : Type*) [Field Ω'] [IsAlgClosed Ω'] (φ : R →+* Ω'),
      φ s ≠ 0 → Irreducible (g.map (Polynomial.mapRingHom φ)) := by
  classical
  set n := g.natDegree with hn
  set D := g.support.sup fun i => (g.coeff i).natDegree with hD
  have hirr' := (hg.map (mapRingHom (algebraMap R Ω))).irreducible_iff_natDegree.1 hirr
  have hs : ∀ e ∈ Finset.Ioo 0 n, ∃ s : R, s ≠ 0 ∧
      MvPolynomial.C s ∈ NoetherAux.facIdeal g n e D := fun e he =>
    NoetherAux.exists_C_mem hinj g (Finset.mem_Ioo.1 he).1 (Finset.mem_Ioo.1 he).2 hirr'.2
  choose! S hS0 hSmem using hs
  refine ⟨∏ e ∈ Finset.Ioo 0 n, S e, Finset.prod_ne_zero_iff.2 fun e he => hS0 e he, ?_⟩
  intro Ω' _ _ φ hφ
  rw [map_prod, Finset.prod_ne_zero_iff] at hφ
  have hgD : ∀ i, ((g.map (mapRingHom φ)).coeff i).natDegree ≤ D := by
    intro i
    rw [coeff_map, coe_mapRingHom]
    refine natDegree_map_le.trans ?_
    by_cases hi : i ∈ g.support
    · exact Finset.le_sup (f := fun i => (g.coeff i).natDegree) hi
    · rw [notMem_support_iff.1 hi]; simp
  have hgφ := hg.map (mapRingHom φ)
  have hdeg : (g.map (mapRingHom φ)).natDegree = n := hg.natDegree_map _
  have hn1 : 1 ≤ n := by
    by_contra h
    have : g = 1 := hg.natDegree_eq_zero.1 (by omega)
    exact hirr'.1 (by simp [this])
  rw [hgφ.irreducible_iff_natDegree]
  refine ⟨fun h1 => by rw [h1, natDegree_one] at hdeg; omega, fun f h hf hh hfh => ?_⟩
  by_contra hne
  push Not at hne
  have hsum : f.natDegree + h.natDegree = n := by rw [← hdeg, ← hfh, hf.natDegree_mul hh]
  have he : f.natDegree ∈ Finset.Ioo 0 n := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  exact NoetherAux.not_factor_of_C_mem φ g (n := n) (D := D) (by omega) (hSmem _ he) (hφ _ he)
    hf hh rfl (by omega) (NoetherAux.natDegree_coeff_le_of_mul_eq hf hh hfh hgD)
    (NoetherAux.natDegree_coeff_le_of_mul_eq hh hf (by rw [mul_comm]; exact hfh) hgD) hfh

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/GaloisFactorAux.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem isUnit_leadingCoeff_of_dvd_monic {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (hp : p.Monic) (hq : q ∣ p) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := hq
  rw [Monic, leadingCoeff_mul] at hp
  exact IsUnit.of_mul_eq_one _ hp

theorem exists_monic_factors {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (p : R[X]) (hp : p.Monic) (hsq : Squarefree p) :
    ∃ Γ : Finset R[X], (∀ g ∈ Γ, g.Monic ∧ Irreducible g ∧ g ∣ p) ∧ ∏ g ∈ Γ, g = p ∧
      (∀ g : R[X], g.Monic → Irreducible g → g ∣ p → g ∈ Γ) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  set s := UniqueFactorizationMonoid.factors p
  let mon : R[X] → R[X] := fun q => q * C (Ring.inverse q.leadingCoeff)
  have hu : ∀ q ∈ s, IsUnit q.leadingCoeff := fun q hq =>
    isUnit_leadingCoeff_of_dvd_monic hp (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
  have hCu : ∀ q ∈ s, IsUnit (C (Ring.inverse q.leadingCoeff)) := fun q hq =>
    (hu q hq).ringInverse.map C
  have hmonic : ∀ q ∈ s, (mon q).Monic := by
    intro q hq
    simp only [mon, Monic, leadingCoeff_mul, leadingCoeff_C]
    exact Ring.mul_inverse_cancel _ (hu q hq)
  have hassoc : ∀ q ∈ s, Associated q (mon q) := fun q hq => associated_mul_unit_right _ _ (hCu q hq)
  set s' := s.map mon
  have hprod : s'.prod = p := by
    have h1 : Associated s'.prod p := by
      refine Associated.trans ?_ (UniqueFactorizationMonoid.factors_prod hp0)
      simp only [s', mon, Multiset.prod_map_mul, Multiset.map_id']
      refine (associated_mul_unit_right _ _ ?_).symm
      exact IsUnit.multisetProd_iff.mpr fun u hu' => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hu'
        exact hCu q hq
    exact eq_of_monic_of_associated (monic_multiset_prod_of_monic _ _ hmonic) hp h1
  have hmem : ∀ g ∈ s', g.Monic ∧ Irreducible g ∧ g ∣ p := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hg
    refine ⟨hmonic q hq, (hassoc q hq).irreducible (UniqueFactorizationMonoid.irreducible_of_factor q hq), ?_⟩
    exact (hassoc q hq).symm.dvd.trans (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
  have hnodup : s'.Nodup := by
    rw [Multiset.nodup_iff_ne_cons_cons]
    intro a t ht
    have ha : a ∈ s' := by rw [ht]; exact Multiset.mem_cons_self _ _
    have : a * a ∣ p := by
      rw [← hprod, ht, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]
      exact dvd_mul_right _ _
    exact (hmem a ha).2.1.not_isUnit (hsq a this)
  refine ⟨s'.toFinset, fun g hg => hmem g (Multiset.mem_toFinset.mp hg), ?_, ?_⟩
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id', hprod]
  · intro g hg hirr hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hp0 hirr hdvd
    have : g = mon q := eq_of_monic_of_associated hg (hmonic q hq) (hgq.trans (hassoc q hq))
    rw [Multiset.mem_toFinset, this]
    exact Multiset.mem_map_of_mem _ hq

theorem squarefree_of_map {B L : Type*} [CommRing B] [IsDomain B] [Field L] (φ : B →+* L)
    (hφ : Function.Injective φ) (p : B[X]) (hp : p.Monic) (hsq : Squarefree (p.map φ)) :
    Squarefree p := by
  intro q hq
  have h1 : q.map φ * q.map φ ∣ p.map φ := by
    rw [← Polynomial.map_mul]; exact Polynomial.map_dvd φ hq
  have h2 : (q.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit (hsq _ h1)
  rw [natDegree_map_eq_of_injective hφ] at h2
  rw [eq_C_of_natDegree_eq_zero h2] at hq ⊢
  have h3 : C (q.coeff 0) ∣ p := (dvd_mul_right _ _).trans hq
  have h4 := (C_dvd_iff_dvd_coeff _ _).mp h3 p.natDegree
  rw [← leadingCoeff, hp.leadingCoeff] at h4
  exact (isUnit_of_dvd_one h4).map C

theorem squarefree_map_of_irreducible {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    (f : (Polynomial F)[X]) (hm : f.Monic) (hirr : Irreducible f) :
    Squarefree (f.map (mapRingHom (algebraMap F Ω))) := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type _) (_ : Field K) (_ : Algebra F[X] K),
      IsFractionRing F[X] K := ⟨FractionRing F[X], inferInstance, inferInstance, inferInstance⟩
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type _) (_ : Field L) (_ : Algebra (Polynomial Ω) L),
      IsFractionRing (Polynomial Ω) L :=
    ⟨FractionRing (Polynomial Ω), inferInstance, inferInstance, inferInstance⟩
  have hK : Irreducible (f.map (algebraMap F[X] K)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map).mp hirr
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  have hsep := hK.separable
  have hg : Function.Injective ((algebraMap (Polynomial Ω) L).comp (mapRingHom (algebraMap F Ω))) :=
    (IsFractionRing.injective (Polynomial Ω) L).comp
      (Polynomial.map_injective _ (algebraMap F Ω).injective)
  obtain ⟨φ, hφ⟩ : ∃ φ : K →+* L, φ.comp (algebraMap F[X] K) =
      (algebraMap (Polynomial Ω) L).comp (mapRingHom (algebraMap F Ω)) :=
    ⟨IsFractionRing.lift hg, RingHom.ext fun x => IsFractionRing.lift_algebraMap hg x⟩
  have hsepL := hsep.map (f := φ)
  have heq : (f.map (algebraMap F[X] K)).map φ =
      (f.map (mapRingHom (algebraMap F Ω))).map (algebraMap (Polynomial Ω) L) := by
    rw [Polynomial.map_map, Polynomial.map_map, hφ]
  rw [heq] at hsepL
  exact squarefree_of_map _ (IsFractionRing.injective (Polynomial Ω) L) _ (hm.map _)
    hsepL.squarefree

theorem exists_map_eq_of_coeff_mem {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P : (Polynomial B)[X]) (h : ∀ n m, (P.coeff n).coeff m ∈ Set.range φ) :
    ∃ P0 : (Polynomial A)[X], P0.map (mapRingHom φ) = P := by
  have : P ∈ lifts (mapRingHom φ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have : P.coeff n ∈ lifts φ := (lifts_iff_coeff_lifts _).mpr (h n)
    obtain ⟨q, hq⟩ := (mem_lifts _).mp this
    exact ⟨q, by simpa using hq⟩
  obtain ⟨P0, hP0⟩ := (mem_lifts _).mp this
  exact ⟨P0, hP0⟩

theorem mem_range_of_forall_fixed {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (x : Ω) (h : ∀ σ : Ω ≃ₐ[F] Ω, σ x = x) : x ∈ Set.range (algebraMap F Ω) := by
  have hx : x ∈ IntermediateField.fixedField (⊥ : IntermediateField F Ω).fixingSubgroup :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => h σ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact IntermediateField.mem_bot.mp hx

section Action

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

abbrev act (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : (Polynomial Ω)[X] := k.map (mapRingHom (σ : Ω →+* Ω))

theorem act_act (σ τ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : act σ (act τ k) = act (τ.trans σ) k := by
  simp only [act, Polynomial.map_map, mapRingHom_comp]
  congr 2

theorem act_refl (k : (Polynomial Ω)[X]) : act (AlgEquiv.refl : Ω ≃ₐ[F] Ω) k = k := by
  ext n m
  simp [act, coeff_map]

theorem act_symm_act (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : act σ.symm (act σ k) = k := by
  rw [act_act, AlgEquiv.self_trans_symm, act_refl]

def actEquiv (σ : Ω ≃ₐ[F] Ω) : (Polynomial Ω)[X] ≃+* (Polynomial Ω)[X] :=
  mapEquiv (mapEquiv (σ : Ω ≃+* Ω))

theorem actEquiv_apply (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : actEquiv σ k = act σ k := by
  simp only [actEquiv, mapEquiv_apply, act]
  rfl

theorem act_map (σ : Ω ≃ₐ[F] Ω) (f : (Polynomial F)[X]) :
    act σ (f.map (mapRingHom (algebraMap F Ω))) = f.map (mapRingHom (algebraMap F Ω)) := by
  simp only [act, Polynomial.map_map, mapRingHom_comp]
  congr 2
  exact AlgHom.comp_algebraMap (σ : Ω →ₐ[F] Ω)

theorem irreducible_act (σ : Ω ≃ₐ[F] Ω) {k : (Polynomial Ω)[X]} (hk : Irreducible k) :
    Irreducible (act σ k) := by
  rw [← actEquiv_apply]; exact (MulEquiv.irreducible_iff (actEquiv σ).toMulEquiv).mpr hk

private lemma liftInvariant [IsGalois F Ω] (R : (Polynomial Ω)[X])
    (hR : ∀ σ : Ω ≃ₐ[F] Ω, act σ R = R) :
    ∃ R0 : (Polynomial F)[X], R0.map (mapRingHom (algebraMap F Ω)) = R := by
  refine exists_map_eq_of_coeff_mem _ R fun n m => mem_range_of_forall_fixed _ fun σ => ?_
  have h := congrArg (fun R => (R.coeff n).coeff m) (hR σ)
  simpa [act, coeff_map] using h

open scoped Classical in
private lemma act_orbit_prod (Γ : Finset (Polynomial Ω)[X]) (g : (Polynomial Ω)[X])
    (hstab : ∀ (σ : Ω ≃ₐ[F] Ω) k, k ∈ Γ → act σ k ∈ Γ) (σ : Ω ≃ₐ[F] Ω) :
    act σ (∏ k ∈ Γ.filter (fun k => ∃ τ : Ω ≃ₐ[F] Ω, act τ g = k), k) =
      ∏ k ∈ Γ.filter (fun k => ∃ τ : Ω ≃ₐ[F] Ω, act τ g = k), k := by
  classical
  rw [← actEquiv_apply, map_prod]
  refine Finset.prod_nbij' (act σ) (act σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    obtain ⟨hk, τ, rfl⟩ := hk
    exact ⟨hstab σ _ hk, τ.trans σ, (act_act σ τ g).symm⟩
  · intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    obtain ⟨hk, τ, rfl⟩ := hk
    exact ⟨hstab σ.symm _ hk, τ.trans σ.symm, (act_act σ.symm τ g).symm⟩
  · intro k _; exact act_symm_act σ k
  · intro k _
    have h := act_symm_act σ.symm k
    rwa [AlgEquiv.symm_symm] at h
  · intro k _; exact actEquiv_apply σ k

theorem act_transitive [IsGalois F Ω] (f : (Polynomial F)[X]) (hirr : Irreducible f)
    (Γ : Finset (Polynomial Ω)[X])
    (hΓ : ∀ g ∈ Γ, g.Monic ∧ Irreducible g ∧ g ∣ f.map (mapRingHom (algebraMap F Ω)))
    (hprod : ∏ g ∈ Γ, g = f.map (mapRingHom (algebraMap F Ω)))
    (hcomp : ∀ g : (Polynomial Ω)[X], g.Monic → Irreducible g →
      g ∣ f.map (mapRingHom (algebraMap F Ω)) → g ∈ Γ) :
    ∀ g ∈ Γ, ∀ h ∈ Γ, ∃ σ : Ω ≃ₐ[F] Ω, act σ g = h := by
  classical
  set f' := f.map (mapRingHom (algebraMap F Ω))
  have hstab : ∀ σ : Ω ≃ₐ[F] Ω, ∀ k ∈ Γ, act σ k ∈ Γ := by
    intro σ k hk
    obtain ⟨h1, h2, h3⟩ := hΓ k hk
    refine hcomp _ (h1.map _) (irreducible_act σ h2) ?_
    rw [← show act σ f' = f' from act_map σ f]
    exact Polynomial.map_dvd _ h3
  intro g hg h hh
  set O := Γ.filter (fun k => ∃ σ : Ω ≃ₐ[F] Ω, act σ g = k)
  set P := ∏ k ∈ O, k
  set Q := ∏ k ∈ Γ.filter (fun k => ¬ ∃ σ : Ω ≃ₐ[F] Ω, act σ g = k), k
  have hPQ : P * Q = f' := by rw [Finset.prod_filter_mul_prod_filter_not, hprod]
  have hf'0 : f' ≠ 0 := by rw [← hprod]; exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    (hΓ k hk).2.1.ne_zero
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hf'0)
  have hPinv (σ : Ω ≃ₐ[F] Ω) : act σ P = P := act_orbit_prod Γ g hstab σ
  have hQinv : ∀ σ : Ω ≃ₐ[F] Ω, act σ Q = Q := by
    intro σ
    have h1 : act σ P * act σ Q = P * Q := by
      rw [← actEquiv_apply, ← actEquiv_apply, ← map_mul, actEquiv_apply, hPQ, act_map]
    rw [hPinv σ] at h1
    exact mul_left_cancel₀ hP0 h1
  obtain ⟨P0, hP0'⟩ := liftInvariant P hPinv
  obtain ⟨Q0, hQ0'⟩ := liftInvariant Q hQinv
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap F Ω))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap F Ω).injective)
  have hf : f = P0 * Q0 := hinj (by rw [Polynomial.map_mul, hP0', hQ0', hPQ])
  have hgO : g ∈ O := Finset.mem_filter.mpr ⟨hg, AlgEquiv.refl, act_refl g⟩
  rcases hirr.isUnit_or_isUnit hf with hu | hu
  · exfalso
    have hPu : IsUnit P := by
      rw [← hP0']; exact hu.map (mapRingHom (mapRingHom (algebraMap F Ω)))
    have hdiv : g ∣ P := Finset.dvd_prod_of_mem (fun k : (Polynomial Ω)[X] => k) hgO
    exact (hΓ g hg).2.1.not_isUnit (isUnit_of_dvd_unit hdiv hPu)
  · have hQu : IsUnit Q := by
      rw [← hQ0']; exact hu.map (mapRingHom (mapRingHom (algebraMap F Ω)))
    have hpr : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hΓ h hh).2.1
    have hdvd : h ∣ P * Q := hPQ ▸ (hΓ h hh).2.2
    rcases hpr.dvd_or_dvd hdvd with hP | hQ
    · obtain ⟨k, hkO, hk⟩ := (hpr.dvd_finset_prod_iff _).mp hP
      obtain ⟨hkΓ, σ, rfl⟩ := Finset.mem_filter.mp hkO
      refine ⟨σ, (eq_of_monic_of_associated (hΓ h hh).1 (hΓ _ hkΓ).1 ?_).symm⟩
      exact (hΓ h hh).2.1.associated_of_dvd (hΓ _ hkΓ).2.1 hk
    · exact absurd (isUnit_of_dvd_unit hQ hQu) hpr.not_unit

end Action

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/GaloisFactor.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem exists_galois_factorization (F : Type*) [Field F] [CharZero F]
    (f : (Polynomial F)[X]) (hm : f.Monic) (hirr : Irreducible f) :
    ∃ N : IntermediateField F (AlgebraicClosure F), FiniteDimensional F N ∧ IsGalois F N ∧
      ∃ Γ : Finset ((Polynomial N)[X]),
        (∀ g ∈ Γ, g.Monic) ∧
        f.map (Polynomial.mapRingHom (algebraMap F N)) = ∏ g ∈ Γ, g ∧
        (∀ g ∈ Γ, Irreducible (g.map (Polynomial.mapRingHom (algebraMap N (AlgebraicClosure F))))) ∧
        (∀ g ∈ Γ, ∀ g' ∈ Γ, ∃ σ : N ≃ₐ[F] N, g.map (Polynomial.mapRingHom (σ : N →+* N)) = g') := by
  classical
  set Ω := AlgebraicClosure F
  set f' := f.map (mapRingHom (algebraMap F Ω))
  obtain ⟨Γ0, hΓ0, hprod, hcomp⟩ :=
    exists_monic_factors f' (hm.map _) (squarefree_map_of_irreducible f hm hirr)
  have htrans := act_transitive f hirr Γ0 hΓ0 hprod hcomp

  let S : Finset Ω := Γ0.biUnion fun g => g.coeffs.biUnion fun c => c.coeffs
  let K0 : IntermediateField F Ω := IntermediateField.adjoin F (S : Set Ω)
  haveI : FiniteDimensional F K0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N : IntermediateField F Ω := IntermediateField.normalClosure F K0 Ω
  have hS : ∀ g ∈ Γ0, ∀ n m, (g.coeff n).coeff m ∈ Set.range (algebraMap N Ω) := by
    intro g hg n m
    by_cases h0 : (g.coeff n).coeff m = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    have hn : g.coeff n ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    have hx : (g.coeff n).coeff m ∈ S := Finset.mem_biUnion.mpr ⟨g, hg,
      Finset.mem_biUnion.mpr ⟨_, coeff_mem_coeffs hn, coeff_mem_coeffs h0⟩⟩
    have : (g.coeff n).coeff m ∈ N :=
      IntermediateField.le_normalClosure K0 (IntermediateField.subset_adjoin F _ hx)
    exact ⟨⟨_, this⟩, rfl⟩
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap N Ω))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap N Ω).injective)
  refine ⟨N, inferInstance, inferInstance,
    Γ0.preimage (Polynomial.map (mapRingHom (algebraMap N Ω))) hinj.injOn, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_preimage] at hg
    exact monic_of_injective (Polynomial.map_injective _ (algebraMap N Ω).injective) (hΓ0 _ hg).1
  · apply hinj
    rw [Polynomial.map_map, mapRingHom_comp, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod,
      Finset.prod_preimage _ _ hinj.injOn (fun g => g), hprod]
    intro g hg hnot
    exact absurd (exists_map_eq_of_coeff_mem _ g (hS g hg)) (by simpa using hnot)
  · intro g hg
    rw [Finset.mem_preimage] at hg
    exact (hΓ0 _ hg).2.1
  · intro g hg g' hg'
    rw [Finset.mem_preimage] at hg hg'
    obtain ⟨σ', hσ'⟩ := htrans _ hg _ hg'
    refine ⟨σ'.restrictNormal N, hinj ?_⟩
    rw [← hσ', act, Polynomial.map_map, Polynomial.map_map, mapRingHom_comp, mapRingHom_comp]
    congr 2
    ext x
    exact AlgEquiv.restrictNormal_commutes σ' N x

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/SetupAux1.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial IntermediateField

namespace KLOS.HilbertRatFunc

section Field

variable {A F N : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field N] [Algebra F N] [Algebra A N] [IsScalarTower A F N]

theorem exists_integral_generator (A F N : Type*) [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field N] [Algebra F N] [Algebra A N] [IsScalarTower A F N]
    [FiniteDimensional F N] [Algebra.IsSeparable F N] :
    ∃ ζ : N, IsIntegral A ζ ∧ Algebra.adjoin F {ζ} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F N
  have halg : IsAlgebraic A α :=
    (IsFractionRing.isAlgebraic_iff A F N).2 (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  refine ⟨y • α, hint, ?_⟩
  have hy' : algebraMap A F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hy
  have e : y • α = algebraMap A F y • α := (IsScalarTower.algebraMap_smul F y α).symm
  have htop : F⟮y • α⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have h1 : α = (algebraMap A F y)⁻¹ • (y • α) := by
      rw [e, smul_smul, inv_mul_cancel₀ hy', one_smul]
    have h2 : (algebraMap A F y)⁻¹ • (y • α) ∈ F⟮y • α⟯ :=
      IntermediateField.smul_mem _ (IntermediateField.mem_adjoin_simple_self F (y • α))
    rwa [← h1] at h2
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _), htop, IntermediateField.top_toSubalgebra]

theorem exists_mul_mem_adjoin {ζ : N} (hζ : Algebra.adjoin F {ζ} = ⊤) (γ : N) :
    ∃ s : A, s ≠ 0 ∧ algebraMap A N s * γ ∈ Algebra.adjoin A {ζ} := by
  have hγ : γ ∈ Algebra.adjoin F {ζ} := hζ ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hγ
  obtain ⟨q, rfl⟩ := hγ
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) q, ?_⟩
  change aeval ζ _ = algebraMap A N b * aeval ζ q
  rw [← Polynomial.aeval_map_algebraMap F, hbq, ← IsScalarTower.algebraMap_smul F b q,
    smul_eq_C_mul, map_mul, aeval_C, IsScalarTower.algebraMap_apply A F N]

theorem exists_mul_mem_adjoin_finset {ζ : N} (hζ : Algebra.adjoin F {ζ} = ⊤) (T : Finset N) :
    ∃ s : A, s ≠ 0 ∧ ∀ γ ∈ T, algebraMap A N s * γ ∈ Algebra.adjoin A {ζ} := by
  classical
  choose f hf0 hf using exists_mul_mem_adjoin (A := A) hζ
  refine ⟨∏ γ ∈ T, f γ, Finset.prod_ne_zero_iff.2 fun γ _ => hf0 γ, fun γ hγ => ?_⟩
  rw [← Finset.prod_erase_mul _ _ hγ, map_mul, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hf γ)

end Field

section Nonvanishing

variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]

theorem exists_aeval_eq_zero_coeff_zero_ne_zero {r : R} (hr : r ≠ 0) (halg : IsAlgebraic A r) :
    ∃ q : A[X], q.coeff 0 ≠ 0 ∧ aeval r q = 0 := by
  obtain ⟨p, hp0, hp⟩ := halg
  obtain ⟨q, hpq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  refine ⟨q, ?_, ?_⟩
  · intro h
    exact hndvd (by simpa [X_dvd_iff] using h)
  · rw [hpq, map_mul, map_pow] at hp
    simpa [hr] using hp

theorem map_ne_zero_of_aeval_eq_zero {L : Type*} [CommRing L] {r : R} {q : A[X]}
    (hq : aeval r q = 0) (ψ : R →+* L) (hψ : ψ (algebraMap A R (q.coeff 0)) ≠ 0) : ψ r ≠ 0 := by
  intro h
  apply hψ
  have := congrArg ψ hq
  rw [aeval_def, hom_eval₂, h, eval₂_at_zero, map_zero ψ] at this
  simpa using this

end Nonvanishing

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/SetupAux2.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

section General

variable {A : Type*} [CommRing A] (p0 : A[X]) (s : A)

theorem loc_exists_hom {L : Type*} [Field L] (φ : A →+* L) (hs : φ s ≠ 0) (ρ : L)
    (hρ : eval₂ φ ρ p0 = 0) :
    ∃ ψ : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* L,
      ψ.comp (algebraMap A _) = φ := by
  let ψ0 := AdjoinRoot.lift φ ρ hρ
  have hu : IsUnit (ψ0 (algebraMap A (AdjoinRoot p0) s)) := by
    rw [isUnit_iff_ne_zero]
    simpa [ψ0, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of] using hs
  refine ⟨IsLocalization.Away.lift _ hu, ?_⟩
  ext a
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A (AdjoinRoot p0)
    (Localization.Away (algebraMap A (AdjoinRoot p0) s)), IsLocalization.Away.lift_eq]
  simp [ψ0, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem loc_hom_ext {P : Type*} [CommRing P]
    {ψ ψ' : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* P}
    (h : ψ.comp (algebraMap A _) = ψ'.comp (algebraMap A _))
    (hr : ψ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0)) =
      ψ' (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0))) : ψ = ψ' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (AdjoinRoot p0) s))
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
    exact h
  · exact hr

theorem loc_root_eval {P : Type*} [CommRing P]
    (ψ : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* P) :
    eval₂ (ψ.comp (algebraMap A _)) (ψ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0))) p0
      = 0 := by
  have := congrArg (ψ.comp (algebraMap (AdjoinRoot p0)
    (Localization.Away (algebraMap A (AdjoinRoot p0) s)))) (AdjoinRoot.eval₂_root p0)
  rw [hom_eval₂, map_zero] at this
  have e : ψ.comp (algebraMap A (Localization.Away (algebraMap A (AdjoinRoot p0) s))) =
      (ψ.comp (algebraMap (AdjoinRoot p0) _)).comp (AdjoinRoot.of p0) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, ← AdjoinRoot.algebraMap_eq]
    rw [← IsScalarTower.algebraMap_apply]
  rw [e]
  exact this

end General

theorem exists_algEquiv_of_roots (K : Type*) [Field K] (q : K[X]) (hq : Irreducible q)
    (hm : q.Monic) (ρ ρ' : AlgebraicClosure K) (h : aeval ρ q = 0) (h' : aeval ρ' q = 0) :
    ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, τ ρ = ρ' := by
  have e1 := minpoly.eq_of_irreducible_of_monic hq h hm
  have e2 := minpoly.eq_of_irreducible_of_monic hq h' hm
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure K)).1 (e2.symm.trans e1)
  exact ⟨τ, hτ⟩

theorem loc_spec (K : Type*) [Field K] (p0 : (Polynomial K)[X]) (hm : p0.Monic)
    (hd : 0 < p0.natDegree) (s : Polynomial K) (c : K) (hs : s.eval c ≠ 0)
    (hirr : Irreducible (p0.map (Polynomial.evalRingHom c))) :
    (∃ ψ : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+* AlgebraicClosure K,
      ψ.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c)) ∧
    ∀ ψ ψ' : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+*
        AlgebraicClosure K,
      ψ.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) →
      ψ'.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) →
      ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        ψ' = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ := by
  set φ := (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) with hφ
  constructor
  · have hdeg : (p0.map φ).degree ≠ 0 := by
      have : 0 < (p0.map φ).natDegree := by rw [hm.natDegree_map]; exact hd
      exact (natDegree_pos_iff_degree_pos.1 this).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    refine loc_exists_hom p0 s φ ?_ ρ ?_
    · simpa [φ] using hs
    · rwa [IsRoot, eval_map] at hρ
  · intro ψ ψ' hψ hψ'
    have hroot : ∀ χ : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+*
        AlgebraicClosure K, χ.comp (algebraMap (Polynomial K) _) = φ →
        aeval (χ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0)))
          (p0.map (Polynomial.evalRingHom c)) = 0 := by
      intro χ hχ
      rw [aeval_def, eval₂_map, ← hφ, ← hχ]
      exact loc_root_eval p0 s χ
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_roots K _ hirr (hm.map _) _ _ (hroot ψ hψ) (hroot ψ' hψ')
    refine ⟨τ, loc_hom_ext p0 s ?_ ?_⟩
    · rw [hψ', RingHom.comp_assoc, hψ]
      refine RingHom.ext fun a => ?_
      simp [φ]
    · rw [← hτ]
      rfl

end KLOS.HilbertRatFunc

end

end

/- Adapted from Arithmetic/HilbertRatFunc/SetupAux3.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

variable {A N : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field N] [Algebra A N]

abbrev rootMap (ζ : N) : AdjoinRoot (minpoly A ζ) →ₐ[A] N :=
  AdjoinRoot.liftAlgHom (minpoly A ζ) (Algebra.ofId A N) ζ
    (show eval₂ (Algebra.ofId A N : A →+* N) ζ (minpoly A ζ) = 0 from minpoly.aeval A ζ)

theorem rootMap_mk (ζ : N) (q : A[X]) : rootMap (A := A) ζ (AdjoinRoot.mk _ q) = aeval ζ q := by
  exact (AdjoinRoot.liftAlgHom_mk _ _ _ _ q).trans rfl

theorem rootMap_injective (hA : Function.Injective (algebraMap A N)) {ζ : N}
    (hint : IsIntegral A ζ) : Function.Injective (rootMap (A := A) ζ) := by
  haveI : Module.IsTorsionFree A N := Module.isTorsionFree_iff_algebraMap_injective.2 hA
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [rootMap_mk] at hx
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd hint hx)

abbrev LocR (ζ : N) (s : A) := Localization.Away (algebraMap A (AdjoinRoot (minpoly A ζ)) s)

theorem rootMap_isUnit (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    ∀ y : Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s),
      IsUnit (rootMap (A := A) ζ y) := by
  rintro ⟨_, n, rfl⟩
  simp only [map_pow, AlgHom.commutes]
  exact (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hA).2 hs)).pow n

def locMap (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    LocR ζ s →ₐ[A] N :=
  IsLocalization.liftAlgHom (rootMap_isUnit hA ζ hs)

abbrev ringS (hA : Function.Injective (algebraMap A N)) (ζ : N) {s : A} (hs : s ≠ 0) :
    Subalgebra A N :=
  (locMap hA ζ hs).range

variable (hA : Function.Injective (algebraMap A N)) {ζ : N} {s : A} (hs : s ≠ 0)

theorem locMap_algebraMap (x : AdjoinRoot (minpoly A ζ)) :
    locMap hA ζ hs (algebraMap _ (LocR ζ s) x) = rootMap ζ x := by
  rw [locMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem locMap_injective (hint : IsIntegral A ζ) : Function.Injective (locMap hA ζ hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s)) z
  have h := congrArg (locMap hA ζ hs) (IsLocalization.mk'_spec (LocR ζ s) x y)
  rw [map_mul, hz, zero_mul, locMap_algebraMap] at h
  have hx : x = 0 := rootMap_injective hA hint (by rw [← h, map_zero])
  rw [hx]
  exact IsLocalization.mk'_zero _

theorem zeta_mem_ringS : ζ ∈ ringS hA ζ hs := by
  refine ⟨algebraMap (AdjoinRoot (minpoly A ζ)) (LocR ζ s) (AdjoinRoot.root _), ?_⟩
  change locMap hA ζ hs _ = _
  rw [locMap_algebraMap]
  simp [rootMap]

theorem inv_mem_ringS : (algebraMap A N s)⁻¹ ∈ ringS hA ζ hs := by
  refine ⟨IsLocalization.Away.invSelf (algebraMap A (AdjoinRoot (minpoly A ζ)) s), ?_⟩
  have h := congrArg (locMap hA ζ hs)
    (IsLocalization.Away.mul_invSelf (S := LocR ζ s) (algebraMap A (AdjoinRoot (minpoly A ζ)) s))
  rw [map_mul, map_one, locMap_algebraMap, AlgHom.commutes] at h
  change locMap hA ζ hs _ = _
  exact (eq_inv_of_mul_eq_one_right h)

theorem adjoin_le_ringS : Algebra.adjoin A {ζ} ≤ ringS hA ζ hs :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (zeta_mem_ringS hA hs))

theorem mem_ringS_of_mul_mem {γ : N} (h : algebraMap A N s * γ ∈ Algebra.adjoin A {ζ}) :
    γ ∈ ringS hA ζ hs := by
  have := Subalgebra.mul_mem _ (inv_mem_ringS hA hs) (adjoin_le_ringS hA hs h)
  rwa [← mul_assoc, inv_mul_cancel₀ ((map_ne_zero_iff _ hA).2 hs), one_mul] at this

theorem exists_pow_mul_mem_adjoin {x : N} (hx : x ∈ ringS hA ζ hs) :
    ∃ n : ℕ, algebraMap A N s ^ n * x ∈ Algebra.adjoin A {ζ} := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨⟨y, m⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A (AdjoinRoot (minpoly A ζ)) s)) z
  obtain ⟨n, hn⟩ := m.2
  refine ⟨n, ?_⟩
  have h := congrArg (locMap hA ζ hs) (IsLocalization.mk'_spec (LocR ζ s) y m)
  rw [map_mul, locMap_algebraMap, locMap_algebraMap, ← hn, map_pow, AlgHom.commutes] at h
  change _ * locMap hA ζ hs (IsLocalization.mk' (LocR ζ s) y m) ∈ _
  rw [mul_comm, h]
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    rw [rootMap_mk]
    exact aeval_mem_adjoin_singleton A ζ

theorem map_mem_ringS (σ : N →ₐ[A] N) (hσ : σ ζ ∈ ringS hA ζ hs) {x : N}
    (hx : x ∈ ringS hA ζ hs) : σ x ∈ ringS hA ζ hs := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_adjoin hA hs hx
  have h1 : σ (algebraMap A N s ^ n * x) ∈ ringS hA ζ hs := by
    have : Algebra.adjoin A {ζ} ≤ (ringS hA ζ hs).comap σ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hσ)
    exact this hn
  rw [map_mul, map_pow, AlgHom.commutes] at h1
  have := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (inv_mem_ringS hA hs) n) h1
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ((map_ne_zero_iff _ hA).2 hs), one_pow,
    one_mul] at this

def restrictEquiv (S : Subalgebra A N) (σ : N ≃ₐ[A] N) (h : ∀ x ∈ S, σ x ∈ S)
    (h' : ∀ x ∈ S, σ.symm x ∈ S) : S ≃ₐ[A] S where
  toFun x := ⟨σ x.1, h x.1 x.2⟩
  invFun x := ⟨σ.symm x.1, h' x.1 x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)
  commutes' a := Subtype.ext (σ.commutes a)

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Setup.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

universe u v

namespace KLOS.HilbertRatFunc

def specHom (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L] (c : K) :
    Polynomial K →+* L :=
  (algebraMap K L).comp (Polynomial.evalRingHom c)

theorem exists_setup (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X])
    (N : Type u) [Field N] [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
    [IsGalois (RatFunc K) N]
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra N Ω]
    (Γ : Finset ((Polynomial N)[X])) (hne : Γ.Nonempty)
    (hmon : ∀ g ∈ Γ, g.Monic)
    (hprod : g0.map (Polynomial.mapRingHom
      ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)))) = ∏ g ∈ Γ, g)
    (hirr : ∀ g ∈ Γ, Irreducible (g.map (Polynomial.mapRingHom (algebraMap N Ω))))
    (htrans : ∀ g ∈ Γ, ∀ g' ∈ Γ, ∃ σ : N ≃ₐ[RatFunc K] N,
      g.map (Polynomial.mapRingHom (σ : N →+* N)) = g') :
    ∃ (s : Polynomial K) (p0 : (Polynomial K)[X]) (R : Type u) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra (Polynomial K) R) (Γ' : Finset ((Polynomial R)[X])),
      s ≠ 0 ∧ Γ'.Nonempty ∧ p0.Monic ∧ 0 < p0.natDegree ∧
      Irreducible (p0.map (algebraMap (Polynomial K) (RatFunc K))) ∧
      (∀ g ∈ Γ', g.Monic) ∧
      g0.map (Polynomial.mapRingHom (algebraMap (Polynomial K) R)) = ∏ g ∈ Γ', g ∧
      (∃ ι : R →+* Ω, Function.Injective ι ∧ ∀ g ∈ Γ', Irreducible (g.map (Polynomial.mapRingHom ι))) ∧
      (∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ σ : R ≃ₐ[Polynomial K] R,
        g.map (Polynomial.mapRingHom (σ : R →+* R)) = g') ∧
      (∀ r : R, r ≠ 0 → ∃ a : Polynomial K, a ≠ 0 ∧ ∀ c : K, a.eval c ≠ 0 →
        ∀ ψ : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c → ψ r ≠ 0) ∧
      (∀ c : K, s.eval c ≠ 0 → Irreducible (p0.map (Polynomial.evalRingHom c)) →
        (∃ ψ : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c) ∧
        ∀ ψ ψ' : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c →
          ψ'.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c →
          ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
            ψ' = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ) := by
  classical
  letI : Algebra (Polynomial K) N :=
    ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K))).toAlgebra
  haveI : IsScalarTower (Polynomial K) (RatFunc K) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA : Function.Injective (algebraMap (Polynomial K) N) :=
    (algebraMap (RatFunc K) N).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨ζ, hint, hζ⟩ := exists_integral_generator (Polynomial K) (RatFunc K) N
  let coeffs : Finset N := Γ.biUnion fun g => g.support.biUnion fun i =>
    (g.coeff i).support.image fun j => (g.coeff i).coeff j
  let T : Finset N := coeffs ∪ Finset.univ.image fun σ : N ≃ₐ[RatFunc K] N => σ ζ
  obtain ⟨s, hs, hsT⟩ := exists_mul_mem_adjoin_finset (A := Polynomial K) hζ T
  have hcoeff : ∀ g ∈ Γ, ∀ i j, (g.coeff i).coeff j ∈ ringS hA ζ hs := by
    intro g hg i j
    by_cases h : (g.coeff i).coeff j = 0
    · rw [h]; exact Subalgebra.zero_mem _
    · apply mem_ringS_of_mul_mem hA hs
      apply hsT
      apply Finset.mem_union_left
      simp only [coeffs, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨g, hg, i, ?_, j, ?_, rfl⟩
      · rw [mem_support_iff]; intro h0; apply h; rw [h0, coeff_zero]
      · rwa [mem_support_iff]
  have hσS : ∀ σ : N ≃ₐ[RatFunc K] N, ∀ x ∈ ringS hA ζ hs, σ x ∈ ringS hA ζ hs := by
    intro σ x hx
    refine map_mem_ringS hA hs ((σ.restrictScalars (Polynomial K)) : N →ₐ[Polynomial K] N) ?_ hx
    apply mem_ringS_of_mul_mem hA hs
    apply hsT
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩
  set S := ringS hA ζ hs with hSdef
  let v : S →+* N := S.val.toRingHom
  have hv : Function.Injective v := Subtype.val_injective
  have hMinj : Function.Injective (Polynomial.map (Polynomial.mapRingHom v)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hv)
  have hlift : ∀ g ∈ Γ, ∃ g' : (Polynomial S)[X], g'.map (Polynomial.mapRingHom v) = g := by
    intro g hg
    have : g ∈ Polynomial.lifts (Polynomial.mapRingHom v) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      have : g.coeff i ∈ Polynomial.lifts v := by
        rw [lifts_iff_coeff_lifts]
        intro j
        exact ⟨⟨_, hcoeff g hg i j⟩, rfl⟩
      rw [mem_lifts] at this
      obtain ⟨q, hq⟩ := this
      exact ⟨q, hq⟩
    rwa [mem_lifts] at this
  choose! L hL using hlift
  have hLinj : Set.InjOn L Γ := fun g1 h1 g2 h2 h => by rw [← hL g1 h1, ← hL g2 h2, h]
  refine ⟨s, minpoly (Polynomial K) ζ, S, inferInstance, inferInstance, inferInstance, Γ.image L,
    hs, hne.image L, minpoly.monic hint, minpoly.natDegree_pos hint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hint]
    exact minpoly.irreducible hint.tower_top
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact Polynomial.monic_of_injective (Polynomial.map_injective _ hv)
      (by rw [hL g hg]; exact hmon g hg)
  · apply hMinj
    have hvA : v.comp (algebraMap (Polynomial K) S) =
        (algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp, hvA, hprod, Polynomial.map_prod,
      Finset.prod_image hLinj]
    exact (Finset.prod_congr rfl fun g hg => hL g hg).symm
  · refine ⟨(algebraMap N Ω).comp v, (algebraMap N Ω).injective.comp hv, ?_⟩
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    rw [← Polynomial.mapRingHom_comp, ← Polynomial.map_map, hL g hg]
    exact hirr g hg
  · intro g1' h1 g2' h2
    obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨σ, hσ⟩ := htrans g1 hg1 g2 hg2
    let σR := restrictEquiv S (σ.restrictScalars (Polynomial K)) (fun x hx => hσS σ x hx)
      (fun x hx => hσS σ.symm x hx)
    refine ⟨σR, hMinj ?_⟩
    have hc : v.comp (σR : S →+* S) = (σ : N →+* N).comp v := RingHom.ext fun _ => rfl
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp, hc, ← Polynomial.mapRingHom_comp,
      ← Polynomial.map_map, hL g1 hg1, hL g2 hg2, hσ]
  · intro r hr
    have halg : IsAlgebraic (Polynomial K) r := by
      rw [← isAlgebraic_algHom_iff S.val Subtype.val_injective]
      exact (IsFractionRing.isAlgebraic_iff (Polynomial K) (RatFunc K) N).2
        (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨q, hq0, hq⟩ := exists_aeval_eq_zero_coeff_zero_ne_zero hr halg
    refine ⟨q.coeff 0, hq0, fun c hc ψ hψ => map_ne_zero_of_aeval_eq_zero hq ψ ?_⟩
    rw [← RingHom.comp_apply, hψ]
    simpa [specHom] using hc
  · intro c hc hirrc
    obtain ⟨⟨ψL, hψL⟩, huniq⟩ := loc_spec K (minpoly _ ζ) (minpoly.monic hint)
      (minpoly.natDegree_pos hint) s c hc hirrc
    let e := AlgEquiv.ofInjective (locMap hA ζ hs) (locMap_injective hA hs hint)
    have he : (e : LocR ζ s →+* S).comp (algebraMap (Polynomial K) (LocR ζ s)) =
        algebraMap (Polynomial K) S := RingHom.ext e.commutes
    have he' : (e.symm : S →+* LocR ζ s).comp (algebraMap (Polynomial K) S) =
        algebraMap (Polynomial K) (LocR ζ s) := RingHom.ext e.symm.commutes
    refine ⟨⟨ψL.comp (e.symm : S →+* LocR ζ s), ?_⟩, ?_⟩
    · rw [RingHom.comp_assoc, he', hψL]
      rfl
    · intro ψ ψ' hψ hψ'
      have key : ∀ χ : S →+* AlgebraicClosure K,
          χ.comp (algebraMap (Polynomial K) S) = specHom K (AlgebraicClosure K) c →
          (χ.comp (e : LocR ζ s →+* S)).comp (algebraMap (Polynomial K) (LocR ζ s)) =
            (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) := by
        intro χ hχ
        rw [RingHom.comp_assoc, he, hχ]
        rfl
      obtain ⟨τ, hτ⟩ := huniq _ _ (key ψ hψ) (key ψ' hψ')
      refine ⟨τ, RingHom.ext fun x => ?_⟩
      have := congrArg (fun f => f (e.symm x)) hτ
      simp only [RingHom.comp_apply] at this
      have hx : (e : LocR ζ s →+* S) (e.symm x) = x := e.apply_symm_apply x
      rwa [hx] at this

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/FinalAux1.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem isUnit_of_isUnit_map {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r)
    (p : R[X]) (h : IsUnit (p.map f)) : IsUnit p := by
  have hdeg : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p]; exact natDegree_eq_zero_of_isUnit h
  rw [eq_C_of_natDegree_eq_zero hdeg] at h ⊢
  rw [Polynomial.map_C, isUnit_C] at h
  exact isUnit_C.mpr (hu _ h)

theorem isUnit_of_forall_dvd {M : Type*} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    {ι : Type*} (s : Finset ι) (P : ι → M) (hirr : ∀ i ∈ s, Irreducible (P i)) (a b : M)
    (hab : a * b = ∏ i ∈ s, P i) (hsq : Squarefree (a * b)) (hdiv : ∀ i ∈ s, P i ∣ a) :
    IsUnit b := by
  by_contra hb
  have hb0 : b ≠ 0 := by rintro rfl; exact hsq.ne_zero (mul_zero a)
  obtain ⟨π, hπ, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
  have hπp : Prime π := hπ.prime
  obtain ⟨i, hi, hπi⟩ := (hπp.dvd_finset_prod_iff P).mp (hab ▸ dvd_mul_of_dvd_right hπb a)
  have hπa : π ∣ a := hπi.trans (hdiv i hi)
  exact hπ.not_isUnit (hsq π (mul_dvd_mul hπa hπb))

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/FinalAux2.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem squarefree_of_squarefree_map {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (χ : R →+* L) (hχ : Function.Injective χ) {p : R[X]} (hp : p.Monic)
    (hsq : Squarefree (p.map χ)) : Squarefree p := by
  intro x hx
  have hu : IsUnit (x.map χ) := hsq _ (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd χ hx)
  have hdeg : x.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hχ x]; exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg] at hx ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hx
  have h1 := hx p.natDegree
  rw [hp.coeff_natDegree] at h1
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one h1))

theorem resultant_derivative_map {R S : Type*} [CommRing R] [CommRing S] (χ : R →+* S) (p : R[X])
    (h1 : (p.map χ).natDegree = p.natDegree)
    (h2 : ((derivative p).map χ).natDegree = (derivative p).natDegree) :
    resultant (p.map χ) (derivative (p.map χ)) = χ (resultant p (derivative p)) := by
  rw [← resultant_map_map, derivative_map]
  simp only [h1, h2]

theorem squarefree_of_resultant_ne_zero {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p.Monic) (hres : resultant p (derivative p) ≠ 0) : Squarefree p := by
  let L := FractionRing R
  let χ : R →+* L := algebraMap R L
  have hχ : Function.Injective χ := IsFractionRing.injective R L
  have h' : resultant (p.map χ) (derivative (p.map χ)) ≠ 0 := by
    rw [resultant_derivative_map χ p (natDegree_map_eq_of_injective hχ _)
      (natDegree_map_eq_of_injective hχ _)]
    exact fun h => hres (hχ (by rw [h, map_zero]))
  have hcop : IsCoprime (p.map χ) (derivative (p.map χ)) := by
    by_contra hc
    exact h' (resultant_eq_zero_iff.mpr ⟨Or.inl (hp.map χ).ne_zero, hc⟩)
  exact squarefree_of_squarefree_map χ hχ hp (Polynomial.Separable.squarefree hcop)

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Final.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem irreducible_of_transitive (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X]) (hm : g0.Monic) (c : K)
    {R : Type*} [CommRing R] [IsDomain R] [Algebra (Polynomial K) R]
    (Γ' : Finset ((Polynomial R)[X])) (hne : Γ'.Nonempty)
    (hprod : g0.map (Polynomial.mapRingHom (algebraMap (Polynomial K) R)) = ∏ g ∈ Γ', g)
    (ψ0 : R →+* AlgebraicClosure K)
    (hψ0 : ψ0.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c)
    (hirr : ∀ g ∈ Γ', Irreducible (g.map (Polynomial.mapRingHom ψ0)))
    (htrans : ∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ σ : R ≃ₐ[Polynomial K] R,
      g.map (Polynomial.mapRingHom (σ : R →+* R)) = g')
    (hconj : ∀ σ : R ≃ₐ[Polynomial K] R, ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ψ0.comp (σ : R →+* R) = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ0)
    (hsq : Squarefree (g0.map (Polynomial.mapRingHom (specHom K (AlgebraicClosure K) c)))) :
    Irreducible (g0.map (Polynomial.mapRingHom (Polynomial.evalRingHom c))) := by
  classical
  set Kb := AlgebraicClosure K
  let P : (Polynomial R)[X] → (Polynomial Kb)[X] := fun g => g.map (mapRingHom ψ0)
  let φ : (Polynomial K)[X] →+* (Polynomial Kb)[X] := mapRingHom (mapRingHom (algebraMap K Kb))
  have hφ : ∀ (τ : Kb ≃ₐ[K] Kb) (w : (Polynomial K)[X]),
      (φ w).map (mapRingHom (τ : Kb →+* Kb)) = φ w := by
    intro τ w
    have : (τ : Kb →+* Kb).comp (algebraMap K Kb) = algebraMap K Kb := by
      ext x; simp
    simp only [φ, coe_mapRingHom, Polynomial.map_map]
    rw [mapRingHom_comp, this]
  have hP : ∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ τ : Kb ≃ₐ[K] Kb, (P g).map (mapRingHom (τ : Kb →+* Kb)) = P g' := by
    intro g hg g' hg'
    obtain ⟨σ, hσ⟩ := htrans g hg g' hg'
    obtain ⟨τ, hτ⟩ := hconj σ
    refine ⟨τ, ?_⟩
    simp only [P, ← hσ, Polynomial.map_map]
    rw [mapRingHom_comp, mapRingHom_comp, hτ]
  have horb : ∀ w, (∃ g ∈ Γ', P g ∣ φ w) → ∀ g' ∈ Γ', P g' ∣ φ w := by
    rintro w ⟨g, hg, hdvd⟩ g' hg'
    obtain ⟨τ, hτ⟩ := hP g hg g' hg'
    have := map_dvd (mapRingHom (mapRingHom (τ : Kb →+* Kb))) hdvd
    simpa only [coe_mapRingHom, hτ, hφ] using this
  have hspec : φ (g0.map (mapRingHom (evalRingHom c))) =
      g0.map (mapRingHom (specHom K Kb c)) := by
    simp only [φ, coe_mapRingHom, Polynomial.map_map, ← mapRingHom_comp, specHom]
  have hfbar : φ (g0.map (mapRingHom (evalRingHom c))) = ∏ g ∈ Γ', P g := by
    rw [hspec, ← hψ0, ← mapRingHom_comp, ← Polynomial.map_map, hprod, Polynomial.map_prod]
  have hsq' : Squarefree (φ (g0.map (mapRingHom (evalRingHom c)))) := hspec ▸ hsq
  have hrefl : ∀ v : (Polynomial K)[X], IsUnit (φ v) → IsUnit v := by
    intro v hv
    refine isUnit_of_isUnit_map (mapRingHom (algebraMap K Kb))
      (Polynomial.map_injective _ (algebraMap K Kb).injective) ?_ v hv
    intro r hr
    refine isUnit_of_isUnit_map (algebraMap K Kb) (algebraMap K Kb).injective ?_ r hr
    intro x hx
    exact (isUnit_iff_ne_zero.mpr fun h => by simp [h] at hx)
  obtain ⟨g₁, hg₁⟩ := hne
  refine irreducible_iff.mpr ⟨fun h => ?_, fun u v huv => ?_⟩
  · have := h.map φ
    rw [hfbar] at this
    exact (hirr g₁ hg₁).not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ hg₁) this)
  · have e : φ u * φ v = ∏ g ∈ Γ', P g := by rw [← map_mul, ← huv, hfbar]
    have hsquv : Squarefree (φ u * φ v) := by rw [← map_mul, ← huv]; exact hsq'
    by_cases hex : ∃ g ∈ Γ', P g ∣ φ u
    · exact Or.inr (hrefl v (isUnit_of_forall_dvd Γ' P hirr _ _ e hsquv (horb u hex)))
    · have hv : ∀ g ∈ Γ', P g ∣ φ v := by
        refine horb v ⟨g₁, hg₁, ?_⟩
        have hpr : Prime (P g₁) := (hirr g₁ hg₁).prime
        rcases hpr.dvd_or_dvd (e ▸ Finset.dvd_prod_of_mem P hg₁) with h | h
        · exact absurd ⟨g₁, hg₁, h⟩ hex
        · exact h
      rw [mul_comm] at e hsquv
      exact Or.inl (hrefl u (isUnit_of_forall_dvd Γ' P hirr _ _ e hsquv hv))

theorem exists_squarefree_spec (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X]) (hm : g0.Monic)
    (hirr : Irreducible (g0.map (Polynomial.mapRingHom
      (algebraMap (Polynomial K) (RatFunc K))))) :
    ∃ a : Polynomial K, a ≠ 0 ∧ ∀ c : K, a.eval c ≠ 0 →
      Squarefree (g0.map (Polynomial.mapRingHom (specHom K (AlgebraicClosure K) c))) := by
  classical
  set Kb := AlgebraicClosure K
  let F := RatFunc K
  let L := FractionRing (Polynomial F)
  let φ1 : (Polynomial (Polynomial K)) →+* L :=
    (algebraMap (Polynomial F) L).comp (mapRingHom (algebraMap (Polynomial K) F))
  have hφ1 : Function.Injective φ1 :=
    (IsFractionRing.injective (Polynomial F) L).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) F))
  have hmF := hm.map (mapRingHom (algebraMap (Polynomial K) F))
  have hirrL : Irreducible (g0.map φ1) := by
    rw [← Polynomial.map_map]
    exact (hmF.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hres : resultant g0 (derivative g0) ≠ 0 := by
    intro h
    have h' := resultant_derivative_map φ1 g0 (natDegree_map_eq_of_injective hφ1 _)
      (natDegree_map_eq_of_injective hφ1 _)
    rw [h, map_zero] at h'
    exact resultant_ne_zero _ _ hirrL.separable h'
  obtain ⟨j, hj⟩ : ∃ j, (resultant g0 (derivative g0)).coeff j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hres (Polynomial.ext (by simpa using hc))
  refine ⟨_, hj, fun c hc => ?_⟩
  let ψ := mapRingHom (specHom K Kb c)
  have hmψ := hm.map ψ
  apply squarefree_of_resultant_ne_zero hmψ
  have hd1 : (g0.map ψ).natDegree = g0.natDegree := hm.natDegree_map ψ
  have hd2 : ((derivative g0).map ψ).natDegree = (derivative g0).natDegree := by
    rw [← derivative_map, natDegree_derivative, natDegree_derivative, hd1]
  rw [resultant_derivative_map ψ g0 hd1 hd2]
  intro h
  have := congrArg (fun q => q.coeff j) h
  simp only [ψ, coe_mapRingHom, coeff_map, coeff_zero, specHom, RingHom.comp_apply,
    coe_evalRingHom] at this
  exact hc ((algebraMap K Kb).injective (by simpa using this))

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Core.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem core (K : Type*) [Field K] [CharZero K] (hK : KLOS.IsHilbertian K)
    (g : (Polynomial (Polynomial K))[X]) (hm : g.Monic)
    (hirr : Irreducible (g.map (Polynomial.mapRingHom
      (algebraMap (Polynomial K) (RatFunc K))))) :
    {c : K | Irreducible (g.map (Polynomial.mapRingHom (Polynomial.evalRingHom c)))}.Infinite := by
  classical
  have hGm : (g.map (Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K)))).Monic :=
    hm.map _
  obtain ⟨N, hfd, hgal, Γ, hΓm, hΓprod, hΓirr, hΓtrans⟩ :=
    exists_galois_factorization (RatFunc K) _ hGm hirr
  have hprod : g.map (Polynomial.mapRingHom
      ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)))) = ∏ g ∈ Γ, g := by
    rw [← hΓprod, Polynomial.map_map, ← Polynomial.mapRingHom_comp]
  have hΓne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.prod_empty] at hΓprod
    have h1 : (g.map (Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K)))) = 1 := by
      apply Polynomial.map_injective (Polynomial.mapRingHom (algebraMap (RatFunc K) N))
        (Polynomial.map_injective _ (algebraMap (RatFunc K) N).injective)
      simpa using hΓprod
    exact hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  obtain ⟨s, p0, R, _, _, _, Γ', hs, hΓ'ne, hp0m, hp0d, hp0irr, hΓ'm, hΓ'prod, ⟨ι, hιinj, hιirr⟩,
    hΓ'trans, hnz, hspec⟩ :=
    exists_setup K g N (AlgebraicClosure (RatFunc K)) Γ hΓne hΓm hprod hΓirr hΓtrans
  have hp0irrA : Irreducible p0 := (hp0m.irreducible_iff_irreducible_map_fraction_map).2 hp0irr
  have hsep : (p0.map (algebraMap (Polynomial K) (RatFunc K))).Separable := hp0irr.separable
  have hH := hK p0 hp0irrA hp0d hsep
  letI : Algebra R (AlgebraicClosure (RatFunc K)) := ι.toAlgebra
  have hN : ∀ g' ∈ Γ', ∃ sg : R, sg ≠ 0 ∧ ∀ φ : R →+* AlgebraicClosure K, φ sg ≠ 0 →
      Irreducible (g'.map (Polynomial.mapRingHom φ)) := by
    intro g' hg'
    obtain ⟨sg, h0, h⟩ := exists_spec_irreducible (R := R) (Ω := AlgebraicClosure (RatFunc K))
      hιinj g' (hΓ'm g' hg') (hιirr g' hg')
    exact ⟨sg, h0, fun φ hφ => h (AlgebraicClosure K) φ hφ⟩
  choose! sN hsN0 hsN using hN
  have hrN : ∏ g' ∈ Γ', sN g' ≠ 0 := Finset.prod_ne_zero_iff.2 fun g' hg' => hsN0 g' hg'
  obtain ⟨a, ha0, ha⟩ := hnz _ hrN
  obtain ⟨a', ha'0, ha'⟩ := exists_squarefree_spec K g hm hirr
  have hbad : {c : K | (s * a * a').eval c = 0}.Finite := by
    have h0 : s * a * a' ≠ 0 := mul_ne_zero (mul_ne_zero hs ha0) ha'0
    exact Polynomial.finite_setOf_isRoot h0
  refine (hH.diff hbad).mono ?_
  rintro c ⟨hcH, hcbad⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_mul, mul_eq_zero, not_or] at hcbad
  obtain ⟨⟨hcs, hca⟩, hca'⟩ := hcbad
  obtain ⟨⟨ψ0, hψ0⟩, hconjAll⟩ := hspec c hcs hcH
  have hψrN : ψ0 (∏ g' ∈ Γ', sN g') ≠ 0 := ha c hca ψ0 hψ0
  rw [map_prod, Finset.prod_ne_zero_iff] at hψrN
  refine irreducible_of_transitive K g hm c Γ' hΓ'ne hΓ'prod ψ0 hψ0 ?_ hΓ'trans ?_ (ha' c hca')
  · intro g' hg'
    exact hsN g' hg' ψ0 (hψrN g' hg')
  · intro σ
    refine hconjAll ψ0 (ψ0.comp (σ : R →+* R)) hψ0 ?_
    have : (σ : R →+* R).comp (algebraMap (Polynomial K) R) = algebraMap (Polynomial K) R :=
      RingHom.ext σ.commutes
    rw [RingHom.comp_assoc, this]
    exact hψ0

end KLOS.HilbertRatFunc

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Bridge.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc.Bridge

theorem irreducible_scaleRoots_of_irreducible {E : Type*} [Field E] {p : E[X]} {s : E}
    (hs : s ≠ 0) (hp : Irreducible p) : Irreducible (p.scaleRoots s) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hback : ∀ q : E[X], (q.scaleRoots s).scaleRoots s⁻¹ = q := fun q => by
    rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one]
  refine ⟨fun hu => hp.not_isUnit ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at hu
    exact isUnit_iff_degree_eq_zero.mpr hu
  · have hne : a * b ≠ 0 := hab ▸ scaleRoots_ne_zero hp0 s
    have ha : a ≠ 0 := left_ne_zero_of_mul hne
    have hb : b ≠ 0 := right_ne_zero_of_mul hne
    have hpe : p = a.scaleRoots s⁻¹ * b.scaleRoots s⁻¹ := by
      rw [← mul_scaleRoots' _ _ _ (by simp [ha, hb]), ← hab, hback]
    rcases hp.isUnit_or_isUnit hpe with h | h
    · left
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h
      exact isUnit_iff_degree_eq_zero.mpr h
    · right
      rw [isUnit_iff_degree_eq_zero, degree_scaleRoots] at h
      exact isUnit_iff_degree_eq_zero.mpr h

theorem irreducible_scaleRoots_iff {E : Type*} [Field E] {p : E[X]} {s : E}
    (hs : s ≠ 0) : Irreducible (p.scaleRoots s) ↔ Irreducible p := by
  refine ⟨fun h => ?_, irreducible_scaleRoots_of_irreducible hs⟩
  have := irreducible_scaleRoots_of_irreducible (inv_ne_zero hs) h
  rwa [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one] at this

theorem irreducible_map_integralNormalization_iff {R E : Type*} [CommRing R] [Field E]
    (p : R[X]) (ψ : R →+* E) (h : ψ p.leadingCoeff ≠ 0) :
    Irreducible (p.integralNormalization.map ψ) ↔ Irreducible (p.map ψ) := by
  have hrel : p.integralNormalization.map ψ * C (ψ p.leadingCoeff) =
      (p.map ψ).scaleRoots (ψ p.leadingCoeff) := by
    rw [← map_scaleRoots _ _ _ h, ← integralNormalization_mul_C_leadingCoeff, Polynomial.map_mul,
      map_C]
  rw [← irreducible_mul_isUnit (isUnit_C.mpr (IsUnit.mk0 _ h)), hrel,
    irreducible_scaleRoots_iff h]

variable (K : Type*) [Field K]

def beta : (Polynomial (Polynomial K)) →+* Polynomial (RatFunc K) :=
  (mapRingHom (algebraMap (Polynomial K) (RatFunc K))).comp
    (Bivariate.swap (R := K)).toRingEquiv.toRingHom

theorem beta_injective : Function.Injective (beta K) := by
  intro x y h
  have := Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K)) h
  exact (Bivariate.swap (R := K)).injective this

theorem beta_swap (p : Polynomial (Polynomial K)) :
    beta K (Bivariate.swap p) = p.map (algebraMap (Polynomial K) (RatFunc K)) := by
  have h := (Bivariate.swap (R := K)).symm_apply_apply p
  rw [Bivariate.swap_symm] at h
  simp [beta, h]

theorem beta_C_C (x : K) : beta K (C (C x)) = C (algebraMap K (RatFunc K) x) := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_C_C]
  simp

theorem beta_C_X : beta K (C X) = X := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_X]
  simp

theorem beta_X : beta K X = C RatFunc.X := by
  simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, Bivariate.swap_Y]
  simp

theorem evalRingHom_comp_beta (c : K) :
    (evalRingHom (algebraMap K (RatFunc K) c)).comp (beta K) =
      (algebraMap (Polynomial K) (RatFunc K)).comp (mapRingHom (evalRingHom c)) := by
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
  · ext x
    simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_C_C]
    simp
  · simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_X]
    simp
  · simp only [beta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Bivariate.swap_Y]
    simp

theorem exists_clear (f : (Polynomial (RatFunc K))[X]) :
    ∃ q : Polynomial K, q ≠ 0 ∧ ∃ f1 : (Polynomial (Polynomial K))[X],
      f1.map (beta K) = C (C (algebraMap (Polynomial K) (RatFunc K) q)) * f := by
  letI : Algebra (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) := Polynomial.algebra _ _
  have halg : algebraMap (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) =
      mapRingHom (algebraMap (Polynomial K) (RatFunc K)) := by
    ext : 1 <;> simp [Polynomial.algebra]
  haveI : IsLocalization ((nonZeroDivisors (Polynomial K)).map (C : Polynomial K →+* _))
      (Polynomial (RatFunc K)) := Polynomial.isLocalization _ _
  obtain ⟨b, hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ((nonZeroDivisors (Polynomial K)).map C) f
  obtain ⟨q, hq, rfl⟩ := Submonoid.mem_map.mp hb
  refine ⟨q, nonZeroDivisors.ne_zero hq,
    (IsLocalization.integerNormalization ((nonZeroDivisors (Polynomial K)).map C) f).map
      (Bivariate.swap (R := K)).toRingEquiv.toRingHom, ?_⟩
  have hcomp : (beta K).comp (Bivariate.swap (R := K)).toRingEquiv.toRingHom =
      algebraMap (Polynomial (Polynomial K)) (Polynomial (RatFunc K)) := by
    rw [halg]; exact RingHom.ext fun p => beta_swap K p
  rw [Polynomial.map_map, hcomp, hspec, Algebra.smul_def]
  simp [halg]

theorem finite_eval_eq_zero {a : Polynomial (Polynomial K)} (ha : a ≠ 0) :
    {c : K | mapRingHom (evalRingHom c) a = 0}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, a.coeff n ≠ 0 := by
    by_contra h; push Not at h; exact ha (Polynomial.ext h)
  refine (finite_setOf_isRoot hn).subset fun c hc => ?_
  have := congrArg (fun p => p.coeff n) hc
  simpa [coeff_map] using this

end KLOS.HilbertRatFunc.Bridge

end

end


/- Adapted from Arithmetic/HilbertRatFunc/Main.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section

open Polynomial

namespace KLOS

open HilbertRatFunc.Bridge in
theorem isHilbertian_ratFunc_of_isHilbertian (K : Type*) [Field K] [CharZero K]
    (h : IsHilbertian K) : IsHilbertian (RatFunc K) := by
  intro f hf hdeg _
  obtain ⟨q, hq, f1, hf1⟩ := exists_clear K f
  have hqL : algebraMap K[X] (RatFunc K) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have hf0 : f ≠ 0 := hf.ne_zero
  have hf1ne : f1 ≠ 0 := by
    rintro rfl
    simp only [Polynomial.map_zero] at hf1
    exact mul_ne_zero (by simpa using hqL) hf0 hf1.symm
  have ha : f1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf1ne
  have hgm : f1.integralNormalization.Monic := monic_integralNormalization hf1ne

  let E := RatFunc (RatFunc K)
  let β' := (algebraMap (RatFunc K)[X] E).comp (beta K)
  have hβ'inj : Function.Injective β' :=
    (IsFractionRing.injective (RatFunc K)[X] E).comp (beta_injective K)
  have hfE : Irreducible (f.map (algebraMap (RatFunc K)[X] E)) :=
    (hf.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.mp hf
  have hf1E : Irreducible (f1.map β') := by
    rw [← Polynomial.map_map, hf1, Polynomial.map_mul, map_C]
    refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mpr hfE
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by simpa using hqL)
  have hgE : Irreducible (f1.integralNormalization.map β') :=
    (irreducible_map_integralNormalization_iff f1 β'
      ((map_ne_zero_iff _ hβ'inj).mpr ha)).mpr hf1E

  have hinj : Function.Injective
      ((algebraMap (RatFunc K)[X] E).comp (mapRingHom (algebraMap K (RatFunc K)))) :=
    (IsFractionRing.injective (RatFunc K)[X] E).comp
      (Polynomial.map_injective _ (algebraMap K (RatFunc K)).injective)
  let φ : RatFunc K →+* E := IsFractionRing.lift hinj
  let χ : (RatFunc K)[X] →+* E :=
    eval₂RingHom φ (algebraMap (RatFunc K)[X] E (C RatFunc.X))
  have hsq : χ.comp (mapRingHom (algebraMap K[X] (RatFunc K))) = β' := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext x
      simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
        coe_eval₂RingHom, eval₂_C, IsFractionRing.lift_algebraMap, beta_C_C]
    · simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_X, coe_eval₂RingHom, eval₂_C, IsFractionRing.lift_algebraMap, beta_C_X]
    · simp only [χ, φ, β', RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X,
        coe_eval₂RingHom, eval₂_X, beta_X]
  have hirr : Irreducible (f1.integralNormalization.map
      (mapRingHom (algebraMap K[X] (RatFunc K)))) := by
    refine Monic.irreducible_of_irreducible_map χ _ (hgm.map _) ?_
    rw [Polynomial.map_map, hsq]
    exact hgE
  have hS := HilbertRatFunc.core K h _ hgm hirr
  have hBad := finite_eval_eq_zero K ha
  refine ((hS.diff hBad).image (algebraMap K (RatFunc K)).injective.injOn).mono ?_
  rintro _ ⟨c, ⟨hc, hcbad⟩, rfl⟩
  simp only [Set.mem_setOf_eq] at hc hcbad ⊢
  let ψ := (algebraMap K[X] (RatFunc K)).comp (mapRingHom (evalRingHom c))
  have hψa : ψ f1.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hcbad
  have hgL : Irreducible (f1.integralNormalization.map ψ) := by
    rw [← Polynomial.map_map]
    exact ((hgm.map (mapRingHom (evalRingHom c))).irreducible_iff_irreducible_map_fraction_map).mp hc
  have hψ : ψ = (evalRingHom (algebraMap K (RatFunc K) c)).comp (beta K) :=
    (evalRingHom_comp_beta K c).symm
  have hf1c : Irreducible (f1.map ψ) :=
    (irreducible_map_integralNormalization_iff f1 ψ hψa).mp hgL
  rw [hψ, ← Polynomial.map_map, hf1, Polynomial.map_mul, map_C] at hf1c
  refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mp hf1c
  simpa using hqL

end KLOS

end

end


/- Adapted from Linkage/Link/LiftProofs/HilbertProofs/AlgGeneric.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

section
variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  [FaithfulSMul A B]

theorem exists_mul_eq_of_isAlgebraic [Algebra.IsAlgebraic A B] (e : FractionRing B) :
    ∃ (b : B) (d : A), d ≠ 0 ∧
      e * algebraMap A (FractionRing B) d = algebraMap B (FractionRing B) b := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) e
  obtain ⟨d, hd, z, hz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) y).exists_nonzero_dvd hy
  refine ⟨x * z, d, hd, ?_⟩
  have hy0 : algebraMap B (FractionRing B) y ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hy ((IsFractionRing.injective B (FractionRing B)) (by simpa using h))
  rw [IsScalarTower.algebraMap_apply A B (FractionRing B), hz]
  simp only [map_mul]
  field_simp

local instance instFrE : Algebra (FractionRing A) (FractionRing B) :=
  FractionRing.liftAlgebra A (FractionRing B)

theorem exists_eq_mul [Algebra.IsAlgebraic A B] (e : FractionRing B) :
    ∃ (b : B) (c : FractionRing A), e = algebraMap B (FractionRing B) b *
      algebraMap (FractionRing A) (FractionRing B) c := by
  obtain ⟨b, d, hd, h⟩ := exists_mul_eq_of_isAlgebraic (A := A) e
  have hd' : algebraMap A (FractionRing A) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd
  have hne : algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) d) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (FractionRing A) (FractionRing B)).injective).mpr hd'
  refine ⟨b, (algebraMap A (FractionRing A) d)⁻¹, ?_⟩
  rw [map_inv₀]
  rw [← IsScalarTower.algebraMap_apply] at hne ⊢
  rw [← h]; field_simp

theorem isAlgebraic_frac [Algebra.IsAlgebraic A B] :
    Algebra.IsAlgebraic (FractionRing A) (FractionRing B) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨b, c, rfl⟩ := exists_eq_mul (A := A) e
  have hb0 : IsAlgebraic A (algebraMap B (FractionRing B) b) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := A) b).algebraMap
  have hb : IsAlgebraic (FractionRing A) (algebraMap B (FractionRing B) b) :=
    (IsFractionRing.isAlgebraic_iff A (FractionRing A) (FractionRing B)).mp hb0
  exact hb.mul (isAlgebraic_algebraMap _)

theorem adjoin_frac_eq_top [Algebra.IsAlgebraic A B] (s : Set B) (hs : Algebra.adjoin A s = ⊤) :
    Algebra.adjoin (FractionRing A) (algebraMap B (FractionRing B) '' s) = ⊤ := by
  rw [eq_top_iff]
  intro e he
  clear he
  obtain ⟨b, c, rfl⟩ := exists_eq_mul (A := A) e
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
  have hb : b ∈ Algebra.adjoin A s := hs ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap a =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A (FractionRing A)]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem exists_denom_poly [Algebra.IsAlgebraic A B] {θ : B}
    (hθ : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ} = ⊤)
    (e : FractionRing B) :
    ∃ (d : A) (P : A[X]), d ≠ 0 ∧
      e * algebraMap A (FractionRing B) d = aeval (algebraMap B (FractionRing B) θ) P := by
  have he : e ∈ Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) θ} := hθ ▸ Algebra.mem_top
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, X, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) q
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hd' : algebraMap A (FractionRing A) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd0
    refine ⟨d, C a, hd0, ?_⟩
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B) d, ← map_mul,
      div_mul_cancel₀ _ hd', aeval_C, ← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨d1, P1, h1, e1⟩ := hx
    obtain ⟨d2, P2, h2, e2⟩ := hy
    refine ⟨d1 * d2, P1 * C d2 + P2 * C d1, mul_ne_zero h1 h2, ?_⟩
    simp only [map_mul, map_add, aeval_C, ← e1, ← e2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨d1, P1, h1, e1⟩ := hx
    obtain ⟨d2, P2, h2, e2⟩ := hy
    refine ⟨d1 * d2, P1 * P2, mul_ne_zero h1 h2, ?_⟩
    simp only [map_mul, ← e1, ← e2]
    ring

theorem exists_generator [IsIntegrallyClosed A] [CharZero (FractionRing A)]
    [Algebra.IsAlgebraic A B] [Algebra.FiniteType A B] :
    ∃ (θ : B) (g : A), g ≠ 0 ∧ IsIntegral A θ ∧
      ((minpoly A θ).map (algebraMap A (FractionRing A))).Separable ∧
      ∀ b : B, ∃ (n : ℕ) (P : A[X]), aeval θ P = algebraMap A B g ^ n * b := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  haveI := isAlgebraic_frac (A := A) (B := B)
  haveI : Algebra.FiniteType (FractionRing A) (FractionRing B) :=
    ⟨⟨s.image (algebraMap B (FractionRing B)), by
      rw [Finset.coe_image]; exact adjoin_frac_eq_top _ hs⟩⟩
  haveI : Module.Finite (FractionRing A) (FractionRing B) := Algebra.IsIntegral.finite
  haveI : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing A) (FractionRing B)
  obtain ⟨b0, c0, hα0⟩ := exists_eq_mul (A := A) α
  obtain ⟨y, hy, hyint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) b0).exists_integral_multiple
  have hy' : algebraMap A (FractionRing A) y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hy
  have hθE : algebraMap B (FractionRing B) (y • b0) =
      algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) y) *
        algebraMap B (FractionRing B) b0 := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      ← IsScalarTower.algebraMap_apply A B (FractionRing B)]
  have htop : IntermediateField.adjoin (FractionRing A)
      {algebraMap B (FractionRing B) (y • b0)} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff, hα0]
    refine IntermediateField.mul_mem _ ?_ (IntermediateField.algebraMap_mem _ _)
    have : algebraMap B (FractionRing B) b0 =
        algebraMap (FractionRing A) (FractionRing B) ((algebraMap A (FractionRing A) y)⁻¹) *
          algebraMap B (FractionRing B) (y • b0) := by
      rw [hθE, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy', map_one, one_mul]
    rw [this]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hθ : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) (y • b0)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), htop]
    rfl
  choose! d P hd hP using exists_denom_poly (A := A) hθ
  set θ := y • b0 with hθdef
  have hBx : ∀ x : B, algebraMap A B (d (algebraMap B (FractionRing B) x)) * x =
      aeval θ (P (algebraMap B (FractionRing B) x)) := by
    intro x
    apply IsFractionRing.injective B (FractionRing B)
    have := hP (algebraMap B (FractionRing B) x)
    rw [← aeval_algebraMap_apply, map_mul, ← this]
    rw [← IsScalarTower.algebraMap_apply]
    ring
  set g : A := ∏ x ∈ s, d (algebraMap B (FractionRing B) x) with hg
  refine ⟨θ, g, ?_, hyint, ?_, ?_⟩
  · rw [hg, Finset.prod_ne_zero_iff]; intro x _; exact hd _
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions (FractionRing A) (FractionRing B) hyint]
    exact Algebra.IsSeparable.isSeparable _ _
  · intro b
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨h, hh⟩ := Finset.dvd_prod_of_mem
        (fun x => d (algebraMap B (FractionRing B) x)) hx
      refine ⟨1, C h * P (algebraMap B (FractionRing B) x), ?_⟩
      rw [map_mul, aeval_C, ← hBx, pow_one, hg, hh, map_mul]
      ring
    | algebraMap a => exact ⟨0, C a, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, P1, h1⟩ := hx
      obtain ⟨m, P2, h2⟩ := hy
      refine ⟨n + m, P1 * C (g ^ m) + P2 * C (g ^ n), ?_⟩
      simp only [map_add, map_mul, aeval_C, map_pow, h1, h2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n, P1, h1⟩ := hx
      obtain ⟨m, P2, h2⟩ := hy
      refine ⟨n + m, P1 * P2, ?_⟩
      simp only [map_mul, h1, h2]
      ring

end
end KLOS.Link.Lift.HP
end

end


/- Adapted from Linkage/Link/LiftProofs/HilbertProofs/AlgSpec.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

section Spec
variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k[X] B]

theorem mem_prime_iff_dvd {θ : B} {F : k[X][X]} {g : k[X]} {c : k}
    (hF : Irreducible (F.map (evalRingHom c))) (hθ : aeval θ F = 0) (hgc : g.eval c ≠ 0)
    (p : Ideal B) [hp : p.IsPrime] (hpc : algebraMap k[X] B (X - C c) ∈ p)
    (b : B) (n : ℕ) (P : k[X][X]) (hP : aeval θ P = algebraMap k[X] B g ^ n * b) :
    b ∈ p ↔ F.map (evalRingHom c) ∣ P.map (evalRingHom c) := by
  classical
  let π : B →+* B ⧸ p := Ideal.Quotient.mk p
  let ι : k[X] →+* B := algebraMap k[X] B
  let κ : k →+* B ⧸ p := (π.comp ι).comp C
  let θb : B ⧸ p := π θ
  let ε : k[X] →+* B ⧸ p := eval₂RingHom κ θb
  have hcomp : π.comp ι = κ.comp (evalRingHom c) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [κ]
    · have : π (ι (X - C c)) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hpc
      rw [map_sub, map_sub, sub_eq_zero] at this
      simpa [κ] using this
  have key : ∀ Q : k[X][X], π (aeval θ Q) = ε (Q.map (evalRingHom c)) := by
    intro Q
    have h1 : aeval θ Q = eval₂ ι θ Q := rfl
    rw [h1, hom_eval₂, hcomp]
    show _ = eval₂ κ θb (Q.map (evalRingHom c))
    rw [eval₂_map]
  have hFc : ε (F.map (evalRingHom c)) = 0 := by
    rw [← key, hθ, map_zero]
  have hmax : (Ideal.span {F.map (evalRingHom c)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hF
  have hne : RingHom.ker ε ≠ ⊤ := RingHom.ker_ne_top ε
  have hle : Ideal.span {F.map (evalRingHom c)} ≤ RingHom.ker ε := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFc
  have hker := hmax.eq_of_le hne hle
  have hu : IsUnit (π (ι g)) := by
    have := RingHom.congr_fun hcomp g
    simp only [RingHom.comp_apply, coe_evalRingHom] at this
    rw [this]
    exact (Ne.isUnit hgc).map κ
  have hb : π b = 0 ↔ ε (P.map (evalRingHom c)) = 0 := by
    have h2 : π (aeval θ P) = π (ι g) ^ n * π b := by rw [hP, map_mul, map_pow]
    rw [← key, h2]
    exact ((hu.pow n).mul_right_eq_zero).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, hb, ← RingHom.mem_ker, ← hker, Ideal.mem_span_singleton]

theorem exists_unique_prime {θ : B} {F : k[X][X]} {g : k[X]} {c : k}
    (hF : Irreducible (F.map (evalRingHom c))) (hθ : aeval θ F = 0) (hgc : g.eval c ≠ 0)
    (hgen : ∀ b : B, ∃ (n : ℕ) (P : k[X][X]), aeval θ P = algebraMap k[X] B g ^ n * b)
    (hker : ∀ h : k[X][X], aeval θ h = 0 → F ∣ h) :
    ∃! p : PrimeSpectrum B, algebraMap k[X] B (X - C c) ∈ p.asIdeal := by
  classical
  have hex : ∃ p : Ideal B, p.IsPrime ∧ algebraMap k[X] B (X - C c) ∈ p := by
    by_contra hcon
    push Not at hcon
    have hspan : Ideal.span {algebraMap k[X] B (X - C c)} = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      exact hcon m hm.isPrime (hle (Ideal.mem_span_singleton_self _))
    obtain ⟨u, hu⟩ : ∃ u, algebraMap k[X] B (X - C c) * u = 1 := by
      have h1 : (1 : B) ∈ Ideal.span {algebraMap k[X] B (X - C c)} := hspan ▸ Submodule.mem_top
      rw [Ideal.mem_span_singleton'] at h1
      obtain ⟨a, ha⟩ := h1
      exact ⟨a, by rw [mul_comm]; exact ha⟩
    obtain ⟨n, P, hP⟩ := hgen u
    have h0 : aeval θ ((C (X - C c) : k[X][X]) * P - C (g ^ n)) = 0 := by
      rw [map_sub, map_mul, aeval_C, aeval_C, hP, map_pow]
      linear_combination (algebraMap k[X] B g ^ n) * hu
    obtain ⟨R, hR⟩ := hker _ h0
    have h2 := congrArg (Polynomial.map (evalRingHom c)) hR
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom,
      eval_sub, eval_X, eval_C, sub_self, map_zero, zero_mul, zero_sub, Polynomial.map_pow, eval_pow] at h2
    have h3 : F.map (evalRingHom c) ∣ C (g.eval c ^ n) := by
      exact ⟨-(map (evalRingHom c) R), by rw [mul_neg, ← h2, neg_neg]⟩
    have h4 : IsUnit (C (g.eval c ^ n) : k[X]) := Polynomial.isUnit_C.mpr (IsUnit.pow n (Ne.isUnit hgc))
    exact hF.not_isUnit (isUnit_of_dvd_unit h3 h4)
  obtain ⟨p, hp, hpc⟩ := hex
  refine ⟨⟨p, hp⟩, hpc, fun q hq => ?_⟩
  ext b
  obtain ⟨n, P, hP⟩ := hgen b
  have hq' : q.asIdeal.IsPrime := q.isPrime
  show b ∈ q.asIdeal ↔ b ∈ p
  rw [mem_prime_iff_dvd hF hθ hgc q.asIdeal hq b n P hP,
    mem_prime_iff_dvd hF hθ hgc p hpc b n P hP]

end Spec
end KLOS.Link.Lift.HP
end

end


/- Adapted from Linkage/Link/LiftProofs/HilbertProofs/AlgFibre.lean in AxiomMath/LeanEval-solutions. -/
section
noncomputable section
namespace KLOS.Link.Lift.HP
open Polynomial

theorem fibre_aux {k B : Type*} [Field k] [CharZero k] (hk : KLOS.IsHilbertian k)
    [CommRing B] [IsDomain B] [Algebra k[X] B] [FaithfulSMul k[X] B]
    [Algebra.IsAlgebraic k[X] B] [Algebra.FiniteType k[X] B] :
    {c : k | ∃! p : PrimeSpectrum B, algebraMap k[X] B (X - C c) ∈ p.asIdeal}.Infinite := by
  haveI : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (R := k) (A := FractionRing k[X])
      ((IsFractionRing.injective k[X] (FractionRing k[X])).comp C_injective)
  obtain ⟨θ, g, hg, hint, hsep, hgen⟩ := exists_generator (A := k[X]) (B := B)
  have hmon : (minpoly k[X] θ).Monic := minpoly.monic hint
  have hdeg : 0 < (minpoly k[X] θ).natDegree := minpoly.natDegree_pos hint
  have hirr : Irreducible (minpoly k[X] θ) := minpoly.irreducible hint
  have hθ : aeval θ (minpoly k[X] θ) = 0 := minpoly.aeval k[X] θ
  have hker : ∀ h : k[X][X], aeval θ h = 0 → minpoly k[X] θ ∣ h :=
    fun h => minpoly.isIntegrallyClosed_dvd hint
  have hsep' : ((minpoly k[X] θ).map (algebraMap k[X] (RatFunc k))).Separable := by
    let e : FractionRing k[X] ≃ₐ[k[X]] RatFunc k :=
      IsLocalization.algEquiv (nonZeroDivisors k[X]) _ _
    have : (minpoly k[X] θ).map (algebraMap k[X] (RatFunc k)) =
        ((minpoly k[X] θ).map (algebraMap k[X] (FractionRing k[X]))).map (e : FractionRing k[X] →+* RatFunc k) := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun a => (e.commutes a).symm
    rw [this, Polynomial.separable_map]
    exact hsep
  have hH := hk _ hirr hdeg hsep'
  have hZ : {c : k | g.IsRoot c}.Finite := Polynomial.finite_setOf_isRoot hg
  refine (hH.diff hZ).mono ?_
  intro c ⟨hc, hcg⟩
  exact exists_unique_prime hc hθ hcg hgen hker

end KLOS.Link.Lift.HP
end

end



open scoped TensorProduct
open Polynomial
open OMA.S_mo_262789
namespace OMA.Mo262789

private noncomputable def planeEquiv : PlaneCoordinates ≃ₐ[ℚ] ℚ[X][X] :=
  (MvPolynomial.finSuccEquiv ℚ 1).trans (mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)))

private lemma planeEquiv_zero : planeEquiv (MvPolynomial.X 0) = X := by
  change map _ ((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 0)) = X
  rw [MvPolynomial.finSuccEquiv_X_zero, map_X]

private lemma planeEquiv_succ (j : Fin 1) : planeEquiv (MvPolynomial.X j.succ) = C X := by
  change map _ ((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X j.succ)) = C X
  rw [MvPolynomial.finSuccEquiv_X_succ, map_C]
  congr 1
  exact MvPolynomial.eval₂_X _ _ _

private noncomputable def planeMap :
    PlaneCoordinates →+* (RatFunc ℚ)[X] :=
  (mapRingHom (algebraMap ℚ[X] (RatFunc ℚ))).comp planeEquiv.toRingEquiv.toRingHom

private noncomputable def planeDenominators : Submonoid PlaneCoordinates :=
  (Submonoid.map (C : ℚ[X] →+* ℚ[X][X]) (nonZeroDivisors ℚ[X])).comap
    planeEquiv.toRingEquiv.toRingHom

noncomputable local instance : Algebra PlaneCoordinates (RatFunc ℚ)[X] :=
  planeMap.toAlgebra

private lemma planeLocalization :
    IsLocalization planeDenominators (RatFunc ℚ)[X] := by
  letI : Algebra ℚ[X][X] (RatFunc ℚ)[X] :=
    (mapRingHom (algebraMap ℚ[X] (RatFunc ℚ))).toAlgebra
  letI : IsLocalization (Submonoid.map (C : ℚ[X] →+* ℚ[X][X]) (nonZeroDivisors ℚ[X]))
      (RatFunc ℚ)[X] := Polynomial.isLocalization _ _
  apply IsLocalization.of_ringEquiv_left
    (M₁ := Submonoid.map (C : ℚ[X] →+* ℚ[X][X]) (nonZeroDivisors ℚ[X])) planeEquiv.toRingEquiv
  · exact Submonoid.map_comap_eq_of_surjective planeEquiv.surjective _
  · intro x
    rfl

private lemma planeDenominators_le : planeDenominators ≤ nonZeroDivisors PlaneCoordinates := by
  intro x hx
  rw [mem_nonZeroDivisors_iff_ne_zero]
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ nonZeroDivisors ℚ[X], C y = planeEquiv x := hx
  intro h
  apply (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  apply C_injective
  simpa [h] using hxy

private lemma ratFunc_X_not_mem :
    RatFunc.X ∉ Set.range (algebraMap ℚ (RatFunc ℚ)) := by
  rintro ⟨a, ha⟩
  have hEq : (algebraMap ℚ[X] (RatFunc ℚ)) (C a) =
      (algebraMap ℚ[X] (RatFunc ℚ)) X := by
    calc
      _ = (algebraMap ℚ (RatFunc ℚ)) a :=
        (IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) a).symm
      _ = _ := ha.trans RatFunc.algebraMap_X.symm
  exact X_ne_C a ((RatFunc.algebraMap_injective ℚ hEq).symm)

private noncomputable def point (c : RatFunc ℚ) : Fin 2 → RatFunc ℚ :=
  Fin.cases c (fun _ => RatFunc.X)

private lemma planePoint (c : RatFunc ℚ) :
    (evalRingHom c).comp planeMap = (MvPolynomial.aeval (point c)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [planeMap, show planeEquiv (MvPolynomial.C a) = algebraMap ℚ ℚ[X][X] a from
      planeEquiv.commutes a]
  · intro i
    cases i using Fin.cases with
    | zero => simp [planeMap, planeEquiv_zero, point]
    | succ j => simp [planeMap, planeEquiv_succ, point, RatFunc.algebraMap_X]

private lemma irreducible_of_subsingleton (P : Type*) [TopologicalSpace P]
    [Nonempty P] [Subsingleton P] : IrreducibleSpace P := by
  exact ⟨inferInstance⟩

private abbrev K := RatFunc ℚ
private abbrev S := Polynomial K

private theorem conditional
    (hk : KLOS.IsHilbertian (RatFunc ℚ)) : type_of% @OMA.S_mo_262789.main := by
  intro A _ _ _ _ hA
  classical
  let B := S ⊗[PlaneCoordinates] A
  letI : IsLocalization planeDenominators S := planeLocalization
  letI : Algebra A B := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A planeDenominators) B :=
    IsLocalization.tensorRight S planeDenominators
  letI : IsLocalization (Submonoid.map (algebraMap PlaneCoordinates A) planeDenominators) B :=
    IsLocalization.tensorRight S planeDenominators
  have hDenom : Submonoid.map (algebraMap PlaneCoordinates A) planeDenominators ≤
      nonZeroDivisors A := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp (planeDenominators_le hx))
      (hA (h.trans (map_zero _).symm))
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hDenom
  letI : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr (by
    rw [IsLocalization.algebraMap_eq_map_map_submonoid planeDenominators A S B]
    exact IsLocalization.map_injective_of_injective planeDenominators S B hA)
  obtain ⟨c, p, hp, hu⟩ := (KLOS.Link.Lift.HP.fibre_aux (B := B) hk).nonempty
  refine ⟨point c, ⟨(0 : Fin 1).succ, ratFunc_X_not_mem⟩, ?_⟩
  let ev : S →+* K := evalRingHom c
  letI evAlg : Algebra S K := ev.toAlgebra
  letI pointAlg : Algebra PlaneCoordinates K := (MvPolynomial.aeval (point c)).toRingHom.toAlgebra
  letI : SMul S K := evAlg.toSMul
  letI : SMul PlaneCoordinates K := pointAlg.toSMul
  letI : IsScalarTower PlaneCoordinates S K := IsScalarTower.of_algebraMap_eq' (planePoint c).symm
  let J := RingHom.ker ev
  let I := Ideal.map (algebraMap S B) J
  have hI : I = Ideal.span {algebraMap S B (X - C c)} := by
    change Ideal.map (algebraMap S B) (RingHom.ker (evalRingHom c)) = _
    rw [ker_evalRingHom, Ideal.map_span, Set.image_singleton]
  have hle : I ≤ p.asIdeal := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hp
  letI : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h => p.isPrime.ne_top (top_le_iff.mp (h ▸ hle)))
  letI : Nonempty (PrimeSpectrum (B ⧸ I)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  letI : Subsingleton (PrimeSpectrum (B ⧸ I)) := ⟨fun q r => by
    let π := Ideal.Quotient.mk I
    have hq (t : PrimeSpectrum (B ⧸ I)) : PrimeSpectrum.comap π t = p := by
      apply hu
      change π (algebraMap S B (X - C c)) ∈ t.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.mem_span_singleton_self _)]
      exact t.asIdeal.zero_mem
    exact PrimeSpectrum.comap_injective_of_surjective π Ideal.Quotient.mk_surjective
      ((hq q).trans (hq r).symm)⟩
  let eJ : (S ⧸ J) ≃ₐ[S] K :=
    { RingHom.quotientKerEquivOfSurjective (f := ev) (fun a => ⟨C a, eval_C⟩) with
      commutes' := fun _ => rfl }
  let e : (B ⧸ I) ≃+* K ⊗[PlaneCoordinates] A :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B J).toRingEquiv.trans
      ((Algebra.TensorProduct.congr (S := S) eJ (AlgEquiv.refl : B ≃ₐ[S] B)).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange PlaneCoordinates S K K A).toRingEquiv)
  let eqSpec : PrimeSpectrum (B ⧸ I) ≃o PrimeSpectrum (K ⊗[PlaneCoordinates] A) :=
    PrimeSpectrum.comapEquiv e
  change IrreducibleSpace (PrimeSpectrum (K ⊗[PlaneCoordinates] A))
  letI : Nonempty (PrimeSpectrum (K ⊗[PlaneCoordinates] A)) :=
    Nonempty.map eqSpec inferInstance
  letI : Subsingleton (PrimeSpectrum (K ⊗[PlaneCoordinates] A)) :=
    ⟨fun q r => eqSpec.symm.injective (Subsingleton.elim _ _)⟩
  exact irreducible_of_subsingleton _

end OMA.Mo262789

theorem OMA.solution : type_of% @OMA.S_mo_262789.main := by
  exact OMA.Mo262789.conditional
    (KLOS.isHilbertian_ratFunc_of_isHilbertian ℚ KLOS.isHilbertian_rat_aux)

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ″License″ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ″Licensor″ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ″Legal Entity″ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ″control″ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ″You″ (or ″Your″) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ″Source″ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ″Object″ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ″Work″ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ″Derivative Works″ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ″Contribution″ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ″submitted″
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ″Not a Contribution.″

      ″Contributor″ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ″NOTICE″ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ″AS IS″ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ″[]″
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ″printed page″ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ″License″);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ″AS IS″ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
