import OMAStatements.S_mo_53065
import Mathlib

-- Proof of mo-53065 following the change of variables sketched in the statement docstring.

namespace OMA.Pf53065

open MvPolynomial

abbrev R := Zsqrtd 2

noncomputable def s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

lemma s2_mul : s2 * s2 = ((2 : ℤ) : ℂ) := by
  unfold s2
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

noncomputable def ι : R →+* ℂ := Zsqrtd.lift ⟨s2, s2_mul⟩

lemma ι_inj : Function.Injective ι := by
  apply Zsqrtd.lift_injective
  intro n h
  rcases le_or_gt n 1 with h1 | h1
  · rcases le_or_gt (-1) n with h2 | h2
    · interval_cases n <;> simp at h
    · nlinarith
  · nlinarith

lemma ι_sqrtd : ι Zsqrtd.sqrtd = s2 := by
  simp [ι]

instance : IsDomain R := Function.Injective.isDomain ι ι_inj

instance : Algebra.IsIntegral ℤ R := by
  constructor
  intro z
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (z.re * z.re - 2 * z.im * z.im), ?_, ?_⟩
  · monicity!
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_X_pow]
    ext <;> simp [sq] <;> ring

noncomputable def phi (r : ℂ) : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℂ))
    ![Polynomial.X, Polynomial.C s2 * Polynomial.X + Polynomial.C r]

noncomputable def P (β : R) : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![X 0 + X 1, C β * (X 0 - X 1)]

lemma s2_ne : s2 ≠ 0 := by
  intro h; have := s2_mul; rw [h] at this; simp at this

lemma phi_eq (r : ℂ) (ψ : MvPolynomial (Fin 1) R →+* ℂ) (c : ℂ)
    (hψ1 : ψ (X 0) = -c) (hψ2 : ψ (C Zsqrtd.sqrtd) = s2) (hc : s2 * (c + c) = r) :
    phi r = (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)).comp
      ((Polynomial.mapRingHom ψ).comp
        ((finSuccEquiv R 1).toRingEquiv.toRingHom.comp (P Zsqrtd.sqrtd))) := by
  apply MvPolynomial.ringHom_ext
  · intro n
    simp [phi, P]
  · have h1 : (finSuccEquiv R 1) (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    have hC : (finSuccEquiv R 1) (C Zsqrtd.sqrtd) = Polynomial.C (C Zsqrtd.sqrtd) := by
      simp [finSuccEquiv_apply]
    intro i
    fin_cases i
    · simp [phi, P, finSuccEquiv_X_zero, h1, hψ1]
    · simp [phi, P, finSuccEquiv_X_zero, h1, hψ1, hC, hψ2]
      rw [← hc, map_mul, map_add]
      ring

lemma transc_R (r : ℂ) (hr : Transcendental ℚ r) :
    letI : Algebra R ℂ := ι.toAlgebra
    Transcendental R (-(r / (s2 + s2))) := by
  let _ : Algebra R ℂ := ι.toAlgebra
  have hZ : Transcendental ℤ r := hr.restrictScalars (algebraMap ℤ ℚ).injective_int
  have hR : Transcendental R r := hZ.extendScalars_of_isIntegral R
  intro h
  apply hR
  have := h.smul (-(Zsqrtd.sqrtd + Zsqrtd.sqrtd : R))
  convert this using 1
  rw [Algebra.smul_def]
  change r = ι (-(Zsqrtd.sqrtd + Zsqrtd.sqrtd)) * -(r / (s2 + s2))
  rw [map_neg, map_add, ι_sqrtd]
  have : s2 + s2 ≠ 0 := by
    have := s2_ne; intro h; apply this; linear_combination h / 2
  have := s2_ne
  field_simp

lemma deg_le (r : ℂ) (hr : Transcendental ℚ r) (h : MvPolynomial (Fin 2) ℤ) :
    degreeOf 0 (P Zsqrtd.sqrtd h) ≤ (phi r h).natDegree := by
  let _ : Algebra R ℂ := ι.toAlgebra
  set c : ℂ := r / (s2 + s2) with hcdef
  let ψ : MvPolynomial (Fin 1) R →+* ℂ := (aeval (fun _ : Fin 1 => -c)).toRingHom
  have hψinj : Function.Injective ψ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => -c)).mpr (transc_R r hr)
  have hψ1 : ψ (X 0) = -c := by simp [ψ]
  have hψ2 : ψ (C Zsqrtd.sqrtd) = s2 := by
    show aeval _ (C _) = _
    rw [aeval_C]
    exact ι_sqrtd
  have hc : s2 * (c + c) = r := by
    have : s2 + s2 ≠ 0 := by
      have := s2_ne; intro h; apply this; linear_combination h / 2
    have := s2_ne
    rw [hcdef]; field_simp
  rw [phi_eq r ψ c hψ1 hψ2 hc]
  simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.coe_mapRingHom]
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
    Polynomial.natDegree_map_eq_of_injective hψinj]
  rw [← natDegree_finSuccEquiv]
  rfl

lemma swap_eq (h : MvPolynomial (Fin 2) ℤ) :
    rename (Equiv.swap (0 : Fin 2) 1) (P Zsqrtd.sqrtd h) = P (-Zsqrtd.sqrtd) h := by
  have : (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom.comp (P Zsqrtd.sqrtd) = P (-Zsqrtd.sqrtd) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [P]
    · intro i
      fin_cases i
      · simp [P, add_comm]
      · simp [P]; ring
  exact congrArg (fun f => f h) this

lemma star_eq (h : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map (starRingEnd R) (P Zsqrtd.sqrtd h) = P (-Zsqrtd.sqrtd) h := by
  have hs : (starRingEnd R) Zsqrtd.sqrtd = -Zsqrtd.sqrtd := by
    ext <;> simp [starRingEnd_apply]
  have : (MvPolynomial.map (starRingEnd R)).comp (P Zsqrtd.sqrtd) = P (-Zsqrtd.sqrtd) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [P]
    · intro i
      fin_cases i
      · simp [P]
      · simp [P, hs]
  exact congrArg (fun f => f h) this

lemma deg_symm (h : MvPolynomial (Fin 2) ℤ) :
    degreeOf 1 (P Zsqrtd.sqrtd h) = degreeOf 0 (P Zsqrtd.sqrtd h) := by
  have e1 : degreeOf 1 (P Zsqrtd.sqrtd h) = degreeOf 0 (P (-Zsqrtd.sqrtd) h) := by
    rw [← swap_eq]
    have := degreeOf_rename_of_injective (p := P Zsqrtd.sqrtd h)
      (Equiv.swap (0 : Fin 2) 1).injective 1
    simpa using this.symm
  have e2 : degreeOf 0 (P (-Zsqrtd.sqrtd) h) = degreeOf 0 (P Zsqrtd.sqrtd h) := by
    rw [← star_eq]
    have hinj : Function.Injective (starRingEnd R) := by
      intro a b hab; simpa [starRingEnd_apply] using congrArg star hab
    classical
    simp only [degreeOf, degrees_map_of_injective _ hinj]
  rw [e1, e2]

lemma td_eval_le {S : Type*} [CommRing S] (p : MvPolynomial (Fin 2) S)
    (g : Fin 2 → MvPolynomial (Fin 2) S) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂ C g p).totalDegree ≤ p.totalDegree := by
  rw [eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hd' := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp)] at hd'
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hd'
  refine (totalDegree_pow _ _).trans ?_
  have := hg i
  nlinarith

lemma td_le_deg {S : Type*} [CommRing S] (p : MvPolynomial (Fin 2) S) :
    p.totalDegree ≤ degreeOf 0 p + degreeOf 1 p := by
  unfold totalDegree
  refine Finset.sup_le fun s hs => ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  exact add_le_add (monomial_le_degreeOf 0 hs) (monomial_le_degreeOf 1 hs)

noncomputable def Sc : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) R :=
  eval₂Hom (Int.castRingHom _) (fun i => C (Zsqrtd.sqrtd + Zsqrtd.sqrtd) * X i)

noncomputable def Lg : Fin 2 → MvPolynomial (Fin 2) R :=
  ![C Zsqrtd.sqrtd * X 0 + X 1, C Zsqrtd.sqrtd * X 0 - X 1]

lemma L_comp (h : MvPolynomial (Fin 2) ℤ) : eval₂ C Lg (P Zsqrtd.sqrtd h) = Sc h := by
  have : (eval₂Hom C Lg).comp (P Zsqrtd.sqrtd) = Sc := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [P, Sc]
    · intro i
      fin_cases i
      · simp [P, Sc, Lg]; ring
      · simp [P, Sc, Lg]; ring
  exact congrArg (fun f => f h) this

lemma Lg_deg (i : Fin 2) : (Lg i).totalDegree ≤ 1 := by
  fin_cases i
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_) <;> simp

lemma Sc_monomial (d : Fin 2 →₀ ℕ) (a : ℤ) :
    Sc (monomial d a) = monomial d ((a : R) * (Zsqrtd.sqrtd + Zsqrtd.sqrtd) ^ (d 0 + d 1)) := by
  rw [Sc, eval₂Hom_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [mul_pow, map_mul, map_pow, pow_add, eq_intCast, map_intCast]
  ring

lemma Sc_coeff (h : MvPolynomial (Fin 2) ℤ) (s : Fin 2 →₀ ℕ) (hs : s ∈ h.support) :
    coeff s (Sc h) ≠ 0 := by
  have e : Sc h = ∑ d ∈ h.support,
      monomial d (((h.coeff d : ℤ) : R) * (Zsqrtd.sqrtd + Zsqrtd.sqrtd) ^ (d 0 + d 1)) := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => Sc_monomial d _
  rw [e, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' h.support s, if_pos hs]
  have hc : (Zsqrtd.sqrtd + Zsqrtd.sqrtd : R) ≠ 0 := by
    intro h0; have := congrArg Zsqrtd.im h0; simp at this
  exact mul_ne_zero (Int.cast_ne_zero.mpr (mem_support_iff.mp hs)) (pow_ne_zero _ hc)

lemma key (r : ℂ) (hr : Transcendental ℚ r) (k : ℕ) (h : MvPolynomial (Fin 2) ℤ)
    (hk : (phi r h).natDegree ≤ k) : h.totalDegree ≤ 2 * k := by
  unfold totalDegree
  refine Finset.sup_le fun s hs => ?_
  have hs' : s ∈ (Sc h).support := mem_support_iff.mpr (Sc_coeff h s hs)
  have h1 := le_totalDegree hs'
  have h2 : (Sc h).totalDegree ≤ (P Zsqrtd.sqrtd h).totalDegree := by
    rw [← L_comp]; exact td_eval_le _ _ Lg_deg
  have h3 := td_le_deg (P Zsqrtd.sqrtd h)
  have h4 := deg_symm h
  have h5 := deg_le r hr h
  have h6 : (s.sum fun _ e => e) = (s.sum fun _ e => e) := rfl
  omega

end OMA.Pf53065

open OMA.Pf53065 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_53065.main := by
  intro r hr k
  have hT : (restrictTotalDegree (Fin 2) ℤ (2 * k)).FG := Module.Finite.iff_fg.mp inferInstance
  have hle : (OMA.S_mo_53065.M_k r k).toIntSubmodule ≤ restrictTotalDegree (Fin 2) ℤ (2 * k) := by
    intro h hh
    rw [mem_restrictTotalDegree]
    exact key r hr k h hh
  have := (Submodule.fg_iff_addSubgroup_fg _).mp (Submodule.FG.of_le hT hle)
  simpa using this

