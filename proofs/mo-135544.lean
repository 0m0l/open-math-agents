import OMAStatements.S_mo_135544

open AlgebraicGeometry CategoryTheory Polynomial MvPolynomial

namespace OMA.P_mo_135544

private lemma fact_add_two_strictMono : StrictMono fun n : ℕ => (n + 2).factorial := by
  intro a b hab
  exact Nat.factorial_lt (by omega : 0 < a + 2) |>.mpr (by omega)

open Classical in
private noncomputable def gapSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => if ∃ n : ℕ, k = (n + 2).factorial then 1 else 0

private lemma gapSeries_coeff (k : ℕ) :
    letI := Classical.propDecidable
    PowerSeries.coeff k gapSeries = if ∃ n : ℕ, k = (n + 2).factorial then 1 else 0 := by
  classical
  simp only [gapSeries, PowerSeries.coeff_mk]

private lemma taylor_pow {R : Type*} [CommRing R] (a b : R) (j : ℕ) :
    ∃ h : R, (a + b) ^ j = a ^ j + (j : R) * a ^ (j - 1) * b + b ^ 2 * h := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨h, hh⟩ := ih
    cases j with
    | zero => exact ⟨0, by simp⟩
    | succ j =>
      refine ⟨(j + 1 : R) * a ^ j + (a + b) * h, ?_⟩
      rw [pow_succ', hh]; push_cast; ring

private lemma taylor_eval₂ {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S)
    (P : Polynomial R) (a b : S) :
    ∃ H : S, P.eval₂ ι (a + b) = P.eval₂ ι a + P.derivative.eval₂ ι a * b + b ^ 2 * H := by
  rw [P.eval₂_eq_sum_range, P.eval₂_eq_sum_range]
  choose hs hhs using fun j => taylor_pow a b j
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), ι (P.coeff j) * hs j, ?_⟩
  have hsum : ∑ j ∈ Finset.range (P.natDegree + 1), ι (P.coeff j) * (a + b) ^ j =
      ∑ j ∈ Finset.range (P.natDegree + 1), ι (P.coeff j) * a ^ j +
      (∑ j ∈ Finset.range (P.natDegree + 1), ι (P.coeff j) * ((j : S) * a ^ (j - 1))) * b +
      b ^ 2 * ∑ j ∈ Finset.range (P.natDegree + 1), ι (P.coeff j) * hs j := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hhs j]; ring
  rw [hsum]; congr 1; congr 1; congr 1
  by_cases h0 : P.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0; rw [← hc]; simp
  · rw [Polynomial.eval₂_eq_sum_range' ι (Polynomial.natDegree_derivative_lt h0) a]
    rw [show P.natDegree + 1 = 1 + P.natDegree by omega, Finset.sum_range_add]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 1 j, Nat.add_sub_cancel, Polynomial.coeff_derivative, map_mul,
      map_add, map_natCast, map_one]
    push_cast; ring

private lemma gapSeries_transcendental (P : Polynomial (Polynomial ℚ)) (hP : P ≠ 0) :
    P.eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) gapSeries ≠ 0 := by
  let ι : Polynomial ℚ →+* PowerSeries ℚ := algebraMap (Polynomial ℚ) (PowerSeries ℚ)
  suffices H : ∀ d : ℕ, ∀ P : Polynomial (Polynomial ℚ), P.natDegree ≤ d → P ≠ 0 →
      P.eval₂ ι gapSeries ≠ 0 from H P.natDegree P le_rfl hP
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hPd hP0 hev
    by_cases h0 : P.natDegree = 0
    · obtain ⟨A, hA⟩ := Polynomial.natDegree_eq_zero.mp h0; rw [← hA] at hP0 hev
      have hA0 : A ≠ 0 := fun hz => hP0 (by simp [hz])
      simp only [Polynomial.eval₂_C, ι] at hev
      exact hA0 (Polynomial.coe_injective ℚ hev)
    have hP_pos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
    have hderiv_ne : P.derivative ≠ 0 := by
      intro hd0
      have hcoeff : (P.derivative).coeff (P.natDegree - 1) =
          (P.natDegree : Polynomial ℚ) * P.coeff P.natDegree := by
        rw [Polynomial.coeff_derivative, show P.natDegree - 1 + 1 = P.natDegree by omega,
          Nat.cast_pred hP_pos, sub_add_cancel, mul_comm]
      rw [hd0, Polynomial.coeff_zero] at hcoeff
      have hc0 : (P.natDegree : Polynomial ℚ) ≠ 0 := by simpa [Nat.cast_eq_zero] using h0
      exact (Polynomial.leadingCoeff_ne_zero.mpr hP0) ((mul_eq_zero.mp hcoeff.symm).resolve_left hc0)
    have hQ_ne : P.derivative.eval₂ ι gapSeries ≠ 0 :=
      ih _ ((Polynomial.natDegree_derivative_lt h0).trans_le hPd) P.derivative le_rfl hderiv_ne
    have hv_ex : ∃ k : ℕ, PowerSeries.coeff k (P.derivative.eval₂ ι gapSeries) ≠ 0 := by
      by_contra! hall; exact hQ_ne (PowerSeries.ext fun k => by simp [hall k])
    classical
    let v₀ : ℕ := Nat.find hv_ex
    have hv₀ : PowerSeries.coeff v₀ (P.derivative.eval₂ ι gapSeries) ≠ 0 := Nat.find_spec hv_ex
    have hv₀_min : ∀ a < v₀, PowerSeries.coeff a (P.derivative.eval₂ ι gapSeries) = 0 := by
      intro a ha; by_contra hne; exact (Nat.find_min hv_ex ha) hne
    let D : ℕ := ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natDegree
    let N : ℕ := max (v₀ + 1) (D + P.natDegree + 1)
    let M : ℕ := (N + 2).factorial
    let S_N : Polynomial ℚ := ∑ n ∈ Finset.range N, Polynomial.X ^ (n + 2).factorial
    let R_N : PowerSeries ℚ := gapSeries - ι S_N
    have hgap_eq : gapSeries = ι S_N + R_N := by simp [R_N]
    have hSN_coeff : ∀ k : ℕ, PowerSeries.coeff k (ι S_N) =
        ∑ n ∈ Finset.range N, if k = (n + 2).factorial then 1 else 0 := fun k => by
      simp only [S_N, map_sum, map_pow]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hX : ι Polynomial.X = PowerSeries.X := Polynomial.coe_X
      rw [hX, PowerSeries.coeff_X_pow]
    have hRN_low : ∀ k < M, PowerSeries.coeff k R_N = 0 := fun k hk => by
      simp only [R_N, map_sub, gapSeries_coeff, hSN_coeff]
      split_ifs with hex
      · obtain ⟨n, rfl⟩ := hex
        have hlt : n < N := by
          by_contra! hge; have : M ≤ (n + 2).factorial := Nat.factorial_le (by omega); omega
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hm; rw [if_neg]; exact (fact_add_two_strictMono.injective.ne hm).symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · rw [sub_eq_zero]; symm; refine Finset.sum_eq_zero fun n _ => ?_
        rw [if_neg]; intro hne; exact hex ⟨n, hne⟩
    have hRN_M : PowerSeries.coeff M R_N = 1 := by
      simp only [R_N, map_sub, gapSeries_coeff, hSN_coeff, if_pos (⟨N, rfl⟩ : ∃ n, M = (n + 2).factorial)]
      rw [Finset.sum_eq_zero]
      · simp
      · intro n hn; rw [Finset.mem_range] at hn
        rw [if_neg]; exact (fact_add_two_strictMono.lt_iff_lt.mpr hn).ne'
    have hRN_mul_zero : ∀ (f : PowerSeries ℚ) (k : ℕ), k < M →
        PowerSeries.coeff k (R_N * f) = 0 := fun f k hk => by
      rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      simp [hRN_low ab.1 (by omega)]
    have hRN_sq_zero : ∀ (f : PowerSeries ℚ), PowerSeries.coeff (v₀ + M) (R_N ^ 2 * f) = 0 := by
      intro f; have hM_gt : v₀ < M := by have := Nat.self_le_factorial (N + 2); omega
      rw [pow_two, mul_assoc, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = v₀ + M := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < M
      · simp [hRN_low ab.1 h1]
      · simp [hRN_mul_zero f ab.2 (by omega)]
    have hP_SN_deg : (P.eval₂ (RingHom.id (Polynomial ℚ)) S_N).natDegree ≤
        D + P.natDegree * (N + 1).factorial := by
      rw [Polynomial.eval₂_eq_sum_range]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hSN_deg : S_N.natDegree ≤ (N + 1).factorial := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
        rw [Finset.mem_range] at hn; exact (Polynomial.natDegree_X_pow_le _).trans (Nat.factorial_le (by omega))
      have hD_j : (P.coeff j).natDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hj
      exact (Polynomial.natDegree_mul_le).trans (add_le_add hD_j
        ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul hj_le hSN_deg)))
    have hP_SN_zero : PowerSeries.coeff (v₀ + M) (P.eval₂ ι (ι S_N)) = 0 := by
      have heq : P.eval₂ ι (ι S_N) = ι (P.eval₂ (RingHom.id (Polynomial ℚ)) S_N) :=
        (Polynomial.hom_eval₂ P (RingHom.id (Polynomial ℚ)) ι S_N).symm
      rw [heq]; change PowerSeries.coeff (v₀ + M) ((P.eval₂ (RingHom.id _) S_N : Polynomial ℚ) : PowerSeries ℚ) = 0
      rw [Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt; refine hP_SN_deg.trans_lt ?_
      have hM_eq : M = (N + 2) * (N + 1).factorial := Nat.factorial_succ (N + 1)
      have hfac_pos : 1 ≤ (N + 1).factorial := Nat.factorial_pos _
      have hN1 : D + P.natDegree + 1 ≤ N := le_max_right _ _
      have hD_le : D ≤ D * (N + 1).factorial := Nat.le_mul_of_pos_right D hfac_pos
      nlinarith
    have hderiv_agree : ∀ a ≤ v₀, PowerSeries.coeff a (P.derivative.eval₂ ι (ι S_N)) =
        PowerSeries.coeff a (P.derivative.eval₂ ι gapSeries) := fun a ha => by
      obtain ⟨H₁, hH₁⟩ := taylor_eval₂ ι P.derivative (ι S_N) R_N
      rw [← hgap_eq] at hH₁
      have ha_lt : a < M := by have := Nat.self_le_factorial (N + 2); omega
      have := congrArg (PowerSeries.coeff a) hH₁
      rw [map_add, map_add, mul_comm _ R_N,
        hRN_mul_zero _ a ha_lt, pow_two, mul_assoc, hRN_mul_zero _ a ha_lt,
        add_zero, add_zero] at this
      exact this.symm
    have hterm_M : PowerSeries.coeff (v₀ + M) (P.derivative.eval₂ ι (ι S_N) * R_N) =
        PowerSeries.coeff v₀ (P.derivative.eval₂ ι gapSeries) := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (v₀, M)]
      · rw [hRN_M, mul_one, hderiv_agree v₀ le_rfl]
      · rintro ⟨a, b⟩ hab hne
        have hsum : a + b = v₀ + M := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        by_cases hb : b < M
        · simp [hRN_low b hb]
        · have ha : a < v₀ := by
            by_cases hbe : b = M
            · subst hbe
              have hane : a ≠ v₀ := fun h => hne (by simp [h])
              omega
            · omega
          rw [hderiv_agree a ha.le, hv₀_min a ha, zero_mul]
      · intro hnot
        exact absurd (by simp) hnot
    obtain ⟨H, hH⟩ := taylor_eval₂ ι P (ι S_N) R_N
    rw [← hgap_eq, hev] at hH
    have h0' := congrArg (PowerSeries.coeff (v₀ + M)) hH.symm
    rw [map_add, map_add, hP_SN_zero, zero_add, hterm_M, hRN_sq_zero,
      add_zero, map_zero] at h0'
    exact hv₀ h0'

private abbrev R2 : Type := MvPolynomial (Fin 2) ℚ
private noncomputable abbrev R2Cat : CommRingCat.{0} := CommRingCat.of R2

end OMA.P_mo_135544

open OMA.P_mo_135544 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135544.main) := by
  intro hmain
  let X_sch : Scheme.{0} := Spec R2Cat
  let f_sch : X_sch ⟶ Spec (CommRingCat.of ℚ) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℚ →+* R2))
  have hf_ft : LocallyOfFiniteType f_sch := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change RingHom.FiniteType (algebraMap ℚ R2)
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let m : Ideal R2 := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
  have hm_ker : RingHom.ker (MvPolynomial.eval ![0, 0] : R2 →+* ℚ) = m := by
    ext g; rw [RingHom.mem_ker]; constructor
    · intro hg
      have hmem : ∀ q : R2, q - MvPolynomial.C (q.eval ![0, 0]) ∈ m := fun q => by
        induction q using MvPolynomial.induction_on with
        | C a => simp [m]
        | add p q hp hq =>
          convert Ideal.add_mem m hp hq using 1
          simp only [map_add]; ring
        | mul_X p i _ =>
          have hi0 : (![0, 0] : Fin 2 → ℚ) i = 0 := by fin_cases i <;> rfl
          simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, hi0, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left m p (Ideal.subset_span (by fin_cases i <;> simp))
      simpa [hg] using hmem g
    · intro hm_mem; rw [Ideal.mem_span_pair] at hm_mem
      obtain ⟨a, b, hab⟩ := hm_mem; rw [← hab]
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  have hm_max : m.IsMaximal := by
    rw [← hm_ker]
    exact RingHom.ker_isMaximal_of_surjective _ fun q => ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩
  let x : X_sch := ⟨m, hm_max.isPrime⟩
  let φ : R2 →+* PowerSeries ℚ :=
    MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries ℚ)) ![PowerSeries.X, gapSeries]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro g hg
    let g' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g
    let P : Polynomial (Polynomial ℚ) :=
      (MvPolynomial.finSuccEquiv ℚ 1 g').map (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X])
    have hev : P.eval₂ (algebraMap (Polynomial ℚ) (PowerSeries ℚ)) gapSeries = φ g := by
      have hcomp : ∀ h : R2, (MvPolynomial.finSuccEquiv ℚ 1 h).eval₂
          ((algebraMap (Polynomial ℚ) (PowerSeries ℚ)).comp
            (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X])) gapSeries =
          MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries ℚ)) ![gapSeries, PowerSeries.X] h := by
        intro h; induction h using MvPolynomial.induction_on with
        | C a =>
          have hC : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.C a) =
              Polynomial.C (MvPolynomial.C a) := by
            simpa [Polynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℚ 1).commutes a
          rw [hC, Polynomial.eval₂_C]
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
          exact Polynomial.coe_C a
        | add p q hp hq => rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
          fin_cases i
          · simp [MvPolynomial.finSuccEquiv_X_zero]
          · change _ * Polynomial.eval₂ _ _
              (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0))) =
              _ * MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries ℚ)) ![gapSeries, PowerSeries.X]
                (MvPolynomial.X 1)
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C, RingHom.comp_apply,
              MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, MvPolynomial.eval₂Hom_X',
              Matrix.cons_val_one]
            exact congrArg (_ * ·) Polynomial.coe_X
      have hswap : ∀ h : R2,
          MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries ℚ)) ![gapSeries, PowerSeries.X]
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) h) = φ h := by
        intro h; induction h using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp]
          fin_cases i <;> simp [φ]
      change (Polynomial.map (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X])
        (MvPolynomial.finSuccEquiv ℚ 1 g')).eval₂ _ _ = _
      rw [Polynomial.eval₂_map, hcomp g', hswap g]
    have hP0 : P = 0 := by
      by_contra hne; exact gapSeries_transcendental P hne (hev.trans hg)
    have hfin_inj : Function.Injective
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X] : MvPolynomial (Fin 1) ℚ →+* Polynomial ℚ) := by
      refine Function.HasLeftInverse.injective ⟨Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0), fun q => ?_⟩
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        rw [show i = 0 from Subsingleton.elim i 0]
        simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hg'0 : g' = 0 := (MvPolynomial.finSuccEquiv ℚ 1).injective
      (Polynomial.map_injective _ hfin_inj (by simpa [P] using hP0))
    exact (MvPolynomial.rename_injective _ (Equiv.swap 0 1).injective) (by simpa [g'] using hg'0)
  let φL : R2 →+* LaurentSeries ℚ := (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)).comp φ
  have hφL_inj : Function.Injective φL := by
    have hinj : Function.Injective (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)) :=
      fun a b h => PowerSeries.ext fun n => by
        have := congrArg (fun x : LaurentSeries ℚ => x.coeff n) h
        simpa [LaurentSeries.coeff_coe_powerSeries] using this
    exact hinj.comp hφ_inj
  have : IsDomain R2Cat := inferInstanceAs (IsDomain R2)
  let _ : Algebra R2Cat X_sch.functionField :=
    StructureSheaf.stalkAlgebra R2Cat (genericPoint (Spec R2Cat))
  have : IsFractionRing R2Cat X_sch.functionField :=
    functionField_isFractionRing_of_affine R2Cat
  let Φ : X_sch.functionField →+* LaurentSeries ℚ := IsFractionRing.lift (A := R2Cat) hφL_inj
  let v : Valuation X_sch.functionField (WithZero (Multiplicative ℤ)) :=
    (Valued.v : Valuation (LaurentSeries ℚ) (WithZero (Multiplicative ℤ))).comap Φ
  have hv_X0 : v (algebraMap R2Cat X_sch.functionField (MvPolynomial.X 0)) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (Φ (algebraMap R2Cat X_sch.functionField (MvPolynomial.X 0))) = _
    rw [IsFractionRing.lift_algebraMap]
    have h1 : φL (MvPolynomial.X 0) = HahnSeries.single 1 1 := by
      simp only [φL, RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
      exact PowerSeries.coe_X
    rw [h1]
    simpa using LaurentSeries.valuation_single_zpow (K := ℚ) 1
  have hv_nontriv : v.IsNontrivial :=
    ⟨⟨algebraMap R2Cat X_sch.functionField (MvPolynomial.X 0),
      by rw [hv_X0]; simp,
      by rw [hv_X0]; decide⟩⟩
  have hv_rank1 : v.IsRankOneDiscrete := by
    refine ⟨Units.mk0 (WithZero.exp (-1 : ℤ)) (by simp), ?_, by decide⟩
    ext u; constructor
    · intro hu; obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hmem : Units.mk0 (WithZero.exp (-1 : ℤ)) (by simp) ∈
          MonoidWithZeroHom.valueGroup (.ofClass v) := by
        rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm]
        exact ⟨1, by change v 1 ≠ 0; simp,
          algebraMap R2Cat X_sch.functionField (MvPolynomial.X 0),
          by change v 1 * WithZero.exp (-1 : ℤ) = v _; rw [map_one, one_mul, hv_X0]⟩
      rw [← hk]; exact Subgroup.zpow_mem _ hmem k
    · intro _; refine Subgroup.mem_zpowers_iff.mpr ⟨-WithZero.log (u : WithZero (Multiplicative ℤ)), ?_⟩
      apply Units.ext; rw [Units.val_zpow_eq_zpow_val]
      simp [WithZero.exp_neg, WithZero.exp_log u.ne_zero]
  let hv_rank1' := hv_rank1
  have hv_dvr : IsDiscreteValuationRing v.valuationSubring := inferInstance
  have hgap0 : PowerSeries.coeff 0 gapSeries = 0 := by
    rw [gapSeries_coeff]
    split_ifs with hex
    · obtain ⟨n, hn⟩ := hex
      exact absurd hn.symm (Nat.factorial_pos _).ne'
    · rfl
  have hφ_const : ∀ r : R2, PowerSeries.coeff 0 (φ r) = r.eval ![0, 0] := fun r => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    induction r using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X, hp]
      fin_cases i
      · simp [φ, Matrix.cons_val_zero]
      · simp [φ, Matrix.cons_val_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgap0]
  have hval_le_one : ∀ r : R2, Valued.v (φL r) ≤ 1 := fun r =>
    (LaurentSeries.val_le_one_iff_eq_coe ℚ (φL r)).mpr ⟨φ r, rfl⟩
  have hval_eq_one_iff : ∀ r : R2, Valued.v (φL r) = 1 ↔ r ∉ m := fun r => by
    rw [← hm_ker, RingHom.mem_ker, ← hφ_const r]
    have hle := hval_le_one r
    have hlt : Valued.v (φL r) < 1 ↔ PowerSeries.coeff 0 (φ r) = 0 := by
      have h1 : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by decide
      have hle_exp : Valued.v (φL r) < 1 ↔ Valued.v (φL r) ≤ WithZero.exp (-1 : ℤ) := by
        constructor
        · intro hlt'
          rcases eq_or_ne (Valued.v (φL r)) 0 with hz | hnz
          · simp [hz]
          · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hnz
            have hlt_k : k < 1 := by simpa [← hk] using hlt'
            have hk_le : k ≤ Multiplicative.ofAdd (-1 : ℤ) := Int.lt_add_one_iff.mp hlt_k
            rw [← hk]; exact WithZero.coe_le_coe.mpr hk_le
        · intro hle'; exact lt_of_le_of_lt hle' h1
      rw [hle_exp, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      constructor
      · intro h
        rw [← LaurentSeries.coeff_coe_powerSeries (φ r) 0]
        exact h (0 : ℕ) (by decide)
      · intro h i hi
        cases i with
        | ofNat n =>
          rcases n with _ | n
          · change ((φ r : PowerSeries ℚ) : LaurentSeries ℚ).coeff (0 : ℕ) = 0
            rw [LaurentSeries.coeff_coe_powerSeries]; exact h
          · exfalso; change ((n + 1 : ℕ) : ℤ) < -(-1 : ℤ) at hi; omega
        | negSucc n => exact HahnSeries.embDomain_of_notMem_range (by simp)
    constructor
    · intro heq h0; exact (lt_self_iff_false (1 : WithZero (Multiplicative ℤ))).mp (heq ▸ hlt.mpr h0)
    · intro hne; exact lt_or_eq_of_le hle |>.resolve_left (fun h => hne (hlt.mp h))
  let A := X_sch.presheaf.stalk x
  let _ : Algebra R2Cat A := StructureSheaf.stalkAlgebra R2Cat x
  have : IsLocalization.AtPrime A x.asIdeal := StructureSheaf.IsLocalization.to_stalk R2Cat x
  have htower : ∀ r : R2Cat, algebraMap A X_sch.functionField (algebraMap R2Cat A r) =
      algebraMap R2Cat X_sch.functionField r := fun r =>
    congrArg (fun f : R2Cat ⟶ (Spec R2Cat).functionField => f r)
      (StructureSheaf.toStalk_stalkSpecializes (R := R2)
        ((genericPoint_spec (Spec R2Cat)).specializes trivial))
  have ha_le : ∀ a : A, v (algebraMap A X_sch.functionField a) ≤ 1 := by
    intro a; obtain ⟨⟨r, s⟩, ha⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl a
    rw [← ha]
    have hmap : algebraMap A X_sch.functionField (IsLocalization.mk' A r s) =
        algebraMap R2Cat X_sch.functionField r / algebraMap R2Cat X_sch.functionField s.1 := by
      have hs0 : algebraMap R2Cat X_sch.functionField s.1 ≠ 0 := fun hz =>
        s.2 ((IsFractionRing.injective R2Cat X_sch.functionField (hz.trans (map_zero _).symm)) ▸ x.asIdeal.zero_mem)
      exact eq_div_of_mul_eq hs0 (by
        rw [← htower s.1, ← map_mul, IsLocalization.mk'_spec A r s, htower r])
    rw [hmap, Valuation.map_div]
    change Valued.v (Φ (algebraMap R2Cat X_sch.functionField r)) /
        Valued.v (Φ (algebraMap R2Cat X_sch.functionField s.1)) ≤ 1
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, (hval_eq_one_iff s.1).mpr s.2, div_one]
    exact hval_le_one r
  let i : A →+* v.valuationSubring :=
    { toFun := fun a => ⟨algebraMap A X_sch.functionField a, ha_le a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hi_loc : IsLocalHom i := by
    constructor; intro a hua
    obtain ⟨⟨r, s⟩, ha⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl a
    have hv1 : v (algebraMap A X_sch.functionField a) = 1 :=
      le_antisymm (ha_le a) (le_of_not_gt fun hlt =>
        ((IsLocalRing.mem_maximalIdeal (i a)).mpr
          ((Valuation.mem_maximalIdeal_iff (v := v) (a := i a)).mpr hlt)) hua)
    rw [← ha] at hv1 ⊢
    have hmap : algebraMap A X_sch.functionField (IsLocalization.mk' A r s) =
        algebraMap R2Cat X_sch.functionField r / algebraMap R2Cat X_sch.functionField s.1 := by
      have hs0 : algebraMap R2Cat X_sch.functionField s.1 ≠ 0 := fun hz =>
        s.2 ((IsFractionRing.injective R2Cat X_sch.functionField (hz.trans (map_zero _).symm)) ▸ x.asIdeal.zero_mem)
      exact eq_div_of_mul_eq hs0 (by
        rw [← htower s.1, ← map_mul, IsLocalization.mk'_spec A r s, htower r])
    rw [hmap, Valuation.map_div] at hv1
    change Valued.v (Φ _) / Valued.v (Φ _) = 1 at hv1
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, (hval_eq_one_iff s.1).mpr s.2,
      div_one] at hv1
    exact (IsLocalization.AtPrime.isUnit_mk'_iff A x.asIdeal r s).mpr ((hval_eq_one_iff r).mp hv1)
  have hi_loc' := hi_loc
  let _ := (IsLocalRing.ResidueField.map i).toAlgebra
  have hres_surj : Function.Surjective (IsLocalRing.ResidueField.map i) := by
    intro z; obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe ℚ (Φ y.1)).mp y.2
    let c : ℚ := PowerSeries.constantCoeff F
    let a : A := algebraMap R2Cat A (MvPolynomial.C c)
    refine ⟨IsLocalRing.residue A a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change Valued.v (Φ (y.1 - algebraMap A X_sch.functionField a)) < 1
    have ha_eq : Φ (algebraMap A X_sch.functionField a) = ((PowerSeries.C c : PowerSeries ℚ) : LaurentSeries ℚ) := by
      rw [show algebraMap A X_sch.functionField a = algebraMap R2Cat X_sch.functionField (MvPolynomial.C c) from
        htower (MvPolynomial.C c), IsFractionRing.lift_algebraMap]
      simp [φL, φ]
    rw [map_sub, ha_eq, ← hF, ← map_sub]
    have hcoeff0 : PowerSeries.coeff 0 (F - PowerSeries.C c) = 0 := by
      simp [c, PowerSeries.coeff_zero_eq_constantCoeff]
    have h1 : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by decide
    refine lt_of_le_of_lt ?_ h1
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro k hk
    cases k with
    | ofNat n =>
      rcases n with _ | n
      · change (((F - PowerSeries.C c) : PowerSeries ℚ) : LaurentSeries ℚ).coeff (0 : ℕ) = 0
        rw [LaurentSeries.coeff_coe_powerSeries]; exact hcoeff0
      · exfalso; change ((n + 1 : ℕ) : ℤ) < -(-1 : ℤ) at hk; omega
    | negSucc n => exact HahnSeries.embDomain_of_notMem_range (by simp)
  have hfg : ∃ s : Finset (IsLocalRing.ResidueField v.valuationSubring),
      IntermediateField.adjoin (IsLocalRing.ResidueField A)
        (s : Set (IsLocalRing.ResidueField v.valuationSubring)) = ⊤ :=
    ⟨∅, eq_top_iff.mpr fun z _ => by
      obtain ⟨w, rfl⟩ := hres_surj z; exact IntermediateField.algebraMap_mem _ w⟩
  obtain ⟨n, hn_trdeg, hn_dim⟩ := hmain ℚ X_sch f_sch x v hv_dvr i (fun _ => rfl) hfg
  have halg : Algebra.IsAlgebraic (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField v.valuationSubring) :=
    ⟨fun z => by obtain ⟨w, rfl⟩ := hres_surj z; exact isAlgebraic_algebraMap w⟩
  have htrdeg0 : Algebra.trdeg (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField v.valuationSubring) = 0 :=
    trdeg_eq_zero_iff.mpr halg
  rw [htrdeg0, add_zero] at hn_trdeg
  have hn1 : n = 1 := by exact_mod_cast hn_trdeg
  subst hn1
  have hdim_ge2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight x, ← AlgebraicGeometry.idealHeight_eq_coheight]
    norm_cast
    let p₁ : Ideal R2 := Ideal.span {MvPolynomial.X 0}
    have hfin_inj : Function.Injective
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X] : MvPolynomial (Fin 1) ℚ →+* Polynomial ℚ) := by
      refine Function.HasLeftInverse.injective ⟨Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0), fun q => ?_⟩
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        rw [show i = 0 from Subsingleton.elim i 0]
        simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hp1_ker : RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] : R2 →+* Polynomial ℚ) = p₁ := by
      ext g; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; constructor
      · intro hg; let e := MvPolynomial.finSuccEquiv ℚ 1
        have h1 : ∀ g0 : R2, (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] g0) =
            MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X] ((e g0).eval 0) := fun g0 => by
          induction g0 using MvPolynomial.induction_on with
          | C a =>
            have hC : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
              simpa [e, Polynomial.algebraMap_eq] using (MvPolynomial.finSuccEquiv ℚ 1).commutes a
            rw [hC, Polynomial.eval_C]; simp
          | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p j hj =>
            rw [map_mul, map_mul, Polynomial.eval_mul, map_mul, hj]
            fin_cases j
            · simp [e, MvPolynomial.finSuccEquiv_X_zero]
            · change _ * MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] (MvPolynomial.X 1) =
                _ * MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X]
                  ((e (MvPolynomial.X (Fin.succ 0))).eval 0)
              rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]
              simp
        have heq : (e g).eval 0 = 0 := hfin_inj ((h1 g).symm.trans (hg.trans (map_zero _).symm))
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero _ |>.trans heq)
        refine ⟨e.symm q, e.injective ?_⟩
        simpa [e, MvPolynomial.finSuccEquiv_X_zero] using hq
      · rintro ⟨q, rfl⟩; simp
    have hp1_prime : p₁.IsPrime := by rw [← hp1_ker]; exact RingHom.ker_isPrime _
    have hbot_lt_p1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R2) < ⟨p₁, hp1_prime⟩ := by
      change (⊥ : Ideal R2) < p₁; rw [lt_iff_le_and_ne]; refine ⟨bot_le, fun h => ?_⟩
      have h0 : MvPolynomial.X 0 ∈ (⊥ : Ideal R2) := h.symm ▸ Ideal.subset_span (by simp)
      rw [Ideal.mem_bot] at h0; have := congrArg (MvPolynomial.eval ![1, 0]) h0; simp at this
    have hp1_lt_m : (⟨p₁, hp1_prime⟩ : PrimeSpectrum R2) < ⟨x.asIdeal, x.isPrime⟩ := by
      change p₁ < x.asIdeal; rw [lt_iff_le_and_ne]
      refine ⟨Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span (by simp)), fun h => ?_⟩
      have h1 : MvPolynomial.X 1 ∈ p₁ := h.symm ▸ Ideal.subset_span (by simp)
      rw [← hp1_ker, RingHom.mem_ker] at h1; simp at h1
    rw [PrimeSpectrum.height_eq_orderHeight (⟨x.asIdeal, x.isPrime⟩ : PrimeSpectrum R2)]
    have h1 : (1 : ℕ∞) ≤ Order.height (⟨p₁, hp1_prime⟩ : PrimeSpectrum R2) :=
      le_trans (by simp) (Order.height_add_one_le hbot_lt_p1)
    have h2 : (2 : ℕ∞) ≤ Order.height (⟨x.asIdeal, x.isPrime⟩ : PrimeSpectrum R2) :=
      le_trans (show (2 : ℕ∞) ≤ Order.height (⟨p₁, hp1_prime⟩ : PrimeSpectrum R2) + 1 by
        calc (2 : ℕ∞) = 1 + 1 := by norm_num
          _ ≤ Order.height (⟨p₁, hp1_prime⟩ : PrimeSpectrum R2) + 1 := by gcongr)
        (Order.height_add_one_le hp1_lt_m)
    exact WithBot.coe_le_coe.mpr h2
  rw [← hn_dim] at hdim_ge2
  norm_num at hdim_ge2
