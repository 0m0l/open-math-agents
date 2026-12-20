import OMAReductions.R_arxiv_2402_02660_R1

-- Proof of H1 of arxiv-2402.02660.R1: Transcendental Q Real.pi (Lindemann 1882).
-- Self-contained formalization of Hilbert (1893) / Hurwitz's elementary proof using
-- symmetric polynomials (Fundamental Theorem + Vieta), Polynomial.sumIDeriv, and
-- real interval integration on [0, 1] (zero contour integrals).
-- Credit: @dynamicwebpaige

namespace OMA.P_arxiv_2402_02660_R1_H1

open Polynomial Finset
open scoped Nat

private lemma isAlgebraic_int_of_isAlgebraic_rat {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℤ z := by
  obtain ⟨q, hq0, hqz⟩ := hz
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (q.coeff i).pos)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let P : Polynomial ℤ :=
    ∑ i ∈ q.support, Polynomial.monomial i ((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ))
  have hmap : P.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
    ext i
    simp only [P, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ q.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
        have hden : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).pos.ne'
        have hnum : ((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ) = q.coeff i := Rat.num_div_den _
        rw [Nat.cast_div hdvd hden]
        calc
          ((q.coeff i).num : ℚ) * ((D : ℚ) / ((q.coeff i).den : ℚ))
              = (D : ℚ) * (((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ)) := by ring
          _ = (D : ℚ) * q.coeff i := by rw [hnum]
      · intro j _ hji
        simp [hji]
      · intro hni
        exact (hni hi).elim
    · have hqi : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [hqi, mul_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have h0 : Polynomial.C (D : ℚ) * q = 0 := by
      rw [← hmap, hP0, Polynomial.map_zero]
    rcases mul_eq_zero.mp h0 with hC | hq
    · exact hD_ne (Polynomial.C_eq_zero.mp hC)
    · exact hq0 hq
  · have heval : Polynomial.aeval z (P.map (Int.castRingHom ℚ)) = Polynomial.aeval z P := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [← heval, hmap, map_mul, hqz, mul_zero]

private lemma exists_monic_int_poly_of_isAlgebraic_pi (hpi : IsAlgebraic ℚ Real.pi) :
    ∃ (a : ℕ) (Q : Polynomial ℤ), 1 ≤ a ∧ Q.Monic ∧ 1 ≤ Q.natDegree ∧
      (Q.map (Int.castRingHom ℂ)).eval ((a : ℂ) * (Complex.I * (Real.pi : ℂ))) = 0 := by
  have hpiC : IsAlgebraic ℚ (Real.pi : ℂ) := hpi.algebraMap
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
      simp [Polynomial.coeff_one] at hc
    · simp [Complex.I_sq]
  have hzQ : IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) :=
    (hI.isIntegral.mul hpiC.isIntegral).isAlgebraic
  have hzZ : IsAlgebraic ℤ (Complex.I * (Real.pi : ℂ)) :=
    isAlgebraic_int_of_isAlgebraic_rat hzQ
  obtain ⟨y, hy0, hy_int⟩ := hzZ.exists_integral_multiple
  let a : ℕ := y.natAbs
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy0)
  have ha_int : IsIntegral ℤ ((a : ℂ) * (Complex.I * (Real.pi : ℂ))) := by
    have hsmul : y • (Complex.I * (Real.pi : ℂ)) = (y : ℂ) * (Complex.I * (Real.pi : ℂ)) := by
      simp [zsmul_eq_mul]
    rw [hsmul] at hy_int
    rcases Int.natAbs_eq y with hpos | hneg
    · have haZ : (a : ℤ) = y := hpos.symm
      have hcast : (a : ℂ) = (y : ℂ) := by rw [← Int.cast_natCast, haZ]
      rwa [hcast]
    · have haZ : (a : ℤ) = -y := by linarith
      have hcast : (a : ℂ) = -(y : ℂ) := by rw [← Int.cast_natCast, haZ, Int.cast_neg]
      rw [hcast, neg_mul]
      exact hy_int.neg
  obtain ⟨Q, hQ_monic, hQ_root⟩ := ha_int
  have hQ_eval : (Q.map (Int.castRingHom ℂ)).eval ((a : ℂ) * (Complex.I * (Real.pi : ℂ))) = 0 := by
    rwa [← Polynomial.eval₂_eq_eval_map]
  have hQ_deg : 1 ≤ Q.natDegree := by
    by_contra hlt
    have hd0 : Q.natDegree = 0 := by omega
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hd0
    rw [hQ1, Polynomial.map_one, Polynomial.eval_one] at hQ_eval
    exact one_ne_zero hQ_eval
  exact ⟨a, Q, ha1, hQ_monic, hQ_deg, hQ_eval⟩

private lemma exists_roots_tuple_of_monic_int_poly (Q : Polynomial ℤ) (hQ : Q.Monic)
    (w : ℂ) (hw : (Q.map (Int.castRingHom ℂ)).eval w = 0) :
    ∃ (γ : Fin Q.natDegree → ℂ) (j0 : Fin Q.natDegree),
      Q.map (Int.castRingHom ℂ) = ∏ j : Fin Q.natDegree, (Polynomial.X - Polynomial.C (γ j)) ∧
      γ j0 = w := by
  let QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQC_monic : QC.Monic := hQ.map (Int.castRingHom ℂ)
  have hQC_ne : QC ≠ 0 := hQC_monic.ne_zero
  have hQC_deg : QC.natDegree = Q.natDegree := hQ.natDegree_map (Int.castRingHom ℂ)
  have hsplit : QC.Splits := IsAlgClosed.splits QC
  have hcard : QC.roots.card = Q.natDegree := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, hQC_deg]
  have hprod : QC = (QC.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp hsplit)
    rw [hQC_monic.leadingCoeff, map_one, one_mul] at h
    exact h.symm
  let L : List ℂ := QC.roots.toList
  have hL_len : L.length = Q.natDegree := by
    rw [Multiset.length_toList, hcard]
  have hL_coe : (L : Multiset ℂ) = QC.roots := Multiset.coe_toList _
  let γ : Fin Q.natDegree → ℂ := fun j => L[j.val]'(by omega)
  have hmap_eq : (Finset.univ.val.map γ) = QC.roots := by
    rw [← hL_coe]
    have hlist : (List.finRange Q.natDegree).map γ = L := by
      apply List.ext_get
      · simp [hL_len]
      · intro i hi1 hi2
        simp [γ]
    change (((List.finRange Q.natDegree).map γ : List ℂ) : Multiset ℂ) = (L : Multiset ℂ)
    rw [hlist]
  have hprod_fin :
      QC = ∏ j : Fin Q.natDegree, (Polynomial.X - Polynomial.C (γ j)) := by
    rw [hprod, ← hmap_eq, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hw_mem : w ∈ QC.roots := (Polynomial.mem_roots hQC_ne).mpr hw
  have hw_L : w ∈ L := by
    rw [← Multiset.mem_coe, hL_coe]
    exact hw_mem
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hw_L
  let j0 : Fin Q.natDegree := ⟨k, by omega⟩
  refine ⟨γ, j0, hprod_fin, ?_⟩
  simpa [γ, j0] using hk_eq

private lemma exists_int_eq_aeval_of_isSymmetric {ι : Type*} [Fintype ι]
    (f : Polynomial ℤ) (r : ι → ℂ)
    (hsplit : f.map (Int.castRingHom ℂ) = ∏ i : ι, (Polynomial.X - Polynomial.C (r i)))
    (P : MvPolynomial ι ℤ) (hP : P.IsSymmetric) :
    ∃ n : ℤ, (n : ℂ) = MvPolynomial.aeval r P := by
  let s : Multiset ℂ := Finset.univ.val.map r
  have hs_card : s.card = Fintype.card ι := by
    simp [s]
  have hs_prod : (s.map (fun t => Polynomial.X - Polynomial.C t)).prod =
      f.map (Int.castRingHom ℂ) := by
    rw [hsplit, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hesymm : ∀ k : ℕ, k ≤ Fintype.card ι →
      MvPolynomial.aeval r (MvPolynomial.esymm ι ℤ k) =
        (((-1 : ℤ) ^ k * f.coeff (Fintype.card ι - k) : ℤ) : ℂ) := by
    intro k hk
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    have hle : Fintype.card ι - k ≤ s.card := by omega
    have hcoeff := Multiset.prod_X_sub_C_coeff s hle
    have hsub : s.card - (Fintype.card ι - k) = k := by omega
    rw [hs_prod, hsub, Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
    have hmul := congrArg (fun x : ℂ => (-1 : ℂ) ^ k * x) hcoeff
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      simp
    calc
      s.esymm k = 1 * s.esymm k := (one_mul _).symm
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * s.esymm k := by rw [hsign]
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * s.esymm k) := by ring
      _ = (-1 : ℂ) ^ k * (f.coeff (Fintype.card ι - k) : ℂ) := hmul.symm
      _ = (((-1 : ℤ) ^ k * f.coeff (Fintype.card ι - k) : ℤ) : ℂ) := by push_cast; ring
  obtain ⟨W, hW⟩ :=
    MvPolynomial.esymmAlgHom_surjective (σ := ι) (R := ℤ) (n := Fintype.card ι) le_rfl ⟨P, hP⟩
  have hP_eq : P = MvPolynomial.aeval
      (fun j : Fin (Fintype.card ι) => MvPolynomial.esymm ι ℤ ((j : ℕ) + 1)) W := by
    have hval := congrArg Subtype.val hW
    rw [MvPolynomial.esymmAlgHom_apply] at hval
    exact hval.symm
  let eInt : Fin (Fintype.card ι) → ℤ :=
    fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) * f.coeff (Fintype.card ι - ((j : ℕ) + 1))
  refine ⟨MvPolynomial.eval eInt W, ?_⟩
  rw [hP_eq]
  have hhom :
      (Int.castRingHom ℂ).comp (MvPolynomial.eval eInt) =
        ((MvPolynomial.aeval r).toRingHom).comp
          ((MvPolynomial.aeval
            (fun j : Fin (Fintype.card ι) => MvPolynomial.esymm ι ℤ ((j : ℕ) + 1))).toRingHom) := by
    apply MvPolynomial.ringHom_ext'
    · ext c
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.eval_X, MvPolynomial.aeval_X, Int.coe_castRingHom]
      exact (hesymm ((j : ℕ) + 1) j.isLt).symm
  exact congrArg (fun g => g W) hhom

private lemma exists_int_eq_sum_aeval_of_monic_int_poly {ι : Type*} [Fintype ι]
    (f : Polynomial ℤ) (r : ι → ℂ)
    (hsplit : f.map (Int.castRingHom ℂ) = ∏ i : ι, (Polynomial.X - Polynomial.C (r i)))
    (U : Polynomial ℤ) :
    ∃ N : ℤ, (N : ℂ) = ∑ i : ι, Polynomial.aeval (r i) U := by
  have hpow : ∀ m : ℕ, ∃ s : ℤ, (s : ℂ) = ∑ i : ι, (r i) ^ m := by
    intro m
    let Pm : MvPolynomial ι ℤ := ∑ i : ι, (MvPolynomial.X i) ^ m
    have hPm : Pm.IsSymmetric := by
      intro σ
      simp only [Pm, map_sum, map_pow, MvPolynomial.rename_X]
      exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i : MvPolynomial ι ℤ) ^ m)
    obtain ⟨s, hs⟩ := exists_int_eq_aeval_of_isSymmetric f r hsplit Pm hPm
    refine ⟨s, ?_⟩
    simpa [Pm] using hs
  choose s hs using hpow
  refine ⟨∑ m ∈ U.support, U.coeff m * s m, ?_⟩
  have hsum :
      ∑ i : ι, Polynomial.aeval (r i) U =
        ∑ m ∈ U.support, (U.coeff m : ℂ) * ∑ i : ι, (r i) ^ m := by
    have hexp : ∀ i : ι,
        Polynomial.aeval (r i) U = ∑ m ∈ U.support, (U.coeff m : ℂ) * (r i) ^ m := by
      intro i
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
  rw [hsum]
  push_cast
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [hs m]

private lemma iterate_derivative_comp_C_mul_X {A : Type*} [CommRing A]
    (P : Polynomial A) (c : A) :
    ∀ j : ℕ, Polynomial.derivative^[j] (P.comp (Polynomial.C c * Polynomial.X)) =
      Polynomial.C (c ^ j) * (Polynomial.derivative^[j] P).comp (Polynomial.C c * Polynomial.X)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_C_mul_X P c j,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X, mul_one, ← Function.iterate_succ_apply' Polynomial.derivative]
    rw [pow_succ, map_mul]
    ring

private lemma exp_mul_sumIDeriv_zero_sub_eval (P : Polynomial ℂ) (z : ℂ) :
    Complex.exp z * (Polynomial.sumIDeriv P).eval 0 - (Polynomial.sumIDeriv P).eval z =
      ∫ t in (0 : ℝ)..1, z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z) := by
  let Ψ : ℂ → ℂ := fun w => Complex.exp ((1 - w) * z) * (Polynomial.sumIDeriv P).eval (w * z)
  have hderivC : ∀ w : ℂ,
      HasDerivAt Ψ (-z * Complex.exp ((1 - w) * z) * P.eval (w * z)) w := by
    intro w
    have h1 : HasDerivAt (fun u : ℂ => (1 - u) * z) (-z) w := by
      have hsub := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_id w)
      simpa using hsub.mul_const z
    have h2 : HasDerivAt (fun u : ℂ => Complex.exp ((1 - u) * z))
        (Complex.exp ((1 - w) * z) * (-z)) w := h1.cexp
    have h3 : HasDerivAt (fun u : ℂ => u * z) z w := by
      simpa using (hasDerivAt_id w).mul_const z
    have h4 : HasDerivAt (fun u : ℂ => (Polynomial.sumIDeriv P).eval (u * z))
        ((Polynomial.sumIDeriv P).derivative.eval (w * z) * z) w := by
      simpa [Function.comp_def] using ((Polynomial.sumIDeriv P).hasDerivAt (w * z)).comp w h3
    have hmul := h2.mul h4
    have hsum_eq := congrArg (fun q : Polynomial ℂ => q.eval (w * z))
      (Polynomial.sumIDeriv_eq_self_add P)
    simp only [Polynomial.eval_add] at hsum_eq
    have hder_eq :
        (Polynomial.sumIDeriv P).derivative.eval (w * z) =
          (Polynomial.sumIDeriv P).eval (w * z) - P.eval (w * z) := by
      linear_combination -hsum_eq
    refine hmul.congr_deriv ?_
    rw [hder_eq]
    ring
  have hderivR : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Ψ (x : ℂ))
        (-z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z)) t :=
    fun t _ => (hderivC (t : ℂ)).comp_ofReal
  have hcont : Continuous (fun t : ℝ =>
      -z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z)) := by
    have hof : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
    exact (continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.sub hof).mul continuous_const))).mul
      (P.continuous.comp (hof.mul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivR
    (hcont.intervalIntegrable 0 1)
  have hneg :
      ∫ t in (0 : ℝ)..1, (-z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z)) =
        -(∫ t in (0 : ℝ)..1, z * Complex.exp ((1 - (t : ℂ)) * z) * P.eval ((t : ℂ) * z)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext t
    ring
  rw [hneg] at hint
  have hΨ1 : Ψ (1 : ℂ) = (Polynomial.sumIDeriv P).eval z := by
    simp [Ψ]
  have hΨ0 : Ψ (0 : ℂ) = Complex.exp z * (Polynomial.sumIDeriv P).eval 0 := by
    simp [Ψ]
  have h1 : Ψ ((1 : ℝ) : ℂ) - Ψ ((0 : ℝ) : ℂ) =
      (Polynomial.sumIDeriv P).eval z - Complex.exp z * (Polynomial.sumIDeriv P).eval 0 := by
    simp [hΨ1, hΨ0]
  rw [h1] at hint
  linear_combination hint

private lemma exists_large_prime_bound (M : ℕ) (C0 Cg : ℝ) (hC0 : 0 ≤ C0) (hCg : 1 ≤ Cg) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ C0 * Cg ^ p < ((p - 1).factorial : ℝ) := by
  have htend := FloorSemiring.tendsto_pow_div_factorial_atTop Cg
  have hden_pos : (0 : ℝ) < C0 * Cg + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Cg ^ n / (n.factorial : ℝ) < 1 / (C0 * Cg + 1) :=
    htend.eventually_lt_const (one_div_pos.mpr hden_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (M + 1) (N + 1))
  have hpM : M < p := by omega
  have hpN : N ≤ p - 1 := by omega
  have hp1 : 1 ≤ p := hp_prime.one_lt.le
  have hbound := hN (p - 1) hpN
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (p - 1))
  have hmul : Cg ^ (p - 1) * (C0 * Cg + 1) < ((p - 1).factorial : ℝ) := by
    have h1 : Cg ^ (p - 1) < (1 / (C0 * Cg + 1)) * ((p - 1).factorial : ℝ) :=
      (div_lt_iff₀ hfac_pos).mp hbound
    have h2 : Cg ^ (p - 1) * (C0 * Cg + 1) <
        ((1 / (C0 * Cg + 1)) * ((p - 1).factorial : ℝ)) * (C0 * Cg + 1) :=
      mul_lt_mul_of_pos_right h1 hden_pos
    have h3 : ((1 / (C0 * Cg + 1)) * ((p - 1).factorial : ℝ)) * (C0 * Cg + 1) =
        ((p - 1).factorial : ℝ) := by
      field_simp
    linarith
  have hpow_eq : C0 * Cg ^ p = Cg ^ (p - 1) * (C0 * Cg) := by
    have hsub : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    ring
  have hpow_pos : (0 : ℝ) < Cg ^ (p - 1) := by positivity
  have hlt : C0 * Cg ^ p < ((p - 1).factorial : ℝ) := by
    rw [hpow_eq]
    nlinarith
  exact ⟨p, hp_prime, hpM, hlt⟩

theorem transcendental_pi : Transcendental ℚ Real.pi := by
  intro hpi
  obtain ⟨a, Q, ha1, hQ_monic, hQ_deg, hQ_eval⟩ :=
    exists_monic_int_poly_of_isAlgebraic_pi hpi
  have ha_neC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨γ, j0, hQ_split, hj0⟩ :=
    exists_roots_tuple_of_monic_int_poly Q hQ_monic
      ((a : ℂ) * (Complex.I * (Real.pi : ℂ))) hQ_eval
  let d : ℕ := Q.natDegree
  let η : Finset (Fin d) → ℂ := fun S => ∑ j ∈ S, γ j
  let Z : Finset (Finset (Fin d)) := Finset.univ.filter (fun S => η S = 0)
  let NZ : Finset (Finset (Fin d)) := Finset.univ.filter (fun S => η S ≠ 0)
  let K : ℕ := Z.card
  have hK1 : 1 ≤ K := by
    have hmem : (∅ : Finset (Fin d)) ∈ Z := by
      simp [Z, η]
    exact Finset.one_le_card.mpr ⟨∅, hmem⟩
  -- Euler's identity: ∏ j, (1 + exp (γ j / a)) = 0
  have hprod_zero : ∏ j : Fin d, (1 + Complex.exp (γ j / (a : ℂ))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j0)
    have hdiv : γ j0 / (a : ℂ) = Complex.I * (Real.pi : ℂ) := by
      rw [hj0, mul_div_cancel_left₀ _ ha_neC]
    rw [hdiv, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  -- Expand product into K + ∑ S ∈ NZ, exp (η S / a) = 0
  have hexp_sum : (K : ℂ) + ∑ S ∈ NZ, Complex.exp (η S / (a : ℂ)) = 0 := by
    have hexp : ∏ j : Fin d, (1 + Complex.exp (γ j / (a : ℂ))) =
        ∑ S : Finset (Fin d), Complex.exp (η S / (a : ℂ)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← Complex.exp_sum, ← Finset.sum_div]
    have hsplit_sum :
        ∑ S : Finset (Fin d), Complex.exp (η S / (a : ℂ)) =
          ∑ S ∈ Z, Complex.exp (η S / (a : ℂ)) + ∑ S ∈ NZ, Complex.exp (η S / (a : ℂ)) := by
      simpa [Z, NZ] using
        (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin d))))
          (p := fun S => η S = 0) (f := fun S => Complex.exp (η S / (a : ℂ)))).symm
    have hZ_sum : ∑ S ∈ Z, Complex.exp (η S / (a : ℂ)) = (K : ℂ) := by
      calc
        ∑ S ∈ Z, Complex.exp (η S / (a : ℂ)) = ∑ _S ∈ Z, (1 : ℂ) := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          have h0 : η S = 0 := (Finset.mem_filter.mp hS).2
          rw [h0, zero_div, Complex.exp_zero]
        _ = (K : ℂ) := by simp [K]
    rw [← hZ_sum, ← hsplit_sum, ← hexp, hprod_zero]
  -- Construct the monic integer polynomial R with roots η S (S ∈ NZ)
  let TC : Polynomial ℂ := ∏ S : Finset (Fin d), (Polynomial.X - Polynomial.C (η S))
  let RC : Polynomial ℂ := ∏ S ∈ NZ, (Polynomial.X - Polynomial.C (η S))
  have hTC_eq : TC = Polynomial.X ^ K * RC := by
    have hpart :
        TC = (∏ S ∈ Z, (Polynomial.X - Polynomial.C (η S))) * RC := by
      simpa [TC, RC, Z, NZ] using
        (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Finset (Fin d))))
          (p := fun S => η S = 0) (f := fun S => Polynomial.X - Polynomial.C (η S))).symm
    have hZ_prod : ∏ S ∈ Z, (Polynomial.X - Polynomial.C (η S)) = Polynomial.X ^ K := by
      calc
        ∏ S ∈ Z, (Polynomial.X - Polynomial.C (η S)) = ∏ _S ∈ Z, (Polynomial.X : Polynomial ℂ) := by
          refine Finset.prod_congr rfl (fun S hS => ?_)
          have h0 : η S = 0 := (Finset.mem_filter.mp hS).2
          rw [h0, map_zero, sub_zero]
        _ = Polynomial.X ^ K := by simp [K]
    rw [hpart, hZ_prod]
  let Pall : Polynomial (MvPolynomial (Fin d) ℤ) :=
    ∏ S : Finset (Fin d), (Polynomial.X - Polynomial.C (∑ j ∈ S, MvPolynomial.X j))
  have hPall_symm : ∀ m : ℕ, (Pall.coeff m).IsSymmetric := by
    intro m σ
    have hmap : Pall.map (MvPolynomial.rename σ).toRingHom = Pall := by
      simp only [Pall, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_bij (fun S _ => S.map σ.toEmbedding)
        (fun _ _ => Finset.mem_univ _)
        (fun S1 _ S2 _ h => Finset.map_injective σ.toEmbedding h)
        (fun T _ => ⟨T.map σ.symm.toEmbedding, Finset.mem_univ _, by
          ext j
          simp⟩)
        (fun S _ => ?_)
      congr 2
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, MvPolynomial.rename_X,
        Finset.sum_map, Equiv.coe_toEmbedding]
    have hc := congrArg (fun p => p.coeff m) hmap
    simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hc
  have hPall_eval : Pall.map (MvPolynomial.aeval γ).toRingHom = TC := by
    simp only [Pall, TC, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl (fun S _ => ?_)
    simp [η]
  have hRC_int_coeff : ∀ m : ℕ, ∃ c : ℤ, (c : ℂ) = RC.coeff m := by
    intro m
    obtain ⟨c, hc⟩ := exists_int_eq_aeval_of_isSymmetric Q γ hQ_split
      (Pall.coeff (m + K)) (hPall_symm (m + K))
    refine ⟨c, ?_⟩
    have h1 : RC.coeff m = TC.coeff (m + K) := by
      rw [hTC_eq, Polynomial.coeff_X_pow_mul]
    have h2 : TC.coeff (m + K) = MvPolynomial.aeval γ (Pall.coeff (m + K)) := by
      rw [← hPall_eval, Polynomial.coeff_map]
      rfl
    rw [h1, h2, hc]
  choose cR hcR using hRC_int_coeff
  let R : Polynomial ℤ := ∑ m ∈ Finset.range (NZ.card + 1), Polynomial.monomial m (cR m)
  have hRC_deg : RC.natDegree = NZ.card := by
    rw [Polynomial.natDegree_prod_of_monic NZ _ (fun S _ => Polynomial.monic_X_sub_C (η S))]
    simp
  have hR_map : R.map (Int.castRingHom ℂ) = RC := by
    ext m
    simp only [R, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Int.coe_castRingHom]
    by_cases hm : m < NZ.card + 1
    · rw [Finset.sum_eq_single m]
      · simp [hcR m]
      · intro k _ hkm
        simp [hkm]
      · intro hnm
        exact (hnm (Finset.mem_range.mpr hm)).elim
    · have hgt : RC.natDegree < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k ≠ m := by
        have hklt := Finset.mem_range.mp hk
        omega
      simp [hkm]
  have hR_eval0_ne : R.eval 0 ≠ 0 := by
    intro h0
    have hC0 : RC.eval 0 = 0 := by
      rw [← hR_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero, h0, map_zero]
    have hprod0 : ∏ S ∈ NZ, (0 - η S) = 0 := by
      simpa [RC, Polynomial.eval_prod] using hC0
    obtain ⟨S, hS, hS0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hne : η S ≠ 0 := (Finset.mem_filter.mp hS).2
    exact hne (by simpa using hS0)
  let B : ℕ := (R.eval 0).natAbs
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hR_eval0_ne)
  -- Analytic constants independent of the prime p
  let Rmax : ℝ := 1 + ∑ S ∈ NZ, ‖η S‖
  have hRmax1 : 1 ≤ Rmax := by
    have hnn : 0 ≤ ∑ S ∈ NZ, ‖η S‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  have hη_le : ∀ S ∈ NZ, ‖η S‖ ≤ Rmax := by
    intro S hS
    have h1 : ‖η S‖ ≤ ∑ T ∈ NZ, ‖η T‖ :=
      Finset.single_le_sum (fun T _ => norm_nonneg (η T)) hS
    linarith
  let Cg : ℝ := Rmax * (2 * Rmax) ^ NZ.card
  have hCg1 : 1 ≤ Cg := by
    have h2 : 1 ≤ 2 * Rmax := by linarith
    have hpow : 1 ≤ (2 * Rmax) ^ NZ.card := one_le_pow₀ h2
    nlinarith
  let C0 : ℝ := ∑ S ∈ NZ, ‖η S / (a : ℂ)‖ * Real.exp ‖η S / (a : ℂ)‖
  have hC0_nonneg : 0 ≤ C0 :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  -- Choose a sufficiently large prime p
  let Mbound : ℕ := max (max K a) B
  obtain ⟨p, hp_prime, hpM, hp_small⟩ :=
    exists_large_prime_bound Mbound C0 Cg hC0_nonneg hCg1
  have hpK : K < p := lt_of_le_of_lt (le_trans (le_max_left K a) (le_max_left _ B)) hpM
  have hpa : a < p := lt_of_le_of_lt (le_trans (le_max_right K a) (le_max_left _ B)) hpM
  have hpB : B < p := lt_of_le_of_lt (le_max_right _ B) hpM
  have hp_pos : 0 < p := hp_prime.pos
  -- Auxiliary polynomials H(Y) = Y^(p-1) * R(Y)^p and g(X) = H(a*X)
  let H : Polynomial ℤ := Polynomial.X ^ (p - 1) * R ^ p
  let g : Polynomial ℤ := H.comp (Polynomial.C (a : ℤ) * Polynomial.X)
  let gC : Polynomial ℂ := g.map (Int.castRingHom ℂ)
  -- Arithmetic step 1: K * (sumIDeriv gC).eval 0 = (p-1)! * N0 with ¬ (p ∣ N0)
  have hstep1 : ∃ N0 : ℤ,
      (((p - 1).factorial : ℤ) * N0 : ℂ) = (K : ℂ) * (Polynomial.sumIDeriv gC).eval 0 ∧
      ¬ ((p : ℤ) ∣ N0) := by
    obtain ⟨gp0, _, hgp0⟩ := Polynomial.eval_sumIDeriv_of_pos g hp_pos
    have hg_fac : g = (Polynomial.X - Polynomial.C 0) ^ (p - 1) *
        (Polynomial.C ((a : ℤ) ^ (p - 1)) * (R.comp (Polynomial.C (a : ℤ) * Polynomial.X)) ^ p) := by
      simp only [g, H, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
        map_zero, sub_zero, mul_pow, ← map_pow]
      ring
    have heval0 := hgp0 0 hg_fac
    have hfac_p : (p.factorial : ℤ) = (p : ℤ) * ((p - 1).factorial : ℤ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp_pos.ne').symm
    have hinner :
        (Polynomial.C ((a : ℤ) ^ (p - 1)) *
          (R.comp (Polynomial.C (a : ℤ) * Polynomial.X)) ^ p).eval 0 =
        (a : ℤ) ^ (p - 1) * (R.eval 0) ^ p := by
      simp [Polynomial.eval_comp]
    rw [hinner, nsmul_eq_mul, nsmul_eq_mul, hfac_p] at heval0
    let N0 : ℤ := (K : ℤ) * (a : ℤ) ^ (p - 1) * (R.eval 0) ^ p + (p : ℤ) * ((K : ℤ) * gp0.eval 0)
    refine ⟨N0, ?_, ?_⟩
    · have hCeq : (Polynomial.sumIDeriv gC).eval 0 = (((Polynomial.sumIDeriv g).eval 0 : ℤ) : ℂ) := by
        rw [Polynomial.sumIDeriv_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        rfl
      rw [hCeq, heval0]
      simp only [N0]
      push_cast
      ring
    · intro hdvd
      have hdvd_term : (p : ℤ) ∣ (K : ℤ) * (a : ℤ) ^ (p - 1) * (R.eval 0) ^ p := by
        have hsub : (K : ℤ) * (a : ℤ) ^ (p - 1) * (R.eval 0) ^ p =
            N0 - (p : ℤ) * ((K : ℤ) * gp0.eval 0) := by
          simp [N0]
        rw [hsub]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
      rcases hpZ.dvd_or_dvd hdvd_term with hKa | hRpow
      · rcases hpZ.dvd_or_dvd hKa with hKd | hapow
        · have hKn : p ∣ K := Int.natCast_dvd_natCast.mp hKd
          exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hKn) hpK
        · have had : (p : ℤ) ∣ (a : ℤ) := hpZ.dvd_of_dvd_pow hapow
          have han : p ∣ a := Int.natCast_dvd_natCast.mp had
          exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) han) hpa
      · have hRd : (p : ℤ) ∣ R.eval 0 := hpZ.dvd_of_dvd_pow hRpow
        have hRn : p ∣ B := by
          have h1 := Int.natAbs_dvd_natAbs.mpr hRd
          simpa [B] using h1
        exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hRn) hpB
  -- Arithmetic step 2: ∑ S ∈ NZ, (sumIDeriv gC).eval (η S / a) = p * (p-1)! * N1
  have hstep2 : ∃ N1 : ℤ,
      (((p : ℤ) * ((p - 1).factorial : ℤ) * N1 : ℤ) : ℂ) =
        ∑ S ∈ NZ, (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ)) := by
    have hR_split_sub : R.map (Int.castRingHom ℂ) =
        ∏ S : {x // x ∈ NZ}, (Polynomial.X - Polynomial.C (η S.val)) := by
      rw [hR_map]
      exact (Finset.prod_coe_sort NZ (fun S => Polynomial.X - Polynomial.C (η S))).symm
    have hterm : ∀ j : ℕ, ∃ c : ℤ,
        (((p : ℤ) * ((p - 1).factorial : ℤ) * c : ℤ) : ℂ) =
          ∑ S ∈ NZ, Polynomial.aeval (η S / (a : ℂ)) (Polynomial.derivative^[j] g) := by
      intro j
      have hchain : ∀ S ∈ NZ,
          Polynomial.aeval (η S / (a : ℂ)) (Polynomial.derivative^[j] g) =
            (a : ℂ) ^ j * Polynomial.aeval (η S) (Polynomial.derivative^[j] H) := by
        intro S _
        rw [iterate_derivative_comp_C_mul_X H (a : ℤ) j, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_comp]
        simp [mul_div_cancel₀ _ ha_neC]
      by_cases hj : j < p
      · refine ⟨0, ?_⟩
        simp only [mul_zero, Int.cast_zero]
        symm
        apply Finset.sum_eq_zero
        intro S hS
        rw [hchain S hS]
        have hdvd1 : Polynomial.X - Polynomial.C (η S) ∣ RC :=
          Finset.dvd_prod_of_mem _ hS
        have hdvd2 : (Polynomial.X - Polynomial.C (η S)) ^ p ∣ RC ^ p :=
          pow_dvd_pow_of_dvd hdvd1 p
        have hdvd3 : (Polynomial.X - Polynomial.C (η S)) ^ p ∣ H.map (Int.castRingHom ℂ) := by
          have hHmap : H.map (Int.castRingHom ℂ) = Polynomial.X ^ (p - 1) * RC ^ p := by
            simp [H, hR_map]
          rw [hHmap]
          exact dvd_mul_of_dvd_right hdvd2 _
        obtain ⟨P', hP'⟩ := hdvd3
        have hzero := Polynomial.aeval_iterate_derivative_of_lt H p (η S) hP' hj
        rw [hzero, mul_zero]
      · have hge : p ≤ j := by omega
        obtain ⟨Uj, _, hUj⟩ := Polynomial.aeval_iterate_derivative_of_ge ℂ H p hge
        obtain ⟨mj, hmj⟩ :=
          exists_int_eq_sum_aeval_of_monic_int_poly R
            (fun S : {x // x ∈ NZ} => η S.val) hR_split_sub Uj
        have hsum_sub : ∑ S ∈ NZ, Polynomial.aeval (η S) Uj = (mj : ℂ) := by
          rw [hmj]
          exact (Finset.sum_coe_sort NZ (fun S => Polynomial.aeval (η S) Uj)).symm
        refine ⟨(a : ℤ) ^ j * mj, ?_⟩
        have hfac_p : (p.factorial : ℂ) = (p : ℂ) * ((p - 1).factorial : ℂ) := by
          exact_mod_cast (Nat.mul_factorial_pred hp_pos.ne').symm
        calc
          (((p : ℤ) * ((p - 1).factorial : ℤ) * ((a : ℤ) ^ j * mj) : ℤ) : ℂ)
              = ((p : ℂ) * ((p - 1).factorial : ℂ)) * (a : ℂ) ^ j * (mj : ℂ) := by push_cast; ring
          _ = (p.factorial : ℂ) * (a : ℂ) ^ j * ∑ S ∈ NZ, Polynomial.aeval (η S) Uj := by
                rw [hfac_p, hsum_sub]
          _ = ∑ S ∈ NZ, (a : ℂ) ^ j * (p.factorial • Polynomial.aeval (η S) Uj) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun S _ => ?_)
                rw [nsmul_eq_mul]
                ring
          _ = ∑ S ∈ NZ, Polynomial.aeval (η S / (a : ℂ)) (Polynomial.derivative^[j] g) := by
                refine Finset.sum_congr rfl (fun S hS => ?_)
                rw [hchain S hS, hUj (η S)]
    choose cj hcj using hterm
    refine ⟨∑ j ∈ Finset.range (g.natDegree + 1), cj j, ?_⟩
    have hsum_eq :
        ∑ S ∈ NZ, (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ)) =
          ∑ j ∈ Finset.range (g.natDegree + 1),
            ∑ S ∈ NZ, Polynomial.aeval (η S / (a : ℂ)) (Polynomial.derivative^[j] g) := by
      have h1 : ∀ S ∈ NZ,
          (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ)) =
            ∑ j ∈ Finset.range (g.natDegree + 1),
              Polynomial.aeval (η S / (a : ℂ)) (Polynomial.derivative^[j] g) := by
        intro S _
        rw [show gC = g.map (algebraMap ℤ ℂ) from rfl,
          ← Polynomial.aeval_sumIDeriv_eq_eval, Polynomial.sumIDeriv_apply, map_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hsum_eq]
    simp_rw [← hcj]
    push_cast
    rw [Finset.mul_sum]
  -- Arithmetic lower bound: (p - 1)! ≤ ‖K * F(0) + ∑ S ∈ NZ, F(η S / a)‖
  let Lval : ℂ :=
    (K : ℂ) * (Polynomial.sumIDeriv gC).eval 0 +
      ∑ S ∈ NZ, (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ))
  have hlower : ((p - 1).factorial : ℝ) ≤ ‖Lval‖ := by
    obtain ⟨N0, hN0, hpN0⟩ := hstep1
    obtain ⟨N1, hN1⟩ := hstep2
    have hL_eq : Lval = (((p - 1).factorial : ℤ) * (N0 + (p : ℤ) * N1) : ℂ) := by
      simp only [Lval, ← hN0, ← hN1]
      push_cast
      ring
    have hne0 : N0 + (p : ℤ) * N1 ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ N0 := ⟨-N1, by linarith⟩
      exact hpN0 hdvd
    have hge1 : (1 : ℝ) ≤ |(N0 + (p : ℤ) * N1 : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |N0 + (p : ℤ) * N1| := Int.one_le_abs hne0
      exact_mod_cast h1
    rw [hL_eq]
    have hnorm :
        ‖(((p - 1).factorial : ℤ) * (N0 + (p : ℤ) * N1) : ℂ)‖ =
          ((p - 1).factorial : ℝ) * |(N0 + (p : ℤ) * N1 : ℝ)| := by
      have hcast :
          (((p - 1).factorial : ℤ) * (N0 + (p : ℤ) * N1) : ℂ) =
            ((((p - 1).factorial : ℝ) * (N0 + (p : ℤ) * N1 : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm]
    have hfac_nn : (0 : ℝ) ≤ ((p - 1).factorial : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Analytic upper bound: ‖Lval‖ ≤ C0 * Cg ^ p
  have hupper : ‖Lval‖ ≤ C0 * Cg ^ p := by
    have hL_alt :
        Lval = - ∑ S ∈ NZ,
          (Complex.exp (η S / (a : ℂ)) * (Polynomial.sumIDeriv gC).eval 0 -
            (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ))) := by
      have hmul0 := congrArg (fun x : ℂ => x * (Polynomial.sumIDeriv gC).eval 0) hexp_sum
      simp only [add_mul, Finset.sum_mul, zero_mul] at hmul0
      have hsub :
          ∑ S ∈ NZ, (Complex.exp (η S / (a : ℂ)) * (Polynomial.sumIDeriv gC).eval 0 -
              (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ))) =
            (∑ S ∈ NZ, Complex.exp (η S / (a : ℂ)) * (Polynomial.sumIDeriv gC).eval 0) -
              ∑ S ∈ NZ, (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ)) :=
        Finset.sum_sub_distrib _ _
      simp only [Lval]
      rw [hsub]
      linear_combination hmul0
    rw [hL_alt, norm_neg]
    calc
      ‖∑ S ∈ NZ, (Complex.exp (η S / (a : ℂ)) * (Polynomial.sumIDeriv gC).eval 0 -
          (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ)))‖
          ≤ ∑ S ∈ NZ, ‖Complex.exp (η S / (a : ℂ)) * (Polynomial.sumIDeriv gC).eval 0 -
              (Polynomial.sumIDeriv gC).eval (η S / (a : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ NZ, (‖η S / (a : ℂ)‖ * Real.exp ‖η S / (a : ℂ)‖) * Cg ^ p := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [exp_mul_sumIDeriv_zero_sub_eval gC (η S / (a : ℂ))]
          have hbound_int :
              ∀ t ∈ Set.uIoc (0 : ℝ) 1,
                ‖(η S / (a : ℂ)) * Complex.exp ((1 - (t : ℂ)) * (η S / (a : ℂ))) *
                    gC.eval ((t : ℂ) * (η S / (a : ℂ)))‖ ≤
                  (‖η S / (a : ℂ)‖ * Real.exp ‖η S / (a : ℂ)‖) * Cg ^ p := by
            intro t ht
            rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
            have ht0 : 0 ≤ t := ht.1.le
            have ht1 : t ≤ 1 := ht.2
            have hnorm_exp :
                ‖Complex.exp ((1 - (t : ℂ)) * (η S / (a : ℂ)))‖ ≤ Real.exp ‖η S / (a : ℂ)‖ := by
              rw [Complex.norm_exp]
              apply Real.exp_le_exp.mpr
              have hre : ((1 - (t : ℂ)) * (η S / (a : ℂ))).re = (1 - t) * (η S / (a : ℂ)).re := by
                have h1 : (1 - (t : ℂ)) = (((1 - t : ℝ) : ℂ)) := by push_cast; ring
                rw [h1, Complex.re_ofReal_mul]
              rw [hre]
              have hre_le : (η S / (a : ℂ)).re ≤ ‖η S / (a : ℂ)‖ := Complex.re_le_norm _
              have h1t_nn : 0 ≤ 1 - t := by linarith
              have h1t_le : 1 - t ≤ 1 := by linarith
              nlinarith [norm_nonneg (η S / (a : ℂ))]
            have hnorm_g : ‖gC.eval ((t : ℂ) * (η S / (a : ℂ)))‖ ≤ Cg ^ p := by
              have hg_eval :
                  gC.eval ((t : ℂ) * (η S / (a : ℂ))) =
                    ((t : ℂ) * η S) ^ (p - 1) * (∏ T ∈ NZ, ((t : ℂ) * η S - η T)) ^ p := by
                have hmap_g : gC = (Polynomial.X ^ (p - 1) * RC ^ p).comp
                    (Polynomial.C (a : ℂ) * Polynomial.X) := by
                  simp [gC, g, H, Polynomial.map_comp, hR_map]
                rw [hmap_g, Polynomial.eval_comp]
                have hmul_a : (Polynomial.C (a : ℂ) * Polynomial.X).eval
                    ((t : ℂ) * (η S / (a : ℂ))) = (t : ℂ) * η S := by
                  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                  field_simp
                rw [hmul_a, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
                  Polynomial.eval_pow]
                simp [RC, Polynomial.eval_prod]
              rw [hg_eval, norm_mul, norm_pow, norm_pow, norm_prod]
              have ht_norm : ‖(t : ℂ) * η S‖ ≤ Rmax := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
                have h1 := hη_le S hS
                nlinarith [norm_nonneg (η S)]
              have hterm1 : ‖(t : ℂ) * η S‖ ^ (p - 1) ≤ Rmax ^ p := by
                calc
                  ‖(t : ℂ) * η S‖ ^ (p - 1) ≤ Rmax ^ (p - 1) :=
                    pow_le_pow_left₀ (norm_nonneg _) ht_norm (p - 1)
                  _ ≤ Rmax ^ p := pow_le_pow_right₀ hRmax1 (Nat.sub_le p 1)
              have hterm2 : (∏ T ∈ NZ, ‖(t : ℂ) * η S - η T‖) ^ p ≤ ((2 * Rmax) ^ NZ.card) ^ p := by
                apply pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
                calc
                  ∏ T ∈ NZ, ‖(t : ℂ) * η S - η T‖ ≤ ∏ _T ∈ NZ, (2 * Rmax) := by
                    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun T hT => ?_)
                    have hT_le := hη_le T hT
                    calc
                      ‖(t : ℂ) * η S - η T‖ ≤ ‖(t : ℂ) * η S‖ + ‖η T‖ := norm_sub_le _ _
                      _ ≤ Rmax + Rmax := add_le_add ht_norm hT_le
                      _ = 2 * Rmax := by ring
                  _ = (2 * Rmax) ^ NZ.card := by simp
              have hmul_le :
                  ‖(t : ℂ) * η S‖ ^ (p - 1) * (∏ T ∈ NZ, ‖(t : ℂ) * η S - η T‖) ^ p ≤
                    Rmax ^ p * ((2 * Rmax) ^ NZ.card) ^ p :=
                mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
              rw [← mul_pow] at hmul_le
              exact hmul_le
            rw [norm_mul, norm_mul]
            have h1 : ‖η S / (a : ℂ)‖ * ‖Complex.exp ((1 - (t : ℂ)) * (η S / (a : ℂ)))‖ ≤
                ‖η S / (a : ℂ)‖ * Real.exp ‖η S / (a : ℂ)‖ :=
              mul_le_mul_of_nonneg_left hnorm_exp (norm_nonneg _)
            exact mul_le_mul h1 hnorm_g (norm_nonneg _) (by positivity)
          have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
          simpa using hint_le
      _ = C0 * Cg ^ p := by
          rw [← Finset.sum_mul]
  linarith

end OMA.P_arxiv_2402_02660_R1_H1

theorem OMA.solution : OMA.R_arxiv_2402_02660_R1.H1 :=
  OMA.P_arxiv_2402_02660_R1_H1.transcendental_pi
